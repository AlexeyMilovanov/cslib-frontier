// Copyright (c) 2026 Erik Demaine. Released under the Apache 2.0 license.

//go:build linux

package main

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"syscall"
	"time"
)

// fileStamp captures the full identity and metadata of a verified regular file.
// Any inode replacement, content write, truncation, permission, ownership, or
// timestamp change invalidates a cached digest.
type fileStamp struct {
	dev  uint64
	ino  uint64
	size int64
	mtim syscall.Timespec
	ctim syscall.Timespec
	mode uint32
	uid  uint32
	gid  uint32
}

type cachedDigest struct {
	stamp  fileStamp
	digest [sha256.Size]byte
}

type store struct {
	root *os.Root
	now  func() time.Time

	digestMu sync.Mutex
	digests  map[string]cachedDigest
	onHash   func(name string)
}

func openStore(dir string) (*store, error) {
	var err error
	if dir, err = safeRootPath(dir); err != nil {
		return nil, err
	}
	r, err := os.OpenRoot(dir)
	if err != nil {
		return nil, err
	}
	s := &store{
		root:    r,
		now:     time.Now,
		digests: map[string]cachedDigest{},
	}
	if err := s.safeDirectory(".", false); err != nil {
		r.Close()
		return nil, err
	}
	for _, p := range []string{"public", "staging", "state"} {
		mode := fs.FileMode(0700)
		if p == "public" {
			mode = 0755
		}
		if err = r.Mkdir(p, mode); err != nil && !errors.Is(err, fs.ErrExist) {
			r.Close()
			return nil, err
		}
		if err := s.safeDirectory(p, p != "public"); err != nil {
			r.Close()
			return nil, err
		}
	}
	if _, _, err := s.scanPublic(); err != nil {
		r.Close()
		return nil, err
	}
	if info, err := r.Lstat("state/lock"); err == nil {
		if err := safeFile(info, true); err != nil {
			r.Close()
			return nil, fmt.Errorf("unsafe store lock: %w", err)
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		r.Close()
		return nil, err
	}
	if err := s.syncDir("."); err != nil {
		r.Close()
		return nil, err
	}
	return s, nil
}

// nginx resolves the public pathname independently of this process's root fd.
// Protect its ancestors too, so another uid cannot rename the whole store.
// A root-owned sticky /tmp is safe for a service-owned private child directory.
func safeRootPath(dir string) (string, error) {
	dir, err := filepath.Abs(filepath.Clean(dir))
	if err != nil {
		return "", err
	}
	for name := dir; ; name = filepath.Dir(name) {
		info, err := os.Lstat(name)
		if err != nil {
			return "", err
		}
		stat, ok := info.Sys().(*syscall.Stat_t)
		if !ok || !info.IsDir() || info.Mode()&os.ModeSymlink != 0 ||
			stat.Uid != 0 && stat.Uid != uint32(os.Geteuid()) ||
			info.Mode().Perm()&0022 != 0 && !(name != dir && stat.Uid == 0 && info.Mode()&os.ModeSticky != 0) {
			return "", fmt.Errorf("unsafe store path %s", name)
		}
		if name == filepath.Dir(name) {
			return dir, nil
		}
	}
}

// Other uids must not be able to replace names below the store or interfere
// with the permanent lock. The service uid/operator remains a trusted writer.
func safeOwnerMode(info fs.FileInfo, private bool) error {
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !ok || stat.Uid != uint32(os.Geteuid()) || info.Mode().Perm()&0022 != 0 ||
		private && info.Mode().Perm()&0077 != 0 {
		return fmt.Errorf("wrong owner or unsafe permissions")
	}
	return nil
}

func safeFile(info fs.FileInfo, private bool) error {
	if !info.Mode().IsRegular() {
		return fmt.Errorf("not a regular file")
	}
	if err := safeOwnerMode(info, private); err != nil {
		return err
	}
	if private && info.Sys().(*syscall.Stat_t).Nlink != 1 {
		return fmt.Errorf("control file has multiple hard links")
	}
	return nil
}

func (s *store) safeDirectory(name string, private bool) error {
	info, err := s.root.Lstat(name)
	if err != nil {
		return err
	}
	if !info.IsDir() || info.Mode()&os.ModeSymlink != 0 || info.Mode().Perm()&0700 != 0700 {
		return fmt.Errorf("unsafe store directory %s", name)
	}
	if err := safeOwnerMode(info, private); err != nil {
		return fmt.Errorf("unsafe store directory %s: %w", name, err)
	}
	return nil
}

// A single nonblocking interprocess lock covers each whole publication or GC pass.
// The lock file is permanent: never unlink it and create two independent locks.
func (s *store) lock() (func(), error) {
	return s.lockWithWait(0)
}

func (s *store) lockWithWait(wait time.Duration) (func(), error) {
	if _, err := safeRootPath(s.root.Name()); err != nil {
		return nil, err
	}
	for _, name := range []string{".", "public", "staging", "state"} {
		if err := s.safeDirectory(name, name == "staging" || name == "state"); err != nil {
			return nil, err
		}
	}
	if info, err := s.root.Lstat("state/lock"); err == nil {
		if err := safeFile(info, true); err != nil {
			return nil, fmt.Errorf("unsafe store lock: %w", err)
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	}
	f, err := s.root.OpenFile("state/lock", os.O_CREATE|os.O_RDWR|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		return nil, err
	}
	info, err := f.Stat()
	if err == nil {
		err = safeFile(info, true)
	}
	if err != nil {
		f.Close()
		return nil, fmt.Errorf("unsafe store lock: %w", err)
	}
	deadline := time.Now().Add(wait)
	for {
		err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
		if err == nil {
			return func() { f.Close() }, nil
		}
		remaining := time.Until(deadline)
		if !errors.Is(err, syscall.EWOULDBLOCK) || remaining <= 0 {
			f.Close()
			return nil, fmt.Errorf("store busy: %w", err)
		}
		time.Sleep(min(time.Second, remaining))
	}
}

func stampFromInfo(info fs.FileInfo) (fileStamp, bool) {
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !ok {
		return fileStamp{}, false
	}
	return fileStamp{
		dev:  uint64(stat.Dev),
		ino:  uint64(stat.Ino),
		size: int64(stat.Size),
		mtim: stat.Mtim,
		ctim: stat.Ctim,
		mode: uint32(stat.Mode),
		uid:  uint32(stat.Uid),
		gid:  uint32(stat.Gid),
	}, true
}

func (a fileStamp) sameStagedContent(b fileStamp) bool {
	return a.dev == b.dev &&
		a.ino == b.ino &&
		a.size == b.size &&
		a.mtim == b.mtim &&
		a.uid == b.uid &&
		a.gid == b.gid
}

func parseDigest(hexDigest string) ([sha256.Size]byte, bool) {
	var d [sha256.Size]byte
	if len(hexDigest) != 2*sha256.Size {
		return d, false
	}
	n, err := hex.Decode(d[:], []byte(hexDigest))
	return d, err == nil && n == sha256.Size
}

func (s *store) cachedPublicDigest(key string, stamp fileStamp) (string, bool) {
	s.digestMu.Lock()
	entry, ok := s.digests[key]
	s.digestMu.Unlock()
	if !ok || entry.stamp != stamp {
		return "", false
	}
	return hex.EncodeToString(entry.digest[:]), true
}

func (s *store) storePublicDigest(key string, stamp fileStamp, hexDigest string) {
	digest, ok := parseDigest(hexDigest)
	if !ok {
		return
	}
	s.digestMu.Lock()
	if s.digests == nil {
		s.digests = map[string]cachedDigest{}
	}
	s.digests[key] = cachedDigest{stamp: stamp, digest: digest}
	s.digestMu.Unlock()
}

func (s *store) evictPublicDigest(key string) {
	s.digestMu.Lock()
	delete(s.digests, key)
	s.digestMu.Unlock()
}

func (s *store) pruneDigestCache(objects map[string]time.Time) {
	s.digestMu.Lock()
	for key := range s.digests {
		if _, ok := objects[key]; !ok {
			delete(s.digests, key)
		}
	}
	s.digestMu.Unlock()
}

func (s *store) hashFile(name string, r io.Reader) (string, error) {
	if s.onHash != nil {
		s.onHash(name)
	}
	return hashStream(r)
}

func (s *store) regularWithInfo(name string) (*os.File, fs.FileInfo, error) {
	private := strings.HasPrefix(name, "state/")
	info, err := s.root.Lstat(name)
	if err != nil {
		return nil, nil, err
	}
	if err := safeFile(info, private); err != nil {
		return nil, nil, fmt.Errorf("unsafe file %s: %w", name, err)
	}
	f, err := s.root.OpenFile(name, os.O_RDONLY|syscall.O_NOFOLLOW, 0)
	if err != nil {
		return nil, nil, err
	}
	finfo, err := f.Stat()
	if err != nil {
		f.Close()
		return nil, nil, err
	}
	if err := safeFile(finfo, private); err != nil {
		f.Close()
		return nil, nil, fmt.Errorf("unsafe file %s: %w", name, err)
	}
	return f, finfo, nil
}

func (s *store) regular(name string) (*os.File, error) {
	f, _, err := s.regularWithInfo(name)
	return f, err
}

func (s *store) read(name string, limit int64) ([]byte, error) {
	f, err := s.regular(name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	b, err := io.ReadAll(io.LimitReader(f, limit+1))
	if int64(len(b)) > limit {
		return nil, fmt.Errorf("file too large: %s", name)
	}
	return b, err
}

func (s *store) digestWithStamp(name string) (string, fileStamp, bool, error) {
	private := strings.HasPrefix(name, "state/")
	f, before, err := s.regularWithInfo(name)
	if err != nil {
		return "", fileStamp{}, false, err
	}
	defer f.Close()
	stamp, ok := stampFromInfo(before)
	digest, err := s.hashFile(name, f)
	if err != nil {
		return "", fileStamp{}, false, err
	}
	if ok {
		// Re-stat the open fd after reading so a digest is never cached for an
		// inode whose metadata changed while it was being hashed.
		after, err := f.Stat()
		if err != nil || safeFile(after, private) != nil {
			ok = false
		} else if afterStamp, aok := stampFromInfo(after); !aok || afterStamp != stamp {
			ok = false
		}
	}
	return digest, stamp, ok, nil
}

// publicDigest verifies public/<key> is a safe regular file and returns its
// SHA-256 hex digest, reusing a cached digest only when the full fileStamp
// from Lstat matches.
func (s *store) publicDigest(key string) (string, error) {
	name := "public/" + key
	info, err := s.root.Lstat(name)
	if err != nil {
		if errors.Is(err, fs.ErrNotExist) {
			s.evictPublicDigest(key)
		}
		return "", err
	}
	if err := safeFile(info, false); err != nil {
		s.evictPublicDigest(key)
		return "", fmt.Errorf("unsafe file %s: %w", name, err)
	}
	if stamp, ok := stampFromInfo(info); ok {
		if digest, hit := s.cachedPublicDigest(key, stamp); hit {
			return digest, nil
		}
	}
	digest, fstamp, fok, err := s.digestWithStamp(name)
	if err != nil {
		s.evictPublicDigest(key)
		return "", err
	}
	if fok {
		s.storePublicDigest(key, fstamp, digest)
	} else {
		s.evictPublicDigest(key)
	}
	return digest, nil
}

func (s *store) syncDir(name string) error {
	f, err := s.root.Open(name)
	if err != nil {
		return err
	}
	defer f.Close()
	return f.Sync()
}

func (s *store) write(name string, data []byte) error {
	f, err := s.root.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	if err == nil {
		err = f.Sync()
	}
	return errors.Join(err, f.Close())
}

// Link is atomic create-if-absent. The completed, fsynced inode never becomes
// visible under its public key until this step; nothing writes it afterwards.
// Unlinking source after syncing dest finalizes dest's link count and ctime so
// the verified digest can be cached under its final fileStamp.
func (s *store) install(source, key, digest string, stagedStamp fileStamp, stagedOK bool) error {
	dest := "public/" + key
	if err := s.root.MkdirAll(path.Dir(dest), 0755); err != nil {
		return err
	}
	for dir := path.Dir(dest); dir != "."; dir = path.Dir(dir) {
		if err := s.safeDirectory(dir, false); err != nil {
			return err
		}
	}
	if err := s.root.Chmod(source, 0444); err != nil {
		return err
	}
	if err := s.root.Link(source, dest); err != nil {
		return err
	}
	// Persist every newly created parent, not just the leaf directory.
	for dir := path.Dir(dest); dir != "."; dir = path.Dir(dir) {
		if err := s.syncDir(dir); err != nil {
			return err
		}
	}
	if err := s.root.Remove(source); err != nil {
		return err
	}
	if stagedOK {
		if info, err := s.root.Lstat(dest); err == nil && safeFile(info, false) == nil {
			if destStamp, ok := stampFromInfo(info); ok && destStamp.sameStagedContent(stagedStamp) {
				s.storePublicDigest(key, destStamp, digest)
			}
		}
	}
	return nil
}

// Walk only our two public namespaces and reject links or unexpected entries.
// No process other than this service/operator may mutate the store directories.
func (s *store) objects() (map[string]time.Time, error) {
	objects, _, err := s.scanPublic()
	return objects, err
}

// Read bounded batches rather than fs.WalkDir's whole-directory allocation.
// maxObjects bounds every namespace entry, including the public root and dirs.
func (s *store) scanPublic() (map[string]time.Time, map[string]bool, error) {
	return s.scanPublicLimit(maxObjects)
}

func (s *store) scanPublicLimit(limit int) (map[string]time.Time, map[string]bool, error) {
	objects := map[string]time.Time{}
	directories := map[string]bool{}
	count := 1
	var walk func(string) error
	walk = func(dir string) error {
		if err := s.safeDirectory(dir, false); err != nil {
			return err
		}
		f, err := s.root.Open(dir)
		if err != nil {
			return err
		}
		defer f.Close()
		for {
			entries, err := f.ReadDir(128)
			if err != nil && !errors.Is(err, io.EOF) {
				return err
			}
			for _, entry := range entries {
				count++
				if count > limit {
					return fmt.Errorf("oversized public store")
				}
				name := path.Join(dir, entry.Name())
				key := strings.TrimPrefix(name, "public/")
				if entry.IsDir() {
					if !namespaceDirectory(key) {
						return fmt.Errorf("unexpected public directory %s", key)
					}
					directories[key] = true
					if err := walk(name); err != nil {
						return err
					}
					continue
				}
				if !artifactKey.MatchString(key) && !mappingKey.MatchString(key) {
					return fmt.Errorf("unexpected public entry %s", key)
				}
				info, err := entry.Info()
				if err != nil {
					return err
				}
				if err := safeFile(info, false); err != nil {
					return fmt.Errorf("unsafe public entry %s: %w", key, err)
				}
				objects[key] = info.ModTime()
			}
			if errors.Is(err, io.EOF) {
				return nil
			}
		}
	}
	err := walk("public")
	return objects, directories, err
}

func namespaceDirectory(key string) bool {
	for _, prefix := range []string{artifactPrefix, mappingPrefix} {
		if strings.HasPrefix(prefix, key+"/") {
			return true
		}
	}
	if strings.HasPrefix(key, mappingPrefix) {
		tc := strings.TrimPrefix(key, mappingPrefix)
		return toolchainID.MatchString(tc) && tc != "." && tc != ".."
	}
	return false
}

// Remove only known, empty directories, deepest first, after file deletion and
// under the same publication/GC lock. No namespace directory survives forever.
func (s *store) pruneDirectories(directories map[string]bool) error {
	names := make([]string, 0, len(directories))
	for name := range directories {
		names = append(names, "public/"+name)
	}
	sort.Slice(names, func(i, j int) bool { return len(names[i]) > len(names[j]) })
	for _, name := range names {
		f, err := s.root.Open(name)
		if err != nil {
			return err
		}
		entries, err := f.ReadDir(1)
		f.Close()
		if err != nil && !errors.Is(err, io.EOF) {
			return err
		}
		if len(entries) != 0 {
			continue
		}
		if err := s.root.Remove(name); err != nil {
			return err
		}
		if err := s.syncDir(path.Dir(name)); err != nil {
			return err
		}
	}
	return nil
}
