// Copyright (c) 2026 Samuel Schlesinger. Released under the Apache 2.0 license.

//go:build linux

package main

import (
	"archive/tar"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func multiArtifactBundle(tb testing.TB, revision string, artifacts map[string][]byte, include map[string]bool) []byte {
	tb.Helper()
	keys := make([]string, 0, len(artifacts))
	for k := range artifacts {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var mappingBuf bytes.Buffer
	mappingBuf.WriteString("\"2026-03-17\"\n")
	m := inventory{1, revision, testToolchain, make(map[string]string, len(keys)+1)}
	for i, key := range keys {
		base := path.Base(key)
		fmt.Fprintf(&mappingBuf, "[\"%016x\",\"%s.ltar\"]\n", i+1, strings.TrimSuffix(base, ".art"))
		sum := sha256.Sum256(artifacts[key])
		m.Files[key] = hex.EncodeToString(sum[:])
	}
	mappingData := mappingBuf.Bytes()
	mapSum := sha256.Sum256(mappingData)
	m.Files[m.mapping()] = hex.EncodeToString(mapSum[:])

	meta, err := json.Marshal(m)
	if err != nil {
		tb.Fatal(err)
	}
	var out bytes.Buffer
	tw := tar.NewWriter(&out)
	writeEntry := func(name string, data []byte) {
		if err := tw.WriteHeader(&tar.Header{
			Name:     name,
			Size:     int64(len(data)),
			Mode:     0600,
			Typeflag: tar.TypeReg,
			Format:   tar.FormatUSTAR,
		}); err != nil {
			tb.Fatal(err)
		}
		if _, err := tw.Write(data); err != nil {
			tb.Fatal(err)
		}
	}
	writeEntry("publication.json", meta)
	for _, key := range keys {
		if include == nil || include[key] {
			writeEntry(key, artifacts[key])
		}
	}
	writeEntry(m.mapping(), mappingData)
	if err := tw.Close(); err != nil {
		tb.Fatal(err)
	}
	return out.Bytes()
}

func cacheLen(s *store) int {
	s.digestMu.Lock()
	defer s.digestMu.Unlock()
	return len(s.digests)
}

func cacheHas(s *store, key string) bool {
	s.digestMu.Lock()
	defer s.digestMu.Unlock()
	_, ok := s.digests[key]
	return ok
}

func trackHashes(s *store) (public, staging *atomic.Int64) {
	public = &atomic.Int64{}
	staging = &atomic.Int64{}
	s.onHash = func(name string) {
		if strings.HasPrefix(name, "public/") {
			public.Add(1)
		} else if strings.HasPrefix(name, "staging/") {
			staging.Add(1)
		}
	}
	return public, staging
}

func TestDigestCacheReusesInstalledAndProbedDigests(t *testing.T) {
	s := testStore(t)
	pubHashes, stageHashes := trackHashes(s)

	artifacts := map[string][]byte{
		gcArtifact(1): []byte("artifact-one"),
		gcArtifact(2): []byte("artifact-two"),
		gcArtifact(3): []byte("artifact-three"),
		gcArtifact(4): []byte("artifact-four"),
	}
	rev1 := fmt.Sprintf("%040x", 1)
	if w := testPut(s, rev1, multiArtifactBundle(t, rev1, artifacts, nil)); w.Code != 201 {
		t.Fatalf("rev1 publish: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 0 || stageHashes.Load() != 5 {
		t.Fatalf("unexpected initial hashes: public=%d staging=%d", pubHashes.Load(), stageHashes.Load())
	}
	if got := cacheLen(s); got != 5 {
		t.Fatalf("installed files not cached: got %d entries, want 5", got)
	}

	// Probing and committing a second revision with identical artifacts must
	// reuse the cached digests recorded at install time with zero public re-hashes.
	rev2 := fmt.Sprintf("%040x", 2)
	rev2Partial := multiArtifactBundle(t, rev2, artifacts, map[string]bool{})
	pubHashes.Store(0)
	stageHashes.Store(0)
	probe := incrementalRequest(s, rev2, probeMediaType, rev2Partial)
	if probe.Code != 200 || !strings.Contains(probe.Body.String(), `"missing":[]`) {
		t.Fatalf("rev2 probe: %d %s", probe.Code, probe.Body)
	}
	if pubHashes.Load() != 0 {
		t.Fatalf("probe re-hashed %d newly installed public files, want 0", pubHashes.Load())
	}
	if w := incrementalRequest(s, rev2, deltaMediaType, rev2Partial); w.Code != 201 {
		t.Fatalf("rev2 delta: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 0 {
		t.Fatalf("delta commit re-hashed %d public files, want 0", pubHashes.Load())
	}
	if got := cacheLen(s); got != 6 {
		t.Fatalf("cache size after rev2: got %d, want 6", got)
	}

	// Simulate a daemon restart (empty digest cache): the first probe hashes
	// each retained artifact once, and the following delta commit hashes zero.
	reopened, err := openStore(s.root.Name())
	if err != nil {
		t.Fatal(err)
	}
	defer reopened.root.Close()
	pubHashes, stageHashes = trackHashes(reopened)

	rev3 := fmt.Sprintf("%040x", 3)
	rev3Partial := multiArtifactBundle(t, rev3, artifacts, map[string]bool{})
	if w := incrementalRequest(reopened, rev3, probeMediaType, rev3Partial); w.Code != 200 {
		t.Fatalf("cold rev3 probe: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 4 {
		t.Fatalf("cold probe hashed %d public files, want 4", pubHashes.Load())
	}
	pubHashes.Store(0)
	stageHashes.Store(0)
	if w := incrementalRequest(reopened, rev3, deltaMediaType, rev3Partial); w.Code != 201 {
		t.Fatalf("rev3 delta after probe: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 0 || stageHashes.Load() != 1 {
		t.Fatalf("delta after probe hashes: public=%d staging=%d, want 0/1", pubHashes.Load(), stageHashes.Load())
	}

	// Adding one new artifact via delta caches it immediately so the next probe
	// still performs zero public re-hashes.
	artifacts[gcArtifact(5)] = []byte("artifact-five")
	rev4 := fmt.Sprintf("%040x", 4)
	rev4Probe := multiArtifactBundle(t, rev4, artifacts, map[string]bool{})
	pubHashes.Store(0)
	probe = incrementalRequest(reopened, rev4, probeMediaType, rev4Probe)
	var resp struct {
		Missing []string `json:"missing"`
	}
	if probe.Code != 200 || json.Unmarshal(probe.Body.Bytes(), &resp) != nil || len(resp.Missing) != 1 || resp.Missing[0] != gcArtifact(5) {
		t.Fatalf("rev4 probe: %d %s", probe.Code, probe.Body)
	}
	if pubHashes.Load() != 0 {
		t.Fatalf("rev4 probe re-hashed %d public files, want 0", pubHashes.Load())
	}
	rev4Delta := multiArtifactBundle(t, rev4, artifacts, map[string]bool{gcArtifact(5): true})
	if w := incrementalRequest(reopened, rev4, deltaMediaType, rev4Delta); w.Code != 201 {
		t.Fatalf("rev4 delta: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 0 {
		t.Fatalf("rev4 delta re-hashed %d public files, want 0", pubHashes.Load())
	}

	rev5 := fmt.Sprintf("%040x", 5)
	rev5Probe := multiArtifactBundle(t, rev5, artifacts, map[string]bool{})
	if w := incrementalRequest(reopened, rev5, probeMediaType, rev5Probe); w.Code != 200 || !strings.Contains(w.Body.String(), `"missing":[]`) {
		t.Fatalf("rev5 probe: %d %s", w.Code, w.Body)
	}
	if pubHashes.Load() != 0 {
		t.Fatalf("rev5 probe re-hashed %d public files (including newly installed), want 0", pubHashes.Load())
	}
}

func TestDigestCacheInvalidatesOnDiskMutations(t *testing.T) {
	const original = "original"
	const tampered = "tampered" // exact same length (8 bytes) as original
	rev2 := strings.Repeat("2", 40)

	setup := func(t *testing.T) (*store, string, *atomic.Int64) {
		t.Helper()
		s := testStore(t)
		if w := testPut(s, testRevision, testBundle(t, testRevision, []byte(original), nil)); w.Code != 201 {
			t.Fatalf("seed publish: %d %s", w.Code, w.Body)
		}
		if !cacheHas(s, testArtifact) {
			t.Fatal("seed artifact not cached after install")
		}
		pubHashes, _ := trackHashes(s)
		return s, filepath.Join(s.root.Name(), "public", filepath.FromSlash(testArtifact)), pubHashes
	}

	t.Run("modify-in-place-same-size", func(t *testing.T) {
		s, full, pubHashes := setup(t)
		// Shift mtime back before priming cache so the subsequent in-place write
		// deterministically advances mtime even on coarse-tick filesystems.
		old := time.Now().Add(-10 * time.Second).Truncate(time.Second)
		if err := os.Chtimes(full, old, old); err != nil {
			t.Fatal(err)
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, probeMediaType, partial); w.Code != 200 {
			t.Fatalf("warm probe: %d %s", w.Code, w.Body)
		}
		pubHashes.Store(0)

		if err := os.Chmod(full, 0644); err != nil {
			t.Fatal(err)
		}
		f, err := os.OpenFile(full, os.O_WRONLY, 0)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := f.Write([]byte(tampered)); err != nil {
			f.Close()
			t.Fatal(err)
		}
		if err := f.Close(); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(full, 0444); err != nil {
			t.Fatal(err)
		}

		if w := incrementalRequest(s, rev2, probeMediaType, partial); w.Code != 409 {
			t.Fatalf("probe accepted modified file: %d %s", w.Code, w.Body)
		}
		if pubHashes.Load() != 1 {
			t.Fatalf("modified file was not re-hashed: count=%d", pubHashes.Load())
		}
		if w := incrementalRequest(s, rev2, deltaMediaType, partial); w.Code != 409 {
			t.Fatalf("delta accepted modified file: %d %s", w.Code, w.Body)
		}
		gcMustExist(t, s, (inventory{Revision: rev2, Toolchain: testToolchain}).mapping(), false)
	})

	t.Run("truncate", func(t *testing.T) {
		s, full, pubHashes := setup(t)
		if err := os.Chmod(full, 0644); err != nil {
			t.Fatal(err)
		}
		if err := os.Truncate(full, 3); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(full, 0444); err != nil {
			t.Fatal(err)
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, probeMediaType, partial); w.Code != 409 {
			t.Fatalf("probe accepted truncated file: %d %s", w.Code, w.Body)
		}
		if pubHashes.Load() != 1 {
			t.Fatalf("truncated file was not re-hashed: count=%d", pubHashes.Load())
		}
		if w := incrementalRequest(s, rev2, deltaMediaType, partial); w.Code != 409 {
			t.Fatalf("delta accepted truncated file: %d %s", w.Code, w.Body)
		}
	})

	t.Run("replace-inode-with-forged-mtime", func(t *testing.T) {
		s, full, pubHashes := setup(t)
		origInfo, err := os.Lstat(full)
		if err != nil {
			t.Fatal(err)
		}
		replacement := filepath.Join(filepath.Dir(full), "replacement.tmp")
		if err := os.WriteFile(replacement, []byte(tampered), 0444); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(replacement, origInfo.ModTime(), origInfo.ModTime()); err != nil {
			t.Fatal(err)
		}
		if err := os.Rename(replacement, full); err != nil {
			t.Fatal(err)
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, probeMediaType, partial); w.Code != 409 {
			t.Fatalf("probe accepted replaced inode: %d %s", w.Code, w.Body)
		}
		if pubHashes.Load() != 1 {
			t.Fatalf("replaced inode was not re-hashed: count=%d", pubHashes.Load())
		}
		if w := incrementalRequest(s, rev2, deltaMediaType, partial); w.Code != 409 {
			t.Fatalf("delta accepted replaced inode: %d %s", w.Code, w.Body)
		}
	})

	t.Run("chmod-unsafe", func(t *testing.T) {
		s, _, pubHashes := setup(t)
		if err := s.root.Chmod("public/"+testArtifact, 0664); err != nil {
			t.Fatal(err)
		}
		if _, err := s.publicDigest(testArtifact); err == nil || !strings.Contains(err.Error(), "unsafe file") {
			t.Fatalf("expected unsafe file error, got %v", err)
		}
		if pubHashes.Load() != 0 {
			t.Fatalf("unsafe file should fail before hashing: count=%d", pubHashes.Load())
		}
		if cacheHas(s, testArtifact) {
			t.Fatal("unsafe file entry was not evicted from cache")
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, probeMediaType, partial); w.Code != 400 {
			t.Fatalf("probe accepted group-writable file: %d %s", w.Code, w.Body)
		}
	})

	t.Run("chmod-safe-rehashes", func(t *testing.T) {
		s, _, pubHashes := setup(t)
		if err := s.root.Chmod("public/"+testArtifact, 0400); err != nil {
			t.Fatal(err)
		}
		wantSum := sha256.Sum256([]byte(original))
		want := hex.EncodeToString(wantSum[:])
		got, err := s.publicDigest(testArtifact)
		if err != nil || got != want {
			t.Fatalf("publicDigest after safe chmod: got %q err %v", got, err)
		}
		if pubHashes.Load() != 1 {
			t.Fatalf("mode/ctime change should miss cache once: count=%d", pubHashes.Load())
		}
		got, err = s.publicDigest(testArtifact)
		if err != nil || got != want || pubHashes.Load() != 1 {
			t.Fatalf("second publicDigest should hit updated cache: got %q err %v hashes=%d", got, err, pubHashes.Load())
		}
	})

	t.Run("replace-with-symlink", func(t *testing.T) {
		s, full, pubHashes := setup(t)
		target := filepath.Join(t.TempDir(), "target")
		if err := os.WriteFile(target, []byte(original), 0444); err != nil {
			t.Fatal(err)
		}
		if err := os.Remove(full); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(target, full); err != nil {
			t.Fatal(err)
		}
		if _, err := s.publicDigest(testArtifact); err == nil || !strings.Contains(err.Error(), "unsafe file") {
			t.Fatalf("symlink accepted by publicDigest: %v", err)
		}
		if pubHashes.Load() != 0 || cacheHas(s, testArtifact) {
			t.Fatalf("symlink should not hash or stay cached: hashes=%d cached=%t", pubHashes.Load(), cacheHas(s, testArtifact))
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, deltaMediaType, partial); w.Code != 400 {
			t.Fatalf("delta accepted symlink: %d %s", w.Code, w.Body)
		}
	})

	t.Run("delete", func(t *testing.T) {
		s, full, pubHashes := setup(t)
		if err := os.Remove(full); err != nil {
			t.Fatal(err)
		}
		if _, err := s.publicDigest(testArtifact); !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("deleted file returned %v, want ErrNotExist", err)
		}
		if pubHashes.Load() != 0 || cacheHas(s, testArtifact) {
			t.Fatalf("deleted file should not hash or stay cached: hashes=%d cached=%t", pubHashes.Load(), cacheHas(s, testArtifact))
		}
		partial := testBundle(t, rev2, []byte(original), mappingOnly)
		if w := incrementalRequest(s, rev2, deltaMediaType, partial); w.Code != 412 {
			t.Fatalf("delta accepted deleted file: %d %s", w.Code, w.Body)
		}
		gcMustExist(t, s, (inventory{Revision: rev2, Toolchain: testToolchain}).mapping(), false)
	})

	t.Run("modified-during-hash-not-cached", func(t *testing.T) {
		s, _, _ := setup(t)
		s.evictPublicDigest(testArtifact)
		var count atomic.Int64
		s.onHash = func(name string) {
			if name == "public/"+testArtifact {
				n := count.Add(1)
				if n == 1 {
					// Mutate metadata while hashing to exercise the post-hash f.Stat check.
					if err := s.root.Chmod(name, 0400); err != nil {
						t.Errorf("chmod during hash: %v", err)
					}
				}
			}
		}
		if _, err := s.publicDigest(testArtifact); err != nil {
			t.Fatal(err)
		}
		if cacheHas(s, testArtifact) {
			t.Fatal("cached digest despite mid-read metadata change")
		}
		if _, err := s.publicDigest(testArtifact); err != nil {
			t.Fatal(err)
		}
		if count.Load() != 2 || !cacheHas(s, testArtifact) {
			t.Fatalf("expected second call to re-hash and cache: count=%d cached=%t", count.Load(), cacheHas(s, testArtifact))
		}
	})
}

func TestDigestCacheEvictsOnGCAndPrunesExternallyDeleted(t *testing.T) {
	s, dir, now := gcStore(t)
	art1, art2, art3 := gcArtifact(1), gcArtifact(2), gcArtifact(3)
	rev1 := fmt.Sprintf("%040x", 1)
	rev2 := fmt.Sprintf("%040x", 2)
	rev3 := fmt.Sprintf("%040x", 3)

	if w := testPut(s, rev1, multiArtifactBundle(t, rev1, map[string][]byte{art1: []byte("one")}, nil)); w.Code != 201 {
		t.Fatalf("rev1: %d %s", w.Code, w.Body)
	}
	if w := testPut(s, rev2, multiArtifactBundle(t, rev2, map[string][]byte{art2: []byte("two")}, nil)); w.Code != 201 {
		t.Fatalf("rev2: %d %s", w.Code, w.Body)
	}
	map1 := (inventory{Revision: rev1, Toolchain: testToolchain}).mapping()
	map2 := (inventory{Revision: rev2, Toolchain: testToolchain}).mapping()
	old := now.Add(-3 * gcDay)
	if err := os.Chtimes(filepath.Join(dir, "public", filepath.FromSlash(map1)), old, old); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(filepath.Join(dir, "public", filepath.FromSlash(map2)), now, now); err != nil {
		t.Fatal(err)
	}

	// In-process GC evicts deleted entries from s.digests while keeping live ones.
	report, err := s.collect(2*gcDay, true, 0)
	if err != nil || len(report.ExpiredMappings) != 1 || len(report.DeleteArtifacts) != 1 {
		t.Fatalf("gc1: %+v %v", report, err)
	}
	if cacheHas(s, map1) || cacheHas(s, art1) {
		t.Fatal("in-process GC left deleted entries in digest cache")
	}
	if !cacheHas(s, map2) || !cacheHas(s, art2) {
		t.Fatal("in-process GC evicted live entries from digest cache")
	}

	// Simulate an external `cache-origin gc` process deleting rev2 after rev3 lands.
	if w := testPut(s, rev3, multiArtifactBundle(t, rev3, map[string][]byte{art3: []byte("three")}, nil)); w.Code != 201 {
		t.Fatalf("rev3: %d %s", w.Code, w.Body)
	}
	map3 := (inventory{Revision: rev3, Toolchain: testToolchain}).mapping()
	if err := os.Chtimes(filepath.Join(dir, "public", filepath.FromSlash(map2)), old, old); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(filepath.Join(dir, "public", filepath.FromSlash(map3)), now, now); err != nil {
		t.Fatal(err)
	}

	externalGC, err := openStore(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer externalGC.root.Close()
	externalGC.now = func() time.Time { return now }
	if _, err := externalGC.collect(2*gcDay, true, 0); err != nil {
		t.Fatal(err)
	}
	// Long-lived serve store still holds rev2 keys until its next receive().
	if !cacheHas(s, art2) || !cacheHas(s, map2) {
		t.Fatal("expected stale entries before next receive")
	}
	rev4 := fmt.Sprintf("%040x", 4)
	probe := multiArtifactBundle(t, rev4, map[string][]byte{art3: []byte("three")}, map[string]bool{})
	if w := incrementalRequest(s, rev4, probeMediaType, probe); w.Code != 200 {
		t.Fatalf("rev4 probe: %d %s", w.Code, w.Body)
	}
	if cacheHas(s, art2) || cacheHas(s, map2) {
		t.Fatal("receive did not prune externally deleted entries from digest cache")
	}
	if got := cacheLen(s); got != 2 || !cacheHas(s, art3) || !cacheHas(s, map3) {
		t.Fatalf("unexpected cache contents after prune: len=%d art3=%t map3=%t", got, cacheHas(s, art3), cacheHas(s, map3))
	}
}

func TestDigestCacheConcurrentAccess(t *testing.T) {
	s := testStore(t)
	artifacts := map[string][]byte{}
	for i := range 16 {
		artifacts[gcArtifact(i+1)] = fmt.Appendf(nil, "payload-%d", i)
	}
	if w := testPut(s, testRevision, multiArtifactBundle(t, testRevision, artifacts, nil)); w.Code != 201 {
		t.Fatalf("%d %s", w.Code, w.Body)
	}
	objects, err := s.objects()
	if err != nil {
		t.Fatal(err)
	}
	var wg sync.WaitGroup
	for g := range 8 {
		wg.Go(func() {
			for iter := range 25 {
				key := gcArtifact((g+iter)%16 + 1)
				if _, err := s.publicDigest(key); err != nil {
					t.Errorf("publicDigest(%s): %v", key, err)
				}
				if iter%5 == 0 {
					s.evictPublicDigest(key)
				}
				if iter%7 == 0 {
					s.pruneDigestCache(objects)
				}
			}
		})
	}
	wg.Wait()
}

func seedPublicArtifacts(b *testing.B, s *store, artifacts map[string][]byte) {
	b.Helper()
	if err := s.root.MkdirAll("public/"+artifactPrefix, 0755); err != nil {
		b.Fatal(err)
	}
	for key, data := range artifacts {
		f, err := s.root.OpenFile("public/"+key, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0444)
		if err != nil {
			b.Fatal(err)
		}
		if _, err := f.Write(data); err != nil {
			f.Close()
			b.Fatal(err)
		}
		if err := f.Close(); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkPublicDigest1000Files(b *testing.B) {
	dir := b.TempDir()
	s, err := openStore(dir)
	if err != nil {
		b.Fatal(err)
	}
	defer s.root.Close()

	const numFiles = 1000
	const payloadSize = 16 << 10 // 16 KiB per artifact (~16 MiB total)
	artifacts := make(map[string][]byte, numFiles)
	keys := make([]string, 0, numFiles)
	for i := range numFiles {
		key := gcArtifact(i + 1)
		artifacts[key] = bytes.Repeat([]byte{byte(i), byte(i >> 8), 0x5a, 0xa5}, payloadSize/4)
		keys = append(keys, key)
	}
	seedPublicArtifacts(b, s, artifacts)

	b.Run("cold_rehash", func(b *testing.B) {
		for b.Loop() {
			s.digestMu.Lock()
			clear(s.digests)
			s.digestMu.Unlock()
			for _, key := range keys {
				if _, err := s.publicDigest(key); err != nil {
					b.Fatal(err)
				}
			}
		}
	})

	b.Run("warm_cached", func(b *testing.B) {
		for _, key := range keys {
			if _, err := s.publicDigest(key); err != nil {
				b.Fatal(err)
			}
		}
		for b.Loop() {
			for _, key := range keys {
				if _, err := s.publicDigest(key); err != nil {
					b.Fatal(err)
				}
			}
		}
	})
}

func BenchmarkIncrementalProbeAndDelta1000Files(b *testing.B) {
	dir := b.TempDir()
	s, err := openStore(dir)
	if err != nil {
		b.Fatal(err)
	}
	defer s.root.Close()

	const numFiles = 1000
	const payloadSize = 16 << 10 // 16 KiB per artifact (~16 MiB total)
	artifacts := make(map[string][]byte, numFiles)
	for i := range numFiles {
		artifacts[gcArtifact(i+1)] = bytes.Repeat([]byte{byte(i), byte(i >> 8), 0x3c, 0xc3}, payloadSize/4)
	}
	seedPublicArtifacts(b, s, artifacts)
	rev2 := strings.Repeat("2", 40)
	partial := multiArtifactBundle(b, rev2, artifacts, map[string]bool{})
	if _, err := s.receive(bytes.NewReader(partial), rev2, deltaMediaType); err != nil {
		b.Fatal(err)
	}

	b.Run("uncached_probe_and_delta", func(b *testing.B) {
		for b.Loop() {
			s.digestMu.Lock()
			clear(s.digests)
			s.digestMu.Unlock()
			if _, err := s.receive(bytes.NewReader(partial), rev2, probeMediaType); err != nil {
				b.Fatal(err)
			}
			s.digestMu.Lock()
			clear(s.digests)
			s.digestMu.Unlock()
			if _, err := s.receive(bytes.NewReader(partial), rev2, deltaMediaType); err != nil {
				b.Fatal(err)
			}
		}
	})

	b.Run("cached_probe_and_delta", func(b *testing.B) {
		for b.Loop() {
			if _, err := s.receive(bytes.NewReader(partial), rev2, probeMediaType); err != nil {
				b.Fatal(err)
			}
			if _, err := s.receive(bytes.NewReader(partial), rev2, deltaMediaType); err != nil {
				b.Fatal(err)
			}
		}
	})
}
