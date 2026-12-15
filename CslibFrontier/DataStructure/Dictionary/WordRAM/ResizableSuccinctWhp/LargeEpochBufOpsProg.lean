/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Lookup

/-!
# Large-Epoch Raw Buffer-Trie Lookup (`LargeEpochBufOpsProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built on
`LargeEpochAccessProg`. Provides the `pBase`-addressed unguarded buffer-trie lookup
`fastBufLookupRawProg` (mapping nonzero `role` to trie `1`), named `word_enc_structure` argument
and result records (`FastBufKeyArgs`, `FastBufLookupResult`), the `FastBufReadPre` safety
precondition, its read-only `Memory.FramedTriple` specification (`S = ∅`), and its parameter-free
`RealizesBounded .exact` certificate (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBufKeyArgs`,
  `FastBufLookupResult`: word-encoded argument and result records for `fastBufLookupRawProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBufReadPre`: Word-RAM safety
  precondition for `fastBufLookupRawProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupRawProg`: unguarded
  read-only buffer-trie lookup via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`, `S = ∅`,
  `¬ReadsWidth`), mapping nonzero `role` to trie `1`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupRawProg_framedTriple`,
  `realizesBounded_fastBufLookupRaw`: `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificates for `fastBufLookupRawProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: Argument and Result Records -/

/-- Three-word arguments `(pBase, role, rKey)` for `fastBufLookupRawProg`. -/
structure FastBufKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` selects trie `0`; any nonzero role selects trie `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `rKey < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)`. -/
  rKey : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufKeyArgs`. -/
word_enc_structure encFastBufKeyArgs : FastBufKeyArgs where
  pBase : wordWords, role : wordWords, rKey : wordWords

instance : WordEncoding FastBufKeyArgs := ⟨3, encFastBufKeyArgs⟩

/-- Three-word result `(hit, b, loc)` returned by `fastBufLookupRawProg`. -/
structure FastBufLookupResult where
  /-- Hit flag (`1` when active entry found, `0` otherwise). -/
  hit : ℕ
  /-- Stored bucket index `b` (`0` when `hit = 0`). -/
  b : ℕ
  /-- Stored bucket-local slot index `loc` (`0` when `hit = 0`). -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufLookupResult`. -/
word_enc_structure encFastBufLookupResult : FastBufLookupResult where
  hit : wordWords, b : wordWords, loc : wordWords

instance : WordEncoding FastBufLookupResult := ⟨3, encFastBufLookupResult⟩

/-! ## Section 2: Shared Unguarded Buffer-Trie Lookup (`fastBufLookupRawProg`) -/

/-- Word-RAM safety precondition for `fastBufLookupRawProg`. -/
@[expose] def FastBufReadPre (w : ℕ) (args : FastBufKeyArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn

/-- Unguarded read-only buffer-trie lookup via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`, `¬ReadsWidth`), mapping nonzero `role` to trie `1`. -/
def fastBufLookupRawProg (args : FastBufKeyArgs) : Memory.Prog FastBufLookupResult := do
  let rt ← loadTrieRtProg (args.pBase, args.role)
  let (hit, (b, loc)) ← bufLookupRtProg (rt, args.rKey)
  pure (⟨hit, b, loc⟩ : FastBufLookupResult)

/-- Read-only `Memory.FramedTriple` for `fastBufLookupRawProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`). -/
theorem fastBufLookupRawProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufLookupRawProg args) (2 * cTabWhp fl.c + 18) ∅ fun r t =>
      t = s₀ ∧ r = (bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey).elim ⟨0, 0, 0⟩
        fun p => ⟨1, p.1, p.2⟩ := by
  have hv := hr.1
  have hl := loadTrieRtProg_framedTriple (role := args.role) hr
  have hlu : Memory.FramedTriple w s₀ (bufLookupRtProg (fl.trieL.toBufRt args.role, args.rKey))
      (2 * cTabWhp fl.c + 8) ∅ fun r t =>
        t = s₀ ∧ r = (match bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey with
          | none => (0, (0, 0)) | some (b, loc) => (1, (b, loc))) :=
    bufLookupRtProg_framedTriple (rKey := args.rKey) (hv.trie_valid_w args.role)
      (trie_inFrontier hv args.role) hrep hvb
  unfold fastBufLookupRawProg
  rw [hp]
  refine Memory.Triple.mono
    (Memory.FramedTriple.bind_same (c₂ := 2 * cTabWhp fl.c + 8)
      (hl.mono le_rfl fun _ _ ⟨hrt, ht⟩ => ?_))
    (by omega)
    fun _ _ h => h
  rw [hrt, ht]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hlu.mono le_rfl fun res _ ⟨ht', hres⟩ => ?_)
  subst ht' hres
  rcases bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey with _ | ⟨b, loc⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufLookupRawProg`. -/
theorem realizesBounded_fastBufLookupRaw :
    RealizesBounded .exact fastBufLookupRawProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufReadPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbl := realizesBounded_bufLookupRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrep, hvb⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨hv.trie_valid_w role, tr, mapFn, hrep, hvb⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
