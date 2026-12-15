/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.AnonymousToken.KP800Layout
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# KP800 state encodings, domain separation, and VOLEitH wire layouts for VOLE-ACT and VOLE-IHAT

This module formalizes the `100`-byte (`800`-bit) `Keccak-p[800, 12]` (`KP800`) input encodings,
output splits, mutual domain separation, and FAEST-style VOLEitH (`Em128f`/`Em128s`) wire-size and
KOS-row layouts for VOLE-ACT and VOLE-IHAT, building on [VOLEACT2026], [VOLEIHAT2026], and
[VoleMole2026] with extensions aligned with `vole-mole-rs` beyond the pinned revisions
(`8869b725` for [VOLEACT2026]/[VOLEIHAT2026], `87af6871` for [VoleMole2026]):

* **ACT `Com` / `Tag`**: `actComState` reuses `Cslib.Crypto.AnonymousToken.comSlotState` at
  `kp800ComDefault` (`"rata\x00c0"`, `512` var / `288` fixed bits). `actTagState` formalizes
  four-argument proof-free-issuance `Tag(c, is_init, x, ctx_iss)` (`"rata\x00t0"`, `449` var /
  `351` fixed bits, `is_init` at bit `704`), extending the pinned two-argument `Tag(c, x)`
  (`tagState 0`); `actTagState_eq_tagState_iff` characterizes their exact `VERSION = 0` overlap.
* **IHAT `Com` / `Derive`**: `ihatComState` uses `"mous\x01c0"` (`384` var / `416` fixed bits,
  `45`-byte UOV target) and `ihatDeriveState` uses `"mous\x01d0"` (`272` var / `528` fixed bits,
  `24`-byte nullifier), adding the `2`-byte `show_index` field as an extension beyond the pinned
  [VOLEIHAT2026] and [VoleMole2026] revisions.
* **VOLEitH layouts and binary anchor selectors**: `VoleithWireLayout` parameterizes
  `FAEST-EM-128f`/`128s` proof sizes and KOS rows ([BaumEtAl2026FAEST], [VoleMole2026]) over
  `qsDegree` (the degree-`32` instantiations and binary selector sizing `anchorSelectorBits` /
  `anchorSelectorBytes` extend the pinned degree-`9` one-hot [VoleMole2026] revision).
  Ideal-permutation security bounds, `KP800` arithmetization, QuickSilver soundness, and
  end-to-end protocol proofs are outside this module (tracked under `#7068`).

## Main definitions

* `kp800PrefixEquiv`, `uovTargetOutputEquiv`, `ihatDeriveOutputEquiv`, `stateBit`,
  `ActComInput`, `actComState`, `actComValidSet`, `ActTagInput`, `actTagState`,
  `actTagValidSet`, `ihatDstCom`, `ihatDstDerive`, `IhatComInput`, `ihatComState`,
  `ihatComValidSet`, `IhatDeriveInput`, `ihatDeriveState`, `ihatDeriveValidSet`,
  `anchorSelectorBits`, `anchorSelectorBytes`, `VoleithWireLayout`

## Main results

* `actComState_injective`, `actTagState_injective`, `ihatComState_injective`,
  `ihatDeriveState_injective`: injectivity of the four `100`-byte input encodings.
* `card_actComValidSet`, `card_actTagValidSet`, `card_ihatComValidSet`,
  `card_ihatDeriveValidSet`: exact valid-set cardinalities (`2^512`, `2^449`, `2^384`, `2^272`).
* `actTagState_initBit`, `actTagState_eq_tagState_iff`: `is_init` bit placement and exact
  `VERSION = 0` overlap with `tagState 0`.
* `disjoint_actComValidSet_actTagValidSet`, `disjoint_ihatComValidSet_ihatDeriveValidSet`,
  `act_disjoint_ihat`: mutual domain separation across all four state families.
* `VoleithWireLayout.proofBytes_separate_sub_reuse`, `VoleithWireLayout.proofBytes_degree_overhead`,
  `VoleithWireLayout.em128fProofBytes_d32_lt_iff`,
  `VoleithWireLayout.em128sProofBytes_d32_lt_iff`,
  `VoleithWireLayout.kosRows_d32_lt_iff`: CRT-reuse cost, degree overhead, and exact degree-`32`
  vs. degree-`9` break-even thresholds.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleMoleLayout

open Cslib.Crypto Cslib.Crypto.AnonymousToken

/-! ### KP800 output splits and byte-level helpers -/

/-- Split a `100`-byte `KP800` output state at byte `k ≤ 100` into digest and tail. -/
@[expose] def kp800PrefixEquiv (k : ℕ) (hk : k ≤ 100) :
    FixedBytes 100 ≃ FixedBytes k × FixedBytes (100 - k) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hk).symm) (Equiv.refl Byte)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Byte)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (100 - k)) Byte))

/-- First projection of `kp800PrefixEquiv k hk` reads the leading `k` bytes. -/
@[simp, scoped grind =] theorem kp800PrefixEquiv_fst (k : ℕ) (hk : k ≤ 100) (s : FixedBytes 100)
    (i : Fin k) : (kp800PrefixEquiv k hk s).1 i = s ⟨i.val, by omega⟩ := rfl

/-- Second projection of `kp800PrefixEquiv k hk` reads the trailing `100 - k` bytes. -/
@[simp, scoped grind =] theorem kp800PrefixEquiv_snd (k : ℕ) (hk : k ≤ 100) (s : FixedBytes 100)
    (j : Fin (100 - k)) : (kp800PrefixEquiv k hk s).2 j = s ⟨k + j.val, by omega⟩ := rfl

/-- At `k = 32`, `kp800PrefixEquiv` coincides with
`Cslib.Crypto.AnonymousToken.kp800StateSplitEquiv`. -/
theorem kp800PrefixEquiv_32_eq : kp800PrefixEquiv 32 (by decide) = kp800StateSplitEquiv := by
  ext s i <;> rfl

/-- `KP800` output split for `45`-byte (`360`-bit) UOV targets (`ACT` `Tag` and `IHAT` `Com`). -/
@[expose] def uovTargetOutputEquiv : FixedBytes 100 ≃ FixedBytes 45 × FixedBytes 55 :=
  kp800PrefixEquiv 45 (by decide)

/-- `KP800` output split for `VOLE-IHAT` `Derive` (`24`-byte nullifier, `76`-byte tail). -/
@[expose] def ihatDeriveOutputEquiv : FixedBytes 100 ≃ FixedBytes 24 × FixedBytes 76 :=
  kp800PrefixEquiv 24 (by decide)

/-- Read little-endian bit `i : Fin 800` (`byte = i / 8`, `bit = i % 8`) of a `100`-byte state. -/
@[expose] def stateBit (s : FixedBytes 100) (i : Fin 800) : Bool :=
  (s ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8)

private lemma toList_length_eq {m : ℕ} (x y : FixedBytes m) : x.toList.length = y.toList.length :=
  (FixedBytes.length_toList x).trans (FixedBytes.length_toList y).symm

private lemma byte_of_toList {s : FixedBytes 100} {xs : List Byte} (h : s.toList = xs)
    {i : ℕ} (hi : i < 100) :
    s ⟨i, hi⟩ = xs[i]'(h ▸ (FixedBytes.length_toList s).symm ▸ hi) := by
  subst h
  simp only [FixedBytes.toList, List.getElem_ofFn]

private lemma dstByte_ofList {s : FixedBytes 100} {dst rest : List Byte}
    (h : s.toList = dst ++ rest) (i : Fin 7) (hdst : dst.length = 7) :
    s ⟨i.val, by omega⟩ = dst[i.val]'(by omega) := by
  rw [byte_of_toList h (by omega)]
  exact List.getElem_append_left (by omega)

private lemma peel_ihat3 {dst : List Byte} {k : ℕ}
    {a1 b1 a2 b2 : FixedBytes 16} {a3 b3 : FixedBytes k} {pad : List Byte}
    (h : dst ++ a1.toList ++ List.replicate 9 0 ++ a2.toList ++ a3.toList ++ pad =
      dst ++ b1.toList ++ List.replicate 9 0 ++ b2.toList ++ b3.toList ++ pad) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj (List.append_cancel_left h) (toList_length_eq a1 b1)
  obtain ⟨h2, h⟩ := List.append_inj (List.append_cancel_left h) (toList_length_eq a2 b2)
  exact ⟨List.ofFn_injective h1, List.ofFn_injective h2,
    List.ofFn_injective (List.append_inj h (toList_length_eq a3 b3)).1⟩

private lemma disjoint_of_byte_ne {S T : Finset (FixedBytes 100)} (i : Fin 100) {a b : Byte}
    (hab : a ≠ b) (hS : ∀ s ∈ S, s i = a) (hT : ∀ t ∈ T, t i = b) : Disjoint S T :=
  Finset.disjoint_left.mpr fun s hs ht => hab ((hS s hs).symm.trans (hT s ht))

private lemma byte_of_mem {α : Type*} {S : Finset (FixedBytes 100)} {f : α → FixedBytes 100}
    {i : Fin 100} {b : Byte} (hmem : ∀ s, s ∈ S ↔ ∃ a, f a = s) (hf : ∀ a, f a i = b) :
    ∀ s ∈ S, s i = b :=
  fun s hs => ((hmem s).mp hs).elim fun a h => h ▸ hf a

private lemma card_range_toFinset {α γ : Type*} [Fintype α] {f : α → γ}
    (hf : Function.Injective f) : (Set.finite_range f).toFinset.card = Fintype.card α := by
  have heq : (Set.finite_range f).toFinset = Finset.univ.map ⟨f, hf⟩ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
  rw [heq, Finset.card_map, Finset.card_univ]

/-! ### ACT (`"rata\x00..."`) KP800 state encodings -/

/-- Semantic `512`-bit (`64`-byte) input to `VOLE-ACT` `Com(nf, ctx_iss, t, r)`. -/
structure ActComInput where
  /-- `24`-byte nullifier `nf`. -/
  nf : FixedBytes 24
  /-- `16`-byte issuance context `ctx_iss`. -/
  ctxIss : FixedBytes 16
  /-- `8`-byte little-endian committed credit `t`. -/
  t : FixedBytes 8
  /-- `16`-byte secret commitment opening `r`. -/
  r : FixedBytes 16
  deriving DecidableEq, Inhabited

/-- `VOLE-ACT` `Com` state (`"rata\x00c0"`, `512` var / `288` fixed bits), via `comSlotState`. -/
@[expose] def actComState (inp : ActComInput) : FixedBytes 100 :=
  comSlotState kp800ComDefault (by decide) (by decide) inp.r inp.ctxIss inp.t inp.nf

/-- `actComState` is injective on `(nf, ctxIss, t, r)`. -/
theorem actComState_injective : Function.Injective actComState := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    comSlotState_inj kp800ComDefault (by decide) (by decide) _ _ _ _ _ _ _ _ h
  rfl

/-- Valid `VOLE-ACT` `Com` states (`|actComValidSet| = 2^512`), reusing `validComSlotStates`. -/
noncomputable abbrev actComValidSet : Finset (FixedBytes 100) :=
  validComSlotStates kp800ComDefault (by decide) (by decide)

/-- Membership characterization for `actComValidSet` in terms of `ActComInput`. -/
theorem mem_actComValidSet {s : FixedBytes 100} :
    s ∈ actComValidSet ↔ ∃ inp, actComState inp = s := by
  rw [mem_validComSlotStates]
  exact ⟨fun ⟨r, ctx, t, nf, h⟩ => ⟨⟨nf, ctx, t, r⟩, h⟩,
    fun ⟨inp, h⟩ => ⟨inp.r, inp.ctxIss, inp.t, inp.nf, h⟩⟩

/-- Exact cardinality `2^512` (`512` variable / `288` fixed bits) of `actComValidSet`. -/
theorem card_actComValidSet : actComValidSet.card = 2 ^ 512 :=
  (card_validComSlotStates kp800ComDefault (by decide) (by decide)).trans
    (congrArg (2 ^ ·) (by decide))

/-- Semantic `449`-bit input to four-argument `VOLE-ACT` `Tag(c, is_init, x, ctx_iss)` (extension
beyond the pinned two-argument `Tag(c, x)` in [VOLEACT2026] and [VoleMole2026]). -/
structure ActTagInput where
  /-- `32`-byte commitment `c`. -/
  c : FixedBytes 32
  /-- `1`-bit issuance flag (`true` for initial tokens, `false` for change tokens). -/
  isInit : Bool
  /-- `8`-byte little-endian credit delta (`t_init` at issuance, `refund` at spend). -/
  x : FixedBytes 8
  /-- `16`-byte issuance context `ctx_iss`. -/
  ctxIss : FixedBytes 16
  deriving DecidableEq, Inhabited

instance : Fintype ActTagInput :=
  Fintype.ofEquiv (FixedBytes 32 × Bool × FixedBytes 8 × FixedBytes 16)
    ⟨fun ⟨c, b, x, ctx⟩ => ⟨c, b, x, ctx⟩, fun a => (a.c, a.isInit, a.x, a.ctxIss), fun _ => rfl,
      fun _ => rfl⟩

/-- Four-argument `VOLE-ACT` `Tag` state (`"rata\x00t0"`, `449` var / `351` fixed bits). -/
@[expose] def actTagState (inp : ActTagInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (kp800DstTag 0 ++ List.replicate 25 0 ++ inp.c.toList ++ inp.x.toList ++
      inp.ctxIss.toList ++ [if inp.isInit then (1 : Byte) else 0] ++ List.replicate 11 0)
    (by simp only [kp800DstTag, kp800DstBytes, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil])

/-- Byte `88` of `actTagState` encodes `if inp.isInit then 1 else 0`. -/
theorem actTagState_byte88 (inp : ActTagInput) :
    actTagState inp ⟨88, by decide⟩ = if inp.isInit then 1 else 0 := by
  let pre := kp800DstTag 0 ++ List.replicate 25 0 ++ inp.c.toList ++ inp.x.toList ++
    inp.ctxIss.toList
  have hpre : pre.length = 88 := by
    simp only [pre, kp800DstTag, kp800DstBytes, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
  have hlist : (actTagState inp).toList =
      pre ++ ((if inp.isInit then (1 : Byte) else 0) :: List.replicate 11 0) := by
    rw [actTagState, FixedBytes.toList_ofListExact]
    simp only [pre, List.append_assoc, List.cons_append, List.nil_append]
  rw [byte_of_toList hlist (by decide), List.getElem_append_right (by omega)]
  simp only [hpre, Nat.sub_self, List.getElem_cons_zero]

/-- Bit `704 = 8 * 88` of `actTagState` equals `inp.isInit`; high bits `705..711` are `false`. -/
theorem actTagState_initBit (inp : ActTagInput) :
    stateBit (actTagState inp) ⟨704, by decide⟩ = inp.isInit ∧
    ∀ b : Fin 7, stateBit (actTagState inp) ⟨705 + b.val, by omega⟩ = false := by
  refine ⟨?_, fun b => ?_⟩
  · change (actTagState inp ⟨88, by decide⟩).val.testBit 0 = inp.isInit
    rw [actTagState_byte88]
    cases inp.isInit <;> decide
  · simp only [stateBit, show (705 + b.val) / 8 = 88 by omega,
      show (705 + b.val) % 8 = b.val + 1 by omega, actTagState_byte88]
    cases inp.isInit <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
      Nat.testBit_succ, show (1 : ℕ) / 2 = 0 from rfl, Nat.zero_testBit]

/-- `actTagState` is injective on all four fields `(c, isInit, x, ctxIss)`. -/
theorem actTagState_injective : Function.Injective actTagState := by
  rintro ⟨c₁, b₁, x₁, ctx₁⟩ ⟨c₂, b₂, x₂, ctx₂⟩ h
  have hlist := congrArg FixedBytes.toList h
  simp only [actTagState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  obtain ⟨hc, hlist⟩ := List.append_inj
    (List.append_cancel_left (List.append_cancel_left hlist)) (toList_length_eq c₁ c₂)
  obtain ⟨hx, hlist⟩ := List.append_inj hlist (toList_length_eq x₁ x₂)
  obtain ⟨hctx, hlist⟩ := List.append_inj hlist (toList_length_eq ctx₁ ctx₂)
  obtain ⟨rfl, rfl, rfl⟩ : c₁ = c₂ ∧ x₁ = x₂ ∧ ctx₁ = ctx₂ :=
    ⟨List.ofFn_injective hc, List.ofFn_injective hx, List.ofFn_injective hctx⟩
  have hflag : (if b₁ then (1 : Byte) else 0) = if b₂ then 1 else 0 := (List.cons.inj hlist).1
  cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hflag (by decide)

/-- Valid `100`-byte four-argument `VOLE-ACT` `Tag` input states (`|actTagValidSet| = 2^449`). -/
noncomputable def actTagValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range actTagState).toFinset

/-- Membership characterization for `actTagValidSet`. -/
@[simp, scoped grind =] theorem mem_actTagValidSet {s : FixedBytes 100} :
    s ∈ actTagValidSet ↔ ∃ inp, actTagState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^449` (`449` variable / `351` fixed bits) of `actTagValidSet`. -/
theorem card_actTagValidSet : actTagValidSet.card = 2 ^ 449 := by
  rw [actTagValidSet, card_range_toFinset actTagState_injective, Fintype.ofEquiv_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, FixedBytes.card, FixedBytes.card,
    FixedBytes.card, Fintype.card_bool, ← pow_add, ← pow_succ', ← pow_add]

/-- Initial and change `actTagState` blocks differ at byte `88` (bit `704`). -/
theorem actTagState_init_ne_change (c₁ c₂ : FixedBytes 32) (x₁ x₂ : FixedBytes 8)
    (ctx₁ ctx₂ : FixedBytes 16) :
    actTagState ⟨c₁, true, x₁, ctx₁⟩ ≠ actTagState ⟨c₂, false, x₂, ctx₂⟩ :=
  fun h => absurd (show (1 : Byte) = 0 from
    (actTagState_byte88 _).symm.trans
      ((congrFun h ⟨88, by decide⟩).trans (actTagState_byte88 _))) (by decide)

/-- Exact `VERSION = 0` overlap: `actTagState inp = tagState 0 c x` iff `c` and `x` match,
`isInit = false`, and `ctxIss = 0`. -/
theorem actTagState_eq_tagState_iff (inp : ActTagInput) (c : FixedBytes 32) (x : FixedBytes 8) :
    actTagState inp = tagState 0 (L := 8) (by decide) c x ↔
      inp.c = c ∧ inp.isInit = false ∧ inp.x = x ∧ inp.ctxIss = fun _ => 0 := by
  have hoverlap : actTagState ⟨c, false, x, fun _ => 0⟩ = tagState 0 (L := 8) (by decide) c x :=
    List.ofFn_injective <| by
      change (actTagState ⟨c, false, x, fun _ => 0⟩).toList =
        (tagState 0 (L := 8) (by decide) c x).toList
      rw [actTagState, tagState, FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact]
      simp only [tagBytes, FixedBytes.toList, List.ofFn_const, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc]
      rfl
  rcases inp with ⟨c', b', x', ctx'⟩
  exact ⟨fun h => by
    simpa only [ActTagInput.mk.injEq] using actTagState_injective (h.trans hoverlap.symm), by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hoverlap⟩

/-! ### IHAT (`"mous\x01..."`) KP800 state encodings -/

/-- `7`-byte `VOLE-IHAT` commitment DST `"mous\x01c0"` ([VoleMole2026]). -/
@[expose] def ihatDstCom : List Byte := [0x6d, 0x6f, 0x75, 0x73, 0x01, 0x63, 0x30]

/-- `7`-byte `VOLE-IHAT` nullifier-derivation DST `"mous\x01d0"` ([VoleMole2026]). -/
@[expose] def ihatDstDerive : List Byte := [0x6d, 0x6f, 0x75, 0x73, 0x01, 0x64, 0x30]

/-- Semantic `384`-bit (`48`-byte) input to `VOLE-IHAT` `Com(nf_key, ctx_iss, r)`. -/
structure IhatComInput where
  /-- `16`-byte secret nullifier key `nf_key`. -/
  nfKey : FixedBytes 16
  /-- `16`-byte issuance context `ctx_iss`. -/
  ctxIss : FixedBytes 16
  /-- `16`-byte secret commitment opening `r`. -/
  r : FixedBytes 16
  deriving DecidableEq, Inhabited

instance : Fintype IhatComInput := Fintype.ofEquiv (FixedBytes 16 × FixedBytes 16 × FixedBytes 16)
  ⟨fun ⟨nk, ctx, r⟩ => ⟨nk, ctx, r⟩, fun a => (a.nfKey, a.ctxIss, a.r), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-IHAT` `Com` state (`"mous\x01c0"`, `384` var / `416` fixed bits). -/
@[expose] def ihatComState (inp : IhatComInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (ihatDstCom ++ inp.r.toList ++ List.replicate 9 0 ++ inp.ctxIss.toList ++
      inp.nfKey.toList ++ List.replicate 36 0)
    (by simp only [ihatDstCom, FixedBytes.length_toList, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil])

/-- `ihatComState` is injective on `(nfKey, ctxIss, r)`. -/
theorem ihatComState_injective : Function.Injective ihatComState := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := peel_ihat3 (by
    simpa only [ihatComState, FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h)
  rfl

/-- Valid `100`-byte `VOLE-IHAT` `Com` input states (`|ihatComValidSet| = 2^384`). -/
noncomputable def ihatComValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range ihatComState).toFinset

/-- Membership characterization for `ihatComValidSet`. -/
@[simp, scoped grind =] theorem mem_ihatComValidSet {s : FixedBytes 100} :
    s ∈ ihatComValidSet ↔ ∃ inp, ihatComState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^384` (`384` variable / `416` fixed bits) of `ihatComValidSet`. -/
theorem card_ihatComValidSet : ihatComValidSet.card = 2 ^ 384 := by
  rw [ihatComValidSet, card_range_toFinset ihatComState_injective, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, FixedBytes.card, ← pow_add]

/-- Semantic `272`-bit (`34`-byte) input to `VOLE-IHAT` `Derive(nf_key, ctx_red, show_index)`
(the `show_index` field extends the pinned [VOLEIHAT2026] and [VoleMole2026] revisions). -/
structure IhatDeriveInput where
  /-- `16`-byte secret nullifier key `nf_key`. -/
  nfKey : FixedBytes 16
  /-- `16`-byte redemption context `ctx_red`. -/
  ctxRed : FixedBytes 16
  /-- `2`-byte little-endian multishow index `show_index`. -/
  showIndex : FixedBytes 2
  deriving DecidableEq, Inhabited

instance : Fintype IhatDeriveInput := Fintype.ofEquiv (FixedBytes 16 × FixedBytes 16 × FixedBytes 2)
  ⟨fun ⟨nk, ctx, idx⟩ => ⟨nk, ctx, idx⟩, fun a => (a.nfKey, a.ctxRed, a.showIndex),
    fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-IHAT` `Derive` state (`"mous\x01d0"`, `272` var / `528` fixed bits). -/
@[expose] def ihatDeriveState (inp : IhatDeriveInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (ihatDstDerive ++ inp.nfKey.toList ++ List.replicate 9 0 ++ inp.ctxRed.toList ++
      inp.showIndex.toList ++ List.replicate 50 0)
    (by simp only [ihatDstDerive, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil])

/-- `ihatDeriveState` is injective on `(nfKey, ctxRed, showIndex)`. -/
theorem ihatDeriveState_injective : Function.Injective ihatDeriveState := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := peel_ihat3 (by
    simpa only [ihatDeriveState, FixedBytes.toList_ofListExact] using congrArg FixedBytes.toList h)
  rfl

/-- Valid `100`-byte `VOLE-IHAT` `Derive` input states (`|ihatDeriveValidSet| = 2^272`). -/
noncomputable def ihatDeriveValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range ihatDeriveState).toFinset

/-- Membership characterization for `ihatDeriveValidSet`. -/
@[simp, scoped grind =] theorem mem_ihatDeriveValidSet {s : FixedBytes 100} :
    s ∈ ihatDeriveValidSet ↔ ∃ inp, ihatDeriveState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^272` (`272` variable / `528` fixed bits) of `ihatDeriveValidSet`. -/
theorem card_ihatDeriveValidSet : ihatDeriveValidSet.card = 2 ^ 272 := by
  rw [ihatDeriveValidSet, card_range_toFinset ihatDeriveState_injective, Fintype.ofEquiv_card]
  simp only [Fintype.card_prod, FixedBytes.card, ← pow_add]

/-! ### Mutual domain separation across all four state families -/

private lemma actComState_dst (inp : ActComInput) (i : Fin 7) :
    actComState inp ⟨i.val, by omega⟩ = (kp800DstCom 0)[i.val]'i.isLt :=
  dstByte_ofList (by
    refine (FixedBytes.toList_ofListExact _ _).trans ?_
    dsimp only [comSlotBytes, kp800ComDefault]
    simp only [List.append_assoc]
    rfl) i rfl

private lemma actTagState_dst (inp : ActTagInput) (i : Fin 7) :
    actTagState inp ⟨i.val, by omega⟩ = (kp800DstTag 0)[i.val]'i.isLt :=
  dstByte_ofList (by
    simp only [actTagState, FixedBytes.toList_ofListExact, List.append_assoc]
    rfl) i rfl

private lemma ihatComState_dst (inp : IhatComInput) (i : Fin 7) :
    ihatComState inp ⟨i.val, by omega⟩ = ihatDstCom[i.val]'i.isLt :=
  dstByte_ofList (by
    simp only [ihatComState, FixedBytes.toList_ofListExact, List.append_assoc]
    rfl) i rfl

private lemma ihatDeriveState_dst (inp : IhatDeriveInput) (i : Fin 7) :
    ihatDeriveState inp ⟨i.val, by omega⟩ = ihatDstDerive[i.val]'i.isLt :=
  dstByte_ofList (by
    simp only [ihatDeriveState, FixedBytes.toList_ofListExact, List.append_assoc]
    rfl) i rfl

/-- Every `VOLE-ACT` `Com` block differs from every four-argument `ACT` `Tag` block at byte 5. -/
theorem actComState_ne_actTagState (ci : ActComInput) (ti : ActTagInput) :
    actComState ci ≠ actTagState ti :=
  fun h => absurd ((actComState_dst ci ⟨5, by decide⟩).symm.trans
    ((congrFun h ⟨5, by decide⟩).trans (actTagState_dst ti ⟨5, by decide⟩))) (by decide)

/-- `actComValidSet` and `actTagValidSet` are disjoint inside `FixedBytes 100`. -/
theorem disjoint_actComValidSet_actTagValidSet : Disjoint actComValidSet actTagValidSet :=
  disjoint_of_byte_ne ⟨5, by decide⟩ (by decide : (0x63 : Byte) ≠ 0x74)
    (byte_of_mem (fun _ => mem_actComValidSet) (actComState_dst · ⟨5, by decide⟩))
    (byte_of_mem (fun _ => mem_actTagValidSet) (actTagState_dst · ⟨5, by decide⟩))

/-- Every `VOLE-IHAT` `Com` block differs from every `VOLE-IHAT` `Derive` block at byte 5. -/
theorem ihatComState_ne_ihatDeriveState (ci : IhatComInput) (di : IhatDeriveInput) :
    ihatComState ci ≠ ihatDeriveState di :=
  fun h => absurd ((ihatComState_dst ci ⟨5, by decide⟩).symm.trans
    ((congrFun h ⟨5, by decide⟩).trans (ihatDeriveState_dst di ⟨5, by decide⟩))) (by decide)

/-- `ihatComValidSet` and `ihatDeriveValidSet` are disjoint inside `FixedBytes 100`. -/
theorem disjoint_ihatComValidSet_ihatDeriveValidSet :
    Disjoint ihatComValidSet ihatDeriveValidSet :=
  disjoint_of_byte_ne ⟨5, by decide⟩ (by decide : (0x63 : Byte) ≠ 0x64)
    (byte_of_mem (fun _ => mem_ihatComValidSet) (ihatComState_dst · ⟨5, by decide⟩))
    (byte_of_mem (fun _ => mem_ihatDeriveValidSet) (ihatDeriveState_dst · ⟨5, by decide⟩))

/-- Cross-protocol separation: `"rata"` ACT states are disjoint from `"mous"` IHAT states. -/
theorem act_disjoint_ihat :
    Disjoint (actComValidSet ∪ actTagValidSet) (ihatComValidSet ∪ ihatDeriveValidSet) :=
  disjoint_of_byte_ne ⟨0, by decide⟩ (by decide : (0x72 : Byte) ≠ 0x6d)
    (fun s hs => (Finset.mem_union.mp hs).elim
      (byte_of_mem (fun _ => mem_actComValidSet) (actComState_dst · ⟨0, by decide⟩) s)
      (byte_of_mem (fun _ => mem_actTagValidSet) (actTagState_dst · ⟨0, by decide⟩) s))
    (fun s hs => (Finset.mem_union.mp hs).elim
      (byte_of_mem (fun _ => mem_ihatComValidSet) (ihatComState_dst · ⟨0, by decide⟩) s)
      (byte_of_mem (fun _ => mem_ihatDeriveValidSet) (ihatDeriveState_dst · ⟨0, by decide⟩) s))

/-! ### Parametric VOLEitH wire layouts and KOS rows -/

/-- Binary anchor-selector bit length `⌈log₂ n⌉` for an anchor set of size `n` (extension beyond
the one-hot selector in pinned [VoleMole2026]). -/
abbrev anchorSelectorBits (n : ℕ) : ℕ := Nat.clog 2 n

/-- Byte length `⌈⌈log₂ n⌉ / 8⌉` of the binary anchor selector. -/
@[expose] def anchorSelectorBytes (n : ℕ) : ℕ := (anchorSelectorBits n + 7) / 8

/-- Binary anchor-selector byte length never exceeds the one-hot byte length `⌈n / 8⌉`. -/
theorem anchorSelectorBytes_le_oneHot (n : ℕ) : anchorSelectorBytes n ≤ (n + 7) / 8 :=
  Nat.div_le_div_right (Nat.add_le_add_right
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le) 7)

/-- Parametric VOLEitH proof-layout configuration at the `128`-bit CRT level (`312` CRT gates =
`39` B per mask, `4` KOS masks, `64` B VOLE-check proof; [BaumEtAl2026FAEST], [VoleMole2026]). -/
structure VoleithWireLayout where
  /-- Length of the circuit witness in bytes. -/
  witnessBytes : ℕ
  /-- Maximum QuickSilver constraint degree `d` (`2 ≤ d ≤ 61`). -/
  qsDegree : ℕ
  /-- Whether the first `16` witness bytes (`128` bits) are reused as CRT gate-label rows. -/
  reuseCrt : Bool := true
  deriving DecidableEq

namespace VoleithWireLayout

/-- Parameter validity: `2 ≤ qsDegree ≤ 61` (so `5 ≤ nMask ≤ 64` fits in a `64`-bit gate-hash
word) and `16 ≤ witnessBytes` whenever the first `16` witness bytes supply the CRT label rows. -/
@[expose] def Valid (L : VoleithWireLayout) : Prop :=
  2 ≤ L.qsDegree ∧ L.qsDegree ≤ 61 ∧ (L.reuseCrt = true → 16 ≤ L.witnessBytes)

instance (L : VoleithWireLayout) : Decidable L.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Number of CRT VOLE masks `n_mask = (qsDegree - 1) + 4`. -/
@[expose] def nMask (L : VoleithWireLayout) : ℕ := (L.qsDegree - 1) + 4

/-- Corrected VOLE byte count `corr_bytes = witnessBytes + (if reuseCrt then 0 else 16)`. -/
@[expose] def corrBytes (L : VoleithWireLayout) : ℕ := L.witnessBytes + if L.reuseCrt then 0 else 16

/-- Number of rows hashed by the KOS consistency check (`8 * corrBytes + (qsDegree - 1)`). -/
@[expose] def kosRows (L : VoleithWireLayout) : ℕ := 8 * L.corrBytes + (L.qsDegree - 1)

/-- Exact VOLEitH proof size in bytes for tree count `tau` and BAVC opening budget `tOpen`. -/
@[expose] def proofBytes (L : VoleithWireLayout) (tau tOpen : ℕ) : ℕ :=
  L.corrBytes * (tau - 1) + L.nMask * 39 + 64 + L.witnessBytes + (L.qsDegree - 1) * 16 +
    (tau * 32 + tOpen * 16) + 16 + 16 + 4

/-- Exact `FAEST-EM-128f` (`τ = 17`, `T_OPEN = 105`) proof size in bytes. -/
@[expose] def em128fProofBytes (L : VoleithWireLayout) : ℕ := L.proofBytes 17 105

/-- Exact `FAEST-EM-128s` (`τ = 11`, `T_OPEN = 103`) proof size in bytes. -/
@[expose] def em128sProofBytes (L : VoleithWireLayout) : ℕ := L.proofBytes 11 103

/-- Every valid layout satisfies `1 ≤ qsDegree`. -/
theorem Valid.one_le_qsDegree {L : VoleithWireLayout} (h : L.Valid) : 1 ≤ L.qsDegree :=
  Nat.le_trans (by decide) h.1

/-- Every valid layout has `5 ≤ nMask ≤ 64` (fitting in a `64`-bit gate-hash word). -/
theorem Valid.nMask_bounds {L : VoleithWireLayout} (h : L.Valid) : 5 ≤ L.nMask ∧ L.nMask ≤ 64 := by
  obtain ⟨h2, h61, _⟩ := h
  simp only [nMask]
  omega

/-- Every valid layout provides at least `16` corrected bytes (`128` bits) for CRT label rows. -/
theorem Valid.sixteen_le_corrBytes {L : VoleithWireLayout} (h : L.Valid) : 16 ≤ L.corrBytes := by
  obtain ⟨_, _, h16⟩ := h
  cases hreuse : L.reuseCrt
  · simp only [corrBytes, hreuse, Bool.false_eq_true, ↓reduceIte]
    omega
  · simpa only [corrBytes, hreuse, ↓reduceIte, add_zero] using h16 hreuse

/-- For `tau ≥ 1`, disabling CRT reuse adds `16 * (tau - 1)` proof bytes (`256` B / `160` B). -/
theorem proofBytes_separate_sub_reuse (w d tau tOpen : ℕ) (htau : 1 ≤ tau) :
    (VoleithWireLayout.mk w d false).proofBytes tau tOpen =
      (VoleithWireLayout.mk w d true).proofBytes tau tOpen + 16 * (tau - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' htau
  simp only [proofBytes, corrBytes, nMask, Bool.false_eq_true, ↓reduceIte, add_zero,
    Nat.add_sub_cancel]
  ring

/-- Raising degree from `d₁` to `d₂` (`1 ≤ d₁ ≤ d₂`) adds `55 * (d₂ - d₁)` proof bytes. -/
theorem proofBytes_degree_overhead (w d₁ d₂ tau tOpen : ℕ) (reuse : Bool)
    (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    (VoleithWireLayout.mk w d₂ reuse).proofBytes tau tOpen =
      (VoleithWireLayout.mk w d₁ reuse).proofBytes tau tOpen + 55 * (d₂ - d₁) := by
  simp only [proofBytes, corrBytes, nMask]
  omega

/-- Exact `Em128f` break-even threshold for degree `32` vs. degree `9`: `wNew + 75 ≤ wOld`. -/
theorem em128fProofBytes_d32_lt_iff (wOld wNew : ℕ) (reuse : Bool) :
    (VoleithWireLayout.mk wNew 32 reuse).em128fProofBytes <
      (VoleithWireLayout.mk wOld 9 reuse).em128fProofBytes ↔ wNew + 75 ≤ wOld := by
  simp only [em128fProofBytes, proofBytes, corrBytes, nMask]
  cases reuse <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> omega

/-- Exact `Em128s` break-even threshold for degree `32` vs. degree `9`: `wNew + 116 ≤ wOld`. -/
theorem em128sProofBytes_d32_lt_iff (wOld wNew : ℕ) (reuse : Bool) :
    (VoleithWireLayout.mk wNew 32 reuse).em128sProofBytes <
      (VoleithWireLayout.mk wOld 9 reuse).em128sProofBytes ↔ wNew + 116 ≤ wOld := by
  simp only [em128sProofBytes, proofBytes, corrBytes, nMask]
  cases reuse <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> omega

/-- Exact KOS-row break-even threshold for degree `32` vs. degree `9`: `wNew + 3 ≤ wOld`. -/
theorem kosRows_d32_lt_iff (wOld wNew : ℕ) (reuse : Bool) :
    (VoleithWireLayout.mk wNew 32 reuse).kosRows <
      (VoleithWireLayout.mk wOld 9 reuse).kosRows ↔ wNew + 3 ≤ wOld := by
  simp only [kosRows, corrBytes]
  cases reuse <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> omega

end VoleithWireLayout

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let z (n : ℕ) : FixedBytes n := fun _ => 0
    let c0 := actComState ⟨z 24, z 16, z 8, z 16⟩
    let t1 := actTagState ⟨z 32, true, z 8, z 16⟩
    let ic := ihatComState ⟨z 16, z 16, z 16⟩
    c0 ⟨0, by decide⟩ = 0x72 ∧ c0 ⟨5, by decide⟩ = 0x63 ∧ t1 ⟨5, by decide⟩ = 0x74 ∧
    t1 ⟨88, by decide⟩ = 1 ∧ actTagState ⟨z 32, false, z 8, z 16⟩ ⟨88, by decide⟩ = 0 ∧
    ic ⟨0, by decide⟩ = 0x6d ∧ ic ⟨5, by decide⟩ = 0x63 ∧
    ihatDeriveState ⟨z 16, z 16, z 2⟩ ⟨5, by decide⟩ = 0x64 ∧
    actTagState ⟨z 32, false, z 8, fun _ => 1⟩ ≠ tagState 0 (L := 8) (by decide) (z 32) (z 8) :=
  ⟨actComState_dst _ ⟨0, by decide⟩, actComState_dst _ ⟨5, by decide⟩,
    actTagState_dst _ ⟨5, by decide⟩, actTagState_byte88 _, actTagState_byte88 _,
    ihatComState_dst _ ⟨0, by decide⟩, ihatComState_dst _ ⟨5, by decide⟩,
    ihatDeriveState_dst _ ⟨5, by decide⟩, fun h => by
      obtain ⟨_, _, _, hctx⟩ := (actTagState_eq_tagState_iff _ _ _).mp h
      exact absurd (congrFun hctx ⟨0, by decide⟩) (by decide)⟩

private example :
    let f w d r := (VoleithWireLayout.mk w d r).em128fProofBytes
    let s w d r := (VoleithWireLayout.mk w d r).em128sProofBytes
    let v w d r := (VoleithWireLayout.mk w d r).Valid
    let k w d r := (VoleithWireLayout.mk w d r).kosRows
    let a := anchorSelectorBytes
    f 240 9 true = 7000 ∧ f 140 32 true = 6565 ∧ f 847 9 true = 17319 ∧ f 848 9 true = 17336 ∧
    f 848 9 false = 17592 ∧ f 532 32 true = 13229 ∧ f 533 32 true = 13246 ∧ f 232 9 true = 6864 ∧
    f 132 32 true = 6429 ∧ f (553 + (64 + 7) / 8 + 1) 9 true = 12474 ∧
    f (353 + a 64) 32 true = 10203 ∧ f (353 + a 257) 32 true = 10220 ∧ s 847 9 true = 12013 ∧
    s 848 9 true = 12024 ∧ s 532 32 true = 9813 ∧ s 533 32 true = 9824 ∧ s 532 32 false = 9973 ∧
    v 532 32 true ∧ ¬ v 15 32 true ∧ ¬ v 100 1 true ∧ ¬ v 100 62 true ∧ v 15 32 false ∧
    ¬ (f 26 32 true < f 100 9 true) ∧ f 25 32 true < f 100 9 true ∧
    ¬ (s 85 32 true < s 200 9 true) ∧ s 84 32 true < s 200 9 true ∧
    ¬ (k 98 32 true < k 100 9 true) ∧ k 97 32 true < k 100 9 true ∧
    anchorSelectorBits 1 = 0 ∧ anchorSelectorBits 64 = 6 ∧ anchorSelectorBits 65 = 7 ∧
    a 64 = 1 ∧ a 257 = 2 := by
  decide

private example : anchorSelectorBits (2 ^ 30) = 30 ∧ anchorSelectorBytes (2 ^ 30) = 4 := by
  have h30 : anchorSelectorBits (2 ^ 30) = 30 := Nat.clog_pow 2 30 (by decide)
  exact ⟨h30, by rw [anchorSelectorBytes, h30]⟩

end Cslib.Crypto.AnonymousToken.VoleMoleLayout
