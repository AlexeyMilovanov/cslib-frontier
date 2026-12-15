/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.ClearExact
public import CslibFrontier.Computability.WordRAM.ArrayCompare
public import CslibFrontier.Computability.WordRAM.RecordTally
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits

/-!
# Native verification of a compressor exponent claim

A read-only stream names the counter address of each selected scalar. A fixed
program clears the private bank, counts each occurrence and compares the exact
dense exponent vector with the public claim. It preserves all other memory.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeClaim

open Cslib.WordRAM

/-- The three coordinate arrays used by the private claim check. -/
structure Layout where
  /-- Read-only stream of selected scalar addresses. -/
  entries : ℕ
  /-- Read-only dense claim in scalar number order. -/
  claim : ℕ
  /-- Writable private counter bank. -/
  counters : ℕ

/-- The inputs precede the counters, and the entire scratch endpoint fits a word. -/
structure Layout.Valid (L : Layout) (w length k : ℕ) : Prop where
  /-- End of the literal scalar stream. -/
  entries_before : L.entries + length ≤ L.counters
  /-- End of the read-only exponent claims. -/
  claim_before : L.claim + k ≤ L.counters
  /-- End of the private bank. -/
  end_fits : Fits w (L.counters + k)

-- Two addresses and two claims fit before the two counters in a three-bit window.
example : Layout.Valid ⟨0, 2, 4⟩ 3 2 2 :=
  ⟨by decide, by decide, by unfold Fits; decide⟩

private abbrev clearBank : Fin 4 → Fin 18 := Fin.castAdd 14
private abbrev tallyBank (i : Fin 6) : Fin 18 := Fin.natAdd 4 (Fin.castAdd 8 i)
private abbrev compareBank (i : Fin 8) : Fin 18 := Fin.natAdd 4 (Fin.natAdd 6 i)

/-- The compare stage returns the joint one-bit verdict. -/
abbrev verdict : Fin 18 := 13

/-- The fixed private program resets, increments and checks the selected counters. -/
def code : Code .exact 18 :=
  .seq (ClearExact.code.rename clearBank)
    (.seq (RecordTally.code.rename tallyBank) (ArrayCompare.code.rename compareBank))

/-- Put the array bases and the lengths into the three independent banks. -/
@[expose] def initial (L : Layout) (length k : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  ⟨fun j => Fin.addCases (ClearExact.input L.counters k mem).regs
    (Fin.addCases (RecordTally.initial L.entries length mem).regs
      (ArrayCompare.initial L.counters L.claim k mem).regs) j, mem⟩

/-- An injective numbering preserves the multiplicity of each scalar. -/
theorem exponent_numbered {α : Type*} [DecidableEq α] {u k : ℕ} (index : α → Fin k)
    (hinj : index.Injective) (labels : Fin u → α) (e : α) :
    exponent (index ∘ labels) (index e) = exponent labels e := by
  simp only [exponent, Function.comp_apply, hinj.eq_iff]

/-- Add the multiplicities of a numbered row to an existing bank. Only counters in
the row need room for their final value. All other memory is preserved. -/
theorem add_numbered_exec {w u k : ℕ} (entries counters : ℕ)
    (labels : Fin u → Fin k) (mem : ℕ → ℕ)
    (hSep : entries + u ≤ counters) (hEnd : Fits w (counters + k))
    (hRead : ∀ i : Fin u, mem (entries + i.val) = counters + (labels i).val)
    (hCap : ∀ i, Fits w (mem (counters + (labels i).val) + exponent labels (labels i))) :
    ∃ y, Exec w RecordTally.code (RecordTally.initial entries u mem) y (8 * u + 2) ∧
      (∀ j, y.mem (counters + j.val) = mem (counters + j.val) + exponent labels j) ∧
      ∀ a, a < counters ∨ counters + k ≤ a → y.mem a = mem a := by
  let x := RecordTally.initial entries u mem
  rcases u.eq_zero_or_pos with rfl | hu
  · refine ⟨x, .loop_exit (show ¬ (0 : ℕ) < 0 from lt_irrefl _), ?_, fun _ _ => rfl⟩
    intro j
    simp [x, RecordTally.initial, exponent]
  let addresses := List.ofFn fun i => counters + (labels i).val
  have len : addresses.length = u := List.length_ofFn
  have count (j : Fin k) : addresses.count (counters + j.val) = exponent labels j := by
    simp only [addresses, List.count_ofFn, Nat.add_left_cancel_iff, Fin.val_inj, exponent]
  have stream (i : ℕ) (hi : i < addresses.length) : x.mem (x.regs 0 + i) = addresses[i] := by
    change mem (entries + i) = _
    simpa only [addresses, List.getElem_ofFn] using hRead ⟨i, len ▸ hi⟩
  have atAddr {a : ℕ} (ha : a ∈ addresses) : ∃ i, counters + (labels i).val = a :=
    List.mem_ofFn.mp ha
  obtain ⟨y, run, counts, _⟩ := RecordTally.address_counts_exec w addresses x rfl rfl len.symm
    (by rw [len]; change Fits w (entries + u); fits) stream
    (fun a ha => by
      obtain ⟨i, rfl⟩ := atAddr ha
      rw [len]
      exact Or.inr (hSep.trans (Nat.le_add_right ..)))
    (fun a ha => by
      obtain ⟨i, rfl⟩ := atAddr ha
      rw [count]
      exact hCap i)
    (fun a ha => by obtain ⟨i, rfl⟩ := atAddr ha; fits) (by fits)
  refine ⟨y, by rwa [len] at run, fun j => by rw [counts, count]; rfl, ?_⟩
  intro a ha
  have outside : a ∉ addresses := by
    intro h
    obtain ⟨i, rfl⟩ := atAddr h
    omega
  rw [counts, List.count_eq_zero.mpr outside, Nat.add_zero]
  rfl

/-- Starting with arbitrary scratch words, clear and tally the selected scalar numbers.
The verdict is one precisely when the dense claim is their exponent vector. -/
theorem exec_selected {α : Type*} [DecidableEq α] {w u k : ℕ}
    (L : Layout) (index : α ≃ Fin k) (labels : Fin u → α) (mem : ℕ → ℕ)
    (valid : L.Valid w u k)
    (readLabels : ∀ i : Fin u, mem (L.entries + i.val) = L.counters + (index (labels i)).val) :
    ∃ y, ExecWithin w code (initial L u k mem) y (8 * u + 14 * k + 6) ∧
      (∀ e, y.mem (L.counters + (index e).val) = exponent labels e) ∧
      (∀ a, a < L.counters ∨ L.counters + k ≤ a → y.mem a = mem a) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ e, mem (L.claim + (index e).val) = exponent labels e) := by
  obtain ⟨he, hc, hf⟩ := valid
  let x := initial L u k mem
  have hx : x.comap clearBank = ClearExact.input L.counters k mem := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, initial, Data.comap_regs, clearBank, Fin.addCases_left]
  obtain ⟨z, hz, hzero⟩ := ClearExact.exec L.counters k mem hf
  let xz := z.extend clearBank x
  have hclear := Exec.rename (Fin.castAdd_injective 4 14) (hx.symm ▸ hz)
  have frame (a : ℕ) (ha : a < L.counters ∨ L.counters + k ≤ a) : z.mem a = mem a := by
    rw [hzero]
    exact clear_of_not_owns (show ¬(L.counters ≤ a ∧ a < L.counters + k) by omega)
  have reset (i : Fin k) : z.mem (L.counters + i.val) = 0 := by
    rw [hzero]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  obtain ⟨t, ht, htally, hframe⟩ := add_numbered_exec L.entries L.counters (index ∘ labels)
    z.mem he hf (fun i => (frame _ (Or.inl (by omega))).trans (readLabels i)) (fun i => by
      rw [reset, Nat.zero_add]
      exact (show Fits w u by fits).of_le (exponent_le ..))
  have hb : xz.comap tallyBank = RecordTally.initial L.entries u z.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne z x _
      (fun j => by fin_index [clearBank, tallyBank])]
    simp only [x, initial, tallyBank, Fin.addCases_right, Fin.addCases_left]
    rfl
  let xt := t.extend tallyBank xz
  have hn : tallyBank.Injective := (Fin.natAdd_injective 14 4).comp (Fin.castAdd_injective 6 8)
  have hrun := Exec.rename hn (hb.symm ▸ ht)
  have hbc : xt.comap compareBank = ArrayCompare.initial L.counters L.claim k t.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne t xz _
      (fun j => by fin_index [tallyBank, compareBank]),
      Data.extend_regs_of_forall_ne z x _ (fun j => by fin_index [clearBank, compareBank])]
    simp only [x, initial, compareBank, Fin.addCases_right]
    rfl
  have outside (a : ℕ) (ha : a < L.counters ∨ L.counters + k ≤ a) : t.mem a = mem a :=
    (hframe a ha).trans (frame a ha)
  have counts (e : α) : t.mem (L.counters + (index e).val) = exponent labels e := by
    rw [htally, reset, Nat.zero_add, exponent_numbered index index.injective]
  obtain ⟨c, run, preserved, small, correct⟩ := ArrayCompare.exec L.counters L.claim k t.mem hf
    (by fits)
  let y := c.extend compareBank xt
  have hq : compareBank.Injective := (Fin.natAdd_injective 14 4).comp (Fin.natAdd_injective 8 6)
  have last := ExecWithin.rename hq (hbc.symm ▸ run)
  have result : y.regs verdict = c.regs ArrayCompare.verdict :=
    Data.extend_regs_of_eq hq c xt _ _ rfl
  have ym : y.mem = t.mem := preserved
  refine ⟨y, (hclear.within.seq (hrun.within.seq last)).mono (by omega), ?_, ?_,
    result.symm ▸ small, ?_⟩
  · simpa only [ym] using counts
  · simpa only [ym] using outside
  have claim (e : α) : t.mem (L.claim + (index e).val) = mem (L.claim + (index e).val) :=
    outside _ (Or.inl (by omega))
  rw [result, correct]
  let P (i : Fin k) := t.mem (L.counters + i.val) = t.mem (L.claim + i.val)
  rw [← Fin.forall_iff (p := P), index.surjective.forall]
  exact forall_congr' fun e => by dsimp only [P]; rw [counts, claim, eq_comm]

end Cslib.Circuits.Frontier.SixPartyLayout.NativeClaim
