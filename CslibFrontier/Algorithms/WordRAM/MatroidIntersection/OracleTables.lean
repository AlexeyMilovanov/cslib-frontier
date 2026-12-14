/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Candidate
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Record
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.FinCases

/-!
# Enumerating exchange queries and writing their accepted records

The control bank contains the six candidate-buffer registers (base, removed and added index,
zero, one, and address scratch), followed by the ground-set size, output cursor and Boolean
oracle result. A caller supplies actual RAM code for each independence test. Each routine may
use separate scratch beyond the caller's memory prefix.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

/-- The candidate-installation routine uses the first six registers of the table builder. -/
@[expose] def tableCandidateRegs {r : ℕ} (g : Fin 9 ↪ Fin r) : Fin 6 ↪ Fin r :=
  (Fin.castAddEmb 3).trans g

/-- Run an independence program against the buffered set. It may freely use RAM above the
specified caller prefix and registers outside its control bank. The answer is a Boolean word
in register 8. The independent execution budget counts only this supplied program. -/
structure IndepRoutine {r : ℕ} (g : Fin 9 ↪ Fin r) (w limit budget : ℕ) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r) : Prop where
  /-- Each represented input has a bounded run with the right answer and caller frame. -/
  run (S : Finset (Fin b.length)) (d : Data r) : d.Bounded w → d.regs (g 0) = b.base →
    b.Realizes d.mem (membership S) →
    ∃ z t, Exec w ask d z t ∧ t ≤ budget ∧ z.regs (g 8) = (indep S).toNat ∧
      (∀ i : Fin 9, i ≠ 5 → i ≠ 8 → z.regs (g i) = d.regs (g i)) ∧
      ∀ a < limit, z.mem a = d.mem a

local notation "emitFields" => fun {r k : ℕ} [NeZero k] (out one : Fin r)
  (fields : Fin k → Fin r) =>
    Code.seq (storeCursor out one fields) (Code.op (Op.bin BinOp.add out out one))

local notation "appendAccepted" => fun {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool) =>
  Code.branch (Cond.eq (g 8) (g 3)) (Code.op (Op.copy (g 7) (g 7)))
    (cond exchange (emitFields (g 7) (g 4) ![g 1, g 2]) (emitFields (g 7) (g 4) ![g 2]))

/-- Install, call, restore, then append an accepted record. The output uses the original vertex
indices for both matroids, as required by the sparse exchange-table layout. -/
@[expose] def queryAndAppend {r : ℕ} (g : Fin 9 ↪ Fin r) (exchange : Bool)
    (ask : Code .standard r) : Code .standard r :=
  .seq (withCandidate (tableCandidateRegs g) exchange ask) (appendAccepted g exchange)

/-- The raw words emitted for an accepted endpoint or exchange. A rejected query emits none. -/
@[expose] def acceptedRecord {n : ℕ} (x : Option (Fin n)) (y : Fin n) (yes : Bool) : List ℕ :=
  if yes then x.elim [y.val] (fun i => [i.val, y.val]) else []

private theorem emitFields_exec {w r k : ℕ} [NeZero k] (out one : Fin r) (fields : Fin k → Fin r)
    (d : Data r) (hne : one ≠ out) (hfields : ∀ i, fields i ≠ out) (ho : d.regs one = 1)
    (hw : Fits w (d.regs out + k)) :
    ∃ z, Exec w (emitFields out one fields) d z (2 * k) ∧ z.regs out = d.regs out + k ∧
      Block.HoldsList (d.regs out) (List.ofFn fun i => d.regs (fields i)) z.mem ∧
      (∀ i ≠ out, z.regs i = d.regs i) ∧
      ∀ a, a < d.regs out ∨ d.regs out + k ≤ a → z.mem a = d.mem a := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨u, he, hm, hc, hf⟩ :=
    storeCursor_exec (w := w) out one fields d hne hfields ho (by fits)
  have hadd : u.regs out + u.regs one = d.regs out + k := by rw [hc, hf _ hne, ho]; omega
  have inc := Exec.bin (x := u) (d := out) (f := .add) (hadd ▸ hw)
  refine ⟨_, (by omega : 2 * k - 1 + 1 = 2 * k) ▸ he.seq inc, ?_, ?_, ?_, ?_⟩
  · exact (Data.set_regs_self ..).trans hadd
  · intro i
    have hi : i.val < k := by simpa using i.isLt
    simpa [Block.read, hm] using
      writeWords_add_fin d.mem (d.regs out) (fun j => d.regs (fields j)) ⟨i.val, hi⟩
  · exact fun i hi => (Function.update_of_ne hi _ _).trans (hf i hi)
  · intro a ha
    exact (congrFun hm a).trans (writeWords_of_not_owns (by
      change ¬(d.regs out ≤ a ∧ a < d.regs out + k)
      omega))

private theorem append_exec {w r n : ℕ} (g : Fin 9 ↪ Fin r) (x : Option (Fin n)) (y : Fin n)
    (yes : Bool) (d : Data r) (hx : ∀ i ∈ x, d.regs (g 1) = i.val)
    (hy : d.regs (g 2) = y.val) (hz : d.regs (g 3) = 0) (ho : d.regs (g 4) = 1)
    (ha : d.regs (g 8) = yes.toNat)
    (hw : Fits w (d.regs (g 7) + (acceptedRecord x y yes).length)) :
    ∃ z t, Exec w (appendAccepted g x.isSome) d z t ∧ t ≤ 6 ∧
      z.regs (g 7) = d.regs (g 7) + (acceptedRecord x y yes).length ∧
      Block.HoldsList (d.regs (g 7)) (acceptedRecord x y yes) z.mem ∧
      (∀ i : Fin 9, i ≠ 7 → z.regs (g i) = d.regs (g i)) ∧
      ∀ a, a < d.regs (g 7) ∨ d.regs (g 7) + (acceptedRecord x y yes).length ≤ a →
        z.mem a = d.mem a := by
  have ne {i j : Fin 9} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  cases yes with
  | false =>
    have hc : (Cond.eq (g 8) (g 3)).Holds d := ha.trans hz.symm
    refine ⟨d.set (g 7) (d.regs (g 7)), 2, ?_, by decide, ?_, ?_, ?_, ?_⟩
    · exact Exec.branch_pos hc (Exec.copy (x := d) (d := g 7) (s := g 7))
    · simp [acceptedRecord]
    · exact Block.holdsList_nil _ _
    · exact fun i hi => Function.update_of_ne (ne hi) _ _
    · exact fun _ _ => rfl
  | true =>
    have hco : ¬(Cond.eq (g 8) (g 3)).Holds d := by
      change d.regs (g 8) ≠ d.regs (g 3)
      rw [ha, hz]
      decide
    have one_ne := ne (by decide : (4 : Fin 9) ≠ 7)
    cases x with
    | none =>
      obtain ⟨z, he, hc, hwds, hf, hm⟩ := emitFields_exec (g 7) (g 4) ![g 2] d one_ne
        (fun i => by fin_cases i; exact ne (by decide)) ho hw
      refine ⟨z, 4, Exec.branch_neg hco he, by decide, hc, ?_, fun i hi => hf _ (ne hi), hm⟩
      simpa [List.ofFn_succ, hy, acceptedRecord] using hwds
    | some i =>
      have hr := hx i (by simp)
      obtain ⟨z, he, hc, hwds, hf, hm⟩ := emitFields_exec (g 7) (g 4) ![g 1, g 2] d one_ne
        (fun j => by fin_cases j <;> exact ne (by decide)) ho hw
      refine ⟨z, 6, Exec.branch_neg hco he, by decide, hc, ?_, fun j hj => hf _ (ne hj), hm⟩
      simpa [List.ofFn_succ, hr, hy, acceptedRecord] using hwds

/-- Execute one callback at its installed candidate and append the record when accepted. The
instruction bound adds ten host instructions for an insertion or fourteen for an exchange to
the callback budget. The emitted words are the only possible changes below the scratch boundary. -/
theorem queryAndAppend_exec {w r limit budget : ℕ} (g : Fin 9 ↪ Fin r) (b : Block)
    (indep : Finset (Fin b.length) → Bool) (ask : Code .standard r)
    (hask : IndepRoutine g w limit budget b indep ask)
    (I : Finset (Fin b.length)) (x : Option (Fin b.length)) (y : Fin b.length) (d : Data r)
    (hb : d.Bounded w) (hp : Positioned (tableCandidateRegs g) b x y d)
    (hm : b.Realizes d.mem (membership I))
    (hx : ∀ i ∈ x, i ∈ I) (hy : y ∉ I) (hsep : b.base + b.length ≤ d.regs (g 7))
    (hw : Fits w limit)
    (hcap : d.regs (g 7) + (acceptedRecord x y (indep (exchangeCandidate I y x))).length ≤ limit) :
    let words := acceptedRecord x y (indep (exchangeCandidate I y x))
    ∃ z, ExecWithin w (queryAndAppend g x.isSome ask) d z
      (budget + (if x.isSome then 14 else 10)) ∧
      z.regs (g 7) = d.regs (g 7) + words.length ∧
      Block.HoldsList (d.regs (g 7)) words z.mem ∧
      b.Realizes z.mem (membership I) ∧
      (∀ j : Fin 9, j ≠ 5 → j ≠ 7 → j ≠ 8 → z.regs (g j) = d.regs (g j)) ∧
      ∀ j < limit, j < d.regs (g 7) ∨ d.regs (g 7) + words.length ≤ j → z.mem j = d.mem j := by
  intro words
  have hin (i : Fin b.length) : b.base + i.val < limit := by omega
  obtain ⟨a, hab, pa, ham, har, haf, hcall⟩ :=
    withCandidate_exec (w := w) ask I hp (fun i => by fits [hin i]) hm hx hy
  obtain ⟨z, oracle, hq, hbudget, hbit, hqr, hqm⟩ :=
    hask.run (exchangeCandidate I y x) a (hab hb) pa.base ham
  have pr {i : Fin 9} (hi : i ≠ 5) : a.regs (g i) = d.regs (g i) :=
    har _ (g.injective.ne hi)
  have pz : Positioned (tableCandidateRegs g) b x y z :=
    ⟨(hqr 0 (by decide) (by decide)).trans pa.base,
      fun i hi => (hqr 1 (by decide) (by decide)).trans (pa.removed i hi),
      (hqr 2 (by decide) (by decide)).trans pa.added,
      (hqr 3 (by decide) (by decide)).trans pa.zero, (hqr 4 (by decide) (by decide)).trans pa.one⟩
  have zm : b.Realizes z.mem (fun i => if i ∈ exchangeCandidate I y x then 1 else 0) := fun i =>
    (hqm _ (hin i)).trans (ham i)
  obtain ⟨m, hmrun, hbits, hregs, hmem⟩ := hcall z oracle hq pz zm
  have mregs {i : Fin 9} (h₅ : i ≠ 5) (h₈ : i ≠ 8) : m.regs (g i) = d.regs (g i) :=
    (hregs _ (g.injective.ne h₅)).trans ((hqr _ h₅ h₈).trans (pr h₅))
  have mout := mregs (i := 7) (by decide) (by decide)
  have mresult := (hregs (g 8) (g.injective.ne (by decide))).trans hbit
  have mframe (j : ℕ) (hj : j < limit) : m.mem j = d.mem j := by
    by_cases own : b.Owns j
    · obtain ⟨lo, hi⟩ := own
      let i : Fin b.length := ⟨j - b.base, by omega⟩
      have hji : b.base + i.val = j := by dsimp [i]; omega
      have he := (hbits i).trans (hm i).symm
      simpa [Block.read, hji] using he
    · exact (hmem j own).trans ((hqm j hj).trans (haf j own))
  obtain ⟨e, t, he, ht, hc, hew, her, hef⟩ := append_exec g x y (indep (exchangeCandidate I y x)) m
    (fun i hi => (mregs (by decide) (by decide)).trans (hp.removed i hi))
    ((mregs (by decide) (by decide)).trans hp.added) ((mregs (by decide) (by decide)).trans hp.zero)
    ((mregs (by decide) (by decide)).trans hp.one) mresult (by fits [mout])
  refine ⟨e, ?_,
    by simpa [mout] using hc, by simpa [mout] using hew, ?_,
    fun j h₅ h₇ h₈ => (her j h₇).trans (mregs h₅ h₈), ?_⟩
  · refine ⟨_, ?_, hmrun.seq he⟩
    rw [candidateInstructions_eq]
    split <;> omega
  · intro i
    exact (hef (b.base + i.val) (.inl (by rw [mout]; omega))).trans (hbits i)
  · intro j hj hr
    exact (hef j (by simpa [mout] using hr)).trans (mframe j hj)

end Cslib.Algorithms.WordRAM.MatroidIntersection
