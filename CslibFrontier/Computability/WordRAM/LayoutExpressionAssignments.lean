/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterDispatch
import CslibFrontier.Computability.WordRAM.LayoutSpecialization
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Transfer public layout expressions into the registers of the next WordRAM phase

A static list of assignments reads the original input registers, even when an input
is also a destination. A sufficiently large temporary bank supplies both the expression
scratch space and the staged outputs. The compiler avoids inputs and destinations when
selecting those temporary registers. It only copies the results back after all reads.

## Main results

* `for_outputs` compiles a finite bank to assignments with a common scratch size and
  time bound. It preserves memory and registers outside the scratch and destination banks.
-/

public section

namespace Cslib.WordRAM.LayoutExpression.Assignments

variable {n m R : ℕ}

private def ticks : {k : ℕ} → (Fin k → Expr n) → ℕ
  | 0, _ => 0
  | k + 1, e => (e 0).time + 1 + ticks (k := k) (e ∘ Fin.succ)

private def code (src : Fin n → Fin R) (tmp : Fin m → Fin R) :
    {k : ℕ} → (e : Fin k → Expr n) → (∀ i, (e i).cells ≤ m) → (Fin k → Fin R) → Code .exact R
  | 0, _, _, _ => .skip
  | k + 1, e, room, dst =>
    let scratch := tmp ∘ Fin.castLE (room 0)
    .seq (.seq ((e 0).compile src scratch) (.op (.copy (dst 0) (scratch (e 0).result))))
      (code src tmp (k := k) (e ∘ Fin.succ) (fun i => room i.succ) (dst ∘ Fin.succ))

private theorem run {w k : ℕ} (env : Fin n → ℕ) (src : Fin n → Fin R)
    (tmp : Fin m → Fin R) (inject : Function.Injective tmp)
    (e : Fin k → Expr n) (room : ∀ i, (e i).cells ≤ m) (dst : Fin k → Fin R)
    (distinct : Function.Injective dst) (safe : ∀ i j, tmp i ≠ src j)
    (aside : ∀ i j, tmp i ≠ dst j) (out : ∀ i j, dst i ≠ src j) (x : Data R)
    (inputs : ∀ i, x.regs (src i) = env i) (fits : ∀ i, Fits w ((e i).peak env)) :
    ∃ y, ExecWithin w (code src tmp e room dst) x y (ticks e) ∧ y.mem = x.mem ∧
      (∀ i, y.regs (dst i) = (e i).eval env) ∧
      ∀ a, (∀ i, tmp i ≠ a) → (∀ j, dst j ≠ a) → y.regs a = x.regs a := by
  induction k generalizing x with
  | zero =>
    exact ⟨x, Program.Exec.skip.within, rfl, (fun i => Fin.elim0 i), fun _ _ _ => rfl⟩
  | succ k ih =>
    let scratch := tmp ∘ Fin.castLE (room 0)
    have inj : Function.Injective scratch := inject.comp (Fin.castLE_injective (room 0))
    obtain ⟨y, first, value, same, keep⟩ := (e 0).compile_exec env src scratch inj
      (fun i _ => safe _ i) x inputs (fits 0)
    let z := y.set (dst 0) (y.regs (scratch (e 0).result))
    have copied : ExecWithin (B := .exact) w (.op (.copy (dst 0) (scratch (e 0).result))) y z 1 :=
      ExecWithin.copy
    have reads (i) : z.regs (src i) = env i := (Function.update_of_ne (out 0 i).symm ..).trans
      ((keep _ (fun _ => safe _ i)).trans (inputs i))
    obtain ⟨u, rest, mem, vals, frame⟩ := ih (e ∘ Fin.succ) (fun i => room i.succ)
      (dst ∘ Fin.succ) (distinct.comp (Fin.succ_injective k)) (fun i j => aside i j.succ)
      (fun i j => out i.succ j) z reads (fun i => fits i.succ)
    have saved : u.regs (dst 0) = z.regs (dst 0) :=
      frame _ (fun i => aside i 0) (fun j eq => Fin.succ_ne_zero j (distinct eq))
    refine ⟨u, (first.seq copied).seq rest, mem.trans same, ?_, ?_⟩
    · exact Fin.cases (saved.trans ((Function.update_self ..).trans value)) vals
    · intro a free untouched
      exact (frame _ free (fun j => untouched j.succ)).trans
        ((Function.update_of_ne (untouched 0).symm ..).trans (keep _ (fun _ => free _)))

/-- Reserve fresh registers inside the supplied temporary bank. Excluding both banks of
live registers costs at most one temporary position per input and per output. -/
private theorem reserve {k : ℕ} (src : Fin n → Fin R) (dst : Fin k → Fin R)
    (tmp : Fin (m + (n + k)) → Fin R) (ht : Function.Injective tmp) :
    ∃ pool : Fin m ↪ Fin R, (∀ i, ∃ j, tmp j = pool i) ∧
      (∀ i j, pool i ≠ src j) ∧ (∀ i j, pool i ≠ dst j) := by
  let bad := Finset.univ.image src ∪ Finset.univ.image dst
  let free := Finset.univ.image tmp \ bad
  have enough : Fintype.card (Fin m) ≤ Fintype.card free := by
    have bound : bad.card ≤ n + k :=
      (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (Finset.card_image_le (f := src) (s := Finset.univ))
          (Finset.card_image_le (f := dst) (s := Finset.univ)))
    rw [Fintype.card_fin, Fintype.card_coe]
    refine le_trans ?_ (Finset.le_card_sdiff bad _)
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  have good (i) := Finset.mem_sdiff.mp (e i).property
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, ?_, ?_, ?_⟩
  · intro i
    simpa using (good i).1
  · exact fun i j eq => (good i).2
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq.symm⟩))
  · exact fun i j eq => (good i).2
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq.symm⟩))

/-- Write all destination registers from the original inputs, requiring only the outputs
to fit. The input, temporary and destination banks may overlap. Memory and all registers
outside the temporary and destination banks are preserved. -/
theorem for_outputs {α : Type*} {k : ℕ} (env : α → Fin n → ℕ) (f : α → Fin k → ℕ)
    (forms : Bank env f) :
    ∃ (size time : ℕ),
      ∀ {R} (src : Fin n → Fin R) (tmp : Fin size → Fin R) (dst : Fin k → Fin R),
        ∃ p : Code .exact R, ∀ a (x : Data R) w, Function.Injective tmp → Function.Injective dst →
          (∀ i, x.regs (src i) = env a i) → (∀ i, Fits w (f a i)) →
          ∃ y, ExecWithin w p x y time ∧ y.mem = x.mem ∧ (∀ i, y.regs (dst i) = f a i) ∧
            ∀ s, (∀ i, tmp i ≠ s) → (∀ j, dst j ≠ s) → y.regs s = x.regs s := by
  classical
  choose e correct using forms
  let bank (mask : Fin n → Bool) (i : Fin k) := (e i).specialize mask
  let m := Finset.univ.sup (fun mask => Finset.univ.sup (fun i => (bank mask i).cells))
  let time := Finset.univ.sup (fun mask => ticks (bank mask))
  have room (mask i) : (bank mask i).cells ≤ m :=
    (Finset.le_sup (f := fun j => (bank mask j).cells) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun b => Finset.univ.sup (fun j => (bank b j).cells))
        (Finset.mem_univ mask))
  refine ⟨m + 1 + k + (n + k), 1 + (time + 2 * n) + (k + 1), ?_⟩
  intro R src tmp dst
  by_cases ht : Function.Injective tmp
  · obtain ⟨pool, inside, safe, aside⟩ := reserve src dst tmp ht
    let work := (Fin.castAddEmb k : Fin (m + 1) ↪ Fin (m + 1 + k)).trans pool
    let staged := (Fin.natAddEmb (m + 1) : Fin k ↪ Fin (m + 1 + k)).trans pool
    let zero := work 0
    let scratch := work ∘ Fin.succ
    let kernel mask := code src scratch (bank mask) (room mask) staged
    let init := Code.seq (.op (.const zero 0)) (dispatch zero src kernel)
    refine ⟨.seq init (copyBank staged dst zero), ?_⟩
    intro a x w _ distinct inputs fits
    let mask (i) := decide (env a i = 0)
    have matchesInput (i) : mask i = true ↔ env a i = 0 := decide_eq_true_iff
    let z := x.set zero 0
    have zreads (i) : z.regs (src i) = env a i :=
      (Function.update_of_ne (safe (Fin.castAdd k 0) i).symm ..).trans (inputs i)
    have value (i) := Expr.specialize_spec matchesInput (e i)
    have cap (i) : Fits w ((bank mask i).peak (env a)) := by
      rw [show (bank mask i).peak (env a) = f a i from (value i).2.trans (correct i a)]
      exact fits i
    obtain ⟨y, go, mem, vals, frame⟩ := run (env a) src scratch
      (work.injective.comp (Fin.succ_injective m)) (bank mask) (room mask) staged staged.injective
      (fun i => safe (Fin.castAdd k i.succ))
      (fun i j eq => Fin.castAdd_ne_natAdd i.succ j (pool.injective eq))
      (fun i => safe (Fin.natAdd (m + 1) i)) z zreads cap
    have charge := Finset.le_sup (f := fun b => ticks (bank b)) (Finset.mem_univ mask)
    have selected := dispatch_exec zero src kernel mask (x := z) (Function.update_self ..)
      (fun i => by rw [zreads]; exact matchesInput i) (go.mono charge)
    have first : ExecWithin (B := .exact) w (.op (.const zero 0)) x z 1 :=
      ExecWithin.const (fits_zero w)
    obtain ⟨u, copy, same, output, keep⟩ := copyBank_exec (B := .exact) staged dst zero distinct
      (fun i => aside (Fin.natAdd (m + 1) i)) w y
    refine ⟨u, (first.seq selected).seq copy, same.trans mem, fun i =>
      (output i).trans ((vals i).trans ((value i).1.trans (correct i a))), ?_⟩
    intro s free untouched
    have avoid (i) : pool i ≠ s := by
      obtain ⟨j, hj⟩ := inside i
      exact hj ▸ free j
    exact (keep s untouched).trans ((frame s (fun i => avoid (Fin.castAdd k i.succ))
      (fun i => avoid (Fin.natAdd (m + 1) i))).trans
      (Function.update_of_ne (avoid (Fin.castAdd k 0)).symm ..))
  · exact ⟨.skip, fun _ _ _ h => absurd h ht⟩

end Cslib.WordRAM.LayoutExpression.Assignments
