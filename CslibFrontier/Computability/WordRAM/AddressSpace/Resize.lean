/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Port-parametric bulk resizing and `CodeExecPeak` step helpers

This module develops compositional forward-reasoning combinators for
`Cslib.WordRAM.AddressSpace.CodeExecPeak` on individual instructions and bounded `while` loops,
together with bulk grow and shrink subroutines over `Cslib.WordRAM.Basis.exact`. Each subroutine is
parameterized by an address-space port `t : ι` guarded only by the minimal boolean capabilities of
`σ t` that its instructions require, so the same code and proofs apply uniformly to single-port,
multi-port, and future capability combinations.

Growth steps are checked against `Fits w (frontier + k)` explicitly because `Data.Bounded w` does
not bound any bank frontier by the CPU word width. Every `Op.grow` initializes its newly appended
cell to `0` and imposes no constraint relating the bank's cell width to `w`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Op.exactBin`: exact-basis binary ALU wrapper for `Op σ .exact r`.
* `Cslib.WordRAM.AddressSpace.Data.write`: single-cell overwrite on port `t` of machine data.
* `Cslib.WordRAM.AddressSpace.growPost`, `Cslib.WordRAM.AddressSpace.growCode`: deterministic
  post-state (assuming `t` is zeroed at or above its frontier) and `4 * k + 5`-step
  zero-initializing `k`-cell grow loop gated only by `canGrow`.
* `Cslib.WordRAM.AddressSpace.shrinkPost`, `Cslib.WordRAM.AddressSpace.shrinkCode`: deterministic
  post-state (zeroing popped cells via `Cslib.WordRAM.clear`) and `4 * k + 4`-step `k`-cell shrink
  loop.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecPeak.init_le_peak`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.seq_eq`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.seq_eq_le`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.seq_eq_same`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.grow_seq`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.mono_bound`: initial-frontier dominance by `peak`,
  deterministic sequencing, grow-prefix composition, and step-budget weakening.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.const`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.store`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.addressSpaceLen`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.shrink`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.exactBin`: single-instruction forward rules with exact
  pre-step peak frontiers.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.loop_rel`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.loop`: bounded-iteration relational and deterministic
  `while`-loop rules carrying a pointwise peak upper bound.
* `Cslib.WordRAM.AddressSpace.growCode_exec`,
  `Cslib.WordRAM.AddressSpace.shrinkCode_exec`: `CodeExecPeak` specifications for the two bulk
  resize programs with disjoint-port framing and exact per-port peaks.
* `Cslib.WordRAM.AddressSpace.growPost_bounded`,
  `Cslib.WordRAM.AddressSpace.shrinkPost_bounded`: boundedness preservation for `growPost` and
  `shrinkPost`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Exact-basis wrapper and data update helpers -/

/-- Apply exact-basis binary operation `f` to registers `i` and `j`, writing into register `d`. -/
@[expose] def Op.exactBin (f : BinOp) (d i j : Fin r) : Op σ .exact r :=
  .alu (.bin f) d ![i, j]

/-- Overwrite cell `a` of address space `t` with `v`, leaving registers, `t`'s width and frontier,
and every other address space unchanged. -/
@[expose] def Data.write [DecidableEq ι] (x : Data ι r) (t : ι) (a v : ℕ) : Data ι r :=
  x.setAddressSpace t
    ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier,
      Function.update (x.addressSpaces t).mem a v⟩

/-- Writing a cell leaves the register file unchanged. -/
@[simp] theorem Data.write_regs [DecidableEq ι] (x : Data ι r) (t : ι) (a v : ℕ) :
    (x.write t a v).regs = x.regs := rfl

/-- Writing at port `t` leaves every other port `i ≠ t` unchanged. -/
theorem Data.write_addressSpaces_ne [DecidableEq ι] (x : Data ι r) {t i : ι} (hne : i ≠ t)
    (a v : ℕ) : (x.write t a v).addressSpaces i = x.addressSpaces i := by
  simp [Data.write, Data.setAddressSpace, Function.update_of_ne hne]

/-- Writing a cell preserves every port's frontier. -/
@[simp] theorem Data.write_frontier [DecidableEq ι] (x : Data ι r) (t : ι) (a v : ℕ) (i : ι) :
    ((x.write t a v).addressSpaces i).frontier = (x.addressSpaces i).frontier := by
  rcases eq_or_ne i t with rfl | hne
  · simp [Data.write, Data.setAddressSpace]
  · rw [Data.write_addressSpaces_ne x hne]

/-- Writing a cell preserves every port's cell width. -/
@[simp] theorem Data.write_width [DecidableEq ι] (x : Data ι r) (t : ι) (a v : ℕ) (i : ι) :
    ((x.write t a v).addressSpaces i).width = (x.addressSpaces i).width := by
  rcases eq_or_ne i t with rfl | hne
  · simp [Data.write, Data.setAddressSpace]
  · rw [Data.write_addressSpaces_ne x hne]

/-- Writing at port `t` updates `t`'s backing map at `a`. -/
@[simp] theorem Data.write_mem_self [DecidableEq ι] (x : Data ι r) (t : ι) (a v : ℕ) :
    ((x.write t a v).addressSpaces t).mem = Function.update (x.addressSpaces t).mem a v := by
  simp [Data.write, Data.setAddressSpace]

/-- Writing a fitting word to an in-bounds address of port `t` preserves `Data.Bounded w`. -/
theorem Data.Bounded.write [DecidableEq ι] {w a v : ℕ} {t : ι} {x : Data ι r}
    (hx : x.Bounded w) (ha : a < (x.addressSpaces t).frontier)
    (hv : Fits (x.addressSpaces t).width v) : (x.write t a v).Bounded w :=
  hx.setAddressSpace ((hx.2 t).write? (AddressSpace.write?_eq_some.mpr ⟨ha, hv, rfl⟩))

/-! ## Forward `CodeExecPeak` combinators -/

/-- Strengthen a `CodeExecPeak` postcondition with per-address-space dominance of initial frontiers
by `peak`. -/
theorem CodeExecPeak.init_le_peak [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) :
    CodeExecPeak w c x
      (fun y peak => post y peak ∧ ∀ t, (x.addressSpaces t).frontier ≤ peak t) bound := by
  have join {c₂ : Code σ B r} {a : Data ι r} {mid post' : Data ι r → (ι → ℕ) → Prop} {n₂ : ℕ}
      (htail : ∀ y peak₁, mid y peak₁ → CodeExecPeak w c₂ y
        (fun z peak₂ => post' z (fun t => max (peak₁ t) (peak₂ t))) n₂) :
      ∀ y peak₁, mid y peak₁ ∧ (∀ t, (a.addressSpaces t).frontier ≤ peak₁ t) →
        CodeExecPeak w c₂ y (fun z peak₂ =>
          post' z (fun t => max (peak₁ t) (peak₂ t)) ∧
            ∀ t, (a.addressSpaces t).frontier ≤ max (peak₁ t) (peak₂ t)) n₂ :=
    fun y peak₁ ⟨hy, hle⟩ => (htail y peak₁ hy).mono
      (fun _ _ hz => ⟨hz, fun t => (hle t).trans (Nat.le_max_left _ _)⟩) le_rfl
  induction hc with
  | skip hp => exact .skip ⟨hp, fun _ => le_rfl⟩
  | op heval hp => exact .op heval ⟨hp, fun _ => Nat.le_max_left _ _⟩
  | seq _ h₂ ih₁ _ => exact ih₁.seq (join h₂)
  | branch_pos hc _ ih => exact ih.branch_pos hc
  | branch_neg hc _ ih => exact ih.branch_neg hc
  | loop_exit hc hp => exact .loop_exit hc ⟨hp, fun _ => le_rfl⟩
  | loop_iter hc _ hl ihb _ => exact ihb.loop_iter hc (join hl)
  | loopUntil_exit hc hp => exact .loopUntil_exit hc ⟨hp, fun _ => le_rfl⟩
  | loopUntil_iter hc _ hl ihb _ => exact ihb.loopUntil_iter hc (join hl)
  | mono _ hpost hb ih => exact ih.mono (fun y peak ⟨hy, hle⟩ => ⟨hpost y peak hy, hle⟩) hb

namespace CodeExecPeak

variable [DecidableEq ι]

/-- Enlarge the step budget of a `CodeExecPeak` derivation without changing its postcondition. -/
theorem mono_bound {w b₁ b₂ : ℕ} {c : Code σ B r} {x : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x post b₁) (hb : b₁ ≤ b₂) :
    CodeExecPeak w c x post b₂ :=
  h.mono (fun _ _ hp => hp) hb

/-- Sequential composition when the first statement yields a fixed state and fixed per-port peak. -/
theorem seq_eq {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B r} {x y : Data ι r} {p₁ : ι → ℕ}
    {post : Data ι r → (ι → ℕ) → Prop}
    (h₁ : CodeExecPeak w c₁ x (fun z peak => z = y ∧ ∀ i, peak i = p₁ i) n₁)
    (h₂ : CodeExecPeak w c₂ y (fun z peak₂ => post z (fun i => max (p₁ i) (peak₂ i))) n₂) :
    CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂) :=
  h₁.seq fun _ peak₁ ⟨hz, hp⟩ => hz ▸ (funext hp : peak₁ = p₁) ▸ h₂

/-- Sequential composition when the first statement yields `y` and its peak is bounded by `y`'s
frontiers, so the combined peak collapses to the continuation's peak. -/
theorem seq_eq_le {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B r} {x y : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop}
    (h₁ : CodeExecPeak w c₁ x
      (fun z peak => z = y ∧ ∀ i, peak i ≤ (y.addressSpaces i).frontier) n₁)
    (h₂ : CodeExecPeak w c₂ y post n₂) :
    CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂) :=
  h₁.seq fun _ peak₁ ⟨hz, hp⟩ => hz ▸ (init_le_peak h₂).mono
    (fun _ peak₂ ⟨hpost, hle⟩ => by
      rwa [show (fun i => max (peak₁ i) (peak₂ i)) = peak₂ from
        funext fun i => Nat.max_eq_right ((hp i).trans (hle i))]) le_rfl

/-- Specialization of `seq_eq_le` to exact pre-step peaks whenever frontiers do not decrease. -/
theorem seq_eq_same {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B r} {x y : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop}
    (h₁ : CodeExecPeak w c₁ x
      (fun z peak => z = y ∧ ∀ i, peak i = (x.addressSpaces i).frontier) n₁)
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ (y.addressSpaces i).frontier)
    (h₂ : CodeExecPeak w c₂ y post n₂) :
    CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂) :=
  seq_eq_le (h₁.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun i => (hp i).le.trans (hfr i)⟩) le_rfl) h₂

/-- Compose `Op.grow d t ht` with continuation `c`, folding the post-grow frontiers into `c`'s
peak. -/
theorem grow_seq {w n : ℕ} {d : Fin r} {t : ι} {ht : (σ t).canGrow = true}
    {c : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hfit : Fits w ((x.addressSpaces t).frontier + 1))
    (hc : CodeExecPeak w c
      ((x.setAddressSpace t
        ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + 1,
          Function.update (x.addressSpaces t).mem (x.addressSpaces t).frontier 0⟩).set d
        (x.addressSpaces t).frontier) post n) :
    CodeExecPeak w (.seq (.op (.grow d t ht)) c) x post (1 + n) :=
  seq_eq_le ((op_grow hfit).mono (fun _ _ ⟨hy, hp⟩ => ⟨hy, fun i => hy ▸ (hp i).le⟩) le_rfl) hc

/-- Execute `Op.const d v` when `v` fits in `w` bits. -/
theorem const {w : ℕ} {x : Data ι r} {d : Fin r} {v : ℕ} (hv : Fits w v) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.const d v)) x
      (fun y peak => y = x.set d v ∧ ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op (Data.put_eq_some.mpr ⟨hv, rfl⟩) ⟨rfl, fun _ => max_self _⟩

/-- Execute `Op.copy d s`. -/
theorem copy {w : ℕ} {x : Data ι r} {d s : Fin r} :
    CodeExecPeak (σ := σ) (B := B) w (.op (.copy d s)) x
      (fun y peak => y = x.set d (x.regs s) ∧ ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op rfl ⟨rfl, fun _ => max_self _⟩

/-- Execute `Op.load d t a` when the address is in bounds and the loaded cell fits in `w` bits. -/
theorem load {w : ℕ} {x : Data ι r} {d a : Fin r} {t : ι}
    (ha : x.regs a < (x.addressSpaces t).frontier)
    (hv : Fits w ((x.addressSpaces t).mem (x.regs a))) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.load d t a)) x
      (fun y peak => y = x.set d ((x.addressSpaces t).mem (x.regs a)) ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op (Option.bind_eq_some_iff.mpr
    ⟨_, AddressSpace.read?_eq_some.mpr ⟨ha, rfl⟩, Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)
    ⟨rfl, fun _ => max_self _⟩

/-- Execute `Op.store t ht a s` when the address is in bounds and `regs s` fits `t`'s cell width. -/
theorem store {w : ℕ} {x : Data ι r} {t : ι} {ht : (σ t).canWrite = true} {a s : Fin r}
    (ha : x.regs a < (x.addressSpaces t).frontier)
    (hv : Fits (x.addressSpaces t).width (x.regs s)) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.store t ht a s)) x
      (fun y peak => y = x.write t (x.regs a) (x.regs s) ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op (by simp [Op.eval, AddressSpace.write?, ha, hv, Data.write])
    ⟨rfl, fun i => by simp [Data.write_frontier]⟩

/-- Execute `Op.addressSpaceLen d t` when `t`'s frontier fits in `w` bits. -/
theorem addressSpaceLen {w : ℕ} {x : Data ι r} {d : Fin r} {t : ι}
    (hfit : Fits w (x.addressSpaces t).frontier) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.addressSpaceLen d t)) x
      (fun y peak => y = x.set d (x.addressSpaces t).frontier ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op (Data.put_eq_some.mpr ⟨hfit, rfl⟩) ⟨rfl, fun _ => max_self _⟩

/-- Execute `Op.shrink t hs` when port `t` has at least one allocated cell. -/
theorem shrink {w : ℕ} {x : Data ι r} {t : ι} {hs : (σ t).canShrink = true}
    (hf : 1 ≤ (x.addressSpaces t).frontier) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.shrink t hs)) x
      (fun y peak =>
        y = x.setAddressSpace t
          ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier - 1,
            Function.update (x.addressSpaces t).mem ((x.addressSpaces t).frontier - 1) 0⟩ ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 :=
  .op (by simp [Op.eval, AddressSpace.pop?, hf])
    ⟨rfl, fun i => by by_cases hit : i = t <;> simp [Data.setAddressSpace, hit]⟩

/-- Execute `Op.exactBin f d i j` when `f.evalExact` yields a `w`-bit word `v`. -/
theorem exactBin {w : ℕ} {x : Data ι r} {f : BinOp} {d i j : Fin r} {v : ℕ}
    (hev : f.evalExact (x.regs i) (x.regs j) = some v) (hfit : Fits w v) :
    CodeExecPeak (σ := σ) w (.op (.exactBin f d i j)) x
      (fun y peak => y = x.set d v ∧ ∀ p, peak p = (x.addressSpaces p).frontier) 1 := by
  refine .op ?_ ⟨rfl, fun _ => max_self _⟩
  change (f.evalExact (x.regs i) (x.regs j)).bind (x.put w d) = some (x.set d v)
  rw [hev, Option.bind_some]
  exact Data.put_eq_some.mpr ⟨hfit, rfl⟩

/-- Indexed relational `while`-loop rule for `CodeExecPeak` bounded pointwise by `peakBound`. -/
theorem loop_rel {w : ℕ} {cond : Cond r} {body : Code σ B r}
    (P : ℕ → Data ι r → Prop) (peakBound : ι → ℕ) (k stepBound : ℕ)
    (hc : ∀ i < k, ∀ z, P i z → cond.Holds ⟨z.regs, fun _ => 0⟩)
    (hk : ∀ z, P k z → ¬cond.Holds ⟨z.regs, fun _ => 0⟩)
    (hbody : ∀ i < k, ∀ z, P i z → CodeExecPeak w body z
      (fun y peak => P (i + 1) y ∧ ∀ t, peak t ≤ peakBound t) stepBound)
    {x₀ : Data ι r} (hx₀ : P 0 x₀)
    (hfr₀ : k = 0 → ∀ t, (x₀.addressSpaces t).frontier ≤ peakBound t) :
    CodeExecPeak w (.loop cond body) x₀
      (fun y peak => P k y ∧ ∀ t, peak t ≤ peakBound t) (k * (stepBound + 2) + 2) := by
  induction k generalizing P x₀ with
  | zero =>
    simpa using CodeExecPeak.loop_exit
      (post := fun y peak => P 0 y ∧ ∀ t, peak t ≤ peakBound t) (hk x₀ hx₀) ⟨hx₀, hfr₀ rfl⟩
  | succ k ih =>
    refine (CodeExecPeak.loop_iter (hc 0 (Nat.succ_pos k) x₀ hx₀)
      (hbody 0 (Nat.succ_pos k) x₀ hx₀).frontier_le fun y peak₁ ⟨⟨hy, hp₁⟩, hfy⟩ =>
        (ih (fun i => P (i + 1)) (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi)) hk
          (fun i hi => hbody (i + 1) (Nat.succ_lt_succ hi)) hy
          (fun _ t => (hfy t).trans (hp₁ t))).mono
          (fun _ _ ⟨hz, hp₂⟩ => ⟨hz, fun t => Nat.max_le.mpr ⟨hp₁ t, hp₂ t⟩⟩)
          le_rfl).mono_bound ?_
    rw [Nat.succ_mul]
    omega

/-- Indexed deterministic `while`-loop rule for `CodeExecPeak` bounded pointwise by `peakBound`. -/
theorem loop {w : ℕ} {cond : Cond r} {body : Code σ B r}
    (xs : ℕ → Data ι r) (peakBound : ι → ℕ) (k stepBound : ℕ)
    (hfr₀ : k = 0 → ∀ t, ((xs 0).addressSpaces t).frontier ≤ peakBound t)
    (hc : ∀ i < k, cond.Holds ⟨(xs i).regs, fun _ => 0⟩)
    (hk : ¬cond.Holds ⟨(xs k).regs, fun _ => 0⟩)
    (hbody : ∀ i < k, CodeExecPeak w body (xs i)
      (fun y peak => y = xs (i + 1) ∧ ∀ t, peak t ≤ peakBound t) stepBound) :
    CodeExecPeak w (.loop cond body) (xs 0)
      (fun y peak => y = xs k ∧ ∀ t, peak t ≤ peakBound t) (k * (stepBound + 2) + 2) :=
  loop_rel (fun i z => z = xs i) peakBound k stepBound
    (fun i hi _ hz => hz ▸ hc i hi)
    (fun _ hz => hz ▸ hk)
    (fun i hi _ hz => hz ▸ hbody i hi) rfl hfr₀

end CodeExecPeak

/-! ## Private bulk-resize scaffolding -/

private theorem seq_const [DecidableEq ι] {w n v : ℕ} {d : Fin r} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} (hv : Fits w v)
    (hc : CodeExecPeak w c (x.set d v) post n) :
    CodeExecPeak w (.seq (.op (.const d v)) c) x post (1 + n) :=
  CodeExecPeak.seq_eq_same (CodeExecPeak.const hv) (fun _ => le_rfl) hc

private theorem clear_shrink_step {m : ℕ → ℕ} {f i : ℕ} (hi : i < f) :
    Function.update (clear m (f - i) i) (f - i - 1) 0 = clear m (f - (i + 1)) (i + 1) := by
  funext a
  simp only [clear, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-! ## Bulk grow and shrink subroutines -/

/-- Deterministic post-state of `growCode` on port `t`, keeping `(x.addressSpaces t).mem` verbatim
(valid when `t` is zeroed at or above its frontier). Register `cur` retains `x.regs cur` when
`x.regs count = 0` and otherwise holds the last appended index
`(x.addressSpaces t).frontier + (x.regs count - 1)`. -/
@[expose] def growPost [DecidableEq ι] (t : ι)
    (count result cur idx one : Fin r) (x : Data ι r) : Data ι r :=
  ⟨Function.update (Function.update (Function.update (Function.update
      x.regs one 1) result (x.addressSpaces t).frontier) idx (x.regs count)) cur
      (if x.regs count = 0 then x.regs cur else (x.addressSpaces t).frontier + (x.regs count - 1)),
   Function.update x.addressSpaces t
     ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + x.regs count,
       (x.addressSpaces t).mem⟩⟩

/-- Derived exact-basis subroutine appending `regs count` zero-initialized cells to growable port
`t` in `4 * count + 5` instructions and storing `t`'s original frontier in `result`. -/
@[expose] def growCode (t : ι) (hg : (σ t).canGrow = true)
    (count result cur idx one : Fin r) : Code σ .exact r :=
  .seq (.op (.const one 1)) <|
  .seq (.op (.addressSpaceLen result t)) <|
  .seq (.op (.const idx 0)) <|
  .loop (.lt idx count) (.seq (.op (.grow cur t hg)) (.op (.exactBin .add idx idx one)))

/-- `growCode` does not read the CPU register width. -/
theorem growCode_not_readsWidth (t : ι) (hg : (σ t).canGrow = true)
    (count result cur idx one : Fin r) :
    ¬(growCode t hg count result cur idx one).ReadsWidth := by
  rintro ⟨a, ha, hr⟩
  simp only [growCode, Cslib.Program.Code.ops, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [Atom.ReadsWidth, Op.ReadsWidth, Op.exactBin] at hr

/-- `CodeExecPeak` certificate for `growCode` when port `t` is zeroed at or above its frontier,
yielding `growPost` and exact final-frontier peaks. -/
theorem growCode_exec [DecidableEq ι] {w : ℕ} {t : ι} {hg : (σ t).canGrow = true}
    {count result cur idx one : Fin r} {x : Data ι r}
    (hz : ∀ addr, (x.addressSpaces t).frontier ≤ addr → (x.addressSpaces t).mem addr = 0)
    (hd : [count, result, cur, idx, one].Nodup) (h1 : Fits w 1)
    (hw : Fits w ((x.addressSpaces t).frontier + x.regs count)) :
    CodeExecPeak w (growCode t hg count result cur idx one) x
      (fun y peak => y = growPost t count result cur idx one x ∧
        ∀ p, peak p = ((growPost t count result cur idx one x).addressSpaces p).frontier)
      (4 * x.regs count + 5) := by
  set bank := x.addressSpaces t
  set f := bank.frontier
  set k := x.regs count
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hcr, hcc, hci, hco⟩, ⟨hrc, _, hro⟩, ⟨hci', hco'⟩, hio, -⟩ := hd
  let base := Function.update (Function.update x.regs one 1) result f
  let xs (i : ℕ) : Data ι r :=
    ⟨Function.update (Function.update base idx i) cur
        (if i = 0 then x.regs cur else f + (i - 1)),
      Function.update x.addressSpaces t ⟨bank.width, f + i, bank.mem⟩⟩
  let pk (p : ι) : ℕ := ((xs k).addressSpaces p).frontier
  have hloop := CodeExecPeak.loop (σ := σ) (w := w) (cond := .lt idx count)
    (body := .seq (.op (.grow cur t hg)) (.op (.exactBin .add idx idx one))) xs pk k (1 + 1)
    (fun hk0 p => hk0 ▸ le_rfl)
    (fun i hi => by simp [xs, base, hcr, hcc, hci, hco, hci'.symm, k, hi])
    (by simp [xs, base, hcr, hcc, hci, hco, hci'.symm, k])
    fun i hi => by
      refine CodeExecPeak.grow_seq (by simpa [xs] using (by fits : Fits w (f + i + 1))) ?_
      have hmem : Function.update bank.mem (f + i) 0 = bank.mem := by
        rw [← hz (f + i) (Nat.le_add_right f i), Function.update_eq_self]
      refine (CodeExecPeak.exactBin (v := i + 1)
        (by simp [BinOp.evalExact, Data.set, Data.setAddressSpace, xs, base,
          hci'.symm, hco'.symm, hio.symm, hro.symm]) (by fits)).mono
        (fun _ _ ⟨hy, hp⟩ => ⟨?_, fun p => (hp p).le.trans ?_⟩) le_rfl
      · subst hy
        refine Data.ext ?_ ?_
        · simp only [Data.set, Data.setAddressSpace, xs, Function.update_self,
            Function.update_idem, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
          rw [Function.update_comm hci'.symm, Function.update_idem, Function.update_comm hci']
        · simp [Data.set, Data.setAddressSpace, xs, hmem, Nat.add_assoc]
      · by_cases hpt : p = t <;>
          simp [Data.set, Data.setAddressSpace, xs, pk, hpt, Nat.add_assoc, Nat.succ_le_of_lt hi]
  have hinit : ((x.set one 1).set result f).set idx 0 = xs 0 := by
    refine Data.ext ?_ (by simp [Data.set, xs, bank, f])
    simp only [Data.set, xs, base, ↓reduceIte]
    exact (Function.update_eq_self_iff.mpr (by update_simp)).symm
  have hrun := (seq_const h1 <|
    CodeExecPeak.seq_eq_same (CodeExecPeak.addressSpaceLen (show Fits w f by fits))
      (fun _ => le_rfl) <|
    seq_const (fits_zero w) (hinit.symm ▸ hloop)).mono_bound (b₂ := 4 * k + 5) (by omega)
  refine hrun.frontier_le.mono ?_ le_rfl
  rintro _ _ ⟨⟨rfl, hub⟩, hlb⟩
  exact ⟨rfl, fun p => le_antisymm (hub p) (hlb p)⟩

/-- `growPost` preserves `Data.Bounded w` when `1` and `t`'s grown frontier fit in `w` bits. -/
theorem growPost_bounded [DecidableEq ι] {w : ℕ} {t : ι}
    {count result cur idx one : Fin r} {x : Data ι r}
    (hx : x.Bounded w) (h1 : Fits w 1)
    (hw : Fits w ((x.addressSpaces t).frontier + x.regs count)) :
    (growPost t count result cur idx one x).Bounded w := by
  have hb : AddressSpace.Bounded
      ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + x.regs count,
        (x.addressSpaces t).mem⟩ :=
    ⟨fun a _ => (hx.2 t).mem_fits a,
      fun a ha => (hx.2 t).zero_above (Nat.le_of_add_right_le ha)⟩
  have hcur : Fits w (if x.regs count = 0 then x.regs cur
      else (x.addressSpaces t).frontier + (x.regs count - 1)) := by
    split_ifs
    · exact hx.1 cur
    · fits
  exact ((((hx.setAddressSpace (t := t) hb).set (i := one) h1).set
    (i := result) (by fits)).set (i := idx) (hx.1 count)).set (i := cur) hcur

/-- Deterministic post-state of `shrinkCode` on port `t`, clearing the `regs count` popped cells
with `Cslib.WordRAM.clear`. -/
@[expose] def shrinkPost [DecidableEq ι] (t : ι)
    (count idx one : Fin r) (x : Data ι r) : Data ι r :=
  let bank := x.addressSpaces t
  ⟨Function.update (Function.update x.regs one 1) idx (x.regs count),
   Function.update x.addressSpaces t
     ⟨bank.width, bank.frontier - x.regs count,
       clear bank.mem (bank.frontier - x.regs count) (x.regs count)⟩⟩

/-- Derived exact-basis subroutine shrinking port `t` by `regs count` cells in `4 * count + 4`
instructions. -/
@[expose] def shrinkCode (t : ι) (hs : (σ t).canShrink = true)
    (count idx one : Fin r) : Code σ .exact r :=
  .seq (.op (.const one 1)) <|
  .seq (.op (.const idx 0)) <|
  .loop (.lt idx count) (.seq (.op (.shrink t hs)) (.op (.exactBin .add idx idx one)))

/-- `shrinkCode` does not read the CPU register width. -/
theorem shrinkCode_not_readsWidth (t : ι) (hs : (σ t).canShrink = true)
    (count idx one : Fin r) :
    ¬(shrinkCode t hs count idx one).ReadsWidth := by
  rintro ⟨a, ha, hr⟩
  simp only [shrinkCode, Cslib.Program.Code.ops, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [Atom.ReadsWidth, Op.ReadsWidth, Op.exactBin] at hr

/-- `CodeExecPeak` certificate for `shrinkCode` yielding `shrinkPost` and exact initial peaks. -/
theorem shrinkCode_exec [DecidableEq ι] {w : ℕ} {t : ι} {hs : (σ t).canShrink = true}
    {count idx one : Fin r} {x : Data ι r}
    (hd : [count, idx, one].Nodup) (h1 : Fits w 1)
    (hk : Fits w (x.regs count)) (hk_le : x.regs count ≤ (x.addressSpaces t).frontier) :
    CodeExecPeak w (shrinkCode t hs count idx one) x
      (fun y peak => y = shrinkPost t count idx one x ∧
        ∀ p, peak p = (x.addressSpaces p).frontier)
      (4 * x.regs count + 4) := by
  set bank := x.addressSpaces t
  set f := bank.frontier
  set k := x.regs count
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hci, hco⟩, hio, -⟩ := hd
  let base := Function.update x.regs one 1
  let xs (i : ℕ) : Data ι r :=
    ⟨Function.update base idx i,
      Function.update x.addressSpaces t ⟨bank.width, f - i, clear bank.mem (f - i) i⟩⟩
  let pk (p : ι) : ℕ := (x.addressSpaces p).frontier
  have hle_pk : ∀ i p, ((xs i).addressSpaces p).frontier ≤ pk p := by
    intro i p
    by_cases hpt : p = t <;> simp [xs, pk, hpt, f, bank]
  have hloop := CodeExecPeak.loop (σ := σ) (w := w) (cond := .lt idx count)
    (body := .seq (.op (.shrink t hs)) (.op (.exactBin .add idx idx one))) xs pk k (1 + 1)
    (fun _ => hle_pk 0)
    (fun i hi => by simp [xs, base, hci, hco, k, hi])
    (by simp [xs, base, hci, hco, k])
    fun i hi => CodeExecPeak.seq_eq
      (CodeExecPeak.shrink (x := xs i) (by
        simp only [xs, Function.update_self]
        omega))
      ((CodeExecPeak.exactBin (v := i + 1)
        (by simp [BinOp.evalExact, Data.setAddressSpace, xs, base, hio.symm])
        (by fits)).mono
        (fun _ _ ⟨hz, hp₂⟩ => ⟨by
          subst hz
          refine Data.ext (by simp [Data.set, Data.setAddressSpace, xs]) ?_
          simp only [Data.set, Data.setAddressSpace, xs, Function.update_self, Function.update_idem,
            clear_shrink_step (lt_of_lt_of_le hi hk_le)]
          rw [show f - i - 1 = f - (i + 1) by omega], fun p => Nat.max_le.mpr
          ⟨hle_pk i p, (hp₂ p).le.trans (by
            by_cases hpt : p = t
            · simp only [Data.setAddressSpace, xs, pk, hpt, Function.update_self, f, bank]
              omega
            · simp [Data.setAddressSpace, xs, pk, hpt])⟩⟩) le_rfl)
  have hinit : (x.set one 1).set idx 0 = xs 0 := by
    refine Data.ext rfl ?_
    simp [Data.set, xs, bank, f]
  have hrun := (seq_const h1 <|
    seq_const (fits_zero w) (hinit.symm ▸ hloop)).mono_bound
    (b₂ := 4 * k + 4) (by omega)
  exact hrun.init_le_peak.mono (fun _ _ ⟨⟨hy, hub⟩, hlb⟩ =>
    ⟨hy, fun p => le_antisymm (hub p) (hlb p)⟩) le_rfl

/-- `shrinkPost` preserves `Data.Bounded w` when `1` fits in `w` bits. -/
theorem shrinkPost_bounded [DecidableEq ι] {w : ℕ} {t : ι}
    {count idx one : Fin r} {x : Data ι r}
    (hx : x.Bounded w) (h1 : Fits w 1) :
    (shrinkPost t count idx one x).Bounded w := by
  have hb : AddressSpace.Bounded
      ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier - x.regs count,
        clear (x.addressSpaces t).mem
          ((x.addressSpaces t).frontier - x.regs count) (x.regs count)⟩ := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only at ha ⊢
      rw [clear_of_not_owns fun h => ha.not_ge h.1]
      exact (hx.2 t).1 a (lt_of_lt_of_le ha (Nat.sub_le _ _))
    · dsimp only at ha ⊢
      by_cases hlt : a < (x.addressSpaces t).frontier - x.regs count + x.regs count
      · exact clear_of_owns ⟨ha, hlt⟩
      · rw [clear_of_not_owns fun h => hlt h.2]
        exact (hx.2 t).zero_above (by omega)
  exact ((hx.setAddressSpace (t := t) hb).set (i := one) h1).set (i := idx) (hx.1 count)

/-! ## Boundary and non-vacuity witnesses -/

section Examples

private def exUnitSig : AddressSpaceSig Unit := fun () => .readWrite .full

private def exUnitInit : Data Unit 7 :=
  (Data.init fun () => AddressSpace.ofList 8 [10, 20, 30]).set 0 2

private theorem exUnitInit_bounded : exUnitInit.Bounded 8 :=
  (Data.bounded_init 8 fun () => AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)

private example : CodeExecPeak (σ := exUnitSig) 8
    (growCode () rfl 0 1 2 3 5) exUnitInit
    (fun y peak =>
      y.Bounded 8 ∧ (y.addressSpaces ()).toList = [10, 20, 30, 0, 0] ∧
        y.regs 1 = 3 ∧ y.regs 2 = 4 ∧ y.regs 6 = 0 ∧ peak () = 5) 13 :=
  (growCode_exec (σ := exUnitSig) (t := ()) (hg := rfl) (exUnitInit_bounded.2 ()).2
    (by decide) (by decide) (by decide)).mono (fun _ _ ⟨hy, hpk⟩ =>
    hy ▸ ⟨growPost_bounded exUnitInit_bounded (by decide) (by decide), by decide,
      by decide, by decide, by decide, hpk ()⟩) le_rfl

private example : CodeExecPeak (σ := exUnitSig) 8
    (shrinkCode () rfl 0 3 5) exUnitInit
    (fun y peak =>
      y.Bounded 8 ∧ (y.addressSpaces ()).toList = [10] ∧
        (y.addressSpaces ()).mem 2 = 0 ∧ peak () = 3) 12 :=
  (shrinkCode_exec (σ := exUnitSig) (t := ()) (hs := rfl) (x := exUnitInit) (by decide)
    (by decide) (by decide) (by decide)).mono (fun _ _ ⟨hy, hpk⟩ =>
    hy ▸ ⟨shrinkPost_bounded exUnitInit_bounded (by decide), by decide, by decide, hpk ()⟩) le_rfl

-- `k = 0` witnesses (register `6` holds `0`; `cur` register `2` retains `7`).
private example : CodeExecPeak (σ := exUnitSig) 8
    (growCode () rfl 6 1 2 3 5) (exUnitInit.set 2 7)
    (fun y peak =>
      y.Bounded 8 ∧ y.addressSpaces () = exUnitInit.addressSpaces () ∧
        y.regs 1 = 3 ∧ y.regs 2 = 7 ∧ peak () = 3) 5 :=
  (growCode_exec (σ := exUnitSig) (t := ()) (hg := rfl) (x := exUnitInit.set 2 7)
    (exUnitInit_bounded.2 ()).2 (by decide) (by decide) (by decide)).mono
    (fun _ _ ⟨hy, hpk⟩ => hy ▸ ⟨growPost_bounded (exUnitInit_bounded.set (by decide))
      (by decide) (by decide), rfl, by decide, by decide, hpk ()⟩) le_rfl

private example : CodeExecPeak (σ := exUnitSig) 8
    (shrinkCode () rfl 6 3 5) exUnitInit
    (fun y peak => (y.addressSpaces ()).toList = [10, 20, 30] ∧ peak () = 3) 4 :=
  (shrinkCode_exec (σ := exUnitSig) (t := ()) (hs := rfl) (x := exUnitInit) (by decide)
    (by decide) (by decide) (by decide)).mono
    (fun _ _ ⟨hy, hpk⟩ => hy ▸ ⟨by decide, hpk ()⟩) le_rfl

-- Shrink `k = frontier` to empty.
private example : CodeExecPeak (σ := exUnitSig) 8
    (shrinkCode () rfl 0 3 5) (exUnitInit.set 0 3)
    (fun y peak =>
      y.Bounded 8 ∧ (y.addressSpaces ()).frontier = 0 ∧
        (y.addressSpaces ()).mem 0 = 0 ∧ peak () = 3) 16 :=
  (shrinkCode_exec (σ := exUnitSig) (t := ()) (hs := rfl) (x := exUnitInit.set 0 3) (by decide)
    (by decide) (by decide) (by decide)).mono (fun _ _ ⟨hy, hpk⟩ =>
    hy ▸ ⟨shrinkPost_bounded (exUnitInit_bounded.set (by decide)) (by decide),
      rfl, by decide, hpk ()⟩) le_rfl

-- Multi-port `Bool` witnesses with fixed untouched port `false` and `width ≠ w`.
private def exBoolSig : AddressSpaceSig Bool
  | true => .readWrite .full
  | false => .readWrite .fixed

private def exBoolStore : AddressSpaceStore Bool
  | true => AddressSpace.ofList 3 [5, 6]
  | false => AddressSpace.ofList 16 [1000]

private def exBoolInit : Data Bool 7 :=
  (Data.init exBoolStore).set 0 1

private theorem exBoolInit_bounded : exBoolInit.Bounded 8 := by
  refine (Data.bounded_init 8 ?_).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private example : CodeExecPeak (σ := exBoolSig) 8
    (growCode true rfl 0 1 2 3 5) exBoolInit
    (fun y peak =>
      y.Bounded 8 ∧ (y.addressSpaces true).toList = [5, 6, 0] ∧
        y.addressSpaces false = exBoolStore false ∧
        y.regs 2 = 2 ∧ peak true = 3 ∧ peak false = 1) 9 :=
  (growCode_exec (σ := exBoolSig) (t := true) (hg := rfl) (exBoolInit_bounded.2 true).2
    (by decide) (by decide) (by decide)).mono (fun _ _ ⟨hy, hpk⟩ =>
    hy ▸ ⟨growPost_bounded exBoolInit_bounded (by decide) (by decide), by decide, rfl,
      by decide, hpk true, hpk false⟩) le_rfl

private example : CodeExecPeak (σ := exBoolSig) 8
    (shrinkCode true rfl 0 3 5) exBoolInit
    (fun y peak =>
      y.Bounded 8 ∧ (y.addressSpaces true).toList = [5] ∧
        y.addressSpaces false = exBoolStore false ∧
        peak true = 2 ∧ peak false = 1) 8 :=
  (shrinkCode_exec (σ := exBoolSig) (t := true) (hs := rfl) (x := exBoolInit) (by decide)
    (by decide) (by decide) (by decide)).mono (fun _ _ ⟨hy, hpk⟩ =>
    hy ▸ ⟨shrinkPost_bounded exBoolInit_bounded (by decide), by decide, rfl,
      hpk true, hpk false⟩) le_rfl

end Examples

end Cslib.WordRAM.AddressSpace

end
