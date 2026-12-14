/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist

/-!
# Macro-expansion for address-space structured word-RAM code

Provides universe-polymorphic, basis-changing macro-expansion (`expandCode`) on
`Cslib.WordRAM.AddressSpace.Code`, replacing each data operation and growth atom with a structured
subprogram while renaming registers in conditions and random-sampling atoms. Both deterministic
demonic execution (`CodeExecPeak`) and compositional distributional execution (`CodeExecDist`) lift
along a state embedding with uniform multiplicative step dilation `K ≥ 1` and a per-port additive
peak-frontier shift.

This module is original library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.expandCode`: structured macro-expansion replacing `.op` and `.grow`
  atoms and renaming `.rand` and condition registers.

## Main results

* `Cslib.WordRAM.AddressSpace.expandCode_map`: fusion of `expandCode` with an atom-level
  `Cslib.Program.Code.map` preserving `.grow` and `.rand`.
* `Cslib.WordRAM.AddressSpace.expandCode_not_readsWidth`: preservation of CPU word-width
  independence under `expandCode`.
* `Cslib.WordRAM.AddressSpace.expandCode_execPeak`: dilated `CodeExecPeak` simulation with a
  downward-closed peak-frontier predicate and additive per-port peak shift.
* `Cslib.WordRAM.AddressSpace.expandCode_execDist`: dilated `CodeExecDist` simulation along an
  embedding injective on the invariant, propagating the invariant across the exit support.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib (ProbComp)
open scoped ENNReal

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-- Replace every `.op o` by `fOp o` and every `.grow d t ht` by `fGrow d t ht`, renaming
registers in `.rand` atoms and branch/loop conditions along `lift`. -/
@[expose] def expandCode {B₁ B₂ : Basis} {r r' : ℕ}
    (fOp : AddressSpace.Op σ B₁ r → AddressSpace.Code σ B₂ r')
    (fGrow : Fin r → (t : ι) → (σ t).canGrow = true → AddressSpace.Code σ B₂ r')
    (lift : Fin r → Fin r') : AddressSpace.Code σ B₁ r → AddressSpace.Code σ B₂ r'
  | .skip => .skip
  | .op o => fOp o
  | .grow d t ht => fGrow d t ht
  | .rand d s => .rand (lift d) (lift s)
  | .seq c₁ c₂ => .seq (expandCode fOp fGrow lift c₁) (expandCode fOp fGrow lift c₂)
  | .branch cond pos neg =>
    .branch (cond.rename lift) (expandCode fOp fGrow lift pos) (expandCode fOp fGrow lift neg)
  | .loop cond body => .loop (cond.rename lift) (expandCode fOp fGrow lift body)
  | .loopUntil cond body => .loopUntil (cond.rename lift) (expandCode fOp fGrow lift body)

/-- Fuse an atom-level `Cslib.Program.Code.map` that preserves `.grow` and `.rand` into
`expandCode`. -/
theorem expandCode_map {B₀ B₁ B₂ : Basis} {r r' : ℕ}
    {fAtom : Atom σ B₀ r → Atom σ B₁ r}
    {fOp₁ : AddressSpace.Op σ B₁ r → AddressSpace.Code σ B₂ r'}
    {fOp₀ : AddressSpace.Op σ B₀ r → AddressSpace.Code σ B₂ r'}
    {fGrow : Fin r → (t : ι) → (σ t).canGrow = true → AddressSpace.Code σ B₂ r'}
    {lift : Fin r → Fin r'}
    (hOp : ∀ o, ∃ o', fAtom (.op o) = .op o' ∧ fOp₁ o' = fOp₀ o)
    (hGrow : ∀ d t ht, fAtom (.grow d t ht) = .grow d t ht)
    (hRand : ∀ d s, fAtom (.rand d s) = .rand d s)
    (c : AddressSpace.Code σ B₀ r) :
    expandCode fOp₁ fGrow lift (c.map fAtom id) = expandCode fOp₀ fGrow lift c := by
  induction c with
  | skip => rfl
  | op a =>
    cases a with
    | op o =>
      obtain ⟨o', ha, hf⟩ := hOp o
      simp only [Cslib.Program.Code.map, ha, expandCode, hf]
    | grow d t ht => simp only [Cslib.Program.Code.map, hGrow, expandCode]
    | rand d s => simp only [Cslib.Program.Code.map, hRand, expandCode]
  | seq _ _ ih₁ ih₂ => exact congrArg₂ AddressSpace.Code.seq ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact congrArg₂ (AddressSpace.Code.branch _) ih₁ ih₂
  | loop _ _ ih => exact congrArg (AddressSpace.Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (AddressSpace.Code.loopUntil _) ih

/-- `expandCode` preserves `¬ReadsWidth` whenever `fOp` preserves it on every operation and `fGrow`
never reads the CPU word width. -/
theorem expandCode_not_readsWidth {B₁ B₂ : Basis} {r r' : ℕ}
    {fOp : AddressSpace.Op σ B₁ r → AddressSpace.Code σ B₂ r'}
    {fGrow : Fin r → (t : ι) → (σ t).canGrow = true → AddressSpace.Code σ B₂ r'}
    {lift : Fin r → Fin r'} {c : AddressSpace.Code σ B₁ r}
    (hOp : ∀ o, ¬o.ReadsWidth → ¬(fOp o).ReadsWidth)
    (hGrow : ∀ d t ht, ¬(fGrow d t ht).ReadsWidth)
    (hc : ¬c.ReadsWidth) :
    ¬(expandCode fOp fGrow lift c).ReadsWidth := by
  induction c with
  | skip => simp [expandCode]
  | op a =>
    cases a with
    | op o => exact hOp o (by simpa [AddressSpace.Code.op] using hc)
    | grow d t ht => exact hGrow d t ht
    | rand d s => simp [expandCode]
  | seq _ _ ih₁ ih₂ =>
    rw [show (Cslib.Program.Code.seq _ _) = AddressSpace.Code.seq _ _ from rfl,
      AddressSpace.Code.readsWidth_seq, not_or] at hc
    simpa [expandCode] using ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch _ _ _ ih₁ ih₂ =>
    rw [show (Cslib.Program.Code.branch _ _ _) = AddressSpace.Code.branch _ _ _ from rfl,
      AddressSpace.Code.readsWidth_branch, not_or] at hc
    simpa [expandCode] using ⟨ih₁ hc.1, ih₂ hc.2⟩
  | loop _ _ ih =>
    simpa [expandCode] using ih (by simpa [AddressSpace.Code.loop] using hc)
  | loopUntil _ _ ih =>
    simpa [expandCode] using ih (by simpa [AddressSpace.Code.loopUntil] using hc)

private abbrev ShiftedPost {r r' : ℕ} (emb : AddressSpace.Data ι r → AddressSpace.Data ι r')
    (Inv : AddressSpace.Data ι r → Prop) (shift : ι → ℕ)
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z' : AddressSpace.Data ι r') (pk' : ι → ℕ) : Prop :=
  ∃ y pk, z' = emb y ∧ post y pk ∧ Inv y ∧ ∀ p, pk' p ≤ pk p + shift p

private theorem expandPeak_cont [DecidableEq ι] {B₁ B₂ : Basis} {r r' w n₂ n₂' : ℕ}
    {emb : AddressSpace.Data ι r → AddressSpace.Data ι r'}
    {Inv : AddressSpace.Data ι r → Prop} {shift : ι → ℕ} {peakOk : (ι → ℕ) → Prop}
    (hpeakOk : ∀ {p₁ p₂}, (∀ p, p₁ p ≤ p₂ p) → peakOk p₂ → peakOk p₁)
    {c₂ : AddressSpace.Code σ B₁ r} {c₂' : AddressSpace.Code σ B₂ r'}
    {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h₂ : ∀ y pk₁, mid y pk₁ →
      CodeExecPeak w c₂ y (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p))) n₂)
    (ih₂ : ∀ y pk₁, mid y pk₁ → Inv y →
      (∀ z pk₂, post z (fun p => max (pk₁ p) (pk₂ p)) → peakOk pk₂) →
      CodeExecPeak w c₂' (emb y)
        (ShiftedPost emb Inv shift (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p)))) n₂')
    (hpeak : ∀ z pk, post z pk → peakOk pk) :
    (∀ y pk₁, mid y pk₁ → peakOk pk₁) ∧
      ∀ y' pk₁', ShiftedPost emb Inv shift mid y' pk₁' →
        CodeExecPeak w c₂' y'
          (fun z' pk₂' => ShiftedPost emb Inv shift post z' (fun p => max (pk₁' p) (pk₂' p)))
          n₂' := by
  refine ⟨fun y pk₁ hy => ?_, ?_⟩
  · obtain ⟨z, _, hz⟩ := (h₂ y pk₁ hy).exists_post
    exact hpeakOk (fun _ => Nat.le_max_left _ _) (hpeak z _ hz)
  · rintro _ pk₁' ⟨y, pk₁, rfl, hy, hIy, hpk₁⟩
    refine (ih₂ y pk₁ hy hIy fun z _ hz =>
      hpeakOk (fun _ => Nat.le_max_right _ _) (hpeak z _ hz)).mono ?_ le_rfl
    rintro _ pk₂' ⟨z, pk₂, rfl, hz, hIz, hpk₂⟩
    refine ⟨z, fun p => max (pk₁ p) (pk₂ p), rfl, hz, hIz, fun p => ?_⟩
    exact Nat.max_le.mpr
      ⟨(hpk₁ p).trans (Nat.add_le_add_right (Nat.le_max_left _ _) _),
        (hpk₂ p).trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩

/-- Lift `CodeExecPeak` along `expandCode` with step dilation `K ≥ 1`, invariant `Inv`,
downward-closed peak-frontier predicate `peakOk`, and additive per-port peak shift `shift`. -/
theorem expandCode_execPeak [DecidableEq ι] {B₁ B₂ : Basis} {r r' w K : ℕ}
    {fOp : AddressSpace.Op σ B₁ r → AddressSpace.Code σ B₂ r'}
    {fGrow : Fin r → (t : ι) → (σ t).canGrow = true → AddressSpace.Code σ B₂ r'}
    {lift : Fin r → Fin r'}
    (emb : AddressSpace.Data ι r → AddressSpace.Data ι r')
    (Inv : AddressSpace.Data ι r → Prop) (shift : ι → ℕ) (peakOk : (ι → ℕ) → Prop)
    (hpeakOk : ∀ {p₁ p₂}, (∀ p, p₁ p ≤ p₂ p) → peakOk p₂ → peakOk p₁)
    (hK : 1 ≤ K)
    (hfr : ∀ z, Inv z → ∀ p, ((emb z).addressSpaces p).frontier ≤ (z.addressSpaces p).frontier +
      shift p)
    (hcond : ∀ (cond : Cond r) z, Inv z →
      ((cond.rename lift).Holds ⟨(emb z).regs, fun _ => 0⟩ ↔ cond.Holds ⟨z.regs, fun _ => 0⟩))
    (hOp : ∀ o z y, Inv z → peakOk (fun p => (z.addressSpaces p).frontier) →
      o.eval w z = some y →
      Inv y ∧ CodeExecPeak w (fOp o) (emb z)
        (fun z' pk' => z' = emb y ∧ ∀ p, pk' p ≤ (z.addressSpaces p).frontier + shift p) K)
    (hGrow : ∀ d t (ht : (σ t).canGrow = true) z, Inv z →
      peakOk (Function.update (fun p => (z.addressSpaces p).frontier) t
        ((z.addressSpaces t).frontier + 1)) →
      Fits w ((z.addressSpaces t).frontier + 1) →
      CodeExecPeak w (fGrow d t ht) (emb z)
        (fun z' pk' => ∃ v t', (z.addressSpaces t).push? v = some t' ∧
          let y := (z.setAddressSpace t t').set d (z.addressSpaces t).frontier
          z' = emb y ∧ Inv y ∧ ∀ p, pk' p ≤ (y.addressSpaces p).frontier + shift p) K)
    {c : AddressSpace.Code σ B₁ r} {x : AddressSpace.Data ι r}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop} {T : ℕ}
    (hInv : Inv x) (hc : CodeExecPeak w c x post T)
    (hpeak : ∀ y pk, post y pk → peakOk pk) :
    CodeExecPeak w (expandCode fOp fGrow lift c) (emb x)
      (fun z' pk' => ∃ y pk, z' = emb y ∧ post y pk ∧ Inv y ∧ ∀ p, pk' p ≤ pk p + shift p)
      (K * T) := by
  induction hc with
  | skip hp => exact .skip ⟨_, _, rfl, hp, hInv, hfr _ hInv⟩
  | op he hp =>
    obtain ⟨hIy, hrun⟩ := hOp _ _ _ hInv (hpeak _ _ hp) he
    exact hrun.mono (fun _ _ ⟨hz, hpk⟩ => ⟨_, _, hz, hp, hIy, hpk⟩) (by simp)
  | @grow d t ht z _ hfit hp =>
    have hpk0 := hpeak _ _ (hp 0 _ (WordRAM.AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩))
    have hupd : peakOk (Function.update (fun p => (z.addressSpaces p).frontier) t
        ((z.addressSpaces t).frontier + 1)) :=
      hpeakOk (fun p => by
        by_cases hpt : p = t <;>
          simp [hpt, AddressSpace.Data.set, AddressSpace.Data.setAddressSpace]) hpk0
    exact (hGrow d t ht z hInv hupd hfit).mono
      (fun _ _ ⟨v, t', hpush, hz, hIy, hpk⟩ => ⟨_, _, hz, hp v t' hpush, hIy, hpk⟩) (by simp)
  | seq _ h₂ ih₁ ih₂ =>
    obtain ⟨hmid, hcont⟩ := expandPeak_cont hpeakOk h₂ ih₂ hpeak
    exact ((ih₁ hInv hmid).seq hcont).mono (fun _ _ h => h) (Nat.mul_add K _ _).ge
  | branch_pos hcd _ ih =>
    exact ((ih hInv hpeak).branch_pos ((hcond _ _ hInv).mpr hcd)).mono
      (fun _ _ h => h) (by nlinarith)
  | branch_neg hcd _ ih =>
    exact ((ih hInv hpeak).branch_neg (mt (hcond _ _ hInv).mp hcd)).mono
      (fun _ _ h => h) (by nlinarith)
  | loop_exit hcd hp =>
    exact (CodeExecPeak.loop_exit (mt (hcond _ _ hInv).mp hcd)
      ⟨_, _, rfl, hp, hInv, hfr _ hInv⟩).mono (fun _ _ h => h) (by nlinarith)
  | loop_iter hcd _ hl ihb ihl =>
    obtain ⟨hmid, hcont⟩ := expandPeak_cont hpeakOk hl ihl hpeak
    exact ((ihb hInv hmid).loop_iter ((hcond _ _ hInv).mpr hcd) hcont).mono
      (fun _ _ h => h) (by nlinarith)
  | loopUntil_exit hcd hp =>
    exact (CodeExecPeak.loopUntil_exit ((hcond _ _ hInv).mpr hcd)
      ⟨_, _, rfl, hp, hInv, hfr _ hInv⟩).mono (fun _ _ h => h) (by nlinarith)
  | loopUntil_iter hcd _ hl ihb ihl =>
    obtain ⟨hmid, hcont⟩ := expandPeak_cont hpeakOk hl ihl hpeak
    exact ((ihb hInv hmid).loopUntil_iter (mt (hcond _ _ hInv).mp hcd) hcont).mono
      (fun _ _ h => h) (by nlinarith)
  | mono _ hpost hT ih =>
    exact (ih hInv fun y pk hy => hpeak y pk (hpost y pk hy)).mono
      (fun _ _ ⟨y, pk, hz, hy, hIy, hpk⟩ => ⟨y, pk, hz, hpost y pk hy, hIy, hpk⟩)
      (Nat.mul_le_mul_left K hT)

private theorem expandDist_bind [DecidableEq ι] {B₂ : Basis} {r r' w K : ℕ}
    {emb : AddressSpace.Data ι r → AddressSpace.Data ι r'}
    {Inv : AddressSpace.Data ι r → Prop} (hemb : Set.InjOn emb {z | Inv z})
    {c' c₂' : AddressSpace.Code σ B₂ r'} {x' : AddressSpace.Data ι r'}
    {peak' : ι → ℕ} {Tpre Tpre' : ℝ≥0∞} {T₂ : AddressSpace.Data ι r → ℝ≥0∞}
    {μ₁ : PMF (AddressSpace.Data ι r)}
    {μ₂ : AddressSpace.Data ι r → PMF (AddressSpace.Data ι r)}
    (hpre : Tpre' ≤ (K : ℝ≥0∞) * Tpre)
    (hInv₁ : ∀ y ∈ μ₁.support, Inv y)
    (ih₂ : ∀ y ∈ μ₁.support, Inv y →
      CodeExecDist w c₂' (emb y) peak' ((K : ℝ≥0∞) * T₂ y) ((μ₂ y).map emb) ∧
        ∀ z ∈ (μ₂ y).support, Inv z)
    (hmk : ∀ {μ₂' : AddressSpace.Data ι r' → PMF (AddressSpace.Data ι r')}
      {T₂' : AddressSpace.Data ι r' → ℝ≥0∞},
      (∀ z ∈ (μ₁.map emb).support, CodeExecDist w c₂' z peak' (T₂' z) (μ₂' z)) →
      CodeExecDist w c' x' peak' (Tpre' + ∑' z, (μ₁.map emb) z * T₂' z)
        ((μ₁.map emb).bind μ₂')) :
    CodeExecDist w c' x' peak' ((K : ℝ≥0∞) * (Tpre + ∑' y, μ₁ y * T₂ y))
        ((μ₁.bind μ₂).map emb) ∧
      ∀ z ∈ (μ₁.bind μ₂).support, Inv z := by
  obtain ⟨_, _, hstep, hdist, htime⟩ := CodeExecDist.lift_bind (hemb.mono hInv₁) emb
    (ν₂ := μ₂) (T₂' := fun y => (K : ℝ≥0∞) * T₂ y) fun y hy => (ih₂ y hy (hInv₁ y hy)).1
  refine ⟨(hmk hstep).congr_dist hdist ?_, fun z hz => ?_⟩
  · rw [htime, mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add hpre (le_of_eq (tsum_congr fun y => mul_left_comm _ _ _))
  · obtain ⟨y, hy, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih₂ y hy (hInv₁ y hy)).2 z hyz

/-- Lift `CodeExecDist` along `expandCode` with expected-time dilation `K ≥ 1` and additive per-port
peak shift `shift`, requiring `emb` to be injective on `{z | Inv z}` and propagating `Inv` to
`μ.support`. Register-read and condition agreement follow from `hset`. -/
theorem expandCode_execDist [DecidableEq ι] {B₁ B₂ : Basis} {r r' w K : ℕ}
    {fOp : AddressSpace.Op σ B₁ r → AddressSpace.Code σ B₂ r'}
    {fGrow : Fin r → (t : ι) → (σ t).canGrow = true → AddressSpace.Code σ B₂ r'}
    {lift : Fin r → Fin r'}
    (emb : AddressSpace.Data ι r → AddressSpace.Data ι r')
    (Inv : AddressSpace.Data ι r → Prop) (shift : ι → ℕ)
    (hemb : Set.InjOn emb {z | Inv z}) (hK : 1 ≤ K)
    (hfr : ∀ z, Inv z → ∀ p, ((emb z).addressSpaces p).frontier ≤ (z.addressSpaces p).frontier +
      shift p)
    (hset : ∀ z (d : Fin r) v, Inv z → emb (z.set d v) = (emb z).set (lift d) v)
    (hInv_rand : ∀ z (dst src : Fin r) v, Inv z → v ≤ z.regs src → Inv (z.set dst v))
    {peakBound : ι → ℕ}
    (hOp : ∀ o z y, Inv z → (∀ p, (z.addressSpaces p).frontier ≤ peakBound p) →
      o.eval w z = some y →
      Inv y ∧ CodeExecPeak w (fOp o) (emb z)
        (fun z' pk' => z' = emb y ∧ ∀ p, pk' p ≤ (z.addressSpaces p).frontier + shift p) K)
    (hGrow : ∀ d t (ht : (σ t).canGrow = true) z, Inv z →
      (∀ p, Function.update (fun q => (z.addressSpaces q).frontier) t
        ((z.addressSpaces t).frontier + 1) p ≤ peakBound p) →
      Fits w ((z.addressSpaces t).frontier + 1) →
      CodeExecPeak w (fGrow d t ht) (emb z)
        (fun z' pk' => ∃ v t', (z.addressSpaces t).push? v = some t' ∧
          let y := (z.setAddressSpace t t').set d (z.addressSpaces t).frontier
          z' = emb y ∧ Inv y ∧ ∀ p, pk' p ≤ (y.addressSpaces p).frontier + shift p) K)
    {c : AddressSpace.Code σ B₁ r} {x : AddressSpace.Data ι r}
    {T : ℝ≥0∞} {μ : PMF (AddressSpace.Data ι r)}
    (hInv : Inv x) (hc : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (expandCode fOp fGrow lift c) (emb x) (fun p => peakBound p + shift p)
        ((K : ℝ≥0∞) * T) (μ.map emb) ∧
      ∀ y ∈ μ.support, Inv y := by
  have hreg : ∀ z, Inv z → ∀ i : Fin r, (emb z).regs (lift i) = z.regs i := fun z hz i => by
    have hself : z.set i (z.regs i) = z := Data.ext (Function.update_eq_self i z.regs) rfl
    have h := congrArg (fun u => u.regs (lift i)) (hset z i (z.regs i) hz)
    simpa [hself, Data.set] using h
  have hcond (q : Cond r) z (hz : Inv z) :
      (q.rename lift).Holds ⟨(emb z).regs, fun _ => 0⟩ ↔ q.Holds ⟨z.regs, fun _ => 0⟩ :=
    (q.holds_rename _).trans (iff_of_eq (congrArg (fun g => q.Holds ⟨g, _⟩) (funext (hreg z hz))))
  have hK1 : (1 : ℝ≥0∞) ≤ K := Nat.one_le_cast.mpr hK
  have hadd (a c : ℝ≥0∞) : (K : ℝ≥0∞) * a + c ≤ K * (a + c) :=
    (add_le_add le_rfl (le_mul_of_one_le_left' hK1)).trans_eq (mul_add ..).symm
  generalize hpb : peakBound = pb at hc
  induction hc with subst hpb
  | @of_codeExecPeak _ _ y _ _ hd =>
    have hd' := expandCode_execPeak emb Inv shift (fun pk => ∀ p, pk p ≤ peakBound p)
      (fun hle hp p => (hle p).trans (hp p)) hK hfr hcond hOp hGrow hInv hd (fun _ _ h => h.2)
    obtain ⟨_, _, _, _, _, ⟨hy, _⟩, hIy, _⟩ := hd'.exists_post
    refine ⟨(CodeExecDist.of_codeExecPeak (y := emb y) (hd'.mono
        (fun _ _ ⟨_, _, hz, ⟨hzy, hpkb⟩, _, hpk⟩ =>
          ⟨hzy ▸ hz, fun p => (hpk p).trans (Nat.add_le_add_right (hpkb p) _)⟩) le_rfl)).congr_dist
        (PMF.pure_map emb y).symm (by rw [Nat.cast_mul]),
      fun u hu => (PMF.mem_support_pure_iff ..).mp hu ▸ hy ▸ hIy⟩
  | @rand dst src z _ hfr₀ hfit =>
    refine ⟨(CodeExecDist.rand
        (fun p => (hfr z hInv p).trans (Nat.add_le_add_right (hfr₀ p) _))
        (hreg z hInv src ▸ hfit)).congr_dist ?_ (by simpa only [mul_one] using hK1),
      fun y hy => ?_⟩
    · simpa only [PMF.map_comp, Function.comp_def, hset z dst _ hInv] using
        congrArg (fun n => PMF.map (fun k : Fin (n + 1) => (emb z).set (lift dst) k.val)
          (ProbComp.unifFin n).eval) (hreg z hInv src)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact hInv_rand z dst src k.val hInv (Nat.lt_succ_iff.mp k.isLt)
  | mono _ hT ih =>
    exact (ih hInv rfl).imp (fun h => h.mono (mul_le_mul_right hT _)) id
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hI₁⟩ := ih₁ hInv rfl
    exact expandDist_bind hemb le_rfl hI₁ (fun y hy hIy => ih₂ y hy hIy rfl) hc₁.seq
  | branch_pos hcd _ ih =>
    exact (ih hInv rfl).imp (fun h => (h.branch_pos ((hcond _ _ hInv).mpr hcd)).mono (hadd _ 1)) id
  | branch_neg hcd _ ih =>
    exact (ih hInv rfl).imp
      (fun h => (h.branch_neg (mt (hcond _ _ hInv).mp hcd)).mono (hadd _ 2)) id
  | loop_iter hcd _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hI₁⟩ := ih₁ hInv rfl
    exact expandDist_bind hemb (hadd _ 2) hI₁ (fun y hy hIy => ih₂ y hy hIy rfl)
      (CodeExecDist.loop_iter ((hcond _ _ hInv).mpr hcd) hc₁)
  | loopUntil_iter hcd _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hI₁⟩ := ih₁ hInv rfl
    exact expandDist_bind hemb (hadd _ 2) hI₁ (fun y hy hIy => ih₂ y hy hIy rfl)
      (CodeExecDist.loopUntil_iter (mt (hcond _ _ hInv).mp hcd) hc₁)
  | @loop_geometric cond _ _ I Q _ _ B_body p_exit z hp_pos _ hB hinv_l hp_exit hfr₀ hx ih_b =>
    obtain ⟨hl, hsup⟩ := CodeExecDist.loop_geometric_map emb Inv I Q hemb (hcond cond) hp_pos
      (fun u hI hcu hIu => (ih_b u hI hcu hIu rfl).1)
      (fun u hI hcu _ => mul_le_mul_right (hB u hI hcu) (K : ℝ≥0∞))
      (fun u hI hcu _ => hinv_l u hI hcu) (fun u hI hcu hIu => (ih_b u hI hcu hIu rfl).2)
      (fun u hI hcu _ => hp_exit u hI hcu)
      (fun hcz p => (hfr z hInv p).trans (Nat.add_le_add_right (hfr₀ hcz p) _)) hx hInv
    refine ⟨hl.mono ?_, hsup⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_add, ← mul_assoc (K : ℝ≥0∞) (B_body + 2)]
    exact add_le_add (mul_le_mul_left (hadd B_body 2) _) (le_mul_of_one_le_left' hK1)

end Cslib.WordRAM.AddressSpace
