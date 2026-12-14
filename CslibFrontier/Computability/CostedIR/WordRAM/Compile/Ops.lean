/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core
import CslibFrontier.Computability.WordRAM.SymbolicExec -- shake: keep

/-!
# Per-constructor compiler proofs for non-loop `CostedIR.Expr` operations

Proves `CompileSpec` for every non-loop constructor of `CostedIR.Expr`: variables and literals,
arithmetic, comparisons and booleans, conditionals, products, sums, options, local bindings,
atomic operations, `O(1)` list constructors and length, and persistent map lookup/update
(`mGet`/`mSet`).

## Main results

- `compile_var`, `compile_unit`, `compile_bool`, `compile_nat`, `compile_none`, `compile_nil`,
  `compile_mEmpty`: leaves and literals.
- `compile_add`, `compile_sub`, `compile_mulK`, `compile_divK`, `compile_modK`: arithmetic
  operations.
- `compile_lt`, `compile_eqN`, `compile_not`, `compile_and`, `compile_ite`: comparisons,
  booleans, and conditionals.
- `compile_pair`, `compile_fst`, `compile_snd`, `compile_inl`, `compile_inr`, `compile_some`:
  algebraic constructors and projections.
- `compile_caseOpt`, `compile_caseSum`, `compile_caseList`, `compile_letE`: pattern matches and
  `let`-bindings.
- `compile_op`, `compile_cons`, `compile_len`, `compile_mGet`, `compile_mSet`: atomic operations,
  `O(1)` list cons/length, and persistent map lookup/update.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

section OpsLemmas

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}
  (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)

/-! ## Private Helpers -/

private theorem exec_const_res {w : ℕ} (x : Data (totalRegs rOp rMap totalSlots))
    {c : ℕ} (hc : Fits w c) :
    let y := x.set rRes c
    ExecWithin (B := .standard) w (ram[ rRes ← #c ]) x y 1 ∧
      y.regs rHp = x.regs rHp ∧ y.regs rRes = c ∧ y.mem = x.mem :=
  ⟨ExecWithin.const hc, by wram_simp, by wram_simp, rfl⟩

private theorem exec_bool_branch {w : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (cond : Cond (totalRegs rOp rMap totalSlots)) (b : Bool)
    (hcond : cond.Holds y ↔ b = true) (hfit1 : Fits w 1) :
    ∃ z, ExecWithin (B := .standard) w
        (Code.branch cond (ram[ rRes ← #1 ]) (ram[ rRes ← #0 ])) y z 3 ∧
      z.regs rHp = y.regs rHp ∧ z.regs rRes = (if b then 1 else 0) ∧ z.mem = y.mem := by
  cases b with
  | true =>
    exact ⟨y.set rRes 1, (ExecWithin.branch_pos (hcond.2 rfl) (ExecWithin.const hfit1)).mono
      (by omega), by wram_simp, by wram_simp, rfl⟩
  | false =>
    exact ⟨y.set rRes 0, (ExecWithin.branch_neg (fun hc => Bool.false_ne_true (hcond.1 hc))
      (ExecWithin.const (fits_zero w))).mono (by omega), by wram_simp, by simp, rfl⟩

private theorem exec_natK_post {w : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (k : ℕ) (f : BinOp) (lhs rhs : Fin (totalRegs rOp rMap totalSlots)) (hk : Fits w k)
    (hbin : Fits w (f.eval ((y.set rTmp0 k).regs lhs) ((y.set rTmp0 k).regs rhs))) :
    let y₁ := y.set rTmp0 k
    let z := y₁.set rRes (f.eval (y₁.regs lhs) (y₁.regs rhs))
    ExecWithin (B := .standard) w (ram[ rTmp0 ← #k; ⟪.op (.bin f rRes lhs rhs)⟫ ]) y z 2 ∧
      z.regs rHp = y.regs rHp ∧ z.regs rRes = f.eval (y₁.regs lhs) (y₁.regs rhs) ∧
      z.mem = y.mem :=
  ⟨(ExecWithin.const hk).seq (ExecWithin.bin hbin), by wram_simp, by wram_simp, rfl⟩

private theorem run_ext_body (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd)
    {Γ Γ' : List (Ty B)} {u : Ty B} (outer : Expr O Γ u)
    (body : Expr O Γ' u) (hub : UsesKeyOrd keyOrd body)
    {env' : RegEnv Γ' (totalRegs rOp rMap totalSlots)} {next' : ℕ}
    (hB : next' + body.regSlots ≤ totalSlots)
    (specB : CompileSpec R M body hub env' next' hB)
    {w W W₁ ce : ℕ} {x y : Data (totalRegs rOp rMap totalSlots)}
    {ρ : Env S Γ} (ρ' ρE : Env S Γ')
    (hbelow : env'.Below next') (hbdd : y.Bounded w) (hpos : 1 ≤ x.regs rHp)
    (hz : y.regs rZero = 0) (ho : y.regs rOne = 1)
    (hext1 : PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem)
    (hsp1 : y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * ce)
    (hwf' : EnvWellFormed OI keyOrd ρ') (hwfE : EnvWellFormed OI keyOrd ρE)
    (heqEnv : EnvEquiv OI keyOrd ρ' ρE) (hfit' : Env.Fits S W₁ ρ')
    (hrep' : EnvRep OI keyOrd (BRep w) (y.regs rHp) y.mem env' y.regs ρ')
    (heval : outer.eval OI ρ = body.eval OI ρE)
    (hcost : outer.costAt OI ρ = ce + body.costAt OI ρE + 1)
    (hwidth : outer.widthAt OI W ρ = body.widthAt OI W₁ ρE)
    (hW : outer.widthAt OI W ρ ≤ w)
    (hSp : Fits w (x.regs rHp + compileSpaceFactor R M * outer.costAt OI ρ)) :
    ∃ z, ExecWithin w (compileExpr R M body hub env' next' hB)
        y z (compileTimeFactor R M * body.costAt OI ρE) ∧
      CompilePost R M outer w W x z ρ := by
  have hcostEq : body.costAt OI ρ' = body.costAt OI ρE :=
    Expr.costAt_congr_envEquiv hord hcompat body hub hwf' hwfE heqEnv
  have hwidthEq : body.widthAt OI W₁ ρ' = body.widthAt OI W₁ ρE :=
    Expr.widthAt_congr_envEquiv hord hcompat body hub W₁ hwf' hwfE heqEnv
  have hevalEq : SemEquiv OI keyOrd u (body.eval OI ρ') (body.eval OI ρE) :=
    Expr.eval_congr_envEquiv hord hcompat body hub hwf' hwfE heqEnv
  have hSall : compileSpaceFactor R M * outer.costAt OI ρ =
      compileSpaceFactor R M * ce + compileSpaceFactor R M * body.costAt OI ρ' +
        compileSpaceFactor R M := by
    rw [hcost, ← hcostEq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, hez, v', hext2, hsp2, hwfz, heqz, hfitz, hrepz, hvalz⟩ :=
    specB w W₁ y ρ' hbelow hbdd (hpos.trans hext1.le) hz ho hwf' hfit' hrep'
      (hwidthEq.trans_le (hwidth ▸ hW)) (by fits)
  exact ⟨z, hcostEq ▸ hez, v', hext1.trans_frontier hext2, by omega, hwfz,
    heval.symm ▸ heqz.trans hevalEq, hwidth.symm ▸ hwidthEq ▸ hfitz, hrepz, hvalz⟩

/-! ## 1. Variables and Literals -/

/-- Compiled `.var` satisfies `CompileSpec`. -/
theorem compile_var {Γ : List (Ty B)} {t : Ty B} (v : Var Γ t)
    (hu : UsesKeyOrd keyOrd (.var v)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.var v).regSlots ≤ totalSlots) :
    CompileSpec R M (.var v) hu env next h := by
  intro w W x ρ _ _ _ _ _ hwf hfit hrep _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hwfV : WellFormedVal OI keyOrd t (ρ.get v) := EnvWellFormed.get v hwf
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := copy_to_res x (env.get v)
  exact ⟨_, he.mono (by simp only [Expr.costAt]; omega), ρ.get v,
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, hwfV, SemEquiv.refl hwfV,
    Env.fits_get ρ v hfit, hyHp ▸ hyMem ▸ hyRes.symm ▸ (hrep v).1,
    hyHp ▸ hyMem ▸ hyRes.symm ▸ (hrep v).2⟩

/-- Compiled `.unit` satisfies `CompileSpec`. -/
theorem compile_unit {Γ : List (Ty B)} (hu : UsesKeyOrd keyOrd (Expr.unit (Γ := Γ)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.unit (Γ := Γ)).regSlots ≤ totalSlots) :
    CompileSpec R M .unit hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  exact ⟨x.set rRes 0, he.mono (by simp only [Expr.costAt]; omega), (),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    trivial, trivial, trivial, hyRes, trivial⟩

/-- Compiled `.bool` satisfies `CompileSpec`. -/
theorem compile_bool {Γ : List (Ty B)} (b : Bool) (hu : UsesKeyOrd keyOrd (Expr.bool (Γ := Γ) b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.bool (Γ := Γ) b).regSlots ≤ totalSlots) :
    CompileSpec R M (.bool b) hu env next h := by
  intro w W x ρ _ hbdd _ _ ho _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hfitB : Fits w (if b then 1 else 0) := by
    cases b
    · exact fits_zero w
    · simpa only [↓reduceIte, ← ho] using hbdd.1 rOne
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x hfitB
  exact ⟨x.set rRes (if b then 1 else 0), he.mono (by simp only [Expr.costAt]; omega), b,
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    trivial, rfl, trivial, hyRes, trivial⟩

/-- Compiled `.nat` satisfies `CompileSpec`. -/
theorem compile_nat {Γ : List (Ty B)} (n : ℕ) (hu : UsesKeyOrd keyOrd (Expr.nat (Γ := Γ) n))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.nat (Γ := Γ) n).regSlots ≤ totalSlots) :
    CompileSpec R M (.nat n) hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ hW _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength n := RAM.one_le_bitLength n
  have hfitN : Fits w n := fits_of_bitLength_le ((le_max_right ..).trans hW)
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x hfitN
  exact ⟨x.set rRes n, he.mono (by simp only [Expr.costAt]; nlinarith), n,
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, trivial, rfl,
    le_max_right W (RAM.bitLength n), ⟨hyRes, hfitN⟩, trivial⟩

/-- Compiled `.none` satisfies `CompileSpec`. -/
theorem compile_none {Γ : List (Ty B)} {t : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.none (Γ := Γ) (t := t)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.none (Γ := Γ) (t := t)).regSlots ≤ totalSlots) :
    CompileSpec R M .none hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  exact ⟨x.set rRes 0, he.mono (by simp only [Expr.costAt]; omega), none,
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    nofun, Or.inl ⟨rfl, rfl⟩, trivial, hyRes, trivial⟩

/-- Compiled `.nil` satisfies `CompileSpec`. -/
theorem compile_nil {Γ : List (Ty B)} {t : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.nil (Γ := Γ) (t := t)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.nil (Γ := Γ) (t := t)).regSlots ≤ totalSlots) :
    CompileSpec R M .nil hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  refine ⟨x.set rRes 0, he.mono (by simp only [Expr.costAt]; omega), [],
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, nofun, .nil,
    ⟨by simp [Expr.widthAt, RAM.bitLength], nofun⟩, ?_, trivial⟩
  simpa only [ValRep, hyRes] using ListRep.nil

/-- Compiled `.mEmpty` satisfies `CompileSpec`. -/
theorem compile_mEmpty {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.mEmpty (Γ := Γ) (cap := cap) (k := k) (v := v)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mEmpty (Γ := Γ) (cap := cap) (k := k) (v := v)).regSlots ≤ totalSlots) :
    CompileSpec R M .mEmpty hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  refine ⟨x.set rRes 0, he.mono (by simp only [Expr.costAt]; omega), [],
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    ⟨ko, hko, Nat.zero_le _, .nil⟩, ⟨ko, hko, fun _ => rfl⟩,
    ⟨by simp [Expr.widthAt, RAM.bitLength], nofun⟩, ⟨Nat.zero_le _, .nil, 0, ?_⟩, ?_⟩
  · simpa only [hyRes] using MapTreeRep.nil
  · simpa only [hyRes] using ValMapValid.mEmpty hko

/-! ## 2. Arithmetic Operations -/

private theorem compile_natBin {Γ : List (Ty B)} (e a b : Expr O Γ .nat) (f : BinOp)
    (hu : UsesKeyOrd keyOrd e) (hua : UsesKeyOrd keyOrd a) (hub : UsesKeyOrd keyOrd b)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) (hnext : next < totalSlots)
    (ha : next + a.regSlots ≤ totalSlots) (hb : next + 1 + b.regSlots ≤ totalSlots)
    (hcode : compileExpr R M e hu env next h =
      let s0 := slotReg next hnext
      ram[⟪compileExpr R M a hua env next ha⟫; s0 ← rRes;
          ⟪compileExpr R M b hub env (next + 1) hb⟫; ⟪.op (.bin f rRes s0 rRes)⟫])
    (hcost : ∀ ρ, e.costAt OI ρ = a.costAt OI ρ + b.costAt OI ρ + 1)
    (hWa : ∀ W ρ, a.widthAt OI W ρ ≤ e.widthAt OI W ρ)
    (hWb : ∀ W ρ, b.widthAt OI W ρ ≤ e.widthAt OI W ρ)
    (heval : ∀ ρ, e.eval OI ρ = f.eval (a.eval OI ρ) (b.eval OI ρ))
    (hresFit : ∀ W ρ, (Ty.nat).Fits S (a.widthAt OI W ρ) (a.eval OI ρ) →
      (Ty.nat).Fits S (e.widthAt OI W ρ) (e.eval OI ρ))
    (specA : CompileSpec R M a hua env next ha) (specB : CompileSpec R M b hub env (next + 1) hb) :
    CompileSpec R M e hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hSall : compileSpaceFactor R M * e.costAt OI ρ =
      compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ) + compileSpaceFactor R M := by
    rw [hcost, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, he, hzP⟩ := eval_two_seq_cont R M (Tpost := 1) hnext hbelow specA specB
    (.op (.bin f rRes s0 rRes)) (P := fun y => CompilePost R M e w W x y ρ)
    hbdd hpos hz ho hwf hfit hrep ((hWa W ρ).trans hW) ((hWb W ρ).trans hW) (by fits)
    (fun y va vb _ _ _ _ hext hsp _ _ heqa heqb hfita _ hrepa _ hrepb _ _ => by
      dsimp only [SemEquiv] at heqa heqb
      subst heqa
      subst heqb
      have hfitE := hresFit W ρ hfita
      have hbin : Fits w (f.eval (y.regs s0) (y.regs rRes)) := by
        rw [hrepa.1, hrepb.1, ← heval ρ]
        exact fits_of_bitLength_le (hfitE.trans hW)
      set z := y.set rRes (f.eval (y.regs s0) (y.regs rRes))
      have hzHp : z.regs rHp = y.regs rHp := by wram_simp [z]
      refine ⟨z, (Exec.bin (f := f) (d := rRes) hbin).within, e.eval OI ρ, hzHp ▸ hext,
        by omega, trivial, rfl, hfitE,
        ⟨by simp only [z, s0, Data.set_regs_self, hrepa.1, hrepb.1, heval ρ],
          by rwa [hrepa.1, hrepb.1, ← heval ρ] at hbin⟩, trivial⟩)
  rw [hcode]
  exact ⟨z, he.mono (by simp only [hcost, Nat.mul_add, Nat.mul_one]; omega), hzP⟩

/-- Compiled `.add` satisfies `CompileSpec`. -/
theorem compile_add {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.add a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.add a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.add a b) hu env next h :=
  compile_natBin R M (.add a b) a b .add hu hu.left hu.right env next h
    (by simp only [Expr.regSlots] at h; omega) _ _ rfl (fun _ => rfl)
    (fun _ _ => (le_max_left ..).trans (le_max_left ..))
    (fun _ _ => (le_max_right ..).trans (le_max_left ..))
    (fun _ => rfl) (fun _ _ _ => le_max_right ..) specA specB

/-- Compiled `.sub` satisfies `CompileSpec`. -/
theorem compile_sub {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.sub a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.sub a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.sub a b) hu env next h :=
  compile_natBin R M (.sub a b) a b .sub hu hu.left hu.right env next h
    (by simp only [Expr.regSlots] at h; omega) _ _ rfl (fun _ => rfl)
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_right ..) (fun _ => rfl)
    (fun _ _ hfita => (RAM.bitLength_mono (Nat.sub_le _ _)).trans (hfita.trans (le_max_left ..)))
    specA specB

private theorem compile_natK {Γ : List (Ty B)} (e a : Expr O Γ .nat) (k : ℕ) (f : BinOp)
    (lhs rhs : Fin (totalRegs rOp rMap totalSlots)) (hu : UsesKeyOrd keyOrd e)
    (hua : UsesKeyOrd keyOrd a) (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) (ha : next + a.regSlots ≤ totalSlots)
    (hcode : compileExpr R M e hu env next h =
      ram[⟪compileExpr R M a hua env next ha⟫; rTmp0 ← #k; ⟪.op (.bin f rRes lhs rhs)⟫])
    (hcost : ∀ ρ, e.costAt OI ρ = a.costAt OI ρ + RAM.bitLength k)
    (hWa : ∀ W ρ, a.widthAt OI W ρ ≤ e.widthAt OI W ρ)
    (hWk : ∀ W ρ, RAM.bitLength k ≤ e.widthAt OI W ρ)
    (heval : ∀ ρ (y : Data (totalRegs rOp rMap totalSlots)),
      y.regs rRes = a.eval OI ρ →
      f.eval ((y.set rTmp0 k).regs lhs) ((y.set rTmp0 k).regs rhs) = e.eval OI ρ)
    (hresFit : ∀ W ρ, (Ty.nat).Fits S (a.widthAt OI W ρ) (a.eval OI ρ) →
      (Ty.nat).Fits S (e.widthAt OI W ρ) (e.eval OI ρ))
    (specA : CompileSpec R M a hua env next ha) :
    CompileSpec R M e hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength k := RAM.one_le_bitLength k
  have hSall : compileSpaceFactor R M * e.costAt OI ρ =
      compileSpaceFactor R M * a.costAt OI ρ + compileSpaceFactor R M * RAM.bitLength k := by
    rw [hcost, Nat.mul_add]
  have hSp' := hSall ▸ hSp
  obtain ⟨y, he1, va, hext1, hsp1, _, heqa, hfita, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep ((hWa W ρ).trans hW) (by fits)
  dsimp only [SemEquiv] at heqa
  subst heqa
  have hfitK : Fits w k := fits_of_bitLength_le ((hWk W ρ).trans hW)
  have hfitE := hresFit W ρ hfita
  have hvalEq := heval ρ y hrepa.1
  have hbin : Fits w (f.eval ((y.set rTmp0 k).regs lhs) ((y.set rTmp0 k).regs rhs)) := by
    rw [hvalEq]
    exact fits_of_bitLength_le (hfitE.trans hW)
  obtain ⟨he2, hzHp, hzRes, hzMem⟩ := exec_natK_post y k f lhs rhs hfitK hbin
  rw [hcode]
  exact ⟨_, (he1.seq he2).mono (by rw [hcost, Nat.mul_add]; nlinarith), e.eval OI ρ,
    hzHp ▸ hzMem ▸ hext1, by omega, trivial, rfl, hfitE,
    ⟨hzRes.trans hvalEq, fits_of_bitLength_le (hfitE.trans hW)⟩, trivial⟩

/-- Compiled `.mulK` satisfies `CompileSpec`. -/
theorem compile_mulK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.mulK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.mulK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.mulK k a) hu env next h :=
  compile_natK R M (.mulK k a) a k .mul rTmp0 rRes hu hu env next h _ rfl (fun _ => rfl)
    (fun _ _ => le_max_left ..) (fun _ _ => (le_max_left ..).trans (le_max_right ..))
    (fun _ y hy => by wram_simp [BinOp.eval, hy]; rfl)
    (fun _ _ _ => (le_max_right ..).trans (le_max_right ..)) specA

/-- Compiled `.divK` satisfies `CompileSpec`. -/
theorem compile_divK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.divK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.divK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.divK k a) hu env next h :=
  compile_natK R M (.divK k a) a k .div rRes rTmp0 hu hu env next h _ rfl (fun _ => rfl)
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_right ..)
    (fun _ y hy => by wram_simp [BinOp.eval, hy]; rfl)
    (fun _ _ hfita =>
      (RAM.bitLength_mono (Nat.div_le_self _ k)).trans (hfita.trans (le_max_left ..)))
    specA

/-- Compiled `.modK` satisfies `CompileSpec`. -/
theorem compile_modK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.modK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.modK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.modK k a) hu env next h :=
  compile_natK R M (.modK k a) a k .mod rRes rTmp0 hu hu env next h _ rfl (fun _ => rfl)
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_right ..)
    (fun _ y hy => by wram_simp [BinOp.eval, hy]; rfl)
    (fun _ _ hfita => (RAM.bitLength_mono (Nat.mod_le _ k)).trans (hfita.trans (le_max_left ..)))
    specA

/-! ## 3. Comparisons, Booleans, and Conditionals -/

private theorem compile_natCmp {Γ : List (Ty B)} (e : Expr O Γ .bool) (a b : Expr O Γ .nat)
    (mkCond : Fin (totalRegs rOp rMap totalSlots) → Fin (totalRegs rOp rMap totalSlots) →
      Cond (totalRegs rOp rMap totalSlots))
    (hu : UsesKeyOrd keyOrd e) (hua : UsesKeyOrd keyOrd a) (hub : UsesKeyOrd keyOrd b)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) (hnext : next < totalSlots)
    (ha : next + a.regSlots ≤ totalSlots) (hb : next + 1 + b.regSlots ≤ totalSlots)
    (hcode : compileExpr R M e hu env next h =
      let s0 := slotReg next hnext
      ram[⟪compileExpr R M a hua env next ha⟫; s0 ← rRes;
          ⟪compileExpr R M b hub env (next + 1) hb⟫;
          ⟪Code.branch (mkCond s0 rRes) (ram[rRes ← #1]) (ram[rRes ← #0])⟫])
    (hcost : ∀ ρ, e.costAt OI ρ = a.costAt OI ρ + b.costAt OI ρ + 1)
    (hW : ∀ W ρ, e.widthAt OI W ρ = max (a.widthAt OI W ρ) (b.widthAt OI W ρ))
    (hcond : ∀ ρ (y : Data (totalRegs rOp rMap totalSlots)),
      y.regs (slotReg next hnext) = a.eval OI ρ → y.regs rRes = b.eval OI ρ →
      ((mkCond (slotReg next hnext) rRes).Holds y ↔ e.eval OI ρ = true))
    (specA : CompileSpec R M a hua env next ha) (specB : CompileSpec R M b hub env (next + 1) hb) :
    CompileSpec R M e hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWle hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hSall : compileSpaceFactor R M * e.costAt OI ρ =
      compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ) + compileSpaceFactor R M := by
    rw [hcost, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, he, hzP⟩ := eval_two_seq_cont R M (Tpost := 3) hnext hbelow specA specB
    (Code.branch (mkCond s0 rRes) (ram[ rRes ← #1 ]) (ram[ rRes ← #0 ]))
    (P := fun y => CompilePost R M e w W x y ρ) hbdd hpos hz ho hwf hfit hrep
    ((le_max_left ..).trans (hW W ρ ▸ hWle)) ((le_max_right ..).trans (hW W ρ ▸ hWle)) (by fits)
    (fun y va vb _ _ _ _ hext hsp _ _ heqa heqb _ _ hrepa _ hrepb _ _ => by
      dsimp only [SemEquiv] at heqa heqb
      subst heqa
      subst heqb
      obtain ⟨z, hez, hzHp, hzRes, hzMem⟩ := exec_bool_branch y (mkCond s0 rRes) (e.eval OI ρ)
        (hcond ρ y hrepa.1 hrepb.1) (ho ▸ hbdd.1 rOne)
      exact ⟨z, hez, e.eval OI ρ, hzHp ▸ hzMem ▸ hext, by omega, trivial, rfl, trivial,
        hzRes, trivial⟩)
  rw [hcode]
  exact ⟨z, he.mono (by simp only [hcost, Nat.mul_add, Nat.mul_one]; omega), hzP⟩

/-- Compiled `.lt` satisfies `CompileSpec`. -/
theorem compile_lt {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.lt a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.lt a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.lt a b) hu env next h :=
  compile_natCmp R M (.lt a b) a b Cond.lt hu hu.left hu.right env next h
    (by simp only [Expr.regSlots] at h; omega) _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ ha hb => by simp [Cond.Holds, ha, hb, Expr.eval]) specA specB

/-- Compiled `.eqN` satisfies `CompileSpec`. -/
theorem compile_eqN {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.eqN a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.eqN a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.eqN a b) hu env next h :=
  compile_natCmp R M (.eqN a b) a b Cond.eq hu hu.left hu.right env next h
    (by simp only [Expr.regSlots] at h; omega) _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ ha hb => by simp [Cond.Holds, ha, hb, Expr.eval]) specA specB

/-- Compiled `.not` satisfies `CompileSpec`. -/
theorem compile_not {Γ : List (Ty B)} (a : Expr O Γ .bool) (hu : UsesKeyOrd keyOrd (.not a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.not a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.not a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, va, hext1, hsp1, _, heqa, _, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨_, hyz, _, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqa
  subst heqa
  dsimp only [ValRep] at hrepa
  obtain ⟨z, hez, hzHp, hzRes, hzMem⟩ := exec_bool_branch y (.eq rRes rZero) (!(a.eval OI ρ))
    (by cases ha : a.eval OI ρ <;> simp [Cond.Holds, hyz, hrepa, ha]) (ho ▸ hbdd.1 rOne)
  exact ⟨z, (he1.seq hez).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), !(a.eval OI ρ),
    hzHp ▸ hzMem ▸ hext1,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, rfl, trivial, hzRes, trivial⟩

/-- Compiled `.and` satisfies `CompileSpec`. -/
theorem compile_and {Γ : List (Ty B)} (a b : Expr O Γ .bool) (hu : UsesKeyOrd keyOrd (.and a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.and a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env next (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.and a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, va, hext1, hsp1, _, heqa, _, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqa
  cases ha : a.eval OI ρ with
  | false =>
    rw [ha] at heqa
    subst heqa
    dsimp only [ValRep] at hrepa
    obtain ⟨heC, hzHp, hzRes, hzMem⟩ := exec_const_res y (fits_zero w)
    have hcond : (Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepa]
    refine ⟨y.set rRes 0,
      (he1.seq (ExecWithin.branch_pos hcond heC)).mono
        (by simp only [Expr.costAt, Nat.mul_add]; omega),
      false, hzHp ▸ hzMem ▸ hext1,
      by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
      trivial, by simp [SemEquiv, Expr.eval, ha], trivial, hzRes, trivial⟩
  | true =>
    rw [ha] at heqa
    subst heqa
    dsimp only [ValRep] at hrepa
    have hcond : ¬(Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepa]
    obtain ⟨z, he2, vb, hext2, hsp2, _, heqb, _, hrepb, _⟩ :=
      specB w W y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf hfit hrep1
        (by simp only [Expr.widthAt] at hW; omega)
        (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
    dsimp only [SemEquiv] at heqb
    subst heqb
    refine ⟨z,
      (he1.seq (ExecWithin.branch_neg hcond he2)).mono
        (by simp only [Expr.costAt, Nat.mul_add]; omega),
      b.eval OI ρ, hext1.trans_frontier hext2,
      by simp only [Expr.costAt, Nat.mul_add] at hsp1 hsp2 ⊢; omega,
      trivial, by simp [SemEquiv, Expr.eval, ha], trivial, hrepb, trivial⟩

/-- Compiled `.ite` satisfies `CompileSpec`. -/
theorem compile_ite {Γ : List (Ty B)} {t : Ty B} (c : Expr O Γ .bool) (a b : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (.ite c a b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.ite c a b).regSlots ≤ totalSlots)
    (specC : CompileSpec R M c hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specA : CompileSpec R M a hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right.right env next (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.ite c a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, vc, hext1, hsp1, _, heqc, _, hrepc, _⟩ :=
    specC w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep ((le_max_left ..).trans hW)
      (hSp.of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) _))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqc
  have hrun : ∀ (br : Expr O Γ t) (huB : UsesKeyOrd keyOrd br)
      (hB : next + br.regSlots ≤ totalSlots) (specBr : CompileSpec R M br huB env next hB)
      (heval : (Expr.ite c a b).eval OI ρ = br.eval OI ρ)
      (hcost : (Expr.ite c a b).costAt OI ρ = c.costAt OI ρ + br.costAt OI ρ + 1)
      (hwidth : (Expr.ite c a b).widthAt OI W ρ = max (c.widthAt OI W ρ) (br.widthAt OI W ρ))
      (hstep : ∀ z, ExecWithin w (compileExpr R M br huB env next hB) y z
          (compileTimeFactor R M * br.costAt OI ρ) →
        ExecWithin w (ram[
          if rRes = rZero then
            [ ⟪compileExpr R M b hu.right.right env next
                (by simp only [Expr.regSlots] at h; omega)⟫ ]
          else
            [ ⟪compileExpr R M a hu.right.left env next
                (by simp only [Expr.regSlots] at h; omega)⟫ ] ])
          y z (compileTimeFactor R M * br.costAt OI ρ + 2)),
      ∃ z, ExecWithin w (compileExpr R M (.ite c a b) hu env next h) x z
          (compileTimeFactor R M * (Expr.ite c a b).costAt OI ρ) ∧
        CompilePost R M (.ite c a b) w W x z ρ := by
    intro br huB hB specBr heval hcost hwidth hstep
    have hmul : ∀ f : ℕ, f * (Expr.ite c a b).costAt OI ρ =
        f * c.costAt OI ρ + f * br.costAt OI ρ + f := fun f => by
      rw [hcost, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hSall := hmul (compileSpaceFactor R M)
    have hTall := hmul (compileTimeFactor R M)
    have hSp' := hSall ▸ hSp
    obtain ⟨z, he2, v', hext2, hsp2, hwfv, heqv, hfitv, hrepv, hvalv⟩ :=
      specBr w W y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf hfit hrep1
        ((le_max_right ..).trans (hwidth ▸ hW)) (by fits)
    exact ⟨z, (he1.seq (hstep z he2)).mono (by omega), v', hext1.trans_frontier hext2,
      by omega, hwfv, heval ▸ heqv,
      Ty.fits_mono (hwidth ▸ le_max_right ..) _ _ hfitv, hrepv, hvalv⟩
  cases hc : c.eval OI ρ with
  | false =>
    rw [hc] at heqc
    subst heqc
    dsimp only [ValRep] at hrepc
    exact hrun b hu.2.2 _ specB (by simp [Expr.eval, hc]) (by simp [Expr.costAt, hc])
      (by simp [Expr.widthAt, hc]) fun z he2 =>
        (ExecWithin.branch_pos (by simp [Cond.Holds, hyz, hrepc]) he2).mono (by omega)
  | true =>
    rw [hc] at heqc
    subst heqc
    dsimp only [ValRep] at hrepc
    exact hrun a hu.2.1 _ specA (by simp [Expr.eval, hc]) (by simp [Expr.costAt, hc])
      (by simp [Expr.widthAt, hc]) fun z he2 =>
        ExecWithin.branch_neg (by simp [Cond.Holds, hyz, hrepc]) he2

/-! ## 4. Algebraic Constructors and Projections -/

/-- Compiled `.pair` satisfies `CompileSpec`. -/
theorem compile_pair {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ t) (b : Expr O Γ u)
    (hu : UsesKeyOrd keyOrd (.pair a b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.pair a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.pair a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hSall : compileSpaceFactor R M * (Expr.pair a b).costAt OI ρ =
      compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ) + compileSpaceFactor R M := by
    simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, he, hpost⟩ :=
    eval_two_seq_cont R M (Tpost := 7) hnext hbelow specA specB
      (allocWords rHp rRes rTmp0 rOne ![s0, rRes])
      (P := fun y => CompilePost R M (.pair a b) w W x y ρ)
      hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (by fits)
      (fun y va vb _ hposy _ hoy hext hsp hwfa hwfb heqa heqb hfita hfitb hrepa hvala hrepb
          hvalb _ => by
        obtain ⟨z, hez, hzHp, hext2, hzRep, hzVal, _⟩ :=
          ValMapValid.allocWords_pair rHp rRes rTmp0 rOne s0 rRes y hposy
            (by simp [Fin.ext_iff]) (lt_ten_ne_slot (by simp) next hnext).symm
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) hoy (by fits)
            hrepa hrepb hvala hvalb
        exact ⟨z, hez.within, (va, vb), hext.trans_frontier hext2, by omega,
          ⟨hwfa, hwfb⟩, ⟨heqa, heqb⟩,
          ⟨Ty.fits_mono (le_max_left ..) _ _ hfita,
           Ty.fits_mono (le_max_right ..) _ _ hfitb⟩, hzRep, hzVal⟩)
  exact ⟨z, he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega), hpost⟩

/-- Compiled `.fst` satisfies `CompileSpec`. -/
theorem compile_fst {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ (.prod t u))
    (hu : UsesKeyOrd keyOrd (.fst a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.fst a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.fst a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, ⟨va, vb⟩, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨he2, hrep2⟩ := ValRep.load_fst rRes rRes y hrepa
  set z := y.set rRes (y.mem (y.regs rRes))
  have hzHp : z.regs rHp = y.regs rHp := by wram_simp [z]
  exact ⟨z, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), va,
    hzHp ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfa.1, heqa.1, hfita.1,
    hzHp ▸ (Data.set_regs_self y rRes _).symm ▸ hrep2,
    hzHp ▸ (Data.set_regs_self y rRes _).symm ▸ hvala.1⟩

/-- Compiled `.snd` satisfies `CompileSpec`. -/
theorem compile_snd {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ (.prod t u))
    (hu : UsesKeyOrd keyOrd (.snd a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.snd a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.snd a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, ⟨va, vb⟩, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨-, hb, -, _, bW, hcell, _, hbv⟩ := hrepa
  have h1 : y.mem (y.regs rRes + 1) = bW := by simpa [Block.Realizes, Block.read] using hcell 1
  obtain ⟨z, he2, hzMem, hzRes, hzRegs⟩ := readAt_offset1_exec (w := w) rRes rRes rTmp0 rOne y hyo
    (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  have hzHp : z.regs rHp = y.regs rHp :=
    hzRegs rHp (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  exact ⟨z, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), vb,
    hzHp ▸ hzMem ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfa.2, heqa.2, hfita.2,
    hzHp ▸ hzMem ▸ hzRes.symm ▸ h1.symm ▸ hbv,
    hzHp ▸ hzMem ▸ hzRes.symm ▸ hvala.2⟩

private theorem compile_sumInj {Γ : List (Ty B)} {t u s : Ty B} (isRight : Bool)
    (e : Expr O Γ (.sum t u)) (a : Expr O Γ s) (inj : s.denote S → (Ty.sum t u).denote S)
    (hu : UsesKeyOrd keyOrd e) (hua : UsesKeyOrd keyOrd a)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) (ha : next + a.regSlots ≤ totalSlots)
    (hcode : compileExpr R M e hu env next h =
      ram[⟪compileExpr R M a hua env next ha⟫;
          ⟪allocSum isRight rHp rRes rTmp0 rTmp1 rOne rRes⟫])
    (hcost : ∀ ρ, e.costAt OI ρ = a.costAt OI ρ + 1)
    (hW : ∀ W ρ, e.widthAt OI W ρ = a.widthAt OI W ρ)
    (hwfInj : ∀ v, WellFormedVal OI keyOrd s v → WellFormedVal OI keyOrd (.sum t u) (inj v))
    (heqInj : ∀ ρ v, SemEquiv OI keyOrd s v (a.eval OI ρ) →
      SemEquiv OI keyOrd (.sum t u) (inj v) (e.eval OI ρ))
    (hfitInj : ∀ W v, s.Fits S W v → (Ty.sum t u).Fits S W (inj v))
    (halloc : ∀ w (y : Data (totalRegs rOp rMap totalSlots)) v,
      1 ≤ y.regs rHp → y.regs rOne = 1 → Fits w (y.regs rHp + 2) →
      ValRep (BRep w) (y.regs rHp) y.mem s v (y.regs rRes) →
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem s v (y.regs rRes) →
      ∃ z, Exec w (allocSum isRight rHp rRes rTmp0 rTmp1 rOne rRes) y z 8 ∧
        z.regs rHp = y.regs rHp + 2 ∧
        PrefixFrame (y.regs rHp) (y.regs rHp) (z.regs rHp) y.mem z.mem ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.sum t u) (inj v) (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.sum t u) (inj v) (z.regs rRes))
    (specA : CompileSpec R M a hua env next ha) :
    CompileSpec R M e hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWle hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hSall : compileSpaceFactor R M * e.costAt OI ρ =
      compileSpaceFactor R M * a.costAt OI ρ + compileSpaceFactor R M := by
    rw [hcost, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨y, he1, va, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep (hW W ρ ▸ hWle) (by fits)
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzHp, hext2, hzRep, hzVal⟩ :=
    halloc w y va (hpos.trans hext1.le) hyo (by fits) hrepa hvala
  rw [hcode]
  exact ⟨z, (he1.seq he2.within).mono (by rw [hcost, Nat.mul_add]; omega), inj va,
    hext1.trans_frontier hext2, by omega,
    hwfInj va hwfa, heqInj ρ va heqa, hW W ρ ▸ hfitInj _ va hfita, hzRep, hzVal⟩

/-- Compiled `.inl` satisfies `CompileSpec`. -/
theorem compile_inl {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (Expr.inl (u := u) a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.inl (u := u) a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.inl a) hu env next h :=
  compile_sumInj R M false (.inl a) a Sum.inl hu hu env next h _ rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ h => h) (fun _ v hv => Or.inl ⟨v, _, rfl, rfl, hv⟩) (fun _ _ h => h)
    (fun _ y _ hpos hyo hfit hrep hval =>
      let ⟨z, he, hhp, hext, hr, hv, _⟩ :=
        ValMapValid.allocSum_inl (u := u) rHp rRes rTmp0 rTmp1 rOne rRes y hpos
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) hyo hfit hrep hval
      ⟨z, he, hhp, hext, hr, hv⟩) specA

/-- Compiled `.inr` satisfies `CompileSpec`. -/
theorem compile_inr {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ u)
    (hu : UsesKeyOrd keyOrd (Expr.inr (t := t) a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.inr (t := t) a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.inr a) hu env next h :=
  compile_sumInj R M true (.inr a) a Sum.inr hu hu env next h _ rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ h => h) (fun _ v hv => Or.inr ⟨v, _, rfl, rfl, hv⟩) (fun _ _ h => h)
    (fun _ y _ hpos hyo hfit hrep hval =>
      let ⟨z, he, hhp, hext, hr, hv, _⟩ :=
        ValMapValid.allocSum_inr (t := t) rHp rRes rTmp0 rTmp1 rOne rRes y hpos
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) hyo hfit hrep hval
      ⟨z, he, hhp, hext, hr, hv⟩) specA

/-- Compiled `.some` satisfies `CompileSpec`. -/
theorem compile_some {Γ : List (Ty B)} {t : Ty B} (a : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (.some a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.some a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.some a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hSall : compileSpaceFactor R M * (Expr.some a).costAt OI ρ =
      compileSpaceFactor R M * a.costAt OI ρ + compileSpaceFactor R M := by
    simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨y, he1, va, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW (by fits)
  obtain ⟨_, hyz, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzHp, -, hext2, hzRep, hzVal⟩ :=
    allocSome_scratch rRes (by simp [Fin.ext_iff]) y (hpos.trans hext1.le) hyz hyo
      (by fits) hrepa hvala
  exact ⟨z, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), some va,
    hext1.trans_frontier hext2, by omega,
    fun _ h => by cases h; exact hwfa, Or.inr ⟨va, a.eval OI ρ, rfl, rfl, heqa⟩, hfita, hzRep,
    hzVal⟩

/-! ## 5. Pattern Matches and `let`-Bindings -/

/-- Compiled `.caseOpt` satisfies `CompileSpec`. -/
theorem compile_caseOpt (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (e : Expr O Γ (.opt t))
    (n : Expr O Γ u) (s : Expr O (t :: Γ) u) (hu : UsesKeyOrd keyOrd (.caseOpt e n s))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseOpt e n s).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specN : CompileSpec R M n hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specS : CompileSpec R M s hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseOpt e n s) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI n _ ρ).trans hW
    · exact (Expr.le_widthAt OI s _ _).trans hW
  obtain ⟨y, he1, ve, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  rcases heqe with ⟨hve, hee⟩ | ⟨a', a, hve, hee, haEq⟩
  · rw [hve] at hrepe
    dsimp only [ValRep] at hrepe
    obtain ⟨z, he2, hpost⟩ := run_ext_body R M hord hcompat (.caseOpt e n s) n hu.2.1 _ specN
      ρ ρ hbelow hbdd1 hpos hyz hyo hext1 hsp1 hwf hwf (EnvEquiv.refl hwf)
      (Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit) hrep1
      (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee]) hW hSp
    exact ⟨z, (he1.seq (ExecWithin.branch_pos (by simp [Cond.Holds, hyz, hrepe]) he2)).mono
      (by simp only [Expr.costAt, hee, Nat.mul_add]; omega), hpost⟩
  · rw [hve] at hwfe hfite hrepe hvale
    rw [hee] at hwfeE
    have hcond : ¬(Cond.eq rRes rZero).Holds y := by
      obtain ⟨hposP, _⟩ := hrepe
      simp only [Cond.Holds, hyz]
      omega
    let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
    have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 → i ≠ s0 :=
      fun _ hi => lt_ten_ne_slot hi next hnext
    obtain ⟨heL, hrepA⟩ := ValRep.load_some s0 rRes y hrepe
    set y2 := y.set s0 (y.mem (y.regs rRes))
    have hy2Hp : y2.regs rHp = y.regs rHp := by wram_simp [y2, hten]
    obtain ⟨z, heS, hpost⟩ := run_ext_body R M hord hcompat (.caseOpt e n s) s hu.2.2 _ specS
      (.cons a' ρ) (.cons a ρ)
      (RegEnv.Below.cons (hbelow.mono (Nat.le_succ _)) hnext (Nat.lt_succ_self _))
      (heL.within.bounded hbdd1) hpos (by wram_simp [y2, hten, hyz])
      (by wram_simp [y2, hten, hyo]) (hy2Hp ▸ hext1) (hy2Hp ▸ hsp1)
      ⟨hwfe a' rfl, hwf⟩ ⟨hwfeE a rfl, hwf⟩ ⟨haEq, EnvEquiv.refl hwf⟩
      ⟨hfite, Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit⟩
      (EnvRep.cons (hy2Hp ▸ (Data.set_regs_self y s0 _).symm ▸ hrepA)
        (hy2Hp ▸ (Data.set_regs_self y s0 _).symm ▸ hvale)
        (hy2Hp ▸ hrep1.set_slot hbelow hnext le_rfl _))
      (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee]) hW hSp
    exact ⟨z, (he1.seq (ExecWithin.branch_neg hcond (heL.within.seq heS))).mono
      (by simp only [Expr.costAt, hee, Nat.mul_add]; omega), hpost⟩

/-- Compiled `.caseSum` satisfies `CompileSpec`. -/
theorem compile_caseSum (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u v : Ty B} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) (hu : UsesKeyOrd keyOrd (.caseSum e l r))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseSum e l r).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specL : CompileSpec R M l hu.right.left
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specR : CompileSpec R M r hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseSum e l r) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI l _ _).trans hW
    · exact (Expr.le_widthAt OI r _ _).trans hW
  obtain ⟨y, he1, ve, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 →
      ∀ (k : ℕ) (hk : k < totalSlots), i ≠ slotReg k hk := fun _ hi k hk => lt_ten_ne_slot hi k hk
  have hresBound : y.regs rRes + 2 ≤ y.regs rHp := by
    cases ve with
    | inl _ => exact hrepe.2.1
    | inr _ => exact hrepe.2.1
  have hfitHp : Fits w (y.regs rHp) := by simp only [Expr.costAt, Nat.mul_add] at hSp; fits
  obtain ⟨heTag, htagVal⟩ := ValRep.load_sum_tag rTmp0 rRes y hrepe
  set y2 := y.set rTmp0 (y.mem (y.regs rRes))
  have hy2Res : y2.regs rRes = y.regs rRes := by wram_simp [y2]
  obtain ⟨y3, hePay, hy3Mem, hy3s0, hy3Regs⟩ :=
    readAt_offset1_exec (w := w) s0 rRes rTmp1 rOne y2
      (by wram_simp [y2, hyo]) (hy2Res.symm ▸ by fits)
  have hy3lt : ∀ i : Fin _, i.val < 10 → i ≠ rTmp0 → i ≠ rTmp1 → y3.regs i = y.regs i :=
    fun i hi h0 h1 =>
      (hy3Regs i (hten i hi next hnext) h1).trans (Data.set_regs_of_ne h0 _)
  have hy3Hp : y3.regs rHp = y.regs rHp :=
    hy3lt rHp (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hy3z : y3.regs rZero = 0 :=
    (hy3lt rZero (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hyz
  have hy3o : y3.regs rOne = 1 :=
    (hy3lt rOne (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hyo
  have hy3t0 : y3.regs rTmp0 = if ve.isRight then 1 else 0 :=
    ((hy3Regs rTmp0 (hten rTmp0 (by simp) next hnext) (by simp [Fin.ext_iff])).trans
      (Data.set_regs_self y rTmp0 _)).trans htagVal
  have hy3s0' : y3.regs s0 = y.mem (y.regs rRes + 1) := by
    simpa only [y2, Data.set_mem, hy2Res] using hy3s0
  have hy3Env : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem env y3.regs ρ :=
    hrep1.frame_regs hbelow (hy3Hp ▸ hy3Mem ▸ PrefixFrame.refl le_rfl) fun k hk hlt =>
      (hy3Regs _ (slotReg_ne_of_ne hk hnext (by omega)) (hten rTmp1 (by simp) k hk).symm).trans
        (Data.set_regs_of_ne (hten rTmp0 (by simp) k hk).symm _)
  have hbdd3 : y3.Bounded w := hePay.within.bounded (heTag.within.bounded hbdd1)
  have hrunArm : ∀ {s : Ty B} (br : Expr O (s :: Γ) v) (huB : UsesKeyOrd keyOrd br)
      (hB : next + 1 + br.regSlots ≤ totalSlots)
      (specB : CompileSpec R M br huB (RegEnv.cons s0 env) (next + 1) hB)
      {a' a : s.denote S} (hcell : ∃ aW, (Block.mk (y.regs rRes) 2).Realizes y.mem
        ![if ve.isRight then 1 else 0, aW] ∧ ValRep (BRep w) (y.regs rHp) y.mem s a' aW)
      (hwf' : WellFormedVal OI keyOrd s a') (hwfE' : WellFormedVal OI keyOrd s a)
      (haEq : SemEquiv OI keyOrd s a' a) (hfit' : s.Fits S (e.widthAt OI W ρ) a')
      (hval' : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem s a' (y.mem (y.regs rRes + 1)))
      (heval : (Expr.caseSum e l r).eval OI ρ = br.eval OI (.cons a ρ))
      (hcost : (Expr.caseSum e l r).costAt OI ρ = e.costAt OI ρ + br.costAt OI (.cons a ρ) + 1)
      (hwidth : (Expr.caseSum e l r).widthAt OI W ρ = br.widthAt OI (e.widthAt OI W ρ) (.cons a ρ))
      (hbr : ∀ z, ExecWithin w (compileExpr R M br huB (RegEnv.cons s0 env) (next + 1) hB) y3 z
            (compileTimeFactor R M * br.costAt OI (.cons a ρ)) →
          ExecWithin w (ram[
            if rTmp0 = rZero then
              [ ⟪compileExpr R M l hu.right.left (RegEnv.cons s0 env) (next + 1)
                  (by simp only [Expr.regSlots] at h; omega)⟫ ]
            else
              [ ⟪compileExpr R M r hu.right.right (RegEnv.cons s0 env) (next + 1)
                  (by simp only [Expr.regSlots] at h; omega)⟫ ] ])
            y3 z (compileTimeFactor R M * br.costAt OI (.cons a ρ) + 2)),
      ∃ z, ExecWithin w (compileExpr R M (.caseSum e l r) hu env next h) x z
          (compileTimeFactor R M * (Expr.caseSum e l r).costAt OI ρ) ∧
        CompilePost R M (.caseSum e l r) w W x z ρ := by
    intro s br huB hB specB a' a ⟨aW, hc, haRep⟩ hwf' hwfE' haEq hfit' hval' heval hcost hwidth hbr
    have h1 : y.mem (y.regs rRes + 1) = aW := by simpa [Block.Realizes, Block.read] using hc 1
    obtain ⟨z, heB, hpost⟩ := run_ext_body R M hord hcompat (.caseSum e l r) br huB _ specB
      (.cons a' ρ) (.cons a ρ)
      (RegEnv.Below.cons (hbelow.mono (Nat.le_succ _)) hnext (Nat.lt_succ_self _))
      hbdd3 hpos hy3z hy3o (hy3Hp ▸ hy3Mem ▸ hext1) (hy3Hp ▸ hsp1) ⟨hwf', hwf⟩ ⟨hwfE', hwf⟩
      ⟨haEq, EnvEquiv.refl hwf⟩ ⟨hfit', Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit⟩
      (EnvRep.cons (hy3Hp ▸ hy3Mem ▸ hy3s0'.symm ▸ h1.symm ▸ haRep)
        (hy3Hp ▸ hy3Mem ▸ hy3s0'.symm ▸ hval') hy3Env)
      heval hcost hwidth hW hSp
    exact ⟨z, (he1.seq (heTag.within.seq (hePay.within.seq (hbr z heB)))).mono (by
      rw [hcost, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega), hpost⟩
  rcases heqe with ⟨a', a, hve, hee, haEq⟩ | ⟨b', b, hve, hee, hbEq⟩
  · subst hve
    rw [hee] at hwfeE
    obtain ⟨-, -, -, aW, hc, haRep⟩ := hrepe
    exact hrunArm l hu.2.1 _ specL ⟨aW, hc, haRep⟩ hwfe hwfeE haEq hfite hvale
      (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee])
      fun z heL =>
        (ExecWithin.branch_pos (by simp [Cond.Holds, hy3t0, hy3z]) heL).mono (by omega)
  · subst hve
    rw [hee] at hwfeE
    obtain ⟨-, -, -, bW, hc, hbRep⟩ := hrepe
    exact hrunArm r hu.2.2 _ specR ⟨bW, hc, hbRep⟩ hwfe hwfeE hbEq hfite hvale
      (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee])
      fun z heR => ExecWithin.branch_neg (by simp [Cond.Holds, hy3t0, hy3z]) heR

/-- Compiled `.caseList` satisfies `CompileSpec`. -/
theorem compile_caseList (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {t u : Ty B}
    (e : Expr O Γ (.list t)) (n : Expr O Γ u) (c : Expr O (t :: .list t :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.caseList e n c))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseList e n c).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specN : CompileSpec R M n hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specC : CompileSpec R M c hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega))
        (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env))
      (next + 2) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseList e n c) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have h2 : 2 ≤ (Expr.caseList e n c).regSlots :=
    le_max_of_le_right (le_max_of_le_right (Nat.le_add_right 2 _))
  have hnext : next < totalSlots := by omega
  have hnext1 : next + 1 < totalSlots := by omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI n _ ρ).trans hW
    · exact (Expr.le_widthAt OI c _ _).trans hW
  obtain ⟨y, he1, ve, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (hSp.of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) _))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  cases hee : e.eval OI ρ with
  | nil =>
    rw [hee] at heqe
    cases heqe
    have hres0 : y.regs rRes = 0 := by
      generalize y.regs rRes = p at hrepe ⊢
      cases hrepe
      rfl
    obtain ⟨z, he2, hpost⟩ := run_ext_body R M hord hcompat (.caseList e n c) n hu.2.1 _ specN
      ρ ρ hbelow hbdd1 hpos hyz hyo hext1 hsp1 hwf hwf (EnvEquiv.refl hwf)
      (Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit) hrep1
      (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee]) hW hSp
    exact ⟨z, (he1.seq (ExecWithin.branch_pos (by simp [Cond.Holds, hyz, hres0]) he2)).mono
      (by simp only [Expr.costAt, hee, Nat.mul_add, Nat.mul_one]; omega), hpost⟩
  | cons a tl =>
    rw [hee] at heqe hwfeE
    cases heqe with
    | cons haEq htlEq =>
      rename_i a' tl'
      have hposP : 1 ≤ y.regs rRes := match hrepe with | .cons hposP .. => hposP
      have hcond : ¬(Cond.eq rRes rZero).Holds y := by simp only [Cond.Holds, hyz]; omega
      let sHd : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
      let sTl : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
      obtain ⟨y3, hePop, hbdd3, hy3Mem, hy3, hy3Hd, hy3HdVal, hy3Tl, hy3TlVal⟩ :=
        load_cons_exec rRes sHd sTl (lt_ten_ne_slot (by simp) next hnext)
          (slotReg_ne_of_ne hnext hnext1 (by omega)) (lt_ten_ne_slot (by simp) next hnext)
          (lt_ten_ne_slot (by simp) next hnext).symm y hbdd1 hyo (hbdd1.1 rHp) hrepe hvale
      have hy3lt : ∀ i : Fin _, i.val < 3 → y3.regs i = y.regs i := fun i hi =>
        hy3 i (lt_ten_ne_slot (by omega) next hnext) (lt_ten_ne_slot (by omega) (next + 1) hnext1)
          (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hi)))
      have hy3Hp : y3.regs rHp = y.regs rHp := hy3lt rHp (by simp)
      have hy3Env : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem env y3.regs ρ :=
        hrep1.frame_regs hbelow (hy3Hp ▸ hy3Mem ▸ PrefixFrame.refl le_rfl)
          fun k hk hlt => hy3 _ (slotReg_ne_of_ne hk hnext (by omega))
            (slotReg_ne_of_ne hk hnext1 (by omega)) (lt_ten_ne_slot (by simp) k hk).symm
      obtain ⟨z, heC, hpost⟩ := run_ext_body R M hord hcompat (.caseList e n c) c hu.2.2 _ specC
        (.cons a' (.cons tl' ρ)) (.cons a (.cons tl ρ))
        (RegEnv.Below.cons
          (RegEnv.Below.cons (hbelow.mono (by omega)) hnext1 (by omega)) hnext (by omega))
        hbdd3 hpos ((hy3lt rZero (by simp)).trans hyz) ((hy3lt rOne (by simp)).trans hyo)
        (hy3Hp ▸ hy3Mem ▸ hext1) (hy3Hp ▸ hsp1)
        ⟨hwfe a' List.mem_cons_self, fun x hx => hwfe x (List.mem_cons_of_mem _ hx), hwf⟩
        ⟨hwfeE a List.mem_cons_self, fun x hx => hwfeE x (List.mem_cons_of_mem _ hx), hwf⟩
        ⟨haEq, htlEq, EnvEquiv.refl hwf⟩
        ⟨hfite.2 a' List.mem_cons_self, Ty.fits_of_sublist (List.sublist_cons_self a' tl') hfite,
          Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit⟩
        (EnvRep.cons (hy3Hp ▸ hy3Mem ▸ hy3Hd) (hy3Hp ▸ hy3Mem ▸ hy3HdVal)
          (EnvRep.cons (hy3Hp ▸ hy3Mem ▸ hy3Tl) (hy3Hp ▸ hy3Mem ▸ hy3TlVal) hy3Env))
        (by simp [Expr.eval, hee]) (by simp [Expr.costAt, hee]) (by simp [Expr.widthAt, hee]) hW hSp
      exact ⟨z, (he1.seq (ExecWithin.branch_neg hcond (hePop heC))).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add, Nat.mul_one]; omega), hpost⟩

/-- Compiled `.letE` satisfies `CompileSpec`. -/
theorem compile_letE (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (e : Expr O Γ t) (b : Expr O (t :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.letE e b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.letE e b).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.letE e b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, ve, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      ((Expr.le_widthAt OI b _ _).trans hW)
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨heS, hbdd2, hy2Hp, hy2z, hy2o, hy2Mem, _, hs0Rep, hs0Val, hrep2, -⟩ :=
    save_res_slot hbelow hnext hbdd1 hyz hyo hrep1 hrepe hvale
  obtain ⟨z, heB, hpost⟩ := run_ext_body R M hord hcompat (.letE e b) b hu.2 _ specB
    (.cons ve ρ) (.cons (e.eval OI ρ) ρ)
    (RegEnv.Below.cons (hbelow.mono (Nat.le_succ _)) hnext (Nat.lt_succ_self _))
    hbdd2 hpos hy2z hy2o (hy2Hp ▸ hy2Mem ▸ hext1) (hy2Hp ▸ hsp1)
    ⟨hwfe, hwf⟩ ⟨Expr.eval_wellFormed hord hcompat e hu.1 hwf, hwf⟩
    ⟨heqe, EnvEquiv.refl hwf⟩ ⟨hfite, Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit⟩
    (EnvRep.cons hs0Rep hs0Val hrep2) rfl rfl rfl hW hSp
  exact ⟨z, (he1.seq (heS.seq heB)).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), hpost⟩

/-! ## 6. Atomic Operations, List Constructors, and Persistent Maps -/

/-- Compiled `.op` satisfies `CompileSpec`. -/
theorem compile_op (hO : OI.SizeHonest) (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) (hOpValid : OpsMapValid OI keyOrd BRep)
    {Γ : List (Ty B)} (o : O.Op) (a : Expr O Γ (O.dom o)) (hu : UsesKeyOrd keyOrd (.op o a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.op o a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.op o a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hSR : R.spaceFactor ≤ compileSpaceFactor R M := (le_max_left ..).trans (le_max_right ..)
  have hTR : R.timeFactor + 6 ≤ compileTimeFactor R M := (le_max_left ..).trans (le_max_right ..)
  have hcost : (Expr.op o a).costAt OI ρ = a.costAt OI ρ + (O.cost o + 1) := by
    simp only [Expr.costAt]
    omega
  have hspMul : R.spaceFactor * (O.cost o + 1) ≤ compileSpaceFactor R M * (O.cost o + 1) :=
    Nat.mul_le_mul_right _ hSR
  have hspSum : compileSpaceFactor R M * (Expr.op o a).costAt OI ρ =
      compileSpaceFactor R M * a.costAt OI ρ + compileSpaceFactor R M * (O.cost o + 1) := by
    rw [hcost, Nat.mul_add]
  have hSp' := hspSum ▸ hSp
  obtain ⟨y, he1, va, hext1, hsp1, hwfa, heqa, hfita, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by fits)
  obtain ⟨hbdd1, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hnd := R.inputRegs_nodup.map (opBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, ← ne_eq] at hnd
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 →
      ∀ j : Fin rOp, i ≠ opBank j := fun _ hi j => lt_ten_ne_opBank hi j
  let R' := R.rename opBank (opBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  apply WP.exists_execWithin
  apply WP.seq
  refine WP.of_execWithin he1 ?_
  wram_exec [hnd, hten]
  refine WP.name fun y4 hy4 => ?_
  have hy4Hp : y4.regs (opBank R.hpReg) = y.regs rHp := by wram_simp [hy4, hnd, hten]
  have hy4Arg : y4.regs (opBank R.argReg) = y.regs rRes := by wram_simp [hy4, hnd, hten]
  have hy4Mem : y4.mem = y.mem := by
    rw [hy4]
    rfl
  have hbdd4 : y4.Bounded w := by
    rw [hy4]
    wram_bounded
  obtain ⟨y5, heOp, hextOp, hspOp, hrepOp⟩ :=
    R'.exec w o y4 va (a.widthAt OI W ρ) hbdd4
      (hy4Hp ▸ hpos.trans hext1.le) (by wram_simp [hy4, hyo, hnd, hten]) hfita hW
      (hy4Hp ▸ hy4Arg ▸ hy4Mem ▸ hrepa)
      (by
        dsimp only [R', UniformOpsRealization.rename]
        rw [hy4Hp]
        fits)
  dsimp only [R', UniformOpsRealization.rename] at heOp hextOp hspOp hrepOp
  rw [hy4Hp] at hspOp
  refine WP.of_execWithin heOp ?_
  wram_exec [hten]
  have htm : (R.timeFactor + 6) * (O.cost o + 1) ≤ compileTimeFactor R M * (O.cost o + 1) :=
    Nat.mul_le_mul_right _ hTR
  have htmSum : compileTimeFactor R M * (Expr.op o a).costAt OI ρ =
      compileTimeFactor R M * a.costAt OI ρ + compileTimeFactor R M * (O.cost o + 1) := by
    rw [hcost, Nat.mul_add]
  have hzRep : ValRep (BRep w)
      (((y5.set rHp (y5.regs (opBank R.hpReg))).set rRes
        (y5.regs (opBank R.resReg))).regs rHp)
      y5.mem (O.cod o) (OI.eval o va)
      (((y5.set rHp (y5.regs (opBank R.hpReg))).set rRes
        (y5.regs (opBank R.resReg))).regs rRes) := by
    wram_simp [hten]
    exact hrepOp
  refine ⟨by
      rw [htmSum]
      rw [Nat.add_mul] at htm
      omega,
    OI.eval o va,
    hext1.trans_frontier (by
      wram_simp [hten]
      exact hy4Hp ▸ hy4Mem ▸ hextOp),
    by wram_simp [hten]; omega, hcompat.wellFormed_cod o va hwfa,
    hcompat.respects_equiv o va (a.eval OI ρ) hwfa
      (Expr.eval_wellFormed hord hcompat a hu hwf) heqa,
    hO o va (a.widthAt OI W ρ) hfita, hzRep, hOpValid w o _ _ va _ hzRep⟩

/-- Compiled `.cons` satisfies `CompileSpec`. -/
theorem compile_cons {Γ : List (Ty B)} {t : Ty B} (a : Expr O Γ t) (l : Expr O Γ (.list t))
    (hu : UsesKeyOrd keyOrd (.cons a l)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.cons a l).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specL : CompileSpec R M l hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.cons a l) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hSall : compileSpaceFactor R M * (Expr.cons a l).costAt OI ρ =
      compileSpaceFactor R M * (a.costAt OI ρ + l.costAt OI ρ) + compileSpaceFactor R M := by
    simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, he, hpost⟩ :=
    eval_two_seq_cont R M (Tpost := 15) hnext hbelow specA specL
      (allocCons rHp rRes rTmp0 rTmp1 rZero rOne s0 rRes)
      (P := fun y => CompilePost R M (.cons a l) w W x y ρ) hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (by fits)
      (fun y va vl _ hposy hzy hoy hext hsp hwfa hwfl heqa heql hfita hfitl hrepa hvala hrepl
          hvall _ => by
        have hlenEq : vl.length = (l.eval OI ρ).length := heql.length_eq
        have hfitLen : Fits w (vl.length + 1) :=
          fits_of_bitLength_le (by rw [hlenEq]; simp only [Expr.widthAt] at hW; omega)
        have hfitCons : (Ty.list t).Fits S ((Expr.cons a l).widthAt OI W ρ) (va :: vl) := by
          simpa only [Expr.widthAt, hlenEq] using Ty.fits_cons hfita hfitl
        obtain ⟨z, hez, hzHp, -, -, hext2, hzRep, hzVal, -⟩ :=
          allocCons_scratch rRes s0 (Or.inl rfl) (Or.inr (by simp [s0, slotReg]; omega)) y hposy
            hzy hoy (by fits) hfitLen hrepa hrepl hvala hvall
        exact ⟨z, hez, va :: vl, hext.trans_frontier hext2, by omega,
          fun u hu' => (List.mem_cons.1 hu').elim (fun hEq => hEq ▸ hwfa) (hwfl u),
          .cons heqa heql, hfitCons, hzRep, hzVal⟩)
  exact ⟨z, he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega), hpost⟩

/-- Compiled `.len` satisfies `CompileSpec`. -/
theorem compile_len {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t))
    (hu : UsesKeyOrd keyOrd (.len l)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.len l).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.len l) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, he1, vl, hext1, hsp1, _, heql, hfitl, hrepl, _⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits)
  obtain ⟨_, hyz, _, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzRes, hzMem, hzRegs⟩ :=
    ValRep.listLen_execWithin rRes rRes rTmp0 rZero y (by simp [Fin.ext_iff]) hyz
      (by simp only [Expr.costAt, Nat.mul_add] at hSp; fits) hrepl
  have hzHp : z.regs rHp = y.regs rHp :=
    hzRegs rHp (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  exact ⟨z, (he1.seq he2).mono (by simp only [Expr.costAt, Nat.mul_add]; omega), vl.length,
    hzHp ▸ hzMem ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, heql.length_eq, Ty.fits_length hfitl,
    ⟨hzRes, fits_of_bitLength_le (hfitl.1.trans hW)⟩, trivial⟩

private theorem exec_mapBank_call {w Tcode : ℕ}
    (code : Code .standard rMap) (y : Data (totalRegs rOp rMap totalSlots))
    (rM rK : Fin (totalRegs rOp rMap totalSlots))
    (rV : Option (Fin (totalRegs rOp rMap totalSlots)))
    (hrK : ∀ j : Fin rMap, rK ≠ mapBank j)
    (hrV : ∀ v, rV = some v → ∀ j : Fin rMap, v ≠ mapBank j)
    (hbdd : y.Bounded w) (hyz : y.regs rZero = 0) (hyo : y.regs rOne = 1)
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hcall : ∀ yB : Data (totalRegs rOp rMap totalSlots),
      yB.Bounded w → yB.mem = y.mem →
      yB.regs (mapBank M.mapReg) = y.regs rM →
      yB.regs (mapBank M.keyReg) = y.regs rK →
      (∀ v, rV = some v → yB.regs (mapBank M.valReg) = y.regs v) →
      yB.regs (mapBank M.hpReg) = y.regs rHp →
      yB.regs (mapBank M.zeroReg) = 0 →
      yB.regs (mapBank M.oneReg) = 1 →
      ∃ yM : Data (totalRegs rOp rMap totalSlots),
        ExecWithin w (code.rename mapBank) yB yM Tcode ∧
        ∀ z : Data (totalRegs rOp rMap totalSlots),
          z.regs rHp = yM.regs (mapBank M.hpReg) →
          z.regs rRes = yM.regs (mapBank M.resReg) →
          z.mem = yM.mem → P z) :
    let mMap : Fin (totalRegs rOp rMap totalSlots) := mapBank M.mapReg
    let mKey : Fin (totalRegs rOp rMap totalSlots) := mapBank M.keyReg
    let mVal : Fin (totalRegs rOp rMap totalSlots) := mapBank M.valReg
    let mHp : Fin (totalRegs rOp rMap totalSlots) := mapBank M.hpReg
    let mZero : Fin (totalRegs rOp rMap totalSlots) := mapBank M.zeroReg
    let mOne : Fin (totalRegs rOp rMap totalSlots) := mapBank M.oneReg
    let mRes : Fin (totalRegs rOp rMap totalSlots) := mapBank M.resReg
    let tail := ram[ mHp ← rHp; mZero ← rZero; mOne ← rOne; ⟪code.rename mapBank⟫;
                     rHp ← mHp; rRes ← mRes ]
    let full := match rV with
      | none => ram[ mMap ← rM; mKey ← rK; ⟪tail⟫ ]
      | some v => ram[ mMap ← rM; mKey ← rK; mVal ← v; ⟪tail⟫ ]
    ∃ z, ExecWithin w full y z (Tcode + (if rV.isSome then 8 else 7)) ∧ P z := by
  intro mMap mKey mVal mHp mZero mOne mRes tail full
  have hnd := M.inputRegs_nodup.map (mapBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, ← ne_eq] at hnd
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 →
      ∀ j : Fin rMap, i ≠ mapBank j := fun _ hi j => lt_ten_ne_mapBank hi j
  have hrun : ∀ (yB : Data _) {f : ℕ → ℕ → Prop}, (∀ t₁ t₂, t₁ ≤ Tcode → t₂ ≤ 2 → f t₁ t₂) →
      yB.Bounded w → yB.mem = y.mem →
      yB.regs mMap = y.regs rM → yB.regs mKey = y.regs rK →
      (∀ v, rV = some v → yB.regs mVal = y.regs v) →
      yB.regs mHp = y.regs rHp → yB.regs mZero = 0 → yB.regs mOne = 1 →
      WP w (code.rename mapBank) yB fun yM t₁ =>
        WP (B := .standard) w (ram[ rHp ← mHp; rRes ← mRes ]) yM fun z t₂ => f t₁ t₂ ∧ P z := by
    intro yB f hf hbddB hmem hM hK hV hHp hZ hO
    obtain ⟨yM, heM, hfinish⟩ := hcall yB hbddB hmem hM hK hV hHp hZ hO
    refine WP.of_execWithin heM ?_
    wram_exec [hten]
    exact ⟨hf _ _ le_rfl (by omega),
      hfinish _ (by wram_simp [hten, mHp]) (by wram_simp [hten, mRes]) rfl⟩
  apply WP.exists_execWithin
  cases rV with
  | none =>
    wram_exec [hnd, hten, hrK]
    refine WP.name fun yB hyB =>
      hrun yB (fun _ _ _ _ => by
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        omega)
        (by rw [hyB]; wram_bounded) (by rw [hyB]; rfl)
        (by wram_simp [hyB, hnd, hten, hrK]) (by wram_simp [hyB, hnd, hten, hrK])
        (by simp) (by wram_simp [hyB, hnd, hten, hrK])
        (by wram_simp [hyB, hyz, hnd, hten, hrK])
        (by wram_simp [hyB, hyo, hnd, hten, hrK])
  | some v =>
    have hv := hrV v rfl
    wram_exec [hnd, hten, hrK, hv]
    refine WP.name fun yB hyB =>
      hrun yB (fun _ _ _ _ => by
        simp only [Option.isSome_some, ↓reduceIte]
        omega)
        (by rw [hyB]; wram_bounded) (by rw [hyB]; rfl)
        (by wram_simp [hyB, hnd, hten, hrK, hv])
        (by wram_simp [hyB, hnd, hten, hrK, hv])
        (fun _ hv' => by cases hv'; wram_simp [hyB, hnd, hten, hrK, hv])
        (by wram_simp [hyB, hnd, hten, hrK, hv])
        (by wram_simp [hyB, hyz, hnd, hten, hrK, hv])
        (by wram_simp [hyB, hyo, hnd, hten, hrK, hv])

/-- Compiled `.mGet` satisfies `CompileSpec`. -/
theorem compile_mGet (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B} (eqE ltE : Expr O [k, k] .bool)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (hu : UsesKeyOrd keyOrd (.mGet eqE ltE m key))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mGet eqE ltE m key).regSlots ≤ totalSlots)
    (specM : CompileSpec R M m hu.right.right.right.left env next
      (by simp only [Expr.regSlots] at h; omega))
    (specK : CompileSpec R M key hu.right.right.right.right env (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.mGet eqE ltE m key) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have ⟨hko, hkf, hvf, hum, huk⟩ := hu
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hSM : M.spaceFactor ≤ compileSpaceFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hTM : M.timeFactor + 10 ≤ compileTimeFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hov : 1 ≤ mapGetOverhead cap eqE.cost ltE.cost := by simp [mapGetOverhead]
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let M' := M.rename mapBank (mapBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  have hspMul : M.spaceFactor * mapGetOverhead cap eqE.cost ltE.cost ≤
      compileSpaceFactor R M * mapGetOverhead cap eqE.cost ltE.cost := Nat.mul_le_mul_right _ hSM
  have hspSum : compileSpaceFactor R M * (Expr.mGet eqE ltE m key).costAt OI ρ =
      compileSpaceFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileSpaceFactor R M * mapGetOverhead cap eqE.cost ltE.cost := Nat.mul_add ..
  have htmSum : compileTimeFactor R M * (Expr.mGet eqE ltE m key).costAt OI ρ =
      compileTimeFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileTimeFactor R M * mapGetOverhead cap eqE.cost ltE.cost := Nat.mul_add ..
  have hSp' := hspSum ▸ hSp
  have hW0 : max (m.widthAt OI W ρ) (key.widthAt OI W ρ) ≤ w :=
    ((eqE.le_staticWidth _).trans (le_max_left ..)).trans hW
  obtain ⟨z, he, hpost⟩ := eval_two_seq_cont R M
    (Tpost := M.timeFactor * mapGetOverhead cap eqE.cost ltE.cost + 7) hnext hbelow
    specM specK _
    (P := fun y => CompilePost R M (.mGet eqE ltE m key) w W x y ρ)
    hbdd hpos hz ho hwf hfit hrep
    (by omega) (by omega) (by fits)
    (fun y vm vk hbddy hposy hzy hoy hext hsp hwfm hwfk heqm heqk hfitm hfitk hrepm hvalm hrepk
        _ _ => by
      exact exec_mapBank_call M
        (M.getCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hko)) y s0 rRes none
        (fun j => lt_ten_ne_mapBank (by simp) j) (by simp) hbddy hzy hoy
        (P := fun z => CompilePost R M (.mGet eqE ltE m key) w W x z ρ)
        (fun yB hbddB hyBMem hyBM hyBK _ hyBHp hyBZ hyBO => by
          obtain ⟨yG, res, heG, hextG, hspG, hwfR, heqR, hfitR, hrepR⟩ :=
            M'.get_exec w cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hko) yB vm vk
              (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) hkf hvf hbddB (hyBHp ▸ hposy)
              hyBZ hyBO hwfm (Ty.fits_mono (le_max_left ..) _ _ hfitm)
              (Ty.fits_mono (le_max_right ..) _ _ hfitk) hW
              (hyBHp ▸ hyBM ▸ hyBMem ▸ hrepm)
              (hyBHp ▸ hyBM ▸ hyBMem ▸ hvalm)
              (hyBHp ▸ hyBK ▸ hyBMem ▸ hrepk)
              (by
                dsimp only [M', MapOpsRealization.rename]
                rw [hyBHp]
                fits)
          dsimp only [M', MapOpsRealization.rename] at heG hextG hspG hrepR
          rw [hyBHp] at hspG
          have hsyn : SemEquiv OI keyOrd (.opt v)
              (mapLookup OI eqE (vm.take cap) vk) ((Expr.mGet eqE ltE m key).eval OI ρ) :=
            Expr.eval_congr_envEquiv hord hcompat
              (Expr.mGet (Γ := [.map cap k v, k]) eqE ltE .v0 .v1)
              ⟨hko, hkf, hvf, trivial, trivial⟩
              (ρ₁ := .cons vm (.cons vk .nil))
              (ρ₂ := .cons (m.eval OI ρ) (.cons (key.eval OI ρ) .nil))
              ⟨hwfm, hwfk, trivial⟩
              ⟨Expr.eval_wellFormed hord hcompat m hum hwf,
               Expr.eval_wellFormed hord hcompat key huk hwf, trivial⟩
              ⟨heqm, heqk, trivial⟩
          exact ⟨yG, heG, fun z hzHp hzRes hzMem => ⟨res,
            hext.trans_frontier (hzHp ▸ hzMem ▸ hyBHp ▸ hyBMem ▸ hextG),
            by
              rw [hzHp, hspSum]
              omega,
            hwfR, heqR.trans hsyn,
            Ty.fits_mono ((eqE.le_staticWidth _).trans (le_max_left ..)) _ _ hfitR,
            hzHp ▸ hzRes ▸ hzMem ▸ hrepR,
            ValMapValid.of_mapFree (t := .opt v) hvf res (z.regs rRes)⟩⟩))
  have htm := Nat.mul_le_mul_right (mapGetOverhead cap eqE.cost ltE.cost) hTM
  exact ⟨z, he.mono (by
    rw [htmSum]
    rw [Nat.add_mul] at htm
    omega), hpost⟩

/-- Compiled `.mSet` satisfies `CompileSpec`. -/
theorem compile_mSet (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B} (eqE ltE : Expr O [k, k] .bool)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k) (val : Expr O Γ v)
    (hu : UsesKeyOrd keyOrd (.mSet eqE ltE m key val))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mSet eqE ltE m key val).regSlots ≤ totalSlots)
    (specM : CompileSpec R M m hu.right.right.right.left env next
      (by simp only [Expr.regSlots] at h; omega))
    (specK : CompileSpec R M key hu.right.right.right.right.left env (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specV : CompileSpec R M val hu.right.right.right.right.right env (next + 2)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.mSet eqE ltE m key val) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have ⟨hko, hkf, hvf, hum, huk, huv⟩ := hu
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hSM : M.spaceFactor ≤ compileSpaceFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hTM : M.timeFactor + 10 ≤ compileTimeFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hov : 1 ≤ mapSetOverhead cap eqE.cost ltE.cost := by simp [mapSetOverhead]
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let s1 : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  let M' := M.rename mapBank (mapBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  have hcostMul : ∀ f : ℕ, f * (Expr.mSet eqE ltE m key val).costAt OI ρ =
      f * (m.costAt OI ρ + key.costAt OI ρ) + f * val.costAt OI ρ +
        f * mapSetOverhead cap eqE.cost ltE.cost := fun f => by
    change f * ((_ + _) + _ + _) = _
    rw [Nat.mul_add, Nat.mul_add]
  have hspMul : M.spaceFactor * mapSetOverhead cap eqE.cost ltE.cost ≤
      compileSpaceFactor R M * mapSetOverhead cap eqE.cost ltE.cost := Nat.mul_le_mul_right _ hSM
  have hspSum := hcostMul (compileSpaceFactor R M)
  have htmSum := hcostMul (compileTimeFactor R M)
  have hSp' := hspSum ▸ hSp
  have hW0 : max (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) (val.widthAt OI W ρ) ≤ w :=
    ((eqE.le_staticWidth _).trans (le_max_left ..)).trans ((le_max_left ..).trans hW)
  obtain ⟨z, he, hpost⟩ := eval_two_seq_cont R M
    (Tpost := 1 + (compileTimeFactor R M * val.costAt OI ρ +
      (M.timeFactor * mapSetOverhead cap eqE.cost ltE.cost + 8))) hnext hbelow
    specM specK _
    (P := fun y => CompilePost R M (.mSet eqE ltE m key val) w W x y ρ)
    hbdd hpos hz ho hwf hfit hrep
    (by omega) (by omega) (by fits)
    (fun y vm vk hbddy hposy hzy hoy hext hsp hwfm hwfk heqm heqk hfitm hfitk hrepm hvalm hrepk
        hvalk hrepy => by
      obtain ⟨heS1, hbddA, hyAHp, hyAz, hyAo, hyAMem, _, hs1Rep, _, hrepA, hyAslots⟩ :=
        save_res_slot (hbelow.mono (Nat.le_succ _)) hnext1 hbddy hzy hoy hrepy hrepk hvalk
      set yA := y.set s1 (y.regs rRes)
      have hyAs0 : yA.regs s0 = y.regs s0 := hyAslots next hnext (by omega)
      obtain ⟨yB, heV, vv, hextV, hspV, hwfv, heqv, hfitv, hrepv, _⟩ :=
        specV w W yA ρ (hbelow.mono (by omega)) hbddA (hyAHp ▸ hposy) hyAz hyAo hwf hfit hrepA
          (by omega) (by rw [hyAHp]; fits)
      obtain ⟨hbddB, hyBz, hyBo, _, hslotsB⟩ :=
        compileExpr_post R M (hbelow.mono (by omega)) hbddA hyAz hyAo heV hextV hrepA
      have hextB := hext.trans_frontier (hyAHp ▸ hyAMem ▸ hextV)
      have hmB := hslotsB next hnext (by omega) ▸ ValRep.frame hextV (hyAHp ▸ hyAs0 ▸ hrepm)
      have hmValB := hslotsB next hnext (by omega) ▸
        ValMapValid.frame hextV (hyAHp ▸ hyAs0 ▸ hrepm) (hyAHp ▸ hyAs0 ▸ hvalm)
      have hkB := hslotsB (next + 1) hnext1 (by omega) ▸ ValRep.frame hextV hs1Rep
      obtain ⟨z, heCall, hPz⟩ := exec_mapBank_call M
        (M.setCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hko)) yB s0 s1 (some rRes)
        (fun j => (mapBank_ne_slot j (next + 1) hnext1).symm)
        (fun _ hv j => by cases hv; exact lt_ten_ne_mapBank (by simp) j) hbddB hyBz hyBo
        (P := fun z => CompilePost R M (.mSet eqE ltE m key val) w W x z ρ)
        (fun yC hbddC hyCMem hyCM hyCK hyCV hyCHp hyCZ hyCO => by
          obtain ⟨yS, res, heS, hextS, hspS, hwfR, heqR, hfitR, hrepR, hvalR⟩ :=
            M'.set_exec w cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hko) yC vm vk vv
              (max (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) (val.widthAt OI W ρ)) hkf hvf
              hbddC (hyCHp ▸ hpos.trans hextB.le) hyCZ hyCO hwfm
              (Ty.fits_mono (by omega) _ _ hfitm) (Ty.fits_mono (by omega) _ _ hfitk)
              (Ty.fits_mono (le_max_right ..) _ _ hfitv) hW
              (hyCHp ▸ hyCM ▸ hyCMem ▸ hmB)
              (hyCHp ▸ hyCM ▸ hyCMem ▸ hmValB)
              (hyCHp ▸ hyCK ▸ hyCMem ▸ hkB)
              (hyCHp ▸ hyCV rRes rfl ▸ hyCMem ▸ hrepv)
              (by
                dsimp only [M', MapOpsRealization.rename]
                rw [hyCHp]
                rw [hyAHp] at hspV
                fits)
          dsimp only [M', MapOpsRealization.rename] at heS hextS hspS hrepR hvalR
          rw [hyCHp] at hspS
          have hsyn : SemEquiv OI keyOrd (.map cap k v)
              (mSetVal OI cap eqE vm vk vv) ((Expr.mSet eqE ltE m key val).eval OI ρ) :=
            Expr.eval_congr_envEquiv hord hcompat
              (Expr.mSet (Γ := [.map cap k v, k, v]) eqE ltE .v0 .v1 (.var (.succ (.succ .zero))))
              ⟨hko, hkf, hvf, trivial, trivial, trivial⟩
              (ρ₁ := .cons vm (.cons vk (.cons vv .nil)))
              (ρ₂ := .cons (m.eval OI ρ) (.cons (key.eval OI ρ) (.cons (val.eval OI ρ) .nil)))
              ⟨hwfm, hwfk, hwfv, trivial⟩
              ⟨Expr.eval_wellFormed hord hcompat m hum hwf,
               Expr.eval_wellFormed hord hcompat key huk hwf,
               Expr.eval_wellFormed hord hcompat val huv hwf, trivial⟩
              ⟨heqm, heqk, heqv, trivial⟩
          exact ⟨yS, heS, fun z hzHp hzRes hzMem => ⟨res,
            hextB.trans_frontier (hzHp ▸ hzMem ▸ hyCHp ▸ hyCMem ▸ hextS),
            by
              rw [hzHp, hspSum]
              rw [hyAHp] at hspV
              omega,
            hwfR, heqR.trans hsyn,
            Ty.fits_mono (max_le_max_right _ ((eqE.le_staticWidth _).trans (le_max_left ..)))
              _ _ hfitR,
            hzHp ▸ hzRes ▸ hzMem ▸ hrepR,
            hzHp ▸ hzRes ▸ hzMem ▸ hvalR⟩⟩)
      exact ⟨z, heS1.seq (heV.seq heCall), hPz⟩)
  have htm := Nat.mul_le_mul_right (mapSetOverhead cap eqE.cost ltE.cost) hTM
  exact ⟨z, he.mono (by
    rw [htmSum]
    rw [Nat.add_mul] at htm
    omega), hpost⟩

end OpsLemmas

end Cslib.Computability.CostedIR
