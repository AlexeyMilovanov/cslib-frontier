/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.EffectRealize
import CslibFrontier.Tactic.Fits

/-!
# Tests of `CostedIR.Comp` through its public interface

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify:

1. pure-prefix specialization (`Comp.pureEval?`, `Comp.pureEval?_sound`, `Comp.costAt`,
   `Comp.cost`) on a `bind` over `IfaceSig.coinOnly (SampSig.empty B)`;
2. `Comp.consumeFirstM` early-stop marking and clamping;
3. concrete evaluation of `iter`, `findM`, `anyM`, `mapM`, `foldM`, `caseOpt`, and `caseSum`,
   together with `Comp.exists_eval_eq_pure_coinOnly_empty` on a loop where `Comp.pureEval?`
   returns `none`;
4. semantic query-budget soundness (`Comp.isCostBounded_eval`) and result-size soundness
   (`Comp.fits_eval_at`) on a non-trivial `.nat`-returning sampler, an external query, pure vs.
   sampler prefixes, and an `iter` loop (`Comp.queriesAt` multiplied by iteration count);
5. result-size soundness when a scan predicate performs runtime-bounded iteration;
6. exact `PMF` distribution of a two-coin sampler of syntactic weight one via `Comp.eval`,
   `IfaceInterp.coinOnly`, and `ProbComp.interpret_unifFin`;
7. width-uniform probabilistic Word-RAM realizations (`UniformSampRealization.unifFin`,
   `UniformSampRealization.unifBool`, `UniformSampRealization.sum`, `exec_support`),
   `UniformSampRealization.ofRealizesRand` (with `RealizesRand.mapSimulates` / `.exactStandard`,
   decoupled `sWidthDelta = 0` executed concretely at `w = 64` with `sCost = 4096`, and canonical
   `(0, 1, 2, 3)` header alignment with `unifBool` via `sum`), and
   `UniformIfaceRealization.FunctionOracle` with width-independent `FunctionOracleCodec.packed 1`
   on a 2-bit / 3-word `.prod .bool .bool` payload through `UniformIfaceRealization.rename` and
   `exec_query_roundTrip` (including a `WordRAM.runOracleWith` `.oracle` step, `advanceReplyCode`,
   and `decCode`).
-/

set_option linter.privateModule false

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.Probability Cslib.WordRAM
  Cslib.WordRAM.Realization

variable {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)

/-- A pure-prefix `bind`: `Comp.pureEval?` returns `some 1`, `Comp.pureEval?_sound` certifies
`c.eval = pure 1`, and `Comp.costAt` charges only the taken branch (`9` vs. static `16`). -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T) :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.nat] .nat :=
      .bind (.ret (.eqN .v0 (.nat 0))) (.ite .v0 (.ret (.nat 1)) (.ret (.mulK 64 .v1)))
    c.pureEval? OI (.cons 0 .nil) = some 1 ∧
      c.eval OI II (.cons 0 .nil) = pure 1 ∧
      c.costAt OI (.cons 0 .nil) = 9 ∧ c.cost = 16 := by
  intro I c
  have hp : c.pureEval? OI (.cons 0 .nil) = some 1 := rfl
  exact ⟨hp, c.pureEval?_sound OI II _ hp, rfl, rfl⟩

/-- `Comp.consumeFirstM` marks only the first matching element within the clamp bound `3` and
leaves non-matching lists unchanged. -/
example {ι : Type} {T : OracleSpec ι} :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let c : Comp O I [.list .nat] (.prod .bool (.list .nat)) :=
      .consumeFirstM 3 .v0 (.ret (.lt (.nat 1) .v0)) (.add .v0 (.nat 100))
    ∀ II : IfaceInterp S I T,
      c.eval OI II (.cons [1, 2, 3, 4] .nil) = pure (true, [1, 102, 3]) ∧
        c.eval OI II (.cons [1, 0] .nil) = pure (false, [1, 0]) :=
  fun _ => ⟨rfl, rfl⟩

/-- Concrete evaluation of `iter`, `findM`, `anyM`, `mapM`, `foldM`, `caseOpt`, and `caseSum`,
plus `Comp.exists_eval_eq_pure_coinOnly_empty` on an `iter` loop where `Comp.pureEval? = none`. -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T) :
    let I : IfaceSig B := IfaceSig.coinOnly (SampSig.empty B)
    let cIter : Comp O I [.nat] .nat := .iter 3 .v0 (.ret (.add .v0 (.nat 2)))
    let cFind : Comp O I [.list .nat] (.opt .nat) := .findM 3 .v0 (.ret (.lt (.nat 4) .v0))
    let cAny : Comp O I [.list .nat] .bool := .anyM 3 .v0 (.ret (.eqN .v0 (.nat 5)))
    let cMap : Comp O I [.list .nat] (.list .nat) := .mapM 2 .v0 (.ret (.add .v0 (.nat 10)))
    let cFold : Comp O I [.list .nat] .nat := .foldM 3 .v0 (.nat 0) (.ret (.add .v0 .v1))
    let cOpt : Comp O I [.opt .nat] .nat := .caseOpt .v0 (.ret (.nat 99)) (.ret (.add .v0 (.nat 1)))
    let cSum : Comp O I [.sum .nat .nat] .nat :=
      .caseSum .v0 (.ret (.add .v0 (.nat 1))) (.ret (.add .v0 (.nat 10)))
    cIter.pureEval? OI (.cons 1 .nil) = none ∧
      (∃ v, cIter.eval OI II (.cons 1 .nil) = pure v) ∧
      cIter.eval OI II (.cons 1 .nil) = pure 7 ∧
      cFind.eval OI II (.cons [2, 5, 9, 10] .nil) = pure (some 5) ∧
      cAny.eval OI II (.cons [2, 5, 9] .nil) = pure true ∧
      cMap.eval OI II (.cons [1, 2, 3] .nil) = pure [11, 12] ∧
      cFold.eval OI II (.cons [2, 3, 4, 100] .nil) = pure 9 ∧
      cOpt.eval OI II (.cons (some 4) .nil) = pure 5 ∧
      cSum.eval OI II (.cons (.inr 7) .nil) = pure 17 := by
  intro I cIter cFind cAny cMap cFold cOpt cSum
  refine ⟨rfl, cIter.exists_eval_eq_pure_coinOnly_empty OI II _, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [cFind, Comp.eval, Expr.eval, Expr.v0, Env.get,
      List.findM?_eq_findSomeM?, List.findSomeM?_cons]
  · simp [cAny, Comp.eval, Expr.eval, Expr.v0, Env.get]
  · simp [cMap, Comp.eval, Expr.eval, Expr.v0, Env.get]
  · simp [cFold, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-- Semantic query-budget soundness (`Comp.isCostBounded_eval`) and result-size soundness
(`Comp.fits_eval_at`) with a non-trivial `.nat`-returning sampler (`sCost = 2`), an external query
(`qCost = 2`), pure vs. sampler prefixes, and a 3-step `iter` loop (`queriesAt = 3 * 5 = 15`). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let I : IfaceSig Empty :=
      { Tag := Unit, dom := fun _ => .nat, cod := fun _ => .nat, qCost := fun _ => 2,
        smp := { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .nat,
                 sCost := fun _ => 2 } }
    let II : IfaceInterp S₀ I unifSpec :=
      { fwdU := ProbComp.unifFin
        enc := fun _ _ => 3
        dec := fun _ _ r => r.val
        smp := { samp := fun _ _ => ProbComp.unifFin 3 >>= fun r => pure r.val } }
    let k : Comp O₀ I [.nat] .nat :=
      .ite (.eqN .v0 (.nat 0)) (.ret (.nat 0)) (Comp.query (I := I) () .v0)
    let afterPure : Comp O₀ I [] .nat := .bind (.ret (.nat 0)) k
    let afterSample : Comp O₀ I [] .nat := .bind (Comp.sample (I := I) () .unit) k
    let loopQ : Comp O₀ I [.nat] .nat := .iter 3 .v0 (Comp.query (I := I) () .v0)
    afterPure.queries (fun _ => 5) (fun _ => 3) = 5 ∧
      afterPure.queriesAt OI₀ (fun _ => 5) (fun _ => 3) .nil = 0 ∧
      loopQ.queriesAt OI₀ (fun _ => 5) (fun _ => 3) (.cons 1 .nil) = 15 ∧
      OracleComp.IsCostBounded (fun _ => 1) (afterPure.eval OI₀ II .nil) 0 ∧
      OracleComp.IsCostBounded (fun _ => 1) (afterSample.eval OI₀ II .nil) 8 ∧
      OracleComp.IsCostBounded (fun _ => 1) (loopQ.eval OI₀ II (.cons 1 .nil)) 15 ∧
      ∀ y ∈ (afterSample.eval OI₀ II .nil).support,
        (Ty.nat).Fits S₀ (1 + afterSample.costAt OI₀ .nil) y := by
  intro S₀ O₀ OI₀ I II k afterPure afterSample loopQ
  have hO : OI₀.SizeHonest := fun o => o.elim
  have hBit : ∀ r : Fin 4, RAM.bitLength r.val ≤ 2 := fun r => by
    have hlt : r.val < 4 := r.isLt
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hI : II.SizeHonest := ⟨fun _ _ W _ y hy => by
    obtain ⟨r, -, hr⟩ := OracleComp.mem_supportWith_bind_iff.1 hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hr
    have := hBit r; change RAM.bitLength r.val ≤ W + 2; omega,
    fun _ _ W _ r => by have := hBit r; change RAM.bitLength r.val ≤ W + 2; omega⟩
  have hs : ∀ (s : Unit) (x : Unit),
      OracleComp.IsCostBounded (fun _ => 1)
        (OracleComp.interpret II.fwdU (II.smp.samp s x)) 3 := fun _ _ => by
    rw [ProbComp.interpret_unifFin]
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) 3).bind
      fun _ => .pure _ 0).mono (by omega)
  have hPure := afterPure.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs .nil
  have hSamp := afterSample.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs .nil
  have hLoop := loopQ.isCostBounded_eval OI₀ II (fun _ => 1) (fun _ => 5) (fun _ => 3)
    (fun _ _ => by omega) hs (.cons 1 .nil)
  have hBodies : afterSample.HasStaticBodies := by
    simp [afterSample, k, Comp.HasStaticBodies, Comp.IsStatic, Expr.IsStatic, Expr.v0]
  exact ⟨rfl, rfl, rfl, hPure, hSamp, hLoop,
    Comp.fits_eval_at hO hI afterSample hBodies 1 .nil trivial⟩

/-- A scan predicate can use runtime-bounded iteration even in a bind continuation.
The result-size bound for marking the first matching entry uses the static mark expression. -/
example {ι : Type} {T : OracleSpec ι}
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T)
    (hO : OI.SizeHonest) (hI : II.SizeHonest) :
    let I := IfaceSig.coinOnly (SampSig.empty B)
    let p : Comp O I [.nat] .bool :=
      .bind (.ret .unit) (.ret (.whileB .v1 (.bool true) (.some .v0)))
    let xs : Expr O [] (.list .nat) := .cons (.nat 1) .nil
    let find : Comp O I [] (.opt .nat) := .findM 1 xs p
    let any : Comp O I [] .bool := .anyM 1 xs p
    let mark : Comp O I [] (.prod .bool (.list .nat)) :=
      .consumeFirstM 1 xs p (.add .v0 (.nat 1))
    ¬ p.HasStaticBodies ∧ find.HasStaticBodies ∧ any.HasStaticBodies ∧
      mark.eval OI II .nil = pure (true, [2]) ∧
      ∀ y ∈ (mark.eval OI II .nil).support,
        (Ty.prod .bool (.list .nat)).Fits S (mark.costAt OI .nil) y := by
  intro I p xs find any mark
  refine ⟨by simp [p, Comp.HasStaticBodies, Comp.IsStatic, Expr.IsStatic],
    trivial, trivial, rfl, ?_⟩
  exact mark.fits_eval_at hO hI (by refine ⟨trivial, trivial⟩) 0 .nil trivial

/-- Under `IfaceInterp.coinOnly`, a two-coin sampler of syntactic weight `1` evaluates via
`Comp.eval` and `ProbComp.interpret_unifFin` to a `1/4, 1/2, 1/4` distribution on `{0, 1, 2}`. -/
example :
    let X : SampSig B :=
      { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .nat, sCost := fun _ => 1 }
    let SI : SampInterp S X :=
      { samp := fun _ _ =>
          ProbComp.unifFin 1 >>= fun a => ProbComp.unifFin 1 >>= fun b => pure (a.val + b.val) }
    let c : Comp O (IfaceSig.coinOnly X) [] .nat :=
      Comp.sample (I := IfaceSig.coinOnly X) () .unit
    let p := ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) .nil)
    c.queries (fun _ => 1) (fun _ => 1) = 1 ∧
      p 0 = 1 / 2 * (1 / 2) ∧ p 1 = 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) ∧
      p 2 = 1 / 2 * (1 / 2) ∧ p 3 = 0 := by
  intro X SI c p
  have hp (n : ℕ) : p n = (1 : ENNReal) / 2 *
        (1 / 2 * (if n = 0 then 1 else 0) + 1 / 2 * (if n = 1 then 1 else 0)) +
      1 / 2 * (1 / 2 * (if n = 1 then 1 else 0) + 1 / 2 * (if n = 2 then 1 else 0)) := by
    change ProbComp.eval (OracleComp.interpret ProbComp.unifFin
      (ProbComp.unifFin 1 >>= fun a => ProbComp.unifFin 1 >>= fun b => pure (a.val + b.val))) n = _
    rw [ProbComp.interpret_unifFin]
    simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.bind_apply,
      tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_succ, Fin.sum_univ_zero, PMF.pure_apply]
    norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  all_goals (rw [hp]; norm_num)

/-! ## 7. `UniformSampRealization`, `ofRealizesRand`, and `UniformIfaceRealization` -/

/-- Primitive 1-instruction `unifFin` and `unifBool` samplers combine via `SampSig.sum` /
`UniformSampRealization.sum` with `sWidthDelta = 0` and concrete `w = 64` execution certified by
`exec_support`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let SI := (SampInterp.unifFin S₀).sum (SampInterp.unifBool S₀)
    let R := (UniformSampRealization.unifFin BRep).sum (UniformSampRealization.unifBool BRep)
      rfl rfl rfl rfl
    let xL : Data 4 := { regs := ![7, 0, 1, 1], mem := fun _ => 0 }
    let xR : Data 4 := { regs := ![0, 0, 1, 1], mem := fun _ => 0 }
    SI.SizeHonest ∧
      ExecRandLaw 64 (R.code (.inl ())) xL
        (fun y =>
          PrefixFrame 1 1 (y.regs 2) xL.mem y.mem ∧ y.regs 2 ≤ 1 ∧
          ∃ v ∈ (SI.samp (.inl ()) (7 : ℕ)).support,
            ValRep (BRep 64) (y.regs 2) y.mem .nat v (y.regs 1))
        2 2
        (fun y => ValRep.decode? (BRep 64) (y.regs 2) y.mem .nat (y.regs 1))
        ((SI.samp (.inl ()) (7 : ℕ)).eval.map Option.some) ∧
      ExecRandLaw 64 (R.code (.inr ())) xR
        (fun y =>
          PrefixFrame 1 1 (y.regs 2) xR.mem y.mem ∧ y.regs 2 ≤ 1 ∧
          ∃ v ∈ (SI.samp (.inr ()) ()).support,
            ValRep (BRep 64) (y.regs 2) y.mem .bool v (y.regs 1))
        2 2
        (fun y => ValRep.decode? (BRep 64) (y.regs 2) y.mem .bool (y.regs 1))
        ((SI.samp (.inr ()) ()).eval.map Option.some) := by
  intro S₀ BRep SI R xL xR
  have hsh : SI.SizeHonest :=
    SampInterp.sum_sizeHonest (SampInterp.unifFin_sizeHonest S₀) (SampInterp.unifBool_sizeHonest S₀)
  have hbddL : xL.Bounded 64 := ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 64⟩
  have hbddR : xR.Bounded 64 := ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 64⟩
  have hfit7 : (Ty.nat).Fits S₀ 3 7 := by change RAM.bitLength 7 ≤ 3; decide
  have hexL := R.exec_support 64 (.inl ()) xL (7 : ℕ) 3 hbddL le_rfl rfl hfit7 (by decide)
    ⟨rfl, by decide⟩ (by decide)
  have hexR := R.exec_support 64 (.inr ()) xR () 3 hbddR le_rfl rfl trivial (by decide) rfl
    (by decide)
  exact ⟨hsh, hexL, hexR⟩

private theorem coinLifted_realization :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let X : SampSig Empty :=
      { Samp := Unit, sDom := fun _ => .nat, sTy := fun _ => .nat,
        sCost := fun _ => 4096, sWidthDelta := fun _ => 0 }
    let SI : SampInterp S₀ X := { samp := fun _ n => Fin.val <$> ProbComp.unifFin n }
    ∃ r, Nonempty { R : UniformSampRealization SI BRep r //
      R.argReg.val = 0 ∧ R.resReg.val = 1 ∧ R.hpReg.val = 2 ∧ R.oneReg.val = 3 ∧
      R.spaceFactor = 0 ∧ R.randFactor = 1 } := by
  intro S₀ BRep X SI
  let prog : Unit → ℕ → ProbOracleComp Memory.Op.Result ℕ := fun _ d =>
    Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin d)
  have hreal : ∀ s : X.Samp, RealizesRand .exact (prog s)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 1) (fun _ _ => 1) := fun _ =>
    RealizesRand.coin (B := .exact) (WordEncoding.encode (α := ℕ)) 0
  refine UniformSampRealization.ofRealizesRand .exactStandard SI BRep prog (fun _ _ _ _ => True)
    (fun _ _ _ => 1) (fun _ _ _ => 1) 1 0 1 hreal ?_
  intro w _ st ptr n W _ _ _ _ ⟨hptr, hfit⟩ _
  subst hptr
  have hrun : (Memory.spec w).toRandomized.withCoins.run (prog () ptr) st =
      (ProbComp.eval (ProbComp.unifFin ptr)).map (fun k => (k.val, st)) := by
    dsimp only [prog]
    rw [RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample, PMF.map_comp]
    rfl
  refine ⟨trivial, ?_, by simp [X], by simp [X], ?_, ?_⟩
  · dsimp only [prog]
    rw [map_eq_bind_pure_comp]
    exact RandomizedSpec.demonicValid_sample_bind
      (k := fun k : Fin (ptr + 1) => pure k.val) fun k =>
        StateTransitionSpec.DemonicValid.pure
          (D := (Memory.spec w).toRandomized.withCoins.toSpec) st k.val
  · intro res st' hmem
    rw [hrun, PMF.mem_support_map_iff] at hmem
    obtain ⟨k, -, heq⟩ := hmem
    have hst : st' = st := (congrArg Prod.snd heq).symm
    subst hst
    exact ⟨PrefixFrame.refl le_rfl, by simp⟩
  · rw [hrun, PMF.map_comp, ProbComp.eval_map, PMF.map_comp]
    congr 1 with k : 1
    exact ValRep.decode?_eq_some_iff.2 ⟨rfl, by fits [Nat.le_of_lt_succ k.isLt]⟩

/-- Lifting `RealizesRand.coin` via `UniformSampRealization.ofRealizesRand` (`.exactStandard`)
with `sCost = 4096` and decoupled `sWidthDelta = 0`: executes concretely at `w = 64, W = 64`
(where `64 + 0 ≤ 64` holds while `64 + 4096 ≤ 64` fails) and aligns with `unifBool` via `sum`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let X : SampSig Empty :=
      { Samp := Unit, sDom := fun _ => .nat, sTy := fun _ => .nat,
        sCost := fun _ => 4096, sWidthDelta := fun _ => 0 }
    let SI : SampInterp S₀ X := { samp := fun _ n => Fin.val <$> ProbComp.unifFin n }
    ∃ r, ∃ R : UniformSampRealization (SI.sum (SampInterp.unifBool S₀)) BRep r,
      let x : Data r := {
        regs := fun i => if i = R.argReg then 7 else if i = R.hpReg ∨ i = R.oneReg then 1 else 0
        mem := fun _ => 0 }
      ExecRandLaw 64 (R.code (.inl ())) x
        (fun y =>
          PrefixFrame (x.regs R.hpReg) (x.regs R.hpReg) (y.regs R.hpReg) x.mem y.mem ∧
          y.regs R.hpReg ≤ x.regs R.hpReg + R.spaceFactor * 4097)
        (R.timeFactor * 4097) (R.randFactor * 4097)
        (fun y => ValRep.decode? (BRep 64) (y.regs R.hpReg) y.mem .nat (y.regs R.resReg))
        ((SI.samp () 7).eval.map Option.some) := by
  intro S₀ BRep X SI
  obtain ⟨r, ⟨⟨R₁, harg, hres, hhp, hone, hspF, _⟩⟩⟩ := coinLifted_realization
  have hr4 : 4 ≤ r := by
    have := R₁.oneReg.isLt
    omega
  let R₂ := (UniformSampRealization.unifBool BRep).rename (Fin.castLE hr4)
    (Fin.castLE_injective hr4)
  let R := R₁.sum R₂ (Fin.ext harg) (Fin.ext hres) (Fin.ext hhp) (Fin.ext hone)
  refine ⟨r, R, ?_⟩
  let x : Data r := {
    regs := fun i => if i = R.argReg then 7 else if i = R.hpReg ∨ i = R.oneReg then 1 else 0
    mem := fun _ => 0 }
  have hnd := R.inputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hbdd : x.Bounded 64 := ⟨fun i => by
    dsimp only [x]
    split_ifs <;> decide, fun _ => fits_zero 64⟩
  have hxHp : x.regs R.hpReg = 1 := by simp [x, Ne.symm hnd.1.1]
  have hxOne : x.regs R.oneReg = 1 := by simp [x, Ne.symm hnd.1.2]
  have hxArg : x.regs R.argReg = 7 := by simp [x]
  have hsp : Fits 64 (x.regs R.hpReg + R.spaceFactor * 4097) := by
    have hsf : R.spaceFactor = 0 := by
      change max R₁.spaceFactor 0 = 0
      omega
    rw [hxHp, hsf]
    decide
  exact R.exec 64 (.inl ()) x (7 : ℕ) 64 hbdd (by omega) hxOne
    (by
      change RAM.bitLength 7 ≤ 64
      decide)
    (by decide) ⟨hxArg, by decide⟩ hsp

private theorem readMemSlice_getElem_eq {mem : ℕ → ℕ} {base : ℕ} {l : List ℕ}
    (h : readMemSlice mem base l.length = l) {i : ℕ} (hi : i < l.length) :
    mem (base + i) = l[i] := by
  have hi' : i < (readMemSlice mem base l.length).length := by rw [length_readMemSlice]; exact hi
  have hg := congrArg (fun xs => xs[i]?) h
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, getElem_readMemSlice,
    Option.some.injEq] at hg
  exact hg

private def packedPairEncCode : Code .standard 11 :=
  .seq (.op (.load 8 0))
    (.seq (.op (.bin .add 9 0 7))
      (.seq (.op (.load 9 9))
        (.seq (.op (.bin .add 2 7 7))
          (.seq (allocWords 6 1 10 7 ![2, 8, 9])
            (.op (.bin .add 2 2 7))))))

private def extractBitCode (lenReg kReg dst : Fin 11) : Code .standard 11 :=
  .seq (.op (.bin .sub dst 7 7))
    (.branch (.lt lenReg kReg) .skip
      (.seq (.op (.bin .add dst 3 kReg))
        (.seq (.op (.load dst dst)) (.op (.bin .and dst dst 7)))))

private def packedPairDecCode : Code .standard 11 :=
  .seq (.op (.load 2 3))
    (.seq (extractBitCode 2 7 8)
      (.seq (.op (.bin .add 1 7 7))
        (.seq (extractBitCode 2 1 9)
          (allocWords 6 5 10 7 ![8, 9]))))

private theorem packedPairEncCode_exec (w : ℕ) (x : Data 11) (b₀ b₁ : Bool)
    (hpos : 1 ≤ x.regs 6) (hone : x.regs 7 = 1)
    (hpair : 1 ≤ x.regs 0 ∧ x.regs 0 + 2 ≤ x.regs 6 ∧ Fits w (x.regs 0) ∧
      (Block.mk (x.regs 0) 2).Realizes x.mem ![if b₀ then 1 else 0, if b₁ then 1 else 0])
    (hfit : Fits w (x.regs 6 + 3)) :
    ∃ y, ExecWithin w packedPairEncCode x y 14 ∧
      PrefixFrame (x.regs 6) (x.regs 6) (y.regs 6) x.mem y.mem ∧
      y.regs 6 = x.regs 6 + 3 ∧ y.regs 0 = x.regs 0 ∧ y.regs 7 = 1 ∧
      y.regs 1 = x.regs 6 ∧ y.regs 2 = 3 ∧
      readMemSlice y.mem (y.regs 1) 3 = [2, if b₀ then 1 else 0, if b₁ then 1 else 0] := by
  have hm0 : x.mem (x.regs 0) = if b₀ then 1 else 0 := by simpa [Block.read] using hpair.2.2.2 0
  have hm1 : x.mem (x.regs 0 + 1) = if b₁ then 1 else 0 := by
    simpa [Block.read] using hpair.2.2.2 1
  let x₁ := x.set 8 (if b₀ then 1 else 0)
  let x₂ := x₁.set 9 (x.regs 0 + 1)
  let x₃ := x₂.set 9 (if b₁ then 1 else 0)
  let x₄ := x₃.set 2 2
  have e1 : Exec (B := .standard) w (.op (.load 8 0)) x x₁ 1 := by
    simpa [x₁, hm0] using Exec.load (B := .standard) (w := w) (x := x) (d := 8) (a := 0)
  have e2 : Exec (B := .standard) w (.op (.bin .add 9 0 7)) x₁ x₂ 1 := by
    simpa [x₁, x₂, Data.set, BinOp.eval, hone] using
      Exec.bin (w := w) (x := x₁) (f := .add) (d := 9) (i := 0) (j := 7)
        (by simpa [x₁, Data.set, BinOp.eval, hone] using (show Fits w (x.regs 0 + 1) by fits))
  have e3 : Exec (B := .standard) w (.op (.load 9 9)) x₂ x₃ 1 := by
    simpa [x₁, x₂, x₃, Data.set, hm1] using
      Exec.load (B := .standard) (w := w) (x := x₂) (d := 9) (a := 9)
  have e4 : Exec (B := .standard) w (.op (.bin .add 2 7 7)) x₃ x₄ 1 := by
    simpa [x₁, x₂, x₃, x₄, Data.set, BinOp.eval, hone] using
      Exec.bin (w := w) (x := x₃) (f := .add) (d := 2) (i := 7) (j := 7)
        (by simpa [x₁, x₂, x₃, Data.set, BinOp.eval, hone] using (show Fits w 2 by fits))
  obtain ⟨x₅, e5, hx₅1, hx₅6, hx₅mem, hext, _, hx₅pres⟩ :=
    allocWords_exec (w := w) (k := 3) (hp := 6) (dst := 1) (cursor := 10) (one := 7)
      (fields := ![2, 8, 9]) x₄ (by decide) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) (by decide) (by decide)
      (by simp [x₄, x₃, x₂, x₁, Data.set, hone]) (by simpa [x₄, x₃, x₂, x₁, Data.set] using hfit)
  let x₆ := x₅.set 2 3
  have hx₅2 : x₅.regs 2 = 2 := by rw [hx₅pres 2 (by decide) (by decide) (by decide)]; simp [x₄]
  have hx₅7 : x₅.regs 7 = 1 := by
    rw [hx₅pres 7 (by decide) (by decide) (by decide)]; simp [x₄, x₃, x₂, x₁, Data.set, hone]
  have e6 : Exec (B := .standard) w (.op (.bin .add 2 2 7)) x₅ x₆ 1 := by
    simpa [x₆, Data.set, BinOp.eval, hx₅2, hx₅7] using
      Exec.bin (w := w) (x := x₅) (f := .add) (d := 2) (i := 2) (j := 7)
        (by simpa [BinOp.eval, hx₅2, hx₅7] using (show Fits w 3 by fits))
  have hx₄hp : x₄.regs 6 = x.regs 6 := by simp [x₄, x₃, x₂, x₁, Data.set]
  refine ⟨x₆, ⟨14, le_rfl, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))⟩,
    by simpa [x₆, hx₄hp, x₄, x₃, x₂, x₁, Data.set] using hext,
    by simpa [x₆, Data.set, hx₄hp] using hx₅6,
    by simpa [x₆, Data.set, x₄, x₃, x₂, x₁] using hx₅pres 0 (by decide) (by decide) (by decide),
    by simpa [x₆, Data.set] using hx₅7, by simpa [x₆, Data.set, hx₄hp] using hx₅1,
    by simp [x₆, Data.set], ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [getElem_readMemSlice]
  have hwi : x₆.mem (x₆.regs 1 + i) =
      x₄.regs ((![2, 8, 9] : Fin 3 → Fin 11) ⟨i, by simpa using hi⟩) := by
    simpa [x₆, Data.set, hx₅1, hx₄hp, hx₅mem] using
      writeWords_add_fin x₄.mem (x₄.regs 6) (fun j : Fin 3 => x₄.regs (![2, 8, 9] j))
        ⟨i, by simpa using hi⟩
  rw [hwi]
  have hi3 : i < 3 := by simpa using hi
  interval_cases i <;> simp [x₄, x₃, x₂, x₁, Data.set]

private theorem extractBitCode_exec (w : ℕ) (x : Data 11) (lenReg kReg dst : Fin 11)
    (hlen : lenReg ≠ dst) (hk : kReg ≠ dst) (h3 : (3 : Fin 11) ≠ dst) (h7 : (7 : Fin 11) ≠ dst)
    (hone : x.regs 7 = 1) (hfit1 : Fits w 1)
    (hfitAddr : x.regs kReg ≤ x.regs lenReg → Fits w (x.regs 3 + x.regs kReg)) :
    ∃ y, ExecWithin w (extractBitCode lenReg kReg dst) x y 6 ∧
      y.mem = x.mem ∧
      y.regs dst =
        (if x.regs lenReg < x.regs kReg then 0 else x.mem (x.regs 3 + x.regs kReg) &&& 1) ∧
      ∀ j, j ≠ dst → y.regs j = x.regs j := by
  let x₁ := x.set dst 0
  have e1 : Exec (B := .standard) w (.op (.bin .sub dst 7 7)) x x₁ 1 := by
    simpa [x₁, BinOp.eval, hone] using
      Exec.bin (w := w) (x := x) (f := .sub) (d := dst) (i := 7) (j := 7)
        (by simp [BinOp.eval, hone])
  by_cases hlt : x.regs lenReg < x.regs kReg
  · have hc : (Cond.lt lenReg kReg).Holds x₁ := by
      simp [Cond.Holds, x₁, Data.set, hlen, hk, hlt]
    exact ⟨x₁, ⟨2, by omega, e1.seq (Exec.branch_pos hc Cslib.Program.Exec.skip)⟩, rfl,
      by simp [x₁, Data.set, hlt], fun j hj => by simp [x₁, Data.set, hj]⟩
  · have hc : ¬(Cond.lt lenReg kReg).Holds x₁ := by
      simp [Cond.Holds, x₁, Data.set, hlen, hk, hlt]
    let x₂ := x₁.set dst (x.regs 3 + x.regs kReg)
    let x₃ := x₂.set dst (x.mem (x.regs 3 + x.regs kReg))
    let x₄ := x₃.set dst (x.mem (x.regs 3 + x.regs kReg) &&& 1)
    have hfitB : Fits w (x.mem (x.regs 3 + x.regs kReg) &&& 1) := by
      have : x.mem (x.regs 3 + x.regs kReg) &&& 1 ≤ 1 := by
        rw [Nat.and_one_is_mod]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      fits [this]
    have e2 : Exec (B := .standard) w (.op (.bin .add dst 3 kReg)) x₁ x₂ 1 := by
      simpa [x₁, x₂, Data.set, BinOp.eval, h3, hk] using
        Exec.bin (w := w) (x := x₁) (f := .add) (d := dst) (i := 3) (j := kReg)
          (by simpa [x₁, Data.set, BinOp.eval, h3, hk] using hfitAddr (by omega))
    have e3 : Exec (B := .standard) w (.op (.load dst dst)) x₂ x₃ 1 := by
      simpa [x₁, x₂, x₃, Data.set] using
        Exec.load (B := .standard) (w := w) (x := x₂) (d := dst) (a := dst)
    have e4 : Exec (B := .standard) w (.op (.bin .and dst dst 7)) x₃ x₄ 1 := by
      simpa [x₁, x₂, x₃, x₄, Data.set, BinOp.eval, h7, hone] using
        Exec.bin (w := w) (x := x₃) (f := .and) (d := dst) (i := dst) (j := 7)
          (by simpa [x₁, x₂, x₃, Data.set, BinOp.eval, h7, hone] using hfitB)
    exact ⟨x₄, ⟨6, le_rfl, e1.seq (Exec.branch_neg hc (e2.seq (e3.seq e4)))⟩, rfl,
      by simp [x₄, Data.set, hlt], fun j hj => by simp [x₄, x₃, x₂, x₁, Data.set, hj]⟩

private theorem packBits_one_getElem? (resp : List Bool) (i : ℕ) :
    (resp.length :: packBits 1 resp)[i + 1]? = (resp[i]?).map Bool.toNat := by
  induction resp generalizing i with
  | nil => simp
  | cons b bs ih =>
    rw [List.getElem?_cons_succ, packBits_cons Nat.one_pos]
    cases i with
    | zero => simp [BitString.lsbValue_singleton]
    | succ j => simpa [List.drop_succ_cons] using ih j

private theorem packedPairDecCode_exec (w : ℕ) (x : Data 11) (resp : List Bool)
    (repWords : List ℕ) (hpos : 1 ≤ x.regs 6) (hone : x.regs 7 = 1)
    (hrep : (FunctionOracleCodec.packed 1).decodeRep resp = some repWords)
    (hbelow : x.regs 3 + repWords.length ≤ x.regs 6)
    (hread : readMemSlice x.mem (x.regs 3) repWords.length = repWords)
    (hfit : Fits w (x.regs 6 + 2)) :
    ∃ y, ExecWithin w packedPairDecCode x y 21 ∧
      PrefixFrame (x.regs 6) (x.regs 6) (y.regs 6) x.mem y.mem ∧
      y.regs 6 = x.regs 6 + 2 ∧
      1 ≤ y.regs 5 ∧ y.regs 5 + 2 ≤ y.regs 6 ∧ Fits w (y.regs 5) ∧
      (Block.mk (y.regs 5) 2).Realizes y.mem
        ![if resp.getD 0 false then 1 else 0, if resp.getD 1 false then 1 else 0] := by
  rw [FunctionOracleCodec.packed_decodeRep_eq Nat.one_pos] at hrep
  cases hrep
  have hlenR : (resp.length :: packBits 1 resp).length = resp.length + 1 := by
    simp [length_packBits Nat.one_pos]
  have hm0 : x.mem (x.regs 3) = resp.length := by
    have h0 := readMemSlice_getElem_eq hread (i := 0) (by simp)
    rw [Nat.add_zero] at h0
    exact h0
  let x₁ := x.set 2 resp.length
  have e1 : Exec (B := .standard) w (.op (.load 2 3)) x x₁ 1 := by
    simpa [x₁, hm0] using Exec.load (B := .standard) (w := w) (x := x) (d := 2) (a := 3)
  obtain ⟨x₂, ⟨t2, ht2, e2⟩, hm2, hx₂8, hx₂p⟩ :=
    extractBitCode_exec w x₁ 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by simp [x₁, Data.set, hone]) (by fits)
      (fun hle => by
        have hle' : 1 ≤ resp.length := by simpa [x₁, Data.set, hone] using hle
        have hf : Fits w (x.regs 3 + 1) := by fits [hlenR, hbelow, hle']
        simpa [x₁, Data.set, hone] using hf)
  have hx₂2 : x₂.regs 2 = resp.length := by rw [hx₂p 2 (by decide)]; simp [x₁, Data.set]
  have hx₂3 : x₂.regs 3 = x.regs 3 := by rw [hx₂p 3 (by decide)]; simp [x₁, Data.set]
  have hx₂7 : x₂.regs 7 = 1 := by rw [hx₂p 7 (by decide)]; simp [x₁, Data.set, hone]
  let x₃ := x₂.set 1 2
  have e3 : Exec (B := .standard) w (.op (.bin .add 1 7 7)) x₂ x₃ 1 := by
    simpa [x₃, BinOp.eval, hx₂7] using
      Exec.bin (w := w) (x := x₂) (f := .add) (d := 1) (i := 7) (j := 7)
        (by simpa [BinOp.eval, hx₂7] using (show Fits w 2 by fits))
  obtain ⟨x₄, ⟨t4, ht4, e4⟩, hm4, hx₄9, hx₄p⟩ :=
    extractBitCode_exec w x₃ 2 1 9 (by decide) (by decide) (by decide) (by decide)
      (by simp [x₃, Data.set, hx₂7]) (by fits)
      (fun hle => by
        have hle' : 2 ≤ resp.length := by simpa [x₃, Data.set, hx₂2] using hle
        have hf : Fits w (x.regs 3 + 2) := by fits [hlenR, hbelow, hle']
        simpa [x₃, Data.set, hx₂3] using hf)
  have hx₄hp : x₄.regs 6 = x.regs 6 := by
    rw [hx₄p 6 (by decide)]; simp [x₃, Data.set, hx₂p 6 (by decide), x₁]
  obtain ⟨x₅, e5, hx₅5, hx₅6, _, hext, hblk, _⟩ :=
    allocWords_exec (w := w) (k := 2) (hp := 6) (dst := 5) (cursor := 10) (one := 7)
      (fields := ![8, 9]) x₄ (by decide) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hx₄p 7 (by decide)]; simp [x₃, Data.set, hx₂7]) (by rw [hx₄hp]; exact hfit)
  have hbit (i : ℕ) (hi : i < resp.length) :
      x.mem (x.regs 3 + (i + 1)) &&& 1 = if resp.getD i false then 1 else 0 := by
    have hmem := readMemSlice_getElem_eq hread (i := i + 1) (by omega)
    have hq := packBits_one_getElem? resp i
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at hq
    rw [hmem, hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    cases resp[i]'hi <;> decide
  have hr8 : x₄.regs 8 = if resp.getD 0 false then 1 else 0 := by
    rw [hx₄p 8 (by decide)]
    have h8 : x₃.regs 8 = if resp.length < 1 then 0 else x.mem (x.regs 3 + 1) &&& 1 := by
      simpa [x₃, Data.set, x₁, hone] using hx₂8
    rw [h8]
    by_cases h0 : resp.length < 1
    · have : resp = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp
    · simpa [h0] using hbit 0 (by omega)
  have hr9 : x₄.regs 9 = if resp.getD 1 false then 1 else 0 := by
    have h9 : x₄.regs 9 = if resp.length < 2 then 0 else x.mem (x.regs 3 + 2) &&& 1 := by
      simpa [x₃, Data.set, hm2, hx₂2, hx₂3, x₁] using hx₄9
    rw [h9]
    by_cases h1 : resp.length < 2
    · simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : resp.length ≤ 1), Option.getD_none, Bool.false_eq_true]
    · simpa [h1] using hbit 1 (by omega)
  have hfields : (fun i : Fin 2 => x₄.regs (![8, 9] i)) =
      ![if resp.getD 0 false then 1 else 0, if resp.getD 1 false then 1 else 0] := by
    funext i; fin_cases i <;> simp [hr8, hr9]
  refine ⟨x₅, ⟨1 + (t2 + (1 + (t4 + 7))), by omega,
      e1.seq (e2.seq (e3.seq (e4.seq e5)))⟩,
    by simpa [hx₄hp, hm4, hm2, x₃, x₁, Data.set] using hext, by simpa [hx₄hp] using hx₅6,
    by rw [hx₅5, hx₄hp]; exact hpos, by rw [hx₅5, hx₅6], by rw [hx₅5, hx₄hp]; fits,
    by simpa only [hfields] using hblk⟩

private def packedPairIfaceRealization :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let I : IfaceSig Empty :=
      { Tag := Unit, dom := fun _ => .prod .bool .bool, cod := fun _ => .prod .bool .bool,
        qCost := fun _ => 4096, qWidthDelta := fun _ => 0,
        smp := SampSig.empty Empty }
    let II : IfaceInterp S₀ I (probOracleSpec fun _ : Unit × List Bool => List Bool) :=
      { fwdU := fun n => ProbOracleComp.sample (ProbComp.unifFin n)
        enc := fun _ p => Sum.inr ((), [p.1, p.2])
        dec := fun _ _ bs => (bs.getD 0 false, bs.getD 1 false)
        smp := { samp := fun s => s.elim } }
    UniformIfaceRealization.FunctionOracle II BRep (FunctionOracleCodec.packed 1) 4 11 :=
  let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
  let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  let I : IfaceSig Empty :=
    { Tag := Unit, dom := fun _ => .prod .bool .bool, cod := fun _ => .prod .bool .bool,
      qCost := fun _ => 4096, qWidthDelta := fun _ => 0,
      smp := SampSig.empty Empty }
  let II : IfaceInterp S₀ I (probOracleSpec fun _ : Unit × List Bool => List Bool) :=
    { fwdU := fun n => ProbOracleComp.sample (ProbComp.unifFin n)
      enc := fun _ p => Sum.inr ((), [p.1, p.2])
      dec := fun _ _ bs => (bs.getD 0 false, bs.getD 1 false)
      smp := { samp := fun s => s.elim } }
  { smp := UniformSampRealization.empty (inferInstanceAs (IsEmpty Empty)) II.smp BRep
    argReg := 0, reqPtrReg := 1, reqLenReg := 2, repPtrReg := 3, repLenReg := 4,
    resReg := 5, hpReg := 6, oneReg := 7
    decInputRegs_nodup := by decide
    timeFactor := 1, spaceFactor := 1
    encCode := fun _ => packedPairEncCode
    decCode := fun _ => packedPairDecCode
    enc_isRandFree := fun _ => by
      simp [packedPairEncCode, Code.IsRandFree, allocWords_isRandFree]
    dec_isRandFree := fun _ => by
      simp [packedPairDecCode, extractBitCode, Code.IsRandFree, allocWords_isRandFree]
    enc_not_readsWidth := fun _ => by
      simp [packedPairEncCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, allocWords_not_readsWidth]
    dec_not_readsWidth := fun _ => by
      simp [packedPairDecCode, extractBitCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
        allocWords_not_readsWidth]
    enc_exec := fun w _ x p _ _ hpos hone _ _ hrep hsp => by
      rcases p with ⟨b₀, b₁⟩
      obtain ⟨h1, h2, h3, aW, bW, hblk, rfl, rfl⟩ := hrep
      change Fits w (x.regs 6 + 1 * (4096 + 1)) at hsp
      obtain ⟨y, hy, hext, hhp, harg, hone', hptr, hlen, hread⟩ :=
        packedPairEncCode_exec w x b₀ b₁ hpos hone ⟨h1, h2, h3, hblk⟩ (by fits)
      refine ⟨y, hy.mono (show 14 ≤ 1 * (4096 + 1) by decide), hext,
        show y.regs 6 ≤ x.regs 6 + 1 * (4096 + 1) by omega, harg, hone',
        show y.regs 2 ≤ 1 * (4096 + 1) by omega, ?_, ?_⟩
      · rw [hptr, hlen]
        exact Nat.le_of_lt (show Fits w (x.regs 6 + 3) by fits)
      · rw [hlen, hread]
        have hpack : [2, if b₀ then 1 else 0, if b₁ then 1 else 0] =
            ([b₀, b₁] : List Bool).length :: packBits 1 [b₀, b₁] := by
          cases b₀ <;> cases b₁ <;> simp [packBits_cons Nat.one_pos]
        rw [hpack, FunctionOracleCodec.packed_roundTrip Nat.one_pos [b₀, b₁]]
    dec_exec := fun w _ x _ resp repWords _ _ hpos hone _ _ _ hrep hbelow _ hread hsp => by
      change Fits w (x.regs 6 + 1 * (4096 + 1)) at hsp
      obtain ⟨y, hy, hext, hhp, h1, h2, h3, hblk⟩ :=
        packedPairDecCode_exec w x resp repWords hpos hone hrep hbelow hread (by fits)
      exact ⟨y, hy.mono (show 21 ≤ 1 * (4096 + 1) by decide), hext,
        show y.regs 6 ≤ x.regs 6 + 1 * (4096 + 1) by omega,
        h1, h2, h3, _, _, hblk, rfl, rfl⟩ }

/-- Multi-word `UniformIfaceRealization.FunctionOracle` round-trip over the width-independent
1-bit-per-word codec `FunctionOracleCodec.packed 1` at `w = 64` with `qCost = 4096` and decoupled
`qWidthDelta = 0`: encodes a 2-bit pair `(b₀, b₁) : Bool × Bool` into the 3-word slice
`[2, b₀, b₁]`, runs `WordRAM.runOracleWith` on `.oracle () reqPtr reqLen hp repLen`, runs
`advanceReplyCode`, and decodes the 3-word reply `[2, r₀, r₁]` into a `.prod .bool .bool` `ValRep`
through both `R` and `R.rename`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let I : IfaceSig Empty :=
      { Tag := Unit, dom := fun _ => .prod .bool .bool, cod := fun _ => .prod .bool .bool,
        qCost := fun _ => 4096, qWidthDelta := fun _ => 0,
        smp := SampSig.empty Empty }
    let II : IfaceInterp S₀ I (probOracleSpec fun _ : Unit × List Bool => List Bool) :=
      { fwdU := fun n => ProbOracleComp.sample (ProbComp.unifFin n)
        enc := fun _ p => Sum.inr ((), [p.1, p.2])
        dec := fun _ _ bs => (bs.getD 0 false, bs.getD 1 false)
        smp := { samp := fun s => s.elim } }
    ∃ R : UniformIfaceRealization.FunctionOracle II BRep (FunctionOracleCodec.packed 1) 4 12,
      ∀ (b₀ b₁ r₀ r₁ : Bool),
        let x : Data 12 := {
          regs := ![1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0]
          mem := fun a =>
            if a = 1 then (if b₀ then 1 else 0) else if a = 2 then (if b₁ then 1 else 0) else 0 }
        let p : OracleProgram .standard 12 Unit :=
          [.oracle () R.reqPtrReg R.reqLenReg R.hpReg R.repLenReg]
        let doQuery : Unit → List ℕ → FunctionOracleComp Unit (Option (List ℕ)) :=
          fun _ _ => pure (some [2, if r₀ then 1 else 0, if r₁ then 1 else 0])
        ∃ y₁ yMid x₂ y₂ : Data 12,
          ExecWithin 64 (R.encCode ()) x y₁ (R.timeFactor * 4097) ∧
          y₁.regs R.reqLenReg ≤ R.spaceFactor * 4097 ∧
          (FunctionOracleCodec.packed 1).encodeReq
            (readMemSlice y₁.mem (y₁.regs R.reqPtrReg) (y₁.regs R.reqLenReg)) = [b₀, b₁] ∧
          runOracleWith 64 p doQuery (1 + y₁.regs R.reqLenReg + 3) (.running ⟨0, y₁⟩) =
            pure (.running ⟨1, yMid⟩) ∧
          ExecWithin 64 R.advanceReplyCode yMid x₂ 2 ∧
          ExecWithin 64 (R.decCode ()) x₂ y₂ (R.timeFactor * 4097) ∧
          ValRep (BRep 64) (y₂.regs R.hpReg) y₂.mem (.prod .bool .bool) (r₀, r₁)
            (y₂.regs R.resReg) := by
  intro S₀ BRep I II
  let R := packedPairIfaceRealization.rename Fin.castSucc (Fin.castSucc_injective 11)
  refine ⟨R, fun b₀ b₁ r₀ r₁ => ?_⟩
  let x : Data 12 := {
    regs := ![1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0]
    mem := fun a =>
      if a = 1 then (if b₀ then 1 else 0) else if a = 2 then (if b₁ then 1 else 0) else 0 }
  let p : OracleProgram .standard 12 Unit :=
    [.oracle () R.reqPtrReg R.reqLenReg R.hpReg R.repLenReg]
  let doQuery : Unit → List ℕ → FunctionOracleComp Unit (Option (List ℕ)) :=
    fun _ _ => pure (some [2, if r₀ then 1 else 0, if r₁ then 1 else 0])
  have hbdd : x.Bounded 64 := ⟨fun i => by
    dsimp only [x]
    fin_cases i <;> decide,
    fun a => by
      dsimp only [x]
      split_ifs <;> decide⟩
  have hrepIn : ValRep (BRep 64) (x.regs R.hpReg) x.mem (.prod .bool .bool) (b₀, b₁)
      (x.regs R.argReg) :=
    ⟨show 1 ≤ 1 by decide, show 1 + 2 ≤ 3 by decide, show Fits 64 1 by decide,
      if b₀ then 1 else 0, if b₁ then 1 else 0,
      fun i => by
        fin_cases i <;>
          simp [Block.read, R, packedPairIfaceRealization, x, UniformIfaceRealization.rename],
      rfl, rfl⟩
  have hrepOut : (FunctionOracleCodec.packed 1).decodeRep [r₀, r₁] =
      some [2, if r₀ then 1 else 0, if r₁ then 1 else 0] := by
    cases r₀ <;> cases r₁ <;>
      simp [FunctionOracleCodec.packed_decodeRep_eq, packBits_cons Nat.one_pos]
  obtain ⟨y₁, yMid, x₂, y₂, hy₁, hreqLen, _, hreq₁, _, hrunO, hAdv, hy₂, _, _, hval₂⟩ :=
    R.exec_query_roundTrip 64 0 p doQuery () x (b₀, b₁) [r₀, r₁]
      [2, if r₀ then 1 else 0, if r₁ then 1 else 0] 1 rfl (fun _ _ => rfl) hbdd
      (show 1 ≤ 3 by decide) rfl
      ⟨trivial, trivial⟩ (by decide) hrepIn hrepOut
      (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · decide
        · cases r₀ <;> decide
        · cases r₁ <;> decide)
      (show Fits 64 (3 + 2 * 1 * 4097 + 3) by decide)
  exact ⟨y₁, yMid, x₂, y₂, hy₁, hreqLen,
    by simpa only [II, Sum.inr.injEq, Prod.mk.injEq, true_and] using hreq₁,
    hrunO, hAdv, hy₂, hval₂⟩
