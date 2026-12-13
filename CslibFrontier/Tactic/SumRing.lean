/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring.RingNF

/-!
# Ring normalization for `Finset.sum` equalities

`sum_ring` closes equalities involving multilinear `Finset.sum` expressions over commutative
semirings, commutative rings, and fields:

1. Optional `[d₁, …]` simplification runs `try simp only [d₁, …]` before and (when needed) after
   sum expansion.
2. Targeted structural normalization distributes `*`, `/`, and `^ 2` across `+`/`-` around
   `Finset.sum`, pushes them into sums (`Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_div`,
   `← Finset.sum_neg_distrib`), splits additive summands (`Finset.sum_add_distrib`,
   `Finset.sum_sub_distrib`), and collapses constant sums (`Finset.sum_const_zero`,
   `Finset.sum_const`, `nsmul_eq_mul`).
3. Nested independent sums are canonically ordered with `Finset.sum_comm` (bounded to tower
   depth `12`), with a bounded equal-domain swap fallback (`[r]` and `[r, r + 1, r]`) for
   symmetric `∑ i ∈ s, ∑ j ∈ s`.
4. Additive terms sharing the same canonical binder tower are grouped and merged, matching towers
   are discharged by peeling `Finset.sum` binders + `ring`, and the remaining outer equation is
   closed by `ring`.

## Main definitions

* `sum_ring`: close a `Finset.sum` ring equality, with optional `[d₁, …]` unfolding.
-/

public meta section

namespace Cslib.Tactic.SumRing

open Lean Meta Elab Tactic Parser.Tactic
open Mathlib.Tactic (AtomM)

private def maxTowerDepth : Nat := 12

/-- A single `Finset.sum` binder layer `(sumConst, α, β, inst, s, binderName)`. -/
private abbrev SumBinder := Expr × Expr × Expr × Expr × Expr × Name

/-- Per-invocation cache of carrier universe levels, typeclass instances, and defeq checks.
Results are only cached when computed in the initial goal context (`baseLCtx`) without outer
metavariables so binder-local instances inside `Finset.sum` can never leak out of scope. -/
private structure SRState where
  baseLCtx : LocalContext
  baseLocalInsts : LocalInstances
  lctxHasOuterMVar : Bool
  levelCache : Std.HashMap Expr (Option Level) := {}
  instCache : Std.HashMap (Name × Expr) (Option Expr) := {}
  defEqCache : Std.HashMap (Expr × Expr) Bool := {}

private abbrev SRM := StateRefT SRState MetaM

/-- Strip annotations (`Expr.mdata`, `optParam`, `autoParam`, `outParam`) and head beta-redexes to
a fixpoint so beta-exposed `no_index` metadata never defeats structural matching. -/
private partial def stripBetaAnnotations (e : Expr) : Expr :=
  let e1 := e.cleanupAnnotations
  let e2 := e1.headBeta
  if e2 == e1 then e1 else stripBetaAnnotations e2

private def hasFinsetSum (e : Expr) : Bool :=
  (e.find? fun sub => sub.cleanupAnnotations.isAppOfArity ``Finset.sum 5).isSome

private def hasFinsetSumOrCard (e : Expr) : Bool :=
  (e.find? fun sub =>
    let sub := sub.cleanupAnnotations
    sub.isAppOfArity ``Finset.sum 5 ||
    sub.isAppOfArity ``Finset.card 2 ||
    sub.isAppOfArity ``HSMul.hSMul 6).isSome

private def isLitNat (e : Expr) (n : Nat) : Bool :=
  let e := e.cleanupAnnotations
  e == mkRawNatLit n ||
    match_expr e with
    | OfNat.ofNat _ k _ => k.cleanupAnnotations == mkRawNatLit n
    | _ => false

private def allFVarsInBase (baseLCtx : LocalContext) (e : Expr) : Bool :=
  !e.hasFVar || (collectFVars {} e).fvarIds.all baseLCtx.contains

private def canCache1 (s : SRState) (e : Expr) : Bool :=
  !s.lctxHasOuterMVar && !e.hasMVar && allFVarsInBase s.baseLCtx e

private def getTypeLevel? (ty : Expr) : SRM (Option Level) := do
  let s ← get
  if canCache1 s ty then
    if let some r := s.levelCache[ty]? then return r
    let r ← withLCtx s.baseLCtx s.baseLocalInsts do
      match ← whnf (← inferType ty) with
      | .sort u => pure u.dec
      | _ => pure none
    modify fun st => { st with levelCache := st.levelCache.insert ty r }
    return r
  match ← whnf (← inferType ty) with
  | .sort u => pure u.dec
  | _ => pure none

private def synthCached (tag : Name) (ty : Expr) : SRM (Option Expr) := do
  let s ← get
  if canCache1 s ty then
    if let some r := s.instCache[(tag, ty)]? then return r
    let r ← withLCtx s.baseLCtx s.baseLocalInsts do
      return (← trySynthInstance ty).toOption
    modify fun st => { st with instCache := st.instCache.insert (tag, ty) r }
    return r
  return (← trySynthInstance ty).toOption

private def synthClass1 (cls : Name) (u : Level) (carrier : Expr) : SRM (Option Expr) :=
  synthCached cls (mkApp (.const cls [u]) carrier)

private def defEqCached (a b : Expr) : SRM Bool := do
  if a == b then return true
  let s ← get
  if canCache1 s a && canCache1 s b then
    if let some r := s.defEqCache[(a, b)]? then return r
    let r ← withLCtx s.baseLCtx s.baseLocalInsts do
      withNewMCtxDepth <| isDefEq a b
    modify fun st => { st with defEqCache := st.defEqCache.insert (a, b) r }
    return r
  withNewMCtxDepth <| isDefEq a b

/-- Short-circuiting check that `α₁`, `α₂`, `α₃` are all definitionally equal to `β`. -/
private def defEq3 (α₁ α₂ α₃ β : Expr) : SRM Bool := do
  unless ← defEqCached α₁ β do return false
  unless ← defEqCached α₂ β do return false
  defEqCached α₃ β

/-- Apply a chain of 1-carrier typeclass projections `[p₁, p₂, …]` at universe `u`. -/
private def mkProjChain (u : Level) (β inst : Expr) (projs : List Name) : Expr :=
  projs.foldl (fun acc nm => mkApp2 (.const nm [u]) β acc) inst

/-- Direct `Eq.trans` with known universe level and carrier type (avoids `inferType`). -/
private def mkEqTransU (u : Level) (α a b c p1 p2 : Expr) : Expr :=
  mkApp6 (.const ``Eq.trans [u.succ]) α a b c p1 p2

private def mkEqSymmU (u : Level) (α a b p : Expr) : Expr :=
  mkApp4 (.const ``Eq.symm [u.succ]) α a b p

private def mkEqReflU (u : Level) (α a : Expr) : Expr :=
  mkApp2 (.const ``Eq.refl [u.succ]) α a

private def chainProofU (u : Level) (α a b c : Expr)
    (p1? p2? : Option Expr) : Option Expr :=
  match p1?, p2? with
  | none, none => none
  | some p1, none => some p1
  | none, some p2 => some p2
  | some p1, some p2 => some (mkEqTransU u α a b c p1 p2)

private def chainProofMeta (p1? p2? : Option Expr) : MetaM (Option Expr) :=
  match p1?, p2? with
  | none, none => return none
  | some p1, none => return some p1
  | none, some p2 => return some p2
  | some p1, some p2 => some <$> mkEqTrans p1 p2

/-- Direct `congr` on a homogeneous binary op `f : α → α → α`. -/
private def mkBinCongrU (u : Level) (α f x₁ x₂ y₁ y₂ : Expr)
    (px? py? : Option Expr) : Option Expr :=
  let su := u.succ
  match px?, py? with
  | none, none => none
  | some px, none =>
    let hf := mkApp6 (.const ``congrArg [su, su]) α (.forallE `_ α α .default) x₁ x₂ f px
    some (mkApp6 (.const ``congrFun [su, su]) α (.lam `_ α α .default) (mkApp f x₁) (mkApp f x₂)
      hf y₁)
  | none, some py =>
    some (mkApp6 (.const ``congrArg [su, su]) α α y₁ y₂ (mkApp f x₁) py)
  | some px, some py =>
    let hf := mkApp6 (.const ``congrArg [su, su]) α (.forallE `_ α α .default) x₁ x₂ f px
    some (mkApp8 (.const ``_root_.congr [su, su]) α α (mkApp f x₁) (mkApp f x₂) y₁ y₂ hf py)

/-- Direct `Finset.sum` congruence proof `∑ x ∈ s, fOld x = ∑ x ∈ s, body' x` using `@funext`
and `@congrArg` without `mkAppM` or `inferType`. -/
private def mkSumCongrFast (sumFn α β inst s fOld : Expr) (nx : Name) (bix : BinderInfo)
    (fv body' pf : Expr) : MetaM (Expr × Expr) := do
  let g := Expr.lam nx α (body'.abstract #[fv]) bix
  let rhs := mkApp5 sumFn α β inst s g
  match sumFn with
  | .const _ [uα, uβ] =>
    let suα := uα.succ; let suβ := uβ.succ
    let uFun := mkLevelMax suα suβ
    let hfun := mkApp5 (.const ``funext [suα, suβ])
      α (.lam nx α β .default) fOld g (.lam nx α (pf.abstract #[fv]) bix)
    let hcongr := mkApp6 (.const ``congrArg [uFun, suβ])
      (.forallE nx α β .default) β fOld g (mkApp4 sumFn α β inst s) hfun
    return (rhs, hcongr)
  | _ =>
    let hfun ← mkAppM ``funext #[← mkLambdaFVars #[fv] pf]
    return (rhs, ← mkCongrArg (mkApp4 sumFn α β inst s) hfun)

/-- Run `Mathlib.Tactic.Ring.Common.eval` directly in `AtomM` using a pre-synthesized
`Ring.Common.Cache`, returning `none` on mismatch without invoking `RingNF.cleanup`. Catches
normal errors and `maxRecDepth` while propagating interrupts and `maxHeartbeats`. -/
private def runRingWithCache? (w : Level) (γ sγ : Expr)
    (c : Mathlib.Tactic.Ring.Common.Cache (u := w) (α := γ) sγ) (x₁ x₂ : Expr) :
    MetaM (Option Expr) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let res ← AtomM.run .reducible do
        let ⟨a, va, pa⟩ ← Mathlib.Tactic.Ring.Common.eval
          Mathlib.Tactic.Ring.rcℕ (Mathlib.Tactic.Ring.ringCompute c) c x₁
        let ⟨_, vb, pb⟩ ← Mathlib.Tactic.Ring.Common.eval
          Mathlib.Tactic.Ring.rcℕ (Mathlib.Tactic.Ring.ringCompute c) c x₂
        unless va.eq Mathlib.Tactic.Ring.rcℕ (Mathlib.Tactic.Ring.ringCompute c) vb do
          return none
        return some (mkApp6 (.const ``Mathlib.Tactic.Ring.of_eq [w.succ]) γ x₁ x₂ a pa pb)
      match res with
      | some pf => return some pf
      | none => restoreState saved; return none)
    (fun ex => do
      restoreState saved
      if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
      return none)

/-- Prove `e₁ = e₂` in a commutative (semi)ring (or via `CSLift`) directly in `AtomM`, reusing
cached `CommSemiring`/`CommRing`/`Semifield`/`CharZero` instances across the `sum_ring` call. -/
private def proveRingEq? (e₁ e₂ : Expr) (α? : Option Expr := none) : SRM (Option Expr) := do
  if e₁ == e₂ then return some (← mkEqRefl e₁)
  let α ← match α? with
    | some α => pure α
    | none => inferType e₁
  let α := stripBetaAnnotations α
  let some v ← getTypeLevel? α | return none
  if let some sα ← synthClass1 ``CommSemiring v α then
    let rα ← match ← synthClass1 ``CommRing v α with
      | some r =>
        if ← defEqCached sα (mkApp2 (.const ``CommRing.toCommSemiring [v]) α r) then pure (some r)
        else pure none
      | none => pure none
    let dsα ← match ← synthClass1 ``Semifield v α with
      | some d =>
        if ← defEqCached sα (mkApp2 (.const ``Semifield.toCommSemiring [v]) α d) then pure (some d)
        else pure none
      | none => pure none
    let amwo := mkProjChain v α sα
      [``CommSemiring.toSemiring, ``Semiring.toNonAssocSemiring,
       ``NonAssocSemiring.toAddCommMonoidWithOne, ``AddCommMonoidWithOne.toAddMonoidWithOne]
    let czα ← synthCached ``CharZero (mkApp2 (.const ``CharZero [v]) α amwo)
    let c : Mathlib.Tactic.Ring.Common.Cache (u := v) (α := α) sα := ⟨rα, dsα, czα⟩
    return ← runRingWithCache? v α sα c e₁ e₂
  -- `CSLift` fallback for carriers without a `CommSemiring` instance.
  let saved ← Meta.saveState
  tryCatchRuntimeEx
    (do
      let β ← mkFreshExprMVar (mkSort (.succ v))
      let e₁' ← mkFreshExprMVar β
      let e₂' ← mkFreshExprMVar β
      let instL ← synthInstance (mkApp2 (.const ``Mathlib.Tactic.Ring.CSLift [v]) α β)
      let β ← instantiateMVars β
      let sβ ← synthInstance (mkApp (.const ``CommSemiring [v]) β)
      let h1 ← synthInstance
        (mkApp5 (.const ``Mathlib.Tactic.Ring.CSLiftVal [v]) α β instL e₁ e₁')
      let h2 ← synthInstance
        (mkApp5 (.const ``Mathlib.Tactic.Ring.CSLiftVal [v]) α β instL e₂ e₂')
      let e₁' ← instantiateMVars e₁'
      let e₂' ← instantiateMVars e₂'
      let instL ← instantiateMVars instL
      let sβ ← instantiateMVars sβ
      let h1 ← instantiateMVars h1
      let h2 ← instantiateMVars h2
      let c ← Mathlib.Tactic.Ring.Common.mkCache (u := v) (α := β) sβ
      let some eq' ← runRingWithCache? v β sβ c e₁' e₂' | do saved.restore; return none
      return some (mkAppN (.const ``Mathlib.Tactic.Ring.of_lift [v])
        #[α, β, instL, e₁, e₂, e₁', e₂', h1, h2, eq']))
    (fun ex => do
      saved.restore
      if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
      return none)

/-- Swap two independent adjacent `Finset.sum` layers at depth `k` (`0` = outermost). -/
private def swapSumAt (e : Expr) : Nat → MetaM (Option (Expr × Expr))
  | 0 => do
    match_expr stripBetaAnnotations e with
    | fn@Finset.sum α β inst s lamE =>
      let .lam nx dx bodyx bix := lamE | return none
      match_expr stripBetaAnnotations bodyx with
      | ifn@Finset.sum iα iβ iinst is ilamE =>
        let .lam ny dy bodyxy biy := ilamE | return none
        let iα ← if iα.hasLooseBVar 0 then Core.betaReduce iα else pure iα
        let is ← if is.hasLooseBVar 0 then Core.betaReduce is else pure is
        let dy ← if dy.hasLooseBVar 0 then Core.betaReduce dy else pure dy
        if iα.hasLooseBVar 0 || is.hasLooseBVar 0 || dy.hasLooseBVar 0 then
          return none
        let α' := iα.lowerLooseBVars 1 1
        let t := is.lowerLooseBVars 1 1
        let β := stripBetaAnnotations β
        let carrierOk ← if !iβ.hasLooseBVar 0 && β == iβ.lowerLooseBVars 1 1 then pure true
          else withLocalDecl nx bix dx fun fvx =>
            withNewMCtxDepth <| isDefEq β (iβ.instantiate1 fvx)
        unless carrierOk do return none
        let instOk ← if !iinst.hasLooseBVar 0 && inst == iinst.lowerLooseBVars 1 1 then pure true
          else withLocalDecl nx bix dx fun fvx =>
            withNewMCtxDepth <| isDefEq inst (iinst.instantiate1 fvx)
        unless instOk do return none
        let .const _ [uγ, uβ] := fn | return none
        let .const _ [uα, _] := ifn | return none
        let f2 := Expr.lam nx dx (Expr.lam ny dy bodyxy biy) bix
        let pf := mkAppN (mkConst ``Finset.sum_comm [uα, uβ, uγ])
          #[α', β, α, inst, s, t, f2]
        let sw ← withLocalDecl ny biy α' fun fvy => do
          let bX ← withLocalDecl nx bix dx fun fvx =>
            return (bodyxy.instantiateRev #[fvx, fvy]).abstract #[fvx]
          let inner := mkApp5 fn α β inst s (Expr.lam nx dx bX bix)
          return mkApp5 ifn α' β inst t (Expr.lam ny α' (inner.abstract #[fvy]) biy)
        return some (sw, pf)
      | _ => return none
    | _ => return none
  | k + 1 => do
    match_expr stripBetaAnnotations e with
    | fn@Finset.sum α β inst s lamE =>
      let .lam nx dx body bix := lamE | return none
      withLocalDecl nx bix dx fun fvx => do
        let some (b', pfb) ← swapSumAt (body.instantiate1 fvx) k | return none
        return some (← mkSumCongrFast fn α β inst s lamE nx bix fvx b' pfb)
    | _ => return none

/-- Bubble the outer `Finset.sum` down through an already-sorted inner tower in `O(d)` swaps. -/
private partial def bubbleDown (e : Expr) (depth : Nat) : MetaM (Expr × Option Expr) := do
  if depth >= maxTowerDepth then return (e, none)
  match_expr stripBetaAnnotations e with
  | Finset.sum α _ _ s lamE =>
    let .lam _ _ bodyx _ := lamE | return (e, none)
    match_expr stripBetaAnnotations bodyx with
    | Finset.sum iα _ _ is _ =>
      let iα ← if iα.hasLooseBVar 0 then Core.betaReduce iα else pure iα
      let is ← if is.hasLooseBVar 0 then Core.betaReduce is else pure is
      if iα.hasLooseBVar 0 || is.hasLooseBVar 0 then return (e, none)
      let α' := iα.lowerLooseBVars 1 1; let t := is.lowerLooseBVars 1 1
      let α'R ← whnfR α'; let a0R ← whnfR α
      unless Expr.lt α'R a0R || (α'R == a0R && Expr.lt t s) do return (e, none)
      let some (swapped, pf1) ← swapSumAt e 0 | return (e, none)
      match_expr swapped with
      | sfn@Finset.sum sα sβ sinst ss slamE =>
        let .lam ny dy inner biy := slamE | return (swapped, some pf1)
        withLocalDecl ny biy dy fun fvy => do
          let (inner', pf2?) ← bubbleDown (inner.instantiate1 fvy) (depth + 1)
          match pf2? with
          | none => return (swapped, some pf1)
          | some pf2 =>
            let (res, hcongr) ←
              mkSumCongrFast sfn sα sβ sinst ss slamE ny biy fvy inner' pf2
            return (res, some (← mkEqTrans pf1 hcongr))
      | _ => return (swapped, some pf1)
    | _ => return (e, none)
  | _ => return (e, none)

/-- Phase 2: canonically sort nested independent `Finset.sum` towers via direct `O(d²)` insertion
sort across additive/sum structure (bounded to `maxTowerDepth`). -/
private partial def sortSums (e : Expr) (depth : Nat := 0) : MetaM (Expr × Option Expr) := do
  let e := stripBetaAnnotations e
  match_expr e with
  | fn@Finset.sum α β inst s lamE =>
    if depth >= maxTowerDepth then return (e, none)
    let .lam nx dx body bix := lamE | return (e, none)
    let bodyHead := stripBetaAnnotations body
    let needInner :=
      bodyHead.isAppOfArity ``Finset.sum 5 ||
      bodyHead.isAppOfArity ``HAdd.hAdd 6 ||
      bodyHead.isAppOfArity ``HSub.hSub 6
    let (e1, pf1?) ← if !needInner then pure (e, none) else
      withLocalDecl nx bix dx fun fvx => do
        let (b', pfb?) ← sortSums (body.instantiate1 fvx) (depth + 1)
        match pfb? with
        | none => return (e, none)
        | some pfb =>
          let (e1, h) ← mkSumCongrFast fn α β inst s lamE nx bix fvx b' pfb
          return (e1, some h)
    let (e2, pf2?) ← bubbleDown e1 depth
    return (e2, ← chainProofMeta pf1? pf2?)
  | fn@HAdd.hAdd α₁ α₂ α₃ inst x y => sortBin (mkApp4 fn α₁ α₂ α₃ inst) x y
  | fn@HSub.hSub α₁ α₂ α₃ inst x y => sortBin (mkApp4 fn α₁ α₂ α₃ inst) x y
  | _ => return (e, none)
where
  sortBin (f x y : Expr) : MetaM (Expr × Option Expr) := do
    let (x', px?) ← sortSums x 0; let (y', py?) ← sortSums y 0
    match px?, py? with
    | none, none => return (mkApp2 f x y, none)
    | some px, none => return (mkApp2 f x' y, some (← mkCongrFun (← mkCongrArg f px) y))
    | none, some py => return (mkApp2 f x y', some (← mkCongrArg (mkApp f x) py))
    | some px, some py => return (mkApp2 f x' y', some (← mkCongr (← mkCongrArg f px) py))

private def mkHAddOfACM (u : Level) (β instACM : Expr) : Expr :=
  mkProjChain u β instACM
    [``AddCommMonoid.toAddMonoid, ``AddMonoid.toAddZeroClass, ``AddZeroClass.toAddZero,
     ``AddZero.toAdd, ``instHAdd]

private def mkZeroOfACM (u : Level) (β instACM : Expr) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [u]) β (mkRawNatLit 0)
    (mkProjChain u β instACM
      [``AddCommMonoid.toAddMonoid, ``AddMonoid.toAddZeroClass, ``AddZeroClass.toAddZero,
       ``AddZero.toZero, ``Zero.toOfNat0])

private def mkHMulOfNUNAS (u : Level) (β instN : Expr) : Expr :=
  mkProjChain u β instN [``NonUnitalNonAssocSemiring.toDistrib, ``Distrib.toMul, ``instHMul]

private def mkACMOfNUNAS (u : Level) (β instN : Expr) : Expr :=
  mkApp2 (.const ``NonUnitalNonAssocSemiring.toAddCommMonoid [u]) β instN

private def mkHSubOfSCM (u : Level) (β instSCM : Expr) : Expr :=
  mkProjChain u β instSCM
    [``SubtractionCommMonoid.toSubtractionMonoid, ``SubtractionMonoid.toSubNegMonoid,
     ``SubNegMonoid.toSub, ``instHSub]

private def mkNegOfSCM (u : Level) (β instSCM : Expr) : Expr :=
  mkProjChain u β instSCM
    [``SubtractionCommMonoid.toSubtractionMonoid, ``SubtractionMonoid.toSubNegZeroMonoid,
     ``SubNegZeroMonoid.toNegZeroClass, ``NegZeroClass.toNeg]

private def mkACMOfSCM (u : Level) (β instSCM : Expr) : Expr :=
  mkApp2 (.const ``SubtractionCommMonoid.toAddCommMonoid [u]) β instSCM

private def mkHDivOfDivSemiring (u : Level) (β instDS : Expr) : Expr :=
  mkProjChain u β instDS
    [``DivisionSemiring.toGroupWithZero, ``GroupWithZero.toDivInvMonoid,
     ``DivInvMonoid.toDiv, ``instHDiv]

private def mkHDivOfDivRing (u : Level) (β instDR : Expr) : Expr :=
  mkProjChain u β instDR [``DivisionRing.toDivInvMonoid, ``DivInvMonoid.toDiv, ``instHDiv]

private def mkHMulOfNUNAR (u : Level) (β instR : Expr) : Expr :=
  mkHMulOfNUNAS u β
    (mkApp2 (.const ``NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring [u]) β instR)

private def mkHSubOfNUNAR (u : Level) (β instR : Expr) : Expr :=
  mkProjChain u β instR
    [``NonUnitalNonAssocRing.toAddCommGroup, ``AddCommGroup.toAddGroup,
     ``AddGroup.toSubNegMonoid, ``SubNegMonoid.toSub, ``instHSub]

private def mkHAddOfDivSemiring (u : Level) (β instDS : Expr) : Expr :=
  mkProjChain u β instDS
    [``DivisionSemiring.toSemiring, ``instDistribOfSemiring, ``Distrib.toAdd, ``instHAdd]

private def mkHSubOfDivRing (u : Level) (β instDR : Expr) : Expr :=
  mkProjChain u β instDR
    [``DivisionRing.toRing, ``Ring.toAddGroupWithOne, ``AddGroupWithOne.toAddGroup,
     ``AddGroup.toSubNegMonoid, ``SubNegMonoid.toSub, ``instHSub]

private def mkHPowOfMonoid (u : Level) (β instM : Expr) : Expr :=
  mkApp3 (.const ``instHPow [u, .zero]) β (mkConst ``Nat)
    (mkProjChain u β instM [``Monoid.toNPow, ``NPow.toPow])

private def mkHMulOfMonoid (u : Level) (β instM : Expr) : Expr :=
  mkProjChain u β instM
    [``Monoid.toMulOneClass, ``MulOneClass.toMulOne, ``MulOne.toMul, ``instHMul]

private def mkHMulOfMulOne (u : Level) (β instMO : Expr) : Expr :=
  mkProjChain u β instMO [``MulOneClass.toMulOne, ``MulOne.toMul, ``instHMul]

private def mkOneOfMulOne (u : Level) (β instMO : Expr) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [u]) β (mkRawNatLit 1)
    (mkProjChain u β instMO [``MulOneClass.toMulOne, ``MulOne.toOne, ``One.toOfNat1])

private def mkNSMulOfNAS (u : Level) (β instNAS : Expr) : Expr :=
  mkApp3 (.const ``instHSMul [.zero, u]) (mkConst ``Nat) β
    (mkProjChain u β instNAS
      [``NonAssocSemiring.toAddCommMonoidWithOne, ``AddCommMonoidWithOne.toAddMonoidWithOne,
       ``AddMonoidWithOne.toAddMonoid, ``AddMonoid.toNSMul, ``NSMul.toSMul])

private def mkNatCastOfNAS (u : Level) (β instNAS n : Expr) : SRM Expr := do
  let castE := mkApp3 (.const ``Nat.cast [u]) β
    (mkProjChain u β instNAS
      [``NonAssocSemiring.toAddCommMonoidWithOne, ``AddCommMonoidWithOne.toAddMonoidWithOne,
       ``AddMonoidWithOne.toNatCast])
    n
  if β.isConstOf ``Nat then
    if ← defEqCached castE n then return n
  return castE

private def mkHMulOfNAS (u : Level) (β instNAS : Expr) : Expr :=
  mkHMulOfNUNAS u β (mkApp2 (.const ``NonAssocSemiring.toNonUnitalNonAssocSemiring [u]) β instNAS)

/-- Try applying a 1-step `Finset.mul_sum` (`onLeft = true`) or `Finset.sum_mul` (`false`). -/
private def tryMulSumSide (onLeft : Bool) (β hMulInst sumExpr factor : Expr) :
    SRM (Option (Expr × Expr)) := do
  match_expr stripBetaAnnotations sumExpr with
  | sumFn@Finset.sum α sβ sinst s lamE =>
    let .const _ [uα, uβ] := sumFn | return none
    let sβ := stripBetaAnnotations sβ
    unless ← defEqCached sβ β do return none
    let some instN ← synthClass1 ``NonUnitalNonAssocSemiring uβ sβ | return none
    let hMulExp := mkHMulOfNUNAS uβ sβ instN
    unless ← defEqCached hMulInst hMulExp do return none
    unless ← defEqCached sinst (mkACMOfNUNAS uβ sβ instN) do return none
    let thm := if onLeft then ``Finset.mul_sum else ``Finset.sum_mul
    let pf := mkAppN (.const thm [uα, uβ]) #[α, sβ, instN, s, lamE, factor]
    let (nx, dx, body, bix) := match lamE with
      | .lam n d b bi => (n, d, b, bi)
      | f => (`i, α, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)
    let lifted := factor.liftLooseBVars 0 1
    let hMulFn := .const ``HMul.hMul [uβ, uβ, uβ]
    let newBody := if onLeft then mkApp6 hMulFn sβ sβ sβ hMulExp lifted body
      else mkApp6 hMulFn sβ sβ sβ hMulExp body lifted
    let rhs := mkApp5 sumFn α sβ sinst s (.lam nx dx newBody bix)
    return some (rhs, pf)
  | _ => return none

/-- Try applying a 1-step `Finset.sum_div` (`(∑ i ∈ s, f i) / b = ∑ i ∈ s, f i / b`). -/
private def trySumDiv (β hDivInst sumExpr b : Expr) :
    SRM (Option (Expr × Expr)) := do
  match_expr stripBetaAnnotations sumExpr with
  | sumFn@Finset.sum α sβ sinst s lamE =>
    let .const _ [uα, uβ] := sumFn | return none
    let sβ := stripBetaAnnotations sβ
    unless ← defEqCached sβ β do return none
    let some instDS ← synthClass1 ``DivisionSemiring uβ sβ | return none
    let hDivExp := mkHDivOfDivSemiring uβ sβ instDS
    unless ← defEqCached hDivInst hDivExp do return none
    let acmDS := mkACMOfNUNAS uβ sβ
      (mkApp2 (.const ``NonAssocSemiring.toNonUnitalNonAssocSemiring [uβ]) sβ
        (mkApp2 (.const ``Semiring.toNonAssocSemiring [uβ]) sβ
          (mkApp2 (.const ``DivisionSemiring.toSemiring [uβ]) sβ instDS)))
    unless ← defEqCached sinst acmDS do return none
    let pf := mkAppN (.const ``Finset.sum_div [uα, uβ]) #[α, sβ, instDS, s, lamE, b]
    let (nx, dx, body, bix) := match lamE with
      | .lam n d b bi => (n, d, b, bi)
      | f => (`i, α, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)
    let hDivFn := .const ``HDiv.hDiv [uβ, uβ, uβ]
    let newBody := mkApp6 hDivFn sβ sβ sβ hDivExp body (b.liftLooseBVars 0 1)
    let rhs := mkApp5 sumFn α sβ sinst s (.lam nx dx newBody bix)
    return some (rhs, pf)
  | _ => return none

/-- Try applying a 1-step `mul_add` / `add_mul` / `mul_sub` / `sub_mul`. -/
private def tryMulDist (u : Level) (β hMulInst : Expr) (onLeft : Bool)
    (a b : Expr) : SRM (Option (Expr × Expr)) := do
  let side := stripBetaAnnotations (if onLeft then b else a)
  match_expr side with
  | HAdd.hAdd α₁ α₂ α₃ hAddInst x y =>
    unless ← defEq3 α₁ α₂ α₃ β do return none
    let some instM ← synthClass1 ``Mul u β | return none
    let some instA ← synthClass1 ``Add u β | return none
    let cls := if onLeft then ``LeftDistribClass else ``RightDistribClass
    let some instD ← synthCached cls (mkApp3 (.const cls [u]) β instM instA) | return none
    let hMulExp := mkApp2 (.const ``instHMul [u]) β instM
    let hAddExp := mkApp2 (.const ``instHAdd [u]) β instA
    unless ← defEqCached hMulInst hMulExp do return none
    unless ← defEqCached hAddInst hAddExp do return none
    let hMulFn := .const ``HMul.hMul [u, u, u]
    let hAddFn := .const ``HAdd.hAdd [u, u, u]
    if onLeft then
      let pf := mkAppN (.const ``mul_add [u]) #[β, instM, instA, instD, a, x, y]
      let rhs := mkApp6 hAddFn β β β hAddExp
        (mkApp6 hMulFn β β β hMulExp a x) (mkApp6 hMulFn β β β hMulExp a y)
      return some (rhs, pf)
    else
      let pf := mkAppN (.const ``add_mul [u]) #[β, instM, instA, instD, x, y, b]
      let rhs := mkApp6 hAddFn β β β hAddExp
        (mkApp6 hMulFn β β β hMulExp x b) (mkApp6 hMulFn β β β hMulExp y b)
      return some (rhs, pf)
  | HSub.hSub α₁ α₂ α₃ hSubInst x y =>
    unless ← defEq3 α₁ α₂ α₃ β do return none
    let some instR ← synthClass1 ``NonUnitalNonAssocRing u β | return none
    let hMulExp := mkHMulOfNUNAR u β instR
    let hSubExp := mkHSubOfNUNAR u β instR
    unless ← defEqCached hMulInst hMulExp do return none
    unless ← defEqCached hSubInst hSubExp do return none
    let hMulFn := .const ``HMul.hMul [u, u, u]
    let hSubFn := .const ``HSub.hSub [u, u, u]
    if onLeft then
      let pf := mkAppN (.const ``mul_sub [u]) #[β, instR, a, x, y]
      let rhs := mkApp6 hSubFn β β β hSubExp
        (mkApp6 hMulFn β β β hMulExp a x) (mkApp6 hMulFn β β β hMulExp a y)
      return some (rhs, pf)
    else
      let pf := mkAppN (.const ``sub_mul [u]) #[β, instR, x, y, b]
      let rhs := mkApp6 hSubFn β β β hSubExp
        (mkApp6 hMulFn β β β hMulExp x b) (mkApp6 hMulFn β β β hMulExp y b)
      return some (rhs, pf)
  | _ => return none

/-- Try applying a 1-step `add_div` / `sub_div`. -/
private def tryDivDist (u : Level) (β hDivInst a b : Expr) :
    SRM (Option (Expr × Expr)) := do
  let a := stripBetaAnnotations a
  match_expr a with
  | HAdd.hAdd α₁ α₂ α₃ hAddInst x y =>
    unless ← defEq3 α₁ α₂ α₃ β do return none
    let some instDS ← synthClass1 ``DivisionSemiring u β | return none
    let hDivExp := mkHDivOfDivSemiring u β instDS
    let hAddExp := mkHAddOfDivSemiring u β instDS
    unless ← defEqCached hDivInst hDivExp do return none
    unless ← defEqCached hAddInst hAddExp do return none
    let hDivFn := .const ``HDiv.hDiv [u, u, u]
    let hAddFn := .const ``HAdd.hAdd [u, u, u]
    let pf := mkAppN (.const ``add_div [u]) #[β, instDS, x, y, b]
    let rhs := mkApp6 hAddFn β β β hAddExp
      (mkApp6 hDivFn β β β hDivExp x b) (mkApp6 hDivFn β β β hDivExp y b)
    return some (rhs, pf)
  | HSub.hSub α₁ α₂ α₃ hSubInst x y =>
    unless ← defEq3 α₁ α₂ α₃ β do return none
    let some instDR ← synthClass1 ``DivisionRing u β | return none
    let hDivExp := mkHDivOfDivRing u β instDR
    let hSubExp := mkHSubOfDivRing u β instDR
    unless ← defEqCached hDivInst hDivExp do return none
    unless ← defEqCached hSubInst hSubExp do return none
    let hDivFn := .const ``HDiv.hDiv [u, u, u]
    let hSubFn := .const ``HSub.hSub [u, u, u]
    let pf := mkAppN (.const ``sub_div [u]) #[β, instDR, x, y, b]
    let rhs := mkApp6 hSubFn β β β hSubExp
      (mkApp6 hDivFn β β β hDivExp x b) (mkApp6 hDivFn β β β hDivExp y b)
    return some (rhs, pf)
  | _ => return none

/-- Direct bottom-up structural normalization replacing `Simp.main` for Phase 1.
Distributes `*`, `/`, `^ 2` across `+`/`-` around `Finset.sum`, pushes them and unary `-` into
sums, splits `+`/`-` summands, rewrites `•` to `*`, and (when `collapseConst`) collapses
constant sums, `Finset.univ.card`, and `* 1`. Returns `(e', pf?, hasSum)`. -/
private partial def pushExpand (e : Expr) (collapseConst : Bool) (fuel : Nat := 96) :
    SRM (Expr × Option Expr × Bool) := do
  if fuel == 0 then return (e, none, hasFinsetSum e)
  let e0 := e.cleanupAnnotations
  let e := stripBetaAnnotations e0
  let pBeta? : Option Expr ← if e != e0 then some <$> mkEqRefl e else pure none
  let finish (r : Expr × Option Expr × Bool) : SRM (Expr × Option Expr × Bool) := do
    if pBeta?.isNone then return r
    return (r.1, ← chainProofMeta pBeta? r.2.1, r.2.2)
  if e.isAppOfArity ``Finset.sum 5 then
    return ← finish (← pushSum e collapseConst fuel)
  match_expr e with
  | fn@HAdd.hAdd α₁ α₂ α₃ inst x y =>
    let binOp := mkApp4 fn α₁ α₂ α₃ inst
    let (x', px?, hx) ← pushExpand x collapseConst fuel
    let (y', py?, hy) ← pushExpand y collapseConst fuel
    let p? ← mkBinCongrAny binOp α₁ α₂ α₃ x x' y y' px? py?
    let res := if p?.isNone then e else mkApp2 binOp x' y'
    finish (res, p?, hx || hy)
  | fn@HSub.hSub α₁ α₂ α₃ inst x y =>
    let binOp := mkApp4 fn α₁ α₂ α₃ inst
    let (x', px?, hx) ← pushExpand x collapseConst fuel
    let (y', py?, hy) ← pushExpand y collapseConst fuel
    let p? ← mkBinCongrAny binOp α₁ α₂ α₃ x x' y y' px? py?
    let res := if p?.isNone then e else mkApp2 binOp x' y'
    finish (res, p?, hx || hy)
  | fn@HMul.hMul α₁ α₂ α₃ hMulInst a b =>
    let binOp := mkApp4 fn α₁ α₂ α₃ hMulInst
    let (a', pa?, ha) ← pushExpand a collapseConst fuel
    let (b', pb?, hb) ← pushExpand b collapseConst fuel
    let pC? ← mkBinCongrAny binOp α₁ α₂ α₃ a a' b b' pa? pb?
    let e1 := if pC?.isNone then e else mkApp2 binOp a' b'
    let (e2, p2?, h2) ←
      pushMulPost e1 α₁ α₂ α₃ hMulInst a' b' ha hb collapseConst fuel
    finish (e2, ← chainProofMeta pC? p2?, h2)
  | fn@HDiv.hDiv α₁ α₂ α₃ hDivInst a b =>
    let binOp := mkApp4 fn α₁ α₂ α₃ hDivInst
    let (a', pa?, ha) ← pushExpand a collapseConst fuel
    let (b', pb?, hb) ←
      if collapseConst || hasFinsetSum b then pushExpand b collapseConst fuel
      else pure (b, none, false)
    let pC? ← mkBinCongrAny binOp α₁ α₂ α₃ a a' b b' pa? pb?
    let e1 := if pC?.isNone then e else mkApp2 binOp a' b'
    let (e2, p2?, h2) ←
      pushDivPost e1 α₁ α₂ α₃ hDivInst a' b' ha hb collapseConst fuel
    finish (e2, ← chainProofMeta pC? p2?, h2)
  | fn@HPow.hPow α₁ α₂ α₃ hPowInst a n =>
    let binOp := mkApp4 fn α₁ α₂ α₃ hPowInst
    let (a', pa?, ha) ← pushExpand a collapseConst fuel
    let pC? ← match pa? with
      | none => pure none
      | some pa => some <$> mkCongrFun (← mkCongrArg binOp pa) n
    let e1 := if pC?.isNone then e else mkApp2 binOp a' n
    if ha && isLitNat n 2 && (stripBetaAnnotations α₂).isConstOf ``Nat then
      let β := stripBetaAnnotations α₃
      if ← defEqCached α₁ β then
        if ← defEqCached n (mkNatLit 2) then
          if let some u ← getTypeLevel? β then
            if let some instM ← synthClass1 ``Monoid u β then
              if ← defEqCached hPowInst (mkHPowOfMonoid u β instM) then
                let pfSq := mkApp3 (.const ``sq [u]) β instM a'
                let prod := mkApp6 (.const ``HMul.hMul [u, u, u]) β β β
                  (mkHMulOfMonoid u β instM) a' a'
                let (e2, p2?, h2) ← pushExpand prod collapseConst (fuel - 1)
                return ← finish (e2, ← chainProofMeta pC? (← chainProofMeta (some pfSq) p2?), h2)
    finish (e1, pC?, ha)
  | negFn@Neg.neg β negInst a =>
    let negOp := mkApp2 negFn β negInst
    let (a', pa?, ha) ← pushExpand a collapseConst fuel
    let pC? ← match pa? with
      | none => pure none
      | some pa => some <$> mkCongrArg negOp pa
    let e1 := if pC?.isNone then e else mkApp negOp a'
    if ha then
      match_expr stripBetaAnnotations a' with
      | sumFn@Finset.sum sα sβ sinst ss slamE =>
        if let .const _ [uα, uβ] := sumFn then
          let sβ := stripBetaAnnotations sβ
          let β' := stripBetaAnnotations β
          if ← defEqCached sβ β' then
            if let some instSCM ← synthClass1 ``SubtractionCommMonoid uβ sβ then
              let negExp := mkNegOfSCM uβ sβ instSCM
              if ← defEqCached negInst negExp then
                if ← defEqCached sinst (mkACMOfSCM uβ sβ instSCM) then
                  let negOp' := mkApp2 (.const ``Neg.neg [uβ]) sβ negExp
                  let rhs := match slamE with
                    | .lam nx dx body bix =>
                      mkApp5 sumFn sα sβ sinst ss (.lam nx dx (mkApp negOp' body) bix)
                    | f =>
                      let b0 := mkApp negOp' (mkApp (f.liftLooseBVars 0 1) (.bvar 0))
                      mkApp5 sumFn sα sβ sinst ss (.lam `i sα b0 .default)
                  let pfNeg := mkEqSymmU uβ sβ rhs e1
                    (mkAppN (.const ``Finset.sum_neg_distrib [uα, uβ])
                      #[sα, sβ, ss, instSCM, slamE])
                  let (e2, p2?, h2) ← pushSum rhs collapseConst (fuel - 1)
                  return ← finish
                    (e2, ← chainProofMeta pC? (← chainProofMeta (some pfNeg) p2?), h2)
      | _ => pure ()
    finish (e1, pC?, ha)
  | fn@HSMul.hSMul α₁ α₂ α₃ hSmulInst a b =>
    let binOp := mkApp4 fn α₁ α₂ α₃ hSmulInst
    let (a', pa?, ha) ←
      if collapseConst || hasFinsetSum a then pushExpand a collapseConst fuel
      else pure (a, none, false)
    let (b', pb?, hb) ← pushExpand b collapseConst fuel
    let pC? ← mkBinCongrAny binOp α₁ α₂ α₃ a a' b b' pa? pb?
    let e1 := if pC?.isNone then e else mkApp2 binOp a' b'
    if ha || hb || collapseConst then
      let β := stripBetaAnnotations α₃
      if ← defEqCached α₂ β then
        if let some u ← getTypeLevel? β then
          if (stripBetaAnnotations α₁).isConstOf ``Nat then
            if let some instNAS ← synthClass1 ``NonAssocSemiring u β then
              if ← defEqCached hSmulInst (mkNSMulOfNAS u β instNAS) then
                let pf := mkApp4 (.const ``nsmul_eq_mul [u]) β instNAS a' b'
                let castA ← mkNatCastOfNAS u β instNAS a'
                let prod := mkApp6 (.const ``HMul.hMul [u, u, u]) β β β
                  (mkHMulOfNAS u β instNAS) castA b'
                let (e2, p2?, h2) ← pushExpand prod collapseConst (fuel - 1)
                return ← finish (e2, ← chainProofMeta pC? (← chainProofMeta (some pf) p2?), h2)
          else if ← defEqCached α₁ β then
            if let some instM ← synthClass1 ``Mul u β then
              let expSmul := mkApp3 (.const ``instHSMul [u, u]) β β
                (mkApp2 (.const ``instSMulOfMul [u]) β instM)
              if ← defEqCached hSmulInst expSmul then
                let prod := mkApp6 (.const ``HMul.hMul [u, u, u]) β β β
                  (mkApp2 (.const ``instHMul [u]) β instM) a' b'
                let pf := mkEqReflU u β prod
                let (e2, p2?, h2) ← pushExpand prod collapseConst (fuel - 1)
                return ← finish (e2, ← chainProofMeta pC? (← chainProofMeta (some pf) p2?), h2)
    finish (e1, pC?, ha || hb)
  | cardFn@Finset.card α s =>
    if collapseConst then
      match_expr stripBetaAnnotations s with
      | Finset.univ α' instFin =>
        if let .const _ [uα] := cardFn then
          if ← defEqCached α α' then
            let pf := mkApp2 (.const ``Finset.card_univ [uα]) α instFin
            let rhs := mkApp2 (.const ``Fintype.card [uα]) α instFin
            return ← finish (rhs, some pf, false)
      | _ => pure ()
    finish (e, none, false)
  | _ =>
    if !(if collapseConst then hasFinsetSumOrCard e else hasFinsetSum e) then
      return ← finish (e, none, false)
    if e.isApp then
      let fn := e.getAppFn; let args := e.getAppArgs
      let mut cur := fn
      let mut curPf? : Option Expr := none
      let mut anySum := false
      for arg in args do
        let mut argStep : Expr := arg
        let mut pArg? : Option Expr := none
        if (if collapseConst then hasFinsetSumOrCard arg else hasFinsetSum arg) then
          let (arg', p?, hArg) ← pushExpand arg collapseConst fuel
          anySum := anySum || hArg
          argStep := arg'
          pArg? := p?
        match curPf?, pArg? with
        | none, none =>
          cur := mkApp cur arg
        | none, some pArg =>
          match ← (observing? (mkCongrArg cur pArg) : MetaM _) with
          | some pf' =>
            cur := mkApp cur argStep
            curPf? := some pf'
          | none =>
            cur := mkApp cur arg
        | some pf, some pArg =>
          match ← (observing? (mkCongr pf pArg) : MetaM _) with
          | some pf' =>
            cur := mkApp cur argStep
            curPf? := some pf'
          | none =>
            match ← (observing? (mkCongrFun pf arg) : MetaM _) with
            | some pf' =>
              cur := mkApp cur arg
              curPf? := some pf'
            | none => return ← finish (e, none, hasFinsetSum e)
        | some pf, none =>
          match ← (observing? (mkCongrFun pf arg) : MetaM _) with
          | some pf' =>
            cur := mkApp cur arg
            curPf? := some pf'
          | none => return ← finish (e, none, hasFinsetSum e)
      return ← finish (if curPf?.isNone then e else cur, curPf?, anySum)
    finish (e, none, hasFinsetSum e)
where
  mkBinCongrAny (binOp α₁ α₂ α₃ x x' y y' : Expr) (px? py? : Option Expr) :
      SRM (Option Expr) := do
    if px?.isNone && py?.isNone then return none
    let α₁' := stripBetaAnnotations α₁
    let α₂' := stripBetaAnnotations α₂
    let α₃' := stripBetaAnnotations α₃
    if α₁' == α₃' && α₂' == α₃' then
      if let some u ← getTypeLevel? α₃' then
        return mkBinCongrU u α₃' binOp x x' y y' px? py?
    match px?, py? with
    | none, none => return none
    | some px, none => some <$> mkCongrFun (← mkCongrArg binOp px) y
    | none, some py => some <$> mkCongrArg (mkApp binOp x) py
    | some px, some py => some <$> mkCongr (← mkCongrArg binOp px) py

  pushSum (e : Expr) (collapseConst : Bool) (fuel : Nat) :
      SRM (Expr × Option Expr × Bool) := do
    if fuel == 0 then return (e, none, hasFinsetSum e)
    match_expr stripBetaAnnotations e with
    | fn@Finset.sum α β inst s lamE =>
      let .const _ [uα, uβ] := fn | return (e, none, true)
      let β := stripBetaAnnotations β
      let (nx, dx, body, bix) := match lamE with
        | .lam n d b bi => (n, d, b, bi)
        | f => (`i, α, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)
      let bodyHead := stripBetaAnnotations body
      let needBody :=
        collapseConst ||
        bodyHead.isAppOfArity ``HAdd.hAdd 6 ||
        bodyHead.isAppOfArity ``HSub.hSub 6 ||
        bodyHead.isAppOfArity ``HSMul.hSMul 6 ||
        bodyHead.isAppOfArity ``Finset.sum 5 ||
        bodyHead.isAppOfArity ``Neg.neg 3 ||
        (bodyHead.isApp && bodyHead.getAppFn.isLambda) ||
        hasFinsetSum bodyHead
      let (e1, p1?, body1) ← if !needBody then pure (e, none, body) else
        withLocalDecl nx bix dx fun fv => do
          let bInst := body.instantiate1 fv
          let (b', pb?, _) ← pushExpand bInst collapseConst fuel
          match pb? with
          | none => return (e, none, body)
          | some pb =>
            let (e1, h) ← mkSumCongrFast fn α β inst s lamE nx bix fv b' pb
            return (e1, some h, b'.abstract #[fv])
      let body1 := stripBetaAnnotations body1
      let defEqInBinder (x y : Expr) : SRM Bool := do
        if !x.hasLooseBVars && !y.hasLooseBVars then defEqCached x y
        else withLocalDecl nx bix dx fun fv =>
          withNewMCtxDepth <| isDefEq (x.instantiate1 fv) (y.instantiate1 fv)
      let defEq3InBinder (x₁ x₂ x₃ t : Expr) : SRM Bool := do
        unless ← defEqInBinder x₁ t do return false
        unless ← defEqInBinder x₂ t do return false
        defEqInBinder x₃ t
      -- 1. `∑ _ ∈ s, 0 = 0`
      if isLitNat body1 0 || body1.isAppOfArity ``Zero.zero 2 then
        let zeroβ := mkZeroOfACM uβ β inst
        if ← defEqInBinder body1 zeroβ then
          let pf0 := mkAppN (.const ``Finset.sum_const_zero [uα, uβ]) #[α, β, s, inst]
          return (zeroβ, chainProofU uβ β e e1 zeroβ p1? (some pf0), false)
      -- 2. `∑ x ∈ s, (f x + g x) = (∑ x ∈ s, f x) + (∑ x ∈ s, g x)`
      match_expr body1 with
      | hAddFn@HAdd.hAdd α₁ α₂ α₃ hAddInst fx gx =>
        let hAddExp := mkHAddOfACM uβ β inst
        if ← defEq3InBinder α₁ α₂ α₃ β then
          if ← defEqInBinder hAddInst hAddExp then
            let fLam := Expr.lam nx dx fx bix
            let gLam := Expr.lam nx dx gx bix
            let pf := mkAppN (.const ``Finset.sum_add_distrib [uα, uβ])
              #[α, β, s, inst, fLam, gLam]
            let sL := mkApp5 fn α β inst s fLam
            let sR := mkApp5 fn α β inst s gLam
            let addOp := mkApp4 hAddFn β β β hAddExp
            let mid := mkApp2 addOp sL sR
            let (sL', pL?, hL) ← pushSum sL collapseConst fuel
            let (sR', pR?, hR) ← pushSum sR collapseConst fuel
            let pLR? := mkBinCongrU uβ β addOp sL sL' sR sR' pL? pR?
            let res := if pLR?.isNone then mid else mkApp2 addOp sL' sR'
            let pStep := chainProofU uβ β e1 mid res (some pf) pLR?
            return (res, chainProofU uβ β e e1 res p1? pStep, hL || hR)
      | hSubFn@HSub.hSub α₁ α₂ α₃ hSubInst fx gx =>
        if ← defEq3InBinder α₁ α₂ α₃ β then
          if let some instSCM ← synthClass1 ``SubtractionCommMonoid uβ β then
            let hSubExp := mkHSubOfSCM uβ β instSCM
            if ← defEqInBinder hSubInst hSubExp then
              if ← defEqCached inst (mkACMOfSCM uβ β instSCM) then
                let fLam := Expr.lam nx dx fx bix
                let gLam := Expr.lam nx dx gx bix
                let pf := mkAppN (.const ``Finset.sum_sub_distrib [uα, uβ])
                  #[α, β, s, instSCM, fLam, gLam]
                let sL := mkApp5 fn α β inst s fLam
                let sR := mkApp5 fn α β inst s gLam
                let subOp := mkApp4 hSubFn β β β hSubExp
                let mid := mkApp2 subOp sL sR
                let (sL', pL?, hL) ← pushSum sL collapseConst fuel
                let (sR', pR?, hR) ← pushSum sR collapseConst fuel
                let pLR? := mkBinCongrU uβ β subOp sL sL' sR sR' pL? pR?
                let res := if pLR?.isNone then mid else mkApp2 subOp sL' sR'
                let pStep := chainProofU uβ β e1 mid res (some pf) pLR?
                return (res, chainProofU uβ β e e1 res p1? pStep, hL || hR)
      | _ => pure ()
      -- 3. `collapseConst`: `∑ _ ∈ s, c = s.card • c` (then rewrite `card_univ`/`nsmul_eq_mul`)
      if collapseConst && !body1.hasLooseBVar 0 then
        let c := body1.lowerLooseBVars 1 1
        let pfConst := mkAppN (.const ``Finset.sum_const [uα, uβ]) #[α, β, s, inst, c]
        let cardS := mkApp2 (.const ``Finset.card [uα]) α s
        let smulE := mkApp6 (.const ``HSMul.hSMul [.zero, uβ, uβ]) (mkConst ``Nat) β β
          (mkApp3 (.const ``instHSMul [.zero, uβ]) (mkConst ``Nat) β
            (mkApp2 (.const ``NSMul.toSMul [uβ]) β
              (mkApp2 (.const ``AddMonoid.toNSMul [uβ]) β
                (mkApp2 (.const ``AddCommMonoid.toAddMonoid [uβ]) β inst))))
          cardS c
        let (res, p2?, h2) ← pushExpand smulE true (fuel - 1)
        return (res, chainProofU uβ β e e1 res p1?
          (chainProofU uβ β e1 smulE res (some pfConst) p2?), h2)
      return (e1, p1?, true)
    | _ => return (e, none, hasFinsetSum e)

  pushMulPost (e α₁ α₂ α₃ hMulInst a b : Expr) (ha hb collapseConst : Bool) (fuel : Nat) :
      SRM (Expr × Option Expr × Bool) := do
    let β := stripBetaAnnotations α₃
    if collapseConst && isLitNat b 1 then
      if ← defEqCached α₁ β then
        if ← defEqCached α₂ β then
          if let some u ← getTypeLevel? β then
            if let some instMO ← synthClass1 ``MulOneClass u β then
              if ← defEqCached hMulInst (mkHMulOfMulOne u β instMO) then
                if ← defEqCached b (mkOneOfMulOne u β instMO) then
                  return (a, some (mkApp3 (.const ``mul_one [u]) β instMO a), ha)
    if !ha && !hb then return (e, none, false)
    unless ← defEqCached α₁ β do return (e, none, ha || hb)
    unless ← defEqCached α₂ β do return (e, none, ha || hb)
    let some u ← getTypeLevel? β | return (e, none, ha || hb)
    if hb then
      if let some (rhs, pf) ← tryMulDist u β hMulInst true a b then
        let (res, p2?, h2) ← pushExpand rhs collapseConst (fuel - 1)
        return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    if ha then
      if let some (rhs, pf) ← tryMulDist u β hMulInst false a b then
        let (res, p2?, h2) ← pushExpand rhs collapseConst (fuel - 1)
        return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    if hb && (stripBetaAnnotations b).isAppOfArity ``Finset.sum 5 then
      if let some (rhs, pf) ← tryMulSumSide true β hMulInst b a then
        let (res, p2?, h2) ← pushSum rhs collapseConst (fuel - 1)
        return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    if ha && (stripBetaAnnotations a).isAppOfArity ``Finset.sum 5 then
      if let some (rhs, pf) ← tryMulSumSide false β hMulInst a b then
        let (res, p2?, h2) ← pushSum rhs collapseConst (fuel - 1)
        return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    return (e, none, ha || hb)

  pushDivPost (e α₁ α₂ α₃ hDivInst a b : Expr) (ha hb collapseConst : Bool) (fuel : Nat) :
      SRM (Expr × Option Expr × Bool) := do
    if !ha then return (e, none, hb)
    let β := stripBetaAnnotations α₃
    unless ← defEqCached α₁ β do return (e, none, true)
    unless ← defEqCached α₂ β do return (e, none, true)
    let some u ← getTypeLevel? β | return (e, none, true)
    if let some (rhs, pf) ← tryDivDist u β hDivInst a b then
      let (res, p2?, h2) ← pushExpand rhs collapseConst (fuel - 1)
      return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    if (stripBetaAnnotations a).isAppOfArity ``Finset.sum 5 then
      if let some (rhs, pf) ← trySumDiv β hDivInst a b then
        let (res, p2?, h2) ← pushSum rhs collapseConst (fuel - 1)
        return (res, chainProofU u β e rhs res (some pf) p2?, h2)
    return (e, none, true)

/-- Phase 1 + Phase 2 combined on an equality target: push/distribute sums and canonically sort
nested towers, returning `(lhs', rhs', pfL?, pfR?)`. -/
private def expandAndSortSides (lhs rhs : Expr) (collapseConst : Bool) :
    SRM (Expr × Expr × Option Expr × Option Expr) := do
  let (lhs1, pL1?, _) ← pushExpand lhs collapseConst
  let (rhs1, pR1?, _) ← pushExpand rhs collapseConst
  let (lhs2, pL2?) ← sortSums lhs1
  let (rhs2, pR2?) ← sortSums rhs1
  return (lhs2, rhs2, ← chainProofMeta pL1? pL2?, ← chainProofMeta pR1? pR2?)

/-- Extract a leading nested `Finset.sum` tower (up to `maxTowerDepth`). -/
private partial def extractTower (e : Expr) (depth : Nat := 0) : Array SumBinder × Expr :=
  if depth >= maxTowerDepth then (#[], e)
  else
    match_expr stripBetaAnnotations e with
    | fn@Finset.sum α β inst s lamE =>
      let (nm, body) := match lamE with
        | .lam n _ b _ => (n, b)
        | f => (`x, mkApp (f.liftLooseBVars 0 1) (.bvar 0))
      let (rest, leaf) := extractTower body (depth + 1)
      (#[(fn, α, β, inst, s, nm)] ++ rest, leaf)
    | _ => (#[], e)

private def rebuildTower (tw : Array SumBinder) (body : Expr) : Expr :=
  tw.foldr (init := body) fun (fn, α, β, inst, s, nm) acc =>
    mkApp5 fn α β inst s (Expr.lam nm α acc .default)

private def towerEq (t₁ t₂ : Array SumBinder) : MetaM Bool := do
  if t₁.size != t₂.size then return false
  let rec go (i : Nat) (fvs : Array Expr) : MetaM Bool := do
    if h : i < t₁.size then
      let (_, α₁, _, _, s₁, _) := t₁[i]; let (_, α₂, _, _, s₂, _) := t₂[i]!
      let α₁' := α₁.instantiateRev fvs; let α₂' := α₂.instantiateRev fvs
      let s₁' := s₁.instantiateRev fvs; let s₂' := s₂.instantiateRev fvs
      let ok ← if α₁' == α₂' && s₁' == s₂' then pure true
        else withNewMCtxDepth <| withTransparency .reducible do
          unless ← isDefEq α₁' α₂' do return false
          isDefEq s₁' s₂'
      if !ok then return false
      withLocalDeclD `x α₁' fun x => go (i + 1) (fvs.push x)
    else return true
  go 0 #[]

private partial def collectSummands (e : Expr) (neg : Bool := false) : Array (Bool × Expr) :=
  let e := stripBetaAnnotations e
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => collectSummands a neg ++ collectSummands b neg
  | HSub.hSub _ _ _ _ a b => collectSummands a neg ++ collectSummands b (!neg)
  | Neg.neg _ _ a => collectSummands a (!neg)
  | _ => #[(neg, e)]

/-- Directly peel `depth` matching `Finset.sum` binders in `MetaM`, prove the leaf equality by
`proveRingEq?`, and wrap with `mkSumCongrFast` (or `Finset.sum_congr rfl` when domains/instances
are only defeq). -/
private partial def peelTowerDirect? (lhs rhs : Expr) (depth : Nat)
    (β? : Option Expr := none) : SRM (Option Expr) := do
  if depth == 0 then
    return ← proveRingEq? lhs rhs β?
  match_expr stripBetaAnnotations lhs with
  | fnL@Finset.sum αL βL instL sL lamL =>
    match_expr stripBetaAnnotations rhs with
    | Finset.sum αR βR instR sR lamR =>
      let (nxL, dxL, bodyL, bixL) := match lamL with
        | .lam n d b bi => (n, d, b, bi)
        | f => (`i, αL, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)
      let bodyR := match lamR with
        | .lam _ _ b _ => b
        | f => mkApp (f.liftLooseBVars 0 1) (.bvar 0)
      withLocalDecl nxL bixL dxL fun fv => do
        let βL := stripBetaAnnotations βL
        let some pfBody ←
          peelTowerDirect? (bodyL.instantiate1 fv) (bodyR.instantiate1 fv) (depth - 1) (some βL)
          | return none
        if αL == αR && βL == βR && instL == instR && sL == sR then
          let (_, pf) ← mkSumCongrFast fnL αL βL instL sL lamL nxL bixL fv
            (bodyR.instantiate1 fv) pfBody
          return some pf
        -- Domains or binder types are defeq (e.g., `abbrev` binder type): use `Finset.sum_congr`.
        let .const _ [uα, uβ] := fnL | return none
        unless ← defEqCached αL αR do return none
        unless ← defEqCached βL βR do return none
        unless ← defEqCached instL instR do return none
        unless ← defEqCached sL sR do return none
        let finsetTy := mkApp (.const ``Finset [uα]) αL
        let memInst := mkApp3 (.const ``SetLike.instMembership [uα, uα]) finsetTy αL
          (mkApp (.const ``Finset.instSetLike [uα]) αL)
        let hfg := Expr.lam nxL αL
          ((Expr.lam `hx
            (mkApp5 (.const ``Membership.mem [uα, uα]) αL finsetTy memInst sR fv)
            pfBody .default).abstract #[fv]) bixL
        let pf := mkAppN (.const ``Finset.sum_congr [uα, uβ])
          #[αL, βL, sL, sR, instL, lamL, lamR, mkEqReflU uα finsetTy sL, hfg]
        return some pf
    | _ => return none
  | _ => return none

/-- Prove `sumL = sumR` by peeling matching `Finset.sum` binders + `proveRingEq?`, with bounded
equal-domain `Finset.sum_comm` fallback (`[r]` and `[r, r + 1, r]`) that tests the permuted leaf
equation BEFORE constructing any `swapSumAt` proof. -/
private def proveTowerEq? (lhs rhs : Expr) (depth : Nat) : SRM (Option Expr) := do
  if let some pf ← peelTowerDirect? lhs rhs depth then return some pf
  if depth >= 2 then
    let (twL, rawLeafL) := extractTower lhs
    let (twR, rawLeafR) := extractTower rhs
    if twL.size != depth || twR.size != depth then return none
    let mut eqPos : Array Nat := #[]
    for r in [:twL.size - 1] do
      let (_, α₁, _, _, s₁, _) := twL[r]!; let (_, α₂, _, _, s₂, _) := twL[r + 1]!
      let α₂ ← if α₂.hasLooseBVar 0 then Core.betaReduce α₂ else pure α₂
      let s₂ ← if s₂.hasLooseBVar 0 then Core.betaReduce s₂ else pure s₂
      if !α₂.hasLooseBVar 0 && !s₂.hasLooseBVar 0 then
        let α₂' := α₂.lowerLooseBVars 1 1; let s₂' := s₂.lowerLooseBVars 1 1
        if α₁ == α₂' && s₁ == s₂' then eqPos := eqPos.push r
    if eqPos.isEmpty then return none
    -- Open binders once to test candidate permutations directly on the leaf expressions.
    let rec findPerm (i : Nat) (fvs : Array Expr) : SRM (Option (List Nat)) := do
      if h : i < twL.size then
        let (_, α, _, _, _, nm) := twL[i]
        withLocalDeclD nm (α.instantiateRev fvs) fun fv => findPerm (i + 1) (fvs.push fv)
      else
        let leafR := rawLeafR.instantiateRev fvs
        let testSwaps (swaps : List Nat) : SRM Bool := do
          let mut pFvs := fvs
          for r in swaps do
            let tmp := pFvs[r]!
            pFvs := pFvs.set! r pFvs[r + 1]!
            pFvs := pFvs.set! (r + 1) tmp
          let leafL := rawLeafL.instantiateRev pFvs
          return (← proveRingEq? leafL leafR (some twL[0]!.2.2.1)).isSome
        let mut tries := 0
        for r in eqPos do
          if tries >= 6 then break
          tries := tries + 1
          if ← testSwaps [r] then return some [r]
          if eqPos.contains (r + 1) then
            tries := tries + 1
            if ← testSwaps [r, r + 1, r] then return some [r, r + 1, r]
        return none
    if let some swaps ← findPerm 0 #[] then
      let mut cur := lhs
      let mut pf? : Option Expr := none
      for r in swaps do
        let some (cur', pfStep) ← swapSumAt cur r | return none
        cur := cur'
        pf? ← chainProofMeta pf? (some pfStep)
      let some pfSwap := pf? | return none
      if let some pfCongr ← peelTowerDirect? cur rhs depth then
        return some (← mkEqTrans pfSwap pfCongr)
  return none

/-- Cached signed-sum combinator preferring canonical `AddCommMonoid`/`SubtractionCommMonoid`
operations (so shadowed local `[Add β]`/`[Sub β]`/`[Neg β]` instances cannot break merging). -/
private def mkSignedOps? (β : Expr) : SRM (Option (Expr × Expr × Expr)) := do
  let some u ← getTypeLevel? β | return none
  let instAdd? ← match ← synthClass1 ``AddCommMonoid u β with
    | some instACM => pure (some (mkHAddOfACM u β instACM))
    | none => synthCached ``HAdd (mkApp3 (.const ``HAdd [u, u, u]) β β β)
  let some instAdd := instAdd? | return none
  let addFn := mkApp4 (.const ``HAdd.hAdd [u, u, u]) β β β instAdd
  let (subFn, negFn) ← match ← synthClass1 ``SubtractionCommMonoid u β with
    | some instSCM =>
      pure (mkApp4 (.const ``HSub.hSub [u, u, u]) β β β (mkHSubOfSCM u β instSCM),
            mkApp2 (.const ``Neg.neg [u]) β (mkNegOfSCM u β instSCM))
    | none =>
      let subFn := match ← synthCached ``HSub (mkApp3 (.const ``HSub [u, u, u]) β β β) with
        | some instSub => mkApp4 (.const ``HSub.hSub [u, u, u]) β β β instSub
        | none => .bvar 0
      let negFn := match ← synthCached ``Neg (mkApp (.const ``Neg [u]) β) with
        | some instNeg => mkApp2 (.const ``Neg.neg [u]) β instNeg
        | none => .bvar 0
      pure (subFn, negFn)
  return some (addFn, subFn, negFn)

private def combineSignedWith (addFn subFn negFn : Expr) (terms : Array (Bool × Expr)) :
    Option Expr := do
  if terms.isEmpty then none
  else
    let first ← if terms[0]!.1 then
      if negFn.isBVar then none else some (mkApp negFn terms[0]!.2)
    else some terms[0]!.2
    let mut acc := first
    for idx in [1:terms.size] do
      let (n, t) := terms[idx]!
      if n then
        if subFn.isBVar then failure
        acc := mkApp2 subFn acc t
      else
        acc := mkApp2 addFn acc t
    some acc

/-- Expand a merged tower `∑ i₁, … ∑ i_d, combineSigned items` back into a signed sum of single
towers directly via `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `Finset.sum_neg_distrib`
(zero `simp` / `evalTactic`). -/
private partial def expandMergedTower? (tw : Array SumBinder) (items : Array (Bool × Expr))
    (addFn subFn negFn : Expr) : SRM (Option (Expr × Expr)) := do
  if items.size == 1 && !items[0]!.1 then
    let e := rebuildTower tw items[0]!.2
    return some (e, ← mkEqRefl e)
  -- Returns `(origSub, expandedSub, pf : origSub = expandedSub)`.
  let rec go (d : Nat) (fvs : Array Expr) : SRM (Option (Expr × Expr × Expr)) := do
    if h : d < tw.size then
      let (sumFn, α, β, inst, s, nm) := tw[d]
      let α' := α.instantiateRev fvs
      let β' := β.instantiateRev fvs
      let inst' := inst.instantiateRev fvs
      let s' := s.instantiateRev fvs
      let .const _ [uα, uβ] := sumFn | return none
      withLocalDeclD nm α' fun fv => do
        let some (origInner, innerExp, pInner) ← go (d + 1) (fvs.push fv) | return none
        let fOld := Expr.lam nm α' (origInner.abstract #[fv]) .default
        let origSum := mkApp5 sumFn α' β' inst' s' fOld
        let innerBody := innerExp.abstract #[fv]
        let sumInner := mkApp5 sumFn α' β' inst' s' (.lam nm α' innerBody .default)
        -- Split `∑ fv ∈ s', innerExp` strictly along the `items.size` spine built by
        -- `combineSignedWith` (never over-splitting unary `-` or `+`/`-` inside leaf summands).
        let rec splitSpine (body : Expr) (rem : Nat) : SRM (Option (Expr × Expr)) := do
          let body := stripBetaAnnotations body
          if rem == 0 then
            if items[0]!.1 then
              match_expr body with
              | Neg.neg _ negInst x =>
                let some instSCM ← synthClass1 ``SubtractionCommMonoid uβ β' | return none
                if ← defEqCached negInst (mkNegOfSCM uβ β' instSCM) then
                  if ← defEqCached inst' (mkACMOfSCM uβ β' instSCM) then
                    let fLam := Expr.lam nm α' (x.abstract #[fv]) .default
                    let pf := mkAppN (.const ``Finset.sum_neg_distrib [uα, uβ])
                      #[α', β', s', instSCM, fLam]
                    let sX := mkApp5 sumFn α' β' inst' s' fLam
                    return some (mkApp negFn sX, pf)
                return none
              | _ => return none
            else
              let sLeaf := mkApp5 sumFn α' β' inst' s' (.lam nm α' (body.abstract #[fv]) .default)
              return some (sLeaf, mkEqReflU uβ β' sLeaf)
          else
            match_expr body with
            | HAdd.hAdd _ _ _ hAddInst x y =>
              if ← defEqCached hAddInst (mkHAddOfACM uβ β' inst') then
                let fLam := Expr.lam nm α' (x.abstract #[fv]) .default
                let gLam := Expr.lam nm α' (y.abstract #[fv]) .default
                let pf := mkAppN (.const ``Finset.sum_add_distrib [uα, uβ])
                  #[α', β', s', inst', fLam, gLam]
                let some (rL, pL) ← splitSpine x (rem - 1) | return none
                let sL := mkApp5 sumFn α' β' inst' s' fLam
                let sR := mkApp5 sumFn α' β' inst' s' gLam
                let mid := mkApp2 addFn sL sR
                let res := mkApp2 addFn rL sR
                let some pC := mkBinCongrU uβ β' addFn sL rL sR sR (some pL) none | return none
                return some (res, mkEqTransU uβ β' (mkApp5 sumFn α' β' inst' s'
                  (.lam nm α' (body.abstract #[fv]) .default)) mid res pf pC)
              return none
            | HSub.hSub _ _ _ hSubInst x y =>
              let some instSCM ← synthClass1 ``SubtractionCommMonoid uβ β' | return none
              if ← defEqCached hSubInst (mkHSubOfSCM uβ β' instSCM) then
                if ← defEqCached inst' (mkACMOfSCM uβ β' instSCM) then
                  let fLam := Expr.lam nm α' (x.abstract #[fv]) .default
                  let gLam := Expr.lam nm α' (y.abstract #[fv]) .default
                  let pf := mkAppN (.const ``Finset.sum_sub_distrib [uα, uβ])
                    #[α', β', s', instSCM, fLam, gLam]
                  let some (rL, pL) ← splitSpine x (rem - 1) | return none
                  let sL := mkApp5 sumFn α' β' inst' s' fLam
                  let sR := mkApp5 sumFn α' β' inst' s' gLam
                  let mid := mkApp2 subFn sL sR
                  let res := mkApp2 subFn rL sR
                  let some pC := mkBinCongrU uβ β' subFn sL rL sR sR (some pL) none | return none
                  return some (res, mkEqTransU uβ β' (mkApp5 sumFn α' β' inst' s'
                    (.lam nm α' (body.abstract #[fv]) .default)) mid res pf pC)
              return none
            | _ => return none
        if items.isEmpty then return none
        let some (splitRes, pSplit) ← splitSpine innerExp (items.size - 1) | return none
        if d + 1 == tw.size then
          return some (origSum, splitRes, pSplit)
        let (_, pCongr) ← mkSumCongrFast sumFn α' β' inst' s' fOld nm .default fv innerExp pInner
        return some (origSum, splitRes, mkEqTransU uβ β' origSum sumInner splitRes pCongr pSplit)
    else
      let some comb := combineSignedWith addFn subFn negFn
        (items.map fun (n, b) => (n, b.instantiateRev fvs)) | return none
      return some (comb, comb, ← mkEqRefl comb)
  match ← go 0 #[] with
  | some (_, res, pf) => return some (res, pf)
  | none => return none

/-- Build a congruence proof replacing selected entries of `nonSum ++ groups` along the
`combineSignedWith` spine. -/
private def buildSpineRewrite? (u : Level) (β addFn subFn negFn : Expr)
    (nonSum : Array (Bool × Expr)) (grps : Array (Array SumBinder × Expr))
    (repls : Array (Option (Expr × Expr))) : Option (Expr × Option Expr) := do
  let total := nonSum.size + grps.size
  if total == 0 then failure
  let getEntry (i : Nat) : Bool × Expr × Expr × Option Expr :=
    if i < nonSum.size then
      let (n, t) := nonSum[i]!; (n, t, t, none)
    else
      let gIdx := i - nonSum.size
      let orig := grps[gIdx]!.2
      match repls[gIdx]! with
      | some (r, pf) => (false, orig, r, some pf)
      | none => (false, orig, orig, none)
  let (n0, o0, r0, p0?) := getEntry 0
  if n0 && negFn.isBVar then failure
  let mut curO := if n0 then mkApp negFn o0 else o0
  let mut curR := if n0 then mkApp negFn r0 else r0
  let mut pf? := p0?
  for i in [1:total] do
    let (ni, oi, ri, pi?) := getEntry i
    if ni && subFn.isBVar then failure
    let op := if ni then subFn else addFn
    pf? := mkBinCongrU u β op curO curR oi ri pf? pi?
    curO := mkApp2 op curO oi
    curR := mkApp2 op curR ri
  return (curR, pf?)

/-- Group an expression's additive summands by canonical binder tower and merge each group,
proving `e = mrgExpr` directly in `MetaM` without `evalTactic` or `simp`. -/
private def groupSide (β e : Expr) :
    SRM (Option (Expr × Option Expr × Array (Bool × Expr) × Array (Array SumBinder × Expr))) := do
  let β := stripBetaAnnotations β
  let mut nonSum : Array (Bool × Expr) := #[]
  let mut buckets : Array (Array SumBinder × Array (Bool × Expr)) := #[]
  for (neg, term) in collectSummands e do
    let (tw, body) := extractTower term
    if tw.isEmpty then nonSum := nonSum.push (neg, term)
    else
      let mut placed := false
      for idx in [:buckets.size] do
        if ← towerEq buckets[idx]!.1 tw then
          buckets := buckets.set! idx (buckets[idx]!.1, buckets[idx]!.2.push (neg, body))
          placed := true; break
      if !placed then buckets := buckets.push (tw, #[(neg, body)])
  let some (addFn, subFn, negFn) ← mkSignedOps? β | return none
  let mut groups : Array (Array SumBinder × Expr) := #[]
  let mut expandedGroups : Array (Expr × Expr) := #[]
  for (tw, items) in buckets do
    let rec buildBody (i : Nat) (fvs : Array Expr) : MetaM (Option Expr) := do
      if h : i < tw.size then
        let (_, α, _, _, _, nm) := tw[i]
        withLocalDeclD nm (α.instantiateRev fvs) fun fv => buildBody (i + 1) (fvs.push fv)
      else
        let some comb := combineSignedWith addFn subFn negFn
          (items.map fun (n, b) => (n, b.instantiateRev fvs)) | return none
        return some (comb.abstract fvs)
    let some mergedBody ← buildBody 0 #[] | return none
    let mergedTower := rebuildTower tw mergedBody
    groups := groups.push (tw, mergedTower)
    let some expPair ← expandMergedTower? tw items addFn subFn negFn | return none
    expandedGroups := expandedGroups.push expPair
  let allMerged := nonSum ++ groups.map fun (_, m) => (false, m)
  let some mrgExpr := combineSignedWith addFn subFn negFn allMerged | return none
  -- Fast path: expression is already in grouped canonical form.
  if e == mrgExpr then
    return some (mrgExpr, none, nonSum, groups)
  let some u ← getTypeLevel? β | return none
  -- Build `pfExpand : mrgExpr = expandedExpr` directly along the signed-sum spine.
  let some (expandedExpr, pfSpine?) :=
    buildSpineRewrite? u β addFn subFn negFn nonSum groups (expandedGroups.map some)
    | return none
  let some pfRing ← proveRingEq? e expandedExpr (some β) | return none
  let pf := match pfSpine? with
    | none => pfRing
    | some pfExp =>
      mkEqTransU u β e expandedExpr mrgExpr pfRing (mkEqSymmU u β mrgExpr expandedExpr pfExp)
  return some (mrgExpr, some pf, nonSum, groups)

/-- `sum_ring` closes equalities of multilinear `Finset.sum` expressions over commutative
semirings, commutative rings, and fields.

* `sum_ring [d₁, …]` runs `simp only [d₁, …]` on the goal before and after sum expansion. -/
syntax (name := sumRing) "sum_ring" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? : tactic

elab_rules : tactic
  | `(tactic| sum_ring%$tk $[[$args,*]]?) => do
    if (← getGoals).isEmpty then throwNoGoalsToBeSolved
    focus do
      let g0 ← getMainGoal
      let type0 ← g0.withContext do instantiateMVars (← g0.getType)
      let savedGoals ← getGoals
      let proof ← try
        g0.withContext do
          withNewMCtxDepth do
            let innerDepth := (← getMCtx).depth
            let inner ← mkFreshExprSyntheticOpaqueMVar type0
            let finish (errGoal : MVarId) : TacticM Expr := do
              let pf ← instantiateMVars inner
              for mv in ← getMVars pf do
                if (← mv.getDecl).depth >= innerDepth then
                  throwErrorAt tk
                    "sum_ring: internal metavariable remained unassigned:\n{errGoal}"
              let mctx ← getMCtx
              for lmv in (collectLevelMVars {} pf).result do
                if (mctx.findLevelDepth? lmv).getD 0 >= innerDepth then
                  throwErrorAt tk
                    "sum_ring: internal level metavariable remained unassigned:\n{errGoal}"
              return pf
            setGoals [inner.mvarId!]
            -- Pre-compile `simp only [$elems,*]` ONCE strictly before any `saveState` rollback.
            let userSimp? : Option (Simp.Context × Simp.SimprocsArray) ← match args with
              | none => pure none
              | some args =>
                let elems := args.getElems
                let simpStx ← `(tactic| simp only [$elems,*])
                let { ctx, simprocs, .. } ← withoutRecover <|
                  mkSimpContext simpStx (eraseLocal := false)
                pure (some (ctx, simprocs))
            let runUserSimpOn (g : MVarId) : TacticM (Option MVarId) := do
              match userSimp? with
              | none => return some g
              | some (ctx, simprocs) =>
                let s ← saveState
                try
                  let (g'?, stats) ← withoutRecover <| simpTarget g ctx simprocs
                  Meta.Simp.reportDiag stats.diag
                  return g'?
                catch ex =>
                  s.restore (restoreInfo := true)
                  if ex.isInterrupt || ex.isRuntime then throw ex
                  return some g
            match ← runUserSimpOn inner.mvarId! with
            | none => return ← finish g0
            | some gPost =>
              setGoals [gPost]
              let target ← gPost.withContext do whnfR (← instantiateMVars (← gPost.getType))
              let some (eqTy, lhs0, rhs0) := target.cleanupAnnotations.eq?
                | throwErrorAt tk "sum_ring: expected an equality goal, got\n{target}"
              unless hasFinsetSum lhs0 || hasFinsetSum rhs0 do
                throwErrorAt tk "sum_ring: no `Finset.sum` found in goal; use `ring` directly"
              let closeSides (β lhs rhs : Expr) : SRM (Option Expr) := do
                if lhs == rhs then return some (← mkEqRefl lhs)
                let (twL, _) := extractTower lhs; let (twR, _) := extractTower rhs
                if !twL.isEmpty then
                  if ← towerEq twL twR then
                    if let some pf ← proveTowerEq? lhs rhs twL.size then return some pf
                    -- Both sides are single towers with matching binders; `ring` sees atoms.
                    return none
                -- Decide whether `groupSide` is needed before attempting a speculative `ring`.
                let sumL := collectSummands lhs; let sumR := collectSummands rhs
                let hasMulti := sumL.size > 1 || sumR.size > 1
                if !hasMulti then
                  if let some pf ← proveRingEq? lhs rhs (some β) then return some pf
                let some (mrgL, pfL?, nonSumL, grpsL) ← groupSide β lhs | do
                  return ← proveRingEq? lhs rhs (some β)
                let some (mrgR, pfR?, _, grpsR) ← groupSide β rhs | do
                  return ← proveRingEq? lhs rhs (some β)
                if grpsL.isEmpty && grpsR.isEmpty then
                  return ← proveRingEq? lhs rhs (some β)
                -- If no merging happened and every `eL` appears verbatim in `grpsR`, try `ring`.
                if pfL?.isNone && pfR?.isNone &&
                    grpsL.all fun (_, eL) => grpsR.any fun (_, eR) => eL == eR then
                  if let some pf ← proveRingEq? lhs rhs (some β) then return some pf
                let mut matchedR : Array Bool := Array.replicate grpsR.size false
                let mut repls : Array (Option (Expr × Expr)) := Array.replicate grpsL.size none
                for i in [:grpsL.size] do
                  let (tw, eL) := grpsL[i]!
                  for j in [:grpsR.size] do
                    if !matchedR[j]! then
                      if ← towerEq tw grpsR[j]!.1 then
                        matchedR := matchedR.set! j true
                        let eR := grpsR[j]!.2
                        if eL != eR then
                          if let some pf ← proveTowerEq? eL eR tw.size then
                            repls := repls.set! i (some (eR, pf))
                        break
                let some u ← getTypeLevel? β | return none
                let some (addFn, subFn, negFn) ← mkSignedOps? β | return none
                let some (mrgL', pfRepl?) :=
                  buildSpineRewrite? u β addFn subFn negFn nonSumL grpsL repls | do
                    return ← proveRingEq? lhs rhs (some β)
                let some pfMid ← proveRingEq? mrgL' mrgR (some β) | do
                  return ← proveRingEq? lhs rhs (some β)
                let pf1 := chainProofU u β lhs mrgL mrgL' pfL? pfRepl?
                let pf2 := chainProofU u β lhs mrgL' mrgR pf1 (some pfMid)
                let pfRInv? := pfR?.map fun p => mkEqSymmU u β rhs mrgR p
                return chainProofU u β lhs mrgR rhs pf2 pfRInv?
              let runCore (collapseConst : Bool) : TacticM Bool := gPost.withContext do
                let baseLCtx ← getLCtx
                let baseLocalInsts ← getLocalInstances
                let lctxHasOuterMVar := baseLCtx.any fun d =>
                  !d.isImplementationDetail && (d.type.hasMVar || d.value?.any (·.hasMVar))
                let srRef ← IO.mkRef
                  ({ baseLCtx, baseLocalInsts, lctxHasOuterMVar } : SRState)
                let runSR {α : Type} (m : SRM α) : MetaM α := m srRef
                let (lhsE, rhsE, pfL?, pfR?) ← runSR (expandAndSortSides lhs0 rhs0 collapseConst)
                let changed := pfL?.isSome || pfR?.isSome
                let tryAssign (pfMid : Expr) : MetaM Bool := do
                  let pf1 ← chainProofMeta pfL? (some pfMid)
                  let pfRInv? ← pfR?.mapM mkEqSymm
                  let some pfTot ← chainProofMeta pf1 pfRInv? | return false
                  gPost.assign pfTot
                  return true
                let triedBefore := !collapseConst || userSimp?.isNone || !changed
                if triedBefore then
                  if let some pfMid ← runSR (closeSides eqTy lhsE rhsE) then
                    return ← tryAssign pfMid
                -- Run post-expansion `userSimp` if `[args]` was given and expansion changed.
                if userSimp?.isSome && changed then
                  let gMid ← mkFreshExprMVar (← mkEq lhsE rhsE)
                  match ← runUserSimpOn gMid.mvarId! with
                  | none =>
                    return ← tryAssign (← instantiateMVars gMid)
                  | some gAfter =>
                    if !triedBefore || gAfter != gMid.mvarId! then
                      let tgt2 ← gAfter.withContext do whnfR (← instantiateMVars (← gAfter.getType))
                      if let some (β2, l2, r2) := tgt2.cleanupAnnotations.eq? then
                        if let some pf2 ← runSR (closeSides β2 l2 r2) then
                          gAfter.assign pf2
                          return ← tryAssign (← instantiateMVars gMid)
                return false
              let saved ← saveState
              if ← runCore false then return ← finish gPost
              saved.restore (restoreInfo := true)
              if ← runCore true then return ← finish gPost
              saved.restore (restoreInfo := true)
              throwErrorAt tk
                "sum_ring: could not close equality after `Finset.sum` normalization:\n{gPost}"
      finally
        setGoals savedGoals
      g0.assign proof
      replaceMainGoal []

end Cslib.Tactic.SumRing

end
