/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Tactic.WramOmega.Init
public meta import CslibFrontier.Tactic.WramOmega.Arith
public meta import CslibFrontier.Tactic.WramOmega.Prove

/-!
# Core word-bound recognition, proof builders, and side-query helpers for `fits`

Provides the shared internal primitives used across `Fits.Dominance`, `Fits.Nonlinear`, and the
`fits` tactic facade: recognizing word-size bounds (`isWordBound`, `unfoldFits`, `fitsHypotheses`),
integer/natural power-of-two bridges and monotonicity builders (`powerFacts`, `mkTwoPowGapLe`,
`mkShiftLeftAddTwoPowLe`, `mkMulLtTwoPow`), bounded `FactPool` accumulation, and heartbeat-capped
`omega` side-queries (`tryOmegaQuick`, `proveNatLe?`).

## Main definitions

* `Cslib.Tactic.Fits.isWordBound` / `unfoldFits` / `fitsHypotheses`: detect and unfold `Fits`
  goals and hypotheses.
* `Cslib.Tactic.Fits.powerFacts`: collect `0 < 2 ^ k` and `Int.natCast_pow` bridge hypotheses.
* `Cslib.Tactic.Fits.FactPool` / `pushFact`: deduplicated fact accumulator for dominance stages.
* `Cslib.Tactic.Fits.proveNatLe?` / `tryOmegaQuick`: budget-capped linear side-queries.
-/

public meta section

namespace Cslib.Tactic.Fits

open Lean Meta
open Cslib.Tactic.WramOmega (isPowerOfTwo proveOmega? natLit?)

/-- Name of `Cslib.GenericRAM.Signed.Fits`, checked without importing `GenericRAM.Signed`. -/
private def signedFitsName : Name := `Cslib.GenericRAM.Signed.Fits

/-- Name of `Cslib.DataStructure.Memory.WellFormed`, checked without importing
`DataStructure.Memory`. -/
def wellFormedName : Name := `Cslib.DataStructure.Memory.WellFormed

/-- Name of `Memory.WellFormed.frontier_fits`. -/
def wellFormedFrontierFitsName : Name := `Cslib.DataStructure.Memory.WellFormed.frontier_fits

/-- Name of `Memory.WellFormed.mem_fits`. -/
def wellFormedMemFitsName : Name := `Cslib.DataStructure.Memory.WellFormed.mem_fits

/-- Name of `Memory.State`. -/
def memStateName : Name := `Cslib.DataStructure.Memory.State

/-- Name of `Memory.State.mem`. -/
def memStateMemName : Name := `Cslib.DataStructure.Memory.State.mem

/-- Whether `e` is a power of two `(2 : ℤ) ^ k` on integers. -/
private def isIntPowerOfTwo (e : Expr) : Bool :=
  match_expr e with
  | HPow.hPow α β _ _ b _ =>
    α.isConstOf ``Int && β.isConstOf ``Nat &&
      match_expr b with
      | OfNat.ofNat _ n _ => n.rawNatLit? == some 2 || n.nat? == some 2
      | Int.ofNat n => n.rawNatLit? == some 2 || n.nat? == some 2
      | _ => false
  | _ => false

/-- Exponent `k` of `(2 : ℤ) ^ k`, if `e` is one. -/
def intPowerExp? (e : Expr) : Option Expr :=
  if isIntPowerOfTwo e then
    let_expr HPow.hPow _ _ _ _ _ k := e | none
    some k
  else none

/-- Unfold `Cslib.WordRAM.Fits` (and `Cslib.GenericRAM.Signed.Fits` when visible) everywhere in
`e`. -/
def unfoldFits (e : Expr) : CoreM Expr := do
  let env ← getEnv
  let hasSigned := match env.find? signedFitsName with
    | some info => info.hasValue
    | none => false
  deltaExpand e fun n => n == ``Cslib.WordRAM.Fits || (hasSigned && n == signedFitsName)

/-- Whether `e` mentions `Cslib.WordRAM.Fits`. -/
def mentionsWordFits (e : Expr) : Bool :=
  (e.find? (·.isConstOf ``Cslib.WordRAM.Fits)).isSome

/-- Whether `e` mentions `Cslib.WordRAM.Fits` or `Cslib.GenericRAM.Signed.Fits`. -/
private def mentionsFits (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``Cslib.WordRAM.Fits || t.isConstOf signedFitsName).isSome

/-- Whether `e` is a word-size bound: it mentions `Fits`, or is `v < 2 ^ k` (on `ℕ` or `ℤ`), or
`-(2 ^ k : ℤ) ≤ v`. -/
def isWordBound (e : Expr) : Bool :=
  mentionsFits e || match_expr e with
    | LT.lt _ _ _ b => isPowerOfTwo b || isIntPowerOfTwo b
    | LE.le _ _ a _ =>
      match_expr a with
      | Neg.neg _ _ p => isIntPowerOfTwo p
      | _ => false
    | _ => false

/-- The hypotheses whose statements mention `Fits`, with `Fits` unfolded in their statements. -/
def fitsHypotheses (includeSigned : Bool := true) : MetaM (Array Hypothesis) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let type ← instantiateMVars d.type
    let ok := if includeSigned then mentionsFits type else mentionsWordFits type
    unless ok do return acc
    unless ← isProp type do return acc
    return acc.push { userName := d.userName, type := ← unfoldFits type, value := d.toExpr }

/-- Build `a + b` on `ℕ`. -/
def natAdd2 (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

/-- Build `2 ^ k` on `ℕ`. -/
def natPow2 (k : Expr) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, k]

/-- Build `a < b` on `ℕ`. -/
def natLt (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]

/-- Bridge `((2 ^ k : ℕ) : ℤ) = t` for an integer power-of-two term `t = (2 : ℤ) ^ k`. -/
def mkIntPowBridge? (t k : Expr) : MetaM (Option Hypothesis) := do
  try
    let natPow ← natPow2 k
    let lhs ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some natPow]
    let type ← mkAppM ``Eq #[lhs, t]
    let raw := mkApp2 (mkConst ``Int.natCast_pow) (mkNatLit 2) k
    unless ← isDefEq type (← inferType raw) do return none
    let value ← mkExpectedTypeHint raw type
    return some { userName := `this, type, value }
  catch _ => return none

/-- Build a proof of `(2 ^ d) * 2 ^ k₁ ≤ 2 ^ k₂` (or `2 ^ k₁ ≤ 2 ^ k₂` when `d = 0`) from
`hle : d + k₁ ≤ k₂` (respectively `k₁ ≤ k₂`). -/
def mkTwoPowGapLe (d : ℕ) (k₁ k₂ hle : Expr) : MetaM Expr := do
  if d == 0 then
    mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some k₁, some k₂, some hle]
  else
    let dk₁ ← natAdd2 (mkNatLit d) k₁
    let hpow ← mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some dk₁, some k₂, some hle]
    let heq ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) (mkNatLit d) k₁]
    let lhs ← mkAppM ``HMul.hMul #[mkNatLit (Nat.pow 2 d), ← natPow2 k₁]
    let ty ← mkAppM ``LE.le #[lhs, ← natPow2 k₂]
    let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[heq], hpow]
    mkExpectedTypeHint prf ty

/-- Build a proof of `a <<< s + 2 ^ s ≤ 2 ^ w` from `ha : a < 2 ^ i` and `hle : i + s ≤ w`. -/
def mkShiftLeftAddTwoPowLe (a s i w ha hle : Expr) : MetaM Expr := do
  let powS ← natPow2 s
  let h1 ← mkAppM ``Nat.add_le_add_right
    #[← mkAppM ``Nat.le_of_eq #[mkApp2 (mkConst ``Nat.shiftLeft_eq) a s], powS]
  let h2 ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Eq.symm #[mkApp2 (mkConst ``Nat.add_one_mul) a powS]]
  let h3 ← mkAppM ``Nat.mul_le_mul_right #[powS, ha]
  let h4 ← mkAppM ``Nat.le_of_eq
    #[← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i s]]
  let isSum ← natAdd2 i s
  let h5 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some isSum, some w, some hle]
  let h12 ← mkAppM ``Nat.le_trans #[h1, h2]
  let h13 ← mkAppM ``Nat.le_trans #[h12, h3]
  let h14 ← mkAppM ``Nat.le_trans #[h13, h4]
  mkAppM ``Nat.le_trans #[h14, h5]

/-- Build a proof of `a * b < 2 ^ w` from `ha : a < 2 ^ i`, `hb : b < 2 ^ j`, `hle : i + j ≤ w`. -/
def mkMulLtTwoPow (i j w ha hb hle : Expr) : MetaM Expr := do
  let h1 ← mkAppM ``Nat.mul_lt_mul_of_lt_of_lt #[ha, hb]
  let h2 ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i j]
  let h3 ← mkAppM ``Nat.lt_of_lt_of_le #[h1, ← mkAppM ``Nat.le_of_eq #[h2]]
  let ijSum ← natAdd2 i j
  let h4 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some ijSum, some w, some hle]
  mkAppM ``Nat.lt_of_lt_of_le #[h3, h4]

/-- The facts `0 < 2 ^ e` for the powers of two in `es`, plus `((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k`
bridges for integer powers of two. `omega` reads `2 ^ e` as an atom without knowing that it is
positive, which a bound such as `Fits w (2 ^ e - 1)` needs. -/
def powerFacts (es : Array Expr) : MetaM (Array Hypothesis) := do
  let powers ← IO.mkRef (#[] : Array Expr)
  let intPowers ← IO.mkRef (#[] : Array (Expr × Expr))
  for e in es do
    forEachExpr e fun t => do
      if t.hasLooseBVars then return
      if isPowerOfTwo t && !(← powers.get).contains t then powers.modify (·.push t)
      if let some k := intPowerExp? t then
        if !(← intPowers.get).any (·.1 == t) then intPowers.modify (·.push (t, k))
  let mut facts : Array Hypothesis := #[]
  for (t, k) in ← intPowers.get do
    let np ← natPow2 k
    if !(← powers.get).contains np then powers.modify (·.push np)
    if let some h ← mkIntPowBridge? t k then facts := facts.push h
  for t in ← powers.get do
    let_expr HPow.hPow _ _ _ _ _ k := t | continue
    let type ← mkAppM ``LT.lt #[mkNatLit 0, t]
    let value := mkApp (mkConst ``Nat.two_pow_pos) k
    if ← isDefEq type (← inferType value) then
      facts := facts.push { userName := `this, type, value }
  return facts

/-- Collector state for Stage 2 and Stage 3 dominance facts, avoiding duplicate assertions. -/
structure FactPool where
  /-- Accumulated hypotheses in insertion order. -/
  facts : Array Hypothesis := #[]
  /-- Deduplication set of hypothesis types. -/
  seen : Std.HashSet Expr := {}

/-- Insert a closed, metavariable-free proof into `pool` if its type has not been recorded yet. -/
def pushFact (pool : IO.Ref FactPool) (value : Expr) (type? : Option Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some ty => pure ty
    | none => inferType value
  if type.hasLooseBVars || type.hasExprMVar then return
  if (← pool.get).seen.contains type then return
  pool.modify fun s =>
    { facts := s.facts.push { userName := `this, type, value }, seen := s.seen.insert type }

/-- Node count bounded by `limit` to skip huge algebraic equalities in side-queries. -/
def exprSmall (e : Expr) (limit : ℕ := 96) : Bool :=
  go e limit |>.isSome
where
  go : Expr → ℕ → Option ℕ
  | _, 0 => none
  | .app f a, n + 1 => match go f n with | some r => go a r | none => none
  | .lam _ _ b _, n + 1 => go b n
  | .forallE _ t b _, n + 1 => match go t n with | some r => go b r | none => none
  | .letE _ _ v b _, n + 1 => match go v n with | some r => go b r | none => none
  | .mdata _ b, n + 1 => go b n
  | .proj _ _ s, n + 1 => go s n
  | _, n + 1 => some n

/-- Whether `type` is an arithmetic proposition worth scanning for subexpressions. -/
partial def isSimpleArithProp (type : Expr) : Bool :=
  match_expr type with
  | Eq α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | Ne α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | LE.le α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | LT.lt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GE.ge α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GT.gt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Dvd.dvd α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Not p => isSimpleArithProp p
  | And p q => isSimpleArithProp p || isSimpleArithProp q
  | Or p q => isSimpleArithProp p || isSimpleArithProp q
  | _ => mentionsFits type

/-- Whether `e` contains a `2 ^ _` term (used to keep exponent-only queries separate from word-size
hypotheses when proving `k₁ ≤ k₂`). -/
def hasPowTwo (e : Expr) : Bool :=
  (e.find? fun t => isPowerOfTwo t || isIntPowerOfTwo t).isSome

/-- Per-query heartbeat budget (in thousands) for internal side-queries to `Omega.omega`. -/
private def microMaxHeartbeats : ℕ := 2000

/-- Total heartbeat budget (in thousands) that Stage 2 side-queries may spend on one `fits` call. -/
private def stage2QueryBudget : ℕ := 30000

/-- Check whether the elapsed heartbeats since `startHb` remain within `stage2QueryBudget`. -/
def underBudget (startHb : ℕ) : CoreM Bool := do
  return (← IO.getNumHeartbeats) - startHb ≤ stage2QueryBudget * 1000

/-- Try to prove `prop` using `Omega.omega` with a tiny heartbeat budget over `proofs`. -/
def tryOmegaQuick (startHb : ℕ) (proofs : List Expr) (prop : Expr) :
    MetaM (Option Expr) := do
  if prop.hasLooseBVars || prop.hasExprMVar then return none
  unless ← underBudget startHb do return none
  proveOmega? microMaxHeartbeats proofs prop

/-- Fast syntactic lookup in context or `extra` for a proof whose type is `prop`. -/
def findExactProof? (extra : Array Hypothesis) (prop : Expr) : MetaM (Option Expr) := do
  let p := prop.cleanupAnnotations
  for h in extra do
    if h.type.cleanupAnnotations == p then
      return some (← mkExpectedTypeHint h.value h.type)
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == p
    return if eq then some d.toExpr else none

/-- Prove a `Nat` order relation `a ≤ b` by literal `decide` if closed, else `tryOmegaQuick`. -/
def proveNatLe? (startHb : ℕ) (proofs : List Expr) (a b : Expr) :
    MetaM (Option Expr) := do
  if a == b then
    return some (mkApp (mkConst ``Nat.le_refl) a)
  if let (some na, some nb) := (natLit? a, natLit? b) then
    if na ≤ nb then
      return some (← mkDecideProof (← mkAppM ``LE.le #[a, b]))
    else
      return none
  tryOmegaQuick startHb proofs (← mkAppM ``LE.le #[a, b])

/-- Maximum distinct power-of-two exponents tracked in Stage 2. -/
def maxPowExps : ℕ := 10

/-- Maximum dominance facts accumulated in Stage 2. -/
def maxDominanceFacts : ℕ := 96

/-- Extract the target's outer `2 ^ w` exponent, if the goal has the form `v < 2 ^ w` or
`-(2 ^ w : ℤ) ≤ v` / `v < (2 : ℤ) ^ w`. -/
partial def targetPowExp? (target : Expr) : Option (Bool × Expr) :=
  match_expr target with
  | LT.lt _ _ _ rhs =>
    if isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | none
      some (false, w)
    else if let some w := intPowerExp? rhs then
      some (true, w)
    else none
  | And p _ => targetPowExp? p
  | _ => none

/-- Simple local `Data.Bounded w' x` hypotheses as `(proof, width, dataExpr)`. -/
def collectBoundedHyps : MetaM (Array (Expr × Expr × Expr)) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let_expr Cslib.WordRAM.Data.Bounded _ w x := ty | return acc
    return acc.push (d.toExpr, w, x)

end Cslib.Tactic.Fits

end
