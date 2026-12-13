/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.WramOmega.Init

/-!
# Shared arithmetic classification, reduction, and `Nat` expression matchers

Provides the common metaprogramming helpers shared by `wram_omega`, `stride_omega`, `fits`, and
`update_simp`: arithmetic-type and hypothesis classification (`isNumberType`, `isArithmetic`,
`readByOmega`), binder-safe constructor projection reduction (`reduceField?`), syntactic `Nat`
operation matchers (`natLit?`, `natAddArgs?`, `natMulArgs?`, `natDivArgs?`, `natModArgs?`,
`natPowArgs?`, bitwise/shift matchers), and target-local dominance facts (`quickDomFacts`).

## Main definitions

* `Cslib.Tactic.WramOmega.isNumberType` / `isArithmetic` / `readByOmega`: classify arithmetic
  types and propositions recognized by `omega` after unfolding `@[wram_arith]` predicates.
* `Cslib.Tactic.WramOmega.reduceField?`: reduce structure projections on constructors (unfolding
  reducible heads safely under binders).
* `Cslib.Tactic.WramOmega.natMulArgs?` (and sibling `nat*Args?` matchers): syntactic extractors
  for `Nat` arithmetic and bitwise operators.
* `Cslib.Tactic.WramOmega.quickDomFacts`: target-local dominance inequalities (`div_le_self`,
  `mod_le`, `mod_lt`, `and_le_left`/`right`, `shiftRight_le`) for `fits` and `reduceFits`.
-/

public meta section

namespace Cslib.Tactic.WramOmega

open Lean Meta

/-- Whether `omega` compares numbers of type `α` (`Nat`, `Int`, or `Fin n`). -/
def isNumberType (α : Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1

/-- Whether `omega` reads a hypothesis of type `type` once the tagged `@[wram_arith]` predicates
are unfolded: a comparison of numbers, a tagged predicate, or a propositional combination that
contains one. -/
partial def isArithmetic (tagged : NameMap Kind) (type : Expr) : Bool :=
  match_expr type with
  | Eq α _ _ => isNumberType α
  | Ne α _ _ => isNumberType α
  | LE.le α _ _ _ => isNumberType α
  | LT.lt α _ _ _ => isNumberType α
  | GE.ge α _ _ _ => isNumberType α
  | GT.gt α _ _ _ => isNumberType α
  | Dvd.dvd α _ _ _ => isNumberType α
  | Not p => isArithmetic tagged p
  | And p q => isArithmetic tagged p || isArithmetic tagged q
  | Or p q => isArithmetic tagged p || isArithmetic tagged q
  | Iff p q => isArithmetic tagged p || isArithmetic tagged q
  | _ =>
    match type with
    | .forallE _ p q _ =>
      !q.hasLooseBVars && (isArithmetic tagged p || isArithmetic tagged q)
    | .mdata _ b => isArithmetic tagged b
    | _ =>
      match type.getAppFn with
      | .const name _ => tagged.find? name == some .predicate
      | _ => false

/-- Whether `omega` reads a hypothesis of type `type`, up to unfolding reducible definitions. -/
def readByOmega (tagged : NameMap Kind) (type : Expr) : MetaM Bool := do
  if isArithmetic tagged type then return true
  let .const name _ := type.getAppFn | return false
  unless ← isReducible name do return false
  return isArithmetic tagged (← whnfR type)

/-- `e` with the reducible definitions at its head unfolded. Unlike `whnfR`, this accepts a term
under binders, where bound variables are loose. -/
private partial def unfoldReducibleHead (e : Expr) : MetaM Expr := do
  let .const name us := e.getAppFn | return e
  unless ← isReducible name do return e
  let info ← getConstInfo name
  unless info.hasValue && info.levelParams.length == us.length do return e
  unfoldReducibleHead ((← instantiateValueLevelParams info us).betaRev e.getAppRevArgs)

/-- `t` with a field read from a constructor, as in `(Block.mk base n).base`, replaced by its
value. A tagged definition over a structure reads its fields, and `omega` does not reduce them. The
structure may be an abbreviation of a constructor application, as `L.keys` for
`abbrev keys (L : Layout) : Block := ⟨L.base, L.n⟩`. -/
def reduceField? (t : Expr) : MetaM (Option Expr) := do
  let .const name _ := t.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  if info.fromClass then return none
  let args := t.getAppArgs
  let some struct := args[info.numParams]? | return none
  let some field ← projectCore? (← unfoldReducibleHead struct) info.i | return none
  return some (mkAppN field (args.extract (info.numParams + 1) args.size))

/-- Extract the closed `Nat` literal of `e` (`NatLit` or `OfNat.ofNat Nat n _`). -/
def natLit? (e : Expr) : Option ℕ :=
  match e.nat? with
  | some n => some n
  | none =>
    match e.rawNatLit? with
    | some n => some n
    | none =>
      match_expr e with
      | OfNat.ofNat α n _ => if α.isConstOf ``Nat then n.rawNatLit? else none
      | _ => none

/-- Match `Nat` addition `a + b` (`HAdd.hAdd` or `Nat.add`). -/
def natAddArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HAdd.hAdd α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.add a b => some (a, b)
  | _ => none

/-- Match `Nat` multiplication `a * b` (`HMul.hMul` or `Nat.mul`). -/
def natMulArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HMul.hMul α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.mul a b => some (a, b)
  | _ => none

/-- Match `Nat` division `a / b` (`HDiv.hDiv` or `Nat.div`). -/
def natDivArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HDiv.hDiv α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.div a b => some (a, b)
  | _ => none

/-- Match `Nat` remainder `a % b` (`HMod.hMod` or `Nat.mod`). -/
def natModArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HMod.hMod α β γ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (a, b) else none
  | Nat.mod a b => some (a, b)
  | _ => none

/-- Match `Nat` exponentiation `b ^ k` (`HPow.hPow` or `Nat.pow`). -/
def natPowArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HPow.hPow α β γ _ b k =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat && γ.isConstOf ``Nat then some (b, k) else none
  | Nat.pow b k => some (b, k)
  | _ => none

/-- Match `Nat` bitwise AND `a &&& b` (`HAnd.hAnd` or `Nat.land`). -/
def natAndArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HAnd.hAnd α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.land a b => some (a, b)
  | _ => none

/-- Match `Nat` bitwise OR `a ||| b` (`HOr.hOr` or `Nat.lor`). -/
def natOrArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HOr.hOr α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.lor a b => some (a, b)
  | _ => none

/-- Match `Nat` bitwise XOR `a ^^^ b` (`HXor.hXor` or `Nat.xor`). -/
def natXorArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HXor.hXor α β _ _ a b => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.xor a b => some (a, b)
  | _ => none

/-- Match `Nat` right shift `a >>> b` (`HShiftRight.hShiftRight` or `Nat.shiftRight`). -/
def natShiftRightArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HShiftRight.hShiftRight α β _ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.shiftRight a b => some (a, b)
  | _ => none

/-- Match `Nat` left shift `a <<< b` (`HShiftLeft.hShiftLeft` or `Nat.shiftLeft`). -/
def natShiftLeftArgs? (t : Expr) : Option (Expr × Expr) :=
  match_expr t with
  | HShiftLeft.hShiftLeft α β _ _ a b =>
    if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, b) else none
  | Nat.shiftLeft a b => some (a, b)
  | _ => none

/-- Lightweight dominance proofs (`div_le_self`, `mod_le`, `mod_lt` for powers of two or positive
literals, `and_le_left`/`right`, `shiftRight_le`) extracted solely from subexpressions of `v`. -/
def quickDomFacts (v : Expr) : MetaM (Array Expr) := do
  let acc ← IO.mkRef (#[] : Array Expr)
  forEachExpr v fun t => do
    if t.hasLooseBVars then return
    if let some (a, b) := natDivArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.div_le_self #[a, b])) catch _ => pure ()
    if let some (a, b) := natModArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.mod_le #[a, b])) catch _ => pure ()
      if isPowerOfTwo b then
        try
          let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
          acc.modify (·.push (← mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k]))
        catch _ => pure ()
      else if let some c := natLit? b then
        if c > 0 then
          try
            let posProp ← mkAppM ``LT.lt #[mkNatLit 0, b]
            acc.modify (·.push (← mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp]))
          catch _ => pure ()
    if let some (a, b) := natAndArgs? t then
      try
        acc.modify (·.push (← mkAppOptM ``Nat.and_le_left #[some a, some b]))
        acc.modify (·.push (← mkAppOptM ``Nat.and_le_right #[some a, some b]))
      catch _ => pure ()
    if let some (a, k) := natShiftRightArgs? t then
      try acc.modify (·.push (← mkAppM ``Nat.shiftRight_le #[a, k])) catch _ => pure ()
  acc.get

end Cslib.Tactic.WramOmega

end
