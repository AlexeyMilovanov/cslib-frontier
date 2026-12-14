/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Realize.Core
public meta import Mathlib.Tactic.FunProp.Theorems

/-!
# Word-glue analysis and `pure` certification for `realize`

Isolates scalar `GlueComputable` synthesis (`findGlue` via local hypotheses and `@[fun_prop]`
rules, keeping `Mathlib.Tactic.FunProp.Theorems` out of `Tactic.Realize`'s direct import header),
expression analysis (`analyze`, `annotate`), balanced-tree envelope bounding (`maxTree`,
`fitProofs`, `fitChain`), and `realizePure`.

## Main definitions

* `Cslib.Tactic.Realize.GOp` / `binOp?`: supported word-arithmetic and bitwise operations.
* `Cslib.Tactic.Realize.findGlue`: look up local or `@[fun_prop]` `GlueComputable` scalar rules.
* `Cslib.Tactic.Realize.realizePure`: certify `pure a` via `GlueComputable` closure rules.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The supported glue operations. -/
inductive GOp
  | add | sub | mul | div | mod | and | or | xor | shiftLeft | shiftRight

/-- The glue rule name for an operation in the exact or standard basis. -/
private def GOp.rule (exact : Bool) : GOp → Name
  | .add => if exact then ``GlueComputable.add else ``GlueComputable.add_standard
  | .sub => if exact then ``GlueComputable.sub else ``GlueComputable.sub_standard
  | .mul => if exact then ``GlueComputable.mul else ``GlueComputable.mul_standard
  | .div => if exact then ``GlueComputable.div else ``GlueComputable.div_standard
  | .mod => if exact then ``GlueComputable.mod else ``GlueComputable.mod_standard
  | .and => if exact then ``GlueComputable.and else ``GlueComputable.and_standard
  | .or => if exact then ``GlueComputable.or else ``GlueComputable.or_standard
  | .xor => if exact then ``GlueComputable.xor else ``GlueComputable.xor_standard
  | .shiftLeft =>
    if exact then ``GlueComputable.shiftLeft else ``GlueComputable.shiftLeft_standard
  | .shiftRight =>
    if exact then ``GlueComputable.shiftRight else ``GlueComputable.shiftRight_standard

/-- The `BinOp` constructor for a glue operation. -/
private def GOp.binOp : GOp → Name
  | .add => ``BinOp.add | .sub => ``BinOp.sub | .mul => ``BinOp.mul | .div => ``BinOp.div
  | .mod => ``BinOp.mod | .and => ``BinOp.and | .or => ``BinOp.or | .xor => ``BinOp.xor
  | .shiftLeft => ``BinOp.shiftLeft | .shiftRight => ``BinOp.shiftRight

/-- How binary word arithmetic is certified in the active basis. -/
private inductive ArithMode
  /-- Directly in `Basis.exact`. -/
  | exact
  /-- Directly in `Basis.standard`. -/
  | standard
  /-- Via a `Basis.standard.Simulates B` witness (total `sub`/`div`/`mod`). -/
  | simStandard (φ : Expr)
  /-- Via a `Basis.exact.Simulates B` witness (explicit `sub`/`div`/`mod` definedness). -/
  | simExact (φ : Expr)

/-- Whether `mode` retains exact-basis `sub`/`div`/`mod` definedness conditions. -/
private def ArithMode.isExact : ArithMode → Bool
  | .exact | .simExact _ => true
  | .standard | .simStandard _ => false

/-- The operator's heterogeneous-operation function. -/
private def GOp.fn : GOp → Name
  | .add => ``HAdd.hAdd | .sub => ``HSub.hSub | .mul => ``HMul.hMul | .div => ``HDiv.hDiv
  | .mod => ``HMod.hMod | .and => ``HAnd.hAnd | .or => ``HOr.hOr | .xor => ``HXor.hXor
  | .shiftLeft => ``HShiftLeft.hShiftLeft | .shiftRight => ``HShiftRight.hShiftRight

/-- Whether the result is at most the left operand. -/
private def GOp.belowLeft : GOp → Bool
  | .sub | .div | .mod | .and | .shiftRight => true
  | _ => false

/-- A glue expression over the live words. -/
private inductive GNode
  /-- A live word. -/
  | reg (i : Nat) (user : Expr)
  /-- A value independent of the environment. -/
  | const (c : Expr) (zero : Bool)
  /-- A binary operation. -/
  | bin (op : GOp) (user : Expr) (a b : GNode)
  /-- A certified scalar call and the arguments that must be computed. -/
  | call (user envelope proof : Expr) (args : Array GNode)

/-- The expression in the client's terms. -/
private def GNode.user : GNode → Expr
  | .reg _ u | .const u _ | .bin _ u _ _ | .call u .. => u

/-- Whether a glue expression contains any binary operation, including inside scalar-call
arguments. -/
private partial def GNode.hasBin : GNode → Bool
  | .reg .. | .const .. => false
  | .bin .. => true
  | .call _ _ _ args => args.any GNode.hasBin

/-- Match a fixed scalar certificate against the call, exposing its finite input vector.
The certificate itself must not depend on the runtime environment: only its inputs may do so. -/
private def matchGlue (B d e proof : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let (params, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
  unless ty.isAppOfArity ``GlueComputable 5 do return none
  unless ← withReducible (isDefEq (ty.getArg! 1) B) do return none
  let some k ← (evalNat (← instantiateMVars (ty.getArg! 0))).run | return none
  if k == 0 then return none
  let args ← (Array.range k).mapM fun _ => mkFreshExprMVar (mkConst ``Nat)
  let called ← reduceFinVecApps ((ty.getArg! 2).beta #[← vecOf args.toList])
  unless called.getAppFn == e.getAppFn do return none
  unless ← withReducible (isDefEq called e) do return none
  let proof ← instantiateMVars (mkAppN proof params)
  let args ← args.mapM instantiateMVars
  if proof.hasMVar || proof.containsFVar d.fvarId! || args.any (fun a => a.hasMVar || a == e) then
    return none
  return some (proof, args)

/-- Local scalar facts have priority over the registered rules for the function's head. When `sims`
is nonempty, native `B`-basis matches are tried before lifting `B₀`-basis certificates along a
matching `φ : B₀.Simulates B` via `GlueComputable.mapSimulates`. -/
def findGlue (B d e : Expr) (sims : Array (Expr × Expr) := #[]) :
    MetaM (Option (Expr × Array Expr)) := do
  let mut candidates := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail &&
        (← instantiateMVars decl.type).getForallBody.isAppOfArity ``GlueComputable 5 then
      candidates := candidates.push decl.toExpr
  if let some name := e.getAppFn.constName? then
    for thm in ← Mathlib.Meta.FunProp.getTheoremsForFunction name ``GlueComputable do
      candidates := candidates.push (← thm.getProof)
  for proof in candidates do
    if let some result ← tryBacktrack? (matchGlue B d e proof) then return some result
  if !sims.isEmpty then
    for proof in candidates do
      for (srcB, φ) in sims do
        if let some result ← tryBacktrack? (do
            let some (pf, args) ← matchGlue srcB d e proof | return none
            return some (← mkAppM ``GlueComputable.mapSimulates #[pf, φ], args)) then
          return some result
  return none

/-- Recognize a binary operation on natural numbers. -/
def binOp? (e : Expr) : Option (GOp × Expr × Expr) :=
  [GOp.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shiftLeft, .shiftRight].findSome? fun op =>
    if e.isAppOfArity op.fn 6 && (e.getArg! 0).isConstOf ``Nat then
      some (op, e.getArg! 4, e.getArg! 5)
    else none

/-- Parse a word-valued expression over the live words. -/
private partial def analyze (B : Expr) (atoms : Array Expr) (d e : Expr)
    (sims : Array (Expr × Expr) := #[]) : MetaM GNode := do
  if let some i ← findAtom atoms e then return .reg i e
  if !e.containsFVar d.fvarId! then
    return .const e (← withNewMCtxDepth (isDefEq e (mkNatLit 0)))
  if let some (proof, args) ← findGlue B d e sims then
    let ty ← instantiateMVars (← inferType proof)
    let envelope ← reduceFinVecApps ((ty.getArg! 4).beta #[← vecOf args.toList])
    return .call e envelope proof
      (← args.mapM fun a => analyze B atoms d a sims)
  if let some (op, a, b) := binOp? e then
    return .bin op e (← analyze B atoms d a sims) (← analyze B atoms d b sims)
  let e' ← whnfR e
  if e' != e then return ← analyze B atoms d e' sims
  -- a definition (`keys m`, `(ArenaParams.mk …).keys`): its body (R16); recursive definitions
  -- unfold to a recursor or `match`, which is reported below
  let fail : MetaM GNode := throwError "realize: cannot compute{indentExpr e}\nfrom the live \
    words{indentD (MessageData.joinSep (atoms.toList.map fun a => m!"{a}") ", ")}"
  if let some c := e.getAppFn.constName? then
    let env ← getEnv
    unless isInstanceCore env c || env.isProjectionFn c do
      if let some e' ← withTransparency .default (unfoldDefinition? e) then
        let e' := e'.headBeta
        if !(e'.find? fun s => s.isConstOf c).isSome then
          -- an unsupported body is reported as the definition's application
          if let some g ← tryBacktrack? (do return some (← analyze B atoms d e' sims)) then
            return g
  fail

/-- A glue node numbered in depth-first order, with its value over the word vector. -/
private inductive ANode
  /-- A live word. -/
  | reg (idx : Nat) (val : Expr) (i : Nat)
  /-- A constant. -/
  | const (idx : Nat) (val : Expr) (zero : Bool)
  /-- A binary operation; `dom` numbers its definedness condition, if any. -/
  | bin (idx : Nat) (val : Expr) (op : GOp) (dom : Option Nat) (a b : ANode)
  /-- A scalar call: `idx` records the envelope, not merely the returned value. -/
  | call (idx : Nat) (val : Expr) (dom : Nat) (proof : Expr) (selfBound : Bool) (args : Array ANode)

/-- The value over the word vector. -/
private def ANode.val : ANode → Expr
  | .reg _ v _ | .const _ v _ | .bin _ v .. | .call _ v .. => v

/-- The values of all nodes in depth-first order and the definedness conditions, over the word
vector and in the client's terms. -/
private structure Annot where
  /-- Node values over the word vector. -/
  vals : Array Expr := #[]
  /-- Definedness conditions over the word vector. -/
  domV : Array Expr := #[]
  /-- Definedness conditions in the client's terms. -/
  domU : Array Expr := #[]

/-- Number the nodes and compute their values over the word vector `v`. -/
private partial def annotate (exact : Bool) (k : Nat) (v : Expr) : GNode → StateT Annot MetaM ANode
  | .reg i _ => do
    let val := mkApp v (← finLit k i)
    let idx := (← get).vals.size
    modify fun st => { st with vals := st.vals.push val }
    return .reg idx val i
  | .const c zero => do
    let idx := (← get).vals.size
    modify fun st => { st with vals := st.vals.push c }
    return .const idx c zero
  | .bin op _ a b => do
    let idx := (← get).vals.size
    modify fun st => { st with vals := st.vals.push default }
    let a' ← annotate exact k v a
    let b' ← annotate exact k v b
    let val ← mkAppM op.fn #[a'.val, b'.val]
    modify fun st => { st with vals := st.vals.set! idx val }
    let dom? ← if exact then
        match op with
        | .sub => pure (some (← mkAppM ``LE.le #[b'.val, a'.val],
            ← mkAppM ``LE.le #[b.user, a.user]))
        | .div | .mod => pure (some (← mkAppM ``Ne #[b'.val, mkNatLit 0],
            ← mkAppM ``Ne #[b.user, mkNatLit 0]))
        | _ => pure none
      else pure none
    let dom ← match dom? with
      | some (fv, fu) => do
        let n := (← get).domV.size
        modify fun st => { st with domV := st.domV.push fv, domU := st.domU.push fu }
        pure (some n)
      | none => pure none
    return .bin idx val op dom a' b'
  | .call _ _ proof args => do
    let idx := (← get).vals.size
    modify fun st => { st with vals := st.vals.push default }
    let args' ← args.mapM (annotate exact k v)
    let ty ← instantiateMVars (← inferType proof)
    let vs ← vecOf (args'.toList.map (·.val))
    let us ← vecOf (args.toList.map (·.user))
    let val := (ty.getArg! 2).beta #[vs]
    let envelope := (ty.getArg! 4).beta #[vs]
    let userDomain ← reduceFinVecApps ((ty.getArg! 3).beta #[us])
    let dom := (← get).domV.size
    modify fun st => { st with
      vals := st.vals.set! idx envelope
      domV := st.domV.push ((ty.getArg! 3).beta #[vs])
      domU := st.domU.push userDomain }
    return .call idx val dom proof (← withReducible (isDefEq val envelope)) args'

/-- The node's value in the client's terms, by depth-first number. -/
private partial def userVals (g : GNode) (acc : Array Expr := #[]) : Array Expr :=
  match g with
  | .reg _ u => acc.push u
  | .const c _ => acc.push c
  | .bin _ u a b => userVals b (userVals a (acc.push u))
  | .call _ envelope _ args => args.foldl (fun acc a => userVals a acc) (acc.push envelope)

/-- The nodes whose fit is a visible condition: `covered` says that a dominating value fits. -/
private partial def needNodes (exact : Bool) (n : ANode) (covered : Bool)
    (acc : Array Nat := #[]) : Array Nat :=
  match n with
  | .reg .. => acc
  | .const idx _ zero => if zero || covered then acc else acc.push idx
  | .call idx _ _ _ selfBound args =>
    args.foldl (fun acc a => needNodes exact a false acc)
      (if covered && selfBound then acc else acc.push idx)
  | .bin idx _ op _ a b =>
    let acc := if op.belowLeft || covered then acc else acc.push idx
    match op with
    | .add | .or =>
      needNodes exact b true (needNodes exact a true acc)
    | .shiftLeft => needNodes exact b false (needNodes exact a true acc)
    | .sub => needNodes exact b exact (needNodes exact a false acc)
    | _ => needNodes exact b false (needNodes exact a false acc)

/-- Fit proofs of all nodes, indexed by depth-first number, mirroring `needNodes`. `self?` is the
node's fit from a dominating value. -/
private partial def fitProofs (exact : Bool) (k : Nat) (w hregs hdom hneed : Expr) (ndom : Nat)
    (needIdx : Array Nat) (n : ANode) (self? : Option Expr) :
    StateT (Array Expr) MetaM Expr := do
  let fitNeed (idx : Nat) : MetaM Expr := do
    let some pos := needIdx.findIdx? (· == idx) | throwError "realize: internal fit error"
    conjunct hneed needIdx.size pos
  let fitLe (p h : Expr) : MetaM Expr := mkAppM ``Cslib.WordRAM.Fits.of_le #[p, h]
  let record (idx : Nat) (p : Expr) : StateT (Array Expr) MetaM Expr := do
    modify fun acc => acc.set! idx p
    return p
  match n with
  | .reg idx _ i => record idx (mkApp hregs (← finLit k i))
  | .const idx _ zero =>
    if zero then
      record idx (← mkAppM ``Cslib.WordRAM.fits_zero #[w])
    else match self? with
      | some p => record idx p
      | none => record idx (← fitNeed idx)
  | .call idx _ dom proof selfBound args =>
    for a in args do
      discard <| fitProofs exact k w hregs hdom hneed ndom needIdx a none
    let envelope ← record idx (← match selfBound, self? with
      | true, some p => pure p
      | _, _ => fitNeed idx)
    let bound ← mkAppM ``And.left #[← mkAppM ``Exists.choose_spec #[proof]]
    return ← fitLe envelope (mkAppN bound #[← vecOf (args.toList.map (·.val)),
      ← conjunct hdom ndom dom])
  | .bin idx _ op dom a b =>
    if op.belowLeft then
      let pa ← fitProofs exact k w hregs hdom hneed ndom needIdx a none
      let pbDom ← match op, dom with
        | .sub, some di => pure (some (← fitLe pa (← conjunct hdom ndom di)))
        | _, _ => pure none
      let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx b pbDom
      let le ← match op with
        | .sub => mkAppM ``Nat.sub_le #[a.val, b.val]
        | .div => mkAppM ``Nat.div_le_self #[a.val, b.val]
        | .mod => mkAppM ``Nat.mod_le #[a.val, b.val]
        | .and => mkAppOptM ``Nat.and_le_left #[a.val, b.val]
        | _ => mkAppM ``Nat.shiftRight_le #[a.val, b.val]
      record idx (← fitLe pa le)
    else
      let self ← match self? with
        | some p => pure p
        | none => fitNeed idx
      match op with
      | .add =>
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx a
          (some (← fitLe self (← mkAppM ``Nat.le_add_right #[a.val, b.val])))
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx b
          (some (← fitLe self (← mkAppM ``Nat.le_add_left #[b.val, a.val])))
      | .or =>
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx a
          (some (← fitLe self (← mkAppOptM ``Nat.left_le_or #[a.val, b.val])))
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx b
          (some (← fitLe self (← mkAppOptM ``Nat.right_le_or #[a.val, b.val])))
      | .shiftLeft =>
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx a
          (some (← fitLe self (← mkAppOptM ``Nat.le_shiftLeft #[a.val, b.val])))
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx b none
      | _ =>
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx a none
        let _ ← fitProofs exact k w hregs hdom hneed ndom needIdx b none
      record idx self

/-- `max` on natural numbers through the linear order, as in `le_max_left` and `max_lt`. -/
private def natMax : MetaM Expr := do
  let nat := mkConst ``Nat
  mkAppOptM ``Max.max #[nat, ← mkAppOptM ``LinearOrder.toMax #[nat, none]]

/-- The maximum of `vals[lo:hi]` (`lo < hi`) as a balanced tree of `max`: its depth is
logarithmic in the number of values, so that the proofs about it stay within the recursion limit
for wide glue (R16). -/
private partial def maxTree (maxFn : Expr) (vals : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then vals[lo]! else
    let mid := (lo + hi) / 2
    mkApp2 maxFn (maxTree maxFn vals lo mid) (maxTree maxFn vals mid hi)

/-- The maximum of all `vals` (nonempty). -/
private def maxChain (maxFn : Expr) (vals : Array Expr) : Expr :=
  maxTree maxFn vals 0 vals.size

/-- `vals[pos] ≤ maxTree vals lo hi`, for `lo ≤ pos < hi`. -/
private partial def memProof (maxFn : Expr) (vals : Array Expr) (pos : Nat) (lo : Nat := 0)
    (hi : Nat := vals.size) : MetaM Expr := do
  if hi ≤ lo + 1 then return ← mkAppM ``le_refl #[vals[lo]!]
  let mid := (lo + hi) / 2
  let left := maxTree maxFn vals lo mid
  let right := maxTree maxFn vals mid hi
  if pos < mid then
    mkAppOptM ``le_max_of_le_left #[none, none, none, left, right,
      ← memProof maxFn vals pos lo mid]
  else
    mkAppOptM ``le_max_of_le_right #[none, none, none, left, right,
      ← memProof maxFn vals pos mid hi]

/-- `Fits w (maxTree vals lo hi)` from the fit of every value. -/
private partial def fitChain (fits : Array Expr) (lo : Nat := 0) (hi : Nat := fits.size) :
    MetaM Expr := do
  if hi ≤ lo + 1 then return fits[lo]!
  let mid := (lo + hi) / 2
  mkAppM ``max_lt #[← fitChain fits lo mid, ← fitChain fits mid hi]

/-- `∀ i, GlueComputable B (fun v => ![f₀ v, …] i) P bound` from the coordinate certificates. -/
private partial def vecCoords (B kE P bound v : Expr) (vals proofs : Array Expr) (j : Nat) :
    MetaM Expr := do
  let l := vals.size
  withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit (l - j))) fun i => do
    let f ← mkLambdaFVars #[v] vals[j]!
    if j + 1 == l then
      return ← mkLambdaFVars #[i] (← mkAppOptM ``GlueComputable.vec_single
        #[B, kE, P, bound, f, proofs[j]!, i])
    let g ← mkLambdaFVars #[v] (← vecOf (vals.toList.drop (j + 1)))
    let tail ← vecCoords B kE P bound v vals proofs (j + 1)
    mkLambdaFVars #[i] (← mkAppOptM ``GlueComputable.vec_cons
      #[B, kE, P, bound, f, mkNatLit (l - j - 1), g, proofs[j]!, tail, i])

/-- Prove `∀ v, P v → op.evalExact (a v) (b v) = some (op.eval (a v) (b v))` for a simulated
exact-basis binary operation from its optional definedness hypothesis. -/
private def exactBinValid (op : GOp) (v domTy aVal bVal val : Expr) (dom : Option Nat)
    (hd : Nat → MetaM Expr) : MetaM Expr := do
  let nat := mkConst ``Nat
  let optNat := mkApp (mkConst ``Option [Level.zero]) nat
  let someVal := mkApp2 (mkConst ``Option.some [Level.zero]) nat val
  let noneVal := mkApp (mkConst ``Option.none [Level.zero]) nat
  let lhs := mkApp3 (mkConst ``BinOp.evalExact) (mkConst op.binOp) aVal bVal
  let fromIte (rule : Name) (c : Expr) (di : Nat) (t e : Expr) : MetaM Expr := do
    let hdom ← hd di
    withLocalDeclD `hv domTy fun hv => do
      let pf ← if ← withNewMCtxDepth (isDefEq lhs someVal) then
          mkEqRefl someVal
        else
          let dec ← mkFreshExprMVar (mkApp (mkConst ``Decidable) c)
          let pf := mkAppN (mkConst rule [Level.one]) #[c, dec, hdom.beta #[v, hv], optNat, t, e]
          unless ← isDefEq (← inferType pf) (← mkEq lhs someVal) do
            throwError "realize: cannot align `BinOp.evalExact` for `{op.binOp}`"
          if (← instantiateMVars dec).isMVar then
            throwError "realize: unresolved `Decidable` instance for `{op.binOp}`"
          instantiateMVars pf
      mkLambdaFVars #[v, hv] pf
  match op, dom with
  | .sub, some di => fromIte ``ite_eq_left (← mkAppM ``LE.le #[bVal, aVal]) di someVal noneVal
  | .div, some di | .mod, some di =>
    fromIte ``ite_eq_right (← mkEq bVal (mkNatLit 0)) di noneVal someVal
  | _, _ =>
    withLocalDeclD `hv domTy fun hv => do
      mkLambdaFVars #[v, hv] (← mkEqRefl someVal)

/-- The `GlueComputable` certificate of a node, one closure rule per form. -/
private partial def glueProof (mode? : Option ArithMode) (B kE P domTy bound v : Expr) (k : Nat)
    (hb : Nat → MetaM Expr) (hd : Nat → MetaM Expr) : ANode → MetaM Expr
  | .reg idx _ i => do
    mkAppOptM ``GlueComputable.proj #[B, kE, P, bound, ← finLit k i, ← hb idx]
  | .const idx c _ => do
    mkAppOptM ``GlueComputable.const #[B, kE, P, bound, c, ← hb idx]
  | .bin idx val op dom a b => do
    let ga ← glueProof mode? B kE P domTy bound v k hb hd a
    let gb ← glueProof mode? B kE P domTy bound v k hb hd b
    match mode? with
    | some .exact | some .standard =>
      let exact := mode?.any ArithMode.isExact
      match dom with
      | some di => mkAppM (op.rule exact) #[ga, gb, ← hd di, ← hb idx]
      | none => mkAppM (op.rule exact) #[ga, gb, ← hb idx]
    | some (.simStandard φ) =>
      let pf ← mkAppM ``GlueComputable.bin_standard_of_simulates
        #[φ, ga, gb, mkConst op.binOp, ← hb idx]
      mkExpectedTypeHint pf (← mkAppM ``GlueComputable #[B, ← mkLambdaFVars #[v] val, P, bound])
    | some (.simExact φ) =>
      let hv ← exactBinValid op v domTy a.val b.val val dom hd
      let pf ← mkAppM ``GlueComputable.bin_exact_of_simulates
        #[φ, ga, gb, mkConst op.binOp, hv, ← hb idx]
      mkExpectedTypeHint pf (← mkAppM ``GlueComputable #[B, ← mkLambdaFVars #[v] val, P, bound])
    | none => throwError "realize: internal error, missing arithmetic basis mode"
  | .call idx _ dom proof _ args => do
    let proofs ← args.mapM (glueProof mode? B kE P domTy bound v k hb hd)
    let coords ← vecCoords B kE P bound v (args.map (·.val)) proofs 0
    mkAppM ``GlueComputable.comp_many #[proof, coords, ← hd dom, ← hb idx]

/-- Replace the maximal non-constructor subterms of `e` by local variables, then continue with
the skeleton and the pairs (variable, replaced subterm). -/
private partial def withSkeleton {β : Type} (e : Expr) (acc : Array (Expr × Expr))
    (k : Expr → Array (Expr × Expr) → MetaM β) : MetaM β := do
  let e' ← whnfR e
  if let .const c _ := e'.getAppFn then
    if let some (.ctorInfo info) := (← getEnv).find? c then
      if info.induct != ``Nat then
        let args := e'.getAppArgs
        let rec go (j : Nat) (newArgs : Array Expr) (acc : Array (Expr × Expr)) : MetaM β :=
          if h : j < args.size then
            if j < info.numParams then go (j + 1) (newArgs.push args[j]) acc
            else withSkeleton args[j] acc fun a' acc' => go (j + 1) (newArgs.push a') acc'
          else k (mkAppN e'.getAppFn newArgs) acc
        return ← go 0 #[] acc
  withLocalDeclD `z (← inferType e) fun z => k z (acc.push (z, e))

/-- The coordinates of `enc a` in the client's terms. Constructor applications are kept as a
skeleton so that the encoding reduces without unfolding the client's arithmetic. -/
private def coordinates (enc a : Expr) (l : Nat) : MetaM (Array Expr) :=
  withSkeleton a #[] fun skel holes => do
    let cs ← encodingAtoms enc skel l
    return cs.map fun c => c.replaceFVars (holes.map (·.1)) (holes.map (·.2))

/-- Certify `pure a` with the result encoding `out`, for the environment variable `d`. -/
def realizePure (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr) (a out : Expr) :
    TermElabM Out := do
  let l ← encodingWidth out
  let coordsU ← coordinates out a l
  let gnodes ← coordsU.mapM fun c => liftMetaM (analyze ctx.basis atoms d c ctx.sims)
  let mode? : Option ArithMode :=
    if ctx.exact then some .exact
    else if ctx.standard then some .standard
    else match ctx.standardSim?, ctx.exactSim? with
      | some ψ, _ => some (.simStandard ψ)
      | none, some φ => some (.simExact φ)
      | none, none => none
  unless mode?.isSome || !gnodes.any GNode.hasBin do
    throwError "realize: word arithmetic is certified in the exact and standard bases \
      (or via a `Basis.exact.Simulates` / `Basis.standard.Simulates` witness); the \
      goal's basis is{indentExpr ctx.basis}"
  let useExact := mode?.any ArithMode.isExact
  let k := env.k
  let kE := mkNatLit k
  let B := ctx.basis
  let nat := mkConst ``Nat
  let finK := mkApp (mkConst ``Fin) kE
  let finL := mkApp (mkConst ``Fin) (mkNatLit l)
  let maxFn ← natMax
  withLocalDeclD `v (← mkArrow finK nat) fun v => do
    let (anodes, st) ← (gnodes.mapM (annotate useExact k v)).run {}
    let uvals := gnodes.foldl (fun acc g => userVals g acc) #[]
    let domTy := conj st.domV.toList
    let P ← mkLambdaFVars #[v] domTy
    let bound ← mkLambdaFVars #[v]
      (if st.vals.isEmpty then mkNatLit 0 else maxChain maxFn st.vals)
    let hb (idx : Nat) : MetaM Expr := withLocalDeclD `hv domTy fun hv => do
      mkLambdaFVars #[v, hv] (← memProof maxFn st.vals idx)
    let hd (di : Nat) : MetaM Expr := withLocalDeclD `hv domTy fun hv => do
      mkLambdaFVars #[v, hv] (← conjunct hv st.domV.size di)
    let proofs ← anodes.mapM fun n => liftMetaM (glueProof mode? B kE P domTy bound v k hb hd n)
    let vals := anodes.map (·.val)
    let gfun ← withLocalDeclD `i finL fun i => do
      mkLambdaFVars #[i, v] (mkApp (← vecOf vals.toList) i)
    let hcoord ← if l == 0 then
        withLocalDeclD `i finL fun i => do
          let ty ← mkAppM ``GlueComputable #[B, mkApp gfun i, P, bound]
          mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[ty, i])
      else vecCoords B kE P bound v vals proofs 0
    withLocalDeclD `w nat fun w => do
      let needIdx := anodes.foldl (fun acc n => needNodes useExact n false acc) #[]
      let needV ← needIdx.mapM fun i => mkAppM ``Fits #[w, st.vals[i]!]
      let needU ← needIdx.mapM fun i => mkAppM ``Fits #[w, uvals[i]!]
      let needTy := conj needV.toList
      let need ← mkLambdaFVars #[w, v] needTy
      let hregsTy ← withLocalDeclD `i finK fun i => do
        mkForallFVars #[i] (← mkAppM ``Fits #[w, mkApp v i])
      let hneed ← withLocalDeclD `hregs hregsTy fun hregs =>
        withLocalDeclD `hP domTy fun hP => withLocalDeclD `hn needTy fun hn => do
          let fits ← if st.vals.isEmpty then pure #[← mkAppM ``fits_zero #[w]] else do
            let (_, fits) ← (anodes.forM fun n => discard <|
              fitProofs useExact k w hregs hP hn st.domV.size needIdx n none).run
                (Array.replicate st.vals.size default)
            pure fits
          mkLambdaFVars #[w, v, hregs, hP, hn] (← fitChain fits)
      let f ← mkLambdaFVars #[d] a
      let resTy ← withLocalDeclD `d env.ty fun d' => withLocalDeclD `i finL fun i => do
        let lhs := mkApp (← mkAppM ``DFunLike.coe #[out, f.beta #[d']]) i
        let rhs := mkApp2 gfun i (← mkAppM ``DFunLike.coe #[env.input, d'])
        mkForallFVars #[d', i] (← mkEq lhs rhs)
      let hresult ← proveResult resTy l
      let proof ← mkAppM ctx.comb.pure0
        #[env.input, out, f, gfun, need, hresult, hcoord, hneed]
      let safe ← withLocalDeclD `s (mkConst ``Memory.State) fun s =>
        mkLambdaFVars #[w, d, s] (mkAnd (conj st.domU.toList) (conj needU.toList))
      return { proof, output := out, safe, work := ← zeroWork env.ty }

end Cslib.Tactic.Realize

end
