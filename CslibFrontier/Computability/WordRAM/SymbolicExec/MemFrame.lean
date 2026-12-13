/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import Mathlib.Data.Set.Function
public meta import Lean.Elab.Tactic.Omega

/-!
# Memory facts across calls

A proof about a word-RAM program carries memory invariants and cell values across calls: each
subprogram specification gives a result state `y` together with either a whole-memory equation
`y.mem = x.mem`, a *frame* `∀ a, P₁ a → … → y.mem a = x.mem a`, a `Set.EqOn y.mem x.mem R`, a
`Modifies writes x.mem y.mem`, or a store-free execution `Exec w c x y n` / `ExecWithin w c x y T`.
Writing frame chains by hand repeats arithmetic disjointness proofs (`by wram_omega`) and manual
`.trans` pipelines across intermediate states.

This file provides `Code.StoreFree` (kernel-decidable store-freeness giving `Exec.mem_eq` and
`ExecWithin.mem_eq`) and `mem_frame`, the memory-framing twin of `regs_frame`
(`CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean`).

## Main definitions

* `Cslib.WordRAM.Op.StoreFree`, `Cslib.WordRAM.Code.StoreFree`: decidable predicates stating that
  an instruction or structured program contains no `Op.store`.
* `mem_frame`: the tactic proving whole-memory equations `z.mem = x.mem`, pointwise reads
  `z.mem a = v` / `z.mem a = x.mem a`, quantified frames `∀ a, P a → z.mem a = x.mem a`,
  `Set.EqOn`, `Modifies`, conjunctions, and `Prop`-valued structures (plus user-selected unfolded
  `Prop` definitions via `mem_frame [TableRep, ...]`).

## Main results

* `Cslib.WordRAM.Exec.mem_eq`, `Cslib.WordRAM.ExecWithin.mem_eq`: executions of store-free
  programs preserve memory identically.
* `Cslib.WordRAM.Op.storeFree_rename`, `Cslib.WordRAM.Code.storeFree_rename`: register renaming
  preserves store-freeness.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r r' : ℕ}

/-! ## Store-free programs -/

/-- Whether a data instruction does not write to memory (is not `Op.store`). -/
def Op.StoreFree : Op B r → Prop
  | .store _ _ => False
  | _ => True

/-- Decidability of whether a data instruction is store-free. -/
instance Op.decidableStoreFree : (o : Op B r) → Decidable o.StoreFree
  | .const _ _ | .copy _ _ | .alu _ _ _ | .load _ _ => isTrue trivial
  | .store _ _ => isFalse id

/-- A binary operation instruction is store-free. -/
@[simp]
theorem Op.storeFree_bin (f : BinOp) (d i j : Fin r) : (Op.bin f d i j).StoreFree := trivial

/-- Reading the word width is store-free. -/
@[simp]
theorem Op.storeFree_width (d : Fin r) : (Op.width d).StoreFree := trivial

/-- An exact binary operation instruction is store-free. -/
@[simp]
theorem Op.storeFree_exactBin (f : BinOp) (d i j : Fin r) : (Op.exactBin f d i j).StoreFree :=
  trivial

/-- Reading the word width over `Basis.exact` is store-free. -/
@[simp]
theorem Op.storeFree_exactWidth (d : Fin r) : (Op.exactWidth d).StoreFree := trivial

/-- Register renaming preserves store-freeness of a data instruction. -/
@[simp]
theorem Op.storeFree_rename (f : Fin r → Fin r') (o : Op B r) :
    (o.rename f).StoreFree ↔ o.StoreFree := by
  cases o <;> rfl

/-- A structured program is *store-free* when no instruction inside it is `Op.store`. -/
def Code.StoreFree : Code B r → Prop
  | .op o => o.StoreFree
  | .seq c₁ c₂ => c₁.StoreFree ∧ c₂.StoreFree
  | .branch _ pos neg => pos.StoreFree ∧ neg.StoreFree
  | .loop _ body | .loopUntil _ body => body.StoreFree
  | .skip | .rand _ _ => True

/-- Decidability of whether a structured program is store-free. -/
instance Code.decidableStoreFree : (c : Code B r) → Decidable c.StoreFree
  | .op o => o.decidableStoreFree
  | .seq c₁ c₂ =>
    have := c₁.decidableStoreFree
    have := c₂.decidableStoreFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .branch _ pos neg =>
    have := pos.decidableStoreFree
    have := neg.decidableStoreFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => body.decidableStoreFree
  | .skip | .rand _ _ => isTrue trivial

/-- Register renaming preserves store-freeness of a structured program. -/
@[simp]
theorem Code.storeFree_rename (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).StoreFree ↔ c.StoreFree := by
  induction c with
  | op o => exact Op.storeFree_rename f o
  | seq _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | branch _ _ _ ihp ihn => exact and_congr ihp ihn
  | loop _ _ ih | loopUntil _ _ ih => exact ih
  | skip | rand _ _ => rfl

/-- A renamed store-free program is store-free. -/
theorem Code.StoreFree.rename {f : Fin r → Fin r'} {c : Code B r} (h : c.StoreFree) :
    (c.rename f).StoreFree :=
  (Code.storeFree_rename f c).2 h

private theorem Op.mem_eq {w : ℕ} {o : Op B r} {x y : Data r} (ho : o.StoreFree)
    (h : o.eval w x = some y) : y.mem = x.mem := by
  cases o with
  | const =>
    obtain ⟨-, rfl⟩ := Data.put_eq_some.1 h
    rfl
  | copy | load => cases h; rfl
  | alu =>
    obtain ⟨_, -, -, rfl⟩ := Op.eval_alu_eq_some.1 h
    rfl
  | store => exact ho.elim

/-- **Memory preservation.** A store-free structured program leaves memory unchanged. -/
theorem Exec.mem_eq {w : ℕ} {c : Code B r} {x y : Data r} {n : ℕ}
    (h : Exec w c x y n) (hc : c.StoreFree) : y.mem = x.mem := by
  induction h with
  | op ho => exact Op.mem_eq hc ho
  | seq _ _ ih₁ ih₂ => exact (ih₂ hc.2).trans (ih₁ hc.1)
  | branch_pos _ _ ih => exact ih hc.1
  | branch_neg _ _ ih => exact ih hc.2
  | skip | loop_exit _ | loopUntil_exit _ => rfl
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl => exact (ihl hc).trans (ihb hc)

/-- Any store-free structured program leaves memory unchanged across a bounded execution. -/
theorem ExecWithin.mem_eq {w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) (hc : c.StoreFree) : y.mem = x.mem :=
  let ⟨_, _, he⟩ := h
  Exec.mem_eq he hc

end Cslib.WordRAM

end

public section

namespace Cslib.WordRAM

namespace MemFrame

open Lean Meta Elab Tactic

/-- A memory map (`ℕ → ℕ`) equality `m₁ = m₂`. -/
private meta structure WholeEq where
  /-- The proof of `lhs = rhs`. -/
  proof : Expr
  /-- The target memory map `rhs`. -/
  rhs : Expr
  /-- Whether this edge is oriented in its hypothesis direction (`false` means reversed `.symm`). -/
  forward : Bool
  /-- How error messages name the equality. -/
  name : MessageData

/-- A pointwise memory frame: `∀ xs, m' a = m a`, or a `Set.EqOn` / `Modifies` frame. -/
private meta structure Frame where
  /-- The proof term of the frame. -/
  proof : Expr
  /-- The type of `proof`, of the form `∀ xs, m' pat = m pat`. -/
  type : Expr
  /-- How error messages name the frame. -/
  name : MessageData
  /-- Target memory map `m` when the frame has simple shape `m' pat = m pat`. -/
  targetMem? : Option Expr := none

/-- An execution hypothesis `he : J ...` providing a lazy whole-memory frame via `J.mem_eq`. -/
private meta structure ExecFrame where
  /-- The proof function `hc ↦ J.mem_eq he hc` (or direct proof if no premise). -/
  proof : Expr
  /-- Its type, e.g. `c.StoreFree → y.mem = x.mem` or `y.mem = x.mem`. -/
  type : Expr
  /-- How error messages name the frame. -/
  name : MessageData
  /-- Target memory map `x.mem` when statically known. -/
  targetMem? : Option Expr := none

/-- A concrete cell equation `m a = v`. -/
private meta structure CellVal where
  /-- The address `a : ℕ`. -/
  addr : Expr
  /-- The value `v : ℕ`. -/
  val : Expr
  /-- The proof of `m addr = val`. -/
  proof : Expr
  /-- How error messages name the fact. -/
  name : MessageData

/-- A universally quantified slice value equation `∀ xs, m addrExpr = valExpr`. -/
private meta structure SliceVal where
  /-- The proof term. -/
  proof : Expr
  /-- Its type `∀ xs, m addrExpr = valExpr`. -/
  type : Expr
  /-- How error messages name the fact. -/
  name : MessageData

/-- Collected memory facts in a local context. -/
private meta structure Facts where
  /-- Whole-memory equalities `m' = m`, keyed by canonical `m'`. -/
  wholeEqs : Std.HashMap Expr (Array WholeEq) := {}
  /-- Lazy execution-based whole-memory frames (`J.mem_eq`), keyed by canonical `y.mem`. -/
  execFrames : Std.HashMap Expr (Array ExecFrame) := {}
  /-- Pointwise frames `∀ xs, m' pat = m pat`, keyed by canonical `m'`. -/
  frames : Std.HashMap Expr (Array Frame) := {}
  /-- Polymorphic / parametric frames from user hints `mem_frame [...]`. -/
  patternFrames : Array Frame := #[]
  /-- Concrete cell values `m a = v`, keyed by canonical `m`. -/
  cellVals : Std.HashMap Expr (Array CellVal) := {}
  /-- Quantified slice value equations `∀ xs, m addrExpr = valExpr`, keyed by canonical `m`. -/
  sliceVals : Std.HashMap Expr (Array SliceVal) := {}
  /-- All bare memory maps (`ℕ → ℕ`) that appear in collected facts. -/
  knownMems : Std.HashSet Expr := {}
  /-- Constant names to unfold during fact/goal decomposition and state stepping. -/
  unfoldDefs : NameSet := {}
  /-- Extra hint proof expressions (used when discharging arithmetic bounds). -/
  arithHints : Array Expr := #[]

/-- Mutable caches scoped to a single local context (per subgoal). -/
private meta structure Cache where
  /-- Cached `discharge` results: `p ↦ some proof` or `none` (failed). -/
  disch : Std.HashMap Expr (Option Expr) := {}
  /-- Cached `proveStoreFree?` results for code terms `c`. -/
  storeFree : Std.HashMap Expr (Option Expr) := {}
  /-- Lazily computed arithmetic note proofs extracted from the current local context
  (e.g. `a ∉ b.footprint` → `¬(b.base ≤ a ∧ a < b.base + b.length)`). -/
  derivedArith? : Option (Array Expr) := none
  /-- Reads/memories where search could not advance, for diagnostics. -/
  stuck : Array (Expr × Array (MessageData × Expr)) := #[]

/-- Rethrow fatal exceptions (`interrupt`, `maxHeartbeats`, `maxRecDepth`) instead of swallowing
them in speculative backtracking paths. -/
private meta def rethrowFatal (ex : Exception) : MetaM Unit := do
  if ex.isInterrupt || ex.isRuntime then
    throw ex

/-- Run a speculative `MetaM` action, restoring state on failure while always rethrowing
`interrupt`, `maxHeartbeats`, and `maxRecDepth`. -/
private meta def tryMeta? {α : Type} (x : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  try
    return some (← x)
  catch ex =>
    rethrowFatal ex
    saved.restore
    return none

/-- Whether every free variable in `e` belongs to `lctx`. -/
private meta def fvarsIn (lctx : LocalContext) (e : Expr) : Bool :=
  !e.hasFVar ||
    (e.find? fun t => match t with | .fvar fv => !lctx.contains fv | _ => false).isNone

/-- Whether every constant referenced by `e` is still present in `env` (guarding cached proof
terms against rolled-back `mkAuxLemma` / `mkAuxTheorem` constants). -/
private meta def constsInEnv (env : Environment) (e : Expr) : Bool :=
  (e.find? fun t => match t with | .const n _ => !env.contains n | _ => false).isNone

/-- Direct `mkAppN` builders for common `ℕ` / `Prop` / `Block` expressions, avoiding
`Meta.appBuilder` (`mkAppM`) and typeclass synthesis on hot paths. -/
private meta def mkNatLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat) a b

private meta def mkNatLt (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b

private meta def mkNatAdd (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkConst ``Nat) (mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) a b

private meta def mkNatNe (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Ne [.succ .zero]) (mkConst ``Nat) a b

private meta def mkNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b

private meta def mkAnd (p q : Expr) : Expr :=
  mkApp2 (mkConst ``And) p q

private meta def mkAndIntro (p q hp hq : Expr) : Expr :=
  mkApp4 (mkConst ``And.intro) p q hp hq

private meta def mkBlockBase (b : Expr) : Expr :=
  mkApp (mkConst ``Block.base) b

private meta def mkBlockLen (b : Expr) : Expr :=
  mkApp (mkConst ``Block.length) b

private meta def mkBlockMemFootprint (b a : Expr) : Expr :=
  mkApp2 (mkConst ``Block.mem_footprint) b a

private meta def mkNatIcoProp (lo hi a : Expr) : Expr :=
  mkAnd (mkNatLe lo a) (mkNatLt a hi)

/-- Known non-memory head constants that cannot be `ℕ → ℕ` or yield memory facts directly. -/
private meta def isNonMemScanHead (ty : Expr) : Bool :=
  match ty.cleanupAnnotations.getAppFn.constName? with
  | some n =>
    n == ``Nat || n == ``Int || n == ``Bool || n == ``Fin || n == ``Data ||
    n == ``Cslib.Program.Code || n == ``Basis || n == ``List || n == ``Array ||
    n == ``Option || n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt ||
    n == ``Ne || n == ``Not || n == ``Fits
  | none => false

/-- Whether `ty` is syntactically `ℕ → ℕ` (up to reducible unfolding / metadata). -/
private meta def isMemType (ty : Expr) : MetaM Bool := do
  let ty := ty.cleanupAnnotations
  if let .forallE _ d b _ := ty then
    if !b.hasLooseBVars && d.isConstOf ``Nat && b.isConstOf ``Nat then
      return true
  if isNonMemScanHead ty then return false
  let ty' ← whnfR ty
  if let .forallE _ d b _ := ty' then
    return !b.hasLooseBVars && d.isConstOf ``Nat && b.isConstOf ``Nat
  return false

/-- Normalize `Prod.fst` / `Prod.snd` applications and `.proj` nodes to canonical form,
reducing `(a, b).1 ↦ a` and `(a, b).2 ↦ b`. Every step is definitionally equal (`rfl`). -/
private meta partial def normData (d : Expr) : Expr :=
  let d := d.cleanupAnnotations.headBeta
  if d.isAppOfArity ``Prod.fst 3 then
    let p := d.getArg! 2 |>.cleanupAnnotations.headBeta
    if p.isAppOfArity ``Prod.mk 4 then normData (p.getArg! 2)
    else .proj ``Prod 0 p
  else if d.isAppOfArity ``Prod.snd 3 then
    let p := d.getArg! 2 |>.cleanupAnnotations.headBeta
    if p.isAppOfArity ``Prod.mk 4 then normData (p.getArg! 3)
    else .proj ``Prod 1 p
  else match d with
  | .proj ``Prod 0 p =>
    let p := p.cleanupAnnotations.headBeta
    if p.isAppOfArity ``Prod.mk 4 then normData (p.getArg! 2) else .proj ``Prod 0 p
  | .proj ``Prod 1 p =>
    let p := p.cleanupAnnotations.headBeta
    if p.isAppOfArity ``Prod.mk 4 then normData (p.getArg! 3) else .proj ``Prod 1 p
  | _ => d

/-- Strip `rfl`-equivalent memory wrappers from a memory expression `m : ℕ → ℕ`:
`(x.set i v).mem ↦ x.mem`, `(x.comap f).mem ↦ x.mem`, `(y.extend f x).mem ↦ y.mem`,
`({ regs := ..., mem := mb }).mem ↦ mb`, and normalize `Prod.fst` / `Prod.snd` projections.
Every step is definitionally equal (`rfl`). -/
private meta partial def stripMemWrappers (m : Expr) : Expr :=
  let m := m.cleanupAnnotations.headBeta
  match_expr m with
  | Data.mem r d =>
    let d' := normData d
    match_expr d' with
    | Data.set r' x _ _ => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r' x)
    | Data.comap _ r' _ x => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r' x)
    | Data.extend r₀ _ _ y _ => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r₀ y)
    | Data.mk _ _ mb => stripMemWrappers mb
    | _ => mkApp2 (mkConst ``Data.mem) r d'
  | _ =>
    match m with
    | .proj ``Data 1 d =>
      let d' := normData d
      match_expr d' with
      | Data.set r x _ _ => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r x)
      | Data.comap _ r' _ x => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r' x)
      | Data.extend r₀ _ _ y _ => stripMemWrappers (mkApp2 (mkConst ``Data.mem) r₀ y)
      | Data.mk _ _ mb => stripMemWrappers mb
      | _ => .proj ``Data 1 d'
    | _ => m

/-- Canonical lookup key for a memory expression `m : ℕ → ℕ`. Strips `rfl`-equivalent
wrappers and erases `r` in `Data.mem r d` so `Data.mem rLP x` and `Data.mem 24 x` share one
key (`r` is uniquely fixed by `d`'s type). -/
private meta def memKey (m : Expr) : Expr :=
  let m' := stripMemWrappers m.cleanupAnnotations
  match_expr m' with
  | Data.mem _ d => mkApp2 (mkConst ``Data.mem) (mkRawNatLit 0) d
  | _ =>
    match m' with
    | .proj ``Data 1 d => mkApp2 (mkConst ``Data.mem) (mkRawNatLit 0) d
    | _ => m'

/-- Canonicalize the head of a memory expression `m`, unfolding no `let` bindings yet. -/
private meta def canonMem (m : Expr) : Expr :=
  stripMemWrappers m.cleanupAnnotations

/-- Whether `m` is a `Function.update` on a `ℕ → ℕ` memory map. -/
private meta def isNatUpdate (m : Expr) : Bool :=
  let m := m.cleanupAnnotations
  m.isAppOfArity ``Function.update 6 &&
    (m.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
    match (m.getArg! 1).cleanupAnnotations with
    | .lam _ d b _ => !b.hasLooseBVars && d.cleanupAnnotations.isConstOf ``Nat &&
        b.cleanupAnnotations.isConstOf ``Nat
    | _ => false

/-- Recognize a `Data.mem r s`, `.proj ``Data 1 s`, or `Function.update ...` (`ℕ → ℕ`) term. -/
private meta def isIntrinsicMem (m : Expr) : Bool :=
  let m := m.cleanupAnnotations
  m.isAppOfArity ``Data.mem 2 ||
    (match m with | .proj ``Data 1 _ => true | _ => false) ||
    isNatUpdate m

/-- Whether `m` is recognized as a memory map (`Data.mem`, `Function.update`, or tracked in `F`). -/
private meta def isTrackedMem (F : Facts) (m : Expr) : Bool :=
  let m' := canonMem m
  isIntrinsicMem m' || F.knownMems.contains (memKey m) ||
    F.knownMems.contains m.cleanupAnnotations

/-- Split an explicit/known memory read `e = m a` into `(m, a)`.
When `onlyTracked` is true, `m` must be `Data.mem`, `Function.update`, or in `F.knownMems`. -/
private meta def readMem? (F : Facts) (e : Expr) (onlyTracked : Bool := true) :
    Option (Expr × Expr) := do
  let e := e.cleanupAnnotations
  let .app m a := e | none
  if !onlyTracked || isTrackedMem F m then
    return (m, a)
  else
    none

/-- Step `(x.havoc c v mem).mem = mem` when `SymbolicExec.Havoc` is in the environment. -/
private meta def stepHavocMem? (m : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← getEnv).contains `Cslib.WordRAM.Data.havoc_mem do return none
  let d? : Option Expr := match_expr m.cleanupAnnotations with
    | Data.mem _ d => some d
    | _ => match m.cleanupAnnotations with | .proj ``Data 1 d => some d | _ => none
  let some d := d? | return none
  let d := d.cleanupAnnotations
  unless d.isAppOfArity `Cslib.WordRAM.Data.havoc 6 do return none
  let args := d.getAppArgs
  let pf := mkAppN (mkConst `Cslib.WordRAM.Data.havoc_mem)
    #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!]
  return some (args[5]!, pf)

/-- Unfold a single application of `name` at the head of `e` when `name` is transparent. -/
private meta def unfoldHeadDef? (names : NameSet) (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  unless names.contains n do return none
  let info ← getConstInfo n
  unless info.hasValue && info.levelParams.length == us.length do return none
  let val ← instantiateValueLevelParams info us
  return some (val.betaRev e.getAppRevArgs (useZeta := true))

/-- Repeatedly unfold transparent constants from `names` at the head of `e` (bounded). -/
private meta def unfoldHeadDefs (names : NameSet) (e : Expr) (fuel : ℕ := 4) : MetaM Expr := do
  if names.isEmpty then return e
  let mut cur := e.cleanupAnnotations
  for _ in [:fuel] do
    let some nxt ← unfoldHeadDef? names cur | break
    cur := nxt.cleanupAnnotations.headBeta
  return cur

/-- Head-reduce `let` expressions (replacing `let x := v; body` with `body[v/x]`). -/
private meta partial def headZeta (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => headZeta (b.instantiate1 v)
  | e => e

/-- Unfold a `Data.mem r s` (or `.proj ``Data 1 s`) whose `s` is either a `let`-bound `fvar`,
a `unfoldDefs` def, or a reducible expression. -/
private meta def stepStateDef? (unfoldDefs : NameSet) (m : Expr) : MetaM (Option Expr) := do
  let m := m.cleanupAnnotations
  if m.isFVar then
    if let some val ← m.fvarId!.getValue? then
      return some (← instantiateMVars val)
  if let some m' ← unfoldHeadDef? unfoldDefs m then
    return some m'
  let (mkWrap, d) : (Expr → Expr) × Expr ← match_expr m with
    | Data.mem r d => pure (fun d' => mkApp2 (mkConst ``Data.mem) r d', d)
    | _ => match m with
      | .proj ``Data 1 d => pure (fun d' => .proj ``Data 1 d', d)
      | _ => return none
  let d := d.cleanupAnnotations
  if let .fvar fv := d then
    if let some val ← fv.getValue? then
      return some (mkWrap (← instantiateMVars val))
  if let some d' ← unfoldHeadDef? unfoldDefs d then
    return some (mkWrap d')
  let d' ← whnfR d
  if d' != d then
    return some (mkWrap d')
  return none

/-- Sound structural pre-check for an unconditional `Op.store` inside a `Code` term (unwrapping
only `Code.{op,seq,branch,loop,loopUntil}`, `Code.rename`, `Sum.inl`, `Op.rename`, and zero-arg
transparent defs — never descending into conditional `if`/`match` branches). -/
private meta partial def opIsStore (o : Expr) (fuel : ℕ := 16) : Bool :=
  if fuel == 0 then false else
  let o := o.cleanupAnnotations
  if o.isAppOf ``Op.store then true
  else if o.isAppOfArity ``Sum.inl 3 then opIsStore (o.getArg! 2) (fuel - 1)
  else if o.isAppOfArity ``Op.rename 5 then opIsStore (o.getArg! 4) (fuel - 1)
  else false

/-- Fast sound structural pre-check for `Op.store` inside a closed or concrete `Code` term,
avoiding synchronous kernel rejection and rollback when a program provably writes to memory. -/
private meta partial def quickHasStore? (env : Environment) (c : Expr) (fuel : ℕ := 256) : Bool :=
  if fuel == 0 then false else
  let c := c.cleanupAnnotations
  if c.isAppOfArity ``Cslib.Program.Code.op 3 || c.isAppOfArity ``Code.op 3 then
    opIsStore (c.getArg! 2)
  else if c.isAppOfArity ``Cslib.Program.Code.seq 4 || c.isAppOfArity ``Code.seq 4 then
    quickHasStore? env (c.getArg! 2) (fuel - 1) || quickHasStore? env (c.getArg! 3) (fuel - 1)
  else if c.isAppOfArity ``Cslib.Program.Code.branch 5 || c.isAppOfArity ``Code.branch 5 then
    quickHasStore? env (c.getArg! 3) (fuel - 1) || quickHasStore? env (c.getArg! 4) (fuel - 1)
  else if c.isAppOfArity ``Cslib.Program.Code.loop 4 || c.isAppOfArity ``Code.loop 4 ||
      c.isAppOfArity ``Cslib.Program.Code.loopUntil 4 || c.isAppOfArity ``Code.loopUntil 4 then
    quickHasStore? env (c.getArg! 3) (fuel - 1)
  else if c.isAppOfArity ``Code.rename 5 then
    quickHasStore? env (c.getArg! 4) (fuel - 1)
  else if let .const n [] := c then
    match env.find? n with
    | some (.defnInfo info) => quickHasStore? env info.value (fuel - 1)
    | _ => false
  else
    false

/-- Prove a closed `Code.StoreFree c` directly in the kernel using `Code.decidableStoreFree`,
avoiding `synthInstance?`. On kernel rejection, restores the environment so no axiom leaks. -/
private meta def decideStoreFreeKernel? (B r c goal : Expr) : MetaM (Option Expr) := do
  if goal.hasFVar || goal.hasMVar || goal.hasLevelParam then return none
  let inst := mkApp3 (mkConst ``Code.decidableStoreFree) B r c
  let pf := mkApp3 (mkConst ``of_decide_eq_true) goal inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  tryMeta? do
    return mkConst (← withOptions (Elab.async.set · false) <| mkAuxLemma [] goal pf)

/-- Structurally prove `Op.StoreFree o`, unfolding transparent definitions around `o`. -/
private meta partial def proveOpStoreFree? (o : Expr) : MetaM (Option Expr) := do
  let o' ← withAtLeastTransparency .default <| whnf o
  match o'.getAppFn.constName? with
  | some ``Op.const | some ``Op.copy | some ``Op.alu | some ``Op.load =>
    return some (mkConst ``True.intro)
  | some ``Op.rename =>
    let args := o'.getAppArgs
    if args.size == 5 then
      let inner := args[4]!
      if let some h ← proveOpStoreFree? inner then
        let tgt ← mkAppM ``Op.StoreFree #[o]
        return some (← mkExpectedTypeHint h tgt)
    return none
  | some ``Op.store => return none
  | _ =>
    WP.Exec.assumption? (← mkAppM ``Op.StoreFree #[o])

/-- Prove `Code.StoreFree c`: first fast structural store rejection and direct kernel decision if
`c` is closed, otherwise structural recursion handling parameterized programs (`const d k`,
`Code.rename`, `seq`, `branch`, `loop`, `rand`), and falling back to an assumption. -/
private meta partial def proveStoreFree? (c : Expr) : MetaM (Option Expr) := do
  let c ← instantiateMVars c
  let goal ← mkAppM ``Code.StoreFree #[c]
  if let some h ← WP.Exec.assumption? goal then return some h
  if quickHasStore? (← getEnv) c then return none
  if !c.hasFVar && !c.hasMVar && !c.hasLevelParam then
    if goal.isAppOfArity ``Code.StoreFree 3 then
      if let some h ← decideStoreFreeKernel? (goal.getArg! 0) (goal.getArg! 1) c goal then
        return some h
    return none
  let c' ← if c.isAppOf ``Code.rename then pure c else whnfD c
  match_expr c' with
  | Cslib.Program.Code.skip _ _ => return some (← mkExpectedTypeHint (mkConst ``True.intro) goal)
  | Cslib.Program.Code.op _ _ primitive =>
    let primitive ← whnfD primitive
    if primitive.isAppOfArity ``Sum.inr 3 then
      return some (← mkExpectedTypeHint (mkConst ``True.intro) goal)
    let some o ← WP.Exec.dataOp? primitive | return none
    let some h ← proveOpStoreFree? o | return none
    return some (← mkExpectedTypeHint h goal)
  | Cslib.Program.Code.seq _ _ c₁ c₂ =>
    let some h₁ ← proveStoreFree? c₁ | return none
    let some h₂ ← proveStoreFree? c₂ | return none
    let pf ← mkAppM ``And.intro #[h₁, h₂]
    return some (← mkExpectedTypeHint pf goal)
  | Cslib.Program.Code.branch _ _ _ pos neg =>
    let some h₁ ← proveStoreFree? pos | return none
    let some h₂ ← proveStoreFree? neg | return none
    let pf ← mkAppM ``And.intro #[h₁, h₂]
    return some (← mkExpectedTypeHint pf goal)
  | Cslib.Program.Code.loop _ _ _ body =>
    let some h ← proveStoreFree? body | return none
    return some (← mkExpectedTypeHint h goal)
  | Cslib.Program.Code.loopUntil _ _ _ body =>
    let some h ← proveStoreFree? body | return none
    return some (← mkExpectedTypeHint h goal)
  | Code.rename _ _ _ f body =>
    let some h ← proveStoreFree? body | return none
    let pf ← mkAppOptM ``Code.StoreFree.rename #[none, none, none, some f, some body, some h]
    return some (← mkExpectedTypeHint pf goal)
  | _ => return none

/-- Cached wrapper around `proveStoreFree?`. -/
private meta def proveStoreFreeCached? (cache : IO.Ref Cache) (c : Expr) :
    MetaM (Option Expr) := do
  let c ← instantiateMVars c
  if let some r := (← cache.get).storeFree[c]? then
    match r with
    | some pf =>
      if constsInEnv (← getEnv) pf then
        return some pf
    | none => return none
  let r ← proveStoreFree? c
  cache.modify fun st => { st with storeFree := st.storeFree.insert c r }
  return r

/-- Split a `Finset` / `Set` union expression (`Union.union` or `Max.max`). -/
private meta def unionParts? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Union.union 4 || e.isAppOfArity ``Max.max 4 then
    some (e.getArg! 2, e.getArg! 3)
  else none

/-- Whether `(α, inst)` is `Nat` with its canonical `Preorder` instance. -/
private meta def isCanonicalNatPreorder (α inst : Expr) : MetaM Bool := do
  unless α.cleanupAnnotations.isConstOf ``Nat do return false
  let inst := inst.cleanupAnnotations
  if inst.isConstOf `Nat.instPreorder then return true
  if (← getEnv).contains `Nat.instPreorder then
    isDefEq inst (mkConst `Nat.instPreorder)
  else
    return false

/-- Whether `memInst` is the canonical `Set.instMembership` instance for `Set ℕ`. -/
private meta def isCanonicalNatSetMem (memInst : Expr) : MetaM Bool := do
  let m := memInst.cleanupAnnotations
  if m.isAppOfArity ``Set.instMembership 1 &&
      (m.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    return true
  isDefEq m (mkApp (mkConst ``Set.instMembership [.zero]) (mkConst ``Nat))

/-- Canonical `Membership ℕ (Finset ℕ)` instance expression. -/
private meta def canonicalNatFinsetMemExpr : Expr :=
  let nat := mkConst ``Nat
  let finsetNat := mkApp (mkConst ``Finset [.zero]) nat
  mkApp3 (mkConst ``SetLike.instMembership [.zero, .zero]) finsetNat nat
    (mkApp (mkConst ``Finset.instSetLike [.zero]) nat)

/-- Whether `memInst` is the canonical `Membership ℕ (Finset ℕ)` instance. -/
private meta def isCanonicalNatFinsetMem (memInst : Expr) : MetaM Bool := do
  let m := memInst.cleanupAnnotations
  if m == canonicalNatFinsetMemExpr then return true
  withTransparency .instances (isDefEq m canonicalNatFinsetMemExpr)

/-- Match `Finset.Ico lo hi` over `ℕ` with canonical `Preorder ℕ` (unfolding local `let`
bindings) without requiring `Finset.Ico` to be imported here, returning
`(preInst, lfoInst, lo, hi)`. -/
private meta def finsetIcoNat? (s : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let mut s := s.cleanupAnnotations
  if let .fvar fv := s then
    if let some val ← fv.getValue? then
      s := (← instantiateMVars val).cleanupAnnotations
  if s.isAppOfArity `Finset.Ico 5 then
    let preInst := s.getArg! 1
    if ← isCanonicalNatPreorder (s.getArg! 0) preInst then
      return some (preInst, s.getArg! 2, s.getArg! 3, s.getArg! 4)
  return none

/-- Build `Finset.mem_Ico` over `ℕ` using the interval's own `Preorder`/`LocallyFiniteOrder`
instances when `Finset.mem_Ico` is in the environment. -/
private meta def mkFinsetMemIco? (preInst lfoInst lo hi a : Expr) : MetaM (Option Expr) := do
  unless (← getEnv).contains `Finset.mem_Ico do return none
  return some (mkAppN (mkConst `Finset.mem_Ico [.zero])
    #[mkConst ``Nat, preInst, lfoInst, lo, hi, a])

/-- Instantiate an `Iff` theorem `lem` against `lhs ↔ rhs`, synthesizing any typeclass binders. -/
private meta def mkIffByConst (lem : Name) (lhs rhs : Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels lem
  let (xs, _, concl) ← forallMetaTelescope (← inferType c)
  let expected := mkApp2 (mkConst ``Iff) lhs rhs
  unless ← isDefEq concl expected do
    throwError "MemFrame: `{lem}` did not match `{expected}`"
  for x in xs do
    let x' ← instantiateMVars x
    if x'.isMVar then
      let xty ← instantiateMVars (← inferType x')
      if (← isClass? xty).isSome then
        x'.mvarId!.assign (← synthInstance xty)
  instantiateMVars (mkAppN c xs)

/-- Recursively unpack arithmetic consequences from `h : a ∉ F` (`Block.footprint`, `Finset.Ico`,
`∪`, `{b}`) using Mathlib / `Heap` `Iff` lemmas directly. -/
private meta partial def unpackNotMem (h inner : Expr) (out : Array Expr) : MetaM (Array Expr) := do
  let inner := inner.cleanupAnnotations
  let_expr Membership.mem _ _ memInst fp a := inner | return out
  let fp := fp.cleanupAnnotations
  if let some (f₁, f₂) := unionParts? fp then
    if (← inferType f₁).cleanupAnnotations.isAppOfArity ``Finset 1 then
      if let some (h₁, m₁, h₂, m₂) ← tryMeta? (do
          let m₁ ← mkAppM ``Membership.mem #[f₁, a]
          let m₂ ← mkAppM ``Membership.mem #[f₂, a]
          let notM₁ := mkNot m₁
          let notM₂ := mkNot m₂
          let conjTy := mkAnd notM₁ notM₂
          let iffU ← mkIffByConst ``Finset.notMem_union (mkNot inner) conjTy
          let conj := mkApp4 (mkConst ``Iff.mp) (mkNot inner) conjTy iffU h
          let h₁ := mkApp3 (mkConst ``And.left) notM₁ notM₂ conj
          let h₂ := mkApp3 (mkConst ``And.right) notM₁ notM₂ conj
          return (h₁, m₁, h₂, m₂)) then
        let out ← unpackNotMem h₁ m₁ out
        return ← unpackNotMem h₂ m₂ out
    return out
  if let some (preInst, lfoInst, lo, hi) ← finsetIcoNat? fp then
    if ← isCanonicalNatFinsetMem memInst then
      if let some iffIco ← mkFinsetMemIco? preInst lfoInst lo hi a then
        let icoProp := mkNatIcoProp lo hi a
        let mpr := mkApp3 (mkConst ``Iff.mpr) inner icoProp iffIco
        let pf := mkApp4 (mkConst ``mt) icoProp inner mpr h
        return out.push pf
    return out
  match_expr fp with
  | Block.footprint b =>
    if ← isCanonicalNatFinsetMem memInst then
      let iffFp := mkBlockMemFootprint b a
      let hi := mkNatAdd (mkBlockBase b) (mkBlockLen b)
      let ownsProp := mkNatIcoProp (mkBlockBase b) hi a
      let mpr := mkApp3 (mkConst ``Iff.mpr) inner ownsProp iffFp
      let pf := mkApp4 (mkConst ``mt) ownsProp inner mpr h
      return out.push pf
    return out
  | Singleton.singleton _ _ _ b =>
    let fpTy := (← inferType fp).cleanupAnnotations
    if fpTy.isAppOfArity ``Finset 1 && (fpTy.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
      let neProp := mkNatNe a b
      if let some pf ← tryMeta? (do
          let iffS ← mkIffByConst ``Finset.notMem_singleton (mkNot inner) neProp
          return mkApp4 (mkConst ``Iff.mp) (mkNot inner) neProp iffS h) then
        return out.push pf
    return out
  | _ => return out

/-- Extract arithmetic facts from local hypotheses involving `Block.footprint`, `Finset.Ico`,
`Finset`, and `Set.Ico`, so `omega` / `wram_omega` can see them directly without mutating the
context. -/
private meta def collectDerivedArith : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOfArity ``Fin 1 then
      out := out.push (mkApp2 (mkConst ``Fin.isLt) ty.appArg! d.toExpr)
      continue
    match_expr ty with
    | Not inner =>
      out ← unpackNotMem d.toExpr inner out
    | Membership.mem _ _ memInst s a =>
      let s := s.cleanupAnnotations
      if let some (preInst, lfoInst, lo, hi) ← finsetIcoNat? s then
        if ← isCanonicalNatFinsetMem memInst then
          if let some iffIco ← mkFinsetMemIco? preInst lfoInst lo hi a then
            let icoProp := mkNatIcoProp lo hi a
            out := out.push (mkApp4 (mkConst ``Iff.mp) ty icoProp iffIco d.toExpr)
      match_expr s with
      | Block.footprint b =>
        if ← isCanonicalNatFinsetMem memInst then
          let iffFp := mkBlockMemFootprint b a
          let hi := mkNatAdd (mkBlockBase b) (mkBlockLen b)
          let ownsProp := mkNatIcoProp (mkBlockBase b) hi a
          out := out.push (mkApp4 (mkConst ``Iff.mp) ty ownsProp iffFp d.toExpr)
      | Set.Ico α inst lo hi =>
        if ← isCanonicalNatPreorder α inst then
          if ← isCanonicalNatSetMem memInst then
            let p1 := mkNatLe lo a
            let p2 := mkNatLt a hi
            out := out.push (mkApp3 (mkConst ``And.left) p1 p2 d.toExpr)
            out := out.push (mkApp3 (mkConst ``And.right) p1 p2 d.toExpr)
      | _ => pure ()
    | _ =>
      if !isNonMemScanHead ty && !ty.isForall && ty.getAppFn.isConst then
        let tyR ← whnfR ty
        if tyR.isAppOfArity ``Fin 1 then
          out := out.push (mkApp2 (mkConst ``Fin.isLt) tyR.appArg! d.toExpr)
  return out

/-- Lazily compute and cache `collectDerivedArith` on first arithmetic discharge. -/
private meta def getDerivedArith (cache : IO.Ref Cache) : MetaM (Array Expr) := do
  if let some arr := (← cache.get).derivedArith? then
    return arr
  let arr ← collectDerivedArith
  cache.modify fun st => { st with derivedArith? := some arr }
  return arr

/-- Whether `p` looks like a proposition that `omega` / `wram_omega` has a chance to solve. -/
private meta partial def looksArith (tagged : NameMap Cslib.Tactic.WramOmega.Kind) (p : Expr) :
    Bool :=
  let p := p.cleanupAnnotations
  match_expr p with
  | Eq α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | Ne α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | LE.le α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | LT.lt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | GE.ge α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | GT.gt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | Dvd.dvd α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Not q => looksArith tagged q
  | And q r => looksArith tagged q || looksArith tagged r
  | Or q r => looksArith tagged q || looksArith tagged r
  | Iff q r => looksArith tagged q || looksArith tagged r
  | True => true
  | False => true
  | _ =>
    match p.getAppFn with
    | .const n _ => tagged.find? n == some .predicate
    | _ => false

/-- Whether `ty` is an arithmetic proposition that `Omega.omega` can consume (skipping quantifiers,
memory/state equalities, and non-arithmetic structures like `ExecWithin`, `Stored`, `Modifies`,
`FibInv`), unfolding reducible `abbrev` wrappers inside connectives and eta-reduced predicates. -/
private meta partial def isOmegaArithProp (allowRegs : Bool) (ty : Expr) (fuel : ℕ := 8) :
    MetaM Bool := do
  if fuel == 0 then return false
  let ty := ty.cleanupAnnotations
  let isArithTy (α : Expr) : Bool :=
    let α := α.cleanupAnnotations
    α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Bool || α.isConstOf ``Char ||
      α.isConstOf ``UInt8 || α.isConstOf ``UInt16 || α.isConstOf ``UInt32 ||
      α.isConstOf ``UInt64 || α.isConstOf ``USize || α.isConstOf ``Int8 ||
      α.isConstOf ``Int16 || α.isConstOf ``Int32 || α.isConstOf ``Int64 ||
      α.isConstOf ``ISize || α.isAppOfArity ``Fin 1 || α.isAppOfArity ``BitVec 1 ||
      α == mkSort .zero
  let checkPred (α body : Expr) : MetaM Bool := do
    match body.cleanupAnnotations with
    | .lam n d b bi =>
      if !b.hasLooseBVars then
        isOmegaArithProp allowRegs b (fuel - 1)
      else
        withLocalDecl n bi d fun fv =>
          isOmegaArithProp allowRegs (b.instantiate1 fv) (fuel - 1)
    | pred =>
      withLocalDeclD `_ α fun fv =>
        isOmegaArithProp allowRegs (mkApp pred fv) (fuel - 1)
  match ty with
  | .forallE _ d b _ =>
    if !b.hasLooseBVars then
      if ← isOmegaArithProp allowRegs d (fuel - 1) then
        isOmegaArithProp allowRegs b (fuel - 1)
      else return false
    else return false
  | _ => match_expr ty with
    | Eq α lhs rhs =>
      return isArithTy α &&
        (allowRegs || (!lhs.cleanupAnnotations.isAppOf ``Data.regs &&
          !rhs.cleanupAnnotations.isAppOf ``Data.regs))
    | Ne α _ _ => return isArithTy α
    | LE.le α _ _ _ => return isArithTy α
    | LT.lt α _ _ _ => return isArithTy α
    | GE.ge α _ _ _ => return isArithTy α
    | GT.gt α _ _ _ => return isArithTy α
    | Nat.le _ _ => return true
    | Nat.lt _ _ => return true
    | Dvd.dvd α _ _ _ =>
      let α := α.cleanupAnnotations
      return α.isConstOf ``Nat || α.isConstOf ``Int
    | Not q =>
      let qc := q.cleanupAnnotations
      if qc.eq?.isSome then isOmegaArithProp true qc (fuel - 1)
      else isOmegaArithProp allowRegs qc (fuel - 1)
    | And q r =>
      if ← isOmegaArithProp allowRegs q (fuel - 1) then return true
      isOmegaArithProp allowRegs r (fuel - 1)
    | Or q r =>
      if ← isOmegaArithProp allowRegs q (fuel - 1) then return true
      isOmegaArithProp allowRegs r (fuel - 1)
    | Iff q r =>
      if ← isOmegaArithProp allowRegs q (fuel - 1) then return true
      isOmegaArithProp allowRegs r (fuel - 1)
    | Exists α body => checkPred α body
    | Subtype α body => checkPred α body
    | Prod.Lex _ _ _ _ _ _ => return true
    | False => return true
    | _ =>
      if let .const n _ := ty.getAppFn then
        if getReducibilityStatusCore (← getEnv) n == .reducible then
          let ty' ← whnfR ty
          if ty' != ty then
            return ← isOmegaArithProp allowRegs ty' (fuel - 1)
      return false

/-- Collect all `FVarId`s in `e`, expanding local `let`-bindings up to `depth` levels. -/
private meta partial def collectFVarsExpand (lctx : LocalContext) (e : Expr)
    (acc : FVarIdSet := {}) (depth : ℕ := 2) : FVarIdSet :=
  let s := (Lean.collectFVars {} e).fvarSet
  s.foldl (init := acc) fun acc fv =>
    if acc.contains fv then acc
    else
      let acc := acc.insert fv
      if depth == 0 then acc
      else match lctx.find? fv with
        | some (.ldecl (value := v) ..) => collectFVarsExpand lctx v acc (depth - 1)
        | _ => acc

/-- Filter local hypotheses and `extra` proofs to arithmetic propositions relevant to `goalType`,
returning a monotonic subset chain `(focused, connected, allArith)`:
* `focused` (Tier 0): `neg` plus arithmetic hypotheses whose FVars are contained in `seedFVars` or
  that mention a rare `fv ∈ seedFVars` (appearing in at most 4 candidate hypotheses, such as an
  address variable `a`/`c` or index `i`/`h'`).
* `connected` (Tier 1): `focused` plus 2-round FVar-connected closure from `seedFVars` (including
  `Data.regs` equalities connected via their non-`Data.regs` side).
* `allArith` (Tier 2): all non-quantified arithmetic hypotheses in context (including `Data.regs`
  equalities) plus `extra`. -/
private meta def filterOmegaFacts (goalType : Expr) (negDecl? : Option LocalDecl)
    (extra : Array Expr) : MetaM (Array Expr × Array Expr × Array Expr) := do
  let lctx ← getLCtx
  let allowRegs := (goalType.find? (·.isConstOf ``Data.regs)).isSome
  let mut seedFVars := collectFVarsExpand lctx goalType {}
  if let some nd := negDecl? then
    seedFVars := collectFVarsExpand lctx nd.type seedFVars
  let mut candidates : Array (Expr × FVarIdSet) := #[]
  let mut regEqCands : Array (Expr × FVarIdSet × FVarIdSet) := #[]
  let mut always : Array Expr := #[]
  let negId? := negDecl?.map (·.fvarId)
  for d in lctx do
    if d.isImplementationDetail then continue
    if negId? == some d.fvarId then
      always := always.push d.toExpr
      continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isForall && ty.bindingBody!.hasLooseBVars then continue
    if ← isOmegaArithProp allowRegs ty then
      candidates := candidates.push (d.toExpr, (Lean.collectFVars {} ty).fvarSet)
    else if !allowRegs then
      if ← isOmegaArithProp true ty then
        let fvs := (Lean.collectFVars {} ty).fvarSet
        let trig := match ty.eq? with
          | some (_, lhs, rhs) =>
            let lhsC := lhs.cleanupAnnotations
            let rhsC := rhs.cleanupAnnotations
            let s1 := if lhsC.isAppOf ``Data.regs then {} else (Lean.collectFVars {} lhsC).fvarSet
            if rhsC.isAppOf ``Data.regs then s1
            else (Lean.collectFVars {} rhsC).fvarSet.foldl (init := s1) fun a fv => a.insert fv
          | none => fvs
        regEqCands := regEqCands.push (d.toExpr, fvs, trig)
  for h in extra do
    let ty ← instantiateMVars (← inferType h)
    candidates := candidates.push (h, (Lean.collectFVars {} ty).fvarSet)
  -- Count per-FVar frequency among candidate hypotheses for Tier 0 focused selection.
  let mut freq : Std.HashMap FVarId Nat := {}
  for (_, fvs) in candidates do
    for fv in fvs do
      if seedFVars.contains fv then
        freq := freq.insert fv ((freq.getD fv 0) + 1)
  let mut focused := always
  let mut used := Array.replicate candidates.size false
  let mut active := seedFVars
  for i in [:candidates.size] do
    let (h, fvs) := candidates[i]!
    let inFocused := if fvs.isEmpty then true else
      let allInSeed := fvs.all seedFVars.contains
      let hasRare := fvs.any fun fv =>
        seedFVars.contains fv && (freq.getD fv 99) ≤ 4
      allInSeed || hasRare
    if inFocused then
      focused := focused.push h
      used := used.set! i true
      active := fvs.foldl (init := active) fun acc fv => acc.insert fv
  let mut connected := focused
  let mut usedReg := Array.replicate regEqCands.size false
  for _ in [:2] do
    let mut added := false
    for i in [:candidates.size] do
      if used[i]! then continue
      let (h, fvs) := candidates[i]!
      if fvs.any active.contains then
        used := used.set! i true
        connected := connected.push h
        active := fvs.foldl (init := active) fun acc fv => acc.insert fv
        added := true
    for i in [:regEqCands.size] do
      if usedReg[i]! then continue
      let (h, fvs, trig) := regEqCands[i]!
      if trig.any active.contains then
        usedReg := usedReg.set! i true
        connected := connected.push h
        active := fvs.foldl (init := active) fun acc fv => acc.insert fv
        added := true
    unless added do break
  let mut allArith := connected
  for i in [:candidates.size] do
    unless used[i]! do
      allArith := allArith.push candidates[i]!.1
  for i in [:regEqCands.size] do
    unless usedReg[i]! do
      allArith := allArith.push regEqCands[i]!.1
  return (focused, connected, allArith)

/-- Close the goal `g` with `Omega.omega`, trying focused (Tier 0), FVar-connected (Tier 1),
all arithmetic hypotheses (Tier 2), and finally unfiltered local hypotheses (Tier 3) when
`tryAllFallback` is enabled. -/
private meta def runOmegaWith (g : MVarId) (extra : Array Expr) (useAux : Bool := true)
    (tryAllFallback : Bool := true) : MetaM Bool := do
  let saved ← saveState
  try
    let origTy ← instantiateMVars (← g.getType)
    let origLast? ← g.withContext do pure ((← getLCtx).lastDecl.map (·.fvarId))
    let some g ← g.falseOrByContra | return true
    g.withContext do
      let type ← g.getType
      let negDecl? := match (← getLCtx).lastDecl with
        | some d => if some d.fvarId != origLast? then some d else none
        | none => none
      let (focused, connected, allArith) ← filterOmegaFacts origTy negDecl? extra
      let tryRun (facts : Array Expr) : MetaM (Option Expr) :=
        tryMeta? do
          let proof ← mkFreshExprSyntheticOpaqueMVar type
          Omega.omega facts.toList proof.mvarId!
          instantiateMVars proof
      let pf? ← match ← tryRun focused with
        | some pf => pure (some pf)
        | none =>
          let pf1? ← if connected.size > focused.size then tryRun connected else pure none
          match pf1? with
          | some pf => pure (some pf)
          | none =>
            let pf2? ← if tryAllFallback && allArith.size > connected.size then tryRun allArith
              else pure none
            match pf2? with
            | some pf => pure (some pf)
            | none =>
              if tryAllFallback then
                let allFull := (← getLocalHyps) ++ extra
                if allFull.size > allArith.size then tryRun allFull else pure none
              else pure none
      let some pf := pf? | throwError "omega failed"
      if useAux then
        g.assign (← mkAuxTheorem type pf (zetaDelta := true))
      else
        g.assign pf
    return true
  catch ex =>
    rethrowFatal ex
    saved.restore
    return false

/-- Close `p` via fast plain `omega`, quick negation refutation, or silent heartbeat-bounded
`Cslib.Tactic.WramOmega.tryProve`. -/
private meta def tryWramOmega (p : Expr) (extra : Array Expr) : MetaM (Option Expr) := do
  let tagged := Cslib.Tactic.WramOmega.wramArithExt.getState (← getEnv)
  unless looksArith tagged p do return none
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let addPows (e : Expr) (acc : Array Expr × Std.HashSet Expr) : Array Expr × Std.HashSet Expr :=
    let rec go (e : Expr) (acc : Array Expr × Std.HashSet Expr) :=
      let e' := e.cleanupAnnotations
      if Cslib.Tactic.WramOmega.isPowerOfTwo e' && e'.isApp && !e'.hasLooseBVars &&
          !acc.2.contains e' then
        (acc.1.push (mkApp (mkConst ``Nat.two_pow_pos) e'.appArg!), acc.2.insert e')
      else
        match e with
        | .app f a => go a (go f acc)
        | .mdata _ b => go b acc
        | _ => acc
    go e acc
  let (powFacts, _) := addPows p (#[], {})
  if ← runOmegaWith g.mvarId! (extra ++ powFacts) then
    return some (← instantiateMVars g)
  -- Quick refutation check: if plain `omega` already proves `¬p`, skip unfolding the context for
  -- `wram_omega` (without emitting a throwaway aux theorem).
  let pc := p.cleanupAnnotations
  let negTarget? : Option Expr :=
    if let some (α, a, b) := pc.eq? then
      if α.isConstOf ``Nat then some (mkNatNe a b) else none
    else if pc.isAppOfArity ``Ne 3 && (pc.getArg! 0).isConstOf ``Nat then
      some (mkNatEq (pc.getArg! 1) (pc.getArg! 2))
    else if pc.isAppOfArity ``Not 1 then
      some pc.appArg!
    else
      none
  if let some negTgt := negTarget? then
    let saved ← saveState
    let gNeg ← mkFreshExprSyntheticOpaqueMVar negTgt
    let refuted ←
      runOmegaWith gNeg.mvarId! (extra ++ powFacts) (useAux := false) (tryAllFallback := false)
    saved.restore
    if refuted then return none
  let g2 ← mkFreshExprSyntheticOpaqueMVar p
  if ← Cslib.Tactic.WramOmega.tryProve g2.mvarId! (extra := extra) then
    return some (← instantiateMVars g2)
  return none

/-- Prove a premise `p`:
1. `Code.StoreFree` / `Op.StoreFree` (kernel decision or structural check)
2. syntactic hypothesis match (incl. `Ne.symm` for `a ≠ b` / `b ≠ a`)
3. closed decidable evaluation (`decideClosed?`, also after `zetaReduce`)
4. `Block.footprint` / `Finset.Ico` / `Set.Ico` / `Set.Iio` / `Set.Ici` / `Finset` conversion
5. `omega` and silent `wram_omega`. -/
private meta partial def discharge (F : Facts) (cache : IO.Ref Cache) (p : Expr) :
    MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  let key := p.cleanupAnnotations
  if let some hit := (← cache.get).disch[key]? then
    match hit with
    | some pf =>
      if constsInEnv (← getEnv) pf then
        return some pf
    | none => return none
  let save (res : Option Expr) : MetaM (Option Expr) := do
    cache.modify fun st => { st with disch := st.disch.insert key res }
    return res
  if key.isAppOfArity ``Code.StoreFree 3 then
    let c := key.appArg!
    return ← save (← proveStoreFreeCached? cache c)
  if key.isAppOfArity ``Op.StoreFree 3 then
    let o := key.appArg!
    return ← save (← proveOpStoreFree? o)
  if key.isTrue then return ← save (some (mkConst ``True.intro))
  if let some (_, a, b) := key.eq? then
    if ← withReducible (isDefEq a b) then
      return ← save (some (← mkEqRefl a))
  if let some h ← WP.Exec.assumption? key then
    return ← save (some h)
  if key.isAppOfArity ``Ne 3 then
    let α := (key.getArg! 0).cleanupAnnotations
    let a := key.getArg! 1
    let b := key.getArg! 2
    let eqAB ← if α.isConstOf ``Nat then pure (mkNatEq a b) else mkEq a b
    let eqBA ← if α.isConstOf ``Nat then pure (mkNatEq b a) else mkEq b a
    let neBA ← if α.isConstOf ``Nat then pure (mkNatNe b a) else mkAppM ``Ne #[b, a]
    if let some h ← WP.Exec.assumption? (mkNot eqAB) then return ← save (some h)
    for q in [neBA, mkNot eqBA] do
      if let some h ← WP.Exec.assumption? q then
        return ← save (some (← mkAppM ``Ne.symm #[h]))
  else if key.isAppOfArity ``Not 1 && key.appArg!.cleanupAnnotations.isAppOfArity ``Eq 3 then
    let inner := key.appArg!.cleanupAnnotations
    let α := (inner.getArg! 0).cleanupAnnotations
    let a := inner.getArg! 1
    let b := inner.getArg! 2
    let neAB ← if α.isConstOf ``Nat then pure (mkNatNe a b) else mkAppM ``Ne #[a, b]
    if let some h ← WP.Exec.assumption? neAB then return ← save (some h)
    let neBA ← if α.isConstOf ``Nat then pure (mkNatNe b a) else mkAppM ``Ne #[b, a]
    let eqBA ← if α.isConstOf ``Nat then pure (mkNatEq b a) else mkEq b a
    for q in [neBA, mkNot eqBA] do
      if let some h ← WP.Exec.assumption? q then
        return ← save (some (← mkAppM ``Ne.symm #[h]))
  match ← WP.Exec.decideClosed? key with
  | some (some h) => return ← save (some h)
  | some none => if !key.isFalse then return ← save none
  | none =>
    if !key.hasFVar && !key.hasMVar then
      let q ← Core.betaReduce (← zetaReduce key)
      if q != key then
        if let some (some h) ← WP.Exec.decideClosed? q then
          return ← save (some (← mkExpectedTypeHint h p))
  match_expr key with
  | Not inner =>
    let inner := inner.cleanupAnnotations
    if let some (memInst, b, a) := (do
      let_expr Membership.mem _ _ memInst fp a := inner | none
      let_expr Block.footprint b := fp.cleanupAnnotations | none
      return (memInst, b, a)) then
      if ← isCanonicalNatFinsetMem memInst then
        let hi := mkNatAdd (mkBlockBase b) (mkBlockLen b)
        let arithGoal := mkNot (mkNatIcoProp (mkBlockBase b) hi a)
        if let some h ← discharge F cache arithGoal then
          let ownsProp := mkNatIcoProp (mkBlockBase b) hi a
          let iffFp := mkBlockMemFootprint b a
          let mp := mkApp3 (mkConst ``Iff.mp) inner ownsProp iffFp
          let pf := mkApp4 (mkConst ``mt) inner ownsProp mp h
          return ← save (some (← mkExpectedTypeHint pf p))
    if let some (memInst, preInst, lfoInst, lo, hi, a) ← (do
      let_expr Membership.mem _ _ memInst fp a := inner | return none
      let some (preInst, lfoInst, lo, hi) ← finsetIcoNat? fp | return none
      return some (memInst, preInst, lfoInst, lo, hi, a)) then
      if ← isCanonicalNatFinsetMem memInst then
        let icoProp := mkNatIcoProp lo hi a
        let arithGoal := mkNot icoProp
        if let some h ← discharge F cache arithGoal then
          if let some iffIco ← mkFinsetMemIco? preInst lfoInst lo hi a then
            let mp := mkApp3 (mkConst ``Iff.mp) inner icoProp iffIco
            let pf := mkApp4 (mkConst ``mt) inner icoProp mp h
            return ← save (some (← mkExpectedTypeHint pf p))
    if let some (s, t, a) := (do
      let_expr Membership.mem _ _ _ u a := inner | none
      let (s, t) ← unionParts? u
      return (s, t, a)) then
      if (← inferType s).cleanupAnnotations.isAppOfArity ``Finset 1 then
        if let some (p1, p2) ← tryMeta? (do
            return (mkNot (← mkAppM ``Membership.mem #[s, a]),
              mkNot (← mkAppM ``Membership.mem #[t, a]))) then
          if let some h1 ← discharge F cache p1 then
            if let some h2 ← discharge F cache p2 then
              let conjTy := mkAnd p1 p2
              if let some pf ← tryMeta? (do
                  let iffU ← mkIffByConst ``Finset.notMem_union key conjTy
                  mkExpectedTypeHint
                    (mkApp4 (mkConst ``Iff.mpr) key conjTy iffU (mkAndIntro p1 p2 h1 h2)) p) then
                return ← save (some pf)
    if let some (fp, x, a) := (do
      let_expr Membership.mem _ _ _ fp a := inner | none
      let_expr Singleton.singleton _ _ _ x := fp.cleanupAnnotations | none
      return (fp, x, a)) then
      let fpTy := (← inferType fp).cleanupAnnotations
      if fpTy.isAppOfArity ``Finset 1 && (fpTy.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let pne := mkNatNe a x
        if let some hne ← discharge F cache pne then
          if let some pf ← tryMeta? (do
              let iffS ← mkIffByConst ``Finset.notMem_singleton key pne
              mkExpectedTypeHint (mkApp4 (mkConst ``Iff.mpr) key pne iffS hne) p) then
            return ← save (some pf)
  | Membership.mem _ _ memInst s a =>
    let s := s.cleanupAnnotations
    if let some (preInst, lfoInst, lo, hi) ← finsetIcoNat? s then
      if ← isCanonicalNatFinsetMem memInst then
        let arithGoal := mkNatIcoProp lo hi a
        if let some h ← discharge F cache arithGoal then
          if let some iffIco ← mkFinsetMemIco? preInst lfoInst lo hi a then
            let pf := mkApp4 (mkConst ``Iff.mpr) key arithGoal iffIco h
            return ← save (some (← mkExpectedTypeHint pf p))
    match_expr s with
    | Block.footprint b =>
      if ← isCanonicalNatFinsetMem memInst then
        let hi := mkNatAdd (mkBlockBase b) (mkBlockLen b)
        let arithGoal := mkNatIcoProp (mkBlockBase b) hi a
        if let some h ← discharge F cache arithGoal then
          let iffFp := mkBlockMemFootprint b a
          let pf := mkApp4 (mkConst ``Iff.mpr) key arithGoal iffFp h
          return ← save (some (← mkExpectedTypeHint pf p))
    | Set.Ico α inst lo hi =>
      if ← isCanonicalNatPreorder α inst then
        if ← isCanonicalNatSetMem memInst then
          let p1 := mkNatLe lo a
          let p2 := mkNatLt a hi
          if let some h1 ← discharge F cache p1 then
            if let some h2 ← discharge F cache p2 then
              return ← save (some (← mkExpectedTypeHint (mkAndIntro p1 p2 h1 h2) p))
    | Set.Iio α inst hi =>
      if ← isCanonicalNatPreorder α inst then
        if ← isCanonicalNatSetMem memInst then
          let p1 := mkNatLt a hi
          if let some h1 ← discharge F cache p1 then
            return ← save (some (← mkExpectedTypeHint h1 p))
    | Set.Ici α inst lo =>
      if ← isCanonicalNatPreorder α inst then
        if ← isCanonicalNatSetMem memInst then
          let p1 := mkNatLe lo a
          if let some h1 ← discharge F cache p1 then
            return ← save (some (← mkExpectedTypeHint h1 p))
    | Set.ofPred _ pred =>
      if memInst.cleanupAnnotations.isAppOf ``Set.instMembership then
        let q ← Core.betaReduce (mkApp pred a)
        if let some h ← discharge F cache q then
          return ← save (some (← mkExpectedTypeHint h p))
    | _ => pure ()
  | And q r =>
    if let some hq ← discharge F cache q then
      if let some hr ← discharge F cache r then
        return ← save (some (mkAndIntro q r hq hr))
  | _ => pure ()
  let extra := (← getDerivedArith cache) ++ F.arithHints
  if let some h ← tryWramOmega key extra then
    return ← save (some (← mkExpectedTypeHint h p))
  let pZeta ← Core.betaReduce (← zetaReduce key)
  if pZeta != key then
    if let some h ← tryWramOmega pZeta extra then
      return ← save (some (← mkExpectedTypeHint h p))
  return ← save none

/-- The frame `J.mem_eq he` of an execution hypothesis `he : J ...`, such as `Exec` or
`ExecWithin`, when the lemma `J.mem_eq` exists in the environment. -/
private meta def execFrame? (he ty : Expr) (J : Name) : MetaM (Option (Expr × ExecFrame)) := do
  let ty := ty.cleanupAnnotations
  if J == ``ExecWithin && ty.getAppNumArgs == 7 then
    let args := ty.getAppArgs
    let B := args[0]!; let r := args[1]!; let w := args[2]!
    let c := args[3]!; let x := args[4]!; let y := args[5]!; let T := args[6]!
    let proof := mkAppN (mkConst ``ExecWithin.mem_eq) #[B, r, w, T, c, x, y, he]
    let sfTy := mkApp3 (mkConst ``Code.StoreFree) B r c
    let yMem := mkApp2 (mkConst ``Data.mem) r y
    let xMem := mkApp2 (mkConst ``Data.mem) r x
    let memTy := mkForall `_ .default (mkConst ``Nat) (mkConst ``Nat)
    let eqTy := mkApp3 (mkConst ``Eq [.succ .zero]) memTy yMem xMem
    let pTy := mkForall `hc .default sfTy eqTy
    return some (memKey yMem,
      { proof, type := pTy, name := m!"{he}.mem_eq", targetMem? := some xMem })
  let lemmaName := if J == ``Cslib.Program.Exec then ``Exec.mem_eq else J ++ `mem_eq
  unless (← getEnv).contains lemmaName do return none
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels lemmaName
    let (xs, bis, _) ← forallMetaTelescope (← inferType c)
    let some idx := bis.findIdx? (· == .default) | return none
    unless ← isDefEq (← inferType xs[idx]!) ty do return none
    unless ← isDefEq xs[idx]! he do return none
    let proof := (← abstractMVars (mkAppN c xs) (levels := false)).expr
    if proof.hasMVar then return none
    let pTy ← inferType proof
    let body := pTy.getForallBody
    let some (α, lhs, rhs) := body.eq? | return none
    if ← isMemType α then
      let tgt? := if !rhs.hasLooseBVars then some rhs else none
      return some (memKey lhs, { proof, type := pTy, name := m!"{he}.mem_eq", targetMem? := tgt? })
    else if α.isConstOf ``Nat then
      let .app m' _ := lhs.cleanupAnnotations | return none
      if m'.hasLooseBVars then return none
      let tgt? := match rhs.cleanupAnnotations with
        | .app mR _ => if !mR.hasLooseBVars then some mR else none
        | _ => none
      return some (memKey m', { proof, type := pTy, name := m!"{he}.mem_eq", targetMem? := tgt? })
    else
      return none

/-- Recognize whether `ty` is a pointwise memory frame `∀ xs, m' pat = m pat` with `pat` involving
at least one bound variable of `ty` and neither `m'` nor `m` depending on `xs`. -/
private meta def frameHead? (ty : Expr) : Option (Expr × Expr) := do
  guard ty.isForall
  let (α, lhs, rhs) ← ty.getForallBody.cleanupAnnotations.eq?
  guard (α.isConstOf ``Nat)
  let .app m' aL := lhs.cleanupAnnotations | none
  let .app m aR := rhs.cleanupAnnotations | none
  guard (aL == aR && aL.hasLooseBVars && !m'.hasLooseBVars && !m.hasLooseBVars && m' != m)
  return (m', m)

/-- Recognize whether `ty` is a quantified slice equation `∀ xs, m pat = val` with `m` not
depending on `xs`. -/
private meta def sliceHead? (ty : Expr) : Option Expr := do
  guard ty.isForall
  let (α, lhs, rhs) ← ty.getForallBody.cleanupAnnotations.eq?
  guard (α.isConstOf ``Nat)
  let .app m addr := lhs.cleanupAnnotations | none
  guard (addr.hasLooseBVars && !m.hasLooseBVars)
  guard (rhs.find? (· == lhs) |>.isNone)
  return m

/-- Check if `h : ty` is a `Data r` equality `s₁ = s₂`. -/
private meta def dataEqParts? (ty : Expr) : Option (Expr × Expr × Expr) := do
  let (α, lhs, rhs) ← ty.cleanupAnnotations.eq?
  guard (α.isAppOfArity ``Data 1)
  return (α.appArg!, lhs.cleanupAnnotations, rhs.cleanupAnnotations)

/-- Strip outer `forallE` and `letE` binders (and annotations) to reach the inner body. -/
private meta partial def stripForallsAndLets (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .forallE _ _ b _ => stripForallsAndLets b
  | .letE _ _ _ b _ => stripForallsAndLets b
  | e => e

/-- Whether `α` is syntactically `ℕ → ℕ` (safe on expressions containing loose `bvar`s). -/
private meta def isSyntacticMemTy (α : Expr) : Bool :=
  match α.cleanupAnnotations with
  | .forallE _ d b _ =>
    !b.hasLooseBVars && d.cleanupAnnotations.isConstOf ``Nat &&
      b.cleanupAnnotations.isConstOf ``Nat
  | _ => false

/-- Whether a `Prop`-valued structure `c` can yield any memory fact directly or via nested
`Prop` structures (cached per `scan` keyed by `(c, depth)` so depth cutoffs never poison shallower
lookups), skipping unrelated structures like `CodeOK` or `RowLt`. -/
private meta partial def structMayHaveMemField (env : Environment) (unfoldDefs : NameSet)
    (memo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (c : Name) (depth : ℕ := 0) : MetaM Bool := do
  if depth ≥ 3 then return false
  if let some b := (← memo.get)[(c, depth)]? then return b
  if !isStructure env c || isClass env c || c == ``Iff then
    memo.modify (·.insert (c, depth) false)
    return false
  let some info := env.find? c | return false
  unless info.type.getForallBody.isProp do
    memo.modify (·.insert (c, depth) false)
    return false
  let mut relevant := false
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let some pInfo := env.find? proj | continue
    let fTy := pInfo.type.getForallBody
    let hasMemConst := (fTy.find? fun e =>
      match e.constName? with
      | some n =>
        n == ``Data || n == ``Data.mem || n == ``Function.update || n == ``Modifies ||
        n == ``Set.EqOn || n == ``ExecWithin || n == ``Cslib.Program.Exec || n == ``And ||
        unfoldDefs.contains n || env.contains (n ++ `mem_eq) || isMatcherCore env n
      | none => false).isSome
    if hasMemConst then
      relevant := true; break
    -- Strip `forallE` and `letE` binders inside the field type.
    let body := stripForallsAndLets fTy
    -- Parameter-headed proposition field (e.g. `structure Wrap (P : Prop) where hp : P`).
    if body.getAppFn.isBVar then
      relevant := true; break
    -- Equations involving a parameter on either side (e.g. `mem a = v` or `(fun _ => 0) = mem`)
    -- or whole-memory (`ℕ → ℕ`) equations.
    if let some (α, lhs, rhs) := body.eq? then
      if lhs.cleanupAnnotations.getAppFn.isBVar || rhs.cleanupAnnotations.getAppFn.isBVar ||
          isSyntacticMemTy α then
        relevant := true; break
    if let .const sub _ := body.getAppFn then
      if sub != c then
        if ← structMayHaveMemField env unfoldDefs memo sub (depth + 1) then
          relevant := true; break
  memo.modify (·.insert (c, depth) relevant)
  return relevant

/-- Record `h : ty` into `Facts`. -/
private meta partial def addFact (structMemo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (h ty : Expr)
    (name : MessageData) (depth : ℕ := 0) (isHint : Bool := false) : StateT Facts MetaM Unit := do
  let ty := headZeta ty.cleanupAnnotations.headBeta
  if isNonMemScanHead ty then return
  let registerMem (m : Expr) : StateT Facts MetaM Unit := do
    let mc := memKey m
    modify fun F => { F with knownMems := (F.knownMems.insert mc).insert m.cleanupAnnotations }
  let addWhole (mL mR proof : Expr) (fwd : Bool) (nm : MessageData) : StateT Facts MetaM Unit := do
    let kL := memKey mL
    let kR := memKey mR
    if kL == kR then return
    registerMem mL
    registerMem mR
    let eq : WholeEq := { proof, rhs := mR, forward := fwd, name := nm }
    modify fun F => { F with wholeEqs := F.wholeEqs.insert kL ((F.wholeEqs.getD kL #[]).push eq) }
  let addFrame (m' : Expr) (f : Frame) : StateT Facts MetaM Unit := do
    let k := memKey m'
    registerMem m'
    modify fun F => { F with frames := F.frames.insert k ((F.frames.getD k #[]).push f) }
  let addCell (m addr val proof : Expr) (nm : MessageData) : StateT Facts MetaM Unit := do
    let k := memKey m
    registerMem m
    let cv : CellVal := { addr, val, proof, name := nm }
    modify fun F => { F with cellVals := F.cellVals.insert k ((F.cellVals.getD k #[]).push cv) }
  let addSlice (m : Expr) (sv : SliceVal) : StateT Facts MetaM Unit := do
    let k := memKey m
    registerMem m
    modify fun F => { F with sliceVals := F.sliceVals.insert k ((F.sliceVals.getD k #[]).push sv) }
  if let some (α, lhs, rhs) := ty.eq? then
    let lhs := lhs.cleanupAnnotations
    let rhs := rhs.cleanupAnnotations
    if lhs == rhs then return
    if α.isConstOf ``Nat then
      let defs := (← get).unfoldDefs
      let lhsU ← unfoldHeadDefs defs lhs
      let rhsU ← unfoldHeadDefs defs rhs
      let mut handledLhs := false
      if let .app m a := lhsU then
        let mIsMem ← do
          if isIntrinsicMem m || (← get).knownMems.contains (memKey m) then pure true
          else if m.isFVar then isMemType (← inferType m)
          else pure false
        if mIsMem && (rhsU.find? (· == lhsU)).isNone then
          let h' ← if lhsU == lhs && rhsU == rhs then pure h
            else mkExpectedTypeHint h (mkNatEq lhsU rhsU)
          addCell m a rhsU h' name
          if let .app mR aR := rhsU then
            if isIntrinsicMem mR || (← get).knownMems.contains (memKey mR) then
              registerMem mR
              if aR == a && (lhsU.find? (· == rhsU)).isNone then
                addCell mR a lhsU (← mkEqSymm h') m!"{name}.symm"
          handledLhs := true
      if !handledLhs then
        if let .app m a := rhsU then
          if isIntrinsicMem m && (lhsU.find? (· == rhsU)).isNone then
            let h' ← if lhsU == lhs && rhsU == rhs then pure h
              else mkExpectedTypeHint h (mkNatEq lhsU rhsU)
            addCell m a lhsU (← mkEqSymm h') m!"{name}.symm"
      return
    if ← isMemType α then
      if (rhs.find? (· == lhs)).isNone then
        addWhole lhs rhs h true name
      if (lhs.find? (· == rhs)).isNone then
        addWhole rhs lhs (← mkEqSymm h) false m!"{name}.symm"
      return
    if let some (r, s₁, s₂) := dataEqParts? ty then
      let m₁ := mkApp2 (mkConst ``Data.mem) r s₁
      let m₂ := mkApp2 (mkConst ``Data.mem) r s₂
      let pf ← mkAppM ``congrArg #[mkApp (mkConst ``Data.mem) r, h]
      if (s₂.find? (· == s₁)).isNone then
        addWhole m₁ m₂ pf true name
      if (s₁.find? (· == s₂)).isNone then
        addWhole m₂ m₁ (← mkEqSymm pf) false m!"{name}.symm"
      return
    return
  if ty.isAppOfArity ``Modifies 3 then
    let writes := ty.getArg! 0
    let before := ty.getArg! 1
    let after := ty.getArg! 2
    registerMem before
    registerMem after
    let writes' := writes.cleanupAnnotations
    if writes'.isAppOfArity ``Block.footprint 1 then
      let b := writes'.appArg!
      let pf ← mkAppOptM ``Iff.mp #[none, none,
        some (← mkAppOptM ``Modifies.block_iff #[some b, some before, some after]), some h]
      addFrame after { proof := pf, type := ← inferType pf, name, targetMem? := some before }
    else
      let ty' := (← withAtLeastTransparency .default <| unfoldDefinition? ty).getD (← whnf ty)
      addFrame after { proof := h, type := ty', name, targetMem? := some before }
    return
  if ty.isAppOfArity ``Set.EqOn 5 then
    let f₁ := ty.getArg! 2
    let f₂ := ty.getArg! 3
    if (← isMemType (← inferType f₁)) then
      let ty' := (← withAtLeastTransparency .default <| unfoldDefinition? ty).getD (← whnf ty)
      registerMem f₁
      registerMem f₂
      addFrame f₁ { proof := h, type := ty', name, targetMem? := some f₂ }
      let hSymm ← mkAppM ``Set.EqOn.symm #[h]
      let tySymm ← inferType hSymm
      let tySymm' :=
        (← withAtLeastTransparency .default <| unfoldDefinition? tySymm).getD (← whnf tySymm)
      addFrame f₂
        { proof := hSymm, type := tySymm', name := m!"{name}.symm", targetMem? := some f₁ }
      return
  if ty.isForall then
    if let some (m', m) := frameHead? ty then
      let isMem ← do
        if isIntrinsicMem m' || isIntrinsicMem m then pure true
        else isMemType (← inferType m')
      if isMem then
        registerMem m'
        registerMem m
        addFrame m' { proof := h, type := ty, name, targetMem? := some m }
        return
    if let some m := sliceHead? ty then
      let isMem ← do
        if isIntrinsicMem m || (← get).knownMems.contains (memKey m) then pure true
        else if m.isFVar then isMemType (← inferType m)
        else pure false
      if isMem then
        addSlice m { proof := h, type := ty, name }
        return
    if isHint then
      if let some (α, lhs, _) := ty.getForallBody.cleanupAnnotations.eq? then
        if α.isConstOf ``Nat && lhs.isApp then
          modify fun F =>
            { F with patternFrames := F.patternFrames.push { proof := h, type := ty, name } }
    return
  if let some (p, q) := ty.and? then
    addFact structMemo (mkApp3 (mkConst ``And.left) p q h) p name depth isHint
    addFact structMemo (mkApp3 (mkConst ``And.right) p q h) q name depth isHint
    return
  let .const c lvls := ty.getAppFn | return
  if let some (mk, ef) ← execFrame? h ty c then
    modify fun F =>
      { F with
        knownMems := F.knownMems.insert mk
        execFrames := F.execFrames.insert mk ((F.execFrames.getD mk #[]).push ef) }
    return
  if (← get).unfoldDefs.contains c && depth < 4 then
    if let some ty' ← unfoldHeadDef? (← get).unfoldDefs ty then
      addFact structMemo h ty' name (depth + 1) isHint
      return
  if (← isMatcher c) && depth < 4 then
    let ty' ← withAtLeastTransparency .default <| whnf ty
    if ty' != ty then
      addFact structMemo h ty' name (depth + 1) isHint
      return
  let env ← getEnv
  unless depth < 3 do return
  unless ← structMayHaveMemField env (← get).unfoldDefs structMemo c depth do return
  let tyArgs := ty.getAppArgs
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let p := mkApp (mkAppN (mkConst proj lvls) tyArgs) h
    addFact structMemo p (← inferType p) m!"{name}.{field}" (depth + 1) isHint

/-- Register memory expressions from a declaration type into `F.knownMems`. -/
private meta def registerMemFromType (ty : Expr) (F : Facts) : MetaM Facts := do
  let ty := headZeta ty.cleanupAnnotations.headBeta
  if isNonMemScanHead ty then return F
  if let some (α, lhs, rhs) := ty.eq? then
    if !α.isConstOf ``Nat then
      if ← isMemType α then
        let mut s := F.knownMems
        s := s.insert (memKey lhs) |>.insert lhs.cleanupAnnotations
        s := s.insert (memKey rhs) |>.insert rhs.cleanupAnnotations
        return { F with knownMems := s }
    return F
  if ty.isAppOfArity ``Modifies 3 then
    let b := ty.getArg! 1; let a := ty.getArg! 2
    return { F with knownMems := F.knownMems |>.insert (memKey b) |>.insert (memKey a) }
  if ty.isAppOfArity ``Set.EqOn 5 then
    let f₁ := ty.getArg! 2; let f₂ := ty.getArg! 3
    if ← isMemType (← inferType f₁) then
      return { F with knownMems := F.knownMems |>.insert (memKey f₁) |>.insert (memKey f₂) }
  if let some (m', m) := frameHead? ty then
    return { F with knownMems := F.knownMems |>.insert (memKey m') |>.insert (memKey m) }
  return F

/-- Whether a newly introduced declaration type could provide a `StoreFree` assumption. -/
private meta def declMayProvideStoreFree (ty : Expr) : MetaM Bool := do
  let ty := ty.cleanupAnnotations
  if (ty.find? fun e => e.isConstOf ``Code.StoreFree || e.isConstOf ``Op.StoreFree).isSome then
    return true
  if let .const n _ := ty.getAppFn then
    if ← isReducible n then
      let tyR ← whnfR ty
      return (tyR.find? fun e =>
        e.isConstOf ``Code.StoreFree || e.isConstOf ``Op.StoreFree).isSome
  return false

/-- Two-pass scan over the local context plus explicit hints, optionally extending an already
scanned parent `Facts` (skipping local declarations in `skipFVars`). Falls back to a full scan
whenever newly introduced declarations register a new memory in `knownMems` so older cell/slice
equations over that memory are never missed. Also returns whether any newly scanned local
declaration could supply a `StoreFree` assumption. -/
private meta partial def scan (unfoldDefs : NameSet) (hints : Array (Expr × MessageData × Bool))
    (base? : Option (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool)) := none) :
    MetaM (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool) × Bool) := do
  let (F0, skipFVars, structMemo) ← match base? with
    | some (F0, seen, memo) => pure (F0, seen, memo)
    | none =>
      pure (({ unfoldDefs } : Facts), ({} : FVarIdSet),
        ← IO.mkRef ({} : Std.HashMap (Name × ℕ) Bool))
  let mut F := F0
  let prevKnownSize := F0.knownMems.size
  let mut newDecls : Array LocalDecl := #[]
  let mut allFVars := skipFVars
  let mut hasNewSF := false
  for d in ← getLCtx do
    if d.isImplementationDetail || skipFVars.contains d.fvarId then continue
    allFVars := allFVars.insert d.fvarId
    newDecls := newDecls.push d
    let ty ← instantiateMVars d.type
    if !hasNewSF then
      if ← declMayProvideStoreFree ty then
        hasNewSF := true
    if !isNonMemScanHead ty then
      if ← isMemType ty then
        F := { F with knownMems := F.knownMems.insert d.toExpr }
      F ← registerMemFromType ty F
  if base?.isNone then
    for (h, _, _) in hints do
      F ← registerMemFromType (← instantiateMVars (← inferType h)) F
  for d in newDecls do
    let ty ← instantiateMVars d.type
    if isNonMemScanHead ty then continue
    (_, F) ← (addFact structMemo d.toExpr ty m!"{d.toExpr}").run F
  if base?.isSome && F.knownMems.size > prevKnownSize then
    let (Ffull, allFull, memoFull, _) ← scan unfoldDefs hints none
    return (Ffull, allFull, memoFull, hasNewSF)
  if base?.isNone then
    let mut arithHints : Array Expr := #[]
    for (h, nm, isHint) in hints do
      let ty ← instantiateMVars (← inferType h)
      (_, F) ← (addFact structMemo h ty nm (isHint := isHint)).run F
      unless ty.isForall do
        arithHints := arithHints.push h
    F := { F with arithHints }
  return (F, allFVars, structMemo, hasNewSF)

/-- Direct zero-metavariable application of a standard pointwise frame
`∀ (a : ℕ) (h₁ : P₁ a) … (hₖ : Pₖ a), m' a = m a` to `e = mE aE`. -/
private meta def applyFrameDirect? (F : Facts) (cache : IO.Ref Cache) (f : Frame) (e : Expr) :
    MetaM (Option (Except (Option Expr) (Expr × Expr))) := do
  let .app mE aE := e.cleanupAnnotations | return none
  let .forallE _ dom0 rest0 _ := f.type.cleanupAnnotations | return none
  unless dom0.cleanupAnnotations.isConstOf ``Nat do return none
  let mut cur := rest0.cleanupAnnotations
  let mut premDoms : Array Expr := #[]
  while cur.isForall do
    let .forallE _ d b _ := cur | break
    premDoms := premDoms.push d
    cur := b.cleanupAnnotations
  let some (α, lhs, rhs) := cur.eq? | return none
  unless α.cleanupAnnotations.isConstOf ``Nat do return none
  let .app mL iL := lhs.cleanupAnnotations | return none
  let .app mR iR := rhs.cleanupAnnotations | return none
  let k := premDoms.size
  unless iL == .bvar k && iR == .bvar k && !mL.hasLooseBVars && !mR.hasLooseBVars &&
      memKey mL == memKey mE do
    return none
  let mut subst : Array Expr := #[aE]
  for dom in premDoms do
    let p := if dom.hasLooseBVars then dom.instantiateRev subst else dom
    unless ← isProp p do return none
    let some h ← discharge F cache p | return some (.error (some p))
    subst := subst.push h
  let rhsE := mkApp mR aE
  let pf := mkAppN f.proof subst
  let pf ← if mL == mE then pure pf else mkExpectedTypeHint pf (mkNatEq e rhsE)
  return some (.ok (rhsE, pf))

/-- Apply a pointwise frame `f` to the memory read `e = m' a`. -/
private meta def applyFrame (F : Facts) (cache : IO.Ref Cache) (f : Frame) (e : Expr) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  if let some res ← applyFrameDirect? F cache f e then
    return res
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope f.type
    let some (_, lhs, rhs) := body.cleanupAnnotations.eq? | return .error none
    let ok ← withReducible (isDefEq lhs e)
    let ok ← if ok then pure true else
      match lhs.cleanupAnnotations, e.cleanupAnnotations with
      | .app mL aL, .app mE aE =>
        let sameMem ← if memKey mL == memKey mE then pure true
          else isDefEq (canonMem mL) (canonMem mE)
        if sameMem then
          withReducible (isDefEq aL aE)
        else pure false
      | _, _ => pure false
    if ok then
      for x in xs do
        let x' ← instantiateMVars x
        unless x'.isMVar do continue
        let p ← instantiateMVars (← inferType x')
        unless ← isProp p do return .error none
        let some h ← discharge F cache p | return .error (some p)
        x'.mvarId!.assign h
      let pf ← instantiateMVars (mkAppN f.proof xs)
      let rhs' ← instantiateMVars rhs
      return .ok (rhs', ← mkExpectedTypeHint pf (← mkEq e rhs'))
    -- Special case: `lhs` is `mL (base + ?k)` and `e` is `mE base` (`?k := 0`, `Nat.add_zero`).
    let .app mL larg := lhs.cleanupAnnotations | return .error none
    let .app mE earg := e.cleanupAnnotations | return .error none
    unless larg.isAppOfArity ``HAdd.hAdd 6 do return .error none
    let base := larg.getArg! 4
    let k := larg.getArg! 5
    unless k.isMVar do return .error none
    let sameMem ← if memKey mL == memKey mE then pure true
      else isDefEq (canonMem mL) (canonMem mE)
    unless sameMem do return .error none
    unless ← withReducible (isDefEq base earg) do return .error none
    k.mvarId!.assign (mkNatLit 0)
    for x in xs do
      let x' ← instantiateMVars x
      unless x'.isMVar do continue
      let p ← instantiateMVars (← inferType x')
      unless ← isProp p do return .error none
      let some h ← discharge F cache p | return .error (some p)
      x'.mvarId!.assign h
    let pfRaw ← instantiateMVars (mkAppN f.proof xs)
    let .app rfn _ := (← instantiateMVars rhs).cleanupAnnotations | return .error none
    let lhsZero := mkApp (mkConst ``Nat.add_zero) earg
    let p1 ← mkCongrArg mE (← mkEqSymm lhsZero)
    let p3 ← mkCongrArg rfn lhsZero
    let pf ← mkEqTrans p1 (← mkEqTrans (← mkExpectedTypeHint pfRaw
      (mkNatEq (mkApp mE (mkNatAdd earg (mkNatLit 0)))
        (mkApp rfn (mkNatAdd earg (mkNatLit 0))))) p3)
    return .ok (mkApp rfn earg, ← mkExpectedTypeHint pf (mkNatEq e (mkApp rfn earg)))

/-- Try to activate an `ExecFrame` (`J.mem_eq he`). -/
private meta def applyExecFrame (F : Facts) (cache : IO.Ref Cache) (ef : ExecFrame) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  -- Fast path for 0- or 1-premise whole-memory execution frames (`c.StoreFree → y.mem = x.mem`).
  match ef.type.cleanupAnnotations with
  | .forallE _ p body _ =>
    if !body.hasLooseBVars && !p.hasLooseBVars then
      if let some (α, _, rhs) := body.cleanupAnnotations.eq? then
        if ← isMemType α then
          if ← isProp p then
            let some h ← discharge F cache p | return .error (some p)
            return .ok (rhs, mkApp ef.proof h)
  | _ =>
    if let some (α, _, rhs) := ef.type.cleanupAnnotations.eq? then
      if ← isMemType α then
        return .ok (rhs, ef.proof)
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope ef.type
    let some (α, _, rhs) := body.cleanupAnnotations.eq? | return .error none
    unless ← isMemType α do return .error none
    for x in xs do
      let x' ← instantiateMVars x
      unless x'.isMVar do continue
      let p ← instantiateMVars (← inferType x')
      unless ← isProp p do return .error none
      let some h ← discharge F cache p | return .error (some p)
      x'.mvarId!.assign h
    let pf ← instantiateMVars (mkAppN ef.proof xs)
    return .ok (← instantiateMVars rhs, pf)

/-- Record a stuck read and the failed frame/slice premises for error reporting, upgrading any
existing empty-failure entry when a later deferred pass discovers missing premises. -/
private meta def recordStuck (cache : IO.Ref Cache) (e : Expr)
    (failed : Array (MessageData × Expr)) : MetaM Unit :=
  cache.modify fun st =>
    match st.stuck.findIdx? (·.1 == e) with
    | none => { st with stuck := st.stuck.push (e, failed) }
    | some idx =>
      if failed.isEmpty then st
      else
        let (_, prev) := st.stuck[idx]!
        let merged := failed.foldl (init := prev) fun acc item =>
          if acc.any (·.2 == item.2) then acc else acc.push item
        { st with stuck := st.stuck.set! idx (e, merged) }

/-- Clear an empty stuck marker for `e` once a deferred slice/cell edge advances past `e`. -/
private meta def clearEmptyStuck (cache : IO.Ref Cache) (e : Expr) : MetaM Unit :=
  cache.modify fun st =>
    { st with stuck := st.stuck.filter fun (ex, failed) => !(ex == e && failed.isEmpty) }

/-- Try to connect two whole memory expressions `m₁ m₂ : ℕ → ℕ` using `Data.set`, `Data.comap`,
`Data.extend`, `Data.havoc`, `let`-bindings, `unfoldDefs`, `WholeEq`, and `ExecFrame` (`J.mem_eq`).
Returns a proof of `m₁ = m₂`. -/
private meta def findWholeMemEq? (F : Facts) (cache : IO.Ref Cache) (m₁ m₂ : Expr) :
    MetaM (Option Expr) := do
  let expand (root : Expr) : MetaM (Array (Expr × Expr) × Std.HashMap Expr (Expr × Expr)) := do
    let initProof ← mkEqRefl root
    let mut visited : Std.HashMap Expr (Expr × Expr) := {}
    visited := visited.insert (memKey root) (root, initProof)
    let mut queue : Array (Expr × Expr) := #[(root, initProof)]
    let mut idx := 0
    while idx < queue.size && visited.size < 64 do
      let (cur, pCur) := queue[idx]!
      idx := idx + 1
      let mCanon := canonMem cur
      let key := memKey cur
      let push (nxt : Expr) (stepPf : Expr)
          (visited : Std.HashMap Expr (Expr × Expr)) (queue : Array (Expr × Expr)) :
          MetaM (Std.HashMap Expr (Expr × Expr) × Array (Expr × Expr)) := do
        let nKey := memKey nxt
        if visited.contains nKey then return (visited, queue)
        let pNew ← mkEqTrans pCur stepPf
        return (visited.insert nKey (nxt, pNew), queue.push (nxt, pNew))
      if let some (nxt, pf) ← stepHavocMem? mCanon then
        let step ← mkExpectedTypeHint pf (← mkEq cur nxt)
        (visited, queue) ← push nxt step visited queue
      if let some nxt ← stepStateDef? F.unfoldDefs mCanon then
        let nKey := memKey nxt
        unless visited.contains nKey do
          let step ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur nxt)
          (visited, queue) ← push nxt step visited queue
      let weqs := (F.wholeEqs.getD key #[]).reverse
      for we in weqs do
        if we.forward then
          let nKey := memKey we.rhs
          unless visited.contains nKey do
            let step ← mkExpectedTypeHint we.proof (← mkEq cur we.rhs)
            (visited, queue) ← push we.rhs step visited queue
      let mut failed : Array (MessageData × Expr) := #[]
      for ef in (F.execFrames.getD key #[]).reverse do
        if let some mTgt := ef.targetMem? then
          if visited.contains (memKey mTgt) then continue
        match ← applyExecFrame F cache ef with
        | .ok (rhs, pf) =>
          let nKey := memKey rhs
          unless visited.contains nKey do
            let step ← mkExpectedTypeHint pf (← mkEq cur rhs)
            (visited, queue) ← push rhs step visited queue
        | .error (some p) => failed := failed.push (ef.name, p)
        | .error none => pure ()
      if !failed.isEmpty then
        recordStuck cache cur failed
      for we in weqs do
        if !we.forward then
          let nKey := memKey we.rhs
          unless visited.contains nKey do
            let step ← mkExpectedTypeHint we.proof (← mkEq cur we.rhs)
            (visited, queue) ← push we.rhs step visited queue
    return (queue, visited)
  if !m₁.hasExprMVar && !m₂.hasExprMVar then
    if ← withReducible (isDefEq m₁ m₂) then
      return some (← mkEqRefl m₁)
  let (q₁, v₁) ← expand m₁
  if let some (mHit, p₁) := v₁[memKey m₂]? then
    if ← isDefEq mHit m₂ then
      return some (← mkExpectedTypeHint p₁ (← mkEq m₁ m₂))
  let (q₂, _) ← expand m₂
  for (mB, pB) in q₂ do
    if let some (mA, pA) := v₁[memKey mB]? then
      if ← isDefEq mA mB then
        let pf ← mkEqTrans pA (← mkEqSymm pB)
        return some (← mkExpectedTypeHint pf (← mkEq m₁ m₂))
  for (mA, pA) in q₁ do
    for (mB, pB) in q₂ do
      if !mA.hasExprMVar && !mB.hasExprMVar then
        if ← withReducible (isDefEq mA mB) then
          let pf ← mkEqTrans pA (← mkEqSymm pB)
          return some (← mkExpectedTypeHint pf (← mkEq m₁ m₂))
  return none

/-- Single deterministic reduction across `Data.write` / `Function.update` at a concrete read
`m a`, using `Function.update_self` and `Function.update_of_ne` directly. -/
private meta def stepWrite? (F : Facts) (cache : IO.Ref Cache) (m a : Expr) :
    MetaM (Except (MessageData × Expr) (Option (Expr × Expr × Bool))) := do
  let m' := m.cleanupAnnotations
  let d? : Option Expr := match_expr m' with
    | Data.mem _ d => some d
    | _ => match m' with | .proj ``Data 1 d => some d | _ => none
  let some d := d?
    | if isNatUpdate m' then
        let α := m'.getArg! 0
        let β := m'.getArg! 1
        let inst := m'.getArg! 2
        let m₀ := m'.getArg! 3
        let b := m'.getArg! 4
        let v := m'.getArg! 5
        let sameAddr ← if a == b then pure true else withReducible (isDefEq a b)
        if sameAddr then
          let pf ← mkAppOptM ``Function.update_self #[some α, some β, some inst, some b, some v,
            some m₀]
          return .ok (some (v, ← mkExpectedTypeHint pf (← mkEq (mkApp m a) v), true))
        let neProp := mkNatNe a b
        if let some hne ← discharge F cache neProp then
          let pf ← mkAppOptM ``Function.update_of_ne
            #[some α, some β, some inst, some a, some b, some hne, some v, some m₀]
          return .ok (some (mkApp m₀ a, ← mkExpectedTypeHint pf (mkNatEq (mkApp m a) (mkApp m₀ a)),
            false))
        let eqProp := mkNatEq a b
        if let some heq ← discharge F cache eqProp then
          let p1 ← mkCongrArg m' heq
          let p2 ← mkAppOptM ``Function.update_self #[some α, some β, some inst, some b, some v,
            some m₀]
          let pf ← mkEqTrans p1 p2
          return .ok (some (v, ← mkExpectedTypeHint pf (mkNatEq (mkApp m a) v), true))
        return .error (m!"write at {b}", neProp)
      return .ok none
  let_expr Data.write r' x b v := d.cleanupAnnotations | return .ok none
  let sameAddr ← if a == b then pure true else withReducible (isDefEq a b)
  if sameAddr then
    let pf := mkApp4 (mkConst ``Data.write_mem_self) r' x b v
    return .ok (some (v, ← mkExpectedTypeHint pf (mkNatEq (mkApp m a) v), true))
  let neProp := mkNatNe a b
  if let some hne ← discharge F cache neProp then
    let pf := mkAppN (mkConst ``Data.write_mem_of_ne) #[r', x, b, a, hne, v]
    let nxt := mkApp2 (mkConst ``Data.mem) r' x |>.app a
    return .ok (some (nxt, ← mkExpectedTypeHint pf (mkNatEq (mkApp m a) nxt), false))
  let eqProp := mkNatEq a b
  if let some heq ← discharge F cache eqProp then
    let pf := mkAppN (mkConst ``Data.write_mem_of_eq) #[r', x, b, a, heq, v]
    return .ok (some (v, ← mkExpectedTypeHint pf (mkNatEq (mkApp m a) v), true))
  return .error (m!"write at {b}", neProp)

/-- Result of expanding all memory reads reachable from `start = m₀ a`. -/
private meta structure Reach where
  /-- Reachable reads: canonical `(m, a)` → `(expr, proof : start = expr)`. -/
  reads : Std.HashMap Expr (Expr × Expr) := {}
  /-- Ordered list of visited read expressions `(m, a, fullExpr, proof)`. -/
  readList : Array (Expr × Expr × Expr × Expr) := #[]
  /-- Discovered non-read values `(val, proof : start = val)`. -/
  values : Array (Expr × Expr) := #[]

/-- Check a concrete `CellVal` list against read `m a`. If `arith := false`, checks only syntactic /
reducible defeq address matches (fast, no `omega`). If `arith := true`, checks the remaining
entries via `discharge` of `a = cv.addr`. -/
private meta def matchingCellVals (F : Facts) (cache : IO.Ref Cache) (m a : Expr)
    (arith : Bool) : MetaM (Array (Expr × Expr)) := do
  let cvs := (F.cellVals.getD (memKey m) #[]).reverse
  let mut hits : Array (Expr × Expr) := #[]
  let read := mkApp m a
  for cv in cvs do
    let isExact ← if a == cv.addr then pure true else withReducible (isDefEq a cv.addr)
    if !arith then
      if isExact then
        let pf ← mkExpectedTypeHint cv.proof (← mkEq read cv.val)
        hits := hits.push (cv.val, pf)
    else if !isExact then
      let eqProp ← mkEq a cv.addr
      if let some heq ← discharge F cache eqProp then
        let congrPf ← mkCongrArg m heq
        let pf ← mkEqTrans congrPf (← mkExpectedTypeHint cv.proof (← mkEq (mkApp m cv.addr) cv.val))
        hits := hits.push (cv.val, pf)
  return hits

/-- Check indexed slice equations `∀ xs, m pat = val` against read `m a`. -/
private meta def matchingSliceVals (F : Facts) (cache : IO.Ref Cache) (m a : Expr) :
    MetaM (Array (Expr × Expr) × Array (MessageData × Expr)) := do
  let svs := (F.sliceVals.getD (memKey m) #[]).reverse
  let mut hits : Array (Expr × Expr) := #[]
  let mut failed : Array (MessageData × Expr) := #[]
  let read := mkApp m a
  for sv in svs do
    let res ← withNewMCtxDepth do
      let (xs, _, body) ← forallMetaTelescope sv.type
      let some (_, lhs, rhs) := body.cleanupAnnotations.eq? | return Except.error none
      let ok ← withReducible (isDefEq lhs read)
      let ok ← if ok then pure true else
        match lhs.cleanupAnnotations with
        | .app mL aL =>
          let sameMem ← if memKey mL == memKey m then pure true
            else isDefEq (canonMem mL) (canonMem m)
          if sameMem then
            withReducible (isDefEq aL a)
          else pure false
        | _ => pure false
      unless ok do return Except.error none
      for x in xs do
        let x' ← instantiateMVars x
        unless x'.isMVar do continue
        let p ← instantiateMVars (← inferType x')
        unless ← isProp p do return Except.error none
        let some h ← discharge F cache p | return Except.error (some p)
        x'.mvarId!.assign h
      let pf ← instantiateMVars (mkAppN sv.proof xs)
      let rhs' ← instantiateMVars rhs
      return Except.ok (rhs', ← mkExpectedTypeHint pf (← mkEq read rhs'))
    match res with
    | .ok hit => hits := hits.push hit
    | .error (some p) => failed := failed.push (sv.name, p)
    | .error none => pure ()
  return (hits, failed)

/-- Core two-phase BFS loop over `reach.readList` starting from index `startIdx`: exhausts cheap
edges (`CellVal` exact match, `Data.havoc`, `WholeEq`, `stepStateDef?`, `stepWrite?`) before
pointwise `Frame`s, `ExecFrame`s, and polymorphic pattern frames. -/
private meta def runReadBFS (F : Facts) (cache : IO.Ref Cache) (start : Expr)
    (target? : Option Expr) (maxReads : ℕ) (reach : Reach) (startIdx : ℕ) :
    MetaM (Option Expr × Reach) := do
  let mut reach := reach
  let keyOf (m a : Expr) : Expr := mkApp (memKey m) a.cleanupAnnotations
  let checkTarget (e pf : Expr) : MetaM (Option Expr) := do
    let some tgt := target? | return none
    if ← withReducible (isDefEq e tgt) then
      return some (← mkExpectedTypeHint pf (mkNatEq start tgt))
    return none
  let mut cheapIdx := startIdx
  let mut frameIdx := startIdx
  let mut advancedArr : Array Bool := Array.replicate reach.readList.size false
  let mut failedArr : Array (Array (MessageData × Expr)) := Array.replicate reach.readList.size #[]
  let enqueueVal (pCur v stepPf : Expr) (r : Reach)
      (advA : Array Bool) (failA : Array (Array (MessageData × Expr))) :
      MetaM (Option Expr × Reach × Array Bool × Array (Array (MessageData × Expr))) := do
    let pTotal ← mkEqTrans pCur stepPf
    if let some hit ← checkTarget v pTotal then return (some hit, r, advA, failA)
    if let some (m', a') := readMem? F v then
      let k := keyOf m' a'
      if r.reads.contains k then return (none, r, advA, failA)
      let r' := { r with
        reads := r.reads.insert k (v, pTotal)
        readList := r.readList.push (m', a', v, pTotal) }
      return (none, r', advA.push false, failA.push #[])
    else
      return (none, { r with values := r.values.push (v, pTotal) }, advA, failA)
  let enqueueRead (cur pCur m' a' stepPf : Expr) (r : Reach)
      (advA : Array Bool) (failA : Array (Array (MessageData × Expr))) :
      MetaM (Option Expr × Reach × Array Bool × Array (Array (MessageData × Expr))) := do
    let m' := canonMem m'
    let k := keyOf m' a'
    if r.reads.contains k then return (none, r, advA, failA)
    let nxt := mkApp m' a'
    let stepPf ← mkExpectedTypeHint stepPf (mkNatEq cur nxt)
    let pTotal ← mkEqTrans pCur stepPf
    if let some hit ← checkTarget nxt pTotal then return (some hit, r, advA, failA)
    let r' := { r with
      reads := r.reads.insert k (nxt, pTotal)
      readList := r.readList.push (m', a', nxt, pTotal) }
    return (none, r', advA.push false, failA.push #[])
  while (cheapIdx < reach.readList.size || frameIdx < reach.readList.size) &&
      reach.readList.size ≤ maxReads do
    if cheapIdx < reach.readList.size then
      let idx := cheapIdx
      let (m, a, cur, pCur) := reach.readList[idx]!
      cheapIdx := cheapIdx + 1
      let mCanon := canonMem m
      let mKey := memKey m
      let mut advanced := advancedArr[idx]!
      let mut failed := failedArr[idx]!
      -- 1. Concrete `CellVal` equations `m b = v` (exact address match only; arithmetic deferred)
      for (v, step) in ← matchingCellVals F cache mCanon a false do
        let step' ← mkExpectedTypeHint step (mkNatEq cur v)
        let (hit?, r', aA, fA) ← enqueueVal pCur v step' reach advancedArr failedArr
        reach := r'; advancedArr := aA; failedArr := fA
        if hit?.isSome then return (hit?, reach)
        advanced := true
      -- 2. `Data.havoc` memory unwrap `(x.havoc c v mem).mem = mem` (zero arithmetic)
      if let some (mNext, pf) ← stepHavocMem? mCanon then
        unless reach.reads.contains (keyOf mNext a) do
          let step ← mkCongrFun (← mkExpectedTypeHint pf (← mkEq mCanon mNext)) a
          let step' ← mkExpectedTypeHint step (mkNatEq cur (mkApp mNext a))
          let (hit?, r', aA, fA) ← enqueueRead cur pCur mNext a step' reach advancedArr failedArr
          reach := r'; advancedArr := aA; failedArr := fA
          if hit?.isSome then return (hit?, reach)
        advanced := true
      -- 3. `WholeEq` edges (forward first; zero arithmetic, skip already visited)
      let weqs := (F.wholeEqs.getD mKey #[]).reverse
      for we in weqs do
        if we.forward then
          unless reach.reads.contains (keyOf we.rhs a) do
            let step ← mkCongrFun (← mkExpectedTypeHint we.proof (← mkEq mCanon we.rhs)) a
            let step' ← mkExpectedTypeHint step (mkNatEq cur (mkApp we.rhs a))
            let (hit?, r', aA, fA) ← enqueueRead cur pCur we.rhs a step' reach advancedArr failedArr
            reach := r'; advancedArr := aA; failedArr := fA
            if hit?.isSome then return (hit?, reach)
          advanced := true
      -- 4. Unfold `let` / `unfoldDefs` / `Prod` projection on state `s` or memory `m` (zero arith)
      if let some m' ← stepStateDef? F.unfoldDefs mCanon then
        unless reach.reads.contains (keyOf m' a) do
          let nxt := mkApp m' a
          let step ← mkExpectedTypeHint (← mkEqRefl cur) (mkNatEq cur nxt)
          let (hit?, r', aA, fA) ← enqueueRead cur pCur m' a step reach advancedArr failedArr
          reach := r'; advancedArr := aA; failedArr := fA
          if hit?.isSome then return (hit?, reach)
        advanced := true
      -- 5. Reverse `WholeEq` edges (zero arithmetic, skip already visited)
      for we in weqs do
        if !we.forward then
          unless reach.reads.contains (keyOf we.rhs a) do
            let step ← mkCongrFun (← mkExpectedTypeHint we.proof (← mkEq mCanon we.rhs)) a
            let step' ← mkExpectedTypeHint step (mkNatEq cur (mkApp we.rhs a))
            let (hit?, r', aA, fA) ← enqueueRead cur pCur we.rhs a step' reach advancedArr failedArr
            reach := r'; advancedArr := aA; failedArr := fA
            if hit?.isSome then return (hit?, reach)
          advanced := true
      -- 6. `Data.write` / `Function.update`
      match ← stepWrite? F cache mCanon a with
      | .ok (some (rhs, step, isVal)) =>
        let step' ← mkExpectedTypeHint step (mkNatEq cur rhs)
        let (hit?, r', aA, fA) ← if isVal then
            enqueueVal pCur rhs step' reach advancedArr failedArr
          else
            match rhs.cleanupAnnotations with
            | .app m' a' => enqueueRead cur pCur m' a' step' reach advancedArr failedArr
            | _ => enqueueVal pCur rhs step' reach advancedArr failedArr
        reach := r'; advancedArr := aA; failedArr := fA
        if hit?.isSome then return (hit?, reach)
        advanced := true
      | .ok none => pure ()
      | .error f => failed := failed.push f
      advancedArr := advancedArr.set! idx advanced
      failedArr := failedArr.set! idx failed
    else
      let idx := frameIdx
      let (m, a, cur, pCur) := reach.readList[idx]!
      frameIdx := frameIdx + 1
      let mCanon := canonMem m
      let mKey := memKey m
      let mut advanced := advancedArr[idx]!
      let mut failed := failedArr[idx]!
      -- 7. Pointwise `Frame`s `∀ xs, m' pat = m pat` (skip if destination is already visited)
      for f in (F.frames.getD mKey #[]).reverse do
        if let some mTgt := f.targetMem? then
          if reach.reads.contains (keyOf mTgt a) then
            advanced := true
            continue
        match ← applyFrame F cache f (mkApp mCanon a) with
        | .ok (rhs, step) =>
          let step' ← mkExpectedTypeHint step (mkNatEq cur rhs)
          let (hit?, r', aA, fA) ← match rhs.cleanupAnnotations with
            | .app m' a' => enqueueRead cur pCur m' a' step' reach advancedArr failedArr
            | _ => enqueueVal pCur rhs step' reach advancedArr failedArr
          reach := r'; advancedArr := aA; failedArr := fA
          if hit?.isSome then return (hit?, reach)
          advanced := true
        | .error (some p) => failed := failed.push (f.name, p)
        | .error none => pure ()
      -- 8. Lazy `ExecFrame` (`J.mem_eq` for store-free code; skip if destination already visited)
      for ef in (F.execFrames.getD mKey #[]).reverse do
        if let some mTgt := ef.targetMem? then
          if reach.reads.contains (keyOf mTgt a) then
            advanced := true
            continue
        match ← applyExecFrame F cache ef with
        | .ok (mNext, pf) =>
          let step ← mkCongrFun (← mkExpectedTypeHint pf (← mkEq mCanon mNext)) a
          let step' ← mkExpectedTypeHint step (mkNatEq cur (mkApp mNext a))
          let (hit?, r', aA, fA) ← enqueueRead cur pCur mNext a step' reach advancedArr failedArr
          reach := r'; advancedArr := aA; failedArr := fA
          if hit?.isSome then return (hit?, reach)
          advanced := true
        | .error (some p) => failed := failed.push (ef.name, p)
        | .error none => pure ()
      -- 9. User-supplied polymorphic pattern frames (from `mem_frame [lem]`)
      for f in F.patternFrames do
        match ← applyFrame F cache f (mkApp mCanon a) with
        | .ok (rhs, step) =>
          let step' ← mkExpectedTypeHint step (mkNatEq cur rhs)
          let (hit?, r', aA, fA) ← match rhs.cleanupAnnotations with
            | .app m' a' => enqueueRead cur pCur m' a' step' reach advancedArr failedArr
            | _ => enqueueVal pCur rhs step' reach advancedArr failedArr
          reach := r'; advancedArr := aA; failedArr := fA
          if hit?.isSome then return (hit?, reach)
          advanced := true
        | .error (some p) => failed := failed.push (f.name, p)
        | .error none => pure ()
      if !advanced then
        recordStuck cache cur failed
      else if !failed.isEmpty && reach.readList.size == frameIdx && reach.values.isEmpty then
        recordStuck cache cur failed
  return (none, reach)

/-- Deferred pass over `reach.readList`: first quantified `SliceVal` equations `∀ xs, m pat = v`,
then `CellVal` equations whose address requires arithmetic (`a = cv.addr`). Whenever a slice or
arithmetic cell equation yields another tracked memory read (e.g. a shifted copy chain
`y.mem (dst + i) = x.mem (src + i)`), it enqueues that read and resumes two-phase BFS up to
`maxReads`. Kept separate from the fast frame/whole-memory BFS so frame-only goals avoid
discharging unrelated slice invariants. -/
private meta def expandDeferredVals (F : Facts) (cache : IO.Ref Cache) (start : Expr)
    (reach : Reach) (target? : Option Expr := none) (maxReads : ℕ := 64) :
    MetaM (Option Expr × Reach) := do
  let mut reach := reach
  let keyOf (m a : Expr) : Expr := mkApp (memKey m) a.cleanupAnnotations
  let checkTarget (e pf : Expr) : MetaM (Option Expr) := do
    let some tgt := target? | return none
    if ← withReducible (isDefEq e tgt) then
      return some (← mkExpectedTypeHint pf (mkNatEq start tgt))
    return none
  let pushValOrRead (pCur v step' : Expr) (r : Reach) : MetaM (Option Expr × Reach) := do
    let pTotal ← mkEqTrans pCur step'
    if let some hit ← checkTarget v pTotal then return (some hit, r)
    if let some (m', a') := readMem? F v then
      let k := keyOf m' a'
      if r.reads.contains k then return (none, r)
      return (none, { r with
        reads := r.reads.insert k (v, pTotal)
        readList := r.readList.push (m', a', v, pTotal) })
    return (none, { r with values := r.values.push (v, pTotal) })
  let mut defIdx := 0
  while defIdx < reach.readList.size && reach.readList.size ≤ maxReads do
    let curSize := reach.readList.size
    for i in [defIdx:curSize] do
      let (m, a, cur, pCur) := reach.readList[i]!
      let mCanon := canonMem m
      let (sliceHits, sliceFailed) ← matchingSliceVals F cache mCanon a
      for (v, step) in sliceHits do
        let step' ← mkExpectedTypeHint step (mkNatEq cur v)
        let (hit?, r') ← pushValOrRead pCur v step' reach
        reach := r'
        if hit?.isSome then return (hit?, reach)
      if !sliceHits.isEmpty then
        clearEmptyStuck cache cur
      else if !sliceFailed.isEmpty then
        recordStuck cache cur sliceFailed
    for i in [defIdx:curSize] do
      let (m, a, cur, pCur) := reach.readList[i]!
      let mCanon := canonMem m
      let cellHits ← matchingCellVals F cache mCanon a true
      for (v, step) in cellHits do
        let step' ← mkExpectedTypeHint step (mkNatEq cur v)
        let (hit?, r') ← pushValOrRead pCur v step' reach
        reach := r'
        if hit?.isSome then return (hit?, reach)
      if !cellHits.isEmpty then
        clearEmptyStuck cache cur
    defIdx := curSize
    if reach.readList.size > curSize then
      let (hit?, r') ← runReadBFS F cache start target? maxReads reach curSize
      reach := r'
      if hit?.isSome then return (hit?, reach)
  return (none, reach)

/-- Explore memory reads reachable from `start = m₀ a₀` with bounded BFS. Zero-arithmetic edges
(`CellVal` exact match, `Data.havoc`, `WholeEq`, `stepStateDef?`) run before `stepWrite?`,
pointwise `Frame`s, and `ExecFrame`s, and already-reached target memories are skipped before
discharging frame premises or `Code.StoreFree`. -/
private meta def exploreRead (F : Facts) (cache : IO.Ref Cache) (m₀ a₀ : Expr)
    (target? : Option Expr := none) (maxReads : ℕ := 64) (runDeferred : Bool := true) :
    MetaM (Option Expr × Reach) := do
  let start := mkApp m₀ a₀
  let initPf ← mkEqRefl start
  let keyOf (m a : Expr) : Expr := mkApp (memKey m) a.cleanupAnnotations
  let initReach : Reach := {
    reads := ({} : Std.HashMap Expr (Expr × Expr)).insert (keyOf m₀ a₀) (start, initPf)
    readList := #[(m₀, a₀, start, initPf)] }
  let (hit?, reach) ← runReadBFS F cache start target? maxReads initReach 0
  if hit?.isSome then return (hit?, reach)
  if runDeferred then
    return ← expandDeferredVals F cache start reach target? maxReads
  return (none, reach)

/-- Try to connect two Nat expressions `lhs` and `rhs` when at least one is a memory read. -/
private meta def solveNatEq? (F : Facts) (cache : IO.Ref Cache) (lhs rhs : Expr) :
    MetaM (Option Expr) := do
  let lhs0 := lhs
  let rhs0 := rhs
  let lhs ← unfoldHeadDefs F.unfoldDefs lhs
  let rhs ← unfoldHeadDefs F.unfoldDefs rhs
  let finish (pf : Expr) : MetaM (Option Expr) := do
    return some (← mkExpectedTypeHint pf (mkNatEq lhs0 rhs0))
  if !lhs.hasExprMVar && !rhs.hasExprMVar then
    if ← isDefEq lhs rhs then
      return ← finish (← mkEqRefl lhs)
  let meetReads (rL rR : Reach) : MetaM (Option Expr) := do
    let tryAddrMatch (m1 a1 p1 a2 p2 : Expr) : MetaM (Option Expr) := do
      let sameAddr ← if a1 == a2 then pure true else withReducible (isDefEq a1 a2)
      if sameAddr then
        let p1' ← mkExpectedTypeHint p1 (mkNatEq lhs (mkApp m1 a1))
        let p2' ← mkExpectedTypeHint p2 (mkNatEq rhs (mkApp m1 a1))
        return some (← mkEqTrans p1' (← mkEqSymm p2'))
      let eqProp := mkNatEq a1 a2
      if let some ha ← discharge F cache eqProp then
        let mid ← mkCongrArg (canonMem m1) ha
        let p1' ← mkExpectedTypeHint p1 (mkNatEq lhs (mkApp (canonMem m1) a1))
        let p2' ← mkExpectedTypeHint p2 (mkNatEq rhs (mkApp (canonMem m1) a2))
        return some (← mkEqTrans p1' (← mkEqTrans mid (← mkEqSymm p2')))
      return none
    -- Pass 1: exact / concrete memory pairs (never mutating metavariables).
    for (m1, a1, _, p1) in rL.readList do
      for (m2, a2, _, p2) in rR.readList do
        let eqMem ← if memKey m1 == memKey m2 then pure true
          else if !m1.hasExprMVar && !m2.hasExprMVar then
            withReducible (isDefEq (canonMem m1) (canonMem m2))
          else pure false
        if eqMem then
          if let some pf ← tryAddrMatch m1 a1 p1 a2 p2 then
            return some pf
    -- Pass 2: structured metavariable patterns (e.g. `Data.havoc _ _ v₁ _`), transactionally
    -- rolled back unless the pair closes the goal completely (zero mvar leaks on failure).
    if lhs.hasExprMVar || rhs.hasExprMVar then
      for (m1, a1, _, p1) in rL.readList do
        for (m2, a2, _, p2) in rR.readList do
          if (m1.hasExprMVar || m2.hasExprMVar) && !(m1.hasExprMVar && m2.hasExprMVar) &&
              !m1.cleanupAnnotations.isMVar && !m2.cleanupAnnotations.isMVar then
            let sPair ← saveState
            if ← withReducible (isDefEq (canonMem m1) (canonMem m2)) then
              let m1' ← instantiateMVars m1
              let a1' ← instantiateMVars a1
              let a2' ← instantiateMVars a2
              if let some pf ← tryAddrMatch m1' a1' p1 a2' p2 then
                return some pf
            sPair.restore
    return none
  let lRead? := readMem? F lhs
  let rRead? := readMem? F rhs
  match lRead?, rRead? with
  | some (mL, aL), some (mR, aR) =>
    let tgtR? := if rhs.hasExprMVar then none else some rhs
    let (hit?, rL) ← exploreRead F cache mL aL (target? := tgtR?) (runDeferred := false)
    if let some pf := hit? then return ← finish pf
    let tgtL? := if lhs.hasExprMVar then none else some lhs
    let (hitR?, rR) ← exploreRead F cache mR aR (target? := tgtL?) (runDeferred := false)
    if let some pf := hitR? then return ← finish (← mkEqSymm pf)
    if let some pf ← meetReads rL rR then return ← finish pf
    for (v1, p1) in rL.values do
      for (v2, p2) in rR.values do
        if !v1.hasExprMVar && !v2.hasExprMVar then
          if ← isDefEq v1 v2 then
            return ← finish (← mkEqTrans p1 (← mkEqSymm p2))
    let nL := rL.readList.size
    let nR := rR.readList.size
    let (hitL2?, rL) ← expandDeferredVals F cache (mkApp mL aL) rL (target? := tgtR?)
    if let some pf := hitL2? then return ← finish pf
    let (hitR2?, rR) ← expandDeferredVals F cache (mkApp mR aR) rR (target? := tgtL?)
    if let some pf := hitR2? then return ← finish (← mkEqSymm pf)
    if rL.readList.size > nL || rR.readList.size > nR then
      if let some pf ← meetReads rL rR then return ← finish pf
    for (v1, p1) in rL.values do
      for (v2, p2) in rR.values do
        if !v1.hasExprMVar && !v2.hasExprMVar then
          if ← isDefEq v1 v2 then
            return ← finish (← mkEqTrans p1 (← mkEqSymm p2))
    return none
  | some (mL, aL), none =>
    let isOpenMVar := rhs.cleanupAnnotations.isMVar
    let target? := if rhs.hasExprMVar then none else some rhs
    let (hit?, rL) ← exploreRead F cache mL aL (target? := target?) (runDeferred := false)
    if let some pf := hit? then return ← finish pf
    for (v, p) in rL.values do
      if isOpenMVar || !rhs.hasExprMVar then
        if ← isDefEq v rhs then
          return ← finish (← mkExpectedTypeHint p (mkNatEq lhs rhs))
    let (hit2?, rL) ← expandDeferredVals F cache (mkApp mL aL) rL (target? := target?)
    if let some pf := hit2? then return ← finish pf
    for (v, p) in rL.values do
      if isOpenMVar || !rhs.hasExprMVar then
        if ← isDefEq v rhs then
          return ← finish (← mkExpectedTypeHint p (mkNatEq lhs rhs))
    if !rhs.hasExprMVar then
      for (v, p) in rL.values do
        if let some hv ← discharge F cache (mkNatEq v rhs) then
          return ← finish (← mkEqTrans p hv)
      for (_, _, e, p) in rL.readList do
        if ← isDefEq e rhs then
          return ← finish (← mkExpectedTypeHint p (mkNatEq lhs rhs))
    return none
  | none, some (mR, aR) =>
    let isOpenMVar := lhs.cleanupAnnotations.isMVar
    let target? := if lhs.hasExprMVar then none else some lhs
    let (hit?, rR) ← exploreRead F cache mR aR (target? := target?) (runDeferred := false)
    if let some pf := hit? then return ← finish (← mkEqSymm pf)
    for (v, p) in rR.values do
      if isOpenMVar || !lhs.hasExprMVar then
        if ← isDefEq v lhs then
          return ← finish (← mkEqSymm (← mkExpectedTypeHint p (mkNatEq rhs lhs)))
    let (hit2?, rR) ← expandDeferredVals F cache (mkApp mR aR) rR (target? := target?)
    if let some pf := hit2? then return ← finish (← mkEqSymm pf)
    for (v, p) in rR.values do
      if isOpenMVar || !lhs.hasExprMVar then
        if ← isDefEq v lhs then
          return ← finish (← mkEqSymm (← mkExpectedTypeHint p (mkNatEq rhs lhs)))
    if !lhs.hasExprMVar then
      for (v, p) in rR.values do
        if let some hv ← discharge F cache (mkNatEq lhs v) then
          return ← finish (← mkEqTrans hv (← mkEqSymm p))
      for (_, _, e, p) in rR.readList do
        if ← isDefEq e lhs then
          return ← finish (← mkEqSymm (← mkExpectedTypeHint p (mkNatEq rhs lhs)))
    return none
  | none, none => return none

/-- Single-path `simp` step used when memory reads/maps occur *inside* a compound expression
(e.g. `some (y.mem a) = some (x.mem a)` or `TableRep ... y.mem`). -/
private meta def frameSimpStep (F : Facts) (cache : IO.Ref Cache) (e : Expr) :
    SimpM Simp.Step := do
  let isMem ← if isTrackedMem F e then isMemType (← inferType e) else pure false
  if isMem then
    let mut cur := e
    let mut proof? : Option Expr := none
    let mut visited : Std.HashSet Expr := {}
    let mut changed := false
    let push (proof? : Option Expr) (h : Expr) : MetaM (Option Expr) :=
      match proof? with
      | none => return some h
      | some p => return some (← mkEqTrans p h)
    repeat
      let k := canonMem cur
      if k != cur.cleanupAnnotations then
        cur := k
        changed := true
      let mK := memKey cur
      if visited.contains mK then break
      visited := visited.insert mK
      if let some (nxt, pf) ← stepHavocMem? cur then
        proof? ← push proof? (← mkExpectedTypeHint pf (← mkEq cur nxt))
        cur := nxt
        continue
      if let some we := (F.wholeEqs.getD mK #[]).reverse.find? (·.forward) then
        proof? ← push proof? (← mkExpectedTypeHint we.proof (← mkEq cur we.rhs))
        cur := we.rhs
        continue
      let mut execNext? := none
      for ef in (F.execFrames.getD mK #[]).reverse do
        match ← applyExecFrame F cache ef with
        | .ok (rhs, pf) => execNext? := some (rhs, pf); break
        | .error _ => pure ()
      if let some (rhs, pf) := execNext? then
        proof? ← push proof? (← mkExpectedTypeHint pf (← mkEq cur rhs))
        cur := rhs
        continue
      if let some nxt ← stepStateDef? F.unfoldDefs cur then
        cur := nxt
        changed := true
        continue
      break
    if proof?.isNone && !changed then return .continue
    return .visit { expr := cur, proof? }
  let some (m, a) := readMem? F e | return .continue
  let (_, r) ← exploreRead F cache m a
  if let some (v, pf) := r.values[0]? then
    return .done { expr := v, proof? := some pf }
  if !r.readList.isEmpty then
    let (lastM, lastA, lastE, lastPf) := r.readList.back!
    let canonE := mkApp (canonMem lastM) lastA
    if canonE != e then
      let pf ← if canonE == lastE then pure lastPf
        else mkExpectedTypeHint lastPf (← mkEq e canonE)
      return .done { expr := canonE, proof? := some pf }
  return .continue

/-- Decompose a goal through `And`, `Prop`-valued structures, and user-selected `unfoldDefs`
`Prop` definitions, plus `Modifies` / `Set.EqOn` / universal quantifiers. -/
meta partial def decompose (unfoldDefs : NameSet) (g : MVarId) :
    MetaM (Array MVarId) := g.withContext do
  let (_, g) ← g.intros
  g.withContext do
    let tgt0 ← instantiateMVars (← g.getType)
    let tgtZ := headZeta tgt0
    let g ← if tgtZ != tgt0 then g.replaceTargetDefEq tgtZ else pure g
    let tgt ← instantiateMVars (← g.getType)
    if tgt.isAppOfArity ``Modifies 3 then
      if let some tgt' ← withAtLeastTransparency .default <| unfoldDefinition? tgt then
        return ← decompose unfoldDefs (← g.replaceTargetDefEq tgt')
    if tgt.isAppOfArity ``Set.EqOn 5 then
      if let some tgt' ← withAtLeastTransparency .default <| unfoldDefinition? tgt then
        return ← decompose unfoldDefs (← g.replaceTargetDefEq tgt')
    if let .const c _ := tgt.getAppFn then
      if ← isMatcher c then
        let tgt' ← withAtLeastTransparency .default <| whnf tgt
        if tgt' != tgt then
          return ← decompose unfoldDefs (← g.replaceTargetDefEq tgt')
    if let .const c _ := tgt.getAppFn then
      if unfoldDefs.contains c then
        if let some tgt' ← unfoldHeadDef? unfoldDefs tgt then
          return ← decompose unfoldDefs (← g.replaceTargetDefEq tgt')
    let tgtW ← whnfR tgt
    let .const c _ := tgtW.getAppFn | return #[g]
    let env ← getEnv
    if c == ``And then
      let some gs ← tryMeta? g.constructor | return #[g]
      return (← gs.toArray.mapM (decompose unfoldDefs)).flatten
    unless c != ``Iff && isStructure env c && !isClass env c do return #[g]
    let some info := env.find? c | return #[g]
    unless info.type.getForallBody.isProp do return #[g]
    let some gs ← tryMeta? g.constructor | return #[g]
    return (← gs.toArray.mapM (decompose unfoldDefs)).flatten

/-- Close an atomic subgoal `g`, reusing an already scanned parent context (`base?`) and
`baseLCtx`-guarded `Code.StoreFree` cache across sibling subgoals of `decompose`. -/
private meta partial def closeAtomicWithBase (unfoldDefs : NameSet)
    (hints : Array (Expr × MessageData × Bool))
    (base? : Option (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool)))
    (sharedStoreFree? : Option (LocalContext × IO.Ref (Std.HashMap Expr (Option Expr))))
    (g : MVarId) :
    MetaM (Option (Expr × Expr × Array (Expr × Array (MessageData × Expr)))) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  if let some h ← WP.Exec.assumption? tgt then
    g.assign h
    return none
  let (F, _, _, hasNewSF) ← scan unfoldDefs hints base?
  let initSF ← match sharedStoreFree? with
    | some (_, ref) =>
      let m ← ref.get
      if hasNewSF then
        pure (m.fold (init := ({} : Std.HashMap Expr (Option Expr))) fun acc k v =>
          if v.isSome then acc.insert k v else acc)
      else pure m
    | none => pure {}
  let cache ← IO.mkRef ({ storeFree := initSF } : Cache)
  let syncSF : MetaM Unit := do
    if let some (baseLCtx, ref) := sharedStoreFree? then
      let env ← getEnv
      let cur := (← cache.get).storeFree
      ref.modify fun shared =>
        cur.fold (init := shared) fun acc k v =>
          match v with
          | some pf =>
            if fvarsIn baseLCtx k && fvarsIn baseLCtx pf && constsInEnv env pf then
              acc.insert k (some pf)
            else acc
          | none =>
            if !hasNewSF && fvarsIn baseLCtx k then acc.insert k none else acc
  if let some (α, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    let lhs ← instantiateMVars lhs
    let rhs ← instantiateMVars rhs
    let isMemEq ← if !α.isConstOf ``Nat then isMemType α else pure false
    if isMemEq then
      if let some pf ← findWholeMemEq? F cache lhs rhs then
        syncSF
        g.assign (← mkExpectedTypeHint pf tgt)
        return none
      let sfSnap? ← sharedStoreFree?.mapM fun (_, ref) => ref.get
      let saved ← saveState
      if let some gBody ← tryMeta? (do
        let [g1] ← g.apply (mkConst ``funext [Level.one, Level.one]) | failure
        let (_, g1') ← g1.intro1
        return g1') then
        syncSF
        if (← closeAtomicWithBase unfoldDefs hints base? sharedStoreFree? gBody).isNone then
          return none
      saved.restore
      if let (some (_, ref), some snap) := (sharedStoreFree?, sfSnap?) then
        ref.set snap
      syncSF
      return some (tgt, tgt, (← cache.get).stuck)
    if α.isConstOf ``Nat then
      if let some pf ← solveNatEq? F cache lhs rhs then
        syncSF
        g.assign (← mkExpectedTypeHint pf tgt)
        return none
  let ctx ← Simp.mkContext (config := { maxSteps := 20000 })
    (congrTheorems := ← getSimpCongrTheorems)
  let (res, stats) ← Simp.main tgt ctx (methods := { pre := frameSimpStep F cache })
  Simp.reportDiag stats.diag
  let left := (← instantiateMVars res.expr).cleanupAnnotations
  if left != tgt.cleanupAnnotations then
    let g' ← applySimpResultToTarget g tgt res
    let tgt' ← instantiateMVars (← g'.getType)
    if let some h ← WP.Exec.assumption? tgt' then
      syncSF; g'.assign h; return none
    if let some (_, a, b) := tgt'.cleanupAnnotations.eq? then
      if ← isDefEq a b then
        syncSF; g'.assign (← mkEqRefl a); return none
    if let some (α, _, _) := tgt'.cleanupAnnotations.eq? then
      if α.isConstOf ``Nat then
        if let some h ← discharge F cache tgt' then
          syncSF; g'.assign h; return none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq d.type tgt') then
        syncSF; g'.assign d.toExpr; return none
    syncSF
    return some (tgt, tgt', (← cache.get).stuck)
  if let some (α, lhs, rhs) := tgt.cleanupAnnotations.eq? then
    if α.isConstOf ``Nat then
      let bestSide (e : Expr) : MetaM Expr := do
        match readMem? F e with
        | some (m, a) =>
          let (_, r) ← exploreRead F cache m a
          if let some (v, _) := r.values[0]? then
            return v
          else
            let (_, _, v, _) := r.readList.back!
            return v
        | none => return e
      let bestL ← bestSide lhs
      let bestR ← bestSide rhs
      if bestL != lhs || bestR != rhs then
        syncSF
        return some (tgt, mkNatEq bestL bestR, (← cache.get).stuck)
  syncSF
  return some (tgt, tgt, (← cache.get).stuck)

/-- Try to close a single atomic subgoal `g`. Returns `none` on success or `some (orig, left)`
plus stuck entries for diagnostics. -/
meta partial def closeAtomic (unfoldDefs : NameSet)
    (hints : Array (Expr × MessageData × Bool)) (g : MVarId) :
    MetaM (Option (Expr × Expr × Array (Expr × Array (MessageData × Expr)))) :=
  closeAtomicWithBase unfoldDefs hints none none g

/-- Attempt to close `g` with `mem_frame`, restoring the state and returning `false` on failure. -/
meta def tryProve (g : MVarId) (unfoldDefs : NameSet := {})
    (hints : Array (Expr × MessageData × Bool) := #[]) : MetaM Bool := do
  let saved ← saveState
  let ok ← try
    let baseLCtx ← g.withContext getLCtx
    let subgoals ← decompose unfoldDefs g
    let base? ← if subgoals.size > 1 then
        g.withContext do
          let (F, seen, memo, _) ← scan unfoldDefs hints
          pure (some (F, seen, memo))
      else pure none
    let sharedSF ← IO.mkRef ({} : Std.HashMap Expr (Option Expr))
    let mut good := true
    for sg in subgoals do
      if (← closeAtomicWithBase unfoldDefs hints base? (some (baseLCtx, sharedSF)) sg).isSome then
        good := false
        break
    pure good
  catch ex =>
    rethrowFatal ex
    pure false
  unless ok do saved.restore
  return ok

/-- Elaborate user-supplied `mem_frame [t₁, ...]` items into definition names to unfold and
explicit proof terms / polymorphic lemmas. -/
private meta def elabHints (args : Array Term) :
    TacticM (NameSet × Array (Expr × MessageData × Bool)) := do
  let mut defs : NameSet := {}
  let mut terms : Array (Expr × MessageData × Bool) := #[]
  let env ← getEnv
  for stx in args do
    let raw := stx.raw
    if raw.isIdent then
      let sIdent ← saveState
      let n ← try
        withoutRecover <| realizeGlobalConstNoOverloadWithInfo raw
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        sIdent.restore (restoreInfo := true)
        pure Name.anonymous
      if n != Name.anonymous then
        if let some info := env.find? n then
          match info with
          | .defnInfo _ | .opaqueInfo _ =>
            defs := defs.insert n
            continue
          | .thmInfo _ =>
            let c ← mkConstWithFreshMVarLevels n
            terms := terms.push (c, m!"{.ofConstName n}", true)
            continue
          | _ => sIdent.restore (restoreInfo := true)
    let e ← withMainContext <| elabTerm stx none
    let e ← instantiateMVars e
    terms := terms.push (e, m!"{stx}", true)
  return (defs, terms)

end MemFrame

/-- `mem_frame` proves a fact about memory after a sequence of stores or calls from the frames
among the hypotheses:

* an exact memory equality `z.mem = x.mem` (or `y.mem = m`);
* a single cell read `z.mem a = v`, `z.mem a = x.mem a`, or `z.mem a = ?v` (inferring `?v`);
* a quantified frame `∀ a, P₁ a → … → z.mem a = x.mem a`, `Set.EqOn z.mem x.mem R`, or
  `Modifies F x.mem z.mem`;
* an indexed slice equality `∀ i, P i → z.mem (base + i) = f i`;
* a conjunction or `Prop`-valued structure of any of the above (splitting fields recursively).

Optional hints `mem_frame [h₁, h₂, DefName]` supply either extra fact terms / polymorphic frame
lemmas (such as `insertMem_of_outside`) or `def` names to unfold when splitting goals and
hypotheses (such as `TableRep` or `restoreAfterHashInitData`).

It follows each memory map or read back through:

* whole-memory equations `h : y.mem = x.mem` and state equations `h : y = x`;
* store-free execution hypotheses `he : Exec w c x y n` / `ExecWithin w c x y T` (or any `J`
  with a `J.mem_eq` lemma), deciding `Code.StoreFree c` in the kernel when `c` is closed and
  structurally when `c` contains parameters;
* pointwise frames `∀ a, P a → y.mem a = x.mem a`, `Set.EqOn`, and `Modifies`;
* `Data.set`, `Data.comap`, `Data.extend`, `Data.havoc`, `Data.write`, `Function.update`, and
  `let`-bound states;
* concrete cell values `h : x.mem a = v` and indexed slice equations
  `∀ i, P i → x.mem (base + i) = f i`.

Frame premises (`a ≠ b`, `a < base ∨ base + n ≤ a`, `a ∉ b.footprint`, `a ∉ Finset.Ico l u`,
`a ∈ Set.Ico l u`, …) are discharged by closed evaluation, hypotheses, `omega`, and silent
`@[wram_arith]` unfolding without triggering `linter.unnecessaryWramOmega`. -/
syntax (name := memFrame) "mem_frame" (" [" term,* "]")? : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| mem_frame $[[$args,*]]?) => withMainContext do
    recordExtraModUse (isMeta := false) `Init.Omega
    let argArr := (args.map (·.getElems)).getD #[]
    let (unfoldDefs, hints) ← MemFrame.elabHints argArr
    let g0 ← getMainGoal
    let baseLCtx ← g0.withContext getLCtx
    let subgoals ← MemFrame.decompose unfoldDefs g0
    let base? ← if subgoals.size > 1 then
        g0.withContext do
          let (F, seen, memo, _) ← MemFrame.scan unfoldDefs hints
          pure (some (F, seen, memo))
      else pure none
    let sharedSF ← IO.mkRef ({} : Std.HashMap Expr (Option Expr))
    let mut failures :
        Array (MVarId × Expr × Expr × Array (Expr × Array (MessageData × Expr))) := #[]
    for g in subgoals do
      if let some (orig, left, stuck) ←
          MemFrame.closeAtomicWithBase unfoldDefs hints base? (some (baseLCtx, sharedSF)) g then
        failures := failures.push (g, orig, left, stuck)
    unless failures.isEmpty do
      let mut msg := m!"mem_frame: could not prove"
      for (g, orig, left, stuck) in failures do
        let part ← g.withContext do
          let mut sub := indentExpr orig
          unless left == orig do
            sub := sub ++ m!"\nFollowing the frames leaves{indentExpr left}"
          for (e, failed) in stuck do
            if failed.isEmpty then
              sub := sub ++ m!"\nNo hypothesis gives `{e}` or a frame of its memory."
            else
              for (f, p) in failed do
                sub := sub ++ m!"\n`{f}` does not give `{e}`: it needs{indentExpr p}"
          addMessageContext sub
        msg := msg ++ part
      throwError msg
    replaceMainGoal []

end Cslib.WordRAM

end
