/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Widths

/-!
# Tests of `CostedIR` through its public interface

This file is a `module` client with ordinary imports: it sees the public statements and the
exposed definitions of the two `CostedIR` modules, nothing else. Every check is an `example`, and
each example binds the expressions, signatures and interpretations it needs in its own statement.
Where a check does not depend on them, the base sorts, the signature of atomic operations and
its interpretation are arbitrary (the variables `B`, `S`, `O`, `OI`). The examples check:

1. evaluation and the cost annotations of concrete expressions, including the unit charge of an
   atomic operation declared at cost zero and map overheads;
2. the association lists that `Expr.mSet` produces (`mSetVal`): the updated key moves to the
   front, an absent key leaves a full map unchanged, and a map of capacity zero stays empty;
3. the dictionary contract on concrete lists: `MapWellFormed`, `MapEquiv`, and the laws
   `MapWellFormed.mSetVal`, `mapLookup_mSetVal`, `MapEquiv.length_eq`, and `MapEquiv.mSetVal`, on
   two lists that differ in order and are equivalent as maps;
4. comparators: semantic laws and the static-fragment guard;
5. `Expr.fits_eval_at` on a composite expression whose results are larger than its inputs;
6. the collection width bound, including empty collections and maps over capacity;
7. loop annotations for a bit-list sum, a stopping step, and a size-preserving atomic operation;
8. fixed-width `w = 64` decoupling of `OpSig.widthDelta` and `Expr.staticWidth` from `OpSig.cost`
   and map cost overheads.
-/

open Cslib Cslib.Computability.CostedIR

variable {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)

/-! ## 1. Evaluation and cost annotations -/

/-- A conditional over an unclamped fold. `Expr.costAt` charges only the arm taken (`5` on the
first arm, `11` on the second arm for a singleton list). -/
example :
    let e : Expr O [.bool, .nat] .nat :=
      .ite .v0 (.add .v1 (.nat 1)) (.foldrB (.cons .v1 .nil) (.nat 0) (.add .v0 .v1))
    e.eval OI (.cons true (.cons 5 .nil)) = 6 ∧ e.eval OI (.cons false (.cons 5 .nil)) = 5 ∧
      e.costAt OI (.cons true (.cons 5 .nil)) = 5 ∧
      e.costAt OI (.cons false (.cons 5 .nil)) = 11 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Operations declared at cost zero do not form chains of constant cost: every atomic operation
node adds one unit to the declared cost of its operation. -/
example :
    let O₀ : OpSig B :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 0 }
    let e : Expr O₀ [.nat] .nat := Expr.op (O := O₀) () (Expr.op (O := O₀) () (.var .zero))
    e.cost = 3 ∧ ∀ OI₀ : OpsInterp S O₀, e.costAt OI₀ (.cons 7 .nil) = 3 :=
  ⟨rfl, fun _ => rfl⟩

/-- The declared cost of a map node reads the capacity from the type of the map: at every
capacity, a lookup in and an update of the empty map cost the map overhead at that capacity plus
the cost of the subexpressions. At capacity 2 the two overheads are `51` and `141`. -/
example (cap : ℕ) :
    let ord := MapKeyOrd.nat O
    let get : Expr O [] (.opt .nat) := .mGet ord.eqE ord.ltE (.mEmpty (cap := cap)) (.nat 10)
    let set : Expr O [] (.map cap .nat .nat) :=
      .mSet ord.eqE ord.ltE .mEmpty (.nat 10) (.nat 100)
    get.cost = 5 + mapGetOverhead cap 3 3 ∧ set.cost = 12 + mapSetOverhead cap 3 3 ∧
      mapGetOverhead 2 3 3 = 51 ∧ mapSetOverhead 2 3 3 = 141 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. The association lists behind `Expr.mSet` -/

/-- Capacity 2. Two distinct keys fit, the later one at the front. A third distinct key leaves
the list unchanged. Updating a present key moves it to the front with its new value. The lookups
agree with the lists, and maps are values: computing the later maps does not change the earlier
ones. -/
example :
    let ord := MapKeyOrd.nat O
    let m₂ : Expr O [] (.map 2 .nat .nat) :=
      .mSet ord.eqE ord.ltE (.mSet ord.eqE ord.ltE .mEmpty (.nat 10) (.nat 100)) (.nat 20)
        (.nat 200)
    let m₃ : Expr O [] (.map 2 .nat .nat) := .mSet ord.eqE ord.ltE m₂ (.nat 30) (.nat 300)
    let m₄ : Expr O [] (.map 2 .nat .nat) := .mSet ord.eqE ord.ltE m₃ (.nat 10) (.nat 999)
    m₂.eval OI .nil = [(20, 200), (10, 100)] ∧ m₃.eval OI .nil = [(20, 200), (10, 100)] ∧
      m₄.eval OI .nil = [(10, 999), (20, 200)] ∧
      (Expr.mGet ord.eqE ord.ltE m₂ (.nat 10)).eval OI .nil = some 100 ∧
      (Expr.mGet ord.eqE ord.ltE m₂ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mGet ord.eqE ord.ltE m₃ (.nat 10)).eval OI .nil = some 100 ∧
      (Expr.mGet ord.eqE ord.ltE m₃ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mGet ord.eqE ord.ltE m₃ (.nat 30)).eval OI .nil = none ∧
      (Expr.mGet ord.eqE ord.ltE m₄ (.nat 10)).eval OI .nil = some 999 ∧
      (Expr.mGet ord.eqE ord.ltE m₄ (.nat 20)).eval OI .nil = some 200 ∧
      (Expr.mGet ord.eqE ord.ltE m₄ (.nat 30)).eval OI .nil = none := by
  intro ord m₂ m₃ m₄
  have h₂ : m₂.eval OI .nil = [(20, 200), (10, 100)] := rfl
  have h₃ : m₃.eval OI .nil = [(20, 200), (10, 100)] := by
    simp only [m₃, Expr.eval_mSet, h₂]
    rfl
  have h₄ : m₄.eval OI .nil = [(10, 999), (20, 200)] := by
    simp only [m₄, Expr.eval_mSet, h₃]
    rfl
  refine ⟨h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Expr.eval_mGet, h₂, h₃, h₄]
    rfl

/-- Capacity 0: an update returns the empty list, from an empty and from a nonempty input, and a
lookup returns `none`: after the update, and also in the nonempty input itself, because a lookup
reads at most as many entries as the capacity. -/
example :
    let ord := MapKeyOrd.nat O
    let set : Expr O [.map 0 .nat .nat] (.map 0 .nat .nat) :=
      .mSet ord.eqE ord.ltE .v0 (.nat 1) (.nat 42)
    let getSet : Expr O [.map 0 .nat .nat] (.opt .nat) := .mGet ord.eqE ord.ltE set (.nat 1)
    let get : Expr O [.map 0 .nat .nat] (.opt .nat) := .mGet ord.eqE ord.ltE .v0 (.nat 1)
    set.eval OI (.cons [] .nil) = [] ∧ set.eval OI (.cons [(1, 5), (2, 6)] .nil) = [] ∧
      getSet.eval OI (.cons [] .nil) = none ∧
      getSet.eval OI (.cons [(1, 5), (2, 6)] .nil) = none ∧
      get.eval OI (.cons [(1, 5), (2, 6)] .nil) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The dictionary contract: `MapWellFormed`, `MapEquiv`, and the dictionary laws -/

/-- Setting key `10` to `100` in `[(20, 200), (10, 100)]` gives `[(10, 100), (20, 200)]`. The two
lists differ, both are well-formed, and they are equivalent as maps, by `mapLookup_mSetVal`. By
`MapWellFormed.mSetVal` an update of the first list is well-formed. By `MapEquiv.length_eq` the
two lists have equally many entries, and by `MapEquiv.mSetVal` a further update of both gives
equivalent maps, although the two results are again different lists. -/
example :
    let eqE := (MapKeyOrd.nat O).eqE
    let l₁ : List (ℕ × ℕ) := [(20, 200), (10, 100)]
    let l₂ : List (ℕ × ℕ) := [(10, 100), (20, 200)]
    mSetVal (v := .nat) OI 2 eqE l₁ 10 100 = l₂ ∧ l₁ ≠ l₂ ∧
      MapWellFormed (v := .nat) OI 2 eqE l₁ ∧ MapWellFormed (v := .nat) OI 2 eqE l₂ ∧
      MapEquiv (v := .nat) OI eqE l₁ l₂ ∧
      MapWellFormed (v := .nat) OI 2 eqE (mSetVal OI 2 eqE l₁ 20 7) ∧
      l₁.length = l₂.length ∧
      MapEquiv (v := .nat) OI eqE (mSetVal OI 2 eqE l₁ 30 300) (mSetVal OI 2 eqE l₂ 30 300) ∧
      mSetVal (v := .nat) OI 2 eqE l₁ 30 300 ≠ mSetVal (v := .nat) OI 2 eqE l₂ 30 300 := by
  intro eqE l₁ l₂
  have heq : LawfulMapEq OI eqE := (LawfulMapOrd.nat OI).toLawfulMapEq
  have hne : [(20, 200), (10, 100)] ≠ [(10, 100), (20, 200)] := by decide
  have h₁ : MapWellFormed (v := .nat) OI 2 eqE l₁ := ⟨Nat.le_refl 2, List.pairwise_pair.2 rfl⟩
  have h₂ : MapWellFormed (v := .nat) OI 2 eqE l₂ := ⟨Nat.le_refl 2, List.pairwise_pair.2 rfl⟩
  have h : MapEquiv (v := .nat) OI eqE l₁ l₂ := fun x => by
    have hx := mapLookup_mSetVal (v := .nat) heq h₁.1 10 100 x
    cases hc : eqE.eval OI (.cons x (.cons 10 .nil))
    · rw [hc] at hx
      exact hx.symm
    · rw [hc] at hx
      exact (mapLookup_congr (v := .nat) heq hc l₁).trans hx.symm
  exact ⟨rfl, hne, h₁, h₂, h, h₁.mSetVal heq 20 7, h.length_eq heq h₁.2 h₂.2,
    h.mSetVal heq h₁ h₂ 30 300, hne⟩

/-! ## 4. Comparators: `LawfulMapEq` and `LawfulMapOrd` -/

/-- A constantly false equality test fails `LawfulMapEq`: it is not reflexive. -/
example : ¬ LawfulMapEq OI (k := .nat) (.bool false) := by
  intro h
  have hRefl := h.eq_refl 0
  simp [Expr.eval] at hRefl

/-- A constantly true strict order fails `LawfulMapOrd`: it is not irreflexive. -/
example : ¬ LawfulMapOrd OI (.eqN .v0 .v1) (.bool true) := by
  intro h
  have hIrrefl := h.lt_irrefl 0
  simp [Expr.eval] at hIrrefl

/-- Repeating the current comparison result a key-dependent number of times preserves the
equality law. Both map operations require their comparators to be static in the static fragment. -/
example :
    let ord := MapKeyOrd.nat O
    let delay : Expr O [.nat, .nat] .bool → Expr O [.nat, .nat] .bool :=
      fun cmp => .whileB .v0 cmp (.some .v0)
    let empty : Expr O [] (.map 1 .nat .nat) := .mEmpty
    let get : Expr O [] (.opt .nat) := .mGet ord.eqE ord.ltE empty (.nat 0)
    let set : Expr O [] (.map 1 .nat .nat) := .mSet ord.eqE ord.ltE empty (.nat 0) (.nat 0)
    LawfulMapEq OI (delay ord.eqE) ∧ get.IsStatic ∧ set.IsStatic ∧
      ¬ (Expr.mGet (delay ord.eqE) ord.ltE empty (.nat 0)).IsStatic ∧
      ¬ (Expr.mGet ord.eqE (delay ord.ltE) empty (.nat 0)).IsStatic ∧
      ¬ (Expr.mSet (delay ord.eqE) ord.ltE empty (.nat 0) (.nat 0)).IsStatic ∧
      ¬ (Expr.mSet ord.eqE (delay ord.ltE) empty (.nat 0) (.nat 0)).IsStatic := by
  intro ord delay empty get set
  have hLoop (n : ℕ) (result : Bool) : whileEval some n result = result := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  have hEval (a b : ℕ) :
      (delay ord.eqE).eval OI (.cons a (.cons b .nil)) = ord.eqE.eval OI (.cons a (.cons b .nil)) :=
    hLoop a _
  have hEq : LawfulMapEq OI ord.eqE := (LawfulMapOrd.nat OI).toLawfulMapEq
  refine ⟨{ eq_refl := ?_, eq_symm := ?_, eq_trans := ?_ }, ?_⟩
  · intro a
    rw [hEval]
    exact hEq.eq_refl a
  · intro a b
    rw [hEval, hEval]
    exact hEq.eq_symm a b
  · intro a b c hab hbc
    rw [hEval] at hab hbc ⊢
    exact hEq.eq_trans a b c hab hbc
  · simp [get, set, empty, delay, ord, MapKeyOrd.nat, Expr.IsStatic, Expr.v0, Expr.v1]

/-! ## 5. `Expr.fits_eval_at` on a composite expression whose results grow -/

/-- One base sort carried by `ℕ` and measured by bit length, with a successor operation of
declared cost one, which is size-honest. The inputs `7` and `5` have bit length 3, so the
environment fits at `3`; the result fits at `3` plus its specialized cost by
`Expr.fits_eval_at`, and the growth is real: neither `15` nor `8` fits at `3`. -/
example :
    let S₀ : SortInterp Unit := { den := fun _ => ℕ, words := fun _ => RAM.bitLength }
    let O₀ : OpSig Unit :=
      { Op := Unit, dom := fun _ => .base (), cod := fun _ => .base (), cost := fun _ => 1 }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun _ (x : ℕ) => (x + 1 : ℕ) }
    let t : Ty Unit := .prod (.list .nat) (.map 2 .nat (.base ()))
    let e : Expr O₀ [.base (), .nat] t :=
      .pair (.cons (.mulK 3 .v1) (.cons (.add .v1 (.nat 0)) .nil))
        (.mSet (MapKeyOrd.nat O₀).eqE (MapKeyOrd.nat O₀).ltE .mEmpty .v1
          (Expr.op (O := O₀) () .v0))
    let ρ : Env S₀ [.base (), .nat] := .cons (7 : ℕ) (.cons (5 : ℕ) .nil)
    let r : List ℕ × List (ℕ × ℕ) := ([15, 5], [(5, 8)])
    OI₀.SizeHonest ∧ e.eval OI₀ ρ = r ∧ Env.Fits S₀ 3 ρ ∧
      t.Fits S₀ (3 + e.costAt OI₀ ρ) r ∧ ¬ (Ty.list .nat).Fits S₀ 3 r.1 ∧
      ¬ (Ty.map 2 .nat (.base ())).Fits S₀ 3 r.2 := by
  intro S₀ O₀ OI₀ t e ρ r
  have hO : OI₀.SizeHonest := fun _ (x : ℕ) W (hx : RAM.bitLength x ≤ W) => by
    change RAM.bitLength (x + 1) ≤ W + 1
    exact (RAM.bitLength_add_le x 1).trans (Nat.add_le_add_right hx 1)
  have hρ : Env.Fits S₀ 3 ρ :=
    ⟨(by decide : RAM.bitLength 7 ≤ 3), (by decide : RAM.bitLength 5 ≤ 3), trivial⟩
  refine ⟨hO, rfl, hρ, Expr.fits_eval_at hO e 3 ρ hρ, fun h => ?_, fun h => ?_⟩
  · exact (by decide : ¬ RAM.bitLength 15 ≤ 3) (h.2 15 (by simp [r]))
  · exact (by decide : ¬ RAM.bitLength 8 ≤ 3) (h.2 (5, (8 : ℕ)) (by simp [r])).2

/-! ## 6. Logarithmic collection-length bounds in `Ty.Fits` -/

/-- A ten-element list of small naturals first fits at width four, the bit length of its count. -/
example :
    let S₀ : SortInterp Empty := { den := fun e => e.elim, words := fun e => e.elim }
    let xs : List ℕ := List.replicate 10 3
    (Ty.list .nat).Fits S₀ 4 xs ∧ ¬ (Ty.list .nat).Fits S₀ 3 xs := by
  intro S₀ xs
  refine ⟨⟨by decide, fun x hx => ?_⟩, fun h => (by decide : ¬ RAM.bitLength 10 ≤ 3) h.1⟩
  have hx' : x = 3 := List.eq_of_mem_replicate hx
  subst hx'; change RAM.bitLength 3 ≤ 4; decide

/-- A ten-entry association list of one-bit pairs also needs four bits for its count. -/
example :
    let entries : List (ℕ × ℕ) := List.replicate 10 (0, 1)
    (Ty.map 10 .nat .nat).Fits S 4 entries ∧ ¬ (Ty.map 10 .nat .nat).Fits S 3 entries := by
  intro entries
  refine ⟨⟨(by decide : RAM.bitLength 10 ≤ 4), fun p hp => ?_⟩,
    fun h => (by decide : ¬ RAM.bitLength 10 ≤ 3) h.1⟩
  obtain rfl := List.eq_of_mem_replicate hp
  exact ⟨(by decide : RAM.bitLength 0 ≤ 4), (by decide : RAM.bitLength 1 ≤ 4)⟩

/-- Empty collections need one bit for the entry count. A map can fit the width bound at one bit
and still exceed its capacity. -/
example :
    (Ty.list .nat).Fits S 1 [] ∧ ¬ (Ty.list .nat).Fits S 0 [] ∧
      (Ty.map 0 .nat .nat).Fits S 1 [] ∧ ¬ (Ty.map 0 .nat .nat).Fits S 0 [] ∧
      (Ty.map 0 .nat .nat).Fits S 1 [(0, 1)] ∧
      ¬ MapWellFormed (v := .nat) OI 0 (MapKeyOrd.nat O).eqE [(0, 1)] := by
  have hone : RAM.bitLength 1 = 1 := rfl
  simp [Ty.Fits, MapWellFormed, hone]

/-! ## 7. Runtime-bounded `whileB` and its width annotation -/

/-- The first step returns `none`, so the loop keeps state seven and stops. The stopping step
contributes its cost and the nine-bit width of its temporary literal. -/
example :
    let e : Expr O [] .nat := .whileB (.nat 5) (.nat 7) (.letE (.nat 256) .none)
    e.eval OI .nil = 7 ∧ e.costAt OI .nil = 19 ∧ e.widthAt OI 1 .nil = 9 :=
  ⟨rfl, rfl, rfl⟩

/-- A bit-list sum using `whileB` and `caseList` needs four bits on ten ones, as recorded
by `Expr.widthAt`. The specialized cost annotation exceeds fifty after adding the input width. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let eSum : Expr O₀ [.list .nat] .nat :=
      .fst (.whileB (.len .v0) (.pair (.nat 0) .v0)
        (.caseList (.snd .v0) .none
          (.some (.pair (.add (.fst (.var (.succ (.succ .zero)))) .v0) .v1))))
    let xs : List ℕ := List.replicate 10 1
    eSum.eval OI₀ (.cons xs .nil) = 10 ∧
      eSum.widthAt OI₀ 4 (.cons xs .nil) = 4 ∧
      4 + eSum.costAt OI₀ (.cons xs .nil) > 50 := by decide +kernel

/-- A size-honest atomic identity of declared cost one adds one unit of width slack per
iteration, even though the result and all intermediate loop states are zero. -/
example (n : ℕ) :
    let O₀ : OpSig B :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }
    let OI₀ : OpsInterp S O₀ := { eval := fun _ a => a }
    let e : Expr O₀ [.nat] .nat := .whileB .v0 (.nat 0) (.some (.op () .v0))
    let ρ : Env S [.nat] := .cons n .nil
    OI₀.SizeHonest ∧ e.eval OI₀ ρ = 0 ∧
      e.widthAt OI₀ (RAM.bitLength n) ρ = RAM.bitLength n + n := by
  intro O₀ OI₀ e ρ
  have hEval (k : ℕ) : whileEval some k (0 : ℕ) = 0 := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  refine ⟨fun _ _ W hx => hx.trans (Nat.le_succ W), hEval n, ?_⟩
  have hwidth (k W : ℕ) :
      whileWidthAt (α := ℕ) some (fun w _ => w + 1) W k 0 = W + k := by
    induction k generalizing W with
    | zero => rfl
    | succ _ ih =>
      simp only [whileWidthAt, ih]
      omega
  change whileWidthAt (α := ℕ) some (fun w _ => w + 1)
    (max (RAM.bitLength n) (max (RAM.bitLength n) (RAM.bitLength 0))) n 0 = _
  have hzero : RAM.bitLength 0 ≤ RAM.bitLength n := RAM.bitLength_mono (Nat.zero_le n)
  rw [max_eq_left hzero, max_self, hwidth]

/-! ## 8. Decoupled `OpSig.widthDelta` and Fixed-Width (`w = 64`) Map/Macro-Op Loops -/

/-- Setting `widthDelta := fun _ => 0` decouples an operation's bit-width growth from its declared
time cost: a macro-op with `cost = 4096` iterated `n ≥ 1` times in `whileB` keeps `Expr.widthAt`
fixed at `64` while `Expr.costAt` strictly exceeds `64`. -/
example (n : ℕ) (hn1 : 1 ≤ n) :
    let O₀ : OpSig B :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat,
        cost := fun _ => 4096, widthDelta := fun _ => 0 }
    let OI₀ : OpsInterp S O₀ := { eval := fun _ a => a }
    let e : Expr O₀ [.nat] .nat := .whileB .v0 (.nat 0) (.some (.op () .v0))
    let ρ : Env S [.nat] := .cons n .nil
    OI₀.SizeHonest ∧ e.eval OI₀ ρ = 0 ∧ 64 < e.costAt OI₀ ρ ∧ e.widthAt OI₀ 64 ρ = 64 := by
  intro O₀ OI₀ e ρ
  have hEval (k : ℕ) : whileEval some k (0 : ℕ) = 0 := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  have hwidth (k W : ℕ) : whileWidthAt (α := ℕ) some (fun w _ => w + 0) W k 0 = W := by
    induction k generalizing W with
    | zero => rfl
    | succ _ ih => simpa only [whileWidthAt, Nat.add_zero] using ih W
  have hcost : 64 < e.costAt OI₀ ρ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    change 64 < 1 + 1 + whileCostAt some (fun _ => 4099) (m + 1) 0 + 1
    simp only [whileCostAt]
    omega
  have hw : e.widthAt OI₀ 64 ρ = 64 := by
    change whileWidthAt (α := ℕ) some (fun w _ => w + 0)
      (max 64 (max 64 (RAM.bitLength 0))) n 0 = 64
    have hzero : RAM.bitLength 0 ≤ 64 := by decide
    rw [max_eq_left hzero, max_self, hwidth]
  exact ⟨fun _ _ W hx => hx, hEval n, hcost, hw⟩

/-- Persistent map `mSet` and `mGet` at `cap = 2 ^ 40` with a high-cost, zero-`widthDelta` lawful
key comparator stay at `Expr.widthAt = 64` across arbitrary `whileB` update loops, while
`Expr.widthAt_le_staticWidth` certifies both comparators at `64`, even though both `mapGetOverhead`
and `mapSetOverhead` strictly exceed `64`. -/
example (n a b : ℕ) (ha : RAM.bitLength a ≤ 64) (hb : RAM.bitLength b ≤ 64) :
    let O₀ : OpSig B :=
      { Op := Bool, dom := fun _ => .prod .nat .nat, cod := fun _ => .bool,
        cost := fun b => if b then 15 else 9, widthDelta := fun _ => 0 }
    let OI₀ : OpsInterp S O₀ :=
      { eval := fun b p => if b then decide (p.1 < p.2) else decide (p.1 = p.2) }
    let eqE : Expr O₀ [.nat, .nat] .bool := .op false (.pair .v0 .v1)
    let ltE : Expr O₀ [.nat, .nat] .bool := .op true (.pair .v0 .v1)
    let cap : ℕ := 2 ^ 40
    let e : Expr O₀ [.nat] (.opt .nat) :=
      .mGet (cap := cap) eqE ltE
        (.whileB .v0 (.mEmpty (cap := cap) (k := .nat) (v := .nat))
          (.some (.mSet eqE ltE .v0 (.nat 7) (.nat 42))))
        (.nat 7)
    OI₀.SizeHonest ∧ LawfulMapOrd OI₀ eqE ltE ∧
      64 < mapGetOverhead cap eqE.cost ltE.cost ∧
      64 < mapSetOverhead cap eqE.cost ltE.cost ∧
      eqE.widthAt OI₀ 64 (.cons a (.cons b .nil)) ≤ 64 ∧
      ltE.widthAt OI₀ 64 (.cons a (.cons b .nil)) ≤ 64 ∧
      e.widthAt OI₀ 64 (.cons n .nil) = 64 := by
  intro O₀ OI₀ eqE ltE cap e
  have hO : OI₀.SizeHonest := fun _ _ _ _ => trivial
  have hord : LawfulMapOrd OI₀ eqE ltE :=
    { eq_refl := fun x => by simp [eqE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get]
      eq_symm := fun x y => by
        simp only [eqE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, Bool.false_eq_true, ↓reduceIte]
        exact Bool.eq_iff_iff.mpr (by simp [eq_comm])
      eq_trans := fun x y z hxy hyz => by
        simp only [eqE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at hxy hyz ⊢
        exact hxy.trans hyz
      lt_irrefl := fun x => by simp [ltE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get]
      lt_trans := fun x y z hxy hyz => by
        simp only [ltE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, ↓reduceIte,
          decide_eq_true_eq] at hxy hyz ⊢
        exact Nat.lt_trans hxy hyz
      lt_congr_left := fun x x' y hxx' => by
        simp only [eqE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at hxx'
        subst hxx'
        rfl
      lt_congr_right := fun x y y' hyy' => by
        simp only [eqE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at hyy'
        subst hyy'
        rfl
      trichotomy := fun x y => by
        simp only [eqE, ltE, Expr.eval, OI₀, Expr.v0, Expr.v1, Env.get, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]
        exact Nat.lt_trichotomy x y }
  have hcap : RAM.bitLength cap = 41 := by
    simp only [cap, RAM.bitLength, Nat.log_pow (by decide : 1 < 2)]
  have hget : 64 < mapGetOverhead cap eqE.cost ltE.cost := by
    simp only [mapGetOverhead, hcap, eqE, ltE, Expr.cost, Expr.v0, Expr.v1, O₀]
    omega
  have hset : 64 < mapSetOverhead cap eqE.cost ltE.cost := by
    simp only [mapSetOverhead, hcap, eqE, ltE, Expr.cost, Expr.v0, Expr.v1, O₀]
    omega
  have heqW : eqE.widthAt OI₀ 64 (.cons a (.cons b .nil)) ≤ 64 :=
    (eqE.widthAt_le_staticWidth hO ⟨trivial, trivial⟩ 64 (.cons a (.cons b .nil))
      ⟨ha, hb, trivial⟩).trans (by
      simp only [eqE, Expr.staticWidth, Expr.v0, Expr.v1, O₀, max_self, Nat.add_zero, le_refl])
  have hltW : ltE.widthAt OI₀ 64 (.cons a (.cons b .nil)) ≤ 64 :=
    (ltE.widthAt_le_staticWidth hO ⟨trivial, trivial⟩ 64 (.cons a (.cons b .nil))
      ⟨ha, hb, trivial⟩).trans (by
      simp only [ltE, Expr.staticWidth, Expr.v0, Expr.v1, O₀, max_self, Nat.add_zero, le_refl])
  refine ⟨hO, hord, hget, hset, heqW, hltW, ?_⟩
  have h7 : RAM.bitLength 7 ≤ 64 := by decide
  have h42 : RAM.bitLength 42 ≤ 64 := by decide
  have hstep : max (max (max 64 (max 64 (RAM.bitLength 7))) (max 64 (RAM.bitLength 42)))
      (RAM.bitLength cap) = 64 := by
    omega
  have hloop : ∀ (f : List (ℕ × ℕ) → Option (List (ℕ × ℕ))) k s,
      whileWidthAt f
        (fun W' _ => max (max (max W' (max W' (RAM.bitLength 7))) (max W' (RAM.bitLength 42)))
          (RAM.bitLength cap)) 64 k s = 64 := fun f k => by
    induction k with
    | zero => intro _; rfl
    | succ _ ih =>
        intro s
        simp only [whileWidthAt, hstep]
        cases f s with
        | none => rfl
        | some s' => exact ih s'
  simp only [e, Expr.widthAt, Expr.staticWidth, eqE, ltE, Expr.v0, Expr.v1, O₀, Nat.add_zero,
    max_eq_left (by decide : 1 ≤ 64), max_self, max_eq_left h7, hloop]
