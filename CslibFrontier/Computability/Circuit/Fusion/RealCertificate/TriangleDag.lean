/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Order.WithBot

/-!
# Real-Triangle DAG Protocols and Halfspace Semantic Interpolation

Connects monotone ordered-value circuits (`MonRealDAG`), DAG-like real communication protocols
(`TriangleDagProtocol`), and real-halfspace semantic interpolation:

1. **Exact `TriangleDagProtocol ↔ MonRealDAG` equivalence:** every `MonRealDAG m V` over
   `[LinearOrder V]` separating `A` from `B` compiles to a `TriangleDagProtocol` with exact
   inner-node count `D.binCount` (`exists_triangleDagProtocol_of_monRealDAG`), and conversely every
   `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` compiles to a separating
   `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
   (`TriangleDagProtocol.exists_monRealDAG`) [Sokolov2017],
   [Hrubeš and Pudlák][HrubesPudlak2018],
   [Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (where the
   triangle-DAG equivalence is stated without proof).
2. **Real-halfspace semantic interpolation:**
   `exists_monRealDAG_of_realTriangle_semanticRefutation` generalizes semantic interpolation
   [Krajíček][Krajicek1997], [Pudlák][Pudlak1997],
   [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016]
   from integer linear inequalities to arbitrary `[LinearOrder V]` complement-triangle proof lines
   (pairing with
   `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport` in
   `CslibFrontier/Logics/Propositional/CuttingPlanes/SemanticLowerBound.lean` and
   `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes` in
   `CslibFrontier/Logics/Propositional/StabbingPlanes/LowerBounds.lean`).

## Main definitions

* `Cslib.Circuits.Fusion.RealTriangle`, `Cslib.Circuits.Fusion.RealTriangle.mem`,
  `Cslib.Circuits.Fusion.RealTriangle.fiber`: ordered comparison triangles and complementary fibers.
* `Cslib.Circuits.Fusion.TriangleDagProtocol`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.liftChild`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.nodeMem`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.Solves`: acyclic Triangle-DAG real communication
  protocols.

## Main results

* `Cslib.Circuits.Fusion.RealTriangle.not_mem_iff_mem_fiber`: fiber characterization of triangle
  complement membership over `[LinearOrder V]`.
* `Cslib.Circuits.Fusion.exists_triangleDagProtocol_of_monRealDAG`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.exists_monRealDAG`: exact zero-loss equivalence between
  `TriangleDagProtocol` inner-node count and `MonRealDAG.binCount`.
* `Cslib.Circuits.Fusion.exists_monRealDAG_of_realTriangle_semanticRefutation`: general
  real-halfspace semantic refutation interpolation into `MonRealDAG`.

## References

* [Y. Filmus, P. Hrubeš, and M. Lauria, *Semantic Versus Syntactic Cutting
  Planes*][FilmusHrubesLauria2016]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from Resolution*,
  Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]
* [P. Hrubeš and P. Pudlák, *A Note on Monotone Real Circuits*][HrubesPudlak2018]
* [J. Krajíček, *Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results
  for Bounded Arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*][Pudlak1997]
* [D. Sokolov, *Dag-Like Communication and Its Applications*][Sokolov2017]
-/

public section

namespace Cslib.Circuits.Fusion

open Finset Cslib.Communication Cslib.Logic.PL

/-! ### Part 1: Real Triangles and `TriangleDagProtocol ↔ MonRealDAG` Equivalence -/

/-- Ordered comparison triangle between `X` and `Y` over a preorder `V`: Alice evaluates
`alice : X → V` and Bob evaluates `bob : Y → V`. -/
structure RealTriangle (X Y V : Type*) [Preorder V] where
  /-- Alice's local valuation on `X`. -/
  alice : X → V
  /-- Bob's local valuation on `Y`. -/
  bob : Y → V

/-- Strict comparison triangle membership `T.bob y < T.alice x` [Sokolov2017],
[Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]. -/
@[expose] def RealTriangle.mem {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) : Prop :=
  T.bob y < T.alice x

/-- Complementary upper-level fiber `{y : Y | T.alice x ≤ T.bob y}` at `x : X`. -/
@[expose] def RealTriangle.fiber {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) : Set Y :=
  {y | T.alice x ≤ T.bob y}

/-- Over a linear order, `y` lies outside `T.mem x` if and only if `y ∈ T.fiber x`. -/
@[simp] theorem RealTriangle.not_mem_iff_mem_fiber {X Y V : Type*} [LinearOrder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) :
    ¬ T.mem x y ↔ y ∈ T.fiber x :=
  not_lt

/-- Acyclic **Triangle-DAG real communication protocol** with `k` inner nodes and leaf answers in
`O` over `[LinearOrder V]` [Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof). Inner nodes are indexed
`0, ..., k - 1` so children in `Option (Fin j ⊕ O)` point strictly earlier (`none` denotes the
empty triangle, handling constant wires and `m = 0` or `k = 0` uniformly without dummy leaves).
Unlike `Cslib.Communication.Lifting.TriangleDag` (which counts total nodes `s` over `ℤ` on all of
`X × Y`), `TriangleDagProtocol` separates the `k` inner nodes from `O`-indexed leaves over an
arbitrary `[LinearOrder V]` and subsets `A × B`, matching `MonRealDAG.binCount` with zero constant
loss. -/
structure TriangleDagProtocol (X Y O V : Type*) [LinearOrder V] (k : ℕ) where
  /-- Strict-comparison triangle at each inner node `j : Fin k`. -/
  innerTri : Fin k → RealTriangle X Y V
  /-- Strict-comparison triangle at each leaf `o : O`. -/
  leafTri : O → RealTriangle X Y V
  /-- Left child of inner node `j` (`none` for the empty triangle). -/
  leftChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Right child of inner node `j` (`none` for the empty triangle). -/
  rightChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Root node of the protocol (`none` for the empty triangle). -/
  root : Option (Fin k ⊕ O)

/-- Embed a child reference at inner node `j : Fin k` into the global node space
`Option (Fin k ⊕ O)`. -/
@[expose] def TriangleDagProtocol.liftChild {O : Type*} {k : ℕ} (j : Fin k) :
    Option (Fin j ⊕ O) → Option (Fin k ⊕ O) :=
  Option.map (Sum.map (Fin.castLE j.isLt.le) id)

/-- Membership in a `TriangleDagProtocol` node (`False` at `none`). -/
@[expose] def TriangleDagProtocol.nodeMem {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) : Option (Fin k ⊕ O) → X → Y → Prop
  | none, _, _ => False
  | some (.inl j), x, y => (P.innerTri j).mem x y
  | some (.inr o), x, y => (P.leafTri o).mem x y

/-- `P` solves search relation `R` on `A × B` when the root covers `A × B`, each inner node's
triangle is covered on `A × B` by the union of its two children, and each leaf's triangle is
`R`-sound on `A × B`. -/
structure TriangleDagProtocol.Solves {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (R : X → Y → O → Prop)
    (A : Set X) (B : Set Y) : Prop where
  /-- The root triangle covers all of `A × B`. -/
  root_covers : ∀ x ∈ A, ∀ y ∈ B, P.nodeMem P.root x y
  /-- Every inner node is covered on `A × B` by its two earlier children. -/
  step_covers : ∀ (j : Fin k), ∀ x ∈ A, ∀ y ∈ B,
    (P.innerTri j).mem x y →
      P.nodeMem (TriangleDagProtocol.liftChild j (P.leftChild j)) x y ∨
        P.nodeMem (TriangleDagProtocol.liftChild j (P.rightChild j)) x y
  /-- Every leaf triangle is `R`-monochromatic on `A × B`. -/
  leaf_sound : ∀ (o : O), ∀ x ∈ A, ∀ y ∈ B, (P.leafTri o).mem x y → R x y o

private def binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) : List (Fin D.size) :=
  (List.finRange D.size).filter fun t => (D.gates t).isBin

private theorem length_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).length = D.binCount := by
  rw [binWires, CuttingPlanes.MonRealDAG.binCount, List.countP_eq_length_filter]

private theorem mem_binWires_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (t : Fin D.size) :
    t ∈ binWires D ↔ (D.gates t).isBin = true := by
  simp only [binWires, List.mem_filter, List.mem_finRange, true_and]

private theorem pairwise_lt_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).Pairwise (· < ·) :=
  List.pairwise_lt_finRange D.size |>.filter _

private theorem binWires_lt_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (i j : Fin (binWires D).length) :
    (binWires D)[i.val] < (binWires D)[j.val] ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    have hle : j.val ≤ i.val := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have hij : i = j := Fin.ext heq.symm
      subst hij
      exact lt_irrefl _ hlt
    · have hgt' := List.pairwise_iff_getElem.mp (pairwise_lt_binWires D) j.val i.val
        j.isLt i.isLt hgt
      exact lt_asymm hlt hgt'
  · intro hlt
    exact List.pairwise_iff_getElem.mp (pairwise_lt_binWires D) i.val j.val i.isLt j.isLt hlt

private def wireTargetAux {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) [DecidableEq (Fin D.size)]
    (t : ℕ) (ht : t < D.size) : Option (Fin (binWires D).length ⊕ Fin m) :=
  match hg : D.gates ⟨t, ht⟩ with
  | .const _ => none
  | .var e _ _ _ => some (.inr e)
  | .unary i _ _ => wireTargetAux D i.val (Nat.lt_trans i.isLt ht)
  | .bin _ _ _ _ =>
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
      some (.inl ⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩)
termination_by t
decreasing_by exact i.isLt

private theorem wireTargetAux_inl_le {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    ∀ (t : ℕ) (ht : t < D.size) (idx : Fin (binWires D).length),
      wireTargetAux D t ht = some (.inl idx) → ((binWires D)[idx.val]).val ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht idx heq
    rw [wireTargetAux] at heq
    split at heq
    · cases heq
    · cases heq
    · rename_i i f hmono hg
      exact (ih i.val i.isLt (Nat.lt_trans i.isLt ht) idx heq).trans (Nat.le_of_lt i.isLt)
    · rename_i i j g hmono hg
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
      have hidx : (⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩ :
          Fin (binWires D).length) = idx := by
        simpa only [Option.some.injEq, Sum.inl.injEq] using heq
      rw [← hidx, List.getElem_idxOf]

private def narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    Option (Fin kIdx.val ⊕ Fin m) :=
  match h : wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) with
  | none => none
  | some (.inr e) => some (.inr e)
  | some (.inl idx) =>
      have hle : ((binWires D)[idx.val]).val ≤ t :=
        wireTargetAux_inl_le D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) idx h
      have hltFin : (binWires D)[idx.val] < (binWires D)[kIdx.val] :=
        Nat.lt_of_le_of_lt hle ht
      have hltIdx : idx < kIdx := (binWires_lt_iff D idx kIdx).mp hltFin
      some (.inl ⟨idx.val, hltIdx⟩)

private theorem liftChild_narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    TriangleDagProtocol.liftChild kIdx (narrowWireTarget D kIdx t ht) =
      wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) := by
  unfold narrowWireTarget
  split
  · rename_i h
    exact h.symm
  · rename_i e h
    exact h.symm
  · rename_i idx h
    exact h.symm

private def gateLeftChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin i _ _ _ => narrowWireTarget D kIdx i.val i.isLt
  | _ => none

private def gateRightChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin _ j _ _ => narrowWireTarget D kIdx j.val j.isLt
  | _ => none

private theorem leafTri_mem_exceedsAt_iff {m : ℕ} {V : Type*} [Preorder V]
    {v₀ v₁ : V} (hv : v₀ < v₁) (e : Fin m) (x y : BitString m) :
    ({ alice := fun z => if z e then v₁ else v₀
       bob := fun z => if z e then v₁ else v₀ } :
      RealTriangle (BitString m) (BitString m) V).mem x y ↔ ExceedsAt x y e := by
  dsimp only [RealTriangle.mem, ExceedsAt]
  cases hx : x e <;> cases hy : y e
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.left⟩
  · exact ⟨fun h => absurd h (not_lt_of_ge (le_of_lt hv)), fun h => nomatch h.left⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hv⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => nomatch h.right⟩

/-- **Forward `MonRealDAG → TriangleDagProtocol` equivalence** (`innerNodes = D.binCount`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `MonRealDAG m V` over `[LinearOrder V]` strictly separating `A` from `B`
compiles to a `TriangleDagProtocol` solving `ExceedsAt` on `A × B` with exact inner-node count
`D.binCount`. -/
theorem exists_triangleDagProtocol_of_monRealDAG {m : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)} (D : CuttingPlanes.MonRealDAG m V)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, D.eval y < D.eval x) :
    ∃ P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V D.binCount,
      P.Solves ExceedsAt A B := by
  classical
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hAB
    have hvlt : D.eval y₀ < D.eval x₀ := hsep x₀ hx₀ y₀ hy₀
    let v₀ : V := D.eval y₀
    let v₁ : V := D.eval x₀
    let P₀ : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V (binWires D).length :=
      { innerTri := fun kIdx =>
          let w := (binWires D)[kIdx.val]
          ⟨fun x => D.evalWire x w, fun y => D.evalWire y w⟩
        leafTri := fun e =>
          ⟨fun x => if x e then v₁ else v₀, fun y => if y e then v₁ else v₀⟩
        leftChild := fun kIdx => gateLeftChild D kIdx (D.gates (binWires D)[kIdx.val])
        rightChild := fun kIdx => gateRightChild D kIdx (D.gates (binWires D)[kIdx.val])
        root := wireTargetAux D (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one) }
    have hleaf_iff (e : Fin m) (x y : BitString m) :
        (P₀.leafTri e).mem x y ↔ ExceedsAt x y e :=
      leafTri_mem_exceedsAt_iff hvlt e x y
    have hwire : ∀ (t : ℕ) (ht : t < D.size) (x y : BitString m),
        D.evalWire y ⟨t, ht⟩ < D.evalWire x ⟨t, ht⟩ →
          P₀.nodeMem (wireTargetAux D t ht) x y := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht x y hlt
        rw [wireTargetAux.eq_1]
        split
        · rename_i c hg
          rw [D.evalWire_const y ⟨t, ht⟩ c hg, D.evalWire_const x ⟨t, ht⟩ c hg] at hlt
          exact absurd hlt (lt_irrefl c)
        · rename_i e u₀ u₁ hle hg
          rw [D.evalWire_var y ⟨t, ht⟩ e u₀ u₁ hle hg,
            D.evalWire_var x ⟨t, ht⟩ e u₀ u₁ hle hg] at hlt
          dsimp only [TriangleDagProtocol.nodeMem]
          rw [hleaf_iff]
          cases hx : x e <;> cases hy : y e
          · rw [hx, hy] at hlt
            exact absurd hlt (lt_irrefl _)
          · rw [hx, hy] at hlt
            exact absurd hlt (not_lt_of_ge hle)
          · exact ⟨hx, hy⟩
          · rw [hx, hy] at hlt
            exact absurd hlt (lt_irrefl _)
        · rename_i i f hf hg
          rw [D.evalWire_unary y ⟨t, ht⟩ i f hf hg,
            D.evalWire_unary x ⟨t, ht⟩ i f hf hg] at hlt
          have hi : D.evalWire y ⟨i.val, Nat.lt_trans i.isLt ht⟩ <
              D.evalWire x ⟨i.val, Nat.lt_trans i.isLt ht⟩ :=
            not_le.mp fun hle => not_lt_of_ge (hf hle) hlt
          exact ih i.val i.isLt (Nat.lt_trans i.isLt ht) x y hi
        · rename_i i j g hgm hg
          dsimp only [TriangleDagProtocol.nodeMem, P₀, RealTriangle.mem]
          have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
            (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
          have hget : (binWires D)[(binWires D).idxOf ⟨t, ht⟩]'(List.idxOf_lt_length_of_mem hmem) =
              ⟨t, ht⟩ := List.getElem_idxOf _
          simpa only [hget] using hlt
    have hsolves : P₀.Solves ExceedsAt A B := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy
        exact hwire (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one) x y (hsep x hx y hy)
      · intro kIdx x _ y _ hmem_k
        let w : Fin D.size := (binWires D)[kIdx.val]
        have hw_bin : (D.gates w).isBin = true :=
          (mem_binWires_iff D w).mp (List.getElem_mem kIdx.isLt)
        cases hg : D.gates w with
        | const _ | var _ _ _ _ | unary _ _ _ =>
          rw [hg] at hw_bin
          cases hw_bin
        | bin i j g hgm =>
          have hlt_w : D.evalWire y w < D.evalWire x w := hmem_k
          rw [D.evalWire_bin y w i j g hgm hg, D.evalWire_bin x w i j g hgm hg] at hlt_w
          have hsplit : D.evalWire y ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩ <
              D.evalWire x ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩ ∨
              D.evalWire y ⟨j.val, Nat.lt_trans j.isLt w.isLt⟩ <
              D.evalWire x ⟨j.val, Nat.lt_trans j.isLt w.isLt⟩ := by
            by_contra hnot
            rw [not_or, not_lt, not_lt] at hnot
            exact not_le_of_gt hlt_w (hgm hnot.left hnot.right)
          have hleft : P₀.leftChild kIdx = narrowWireTarget D kIdx i.val i.isLt := by
            change gateLeftChild D kIdx (D.gates w) = _
            rw [hg]
            rfl
          have hright : P₀.rightChild kIdx = narrowWireTarget D kIdx j.val j.isLt := by
            change gateRightChild D kIdx (D.gates w) = _
            rw [hg]
            rfl
          rw [hleft, liftChild_narrowWireTarget, hright, liftChild_narrowWireTarget]
          rcases hsplit with hi | hj
          · exact Or.inl (hwire i.val (Nat.lt_trans i.isLt w.isLt) x y hi)
          · exact Or.inr (hwire j.val (Nat.lt_trans j.isLt w.isLt) x y hj)
      · intro o x _ y _ hmem_o
        exact (hleaf_iff o x y).mp hmem_o
    exact length_binWires D ▸ ⟨P₀, hsolves⟩
  · let c₀ : V := D.eval (fun _ => false)
    let P_empty : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V D.binCount :=
      { innerTri := fun _ => ⟨fun _ => c₀, fun _ => c₀⟩
        leafTri := fun _ => ⟨fun _ => c₀, fun _ => c₀⟩
        leftChild := fun _ => none
        rightChild := fun _ => none
        root := none }
    refine ⟨P_empty, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB
    · intro _ x hx y hy _
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB
    · intro _ x hx y hy _
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB

private abbrev ExtVal (V : Type*) := WithBot (WithTop V)

private def embedVal {V : Type*} (v : V) : ExtVal V :=
  ((v : WithTop V) : WithBot (WithTop V))

private theorem embedVal_le_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a ≤ embedVal b ↔ a ≤ b :=
  WithBot.coe_le_coe.trans WithTop.coe_le_coe

private theorem embedVal_lt_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a < embedVal b ↔ a < b :=
  WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

private def childCond {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) :
    Option (Fin k ⊕ O) → ExtVal V → Y → Prop
  | none, _, _ => True
  | some (.inl i), α, y => α ≤ embedVal ((P.innerTri i).bob y)
  | some (.inr o), α, y => α ≤ embedVal ((P.leafTri o).bob y)

private theorem childCond_anti {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (c : Option (Fin k ⊕ O))
    {α₁ α₂ : ExtVal V} (h : α₁ ≤ α₂) (y : Y) :
    childCond P c α₂ y → childCond P c α₁ y := by
  cases c with
  | none => exact id
  | some s =>
    cases s with
    | inl i => exact fun h₂ => h.trans h₂
    | inr o => exact fun h₂ => h.trans h₂

private noncomputable def dagInnerGate {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) (α β : ExtVal V) : ExtVal V :=
  let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
  let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
  (@Finset.filter (BitString m)
    (fun y => y ∈ B ∧ childCond P c₁ α y ∧ childCond P c₂ β y)
    (Classical.decPred _) univ).inf fun y => embedVal ((P.innerTri j).bob y)

private theorem dagInnerGate_mono {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) :
    ∀ ⦃a₁ a₂ b₁ b₂ : ExtVal V⦄, a₁ ≤ a₂ → b₁ ≤ b₂ →
      dagInnerGate P B j a₁ b₁ ≤ dagInnerGate P B j a₂ b₂ := by
  intro a₁ a₂ b₁ b₂ ha hb
  apply Finset.inf_mono
  intro y hy
  have hy' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_univ y, hy'.right.left,
      childCond_anti P _ ha y hy'.right.right.left,
      childCond_anti P _ hb y hy'.right.right.right⟩

private def dagNodeWireIdx {m k : ℕ} : Option (Fin k ⊕ Fin m) → ℕ
  | none => 0
  | some (.inr e) => 1 + e.val
  | some (.inl i) => 1 + m + i.val

private theorem dagNodeWireIdx_liftChild_lt {m k : ℕ} (j : Fin k)
    (c : Option (Fin j.val ⊕ Fin m)) :
    dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < 1 + m + j.val := by
  cases c with
  | none =>
    dsimp only [TriangleDagProtocol.liftChild, Option.map_none, dagNodeWireIdx]
    omega
  | some s =>
    cases s with
    | inr e =>
      dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
        dagNodeWireIdx]
      have := e.isLt
      omega
    | inl i =>
      dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
        Fin.castLE_mk, dagNodeWireIdx]
      have hi : i.val < j.val := i.isLt
      change 1 + m + i.val < 1 + m + j.val
      omega

private noncomputable def dagStepGate {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) :
    CuttingPlanes.MonRealGate m (ExtVal V) (1 + m + j.val) :=
  .bin ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.leftChild j)),
      dagNodeWireIdx_liftChild_lt j (P.leftChild j)⟩
    ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.rightChild j)),
      dagNodeWireIdx_liftChild_lt j (P.rightChild j)⟩
    (dagInnerGate P B j) (dagInnerGate_mono P B j)

private theorem dagStepGate_cast_eq {m k t : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) {j₁ j₂ : Fin k} (hj : j₁ = j₂)
    (h1 : 1 + m + j₁.val = t) (h2 : 1 + m + j₂.val = t) :
    (h1 ▸ dagStepGate P B j₁) = (h2 ▸ dagStepGate P B j₂) := by
  subst hj
  rfl

/-- **Converse `TriangleDagProtocol → MonRealDAG` equivalence** (`D.binCount ≤ k`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` over
`[LinearOrder V]` compiles to a `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
separating `A` from `B` at threshold `tau`. -/
theorem TriangleDagProtocol.exists_monRealDAG {m k : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)}
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (hP : P.Solves ExceedsAt A B) :
    ∃ (D : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      D.binCount ≤ k ∧
      (∀ x ∈ A, tau ≤ D.eval x) ∧
      (∀ y ∈ B, D.eval y < tau) := by
  classical
  let v₀ (e : Fin m) : ExtVal V :=
    (univ.filter fun x : BitString m => x ∈ A ∧ x e = false).sup
      fun x => embedVal ((P.leafTri e).alice x)
  let v₁ (e : Fin m) : ExtVal V :=
    (univ.filter fun y : BitString m => y ∈ B ∧ y e = true).inf
      fun y => embedVal ((P.leafTri e).bob y)
  have hvle (e : Fin m) : v₀ e ≤ v₁ e := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨_, hxA, hxe⟩ := mem_filter.mp hx
    apply Finset.le_inf
    intro y hy
    obtain ⟨_, hyB, _⟩ := mem_filter.mp hy
    rw [embedVal_le_iff]
    by_contra hgt
    have hmem : (P.leafTri e).mem x y := not_le.mp hgt
    have hex : ExceedsAt x y e := hP.leaf_sound e x hxA y hyB hmem
    rw [hex.left] at hxe
    exact Bool.noConfusion hxe
  have hWireLtAll (r : Option (Fin k ⊕ Fin m)) :
      dagNodeWireIdx (m := m) (k := k) r < 1 + m + k := by
    cases r with
    | none =>
      dsimp only [dagNodeWireIdx]
      omega
    | some s =>
      cases s with
      | inr e =>
        dsimp only [dagNodeWireIdx]
        have := e.isLt
        omega
      | inl i =>
        dsimp only [dagNodeWireIdx]
        have := i.isLt
        omega
  let rootGate : CuttingPlanes.MonRealGate m (ExtVal V) (1 + m + k) :=
    match P.root with
    | none => .const (if B = ∅ then ⊤ else ⊥)
    | some r => .unary ⟨dagNodeWireIdx (m := m) (k := k) (some r), hWireLtAll (some r)⟩
        id monotone_id
  have hRootNotBin : rootGate.isBin = false := by
    dsimp only [rootGate]
    cases P.root <;> rfl
  let D : CuttingPlanes.MonRealDAG m (ExtVal V) :=
    { size := 1 + m + k + 1
      hPos := by omega
      gates := fun t =>
        if ht0 : t.val = 0 then
          .const ⊥
        else if htm : t.val < 1 + m then
          let e : Fin m := ⟨t.val - 1, by omega⟩
          .var e (v₀ e) (v₁ e) (hvle e)
        else if htk : t.val < 1 + m + k then
          let j : Fin k := ⟨t.val - (1 + m), by omega⟩
          (show 1 + m + j.val = t.val by
            dsimp only [j]
            omega) ▸ dagStepGate P B j
        else
          (show 1 + m + k = t.val by
            have := t.isLt
            omega) ▸ rootGate }
  have hbin : D.binCount ≤ k := by
    unfold CuttingPlanes.MonRealDAG.binCount
    rw [List.countP_eq_length_filter]
    have hmap : ((List.finRange D.size).filter fun t => (D.gates t).isBin) ⊆
        (List.finRange k).map fun j =>
          ⟨1 + m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt _)⟩ := by
      intro t ht
      have htb : (D.gates t).isBin = true := (List.mem_filter.mp ht).right
      dsimp only [D] at htb
      split_ifs at htb with ht0 htm htk
      · cases htb
      · cases htb
      · rw [List.mem_map]
        refine ⟨⟨t.val - (1 + m), by omega⟩, List.mem_finRange _, ?_⟩
        ext
        dsimp only
        omega
      · have hcast {n₁ n₂ : ℕ} (h : n₁ = n₂)
            (g : CuttingPlanes.MonRealGate m (ExtVal V) n₁) :
            (h ▸ g).isBin = g.isBin := by
          subst h
          rfl
        rw [hcast _ rootGate, hRootNotBin] at htb
        cases htb
    calc ((List.finRange D.size).filter fun t => (D.gates t).isBin).length
        ≤ ((List.finRange k).map fun j : Fin k =>
            (⟨1 + m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt _)⟩ :
              Fin D.size)).length :=
          ((List.nodup_finRange D.size).filter _).length_le_of_subset hmap
      _ = k := by simp only [List.length_map, List.length_finRange]
  have hLeafInv (e : Fin m) :
      let w : Fin D.size := ⟨1 + e.val, Nat.lt_succ_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left e.isLt 1) (Nat.le_add_right _ _))⟩
      (∀ x ∈ A, embedVal ((P.leafTri e).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.leafTri e).bob y)) := by
    intro w
    have hgw : D.gates w = .var e (v₀ e) (v₁ e) (hvle e) := by
      dsimp only [D, w]
      rw [dite_eq_right (by omega), dite_eq_left (Nat.add_lt_add_left e.isLt 1)]
      have heq : (⟨1 + e.val - 1, by omega⟩ : Fin m) = e :=
        Fin.ext (Nat.add_sub_cancel_left 1 e.val)
      simp only [heq]
    constructor
    · intro x hxA
      rw [D.evalWire_var x w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hxe : x e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.le_sup (f := fun x' => embedVal ((P.leafTri e).alice x'))
          (mem_filter.mpr ⟨mem_univ x, hxA, hxe⟩)
      · simp only [↓reduceIte]
        apply Finset.le_inf
        intro y hy
        obtain ⟨_, hyB, hye⟩ := mem_filter.mp hy
        rw [embedVal_le_iff]
        by_contra hgt
        have hex := hP.leaf_sound e x hxA y hyB (not_le.mp hgt)
        rw [hex.right] at hye
        exact Bool.noConfusion hye
    · intro y hyB
      rw [D.evalWire_var y w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hye : y e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Finset.sup_le
        intro x hx
        obtain ⟨_, hxA, hxe⟩ := mem_filter.mp hx
        rw [embedVal_le_iff]
        by_contra hgt
        have hex := hP.leaf_sound e x hxA y hyB (not_le.mp hgt)
        rw [hex.left] at hxe
        exact Bool.noConfusion hxe
      · simp only [↓reduceIte]
        exact Finset.inf_le (mem_filter.mpr ⟨mem_univ y, hyB, hye⟩)
  have hInnerInv : ∀ (idx : ℕ) (hidx : idx < k),
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, Nat.lt_succ_of_lt (Nat.add_lt_add_left hidx _)⟩
      (∀ x ∈ A, embedVal ((P.innerTri j).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.innerTri j).bob y)) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, Nat.lt_succ_of_lt (Nat.add_lt_add_left hidx _)⟩
      let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
      let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
      let w₁ : Fin (1 + m + idx) := ⟨dagNodeWireIdx (m := m) (k := k) c₁,
        dagNodeWireIdx_liftChild_lt j (P.leftChild j)⟩
      let w₂ : Fin (1 + m + idx) := ⟨dagNodeWireIdx (m := m) (k := k) c₂,
        dagNodeWireIdx_liftChild_lt j (P.rightChild j)⟩
      have hgw : D.gates w = .bin w₁ w₂ (dagInnerGate P B j) (dagInnerGate_mono P B j) := by
        change D.gates w = dagStepGate P B j
        dsimp only [D, w]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        generalize_proofs hp1 hp2
        have hj_eq : (⟨1 + m + idx - (1 + m), hp1⟩ : Fin k) = j := by
          ext
          dsimp only [j]
          omega
        exact dagStepGate_cast_eq P B hj_eq hp2 rfl
      have hChildBound (c : Option (Fin j.val ⊕ Fin m))
          (hcLt : dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < D.size) :
          (∀ y ∈ B, childCond P (TriangleDagProtocol.liftChild j c)
            (D.evalWire y ⟨dagNodeWireIdx (m := m) (k := k)
              (TriangleDagProtocol.liftChild j c), hcLt⟩) y) ∧
          (∀ x ∈ A, ∀ y ∈ B, P.nodeMem (TriangleDagProtocol.liftChild j c) x y →
            ¬ childCond P (TriangleDagProtocol.liftChild j c)
              (D.evalWire x ⟨dagNodeWireIdx (m := m) (k := k)
                (TriangleDagProtocol.liftChild j c), hcLt⟩) y) := by
        cases c with
        | none =>
          exact ⟨fun _ _ => trivial, fun _ _ _ _ hmem _ => hmem⟩
        | some s =>
          cases s with
          | inr e =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              TriangleDagProtocol.nodeMem, RealTriangle.mem, childCond, dagNodeWireIdx]
            exact ⟨fun y hyB => (hLeafInv e).right y hyB,
              fun x hxA _ _ hmem hcond =>
                not_lt_of_ge (((hLeafInv e).left x hxA).trans hcond) (embedVal_lt_iff.mpr hmem)⟩
          | inl i =>
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
              Fin.castLE_mk, TriangleDagProtocol.nodeMem, RealTriangle.mem, childCond,
              dagNodeWireIdx]
            have hi := ih i.val i.isLt (Nat.lt_trans i.isLt hidx)
            exact ⟨fun y hyB => hi.right y hyB,
              fun x hxA _ _ hmem hcond =>
                not_lt_of_ge ((hi.left x hxA).trans hcond) (embedVal_lt_iff.mpr hmem)⟩
      constructor
      · intro x hxA
        rw [D.evalWire_bin x w w₁ w₂ _ _ hgw]
        unfold dagInnerGate
        apply Finset.le_inf
        intro y hy
        obtain ⟨_, hyB, hc1, hc2⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
        rw [embedVal_le_iff]
        by_contra hgt
        rcases hP.step_covers j x hxA y hyB (not_le.mp hgt) with hm1 | hm2
        · exact (hChildBound (P.leftChild j) (Nat.lt_trans w₁.isLt w.isLt)).right
            x hxA y hyB hm1 hc1
        · exact (hChildBound (P.rightChild j) (Nat.lt_trans w₂.isLt w.isLt)).right
            x hxA y hyB hm2 hc2
      · intro y hyB
        rw [D.evalWire_bin y w w₁ w₂ _ _ hgw]
        unfold dagInnerGate
        apply Finset.inf_le
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ y, hyB,
          (hChildBound (P.leftChild j) (Nat.lt_trans w₁.isLt w.isLt)).left y hyB,
          (hChildBound (P.rightChild j) (Nat.lt_trans w₂.isLt w.isLt)).left y hyB⟩
  let outW : Fin D.size := ⟨1 + m + k, Nat.lt_succ_self _⟩
  have hEvalEq : ∀ z : BitString m, D.eval z = D.evalWire z outW := fun z => by
    unfold CuttingPlanes.MonRealDAG.eval
    congr 1
  have hg_out_base : D.gates outW = rootGate := by
    dsimp only [D, outW]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  cases hroot : P.root with
  | none =>
    have hg_out : D.gates outW = .const (if B = ∅ then ⊤ else ⊥) := by
      rw [hg_out_base]
      dsimp only [rootGate]
      rw [hroot]
    refine ⟨D, ⊤, hbin, ?_, ?_⟩
    · intro x hxA
      rw [hEvalEq, D.evalWire_const x outW _ hg_out]
      by_cases hB0 : B = ∅
      · rw [ite_eq_left hB0]
      · obtain ⟨y, hyB⟩ := Set.ne_empty_iff_nonempty.mp hB0
        have hrc := hP.root_covers x hxA y hyB
        rw [hroot] at hrc
        exact hrc.elim
    · intro y hyB
      have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y, hyB⟩
      rw [hEvalEq, D.evalWire_const y outW _ hg_out, ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤
  | some r =>
    let rWire : Fin (1 + m + k) :=
      ⟨dagNodeWireIdx (m := m) (k := k) (some r), hWireLtAll (some r)⟩
    have hg_out : D.gates outW = .unary rWire id monotone_id := by
      rw [hg_out_base]
      dsimp only [rootGate]
      rw [hroot]
    let a_r : BitString m → V := Sum.elim (fun i => (P.innerTri i).alice)
      (fun e => (P.leafTri e).alice) r
    let b_r : BitString m → V := Sum.elim (fun i => (P.innerTri i).bob)
      (fun e => (P.leafTri e).bob) r
    have hrInv :
        let rwFin : Fin D.size := ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩
        (∀ x ∈ A, embedVal (a_r x) ≤ D.evalWire x rwFin) ∧
        (∀ y ∈ B, D.evalWire y rwFin ≤ embedVal (b_r y)) := by
      cases r with
      | inl i => exact hInnerInv i.val i.isLt
      | inr e => exact hLeafInv e
    let tau : ExtVal V := (univ.filter fun x : BitString m => x ∈ A).inf fun x => embedVal (a_r x)
    refine ⟨D, tau, hbin, ?_, ?_⟩
    · intro x hxA
      rw [hEvalEq, D.evalWire_unary x outW rWire id monotone_id hg_out, id_eq]
      exact (Finset.inf_le (mem_filter.mpr ⟨mem_univ x, hxA⟩)).trans (hrInv.left x hxA)
    · intro y hyB
      rw [hEvalEq, D.evalWire_unary y outW rWire id monotone_id hg_out, id_eq]
      have hy_le : D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ ≤ embedVal (b_r y) :=
        hrInv.right y hyB
      have hy_lt_top :
          D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ < (⊤ : ExtVal V) :=
        lt_of_le_of_lt hy_le (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (b_r y)))
      rw [Finset.lt_inf_iff hy_lt_top]
      intro x hxF
      have hxA : x ∈ A := (mem_filter.mp hxF).right
      have hrc := hP.root_covers x hxA y hyB
      rw [hroot] at hrc
      have hlt_v : b_r y < a_r x := by cases r <;> exact hrc
      exact lt_of_le_of_lt hy_le (embedVal_lt_iff.mpr hlt_v)

/-! ### Part 2: General Real-Halfspace Semantic Interpolation -/

/-- **General real-halfspace semantic interpolation** [Krajíček][Krajicek1997],
[Pudlák][Pudlak1997], [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016], [Sokolov2017]: any
`k`-line semantic refutation whose lines admit complement-triangles on `Models 𝒜 × Models ℬ` over
`[LinearOrder V]` and whose `𝒜`-initial lines each solve `ExceedsAt` at a single coordinate
`e : Fin m` per `𝒜`-axiom (`hleaf`) yields a separating `MonRealDAG m (WithBot (WithTop V))` with
`C.binCount ≤ k`. -/
theorem exists_monRealDAG_of_realTriangle_semanticRefutation {m k : ℕ}
    {Y Z V : Type*} [LinearOrder V]
    {𝒜 : Set (Set (Fin m ⊕ Y → Bool))} {ℬ : Set (Set (Fin m ⊕ Z → Bool))}
    {D : Fin k → Set (Fin m ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (SemanticDerivation.initSets 𝒜 ℬ) D)
    (tri : Fin k → RealTriangle ((Fin m → Bool) × (Y → Bool)) ((Fin m → Bool) × (Z → Bool)) V)
    (htri : ∀ j a b, a ∈ SemanticDerivation.Models 𝒜 →
      b ∈ SemanticDerivation.Models ℬ →
      ((tri j).mem a b ↔ ¬ SemanticDerivation.MemRight (D j) a b))
    (hleaf : ∀ j S, S ∈ 𝒜 → SemanticDerivation.leftCylinder S = D j →
      ∃ e : Fin m, ∀ a ∈ SemanticDerivation.Models 𝒜,
        ∀ b ∈ SemanticDerivation.Models ℬ,
          (tri j).mem a b → ExceedsAt a.fst b.fst e) :
    ∃ (C : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      C.binCount ≤ k ∧
      (∀ u q, (u, q) ∈ SemanticDerivation.Models 𝒜 → tau ≤ C.eval u) ∧
      (∀ v r, (v, r) ∈ SemanticDerivation.Models ℬ → C.eval v < tau) := by
  classical
  let A : Set (BitString m) := {u | ∃ q, (u, q) ∈ SemanticDerivation.Models 𝒜}
  let B : Set (BitString m) := {v | ∃ r, (v, r) ∈ SemanticDerivation.Models ℬ}
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨u₀, q₀, hA₀⟩, ⟨v₀, r₀, hB₀⟩⟩ := hAB
    obtain ⟨hder, j₀, hj₀⟩ := hD
    have hmem_j₀ : (tri j₀).mem (u₀, q₀) (v₀, r₀) :=
      (htri j₀ (u₀, q₀) (v₀, r₀) hA₀ hB₀).mpr (by simp only [SemanticDerivation.MemRight, hj₀,
        Set.mem_empty_iff_false, not_false_eq_true])
    let v_lo : V := (tri j₀).bob (v₀, r₀)
    let v_hi : V := (tri j₀).alice (u₀, q₀)
    have hvlt : v_lo < v_hi := hmem_j₀
    let witA (u : BitString m) : Y → Bool :=
      if hu : u ∈ A then hu.choose else fun _ => false
    let witB (v : BitString m) : Z → Bool :=
      if hv : v ∈ B then hv.choose else fun _ => false
    have hwitA {u : BitString m} (hu : u ∈ A) : (u, witA u) ∈ SemanticDerivation.Models 𝒜 := by
      dsimp only [witA]
      rw [dite_eq_left hu]
      exact hu.choose_spec
    have hwitB {v : BitString m} (hv : v ∈ B) : (v, witB v) ∈ SemanticDerivation.Models ℬ := by
      dsimp only [witB]
      rw [dite_eq_left hv]
      exact hv.choose_spec
    let P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k :=
      { innerTri := fun j =>
          ⟨fun u => (tri j).alice (u, witA u), fun v => (tri j).bob (v, witB v)⟩
        leafTri := fun e =>
          ⟨fun u => if u e then v_hi else v_lo, fun v => if v e then v_hi else v_lo⟩
        leftChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose.val, hd.choose_spec.choose_spec.left⟩)
          else if hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j then
            some (.inr (hleaf j hAc.choose hAc.choose_spec.left hAc.choose_spec.right).choose)
          else
            none
        rightChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose_spec.choose.val, hd.choose_spec.choose_spec.right.left⟩)
          else
            none
        root := some (.inl j₀) }
    have hleaf_iff (e : Fin m) (u v : BitString m) :
        (P.leafTri e).mem u v ↔ ExceedsAt u v e :=
      leafTri_mem_exceedsAt_iff hvlt e u v
    have hP : P.Solves ExceedsAt A B := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv
        exact (htri j₀ (u, witA u) (v, witB v) (hwitA hu) (hwitB hv)).mpr
          (by simp only [SemanticDerivation.MemRight, hj₀, Set.mem_empty_iff_false,
            not_false_eq_true])
      · intro j u hu v hv hmem_j
        have hnotj : ¬ SemanticDerivation.MemRight (D j) (u, witA u) (v, witB v) :=
          (htri j (u, witA u) (v, witB v) (hwitA hu) (hwitB hv)).mp hmem_j
        by_cases hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j
        · have hl : P.leftChild j =
              some (.inl ⟨hd.choose.val, hd.choose_spec.choose_spec.left⟩) := dite_eq_left hd
          have hr : P.rightChild j =
              some (.inl ⟨hd.choose_spec.choose.val, hd.choose_spec.choose_spec.right.left⟩) :=
            dite_eq_left hd
          rw [hl, hr]
          dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl,
            Fin.castLE_mk, Fin.eta, TriangleDagProtocol.nodeMem]
          have hsub := hd.choose_spec.choose_spec.right.right
          by_cases h1 : SemanticDerivation.MemRight (D hd.choose) (u, witA u) (v, witB v)
          · have hnot2 : ¬ SemanticDerivation.MemRight
                (D hd.choose_spec.choose) (u, witA u) (v, witB v) :=
              fun h2 => hnotj (hsub ⟨h1, h2⟩)
            exact Or.inr ((htri hd.choose_spec.choose (u, witA u) (v, witB v)
              (hwitA hu) (hwitB hv)).mpr hnot2)
          · exact Or.inl ((htri hd.choose (u, witA u) (v, witB v)
              (hwitA hu) (hwitB hv)).mpr h1)
        · by_cases hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j
          · have hl : P.leftChild j =
                some (.inr (hleaf j hAc.choose hAc.choose_spec.left
                  hAc.choose_spec.right).choose) := by
              dsimp only [P]
              rw [dite_eq_right hd, dite_eq_left hAc]
            rw [hl]
            dsimp only [TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
              TriangleDagProtocol.nodeMem]
            rw [hleaf_iff]
            exact Or.inl ((hleaf j hAc.choose hAc.choose_spec.left
              hAc.choose_spec.right).choose_spec
              (u, witA u) (hwitA hu) (v, witB v) (hwitB hv) hmem_j)
          · rcases hder j with (hA' | ⟨S, hS, hSD⟩) | huniv | hd'
            · exact absurd hA' hAc
            · exact absurd (by
                simpa only [SemanticDerivation.MemRight, ← hSD,
                  SemanticDerivation.mem_rightCylinder] using hwitB hv S hS) hnotj
            · exact absurd (by
                simp only [SemanticDerivation.MemRight, huniv, Set.mem_univ]) hnotj
            · exact absurd hd' hd
      · intro o u _ v _ hmem_o
        exact (hleaf_iff o u v).mp hmem_o
    obtain ⟨C, tau, hbin, hCA, hCB⟩ := P.exists_monRealDAG hP
    exact ⟨C, tau, hbin, fun u q h => hCA u ⟨q, h⟩, fun v r h => hCB v ⟨r, h⟩⟩
  · let valConst : ExtVal V := if B = ∅ then ⊤ else ⊥
    let C : CuttingPlanes.MonRealDAG m (ExtVal V) :=
      { size := 1
        hPos := Nat.zero_lt_one
        gates := fun _ => .const valConst }
    have hbin : C.binCount ≤ k := Nat.zero_le k
    have heval : ∀ z : BitString m, C.eval z = valConst := fun z =>
      C.evalWire_const z ⟨0, Nat.zero_lt_one⟩ valConst rfl
    refine ⟨C, ⊤, hbin, ?_, ?_⟩
    · intro u q hAq
      rw [heval]
      by_cases hB0 : B = ∅
      · dsimp only [valConst]
        rw [ite_eq_left hB0]
      · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hB0
        exact absurd ⟨⟨u, q, hAq⟩, ⟨v, hv⟩⟩ hAB
    · intro v r hBr
      have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨v, r, hBr⟩
      rw [heval]
      dsimp only [valConst]
      rw [ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤

end Cslib.Circuits.Fusion
