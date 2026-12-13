/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Flow
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
import Mathlib.Tactic.Linarith

/-!
# Compiling star-local signals to exact-one constraints

Represent a finite signal by equality tests against each value. Five slots suffice
to express ternary constraints on possibly repeated observations using distinct
bits. A binary operation on an alphabet of size r costs quadratically many
clauses. Only the observations in the finite certificate will become columns.

## Main results

* `raw_no` constructs locally valid clauses that force a simultaneous solution
  of both layers and hence have no Boolean solution.
-/

namespace Cslib.Logic.PL.CoupledFlow.Local

open Finset

variable {V Ω : Type}

/-- A truth predicate evaluated at one vertex's view. -/
public abbrev Atom (V Ω : Type) := V × (Ω → Prop)
/-- An observation with one of five slots to keep clause variables distinct. -/
public abbrev Bit (V Ω : Type) := Atom V Ω × Fin 5
/-- Boolean values of the slotted observations. -/
public abbrev Assignment (V Ω : Type) := Bit V Ω → Bool

/-- What each owner observes and the local consistency condition at that owner. -/
public structure View (V Ω : Type) where
  /-- Project a state onto the data available at the given vertex. -/
  see : V → Ω → Ω
  /-- Local validity of a state at the vertex. -/
  good : V → Ω → Prop

/-- All five copies of an observation read the same vertex. -/
@[expose] public def owner : Bit V Ω → V := fun ((v, _), _) => v

variable (M : View V Ω)

open scoped Classical in
/-- Interpret a bit at the state projected to its owner. -/
@[expose] public noncomputable def readBit (w : Ω) (b : Bit V Ω) : Bool :=
  let ((v, p), _) := b
  decide (p (M.see v w))

/-- A triple with exactly one true bit whenever its owners are locally consistent. -/
@[expose] public def Legal (s : Finset (Bit V Ω)) :=
  #s = 3 ∧ ∀ w, (∀ b ∈ s, M.good (owner b) w) → tally s (readBit M w) = 1

/-- A finite collection of legal clauses forcing a property within the given size budget. -/
@[expose] public def Force (n : ℕ) (P : Assignment V Ω → Prop) : Prop :=
  ∃ F : Finset (Finset (Bit V Ω)), #F ≤ n ∧ (∀ s ∈ F, Legal M s) ∧
    ∀ a, (∀ s ∈ F, tally s a = 1) → P a

variable {M} {n m : ℕ} {P Q : Assignment V Ω → Prop}

private theorem Force.weaken (h : Force M n P) (le : n ≤ m)
    (imp : ∀ a, P a → Q a) : Force M m Q := by
  obtain ⟨F, hF, hv, hp⟩ := h
  exact ⟨F, hF.trans le, hv, fun a ha => imp a (hp a ha)⟩

open scoped Classical in
private theorem Force.pair (h : Force M n P) (k : Force M m Q) :
    Force M (n + m) (fun a => P a ∧ Q a) := by
  obtain ⟨F, hF, hv, hp⟩ := h
  obtain ⟨G, hG, hw, hq⟩ := k
  exact ⟨F ∪ G, (card_union_le _ _).trans (Nat.add_le_add hF hG),
    fun s hs => (mem_union.mp hs).elim (hv s) (hw s), fun a ha =>
    ⟨hp a (fun s hs => ha s (mem_union_left _ hs)), hq a (fun s hs => ha s (mem_union_right _ hs))⟩⟩

open scoped Classical in
private theorem batch {I : Type} (s : Finset I) (P : I → Assignment V Ω → Prop)
    (h : ∀ i ∈ s, Force M n (P i)) : Force M (#s * n) (fun a => ∀ i ∈ s, P i a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s hi ih =>
    refine ((h i (by simp)).pair (ih fun j hj => h j (mem_insert_of_mem hj))).weaken
      (by rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]) ?_
    simpa only [forall_mem_insert] using fun a => id (α := P i a ∧ ∀ j ∈ s, P j a)

private def one (x y z : Bool) := x.toNat + y.toNat + z.toNat = 1

open scoped Classical in
private theorem three (x y z : Bit V Ω) (h : x.2 ≠ y.2) (i : x.2 ≠ z.2) (j : y.2 ≠ z.2)
    (a : Assignment V Ω) : tally {x, y, z} a = 1 ↔ one (a x) (a y) (a z) := by
  have h₁ : x ≠ y := fun e => h (congrArg Prod.snd e)
  have h₂ : x ≠ z := fun e => i (congrArg Prod.snd e)
  have h₃ : y ≠ z := fun e => j (congrArg Prod.snd e)
  rw [tally, card_filter]
  simp [-sum_boole, h₁, h₂, h₃, one, Bool.toNat, add_assoc]

variable (M)

open scoped Classical in
private theorem clause (x y z : Bit V Ω) (h : x.2 ≠ y.2) (i : x.2 ≠ z.2) (j : y.2 ≠ z.2)
    (valid : ∀ w, M.good (owner x) w → M.good (owner y) w → M.good (owner z) w →
      one (readBit M w x) (readBit M w y) (readBit M w z)) :
    Force M 1 (fun a => one (a x) (a y) (a z)) := by
  have h₁ : x ≠ y := fun e => h (congrArg Prod.snd e)
  have h₂ : x ≠ z := fun e => i (congrArg Prod.snd e)
  have h₃ : y ≠ z := fun e => j (congrArg Prod.snd e)
  refine ⟨{{x, y, z}}, by simp, ?_, fun a ha => (three x y z h i j a).mp (ha _ (by simp))⟩
  simp only [mem_singleton, forall_eq]
  exact ⟨by simp [h₁, h₂, h₃], fun w hw => (three x y z h i j _).mpr
    (valid w (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)))⟩

private def holds (a : Assignment V Ω) (x : Atom V Ω) : Prop := a (x, 0) = true

private theorem copy (x : Atom V Ω) (i : Fin 5) (hi : i < 3) :
    Force M 2 (fun a => a (x, i) = a (x, 0)) := by
  let y : Bit V Ω := ((x.1, fun w => ¬ x.2 w), 3)
  let z : Bit V Ω := ((x.1, fun _ => False), 4)
  have aux (j : Fin 5) (hj : j < 3) := clause M (x, j) y z
    (by change j ≠ 3; omega) (by change j ≠ 4; omega) (by change (3 : Fin 5) ≠ 4; decide)
    (by
      intro w _ _ _
      by_cases e : x.2 (M.see x.1 w) <;> simp [y, z, one, readBit, e])
  refine ((aux i hi).pair (aux 0 (by decide))).weaken (by decide) ?_
  intro a ha
  dsimp only [one] at ha
  cases h₁ : a (x, i) <;> cases h₂ : a (x, 0) <;> simp [h₁, h₂] at ha ⊢ <;> omega

open scoped Classical in
private theorem enforce (x y z : Atom V Ω)
    (valid : ∀ w, M.good x.1 w → M.good y.1 w → M.good z.1 w →
      one (decide (x.2 (M.see x.1 w))) (decide (y.2 (M.see y.1 w)))
        (decide (z.2 (M.see z.1 w)))) :
    Force M 7 (fun a => one (a (x, 0)) (a (y, 0)) (a (z, 0))) := by
  have t := clause M (x, 0) (y, 1) (z, 2) (by change (0 : Fin 5) ≠ 1; decide)
    (by change (0 : Fin 5) ≠ 2; decide) (by change (1 : Fin 5) ≠ 2; decide) valid
  refine ((t.pair (copy M y 1 (by decide))).pair (copy M z 2 (by decide))).weaken (by decide) ?_
  rintro a ⟨⟨h, hy⟩, hz⟩
  rwa [hy, hz] at h

open scoped Classical in
private theorem always (v : V) (p : Ω → Prop) (h : ∀ w, M.good v w → p (M.see v w)) :
    Force M 7 (fun a => holds a (v, p)) := by
  have t := enforce M (v, p) (v, fun _ => False) (v, fun _ => False)
    (by intro w hw _ _; simp [one, h w hw])
  refine t.weaken le_rfl ?_
  intro a ha
  unfold holds
  unfold one at ha
  cases h₁ : a ((v, p), 0) <;> simp [h₁] at ha ⊢
  omega

open scoped Classical in
private theorem mutex (v : V) (p q : Ω → Prop) (h : ∀ w, M.good v w →
    p (M.see v w) → q (M.see v w) → False) :
    Force M 7 (fun a => holds a (v, p) → holds a (v, q) → False) := by
  have t := enforce M (v, p) (v, q) (v, fun x => ¬p x ∧ ¬q x) (by
    intro w hw _ _
    have := h w hw
    by_cases hp : p (M.see v w) <;> by_cases hq : q (M.see v w) <;>
      simp [hp, hq, one] at * )
  refine t.weaken le_rfl ?_
  intro a ha hp hq
  unfold holds at hp hq
  simp [one, hp, hq] at ha
  omega

open scoped Classical in
private theorem complement (v : V) (p : Ω → Prop) :
    Force M 14 (fun a => holds a (v, fun w => ¬p w) ↔ ¬holds a (v, p)) := by
  let z : Ω → Prop := fun _ => False
  have t := enforce M (v, p) (v, fun w => ¬p w) (v, z)
    (by intro w _ _ _; by_cases h : p (M.see v w) <;> simp [one, h, z])
  refine (t.pair (mutex M v z z (by simp [z]))).weaken le_rfl ?_
  rintro a ⟨ha, hz⟩
  unfold holds at *
  have hf : a ((v, z), 0) = false := by cases h : a ((v, z), 0) <;> simp_all
  cases h₁ : a ((v, p), 0) <;> cases h₂ : a ((v, fun w => ¬p w), 0) <;>
    simp [one, hf, h₁, h₂] at ha ⊢

open scoped Classical in
private theorem same (v u : V) (p q : Ω → Prop)
    (h : ∀ w, M.good v w → M.good u w → (p (M.see v w) ↔ q (M.see u w))) :
    Force M 14 (fun a => holds a (v, p) ↔ holds a (u, q)) := by
  let y : Atom V Ω := (v, fun w => ¬p w)
  let z : Atom V Ω := (v, fun _ => False)
  have t := enforce M (v, p) y z (by
    intro w _ _ _; by_cases hp : p (M.see v w) <;> simp [one, y, z, hp])
  have t' := enforce M (u, q) y z (by
    intro w hu hv _
    by_cases hp : p (M.see v w) <;> simp [one, y, z, ← h w hv hu, hp])
  refine (t.pair t').weaken le_rfl ?_
  intro a ha
  unfold holds
  unfold one at ha
  cases h₁ : a ((v, p), 0) <;> cases h₂ : a ((u, q), 0) <;>
    simp [h₁, h₂] at ha ⊢ <;> omega

open scoped Classical in
/-- A binary local implication, including the case of impossible inputs. -/
private theorem imply (v : V) (p q r : Ω → Prop) (h : ∀ w, M.good v w →
    p (M.see v w) → q (M.see v w) → r (M.see v w)) :
    Force M 49 (fun a => holds a (v, p) → holds a (v, q) → holds a (v, r)) := by
  let d := fun x => p x ∧ q x
  let e := fun x => p x ∧ ¬q x
  have t := enforce M (v, fun x => ¬p x) (v, d) (v, e) (by
    intro w _ _ _
    by_cases hp : p (M.see v w) <;> by_cases hq : q (M.see v w) <;>
      simp [one, hp, hq, d, e])
  have t₁ := mutex M v q e (fun _ _ hq he => he.2 hq)
  have t₂ := mutex M v d (fun w => ¬ r w) (fun w hw hd hn => hn (h w hw hd.1 hd.2))
  refine ((((t.pair t₁).pair t₂).pair (complement M v p)).pair
    (complement M v r)).weaken le_rfl ?_
  rintro a ⟨⟨⟨⟨ho, he⟩, hd⟩, hp⟩, hr⟩ ap aq
  by_contra hn
  have h₁ := mt hp.mp (not_not.mpr ap)
  have h₂ : ¬holds a (v, e) := he aq
  have h₃ : ¬holds a (v, d) := fun h' => hd h' (hr.mpr hn)
  simp only [holds, Bool.not_eq_true] at h₁ h₂ h₃
  simp [one, h₁, h₂, h₃] at ho

end Cslib.Logic.PL.CoupledFlow.Local

namespace Cslib.Logic.PL.CoupledFlow.Local

open Finset

variable {V Ω R : Type} (M : View V Ω) (v : V)

private def hit (a : Assignment V Ω) (v : V) (x : Ω → R) (i : R) :=
  holds a (v, fun w => x w = i)

open scoped Classical in
private theorem choose_in (x : Ω → R) (s : Finset R) :
    Force M (100 * #s + 7) (fun a =>
      holds a (v, fun w => x w ∈ s) → ∃ i ∈ s, hit a v x i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine (mutex M v (fun w => x w ∈ (∅ : Finset R)) (fun w => x w ∈ (∅ : Finset R))
      (by simp)).weaken (by simp) ?_
    exact fun _ h h' => (h h' h').elim
  | @insert i s hi ih =>
    have step := imply M v (fun w => x w ∈ insert i s) (fun w => ¬ x w = i)
      (fun w => x w ∈ s) (by
        intro w _ hw hn
        exact (mem_insert.mp hw).resolve_left hn)
    refine ((ih.pair step).pair (complement M v (fun w => x w = i))).weaken
      (by rw [card_insert_of_notMem hi]; omega) ?_
    rintro a ⟨⟨h₁, h₂⟩, h₃⟩ hp
    by_cases h : hit a v x i
    · exact ⟨i, mem_insert_self _ _, h⟩
    obtain ⟨j, hj, hj'⟩ := h₁ (h₂ hp (h₃.mpr h))
    exact ⟨j, mem_insert_of_mem hj, hj'⟩

open scoped Classical in
private noncomputable def pick [Nonempty R] (p : R → Prop) :=
  if h : ∃ i, p i then h.choose else Classical.arbitrary R

private noncomputable def val [Nonempty R] (a : Assignment V Ω) (v : V) (x : Ω → R) :=
  pick (hit a v x)

variable [Fintype R] [Nonempty R]

/-- Uniform quadratic clause allowance for finite signal comparisons. -/
@[expose] public def cost (R : Type) [Fintype R] := 150 * (Fintype.card R + 1) ^ 2

private theorem select (x : Ω → R) :
    Force M (100 * Fintype.card R + 14) (fun a => hit a v x (val a v x)) := by
  refine ((choose_in M v x univ).pair (always M v (fun w => x w ∈ (univ : Finset R))
    (by simp))).weaken (by simp) ?_
  rintro a ⟨h, t⟩
  obtain ⟨i, _, hi⟩ := h t
  have he : ∃ j, hit a v x j := ⟨i, hi⟩
  rw [val, pick, dite_eq_left he]
  exact he.choose_spec

private theorem compare (u : V) (x y : Ω → R)
    (h : ∀ w, M.good v w → M.good u w → x (M.see v w) = y (M.see u w)) :
    Force M (cost R) (fun a => val a v x = val a u y) := by
  have step (i : R) := same M v u (fun w => x w = i) (fun w => y w = i)
    (fun w hv hu => by rw [h w hv hu])
  refine (batch univ (fun i a => hit a v x i ↔ hit a u y i) (fun i _ => step i)).weaken
    (by rw [card_univ]; unfold cost; nlinarith) ?_
  intro a ha
  have eq : hit a v x = hit a u y := funext fun i => propext (ha i (mem_univ _))
  simp only [val, eq]

private theorem selected_unique (x : Ω → R) :
    Force M (cost R) (fun a => ∀ i, hit a v x i → val a v x = i) := by
  have step (i j : R) : Force M 7 (fun a => hit a v x i → hit a v x j → i = j) := by
    by_cases he : i = j
    · exact ⟨∅, by simp [he]⟩
    refine (mutex M v (fun w => x w = i) (fun w => x w = j)
      (fun _ _ h₁ h₂ => he (h₁.symm.trans h₂))).weaken le_rfl ?_
    exact fun _ h h₁ h₂ => (h h₁ h₂).elim
  have h := batch univ _ (fun i _ => batch univ _ (fun j _ => step i j))
  refine ((select M v x).pair h).weaken (by simp only [card_univ, cost]; nlinarith) ?_
  exact fun a h i hi => h.2 _ (mem_univ _) _ (mem_univ _) h.1 hi

private theorem operation (x y : Ω → R) (f : R → R → R) :
    Force M (3 * cost R) (fun a => val a v (fun w => f (x w) (y w)) =
      f (val a v x) (val a v y)) := by
  let z := fun w => f (x w) (y w)
  have step (i j : R) := imply M v (fun w => x w = i) (fun w => y w = j)
    (fun w => z w = f i j) (fun _ _ h₁ h₂ => congrArg₂ f h₁ h₂)
  have h := batch univ _ (fun i _ => batch univ _ (fun j _ => step i j))
  refine ((((select M v x).pair (select M v y)).pair h).pair
    (selected_unique M v z)).weaken (by simp only [card_univ, cost]; nlinarith) ?_
  rintro a ⟨⟨⟨hx, hy⟩, hh⟩, hz⟩
  exact hz _ (hh _ (mem_univ _) _ (mem_univ _) hx hy)

private theorem constant (x : Ω → R) (t : R) (h : ∀ w, M.good v w → x (M.see v w) = t) :
    Force M (2 * cost R) (fun a => val a v x = t) := by
  refine ((selected_unique M v x).pair (always M v (fun w => x w = t) h)).weaken
    (by unfold cost; have := Nat.pow_pos (a := Fintype.card R + 1) (by omega) (n := 2); omega) ?_
  exact fun _ ha => ha.1 t ha.2

open scoped Classical in
private theorem finite_sum [AddCommMonoid R] {I : Type} (s : Finset I) (x : I → Ω → R) :
    Force M ((3 * #s + 2) * cost R)
      (fun a => val a v (fun w => ∑ i ∈ s, x i w) = ∑ i ∈ s, val a v (x i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant M v (fun _ => (0 : R)) 0 (fun _ _ => rfl)
  | @insert i s hi ih =>
    refine (ih.pair (operation M v (x i) (fun w => ∑ j ∈ s, x j w) (· + ·))).weaken
      (by rw [card_insert_of_notMem hi]; nlinarith) ?_
    rintro a ⟨h₁, h₂⟩
    simp only [sum_insert hi]
    rw [h₂, h₁]

end Cslib.Logic.PL.CoupledFlow.Local

namespace Cslib.Logic.PL.CoupledFlow

open Finset Local

variable {L k q r : ℕ}

open scoped Classical in
/-- One shared switch setting and the two matrices of edge labels. -/
public structure State (L k q : ℕ) where
  /-- Switches common to both layers. -/
  s : Setting k
  /-- Binary layer. -/
  x : Flow L (ZMod 2)
  /-- Layer with modulus q. -/
  y : Flow L (ZMod q)

open scoped Classical in
public noncomputable instance [NeZero q] : Fintype (State L k q) :=
  Fintype.ofInjective (fun w : State L k q => (w.s, w.x, w.y))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)

/-- Keep both the incoming and the outgoing star at a vertex. -/
@[expose] public noncomputable def mask (v : V L) (x : Flow L (ZMod r)) : Flow L (ZMod r) :=
  fun i j => if i = v ∨ j = v then x i j else 0

variable (p : Switch k → V L) (sink : V L)

open scoped Classical in
/-- Observe switches placed at a vertex and both incident stars there. -/
@[expose] public noncomputable def view (q : ℕ) : View (V L) (State L k q) where
  see v w := ⟨w.s.filter (fun i => p i = v), mask v w.x, mask v w.y⟩
  good v w := Valid w.x ∧ Valid w.y ∧ div w.x v = charge p sink 2 (k + 1) w.s v ∧
    div w.y v = charge p sink q k w.s v

open scoped Classical in
private noncomputable def out (v : V L) := univ.filter (Arc v)

open scoped Classical in
private noncomputable def incoming (v : V L) := univ.filter (fun i => Arc i v)

open scoped Classical in
private theorem few_edges (v : V L) : #(out v) ≤ 2 ∧ #(incoming v) ≤ 2 := by
  have bound (T : Finset (V L)) (h : Set.InjOn (sheet (L := L)) T) : #T ≤ 2 := by
    simpa using (card_le_card_of_injOn _ (fun _ _ => mem_univ _) h)
  refine ⟨bound _ ?_, bound _ ?_⟩
  all_goals
    intro x hx y hy he
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    cases a <;> cases b <;> simp_all only [sheet, Bool.false_eq_true, Bool.true_eq_false,
      Prod.mk.injEq, and_true, true_and]
    all_goals unfold nextTo at *; apply Fin.ext; omega

open scoped Classical in
private theorem div_eq {x : Flow L (ZMod r)} (hv : Valid x) (v : V L) :
    div x v = (∑ j ∈ out v, x v j) - ∑ i ∈ incoming v, x i v := by
  rw [div, sum_sub_distrib]
  congr 1
  · exact (sum_subset (subset_univ _) (fun j _ hj => hv v j (by simpa [out] using hj))).symm
  · exact (sum_subset (subset_univ _) (fun i _ hi => hv i v (by simpa [incoming] using hi))).symm

private theorem charge_local (v : V L) (s : Setting k) (t : ℕ) :
    charge p sink r t (s.filter (fun i => p i = v)) v = charge p sink r t s v := by
  unfold charge
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases e : p i = v
  · simp [e]
  · simp [e, pt, Ne.symm e]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset Local

variable {L k q r : ℕ} (p : Switch k → V L) (sink : V L)
local notation "W" => State L k q
local notation "A" => Assignment (V L) W
local notation "M" => view p sink q

open scoped Classical in
private noncomputable def setting (a : A) : Setting k :=
  univ.filter fun i => holds a (p i, fun w => i ∈ w.s)

open scoped Classical in
private theorem read_charge [NeZero r] (hp : Function.Injective p) (v : V L) (t : ℕ) :
    Force M (3 * cost (ZMod r)) (fun a =>
      val a v (fun w => charge p sink r t w.s v) = charge p sink r t (setting p a) v) := by
  let g (w : W) := charge p sink r t w.s v
  have hc : 150 ≤ cost (ZMod r) := by
    unfold cost
    have := Nat.pow_pos (a := Fintype.card (ZMod r) + 1) (by omega) (n := 2)
    omega
  by_cases e : ∃ i, p i = v
  · obtain ⟨i, rfl⟩ := e
    let P (w : W) := i ∈ w.s
    have eq (s : Setting k) :
        charge p sink r t s (p i) = charge p sink r t (if i ∈ s then {i} else ∅) (p i) := by
      rw [← charge_local p sink (p i) s t]
      congr 2
      ext j
      by_cases h : i ∈ s <;> by_cases hj : j = i <;> simp [h, hj, hp.eq_iff]
    let a₁ := charge p sink r t {i} (p i)
    let a₀ := charge p sink r t ∅ (p i)
    have on := imply M (p i) P P (fun w => g w = a₁) (by
      intro w _ hw _
      unfold g
      rw [eq, ite_eq_left hw])
    have off := imply M (p i) (fun w => ¬P w) (fun w => ¬P w) (fun w => g w = a₀) (by
      intro w _ hw _
      unfold g
      rw [eq, ite_eq_right hw])
    refine (((on.pair off).pair (complement M (p i) P)).pair
      (selected_unique M (p i) g)).weaken (by omega) ?_
    rintro a ⟨⟨⟨yes, no⟩, neg⟩, sel⟩
    rw [eq (setting p a)]
    split
    · rename_i h
      have hh := (mem_filter.mp h).2
      exact sel _ (yes hh hh)
    · rename_i h
      have hh := neg.mpr fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
      exact sel _ (no hh hh)
  · have eq (s : Setting k) : charge p sink r t s v = charge p sink r t ∅ v := by
      rw [← charge_local p sink v s t, filter_false_of_mem (fun i _ h => e ⟨i, h⟩)]
    exact (Local.constant M v g _ (fun _ _ => eq _)).weaken (by omega)
      (fun a ha => ha.trans (eq (setting p a)).symm)

open scoped Classical in
private noncomputable def decoded (X : W → Flow L (ZMod r)) (a : A) :
    Flow L (ZMod r) :=
  fun i j => if Arc i j then val a i (fun w => X w i j) else 0

open scoped Classical in
private theorem read_layer [NeZero r] (hp : Function.Injective p)
    (X : W → Flow L (ZMod r)) (t : ℕ)
    (xs : ∀ v w, X ((M).see v w) = mask v (X w))
    (xg : ∀ v w, (M).good v w → Valid (X w) ∧ div (X w) v = charge p sink r t w.s v)
    (v : V L) :
    Force M (25 * cost (ZMod r)) (fun a =>
      div (decoded X a) v = charge p sink r t (setting p a) v) := by
  let o (j : V L) (w : W) := X w v j
  let i (j : V L) (w : W) := X w j v
  let O (w : W) := ∑ j ∈ out v, o j w
  let I (w : W) := ∑ j ∈ incoming v, i j w
  have move (j) := Local.compare M v j (i j) (i j) (by
    intro w _ _
    simp [i, xs, mask])
  have incomingEq := batch (incoming v) _ (fun j _ => move j)
  have so := finite_sum M v (out v) o
  have si := finite_sum M v (incoming v) i
  have sub := operation M v O I (· - ·)
  have eq := Local.compare M v v (fun w => O w - I w)
    (fun w => charge p sink r t w.s v) (by
      intro w hw _
      obtain ⟨hv, he⟩ := xg v w hw
      rw [div_eq hv] at he
      simp only [O, I, o, i, xs, mask, true_or, or_true, ite_true]
      exact he.trans (charge_local p sink v w.s t).symm)
  refine (((((incomingEq.pair so).pair si).pair sub).pair eq).pair
    (read_charge (q := q) (r := r) p sink hp v t)).weaken ?_ ?_
  · have ⟨ho, hi⟩ := few_edges v
    generalize cost (ZMod r) = n
    nlinarith
  rintro a ⟨⟨⟨⟨⟨hm, ho⟩, hi⟩, hs⟩, he⟩, hc⟩
  have hv : Valid (decoded X a) := fun j u h => by simp [decoded, h]
  rw [div_eq hv, ← hc, ← he, hs]
  change val a v O = _ at ho
  change val a v I = _ at hi
  rw [ho, hi]
  congr 1
  · exact sum_congr rfl fun j hj => by simp only [decoded, ite_eq_left (mem_filter.mp hj).2, o]
  · exact sum_congr rfl fun j hj => by
      rw [hm j hj, decoded, ite_eq_left (mem_filter.mp hj).2]

public theorem raw_no [NeZero q] (hp : Function.Injective p) (hq : k < q) :
    Force M (Fintype.card (V L) * (25 * cost (ZMod 2) + 25 * cost (ZMod q)))
      (fun _ => False) := by
  have both (v : V L) :=
    (read_layer (q := q) p sink hp State.x (k + 1) (fun _ _ => rfl)
      (fun _ _ h => ⟨h.1, h.2.2.1⟩) v).pair
    (read_layer (q := q) p sink hp State.y k (fun _ _ => rfl)
      (fun _ _ h => ⟨h.2.1, h.2.2.2⟩) v)
  refine (batch univ _ (fun v _ => both v)).weaken (by simp) ?_
  intro a ha
  exact impossible p sink hq (setting p a) (decoded State.x a) (decoded State.y a)
    (funext fun v => (ha v (mem_univ _)).1) (funext fun v => (ha v (mem_univ _)).2)

end Cslib.Logic.PL.CoupledFlow
