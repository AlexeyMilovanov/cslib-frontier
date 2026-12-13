/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Repairing two incompatible flows on a split toroidal grid

Every undamaged row meets every undamaged column. Their union supports arbitrary
charge transfers while keeping all edges incident to a deleted vertex fixed.
This works over additive groups, including composite cyclic groups.

## Main results

* `impossible` rules out a simultaneous solution by summing the two layers.
* `two_repairs` preserves the observed stars while balancing either layer.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Among 2k switches the large-modulus condition fixes the exact weight. -/
private theorem incompatible {k q t : ℕ} (hq : k < q) (ht : t ≤ 2 * k)
    (h : t % q = k) : t % 2 ≠ (k + 1) % 2 := by
  by_cases hs : t < q
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ t), Nat.mod_eq_of_lt (by omega : t - q < q)] at h
    omega

/-- Any pins on at most k switch positions allow the two completions separately.
The set P records ones and Z records zeros. -/
private theorem completions {k q : ℕ} (hk : 0 < k) (hq : k < q)
    (P Z : Finset (Fin (2 * k))) (hd : Disjoint P Z) (hc : #(P ∪ Z) ≤ k) :
    (∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S % q = k) ∧
    (∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S % 2 = (k + 1) % 2) := by
  rw [card_union_of_disjoint hd] at hc
  have space : #(univ \ Z) = 2 * k - #Z := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have extend (t : ℕ) (h₁ : #P ≤ t) (h₂ : t ≤ 2 * k - #Z) :
      ∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S = t := by
    have hs : P ⊆ univ \ Z := fun _ h => mem_sdiff.mpr
      ⟨mem_univ _, fun hz => disjoint_left.mp hd h hz⟩
    obtain ⟨S, hP, hZ, he⟩ := exists_subsuperset_card_eq hs h₁ (space.symm ▸ h₂)
    exact ⟨S, hP, disjoint_left.mpr fun _ h => (mem_sdiff.mp (hZ h)).2, he⟩
  obtain ⟨S, hP, hZ, he⟩ := extend k (by omega) (by omega)
  refine ⟨⟨S, hP, hZ, he.symm ▸ Nat.mod_eq_of_lt hq⟩, ?_⟩
  obtain ⟨T, hT, hT', hsize⟩ := extend (if #P < k then k - 1 else k + 1)
    (by split <;> omega) (by split <;> omega)
  exact ⟨T, hT, hT', by split at hsize <;> omega⟩

/-- A switch outside the giant must have its row hit by a pin. -/
private theorem exposure {I V R : Type*} (row : V → R) (pos : I → V)
    (hpos : Function.Injective (row ∘ pos)) (S : Finset V) (E : Finset I)
    (hit : ∀ i ∈ E, ∃ v ∈ S, row v = row (pos i)) : #E ≤ #S := by
  classical
  refine (card_le_card_of_injOn (row ∘ pos) ?_ hpos.injOn).trans
    (card_image_le (s := S) (f := row))
  exact fun i hi => mem_image.mpr (hit i hi)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Two vertices per cell, one horizontal and one vertical. -/
public abbrev V (L : ℕ) := Fin L × Fin L × Bool

variable {L : ℕ}

/-- Row coordinate of a grid vertex. -/
@[expose] public def row (x : V L) := x.1
/-- Column coordinate of a grid vertex. -/
public def col : V L → Fin L := fun (_, j, _) => j

/-- The horizontal sheet is false and the vertical sheet is true. -/
@[expose] public def sheet : V L → Bool := fun (_, _, b) => b

/-- Successor in a cyclic coordinate of length L. -/
@[expose] public def nextTo (i j : Fin L) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = L ∧ j.val = 0)

/-- Each rung points from the horizontal sheet to the vertical sheet. -/
public inductive Arc : V L → V L → Prop
  | rung (i j) : Arc (i, j, false) (i, j, true)
  | horiz (i j t) : nextTo j t → Arc (i, j, false) (i, t, false)
  | vert (i j t) : nextTo i t → Arc (i, j, true) (t, j, true)

/-- Vertices with an undamaged row or an undamaged column. -/
@[expose] public def cross (S : Finset (V L)) :=
  univ \ (S.image row ×ˢ (S.image col ×ˢ (univ : Finset Bool)))

private theorem mem_cross {S : Finset (V L)} {x : V L} :
    x ∈ cross S ↔ row x ∉ S.image row ∨ col x ∉ S.image col := by
  simp [cross, row, col, or_iff_not_imp_left]

public theorem outside {S : Finset (V L)} {x : V L} (h : x ∈ cross S) : x ∉ S := by
  intro hx
  exact (mem_cross.mp h).elim (· (mem_image_of_mem row hx)) (· (mem_image_of_mem col hx))

public theorem shrink {S T : Finset (V L)} (h : S ⊆ T) : cross T ⊆ cross S := by
  intro x hx
  exact mem_cross.mpr ((mem_cross.mp hx).imp
    (mt (image_subset_image h ·)) (mt (image_subset_image h ·)))

public theorem large (S : Finset (V L)) (h : 3 * (#S * #S) < L * L) :
    2 * Fintype.card (V L) < 3 * #(cross S) := by
  unfold cross
  rw [card_sdiff_of_subset (subset_univ _), card_product, card_product]
  have hb := Nat.mul_le_mul (card_image_le (s := S) (f := row))
    (card_image_le (s := S) (f := col))
  simp only [V, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    ← Nat.mul_assoc]
  rw [Nat.mul_assoc 2 L L]
  omega

private theorem line {A : Type*} (f : Fin L → A)
    (step : ∀ i j, nextTo i j → f i = f j) (i j : Fin L) : f i = f j := by
  cases L with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h (t) : f 0 = f t := by
      induction t using Fin.induction with
      | zero => rfl
      | succ t ih => exact ih.trans (step _ _ (.inl rfl))
    exact (h i).symm.trans (h j)

/-- Connectivity stated as propagation of any edge-invariant function. -/
public theorem constant {A : Type*} {S : Finset (V L)} (hs : #S < L) (f : V L → A)
    (edge : ∀ x y, x ∈ cross S → y ∈ cross S → Arc x y → f x = f y)
    {x y : V L} (hx : x ∈ cross S) (hy : y ∈ cross S) : f x = f y := by
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #(S.image row) < #(univ : Finset (Fin L)) by
      simpa using lt_of_le_of_lt (card_image_le (s := S) (f := row)) hs)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #(S.image col) < #(univ : Finset (Fin L)) by
      simpa using lt_of_le_of_lt (card_image_le (s := S) (f := col)) hs)
  have rung (a b) (h : a ∉ S.image row ∨ b ∉ S.image col) :
      f (a, b, false) = f (a, b, true) :=
    edge _ _ (mem_cross.mpr h) (mem_cross.mpr h) (.rung a b)
  have hor (a b c) (h : a ∉ S.image row) : f (a, b, false) = f (a, c, false) :=
    line (fun t => f (a, t, false)) (fun s t hn =>
      edge _ _ (mem_cross.mpr (.inl h)) (mem_cross.mpr (.inl h)) (.horiz a s t hn)) b c
  have ver (a b c) (h : b ∉ S.image col) : f (a, b, false) = f (c, b, false) := by
    rw [rung a b (.inr h), rung c b (.inr h)]
    exact line (fun t => f (t, b, true)) (fun s t hn =>
      edge _ _ (mem_cross.mpr (.inr h)) (mem_cross.mpr (.inr h)) (.vert s b t hn)) a c
  have reach (v : V L) (hv : v ∈ cross S) : f v = f (i, j, false) := by
    obtain ⟨a, b, d⟩ := v
    have hc : a ∉ S.image row ∨ b ∉ S.image col := mem_cross.mp hv
    have hh : f (a, b, d) = f (a, b, false) := by
      cases d
      · rfl
      · exact (rung a b hc).symm
    refine hh.trans ?_
    rcases hc with h | h
    · exact (hor a b j h).trans (ver a j i hj)
    · exact (ver a b i h).trans (hor i b j hi)
  exact (reach x hx).trans (reach y hy).symm

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Matrix representation of directed labels, with nonedges zero on valid flows. -/
public abbrev Flow (L : ℕ) (A : Type*) := V L → V L → A

variable {L : ℕ} {A : Type*} [AddCommGroup A]

/-- Charge supported on one vertex. -/
public abbrev pt (i : V L) (z : A) : V L → A := Pi.single i z

/-- Sum of outgoing labels minus incoming labels at a vertex. -/
@[expose] public def div (f : Flow L A) (v : V L) := ∑ u, (f v u - f u v)

public theorem sum_div (f : Flow L A) : ∑ v, div f v = 0 := by
  simp only [div, sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

/-- Nonedges carry zero labels. -/
@[expose] public def Valid (f : Flow L A) := ∀ i j, ¬ Arc i j → f i j = 0

/-- The imbalance is realizable using only edges internal to the intact region. -/
@[expose] public def Routed (S : Finset (V L)) (b : V L → A) : Prop :=
  ∃ f : Flow L A, (∀ i j, ¬ (i ∈ cross S ∧ j ∈ cross S ∧ Arc i j) → f i j = 0) ∧ div f = b

variable {S : Finset (V L)} {b c : V L → A}

public theorem div_add (f g : Flow L A) : div (f + g) = div f + div g := by
  funext v
  simp only [div, Pi.add_apply, add_sub_add_comm, sum_add_distrib]

private theorem Routed.zero : Routed S (0 : V L → A) :=
  ⟨0, fun _ _ _ => rfl, by ext v; simp [div]⟩

private theorem Routed.add (hb : Routed S b) (hc : Routed S c) : Routed S (b + c) := by
  obtain ⟨f, hf, rfl⟩ := hb
  obtain ⟨g, hg, rfl⟩ := hc
  exact ⟨f + g, fun i j h => by simp [hf i j h, hg i j h], div_add _ _⟩

private theorem Routed.edge {i j : V L} (hi : i ∈ cross S) (hj : j ∈ cross S)
    (e : Arc i j) (z : A) : Routed S (pt i z - pt j z) := by
  refine ⟨Pi.single i (pt j z), ?_, ?_⟩
  · intro a b h
    by_cases h₁ : a = i
    · subst a
      have h₂ : b ≠ j := fun he => h (he.symm ▸ And.intro hi ⟨hj, e⟩)
      simp [pt, h₂]
    · simp [pt, h₁]
  · funext v
    simp [div, sum_sub_distrib, pt, Pi.single_apply, ite_apply, sum_ite_irrel]

public theorem transfer (hs : #S < L) {i j : V L} (hi : i ∈ cross S) (hj : j ∈ cross S)
    (z : A) : Routed S (pt i z - pt j z) := by
  let P (u : V L) := Routed S (pt u z - pt j z)
  have he (u v) (hu : u ∈ cross S) (hv : v ∈ cross S) (e : Arc u v) : P u = P v := by
    have forward := Routed.edge hu hv e z
    have back := Routed.edge hu hv e (-z)
    unfold pt at back
    rw [Pi.single_neg, Pi.single_neg, neg_sub_neg] at back
    apply propext
    constructor
    · intro h
      simpa only [P, sub_add_sub_cancel] using back.add h
    · intro h
      simpa only [P, sub_add_sub_cancel] using forward.add h
  have h : P j := by simpa [P] using (Routed.zero (S := S) (A := A))
  exact Eq.mp (constant hs P he hj hi) h

/-- Move the total imbalance to the specified vertex. -/
@[expose] public def defect (b : V L → A) (g : V L) := b - pt g (∑ v, b v)

/-- All residual charge can be routed to any one intact vertex. -/
public theorem route (hs : #S < L) (hb : ∀ i, i ∉ cross S → b i = 0)
    {g : V L} (hg : g ∈ cross S) : Routed S (defect b g) := by
  have aux (T : Finset (V L)) : Routed S (∑ i ∈ T, (pt i (b i) - pt g (b i))) := by
    induction T using Finset.induction_on with
    | empty => rw [sum_empty]; exact Routed.zero
    | @insert i T hi ih =>
      rw [sum_insert hi]
      refine Routed.add ?_ ih
      by_cases h : i ∈ cross S
      · exact transfer hs h hg (b i)
      · unfold pt
        rw [hb i h, Pi.single_zero, Pi.single_zero, sub_zero]
        exact Routed.zero
  have he : defect b g = ∑ i, (pt i (b i) - pt g (b i)) := by
    funext v
    simp [defect, sum_sub_distrib, pt, Pi.single_apply, sum_ite_irrel]
  exact he.symm ▸ aux univ

/-- Preserve all edges except those strictly inside the connected region. -/
@[expose] public def Fixed (S : Finset (V L)) (f g : Flow L A) : Prop :=
  ∀ i j, (i ∉ cross S ∨ j ∉ cross S) → g i j = f i j

/-- A valid flow satisfying all demands except possibly at one intact vertex. -/
@[expose] public def Near (S : Finset (V L)) (b : V L → A) (f : Flow L A) : Prop :=
  Valid f ∧ ∃ g ∈ cross S, div f = defect b g

public theorem repair (hs : #S < L) {f : Flow L A} (hf : Near S b f)
    (hc : ∀ i, i ∉ cross S → c i = b i) {g : V L} (hg : g ∈ cross S) :
    ∃ h, Valid h ∧ Fixed S f h ∧ div h = defect c g := by
  obtain ⟨hv, r, hr, he⟩ := hf
  have hd (i) (hi : i ∉ cross S) : (c - div f) i = 0 := by
    have hne : i ≠ r := fun e => hi (e.symm ▸ hr)
    simp [hc i hi, he, defect, pt, hne]
  obtain ⟨d, hz, hdiv⟩ := route hs hd hg
  refine ⟨f + d, ?_, ?_, ?_⟩
  · intro i j h
    simp [hv i j h, hz i j (fun a => h a.2.2)]
  · intro i j h
    have hh := hz i j (fun a => h.elim (· a.1) (· a.2.1))
    simp [hh]
  · rw [div_add, hdiv]
    simp only [defect, Pi.sub_apply, sum_sub_distrib, sum_div, sub_zero, ← add_sub_assoc,
      add_sub_cancel_left]

public theorem start (b : V L → A) (g : V L) : ∃ f, Near ∅ b f := by
  have hg : g ∈ cross (∅ : Finset (V L)) := by simp [cross]
  obtain ⟨f, hf, he⟩ := route (by simpa using Nat.zero_lt_of_lt g.1.isLt)
    (b := b) (by simp [cross]) hg
  exact ⟨f, fun i j h => hf i j (fun a => h a.2.2), g, hg, he⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- One of the twice k shared binary switches. -/
public abbrev Switch (k : ℕ) := Fin (2 * k)
/-- Indices of the switches set to one. -/
public abbrev Setting (k : ℕ) := Finset (Switch k)

variable {L k : ℕ} (p : Switch k → V L) (sink : V L)

/-- Unit charges from active switches, with the target subtracted at the sink. -/
@[expose] public def charge (r t : ℕ) (s : Setting k) (v : V L) : ZMod r :=
  (∑ i, if i ∈ s then pt (p i) 1 v else 0) - pt sink (t : ZMod r) v

private theorem charge_sum (r t : ℕ) (s : Setting k) :
    ∑ v, charge p sink r t s v = (#s : ZMod r) - t := by
  simp only [charge, sum_sub_distrib]
  rw [sum_comm]
  simp [pt, Pi.single_apply, sum_ite_irrel]

private theorem balance_iff {r t : ℕ} {s : Setting k} :
    (∑ v, charge p sink r t s v) = 0 ↔ #s % r = t % r := by
  rw [charge_sum, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  rfl

/-- Unsatisfiability before compilation. This even holds on the complete graph. -/
public theorem impossible {q : ℕ} (hq : k < q) (s : Setting k)
    (x : Flow L (ZMod 2)) (y : Flow L (ZMod q))
    (hx : div x = charge p sink 2 (k + 1) s) (hy : div y = charge p sink q k s) : False := by
  have he : #s % q = k % q :=
    (balance_iff p sink).mp (by rw [← hy, sum_div])
  rw [Nat.mod_eq_of_lt hq] at he
  exact incompatible hq (by simpa [Switch] using card_le_univ s) he
    ((balance_iff p sink).mp (by rw [← hx, sum_div]))

/-- Switches whose positions lie outside the intact region. -/
@[expose] public def exposed (S : Finset (V L)) := univ.filter fun i => p i ∉ cross S

private theorem few (hp : Function.Injective (row ∘ p)) (S : Finset (V L)) :
    #(exposed p S) ≤ #S := by
  apply exposure row p hp
  intro i hi
  apply mem_image.mp
  by_contra hn
  exact (mem_filter.mp hi).2 (mem_cross.mpr (.inl hn))

/-- The two settings coincide on the listed switches. -/
@[expose] public def Agree (E s t : Setting k) := ∀ i ∈ E, i ∈ s ↔ i ∈ t

private theorem preserve {E s t : Setting k} {S : Finset (V L)} (he : exposed p S ⊆ E)
    (h : Agree E s t) (r a : ℕ) (v : V L) (hv : v ∉ cross S) :
    charge p sink r a t v = charge p sink r a s v := by
  simp only [charge]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases e : v = p i
  · subst v
    simp only [h i (he (mem_filter.mpr ⟨mem_univ _, hv⟩))]
  · simp [pt, e]

private theorem two_settings {q : ℕ} (hk : k > 0) (hq : k < q)
    (s E : Setting k) (hc : #E ≤ k) :
    (∃ t, Agree E s t ∧ #t % q = k) ∧ (∃ t, Agree E s t ∧ #t % 2 = (k + 1) % 2) := by
  have hd : Disjoint (E ∩ s) (E \ s) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hb : (E ∩ s) ∪ (E \ s) ⊆ E :=
    union_subset inter_subset_left sdiff_subset
  have ha (t : Setting k) (h₁ : E ∩ s ⊆ t) (h₂ : Disjoint t (E \ s)) : Agree E s t := by
    intro i hi
    exact ⟨fun h => h₁ (mem_inter.mpr ⟨hi, h⟩),
      fun h => Classical.byContradiction fun hn => disjoint_left.mp h₂ h (mem_sdiff.mpr ⟨hi, hn⟩)⟩
  obtain ⟨⟨t, h₁, h₂, ht⟩, ⟨u, h₃, h₄, hu⟩⟩ :=
    completions hk hq _ _ hd ((card_le_card hb).trans hc)
  exact ⟨⟨t, ha t h₁ h₂, ht⟩, u, ha u h₃ h₄, hu⟩

/-- The order of quantifiers permits moving the defect after the new owners are chosen. -/
@[expose] public def Flexible (S : Finset (V L)) {r : ℕ} (a : ℕ) (f : Flow L (ZMod r))
    (t : Setting k) :=
  ∀ g ∈ cross S, ∃ h, Valid h ∧ Fixed S f h ∧ div h = defect (charge p sink r a t) g

/-- A solution with prescribed boundary values and no remaining defect. -/
@[expose] public def Exact (S : Finset (V L)) {r : ℕ} (a : ℕ) (f : Flow L (ZMod r))
    (t : Setting k) :=
  ∃ h, Valid h ∧ Fixed S f h ∧ div h = charge p sink r a t

private theorem exact_of_flexible {S : Finset (V L)} {r a : ℕ} {f : Flow L (ZMod r)} {t : Setting k}
    (h : Flexible p sink S a f t) (hne : (cross S).Nonempty) (ht : #t % r = a % r) :
    Exact p sink S a f t := by
  obtain ⟨g, hg⟩ := hne
  obtain ⟨x, hx, hf, he⟩ := h g hg
  exact ⟨x, hx, hf, by simpa [defect, (balance_iff p sink).mpr ht, pt] using he⟩

public theorem two_repairs {q : ℕ} (hk : k > 0) (hq : k < q) (hl : k < L)
    (hp : Function.Injective (row ∘ p)) (S T : Finset (V L)) (hc : #S + #T ≤ k)
    {s : Setting k} {x : Flow L (ZMod 2)} {y : Flow L (ZMod q)}
    (hx : Near S (charge p sink 2 (k + 1) s) x) (hy : Near T (charge p sink q k s) y) :
    (∃ t, Agree (exposed p S ∪ exposed p T) s t ∧
        Flexible p sink S (k + 1) x t ∧ Exact p sink T k y t) ∧
    (∃ t, Agree (exposed p S ∪ exposed p T) s t ∧
        Exact p sink S (k + 1) x t ∧ Flexible p sink T k y t) := by
  have hb : #(exposed p S ∪ exposed p T) ≤ k :=
    (card_union_le _ _).trans ((Nat.add_le_add (few p hp S) (few p hp T)).trans hc)
  obtain ⟨⟨t, ht, hq'⟩, ⟨u, hu, h₂⟩⟩ := two_settings hk hq s _ hb
  have fx (a) (ha : Agree (exposed p S ∪ exposed p T) s a) :
      Flexible p sink S (k + 1) x a := fun _ hg =>
    repair (by omega) hx (preserve p sink subset_union_left ha _ _) hg
  have fy (a) (ha : Agree (exposed p S ∪ exposed p T) s a) :
      Flexible p sink T k y a := fun _ hg =>
    repair (by omega) hy (preserve p sink subset_union_right ha _ _) hg
  have nx : (cross S).Nonempty := hx.2.imp fun _ h => h.1
  have ny : (cross T).Nonempty := hy.2.imp fun _ h => h.1
  exact ⟨⟨t, ht, fx t ht, exact_of_flexible p sink (fy t ht) ny
    (hq'.trans (Nat.mod_eq_of_lt hq).symm)⟩,
    u, hu, exact_of_flexible p sink (fx u hu) nx h₂, fy u hu⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L D : ℕ} {S : Finset (V L)} {A : Type*} [AddCommGroup A]

/-- The board fits the pins and two extra sets of D owners with strict triple overlap. -/
@[expose] public def Room (S : Finset (V L)) (D : ℕ) :=
  #S + 2 * D < L ∧ 3 * ((#S + 2 * D) * (#S + 2 * D)) < L * L

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L D k q : ℕ}

/-- Spending the extra star budget on a union leaves an intact region. -/
public theorem Room.union {S U : Finset (V L)} (h : Room S D) (hu : #U ≤ 2 * D) :
    Room (S ∪ U) 0 := by
  have le := (card_union_le S U).trans (Nat.add_le_add_left hu #S)
  simp only [Room, mul_zero, add_zero]
  exact ⟨le.trans_lt h.1, (Nat.mul_le_mul_left 3 (Nat.mul_le_mul le le)).trans_lt h.2⟩

public theorem intact_nonempty {S : Finset (V L)} (h : Room S D) : (cross S).Nonempty := by
  have he := Nat.le_add_right #S (2 * D)
  have := large _ ((Nat.mul_le_mul_left 3 (Nat.mul_le_mul he he)).trans_lt h.2)
  rw [← card_pos]
  omega

variable {A : Type*} [AddCommGroup A] {f : Flow L A} {b : V L → A}

public theorem Near.weaken {S T : Finset (V L)} (h : Near T b f) (hs : S ⊆ T) : Near S b f := by
  obtain ⟨hv, g, hg, hd⟩ := h
  exact ⟨hv, g, shrink hs hg, hd⟩

public theorem near_exact {S : Finset (V L)} (h : Room S D) (hv : Valid f) (hd : div f = b) :
    Near S b f := by
  obtain ⟨g, hg⟩ := intact_nonempty h
  have hz : ∑ i, b i = 0 := by rw [← hd, sum_div]
  exact ⟨hv, g, hg, by simpa [defect, hz, pt] using hd⟩

end Cslib.Logic.PL.CoupledFlow
