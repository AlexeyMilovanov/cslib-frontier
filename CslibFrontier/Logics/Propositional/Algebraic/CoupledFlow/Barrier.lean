/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Compiler
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Calculus
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Moments

/-!
# A coupled-flow barrier for exact cover by distinct triples

Use two incompatible modular totals. Every supported partial assignment leaves
enough switches free for either repair. In characteristic two use the odd
alphabet for the layer retaining a defect. Otherwise use the binary alphabet.
The two matrices of local counts are positive. Their coprime denominators
yield a signed integral solution by Bézout. The support invariant is stable
under any number of rounds of local exclusions.

## Main results

* `coupled_flow_barrier` is an original existence result for the tests in
  the companion definitions module. There is no computational efficiency claim.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Normalized integral moments from integer numerators of two scaled solutions.
The linear map can comprise all lifted constraints at once. -/
private theorem signed_lift {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (A : V →+ W) {b : W}
    {q r s : ℕ} (hq : Odd q) {x y : V}
    (hx : A x = ((2 ^ r : ℕ) : ℤ) • b) (hy : A y = ((q ^ s : ℕ) : ℤ) • b) :
    ∃ z, A z = b := by
  have hc := (Nat.coprime_two_left.mpr hq).pow r s
  have he := Nat.gcd_eq_gcd_ab (2 ^ r) (q ^ s)
  rw [hc.gcd_eq_one, Nat.cast_one, mul_comm, mul_comm (↑(q ^ s : ℕ) : ℤ)] at he
  refine ⟨Nat.gcdA (2 ^ r) (q ^ s) • x + Nat.gcdB (2 ^ r) (q ^ s) • y, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hx, hy, smul_smul, smul_smul, ← add_smul, ← he, one_smul]

/-- A protected probe stays safe after any number of rounds. A round may send
any subset of refuted probes, so this also permits one message at a time. -/
private theorem safe_history {P E : Type*} (safe : P → Prop)
    (rejects : E → Set P → P → Prop)
    (local_safe : ∀ F, (∀ a ∈ F, ¬ safe a) →
      ∀ a, safe a → ∀ e, ¬ rejects e F a)
    (history : ℕ → Set P) (initial : ∀ a ∈ history 0, ¬ safe a)
    (step : ∀ t a, a ∈ history (t + 1) → a ∈ history t ∨ ∃ e, rejects e (history t) a)
    (t : ℕ) : ∀ a ∈ history t, ¬ safe a := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro a ha hp
    rcases step t a ha with old | ⟨e, he⟩
    · exact ih a old hp
    · exact local_safe (history t) ih a hp e he

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I W : Type*} [AddCommGroup W]

/-- Lift without introducing nonzero entries where both numerators vanish. -/
private theorem supported_lift (B : (I → ℤ) →+ W) {b : W} {q r s : ℕ} (hq : Odd q)
    {x y : I → ℤ} (hx : B x = ((2 ^ r : ℕ) : ℤ) • b)
    (hy : B y = ((q ^ s : ℕ) : ℤ) • b) :
    ∃ z, B z = b ∧ ∀ i, z i ≠ 0 → x i ≠ 0 ∨ y i ≠ 0 := by
  let J := {i // x i = 0 ∧ y i = 0}
  let proj : (I → ℤ) →+ (J → ℤ) :=
    { toFun := fun f j => f j.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have px : proj x = 0 := funext fun j => j.property.1
  have py : proj y = 0 := funext fun j => j.property.2
  obtain ⟨z, hz⟩ := signed_lift (B.prod proj) (b := (b, 0)) (r := r) (s := s)
    hq (x := x) (y := y) (by simp [hx, px]) (by simp [hy, py])
  refine ⟨z, congrArg Prod.fst hz, ?_⟩
  intro i hi
  by_contra! h
  exact hi (congrFun (show proj z = 0 from congrArg Prod.snd hz) ⟨i, h⟩)

variable [Fintype I]

/-- The unnormalized sum is PSD. Its positive scalar normalization has the same support. -/
private theorem positive_sum {J : Type*} [Fintype J] (M : J → I → I → ℤ)
    (h : ∀ a, Positive (M a)) : Positive (fun i j => ∑ a, M a i j) := by
  intro c
  simp only [Int.cast_sum, mul_sum]
  simp_rw [show ∀ i, ∑ j, ∑ a, c i * c j * (M a i j : ℝ) =
    ∑ a, ∑ j, c i * c j * (M a i j : ℝ) from fun i => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun a _ => h a c

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} {L k q d r : ℕ}

open scoped Classical in
private noncomputable def owners (o : I → V L) (a : Pattern I d) := a.vars.image o

private theorem owner_le (o : I → V L) (a : Pattern I d) : #(owners o a) ≤ d :=
  card_image_le.trans a.small

open scoped Classical in
private theorem own_sub {o : I → V L} {a : Pattern I d} {U : Finset I} (h : a.vars ⊆ U) :
    owners o a ⊆ U.image o := image_subset_image h

variable [Fintype I]

open scoped Classical in
private structure Model (L r : ℕ) (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) where
  S : Finset (V L)
  b : V L → ZMod r
  z : Flow L (ZMod r)
  owner : I → V L
  bits : Flow L (ZMod r) → I → Bool
  room : Room S (2 * d)
  near : Near S b z
  local_eq : ∀ i x y, (∀ u v, u = owner i ∨ v = owner i → x u v = y u v) → bits x i = bits y i
  pinned : ∀ x, OnPins S (x - z) → matchesOn a (bits x)
  correct : ∀ U : Finset I, #U ≤ 2 * d → ∀ x, Near (S ∪ U.image owner) b x →
    OnPins S (x - z) → Allowed H F a U (bits x)

variable {p : Switch k → V L} {sink : V L} {H : I → Finset J}
    (E : Encoding (view p sink q) H)

private def Works (p : Switch k → V L) (sink : V L) (S : Finset (V L)) (w : State L k q) :=
  Near S (charge p sink 2 (k + 1) w.s) w.x ∧ Near S (charge p sink q k w.s) w.y

open scoped Classical in
private def Safe (a : Pattern I d) :=
  ∃ w, Works p sink (owners E.owner a) w ∧ matchesOn a (E.bits w)

private theorem safe_empty : Safe E (empty I d) := by
  obtain ⟨x, hx⟩ := start (charge p sink 2 (k + 1) ∅) sink
  obtain ⟨y, hy⟩ := start (charge p sink q k ∅) sink
  exact ⟨⟨∅, x, y⟩, by simpa [Works, owners, empty] using And.intro hx hy,
    by simp [matchesOn, empty]⟩

private theorem near_at {A : Type} [AddCommGroup A] {S : Finset (V L)} {b : V L → A} {x}
    (h : Near S b x) {v} (hv : v ∈ S) : div x v = b v := by
  obtain ⟨_, g, hg, he⟩ := h
  have hn : v ≠ g := fun e => outside hg (e ▸ hv)
  simp [he, defect, pt, hn]

private theorem allowed_of_works {S : Finset (V L)} {F : Set (Pattern I d)}
    (hs : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} {w : State L k q}
    (ha : matchesOn a (E.bits w)) (U : Finset I) (hw : Works p sink (S ∪ U.image E.owner) w) :
    Allowed H F a U (E.bits w) := by
  refine ⟨ha, ?_, ?_⟩
  · intro l hl hu
    apply E.correct l hl w
    intro i hi
    have mem := mem_union_right S (mem_image_of_mem E.owner (hu hi))
    exact ⟨hw.1.1, hw.2.1, near_at hw.1 mem, near_at hw.2 mem⟩
  · intro c hc hu hmatch
    have sub : owners E.owner c ⊆ S ∪ U.image E.owner :=
      (own_sub hu).trans subset_union_right
    exact hs c hc ⟨w, ⟨hw.1.weaken sub, hw.2.weaken sub⟩, hmatch⟩

private theorem mask_eq {v : V L} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i = v ∨ j = v → x i j = y i j) : mask v x = mask v y := by
  funext i j
  unfold mask
  split
  · exact h i j (by assumption)
  · rfl

private theorem pins_kept {a : Pattern I d} {w w' : State L k q} (ha : matchesOn a (E.bits w))
    (hs : Agree (exposed p (owners E.owner a) ∪ exposed p (owners E.owner a)) w.s w'.s)
    (hx : OnPins (owners E.owner a) (w'.x - w.x))
    (hy : OnPins (owners E.owner a) (w'.y - w.y)) : matchesOn a (E.bits w') := by
  intro i hi
  have h : E.owner i ∈ owners E.owner a := mem_image_of_mem _ hi
  refine Eq.trans (E.local_eq i w' w ?_) (ha i hi)
  simp only [view, State.mk.injEq]
  refine ⟨?_, mask_eq ?_, mask_eq ?_⟩
  · ext j
    by_cases e : p j = E.owner i
    · have he : j ∈ exposed p (owners E.owner a) :=
        mem_filter.mpr ⟨mem_univ _, fun hc => outside hc (e.symm ▸ h)⟩
      simp [e, hs j (mem_union_left _ he)]
    · simp [e]
  · intro u v hu
    exact (onPins_iff _ _ _).mp hx u v
      (hu.imp (fun e => by rw [e]; exact h) (fun e => by rw [e]; exact h))
  · intro u v hu
    exact (onPins_iff _ _ _).mp hy u v
      (hu.imp (fun e => by rw [e]; exact h) (fun e => by rw [e]; exact h))

open scoped Classical in
private theorem enough {S : Finset (V L)} {D} (hs : #S ≤ 3 * d) (hd : D ≤ 2 * d) (hl : 13 * d < L) :
    Room S D := by
  refine ⟨by omega, ?_⟩
  have le : #S + 2 * D ≤ 7 * d := by omega
  have h := Nat.mul_le_mul le le
  have h' := Nat.mul_le_mul (show 13 * d + 1 ≤ L by omega) (show 13 * d + 1 ≤ L by omega)
  nlinarith

omit [Fintype I] in
private theorem extended {S : Finset (V L)} (hs : #S ≤ d) (hl : 13 * d < L)
    {U : Finset I} (hu : #U ≤ 2 * d) (o : I → V L) :
    Room (S ∪ U.image o) 0 := by
  have le := (card_union_le S (U.image o)).trans (Nat.add_le_add hs (card_image_le.trans hu))
  exact enough (by omega) (by omega) hl

private theorem on_trans {S : Finset (V L)} {x y z : Flow L (ZMod r)}
    (h : OnPins S (z - y)) (f : Fixed S x y) : OnPins S (z - x) := by
  rw [onPins_iff] at h ⊢
  exact fun i j he => (h i j he).trans ((onPins_iff _ _ _).mp (same_pins f) i j he)

open scoped Classical in
private theorem conditioned_models (hk : 0 < k) (hq : k < q) (hk' : 2 * d ≤ k)
    (hl : 13 * d < L) (hp : Function.Injective (row ∘ p)) {F : Set (Pattern I d)}
    (hf : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} (ha : Safe E a) :
    Nonempty (Model L 2 H F a) ∧ Nonempty (Model L q H F a) := by
  obtain ⟨w, hw, hw'⟩ := ha
  let S := owners E.owner a
  have hs : #S ≤ d := owner_le _ _
  have rm : Room S (2 * d) := enough (by omega) (by omega) hl
  have hkl : k < L := by
    have le := Fintype.card_le_of_injective _ hp
    simp [Switch] at le
    omega
  obtain ⟨⟨t, at', ft, yt⟩, ⟨u, au, xu, fu⟩⟩ :=
    two_repairs p sink hk hq hkl hp S S (by omega) hw.1 hw.2
  obtain ⟨g, hg⟩ := intact_nonempty rm
  constructor
  · obtain ⟨y, vy, fy, dy⟩ := yt
    obtain ⟨z, vz, fz, dz⟩ := ft g hg
    have keep (x) (hx : OnPins S (x - z)) : matchesOn a (E.bits ⟨t, x, y⟩) :=
      pins_kept E hw' at' (on_trans hx fz) (same_pins fy)
    refine ⟨⟨S, _, z, E.owner, fun x => E.bits ⟨t, x, y⟩, rm, ⟨vz, g, hg, dz⟩, ?_, keep, ?_⟩⟩
    · intro i x x' he
      exact E.local_eq i _ _ (by simp only [view, mask_eq he])
    · intro U hu x hx hpin
      exact allowed_of_works E hf (keep x hpin) U
        ⟨hx, near_exact (extended hs hl hu E.owner) vy dy⟩
  · obtain ⟨x, vx, fx, dx⟩ := xu
    obtain ⟨z, vz, fz, dz⟩ := fu g hg
    have keep (y) (hy : OnPins S (y - z)) : matchesOn a (E.bits ⟨u, x, y⟩) :=
      pins_kept E hw' au (same_pins fx) (on_trans hy fz)
    refine ⟨⟨S, _, z, E.owner, fun y => E.bits ⟨u, x, y⟩, rm, ⟨vz, g, hg, dz⟩, ?_, keep, ?_⟩⟩
    · intro i y y' he
      exact E.local_eq i _ _ (by simp only [view, mask_eq he])
    · intro U hu y hy hpin
      exact allowed_of_works E hf (keep y hpin) U
        ⟨near_exact (extended hs hl hu E.owner) vx dx, hy⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {d L r : ℕ} {K : Type} [Field K]
variable {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}

variable (M : Model L r H F a)

private theorem agree_bits {U : Finset I} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i ∈ U.image M.owner ∨ j ∈ U.image M.owner → x i j = y i j)
    (i) (hi : i ∈ U) : M.bits x i = M.bits y i := by
  refine M.local_eq i x y fun u v he => h u v ?_
  have h' := mem_image_of_mem M.owner hi
  rcases he with e | e
  · exact .inl (e.symm ▸ h')
  · exact .inr (e.symm ▸ h')

private theorem match_dep (c : Pattern I d) :
    Depends (owners M.owner c) (indicator fun x => matchesOn c (M.bits x)) := by
  intro x y he
  have e : matchesOn c (M.bits x) ↔ matchesOn c (M.bits y) := by
    unfold matchesOn
    exact forall_congr' fun i => forall_congr' fun hi => by rw [agree_bits M he i hi]
  classical
  simp [indicator, e]

open scoped Classical in
private theorem pc_model [NeZero r] (hr : (r : K) ≠ 0) (ps : List (MvPolynomial I K))
    (h : ∀ p ∈ ps, Input H F a p) :
    Nonempty (Model L r H F a) → ¬ PC.RefutableInDegree ps (2 * d) := by
  rintro ⟨N⟩ ref
  let u := fun i x => fieldBit K (N.bits x i)
  have loc (v) : Depends {N.owner v} (u v) := by
    intro x y hxy
    exact congrArg (fieldBit K) (N.local_eq v x y (fun i j e => hxy i j (by simpa using e)))
  apply over_field hr N.room N.near u N.owner loc ps _ ref
  intro p hp
  obtain ⟨U, hu, dep, ok⟩ := h p hp
  have ht := (card_image_le (s := U) (f := N.owner)).trans hu
  obtain ⟨g, hg⟩ := intact_nonempty (N.room.union (U := U.image N.owner) (by omega))
  refine ⟨U.image N.owner, ht, fun x y eq => dep _ _ (agree_bits N eq), g, hg, ?_⟩
  intro x vx dx pinx
  exact ok _ (N.correct U hu x ⟨vx, g, hg, dx⟩ pinx)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d L r : ℕ} [NeZero r]
variable {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}

private def power (L : ℕ) := Fintype.card (V L) * Fintype.card (V L)

open scoped Classical in
private theorem moment_model (M : Model L r H F a) :
    ∃ G, Gram H F a (r ^ power L) G := by
  let T (i : Pattern I d) := owners M.owner i
  let e (i : Pattern I d) x := matchesOn i (M.bits x)
  let f (i) := Event M.S M.z (e i)
  have ht (i) : #(T i) ≤ d := owner_le _ _
  obtain ⟨x, hx⟩ := corrected_pairs M.room M.near T
    (fun i => Nat.mul_le_mul_left 2 (ht i))
  have small (i j) : #(T i ∪ T j) ≤ 2 * d :=
    (card_union_le _ _).trans (by have := ht i; have := ht j; omega)
  have hp : Positive (Counts f x) := counts_positive M.room f x (fun i j =>
    ⟨_, small i j, event_local (match_dep M i) subset_union_left,
      event_local (match_dep M j) subset_union_right, (hx i j).2⟩)
  obtain ⟨c, _, hc⟩ := denominator M.S r
  let g (u : Pair I d) := Counts f x u.1 u.2
  refine ⟨c • g, pow_pos (NeZero.pos _) _, ?_, ?_, ?_⟩
  · intro t
    have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (hp t)
    simp only [mul_sum] at nonneg
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, g]
    convert nonneg using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  · intro u
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · intro l
    let V' (u : Pair I d) := T u.1 ∪ T u.2
    let E (u : Pair I d) (y) := both u (M.bits y)
    have V_eq (u : Pair I d) : V' u = (scope u).image M.owner := by
      simp only [V', T, owners, scope, image_union]
    have dep (u : Pair I d) : Depends (V' u) (indicator (E u)) := by
      rw [V_eq]
      intro y z h
      have agree (i : Pattern I d) (hi : i.vars ⊆ scope u) : e i y ↔ e i z :=
        forall_congr' fun j => forall_congr' fun hj => by
          rw [agree_bits M h j (hi hj)]
      have eq : E u y ↔ E u z :=
        and_congr (agree u.1 subset_union_left) (agree u.2 subset_union_right)
      simp [indicator, eq]
    have law : LocalLaw M.S (2 * d) M.b M.z V' E l.lhs l.rhs := by
      obtain ⟨U, hu, hd, ok⟩ := l.valid
      refine ⟨U.image M.owner, card_image_le.trans hu, ?_, ?_⟩
      · intro m n h
        exact hd m n (fun i hi => h i (by rw [V_eq]; exact image_subset_image hi))
      · intro y hy pin
        exact ok _ (M.correct U hu y hy pin)
    have eq : g = fun u => hits (Event M.S M.z (E u)) (x u.1 u.2) := by
      funext u
      unfold g Counts hits
      congr 2
      apply filter_congr
      intro y _
      change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _ ∧ _)
      tauto
    rw [eq, map_nsmul, linear_lift M.room M.near V' (fun u => small u.1 u.2) E dep
      (fun u => x u.1 u.2) (fun u => (hx u.1 u.2).2) _ _ law, smul_smul, hc]
    rfl

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}

open scoped Classical in
private theorem combine {q s : ℕ} (odd : Odd q) {x y : Pair I d → ℤ}
    (hx : Solves H F a (2 ^ s) x) (hy : Solves H F a (q ^ s) y) :
    ∃ z, Solves H F a 1 z ∧ ∀ i, z i ≠ 0 → x i ≠ 0 ∨ y i ≠ 0 := by
  let A := AddMonoidHom.pi (fun l : Law H F a => l.lhs)
  let b := fun l : Law H F a => l.rhs
  obtain ⟨z, hz, supp⟩ := supported_lift A (b := b) (x := x) (y := y) (r := s) (s := s) odd
    (by funext l; rw [Pi.smul_apply, natCast_zsmul]; exact hx l)
    (by funext l; rw [Pi.smul_apply, natCast_zsmul]; exact hy l)
  exact ⟨z, fun l => (congrFun hz l).trans (one_smul ℕ _).symm, supp⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {d L r q k : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d}

open scoped Classical in
private theorem joint_of_witnesses {P : Pattern I d → Prop} (hn : P (empty I d))
    {q s : ℕ} (odd : Odd q)
    (data : ∀ a, P a → (∃ x, Gram H {i | ¬ P i} a (2 ^ s) x) ∧
      ∃ y, Gram H {i | ¬ P i} a (q ^ s) y) : Joint H d := by
  let bad := {i | ¬ P i}
  choose X hx using fun a : Subtype P => (data a a.property).1
  choose Y hy using fun a : Subtype P => (data a a.property).2
  let ix := Subtype P × Bool
  let M (t : ix) := if t.2 then Y t.1 else X t.1
  let N (t : ix) := if t.2 then q ^ s else 2 ^ s
  have hm (t : ix) : Gram H bad t.1.val (N t) (M t) := by
    rcases t with ⟨i, _ | _⟩
    · exact hx i
    · exact hy i
  let G (u : Pair I d) := ∑ t : ix, M t u
  have pos (t : ix) (u) (h : M t u ≠ 0) : 0 < G u :=
    sum_pos' (fun i _ => (hm i).2.2.1 u)
      ⟨t, mem_univ _, lt_of_le_of_ne ((hm t).2.2.1 u) h.symm⟩
  have hg : Gram H bad (empty I d) (∑ t, N t) G := by
    refine ⟨sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨(⟨_, hn⟩, false), mem_univ _, (hm _).1⟩, ?_, ?_, ?_⟩
    · exact positive_sum (fun t i j => M t (i, j)) (fun t => (hm t).2.1)
    · exact fun u => sum_nonneg fun t _ => (hm t).2.2.1 u
    · intro l
      have he : G = ∑ t, M t := by funext u; rw [Finset.sum_apply]
      rw [he, map_sum, sum_smul]
      exact sum_congr rfl fun t _ => ((hm t).2.2.2.forget (Set.Subset.rfl (s := bad))) l
  refine ⟨bad, _, G, hg, ?_, ?_⟩
  · intro i
    constructor
    · intro h hi
      exact h.ne' (hg.2.2.2.zero hi)
    · intro h
      let t : ix := (⟨i, Classical.byContradiction h⟩, false)
      exact pos t _ (by
        change M t (t.1.val, t.1.val) ≠ 0
        rw [(hm t).2.2.2.normalize]
        exact_mod_cast (hm t).1.ne')
  · intro a ha
    let i : Subtype P := ⟨a, Classical.byContradiction ha⟩
    obtain ⟨z, hz, hz'⟩ := combine odd (hx i).2.2.2 (hy i).2.2.2
    refine ⟨z, hz, fun j hj => ?_⟩
    have ne : z (a, j) ≠ 0 := (hz.anchor j) ▸ hj
    exact (hz' _ ne).elim (pos (i, false) _) (pos (i, true) _)

private theorem passes (odd : Odd q) (bin : Nonempty (Model L 2 H F a))
    (other : Nonempty (Model L q H F a)) : ¬ Reject H F a := by
  have : NeZero q := ⟨by obtain ⟨t, ht⟩ := odd; omega⟩
  intro reject
  cases reject with
  | pc K ps laws refute =>
    by_cases h : (2 : K) = 0
    · have hq : (q : K) ≠ 0 := by
        obtain ⟨t, ht⟩ := odd
        rw [ht]
        simp [h]
      exact pc_model hq ps laws other refute
    · exact pc_model (by simpa using h) ps laws bin refute
  | positive failure => exact failure ⟨_, moment_model bin.some⟩
  | integer failure =>
    obtain ⟨x, hx⟩ := moment_model bin.some
    obtain ⟨y, hy⟩ := moment_model other.some
    obtain ⟨z, hz, _⟩ := combine odd hx.2.2.2 hy.2.2.2
    exact failure ⟨z, hz⟩

private theorem encoded {p : Switch k → V L} {sink : V L} (E : Encoding (view p sink q) H)
    (hk : 0 < k) (hq : k < q) (odd : Odd q) (hk' : 2 * d ≤ k)
    (hl : 13 * d < L) (hp : Function.Injective (row ∘ p)) :
    Survives H d ∧ Joint H d := by
  have : NeZero q := ⟨by obtain ⟨t, ht⟩ := odd; omega⟩
  have safe (F : Set (Pattern I d)) (hf : ∀ c ∈ F, ¬ Safe E c)
      (a) (ha : Safe E a) (_ : Unit) : ¬ Reject H F a := by
    obtain ⟨bin, other⟩ := conditioned_models E hk hq hk' hl hp hf ha
    exact passes odd bin other
  constructor
  · intro log h₀ step t
    have hist := safe_history (Safe E) (fun _ : Unit => Reject H) safe log
      (by simp [h₀]) (fun t a ha => (step t a ha).imp_right fun h => ⟨(), h⟩)
    exact safe _ (hist t) _ (safe_empty E) ()
  · refine joint_of_witnesses (P := Safe E) (safe_empty E) (s := power L) odd ?_
    intro a ha
    obtain ⟨b, o⟩ := conditioned_models E hk hq hk' hl hp (F := {i | ¬ Safe E i})
      (fun _ h => h) ha
    exact ⟨moment_model b.some, moment_model o.some⟩

private theorem quartic {d : ℕ} (hd : 3 ≤ d) :
    budget (14 * d) (2 * d + 1) ≤ 308700000 * d ^ 4 := by
  simp only [budget, V, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Local.cost, ZMod.card]
  calc
    _ ≤ 21 * (14 * d * (14 * d * 2) *
        (25 * (150 * d ^ 2) + 25 * (150 * (3 * d) ^ 2))) := by
      gcongr
      omega
    _ = _ := by ring

/-- Original result. For every width d at least three, a finite family of
distinct unordered triples has incidence degree three, admits no exact cover,
survives arbitrary finite histories of width-d exclusions, and has common
positive support for the conditioned signed solutions. -/
public theorem coupled_flow_barrier (d : ℕ) (hd : 3 ≤ d) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      Fintype.card I ≤ 308700000 * d ^ 4 ∧ Cubic H ∧ (¬ ∃ a, Cover H a) ∧
        Survives H d ∧ Joint H d := by
  let coord (i : Switch (2 * d)) : Fin (14 * d) := ⟨i.val, by have := i.isLt; omega⟩
  let p (i : Switch (2 * d)) : V (14 * d) := (coord i, coord i, false)
  let zero : Fin (14 * d) := ⟨0, by omega⟩
  let sink : V (14 * d) := (zero, zero, true)
  have hp : Function.Injective (row ∘ p) := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin (14 * d) => x.val) h)
  obtain ⟨I, J, fi, H, hs, hc, hn, ⟨E⟩⟩ :=
    compile_no (q := 2 * d + 1) p sink (fun _ _ h => hp (congrArg row h)) (by omega)
  exact ⟨I, J, fi, H, hs.trans (quartic hd), hc, hn,
    encoded E (by omega) (by omega) ⟨d, rfl⟩ le_rfl (by omega) hp⟩

end Cslib.Logic.PL.CoupledFlow
