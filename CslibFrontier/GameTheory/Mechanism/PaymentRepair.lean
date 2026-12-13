/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.VCG
public import CslibFrontier.Foundations.Order.BoundedPotential.Product
import CslibFrontier.Foundations.Order.BoundedPotential.ApproximateProduct
import Mathlib.Tactic.Linarith

/-!
# Exact and approximate bounded payment repair

Fix an allocation rule. A payment difference must cover the gain from a possible misreport,
up to the admitted incentive error. Summing these inequalities along a path of reports gives
a necessary endpoint inequality. The bounded-potential construction proves that these path
inequalities are also sufficient, on arbitrary valuation domains and with arbitrary pointwise
lower and upper payment bounds.

Unlike cycle conditions alone, path conditions retain the payment limits. Taking the limits
to be the original payment plus or minus a budget gives an exact repair criterion; setting
the lower bound to zero and the upper bound to the truthful value expresses no positive
transfers together with individual rationality. All results keep the allocation rule fixed.

The path-potential method is classical; [KosMessner2011], Introduction, describes the related
arbitrary-domain extremal-transfer approach. The additional repair API supplies a nearest uniform
payment correction, its nonexpansive dependence on the original payments, and exact additivity
for independent coordinates of one agent's type. The product lower bound allows arbitrary
joint payments, including nonseparable ones. These are mathematical supremum constructions,
with no claim of an executable or efficiently computable implementation.

## Main definitions

* `Mechanism.IsApproxDSICOn`: additive approximate DSIC on the existing valuation domains.
* `Mechanism.incentiveWeight`: the allocation gain that a payment difference must cover.

## Main results

* `Mechanism.exists_bounded_payment_iff`: exact path characterization of bounded payments
  implementing a fixed outcome rule up to the stated incentive error.
* `Mechanism.optimal_fiber_payment`: a nearest payment for one agent with opponents fixed,
  with a lower bound against every competing payment rule.
* `Mechanism.exists_product_payment_iff`: the optimal repair cost for additive coordinates
  is exactly the sum of the component costs, even for nonseparable joint payments.
* `Mechanism.exists_approximate_product_payment_split`: nonnegative error allocation and bounded
  separable component payments for a coupled approximate-IC payment near an additive baseline.

## References

* [N. Kos and M. Messner, *Extremal Incentive Compatible Transfers*][KosMessner2011]
-/

public section

namespace Cslib.GameTheory.Mechanism

open Cslib.BoundedPotential

variable {ι Ω : Type*}

/-- Additive approximate dominant-strategy incentive compatibility on `V`: truthful reporting
loses at most `ε` utility against any misreport in the domain. No sign condition is built in;
any valid self-report comparison forces `0 ≤ ε`. Zero error is the existing `IsDSICOn`. -/
@[expose] def IsApproxDSICOn [DecidableEq ι] (M : Mechanism ι Ω)
    (V : ι → Set (Ω → ℝ)) (ε : ℝ) : Prop :=
  ∀ (i : ι) (b : ι → Ω → ℝ) (v : Ω → ℝ), (∀ j, b j ∈ V j) → v ∈ V i →
    M.utility i v b ≤ M.utility i v (Function.update b i v) + ε

/-- Zero-error approximate DSIC agrees with the existing exact notion. -/
@[simp] theorem isApproxDSICOn_zero_iff [DecidableEq ι] {M : Mechanism ι Ω}
    {V : ι → Set (Ω → ℝ)} : M.IsApproxDSICOn V 0 ↔ M.IsDSICOn V := by
  simp only [IsApproxDSICOn, IsDSICOn, add_zero]

/-- The gain from reporting `r` when the true valuation is `v`, minus the allowed error.
The other agents' reports are fixed at `b`; payments must satisfy `w v r ≤ p r - p v`. -/
@[expose] def incentiveWeight [DecidableEq ι] (f : (ι → Ω → ℝ) → Ω)
    (i : ι) (b : ι → Ω → ℝ) (ε : ℝ) (v r : Ω → ℝ) : ℝ :=
  v (f (Function.update b i r)) - v (f (Function.update b i v)) - ε

/-- A bounded payment rule implements a fixed allocation rule up to error `ε` exactly when
every finite report path fits between its starting lower and ending upper payment bounds.
The theorem covers arbitrary agent, outcome, and valuation types, including empty domains.
Payments at profiles outside `V` are unrestricted. -/
theorem exists_bounded_payment_iff [DecidableEq ι] {f : (ι → Ω → ℝ) → Ω}
    {V : ι → Set (Ω → ℝ)} {ε : ℝ}
    {lower upper : (ι → Ω → ℝ) → ι → ℝ} :
    (∃ p : (ι → Ω → ℝ) → ι → ℝ,
      IsApproxDSICOn (⟨f, p⟩ : Mechanism ι Ω) V ε ∧
      ∀ i b, (∀ j, b j ∈ V j) → lower b i ≤ p b i ∧ p b i ≤ upper b i) ↔
    ∀ i b, (∀ j, j ≠ i → b j ∈ V j) →
      PathBound (fun v r : V i => incentiveWeight f i b ε v r)
        (fun v => lower (Function.update b i v) i)
        (fun v => upper (Function.update b i v) i) := by
  classical
  have hvalid (i : ι) (b : ι → Ω → ℝ) (hb : ∀ j, j ≠ i → b j ∈ V j)
      (v : V i) : ∀ j, Function.update b i v j ∈ V j :=
    (Function.forall_update_iff b (fun j r => r ∈ V j)).2 ⟨v.property, hb⟩
  constructor
  · rintro ⟨p, hic, hbounds⟩ i b hb
    apply exists_potential_iff_pathBound.mp
    refine ⟨fun v => p (Function.update b i v) i,
      fun v => hbounds i _ (hvalid i b hb v), ?_⟩
    intro v r
    have h := hic i (Function.update b i r) v (hvalid i b hb r) v.property
    simp only [utility, Function.update_idem] at h
    dsimp only [incentiveWeight]
    linarith
  · intro h
    let price (i : ι) (b : ι → Ω → ℝ) : V i → ℝ :=
      leastPotential (fun v r : V i => incentiveWeight f i b ε v r)
        (fun v => lower (Function.update b i v) i)
    let p (b : ι → Ω → ℝ) (i : ι) : ℝ :=
      if hv : b i ∈ V i then price i (Function.update b i 0) ⟨b i, hv⟩ else 0
    have hprice (i : ι) (b : ι → Ω → ℝ) (hb : ∀ j, j ≠ i → b j ∈ V j) :
        (∀ v : V i, lower (Function.update b i v) i ≤ price i b v ∧
          price i b v ≤ upper (Function.update b i v) i) ∧
        ∀ v r : V i, incentiveWeight f i b ε v r ≤ price i b r - price i b v :=
      (h i b hb).leastPotential_spec
    have hp (i : ι) (b : ι → Ω → ℝ) (hv : b i ∈ V i) :
        p b i = price i (Function.update b i 0) ⟨b i, hv⟩ := by
      simp only [p, hv, ↓reduceDIte]
    have hup (i : ι) (b : ι → Ω → ℝ) (v : V i) :
        p (Function.update b i v) i = price i (Function.update b i 0) v := by
      simp only [p, Function.update_self, v.property, ↓reduceDIte, Function.update_idem]
    have hothers (i : ι) (b : ι → Ω → ℝ) (hb : ∀ j, b j ∈ V j) :
        ∀ j, j ≠ i → Function.update b i 0 j ∈ V j := by
      intro j hji
      simpa only [Function.update_of_ne hji] using hb j
    refine ⟨p, ?_, ?_⟩
    · intro i b v hb hv
      have he := (hprice i (Function.update b i 0) (hothers i b hb)).2
        ⟨v, hv⟩ ⟨b i, hb i⟩
      simp only [incentiveWeight, Function.update_idem, Function.update_eq_self] at he
      change v (f b) - p b i ≤ v (f (Function.update b i v)) -
        p (Function.update b i v) i + ε
      rw [hp i b (hb i), hup i b ⟨v, hv⟩]
      linarith
    · intro i b hb
      have hbnd := (hprice i (Function.update b i 0) (hothers i b hb)).1 ⟨b i, hb i⟩
      simpa only [Function.update_idem, Function.update_eq_self, hp i b (hb i)] using hbnd

/-- For one agent with opponents fixed, the canonical repair attains the least possible
uniform payment change. Every competing payment, including arbitrary report-dependent ones,
has at least this radius. The baseline need not be bounded as a function. -/
theorem optimal_fiber_payment [DecidableEq ι] {f : (ι → Ω → ℝ) → Ω}
    (i : ι) (b : ι → Ω → ℝ) (ε : ℝ) (V : Set (Ω → ℝ)) [Nonempty V]
    (p : V → ℝ) {K : ℝ}
    (h : PathBound (fun v r : V => incentiveWeight f i b ε v r) p (fun v => p v + K)) :
    ∃ q : V → ℝ,
      (∀ v r : V, (v : Ω → ℝ) (f (Function.update b i r)) - q r ≤
        (v : Ω → ℝ) (f (Function.update b i v)) - q v + ε) ∧
      (∀ v, |q v - p v| ≤ repairRadius (fun v r : V => incentiveWeight f i b ε v r) p) ∧
      ∀ (q' : V → ℝ) (δ : ℝ),
        (∀ v r : V, (v : Ω → ℝ) (f (Function.update b i r)) - q' r ≤
          (v : Ω → ℝ) (f (Function.update b i v)) - q' v + ε) →
        (∀ v, |q' v - p v| ≤ δ) →
        repairRadius (fun v r : V => incentiveWeight f i b ε v r) p ≤ δ := by
  obtain ⟨hb, he⟩ := h.repair_spec
  refine ⟨repair (fun v r : V => incentiveWeight f i b ε v r) p, ?_, hb, ?_⟩
  · intro v r
    have hvr := he v r
    dsimp only [incentiveWeight] at hvr ⊢
    linarith
  · intro q' δ hic hbound
    apply repairRadius_le hbound
    intro v r
    dsimp only [incentiveWeight]
    linarith [hic v r]

/-- Exact composition of the minimum uniform payment change for one agent with two independent
type coordinates. Here `u₁ t r` is type `t`'s value for the fixed allocation chosen on report `r`,
and similarly for `u₂`. The joint allocation has additive value. The existentially quantified
payment is arbitrary and may couple the coordinates; separability is proved sufficient, not
assumed of competing payments. Nonempty component domains and finite component repair bounds
are the only domain restrictions. -/
theorem exists_product_payment_iff {T S : Type*} [Nonempty T] [Nonempty S]
    (u₁ : T → T → ℝ) (u₂ : S → S → ℝ) (p₁ : T → ℝ) (p₂ : S → ℝ)
    {K₁ K₂ δ : ℝ}
    (h₁ : PathBound (fun t r => u₁ t r - u₁ t t) p₁ (fun t => p₁ t + K₁))
    (h₂ : PathBound (fun t r => u₂ t r - u₂ t t) p₂ (fun t => p₂ t + K₂)) :
    (∃ q : T × S → ℝ,
      (∀ t r, u₁ t.1 r.1 + u₂ t.2 r.2 - q r ≤
        u₁ t.1 t.1 + u₂ t.2 t.2 - q t) ∧
      ∀ t, |q t - (p₁ t.1 + p₂ t.2)| ≤ δ) ↔
      repairRadius (fun t r => u₁ t r - u₁ t t) p₁ +
        repairRadius (fun t r => u₂ t r - u₂ t t) p₂ ≤ δ := by
  let w (t r : T × S) := (u₁ t.1 r.1 - u₁ t.1 t.1) +
    (u₂ t.2 r.2 - u₂ t.2 t.2)
  let p (t : T × S) := p₁ t.1 + p₂ t.2
  have hprod : PathBound w p (fun t => p t + (K₁ + K₂)) := by
    convert h₁.prod h₂ using 1
    dsimp only [p]
    funext t
    ring
  rw [← repairRadius_prod h₁ h₂ (fun t => sub_self _) (fun t => sub_self _)]
  change (∃ q : T × S → ℝ, _ ∧ ∀ t, |q t - p t| ≤ δ) ↔ repairRadius w p ≤ δ
  constructor
  · rintro ⟨q, hic, hb⟩
    apply repairRadius_le hb
    intro t r
    dsimp only [w]
    linarith [hic t r]
  · intro hradius
    obtain ⟨hb, he⟩ := hprod.repair_spec
    refine ⟨repair w p, ?_, fun t => (hb t).trans hradius⟩
    intro t r
    have htr := he t r
    dsimp only [w] at htr ⊢
    linarith

/-- A coupled approximate-IC payment within `δ` of an additive baseline admits a separable
replacement within `2 * δ`. More precisely, each component payment changes by at most `δ`,
and its nonnegative incentive error contributes to an exact split of the original `ε`.

Here `u₁ t r` is true type `t`'s value for the fixed allocation chosen on report `r`,
and similarly for `u₂`. Summing the two component incentive inequalities gives joint
approximate incentive compatibility with the original error `ε`. The competing payment
`q` may couple the coordinates arbitrarily. -/
theorem exists_approximate_product_payment_split {T S : Type*} [Nonempty T] [Nonempty S]
    {u₁ : T → T → ℝ} {u₂ : S → S → ℝ} {p₁ : T → ℝ} {p₂ : S → ℝ}
    {q : T × S → ℝ} {δ ε : ℝ}
    (hic : ∀ t r, u₁ t.1 r.1 + u₂ t.2 r.2 - q r ≤
      u₁ t.1 t.1 + u₂ t.2 t.2 - q t + ε)
    (hb : ∀ t, |q t - (p₁ t.1 + p₂ t.2)| ≤ δ) :
    ∃ (ε₁ ε₂ : ℝ) (q₁ : T → ℝ) (q₂ : S → ℝ),
      0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ = ε ∧
      (∀ t, |q₁ t - p₁ t| ≤ δ) ∧
      (∀ t, |q₂ t - p₂ t| ≤ δ) ∧
      (∀ t r, u₁ t r - q₁ r ≤ u₁ t t - q₁ t + ε₁) ∧
      (∀ t r, u₂ t r - q₂ r ≤ u₂ t t - q₂ t + ε₂) ∧
      ∀ t : T × S, |q₁ t.1 + q₂ t.2 - (p₁ t.1 + p₂ t.2)| ≤ 2 * δ := by
  have he : ∀ t r : T × S,
      (u₁ t.1 r.1 - u₁ t.1 t.1) + (u₂ t.2 r.2 - u₂ t.2 t.2) ≤ q r - q t + ε :=
    fun t r => by linarith [hic t r]
  obtain ⟨ε₁, ε₂, q₁, q₂, hs, hb₁, hb₂, he₁, he₂⟩ :=
    exists_approximate_components
      (w₁ := fun t r => u₁ t r - u₁ t t)
      (w₂ := fun t r => u₂ t r - u₂ t t) hb he
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hε₁ : 0 ≤ ε₁ := by simpa only [sub_self, zero_add] using he₁ t₀ t₀
  have hε₂ : 0 ≤ ε₂ := by simpa only [sub_self, zero_add] using he₂ s₀ s₀
  refine ⟨ε₁, ε₂, q₁, q₂, hε₁, hε₂, hs, hb₁, hb₂, fun t r => by linarith [he₁ t r],
    fun t r => by linarith [he₂ t r], fun t => ?_⟩
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp (hb₁ t.1)
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp (hb₂ t.2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Cslib.GameTheory.Mechanism
