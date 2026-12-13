/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.MachineLearning.UniformLearning.Basic
import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform

/-!
# Coordinate Support Compression, Hybrid Influence Bounds, and Bucket Lifting

This module isolates the pure Boolean-analysis and probabilistic ingredients of influence-based
support compression from `CslibFrontier.MachineLearning.UniformLearning.CIKK.SupportCompression`
with zero `cikkLearner`, `PPoly`, or `CIKK.Circuit` dependencies:

* **Coordinate support bound**
  (`Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`):
  every `n`-bit Boolean function of De Morgan circuit complexity at most `s` depends on at most
  `s + 1` input coordinates.
* **Hybrid coordinate restriction**
  (`Cslib.MachineLearning.UniformLearning.restrictCoords`,
  `Cslib.MachineLearning.UniformLearning.expect_uniformError_restrictCoords_le`):
  fixing all coordinates outside `T` to a uniform padding string `r` incurs expected uniform error
  at most `∑ i ∈ S \ T, influence i (signVal ∘ f)` whenever `f` depends on `S`.
* **Bucket-hash collision bound** (`Cslib.MachineLearning.UniformLearning.card_not_injOn_le`):
  a uniformly random hash `h : Fin n → Fin m₀` fails to be injective on a set `S` of size at most
  `J` with fraction at most `J ^ 2 / m₀`.
* **Deterministic heavy-influence detection**
  (`Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`):
  by the probabilistic method, there exists a sample set `xs` of size
  `⌈(computableFunctionsLogBound n s + n + 2) / τ⌉₊` detecting every coordinate of influence `≥ τ`
  across all `f ∈ Boolean.computableFunctions n s`.
* **Bucket lifting error decomposition**
  (`Cslib.MachineLearning.UniformLearning.liftInput`,
  `Cslib.MachineLearning.UniformLearning.expect_uniformError_liftInput_le`):
  when `h` is injective on `S` and `inT` is supported in `S`, routing active coordinates through
  `liftInput h inT r` gives expected error at most
  `uniformError (fun y => f (y ∘ h)) g + ∑ i ∈ S \ T, influence i (signVal ∘ f)`.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.restrictCoords`: restriction of a Boolean function to
  coordinates in `T`, filling outside coordinates from a padding string `r`.
* `Cslib.MachineLearning.UniformLearning.liftInput`: bucket-lifting map routing active coordinates
  `inT` through a hash `h : Fin n → Fin m₀` and filling empty buckets from `r`.

## Main results

* `Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`:
  every function of De Morgan circuit complexity `≤ s` depends on at most `s + 1` variables.
* `Cslib.MachineLearning.UniformLearning.expect_uniformError_restrictCoords_le`: hybrid influence
  bound for coordinate restriction.
* `Cslib.MachineLearning.UniformLearning.card_not_injOn_le`: collision count bound for random
  hashes on a bounded support.
* `Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`: deterministic sample set
  detecting all coordinates of influence `≥ τ` across bounded-size circuits.
* `Cslib.MachineLearning.UniformLearning.expect_uniformError_liftInput_le`: expected uniform error
  decomposition for `liftInput`.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Finset
open scoped BigOperators

/-! ### Coordinate support bound for De Morgan circuits -/

/-- Every `n`-bit Boolean function of De Morgan circuit complexity `≤ s` depends on at most
`s + 1` input coordinates. -/
theorem exists_dependsOn_card_le_of_mem_computableFunctions {n s : ℕ} {f : BooleanFunction n}
    (hf : f ∈ Boolean.computableFunctions n s) :
    ∃ S : Finset (Fin n), #S ≤ s + 1 ∧ DependsOn f (S : Set (Fin n)) := by
  obtain ⟨c, hc_comp, hc_size⟩ := Boolean.mem_computableFunctions.1 hf
  refine ⟨c.inputSupport, ?_, fun x y hxy => congrFun (hc_comp.dependsOn hxy) 0⟩
  have h1 := c.card_inputSupport_le_cost_binaryCost
  have h2 := c.program.cost_binaryCost_le
  have h3 : c.size = _ := rfl
  omega

/-! ### Hybrid influence bound for coordinate restriction -/

/-- Restrict `f` to the coordinates in `T`, filling coordinates outside `T` from the padding
string `r`. -/
@[expose] def restrictCoords {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n))
    (r : BitString n) : BooleanFunction n :=
  fun x => f fun i => if i ∈ T then x i else r i

/-- Single-coordinate hybrid step: dropping one coordinate `i ∉ T` from the active set increases
the expected uniform error over uniform padding strings `r` by at most `influence i f`. -/
private theorem expect_uniformError_restrictCoords_insert_le {n : ℕ} (f : BooleanFunction n)
    (T : Finset (Fin n)) {i : Fin n} (hiT : i ∉ T) :
    (𝔼 r, uniformError (restrictCoords f (insert i T) r) (restrictCoords f T r)) ≤
      BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  let T' := insert i T
  let mix (r x : BitString n) : BitString n := fun j => if j ∈ T' then x j else r j
  let swapFun (p : BitString n × BitString n) := (mix p.1 p.2, mix p.2 p.1)
  have hswap : Function.Involutive swapFun := fun ⟨r, x⟩ =>
    Prod.ext (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, mix, hj])
      (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, mix, hj])
  let disagreement (p : BitString n × BitString n) : ℝ :=
    if restrictCoords f T' p.1 p.2 ≠ restrictCoords f T p.1 p.2 then 1 else 0
  let sensitive (y : BitString n) : ℝ :=
    if BitString.derivative i (fun x => BitString.signVal (f x)) y ≠ 0 then 1 else 0
  have hpoint (p : BitString n × BitString n) : disagreement p ≤ sensitive (swapFun p).1 := by
    obtain ⟨r, x⟩ := p
    dsimp only [disagreement, sensitive, swapFun]
    split_ifs with hne hs
    · exact le_rfl
    · refine absurd ((BitString.derivative_signVal_ne_zero_iff f i (mix r x)).2 ?_) hs
      have hflip : Function.update (mix r x) i (!(mix r x i)) =
          fun j => if j ∈ T then x j else r j := funext fun j => by
        by_cases hj : j = i
        · subst hj
          have hbit : x j ≠ r j := fun heq => hne <| congrArg f <| funext fun k => by
            by_cases hk : k = j <;> simp [T', hiT, hk, heq]
          simp only [Function.update_self, mix, T', Finset.mem_insert_self, ite_true, hiT,
            ite_false]
          cases hx : x j <;> cases hr : r j <;> simp_all
        · simp [mix, T', hj]
      exact hflip.symm ▸ hne.symm
    · norm_num
    · exact le_rfl
  simp_rw [uniformError_eq_expect]
  change (𝔼 r, 𝔼 x, disagreement (r, x)) ≤ _
  rw [← Fintype.expect_prod_type disagreement, BitString.influence_signVal_eq_dens,
    ← Fintype.expect_boole]
  calc (𝔼 p, disagreement p)
      ≤ 𝔼 p, sensitive (swapFun p).1 := Finset.expect_le_expect fun p _ => hpoint p
    _ = 𝔼 p : BitString n × BitString n, sensitive p.1 :=
        Fintype.expect_equiv hswap.toPerm _ _ fun _ => rfl
    _ = 𝔼 y, sensitive y := Fintype.expect_comp_fst sensitive

/-- Hybrid influence bound: if `f` depends on `S`, restricting `f` to `T` with uniform padding `r`
incurs expected uniform error at most `∑ i ∈ S \ T, influence i (signVal ∘ f)`. -/
theorem expect_uniformError_restrictCoords_le {n : ℕ} (f : BooleanFunction n)
    (S T : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n))) :
    (𝔼 r : BitString n, uniformError f (restrictCoords f T r)) ≤
      ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  generalize hU : S \ T = U
  induction U using Finset.induction_on generalizing T with
  | empty =>
    have hsame (r : BitString n) : restrictCoords f T r = f :=
      funext fun x => hdep fun i hi => by simp [Finset.sdiff_eq_empty_iff_subset.1 hU hi]
    simp [hsame, uniformError_self]
  | @insert i U hi ih =>
    have hiT : i ∉ T := (Finset.mem_sdiff.1 (hU.symm ▸ Finset.mem_insert_self i U)).2
    have hT' : S \ insert i T = U := by
      rw [Finset.sdiff_insert, hU, Finset.erase_insert hi]
    calc (𝔼 r, uniformError f (restrictCoords f T r))
        ≤ 𝔼 r, (uniformError (restrictCoords f (insert i T) r) (restrictCoords f T r) +
            uniformError f (restrictCoords f (insert i T) r)) :=
          Finset.expect_le_expect fun r _ => (uniformError_tri f _ _).trans_eq (add_comm _ _)
      _ = (𝔼 r, uniformError (restrictCoords f (insert i T) r) (restrictCoords f T r)) +
            𝔼 r, uniformError f (restrictCoords f (insert i T) r) := Finset.expect_add_distrib _ _ _
      _ ≤ BitString.influence i (fun x => BitString.signVal (f x)) +
            ∑ j ∈ U, BitString.influence j (fun x => BitString.signVal (f x)) :=
          add_le_add (expect_uniformError_restrictCoords_insert_le f T hiT) (ih (insert i T) hT')
      _ = ∑ j ∈ insert i U, BitString.influence j (fun x => BitString.signVal (f x)) := by
          rw [Finset.sum_insert hi]

/-! ### Hash collision bound and heavy-influence detection -/

/-- Collision count bound: among all hashes `h : Fin n → Fin m₀`, the fraction that fail to be
injective on a set `S` of size at most `J` is at most `J ^ 2 / m₀`. -/
theorem card_not_injOn_le {n m₀ J : ℕ} (S : Finset (Fin n)) (hSJ : #S ≤ J) :
    (#{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} : ℝ) * (m₀ : ℝ) ≤
      (J : ℝ) ^ 2 * (Fintype.card (Fin n → Fin m₀) : ℝ) := by
  classical
  let pairs : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hsub : (Finset.univ.filter fun h : Fin n → Fin m₀ => ¬Set.InjOn h (S : Set (Fin n))) ⊆
      pairs.biUnion fun p => Finset.univ.filter fun h : Fin n → Fin m₀ => h p.1 = h p.2 := by
    intro h hh
    have hnot := (Finset.mem_filter.1 hh).2
    simp only [Set.InjOn, Finset.mem_coe, not_forall, exists_prop] at hnot
    obtain ⟨u, hu, v, hv, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.2 ⟨(u, v),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hne⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩⟩
  have hpair_card : ∀ p ∈ pairs,
      #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ = Fintype.card (Fin n → Fin m₀) := by
    intro ⟨u, v⟩ hp
    have huv : u ≠ v := (Finset.mem_filter.1 hp).2
    let e : {h : Fin n → Fin m₀ // h u = h v} × Fin m₀ ≃ (Fin n → Fin m₀) :=
      { toFun := fun ⟨⟨h, _⟩, y⟩ => Function.update h v y
        invFun := fun g => (⟨Function.update g v (g u), by simp [huv]⟩, g v)
        left_inv := fun ⟨⟨h, hh⟩, y⟩ =>
          Prod.ext (Subtype.ext (by simp [Function.update_of_ne huv, hh])) (by simp)
        right_inv := fun g => by simp }
    calc #{h : Fin n → Fin m₀ | h u = h v} * m₀
        = Fintype.card ({h : Fin n → Fin m₀ // h u = h v} × Fin m₀) := by
          rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin]
      _ = Fintype.card (Fin n → Fin m₀) := Fintype.card_congr e
  have hnat : #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀ ≤
      J ^ 2 * Fintype.card (Fin n → Fin m₀) :=
    calc #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀
        ≤ (∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2}) * m₀ :=
          Nat.mul_le_mul_right m₀ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ := Finset.sum_mul _ _ _
      _ = #pairs * Fintype.card (Fin n → Fin m₀) := by
          rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul]
      _ ≤ J ^ 2 * Fintype.card (Fin n → Fin m₀) :=
          Nat.mul_le_mul_right _ <| ((Finset.card_filter_le _ _).trans_eq
            (Finset.card_product _ _)).trans <| (Nat.mul_le_mul hSJ hSJ).trans_eq (sq J).symm
  exact_mod_cast hnat

/-- For a coordinate `i` of influence at least `τ`, the fraction of `M`-tuples of inputs that fail
to witness a single `i`-sensitive flip of `f` is at most `(1 - τ) ^ M`. -/
private theorem card_miss_flip_div_le {n : ℕ} (f : BooleanFunction n) (i : Fin n) (M : ℕ) {τ : ℝ}
    (hinf : τ ≤ BitString.influence i (fun x => BitString.signVal (f x))) :
    (#{xs : Fin M → BitString n |
        ∀ t : Fin M, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} : ℝ) /
      (Fintype.card (Fin M → BitString n) : ℝ) ≤ (1 - τ) ^ M := by
  classical
  let s : Finset (BitString n) :=
    {x | BitString.derivative i (fun y => BitString.signVal (f y)) x ≠ 0}
  have hfilter : ({xs : Fin M → BitString n |
      ∀ t : Fin M, f (Function.update (xs t) i (!(xs t i))) = f (xs t)} :
        Finset (Fin M → BitString n)) =
      ({xs : Fin M → BitString n | ∀ t : Fin M, xs t ∉ s} : Finset (Fin M → BitString n)) := by
    ext xs
    simp [s, BitString.derivative_signVal_ne_zero_iff]
  rw [← Finset.nnratCast_dens, hfilter, Fintype.dens_filter_forall_apply_notMem, Fintype.card_fin,
    NNRat.cast_pow]
  have hsc : (Finset.dens sᶜ : ℝ) =
      1 - BitString.influence i (fun x => BitString.signVal (f x)) := by
    rw [BitString.influence_signVal_eq_dens, Finset.nnratCast_dens, Finset.nnratCast_dens,
      eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, Finset.card_compl_add_card,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [hsc]
  exact pow_le_pow_left₀ (by linarith [BitString.influence_signVal_le_one f i]) (by linarith) M

/-- Probabilistic-method hitting-set lemma: if a finite family `I` of bad subsets of a nonempty
finite type `α` each have density at most `p` and `#I * p < 1`, then some element of `α` avoids
every bad subset. -/
private theorem exists_notMem_biUnion_of_mul_lt_one {α β : Type*} [Fintype α] [Nonempty α]
    {I : Finset β} {B : β → Finset α} {p : ℝ}
    (hB : ∀ i ∈ I, (#(B i) : ℝ) / Fintype.card α ≤ p) (hlt : (#I : ℝ) * p < 1) :
    ∃ x : α, ∀ i ∈ I, x ∉ B i := by
  classical
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hlt_card : #(I.biUnion B) < #(Finset.univ : Finset α) := by
    rw [Finset.card_univ, ← Nat.cast_lt (α := ℝ), ← div_lt_one hcard]
    calc (#(I.biUnion B) : ℝ) / Fintype.card α
        ≤ (∑ i ∈ I, (#(B i) : ℝ)) / Fintype.card α :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) hcard.le
      _ = ∑ i ∈ I, (#(B i) : ℝ) / Fintype.card α := Finset.sum_div _ _ _
      _ ≤ ∑ _i ∈ I, p := Finset.sum_le_sum hB
      _ = (#I : ℝ) * p := by simp
      _ < 1 := hlt
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  exact ⟨x, fun i hi hxi => hx (Finset.mem_biUnion.2 ⟨i, hi, hxi⟩)⟩

/-- Existence of a deterministic influence-estimation sample set `xs : Fin M → BitString n`
catching every coordinate with influence `≥ τ` for every `f ∈ Boolean.computableFunctions n s`. -/
theorem exists_heavy_influence_samples (n s : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let M := ⌈((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2) / τ⌉₊
    ∃ xs : Fin M → BitString n,
      ∀ f ∈ Boolean.computableFunctions n s, ∀ i : Fin n,
        τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
          ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t) := by
  classical
  intro M
  set L := computableFunctionsLogBound n s
  have hfin : (Boolean.computableFunctions n s).Finite := Set.toFinite _
  let heavy : Finset (BooleanFunction n × Fin n) :=
    (hfin.toFinset ×ˢ Finset.univ).filter fun fi =>
      τ ≤ BitString.influence fi.2 (fun x => BitString.signVal (fi.1 x))
  let BadFi (fi : BooleanFunction n × Fin n) : Finset (Fin M → BitString n) :=
    Finset.univ.filter fun xs =>
      ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) = fi.1 (xs t)
  have hexp : (1 - τ) ^ M ≤ Real.exp (-((L : ℝ) + n + 2)) :=
    Real.one_sub_pow_le_exp hτ1
      (by linarith [(div_le_iff₀ hτ0).1 (Nat.le_ceil (((L : ℝ) + n + 2) / τ))])
  have hcard_heavy : (#heavy : ℝ) ≤ (2 : ℝ) ^ (L + n) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
        ← Set.ncard_eq_toFinset_card _ hfin])).trans <|
      (Nat.mul_le_mul (card_computableFunctions_le_two_pow n s) Nat.lt_two_pow_self.le).trans_eq
        (pow_add 2 L n).symm
  have hlt : (#heavy : ℝ) * (1 - τ) ^ M < 1 :=
    calc (#heavy : ℝ) * (1 - τ) ^ M
        ≤ (2 : ℝ) ^ (L + n) * Real.exp (-((L : ℝ) + n + 2)) :=
          mul_le_mul hcard_heavy hexp (pow_nonneg (by linarith) M) (by positivity)
      _ ≤ Real.exp (L + n : ℕ) * Real.exp (-((L : ℝ) + n + 2)) :=
          mul_le_mul_of_nonneg_right (Real.two_pow_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (-2) := by rw [← Real.exp_add, Nat.cast_add]; congr 1; ring
      _ < 1 := by simpa only [Real.exp_zero] using Real.exp_lt_exp.2 (by norm_num : (-2 : ℝ) < 0)
  obtain ⟨xs, hxs⟩ := exists_notMem_biUnion_of_mul_lt_one (I := heavy) (B := BadFi)
    (fun ⟨f, i⟩ hfi => card_miss_flip_div_le f i M (Finset.mem_filter.1 hfi).2) hlt
  refine ⟨xs, fun f hf i hinf => by_contra fun hall => ?_⟩
  push Not at hall
  exact hxs (f, i)
    (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hf, Finset.mem_univ i⟩, hinf⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩)

/-! ### Bucket lifting map and expected error decomposition -/

/-- Bucket lifting map: maps `x : BitString n` to `BitString m₀` by routing each active coordinate
`i` (`inT i = true`) to bucket `h i`, filling empty buckets with `r b`. -/
@[expose] def liftInput {n m₀ : ℕ} (h : Fin n → Fin m₀) (inT : BitString n) (r : BitString m₀)
    (x : BitString n) : BitString m₀ :=
  fun b =>
    if ∃ i : Fin n, h i = b ∧ inT i = true then
      decide (∃ i : Fin n, h i = b ∧ inT i = true ∧ x i = true)
    else
      r b

/-- On any coordinate `i ∈ S`, when `h` is injective on `S` and `inT` is supported inside `S`,
`liftInput h inT r x (h i)` reads `x i` if `inT i = true` and `r (h i)` otherwise. -/
theorem liftInput_apply_hash {n m₀ : ℕ} {S : Finset (Fin n)} {h : Fin n → Fin m₀}
    (hinj : Set.InjOn h (S : Set (Fin n))) {inT : BitString n}
    (hTsub : ∀ i, inT i = true → i ∈ S) (r : BitString m₀) (x : BitString n)
    {i : Fin n} (hi : i ∈ S) :
    liftInput h inT r x (h i) =
      if i ∈ (Finset.univ.filter fun j : Fin n => inT j = true) then x i else r (h i) := by
  classical
  unfold liftInput
  by_cases hiT : i ∈ Finset.univ.filter fun j : Fin n => inT j = true
  · have hinTi : inT i = true := (Finset.mem_filter.1 hiT).2
    have hex : ∃ j : Fin n, h j = h i ∧ inT j = true := ⟨i, rfl, hinTi⟩
    simp only [hiT, hex, ite_true]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨j, hjh, hjT, hjx⟩ => hinj (hTsub j hjT) hi hjh ▸ hjx,
      fun hx => ⟨i, rfl, hinTi, hx⟩⟩
  · have hno : ¬∃ j : Fin n, h j = h i ∧ inT j = true := fun ⟨j, hjh, hjT⟩ =>
      hiT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj (hTsub j hjT) hi hjh ▸ hjT⟩)
    simp only [hiT, hno, ite_false]

/-- Averaging over uniform padding strings `r : BitString m₀`, precomposing both `fh` and `g` with
`liftInput h inT r` preserves the uniform error when `h` is injective on `S` containing `inT`. -/
private theorem expect_uniformError_comp_liftInput {n m₀ : ℕ} (fh g : BooleanFunction m₀)
    {S : Finset (Fin n)} {h : Fin n → Fin m₀} (hinj : Set.InjOn h (S : Set (Fin n)))
    {inT : BitString n} (hTsub : ∀ i, inT i = true → i ∈ S) :
    (𝔼 r : BitString m₀, uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r)) =
      uniformError fh g := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
  let readback (r : BitString m₀) (x : BitString n) : BitString n :=
    fun i => if i ∈ T then r (h i) else x i
  let swapFun (p : BitString m₀ × BitString n) := (liftInput h inT p.1 p.2, readback p.1 p.2)
  have hswap : Function.Involutive swapFun := fun ⟨r, x⟩ =>
    Prod.ext (funext fun b => by
      by_cases hb : ∃ i : Fin n, h i = b ∧ inT i = true
      · obtain ⟨i, rfl, hi⟩ := hb
        simp only [swapFun, liftInput_apply_hash hinj hTsub _ _ (hTsub i hi), readback, T,
          Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
      · simp only [swapFun, liftInput, hb, ite_false])
    (funext fun i => by
      by_cases hiT : i ∈ T
      · have hi : inT i = true := (Finset.mem_filter.1 hiT).2
        simp only [swapFun, readback, liftInput_apply_hash hinj hTsub r x (hTsub i hi), T,
          Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
      · simp only [swapFun, readback, hiT, ite_false])
  let error (y : BitString m₀) : ℝ := if fh y ≠ g y then 1 else 0
  simp_rw [uniformError_eq_expect]
  change (𝔼 r, 𝔼 x, error (swapFun (r, x)).1) = 𝔼 y, error y
  rw [← Fintype.expect_prod_type (fun p => error (swapFun p).1)]
  exact (Fintype.expect_equiv hswap.toPerm _ _ fun _ => rfl).trans (Fintype.expect_comp_fst error)

/-- Pulling back uniform padding strings `r : BitString m₀` along an injection `h` on the support
`S` of `f` leaves the expected restriction error unchanged. -/
private theorem expect_restrictCoords_comp_injOn {n m₀ : ℕ} (f : BooleanFunction n)
    {S T : Finset (Fin n)} (hdep : DependsOn f (S : Set (Fin n)))
    {h : Fin n → Fin m₀} (hinj : Set.InjOn h (S : Set (Fin n))) :
    (𝔼 r : BitString m₀, uniformError f (restrictCoords f T (r ∘ h))) =
      𝔼 r' : BitString n, uniformError f (restrictCoords f T r') := by
  classical
  let error (u : S → Bool) : ℝ :=
    uniformError f (restrictCoords f T fun i => if hi : i ∈ S then u ⟨i, hi⟩ else false)
  have hrestrict (r : BitString n) :
      uniformError f (restrictCoords f T r) = error (fun i => r i) :=
    congrArg (uniformError f) (funext fun x => hdep fun i hi => by
      have hi' : i ∈ S := hi
      simp only [dite_eq_left hi'])
  have pullback {ι : Type} [Fintype ι] [DecidableEq ι] (e : S ↪ ι) :
      (𝔼 r : ι → Bool, error (fun i => r (e i))) = 𝔼 u, error u := by
    have hmap := PMF.sum_uniformOfFintype_map_mul (fun (r : ι → Bool) i => r (e i)) error
    rw [PMF.uniformOfFintype_pi_map_comp_embedding (α := Bool) e] at hmap
    simpa only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card] using hmap.symm
  let e : S ↪ Fin m₀ :=
    ⟨fun i => h i, fun i j hij => Subtype.ext (hinj i.property j.property hij)⟩
  simp_rw [hrestrict]
  exact (pullback e).trans (pullback ⟨Subtype.val, Subtype.val_injective⟩).symm

/-- Exact error decomposition for `liftInput`: if `f` depends on `S`, `h` is injective on `S`, and
`inT` is supported inside `S`, then `𝔼 r, uniformError f (g ∘ liftInput h inT r) ≤
uniformError (fun y => f (y ∘ h)) g + ∑ i ∈ S \ T, influence i f`. -/
theorem expect_uniformError_liftInput_le {n m₀ : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m₀) (S : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n)))
    (h : Fin n → Fin m₀) (hinj : Set.InjOn h (S : Set (Fin n))) (inT : BitString n)
    (hTsub : ∀ i, inT i = true → i ∈ S) :
    let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
    (𝔼 r : BitString m₀, uniformError f (fun x => g (liftInput h inT r x))) ≤
      uniformError (fun y => f (y ∘ h)) g +
        ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  intro T
  let fh : BooleanFunction m₀ := fun y => f (y ∘ h)
  have hcomp (r : BitString m₀) : fh ∘ liftInput h inT r = restrictCoords f T (r ∘ h) :=
    funext fun x => hdep fun i hi => liftInput_apply_hash hinj hTsub r x hi
  calc (𝔼 r, uniformError f (g ∘ liftInput h inT r))
      ≤ 𝔼 r, (uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r) +
          uniformError f (restrictCoords f T (r ∘ h))) :=
        Finset.expect_le_expect fun r _ => by
          rw [← hcomp r, add_comm]
          exact uniformError_tri f _ _
    _ = (𝔼 r, uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r)) +
          𝔼 r, uniformError f (restrictCoords f T (r ∘ h)) := Finset.expect_add_distrib _ _ _
    _ ≤ uniformError fh g +
          ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
        rw [expect_uniformError_comp_liftInput fh g hinj hTsub,
          expect_restrictCoords_comp_injOn f hdep hinj]
        exact add_le_add le_rfl (expect_uniformError_restrictCoords_le f S T hdep)

end Cslib.MachineLearning.UniformLearning
