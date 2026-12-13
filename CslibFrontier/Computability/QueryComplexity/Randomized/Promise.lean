/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Randomized.Promise.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.FinIndex
import Mathlib.Topology.Algebra.Polynomial

/-!
# Promise query complexity: randomized trees, Yao's minimax, and promise degree

Many query separations—most notably Deutsch–Jozsa [DeutschJozsa1992] and Recursive Fourier
Sampling [BernsteinVazirani1997]—are formulated on **promise problems**, where a decision tree
or polynomial is constrained only on inputs `x ∈ P` (or `x ∈ prob.yes ∪ prob.no` for
`Cslib.Complexity.PromiseProblem`).

Umbrella module re-exporting deterministic/randomized promise decision trees and Yao's minimax on a
promise (`CslibFrontier.Computability.QueryComplexity.Randomized.Promise.Basic`) and proving the
unconstrained off-promise polynomial degree and Minsky–Papert symmetrization lower bounds:

* **Unconstrained off-promise degree and Minsky–Papert symmetrization**:
  `Cslib.QueryComplexity.approxDegreeOn` and `Cslib.QueryComplexity.degreeOn` minimize degree over
  multilinear polynomials constrained only on `x ∈ P` (with no off-promise boundedness constraint
  `-ε ≤ p x ≤ 1 + ε` on `x ∉ P`, unlike the bounded partial-function approximate degree of
  [BealsBuhrmanCleveMoscaDeWolf2001]), with the root-counting symmetrization lower bound
  `Cslib.QueryComplexity.le_approxDegreeOn_of_layer_alt` via
  `Cslib.BitString.exists_natDegree_le_eval_eq_layerAverage` [MinskyPapert1969,
  NisanSzegedy1994, BealsBuhrmanCleveMoscaDeWolf2001].

## References

* [N. Nisan, M. Szegedy, *On the Degree of Boolean Functions as Real Polynomials*][NisanSzegedy1994]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
-/

public section

open scoped NNReal

namespace Cslib

open Finset Polynomial

namespace QueryComplexity

/-! ### Polynomial degree and approximate degree on a promise domain -/

section DegreeOn

variable {n : ℕ} {ε δ : ℝ≥0} {P Q : Set (BitString n)} {f g : BooleanFunction n}

/-- The **unconstrained off-promise approximate degree on a promise domain `P`**: the least degree
of a multilinear real polynomial approximating `bitVal ℝ ∘ f` within `ε` on every `x ∈ P`, with
no boundedness constraint imposed on `p x` for off-promise inputs `x ∉ P` (unlike the standard
bounded partial-function approximate degree requiring `-ε ≤ p x ≤ 1 + ε` outside `P`; for example,
on `P = {x | BitString.weight x ≤ 1}`, `∑ i, BitString.bitVal ℝ (x i)` gives unconstrained degree
`1` for `OR`). -/
noncomputable def approxDegreeOn {n : ℕ} (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε}

/-- The **unconstrained off-promise exact real degree on a promise domain `P`**: the least degree
of a multilinear real polynomial agreeing with `bitVal ℝ ∘ f` on every `x ∈ P`, with no
boundedness constraint imposed on `p x` for off-promise inputs `x ∉ P`. -/
noncomputable def degreeOn {n : ℕ} (P : Set (BitString n)) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)}

theorem approxDegreeOn_le_of_mem_lowDegree {D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ BitString.lowDegree ℝ (Fin n) D)
    (hf : ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε) :
    approxDegreeOn ε P f ≤ D :=
  Nat.sInf_le ⟨p, hp, hf⟩

theorem degreeOn_le_of_mem_lowDegree {D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ BitString.lowDegree ℝ (Fin n) D)
    (hf : ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)) :
    degreeOn P f ≤ D :=
  Nat.sInf_le ⟨p, hp, hf⟩

theorem exists_mem_lowDegree_approxDegreeOn (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) :
    ∃ p ∈ BitString.lowDegree ℝ (Fin n) (approxDegreeOn ε P f),
      ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε :=
  Nat.sInf_mem (s := {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε})
    ⟨Fintype.card (Fin n), fun x => BitString.bitVal ℝ (f x),
      BitString.mem_lowDegree_self _, fun _ _ => by simp⟩

theorem exists_mem_lowDegree_degreeOn (P : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ BitString.lowDegree ℝ (Fin n) (degreeOn P f),
      ∀ x ∈ P, p x = BitString.bitVal ℝ (f x) :=
  Nat.sInf_mem (s := {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)})
    ⟨Fintype.card (Fin n), fun x => BitString.bitVal ℝ (f x),
      BitString.mem_lowDegree_self _, fun _ _ => rfl⟩

theorem approxDegreeOn_le_iff_mem_lowDegree {D : ℕ} :
    approxDegreeOn ε P f ≤ D ↔
      ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
        ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε := by
  constructor
  · intro h
    obtain ⟨p, hp, hf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
    exact ⟨p, BitString.lowDegree_mono h hp, hf⟩
  · rintro ⟨p, hp, hf⟩
    exact approxDegreeOn_le_of_mem_lowDegree hp hf

theorem degreeOn_le_iff_mem_lowDegree {D : ℕ} :
    degreeOn P f ≤ D ↔
      ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
        ∀ x ∈ P, p x = BitString.bitVal ℝ (f x) := by
  constructor
  · intro h
    obtain ⟨p, hp, hf⟩ := exists_mem_lowDegree_degreeOn P f
    exact ⟨p, BitString.lowDegree_mono h hp, hf⟩
  · rintro ⟨p, hp, hf⟩
    exact degreeOn_le_of_mem_lowDegree hp hf

theorem approxDegreeOn_zero (P : Set (BitString n)) (f : BooleanFunction n) :
    approxDegreeOn 0 P f = degreeOn P f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn P f
    exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => by simp [hpf x hx]
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn 0 P f
    exact degreeOn_le_of_mem_lowDegree hp fun x hx =>
      sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using hpf x hx))

theorem approxDegreeOn_le_degreeOn (ε : ℝ≥0) (P : Set (BitString n)) (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ degreeOn P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn P f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => by simp [hpf x hx]

theorem approxDegreeOn_mono_domain (hPQ : P ⊆ Q) :
    approxDegreeOn ε P f ≤ approxDegreeOn ε Q f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε Q f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => hpf x (hPQ hx)

theorem degreeOn_mono_domain (hPQ : P ⊆ Q) :
    degreeOn P f ≤ degreeOn Q f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn Q f
  exact degreeOn_le_of_mem_lowDegree hp fun x hx => hpf x (hPQ hx)

theorem approxDegreeOn_antitone_error (hεδ : ε ≤ δ) :
    approxDegreeOn δ P f ≤ approxDegreeOn ε P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => (hpf x hx).trans hεδ

theorem approxDegreeOn_univ (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegreeOn ε Set.univ f = approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    exact approxDegreeOn_le_of_mem_lowDegree hp fun x _ => hpf x
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε Set.univ f
    exact approxDegree_le_of_mem_lowDegree hp fun x => hpf x (Set.mem_univ x)

theorem degreeOn_univ (f : BooleanFunction n) :
    degreeOn Set.univ f = degree f := by
  rw [← approxDegreeOn_zero, approxDegreeOn_univ, approxDegree_zero]

theorem approxDegreeOn_le_approxDegree (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ approxDegree ε f := by
  rw [← approxDegreeOn_univ]
  exact approxDegreeOn_mono_domain (Set.subset_univ P)

theorem degreeOn_le_degree (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ degree f := by
  rw [← degreeOn_univ]
  exact degreeOn_mono_domain (Set.subset_univ P)

theorem approxDegreeOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    approxDegreeOn ε P f = approxDegreeOn ε P g := by
  refine congrArg sInf (Set.ext fun D => ?_)
  constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, fun x hx => ?_⟩
  · simpa [hfg x hx] using h x hx
  · simpa [hfg x hx] using h x hx

theorem degreeOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    degreeOn P f = degreeOn P g := by
  simp only [← approxDegreeOn_zero]
  exact approxDegreeOn_congr hfg

theorem degreeOn_le_card (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ n := by
  have h := BitString.mem_lowDegree_self (fun x : BitString n => BitString.bitVal ℝ (f x))
  rw [Fintype.card_fin] at h
  exact degreeOn_le_of_mem_lowDegree h fun _ _ => rfl

end DegreeOn

end QueryComplexity

namespace DecisionTree

open QueryComplexity

theorem degreeOn_le_complexityOn {n : ℕ} (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ complexityOn P f := by
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
  rw [← hd]
  have hle : degree t.eval ≤ t.depth :=
    (degree_le_complexity t.eval).trans (complexity_le_depth (computes_iff.mpr rfl))
  rw [degreeOn_congr (fun x hx => (ht x hx).symm)]
  exact (degreeOn_le_degree P t.eval).trans hle

theorem approxDegreeOn_le_complexityOn {n : ℕ} {ε : ℝ≥0} (P : Set (BitString n))
    (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ complexityOn P f :=
  (approxDegreeOn_le_degreeOn ε P f).trans (degreeOn_le_complexityOn P f)

end DecisionTree

namespace QueryComplexity

/-! ### Minsky–Papert symmetrization lower bounds on promise domains -/

private theorem layerAverage_sub_bitVal_le {n : ℕ} {p : BitString n → ℝ} {k : ℕ} (hk : k ≤ n)
    {b : Bool} {ε : ℝ}
    (h : ∀ x : BitString n, BitString.weight x = k → |p x - BitString.bitVal ℝ b| ≤ ε) :
    |BitString.layerAverage p k - BitString.bitVal ℝ b| ≤ ε := by
  have hne : ({x : BitString n | BitString.weight x = k} : Finset (BitString n)).Nonempty :=
    BitString.weightLayer_nonempty hk
  have hlo : BitString.bitVal ℝ b - ε ≤ BitString.layerAverage p k :=
    Finset.le_expect hne fun x hx => by
      linarith [(abs_le.mp (h x (Finset.mem_filter.mp hx).2)).1]
  have hhi : BitString.layerAverage p k ≤ BitString.bitVal ℝ b + ε :=
    Finset.expect_le hne fun x hx => by
      linarith [(abs_le.mp (h x (Finset.mem_filter.mp hx).2)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_root_Ioo_of_opposite_signs (q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : (q.eval a < 0 ∧ 0 < q.eval b) ∨ (0 < q.eval a ∧ q.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, q.IsRoot r := by
  have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc a b) := q.continuous.continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval a) (q.eval b) := ⟨ha, hb⟩
    obtain ⟨r, hrI, hr⟩ := intermediate_value_Ioo hab.le hcont hmem
    exact ⟨r, hrI, hr⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval b) (q.eval a) := ⟨hb, ha⟩
    obtain ⟨r, hrI, hr⟩ := intermediate_value_Ioo' hab.le hcont hmem
    exact ⟨r, hrI, hr⟩

/-- **Symmetric-promise degree lower bound** [MinskyPapert1969, NisanSzegedy1994]: if a Boolean
function `f` is constant on Hamming-weight layers `w 0 < w 1 < ⋯ < w r ≤ n` inside the promise
domain `P`, and alternates values between consecutive layers (`g i ≠ g (i + 1)`), then any
real polynomial approximating `f` within `ε < 1 / 2` on `P` has degree at least `r`. -/
theorem le_approxDegreeOn_of_layer_alt {n r : ℕ} {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    {P : Set (BitString n)} {f : BooleanFunction n} (w : Fin (r + 1) → ℕ)
    (hw_mono : StrictMono w) (hw_le : ∀ i, w i ≤ n)
    (hw_mem : ∀ i, ∀ x : BitString n, BitString.weight x = w i → x ∈ P)
    (g : Fin (r + 1) → Bool)
    (hval : ∀ i, ∀ x : BitString n, BitString.weight x = w i → f x = g i)
    (halt : ∀ i : Fin r, g i.castSucc ≠ g i.succ) :
    r ≤ approxDegreeOn ε P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
  obtain ⟨q, hq_deg, hq_eval⟩ := BitString.exists_natDegree_le_eval_eq_layerAverage hp
  let q' : ℝ[X] := q - Polynomial.C (1 / 2 : ℝ)
  have hgap (i : Fin (r + 1)) :
      (g i = true → 0 < q'.eval (w i : ℝ)) ∧ (g i = false → q'.eval (w i : ℝ) < 0) := by
    have havg : |BitString.layerAverage p (w i) - BitString.bitVal ℝ (g i)| ≤ ε := by
      refine layerAverage_sub_bitVal_le (hw_le i) fun x hx => ?_
      simpa [hval i x hx] using hpf x (hw_mem i x hx)
    have hqe : q'.eval (w i : ℝ) = BitString.layerAverage p (w i) - 1 / 2 := by
      simpa [q'] using congrArg (· - (1 / 2 : ℝ)) (hq_eval (w i) (by simpa using hw_le i))
    obtain ⟨hl, hu⟩ := abs_le.1 havg
    constructor <;> intro hgi
    · simp [hgi] at hl
      linarith
    · simp [hgi] at hu
      linarith
  have hq'_ne : q' ≠ 0 := by
    intro h0
    have h0eval : q'.eval (w 0 : ℝ) = 0 := by simp [h0]
    cases hg0 : g 0
    · exact ((hgap 0).2 hg0).ne h0eval
    · exact ((hgap 0).1 hg0).ne' h0eval
  have hroot (i : Fin r) : ∃ x ∈ Set.Ioo (w i.castSucc : ℝ) (w i.succ : ℝ), q'.IsRoot x := by
    refine exists_root_Ioo_of_opposite_signs q' (Nat.cast_lt.2 (hw_mono i.castSucc_lt_succ)) ?_
    cases h0 : g i.castSucc <;> cases h1 : g i.succ
    · exact absurd (h0.trans h1.symm) (halt i)
    · exact Or.inl ⟨(hgap i.castSucc).2 h0, (hgap i.succ).1 h1⟩
    · exact Or.inr ⟨(hgap i.castSucc).1 h0, (hgap i.succ).2 h1⟩
    · exact absurd (h0.trans h1.symm) (halt i)
  choose ρ hρ_mem hρ_root using hroot
  have hρ_inj : Function.Injective ρ :=
    StrictMono.injective fun i j hlt =>
      ((hρ_mem i).2.trans_le
        (Nat.cast_le.2 (hw_mono.monotone (show i.succ ≤ j.castSucc from hlt)))).trans (hρ_mem j).1
  have hcard : r ≤ q'.roots.toFinset.card := by
    have hsub : (Finset.univ : Finset (Fin r)).image ρ ⊆ q'.roots.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq'_ne).2 (hρ_root i))
    calc r = (Finset.univ : Finset (Fin r)).card := by simp
      _ = ((Finset.univ : Finset (Fin r)).image ρ).card :=
          (Finset.card_image_of_injective _ hρ_inj).symm
      _ ≤ q'.roots.toFinset.card := Finset.card_le_card hsub
  have hdeg : q'.natDegree ≤ approxDegreeOn ε P f := by
    calc q'.natDegree
        = (q - Polynomial.C (1 / 2 : ℝ)).natDegree := rfl
      _ ≤ max q.natDegree (Polynomial.C (1 / 2 : ℝ)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = q.natDegree := by simp
      _ ≤ approxDegreeOn ε P f := hq_deg
  exact hcard.trans ((q'.roots.toFinset_card_le.trans (Polynomial.card_roots' q')).trans hdeg)

theorem le_degreeOn_of_layer_alt {n r : ℕ} {P : Set (BitString n)} {f : BooleanFunction n}
    (w : Fin (r + 1) → ℕ) (hw_mono : StrictMono w) (hw_le : ∀ i, w i ≤ n)
    (hw_mem : ∀ i, ∀ x : BitString n, BitString.weight x = w i → x ∈ P)
    (g : Fin (r + 1) → Bool)
    (hval : ∀ i, ∀ x : BitString n, BitString.weight x = w i → f x = g i)
    (halt : ∀ i : Fin r, g i.castSucc ≠ g i.succ) :
    r ≤ degreeOn P f :=
  (le_approxDegreeOn_of_layer_alt (ε := 0) (by norm_num) w hw_mono hw_le hw_mem g hval halt).trans
    (approxDegreeOn_le_degreeOn 0 P f)

/-- On inputs of Hamming weight at most `m ≤ n`, `parity n` has approximate degree (for any
`ε < 1 / 2`) and exact promise degree at least `m`. -/
theorem le_approxDegreeOn_parity_weight_le {n m : ℕ} (hm : m ≤ n) {ε : ℝ≥0}
    (hε : (ε : ℝ) < 1 / 2) :
    m ≤ approxDegreeOn ε {x : BitString n | BitString.weight x ≤ m} (parity n) := by
  refine le_approxDegreeOn_of_layer_alt hε (fun i => i.val) (fun _ _ h => h)
    (fun i => (Nat.lt_succ_iff.1 i.isLt).trans hm)
    (fun i x hx => by simpa [Set.mem_ofPred_eq, hx] using Nat.lt_succ_iff.1 i.isLt)
    (fun i => decide (i.val % 2 = 1))
    (fun i x hx => by
      dsimp only [BitString.weight] at hx
      simp [parity, parityOn, hx])
    fun i => by
      simp only [ne_eq, decide_eq_decide]
      fin_index

theorem le_degreeOn_parity_weight_le {n m : ℕ} (hm : m ≤ n) :
    m ≤ degreeOn {x : BitString n | BitString.weight x ≤ m} (parity n) :=
  (le_approxDegreeOn_parity_weight_le hm (ε := 0) (by norm_num)).trans
    (approxDegreeOn_le_degreeOn 0 _ _)

/-- For the Deutsch–Jozsa promise over `2 * m` bits (`1 ≤ m`) and any `ε < 1 / 2`, the
approximate promise degree is at least `2`. -/
theorem two_le_approxDegreeOn_deutschJozsa {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0}
    (hε : (ε : ℝ) < 1 / 2) {f : BooleanFunction (2 * m)} (hf0 : f (fun _ => false) = true)
    (hf1 : f (fun _ => true) = true)
    (hfbal : ∀ x : BitString (2 * m), BitString.weight x = m → f x = false) :
    2 ≤ approxDegreeOn ε {x : BitString (2 * m) | BitString.weight x = 0 ∨
      BitString.weight x = m ∨ BitString.weight x = 2 * m} f := by
  let w : Fin 3 → ℕ := ![0, m, 2 * m]
  let g : Fin 3 → Bool := ![true, false, true]
  refine le_approxDegreeOn_of_layer_alt hε w ?_ ?_ ?_ g ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> omega
  · intro i
    fin_cases i <;> dsimp [w] <;> omega
  · intro i x hx
    fin_cases i <;> simp [w] at hx <;> simp [hx]
  · intro i x hx
    fin_cases i
    · have hx0 : x = fun _ => false := by
        funext j
        by_contra hj
        have hpos : 0 < BitString.weight x := Finset.card_pos.2 ⟨j, by simpa using hj⟩
        simp [w] at hx
        omega
      simp [g, hx0, hf0]
    · exact hfbal x (by simpa [w] using hx)
    · have hx1 : x = fun _ => true := by
        funext j
        by_contra hj
        have hw0 : 0 < BitString.weight (fun k => !x k) :=
          Finset.card_pos.2 ⟨j, by simp [hj]⟩
        have hwn := BitString.weight_not_add x
        simp only [Fintype.card_fin] at hwn
        simp [w] at hx
        omega
      simp [g, hx1, hf1]
  · intro i
    fin_cases i <;> decide

/-- For the Deutsch–Jozsa promise over `2 * m` bits (`1 ≤ m`), the exact promise degree is at
least `2`. -/
theorem two_le_degreeOn_deutschJozsa {m : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction (2 * m)} (hf0 : f (fun _ => false) = true)
    (hf1 : f (fun _ => true) = true)
    (hfbal : ∀ x : BitString (2 * m), BitString.weight x = m → f x = false) :
    2 ≤ degreeOn {x : BitString (2 * m) | BitString.weight x = 0 ∨
      BitString.weight x = m ∨ BitString.weight x = 2 * m} f :=
  (two_le_approxDegreeOn_deutschJozsa hm (ε := 0) (by norm_num) hf0 hf1 hfbal).trans
    (approxDegreeOn_le_degreeOn 0 _ _)

end QueryComplexity

end Cslib
