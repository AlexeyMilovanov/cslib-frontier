/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FuzzyVOLEPSI.Soundness

import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: the sender's decoded query table

**This is not receiver privacy.** In the cell-tagged VOLE-OPRF fuzzy matching construction
`Cslib.Crypto.Protocols.FuzzyVOLEPSI.execDist` (after [vanBaarsenPu2025]), the sender receives the
second-layer stores `Q_{k, j}` of every receiver query. This module proves a step toward receiver
privacy: when the sender's points lie in distinct grid cells (`Function.Injective (fun a ↦ gridCell
δ (X a))`, in particular under `IsSeparated δ X` via `gridCell_injective_of_separated`) and no
sender point is a cell-aligned match for query `k` (`∀ a, (a, k) ∉ cellMatches δ X Y G`), the table
of the sender's decodings of `Q_{k, j}` at its own OPRF keys (`senderQueryView`) is close to
uniform, in the ideal-VOLE hybrid with a polynomial second layer. The sender's full view also
contains the stores themselves, which encode one share at `2 * δ + 1` hidden keys and are not
uniform; simulating that view is open.

The argument conditions on a round-1 sample without OPRF-key collisions. Then in every coordinate
at most one sender point (the unique one in cell `G k`, if any) hits a receiver key, and the other
decodings are jointly uniform by joint slack (`Cslib.Crypto.OKVS.vandermondeOKVS_rowsOutsideSpan`).
Some coordinate has no hit at all, because no sender point in cell `G k` lies within `δ` of `Y k`,
so the additive shares hide the hit coordinates' values.

These are original analyses of a construction after [vanBaarsenPu2025], not statements of the
paper's theorems.

## Scope

Tracked under `#14000`:

* **Not receiver privacy:** `dist_senderQueryView_uniform_le` bounds only the sender's decoded
  table `senderQueryView` at its own OPRF keys; simulating the sender's full view (which includes
  the second-layer stores `Q_{k, j}` themselves) remains open.
* **Ideal-VOLE hybrid and polynomial second layer:** `execDist` draws correlations from
  `voleIdealDist`, and the theorem specializes `O_Q` to `vandermondeOKVS F mQ` with
  `2 * δ + 1 + nX ≤ mQ` slots.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.senderQueryView`: the sender's decoded table of a query.

## Main results

* `dist_senderQueryView_uniform_le`: the decoded table is within
  `d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of uniform.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-- The sender's decoded table of query `k`: its decoding of `Q_{k, j}` at its own OPRF key of
every point `X a`. This is only part of the sender's view, which also contains the stores. -/
@[expose] def senderQueryView {R : Type} [CommRing R] {d mP mQ nX nY : ℕ}
    (O_P : LinearOKVS (CellKey d) R mP) (O_Q : LinearOKVS R R mQ) (δ : ℕ)
    (e : FuzzyVOLEExec R d mP mQ nY) (X : Fin nX → Fin d → ℤ) (k : Fin nY) :
    Fin d → Fin nX → R :=
  fun j a ↦ O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) (X a) j)

section QueryView

variable {F : Type} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}

/-- Encoding a uniform constant at distinct keys `r` of the polynomial OKVS and decoding at
distinct keys `xs`, at most one of which is among the `r`, gives jointly uniform decodings. -/
private theorem bind_encodeDist_const_decode_eq_uniform {N : ℕ} {r : Fin N → F}
    (hr : Function.Injective r) {xs : Fin nX → F} (hxs : Function.Injective xs)
    (hsub : ∀ a b i i', xs a = r i → xs b = r i' → a = b) (hm : N + nX ≤ mQ) :
    (PMF.uniformOfFintype F).bind (fun t ↦
      (encodeDist ((vandermondeOKVS F mQ).rowMatrix r)
        (rightInvOrZero ((vandermondeOKVS F mQ).rowMatrix r)) fun _ ↦ t).map
          fun Q a ↦ (vandermondeOKVS F mQ).decode Q (xs a)) =
      PMF.uniformOfFintype (Fin nX → F) := by
  by_cases hhit : ∃ a i, xs a = r i
  · obtain ⟨a₀, i₀, h₀⟩ := hhit
    exact bind_encodeDist_const_decode_pi_eq_uniform _ r
      (mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hr (by omega))) h₀
      (vandermondeOKVS_rowsOutsideSpan ((Nat.add_le_add_left (Fintype.card_subtype_le _) N).trans
        (by simpa using hm)) (fun a b h ↦ Subtype.ext (hxs h))
        fun a ⟨i, hi⟩ ↦ a.property (hsub _ _ _ _ hi.symm h₀))
  · drop_uniform with t
    exact encodeDist_decode_pi_eq_uniform _ r _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxs fun a ⟨i, hi⟩ ↦ hhit ⟨a, i, hi.symm⟩)

/-- If coordinate `jStar` of the shares does not matter, sharing behaves like independent uniform
values in every coordinate. -/
private theorem bind_sampleAdditiveShares_pi [NeZero d] {β : Fin d → Type} [∀ j, Finite (β j)]
    (target : F) (K : ∀ j, F → PMF (β j)) (jStar : Fin d) (hK : ∀ t t', K jStar t = K jStar t') :
    (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind
        (fun s ↦ PMF.pi fun j ↦ K j (s j)) =
      PMF.pi fun j ↦ (PMF.uniformOfFintype F).bind (K j) := by
  classical
  let e : ((Finset.univ.erase jStar) → F) × F ≃ (Fin d → F) :=
    { toFun := fun p ↦ ProbComp.completeSharesErase jStar p.2 p.1
      invFun := fun s ↦ ((Finset.univ.erase jStar).restrict s, ∑ j, s j)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun s ↦ ProbComp.completeSharesErase_restrict_erase jStar rfl }
  have hT (sub : (Finset.univ.erase jStar) → F) (t : F) :
      (PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
        PMF.pi fun j ↦ K j (e (sub, t) j) := by
    congr 1
    funext j
    by_cases hj : j = jStar
    · subst hj
      exact hK _ _
    · simp [e, ProbComp.completeSharesErase, hj]
  have h1 : (fun sub ↦ PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
      fun sub ↦ (PMF.uniformOfFintype F).bind fun t ↦ PMF.pi fun j ↦ K j (e (sub, t) j) :=
    funext fun sub ↦ by simp only [← hT sub, PMF.bind_const]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jStar, PMF.bind_map,
    Function.comp_def, h1, PMF.pi_bind, PMF.pi_uniformOfFintype]
  relabel_uniform e

variable {O_P : LinearOKVS (CellKey d) F mP} {H : CellKey d → F} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → F}

/-- The single-coordinate collision-free event for query `(y, g)` at coordinate `j`: the
receiver's keys are distinct, the sender's keys are distinct, and a sender key equals a receiver
key only when the underlying cell keys are equal. -/
private def GoodCoord (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F) (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (y g : Fin d → ℤ) (j : Fin d)
    (P : Fin mP → F) (c : VOLECorrelation F mP) : Prop :=
  Function.Injective (receiverOPRFKeys O_P H δ c P g (y j)) ∧
  Function.Injective (fun a ↦ senderOPRFKey O_P δ c (X a) j) ∧
  ∀ a i, receiverOPRFKeys O_P H δ c P g (y j) i = senderOPRFKey O_P δ c (X a) j →
    cellKey δ (X a) j = ⟨g, coordWindow δ (y j) i⟩

/-- If the sender's points lie in distinct grid cells and none in cell `g` lies within `δ` of `y`,
some coordinate has no sender cell key among the receiver's window keys. -/
private theorem exists_coord_no_hit [NeZero d] {y g : Fin d → ℤ}
    (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) :
    ∃ j, ∀ a i, cellKey δ (X a) j ≠ ⟨g, coordWindow δ (y j) i⟩ := by
  by_cases hcell : ∃ a₀, gridCell δ (X a₀) = g
  · obtain ⟨a₀, ha₀⟩ := hcell
    obtain ⟨j, hj⟩ := not_forall.1 (mt distLinf_le_iff.2 (not_le.2 (hno a₀ ha₀)))
    refine ⟨j, fun a i hi ↦ ?_⟩
    obtain rfl : a = a₀ := hinj ((congrArg CellKey.cell hi).trans ha₀.symm)
    exact hj ((exists_coordWindow_eq_iff δ (y j) (X a j)).1 ⟨i, (congrArg CellKey.coord hi).symm⟩)
  · exact ⟨0, fun a _ hi ↦ hcell ⟨a, congrArg CellKey.cell hi⟩⟩

/-- On a collision-free round-1 sample, round 2 makes the sender's decoded table exactly
uniform. -/
private theorem queryDist_map_view_eq_uniform [NeZero d] (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) {y g : Fin d → ℤ}
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) (target : F)
    {pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)}
    (hgood : ∀ j, GoodCoord O_P H δ X y g j (pc.1 j) (pc.2 j)) :
    (queryDist O_P H (vandermondeOKVS F mQ) δ y g target pc.1 pc.2).map (fun sq j a ↦
        (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  set O := vandermondeOKVS F mQ
  let K (j : Fin d) (t : F) : PMF (Fin nX → F) :=
    (encodeDist (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j)))
      (rightInvOrZero (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j))))
      fun _ ↦ t).map fun Q a ↦ O.decode Q (senderOPRFKey O_P δ (pc.2 j) (X a) j)
  have hq : (queryDist O_P H O δ y g target pc.1 pc.2).map (fun sq j a ↦
      O.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind fun s ↦
        PMF.pi fun j ↦ K j (s j) := by
    rw [queryDist, PMF.map_bind]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [PMF.map_comp, PMF.pi_map]
    rfl
  obtain ⟨jStar, hjStar⟩ := exists_coord_no_hit (g := g) hinj hno
  obtain ⟨_, hxsStar, hcrossStar⟩ := hgood jStar
  have hmiss (t : F) : K jStar t = PMF.uniformOfFintype (Fin nX → F) :=
    encodeDist_decode_pi_eq_uniform O _ _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxsStar fun a ⟨i, hi⟩ ↦ hjStar a i (hcrossStar a i hi))
  rw [hq, bind_sampleAdditiveShares_pi target K jStar fun t t' ↦ (hmiss t).trans (hmiss t').symm]
  refine (congrArg PMF.pi (funext fun j ↦ ?_)).trans PMF.pi_uniformOfFintype
  obtain ⟨hr, hxs, hcross⟩ := hgood j
  refine bind_encodeDist_const_decode_eq_uniform hr hxs (fun a b i i' ha hb ↦ ?_) hm
  exact hinj ((congrArg CellKey.cell (hcross a i ha.symm)).trans
    (congrArg CellKey.cell (hcross b i' hb.symm)).symm)

/-- Over round 1, coordinate `j` has an OPRF-key collision for query `k` with probability at most
`((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|`. -/
private theorem round1_not_goodCoord_le (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hOP : ActiveRowsInjective O_P δ X Y G) (k : Fin nY) (j : Fin d) :
    (round1Dist O_P H δ X).toOuterMeasure
        {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)} ≤
      (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  refine toOuterMeasure_round1Dist_le j
    (E := fun P c ↦ ¬ GoodCoord O_P H δ X (Y k) (G k) j P c) fun P ↦ ?_
  set S := Set.range (senderCellKeys δ X j) ∪
    Set.range fun p : Fin nY × Fin (2 * δ + 1) ↦ ⟨G p.1, coordWindow δ (Y p.1 j) p.2⟩
  have hkey {k₁ k₂} (h₁ : k₁ ∈ S) (h₂ : k₂ ∈ S) (hne : k₁ ≠ k₂) : O_P.row k₁ ≠ O_P.row k₂ :=
    fun heq ↦ hne (hOP j h₁ h₂ heq)
  let r (c : VOLECorrelation F mP) := receiverOPRFKeys O_P H δ c P (G k) (Y k j)
  let xs (c : VOLECorrelation F mP) (a : Fin nX) := senderOPRFKey O_P δ c (X a) j
  let E₁ := {c | ∃ i ∈ Finset.univ, ∃ i' ∈ Finset.univ, i ≠ i' ∧ r c i = r c i'}
  let E₂ := {c | ∃ a ∈ Finset.univ, ∃ b ∈ Finset.univ, a ≠ b ∧ xs c a = xs c b}
  let E₃ := ⋃ p : Fin nX × Fin (2 * δ + 1),
    {c | cellKey δ (X p.1) j ≠ ⟨G k, coordWindow δ (Y k j) p.2⟩ ∧ r c p.2 = xs c p.1}
  have hsub : {c | ¬ GoodCoord O_P H δ X (Y k) (G k) j P c} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro c hc
    simp only [GoodCoord, Set.mem_ofPred_eq, not_and_or, Function.not_injective_iff,
      not_forall, exists_prop] at hc
    rcases hc with ⟨i, i', h, hne⟩ | ⟨a, b, h, hne⟩ | ⟨a, i, h, hne⟩
    · exact Or.inl (Or.inl ⟨i, Finset.mem_univ _, i', Finset.mem_univ _, hne, h⟩)
    · exact Or.inl (Or.inr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hne, h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(a, i), hne, h⟩)
  have h₁ : (voleIdealDist F mP).toOuterMeasure E₁ ≤
      ((2 * δ + 1).choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    (PMF.toOuterMeasure_exists_pair_le _ Finset.univ (fun c i i' ↦ r c i = r c i')
      (fun _ _ _ h ↦ h.symm) fun i _ i' _ hne ↦
        (voleIdealDist_senderOPRF_eq_senderOPRF_prob O_P H (hkey (Or.inr ⟨(k, i), rfl⟩)
          (Or.inr ⟨(k, i'), rfl⟩) fun h ↦ hne (Fin.ext (by
            have := congrArg CellKey.coord h
            simp only [coordWindow] at this
            omega)))).le).trans_eq (by simp)
  have h₂ : (voleIdealDist F mP).toOuterMeasure E₂ ≤
      (nX.choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    (PMF.toOuterMeasure_exists_pair_le _ Finset.univ (fun c a b ↦ xs c a = xs c b)
      (fun _ _ _ h ↦ h.symm) fun a _ b _ hne ↦
        (voleIdealDist_receiverOPRF_eq_receiverOPRF_prob O_P (hkey (Or.inl ⟨a, rfl⟩)
          (Or.inl ⟨b, rfl⟩) fun h ↦
            hne (hinj (congrArg CellKey.cell h)))).le).trans_eq
      (by simp)
  have h₃ : (voleIdealDist F mP).toOuterMeasure E₃ ≤
      ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (Fintype.card F : ℝ≥0∞)⁻¹) fun p _ ↦ ?_).trans_eq
        (by simp))
    by_cases hk : cellKey δ (X p.1) j = ⟨G k, coordWindow δ (Y k j) p.2⟩
    · simp [hk]
    exact ((voleIdealDist F mP).toOuterMeasure.mono fun _ ↦ And.right).trans_eq
      (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O_P H
        (Or.inr (hkey (Or.inr ⟨(k, p.2), rfl⟩) (Or.inl ⟨p.1, rfl⟩) (Ne.symm hk))))
  calc _ ≤ (voleIdealDist F mP).toOuterMeasure (E₁ ∪ E₂ ∪ E₃) :=
        (voleIdealDist F mP).toOuterMeasure.mono hsub
    _ ≤ _ := (MeasureTheory.measure_union_le _ _).trans
        (add_le_add_left (MeasureTheory.measure_union_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by simp only [div_eq_mul_inv, Nat.cast_add, add_mul]

/-- **Not receiver privacy.** A step toward it, in the ideal-VOLE hybrid with a polynomial second
layer of `mQ ≥ 2 * δ + 1 + nX` slots: if the sender's points lie in distinct grid cells (for
instance from `IsSeparated δ X` via `gridCell_injective_of_separated`), the first-layer rows
separate the active keys, and no sender point is a cell-aligned match for query `k`, then the
sender's decoded table of query `k` (`senderQueryView`) is within
`d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of uniform. The sender's full
view also contains the stores `Q_{k, j}`; simulating it is open. -/
theorem dist_senderQueryView_uniform_le (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) (hOP : ActiveRowsInjective O_P δ X Y G)
    {k : Fin nY} (hno : ∀ a, (a, k) ∉ cellMatches δ X Y G) :
    dist ((execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map fun e ↦
        senderQueryView O_P (vandermondeOKVS F mQ) δ e X k)
        (PMF.uniformOfFintype (Fin d → Fin nX → F)) ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) /
        Fintype.card F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [PMF.eq_of_subsingleton _ (PMF.uniformOfFintype _)]
  have : NeZero d := ⟨hd.ne'⟩
  let good : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
    {pc | ∀ j, GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)}
  have hbad : ((round1Dist O_P H δ X).toOuterMeasure goodᶜ).toReal ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) /
        Fintype.card F) := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul _ Finset.univ
      (fun j ↦ {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)})
      (c := (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) / Fintype.card F)
      (fun pc hpc ↦ ?_) fun j _ ↦ ?_).trans_eq (by simp)
    · simpa [good] using hpc
    · ennreal_to_real using round1_not_goodCoord_le (H := H) hinj hOP k j
  have hmap : (execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map (fun e ↦
      senderQueryView O_P (vandermondeOKVS F mQ) δ e X k) =
      (round1Dist O_P H δ X).bind fun pc ↦
        (queryDist O_P H (vandermondeOKVS F mQ) δ (Y k) (G k) (targets k) pc.1 pc.2).map
          fun sq j a ↦
            (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j) :=
    execDist_map_query k fun pc sq j a ↦
      (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)
  rw [hmap, ← PMF.bind_const (round1Dist O_P H δ X) (PMF.uniformOfFintype (Fin d → Fin nX → F))]
  refine (PMF.dist_bind_le_of_compl_le _ _ _ good le_rfl hbad fun pc hpc _ ↦ ?_).trans_eq
    (add_zero _)
  have hno' : ∀ a, gridCell δ (X a) = G k → δ < distLinf (X a) (Y k) := fun a hcell ↦
    lt_of_not_ge (by simpa [cellMatches, hcell] using hno a)
  rw [queryDist_map_view_eq_uniform hm hinj hno' _ hpc, dist_self]

end QueryView

/-! ### A concrete instance -/

section Witness

/-- Non-vacuity on the `ZMod 29` instance from `Soundness.lean`, with a five-slot second layer:
`d = 2`, `δ = 1` over `ZMod 29`, sender points `(0, 0), (4, 4)` in distinct grid cells, neither a
cell-aligned match for the second query `(2, 2)`, and a first-layer polynomial OKVS keyed through a
hash that separates the active keys. The bound is `2 * (3 + 1 + 6) / 29 = 20 / 29 < 1`. -/
private example :
    let h (p : CellKey 2) : ZMod 29 := ((5 * p.cell 0 + 11 * p.cell 1 + p.coord : ℤ) : ZMod 29)
    let O_P : LinearOKVS (CellKey 2) (ZMod 29) 2 := ⟨fun p j ↦ h p ^ (j : ℕ)⟩
    dist ((execDist O_P (fun p ↦ h p ^ 2) (vandermondeOKVS (ZMod 29) 5) 1 ![![0, 0], ![4, 4]]
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).map fun e ↦
          senderQueryView O_P (vandermondeOKVS (ZMod 29) 5) 1 e ![![0, 0], ![4, 4]] 1)
        (PMF.uniformOfFintype (Fin 2 → Fin 2 → ZMod 29)) ≤ 20 / 29 := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  intro h O_P
  have hOP : ActiveRowsInjective O_P 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0] := by
    intro j k₁ hk₁ k₂ hk₂ hrow
    have hh := congrFun hrow 1
    simp only [O_P, h, Fin.val_one, pow_one] at hh
    clear hrow
    rw [CellKey.ext_iff]
    revert hh
    rcases hk₁ with ⟨a, rfl⟩ | ⟨⟨k, i⟩, rfl⟩ <;> rcases hk₂ with ⟨b, rfl⟩ | ⟨⟨k', i'⟩, rfl⟩ <;>
      decide +revert
  refine (dist_senderQueryView_uniform_le (by norm_num) (fun a b hab ↦ ?_) hOP
    fun a ↦ ?_).trans_eq ?_
  · revert a b hab
    decide
  · revert a
    decide
  · rw [ZMod.card]
    norm_num [Nat.choose]

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
