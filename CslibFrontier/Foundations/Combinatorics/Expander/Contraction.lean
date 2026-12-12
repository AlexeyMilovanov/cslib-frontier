/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Contraction through bounded vertex fibers

Represent the vertices of a graph by occupied slots in `W × I`, with an executable partial
inverse. Contract each fiber to its vertex in `W`, moving the slot into the edge label. Empty
slots carry self-loops. The new degree is `|I|` times the original degree, and no enumeration or
choice is used by the rotation program.

When every fiber is inhabited, contraction loses at most a factor of `|I|` in the one-sided
spectral gap. Pulling a function back to the original vertices preserves its edge energy, while
a section of the fibers compares the two variances. Laziness turns this into an absolute
spectral gap with an additional factor of two. This is the size-adjustment step needed when
a constructive expander tower supplies only selected vertex counts. Quotient/remainder indexing
also contracts `Fin m` to `Fin n` whenever
`n ≤ m ≤ k*n`. Numbering the tower's vertices and certifying uniform efficiency remain separate.

## Main definitions

* `Cslib.RotationMap.contractDart`: move the slot of a represented vertex into its edge label.
* `Cslib.RotationMap.contractRot`: the functional rotation program.
* `Cslib.RotationMap.contract`: contraction with self-loops in unoccupied slots.
* `Cslib.RotationMap.finSlotEncode`, `Cslib.RotationMap.finSlotDecode`: executable indexing.
* `Cslib.RotationMap.contractFin`: contraction of an indexed graph using those maps.

## Main results

* `Cslib.RotationMap.card_interedges_le_contract`: original crossing darts survive contraction.
* `Cslib.RotationMap.sum_edgeCost_contract`: contraction preserves sums of zero-diagonal edge
  costs, including squared distances.
* `Cslib.RotationMap.le_card_interedges_compl_contract`: inhabited fibers retain edge expansion.
* `Cslib.RotationMap.secondEigenvalue_contract_le`: inhabited fibers lose at most the slot
  count in the one-sided spectral gap.
* `Cslib.RotationMap.spectralExpansion_contract_lazy_le`: laziness gives a spectral gap with
  loss depending only on the number of slots.
* `Cslib.RotationMap.spectralExpansion_contractFin_lazy_le`: the indexed specialization.

The direct contraction comparison is an original library argument. Its normalization uses the
existing Rayleigh characterization of the second eigenvalue and the lazy-walk bound.
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V W I D : Type*}

/-- Move the slot of a represented vertex into its edge label. -/
def contractDart (encode : V → W × I) (p : V × D) : W × (I × D) :=
  let target := encode p.1
  (target.1, (target.2, p.2))

/-- Decode an occupied slot, rotate there, and encode the result; unused slots are self-loops. -/
def contractRot (encode : V → W × I) (decode : W × I → Option V)
    (rotate : V × D → V × D) : W × (I × D) → W × (I × D) :=
  Function.uncurry fun w s =>
    (decode (w, s.1)).elim (w, s) fun v => contractDart encode (rotate (v, s.2))

variable (encode : V → W × I) (decode : W × I → Option V)
  (h : Function.IsPartialInv encode decode)

include h in
/-- An occupied dart executes the original rotation and retains both return labels. -/
theorem contractRot_contractDart (rotate : V × D → V × D) (p : V × D) :
    contractRot encode decode rotate (contractDart encode p) =
      contractDart encode (rotate p) := by
  simp [contractRot, contractDart, h.eq]

/-- Contract the occupied slots over each vertex, completing the degree with self-loops. -/
@[reducible]
def contract (G : RotationMap V D) : RotationMap W (I × D) where
  rot := contractRot encode decode G.rot
  rot_involutive := by
    rintro ⟨w, i, d⟩
    cases hd : decode (w, i) with
    | none => simp [contractRot, hd]
    | some v =>
      have he := (h v (w, i)).mp hd
      have hp : (w, (i, d)) = contractDart encode (v, d) := by
        simp [contractDart, he]
      rw [hp, contractRot_contractDart _ _ h, contractRot_contractDart _ _ h, G.rot_rot]

variable (G : RotationMap V D)

/-- The rotation map of `contract encode decode h G` decodes the slot, rotates in `G`, and
re-encodes the resulting vertex, leaving an unoccupied slot as a self-loop. -/
theorem rot_contract (w : W) (i : I) (d : D) :
    (contract encode decode h G).rot (w, (i, d)) =
      (decode (w, i)).elim (w, (i, d)) fun v => contractDart encode (G.rot (v, d)) :=
  rfl

include h in
/-- On an occupied slot `contractDart encode p`, the rotation map of `contract encode decode h G`
rotates `p` in `G` and re-encodes the resulting dart. -/
@[simp]
theorem rot_contract_contractDart (p : V × D) :
    (contract encode decode h G).rot (contractDart encode p) = contractDart encode (G.rot p) :=
  contractRot_contractDart encode decode h G.rot p

/-- The neighbor of an occupied slot is the image of its original neighbor. -/
theorem neighbor_contract (v : V) (d : D) :
    (contract encode decode h G).neighbor (encode v).1 ((encode v).2, d) =
      (encode (G.neighbor v d)).1 :=
  congrArg Prod.fst (rot_contract_contractDart encode decode h G (v, d))

include h in
/-- Distinct original darts remain distinct after moving the slot into the label. -/
theorem contractDart_injective : Function.Injective (contractDart (D := D) encode) := by
  rintro ⟨v, d⟩ ⟨v', d'⟩ he
  exact Prod.ext (h.injective (Prod.ext (congrArg (fun p : W × (I × D) => p.1) he)
    (congrArg (fun p : W × (I × D) => p.2.1) he))) (congrArg (fun p => p.2.2) he)

/-- Contraction preserves the sum of every edge cost that vanishes on the diagonal. Occupied
darts carry their original cost, and unused slots contribute only zero-cost loops. -/
theorem sum_edgeCost_contract [Fintype V] [Fintype W] [Fintype I] [Fintype D]
    {M : Type*} [AddCommMonoid M] (cost : W → W → M) (hcost : ∀ w, cost w w = 0) :
    (∑ p : W × (I × D), cost p.1 ((contract encode decode h G).rot p).1) =
      ∑ p : V × D, cost (encode p.1).1 (encode (G.rot p).1).1 := by
  classical
  let i : V × D ↪ W × (I × D) :=
    ⟨contractDart encode, contractDart_injective encode decode h⟩
  let F (p : W × (I × D)) := cost p.1 ((contract encode decode h G).rot p).1
  calc
    _ = ∑ p ∈ univ.map i, F p := by
      symm
      apply sum_subset (subset_univ _)
      rintro ⟨w, slot, d⟩ _ hp
      have hd : decode (w, slot) = none := by
        cases hd : decode (w, slot) with
        | none => rfl
        | some v =>
          have he : encode v = (w, slot) := (h _ _).mp hd
          exact (hp (mem_map.mpr ⟨(v, d), mem_univ _, by
            simp [i, contractDart, he]⟩)).elim
      change cost w ((contract encode decode h G).rot (w, (slot, d))).1 = 0
      rw [rot_contract, hd]
      exact hcost w
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro p _
      change cost (encode p.1).1
        ((contract encode decode h G).rot (contractDart encode p)).1 = _
      rw [rot_contract_contractDart]
      rfl

variable [Fintype V] [Fintype I] [Fintype D] [DecidableEq V] [DecidableEq W]

/-- Every original edge crossing between lifted sets gives a distinct edge of the contraction.
The inequality also permits loops arising from unused slots when the two sets overlap. -/
theorem card_interedges_le_contract (S T : Finset W) :
    #(G.interedges {v | (encode v).1 ∈ S} {v | (encode v).1 ∈ T}) ≤
      #((contract encode decode h G).interedges S T) := by
  apply card_le_card_of_injOn (contractDart encode)
  · intro p hp
    simp only [mem_coe, mem_interedges, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, by simpa only [contractDart, neighbor_contract] using hp.2⟩
  · exact (contractDart_injective encode decode h).injOn

variable [Fintype W]

omit [DecidableEq V] in
/-- If each new vertex has an original representative, contraction retains the original
unnormalized edge-expansion lower bound. -/
theorem le_card_interedges_compl_contract
    (hcover : Function.Surjective (fun v => (encode v).1)) {S : Finset W}
    (hS : 2 * #S ≤ Fintype.card W) :
    (1 - G.spectralExpansion) * Fintype.card D * #S / 2 ≤
      #((contract encode decode h G).interedges S Sᶜ) := by
  classical
  have hcard (T : Finset W) : #T ≤ #{v | (encode v).1 ∈ T} := by
    apply card_le_card_of_surjOn (fun v => (encode v).1)
    intro w hw
    obtain ⟨v, hv⟩ := hcover w
    exact ⟨v, by simpa only [mem_coe, mem_filter, mem_univ, true_and, hv] using hw, hv⟩
  let A : Finset V := {v | (encode v).1 ∈ S}
  have hAc : Aᶜ = ({v | (encode v).1 ∈ Sᶜ} : Finset V) := by ext; simp [A]
  have hcross := card_interedges_le_contract encode decode h G S Sᶜ
  rw [← hAc] at hcross
  have hgap : 0 ≤ 1 - G.spectralExpansion := sub_nonneg.mpr G.spectralExpansion_le_one
  refine le_trans (b := (#(G.interedges A Aᶜ) : ℝ)) ?_ (Nat.cast_le.mpr hcross)
  by_cases hA : 2 * #A ≤ Fintype.card V
  · refine le_trans ?_ (G.le_card_interedges_compl_of_two_mul_card_le hA)
    gcongr
    exact_mod_cast hcard S
  · have hA' : 2 * #Aᶜ ≤ Fintype.card V := by
      have := card_add_card_compl A
      lia
    have hSS : #S ≤ #Sᶜ := by
      have := card_add_card_compl S
      lia
    have hc : #S ≤ #Aᶜ := by rw [hAc]; exact hSS.trans (hcard Sᶜ)
    rw [G.card_interedges_comm A Aᶜ]
    refine le_trans ?_
      (compl_compl A ▸ G.le_card_interedges_compl_of_two_mul_card_le hA')
    gcongr

omit [DecidableEq V] [DecidableEq W] in
/-- Contracting inhabited fibers with at most `|I|` slots loses at most a factor of `|I|`
in the one-sided spectral gap. No balance condition on the fiber sizes is needed. -/
theorem secondEigenvalue_contract_le [Nontrivial W] [Nonempty D]
    (hcover : Function.Surjective (fun v => (encode v).1)) :
    (contract encode decode h G).secondEigenvalue ≤
      1 - (1 - G.secondEigenvalue) / Fintype.card I := by
  classical
  let U := contract encode decode h G
  refine U.secondEigenvalue_le_iff.2 fun f hf => ?_
  let s := Function.surjInv hcover
  have hs (w : W) : (encode (s w)).1 = w := Function.surjInv_eq hcover w
  have : Nonempty V := ⟨s (Classical.choice (inferInstance : Nonempty W))⟩
  have : Nonempty I := ⟨(encode (Classical.choice ‹Nonempty V›)).2⟩
  let g (v : V) := f (encode v).1
  let c := 𝔼 v, g v
  let u (v : V) := g v - c
  have hu : 𝔼 v, u v = 0 := by simp [u, c, expect_sub_distrib]
  have section_le : (∑ w, (f w - c) ^ 2) ≤ ∑ v, u v ^ 2 := by
    refine sum_le_sum_of_injOn s (Function.injective_surjInv hcover).injOn
      (fun _ _ => mem_univ _) (fun _ _ => ?_) (fun _ _ _ => sq_nonneg _)
    simp only [u, g, hs, le_refl]
  have shift : (𝔼 w, (f w - c) ^ 2) = (𝔼 w, f w ^ 2) + c ^ 2 := by
    simp only [sub_sq, expect_sub_distrib, expect_add_distrib, ← mul_expect, ← expect_mul,
      hf, Fintype.expect_const]
    ring
  let n := (Fintype.card V : ℝ)
  let m := (Fintype.card W : ℝ)
  let q := (Fintype.card I : ℝ)
  let d := (Fintype.card D : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Fintype.card_mul_expect, ← Fintype.card_mul_expect, shift] at section_le
  have variance_le : m * (𝔼 w, f w ^ 2) ≤ n * (𝔼 v, u v ^ 2) := by
    change m * ((𝔼 w, f w ^ 2) + c ^ 2) ≤ n * (𝔼 v, u v ^ 2) at section_le
    nlinarith only [section_le, mul_nonneg hm.le (sq_nonneg c)]
  have energy_eq :
      m * q * ((𝔼 w, f w ^ 2) - 𝔼 w, f w * U.walk f w) =
        n * ((𝔼 v, u v ^ 2) - 𝔼 v, u v * G.walk u v) := by
    have he : (∑ p : W × (I × D), (f p.1 - f (U.rot p).1) ^ 2) =
        ∑ p : V × D, (u p.1 - u (G.rot p).1) ^ 2 := by
      calc
        _ = ∑ p : V × D,
            (f (encode p.1).1 - f (encode (G.rot p).1).1) ^ 2 :=
          sum_edgeCost_contract encode decode h G (fun w w' => (f w - f w') ^ 2)
            (by intro w; simp)
        _ = _ := by
          apply sum_congr rfl
          intro p _
          dsimp [u, g]
          ring
    rw [← Fintype.card_mul_expect, ← Fintype.card_mul_expect] at he
    simp only [Fintype.card_prod, Nat.cast_mul] at he
    rw [Fintype.expect_prod_type (fun p : W × (I × D) =>
      (f p.1 - f (U.rot p).1) ^ 2), Fintype.expect_prod_type (fun p : V × D =>
      (u p.1 - u (G.rot p).1) ^ 2)] at he
    change m * (q * d) * (𝔼 w, 𝔼 a, (f w - f (U.neighbor w a)) ^ 2) =
      n * d * (𝔼 v, 𝔼 a, (u v - u (G.neighbor v a)) ^ 2) at he
    rw [U.expect_expect_sub_sq_neighbor f, G.expect_expect_sub_sq_neighbor u] at he
    apply mul_right_cancel₀ (show (2 : ℝ) * d ≠ 0 by positivity)
    nlinarith only [he]
  have gap_nonneg : 0 ≤ 1 - G.secondEigenvalue := sub_nonneg.mpr G.secondEigenvalue_le_one
  have hv := mul_le_mul_of_nonneg_left variance_le gap_nonneg
  have hg := mul_le_mul_of_nonneg_left (G.expect_mul_walk_le_secondEigenvalue_mul hu)
    (Nat.cast_nonneg (Fintype.card V) : 0 ≤ n)
  have bound : (1 - G.secondEigenvalue) * (𝔼 w, f w ^ 2) ≤
      q * ((𝔼 w, f w ^ 2) - 𝔼 w, f w * U.walk f w) := by
    apply (mul_le_mul_iff_right₀ hm).mp
    nlinarith only [hv, hg, energy_eq]
  change _ ≤ (1 - (1 - G.secondEigenvalue) / q) * _
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  rw [mul_comm q] at bound
  have := (div_le_iff₀ hq).mpr bound
  linarith

omit [DecidableEq V] [DecidableEq W] in
/-- Contracting inhabited fibers with at most `|I|` slots and then making the walk lazy gives
spectral expansion at most `1 - (1 - λ(G)) / (2 |I|)`. -/
theorem spectralExpansion_contract_lazy_le [Nontrivial W] [Nonempty D]
    (hcover : Function.Surjective (fun v => (encode v).1)) :
    (contract encode decode h G).lazy.spectralExpansion ≤
      1 - (1 - G.spectralExpansion) / (2 * Fintype.card I) := by
  obtain ⟨v, _⟩ := hcover (Classical.choice (inferInstance : Nonempty W))
  have : Nonempty I := ⟨(encode v).2⟩
  have hbound := secondEigenvalue_contract_le encode decode h G hcover
  have hgap := G.secondEigenvalue_le_spectralExpansion
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlazy :=
    (contract encode decode h G).spectralExpansion_lazy_le_one_add_secondEigenvalue_div_two
  have hcompare := div_le_div_of_nonneg_right (sub_le_sub_left hgap 1) hI.le
  rw [show (2 : ℝ) * Fintype.card I = Fintype.card I * 2 by ring, ← div_div]
  linarith

section FiniteIndices

variable {m n k : ℕ}

/-- Place consecutive indices in columns of height `n`, using at most `k` slots per vertex. -/
def finSlotEncode (hcap : m ≤ k * n) (v : Fin m) : Fin n × Fin k :=
  ((Fin.castLE hcap v).modNat, (Fin.castLE hcap v).divNat)

/-- Decode a column and slot, rejecting unused slots beyond the original vertex count. -/
def finSlotDecode (p : Fin n × Fin k) : Option (Fin m) :=
  if hp : (finProdFinEquiv (p.2, p.1)).val < m then
    some ⟨(finProdFinEquiv (p.2, p.1)).val, hp⟩
  else none

/-- Quotient/remainder indexing and a checked multiply/add are partial inverses. -/
theorem isPartialInv_finSlots (hcap : m ≤ k * n) :
    Function.IsPartialInv (finSlotEncode hcap) (finSlotDecode (m := m)) := fun v p => by
  refine ⟨fun hdecode => ?_, fun hencode => ?_⟩
  · unfold finSlotDecode at hdecode
    split_ifs at hdecode with hp
    have he : Fin.castLE hcap v = finProdFinEquiv (p.2, p.1) :=
      Fin.ext (congrArg Fin.val (Option.some.inj hdecode)).symm
    change Prod.swap (finProdFinEquiv.symm (Fin.castLE hcap v)) = p
    rw [he, Equiv.symm_apply_apply]; rfl
  · have he : Fin.castLE hcap v = finProdFinEquiv (p.2, p.1) :=
      finProdFinEquiv.symm.injective <| (congrArg Prod.swap hencode).trans
        (Equiv.symm_apply_apply _ _).symm
    have hp : (finProdFinEquiv (p.2, p.1)).val < m := he ▸ v.isLt
    simp only [finSlotDecode, hp, dite_true]
    exact congrArg some (Fin.ext (congrArg (fun j : Fin (k * n) => j.val) he.symm))

/-- If there are at least `n` original vertices, every new vertex has a representative. -/
theorem finSlotEncode_fst_surjective (hcap : m ≤ k * n) (hsize : n ≤ m) :
    Function.Surjective (fun v => (finSlotEncode hcap v).1) := fun w =>
  ⟨⟨w.val, w.isLt.trans_le hsize⟩, Fin.ext (Nat.mod_eq_of_lt w.isLt)⟩

/-- Contract an indexed graph from `m` vertices to `n` vertices, using `k` slots per vertex. -/
def contractFin (G : RotationMap (Fin m) D) (hcap : m ≤ k * n) :
    RotationMap (Fin n) (Fin k × D) :=
  contract (finSlotEncode hcap) finSlotDecode (isPartialInv_finSlots hcap) G

/-- An indexed graph with `n ≤ m ≤ k*n` contracts to `n ≥ 2` vertices. After adding laziness,
the gap bound depends on `k`, not on `m` or `n`, and is positive when the original gap is. -/
theorem spectralExpansion_contractFin_lazy_le [Nonempty D] (G : RotationMap (Fin m) D)
    (hcap : m ≤ k * n) (hsize : n ≤ m) (hn : 2 ≤ n) :
    (G.contractFin hcap).lazy.spectralExpansion ≤
      1 - (1 - G.spectralExpansion) / (2 * k) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  simpa only [contractFin, Fintype.card_fin] using
    spectralExpansion_contract_lazy_le (finSlotEncode hcap) finSlotDecode
      (isPartialInv_finSlots hcap) G (finSlotEncode_fst_surjective hcap hsize)

end FiniteIndices

end Cslib.RotationMap
