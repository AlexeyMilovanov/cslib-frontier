/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Fusion.RealCertificate.TriangleDag
public import CslibFrontier.Computability.Circuit.Fusion.RealCertificate.PairCover
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Fusion.Consistency
import CslibFrontier.Computability.Circuit.Fusion.Sampling

/-!
# Collapse and Obstruction Barriers for Real-Valued Fusion and `MonRealDAG`

Re-exports `CslibFrontier.Computability.Circuit.Fusion.RealCertificate.TriangleDag` and
`CslibFrontier.Computability.Circuit.Fusion.RealCertificate.PairCover`, and formalizes the five
collapse and geometric/sampling obstruction barriers (B1–B5) showing where real-valued
approaches fail or require stronger hypotheses:

1. **Barrier B1 (`exists_monRealDAG_literals_le_two_mul_sub_one`):** non-monotone `2 * n - 1`
   antichain collapse on `AltFormula.literals x` at exponential integer weights `2 ^ (n - 1)`.
2. **Barrier B2 (`exists_conondet_monRealDAG_le_four_mul_sub_one`):** co-nondeterministic
   `4 * n - 1` collapse for monotone Boolean functions at exponential integer weights `2 ^ (n - 1)`.
3. **Barrier B3 (`exists_monRealDAG_preorder_le_sub_one`):** non-linear `[Preorder V]` `n - 1`
   collapse over `BitString n`, showing `[LinearOrder V]` in
   `CslibFrontier/Logics/Propositional/CuttingPlanes/MonotoneReal.lean` is strictly required.
4. **Barrier B4 (`exists_single_chainPair_defeats_all_exact_ultra`):** `t = 1` threshold-free
   exact semi-ultrafilter (`IsUltra ∧ IsExact`) collapse over `ℤ`.
5. **Barrier B5 (`exists_two_realTriangles_inter_not_realTriangle` and
   `trianglePair_fixedDistribution_counting_bound`):** the `2K₂` diagonal intersection obstruction
   and the `1 / (8 * n + 8)` fixed-distribution sampling transfer over any `[Preorder V]` with
   `v₀ < v₁` [Oliveira][Oliveira2018Approximation], [Razborov][Razborov1989].

## Main results

* `Cslib.Circuits.Fusion.exists_monRealDAG_literals_le_two_mul_sub_one`
* `Cslib.Circuits.Fusion.exists_conondet_monRealDAG_le_four_mul_sub_one`
* `Cslib.Circuits.Fusion.exists_monRealDAG_preorder_le_sub_one`
* `Cslib.Circuits.Fusion.exists_single_chainPair_defeats_all_exact_ultra`
* `Cslib.Circuits.Fusion.exists_two_realTriangles_inter_not_realTriangle`
* `Cslib.Circuits.Fusion.trianglePair_fixedDistribution_counting_bound`

## References

* [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, and R. Robere,
  *Stabbing Planes*][BeameEtAl2018StabbingPlanes]
* [I. C. Oliveira, *Notes on the Method of Approximations and the Emergence of the Fusion
  Method*][Oliveira2018Approximation]
* [A. A. Razborov, *On the Method of Approximations*][Razborov1989]
-/

public section

namespace Cslib.Circuits.Fusion

open Finset Cslib.Communication Cslib.Logic.PL

/-! ### Part 4: Five Collapse & Obstruction Barriers (B1–B5) -/

open CuttingPlanes

private def binValInt {n : ℕ} (x : BitString n) : ℤ :=
  ((BitString.equivFin n x : ℕ) : ℤ)

private theorem binValInt_eq_sum {n : ℕ} (x : BitString n) :
    binValInt x = ∑ i : Fin n, (2 ^ i.val : ℤ) * (x i).toInt := by
  rw [binValInt, BitString.val_equivFin_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

private theorem binValInt_add_neg :
    ∀ {n : ℕ} (x : BitString n), binValInt x + binValInt (fun i => !x i) = (2 ^ n : ℤ) - 1
  | 0, x => by
    have hx := (BitString.equivFin 0 x).isLt
    have hnx := (BitString.equivFin 0 fun i => !x i).isLt
    simp only [binValInt, pow_zero] at hx hnx ⊢
    omega
  | n + 1, x => by
    have ih := binValInt_add_neg (Fin.init x)
    have hinit : (Fin.init fun i => !x i) = fun i => !Fin.init x i := rfl
    simp only [binValInt, BitString.val_equivFin_succ, hinit, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ] at ih ⊢
    cases x (Fin.last n) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, add_zero] <;>
      omega

private theorem binValInt_injective {n : ℕ} : Function.Injective (binValInt (n := n)) :=
  fun _ _ h => (BitString.equivFin n).injective (Fin.ext (Int.ofNat.inj h))

private noncomputable def antichainGate {n : ℕ} (f : BitString n → Bool) (u v : ℤ) : ℤ :=
  let M : ℤ := (2 ^ n : ℤ) - 1
  if u + v < M then 0
  else if u + v = M then
    @ite _ (∃ x : BitString n, binValInt x = u ∧ f x = true) (Classical.propDecidable _) 1 0
  else 1

private theorem antichainGate_mono {n : ℕ} (f : BitString n → Bool) :
    ∀ ⦃u₁ u₂ v₁ v₂ : ℤ⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      antichainGate f u₁ v₁ ≤ antichainGate f u₂ v₂ := by
  intro u₁ u₂ v₁ v₂ hu hv
  unfold antichainGate
  dsimp only
  have h01 : ∀ a : ℤ, 0 ≤ @ite _ (∃ x : BitString n, binValInt x = a ∧ f x = true)
      (Classical.propDecidable _) (1 : ℤ) 0 ∧
      @ite _ (∃ x : BitString n, binValInt x = a ∧ f x = true)
        (Classical.propDecidable _) (1 : ℤ) 0 ≤ 1 := by
    intro a
    split_ifs <;> omega
  obtain ⟨h01L₁, h01R₁⟩ := h01 u₁
  obtain ⟨h01L₂, h01R₂⟩ := h01 u₂
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | omega
    | (have heq_u : u₁ = u₂ := by omega
       rw [heq_u] at h6
       exact absurd h6 ‹_›)

private theorem antichainGate_binValInt {n : ℕ} (f : BitString n → Bool) (x : BitString n) :
    antichainGate f (binValInt x) (binValInt fun i => !x i) = if f x = true then 1 else 0 := by
  have hsum := binValInt_add_neg x
  unfold antichainGate
  have hnotlt : ¬ (binValInt x + binValInt (fun i => !x i) < (2 ^ n : ℤ) - 1) := by omega
  rw [ite_eq_right hnotlt, ite_eq_left hsum]
  have hex_iff : (∃ z : BitString n, binValInt z = binValInt x ∧ f z = true) ↔ f x = true :=
    ⟨fun ⟨z, hz, hfz⟩ => binValInt_injective hz ▸ hfz, fun hfx => ⟨x, rfl, hfx⟩⟩
  by_cases hfx : f x = true
  · rw [ite_eq_left (hex_iff.mpr hfx), ite_eq_left hfx]
  · rw [ite_eq_right (mt hex_iff.mp hfx), ite_eq_right hfx]

private theorem exists_append_binFold {m : ℕ} {V : Type*} [Preorder V]
    (op : V → V → V)
    (hop : ∀ ⦃a₁ a₂ b₁ b₂ : V⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂) :
    ∀ (len : ℕ) (P : MonRealPrefix m V) (vHead : Fin P.size)
      (vs : List (Fin P.size)),
      vs.length = len →
      ∀ (acc : BitString m → V),
        (∀ z : BitString m, acc z = P.evalWire z vHead.val vHead.isLt) →
        ∃ (P' : MonRealPrefix m V) (hsub : P.size ≤ P'.size) (w : Fin P'.size),
          MonRealPrefix.binCount P' = MonRealPrefix.binCount P + len ∧
          (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
            P'.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
          (∀ z : BitString m,
            P'.evalWire z w.val w.isLt =
              vs.foldl (fun cur idx => op cur (P.evalWire z idx.val idx.isLt)) (acc z)) := by
  intro len
  induction len with
  | zero =>
    intro P vHead vs hlen acc hacc
    rw [List.length_eq_zero_iff.mp hlen]
    exact ⟨P, le_rfl, vHead, by omega, fun _ _ _ => rfl, fun z => (hacc z).symm⟩
  | succ len ih =>
    intro P vHead vs hlen acc hacc
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      have hlen' : vs.length = len := by
        simp only [List.length_cons] at hlen
        omega
      let gb : CuttingPlanes.MonRealGate m V P.size := .bin vHead v op hop
      let P₁ := P.snoc gb
      let wHead : Fin P₁.size := ⟨P.size, Nat.lt_succ_self _⟩
      let vs₁ : List (Fin P₁.size) := vs.map fun u => ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      obtain ⟨P₂, hsub₂, wOut, hbin₂, hpres₂, heval₂⟩ :=
        ih P₁ wHead vs₁ ((List.length_map _).trans hlen')
          (fun z => op (acc z) (P.evalWire z v.val v.isLt))
          (fun z => by
            rw [P.evalWire_snoc_last gb z]
            dsimp only [gb]
            rw [hacc z])
      refine ⟨P₂, (Nat.le_succ P.size).trans hsub₂, wOut, ?_, ?_, ?_⟩
      · have hb₁ : MonRealPrefix.binCount P₁ = MonRealPrefix.binCount P + 1 := by
          dsimp only [P₁]
          rw [MonRealPrefix.binCount_snoc]
          rfl
        omega
      · intro t ht z
        exact (hpres₂ t (Nat.lt_succ_of_lt ht) z).trans (P.evalWire_snoc_lt gb z t ht)
      · intro z
        rw [heval₂ z]
        dsimp only [List.foldl_cons, vs₁]
        have hfold : ∀ (ls : List (Fin P.size)) (init : V),
            (ls.map fun u : Fin P.size => (⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ : Fin P₁.size)).foldl
              (fun cur idx => op cur (P₁.evalWire z idx.val idx.isLt)) init =
            ls.foldl (fun cur idx => op cur (P.evalWire z idx.val idx.isLt)) init := by
          intro ls
          induction ls with
          | nil =>
            intro _
            rfl
          | cons u us ihls =>
            intro init
            simp only [List.map_cons, List.foldl_cons]
            rw [P.evalWire_snoc_lt gb z u.val u.isLt]
            exact ihls _
        exact hfold vs _

private theorem exists_append_vars {m n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix m V) (idxMap : Fin n → Fin m)
    (lo hi : Fin n → V) (hle : ∀ i : Fin n, lo i ≤ hi i) :
    ∀ (k : ℕ) (hkn : k ≤ n),
      ∃ (Pk : MonRealPrefix m V) (hsub : P.size ≤ Pk.size)
        (ws : Fin k → Fin Pk.size),
        MonRealPrefix.binCount Pk = MonRealPrefix.binCount P ∧
        (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
          Pk.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
        (∀ (j : Fin k) (z : BitString m),
          Pk.evalWire z (ws j).val (ws j).isLt =
            let idx : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
            if z (idxMap idx) then hi idx else lo idx) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨P, le_rfl, fun j => Fin.elim0 j, rfl, fun _ _ _ => rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hkn
    obtain ⟨Pk, hsubk, wsk, hbink, hpresk, hevalk⟩ := ih (Nat.le_of_succ_le hkn)
    let idx : Fin n := ⟨k, hkn⟩
    let gk : CuttingPlanes.MonRealGate m V Pk.size :=
      .var (idxMap idx) (lo idx) (hi idx) (hle idx)
    let Pnext := Pk.snoc gk
    let wsNext : Fin (k + 1) → Fin Pnext.size := fun j =>
      if hlt : j.val < k then ⟨(wsk ⟨j.val, hlt⟩).val, Nat.lt_succ_of_lt (wsk _).isLt⟩
      else ⟨Pk.size, Nat.lt_succ_self _⟩
    refine ⟨Pnext, hsubk.trans (Nat.le_succ _), wsNext, ?_, ?_, ?_⟩
    · dsimp only [Pnext]
      rw [MonRealPrefix.binCount_snoc]
      exact hbink
    · intro t ht z
      exact (Pk.evalWire_snoc_lt gk z _ _).trans (hpresk t ht z)
    · intro j z
      by_cases hlt : j.val < k
      · have hw : (wsNext j).val = (wsk ⟨j.val, hlt⟩).val := by
          dsimp only [wsNext]
          rw [dite_eq_left hlt]
        have h1 : Pnext.evalWire z (wsNext j).val (wsNext j).isLt =
            Pk.evalWire z (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt := by
          simp_rw [hw]
          exact Pk.evalWire_snoc_lt gk z (wsk ⟨j.val, hlt⟩).val (wsk ⟨j.val, hlt⟩).isLt
        exact h1.trans (hevalk ⟨j.val, hlt⟩ z)
      · have hj_eq : j.val = k := by
          have := j.isLt
          omega
        have hw : wsNext j = ⟨Pk.size, Nat.lt_succ_self _⟩ := dite_eq_right hlt
        rw [hw, Pk.evalWire_snoc_last gk z]
        have hidx_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n) = idx := Fin.ext hj_eq
        rw [hidx_eq]

private theorem exists_append_intBitSum {m n : ℕ} (hn : 1 ≤ n)
    (P : MonRealPrefix m ℤ) (idxMap : Fin n → Fin m) :
    ∃ (P' : MonRealPrefix m ℤ) (hsub : P.size ≤ P'.size) (w : Fin P'.size),
      MonRealPrefix.binCount P' = MonRealPrefix.binCount P + (n - 1) ∧
      (∀ (t : ℕ) (ht : t < P.size) (z : BitString m),
        P'.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P.evalWire z t ht) ∧
      (∀ z : BitString m,
        P'.evalWire z w.val w.isLt = binValInt (fun i : Fin n => z (idxMap i))) := by
  obtain ⟨Pn, hsubn, wsn, hbinn, hpresn, hevaln_ite⟩ :=
    exists_append_vars P idxMap (fun _ => (0 : ℤ)) (fun i => (2 ^ i.val : ℤ))
      (fun _ => by positivity) n le_rfl
  have hevaln (j : Fin n) (z : BitString m) :
      Pn.evalWire z (wsn j).val (wsn j).isLt = (2 ^ j.val : ℤ) * (z (idxMap j)).toInt := by
    rw [hevaln_ite j z]
    cases hz : z (idxMap j) <;>
      simp only [Fin.eta, hz, Bool.false_eq_true, ↓reduceIte, Bool.toInt_false, Bool.toInt_true,
        mul_zero, mul_one]
  let vHead := wsn ⟨0, hn⟩
  let vsTail : List (Fin Pn.size) :=
    (List.finRange (n - 1)).map fun j => wsn ⟨j.val + 1, by
      have := j.isLt
      omega⟩
  obtain ⟨Pout, hsubOut, wOut, hbinOut, hpresOut, hevalOut⟩ :=
    exists_append_binFold (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb) (n - 1) Pn vHead vsTail
      (by simp only [vsTail, List.length_map, List.length_finRange])
      (fun z => Pn.evalWire z vHead.val vHead.isLt) (fun _ => rfl)
  refine ⟨Pout, hsubn.trans hsubOut, wOut, ?_, ?_, ?_⟩
  · omega
  · intro t ht z
    exact (hpresOut t (Nat.lt_of_lt_of_le ht hsubn) z).trans (hpresn t ht z)
  · intro z
    rw [hevalOut z]
    have hfold_sum : ∀ (r : ℕ) (hr : r ≤ n - 1),
        ((List.finRange r).map fun j : Fin r =>
          wsn ⟨j.val + 1, by
            have := j.isLt
            omega⟩).foldl
            (fun cur idx => cur + Pn.evalWire z idx.val idx.isLt)
            (Pn.evalWire z vHead.val vHead.isLt) =
        ∑ i ∈ (univ.filter fun i : Fin n => i.val < r + 1),
          (2 ^ i.val : ℤ) * (z (idxMap i)).toInt := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [List.finRange_zero, List.map_nil, List.foldl_nil]
        have hsing : (univ.filter fun i : Fin n => i.val < 1) = {⟨0, hn⟩} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
          omega
        rw [hsing, sum_singleton]
        simpa only [vHead, Fin.eta] using hevaln ⟨0, hn⟩ z
      | succ r ihr =>
        intro hr
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        have hfn_eq : ((fun j : Fin (r + 1) =>
            wsn ⟨j.val + 1, by
              have := j.isLt
              omega⟩) ∘ Fin.castSucc) =
            (fun j : Fin r => wsn ⟨j.val + 1, by
              have := j.isLt
              omega⟩) := rfl
        rw [hfn_eq, ihr (Nat.le_of_succ_le hr)]
        have hpart : (univ.filter fun i : Fin n => i.val < r + 2) =
            insert (⟨r + 1, by omega⟩ : Fin n) (univ.filter fun i : Fin n => i.val < r + 1) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        rw [hpart, Finset.sum_insert (by
          simp only [mem_filter, mem_univ, true_and, lt_irrefl, not_false_eq_true])]
        have hlast_ev := hevaln ⟨r + 1, by omega⟩ z
        simp only [Fin.last] at hlast_ev ⊢
        rw [hlast_ev]
        exact add_comm _ _
    have hfull := hfold_sum (n - 1) le_rfl
    have huniv : (univ.filter fun i : Fin n => i.val < n - 1 + 1) = univ :=
      Finset.filter_true_of_mem fun i _ => Nat.lt_of_lt_of_le i.isLt (by omega)
    rw [huniv] at hfull
    exact hfull.trans (binValInt_eq_sum _).symm

/-- **Barrier B1 (Non-monotone `MonRealDAG` antichain collapse):** every Boolean function
`f : BitString n → Bool` (`1 ≤ n`) is computed on `AltFormula.literals x` by a
`MonRealDAG (n + n) ℤ` with `D.binCount ≤ 2 * n - 1` using exponential weights `2 ^ (n - 1)`. -/
theorem exists_monRealDAG_literals_le_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) :
    ∃ D : CuttingPlanes.MonRealDAG (n + n) ℤ,
      D.binCount ≤ 2 * n - 1 ∧
      ∀ x : BitString n, (1 ≤ D.eval (Boolean.AltFormula.literals x)) ↔ f x = true := by
  let P₀ : MonRealPrefix (n + n) ℤ := ⟨0, fun t => Fin.elim0 t⟩
  obtain ⟨P₁, _, wPos, hbin₁, _, hev₁⟩ :=
    exists_append_intBitSum hn P₀ (fun i => Fin.castAdd n i)
  obtain ⟨P₂, hsub₂, wNeg, hbin₂, hpres₂, hev₂⟩ :=
    exists_append_intBitSum hn P₁ (fun i => Fin.natAdd n i)
  let wPos₂ : Fin P₂.size := ⟨wPos.val, Nat.lt_of_lt_of_le wPos.isLt hsub₂⟩
  let gOut : CuttingPlanes.MonRealGate (n + n) ℤ P₂.size :=
    .bin wPos₂ wNeg (antichainGate f) (antichainGate_mono f)
  let P₃ := P₂.snoc gOut
  let D := P₃.toDAG P₂.size (Nat.lt_succ_self _)
  refine ⟨D, ?_, ?_⟩
  · have hD : D.binCount = P₂.binCount + 1 := P₂.binCount_snoc gOut
    have hb₀ : MonRealPrefix.binCount P₀ = 0 := rfl
    omega
  · intro x
    let lit := Boolean.AltFormula.literals x
    rw [P₃.eval_toDAG P₂.size (Nat.lt_succ_self _) lit, P₂.evalWire_snoc_last gOut lit]
    dsimp only [gOut]
    have hp_val : P₂.evalWire lit wPos₂.val wPos₂.isLt = binValInt x := by
      rw [hpres₂ wPos.val wPos.isLt lit, hev₁ lit]
      congr 1
      funext i
      exact Fin.append_left x _ i
    have hn_val : P₂.evalWire lit wNeg.val wNeg.isLt = binValInt (fun i => !x i) := by
      rw [hev₂ lit]
      congr 1
      funext i
      exact Fin.append_right x _ i
    rw [hp_val, hn_val, antichainGate_binValInt]
    by_cases hfx : f x = true
    · rw [ite_eq_left hfx]
      exact ⟨fun _ => hfx, fun _ => le_rfl⟩
    · rw [ite_eq_right hfx]
      exact ⟨fun h10 => absurd h10 (by omega), fun h => absurd h hfx⟩

/-- **Barrier B2 (Co-nondeterministic `MonRealDAG` collapse):** every monotone Boolean function
`f : BitString n → Bool` (`1 ≤ n`) has a universal `MonRealDAG (n + (n + n)) ℤ` (monotone in `x`,
both literal polarities in `y`, using exponential weights `2 ^ (n - 1)`) with
`D.binCount ≤ 4 * n - 1`, refuting superlinear co-nondeterministic monotone real lower bounds. -/
theorem exists_conondet_monRealDAG_le_four_mul_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) (hf : Monotone f) :
    ∃ D : CuttingPlanes.MonRealDAG (n + (n + n)) ℤ,
      D.binCount ≤ 4 * n - 1 ∧
      ∀ x : BitString n,
        (∀ y : BitString n, 1 ≤ D.eval (Fin.append x (Boolean.AltFormula.literals y))) ↔
          f x = true := by
  let P₀ : MonRealPrefix (n + (n + n)) ℤ := ⟨0, fun t => Fin.elim0 t⟩
  obtain ⟨P₁, _, wPosY, hbin₁, _, hev₁⟩ :=
    exists_append_intBitSum hn P₀ (fun i => Fin.natAdd n (Fin.castAdd n i))
  obtain ⟨P₂, hsub₂, wNegY, hbin₂, hpres₂, hev₂⟩ :=
    exists_append_intBitSum hn P₁ (fun i => Fin.natAdd n (Fin.natAdd n i))
  let wPosY₂ : Fin P₂.size := ⟨wPosY.val, Nat.lt_of_lt_of_le wPosY.isLt hsub₂⟩
  let gFy : CuttingPlanes.MonRealGate (n + (n + n)) ℤ P₂.size :=
    .bin wPosY₂ wNegY (antichainGate f) (antichainGate_mono f)
  let P₃ := P₂.snoc gFy
  let wFy : Fin P₃.size := ⟨P₂.size, Nat.lt_succ_self _⟩
  have hViolPairs : ∀ (k : ℕ) (hkn : k ≤ n),
      ∃ (Pk : MonRealPrefix (n + (n + n)) ℤ) (hsub : P₃.size ≤ Pk.size)
        (ws : Fin k → Fin Pk.size),
        MonRealPrefix.binCount Pk = MonRealPrefix.binCount P₃ + k ∧
        (∀ (t : ℕ) (ht : t < P₃.size) (z : BitString (n + (n + n))),
          Pk.evalWire z t (Nat.lt_of_lt_of_le ht hsub) = P₃.evalWire z t ht) ∧
        (∀ (j : Fin k) (z : BitString (n + (n + n))),
          Pk.evalWire z (ws j).val (ws j).isLt =
            let idx : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
            min (if z (Fin.castAdd (n + n) idx) then (1 : ℤ) else 0)
              (if z (Fin.natAdd n (Fin.natAdd n idx)) then (1 : ℤ) else 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P₃, le_rfl, fun j => Fin.elim0 j, by omega, fun _ _ _ => rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Pk, hsubk, wsk, hbink, hpresk, hevalk⟩ := ih (Nat.le_of_succ_le hkn)
      let idx : Fin n := ⟨k, hkn⟩
      let gx : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Pk.size :=
        .var (Fin.castAdd (n + n) idx) 0 1 (by omega)
      let Qa := Pk.snoc gx
      let gny : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Qa.size :=
        .var (Fin.natAdd n (Fin.natAdd n idx)) 0 1 (by omega)
      let Qb := Qa.snoc gny
      let gmin : CuttingPlanes.MonRealGate (n + (n + n)) ℤ Qb.size :=
        .bin ⟨Pk.size, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
          ⟨Qa.size, Nat.lt_succ_self _⟩ min (fun _ _ _ _ ha hb => min_le_min ha hb)
      let Qc := Qb.snoc gmin
      let wsNext : Fin (k + 1) → Fin Qc.size := fun j =>
        if hlt : j.val < k then
          ⟨(wsk ⟨j.val, hlt⟩).val,
            Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk _).isLt))⟩
        else ⟨Qb.size, Nat.lt_succ_self _⟩
      refine ⟨Qc, hsubk.trans (by
        dsimp only [Qc, Qb, Qa, MonRealPrefix.snoc]
        omega), wsNext, ?_, ?_, ?_⟩
      · simp only [Qc, Qb, Qa, gmin, gny, gx, MonRealPrefix.binCount_snoc, MonRealGate.isBin,
          Bool.cond_false, Bool.cond_true]
        omega
      · intro t ht z
        have htPk : t < Pk.size := Nat.lt_of_lt_of_le ht hsubk
        have htQa : t < Qa.size := Nat.lt_succ_of_lt htPk
        have htQb : t < Qb.size := Nat.lt_succ_of_lt htQa
        calc Qc.evalWire z t (Nat.lt_succ_of_lt htQb)
            = Qb.evalWire z t htQb := Qb.evalWire_snoc_lt gmin z t htQb
          _ = Qa.evalWire z t htQa := Qa.evalWire_snoc_lt gny z t htQa
          _ = Pk.evalWire z t htPk := Pk.evalWire_snoc_lt gx z t htPk
          _ = P₃.evalWire z t ht := hpresk t ht z
      · intro j z
        by_cases hlt : j.val < k
        · have hw : wsNext j = ⟨(wsk ⟨j.val, hlt⟩).val,
              Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk _).isLt))⟩ :=
            dite_eq_left hlt
          rw [hw]
          have h1 := Qb.evalWire_snoc_lt gmin z _
            (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (wsk ⟨j.val, hlt⟩).isLt))
          have h2 := Qa.evalWire_snoc_lt gny z _ (Nat.lt_succ_of_lt (wsk ⟨j.val, hlt⟩).isLt)
          have h3 := Pk.evalWire_snoc_lt gx z _ (wsk ⟨j.val, hlt⟩).isLt
          exact ((h1.trans h2).trans h3).trans (hevalk ⟨j.val, hlt⟩ z)
        · have hj_eq : j.val = k := by
            have := j.isLt
            omega
          have hw : wsNext j = ⟨Qb.size, Nat.lt_succ_self _⟩ := dite_eq_right hlt
          rw [hw, Qb.evalWire_snoc_last gmin z]
          dsimp only [gmin]
          have hwx : Qb.evalWire z Pk.size (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) =
              if z (Fin.castAdd (n + n) idx) then (1 : ℤ) else 0 :=
            (Qa.evalWire_snoc_lt gny z Pk.size (Nat.lt_succ_self _)).trans
              (Pk.evalWire_snoc_last gx z)
          have hwy : Qb.evalWire z Qa.size (Nat.lt_succ_self _) =
              if z (Fin.natAdd n (Fin.natAdd n idx)) then (1 : ℤ) else 0 :=
            Qa.evalWire_snoc_last gny z
          rw [hwx, hwy]
          have hidx_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n) = idx := Fin.ext hj_eq
          rw [hidx_eq]
  obtain ⟨Pn, hsubn, wsn, hbinn, hpresn, hevaln⟩ := hViolPairs n le_rfl
  let wFyN : Fin Pn.size := ⟨wFy.val, Nat.lt_of_lt_of_le wFy.isLt hsubn⟩
  let vsViol : List (Fin Pn.size) := (List.finRange n).map wsn
  obtain ⟨Pout, _, wOut, hbinOut, _, hevalOut⟩ :=
    exists_append_binFold max (fun _ _ _ _ ha hb => max_le_max ha hb) n Pn wFyN vsViol
      (by simp only [vsViol, List.length_map, List.length_finRange])
      (fun z => Pn.evalWire z wFyN.val wFyN.isLt) (fun _ => rfl)
  let D := Pout.toDAG wOut.val wOut.isLt
  refine ⟨D, ?_, ?_⟩
  · have hD : D.binCount ≤ Pout.binCount := Pout.binCount_toDAG_le wOut.val wOut.isLt
    have hb₀ : MonRealPrefix.binCount P₀ = 0 := rfl
    have hb₃ : MonRealPrefix.binCount P₃ = MonRealPrefix.binCount P₂ + 1 := P₂.binCount_snoc gFy
    omega
  · intro x
    have hEvalXY : ∀ y : BitString n,
        (1 ≤ D.eval (Fin.append x (Boolean.AltFormula.literals y))) ↔
          (f y = true ∨ ∃ i : Fin n, x i = true ∧ y i = false) := by
      intro y
      let z := Fin.append x (Boolean.AltFormula.literals y)
      rw [Pout.eval_toDAG wOut.val wOut.isLt z, hevalOut z]
      have hFyVal : Pn.evalWire z wFyN.val wFyN.isLt = if f y = true then 1 else 0 := by
        rw [hpresn wFy.val wFy.isLt z, P₂.evalWire_snoc_last gFy z]
        dsimp only [gFy]
        have hp_val : P₂.evalWire z wPosY₂.val wPosY₂.isLt = binValInt y := by
          rw [hpres₂ wPosY.val wPosY.isLt z, hev₁ z]
          congr 1
          funext i
          dsimp only [z, Boolean.AltFormula.literals]
          rw [Fin.append_right, Fin.append_left]
        have hn_val : P₂.evalWire z wNegY.val wNegY.isLt = binValInt (fun i => !y i) := by
          rw [hev₂ z]
          congr 1
          funext i
          dsimp only [z, Boolean.AltFormula.literals]
          rw [Fin.append_right, Fin.append_right]
        rw [hp_val, hn_val, antichainGate_binValInt]
      have hViolVal : ∀ i : Fin n,
          Pn.evalWire z (wsn i).val (wsn i).isLt =
            if (x i = true ∧ y i = false) then 1 else 0 := by
        intro i
        rw [hevaln i z]
        simp only [Fin.eta, z, Boolean.AltFormula.literals, Fin.append_left, Fin.append_right]
        cases x i <;> cases y i <;> decide
      have hFoldGe1 : ∀ (ls : List (Fin n)) (init : ℤ),
          1 ≤ (ls.map wsn).foldl (fun cur idx => max cur (Pn.evalWire z idx.val idx.isLt)) init ↔
            1 ≤ init ∨ ∃ i ∈ ls, 1 ≤ Pn.evalWire z (wsn i).val (wsn i).isLt := by
        intro ls
        induction ls with
        | nil =>
          intro init
          simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, false_and, exists_false,
            or_false]
        | cons a as ihas =>
          intro init
          simp only [List.map_cons, List.foldl_cons, List.mem_cons, exists_eq_or_imp, ihas,
            le_max_iff, or_assoc]
      have hViolIff (i : Fin n) :
          1 ≤ Pn.evalWire z (wsn i).val (wsn i).isLt ↔ x i = true ∧ y i = false := by
        rw [hViolVal i]
        by_cases hxy : x i = true ∧ y i = false
        · rw [ite_eq_left hxy]
          exact iff_of_true le_rfl hxy
        · rw [ite_eq_right hxy]
          exact iff_of_false (by omega) hxy
      rw [hFoldGe1 (List.finRange n)]
      simp only [List.mem_finRange, true_and, hViolIff, hFyVal]
      have hFyIff : (1 : ℤ) ≤ (if f y = true then 1 else 0) ↔ f y = true := by
        by_cases hfy : f y = true
        · rw [ite_eq_left hfy]
          exact iff_of_true le_rfl hfy
        · rw [ite_eq_right hfy]
          exact iff_of_false (by omega) hfy
      rw [hFyIff]
    simp_rw [hEvalXY]
    constructor
    · intro hall
      rcases hall x with hfx | ⟨i, hxi, hxf⟩
      · exact hfx
      · rw [hxi] at hxf
        exact Bool.noConfusion hxf
    · intro hfx y
      by_cases hle : x ≤ y
      · have hfy : f x ≤ f y := hf hle
        rw [hfx] at hfy
        exact Or.inl (Bool.eq_true_of_not_eq_false fun hff => by
          rw [hff] at hfy
          exact absurd hfy (by decide))
      · refine Or.inr ?_
        by_contra! hno
        apply hle
        intro i
        cases hxi : x i <;> cases hyi : y i
        · exact le_rfl
        · exact Bool.false_le true
        · exact absurd hyi (hno i hxi)
        · exact le_rfl

/-- **Barrier B3 (Non-linear `Preorder` `MonRealDAG` collapse):** over the product-order Boolean
cube `BitString n` (a `[Preorder V]` that is not a `[LinearOrder V]` for `n ≥ 2`), every monotone
`f : BitString n → Bool` (`1 ≤ n`) has a `MonRealDAG n (BitString n)` with `D.binCount ≤ n - 1`,
proving `[LinearOrder V]` in
`CslibFrontier/Logics/Propositional/CuttingPlanes/MonotoneReal.lean` is strictly required. -/
theorem exists_monRealDAG_preorder_le_sub_one {n : ℕ} (hn : 1 ≤ n)
    (f : BitString n → Bool) (hf : Monotone f) :
    ∃ D : CuttingPlanes.MonRealDAG n (BitString n),
      D.binCount ≤ n - 1 ∧
      ∀ x : BitString n, D.eval x = (fun _ => f x) := by
  let P₀ : MonRealPrefix n (BitString n) := ⟨0, fun t => Fin.elim0 t⟩
  obtain ⟨Pn, _, wsn, hbinn, _, hevaln_ite⟩ :=
    exists_append_vars P₀ id (fun _ _ => false) (fun e idx => decide (idx = e))
      (fun _ _ => Bool.false_le _) n le_rfl
  have hevaln (j : Fin n) (x : BitString n) :
      Pn.evalWire x (wsn j).val (wsn j).isLt =
        fun idx : Fin n => if idx = j then x idx else false := by
    rw [hevaln_ite j x]
    funext idx
    by_cases hidx : idx = j
    · rw [hidx, ite_eq_left rfl]
      cases hx : x j <;>
        simp only [Fin.eta, id_eq, hx, Bool.false_eq_true, ↓reduceIte, decide_true]
    · rw [ite_eq_right hidx]
      cases hx : x j <;>
        simp only [Fin.eta, id_eq, hx, ↓reduceIte, Bool.false_eq_true, decide_eq_false hidx]
  let vHead := wsn ⟨0, hn⟩
  let vsTail : List (Fin Pn.size) :=
    (List.finRange (n - 1)).map fun j => wsn ⟨j.val + 1, by
      have := j.isLt
      omega⟩
  obtain ⟨Pjoin, _, wJoin, hbinJoin, _, hevalJoin⟩ :=
    exists_append_binFold (· ⊔ ·) (fun _ _ _ _ ha hb => sup_le_sup ha hb) (n - 1) Pn vHead vsTail
      (by simp only [vsTail, List.length_map, List.length_finRange])
      (fun x => Pn.evalWire x vHead.val vHead.isLt) (fun _ => rfl)
  let uFn (u : BitString n) : BitString n := fun _ => f u
  have huMono : Monotone uFn := fun _ _ hle _ => hf hle
  let gTop : CuttingPlanes.MonRealGate n (BitString n) Pjoin.size := .unary wJoin uFn huMono
  let Ptop := Pjoin.snoc gTop
  let D := Ptop.toDAG Pjoin.size (Nat.lt_succ_self _)
  refine ⟨D, ?_, ?_⟩
  · have hD : D.binCount = Pjoin.binCount := Pjoin.binCount_snoc gTop
    have hb₀ : MonRealPrefix.binCount P₀ = 0 := rfl
    omega
  · intro x
    rw [Ptop.eval_toDAG Pjoin.size (Nat.lt_succ_self _) x, Pjoin.evalWire_snoc_last gTop x]
    dsimp only [gTop, uFn]
    have hId : Pjoin.evalWire x wJoin.val wJoin.isLt = x := by
      rw [hevalJoin x]
      have hfold : ∀ (r : ℕ) (hr : r ≤ n - 1),
          ((List.finRange r).map fun j : Fin r =>
            wsn ⟨j.val + 1, by
              have := j.isLt
              omega⟩).foldl
              (fun cur idx => cur ⊔ Pn.evalWire x idx.val idx.isLt)
              (Pn.evalWire x vHead.val vHead.isLt) =
          fun idx : Fin n => if idx.val < r + 1 then x idx else false := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [List.finRange_zero, List.map_nil, List.foldl_nil]
          rw [hevaln ⟨0, hn⟩ x]
          funext idx
          simp only [Fin.ext_iff]
          by_cases h0 : idx.val = 0
          · have hlt1 : idx.val < 1 := by omega
            rw [ite_eq_left h0, ite_eq_left hlt1]
          · have hnot1 : ¬ (idx.val < 1) := by omega
            rw [ite_eq_right h0, ite_eq_right hnot1]
        | succ r ihr =>
          intro hr
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
          simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          have hfn_eq : ((fun j : Fin (r + 1) =>
              wsn ⟨j.val + 1, by
                have := j.isLt
                omega⟩) ∘ Fin.castSucc) =
              (fun j : Fin r => wsn ⟨j.val + 1, by
                have := j.isLt
                omega⟩) := rfl
          rw [hfn_eq, ihr (Nat.le_of_succ_le hr)]
          simp only [Fin.last]
          rw [hevaln ⟨r + 1, by omega⟩ x]
          funext idx
          change (if idx.val < r + 1 then x idx else false) ⊔
              (if idx = ⟨r + 1, by omega⟩ then x idx else false) =
            if idx.val < r + 2 then x idx else false
          simp only [Fin.ext_iff]
          split_ifs <;> first | exact sup_bot_eq _ | exact bot_sup_eq _ | omega
      rw [hfold (n - 1) le_rfl]
      funext idx
      have hlt : idx.val < n - 1 + 1 := by
        have := idx.isLt
        omega
      rw [ite_eq_left hlt]
    rw [hId]

/-- **Barrier B4 (Threshold-free chain-pair collapse):** a single fixed pair of valuations
`(b, d) : ↥(targetᶜ) → ℤ` defeats every exact semi-ultrafilter witness (`IsUltra ∧ IsExact`) when
arbitrary witness-dependent thresholds `(α, γ)` are allowed. -/
theorem exists_single_chainPair_defeats_all_exact_ultra {n : ℕ}
    (f : BitString n → Bool) :
    ∃ b d : ↥({x : BitString n | f x = true}ᶜ) → ℤ,
      ∀ w : SemifilterWitness {x | f x = true}
          (fun i => {x : BitString n | Boolean.AltFormula.literals x i = true})
          Semifilter.IsUltra,
        w.IsExact →
        ∃ α γ : ℤ, ¬ w.filter.PreservesPair ({y | α ≤ b y}, {y | γ ≤ d y}) := by
  classical
  let target : Set (BitString n) := {x | f x = true}
  let b (y : ↥(targetᶜ)) : ℤ := binValInt y.val
  let d (y : ↥(targetᶜ)) : ℤ := -binValInt y.val
  refine ⟨b, d, fun w hw => ?_⟩
  have huniv_ne : (univ : Finset ↥(targetᶜ)).Nonempty := by
    by_contra hemp
    have hEqEmpty : (Set.univ : Set ↥(targetᶜ)) = ∅ := by
      ext y
      exact ⟨fun _ => absurd (mem_univ y) (Finset.not_nonempty_iff_eq_empty.mp hemp ▸
        Finset.notMem_empty y), fun h => nomatch h⟩
    exact w.filter.not_apply_empty (hEqEmpty ▸ w.filter.apply_univ)
  obtain ⟨yMin, _, hyMin_le⟩ := Finset.exists_min_image univ b huniv_ne
  let S : Finset ↥(targetᶜ) := univ.filter fun y => w.filter {z | b y ≤ b z}
  have hSne : S.Nonempty := by
    refine ⟨yMin, mem_filter.mpr ⟨mem_univ yMin, ?_⟩⟩
    have heqU : {z : ↥(targetᶜ) | b yMin ≤ b z} = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => hyMin_le z (mem_univ z)⟩
    rw [heqU]
    exact w.filter.apply_univ
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := Finset.exists_max_image S b hSne
  have hAccL : w.filter {z : ↥(targetᶜ) | b yStar ≤ b z} := (mem_filter.mp hyStar_mem).right
  have hRejGt : ¬ w.filter {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} := by
    intro hAccGt
    let T : Finset ↥(targetᶜ) := univ.filter fun z => b yStar + 1 ≤ b z
    by_cases hTne : T.Nonempty
    · obtain ⟨zMin, hzMin_T, hzMin_le⟩ := Finset.exists_min_image T b hTne
      have hz_gt : b yStar + 1 ≤ b zMin := (mem_filter.mp hzMin_T).right
      have hSub : {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} ⊆ {z : ↥(targetᶜ) | b zMin ≤ b z} :=
        fun z hz => hzMin_le z (mem_filter.mpr ⟨mem_univ z, hz⟩)
      have hz_in_S : zMin ∈ S := mem_filter.mpr ⟨mem_univ zMin, w.filter.monotone hSub hAccGt⟩
      have hz_le : b zMin ≤ b yStar := hyStar_max zMin hz_in_S
      omega
    · have hEmpty : {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} = ∅ := by
        ext z
        refine ⟨fun hz => ?_, fun h => nomatch h⟩
        exact hTne ⟨z, mem_filter.mpr ⟨mem_univ z, hz⟩⟩
      rw [hEmpty] at hAccGt
      exact w.filter.not_apply_empty hAccGt
  have hAccR : w.filter {z : ↥(targetᶜ) | -b yStar ≤ d z} := by
    rcases w.admissible_filter {z : ↥(targetᶜ) | b yStar + 1 ≤ b z} with h1 | h2
    · exact absurd h1 hRejGt
    · refine w.filter.monotone ?_ h2
      intro z hz
      have hnot : ¬ (b yStar + 1 ≤ b z) := hz
      change -b yStar ≤ -b z
      omega
  refine ⟨b yStar, -b yStar, fun hpres => ?_⟩
  have hInter : ({z : ↥(targetᶜ) | b yStar ≤ b z} ∩ {z : ↥(targetᶜ) | -b yStar ≤ d z}) =
      {yStar} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hb_eq : b z = b yStar := by
        dsimp only [b, d] at h1 h2 ⊢
        omega
      exact Subtype.ext (binValInt_injective hb_eq)
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
  have hSing : w.filter {yStar} := hInter ▸ hpres hAccL hAccR
  have hne_pts : w.point.val ≠ yStar.val := fun heq => yStar.property (heq ▸ w.point.property)
  have hex_diff : ∃ i : Fin n, w.point.val i ≠ yStar.val i := by
    by_contra hall
    push Not at hall
    exact hne_pts (funext hall)
  obtain ⟨i, hi_diff⟩ := hex_diff
  have hContra (l : Fin (n + n))
      (hl0 : Boolean.AltFormula.literals w.point.val l = false)
      (hl1 : Boolean.AltFormula.literals yStar.val l = true) : False := by
    have hnot_in : w.point.val ∉ {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      simp only [Set.mem_ofPred_eq, hl0, Bool.false_eq_true, not_false_eq_true]
    have hRejLit : ¬ w.filter
        (Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true}) :=
      fun hF => hnot_in ((hw l).mp hF)
    have hSub : ({yStar} : Set ↥(targetᶜ)) ⊆
        Subtype.val ⁻¹' {x : BitString n | Boolean.AltFormula.literals x l = true} := by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hl1
    exact hRejLit (w.filter.monotone hSub hSing)
  cases hxi : w.point.val i <;> cases hyi : yStar.val i
  · exact hi_diff (hxi.trans hyi.symm)
  · exact hContra (Fin.castAdd n i)
      (by simp only [Boolean.AltFormula.literals, Fin.append_left, hxi])
      (by simp only [Boolean.AltFormula.literals, Fin.append_left, hyi])
  · exact hContra (Fin.natAdd n i)
      (by simp only [Boolean.AltFormula.literals, Fin.append_right, hxi, Bool.not_true])
      (by simp only [Boolean.AltFormula.literals, Fin.append_right, hyi, Bool.not_false])
  · exact hi_diff (hxi.trans hyi.symm)

/-- **Barrier B5a (`2K₂` polytope intersection obstruction):** the intersection of two integer
`RealTriangle`s on `Fin 2 × Fin 2` equals the identity relation `i = j`, which is not representable
by any single `RealTriangle` over any `[LinearOrder V]`, blocking node-by-node `TriangleDagProtocol`
compilation of depth-`≥ 2` `RealProtocol` / `StabbingPlanes.Tree` proofs. -/
theorem exists_two_realTriangles_inter_not_realTriangle :
    ∃ (T₁ T₂ : RealTriangle (Fin 2) (Fin 2) ℤ),
      (∀ i j : Fin 2, (T₁.mem i j ∧ T₂.mem i j) ↔ i = j) ∧
      ∀ (V : Type*) [LinearOrder V] (T : RealTriangle (Fin 2) (Fin 2) V),
        ¬ ∀ i j : Fin 2, T.mem i j ↔ (T₁.mem i j ∧ T₂.mem i j) := by
  let T₁ : RealTriangle (Fin 2) (Fin 2) ℤ :=
    ⟨fun i => if i = 0 then 1 else 3, fun j => if j = 0 then 0 else 2⟩
  let T₂ : RealTriangle (Fin 2) (Fin 2) ℤ :=
    ⟨fun i => if i = 0 then 3 else 1, fun j => if j = 0 then 2 else 0⟩
  have hdiag : ∀ i j : Fin 2, (T₁.mem i j ∧ T₂.mem i j) ↔ i = j := by
    dsimp only [T₁, T₂, RealTriangle.mem]
    decide
  refine ⟨T₁, T₂, hdiag, fun V _ T hT => ?_⟩
  have hiff : ∀ i j : Fin 2, T.mem i j ↔ i = j := fun i j => (hT i j).trans (hdiag i j)
  have h00 : T.bob 0 < T.alice 0 := (hiff 0 0).mpr rfl
  have h01 : T.alice 0 ≤ T.bob 1 := not_lt.mp fun h => absurd ((hiff 0 1).mp h) (by decide)
  have h11 : T.bob 1 < T.alice 1 := (hiff 1 1).mpr rfl
  have h10 : T.alice 1 ≤ T.bob 0 := not_lt.mp fun h => absurd ((hiff 1 0).mp h) (by decide)
  exact lt_irrefl (T.bob 0) (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h00 h01) h11) h10)

open Classical in
/-- **Barrier B5b (Fixed-distribution counting barrier transfer)**
[Oliveira][Oliveira2018Approximation], [Razborov][Razborov1989]: over any `[Preorder V]` with
`v₀ < v₁`, no probability distribution over a finite family of matching-literal semifilter
witnesses on `BitString n` achieves reciprocal covering bound larger than `8 * n + 8` against
`V`-valued `TrianglePair`s. -/
theorem trianglePair_fixedDistribution_counting_bound {n : ℕ} {target : Set (Fin n → Bool)}
    {V : Type*} [Preorder V] {v₀ v₁ : V} (hlt : v₀ < v₁)
    {W : Type*} [Fintype W]
    (F : W → Semifilter ↥(targetᶜ)) (v : W → target)
    (hv : ∀ w i, F w {x | x.val i = (v w).val i})
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hprob : ∑ w, μ w = 1)
    {d : ℝ} (hd : ∀ tp : TrianglePair target ↥(targetᶜ) V,
      ∑ w, μ w * (if ¬ (F w).PreservesPair (tp.fiberPair (v w)) then 1 else 0) ≤ d) :
    0 < d ∧ 1 / d ≤ 8 * n + 8 := by
  classical
  apply fixedDistribution_counting_bound F v hv μ hμ hprob
  intro p
  simpa only [TrianglePair.fiberPair_ofSetPair hlt p] using hd (TrianglePair.ofSetPair v₀ v₁ p)

end Cslib.Circuits.Fusion
