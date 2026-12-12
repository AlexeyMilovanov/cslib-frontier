/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Communication.NOF.Discrepancy
import CslibFrontier.Computability.Communication.NOF.ExactlyN
import CslibFrontier.Computability.Communication.NOF.ExactlyNUpperBound
import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
import CslibFrontier.Computability.Communication.NOF.Grolmusz
import CslibFrontier.Computability.Communication.NOF.MatrixMultiplication
import CslibFrontier.Computability.Communication.NOF.TwoParty
import CslibFrontier.Probability.PMF

/-!
Consolidated tests for number-on-forehead (NOF) communication complexity: protocols, cylinder
intersections, discrepancy, Exactly-N (`N = 0, 1` and Behrend bounds), generalized inner product
(GIP), Grolmusz's protocol, and multiparty matrix multiplication (including the one-player
boundary).
-/

namespace CommunicationNOFTests

open Cslib Cslib.Communication Cslib.Communication.NOF Finset Probability

/-! ### Running a protocol -/

/-- Three players hold bits; player `0` announces the conjunction of the two bits it sees, which
are `x 1` and `x 2`. -/
private def andProtocol : NOF.Protocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun v => v ⟨1, by decide⟩ && v ⟨2, by decide⟩) (.output false) (.output true)

example : andProtocol.run ![false, true, true] = true := rfl

example : andProtocol.run ![true, true, false] = false := rfl

example : andProtocol.depth = 1 := rfl

/-- Player `0` cannot see its own bit: the protocol ignores `x 0`. -/
example (x : Fin 3 → Bool) (b : Bool) :
    andProtocol.run (Function.update x 0 b) = andProtocol.run x := by
  simp only [andProtocol, ViewProtocol.run_speak, ViewProtocol.run_output, view_update_self]

/-! ### The trivial protocol -/

/-- With three players holding `n`-bit strings, every Boolean function has a protocol with `n + 1`
bits: player `1` writes `x 0`, after which player `0` knows the whole input. -/
example (n : ℕ) (f : (Fin 3 → BitString n) → Bool) : NOF.Protocol.ecomplexityFun f ≤ n + 1 :=
  NOF.Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 3 => BitString n) (i := 0) (j := 1)
    (by decide)
    (fun v => v ⟨0, by decide⟩) id (fun _ => rfl) f

/-! ### A lower bound from the definition -/

/-- The parity of three bits is not constant, so every protocol computing it writes a bit. -/
example : 1 ≤ NOF.Protocol.ecomplexityFun fun x : Fin 3 → Bool => x 0 ^^ x 1 ^^ x 2 := by
  refine ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  cases p with
  | output z =>
    have h0 := congrFun hp ![false, false, false]
    have h1 := congrFun hp ![true, false, false]
    simp only [ViewProtocol.run_output] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  | speak i send p₀ p₁ => simp

/-! ### Cylinder intersections -/

/-- With three players, the inputs with `x 0 = x 1` form a cylinder intersection: player `2` sees
both bits and accepts when they agree, and the other players accept everything. -/
example : IsCylinderIntersection {x : Fin 3 → Bool | x 0 = x 1} := by
  refine isCylinderIntersection_iff.mpr
    ⟨fun i v => if h : i = 2 then v ⟨0, by rw [h]; decide⟩ == v ⟨1, by rw [h]; decide⟩ else true,
      ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, ViewProtocol.mem_viewCylinder, Fin.forall_fin_succ, view_apply,
    Fin.isValue, Fin.reduceEq, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, dite_eq_right_iff,
    IsEmpty.forall_iff, and_true, true_and]
  simp

/-- With two players, the inputs with `x 0 = x 1` do not form a cylinder intersection: cylinder
intersections of two players are rectangles. -/
example : ¬IsCylinderIntersection {x : Fin 2 → Bool | x 0 = x 1} := by
  rintro hC
  obtain ⟨φ, hφ⟩ := isCylinderIntersection_iff.mp hC
  have mem (x : Fin 2 → Bool) : x 0 = x 1 ↔ ∀ i, φ i (view i x) = true :=
    Set.ext_iff.mp hφ x
  have h0 := (mem ![false, false]).mp rfl
  have h1 := (mem ![true, true]).mp rfl
  -- The input `(true, false)` passes both tests: player `0` sees `false` and player `1` sees
  -- `true`, as on the inputs `(false, false)` and `(true, true)`.
  have h := (mem ![true, false]).mpr (Fin.forall_fin_two.mpr
    ⟨(view_zero_eq_iff.mpr rfl : view 0 ![true, false] = view 0 ![false, false]) ▸ h0 0,
      (view_one_eq_iff.mpr rfl : view 1 ![true, false] = view 1 ![true, true]) ▸ h1 1⟩)
  exact absurd h (by decide)

/-! ### Discrepancy -/

/-- A constant function has discrepancy one under every distribution. -/
example (ν : PMF (Fin 3 → Bool)) : NOF.discrepancy ν (fun _ => false) = 1 := by
  refine le_antisymm ViewProtocol.discrepancy_le_one ?_
  have h := ViewProtocol.abs_sum_le_discrepancy NOF.view ν (fun _ => false) fun _ _ => true
  simpa [BitString.signVal_false, Cslib.Probability.PMF.sum_toReal] using h

/-- Through the two-player bridge, the two-party bound on the discrepancy of the inner product
is a bound on the NOF discrepancy of the inner product of `x 0` and `x 1`. -/
theorem discrepancy_dotProduct_fin_two_sq_mul_two_pow_le (n : ℕ) :
    NOF.discrepancy (PMF.uniformOfFintype (Fin 2 → BitString n)) (fun x => x 0 ⬝ᵥ x 1) ^ 2 *
      2 ^ n ≤ 1 := by
  rw [discrepancy_fin_two, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  exact discrepancy_dotProduct_sq_mul_two_pow_le n

/-- So two-player NOF public-coin protocols computing the inner product with error `1 / 2 - γ` and
`c` bits have `(2 γ)² 2 ^ n ≤ 4 ^ c`, as for two-party protocols. -/
example {n c : ℕ} {γ : ℝ} {μ : NOF.PublicCoin (fun _ : Fin 2 => BitString n) Bool}
    (hμ : μ.Solves (1 / 2 - γ) (fun x b => x 0 ⬝ᵥ x 1 = b) Set.univ) (hc : μ.depth ≤ c)
    (hγ : 0 ≤ γ) : (2 * γ) ^ 2 * 2 ^ n ≤ 4 ^ c := by
  set D := NOF.discrepancy (PMF.uniformOfFintype (Fin 2 → BitString n)) fun x => x 0 ⬝ᵥ x 1
  have h : 2 * γ ≤ 2 ^ c * D := hμ.two_mul_le_two_pow_mul_discrepancy hc _
  have hD : D ^ 2 * 2 ^ n ≤ 1 := discrepancy_dotProduct_fin_two_sq_mul_two_pow_le n
  have hsq : (2 * γ) ^ 2 ≤ (2 ^ c * D) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have h4 : ((2 : ℝ) ^ c) ^ 2 = 4 ^ c := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (2 * γ) ^ 2 * 2 ^ n ≤ (2 ^ c * D) ^ 2 * 2 ^ n :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 4 ^ c * (D ^ 2 * 2 ^ n) := by rw [mul_pow, h4, mul_assoc]
    _ ≤ 4 ^ c * 1 := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = 4 ^ c := mul_one _

end CommunicationNOFTests

namespace CommunicationNOFExactlyNTests

open Cslib Cslib.Communication Cslib.Communication.NOF Filter

/-! ### Leaves -/

/-- Player `0` announces the conjunction of the bits it sees, then player `1` announces `x 0`. -/
private def twoRounds : NOF.Protocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun v => v ⟨1, by decide⟩ && v ⟨2, by decide⟩) (.output false)
    (.speak 1 (fun v => v ⟨0, by decide⟩) (.output false) (.output true))

example : twoRounds.leafCount = 3 := by
  simp [twoRounds]

/-- The input `(1, 1, 1)` reaches the rightmost leaf. -/
example : (twoRounds.leaf ![true, true, true] : ℕ) = 2 := by
  simp [twoRounds]

/-- The input `(1, 0, 1)` reaches the leftmost leaf. -/
example : (twoRounds.leaf ![true, false, true] : ℕ) = 0 := by
  simp [twoRounds]

/-! ### Exactly-N -/

example : exactlyN 5 ![1, 2, 2] = true := exactlyN_eq_true_iff.mpr (by decide)

example : exactlyN 5 ![1, 2, 3] = false := by
  rw [Bool.eq_false_iff, ne_eq, exactlyN_eq_true_iff]
  decide

/-- With `N = 0` every input is `(0, 0, 0)`, so Exactly-0 is constant and needs no bits. -/
example : NOF.Protocol.ecomplexityFun (exactlyN 0) = 0 := by
  refine nonpos_iff_eq_zero.mp (ViewProtocol.ecomplexityFun_le_iff (k := 0) |>.mpr
    ⟨.output true, funext fun x => ?_, le_rfl⟩)
  rw [ViewProtocol.run_output, eq_comm, exactlyN_eq_true_iff]
  simp only [Fin.val_eq_zero, add_zero]

/-- Exactly-1 is not constant, so every protocol computing it writes a bit. -/
example : 1 ≤ NOF.Protocol.ecomplexityFun (exactlyN 1) := by
  refine ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  cases p with
  | output z =>
    have h0 := congrFun hp ![0, 0, 0]
    have h1 := congrFun hp ![1, 0, 0]
    simp only [ViewProtocol.run_output] at h0 h1
    have h0' : exactlyN 1 ![0, 0, 0] = false := by
      rw [Bool.eq_false_iff, ne_eq, exactlyN_eq_true_iff]
      decide
    have h1' : exactlyN 1 ![1, 0, 0] = true := exactlyN_eq_true_iff.mpr (by decide)
    exact absurd ((h0.trans h0').symm.trans (h1.trans h1')) (by decide)
  | speak i send p₀ p₁ => simp

/-! ### The corners-theorem lower bound -/

/-- The hypothesis of the lower bound holds for all large `N`, so the bound is not vacuous. -/
example (c : ℕ) : ∃ N, cornersTheoremBound ((2 ^ c : ℝ)⁻¹ / 9) ≤ N / 2 + 1 :=
  ⟨2 * cornersTheoremBound ((2 ^ c : ℝ)⁻¹ / 9), by omega⟩

/-! ### Coloring converse and Behrend boundary witnesses -/

/-- The `N = 1` triangle `{(0, 0), (1, 0), (0, 1)}` is corner-free `2`-colored by `p.1 + p.2`
modulo `2`: `(0, 0)` has color `0` while `(1, 0)` and `(0, 1)` have color `1`, so
`ExactlyN.coloringProtocol 1` computes `exactlyN 1` directly with depth at most `4`. -/
example :
    let col : ℕ × ℕ → Fin 2 := fun p => ⟨(p.1 + p.2) % 2, Nat.mod_lt _ (by decide)⟩
    (ExactlyN.coloringProtocol 1 col).run = exactlyN 1 ∧
      (ExactlyN.coloringProtocol 1 col).depth ≤ 4 := by
  intro col
  refine ⟨ExactlyN.run_coloringProtocol fun k x₁ y₁ x₂ y₂ ⟨⟨h1, e1⟩, ⟨h2, _⟩, ⟨h3, e3⟩, hs⟩ => ?_,
    (ExactlyN.depth_coloringProtocol_le 1 col).trans (by decide)⟩
  have c1 : (x₁ + y₁) % 2 = (x₂ + y₁) % 2 := by
    have := congrArg Fin.val (e1.trans e3.symm); simpa [col] using this
  omega

/-- At `N = 100`, the Behrend protocol uses at most `19` bits, beating the trivial `101`-bit
bound. -/
example : NOF.Protocol.ecomplexityFun (exactlyN 100) ≤ 19 := by
  have hlog : Nat.log 2 (100 + 1) < 7 :=
    Nat.log_lt_of_lt_pow (by decide) (by decide : 100 + 1 < 2 ^ 7)
  have hsqrt : Nat.sqrt (Nat.log 2 (100 + 1)) ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ Nat.sqrt (Nat.log 2 (100 + 1)) := by omega
    have hsq := (Nat.mul_le_mul h3 h3).trans (Nat.sqrt_le (Nat.log 2 (100 + 1)))
    omega
  exact (ExactlyN.ecomplexityFun_le_behrend 100).trans
    (by exact_mod_cast (by omega : 4 * Nat.sqrt (Nat.log 2 (100 + 1)) + 11 ≤ 19))

end CommunicationNOFExactlyNTests

namespace CommunicationNOFGIPTests

open Cslib Cslib.Communication Cslib.Communication.NOF Finset Probability BitString
open scoped BigOperators

/-- Three players with the strings `11`, `11`, `01`: only position `1` is all ones. -/
example : gip (fun i : Fin 3 => if i = 2 then ![false, true] else ![true, true]) = true := by
  decide

/-- Three players with the strings `11`, `11`, `11`: two positions are all ones. -/
example : gip (fun _ : Fin 3 => ![true, true]) = false := by
  decide

/-- With two players and one position the bias is `1 / 2`: `(-1) ^ (x ∧ y)` averages to `1 / 2`. -/
example : 𝔼 c : Fin 2 → BitString 1, signVal (gip c) = 1 / 2 := by
  rw [expect_signVal_gip]
  norm_num

/-- For three players with `1000` bits each, `R_{1/3}(GIP)` lies between `30` and `1001`. -/
example :
    30 ≤ PublicCoin.ecomplexityFun (1 / 3) (gip : (Fin 3 → BitString 1000) → Bool) ∧
      PublicCoin.ecomplexityFun (1 / 3) (gip : (Fin 3 → BitString 1000) → Bool) ≤ 1001 := by
  have hup : PublicCoin.ecomplexityFun (1 / 3) (gip : (Fin 3 → BitString 1000) → Bool) ≤
      1000 + 1 :=
    (ViewProtocol.PublicCoin.ecomplexity_le_protocol (by norm_num)).trans
      (Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 3 => BitString 1000) (i := 0) (j := 1)
        (by decide) (fun v => v ⟨0, by decide⟩) id (fun _ => rfl) gip)
  refine ⟨?_, hup⟩
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hup)
  have := PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le hc.symm.le
  norm_num at this
  rw [← hc]
  exact_mod_cast (by omega : 30 ≤ c)

/-- **One player sees nothing**: a public-coin protocol of a single player for the generalized
inner product of `n ≥ 1` bits cannot have error below `1 / 2`, at any cost. -/
example {n c : ℕ} (hn : n ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) (gip : (Fin 1 → BitString n) → Bool) ≤ c) :
    γ = 0 := by
  have hp := PublicCoin.pow_le_of_ecomplexityFun_gip_le hγ h
  norm_num [zero_pow hn] at hp
  linarith

end CommunicationNOFGIPTests

namespace CommunicationNOFGrolmuszTests

open Cslib Cslib.Communication Cslib.Communication.NOF Finset BitString

/-! ### The chain -/

/-- The column `(1, 1, 1)` against the pattern `z = (0, 1)`: the two bits add up to `1`. -/
example : ∑ t, Grolmusz.chainTerm ![false, true] true ![true, true] t = true := by
  rw [Grolmusz.sum_chainTerm _ _ _ (by decide)]
  decide

/-- The column `(1, 0, 0)` against the pattern `z = (0, 1)`: the bits add up to `0`. -/
example : ∑ t, Grolmusz.chainTerm ![false, true] true ![false, false] t = false := by
  rw [Grolmusz.sum_chainTerm _ _ _ (by decide)]
  decide

/-! ### Upper bounds -/

/-! ### The sandwich with the lower bound -/

/-- Grolmusz's upper bound and the Babai–Nisan–Szegedy lower bound together:
`D(GIP) ≤ k (n / (2 ^ k - 1) + 2)`, and every bound `c` on `D(GIP)` has `2 n ≤ 4 ^ (k + 1) c`. -/
example {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    2 * n ≤ 4 ^ (k + 1) * (k * (n / (2 ^ k - 1) + 2)) := by
  have h := Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le
    (Grolmusz.ecomplexityFun_gip_le hk n)
  simpa only [Fintype.card_fin] using h

/-! ### One player -/

/-- A single player sees nothing, so every protocol computes a constant. -/
theorem run_eq_of_card_one {X : Fin 1 → Type} {Z : Type} (p : Protocol X Z) (x y : ∀ i, X i) :
    p.run x = p.run y := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    have hv : view i x = view i y := funext fun j => absurd (Subsingleton.elim j.val i) j.property
    simp only [ViewProtocol.run_speak, hv, ih₀, ih₁]

/-- No protocol computes the generalized inner product of one bit held by one player: its
communication complexity is `⊤`. -/
example : Protocol.ecomplexityFun (gip : (Fin 1 → BitString 1) → Bool) = ⊤ := by
  refine top_le_iff.mp (ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_)
  have h := run_eq_of_card_one p (fun _ _ => false) (fun _ _ => true)
  simp only [NOF.Protocol.run, hp] at h
  exact absurd h (by decide)

/-! ### Multiparty matrix multiplication (`k = 1` vs `k = 2` boundary) -/

/-- With one player (`k = 1`), player `0` sees no inputs, so `nofMatMul (k := 1) 0 0` has
deterministic complexity `⊤` and no public-coin protocol can achieve error `< 1 / 2`. -/
example :
    Protocol.ecomplexityFun (nofMatMul (k := 1) (0 : Fin 1) 0) = ⊤ ∧
    ∀ {c : ℕ} {γ : ℝ}, 0 ≤ γ →
      PublicCoin.ecomplexityFun (1 / 2 - γ) (nofMatMul (k := 1) (0 : Fin 1) 0) ≤ c → γ = 0 := by
  refine ⟨top_le_iff.mp (ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_), fun hγ h => ?_⟩
  · have h := run_eq_of_card_one p (fun _ _ _ => false) (fun _ _ _ => true)
    simp only [NOF.Protocol.run, hp, nofMatMul, matProd] at h
    exact absurd h (by decide)
  · have hp := PublicCoin.pow_le_of_ecomplexityFun_nofMatMul_le Nat.one_pos (0 : Fin 1) 0 hγ h
    norm_num at hp
    linarith

/-- Non-vacuous `k = 2, m = 2` sandwich: player `1` sends the first row of `A 0` (2 bits) and
player `0` outputs `(A 0 * A 1) 0 0` (1 bit), witnessing `ecomplexityFun ≤ 3` alongside the
tightened `k ≥ 2` lower bound `1 ≤ c`. -/
private def nofMatMul2x2Protocol :
    NOF.Protocol (fun _ : Fin 2 => Matrix (Fin 2) (Fin 2) Bool) Bool :=
  .speak 1 (fun v => v ⟨0, by decide⟩ 0 0)
    (.speak 1 (fun v => v ⟨0, by decide⟩ 0 1)
      (.output false)
      (.speak 0 (fun v => v ⟨1, by decide⟩ 1 0) (.output false) (.output true)))
    (.speak 1 (fun v => v ⟨0, by decide⟩ 0 1)
      (.speak 0 (fun v => v ⟨1, by decide⟩ 0 0) (.output false) (.output true))
      (.speak 0 (fun v => v ⟨1, by decide⟩ 0 0 != v ⟨1, by decide⟩ 1 0)
        (.output false) (.output true)))

example :
    Protocol.ecomplexityFun (nofMatMul (k := 2) (0 : Fin 2) 0) ≤ 3 ∧
    ∀ c : ℕ, Protocol.ecomplexityFun (nofMatMul (k := 2) (0 : Fin 2) 0) ≤ c → 1 ≤ c := by
  refine ⟨ViewProtocol.ecomplexityFun_le_iff.mpr ⟨nofMatMul2x2Protocol, funext fun A => ?_,
      by decide⟩, fun c hc => ?_⟩
  · simp only [nofMatMul2x2Protocol, ViewProtocol.run, view, nofMatMul, matProd, Fin.tail,
      Fin.succ_zero_eq_one, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    cases A 0 0 0 <;> cases A 0 0 1 <;> cases A 1 0 0 <;> cases A 1 1 0 <;> decide
  · have h := Protocol.le_of_ecomplexityFun_nofMatMul_le (by decide : 2 ≤ 2) (0 : Fin 2) 0 hc
    norm_num at h
    omega

end CommunicationNOFGrolmuszTests
