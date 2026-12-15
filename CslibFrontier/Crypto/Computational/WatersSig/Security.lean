/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.WatersSig.Counting
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Waters (2005) Standard-Model Signatures: Adaptive EUF-CMA Security from CDH

This module proves asymptotic adaptive existential unforgeability (`SignatureScheme.EUFCMA`) of
the fixed-length scheme `watersSignatureScheme` under `P.G₀.CDH (fun n => PMF.pure (description n))`
alone—with no random oracle and no auxiliary hardness assumptions—and derives
arbitrary-length `WordSignatureScheme.EUFCMA` for `watersWordScheme` (`HashAndSign.scheme`) under
both `P.G₀.CDH` and a polynomial-time collision-resistant `HashFamily H`.

The fixed-length reduction follows Waters (EUROCRYPT 2005), §7.1 (construction) and §7.2, Theorem 2
together with the immediately following paragraph (p. 125; not yet verified against PDF, tracking in
#5293): the published Theorem 2 statement is phrased with a concrete decisional BDH bound, whereas
the following paragraph notes that an existential forgery solves CDH directly and that no artificial
abort is needed. Accordingly, `CDH.eufCma_watersSignatureScheme` formalizes that CDH claim via an
abort-free integer-programming counting reduction rather than the literal decisional-BDH formula
in Theorem 2, and is not yet registered in `CslibFrontierResults`
(primary-source PDF verification and registration deferred; tracking in #5293).

Source-to-Lean mapping and formalization-specific setup choices:
* Symmetric pairing (`§7.1`) ↦ `P : DecodablePairingGroupFamily` with `hSym : P.G₁ = P.G₀.self`.
* Group setup ↦ deterministic polynomial-time `description : ℕ → P.G₀.Desc` (`hDesc`) supplied as
  `fun n => PMF.pure (description n)` to `P.G₀.CDH`;
  `PrimeOrderGroupFamily.CDH.negligible_inv_order` ensures `K n * m n < P.G₀.order (description n)`
  for all sufficiently large `n`.
* Fixed message length (`§7.1`) ↦ `n`-bit `List Bool` messages at security parameter `n` via
  `SignatureScheme` (`watersWordScheme` lifts to arbitrary `List Bool` via `HashFamily H`).
* Admitted forgers ↦ uniform strict oracle-PPT word forgers (`IsOraclePPT (encProd encBits encBits)`
  in `SignatureScheme.EUFCMA`) with asymptotic `Negligible` success probability.
* Formalization-specific setup choices: saved-coin query budget `Q n`
  (`IsOraclePPTOn.exists_savedCoins`), dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)`, `P.G₀.sampleExp` exponent sampling, canonical word
  encoders/decoders with `DecodablePairingGroupFamily.elem₀OrZero`, and a pre-sampled signing
  randomness bank (`bank` of
  `Q` exponents) in `watersCDHWordAdversary`.

Given any uniform strict oracle-PPT forger `adversary : Forger`, `IsOraclePPTOn.exists_savedCoins`
extracts a saved-coin replay machine with query budget `Q n` polynomial in `n`. From `hCDH`,
`PrimeOrderGroupFamily.CDH.negligible_inv_order` establishes
`K n * m n < P.G₀.order (description n)` for all sufficiently large `n`, where `K n = dyadicSize n`
and `m n = dyadicSize (2 * Q n)`.

The explicit word-level CDH reduction embeds the DH challenge `(u = α • g, v = β • g)` into a
Waters public key via `(k, x', xs, y', ys)`:
* `u' = y' • g + (x' - k * m) • v` and `u_i = y_i • g + x_i • v`,
* signing queries `M` of length `n` with `F(M) ≠ 0` are answered using `BinaryGcd.modInv` as
  `(- J(M) * F(M)⁻¹) • u + r • H_W(M)` and `(- F(M)⁻¹) • u + r • g`, which matches the real signing
  distribution under the bijection `r ↦ r + α * F(M)⁻¹`,
* any fresh forgery `M*` with `F(M*) = 0` and `∀ M ∈ queried, F(M) ≠ 0` yields `(α * β) • g` via
  `cdhExtract_of_watersVerify`.

## Main results

* `Cslib.Crypto.Waters.CDH.eufCma_watersSignatureScheme`: adaptive `SignatureScheme.EUFCMA` of
  fixed-length `watersSignatureScheme` under `P.G₀.CDH` alone (unregistered CDH step following
  Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following paragraph, p. 125, not yet verified
  against PDF; not yet registered in `CslibFrontierResults`, tracking in #5293).
* `Cslib.Crypto.Waters.CDH.eufCma_watersWordScheme`: adaptive `WordSignatureScheme.EUFCMA` of
  `watersWordScheme` under `P.G₀.CDH` and `hH : HashFamily H` (Waters, EUROCRYPT 2005, §7.1, not
  yet verified against PDF; [KatzLindell2020], Theorem 13.4, p. 468, locator not verified;
  tracking in #5293).

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (Theorem 13.4, p. 468, locator not verified; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

section OrderGrowth

variable (F : PrimeOrderGroupFamily)

private theorem eventually_lt_order_of_cdh {description : ℕ → F.Desc}
    (hCDH : F.CDH fun n => PMF.pure (description n))
    {bound : ℕ → ℕ} (hbound : PolynomiallyBounded bound) :
    ∀ᶠ n in Filter.atTop, bound n < F.order (description n) := by
  have hneg : Negligible fun n => ((F.order (description n) : ℝ≥0))⁻¹ :=
    PrimeOrderGroupFamily.CDH.negligible_inv_order hCDH
  have hpoly : PolynomiallyBounded fun n => bound n + 1 := hbound.add (.const 1)
  have hev := hneg.eventually_le_inv_polynomial hpoly fun _ => Nat.succ_pos _
  filter_upwards [hev] with n hn
  have hord : (0 : ℝ) < F.order (description n) := by exact_mod_cast (F.prime_order _).pos
  have h1 : (1 : ℝ) / (F.order (description n) : ℝ) ≤ 1 / (bound n + 1 : ℝ) := by
    simpa [one_div] using hn
  have h2 : (bound n + 1 : ℝ) ≤ F.order (description n) :=
    (one_div_le_one_div hord (by positivity)).mp h1
  exact_mod_cast (by linarith : (bound n : ℝ) < F.order (description n))

end OrderGrowth

/-! ### Clamped natural Waters sums and polytime word arithmetic -/

private def watersFNatSumClampStep (cap : ℕ) (acc : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then min (acc + min p.2 cap) cap else acc

private def watersFNatSumClamp (m x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℕ :=
  let cap := (xs.length + 1) * m
  (msg.zip xs).foldl (watersFNatSumClampStep cap) (min x' cap)

private theorem foldl_waters_add_init {α : Type} (f : α → ℕ) (cond : α → Bool) (l : List α)
    (init : ℕ) :
    l.foldl (fun acc p => if cond p then acc + f p else acc) init =
      init + l.foldl (fun acc p => if cond p then acc + f p else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    cases cond a
    · exact ih init
    · simp only [↓reduceIte, zero_add]
      rw [ih (init + f a), ih (f a)]
      omega

private theorem foldl_watersFNatSumClamp_eq {m cap : ℕ} (hmcap : m ≤ cap) (msg : List Bool) :
    ∀ (xs : List ℕ) (init : ℕ),
      (∀ x ∈ xs, x < m) → init + xs.length * m ≤ cap →
      (msg.zip xs).foldl (watersFNatSumClampStep cap) init =
        init + (msg.zip xs).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 := by
  induction msg with
  | nil => intro xs init _ _; simp
  | cons b msg ih =>
    intro xs init hxs hle
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx : x < m := hxs x List.mem_cons_self
      have hxs' : ∀ y ∈ xs, y < m := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, Nat.succ_mul] at hle
      simp only [List.zip_cons_cons, List.foldl_cons, watersFNatSumClampStep]
      cases b with
      | false => exact ih xs init hxs' (by omega)
      | true =>
        simp only [↓reduceIte]
        have hmin1 : min x cap = x := Nat.min_eq_left (hx.le.trans hmcap)
        have hmin2 : min (init + x) cap = init + x := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2, ih xs (init + x) hxs' (by omega)]
        simp only [zero_add]
        rw [foldl_waters_add_init Prod.snd Prod.fst (msg.zip xs) x]
        omega

private theorem watersFNatSumClamp_eq {m x' : ℕ} (hx' : x' < m) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFNatSumClamp m x' xs msg = watersFNatSum x' xs msg := by
  unfold watersFNatSumClamp watersFNatSum
  have hmcap : m ≤ (xs.length + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_left m _
  have hle : x' + xs.length * m ≤ (xs.length + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  dsimp only
  rw [Nat.min_eq_left (hx'.le.trans hmcap)]
  exact foldl_watersFNatSumClamp_eq hmcap msg xs x' hxs hle

private theorem computableInPolyTime_watersFNatSumClamp {α : Type} {enc : α ↪ List Bool}
    {m x' : α → ℕ} {xs : α → List ℕ} {msg : α → List Bool}
    (hm : ComputableInPolyTime m enc encNat) (hx' : ComputableInPolyTime x' enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersFNatSumClamp (m a) (x' a) (xs a) (msg a)) enc encNat := by
  let cap (a : α) : ℕ := ((xs a).length + 1) * m a
  have hcap : ComputableInPolyTime cap enc encNat := by realize_ppt [cap]
  have hinit : ComputableInPolyTime (fun a => min (x' a) (cap a)) enc encNat :=
    ComputableInPolyTime.binary_min' hx' hcap
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Bool × ℕ => watersFNatSumClampStep q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) (encProd encBool encNat)) encNat := by
    let Es := encProd (encProd encNat encNat) (encProd encBool encNat)
    have hbr := ComputableInPolyTime.binary_min'
      ((by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.1.2)
          Es encNat).binary_add'
        (ComputableInPolyTime.binary_min'
          (by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.2.2) Es encNat)
          (by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.1.1) Es encNat)))
      (by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.1.1) Es encNat)
    exact ((by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.2.1)
        Es encBool).ite hbr
      (by realize_ppt : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool × ℕ => q.1.2)
        Es encNat)).of_enc_eq fun _ => rfl
  refine @ComputableInPolyTime.foldlWith_nat_le α (Bool × ℕ) ℕ enc (encProd encBool encNat)
    (encList (encProd encBool encNat)) encNat _ _ cap (fun a => (msg a).zip (xs a))
    (fun a => min (x' a) (cap a)) cap watersFNatSumClampStep
    hcap (by realize_ppt) hinit hcap hstep
    (fun a => Nat.min_le_right _ _) (fun a acc p _ hacc => ?_)
  dsimp only [watersFNatSumClampStep]
  split_ifs
  · exact Nat.min_le_right _ _
  · exact hacc

private theorem computableInPolyTime_watersJMod {α : Type} {enc : α ↪ List Bool}
    {y' p : α → ℕ} {ys : α → List ℕ} {msg : α → List Bool}
    (hy' : ComputableInPolyTime y' enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hpPos : ∀ a, 0 < p a) :
    ComputableInPolyTime (fun a => watersJMod (y' a) (ys a) (p a) (msg a)) enc encNat := by
  let stepFn (pVal acc : ℕ) (t : Bool × ℕ) : ℕ := if t.1 then (acc + t.2) % pVal else acc
  refine @ComputableInPolyTime.foldlWith_nat_le α (Bool × ℕ) ℕ enc (encProd encBool encNat)
    (encList (encProd encBool encNat)) encNat _ _ p (fun a => (msg a).zip (ys a))
    (fun a => y' a % p a) p stepFn hp (by realize_ppt) (by realize_ppt) hp
    (by realize_ppt [stepFn])
    (fun a => (Nat.mod_lt _ (hpPos a)).le) (fun a acc t _ hacc => ?_)
  dsimp only [stepFn]
  split_ifs
  · exact (Nat.mod_lt _ (hpPos a)).le
  · exact hacc

@[local fun_prop] private theorem computableInPolyTime_watersJMod_order
    (P : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → P.Desc} {y' : α → ℕ} {ys : α → List ℕ} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.encDesc)
    (hy' : ComputableInPolyTime y' enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersJMod (y' a) (ys a) (P.order (d a)) (msg a))
      enc encNat :=
  computableInPolyTime_watersJMod hy' hys (P.computableInPolyTime_order.comp hd) hmsg
    fun a => (P.prime_order (d a)).pos

private def watersFMod (m k x' : ℕ) (xs : List ℕ) (p : ℕ) (msg : List Bool) : ℕ :=
  (watersFNatSumClamp m x' xs msg + (p - (k * m) % p)) % p

@[local fun_prop] private theorem computableInPolyTime_watersFMod {α : Type} {enc : α ↪ List Bool}
    {m k x' p : α → ℕ} {xs : α → List ℕ} {msg : α → List Bool}
    (hm : ComputableInPolyTime m enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hx' : ComputableInPolyTime x' enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersFMod (m a) (k a) (x' a) (xs a) (p a) (msg a))
      enc encNat := by
  have _ := computableInPolyTime_watersFNatSumClamp hm hx' hxs hmsg
  realize_ppt [watersFMod]

private theorem watersFMod_cast_eq {p m k x' : ℕ} (hp : 0 < p)
    (hx' : x' < m) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    (watersFMod m k x' xs p msg : ZMod p) = (watersF m k x' xs msg : ZMod p) := by
  have : NeZero p := ⟨hp.ne'⟩
  unfold watersFMod watersF
  rw [watersFNatSumClamp_eq hx' xs hxs msg, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg]
  push_cast
  ring

private theorem watersFMod_eq_zero_iff {p n K m k x' : ℕ} (hp : K * m ≤ p) (hm : 0 < m)
    (hk : k < K) (hnK : n < K) (hx' : x' < m) (xs : List ℕ) (hlen : xs.length = n)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFMod m k x' xs p msg = 0 ↔ watersF m k x' xs msg = 0 := by
  have hpPos : 0 < p :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) hm) hp
  have hlt : watersFMod m k x' xs p msg < p := Nat.mod_lt _ hpPos
  rw [← watersF_intCast_eq_zero_iff hp hk hnK hx' xs hlen hxs msg,
    ← watersFMod_cast_eq hpPos hx' xs hxs msg]
  have : NeZero p := ⟨hpPos.ne'⟩
  constructor
  · intro h; simp [h]
  · intro hz
    have hdvd : p ∣ watersFMod m k x' xs p msg := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt

/-! ### Algebraic Waters simulator identities -/

section SimAlgebra

variable (P : DecodablePairingGroupFamily)

private theorem watersHashElem_watersSim_eq (d : P.G₀.Desc) (k m x' : ℕ)
    (β y' : ZMod (P.G₀.order d)) :
    ∀ (ys : List (ZMod (P.G₀.order d))) (xs : List ℕ) (msg : List Bool),
      ys.length = xs.length →
      watersHashElem P d
        ((y' + β * (((x' : ℕ) : ZMod (P.G₀.order d)) - (k : ZMod (P.G₀.order d)) * m)) •
          P.G₀.generator d)
        ((ys.zip xs).map fun p => (p.1 + β * (p.2 : ZMod (P.G₀.order d))) • P.G₀.generator d)
        msg =
      (watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod (P.G₀.order d))) •
        P.G₀.generator d := by
  intro ys xs msg hlen
  induction msg generalizing x' y' ys xs with
  | nil =>
    simp [watersHashElem, watersJ, watersF, watersFNatSum]
  | cons b msg ih =>
    cases ys with
    | nil =>
      have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hx
      simp [watersHashElem, watersJ, watersF, watersFNatSum]
    | cons y0 ys =>
      cases xs with
      | nil => simp at hlen
      | cons x0 xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.map_cons, watersHashElem, List.foldl_cons, watersJ]
        cases b with
        | false =>
          have hstep := ih x' y' ys xs hlen
          simp only [watersHashElem, watersJ] at hstep
          simpa only [watersF, watersFNatSum, List.zip_cons_cons, List.foldl_cons,
            Bool.false_eq_true, ↓reduceIte] using hstep
        | true =>
          have hstep := ih (x' + x0) (y' + y0) ys xs hlen
          simp only [watersHashElem, watersJ] at hstep
          have hsmul : ((y' + β * ((x' : ZMod (P.G₀.order d)) - k * m)) • P.G₀.generator d +
              (y0 + β * (x0 : ZMod (P.G₀.order d))) • P.G₀.generator d) =
              ((y' + y0 + β * (((x' + x0 : ℕ) : ZMod (P.G₀.order d)) - k * m)) •
                P.G₀.generator d) := by
            rw [← add_smul]
            congr 1
            push_cast
            ring
          have hfEq : watersF m k (x' + x0) xs msg = watersF m k x' (x0 :: xs) (true :: msg) := by
            simp only [watersF, watersFNatSum, List.zip_cons_cons, List.foldl_cons, ↓reduceIte,
              zero_add]
            rw [foldl_waters_add_init Prod.snd Prod.fst (msg.zip xs) x0]
            push_cast
            ring
          simpa only [↓reduceIte, hsmul, hfEq] using hstep

end SimAlgebra

/-! ### Deterministic word-level Waters simulator and polytime certificates -/

private structure WatersSimParams where
  k : ℕ
  modM : ℕ
  xPrime : ℕ
  xs : List ℕ
  yPrime : ℕ
  ys : List ℕ

private enc_structure encWatersSimParams : WatersSimParams where
  k : encNat,
  modM : encNat,
  xPrime : encNat,
  xs : (encList encNat),
  yPrime : encNat,
  ys : (encList encNat)

private structure WatersSimCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  leftWord : List Bool
  pkWord : List Bool
  uPrimeWord : List Bool
  uWords : List (List Bool)
  forgerCoins : List Bool
  params : WatersSimParams
  bank : List ℕ

private enc_structure encWatersSimCaller (P : PairingGroupFamily) : WatersSimCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftWord : encBits,
  pkWord : encBits,
  uPrimeWord : encBits,
  uWords : (encList encBits),
  forgerCoins : encBits,
  params : encWatersSimParams,
  bank : (encList encNat)

private def watersSimReplyWord (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) (r : ℕ) : List Bool :=
  let d := caller.groupParameters
  let p := P.G₀.order d
  let fMod := watersFMod caller.params.modM caller.params.k caller.params.xPrime
    caller.params.xs p msg
  if fMod == 0 then []
  else
    let rMod := r % p
    let jMod := watersJMod caller.params.yPrime caller.params.ys (P.G₀.order d) msg
    let fInv := BinaryGcd.modInv fMod p
    let uSafe := P.elem₀OrZero d caller.leftWord
    let hWord := watersHashWord P d caller.uPrimeWord caller.uWords msg
    let negJFInv := (p - (jMod * fInv) % p) % p
    let negFInv := (p - fInv % p) % p
    let σ₁Word := P.G₀.add (d, P.G₀.smul (d, negJFInv, uSafe), P.G₀.smul (d, rMod, hWord))
    let σ₂Word := P.G₀.add (d, P.G₀.smul (d, negFInv, uSafe),
      P.G₀.smul (d, rMod, P.G₀.encode d (P.G₀.generator d)))
    encWatersSig ⟨σ₁Word, σ₂Word⟩

private theorem computableInPolyTime_watersSimReplyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : WatersSimCaller P.toPairingGroupFamily × List Bool × ℕ =>
        watersSimReplyWord P q.1 q.2.1 q.2.2)
      (encProd (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits encNat)) encBits := by
  realize_ppt [watersSimReplyWord]

private def watersSimWordStep (P : DecodablePairingGroupFamily)
    (caller : WatersSimCaller P.toPairingGroupFamily) (request : Unit × List Bool)
    (remaining : List ℕ) : List Bool × List ℕ :=
  if request.2.length == caller.secParam then
    (watersSimReplyWord P caller request.2
      (remaining.headD 0 % P.G₀.order caller.groupParameters), remaining.tail)
  else
    ([], remaining)

private theorem computableInPolyTime_watersSimWordStep (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : WatersSimCaller P.toPairingGroupFamily × (Unit × List Bool) × List ℕ =>
        watersSimWordStep P q.1 q.2.1 q.2.2)
      (encHandlerCall (encWatersSimCaller P.toPairingGroupFamily) (encFinEnum Unit)
        (encList encNat))
      (encProd encBits (encList encNat)) := by
  have _ := computableInPolyTime_watersSimReplyWord P
  realize_ppt [encHandlerCall, watersSimWordStep]

private noncomputable def watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (caller : WatersSimCaller P.toPairingGroupFamily) : ProbComp (List Bool × List ℕ) :=
  (ProbOracleComp.runState
    (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      caller.forgerCoins (encProd encUnary encBits (caller.secParam, caller.pkWord)))
    (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank

private theorem isPPTOn_watersSimReplay (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    IsPPTOn (encWatersSimCaller P.toPairingGroupFamily) (encProd encBits (encList encNat))
      (watersSimReplay P machine) := by
  unfold watersSimReplay
  obtain ⟨cR, dR, hlenR⟩ := (computableInPolyTime_watersSimReplyWord P).polyBounded_length.exists_le
  let argLen (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    2 * ((encWatersSimCaller P.toPairingGroupFamily caller).length + 2 * msg.length +
      (encNat (P.G₀.order caller.groupParameters)).length + 8)
  let resources (caller : WatersSimCaller P.toPairingGroupFamily) (msg : List Bool) : ℕ :=
    cR * (argLen caller msg + 1) ^ dR
  refine IsOraclePPTOn.isPPTOn_runState machine.isOraclePPTOn_runCoins
    (prepare := fun c : WatersSimCaller P.toPairingGroupFamily =>
      (c.forgerCoins, encProd encUnary encBits (c.secParam, c.pkWord)))
    (by realize_ppt) (computableInPolyTime_watersSimWordStep P).isPPTOn
    (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (resources := resources)
    (by realize_ppt [resources, argLen]) ?_
  intro caller request state _ result hres
  obtain rfl : result = watersSimWordStep P caller request state := by
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres
  dsimp only [watersSimWordStep]
  split_ifs with hcond
  · refine ⟨trivial, ?_, ?_⟩
    · let rMod := state.headD 0 % P.G₀.order caller.groupParameters
      have hordPos : 0 < P.G₀.order caller.groupParameters := (P.G₀.prime_order _).pos
      have hrLe : (encNat rMod).length ≤ (encNat (P.G₀.order caller.groupParameters)).length :=
        length_encNat_mono (Nat.mod_lt _ hordPos).le
      refine (hlenR (caller, request.2, rMod)).trans
        (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR))
      dsimp only [argLen]
      enc_len
    · exact (length_encList_sublist encNat state.tail_sublist).trans (Nat.le_add_right _ _)
  · exact ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩

private def watersCDHWordFinish (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (params : WatersSimParams) (outWord : List Bool) : List Bool :=
  let p := P.G₀.order d
  let outPair := (Decoder.bits.pair Decoder.bits).decode outWord
  let sig := watersSigDecoder.decode outPair.2
  let σ₁Safe := P.elem₀OrZero d sig.sig1Word
  let σ₂Safe := P.elem₀OrZero d sig.sig2Word
  let jMod := watersJMod params.yPrime params.ys (P.G₀.order d) outPair.1
  let negJ := (p - jMod % p) % p
  P.G₀.add (d, σ₁Safe, P.G₀.smul (d, negJ, σ₂Safe))

private theorem computableInPolyTime_watersCDHWordFinish (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : P.G₀.Desc × WatersSimParams × List Bool =>
        watersCDHWordFinish P q.1 q.2.1 q.2.2)
      (encProd P.G₀.encDesc (encProd encWatersSimParams encBits)) encBits := by
  realize_ppt [watersCDHWordFinish]

/-! ### Key-size and query-budget bounds -/

private def watersPKLenBound (e n : ℕ) : ℕ :=
  2 * n + 6 * e + n * (2 * e + 1) + 16

private theorem length_watersPK_le_of_bound {n e : ℕ} {g1 g2 u' : List Bool} {us : List (List Bool)}
    (hg1 : g1.length ≤ e) (hg2 : g2.length ≤ e) (hu' : u'.length ≤ e)
    (husLen : us.length = n) (hus : ∀ u ∈ us, u.length ≤ e) :
    (encWatersPK ⟨n, g1, g2, u', us⟩).length ≤ watersPKLenBound e n := by
  have hlist : (encList encBits us).length ≤ n * (2 * e + 1) :=
    length_encList_le_mul encBits husLen.le fun u hu => by
      simpa only [encBits_apply] using hus u hu
  dsimp only [watersPKLenBound]
  enc_len [encWatersPK_apply]

/-- Replay query and coin-length budget `Q` for a `WatersSig` forger at security parameter `n`. -/
def watersQueryBudget (cCoins degCoins cEnc kEnc : ℕ) (n descLen : ℕ) : ℕ :=
  let e := cEnc * (descLen + 1) ^ kEnc
  cCoins * (2 * n + 2 + watersPKLenBound e n) ^ degCoins

/-- `watersQueryBudget` is polynomial-time computable in unary `n` when `description` is
polynomial-time computable. -/
theorem computableInPolyTime_watersQueryBudget (P : PrimeOrderGroupFamily)
    {description : ℕ → P.Desc} (hDesc : ComputableInPolyTime description encUnary P.encDesc)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ComputableInPolyTime
      (fun n => watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.encDesc (description n)).length)
      encUnary encUnary := by
  realize_ppt [watersQueryBudget, watersPKLenBound]

private theorem waters_coinsLen_le_budget (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (g₁ g₂ u' : P.G₀.Carrier (description n)) (us : List (P.G₀.Carrier (description n)))
    (hus : us.length = n) :
    let d := description n
    let pkWord := encWatersPK ⟨n, P.G₀.encode d g₁, P.G₀.encode d g₂, P.G₀.encode d u',
      us.map (P.G₀.encode d)⟩
    cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins ≤
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length := by
  intro d pkWord
  have he (x : P.G₀.Carrier d) :
      (P.G₀.encode d x).length ≤ cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := hlen d x
  have hpkBound := @length_watersPK_le_of_bound n
    (cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc) (P.G₀.encode d g₁)
    (P.G₀.encode d g₂) (P.G₀.encode d u') (us.map (P.G₀.encode d))
    (he _) (he _) (he _) (by simpa using hus)
    (fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact he _)
  dsimp only [pkWord]
  refine Nat.mul_le_mul_left cCoins (Nat.pow_le_pow_left ?_ degCoins)
  enc_len

/-! ### Explicit PPT word-level CDH adversary -/

private structure WatersSimPKInput (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  groupParameters : F.Desc
  uWord : List Bool
  vWord : List Bool
  params : WatersSimParams

private enc_structure encWatersSimPKInput (F : PrimeOrderGroupFamily) : WatersSimPKInput F where
  secParam : encUnary,
  groupParameters : (F.encDesc),
  uWord : encBits,
  vWord : encBits,
  params : encWatersSimParams

private def watersSimPKWord (P : DecodablePairingGroupFamily) (q : WatersSimPKInput P.G₀) :
    List Bool :=
  let d := q.groupParameters
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let uSafe := P.elem₀OrZero d q.uWord
  let vSafe := P.elem₀OrZero d q.vWord
  let p := P.G₀.order d
  let kmMod := (q.params.k * q.params.modM) % p
  let x'NegKm := (q.params.xPrime % p + (p - kmMod)) % p
  let u'Word := P.G₀.add (d, P.G₀.smul (d, q.params.yPrime, gWord),
    P.G₀.smul (d, x'NegKm, vSafe))
  let uWords := (q.params.ys.zip q.params.xs).map fun pPair =>
    P.G₀.add (d, P.G₀.smul (d, pPair.1, gWord), P.G₀.smul (d, pPair.2, vSafe))
  encWatersPK ⟨q.secParam, uSafe, vSafe, u'Word, uWords⟩

@[local fun_prop] private theorem computableInPolyTime_watersSimPKWord
    (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (watersSimPKWord P) (encWatersSimPKInput P.G₀) encBits := by
  realize_ppt [watersSimPKWord]

/-- Explicit word-level CDH reduction adversary extracted from a saved-coin realization
`(machine, cCoins, degCoins)` of a `WatersSig` forger. -/
noncomputable def watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    ℕ → P.G₀.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n input => do
    let (d, uWord, vWord) := input
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let m := dyadicSize (2 * Q)
    let k ← ProbComp.sampleDyadicIndex n
    let x' ← ProbComp.sampleDyadicIndex (2 * Q)
    let xs ← (ProbComp.sampleDyadicIndex (2 * Q)).replicate n
    let y' ← P.G₀.sampleExp n d
    let ys ← (P.G₀.sampleExp n d).replicate n
    let params : WatersSimParams := ⟨k, m, x', xs, y', ys⟩
    let pkWord := watersSimPKWord P ⟨n, d, uWord, vWord, params⟩
    let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
    let forgerCoins ← BitString.sampleList coinsLen
    let bank ← (P.G₀.sampleExp n d).replicate Q
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, uWord, pkWord,
        (watersPKDecoder.decode pkWord).uPrimeWord,
        (watersPKDecoder.decode pkWord).uWords,
        forgerCoins, params, bank⟩
    let simRes ← watersSimReplay P machine caller
    return watersCDHWordFinish P d params simRes.1

/-- `watersCDHWordAdversary` is uniformly strict PPT on `P.G₀.encWordCDHInput`. -/
theorem isPPTOn_watersCDHWordAdversary (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {kPT : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc : ℕ) :
    IsPPTOn P.G₀.encWordCDHInput encBits (fun x =>
      watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc x.1 x.2) := by
  have _ := isPPTOn_watersSimReplay P machine
  have _ := computableInPolyTime_watersCDHWordFinish P
  have _ : IsPPTOn encUnary encNat ProbComp.sampleDyadicIndex :=
    ((Probability.isPPTOn_sampleDyadicIndex (ComputableInPolyTime.id' (encIn := encUnary))).map
      ComputableInPolyTime.unary_to_binary).congr fun _ => by simp
  have _ : ComputableInPolyTime dyadicSize encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.unary_dyadicSize
  realize_ppt [watersCDHWordAdversary, watersQueryBudget, watersPKLenBound,
    PrimeOrderGroupFamily.encWordCDHInput]

/-! ### Oracle pre-sampling and online simulation equivalences -/

private theorem presample_when_len
    {α γ σ R : Type} (consume : List Bool → Bool) (dflt : R)
    (step : List Bool → σ → R → List Bool × σ) (μ : PMF R)
    (prog : FunctionOracleComp Unit α) (N : ℕ)
    (hbound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog N)
    (st : σ) (cont : α × σ → PMF γ) :
    ((PMF.iid μ N).bind fun rs =>
      (ProbOracleComp.runWith (fun req s =>
        if consume req.2 then
          let p := step req.2 s.1 (s.2.headD dflt)
          PMF.pure (p.1, (p.2, s.2.tail))
        else PMF.pure ([], s)) prog (st, List.ofFn rs)).bind fun res =>
          cont (res.1, res.2.1)) =
    (ProbOracleComp.runWith (fun req s =>
      if consume req.2 then
        μ.bind fun r =>
          let p := step req.2 s r
          PMF.pure (p.1, p.2)
      else PMF.pure ([], s)) prog st).bind cont := by
  let selected : ℕ ⊕ (Unit × List Bool) → Bool := Sum.elim (fun _ => false) (fun q => consume q.2)
  have hcost : OracleComp.IsCostBounded (fun q => (selected q).toNat) prog N :=
    hbound.of_le fun q => by
      cases q with
      | inl _ => simp [selected]
      | inr req => cases h : consume req.2 <;> simp [selected, h]
  let oracle : R → (q : ℕ ⊕ (Unit × List Bool)) →
      StateT σ PMF (probOracleSpec (fun _ : Unit × List Bool => List Bool) q) :=
    fun r q s => match q with
      | .inl k => (StateT.lift (ProbComp.unifOracle k) s : PMF _)
      | .inr req => if consume req.2 then PMF.pure (step req.2 s r) else PMF.pure ([], s)
  have hkey := OracleComp.IsCostBounded.run_interpret_presample_when selected hcost μ dflt oracle st
  have hsaved : OracleComp.withSampleListWhen selected dflt oracle =
      OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun req s => if consume req.2 then
          let p := step req.2 s.1 (s.2.headD dflt)
          PMF.pure (p.1, (p.2, s.2.tail))
        else PMF.pure ([], s)) := by
    funext q s
    rcases q with k | req
    · simp [OracleComp.withSampleListWhen, selected, oracle, OracleComp.sumHandler, StateT.lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]
    · by_cases hc : consume req.2
      · simp [OracleComp.withSampleListWhen, OracleComp.withSampleList, selected, oracle,
          OracleComp.sumHandler, hc, PMF.monad_map_eq_map]
      · simp [OracleComp.withSampleListWhen, selected, oracle, OracleComp.sumHandler, hc]
  have honline : (fun q state => if selected q then μ.bind fun v => oracle v q state
        else oracle dflt q state) =
      OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun req s => if consume req.2 then
          μ.bind fun r =>
            let p := step req.2 s r
            PMF.pure (p.1, p.2)
        else PMF.pure ([], s)) := by
    funext q s
    rcases q with k | req
    · rfl
    · by_cases hc : consume req.2 <;> simp [selected, oracle, OracleComp.sumHandler, hc]
  rw [hsaved, honline, ← ProbOracleComp.runWith_eq_run_interpret] at hkey
  have hkey2 : ((PMF.iid μ N).bind fun rs =>
      (ProbOracleComp.runWith (fun req s =>
        if consume req.2 then
          let p := step req.2 s.1 (s.2.headD dflt)
          PMF.pure (p.1, (p.2, s.2.tail))
        else PMF.pure ([], s)) prog (st, List.ofFn rs)).map
          fun res => (res.1, res.2.1)) =
      ProbOracleComp.runWith (fun req s =>
        if consume req.2 then
          μ.bind fun r =>
            let p := step req.2 s r
            PMF.pure (p.1, p.2)
        else PMF.pure ([], s)) prog st := by
    simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.bind_map, Function.comp_def] using
      hkey
  have hcont := congrArg (fun ν => ν.bind cont) hkey2
  simpa only [PMF.bind_bind, PMF.map_bind, ← PMF.bind_pure_comp, Function.comp_def,
    PMF.pure_bind] using hcont

private theorem runWith_realOnline_props {α : Type} (n : ℕ)
    (ansLaw : List Bool → PMF (List Bool))
    (prog : OracleComp (unifSpec ⊕ₒ fun _ : Unit × List Bool => List Bool) α)
    {N : ℕ} (hbound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog N)
    {res : α} {queried : List (List Bool)}
    (hmem : (res, queried) ∈ (ProbOracleComp.runWith (fun req q =>
      if req.2.length == n then (ansLaw req.2).map (fun ans => (ans, req.2 :: q))
      else PMF.pure ([], q)) prog []).support) :
    (∀ M ∈ queried, M.length = n) ∧ queried.length ≤ N := by
  have hlen : ∀ M ∈ queried, M.length = n := by
    refine ProbOracleComp.runWith_invariant _ (fun q => ∀ M ∈ q, M.length = n) ?_ prog []
      (fun _ h => False.elim (List.not_mem_nil h)) res queried hmem
    intro req q hq ans q' h1
    split_ifs at h1 with hlenReq
    · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨_, _, _, rfl⟩
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM'
      · exact beq_iff_eq.mp hlenReq
      · exact hq M hM'
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
      rcases h1 with ⟨_, rfl⟩
      exact hq
  have hcount : queried.length ≤ N := by
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    refine (OracleComp.IsCostBounded.measure_le hbound _ List.length
      (fun x q ans q' hx => ?_) hmem).trans_eq (by simp)
    cases x with
    | inl j =>
      supp_cases hx [OracleComp.sumHandler, StateT.lift]
      simp
    | inr req =>
      simp only [OracleComp.sumHandler] at hx
      split_ifs at hx
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨_, _, _, rfl⟩
        simp
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨_, rfl⟩
        simp
  exact ⟨hlen, hcount⟩

/-! ### Main EUF-CMA reduction and theorems -/

private def watersRealSigWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (u' : P.G₀.Carrier d) (us : List (P.G₀.Carrier d))
    (msg : List Bool) (r : ZMod (P.G₀.order d)) : List Bool :=
  let g := P.G₀.generator d
  encWatersSig ⟨P.G₀.encode d ((α * β) • g + r • watersHashElem P d u' us msg),
    P.G₀.encode d (r • g)⟩

private theorem eval_watersSign_eq_realSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n a b α' : ℕ) (αs : List ℕ) (msg : List Bool) :
    let d := description n
    let g := P.G₀.generator d
    let sk := (watersKeyPairOfExps P n d a b α' αs).2
    ProbComp.eval (watersSign P description sk msg) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (watersRealSigWord P d (a : ZMod (P.G₀.order d)) (b : ZMod (P.G₀.order d))
          ((α' : ZMod (P.G₀.order d)) • g)
          (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • g) msg (r : ZMod (P.G₀.order d))) := by
  intro d g sk
  dsimp only [sk, watersSign, watersKeyPairOfExps]
  rw [watersSKDecoder.decode_enc]
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [watersRealSigWord, d, g]
  have hus : (αs.map fun αi => P.G₀.smul (description n, αi,
      P.G₀.encode (description n) (P.G₀.generator (description n)))) =
      (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order (description n))) •
        P.G₀.generator (description n)).map (P.G₀.encode (description n)) := by
    rw [List.map_map]
    refine List.map_congr_left fun αi _ => ?_
    dsimp only [Function.comp_def]
    exact P.G₀.smul_encode _ _ _
  rw [P.G₀.smul_encode, P.G₀.smul_encode, hus, watersHashWord_encode_eq,
    DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.add_encode,
    P.G₀.smul_encode]
  simp only [Nat.cast_mul]

private theorem watersSimPKWord_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (α β y' : ZMod (P.G₀.order d)) (ys : List (ZMod (P.G₀.order d)))
    (k m x' : ℕ) (xs : List ℕ) :
    let g := P.G₀.generator d
    let p := P.G₀.order d
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    watersSimPKWord P ⟨n, d, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      ⟨k, m, x', xs, y'.val, ys.map ZMod.val⟩⟩ =
      encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
        P.G₀.encode d u', us.map (P.G₀.encode d)⟩ := by
  intro g p u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have hkm : (((x' % p + (p - (k * m) % p)) % p : ℕ) : ZMod p) =
      (x' : ZMod p) - (k : ZMod p) * m := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod]
    push_cast; ring
  have hu' : P.G₀.add (d, P.G₀.smul (d, y'.val, P.G₀.encode d g),
      P.G₀.smul (d, (x' % p + (p - (k * m) % p)) % p,
        P.elem₀OrZero d (P.G₀.encode d (β • g)))) = P.G₀.encode d u' := by
    rw [DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.smul_encode,
      P.G₀.add_encode, ZMod.natCast_zmod_val, smul_smul, hkm, ← add_smul, mul_comm _ β]
  have hus : ((ys.map ZMod.val).zip xs).map (fun pPair =>
      P.G₀.add (d, P.G₀.smul (d, pPair.1, P.G₀.encode d g),
        P.G₀.smul (d, pPair.2, P.elem₀OrZero d (P.G₀.encode d (β • g))))) =
      us.map (P.G₀.encode d) := by
    dsimp only [us]
    rw [List.zip_map_left, List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_def, Prod.map, id_eq, DecodablePairingGroupFamily.elem₀OrZero_encode,
      P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val, smul_smul]
    rw [← add_smul, mul_comm _ β]
  dsimp only [watersSimPKWord, g]
  rw [hu', hus, DecodablePairingGroupFamily.elem₀OrZero_encode,
    DecodablePairingGroupFamily.elem₀OrZero_encode]

private theorem watersSimReplyWord_eq_realSig (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n K m k x' : ℕ) (xs : List ℕ)
    (hOrd : K * m < P.G₀.order d) (hm : 0 < m) (hk : k < K) (hnK : n < K)
    (hx' : x' < m) (hlenxs : xs.length = n) (hxs : ∀ x ∈ xs, x < m)
    (α β y' : ZMod (P.G₀.order d)) (ys : List (ZMod (P.G₀.order d))) (hlenys : ys.length = n)
    (caller : WatersSimCaller P.toPairingGroupFamily) (hgrp : caller.groupParameters = d)
    (hleft : caller.leftWord = P.G₀.encode d (α • P.G₀.generator d))
    (hu' : caller.uPrimeWord = P.G₀.encode d ((y' + β * ((x' : ZMod (P.G₀.order d)) -
      (k : ZMod (P.G₀.order d)) * m)) • P.G₀.generator d))
    (hus : caller.uWords = ((ys.zip xs).map fun q =>
      (q.1 + β * (q.2 : ZMod (P.G₀.order d))) • P.G₀.generator d).map (P.G₀.encode d))
    (hpar : caller.params = ⟨k, m, x', xs, y'.val, ys.map ZMod.val⟩)
    (msg : List Bool) (hf : watersF m k x' xs msg ≠ 0) (ρ : ZMod (P.G₀.order d)) :
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let shift := α * (watersF m k x' xs msg : ZMod p)⁻¹
    watersSimReplyWord P caller msg (ρ + shift).val =
      watersRealSigWord P d α β u' us msg ρ := by
  intro p g u' us shift
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  let fMod := watersFMod m k x' xs p msg
  have hfMod : fMod ≠ 0 :=
    mt (watersFMod_eq_zero_iff hOrd.le hm hk hnK hx' xs hlenxs hxs msg).mp hf
  have hflt : fMod < p := Nat.mod_lt _ hpPos
  have hcop : Nat.Coprime fMod p := ((P.G₀.prime_order d).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hfMod) hflt)).symm
  have hfCast : (fMod : ZMod p) = (watersF m k x' xs msg : ZMod p) :=
    watersFMod_cast_eq hpPos hx' xs hxs msg
  have hfZ : (watersF m k x' xs msg : ZMod p) ≠ 0 := by
    rw [← hfCast]; intro hz
    exact hfMod (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff fMod p).mp hz) hflt)
  have hfInv : (BinaryGcd.modInv fMod p : ZMod p) = (watersF m k x' xs msg : ZMod p)⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpPos hcop, ZMod.natCast_zmod_val, hfCast]
  have hj : (watersJMod y'.val (ys.map ZMod.val) p msg : ZMod p) = watersJ y' ys msg := by
    rw [watersJMod_cast_eq, ZMod.natCast_zmod_val, List.map_map]
    simp [Function.comp_def]
  have hhash : watersHashWord P d caller.uPrimeWord caller.uWords msg = P.G₀.encode d
      ((watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod p)) • g) := by
    rw [hu', hus, watersHashWord_encode_eq]
    exact congrArg (P.G₀.encode d)
      (watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm))
  have hhash' : watersHashElem P d u' us msg =
      (watersJ y' ys msg + β * (watersF m k x' xs msg : ZMod p)) • g :=
    watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm)
  dsimp only [watersSimReplyWord, watersRealSigWord]
  rw [hgrp, hpar, hleft, show (fMod == 0) = false from beq_false_of_ne hfMod]
  simp only [Bool.false_eq_true, ↓reduceIte, DecodablePairingGroupFamily.elem₀OrZero_encode,
    P.G₀.smul_encode, P.G₀.add_encode, hhash, hhash']
  congr 2
  · rw [smul_smul, smul_smul, ← add_smul]
    conv_rhs => rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • P.G₀.generator d) ?_)
    dsimp only [p] at hfInv hj ⊢
    simp only [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val, Nat.cast_mul]
    rw [hfInv, hj]
    dsimp only [shift]
    field_simp [hfZ]; ring
  · rw [smul_smul, ← add_smul]
    refine congrArg (P.G₀.encode d) (congrArg (fun s : ZMod p => s • P.G₀.generator d) ?_)
    dsimp only [p] at hfInv ⊢
    simp only [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val]
    rw [hfInv]
    dsimp only [shift]
    ring

private theorem watersCDHWordFinish_eq_cdh (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc) (n k m x' : ℕ) (xs : List ℕ)
    (hlenxs : xs.length = n) (α β y' : ZMod (P.G₀.order (description n)))
    (ys : List (ZMod (P.G₀.order (description n)))) (hlenys : ys.length = n)
    (msg sigWord outWord : List Bool) (hpair : (Decoder.bits.pair Decoder.bits).decode outWord =
      (msg, sigWord)) (hf : watersF m k x' xs msg = 0)
    (hver : watersVerify P description
      (encWatersPK ⟨n, P.G₀.encode (description n) (α • P.G₀.generator (description n)),
        P.G₀.encode (description n) (β • P.G₀.generator (description n)),
        P.G₀.encode (description n) ((y' + β * ((x' : ZMod (P.G₀.order (description n))) -
          (k : ZMod (P.G₀.order (description n))) * m)) • P.G₀.generator (description n)),
        ((ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order (description n)))) •
          P.G₀.generator (description n)).map (P.G₀.encode (description n))⟩)
      msg sigWord = true) :
    watersCDHWordFinish P (description n) ⟨k, m, x', xs, y'.val, ys.map ZMod.val⟩ outWord =
      P.G₀.encode (description n) ((α * β) • P.G₀.generator (description n)) := by
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  have hhash : watersHashElem P d
      ((y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g)
      ((ys.zip xs).map fun q => (q.1 + β * (q.2 : ZMod p)) • g) msg =
      watersJ y' ys msg • g := by
    dsimp only [g]
    rw [watersHashElem_watersSim_eq P d k m x' β y' ys xs msg (hlenys.trans hlenxs.symm), hf]
    simp
  obtain ⟨σ₁, σ₂, hsigDec, hextract⟩ :=
    cdhExtract_of_watersVerify P hSym description n α β (watersJ y' ys msg) _ _ msg sigWord
      hhash hver
  have hj : (watersJMod y'.val (ys.map ZMod.val) p msg : ZMod p) = watersJ y' ys msg := by
    rw [watersJMod_cast_eq, ZMod.natCast_zmod_val, List.map_map]
    simp [Function.comp_def]
  dsimp only [watersCDHWordFinish]
  rw [hpair, hsigDec, DecodablePairingGroupFamily.elem₀OrZero_encode,
    DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.add_encode,
    ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, hj, neg_smul, ← sub_eq_add_neg, hextract]

private theorem watersJMod_mod_eq {p : ℕ} (hp : 0 < p) (y' : ℕ) (ys : List ℕ) (msg : List Bool) :
    watersJMod (y' % p) (ys.map (· % p)) p msg = watersJMod y' ys p msg := by
  have : NeZero p := ⟨hp.ne'⟩
  have hlt (a : ℕ) (ys' : List ℕ) : watersJMod a ys' p msg < p := by
    have gen : ∀ (m : List Bool) (y : List ℕ) (acc : ℕ), acc < p →
        ((m.zip y).foldl (fun a t => if t.1 then (a + t.2) % p else a) acc) < p := by
      intro m
      induction m with
      | nil => intro y acc h; simpa using h
      | cons b m ih =>
        intro y acc h
        cases y with
        | nil => simpa using h
        | cons v y =>
          simp only [List.zip_cons_cons, List.foldl_cons]
          cases b
          · exact ih y acc h
          · exact ih y ((acc + v) % p) (Nat.mod_lt _ hp)
    exact gen msg ys' (a % p) (Nat.mod_lt _ hp)
  have hZ : (watersJMod (y' % p) (ys.map (· % p)) p msg : ZMod p) =
      (watersJMod y' ys p msg : ZMod p) := by
    rw [watersJMod_cast_eq, watersJMod_cast_eq, List.map_map]
    simp [Function.comp_def, ZMod.natCast_mod]
  simpa only [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt y' ys)] using
    congrArg ZMod.val hZ

private noncomputable def watersCDHWordTail (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins : ℕ) (n : ℕ) (d : P.G₀.Desc) (uWord vWord : List Bool)
    (k m x' : ℕ) (xs : List ℕ) (y' : ℕ) (ys bank : List ℕ) : ProbComp (List Bool) :=
  let params : WatersSimParams := ⟨k, m, x', xs, y', ys⟩
  let pkWord := watersSimPKWord P ⟨n, d, uWord, vWord, params⟩
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  do
    let forgerCoins ← BitString.sampleList coinsLen
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, uWord, pkWord,
        (watersPKDecoder.decode pkWord).uPrimeWord,
        (watersPKDecoder.decode pkWord).uWords,
        forgerCoins, params, bank⟩
    let simRes ← (ProbOracleComp.runState
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        forgerCoins (encProd encUnary encBits (n, pkWord)))
      (fun req st => pure (watersSimWordStep P caller req st))).run bank
    return watersCDHWordFinish P d params simRes.1

private theorem watersSimReplyWord_congr_mod (P : DecodablePairingGroupFamily)
    (c1 c2 : WatersSimCaller P.toPairingGroupFamily)
    (hgrp : c1.groupParameters = c2.groupParameters) (hleft : c1.leftWord = c2.leftWord)
    (hu' : c1.uPrimeWord = c2.uPrimeWord) (hus : c1.uWords = c2.uWords)
    (hk : c1.params.k = c2.params.k) (hm : c1.params.modM = c2.params.modM)
    (hx' : c1.params.xPrime = c2.params.xPrime) (hxs : c1.params.xs = c2.params.xs)
    (hj : ∀ msg, watersJMod c1.params.yPrime c1.params.ys (P.G₀.order c1.groupParameters) msg =
      watersJMod c2.params.yPrime c2.params.ys (P.G₀.order c2.groupParameters) msg)
    (msg : List Bool) (r : ℕ) :
    watersSimReplyWord P c1 msg r = watersSimReplyWord P c2 msg r := by
  have hj' : watersJMod c1.params.yPrime c1.params.ys (P.G₀.order c2.groupParameters) msg =
      watersJMod c2.params.yPrime c2.params.ys (P.G₀.order c2.groupParameters) msg :=
    hgrp ▸ hj msg
  dsimp only [watersSimReplyWord]
  rw [hgrp, hleft, hu', hus, hk, hm, hx', hxs, hj']

private theorem watersCDHWordTail_eval_cast_eq (P : DecodablePairingGroupFamily)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (d : P.G₀.Desc) (uWord vWord : List Bool)
    (k m x' : ℕ) (xs : List ℕ) (y' : ℕ) (ys bank : List ℕ) :
    ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord k m x' xs
      ((y' : ZMod (P.G₀.order d)).val)
      (ys.map fun yi : ℕ => (yi : ZMod (P.G₀.order d)).val)
      (bank.map fun ri : ℕ => (ri : ZMod (P.G₀.order d)).val)) =
      ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord k m x' xs
        y' ys bank) := by
  let p := P.G₀.order d
  have hpPos : 0 < p := (P.G₀.prime_order d).pos
  have : NeZero p := ⟨hpPos.ne'⟩
  have hpk : watersSimPKWord P ⟨n, d, uWord, vWord,
        ⟨k, m, x', xs, (y' : ZMod p).val, ys.map fun yi : ℕ => (yi : ZMod p).val⟩⟩ =
      watersSimPKWord P ⟨n, d, uWord, vWord, ⟨k, m, x', xs, y', ys⟩⟩ := by
    dsimp only [watersSimPKWord]
    have hsm (a : ℕ) : P.G₀.smul (d, (a : ZMod p).val, P.G₀.encode d (P.G₀.generator d)) =
        P.G₀.smul (d, a, P.G₀.encode d (P.G₀.generator d)) := by
      rw [P.G₀.smul_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    rw [hsm y', List.zip_map_left, List.map_map]
    congr 2
    exact List.map_congr_left fun q _ => by simp only [Function.comp_def, Prod.map, id_eq, hsm]
  have hjMod (msg : List Bool) :
      watersJMod (y' : ZMod p).val (ys.map fun yi : ℕ => (yi : ZMod p).val) p msg =
        watersJMod y' ys p msg := by
    simp only [ZMod.val_natCast, watersJMod_mod_eq hpPos]
  dsimp only [watersCDHWordTail]
  rw [hpk]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  simp only [ProbComp.eval_pure]
  let pkW := watersSimPKWord P ⟨n, d, uWord, vWord, ⟨k, m, x', xs, y', ys⟩⟩
  let c1 : WatersSimCaller P.toPairingGroupFamily := ⟨n, d, uWord, pkW,
    (watersPKDecoder.decode pkW).uPrimeWord, (watersPKDecoder.decode pkW).uWords,
    coins, ⟨k, m, x', xs, y', ys⟩, bank⟩
  let c2 : WatersSimCaller P.toPairingGroupFamily := ⟨n, d, uWord, pkW,
    (watersPKDecoder.decode pkW).uPrimeWord, (watersPKDecoder.decode pkW).uWords, coins,
    ⟨k, m, x', xs, (y' : ZMod p).val, ys.map fun yi : ℕ => (yi : ZMod p).val⟩,
    bank.map fun ri : ℕ => (ri : ZMod p).val⟩
  have hrep := watersSimReplyWord_congr_mod P c1 c2 rfl rfl rfl rfl rfl rfl rfl rfl
    fun msg => (hjMod msg).symm
  let runM : FunctionOracleComp Unit (List Bool) := machine.runCoins
    (fun op word => ProbOracleComp.query (op, word)) coins (encProd encUnary encBits (n, pkW))
  have hfst := (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state
    (fun req st => PMF.pure (watersSimWordStep P c1 req st))
    (fun req st => PMF.pure (watersSimWordStep P c2 req st))
    (fun st : List ℕ => st.map (· % p)) (fun req st => by
      rw [PMF.pure_map]
      dsimp only [watersSimWordStep]
      rw [show c2.secParam = c1.secParam from rfl, show c2.groupParameters = c1.groupParameters from
        rfl]
      split_ifs
      · rw [show P.G₀.order c1.groupParameters = p from rfl,
          show (st.map (· % p)).headD 0 % p = st.headD 0 % p from by cases st <;> simp [p],
          hrep req.2, List.map_tail]
      · rfl) runM bank)).symm
  rw [show (bank.map (· % p)) = bank.map fun ri : ℕ => (ri : ZMod p).val from
    List.map_congr_left fun ri _ => (ZMod.val_natCast p ri).symm, PMF.map_comp] at hfst
  have hwrap (c : WatersSimCaller P.toPairingGroupFamily) (μ : PMF (List Bool × List ℕ)) :
      (μ.bind fun s => PMF.pure (watersCDHWordFinish P d c.params s.1)) =
        (μ.map Prod.fst).bind fun w => PMF.pure (watersCDHWordFinish P d c.params w) := by
    simp [← PMF.bind_pure_comp, PMF.bind_bind]
  rw [hwrap c2, hwrap c1, hfst]
  exact congrArg (PMF.bind _) (funext fun outWord => by
    dsimp only [watersCDHWordFinish, c1, c2]
    rw [hjMod _])

private def watersWinPred (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (pkWord : List Bool) (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  (out.1.1.length == n) && !out.2.contains out.1.1 &&
    watersVerify P description pkWord out.1.1 out.1.2

private noncomputable def watersRealIdealRun (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    PMF ((List Bool × List Bool) × List (List Bool)) :=
  let d := description n
  let g := P.G₀.generator d
  let u' := γ • g
  let us := List.ofFn fun i => γs i • g
  let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
    P.G₀.encode d u', us.map (P.G₀.encode d)⟩
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  (BitString.uniformList coinsLen).bind fun coins =>
    ProbOracleComp.runWith (fun req q =>
      if req.2.length == n then
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r =>
          (watersRealSigWord P d α β u' us req.2 r, req.2 :: q)
      else PMF.pure ([], q))
      ((Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          coins (encProd encUnary encBits (n, pkWord))) []

private noncomputable def watersRealIdealGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
            P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
          (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind fun out =>
            PMF.pure (watersWinPred P description n pkWord out)

private noncomputable def watersSimNoLogGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) : Game :=
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  (PMF.uniformOfFintype (ZMod p)).bind fun α =>
    (PMF.uniformOfFintype (ZMod p)).bind fun β =>
      (PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
              (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
                (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
                  (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                    (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                    k.val m x'.val (List.ofFn fun i => (xs i).val)
                    y'.val (List.ofFn fun i => (ys i).val)
                    (List.ofFn fun i => (bank i).val))).map fun guess =>
                    decide (guess = P.G₀.encode d ((α * β) • g))

private theorem eufCmaRun_bank_left_eq (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n a b α' : ℕ) (αs : List ℕ)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let pkSk := watersKeyPairOfExps P n d a b α' αs
    let u' := (α' : ZMod p) • g
    let us := αs.map fun αi : ℕ => (αi : ZMod p) • g
    (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        ((SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2)))
        (adversary n pkSk.1)).run [])).bind
        (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (BitString.uniformList (cCoins * ((encProd encUnary encBits
          (n, pkSk.1)).length + 1) ^ degCoins)).bind fun coins =>
        (ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
              PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits (n, pkSk.1))) []).bind
          (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) := by
  intro d p g pkSk u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let oExp : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  have hdec : (fun out => PMF.pure (watersWinPred P description n pkSk.1 out)) =
      (fun q : List Bool × List (List Bool) => PMF.pure (watersWinPred P description n pkSk.1
        ((Decoder.bits.pair Decoder.bits).decode q.1, q.2))) ∘
      Prod.map (encProd encBits encBits) id := by
    funext r
    dsimp only [Function.comp_def, Prod.map, id_eq]
    rw [(Decoder.bits.pair Decoder.bits).decode_enc]
  have hO : (fun q state => ProbComp.eval (SignatureScheme.signingOracleOn (·.length == n)
      (watersSign P description) pkSk.2 q state)) = oExp := by
    funext req q; dsimp only [SignatureScheme.signingOracleOn, oExp]
    split_ifs
    · dsimp only [d, g, u', us]
      rw [ProbComp.eval_bind, eval_watersSign_eq_realSig]
      simp only [ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    · simp [ProbComp.eval_pure]
  rw [ProbOracleComp.eval_run_interpret, hO, ← ProbOracleComp.runWith_eq_run_interpret]
  rw [hdec, ← PMF.bind_map, ← ProbOracleComp.runWith_map oExp (encProd encBits encBits)
      (adversary n pkSk.1) [], hrunCoins (n, pkSk.1), PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [ProbOracleComp.runWith_map oExp (Decoder.bits.pair Decoder.bits).decode, PMF.bind_map]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Function.comp_def,
    (Decoder.bits.pair Decoder.bits).decode_enc]

private theorem isCostBounded_runCoins_word {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit) (coins input : List Bool) {Q : ℕ}
    (hlen : coins.length ≤ Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ : ℕ => (0 : ℕ)) (fun _ : Unit × List Bool => 1))
      (machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
        FunctionOracleComp Unit (List Bool))) coins input) Q :=
  (Turing.MultiTapePTM.isCostBounded_runCoins machine
    (fun op word => (ProbOracleComp.query (op, word) : FunctionOracleComp Unit (List Bool)))
    1 (fun op word => ProbOracleComp.isCostBounded_query (fun _ => 1) (op, word))
    coins input).mono (by simpa using hlen)

private theorem eufCmaRun_bank_le (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (adversary : Forger)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins Q n a b α' : ℕ) (αs : List ℕ)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s)
    (hcoins : cCoins * ((encProd encUnary encBits
      (n, (watersKeyPairOfExps P n (description n) a b α' αs).1)).length + 1) ^ degCoins ≤ Q) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let pkSk := watersKeyPairOfExps P n d a b α' αs
    let u' := (α' : ZMod p) • g
    let us := αs.map fun αi : ℕ => (αi : ZMod p) • g
    Game.advantage
      ((ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k))
        ((SignatureScheme.signingOracleOn (·.length == n) (watersSign P description) pkSk.2)))
        (adversary n pkSk.1)).run [])).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out))
      (((BitString.uniformList (cCoins * ((encProd encUnary encBits
          (n, pkSk.1)).length + 1) ^ degCoins)).bind fun coins =>
        ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then
            (PMF.uniformOfFintype (ZMod p)).map fun r =>
              (watersRealSigWord P d a b u' us req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits (n, pkSk.1))) []).bind fun out =>
          PMF.pure (watersWinPred P description n pkSk.1 out)) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  intro d p g pkSk u' us
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  rw [eufCmaRun_bank_left_eq P description adversary machine cCoins degCoins n a b α' αs hrunCoins,
    PMF.bind_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun coins hcoinsSup => ?_
  have hlenCoins : coins.length ≤ Q :=
    (BitString.mem_support_uniformList_iff.mp hcoinsSup).le.trans hcoins
  let prog : FunctionOracleComp Unit (List Bool × List Bool) :=
    (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkSk.1))
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog Q :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_runCoins_word machine coins _ hlenCoins)
  let oPre : Unit × List Bool → StateT (List (List Bool) × List (ZMod p)) PMF (List Bool) :=
    fun req s => if req.2.length == n then
      PMF.pure (watersRealSigWord P d a b u' us req.2 (s.2.headD 0), (req.2 :: s.1, s.2.tail))
    else PMF.pure ([], s)
  let tail (rs : Fin Q → ZMod p) : Game :=
    (ProbOracleComp.runWith oPre prog ([], List.ofFn rs)).bind fun res =>
      PMF.pure (watersWinPred P description n pkSk.1 (res.1, res.2.1))
  have hp1 := (presample_when_len (·.length == n) (0 : ZMod p)
    (fun msg q r => (watersRealSigWord P d a b u' us msg r, msg :: q))
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)) prog Q hcost []
    (fun out => PMF.pure (watersWinPred P description n pkSk.1 out))).symm
  have hp2 := (presample_when_len (·.length == n) (0 : ZMod p)
    (fun msg q r => (watersRealSigWord P d a b u' us msg r, msg :: q))
    (PMF.uniformOfFintype (ZMod p)) prog Q hcost []
    (fun out => PMF.pure (watersWinPred P description n pkSk.1 out))).symm
  let o1 : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
      PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
  have ho1 : (fun (req : Unit × List Bool) s => if req.2.length == n then
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod p)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: s)
      else PMF.pure ([], s)) = o1 := by
    funext req q; dsimp only [o1]; split_ifs <;> simp [← PMF.bind_pure_comp, PMF.bind_bind]
  have ho2 : (fun (req : Unit × List Bool) s => if req.2.length == n then
      (PMF.uniformOfFintype (ZMod p)).bind fun r =>
        PMF.pure (watersRealSigWord P d a b u' us req.2 r, req.2 :: s)
      else PMF.pure ([], s)) = fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d a b u' us req.2 r, req.2 :: q) else PMF.pure ([], q) := by
    funext req q; split_ifs
    · rw [← PMF.bind_pure_comp]; rfl
    · rfl
  change Game.advantage
    ((ProbOracleComp.runWith o1 prog []).bind fun out =>
      PMF.pure (watersWinPred P description n pkSk.1 out)) _ ≤ _
  rw [← ho1, hp1, ← ho2, hp2, PMF.iid_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  exact P.G₀.advantage_bind_iid_sampleExp_le n d Q tail

private theorem eufCmaGame_waters_eq_sampleExp (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger) (n : ℕ) :
    let d := description n
    ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              let pkSk := watersKeyPairOfExps P n d a b α' (List.ofFn αs)
              (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
                (fun k => StateT.lift (ProbComp.unifFin k))
                (SignatureScheme.signingOracleOn (·.length == n)
                  (watersSign P description) pkSk.2))
                (adversary n pkSk.1)).run [])).bind fun out =>
                PMF.pure (watersWinPred P description n pkSk.1 out) := by
  intro d
  dsimp only [SignatureScheme.eufCmaGame, SignatureScheme.signingOracle,
    watersSignatureScheme, watersKeyGen, watersWinPred]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid, pmf_norm]
  rfl

private theorem eufCmaGame_waters_real_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let realBody (a b α' : ZMod p) (αs : Fin n → ZMod p) : Game :=
      let pkWord := encWatersPK ⟨n, P.G₀.encode d (a • g), P.G₀.encode d (b • g),
        P.G₀.encode d (α' • g), (List.ofFn fun i => αs i • g).map (P.G₀.encode d)⟩
      (watersRealIdealRun P description machine cCoins degCoins n a b α' αs).bind fun out =>
        PMF.pure (watersWinPred P description n pkWord out)
    Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i) ≤ (Q : ℝ≥0) / 2 ^ n := by
  intro d p g Q realBody
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have hpkCast (a b α' : ℕ) (αs : List ℕ) :
      (watersKeyPairOfExps P n d a b α' αs).1 =
        encWatersPK ⟨n, P.G₀.encode d ((a : ZMod p) • g), P.G₀.encode d ((b : ZMod p) • g),
          P.G₀.encode d ((α' : ZMod p) • g),
          (αs.map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d)⟩ := by
    have hus : (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)) =
        (αs.map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d) := by
      rw [List.map_map]
      refine List.map_congr_left fun αi _ => ?_
      dsimp only [Function.comp_def]
      exact P.G₀.smul_encode _ _ _
    dsimp only [watersKeyPairOfExps, g]
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, hus]
  rw [eufCmaGame_waters_eq_sampleExp]
  peel_binds a b α' αs
  have hcoins : cCoins * ((encProd encUnary encBits
      (n, (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1)).length + 1) ^ degCoins ≤ Q := by
    rw [hpkCast]
    exact waters_coinsLen_le_budget P description cCoins degCoins cEnc kEnc n hlen
      ((a : ZMod p) • g) ((b : ZMod p) • g) ((α' : ZMod p) • g)
      ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) (by simp)
  have he := eufCmaRun_bank_le P description adversary machine cCoins degCoins Q n a b α'
    (List.ofFn αs) hrunCoins hcoins
  have husCast : ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) =
      List.ofFn fun i => (αs i : ZMod p) • g := by rw [List.map_ofFn]; rfl
  have heq : realBody a b α' (fun i => αs i) =
      (((BitString.uniformList (cCoins * ((encProd encUnary encBits
        (n, (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1)).length + 1) ^ degCoins)).bind
        fun coins => ProbOracleComp.runWith (fun req q =>
          if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
            (watersRealSigWord P d a b ((α' : ZMod p) • g)
              ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) req.2 r, req.2 :: q)
          else PMF.pure ([], q))
          ((Decoder.bits.pair Decoder.bits).decode <$>
            machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits
                (n, (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1))) []).bind
        fun out => PMF.pure (watersWinPred P description n
          (watersKeyPairOfExps P n d a b α' (List.ofFn αs)).1 out)) := by
    dsimp only [realBody, watersRealIdealRun]
    rw [hpkCast, husCast]
  rw [heq]
  exact he

private theorem eufCmaGame_waters_le_realIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ x (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary x.1 x.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits x).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits x)) s) :
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    Game.advantage
      (ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      (watersRealIdealGame P description machine cCoins degCoins n) ≤
      (3 + n + Q : ℝ≥0) / 2 ^ n := by
  intro Q
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let realBody (a b α' : ZMod p) (αs : Fin n → ZMod p) : Game :=
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (a • g), P.G₀.encode d (b • g),
      P.G₀.encode d (α' • g), (List.ofFn fun i => αs i • g).map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n a b α' αs).bind fun out =>
      PMF.pure (watersWinPred P description n pkWord out)
  have h1 := eufCmaGame_waters_real_le P hSym description hDesc adversary machine cCoins degCoins
    cEnc kEnc n hlen hrunCoins
  have h2 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i)
      ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
        (PMF.uniformOfFintype (ZMod p)).bind fun b =>
          (PMF.uniformOfFintype (ZMod p)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i) ≤ 3 / 2 ^ n :=
    P.G₀.advantage_bind_sampleExp_triple_le n d fun a b α' =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
        realBody a b α' fun i => αs i
  have h3 : Game.advantage
      ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
        (PMF.uniformOfFintype (ZMod p)).bind fun b =>
          (PMF.uniformOfFintype (ZMod p)).bind fun α' =>
            (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
              realBody a b α' fun i => αs i)
      (watersRealIdealGame P description machine cCoins degCoins n) ≤ (n : ℝ≥0) / 2 ^ n := by
    dsimp only [watersRealIdealGame]
    peel_binds a b α'
    rw [← PMF.iid_uniformOfFintype]
    exact P.G₀.advantage_bind_iid_sampleExp_le n d n (realBody a b α')
  game_trans using [h1, h2, h3]

private theorem watersGoodRealRun_pt_le_sim (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (c0 : WatersSimCaller P.toPairingGroupFamily)
    (hc0d : c0.groupParameters = description n)
    (hc0left : c0.leftWord = P.G₀.encode (description n) (α • P.G₀.generator (description n)))
    (hc0par : c0.params = ⟨k.val, m, x'.val, List.ofFn fun i => (xs i).val, y'.val,
      (List.ofFn fun i => ys i).map ZMod.val⟩)
    (hc0u' : c0.uPrimeWord = P.G₀.encode (description n)
      ((y' + β * ((x' : ZMod (P.G₀.order (description n))) -
        (k : ZMod (P.G₀.order (description n))) * m)) • P.G₀.generator (description n)))
    (hc0us : c0.uWords = (((List.ofFn fun i => ys i).zip (List.ofFn fun i => (xs i).val)).map
      fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order (description n)))) •
        P.G₀.generator (description n)).map (P.G₀.encode (description n)))
    (prog : FunctionOracleComp Unit (List Bool × List Bool))
    (pair : (List Bool × List Bool) × List (List Bool)) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSim : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ =>
          (watersSimReplyWord P c0 req.2 ρ.val, req.2 :: q)
      else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)
    (if watersWinPred P description n pkWord pair ∧ watersF m k.val x'.val xsL pair.1.1 = 0 ∧
        ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0 then 1 else 0) *
      ProbOracleComp.runWith oReal prog [] pair ≤
    (if watersWinPred P description n pkWord ⟨pair.1, []⟩ ∧
        watersF m k.val x'.val xsL pair.1.1 = 0 then 1 else 0) *
      ProbOracleComp.runWith oSim prog [] pair := by
  intro d p g xsL ysL u' us pkWord oReal goodMsg oSim
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let shift (msg : List Bool) : ZMod p := α * (watersF m k.val x'.val xsL msg : ZMod p)⁻¹
  by_cases hcond : watersWinPred P description n pkWord pair ∧
      watersF m k.val x'.val xsL pair.1.1 = 0 ∧
      ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0
  · have hcond2 : watersWinPred P description n pkWord ⟨pair.1, []⟩ ∧
        watersF m k.val x'.val xsL pair.1.1 = 0 := by
      have hw := hcond.1
      simp only [watersWinPred, Bool.and_eq_true] at hw ⊢
      exact ⟨⟨⟨hw.1.1, by simp⟩, hw.2⟩, hcond.2.1⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true hcond2), one_mul, one_mul]
    have hIdent : OracleComp.IdenticalUntilBad oSim oReal
        (fun q => ∃ M ∈ q, goodMsg M = false) :=
      { agree := fun req q _ ans q' hq' => by
          by_cases hlen : req.2.length == n
          · by_cases hgm : goodMsg req.2 = true
            · dsimp only [oSim, oReal]
              simp only [hlen, hgm, ↓reduceIte, ← PMF.bind_pure_comp]
              exact congrArg (fun ν : PMF _ => ν (ans, q'))
                ((PMF.uniformOfFintype_bind_equiv (Equiv.addRight (shift req.2))
                  fun ρ => PMF.pure (watersSimReplyWord P c0 req.2 ρ.val, req.2 :: q)).symm.trans
                  (congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure <| Prod.ext
                    (watersSimReplyWord_eq_realSig P d n K m k.val x'.val xsL hOrd hm k.isLt hnK
                      x'.isLt (by simp [xsL]) (fun _ hx => let ⟨i, hi⟩ := List.mem_ofFn.mp hx;
                        hi ▸ (xs i).isLt) α β y' ysL (by simp [ysL]) c0 hc0d hc0left hc0u'
                      hc0us hc0par req.2 (by simpa [goodMsg] using hgm) r) rfl)))
            · have hgmF : goodMsg req.2 = false := Bool.eq_false_iff.mpr hgm
              rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => hq' ⟨req.2, by
                  simp only [oSim, hlen, hgmF, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
                    Set.mem_singleton_iff, Prod.mk.injEq] at hm
                  exact hm.2 ▸ List.mem_cons_self, hgmF⟩,
                (PMF.apply_eq_zero_iff _ _).mpr fun hm => hq' ⟨req.2, by
                  simp only [oReal, hlen, ↓reduceIte, PMF.support_map, Set.mem_image,
                    Prod.mk.injEq] at hm
                  rcases hm with ⟨_, _, _, hq⟩
                  exact hq ▸ List.mem_cons_self, hgmF⟩]
          · simp only [oSim, oReal, hlen, Bool.false_eq_true, ↓reduceIte]
        absorb_first := fun req q ⟨M, hM, hF⟩ _ hx => by
          dsimp only [oSim] at hx
          split_ifs at hx <;> simp only [PMF.support_map, PMF.support_pure, Set.mem_image,
            Set.mem_singleton_iff] at hx
          · obtain ⟨_, _, rfl⟩ := hx
            exact ⟨M, List.mem_cons_of_mem _ hM, hF⟩
          · exact ⟨M, congrArg Prod.snd hx ▸ List.mem_cons_of_mem _ hM, hF⟩
          · exact ⟨M, congrArg Prod.snd hx ▸ hM, hF⟩
        absorb_second := fun req q ⟨M, hM, hF⟩ _ hx => by
          dsimp only [oReal] at hx
          split_ifs at hx <;> simp only [PMF.support_map, PMF.support_pure, Set.mem_image,
            Set.mem_singleton_iff] at hx
          · obtain ⟨_, _, rfl⟩ := hx
            exact ⟨M, List.mem_cons_of_mem _ hM, hF⟩
          · exact ⟨M, congrArg Prod.snd hx ▸ hM, hF⟩ }
    exact (ProbOracleComp.IdenticalUntilBad.run_apply
      (hIdent.sumHandler_lift_left ProbComp.unifOracle) prog [] pair.1 pair.2
      fun ⟨M, hM, hF⟩ => by simp [goodMsg, hcond.2.2 M hM] at hF).symm.le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
    exact zero_le

private theorem watersGoodRealRun_le_simNoLog (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (n K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let prog := (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β u' us req.2 r, req.2 :: q) else PMF.pure ([], q)
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSimNL : Unit × List Bool → StateT Unit PMF (List Bool) := fun req _ =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ => (watersSimReplyWord P c0 req.2 ρ.val, ())
      else PMF.pure ([], ()) else PMF.pure ([], ())
    (∑' pair : (List Bool × List Bool) × List (List Bool),
      (if watersWinPred P description n pkWord pair ∧
          watersF m k.val x'.val xsL pair.1.1 = 0 ∧
          ∀ M ∈ pair.2, watersF m k.val x'.val xsL M ≠ 0
        then 1 else 0) * ProbOracleComp.runWith oReal prog [] pair) ≤
      ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
        PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
          watersF m k.val x'.val xsL res.1 = 0))) true := by
  intro d p g xsL ysL u' us pkWord prog oReal params c0 goodMsg oSimNL
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let simSig (msg : List Bool) (ρ : ZMod p) : List Bool := watersSimReplyWord P c0 msg ρ.val
  let oSim : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then if goodMsg req.2 then
      (PMF.uniformOfFintype (ZMod p)).map fun ρ => (simSig req.2 ρ, req.2 :: q)
    else PMF.pure ([], req.2 :: q) else PMF.pure ([], q)
  have hlog : (ProbOracleComp.runWith oSim prog []).map Prod.fst =
      (ProbOracleComp.runWith oSimNL prog ()).map Prod.fst := by
    have hst := ProbOracleComp.runWith_map_state oSim oSimNL (fun _ => ()) (fun req q => by
      dsimp only [oSim, oSimNL, simSig]
      split_ifs <;> simp [PMF.map_comp, Function.comp_def, PMF.pure_map]) prog []
    rw [← hst, PMF.map_comp]
    rfl
  refine (tsum_le_tsum (watersGoodRealRun_pt_le_sim P description n K m hOrd hm hnK α β k x'
    xs y' ys c0 rfl rfl rfl rfl rfl prog)).trans_eq ?_
  rw [← hlog, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun pair => ?_
  dsimp only [Function.comp_def]
  rw [PMF.pure_bind, PMF.pure_apply]
  by_cases h : watersWinPred P description n pkWord ⟨pair.1, []⟩ = true ∧
      watersF m k.val x'.val xsL pair.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h).symm), one_mul, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun hp => h (decide_eq_true_eq.mp hp.symm)),
      zero_mul, mul_zero]

private theorem watersSimNoLog_bank_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (n Q K m : ℕ) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) (bank : Fin Q → ZMod (P.G₀.order (description n))) :
    let d := description n
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod (P.G₀.order d)) - (k : ZMod (P.G₀.order d)) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod (P.G₀.order d))) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let caller : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, List.ofFn fun i => (bank i).val⟩
    let runM : FunctionOracleComp Unit (List Bool) :=
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    ((ProbOracleComp.runWith (fun req s => if req.2.length == n then
        PMF.pure (watersSimReplyWord P c0 req.2 (s.2.headD 0), ((), s.2.tail))
        else PMF.pure ([], s)) runM ((), List.ofFn fun i => (bank i).val)).bind fun s =>
      PMF.pure (decide (watersWinPred P description n pkWord
        ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
        watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0))) true ≤
      ((ProbComp.eval ((ProbOracleComp.runState runM
        (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
          fun res => decide (watersCDHWordFinish P d params res.1 =
            P.G₀.encode d ((α * β) • g))) true := by
  intro d g xsL ysL u' us pkWord params c0 caller runM
  have hrep : ∀ msg r, watersSimReplyWord P caller msg r = watersSimReplyWord P c0 msg r :=
    watersSimReplyWord_congr_mod P caller c0 rfl rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  have hc := (ProbOracleComp.runWith_map_fst_of_invariant
    (fun req st => ProbComp.eval (pure (watersSimWordStep P caller req st)))
    (fun req s => if req.2.length == n then
      PMF.pure (watersSimReplyWord P c0 req.2 (s.2.headD 0), ((), s.2.tail))
      else PMF.pure ([], s))
    (fun st : List ℕ => ((), st)) (fun st => ∀ r ∈ st, r < P.G₀.order d)
    (fun req st hst _ st' hx => by
      dsimp only [watersSimWordStep] at hx
      split_ifs at hx <;> simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      · rcases hx with ⟨_, rfl⟩
        exact fun r hr => hst r (List.mem_of_mem_tail hr)
      · rcases hx with ⟨_, rfl⟩
        exact hst)
    (fun req st hst => by
      dsimp only [watersSimWordStep]
      rw [show caller.secParam = n from rfl, show caller.groupParameters = d from rfl]
      split_ifs
      · rw [ProbComp.eval_pure, PMF.pure_map]
        dsimp only
        rw [show st.headD 0 % P.G₀.order d = st.headD 0 from by
            cases st with
            | nil => simp
            | cons r _ => exact Nat.mod_eq_of_lt (hst r List.mem_cons_self),
          hrep req.2]
      · rw [ProbComp.eval_pure, PMF.pure_map])
    runM (List.ofFn fun i => (bank i).val) fun r hr => by
      obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hr; exact ZMod.val_lt (bank i)).symm
  have hwrap {σ : Type} (f : List Bool → Bool) (μ : PMF (List Bool × σ)) :
      (μ.bind fun s => PMF.pure (f s.1)) = (μ.map Prod.fst).bind fun w => PMF.pure (f w) := by
    rw [← PMF.bind_pure_comp, PMF.bind_bind]
    simp [PMF.pure_bind]
  simp only [ProbOracleComp.eval_runState, ProbComp.eval_pure] at hc ⊢
  rw [show caller.bank = List.ofFn fun i => (bank i).val from rfl, ← PMF.bind_pure_comp]
  simp only [Function.comp_def]
  rw [hwrap (fun w => decide (watersWinPred P description n pkWord
      ⟨(Decoder.bits.pair Decoder.bits).decode w, []⟩ ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode w).1 = 0)),
    hwrap (fun w => decide (watersCDHWordFinish P d params w = P.G₀.encode d ((α * β) • g))), ← hc]
  refine PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  simp only [PMF.pure_apply]
  by_cases hwin : watersWinPred P description n pkWord
      ⟨(Decoder.bits.pair Decoder.bits).decode res, []⟩ ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode res).1 = 0
  · have hw : (((Decoder.bits.pair Decoder.bits).decode res).1.length = n ∧ True) ∧
        watersVerify P description pkWord ((Decoder.bits.pair Decoder.bits).decode res).1
          ((Decoder.bits.pair Decoder.bits).decode res).2 = true := by
      simpa [watersWinPred, Bool.and_eq_true] using hwin.1
    have hwinEq := watersCDHWordFinish_eq_cdh P hSym description n k.val m x'.val xsL
      (by simp [xsL]) α β y' ysL (by simp [ysL]) _ _ res Prod.mk.eta.symm hwin.2 hw.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hwin).symm),
      ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hwinEq).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hp => hwin (decide_eq_true_eq.mp hp.symm))]
    exact zero_le

private theorem watersSimNoLog_le_cdhFinish (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (n Q K m : ℕ) (hOrd : K * m < P.G₀.order (description n))
    (hm : 0 < m) (hnK : n < K) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin K) (x' : Fin m) (xs : Fin n → Fin m)
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n)))
    (coins : List Bool) (hcoins : coins.length ≤ Q) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let xsL := List.ofFn fun i => (xs i).val
    let ysL := List.ofFn fun i => ys i
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    let prog := (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        coins (encProd encUnary encBits (n, pkWord))
    let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
    let c0 : WatersSimCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
        coins, params, []⟩
    let goodMsg (msg : List Bool) : Bool := decide (watersF m k.val x'.val xsL msg ≠ 0)
    let oSimNL : Unit × List Bool → StateT Unit PMF (List Bool) := fun req _ =>
      if req.2.length == n then if goodMsg req.2 then
        (PMF.uniformOfFintype (ZMod p)).map fun ρ => (watersSimReplyWord P c0 req.2 ρ.val, ())
      else PMF.pure ([], ()) else PMF.pure ([], ())
    ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
      PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
        watersF m k.val x'.val xsL res.1 = 0))) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        let caller : WatersSimCaller P.toPairingGroupFamily :=
          ⟨n, d, P.G₀.encode d (α • g), pkWord, P.G₀.encode d u', us.map (P.G₀.encode d),
            coins, params, List.ofFn fun i => (bank i).val⟩
        (ProbComp.eval ((ProbOracleComp.runState
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            coins (encProd encUnary encBits (n, pkWord)))
          (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
            fun res => decide (watersCDHWordFinish P d params res.1 =
              P.G₀.encode d ((α * β) • g))) true := by
  intro d p g xsL ysL u' us pkWord prog params c0 goodMsg oSimNL
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let runM : FunctionOracleComp Unit (List Bool) :=
    machine.runCoins (fun op word => ProbOracleComp.query (op, word))
      coins (encProd encUnary encBits (n, pkWord))
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) runM Q :=
    isCostBounded_runCoins_word machine coins _ hcoins
  have hμ : oSimNL = fun (req : Unit × List Bool) (s : Unit) =>
      if req.2.length == n then ((PMF.uniformOfFintype (ZMod p)).map ZMod.val).bind fun r =>
        have q := (watersSimReplyWord P c0 req.2 r, ()); PMF.pure (q.1, q.2)
      else PMF.pure ([], s) := by
    funext req s; dsimp only [oSimNL]; split_ifs with hlen hgm
    · rw [PMF.bind_map, ← PMF.bind_pure_comp]; rfl
    · dsimp only [watersSimReplyWord, c0, params]
      have hf0 : watersFMod m k.val x'.val xsL (P.G₀.order d) req.2 = 0 :=
        (watersFMod_eq_zero_iff hOrd.le hm k.isLt hnK x'.isLt xsL
          (by simp [xsL]) (fun x hx => by
            obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact (xs i).isLt) req.2).mpr
          (by simpa [goodMsg] using hgm)
      rw [show (watersFMod m k.val x'.val xsL (P.G₀.order d) req.2 == 0) = true from
        beq_iff_eq.mpr hf0]
      simp only [↓reduceIte, PMF.bind_const]
    · rfl
  have hpre := presample_when_len (·.length == n) 0
    (fun msg (_ : Unit) r => (watersSimReplyWord P c0 msg r, ()))
    ((PMF.uniformOfFintype (ZMod p)).map ZMod.val) runM Q hcost ()
    (fun s => PMF.pure (decide (watersWinPred P description n pkWord
      ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
      watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0)))
  have hlhs : ((ProbOracleComp.runWith oSimNL prog ()).map Prod.fst).bind (fun res =>
      PMF.pure (decide (watersWinPred P description n pkWord ⟨res, []⟩ ∧
        watersF m k.val x'.val xsL res.1 = 0))) =
      (ProbOracleComp.runWith oSimNL runM ()).bind (fun s =>
        PMF.pure (decide (watersWinPred P description n pkWord
          ⟨(Decoder.bits.pair Decoder.bits).decode s.1, []⟩ ∧
          watersF m k.val x'.val xsL ((Decoder.bits.pair Decoder.bits).decode s.1).1 = 0))) := by
    dsimp only [prog]
    rw [ProbOracleComp.runWith_map oSimNL (Decoder.bits.pair Decoder.bits).decode]
    simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    rfl
  rw [hlhs, hμ, ← hpre, PMF.iid_map, PMF.bind_map]
  exact PMF.bind_apply_mono_on_support _ _ fun bank _ =>
    watersSimNoLog_bank_le P hSym description machine n Q K m α β k x' xs y' ys coins bank

private theorem realIdealPt_le_goodProb (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
    let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
      if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
        (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) req.2 r, req.2 :: q)
      else PMF.pure ([], q)
    ∀ (coins : List Bool), coins ∈ (BitString.uniformList coinsLen).support →
      ∀ (out : (List Bool × List Bool) × List (List Bool)),
      out ∈ (ProbOracleComp.runWith oReal ((Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          coins (encProd encUnary encBits (n, pkWord))) []).support →
      PMF.pure (watersWinPred P description n pkWord out) true ≤
        (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
          (PMF.uniformOfFintype (Fin m)).bind fun x' =>
            (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
              PMF.pure (decide (watersWinPred P description n pkWord out ∧
                watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                ∀ M ∈ out.2,
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true := by
  intro d p g Q K m pkWord coinsLen oReal coins hcs out hsup
  by_cases hwin : watersWinPred P description n pkWord out = true
  · have hlenC : coins.length ≤ Q :=
      (BitString.mem_support_uniformList_iff.mp hcs).le.trans
        (waters_coinsLen_le_budget P description cCoins degCoins cEnc kEnc n hlen
          (α • g) (β • g) (γ • g) (List.ofFn fun i => γs i • g) (by simp))
    let progM : FunctionOracleComp Unit (List Bool × List Bool) :=
      (Decoder.bits.pair Decoder.bits).decode <$>
        machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
          FunctionOracleComp Unit (List Bool))) coins (encProd encUnary encBits (n, pkWord))
    have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) progM Q :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_runCoins_word machine coins _ hlenC)
    let ansLaw : List Bool → PMF (List Bool) := fun msg =>
      (PMF.uniformOfFintype (ZMod p)).map
        (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) msg)
    have hoRealEq : oReal = fun req q => if req.2.length == n then
        (ansLaw req.2).map fun ans => (ans, req.2 :: q) else PMF.pure ([], q) := by
      funext req q; dsimp only [oReal, ansLaw]; split_ifs <;> simp [PMF.map_comp, Function.comp_def]
    rw [hoRealEq] at hsup
    have hprops := runWith_realOnline_props n ansLaw progM hcost hsup
    have hw : (out.1.1.length = n ∧ ¬out.2.contains out.1.1 = true) ∧
        watersVerify P description pkWord out.1.1 out.1.2 = true := by
      simpa [watersWinPred, Bool.and_eq_true] using hwin
    have hinv := inv_le_prob_watersGood (n := n) (K := K) (m := m)
      (Probability.lt_dyadicSize _) hw.1.1 hprops.1
      (by simpa [List.contains_iff_mem] using hw.1.2)
      ((Nat.mul_le_mul_left 2 hprops.2).trans (Probability.lt_dyadicSize _).le)
    have hpos2Km : (0 : ℝ) < 2 * K * m := by
      have := Probability.dyadicSize_pos (2 * Q)
      have := lt_of_le_of_lt (Nat.zero_le n) (Probability.lt_dyadicSize n)
      positivity
    have hmul : (1 : ℝ≥0∞) ≤ (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            PMF.pure (decide (watersWinPred P description n pkWord out ∧
              watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
              ∀ M ∈ out.2,
                watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true := by
      simp only [hwin, true_and]
      ennreal_to_real
      simpa [mul_assoc] using (div_le_iff₀' hpos2Km).mp hinv
    simpa only [PMF.pure_apply, hwin, true_and, ↓reduceIte] using hmul
  · simp [hwin]

private theorem pmf_bind_le_mul_bind_four {A B C Ω : Type}
    (c : ℝ≥0∞) (μA : PMF A) (μB : PMF B) (μC : PMF C) (μ : PMF Ω)
    (g : Ω → Game) (f : A → B → C → Ω → Game)
    (h : ∀ w ∈ μ.support, g w true ≤ c * (μA.bind fun a => μB.bind fun b =>
      μC.bind fun cc => f a b cc w) true) :
    (μ.bind g) true ≤ c * (μA.bind fun a => μB.bind fun b => μC.bind fun cc =>
      μ.bind (f a b cc)) true := by
  rw [show (μA.bind fun a => μB.bind fun b => μC.bind fun cc => μ.bind (f a b cc)) =
      μ.bind fun w => μA.bind fun a => μB.bind fun b => μC.bind fun cc => f a b cc w from by
    pmf_swap]
  exact Probability.PMF.bind_apply_le_mul_bind_apply_on_support μ h

private theorem realIdealInner_le_goodSum (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (α β γ : ZMod (P.G₀.order (description n)))
    (γs : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    ((watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
      fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin K)).bind fun k =>
          (PMF.uniformOfFintype (Fin m)).bind fun x' =>
            (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
              (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
                fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                  ∀ M ∈ out.2,
                    watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true := by
  intro d g Q K m pkWord
  let p := P.G₀.order d
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ degCoins
  let oReal : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun req q =>
    if req.2.length == n then (PMF.uniformOfFintype (ZMod p)).map fun r =>
      (watersRealSigWord P d α β (γ • g) (List.ofFn fun i => γs i • g) req.2 r, req.2 :: q)
    else PMF.pure ([], q)
  let prog (coins : List Bool) : FunctionOracleComp Unit (List Bool × List Bool) :=
    (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun op word => (ProbOracleComp.query (op, word) :
        FunctionOracleComp Unit (List Bool))) coins (encProd encUnary encBits (n, pkWord))
  have hpt := realIdealPt_le_goodProb P description machine cCoins degCoins cEnc kEnc n hlen
    α β γ γs
  rw [watersRealIdealRun]
  have h1 : ∀ coins ∈ (BitString.uniformList coinsLen).support,
      ((ProbOracleComp.runWith oReal (prog coins) []).bind fun out =>
        PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (ProbOracleComp.runWith oReal (prog coins) []).bind fun out =>
              PMF.pure (decide (watersWinPred P description n pkWord out ∧
                watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
                ∀ M ∈ out.2,
                  watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true :=
    fun coins hcs => pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞)
      (PMF.uniformOfFintype (Fin K)) (PMF.uniformOfFintype (Fin m))
      (PMF.uniformOfFintype (Fin n → Fin m)) (ProbOracleComp.runWith oReal (prog coins) []) _ _
      (hpt coins hcs)
  simp_rw [PMF.bind_bind]
  exact pmf_bind_le_mul_bind_four (2 * K * m : ℝ≥0∞)
    (PMF.uniformOfFintype (Fin K)) (PMF.uniformOfFintype (Fin m))
    (PMF.uniformOfFintype (Fin n → Fin m)) (BitString.uniformList coinsLen) _ _ h1

private theorem watersRealIdealShift_fixedU (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (y' : ZMod (P.G₀.order (description n))) (ys : Fin n → ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    let u' := (y' + β * ((x' : ZMod p) - (k : ZMod p) * m)) • g
    let us := List.ofFn fun i => (ys i + β * ((xs i).val : ZMod p)) • g
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d u', us.map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n α β
        (y' + β * ((x' : ZMod p) - (k : ZMod p) * m))
        (fun i => ys i + β * ((xs i).val : ZMod p)) |>.bind
      fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
        watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
        ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true ≤
      ((PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
          (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
          k.val m x'.val (List.ofFn fun i => (xs i).val)
          y'.val (List.ofFn fun i => (ys i).val)
          (List.ofFn fun i => (bank i).val))).map fun guess =>
          decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q m u' us pkWord
  let xsL := List.ofFn fun i => (xs i).val
  let ysL := List.ofFn fun i => ys i
  let usZip := (ysL.zip xsL).map fun q => (q.1 + β * (q.2 : ZMod p)) • g
  have hus : us = usZip := List.ext_getElem (by simp [us, usZip, xsL, ysL]) fun i _ _ => by
    simp [us, usZip, xsL, ysL, List.getElem_zip]
  let pkZ := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
    P.G₀.encode d u', usZip.map (P.G₀.encode d)⟩
  have hpkZ : pkWord = pkZ := congrArg encWatersPK (by simp only [hus])
  let coinsLen := cCoins * ((encProd encUnary encBits (n, pkZ)).length + 1) ^ degCoins
  have hcoinsLen : coinsLen ≤ Q := waters_coinsLen_le_budget P description cCoins degCoins
    cEnc kEnc n hlen (α • g) (β • g) u' usZip (by simp [usZip, xsL, ysL])
  have hpkSim : watersSimPKWord P ⟨n, d, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩⟩ = pkZ :=
    watersSimPKWord_eq P d n α β y' ysL k.val m x'.val xsL
  have hdecU : (watersPKDecoder.decode pkZ).uPrimeWord = P.G₀.encode d u' ∧
      (watersPKDecoder.decode pkZ).uWords = usZip.map (P.G₀.encode d) := by
    simp only [pkZ, watersPKDecoder.decode_enc, and_self]
  have hysMap : ysL.map ZMod.val = List.ofFn fun i => (ys i).val := List.map_ofFn
  have hfin : (BitString.uniformList coinsLen).bind (fun coins =>
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        let params : WatersSimParams := ⟨k.val, m, x'.val, xsL, y'.val, ysL.map ZMod.val⟩
        let caller : WatersSimCaller P.toPairingGroupFamily :=
          ⟨n, d, P.G₀.encode d (α • g), pkZ, P.G₀.encode d u', usZip.map (P.G₀.encode d),
            coins, params, List.ofFn fun i => (bank i).val⟩
        (ProbComp.eval ((ProbOracleComp.runState
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            coins (encProd encUnary encBits (n, pkZ)))
          (fun req st => pure (watersSimWordStep P caller req st))).run caller.bank)).map
            fun res => decide (watersCDHWordFinish P d params res.1 =
              P.G₀.encode d ((α * β) • g))) =
      (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
        (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
          (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g)) k.val m x'.val xsL y'.val
          (List.ofFn fun i => (ys i).val) (List.ofFn fun i => (bank i).val))).map fun guess =>
          decide (guess = P.G₀.encode d ((α * β) • g)) := by
    pmf_swap with bank
    dsimp only [watersCDHWordTail]
    rw [← hysMap, hpkSim, hdecU.1, hdecU.2]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      ← PMF.bind_pure_comp, pmf_norm]
    rfl
  rw [← hfin, hpkZ]
  dsimp only [watersRealIdealRun]
  simp only [show (List.ofFn fun i =>
    (ys i + β * ((xs i).val : ZMod (P.G₀.order (description n)))) •
      P.G₀.generator (description n)) = usZip from hus, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support (BitString.uniformList coinsLen) _ fun coins hcs => ?_
  have h12 := (watersGoodRealRun_le_simNoLog P description machine n
    (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q)) hOrd (Probability.dyadicSize_pos _)
    (Probability.lt_dyadicSize _) α β k x' xs y' ys coins).trans
    (watersSimNoLog_le_cdhFinish P hSym description machine n Q
    (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q)) hOrd (Probability.dyadicSize_pos _)
    (Probability.lt_dyadicSize _) α β k x' xs y' ys coins
    ((BitString.mem_support_uniformList_iff.mp hcs).le.trans hcoinsLen))
  rw [PMF.bind_apply]
  refine le_trans (le_of_eq (tsum_congr fun pair => ?_)) h12
  rw [PMF.pure_apply, mul_comm]
  dsimp only [pkZ, u', usZip, xsL, ysL, m, d, g]
  simp only [eq_comm (a := true), decide_eq_true_eq]

private theorem watersRealIdealShift_le_simNoLog (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
        let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
          P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
        (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
          fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
            watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
            ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))) true ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
              (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
              k.val m x'.val (List.ofFn fun i => (xs i).val)
              y'.val (List.ofFn fun i => (ys i).val)
              (List.ofFn fun i => (bank i).val))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q m
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  rw [← PMF.uniformOfFintype_bind_equiv
    (Equiv.addRight (β * ((x' : ZMod p) - (k : ZMod p) * m)))]
  refine PMF.bind_apply_mono_on_support _ _ fun y' _ => ?_
  rw [← PMF.uniformOfFintype_bind_equiv
    (Equiv.piCongrRight fun i => Equiv.addRight (β * ((xs i).val : ZMod p))),
    ← PMF.iid_uniformOfFintype n]
  refine PMF.bind_apply_mono_on_support _ _ fun ys _ => ?_
  exact watersRealIdealShift_fixedU P hSym description machine cCoins degCoins cEnc kEnc n hlen
    hOrd α β k x' xs y' ys

private theorem realIdeal_alphaBeta_le_simNoLog (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n))
    (α β : ZMod (P.G₀.order (description n))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
        let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
          P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
        (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
          fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun y' =>
              (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
                (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
                  (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                    (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                    k.val m x'.val (List.ofFn fun i => (xs i).val)
                    y'.val (List.ofFn fun i => (ys i).val)
                    (List.ofFn fun i => (bank i).val))).map fun guess =>
                    decide (guess = P.G₀.encode d ((α * β) • g))) true := by
  intro d p g Q K m
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  let innerBody (γ : ZMod p) (γs : Fin n → ZMod p) (k : Fin K) (x' : Fin m)
      (xs : Fin n → Fin m) : Game :=
    let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
      P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
    (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
      fun out => PMF.pure (decide (watersWinPred P description n pkWord out ∧
        watersF m k.val x'.val (List.ofFn fun i => (xs i).val) out.1.1 = 0 ∧
        ∀ M ∈ out.2, watersF m k.val x'.val (List.ofFn fun i => (xs i).val) M ≠ 0))
  have ha1 : ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
        let pkWord := encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g),
          P.G₀.encode d (γ • g), (List.ofFn fun i => γs i • g).map (P.G₀.encode d)⟩
        (watersRealIdealRun P description machine cCoins degCoins n α β γ γs).bind
          fun out => PMF.pure (watersWinPred P description n pkWord out)) true ≤
      (2 * K * m : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                innerBody γ γs k x' xs) true :=
    Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun γ _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun γs _ =>
        realIdealInner_le_goodSum P description machine cCoins degCoins cEnc kEnc n hlen
          α β γ γs
  have hcomm :
      ((PMF.uniformOfFintype (ZMod p)).bind fun γ =>
        (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                innerBody γ γs k x' xs) =
      ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
            (PMF.uniformOfFintype (ZMod p)).bind fun γ =>
              (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun γs =>
                innerBody γ γs k x' xs) := by
    pmf_swap
  have ha := ha1.trans_eq (congrArg (fun ν : Game => (2 * K * m : ℝ≥0∞) * ν true) hcomm)
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  simpa only [← PMF.bind_apply] using
    PMF.bind_apply_mono_on_support _ _ fun k _ =>
      PMF.bind_apply_mono_on_support _ _ fun x' _ =>
        PMF.bind_apply_mono_on_support _ _ fun xs _ =>
          watersRealIdealShift_le_simNoLog P hSym description machine cCoins degCoins cEnc kEnc
            n hlen hOrd α β k x' xs

private theorem realIdeal_le_simIdeal (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) ≤
      2 * (K : ℝ) * m *
        (Game.succProbability
          (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n) : ℝ) := by
  intro Q K m
  let d := description n
  let p := P.G₀.order d
  have : NeZero p := ⟨(P.G₀.prime_order d).pos.ne'⟩
  have henn : (watersRealIdealGame P description machine cCoins degCoins n true) ≤
      (2 * K * m : ℝ≥0∞) *
        (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n true) :=
    Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun α _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun β _ =>
        realIdeal_alphaBeta_le_simNoLog P hSym description machine cCoins degCoins cEnc kEnc n hlen
          hOrd α β
  rw [Game.coe_succProbability, Game.coe_succProbability]
  ennreal_to_real at henn
  simpa only [mul_assoc] using henn

private theorem simIdealInner_sampleExp_congr (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins n Q k m x' : ℕ) (uWord vWord target : List Bool) (xsL : List ℕ) :
    ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
          (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
            k m x' xsL y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
            decide (guess = target)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              k m x' xsL (y' : ZMod (P.G₀.order d)).val
              (List.ofFn fun i => (ys i : ZMod (P.G₀.order d)).val)
              (List.ofFn fun i => (bank i : ZMod (P.G₀.order d)).val))).map fun guess =>
              decide (guess = target)) := by
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun y' =>
    congrArg (PMF.bind (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n)) (funext fun ys =>
      congrArg (PMF.bind (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q)) (funext fun bank => ?_)))
  have he := watersCDHWordTail_eval_cast_eq P machine cCoins degCoins n d uWord vWord
    k m x' xsL y' (List.ofFn ys) (List.ofFn bank)
  have hysCast : ((List.ofFn ys).map fun yi : ℕ => (yi : ZMod (P.G₀.order d)).val) =
      List.ofFn fun i => (ys i : ZMod (P.G₀.order d)).val := by rw [List.map_ofFn]; rfl
  have hbankCast : ((List.ofFn bank).map fun ri : ℕ => (ri : ZMod (P.G₀.order d)).val) =
      List.ofFn fun i => (bank i : ZMod (P.G₀.order d)).val := by rw [List.map_ofFn]; rfl
  rw [hysCast, hbankCast] at he
  rw [he]

private theorem simIdealInner_le_cdhWord (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) (α β : ZMod (P.G₀.order (description n)))
    (k : Fin (Probability.dyadicSize n))
    (x' : Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)))
    (xs : Fin n → Fin (Probability.dyadicSize
      (2 * watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length))) :
    let d := description n
    let p := P.G₀.order d
    let g := P.G₀.generator d
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc d).length
    let m := Probability.dyadicSize (2 * Q)
    let uWord := P.G₀.encode d (α • g)
    let vWord := P.G₀.encode d (β • g)
    let xsL := List.ofFn fun i => (xs i).val
    Game.advantage
      ((PMF.uniformOfFintype (ZMod p)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod p)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod p)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              k.val m x'.val xsL y'.val (List.ofFn fun i => (ys i).val)
              (List.ofFn fun i => (bank i).val))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g)))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
              k.val m x'.val xsL y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
              decide (guess = P.G₀.encode d ((α * β) • g))) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro d p g Q m uWord vWord xsL
  let tail (y' : ZMod (P.G₀.order d)) (ys : Fin n → ZMod (P.G₀.order d))
      (bank : Fin Q → ZMod (P.G₀.order d)) : Game :=
    (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d uWord vWord
      k.val m x'.val xsL y'.val (List.ofFn fun i => (ys i).val)
      (List.ofFn fun i => (bank i).val))).map fun guess =>
      decide (guess = P.G₀.encode d ((α * β) • g))
  rw [simIdealInner_sampleExp_congr P d machine cCoins degCoins n Q k.val m x'.val uWord vWord
    (P.G₀.encode d ((α * β) • g)) xsL]
  have h1 : Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank => tail y' ys bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) ys bank) ≤ 1 / 2 ^ n :=
    (Game.advantage_comm _ _).trans_le (P.G₀.advantage_bind_sampleExp_le n d fun y' =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
          tail y' ys bank)
  have h2 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) ys bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank) ≤
      (n : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal (ProbComp.eval (P.G₀.sampleExp n d)) _ _ fun y' =>
      (Game.advantage_comm _ _).trans_le (P.G₀.advantage_bind_iid_sampleExp_le n d n fun ys =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
          tail (y' : ZMod (P.G₀.order d)) ys bank)
  have h3 : Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank)
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
          (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
            tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d)))
              (fun i => (bank i : ZMod (P.G₀.order d)))) ≤ (Q : ℝ≥0) / 2 ^ n := by
    peel_binds y' ys
    exact (Game.advantage_comm _ _).trans_le
      (P.G₀.advantage_bind_iid_sampleExp_le n d Q fun bank =>
        tail (y' : ZMod (P.G₀.order d)) (fun i => (ys i : ZMod (P.G₀.order d))) bank)
  change Game.advantage ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y' =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) n).bind fun ys =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) Q).bind fun bank =>
        tail y' ys bank) _ ≤ _
  game_trans using [h1, h2, h3]

private theorem simIdeal_le_cdhWordGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    {kPT : ℕ} {Control : Type} (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    Game.advantage
      (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n)
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) ≤
      (1 + n + Q : ℝ≥0) / 2 ^ n := by
  intro advWord Q
  let d := description n
  let g := P.G₀.generator d
  let K := Probability.dyadicSize n
  let m := Probability.dyadicSize (2 * Q)
  have hcdh : P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin K)).bind fun k =>
            (PMF.uniformOfFintype (Fin m)).bind fun x' =>
              (PMF.uniformOfFintype (Fin n → Fin m)).bind fun xs =>
                (ProbComp.eval (P.G₀.sampleExp n d)).bind fun y' =>
                  (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun ys =>
                    (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) Q).bind fun bank =>
                      (ProbComp.eval (watersCDHWordTail P machine cCoins degCoins n d
                        (P.G₀.encode d (α • g)) (P.G₀.encode d (β • g))
                        k.val m x'.val (List.ofFn fun i => (xs i).val)
                        y' (List.ofFn ys) (List.ofFn bank))).map fun guess =>
                        decide (guess = P.G₀.encode d ((α * β) • g)) := by
    dsimp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup,
      advWord, watersCDHWordAdversary, watersSimReplay, watersCDHWordTail, K, m, d, g, Q]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex,
      ProbComp.eval_replicate_iid, ProbComp.eval_pure, PMF.iid_map, PMF.iid_uniformOfFintype,
      pmf_norm]
    pmf_swap
  rw [hcdh]
  dsimp only [watersSimNoLogGame]
  peel_binds α β k x' xs
  exact simIdealInner_le_cdhWord P description machine cCoins degCoins cEnc kEnc n α β k x' xs

/-- Concrete EUF-CMA reduction inequality for `watersSignatureScheme`: bounds the forging
probability of any saved-coin-realized `adversary` at parameter `n` in terms of the CDH word-game
success probability of `watersCDHWordAdversary` whenever `K * m < P.G₀.order (description n)`. -/
theorem succProbability_eufCmaGame_waters_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (adversary : Forger)
    {kPT : ℕ} {Control : Type}
    (machine : MultiTapePTM kPT Bool Control Unit)
    (cCoins degCoins cEnc kEnc n : ℕ)
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (hrunCoins : ∀ a (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary a.1 a.2) s =
        (BitString.uniformList (cCoins * ((encProd encUnary encBits a).length + 1) ^ degCoins)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              coins (encProd encUnary encBits a)) s)
    (hOrd : Probability.dyadicSize n *
      Probability.dyadicSize (2 * watersQueryBudget cCoins degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
    let Q := watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
    let K := Probability.dyadicSize n
    let m := Probability.dyadicSize (2 * Q)
    (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      2 * (K : ℝ) * m *
        ((Game.succProbability
          (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
          (1 + n + Q : ℝ) / 2 ^ n) + (3 + n + Q : ℝ) / 2 ^ n := by
  intro advWord Q K m
  have hadv1 : (Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) : ℝ) ≤
      (Game.succProbability (watersRealIdealGame P description machine cCoins degCoins n) : ℝ) +
        (3 + n + Q : ℝ) / 2 ^ n :=
    Game.coe_succProbability_le_add_of_advantage_le <| by
      exact_mod_cast eufCmaGame_waters_le_realIdeal P hSym description hDesc adversary machine
        cCoins degCoins cEnc kEnc n hlen hrunCoins
  have hreal := realIdeal_le_simIdeal P hSym description machine cCoins degCoins cEnc kEnc n hlen
    hOrd
  have hadv2 : (Game.succProbability
        (watersSimNoLogGame P description machine cCoins degCoins cEnc kEnc n) : ℝ) ≤
      (Game.succProbability
        (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) : ℝ) +
        (1 + n + Q : ℝ) / 2 ^ n :=
    Game.coe_succProbability_le_add_of_advantage_le <| by
      exact_mod_cast simIdeal_le_cdhWordGame P description machine cCoins degCoins cEnc kEnc n
  nlinarith [show (0 : ℝ) ≤ 2 * (K : ℝ) * m by positivity]

/-- **Unregistered adaptive EUF-CMA security step for the fixed-length `watersSignatureScheme` in
the standard model** (not yet verified against PDF; tracking in #5293): if
`P.G₀.CDH (fun n => PMF.pure (description n))` holds for a symmetric pairing group family `P`
(`hSym : P.G₁ = P.G₀.self`) and a deterministic polynomial-time group-description family
`description : ℕ → P.G₀.Desc` (`hDesc`), then `watersSignatureScheme P hSym description hDesc` is
`SignatureScheme.EUFCMA`-secure under `P.G₀.CDH` alone (no random oracle or auxiliary hardness
assumptions; cf. `CDH.eufCma_watersWordScheme`, which additionally uses `hH : HashFamily H`).

* **Literature correspondence (Waters, EUROCRYPT 2005, §7.1 and §7.2, Theorem 2 + following
  paragraph, p. 125, not yet verified against PDF; tracking in #5293):** §7.1 gives the fixed-length
  construction and §7.2 states the security result and sketches how the reduction differs from IBE;
  the published Theorem 2 statement prints a concrete decisional-BDH bound, while the immediately
  following paragraph notes that an existential forgery solves CDH directly and that no artificial
  abort step is needed. This theorem formalizes that CDH claim via an abort-free counting
  reduction rather than Theorem 2's literal decisional-BDH bound, and is not yet registered in
  `CslibFrontierResults` (primary-source PDF verification and registration deferred; tracking in
  #5293).
* **Source-to-Lean mapping:** symmetric pairing `G × G → G_T` ↦ `P : DecodablePairingGroupFamily`
  with `hSym : P.G₁ = P.G₀.self`; setup at `n` ↦ `fun n => PMF.pure (description n)` via `hDesc`;
  fixed message length `n` ↦ `n`-bit `List Bool` messages in `SignatureScheme` (`msg.length = n`);
  admitted forgers ↦ uniform strict oracle-PPT word forgers
  (`IsOraclePPT (encProd encBits encBits)` in `SignatureScheme.EUFCMA`); conclusion ↦ asymptotic
  `Negligible` forgery probability matching asymptotic `P.G₀.CDH`.
* **Formalization-specific setup choices:** dyadic bounds `K n = Probability.dyadicSize n` and
  `m n = Probability.dyadicSize (2 * Q n)` for the replay query budget `Q n = watersQueryBudget ...`
  from `IsOraclePPTOn.exists_savedCoins`; `P.G₀.sampleExp` sampling (contributing negligible gaps
  `(1 + n + Q n) / 2 ^ n` and `(3 + n + Q n) / 2 ^ n`); canonical bit-string encodings/decoders and
  `DecodablePairingGroupFamily.elem₀OrZero` for unconditional word-length bounds; a pre-sampled bank
  of `Q` signing exponents in `watersCDHWordAdversary`; and
  `PrimeOrderGroupFamily.CDH.negligible_inv_order` deriving `K n * m n < p` eventually from
  `P.G₀.CDH`. -/
theorem CDH.eufCma_watersSignatureScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n)) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  apply SignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  obtain ⟨cEnc, kEnc, hlen⟩ := P.G₀.exists_length_encode_le
  obtain ⟨kPT, Control, hfin, machine, cCoins, degCoins, _, hrunCoins⟩ :=
    hadversary.on.exists_savedCoins
  let Q (n : ℕ) : ℕ :=
    watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  let K (n : ℕ) : ℕ := Probability.dyadicSize n
  let m (n : ℕ) : ℕ := Probability.dyadicSize (2 * Q n)
  let advWord := watersCDHWordAdversary P description machine cCoins degCoins cEnc kEnc
  have hQPoly : ComputableInPolyTime Q encUnary encUnary :=
    computableInPolyTime_watersQueryBudget P.G₀ hDesc cCoins degCoins cEnc kEnc
  have hQPb : PolynomiallyBounded fun n =>
      watersQueryBudget cCoins degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length := by
    obtain ⟨cQ, dQ, hQle⟩ := hQPoly.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨cQ, dQ, fun n => by simpa using hQle n⟩
  have hKmPoly : PolynomiallyBounded fun n => K n * m n := by fun_prop
  have hOrd := eventually_lt_order_of_cdh P.G₀ hCDH hKmPoly
  have hcdhNeg : Negligible fun n => Game.succProbability
      (P.G₀.cdhWordGame (fun j => PMF.pure (description j)) advWord n) :=
    (P.toDecodableG₀.cdh_iff_encoded _).mp hCDH advWord
      (isPPTOn_watersCDHWordAdversary P hDesc machine cCoins degCoins cEnc kEnc)
  negligible eventually (hOrd.mono fun n hn =>
    succProbability_eufCmaGame_waters_le P hSym description hDesc adversary machine
      cCoins degCoins cEnc kEnc n hlen hrunCoins hn)

/-- **Standard-model EUF-CMA security on arbitrary-length messages** (Waters, EUROCRYPT 2005,
§7.1, not yet verified against PDF; [KatzLindell2020], Theorem 13.4, p. 468, locator not
verified; tracking in #5293): unlike the fixed-length `watersSignatureScheme`, arbitrary-length
`WordSignatureScheme.EUFCMA` for `watersWordScheme` requires **both**
`hCDH : P.G₀.CDH fun n => PMF.pure (description n)` and a polynomial-time length-preserving
collision-resistant `hH : HashFamily H` (via `SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily` and
`HashAndSign.scheme`). -/
theorem CDH.eufCma_watersWordScheme (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (description n))
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (watersWordScheme P hSym description hDesc H hH.polyTime hH.length_eq).EUFCMA :=
  (CDH.eufCma_watersSignatureScheme P hSym description hDesc hCDH).wordEUFCMA_of_hashFamily hH

end Cslib.Crypto.Waters
