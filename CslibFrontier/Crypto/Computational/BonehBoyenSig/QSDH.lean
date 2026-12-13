/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# The `q`-Strong Diffie–Hellman assumption and modulo-`q` polynomial division

Word-level modulo-`q` monic linear products (`polyProd`, built from
`PrimeOrderGroupFamily.polyMulLinear`), synthetic division by `X + m` (`polyDivLinear`, evaluated
via `Polynomial.evalCoeffList`), and the degree-bounded `q`-Strong Diffie–Hellman (`q`-SDH) game
and assumption `QSDHHard`. Encoded generator power tables `PrimeOrderGroupFamily.powerTable` live
in `CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable`, and clamped power-table
evaluation `PrimeOrderGroupFamily.evalPowers` lives in
`CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.polyProd`, `polyDivLinear`: computable modulo-`q` monic linear
  products and synthetic division by `X + m`.
* `Cslib.Crypto.BonehBoyenSig.QSDHInput`, `encQSDHInput`, `QSDHAdversary`: word-level `q`-SDH
  instance bundle and strict-PPT adversary interface.
* `Cslib.Crypto.BonehBoyenSig.qsdhGame`, `QSDHHard`, `qsdhGuessGen`: the `q`-SDH experiment,
  asymptotic hardness predicate, and trivial `0`-SDH generator-guessing adversary.

## Main results

* `Cslib.Crypto.BonehBoyenSig.evalCoeffList_polyProd`,
  `Cslib.Crypto.BonehBoyenSig.evalCoeffList_polyDivLinear`: algebraic correctness via
  `Polynomial.evalCoeffList`.
* `Cslib.Crypto.BonehBoyenSig.computableInPolyTime_polyProd`,
  `Cslib.Crypto.BonehBoyenSig.computableInPolyTime_polyDivLinear`: uniform plain polynomial-time
  certificates.
* `Cslib.Crypto.BonehBoyenSig.isPPT_qsdhGuessGen`,
  `Cslib.Crypto.BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true`: uniform strict-PPT certificate
  and exact `E_{d ← setup n}[1 / order d]` winning probability of `qsdhGuessGen`.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Polynomial products and synthetic division modulo `q` -/

/-- Build the little-endian coefficients of `β * ∏ m ∈ msgs, (X + m)` modulo `q`, returning `[]`
when `q = 0`. -/
@[expose] def polyProd (q β : ℕ) (msgs : List ℕ) : List ℕ :=
  msgs.foldl (fun acc m => PrimeOrderGroupFamily.polyMulLinear q m acc)
    (if q = 0 then [] else [β % q])

/-- Single synthetic-division step dividing by `(X + m) mod q` from highest degree down. -/
@[expose] def polyDivLinearStep (qm : ℕ × ℕ) (st : List ℕ × ℕ) (c : ℕ) : List ℕ × ℕ :=
  if qm.1 = 0 then ([], 0)
  else (st.2 :: st.1, (c % qm.1 + (qm.1 - (qm.2 * st.2) % qm.1)) % qm.1)

/-- Divide `cs` by `(X + m)` modulo `q`, returning `(quotient, remainder)`. -/
@[expose] def polyDivLinear (q m : ℕ) (cs : List ℕ) : List ℕ × ℕ :=
  cs.reverse.foldl (polyDivLinearStep (q, m)) ([], 0)

/-! ### Algebraic invariants and bounds -/

/-- Evaluating `polyProd q β msgs` at `x : ZMod q` (for `0 < q`) gives `β * ∏ m ∈ msgs, (x + m)`. -/
theorem evalCoeffList_polyProd {q β : ℕ} (hq : 0 < q) (msgs : List ℕ) (x : ZMod q) :
    Polynomial.evalCoeffList x ((polyProd q β msgs).map Nat.cast) =
      (β : ZMod q) * (List.map (fun m : ℕ => x + (m : ZMod q)) msgs).prod := by
  have : NeZero q := ⟨hq.ne'⟩
  unfold polyProd
  simp only [hq.ne', ↓reduceIte, PrimeOrderGroupFamily.evalCoeffList_foldl_polyMulLinear,
    List.map_cons, List.map_nil, Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil,
    mul_zero, add_zero, ZMod.natCast_mod]
  ring

/-- `polyProd q β msgs` has length at most `msgs.length + 1`. -/
theorem polyProd_length_le (q β : ℕ) (msgs : List ℕ) :
    (polyProd q β msgs).length ≤ msgs.length + 1 := by
  unfold polyProd
  have h := PrimeOrderGroupFamily.length_foldl_polyMulLinear_le q msgs
    (if q = 0 then [] else [β % q])
  refine h.trans ?_
  split_ifs <;> simp [Nat.add_comm]

private theorem mem_foldl_polyMulLinear_lt {q : ℕ} :
    ∀ (msgs init : List ℕ), (∀ x ∈ init, x < q) →
      ∀ a ∈ msgs.foldl (fun acc m => PrimeOrderGroupFamily.polyMulLinear q m acc) init, a < q
  | [], _, hinit, _, ha => hinit _ ha
  | m :: msgs, init, _, a, ha =>
    mem_foldl_polyMulLinear_lt msgs (PrimeOrderGroupFamily.polyMulLinear q m init)
      (fun _ hx => PrimeOrderGroupFamily.mem_polyMulLinear_lt hx) a ha

/-- Every coefficient emitted by `polyProd q β msgs` is strictly less than `q`. -/
theorem mem_polyProd_lt {q β : ℕ} {msgs : List ℕ} {a : ℕ} (ha : a ∈ polyProd q β msgs) :
    a < q := by
  refine mem_foldl_polyMulLinear_lt msgs _ ?_ a ha
  split_ifs with hq
  · simp
  · intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ Nat.mod_lt β (Nat.pos_of_ne_zero hq)

/-- At modulus `q = 0`, `polyProd` returns the empty coefficient list. -/
@[simp] theorem polyProd_zero (β : ℕ) (msgs : List ℕ) : polyProd 0 β msgs = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ ha => Nat.not_lt_zero _ (mem_polyProd_lt ha)

private theorem polyDivLinear_foldl_inv {q m : ℕ} (hq : 0 < q) (pre : List ℕ) :
    ∀ acc0 r0, (∀ x ∈ acc0, x < q) → r0 < q →
      let res := pre.foldl (polyDivLinearStep (q, m)) (acc0, r0)
      (∀ x ∈ res.1, x < q) ∧ res.2 < q ∧ res.1.length = acc0.length + pre.length := by
  induction pre with
  | nil =>
    intro acc0 r0 hacc0 hr0
    exact ⟨hacc0, hr0, rfl⟩
  | cons c pre ih =>
    intro acc0 r0 hacc0 hr0
    simp only [List.foldl_cons, polyDivLinearStep, hq.ne', ↓reduceIte]
    have hstep := ih (r0 :: acc0) ((c % q + (q - m * r0 % q)) % q)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr0
        · exact hacc0 x hx)
      (Nat.mod_lt _ hq)
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep.2.2

private noncomputable def hornerPoly (q : ℕ) (rs : List ℕ) (init : Polynomial (ZMod q)) :
    Polynomial (ZMod q) :=
  List.foldl (fun acc (c : ℕ) => Polynomial.X * acc + Polynomial.C (c : ZMod q)) init rs

private theorem hornerPoly_reverse (q : ℕ) (cs : List ℕ) :
    hornerPoly q cs.reverse 0 = Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod q)) := by
  induction cs with
  | nil => simp [hornerPoly]
  | cons c cs ih =>
    rw [List.reverse_cons]
    unfold hornerPoly
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Polynomial.X * hornerPoly q cs.reverse 0 + Polynomial.C (c : ZMod q) =
      Polynomial.ofCoeffList ((c :: cs).map (Nat.cast : ℕ → ZMod q))
    rw [ih, List.map_cons, Polynomial.ofCoeffList_cons, add_comm]

private theorem polyDivLinear_step_ofCoeffList {q m : ℕ} (hq : 0 < q)
    (quot : List ℕ) (r c : ℕ) :
    let st := polyDivLinearStep (q, m) (quot, r) c
    (Polynomial.X + Polynomial.C (m : ZMod q)) *
        Polynomial.ofCoeffList (st.1.map (Nat.cast : ℕ → ZMod q)) +
        Polynomial.C (st.2 : ZMod q) =
      Polynomial.X * ((Polynomial.X + Polynomial.C (m : ZMod q)) *
          Polynomial.ofCoeffList (quot.map (Nat.cast : ℕ → ZMod q)) +
          Polynomial.C (r : ZMod q)) +
        Polynomial.C (c : ZMod q) := by
  have : NeZero q := ⟨hq.ne'⟩
  simp only [polyDivLinearStep, hq.ne', ↓reduceIte, List.map_cons,
    Polynomial.ofCoeffList_cons, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul, map_add, map_neg, map_mul]
  ring

private theorem polyDivLinear_foldl_ofCoeffList {q m : ℕ} (hq : 0 < q) (rs : List ℕ) :
    ∀ quot r,
      let st := rs.foldl (polyDivLinearStep (q, m)) (quot, r)
      (Polynomial.X + Polynomial.C (m : ZMod q)) *
          Polynomial.ofCoeffList (st.1.map (Nat.cast : ℕ → ZMod q)) +
          Polynomial.C (st.2 : ZMod q) =
        hornerPoly q rs
          ((Polynomial.X + Polynomial.C (m : ZMod q)) *
            Polynomial.ofCoeffList (quot.map (Nat.cast : ℕ → ZMod q)) +
            Polynomial.C (r : ZMod q)) := by
  induction rs with
  | nil => intro _ _; rfl
  | cons c rs ih =>
    intro quot r
    simp only [List.foldl_cons, hornerPoly]
    rw [ih]
    simpa [hornerPoly] using congrArg (hornerPoly q rs) (polyDivLinear_step_ofCoeffList hq quot r c)

/-- Polynomial-level synthetic division identity modulo `q`:
`ofCoeffList cs = (X + C m) * ofCoeffList (polyDivLinear q m cs).1 + C (polyDivLinear q m cs).2`. -/
theorem ofCoeffList_polyDivLinear {q m : ℕ} (hq : 0 < q) (cs : List ℕ) :
    Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod q)) =
      (Polynomial.X + Polynomial.C (m : ZMod q)) *
        Polynomial.ofCoeffList ((polyDivLinear q m cs).1.map (Nat.cast : ℕ → ZMod q)) +
        Polynomial.C ((polyDivLinear q m cs).2 : ZMod q) := by
  unfold polyDivLinear
  rw [polyDivLinear_foldl_ofCoeffList hq cs.reverse [] 0]
  simp [hornerPoly_reverse]

/-- Synthetic division identity modulo `q`: `evalCoeffList x cs` equals
`(x + m) * evalCoeffList x (polyDivLinear q m cs).1 + (polyDivLinear q m cs).2`. -/
theorem evalCoeffList_polyDivLinear {q m : ℕ} (hq : 0 < q) (cs : List ℕ) (x : ZMod q) :
    Polynomial.evalCoeffList x (cs.map Nat.cast) =
      (x + (m : ZMod q)) * Polynomial.evalCoeffList x ((polyDivLinear q m cs).1.map Nat.cast) +
        ((polyDivLinear q m cs).2 : ZMod q) := by
  simpa [Polynomial.eval_ofCoeffList] using
    congrArg (Polynomial.eval x) (ofCoeffList_polyDivLinear (m := m) hq cs)

/-- At modulus `q = 0`, `polyDivLinear` returns `([], 0)`. -/
@[simp] theorem polyDivLinear_zero (m : ℕ) (cs : List ℕ) :
    polyDivLinear 0 m cs = ([], 0) := by
  unfold polyDivLinear
  have h : ∀ xs : List ℕ, xs.foldl (polyDivLinearStep (0, m)) ([], 0) = ([], 0) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c xs ih => simpa [polyDivLinearStep] using ih
  exact h cs.reverse

/-- Every quotient coefficient emitted by `polyDivLinear q m cs` is strictly less than `q`. -/
theorem mem_polyDivLinear_quot_lt {q m : ℕ} {cs : List ℕ} {a : ℕ}
    (ha : a ∈ (polyDivLinear q m cs).1) : a < q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at ha
  · exact (polyDivLinear_foldl_inv (m := m) hq cs.reverse [] 0
      (fun _ hx => by simp at hx) hq).1 a ha

/-- Remainder of `polyDivLinear q m cs` is strictly below `q`. -/
theorem polyDivLinear_rem_lt {q m : ℕ} (hq : 0 < q) (cs : List ℕ) :
    (polyDivLinear q m cs).2 < q :=
  (polyDivLinear_foldl_inv (m := m) hq cs.reverse [] 0 (fun _ hx => by simp at hx) hq).2.1

/-- Quotient length of `polyDivLinear q m cs` is at most `cs.length`. -/
theorem polyDivLinear_quot_length_le {q m : ℕ} (cs : List ℕ) :
    (polyDivLinear q m cs).1.length ≤ cs.length := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · unfold polyDivLinear
    have hi := (polyDivLinear_foldl_inv (m := m) hq cs.reverse [] 0
      (fun _ hx => by simp at hx) hq).2.2
    simp only [List.length_nil, Nat.zero_add, List.length_reverse] at hi
    exact hi.le

/-- When `q` is prime, `(β : ZMod q) ≠ 0`, and `-m` differs modulo `q` from every root in `msgs`,
dividing `polyProd q β msgs` by `(X + m)` leaves a nonzero remainder coprime to `q`. -/
theorem polyDivLinear_polyProd_rem_ne_zero {q β m : ℕ} (hq : q.Prime) (msgs : List ℕ)
    (hβ : (β : ZMod q) ≠ 0) (hm : ∀ m' ∈ msgs, (m' : ZMod q) ≠ (m : ZMod q)) :
    let rem := (polyDivLinear q m (polyProd q β msgs)).2
    0 < rem ∧ rem < q ∧ Nat.Coprime rem q := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < q := hq.pos
  have heval := evalCoeffList_polyDivLinear (m := m) hpos (polyProd q β msgs) (-(m : ZMod q))
  rw [evalCoeffList_polyProd hpos] at heval
  simp only [neg_add_cancel, zero_mul, zero_add] at heval
  have hprod : (msgs.map fun m' : ℕ => -(m : ZMod q) + (m' : ZMod q)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0
      rcases h0 with ⟨m', hm', hzm⟩
      exact hm m' hm' (neg_add_eq_zero.mp hzm).symm
  have hrem0 : ((polyDivLinear q m (polyProd q β msgs)).2 : ZMod q) ≠ 0 := by
    rw [← heval]
    exact mul_ne_zero hβ hprod
  have hlt : (polyDivLinear q m (polyProd q β msgs)).2 < q := polyDivLinear_rem_lt hpos _
  have hrem_pos : 0 < (polyDivLinear q m (polyProd q β msgs)).2 := by
    by_contra h0
    have heq0 : (polyDivLinear q m (polyProd q β msgs)).2 = 0 := by omega
    apply hrem0
    rw [heq0, Nat.cast_zero]
  have hcop : Nat.Coprime (polyDivLinear q m (polyProd q β msgs)).2 q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrem_pos hlt)).symm
  exact ⟨hrem_pos, hlt, hcop⟩

/-! ### Polynomial-time certificates for polynomial arithmetic -/

/-- Private input bundle for modulo-`q` linear polynomial division: modulus `q`, root shift `m`,
and coefficient list `cs`. -/
private structure ModPolyArg where
  /-- Modulus `q` (binary `encNat`). -/
  modulus : ℕ
  /-- Linear-factor shift `m` (binary `encNat`). -/
  point : ℕ
  /-- Polynomial coefficient list (`encList encNat`). -/
  coeffs : List ℕ

/-- Private flat encoding of `ModPolyArg`: framed binary `modulus`, framed binary `point`, then
`encList encNat` `coeffs`. -/
private enc_structure encModPolyArg : ModPolyArg where
  modulus : encNat,
  point : encNat,
  coeffs : (encList encNat)

/-- `polyProd` is computable in polynomial time on arbitrary encoded arguments. -/
@[fun_prop]
theorem computableInPolyTime_polyProd {γ : Type} {encIn : γ ↪ List Bool}
    {q β : γ → ℕ} {msgs : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hβ : ComputableInPolyTime β encIn encNat)
    (hmsgs : ComputableInPolyTime msgs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => polyProd (q a) (β a) (msgs a))
      encIn (encList encNat) :=
  PrimeOrderGroupFamily.computableInPolyTime_foldl_polyMulLinear hq hmsgs (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_polyDivLinear_aux :
    ComputableInPolyTime (fun p : ModPolyArg => polyDivLinear p.modulus p.point p.coeffs)
      encModPolyArg (encProd (encList encNat) encNat) := by
  exact (ComputableInPolyTime.foldlWith_spec
    (encA := encNat) (par := fun p : ModPolyArg => (p.modulus, p.point))
    (list := fun p => p.coeffs.reverse)
    (init := fun _ => ([], 0)) (step := polyDivLinearStep)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [polyDivLinearStep])
    (fun p pre acc =>
      if p.modulus = 0 then acc = ([], 0)
      else (∀ x ∈ acc.1, x < p.modulus) ∧ acc.2 < p.modulus ∧ acc.1.length ≤ pre.length)
    (fun p => by split_ifs <;> simp_all [Nat.pos_of_ne_zero])
    (fun p pre acc c _ hinv => by
      split_ifs at hinv ⊢ with hq0
      · simp [polyDivLinearStep, hq0]
      · simp only [polyDivLinearStep, hq0, ↓reduceIte, List.length_cons, List.length_append,
          List.mem_cons]
        refine ⟨fun x hx => ?_, Nat.mod_lt _ (Nat.pos_of_ne_zero hq0), by omega⟩
        rcases hx with rfl | hx
        · exact hinv.2.1
        · exact hinv.1 x hx)
    (size := fun p => 2 * (p.coeffs.length * (2 * (encNat p.modulus).length + 1)) + 1 +
      (encNat p.modulus).length)
    (by growth_poly)
    fun p pre acc hpre hinv => by
      split_ifs at hinv with hq0
      · simp [hinv, hq0]
      · have hpreLen : pre.length ≤ p.coeffs.length := by simpa using hpre.length_le
        have hlen1 := length_encList_le_mul encNat (hinv.2.2.trans hpreLen)
          fun x hx => length_encNat_mono (hinv.1 x hx).le
        have hlen2 := length_encNat_mono hinv.2.1.le
        simp only [length_encProd]
        nlinarith).1

/-- `polyDivLinear` is computable in polynomial time on arbitrary encoded arguments. -/
@[fun_prop]
theorem computableInPolyTime_polyDivLinear {γ : Type} {encIn : γ ↪ List Bool}
    {q m : γ → ℕ} {cs : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => polyDivLinear (q a) (m a) (cs a))
      encIn (encProd (encList encNat) encNat) :=
  computableInPolyTime_polyDivLinear_aux.comp' (g := fun a => ⟨q a, m a, cs a⟩) (by realize_ppt)

/-! ### The `q`-Strong Diffie–Hellman assumption -/

/-- A word-level `q`-SDH challenge instance `(d, [g₀, x•g₀, …, x^deg•g₀], x•g₁)`. -/
structure QSDHInput (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded power table `[g₀, x • g₀, …, x ^ deg • g₀]`. -/
  powers : List (List Bool)
  /-- Encoded companion public element `x • g₁`. -/
  uWord : List Bool

/-- Bit-string encoding of a `q`-SDH challenge instance as `(desc, powers, uWord)`. -/
enc_structure encQSDHInput (P : PairingGroupFamily) : QSDHInput P where
  desc : P.G₀.encDesc, powers : (encList encBits), uWord : encBits

/-- A `q`-SDH adversary outputs a candidate `(c, σWord)` representing `(c, (x + c)⁻¹ • g₀)`. -/
abbrev QSDHAdversary (P : PairingGroupFamily) := ℕ → QSDHInput P → ProbComp (ℕ × List Bool)

/-- Uniform strict-PPT predicate on `q`-SDH adversaries. -/
@[expose] def QSDHAdversary.IsPPT {P : PairingGroupFamily} (A : QSDHAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) (encProd encNat encBits)
    (fun input => A input.1 input.2)

/-- The `q`-SDH game at degree bound `deg n`: draw `d ← setup n` and uniform `x : ZMod q`
(including `x = 0`), hand the adversary `(d, [g₀, …, x^(deg n)•g₀], x•g₁)`, and accept `(c, σWord)`
when `x + c ≠ 0` and `σWord = encode d ((x + c)⁻¹ • g₀)`. -/
@[expose] noncomputable def qsdhGame (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : QSDHAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : QSDHInput P :=
    ⟨d, P.G₀.powerTable d (deg n) x, P.G₁.encode d (x • P.G₁.generator d)⟩
  let (c, σWord) ← ProbComp.eval (adversary n inp)
  return decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
    σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d))

/-- The `q`-Strong Diffie–Hellman assumption for a pairing family `P` and setup law `setup`:
for every polynomially bounded degree `deg`, every uniform strict-PPT adversary succeeds in
`qsdhGame P deg setup` with negligible probability. In `qsdhGame`, the secret exponent `x` is drawn
uniformly from `ZMod q` (including `x = 0`, rather than restricting to `(ZMod q)ˣ`). This is novel
to this library and is a hypothesis, not a theorem.

Compared to the Boneh–Boyen formulation, `QSDHHard` uses a uniform strict-PPT Turing-machine
adversary clocked in the unary security parameter and the full encoded instance length, models the
group setup as an arbitrary distribution `setup : ℕ → PMF P.G₀.Desc`, takes the candidate scalar
`c` as a binary natural number read in `ZMod q`, and checks a word-level group-element output
`σWord`. Textbook `q`-SDH (Boneh–Boyen 2004/2008) is a stronger parameterized assumption than
`PrimeOrderGroupFamily.DiscreteLog`, `CDH`, or `CoCDH` (computing `x` solves `q`-SDH for any `c`
with `x + c ≠ 0`), and no formal implication to or from `DiscreteLog`, `CDH`, `CoCDH`, or
`DecisionBDH` is proved in this library. The assumption is plausible in the generic bilinear group
model on pairing families without algebraic shortcuts for polynomially bounded `deg` and efficiently
samplable nondegenerate `setup` (and fails on fixed descriptors `fun _ => PMF.pure d`, as witnessed
in tests). -/
@[expose] def QSDHHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
    ∀ adversary : QSDHAdversary P,
      adversary.IsPPT →
      Negligible fun n => Game.succProbability (qsdhGame P deg setup adversary n)

/-- Trivial uniform strict-PPT `q`-SDH adversary guessing `(0, g₀)`, which wins `qsdhGame` iff
the secret exponent satisfies `x = 1`, i.e., with probability `E_{d ← setup n}[1 / order d]`. -/
@[expose] def qsdhGuessGen (P : PairingGroupFamily) : QSDHAdversary P :=
  fun _ inp => pure (0, P.G₀.encode inp.desc (P.G₀.generator inp.desc))

/-- `qsdhGuessGen` is uniformly strict PPT. -/
theorem isPPT_qsdhGuessGen (P : PairingGroupFamily) : (qsdhGuessGen P).IsPPT := by
  rw [QSDHAdversary.IsPPT]
  realize_ppt [qsdhGuessGen]

/-- Exact winning probability mass of `qsdhGuessGen` in `qsdhGame`: for every degree schedule
`deg`, setup law `setup`, and security parameter `n`, `qsdhGuessGen` wins with probability
`∑' d, setup n d * (P.G₀.order d)⁻¹`. -/
theorem qsdhGame_qsdhGuessGen_apply_true (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    qsdhGame P deg setup (qsdhGuessGen P) n true =
      ∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹) := by
  simp only [qsdhGame, qsdhGuessGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine tsum_congr fun d => congrArg (setup n d * ·) ?_
  have heq : ∀ x : ZMod (P.G₀.order d),
      (x + ((0 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
        P.G₀.encode d (P.G₀.generator d) =
          P.G₀.encode d ((x + ((0 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)) ↔
      x = 1 := by
    intro x
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    constructor
    · rintro ⟨hx0, henc⟩
      have h1 : (1 : ZMod (P.G₀.order d)) • P.G₀.generator d =
          (x + 0)⁻¹ • P.G₀.generator d := by
        simpa only [one_smul, Nat.cast_zero] using P.G₀.encode_injective d henc
      have hsc := P.G₀.smul_generator_injective d h1
      have hx0' : x ≠ 0 := by simpa only [Nat.cast_zero, add_zero] using hx0
      simpa only [one_mul, add_zero, inv_mul_cancel₀ hx0'] using congrArg (· * x) hsc
    · rintro rfl
      rw [Nat.cast_zero, add_zero, inv_one, one_smul]
      exact ⟨one_ne_zero, rfl⟩
  simp only [heq]
  rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]

end Cslib.Crypto.BonehBoyenSig
