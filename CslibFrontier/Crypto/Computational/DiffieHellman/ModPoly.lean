/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Modulo-`q` Linear-Factor Polynomials and Group-Exponent Evaluation

Shared polynomial-time helpers for modulo-`q` linear-factor polynomial multiplication
(`polyMulLinear`) and clamped little-endian polynomial evaluation in a `PrimeOrderGroupFamily`
from encoded generator power tables (`evalPowers`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.polyMulLinearMod`: multiply a little-endian modulo-`q`
  coefficient list by `X + c` or `a * X + b`.
* `Cslib.Crypto.PrimeOrderGroupFamily.evalPowers`: evaluate a little-endian polynomial in the
  exponent of `F` from an encoded power table `[g₀, x • g₀, …]`, clamping output words above
  `cap`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.ofCoeffList_polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ofCoeffList_foldl_polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.evalCoeffList_polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.evalCoeffList_foldl_polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ofCoeffList_polyMulLinearMod`,
  `Cslib.Crypto.PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod`: algebraic polynomial and
  evaluation identities modulo `q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_polyMulLinear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_polyMulLinearMod`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_foldl_polyMulLinear`: uniform
  polynomial-time certificates for `polyMulLinear`, `polyMulLinearMod`, and iterated products.
* `Cslib.Crypto.PrimeOrderGroupFamily.length_evalPowers_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.evalPowers_eq_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.evalPowers_ofFn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_evalPowers`: algebraic correctness and
  clamped polynomial-time evaluation in `F`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

/-- Multiply a little-endian modulo-`q` coefficient list `p` by `(X + c)`, returning `[]` when
`q = 0`. -/
@[expose]
def polyMulLinear (q c : ℕ) (p : List ℕ) : List ℕ :=
  if q = 0 then []
  else ((0 :: p).zip ((p.map fun a => c * a % q) ++ [0])).map fun ab => (ab.1 + ab.2) % q

/-- The output of `polyMulLinear q c p` has length at most `p.length + 1`. -/
theorem length_polyMulLinear_le (q c : ℕ) (p : List ℕ) :
    (polyMulLinear q c p).length ≤ p.length + 1 := by
  unfold polyMulLinear
  split_ifs
  · exact Nat.zero_le _
  · simp

/-- Every coefficient emitted by `polyMulLinear q c p` is strictly less than `q`. -/
theorem mem_polyMulLinear_lt {q c : ℕ} {p : List ℕ} {a : ℕ}
    (ha : a ∈ polyMulLinear q c p) : a < q := by
  unfold polyMulLinear at ha
  split_ifs at ha with hq
  · simp at ha
  · obtain ⟨ab, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)

private lemma ofCoeffList_zip_add_mod {q : ℕ} [NeZero q] :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      Polynomial.ofCoeffList
          (((l₁.zip l₂).map fun ab => (ab.1 + ab.2) % q).map (Nat.cast : ℕ → ZMod q)) =
      Polynomial.ofCoeffList (l₁.map (Nat.cast : ℕ → ZMod q)) +
        Polynomial.ofCoeffList (l₂.map (Nat.cast : ℕ → ZMod q))
  | [], [], _ => by simp
  | a :: l₁, b :: l₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.map_cons, Polynomial.ofCoeffList_cons,
      ZMod.natCast_mod, Nat.cast_add, map_add]
    rw [ofCoeffList_zip_add_mod hlen]
    ring

private lemma ofCoeffList_map_mul_mod {q : ℕ} [NeZero q] (c : ℕ) :
    ∀ (p : List ℕ),
      Polynomial.ofCoeffList ((p.map fun a => c * a % q).map (Nat.cast : ℕ → ZMod q)) =
        Polynomial.C (c : ZMod q) * Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q))
  | [] => by simp
  | a :: p => by
    simp only [List.map_cons, Polynomial.ofCoeffList_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [ofCoeffList_map_mul_mod c p]
    ring

private lemma ofCoeffList_map_mul_append_zero {q : ℕ} [NeZero q] (c : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList
        (((p.map fun a => c * a % q) ++ [0]).map (Nat.cast : ℕ → ZMod q)) =
      Polynomial.C (c : ZMod q) * Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  simp only [List.map_append, List.map_singleton, Nat.cast_zero,
    Polynomial.ofCoeffList_append_singleton, map_zero, zero_mul, add_zero]
  exact ofCoeffList_map_mul_mod c p

/-- Multiplying `p` by `(X + c)` via `polyMulLinear` multiplies its `ZMod q` polynomial by
`X + C c`. -/
theorem ofCoeffList_polyMulLinear {q : ℕ} [NeZero q] (c : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList ((polyMulLinear q c p).map (Nat.cast : ℕ → ZMod q)) =
      (Polynomial.X + Polynomial.C (c : ZMod q)) *
        Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  unfold polyMulLinear
  simp only [NeZero.ne q, ↓reduceIte]
  rw [ofCoeffList_zip_add_mod (by simp), ofCoeffList_map_mul_append_zero]
  simp only [List.map_cons, Nat.cast_zero, Polynomial.ofCoeffList_cons, map_zero, zero_add]
  ring

/-- Folding `polyMulLinear` over a list of constants `cs` multiplies the `ZMod q` polynomial of
`init` by `∏ c ∈ cs, (X + C c)`. -/
theorem ofCoeffList_foldl_polyMulLinear {q : ℕ} [NeZero q] :
    ∀ (cs init : List ℕ),
      Polynomial.ofCoeffList
          ((cs.foldl (fun acc c => polyMulLinear q c acc) init).map (Nat.cast : ℕ → ZMod q)) =
        (cs.map fun c : ℕ => Polynomial.X + Polynomial.C (c : ZMod q)).prod *
          Polynomial.ofCoeffList (init.map (Nat.cast : ℕ → ZMod q))
  | [], init => by simp
  | c :: cs, init => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ofCoeffList_foldl_polyMulLinear cs (polyMulLinear q c init), ofCoeffList_polyMulLinear]
    ring

/-- Multiplying `p` by `(X + c)` via `polyMulLinear` multiplies its `ZMod q` evaluation at `α`
by `α + c`. -/
theorem evalCoeffList_polyMulLinear {q : ℕ} [NeZero q] (c : ℕ) (p : List ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α ((polyMulLinear q c p).map Nat.cast) =
      (α + (c : ZMod q)) * Polynomial.evalCoeffList α (p.map Nat.cast) := by
  simpa [Polynomial.eval_ofCoeffList] using
    congrArg (Polynomial.eval α) (ofCoeffList_polyMulLinear (q := q) c p)

/-- Folding `polyMulLinear` over a list of constants `cs` multiplies the `ZMod q` evaluation of
`init` by `∏ c ∈ cs, (α + c)`. -/
theorem evalCoeffList_foldl_polyMulLinear {q : ℕ} [NeZero q] (α : ZMod q) (cs init : List ℕ) :
    Polynomial.evalCoeffList α
        ((cs.foldl (fun acc c => polyMulLinear q c acc) init).map Nat.cast) =
      (cs.map fun c : ℕ => α + (c : ZMod q)).prod *
        Polynomial.evalCoeffList α (init.map Nat.cast) := by
  simpa [Polynomial.eval_ofCoeffList, Polynomial.eval_list_prod, List.map_map,
    Function.comp_def] using
    congrArg (Polynomial.eval α) (ofCoeffList_foldl_polyMulLinear (q := q) cs init)

/-- Folding `polyMulLinear` increases length by at most `cs.length`. -/
theorem length_foldl_polyMulLinear_le (q : ℕ) :
    ∀ (cs init : List ℕ),
      (cs.foldl (fun acc c => polyMulLinear q c acc) init).length ≤ init.length + cs.length
  | [], init => le_rfl
  | c :: cs, init => by
    have hstep := length_foldl_polyMulLinear_le q cs (polyMulLinear q c init)
    have hlen := length_polyMulLinear_le q c init
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- `polyMulLinear` is computable in polynomial time under computed inputs `(q, c, p)`. -/
@[fun_prop]
theorem computableInPolyTime_polyMulLinear {γ : Type} {encIn : γ ↪ List Bool}
    {q c : γ → ℕ} {p : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hp : ComputableInPolyTime p encIn (encList encNat)) :
    ComputableInPolyTime (fun a => polyMulLinear (q a) (c a) (p a)) encIn (encList encNat) := by
  realize_ppt [polyMulLinear]

/-- Multiply a little-endian modulo-`q` coefficient list `p` by `(a * X + b)`, returning `[]`
when `q = 0`. -/
@[expose]
def polyMulLinearMod (q a b : ℕ) (p : List ℕ) : List ℕ :=
  if q = 0 then []
  else ((0 :: p.map fun c => a * c % q).zip ((p.map fun c => b * c % q) ++ [0])).map
    fun ab => (ab.1 + ab.2) % q

/-- The output of `polyMulLinearMod q a b p` has length at most `p.length + 1`. -/
theorem length_polyMulLinearMod_le (q a b : ℕ) (p : List ℕ) :
    (polyMulLinearMod q a b p).length ≤ p.length + 1 := by
  unfold polyMulLinearMod
  split_ifs
  · exact Nat.zero_le _
  · simp

/-- Multiplying `p` by `(a * X + b)` via `polyMulLinearMod` multiplies its `ZMod q` polynomial by
`C a * X + C b`. -/
theorem ofCoeffList_polyMulLinearMod {q : ℕ} [NeZero q] (a b : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList ((polyMulLinearMod q a b p).map (Nat.cast : ℕ → ZMod q)) =
      (Polynomial.C (a : ZMod q) * Polynomial.X + Polynomial.C (b : ZMod q)) *
        Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  unfold polyMulLinearMod
  simp only [NeZero.ne q, ↓reduceIte]
  rw [ofCoeffList_zip_add_mod (by simp), List.map_cons, Nat.cast_zero,
    Polynomial.ofCoeffList_cons, map_zero, zero_add, ofCoeffList_map_mul_mod,
    ofCoeffList_map_mul_append_zero]
  ring

/-- Multiplying `p` by `(a * X + b)` via `polyMulLinearMod` multiplies its `ZMod q` evaluation at
`α` by `a * α + b`. -/
theorem evalCoeffList_polyMulLinearMod {q : ℕ} [NeZero q] (a b : ℕ) (p : List ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α ((polyMulLinearMod q a b p).map Nat.cast) =
      ((a : ZMod q) * α + (b : ZMod q)) * Polynomial.evalCoeffList α (p.map Nat.cast) := by
  simpa [Polynomial.eval_ofCoeffList] using
    congrArg (Polynomial.eval α) (ofCoeffList_polyMulLinearMod (q := q) a b p)

/-- `polyMulLinearMod` is computable in polynomial time under computed inputs `(q, a, b, p)`. -/
@[fun_prop]
theorem computableInPolyTime_polyMulLinearMod {γ : Type} {encIn : γ ↪ List Bool}
    {q a b : γ → ℕ} {p : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hp : ComputableInPolyTime p encIn (encList encNat)) :
    ComputableInPolyTime (fun x => polyMulLinearMod (q x) (a x) (b x) (p x))
      encIn (encList encNat) := by
  realize_ppt [polyMulLinearMod]

/-- Iterated `polyMulLinear` over a computed list `cs` starting from `init` is computable in
polynomial time. -/
theorem computableInPolyTime_foldl_polyMulLinear {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {cs init : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hinit : ComputableInPolyTime init encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => (cs a).foldl (fun acc c => polyMulLinear (q a) c acc) (init a))
      encIn (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × ℕ => polyMulLinear z.1.1 z.2 z.1.2)
      (encProd (encProd encNat (encList encNat)) encNat) (encList encNat) := by
    realize_ppt
  exact (ComputableInPolyTime.foldlWith_spec
    (step := fun q acc c => polyMulLinear q c acc) hq hcs hinit hstep
    (fun a pre acc =>
      (pre = [] ∧ acc = init a) ∨
        (acc.length ≤ (init a).length + pre.length ∧ ∀ x ∈ acc, x < q a))
    (fun a => Or.inl ⟨rfl, rfl⟩)
    (fun a pre acc c _ hinv => by
      have hlen : acc.length ≤ (init a).length + pre.length := by
        rcases hinv with ⟨rfl, rfl⟩ | ⟨hlen, _⟩
        · exact Nat.le_add_right _ _
        · exact hlen
      have hlen' := length_polyMulLinear_le (q a) c acc
      simp only [List.length_append, List.length_singleton]
      exact Or.inr ⟨by omega, fun x hx => mem_polyMulLinear_lt hx⟩)
    (size := fun a => (encList encNat (init a)).length +
      ((init a).length + (cs a).length) * (2 * (encNat (q a)).length + 1))
    (by growth_poly)
    fun a pre acc hpre hinv => by
      rcases hinv with ⟨_, rfl⟩ | ⟨hlen, hlt⟩
      · exact Nat.le_add_right _ _
      · exact (length_encList_le_mul encNat (hlen.trans (Nat.add_le_add_left hpre.length_le _))
          fun x hx => length_encNat_mono (hlt x hx).le).trans (Nat.le_add_left _ _)).1

/-- Evaluate a little-endian polynomial `coeffs` in `F.Carrier d` from a table `powersWords` of
encoded generator powers `[g₀, x • g₀, …]`, clamping intermediate lengths above `cap`. -/
@[expose]
def evalPowers (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (coeffs : List ℕ) (powersWords : List (List Bool)) : List Bool :=
  F.cappedAddFold cap d (F.encode d 0)
    ((coeffs.zip powersWords).map fun cw => F.smul (d, cw.1, cw.2))

private lemma evalPowers_foldl_aux (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (x : ZMod (F.order d)) (g : F.Carrier d) :
    ∀ (coeffs : List ℕ) (powersWords : List (List Bool)) (k : ℕ) (y : F.Carrier d)
      (hlen : coeffs.length ≤ powersWords.length),
      (∀ i (hi : i < coeffs.length),
        powersWords[i]'(hi.trans_le hlen) = F.encode d (x ^ (k + i) • g)) →
      F.cappedAddFold cap d (F.encode d y)
          ((coeffs.zip powersWords).map fun cw => F.smul (d, cw.1, cw.2)) =
        F.encode d (y + (x ^ k * Polynomial.evalCoeffList x (coeffs.map Nat.cast)) • g)
  | [], _, _, y, _, _ => by simp
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | c :: cs, p :: ps, k, y, hlen, hpow => by
    have hp : p = F.encode d (x ^ k • g) := by
      simpa using hpow 0 (Nat.zero_lt_succ _)
    have hlen' : cs.length ≤ ps.length := Nat.succ_le_succ_iff.mp hlen
    rw [List.zip_cons_cons, List.map_cons, F.cappedAddFold_cons, hp, F.smul_encode, F.add_encode]
    simp only [hcap _, ↓reduceIte]
    rw [evalPowers_foldl_aux F cap d hcap x g cs ps (k + 1)
      (y + (c : ZMod (F.order d)) • (x ^ k • g)) hlen'
      fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hpow (i + 1) (Nat.succ_lt_succ hi)]
    congr 1
    simp only [List.map_cons, Polynomial.evalCoeffList_cons, smul_smul, pow_succ']
    module

/-- Evaluating `F.evalPowers cap d coeffs powersWords` on valid encoded powers `[g, x • g, …]`
under a valid encoding cap yields `F.encode d ((evalCoeffList x coeffs) • g)`. -/
theorem evalPowers_eq_encode (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (coeffs : List ℕ) (powersWords : List (List Bool))
    (x : ZMod (F.order d)) (g : F.Carrier d)
    (hlen : coeffs.length ≤ powersWords.length)
    (hpow : ∀ i (hi : i < coeffs.length),
      powersWords[i]'(hi.trans_le hlen) = F.encode d (x ^ i • g)) :
    F.evalPowers cap d coeffs powersWords =
      F.encode d ((Polynomial.evalCoeffList x (coeffs.map Nat.cast)) • g) := by
  unfold evalPowers
  simpa using evalPowers_foldl_aux F cap d hcap x g coeffs powersWords 0 0 hlen
    fun i hi => by simpa using hpow i hi

/-- Specialization of `evalPowers_eq_encode` to `List.ofFn` generator power tables. -/
theorem evalPowers_ofFn (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (x : ZMod (F.order d)) (g : F.Carrier d) (m : ℕ) (coeffs : List ℕ)
    (hlen : coeffs.length ≤ m) :
    F.evalPowers cap d coeffs
      ((List.ofFn fun i : Fin m => (x ^ i.val) • g).map (F.encode d)) =
      F.encode d ((Polynomial.evalCoeffList x (coeffs.map Nat.cast)) • g) := by
  refine F.evalPowers_eq_encode cap d hcap coeffs _ x g (by simpa using hlen) fun i hi => ?_
  simp [List.getElem_ofFn]

/-- Evaluating `F.evalPowers cap d [] powersWords` returns `F.encode d 0` without requiring an
encoding cap hypothesis `hcap`. -/
@[simp]
theorem evalPowers_nil (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (powersWords : List (List Bool)) :
    F.evalPowers cap d [] powersWords = F.encode d 0 := by
  simp [evalPowers]

/-- Output word length of `F.evalPowers cap d coeffs powersWords` is clamped to at most
`max (F.encode d 0).length cap`. -/
theorem length_evalPowers_le (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (coeffs : List ℕ) (powersWords : List (List Bool)) :
    (F.evalPowers cap d coeffs powersWords).length ≤ max (F.encode d 0).length cap :=
  F.length_cappedAddFold_le cap d (F.encode d 0) _

/-- Clamped `F.evalPowers` is computable in polynomial time on arbitrary encoded inputs. -/
@[fun_prop]
theorem computableInPolyTime_evalPowers (F : PrimeOrderGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {cap : γ → ℕ} {d : γ → F.Desc}
    {coeffs : γ → List ℕ} {powersWords : γ → List (List Bool)}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat))
    (hpowers : ComputableInPolyTime powersWords encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => F.evalPowers (cap a) (d a) (coeffs a) (powersWords a))
      encIn encBits := by
  have hzero : ComputableInPolyTime (fun a => F.encode (d a) 0) encIn encBits :=
    (F.computableInPolyTime_smul_comp hd (.const 0)
      (F.computableInPolyTime_encode_generator hd)).of_enc_eq fun _ => by
        rw [F.smul_encode, Nat.cast_zero, zero_smul]
  have hsum : ComputableInPolyTime
      (fun a => ((coeffs a).zip (powersWords a)).map fun cw => F.smul (d a, cw.1, cw.2))
      encIn (encList encBits) := by
    realize_ppt
  exact F.computableInPolyTime_cappedAddFold hcap hd hzero hsum

end Cslib.Crypto.PrimeOrderGroupFamily
