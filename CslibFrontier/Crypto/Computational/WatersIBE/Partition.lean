/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Bellare–Ristenpart Partition Counting for Waters Hash

This module provides the combinatorics and scalar-hash algebra underlying the non-aborting
Bellare–Ristenpart (EUROCRYPT 2009) partition analysis for Waters-style IBE (`WatersIBE.Scheme`);
it is an internal development step toward the unregistered adaptive-ID security reduction in
`WatersIBE.Security` (primary-source locator verification and registration tracked in `#5293`).

For a dyadic modulus `m`, index bound `L > len`, and uniform partition seed
`(kIdx, xH, xT) ∈ Fin L × Fin m × (Fin len → Fin m)`, define the integer-valued hash
`watersSumXT xT id = ∑_{i : id[i] = true} xT[i]` and its modular reduction
`watersSimFMod q kIdx m xH xT id = (xH + watersSumXT xT id - kIdx * m) mod q`. When
`(L + len + 1) * m < q`, modular vanishing coincides with exact integer equality
`xH + watersSumXT xT id = kIdx * m` (`watersSeedZero`). Under this condition, any fixed target
identity of length `len` is hit with probability `γ = (L * m)⁻¹`, and avoiding up to `Q ≤ m`
distinct queried identities of length `len` stays within the window `[γ - δ, γ]` where
`δ = Q / (L * m²)`.

## Main definitions

* `Cslib.Crypto.WatersIBE.watersSumXT`: natural-number subset sum `∑_{id_i = 1} xT_i`.
* `Cslib.Crypto.WatersIBE.watersSimFMod`: modular evaluation `(xH + watersSumXT xT id - k * m) % q`.
* `Cslib.Crypto.WatersIBE.goodWatersSeedPred`: Boolean predicate that the challenge identity hits
  `0 mod q` while no queried length-`len` identity does.

## Main results

* `Cslib.Crypto.WatersIBE.computableInPolyTime_watersSumXT`: polynomial-time certificate for
  `watersSumXT`.
* `Cslib.Crypto.WatersIBE.watersScalarHash_eq_nat`,
  `Cslib.Crypto.WatersIBE.watersScalarHash_linear`,
  `Cslib.Crypto.WatersIBE.watersSumXT_mod_zmod`,
  `Cslib.Crypto.WatersIBE.zmod_watersSimFMod`: `ZMod q` compatibility and linearity of the scalar
  Waters hash.
* `Cslib.Crypto.WatersIBE.waters_delta_le_gamma`: `Q / (L * m²) ≤ (L * m)⁻¹` whenever `Q ≤ m`.
* `Cslib.Crypto.WatersIBE.goodWatersSeed_prob_window`: Bellare–Ristenpart non-abort probability
  window `γ - δ ≤ Pr[good] ≤ γ`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; tracked in `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  tracked in `#5293`).
-/

public section

namespace Cslib.Crypto.WatersIBE

open Cslib Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Subset Sum, Polytime Bound, and Modular Linearity -/

/-- Natural-number positive sum `∑_{i : id[i] = true} xT[i]` matching `watersHashWord`. -/
@[expose]
def watersSumXT (xT : List ℕ) (ident : List Bool) : ℕ :=
  (ident.zip xT).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0

@[simp]
private theorem watersSumXT_nil (xT : List ℕ) : watersSumXT xT [] = 0 := rfl

private theorem list_foldl_watersSum_shift (xs : List (Bool × ℕ)) (acc : ℕ) :
    xs.foldl (fun a (p : Bool × ℕ) => if p.1 then a + p.2 else a) acc =
      acc + xs.foldl (fun a (p : Bool × ℕ) => if p.1 then a + p.2 else a) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases x.1 with
    | false => exact ih acc
    | true => simp only [↓reduceIte, zero_add]; rw [ih (acc + x.2), ih x.2]; omega

private theorem watersSumXT_cons (b : Bool) (hd : ℕ) (tl : List ℕ) (rest : List Bool) :
    watersSumXT (hd :: tl) (b :: rest) = (if b then hd else 0) + watersSumXT tl rest := by
  unfold watersSumXT
  simp only [List.zip_cons_cons, List.foldl_cons]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  | true => simp only [↓reduceIte, Nat.zero_add]; exact list_foldl_watersSum_shift _ hd

private theorem watersSumXT_le_mul (xT : List ℕ) (ident : List Bool) (m : ℕ)
    (hxT : ∀ x ∈ xT, x < m) :
    watersSumXT xT ident ≤ ident.length * (m - 1) := by
  induction ident generalizing xT with
  | nil => simp
  | cons b rest ih =>
    cases xT with
    | nil => simp [watersSumXT]
    | cons hd tl =>
      rw [watersSumXT_cons, List.length_cons, Nat.succ_mul]
      have hhd : (if b then hd else 0) ≤ m - 1 := by
        cases b
        · simp
        · exact Nat.le_sub_one_of_lt (hxT hd List.mem_cons_self)
      have htl := ih tl (fun x hx => hxT x (List.mem_cons_of_mem hd hx))
      omega

private theorem watersSumFold_lt_two_pow (xs : List (Bool × ℕ)) :
    xs.foldl (fun acc p => if p.1 then acc + p.2 else acc) 0 <
      2 ^ (encList (encProd encBool encNat) xs).length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_watersSum_shift tl]
    have hhd : (if x.1 then x.2 else 0) < 2 ^ (encNat x.2).length := by
      cases x.1
      · exact Nat.two_pow_pos _
      · rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mp le_rfl
    have hlen : (encNat x.2).length + (encList (encProd encBool encNat) tl).length + 1 ≤
        (encList (encProd encBool encNat) (x :: tl)).length := by
      enc_len
    have h1 := lt_of_lt_of_le hhd (Nat.pow_le_pow_right (by norm_num) (by omega :
      (encNat x.2).length ≤ (encList (encProd encBool encNat) (x :: tl)).length - 1))
    have h2 := lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega :
      (encList (encProd encBool encNat) tl).length ≤
        (encList (encProd encBool encNat) (x :: tl)).length - 1))
    have hpow : 2 * 2 ^ ((encList (encProd encBool encNat) (x :: tl)).length - 1) =
        2 ^ (encList (encProd encBool encNat) (x :: tl)).length := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

/-- `watersSumXT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersSumXT {α : Type} {encIn : α ↪ List Bool}
    {xT : α → List ℕ} {ident : α → List Bool}
    (hxT : ComputableInPolyTime xT encIn (encList encNat))
    (hid : ComputableInPolyTime ident encIn encBits) :
    ComputableInPolyTime (fun a => watersSumXT (xT a) (ident a)) encIn encNat := by
  let E := encProd (encList encNat) encBits
  have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2.zip p.1) E
      (encList (encProd encBool encNat)) := by polytime
  have hstep : ComputableInPolyTime (fun q : ℕ × (Bool × ℕ) => if q.2.1 then q.1 + q.2.2 else q.1)
      (encProd encNat (encProd encBool encNat)) encNat := by realize_ppt
  have hsum : ComputableInPolyTime (fun p : List ℕ × List Bool => watersSumXT p.1 p.2) E encNat :=
    ComputableInPolyTime.foldl' hzip (ComputableInPolyTime.const 0) hstep
      (B := fun p => (encList (encProd encBool encNat) (p.2.zip p.1)).length)
      hzip.polyBounded_length fun p i _ =>
        length_encNat_le_of_lt_two_pow <|
          lt_of_lt_of_le (watersSumFold_lt_two_pow ((p.2.zip p.1).take i))
            (Nat.pow_le_pow_right (by norm_num) (length_encList_take_le _ _ i))
  exact hsum.comp (hxT.prod hid)

private theorem list_foldl_watersScalar_eq_nat (q : ℕ) (xs : List (Bool × ℕ)) (acc : ℕ) :
    xs.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a) (acc : ZMod q) =
      ((xs.foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + p.2 else a) acc : ℕ) :
        ZMod q) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases hb : x.1 <;> simp only [List.foldl_cons, hb, Bool.false_eq_true, ↓reduceIte]
    · exact ih acc
    · rw [← Nat.cast_add]; exact ih (acc + x.2)

/-- `watersScalarHash` equals the modular cast of `head + watersSumXT tail ident`. -/
theorem watersScalarHash_eq_nat (q head : ℕ) (tail : List ℕ) (ident : List Bool) :
    watersScalarHash q head tail ident = ((head + watersSumXT tail ident : ℕ) : ZMod q) := by
  dsimp only [watersScalarHash, watersSumXT]
  rw [list_foldl_watersScalar_eq_nat, list_foldl_watersSum_shift]

private theorem list_foldl_waters_congr_zmod {q : ℕ} (bs : List Bool) (acc : ZMod q)
    (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length)
    (hget : ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), (l₁[i] : ZMod q) = (l₂[i] : ZMod q)) :
    (bs.zip l₁).foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a) acc =
      (bs.zip l₂).foldl (fun a (p : Bool × ℕ) => if p.1 = true then a + (p.2 : ZMod q) else a)
        acc := by
  induction bs generalizing acc l₁ l₂ with
  | nil => simp
  | cons c cs ih =>
    cases l₁ with
    | nil => cases l₂ <;> simp_all
    | cons x₁ xs₁ =>
      cases l₂ with
      | nil => simp at hl
      | cons x₂ xs₂ =>
        simp only [List.zip_cons_cons, List.foldl_cons]
        have hx : (x₁ : ZMod q) = (x₂ : ZMod q) :=
          hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hxs : ∀ i (hi₁ : i < xs₁.length) (hi₂ : i < xs₂.length),
            (xs₁[i] : ZMod q) = (xs₂[i] : ZMod q) := fun i hi₁ hi₂ =>
          hget (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂)
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ih acc xs₁ xs₂ (Nat.succ.inj hl) hxs
        · rw [hx]; exact ih (acc + (x₂ : ZMod q)) xs₁ xs₂ (Nat.succ.inj hl) hxs

/-- Reducing each coordinate modulo `q` preserves `watersSumXT` in `ZMod q`. -/
theorem watersSumXT_mod_zmod {q : ℕ} [NeZero q] (len : ℕ) (f : Fin len → ℕ)
    (ident : List Bool) :
    ((watersSumXT (List.ofFn fun i => (f i : ZMod q).val) ident : ℕ) : ZMod q) =
      ((watersSumXT (List.ofFn f) ident : ℕ) : ZMod q) := by
  have h1 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (f i : ZMod q).val) ident
  have h2 := watersScalarHash_eq_nat q 0 (List.ofFn f) ident
  simp only [zero_add] at h1 h2
  rw [← h1, ← h2]
  dsimp only [watersScalarHash]
  simp only [Nat.cast_zero]
  refine list_foldl_waters_congr_zmod ident 0 _ _ (by simp) fun i _ _ => ?_
  simp only [List.getElem_ofFn, ZMod.natCast_zmod_val]

private theorem list_foldl_waters_linear_zmod (q : ℕ) [NeZero q] (a : ZMod q) (l : List Bool)
    (accX accY : ZMod q) (fX : List ℕ) (fY fZ' : List (ZMod q))
    (hxy : fX.length = fY.length) (hzy : fZ'.length = fY.length)
    (hpt : ∀ k (hk1 : k < fZ'.length) (hk2 : k < fX.length) (hk3 : k < fY.length),
      fZ'[k] = (fX[k] : ZMod q) * a + fY[k]) :
    (l.zip (fZ'.map ZMod.val)).foldl
        (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc) (accX * a + accY) =
      (l.zip fX).foldl (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc) accX * a +
      (l.zip (fY.map ZMod.val)).foldl
        (fun acc p => if p.1 = true then acc + (p.2 : ZMod q) else acc) accY := by
  induction l generalizing accX accY fX fY fZ' with
  | nil => simp
  | cons bh bt ih =>
    cases fX with
    | nil =>
      obtain rfl : fY = [] := List.length_eq_zero_iff.mp (by rw [← hxy]; rfl)
      obtain rfl : fZ' = [] := List.length_eq_zero_iff.mp (by simpa using hzy)
      simp
    | cons xh xt =>
      cases fY with
      | nil => simp at hxy
      | cons yh yt =>
        cases fZ' with
        | nil => simp at hzy
        | cons zh zt =>
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
          have h0 : zh = (xh : ZMod q) * a + yh :=
            hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have htail : ∀ k (hk1 : k < zt.length) (hk2 : k < xt.length) (hk3 : k < yt.length),
              zt[k] = (xt[k] : ZMod q) * a + yt[k] :=
            fun k hk1 hk2 hk3 => hpt (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)
              (Nat.succ_lt_succ hk3)
          cases bh <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ih accX accY xt yt zt (Nat.succ.inj hxy) (Nat.succ.inj hzy) htail
          · rw [h0, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              show accX * a + accY + ((xh : ZMod q) * a + yh) =
                (accX + (xh : ZMod q)) * a + (accY + yh) by ring]
            exact ih (accX + (xh : ZMod q)) (accY + yh) xt yt zt
              (Nat.succ.inj hxy) (Nat.succ.inj hzy) htail

/-- Linearity of `watersSumXT` modulo `q` under affine combinations `zT i = xT i * a + yT i`. -/
theorem watersScalarHash_linear (q len : ℕ) [NeZero q] (a : ZMod q)
    (xT : Fin len → ℕ) (yT zT : Fin len → ZMod q)
    (hz : ∀ i, zT i = (xT i : ZMod q) * a + yT i) (ident : List Bool) :
    (watersSumXT (List.ofFn fun i => (zT i).val) ident : ZMod q) =
      (watersSumXT (List.ofFn xT) ident : ZMod q) * a +
        (watersSumXT (List.ofFn fun i => (yT i).val) ident : ZMod q) := by
  have hx1 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (zT i).val) ident
  have hx2 := watersScalarHash_eq_nat q 0 (List.ofFn xT) ident
  have hx3 := watersScalarHash_eq_nat q 0 (List.ofFn fun i => (yT i).val) ident
  simp only [zero_add] at hx1 hx2 hx3
  rw [← hx1, ← hx2, ← hx3]
  dsimp only [watersScalarHash]
  have hfres := list_foldl_waters_linear_zmod q a ident 0 0 (List.ofFn xT) (List.ofFn yT)
    (List.ofFn zT) (by simp) (by simp) (fun k _ _ _ => by simp [hz])
  simp only [List.map_ofFn, Function.comp_def, zero_mul, zero_add] at hfres
  simpa only [Nat.cast_zero] using hfres

/-- Modular Waters partition function `(xH + watersSumXT xT ident - kIdx * m) mod q`. -/
@[expose]
def watersSimFMod (q kIdx m xH : ℕ) (xT : List ℕ) (ident : List Bool) : ℕ :=
  (xH + watersSumXT xT ident + (q - (kIdx * m) % q)) % q

/-- Cast of `watersSimFMod` into `ZMod q`. -/
theorem zmod_watersSimFMod (q kIdx m xH : ℕ) [NeZero q] (xT : List ℕ) (ident : List Bool) :
    ((watersSimFMod q kIdx m xH xT ident : ℕ) : ZMod q) =
      (((xH + (q - (kIdx * m) % q)) % q : ℕ) : ZMod q) +
        (watersSumXT xT ident : ZMod q) := by
  dsimp only [watersSimFMod]
  simp only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg]
  ring

/-! ### Exact Zero-Set Cardinality and Pairwise Collisions -/

private theorem watersSumXT_ofFn_congr {len m : ℕ} {f g : Fin len → Fin m} {ident : List Bool}
    (hlen : ident.length = len) (hdiff : ∀ i : Fin len, ident[i.val] = true → f i = g i) :
    watersSumXT (List.ofFn fun i => (f i).val) ident =
      watersSumXT (List.ofFn fun i => (g i).val) ident := by
  induction ident generalizing len with
  | nil => subst hlen; simp
  | cons b rest ih =>
    cases len with
    | zero => simp at hlen
    | succ k =>
      simp only [List.ofFn_succ, watersSumXT_cons]
      have ih' := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (Nat.succ.inj hlen)
        fun i hi => hdiff i.succ (by simpa using hi)
      cases b with
      | false => simpa using ih'
      | true => have h0 : f 0 = g 0 := hdiff 0 (by simp); simpa [h0] using ih'

private theorem watersSumXT_ofFn_eq_add {len m : ℕ} (f : Fin len → Fin m) {ident : List Bool}
    (hlen : ident.length = len) (j : Fin len) (hj : ident[j.val] = true) :
    ∃ sRest : ℕ,
      ∀ g : Fin len → Fin m, (∀ i : Fin len, i ≠ j → g i = f i) →
        watersSumXT (List.ofFn fun i => (g i).val) ident = (g j).val + sRest := by
  induction ident generalizing len with
  | nil => cases len with | zero => exact Fin.elim0 j | succ _ => simp at hlen
  | cons b rest ih =>
    cases len with
    | zero => exact Fin.elim0 j
    | succ k =>
      have hlen' : rest.length = k := Nat.succ.inj hlen
      cases j using Fin.cases with
      | zero =>
        refine ⟨watersSumXT (List.ofFn fun i : Fin k => (f i.succ).val) rest, fun g hg => ?_⟩
        have hb : b = true := by simpa only [Fin.val_zero, List.getElem_cons_zero] using hj
        subst hb
        rw [List.ofFn_succ, watersSumXT_cons,
          watersSumXT_ofFn_congr hlen' fun i _ => hg i.succ (Fin.succ_ne_zero i)]
        simp
      | succ j' =>
        have hj' : rest[j'.val] = true := by
          simpa only [Fin.val_succ, List.getElem_cons_succ] using hj
        obtain ⟨sRest, hsRest⟩ := ih (fun i => f i.succ) hlen' j' hj'
        refine ⟨(if b then (f 0).val else 0) + sRest, fun g hg => ?_⟩
        have h0 : g 0 = f 0 := hg 0 (Fin.succ_ne_zero j').symm
        have ihg := hsRest (fun i => g i.succ) fun i hi =>
          hg i.succ (fun h => hi (Fin.succ_inj.mp h))
        simp [List.ofFn_succ, watersSumXT_cons, h0, ihg]; omega

/-- Predicate that a dyadic hash seed `(kIdx, xH, xT)` hits `0` on `ident`. -/
private def watersSeedZero (L m len : ℕ) (ident : List Bool)
    (p : Fin L × Fin m × (Fin len → Fin m)) : Prop :=
  p.2.1.val + watersSumXT (List.ofFn fun i => (p.2.2 i).val) ident = p.1.val * m

private instance (L m len : ℕ) (ident : List Bool) :
    DecidablePred (watersSeedZero L m len ident) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

private theorem watersSeedZero_unique {L m len : ℕ}
    (ident : List Bool) (xT : Fin len → Fin m) {k1 k2 : Fin L} {h1 h2 : Fin m}
    (hp1 : watersSeedZero L m len ident (k1, h1, xT))
    (hp2 : watersSeedZero L m len ident (k2, h2, xT)) :
    k1 = k2 ∧ h1 = h2 := by
  dsimp only [watersSeedZero] at hp1 hp2
  have hk : k1.val = k2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k1.val * m + m ≤ k2.val * m := by nlinarith
      omega
    · have : k2.val * m + m ≤ k1.val * m := by nlinarith
      omega
  have hkm : k1.val * m = k2.val * m := congrArg (· * m) hk
  exact ⟨Fin.ext hk, Fin.ext (by omega)⟩

private theorem card_watersSeedZero {L m len : ℕ} (hm : 0 < m) (hL : len < L)
    (ident : List Bool) (hlen : ident.length = len) :
    (Finset.univ.filter (watersSeedZero L m len ident)).card = m ^ len := by
  let mapFn : (Fin len → Fin m) → Fin L × Fin m × (Fin len → Fin m) := fun xT =>
    let s := watersSumXT (List.ofFn fun i => (xT i).val) ident
    let k := (s + m - 1) / m
    have hsum : s ≤ len * (m - 1) := by
      simpa [hlen] using watersSumXT_le_mul (List.ofFn fun i => (xT i).val) ident m fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (xT i).isLt
    have hmod : k * m + (s + m - 1) % m = s + m - 1 := Nat.div_add_mod' (s + m - 1) m
    have hr := Nat.mod_lt (s + m - 1) hm
    have hmul : s + m - 1 < m * (len + 1) := by
      have hsub : s + m - 1 ≤ len * (m - 1) + (m - 1) := by omega
      have hlt := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm zero_lt_one) (Nat.succ_pos len)
      nlinarith
    have hk : k < L := lt_of_lt_of_le (Nat.div_lt_of_lt_mul hmul) (by omega)
    have hs_le : s ≤ k * m := by omega
    (⟨k, hk⟩, ⟨k * m - s, by omega⟩, xT)
  have hmapZero (xT : Fin len → Fin m) : watersSeedZero L m len ident (mapFn xT) := by
    simp only [watersSeedZero]
    set s := watersSumXT (List.ofFn fun i => (xT i).val) ident
    have hmod := Nat.div_add_mod' (s + m - 1) m
    have hr := Nat.mod_lt (s + m - 1) hm
    change ((s + m - 1) / m * m - s) + s = (s + m - 1) / m * m
    omega
  have hbij : (Finset.univ : Finset (Fin len → Fin m)).card =
      (Finset.univ.filter (watersSeedZero L m len ident)).card := by
    refine Finset.card_bij (fun xT _ => mapFn xT)
      (fun xT _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapZero xT⟩)
      (fun _ _ _ _ h => congrArg (fun q => q.2.2) h) (fun p hp => ?_)
    refine ⟨p.2.2, Finset.mem_univ _, ?_⟩
    have hun := watersSeedZero_unique ident p.2.2 (hmapZero p.2.2) (Finset.mem_filter.mp hp).2
    exact Prod.ext hun.1 (Prod.ext hun.2 rfl)
  rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem card_watersSeedZero_pair_le {L m len : ℕ}
    (id1 id2 : List Bool) (h1 : id1.length = len) (h2 : id2.length = len) (hne : id1 ≠ id2) :
    (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      watersSeedZero L m len id1 p ∧ watersSeedZero L m len id2 p).card ≤ m ^ (len - 1) := by
  have hex : ∃ j : Fin len, id1[j.val] ≠ id2[j.val] := by
    by_contra h; push Not at h
    exact hne (List.ext_getElem (h1.trans h2.symm) fun i hi1 _ => h ⟨i, h1 ▸ hi1⟩)
  obtain ⟨j, hj⟩ := hex
  have hcard : ∀ {idF idT : List Bool} (hF : idF.length = len) (hT : idT.length = len),
      idF[j.val] = false → idT[j.val] = true →
      (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
        watersSeedZero L m len idF p ∧ watersSeedZero L m len idT p).card ≤ m ^ (len - 1) := by
    intro idF idT hF hT hjF hjT
    have htarget : (Finset.univ : Finset ({i : Fin len // i ≠ j} → Fin m)).card =
        m ^ (len - 1) := by
      simp [Fintype.card_subtype_compl]
    rw [← htarget]
    refine Finset.card_le_card_of_injOn (fun p i => p.2.2 i.val) (fun _ _ => Finset.mem_univ _)
      fun p1 hp1 p2 hp2 hπ => ?_
    have hπ' : ∀ i : Fin len, i ≠ j → p1.2.2 i = p2.2.2 i := fun i hi => congrFun hπ ⟨i, hi⟩
    obtain ⟨hF1, hT1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
    obtain ⟨hF2, hT2⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
    have hsumF := watersSumXT_ofFn_congr (f := p1.2.2) (g := p2.2.2) hF fun i hi =>
      hπ' i (fun hij => by simp [hij, hjF] at hi)
    obtain ⟨hk, hh⟩ := watersSeedZero_unique idF p1.2.2 hF1
      (by simpa only [watersSeedZero, ← hsumF] using hF2)
    obtain ⟨sRest, hsRest⟩ := watersSumXT_ofFn_eq_add p1.2.2 hT j hjT
    have hT1' : p1.2.1.val + ((p1.2.2 j).val + sRest) = p1.1.val * m := by
      simpa only [watersSeedZero, hsRest p1.2.2 fun _ _ => rfl] using hT1
    have hT2' : p2.2.1.val + ((p2.2.2 j).val + sRest) = p2.1.val * m := by
      simpa only [watersSeedZero, hsRest p2.2.2 fun i hi => (hπ' i hi).symm] using hT2
    have hjt : p1.2.2 j = p2.2.2 j := Fin.ext (by
      have hkm : p1.1.val * m = p2.1.val * m := congrArg (·.val * m) hk
      have hhV : p1.2.1.val = p2.2.1.val := congrArg Fin.val hh
      omega)
    exact Prod.ext hk (Prod.ext hh (funext fun i => if hi : i = j then hi ▸ hjt else hπ' i hi))
  cases hb1 : id1[j.val] with
  | false => exact hcard h1 h2 hb1 (by cases hb : id2[j.val] <;> simp_all)
  | true =>
    have hswap : (Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
        watersSeedZero L m len id1 p ∧ watersSeedZero L m len id2 p) =
      Finset.univ.filter fun p => watersSeedZero L m len id2 p ∧ watersSeedZero L m len id1 p := by
      ext p; simp [and_comm]
    exact hswap ▸ hcard h2 h1 (by cases hb : id2[j.val] <;> simp_all) hb1

private theorem watersSimFMod_eq_zero_iff_seedZero {L m len q : ℕ} (hq : (L + len + 1) * m < q)
    (kIdx : Fin L) (xH : Fin m) (xT : Fin len → Fin m) (ident : List Bool)
    (hlen : ident.length = len) :
    watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident = 0 ↔
      watersSeedZero L m len ident (kIdx, xH, xT) := by
  have hm_pos : 0 < m := Fin.pos xH
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have _ : NeZero q := ⟨hq_pos.ne_zero⟩
  have hsum_le : watersSumXT (List.ofFn fun i => (xT i).val) ident ≤ len * (m - 1) := by
    simpa [hlen] using watersSumXT_le_mul (List.ofFn fun i => (xT i).val) ident m fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (xT i).isLt
  have hpos_lt : xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident < q := by
    have : xH.val ≤ m - 1 := Nat.le_sub_one_of_lt xH.isLt
    have : (len + 1) * (m - 1) ≤ (len + 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
    have : (len + 1) * m ≤ (L + len + 1) * m := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hneg_lt : kIdx.val * m < q := by
    have : kIdx.val * m ≤ L * m := Nat.mul_le_mul_right _ kIdx.isLt.le
    have : L * m ≤ (L + len + 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hz : watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident = 0 ↔
      ((xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident : ZMod q) -
        ((kIdx.val * m : ℕ) : ZMod q) = 0) := by
    rw [show ((xH.val + watersSumXT (List.ofFn fun i => (xT i).val) ident : ZMod q) -
        ((kIdx.val * m : ℕ) : ZMod q)) =
        ((watersSimFMod q kIdx.val m xH.val (List.ofFn fun i => (xT i).val) ident : ℕ) : ZMod q)
      from by rw [zmod_watersSimFMod, ZMod.natCast_mod, Nat.cast_add,
        ZMod.natCast_sub_mod_eq_neg]; ring]
    exact ⟨fun h => by rw [h, Nat.cast_zero], fun h =>
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ q).mp h) (Nat.mod_lt _ hq_pos)⟩
  rw [hz, watersSeedZero, sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff,
    Nat.ModEq, Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt hneg_lt]

/-! ### Non-Abort Probability Window -/

/-- Boolean predicate that the partition seed `(kIdx, xH, xT)` hits `0 mod q` on the challenge
identity `ident` and avoids `0 mod q` on every queried length-`len` identity. -/
@[expose]
def goodWatersSeedPred (q len kIdx m xH : ℕ) (xT : List ℕ)
    (ident : List Bool) (queried : List (List Bool)) : Bool :=
  (watersSimFMod q kIdx m xH xT ident == 0) &&
    queried.all (fun qry => !(qry.length == len && watersSimFMod q kIdx m xH xT qry == 0))

/-- When `Q ≤ m`, the Bellare–Ristenpart error term `Q / (L * m²)` is at most `(L * m)⁻¹`. -/
theorem waters_delta_le_gamma {L m Q : ℕ} (hL : 0 < L) (hm : 0 < m) (hqm : Q ≤ m) :
    (Q : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) ≤ ((L * m : ℕ) : ℝ≥0)⁻¹ := by
  have hpos : (0 : ℝ≥0) < ((L * m * m : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hL hm) hm
  rw [show ((L * m : ℕ) : ℝ≥0)⁻¹ = (m : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) from by
    apply NNReal.eq; push_cast
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hL0, hm0]]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hqm) hpos.le

private theorem goodWatersSeed_filter_card {L m len q Q : ℕ} (hq : (L + len + 1) * m < q)
    (hm : 0 < m) (hL : len < L) {ident : List Bool} (hident : ident.length = len)
    {queried : List (List Bool)} (hnq : ¬queried.contains ident) (hqlen : queried.length ≤ Q) :
    let goodFin := Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      goodWatersSeedPred q len p.1.val m p.2.1.val (List.ofFn fun i => (p.2.2 i).val)
        ident queried = true
    goodFin.card ≤ m ^ len ∧
      (len = 0 → goodFin.card = 1) ∧
      (0 < len → m ^ len - Q * m ^ (len - 1) ≤ goodFin.card) := by
  intro goodFin
  let seedSet := Finset.univ.filter (watersSeedZero L m len ident)
  let badQ := (queried.filter fun qry => qry.length == len).toFinset
  let badUnion := badQ.biUnion fun qry =>
    Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
      watersSeedZero L m len ident p ∧ watersSeedZero L m len qry p
  have hmem_badQ : ∀ qry ∈ badQ, qry.length = len ∧ qry ≠ ident := fun qry hq' => by
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hq')
    exact ⟨beq_iff_eq.mp hf.2, fun heq => hnq (List.contains_iff_mem.mpr (heq ▸ hf.1))⟩
  have heqSet : goodFin = seedSet \ badUnion := by
    ext p
    simp only [goodFin, seedSet, badUnion, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, goodWatersSeedPred, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_iff, badQ, List.mem_toFinset,
      List.mem_filter]
    rw [watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 ident hident]
    refine ⟨fun ⟨h0, hall⟩ => ⟨h0, fun ⟨qry, ⟨hqm, hql⟩, _, hqz⟩ => ?_⟩,
      fun ⟨h0, hno⟩ => ⟨h0, fun qry hqm => ?_⟩⟩
    · rcases hall qry hqm with hlf | hfne
      · simp [hql] at hlf
      · simp [(watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 qry hql).mpr hqz] at hfne
    · by_cases hl : qry.length = len
      · exact Or.inr (Bool.eq_false_iff.mpr fun hf0 => hno ⟨qry, ⟨hqm, hl⟩, h0,
          (watersSimFMod_eq_zero_iff_seedZero hq p.1 p.2.1 p.2.2 qry hl).mp (beq_iff_eq.mp hf0)⟩)
      · exact Or.inl (beq_false_of_ne hl)
  have hseed : seedSet.card = m ^ len := card_watersSeedZero hm hL ident hident
  rw [heqSet]
  refine ⟨(Finset.card_le_card Finset.sdiff_subset).trans_eq hseed, fun hl0 => ?_, fun hlpos => ?_⟩
  · have hEmpty : badQ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun qry hq' => by
      obtain ⟨hql, hne⟩ := hmem_badQ qry hq'
      exact hne ((List.length_eq_zero_iff.mp (hql.trans hl0)).trans
        (List.length_eq_zero_iff.mp (hident.trans hl0)).symm)
    simp [badUnion, hEmpty, hseed, hl0]
  · have hbad : badUnion.card ≤ Q * m ^ (len - 1) := by
      refine Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ => m ^ (len - 1)) fun qry hq' => ?_).trans ?_)
      · obtain ⟨hql, hne⟩ := hmem_badQ qry hq'
        exact card_watersSeedZero_pair_le ident qry hident hql hne.symm
      · rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _
          ((List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans hqlen))
    have hdiff : seedSet.card - badUnion.card ≤ (seedSet \ badUnion).card :=
      Nat.sub_le_of_le_add ((Finset.card_le_card fun x hx =>
        Finset.mem_union.mpr (by by_cases hx' : x ∈ badUnion <;> simp [hx, hx'])).trans
          (Finset.card_union_le _ _))
    exact (Nat.sub_le_sub_left hbad _).trans (hseed ▸ hdiff)

private theorem uniformOfFintype_triple_bool {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (p : A → B → C → Bool) :
    ((PMF.uniformOfFintype A).bind fun a =>
      (PMF.uniformOfFintype B).bind fun b =>
        (PMF.uniformOfFintype C).map fun c => p a b c) true =
      ((Finset.univ.filter fun x : A × B × C => p x.1 x.2.1 x.2.2 = true).card : ℝ≥0∞) /
        (Fintype.card (A × B × C) : ℝ≥0∞) := by
  dsimp only [PMF.map]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Function.comp_def,
    tsum_fintype, Fintype.card_prod, Nat.cast_mul, mul_ite, mul_one, mul_zero,
    div_eq_mul_inv, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, eq_comm (a := true)]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

/-- **Bellare–Ristenpart non-abort probability window**: for uniform `(kIdx, xH, xT)`, the
probability that `goodWatersSeedPred` holds lies in `[γ - δ, γ]` with `γ = (L * m)⁻¹` and
`δ = Q / (L * m²)`. -/
theorem goodWatersSeed_prob_window {L m len q Q : ℕ} [NeZero L] [NeZero m]
    (hq : (L + len + 1) * m < q) (hL : len < L) (hqm : Q ≤ m)
    {ident : List Bool} (hident : ident.length = len)
    {queried : List (List Bool)} (hnq : ¬queried.contains ident) (hqlen : queried.length ≤ Q) :
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := (Q : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    let prob : ℝ≥0∞ := ((PMF.uniformOfFintype (Fin L)).bind fun kIdx =>
      (PMF.uniformOfFintype (Fin m)).bind fun xH =>
        (PMF.uniformOfFintype (Fin len → Fin m)).map fun xT =>
          goodWatersSeedPred q len kIdx.val m xH.val (List.ofFn fun i => (xT i).val)
            ident queried) true
    (((γ - δ : ℝ≥0) : ℝ≥0∞) ≤ prob ∧ prob ≤ (γ : ℝ≥0∞)) := by
  intro γ δ prob
  have hm : 0 < m := NeZero.pos m
  have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hL
  have hc := goodWatersSeed_filter_card hq hm hL hident hnq hqlen
  have hprob : prob =
      ((Finset.univ.filter fun p : Fin L × Fin m × (Fin len → Fin m) =>
        goodWatersSeedPred q len p.1.val m p.2.1.val (List.ofFn fun i => (p.2.2 i).val)
          ident queried = true).card : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) := by
    dsimp only [prob]
    rw [uniformOfFintype_triple_bool]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']
  have hden0 : ((L * m ^ (len + 1) : ℕ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hLpos (pow_pos hm _)).ne_zero
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hup : prob ≤ (γ : ℝ≥0∞) := by
    rw [hprob, show (γ : ℝ≥0∞) = ((m ^ len : ℕ) : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) from by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div hden0]
      congr 1; apply NNReal.eq; push_cast [γ, pow_succ']; field_simp [hL0, hm0]]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hc.1) _
  refine ⟨?_, hup⟩
  rcases Nat.eq_zero_or_pos len with rfl | hlpos
  · rw [hprob, hc.2.1 rfl, pow_one, Nat.cast_one, one_div, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (by exact_mod_cast (Nat.mul_pos hLpos hm).ne' : ((L * m : ℕ) : ℝ≥0) ≠ 0)]
    exact ENNReal.coe_le_coe.mpr tsub_le_self
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne_zero
    have hpow : m ^ len - Q * m ^ (len - 1) = (m - Q) * m ^ k := by
      rw [hk, Nat.succ_sub_one, pow_succ', Nat.mul_sub_right_distrib]
    have hδγ : δ ≤ γ := waters_delta_le_gamma hLpos hm hqm
    have hsub : ((γ - δ : ℝ≥0) : ℝ≥0∞) =
        (((m - Q) * m ^ k : ℕ) : ℝ≥0∞) / ((L * m ^ (len + 1) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div hden0]
      congr 1; apply NNReal.eq
      rw [NNReal.coe_sub hδγ]
      have hqmN : (Q : ℝ≥0) ≤ m := by exact_mod_cast hqm
      push_cast [γ, δ, hk, pow_succ]
      rw [NNReal.coe_sub hqmN, NNReal.coe_natCast, NNReal.coe_natCast]
      field_simp [hL0, hm0]
    rw [hsub, hprob]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hpow ▸ hc.2.2 hlpos)) _

end Cslib.Crypto.WatersIBE
