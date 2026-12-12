/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.DivStep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Division register layout and normalized multiword long division

Register layout abbreviations for `divModCode m n` together with the normalization, scaled
quotient loop, and unnormalization routine `divNormCode` for multi-limb effective divisors.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.divModRegs`, `divModDividend`, `divModDivisor`, `divModQuot`,
  `divModRem`, `divModSteps`: register layout and step-bound abbreviations for `divModCode`.
* `Cslib.WordRAM.Multiword.Exact.dmUBuf`, `dmVBuf`, `dmProd`, `dmS`, `dmQHat`, `dmFlag`,
  `dmOne`: internal normalization buffers and scalar scratch registers.
* `Cslib.WordRAM.Multiword.Exact.divNormCode`: scaled long-division routine for `2 ≤ k ≤ m`.

## Main results

* `isRegOnly_divNormCode`, `divModDividend_lt_pow`, `divModDivisor_ge_pow`, `dm_in_bounds`,
  `exec_divNormCode`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace

attribute [local simp] total_ne_carry carry_ne_total total_ne_base base_ne_total
  total_ne_zero zero_ne_total carry_ne_base base_ne_carry carry_ne_zero zero_ne_carry base_ne_zero

section DivNorm

/-! ### Division register layout and dispatch -/

/-- Total physical registers used by `divModCode m n` (four `Workspace` scratch slots, operands,
outputs, and internal normalization buffers). -/
abbrev divModRegs (m n : ℕ) : ℕ := 3 * m + 4 * n + 10

/-- `m`-limb little-endian dividend register slice of `divModCode m n` (preserved). -/
abbrev divModDividend (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) 0 m (by omega)

/-- `n`-limb little-endian divisor register slice of `divModCode m n` (preserved). -/
abbrev divModDivisor (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) m n (by omega)

/-- `m`-limb little-endian quotient register slice of `divModCode m n`. -/
abbrev divModQuot (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (m + n) m (by omega)

/-- `n`-limb little-endian remainder register slice of `divModCode m n`. -/
abbrev divModRem (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (2 * m + n) n (by omega)

/-- Worst-case instruction bound of `divModCode m n`, independent of the physical word width. -/
abbrev divModSteps (m n : ℕ) : ℕ :=
  (m + 2) * (32 * n + 35) + 6 * m + 4 * n + 16

/-- Internal `(m + 1)`-limb normalized dividend scratch buffer of `divModCode m n`. -/
abbrev dmUBuf (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (2 * m + 2 * n) (m + 1) (by omega)

/-- Internal `n`-limb normalized divisor scratch buffer of `divModCode m n`. -/
abbrev dmVBuf (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (3 * m + 2 * n + 1) n (by omega)

/-- Internal `(n + 1)`-limb trial-product scratch buffer of `divModCode m n`. -/
abbrev dmProd (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (3 * m + 3 * n + 1) (n + 1) (by omega)

/-- Internal scalar normalization-factor register `s` of `divModCode m n`. -/
abbrev dmS (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 2, by dsimp only [divModRegs]; omega⟩

/-- Internal trial-quotient register `qHat` of `divModCode m n`. -/
abbrev dmQHat (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 3, by dsimp only [divModRegs]; omega⟩

/-- Internal comparison-flag register of `divModCode m n`. -/
abbrev dmFlag (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 4, by dsimp only [divModRegs]; omega⟩

/-- Internal constant-`1` register of `divModCode m n`. -/
abbrev dmOne (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 5, by dsimp only [divModRegs]; omega⟩

/-- Normalized multiword long division for effective divisor length `k ≥ 2` and `k ≤ m`. -/
@[expose] def divNormCode (m n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Code .exact (divModRegs m n) :=
  let u := divModDividend m n
  let v := (divModDivisor m n).take k
  let q := divModQuot m n
  let rem := divModRem m n
  let uBuf := dmUBuf m n
  let v' := (dmVBuf m n).take k
  let prodLo := (dmProd m n).take k
  let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
  let vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
  let vHi := v'[k - 1]'(by simp [v', dmVBuf, Schoolbook.registers]; omega)
  let uHi := uBuf[m]'(by simp [uBuf, Schoolbook.registers])
  let count := m - k + 1
  let scaleV := .seq
    (.seq (.op (.exactBin .add total vTop (dmOne m n))) (.op (.exactBin .div (dmS m n) base total)))
    (.seq (clearCode v') (.seq (.op (.const carry 0)) (mulAddRow (dmS m n) v v')))
  let scaleU := .seq (mulScalarCode (dmS m n) u (uBuf.take m) uHi) (clearCode (q.drop count))
  let loop := divLoopCode v' prodLo prodHi vHi (dmQHat m n) (dmFlag m n) (dmOne m n)
    k count uBuf (q.take count)
  let unnorm := .seq (.op (.copy zero (dmS m n)))
    (.seq (divScalarDigits (uBuf.take k) (rem.take k)) (clearCode (rem.drop k)))
  .seq scaleV (.seq scaleU (.seq loop unnorm))

/-- `divNormCode` uses only register operations and never accesses memory. -/
theorem isRegOnly_divNormCode (m n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsRegOnlyCode (divNormCode m n k hk hkn) :=
  ⟨⟨⟨trivial, trivial⟩, isRegOnly_clearCode _, trivial, isRegOnly_mulAddRow _ _ _⟩,
    ⟨isRegOnly_mulScalarCode _ _ _ _, isRegOnly_clearCode _⟩,
    isRegOnly_divLoopCode _ _ _ _ _ _ _ _ _ _ _,
    ⟨trivial, isRegOnly_divScalarDigits _ _, isRegOnly_clearCode _⟩⟩


/-- Index bounds for dividend and divisor input registers in `divModCode m n`. -/
theorem dm_in_bounds {m n : ℕ} {i : Fin (divModRegs m n)}
    (hi : i ∈ divModDividend m n ++ divModDivisor m n) :
    4 ≤ i.val ∧ i.val < 4 + m + n := by
  rcases List.mem_append.mp hi with hi | hi
  · have := Schoolbook.registers_bounds hi
    omega
  · have := Schoolbook.registers_bounds hi
    omega

private theorem dm_keep_in {m n : ℕ} {a b : Data (divModRegs m n)}
    {ds : List (Fin (divModRegs m n))} (hf : Frame a b ds)
    (hbnd : ∀ d ∈ ds, 4 + m + n ≤ d.val)
    {i : Fin (divModRegs m n)} (hi : i ∈ divModDividend m n ++ divModDivisor m n) :
    b.regs i = a.regs i :=
  hf.digit_regs (dm_in_bounds hi).1 fun hm => by
    have := hbnd i hm
    have := dm_in_bounds hi
    omega

private theorem dmProd_take_append (m n k : ℕ) (hkn : k ≤ n) :
    (dmProd m n).take k ++
        [(dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)] =
      (dmProd m n).take (k + 1) :=
  (List.take_succ_eq_append_getElem (l := dmProd m n) (i := k)
    (by simp [dmProd, Schoolbook.registers]; omega)).symm

private theorem divNorm_loop_isDigit {m n k : ℕ} (hkn : k ≤ n) :
    let prodLo := (dmProd m n).take k
    let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
    ∀ i ∈ dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k ++
        (prodLo ++ [prodHi]) ++ [dmQHat m n, dmFlag m n, dmOne m n], IsDigit i := by
  intro prodLo prodHi i hi
  rw [dmProd_take_append m n k hkn] at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((((hi | hi) | hi) | hi) | rfl | rfl | rfl)
  · exact slice_isDigit _ i hi
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  all_goals
    dsimp [IsDigit, dmQHat, dmFlag, dmOne]
    omega

private theorem divNorm_loop_nodup {m n k : ℕ} (hkn : k ≤ n) :
    let prodLo := (dmProd m n).take k
    let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
    (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k ++
      (prodLo ++ [prodHi]) ++ [dmQHat m n, dmFlag m n, dmOne m n]).Nodup := by
  intro prodLo prodHi
  rw [dmProd_take_append m n k hkn]
  have subNd {s l t : ℕ} (h : s + l ≤ 3 * m + 4 * n + 6) :
      ((Schoolbook.registers s l h).take t).Nodup :=
    (Schoolbook.nodup_registers s l h).sublist (List.take_sublist t _)
  simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or, and_true, true_and, ne_eq, Fin.ext_iff,
    Schoolbook.nodup_registers, subNd]
  refine ⟨⟨⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩,
    by simp, fun a ha b hb => ?_⟩
  · have := Schoolbook.registers_bounds ha
    have := mem_take_slice hb
    omega
  · have := mem_take_slice hb
    rcases ha with ha | ha
    · have := Schoolbook.registers_bounds ha
      omega
    · have := mem_take_slice ha
      omega
  · have := mem_take_slice hb
    rcases ha with (ha | ha) | ha
    · have := Schoolbook.registers_bounds ha
      omega
    · have := mem_take_slice ha
      omega
    · have := mem_take_slice ha
      omega
  · have hb' : 4 + 3 * m + 4 * n + 3 ≤ b.val := by omega
    rcases ha with ((ha | ha) | ha) | ha
    · have := Schoolbook.registers_bounds ha
      omega
    · have := mem_take_slice ha
      omega
    · have := mem_take_slice ha
      omega
    · have := mem_take_slice ha
      omega

private theorem exec_divNormScaleV {w m n k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (hkn : k ≤ n)
    (x : Data (divModRegs m n)) (hbase : x.regs base = radix w) (hone : x.regs (dmOne m n) = 1)
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0) :
    let v := (divModDivisor m n).take k
    let v' := (dmVBuf m n).take k
    let vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
    let s := radix w / (x.regs vTop + 1)
    ∃ s₃, ExecWithin w
        (.seq (.seq (.op (.exactBin .add total vTop (dmOne m n)))
            (.op (.exactBin .div (dmS m n) base total)))
          (.seq (clearCode v') (.seq (.op (.const carry 0)) (mulAddRow (dmS m n) v v'))))
        x s₃ (6 * k + 3) ∧
      Bounded (radix w) s₃ v' ∧
      value (radix w) s₃ v' = s * value (radix w) x (divModDivisor m n) ∧
      radix w ≤ 2 * s₃.regs (v'[k - 1]'(by simp [v', dmVBuf, Schoolbook.registers]; omega)) ∧
      s₃.regs (dmS m n) = s ∧ s₃.regs base = radix w ∧
      Frame x s₃ (dmS m n :: v') := by
  intro v v' vTop s
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hvt_lt : x.regs vTop < radix w := hv vTop (List.getElem_mem _)
  obtain ⟨hs_pos, hs_lt, hs_mul_le, hs_norm⟩ :=
    norm_scale_bounds hw (Nat.pos_of_ne_zero htop_ne) hvt_lt
  have hvt1_fit : Fits w (x.regs vTop + 1) := (radix_fits hw).of_le (by omega)
  have hs_fit : Fits w s := hs_lt.trans (radix_fits hw)
  have hvtop_t : vTop ≠ total := (digit_ne (slice_isDigit _ vTop (List.getElem_mem _))).1
  have ho_t : dmOne m n ≠ total := (digit_ne (by dsimp [IsDigit, dmOne]; omega)).1
  have hs_dig : IsDigit (dmS m n) := show 4 ≤ 4 + 3 * m + 4 * n + 2 by omega
  let s₁ := (x.set total (x.regs vTop + 1)).set (dmS m n) s
  have hs₁ : ExecWithin (B := .exact) w
      (.seq (.op (.exactBin .add total vTop (dmOne m n)))
        (.op (.exactBin .div (dmS m n) base total))) x s₁ 2 := by
    wram_exec [hbase, hone, hvt1_fit, hs_fit, show x.regs vTop + 1 ≠ 0 by omega, hvtop_t, ho_t]
  have hf₁ : Frame x s₁ [dmS m n] := frame_trans (frame_set_total x _ _) (frame_set_mem _ _)
  have hv'_d : ∀ i ∈ v', IsDigit i := fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi)
  have hv'_nd : v'.Nodup := (Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _)
  have hs_not_v' : dmS m n ∉ v' := fun hm => by
    have := Schoolbook.registers_bounds (List.mem_of_mem_take hm)
    dsimp [dmS] at this
    omega
  obtain ⟨s₂, hs₂, hs₂0, hm₂, hf₂r⟩ := exec_clearCode (w := w) v' s₁
  have hf₁₂ : Frame x s₂ (dmS m n :: v') :=
    frame_trans (frame_mono hf₁ (by simp))
      (frame_mono ⟨hm₂, fun i hi _ _ => hf₂r i hi⟩ (by simp))
  have hs₂c_d {i : Fin (divModRegs m n)} (hi : IsDigit i) : (s₂.set carry 0).regs i = s₂.regs i :=
    Function.update_of_ne (digit_ne hi).2.1 0 s₂.regs
  have hs₂s : s₂.regs (dmS m n) = s := by
    rw [hf₂r _ hs_not_v']
    simp only [s₁, Data.set_regs, Function.update_self]
  have hs₂b : s₂.regs base = radix w :=
    (hf₁₂.base_regs fun i hi =>
      (List.mem_cons.mp hi).elim (fun h => h ▸ hs_dig) (hv'_d i)).trans hbase
  have hs₂_v : ∀ i ∈ v, s₂.regs i = x.regs i := fun i hi =>
    dm_keep_in hf₁₂ (fun d hd => (List.mem_cons.mp hd).elim
      (fun h => h ▸ show 4 + m + n ≤ 4 + 3 * m + 4 * n + 2 by omega)
      (fun h => (Schoolbook.registers_bounds (List.mem_of_mem_take h)).1.trans' (by omega)))
      (List.mem_append_right _ (List.mem_of_mem_take hi))
  obtain ⟨s₃, hs₃, hs₃v', _, hs₃eq, hf₃⟩ := exec_mulAddRow (w := w) (dmS m n) v v'
    (by simp [v, v', divModDivisor, dmVBuf, Schoolbook.registers, hkn]) hs_dig
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi)) hv'_d hv'_nd hs_not_v'
    (fun i hi hj => slice_disjoint (Or.inr (by omega))
      (List.mem_of_mem_take hi) (List.mem_of_mem_take hj))
    (s₂.set carry 0) (by rw [Data.set_regs, Function.update_of_ne base_ne_carry, hs₂b])
    ((hs₂c_d hs_dig).trans hs₂s ▸ hs_lt)
    (fun i hi => (hs₂c_d (slice_isDigit _ i (List.mem_of_mem_take hi))).trans (hs₂_v i hi) ▸
      hv i (List.mem_of_mem_take hi))
    (fun i hi => lt_of_eq_of_lt ((hs₂c_d (hv'_d i hi)).trans (hs₂0 i hi)) (Nat.two_pow_pos _))
    (Nat.two_pow_pos _)
  have hv_len : v.length = k := by simp [v, divModDivisor, Schoolbook.registers, hkn]
  have hv'_len : v'.length = k := by simp [v', dmVBuf, Schoolbook.registers, hkn]
  rw [value_congr fun i hi =>
      (hs₂c_d (slice_isDigit _ i (List.mem_of_mem_take hi))).trans (hs₂_v i hi),
    hv_eq, value_eq_zero_of_forall fun i hi => (hs₂c_d (hv'_d i hi)).trans (hs₂0 i hi),
    hs₂c_d hs_dig, hs₂s, show (s₂.set carry 0).regs carry = 0 from rfl, add_zero, add_zero,
    hv'_len] at hs₃eq
  have hv_sp := value_split_top1 (by omega) hv_len
    (bounded_mono hv (List.take_subset _ _))
  simp only [v, List.getElem_take, hv_eq] at hv_sp
  have hpow : radix w * radix w ^ (k - 1) = radix w ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsv_lt : s * value (radix w) x (divModDivisor m n) < radix w ^ k :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv_sp.2 hs_pos)
      (by simpa only [Nat.mul_assoc, hpow] using Nat.mul_le_mul_right (radix w ^ (k - 1)) hs_mul_le)
  have hs₃v'_val : value (radix w) s₃ v' = s * value (radix w) x (divModDivisor m n) := by
    have hc0 : s₃.regs carry = 0 := by nlinarith [Nat.pow_pos (show 0 < radix w by omega) (n := k)]
    simpa only [hc0, mul_zero, add_zero] using hs₃eq
  have hk_v' : k - 1 < v'.length := by omega
  have hv'sp := value_split_top1 (by omega) hv'_len hs₃v'
  rw [hs₃v'_val] at hv'sp
  have htop_lt' : s * x.regs vTop < s₃.regs (v'[k - 1]'hk_v') + 1 :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
      (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left s hv_sp.1) hv'sp.2)
  refine ⟨s₃, (hs₁.seq (hs₂.seq ((ExecWithin.const (fits_zero w)).seq hs₃))).mono (by omega),
    hs₃v', hs₃v'_val, Nat.le_trans hs_norm (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ htop_lt')),
    (hf₃.digit_regs hs_dig hs_not_v').trans (by rw [hs₂c_d hs_dig, hs₂s]),
    (hf₃.base_regs hv'_d).trans (by rw [Data.set_regs, Function.update_of_ne base_ne_carry, hs₂b]),
    frame_trans hf₁₂ (frame_mono (frame_trans (frame_set_carry s₂ 0 v') hf₃) (by simp))⟩

private theorem exec_divNormScaleU {w m n k : ℕ} (hk : 1 ≤ k)
    (s : ℕ) (hs_lt : s < radix w) (s₃ : Data (divModRegs m n))
    (hbase : s₃.regs base = radix w) (hs : s₃.regs (dmS m n) = s)
    (hu : Bounded (radix w) s₃ (divModDividend m n)) :
    let uBuf := dmUBuf m n
    let uHi := uBuf[m]'(by simp [uBuf, Schoolbook.registers])
    let q := divModQuot m n
    let count := m - k + 1
    ∃ s₅, ExecWithin w
        (.seq (mulScalarCode (dmS m n) (divModDividend m n) (uBuf.take m) uHi)
          (clearCode (q.drop count))) s₃ s₅ (6 * m + k + 1) ∧
      Bounded (radix w) s₅ uBuf ∧
      value (radix w) s₅ uBuf = s * value (radix w) s₃ (divModDividend m n) ∧
      (∀ i ∈ q.drop count, s₅.regs i = 0) ∧
      s₅.regs base = radix w ∧
      Frame s₃ s₅ (uBuf ++ q.drop count) := by
  intro uBuf uHi q count
  have hubuf_len : uBuf.length = m + 1 := by simp [uBuf, Schoolbook.registers]
  have hubuf_split : uBuf.take m ++ [uHi] = uBuf := take_append_getElem_eq_self hubuf_len
  obtain ⟨s₄, hs₄, hs₄u, hs₄u_val, hf₄⟩ := exec_mulScalarCode (w := w) (dmS m n)
    (divModDividend m n) (uBuf.take m) uHi
    (by simp [uBuf, divModDividend, Schoolbook.registers])
    (by dsimp [IsDigit, dmS]; omega) (slice_isDigit _)
    (fun i hi => by
      rw [hubuf_split] at hi
      exact slice_isDigit _ i hi)
    (by
      rw [hubuf_split]
      exact Schoolbook.nodup_registers _ _ _)
    (fun hm => by
      rw [hubuf_split] at hm
      have := Schoolbook.registers_bounds hm
      dsimp [dmS] at this
      omega)
    (fun i hi hj => by
      rw [hubuf_split] at hi
      exact slice_disjoint (Or.inr (by omega)) hi hj)
    s₃ hbase (hs ▸ hs_lt) hu
  rw [hubuf_split] at hs₄u hs₄u_val hf₄
  rw [hs] at hs₄u_val
  obtain ⟨s₅, hs₅, hs₅q0, hm₅, hf₅r⟩ := exec_clearCode (w := w) (q.drop count) s₄
  have hf₄₅ : Frame s₃ s₅ (uBuf ++ q.drop count) :=
    frame_trans (frame_mono hf₄ (by simp))
      (frame_mono ⟨hm₅, fun i hi _ _ => hf₅r i hi⟩ (by simp))
  have hs₅_u : ∀ i ∈ uBuf, s₅.regs i = s₄.regs i := fun i hi =>
    hf₅r i fun hm => by
      have := Schoolbook.registers_bounds hi
      have := Schoolbook.registers_bounds (List.mem_of_mem_drop hm)
      omega
  refine ⟨s₅, (hs₄.seq hs₅).mono
      (by simp [uBuf, q, Schoolbook.registers, count]; omega),
    fun i hi => hs₅_u i hi ▸ hs₄u i hi, (value_congr hs₅_u).trans hs₄u_val, hs₅q0,
    (hf₄₅.base_regs fun i hi => (List.mem_append.mp hi).elim
      (slice_isDigit _ i) fun h => slice_isDigit _ i (List.mem_of_mem_drop h)).trans hbase,
    hf₄₅⟩

private theorem exec_divNormUnnorm {w m n k : ℕ} (hkn : k ≤ n)
    (s uVal vVal : ℕ) (hs_pos : 0 < s) (hs_lt : s < radix w)
    (s₆ : Data (divModRegs m n)) (hbase : s₆.regs base = radix w)
    (hs : s₆.regs (dmS m n) = s)
    (hu : Bounded (radix w) s₆ ((dmUBuf m n).take k))
    (hq_lo : Bounded (radix w) s₆ ((divModQuot m n).take (m - k + 1)))
    (hq_hi : ∀ i ∈ (divModQuot m n).drop (m - k + 1), s₆.regs i = 0)
    (hrem_lt : value (radix w) s₆ ((dmUBuf m n).take k) < s * vVal)
    (heq : value (radix w) s₆ ((dmUBuf m n).take k) +
      value (radix w) s₆ ((divModQuot m n).take (m - k + 1)) * (s * vVal) = s * uVal) :
    let rem := divModRem m n
    ∃ y, ExecWithin w
        (.seq (.op (.copy zero (dmS m n)))
          (.seq (divScalarDigits ((dmUBuf m n).take k) (rem.take k)) (clearCode (rem.drop k))))
        s₆ y (4 * n + 2) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y rem ∧
      value (radix w) y (divModQuot m n) = uVal / vVal ∧
      value (radix w) y rem = uVal % vVal ∧
      y.mem = s₆.mem ∧ ∀ i, IsDigit i → i ∉ rem → y.regs i = s₆.regs i := by
  intro rem
  set count := m - k + 1
  set q := divModQuot m n
  have hrem_split := List.take_append_drop k rem
  have hq_split := List.take_append_drop count q
  have hrem_nd := List.nodup_append.mp (show (rem.take k ++ rem.drop k).Nodup by
    rw [hrem_split]
    exact Schoolbook.nodup_registers (r := 3 * m + 4 * n + 6) (2 * m + n) n (by omega))
  refine WP.exists_execWithin ?_
  wram_exec
  refine WP.name fun sz hsz => ?_
  have hfz : Frame s₆ sz [zero] := hsz ▸ frame_set_mem s₆ _
  have hsz_u : ∀ i ∈ (dmUBuf m n).take k, sz.regs i = s₆.regs i := fun i hi =>
    hfz.digit_regs (slice_isDigit _ i (List.mem_of_mem_take hi))
      (by simp [(digit_ne (slice_isDigit _ i (List.mem_of_mem_take hi))).2.2.2])
  have hsz0 : sz.regs zero = s := by
    rw [hsz]
    wram_simp [hs]
  wram_call (exec_divScalarDigits (w := w) ((dmUBuf m n).take k) (rem.take k)
    (by simp [rem, dmUBuf, Schoolbook.registers, hkn])
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi))
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi)) hrem_nd.1
    (fun i hi hj => slice_disjoint (Or.inl (by omega))
      (List.mem_of_mem_take hi) (List.mem_of_mem_take hj))
    sz (by
      rw [hsz]
      wram_simp [hbase]) (hsz0 ▸ hs_pos) (hsz0 ▸ hs_lt.le)
    (fun i hi => hsz_u i hi ▸ hu i hi)) with s₇ ⟨hs₇r, hs₇c, hs₇eq, hf₇⟩
  wram_call (exec_clearCode (w := w) (rem.drop k) s₇) with y ⟨hy0, hmy, hf₈⟩
  have hy_keep : ∀ i, IsDigit i → i ∉ rem → y.regs i = s₆.regs i := fun i hid hni => by
    rw [← hrem_split, List.mem_append, not_or] at hni
    exact (hf₈ i hni.2).trans ((hf₇.digit_regs hid hni.1).trans
      (hfz.digit_regs hid (by simp [(digit_ne hid).2.2.2])))
  have hy_q : ∀ i ∈ q, y.regs i = s₆.regs i := fun i hi =>
    hy_keep i (slice_isDigit _ i hi) fun h => slice_disjoint (Or.inl (by omega)) hi h
  have hy_rem_lo : ∀ i ∈ rem.take k, y.regs i = s₇.regs i := fun i hi =>
    hf₈ i fun hd => hrem_nd.2.2 i hi i hd rfl
  rw [value_congr hsz_u, hsz0] at hs₇eq
  rw [hsz0] at hs₇c
  have hy_rem_val : value (radix w) y rem = value (radix w) s₇ (rem.take k) := by
    conv_lhs => rw [← hrem_split]
    rw [value_append, value_congr hy_rem_lo, value_eq_zero_of_forall hy0, mul_zero, add_zero]
  have hy_q_val : value (radix w) y q = value (radix w) s₆ (q.take count) := by
    conv_lhs => rw [← hq_split]
    rw [value_append, value_congr fun i hi => hy_q i (List.mem_of_mem_take hi),
      value_eq_zero_of_forall fun i hi => (hy_q i (List.mem_of_mem_drop hi)).trans (hq_hi i hi),
      mul_zero, add_zero]
  have hc_zero : s₇.regs carry = 0 := by
    have hdvd : s ∣ value (radix w) s₆ ((dmUBuf m n).take k) :=
      ⟨uVal - value (radix w) s₆ (q.take count) * vVal,
        by
          rw [Nat.mul_sub, Nat.mul_left_comm]
          omega⟩
    have hmod := congrArg (· % s) hs₇eq
    rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs₇c,
      Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod
  have hrem_scaled : value (radix w) y rem * s = value (radix w) s₆ ((dmUBuf m n).take k) := by
    rw [hy_rem_val, ← hs₇eq, hc_zero, add_zero]
  have hrem_lt' : value (radix w) y rem < vVal :=
    Nat.lt_of_mul_lt_mul_right (by
      rw [hrem_scaled, Nat.mul_comm]
      exact hrem_lt)
  have ⟨hq_res, hrem_res⟩ : uVal / vVal = value (radix w) y q ∧
      uVal % vVal = value (radix w) y rem :=
    (Nat.div_mod_unique (Nat.zero_lt_of_lt hrem_lt')).mpr
      ⟨Nat.eq_of_mul_eq_mul_left hs_pos (by
        rw [Nat.mul_add, Nat.mul_comm s (value (radix w) y rem), hrem_scaled,
          Nat.mul_comm vVal, Nat.mul_left_comm, hy_q_val]
        exact heq), hrem_lt'⟩
  refine ⟨by simp [rem, dmUBuf, Schoolbook.registers, hkn]; omega,
    fun i hi => (List.mem_append.mp (by rwa [hq_split])).elim
      (fun h => hy_q i hi ▸ hq_lo i h) (fun h => (hy_q i hi).trans (hq_hi i h) ▸ Nat.two_pow_pos _),
    fun i hi => (List.mem_append.mp (by rwa [hrem_split])).elim
      (fun h => hy_rem_lo i h ▸ hs₇r i h) (fun h => hy0 i h ▸ Nat.two_pow_pos _),
    hq_res.symm, hrem_res.symm, hmy.trans (hf₇.1.trans hfz.1), hy_keep⟩

/-- Any bounded `m`-limb dividend has value strictly below `radix w ^ m`. -/
theorem divModDividend_lt_pow {w m n : ℕ} {x : Data (divModRegs m n)}
    (hu : Bounded (radix w) x (divModDividend m n)) :
    value (radix w) x (divModDividend m n) < radix w ^ m := by
  simpa [divModDividend, Schoolbook.registers] using value_lt_pow hu

/-- A divisor whose `(k - 1)`-th limb is nonzero and matches its `k`-limb prefix has value at
least `radix w ^ (k - 1)`. -/
theorem divModDivisor_ge_pow {w m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Data (divModRegs m n)}
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]
      omega)) ≠ 0) :
    radix w ^ (k - 1) ≤ value (radix w) x (divModDivisor m n) := by
  have h1 : (divModDivisor m n).take (k - 1) ++
      [(divModDivisor m n)[k - 1]'(by
        simp [divModDivisor, Schoolbook.registers]
        omega)] =
      (divModDivisor m n).take k := by
    simp [Nat.sub_add_cancel hk]
  have hval : value (radix w) x (divModDivisor m n) =
      value (radix w) x ((divModDivisor m n).take (k - 1)) +
        radix w ^ (k - 1) * x.regs ((divModDivisor m n)[k - 1]'(by
          simp [divModDivisor, Schoolbook.registers]
          omega)) := by
    rw [← hv_eq, ← h1, value_append, value_singleton, List.length_take_of_le (by
      simp [divModDivisor, Schoolbook.registers]
      omega)]
  have hpos : 1 ≤ x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]
      omega)) := Nat.pos_of_ne_zero htop_ne
  have hmul : radix w ^ (k - 1) ≤ radix w ^ (k - 1) * x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]
      omega)) :=
    Nat.le_mul_of_pos_right _ hpos
  omega

private theorem divNorm_top_lt {w m n k s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hkm : k ≤ m)
    (hs_pos : 0 < s) (x s₅ : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]
      omega)) ≠ 0)
    (hu_val : value (radix w) s₅ (dmUBuf m n) = s * value (radix w) x (divModDividend m n)) :
    value (radix w) s₅ ((dmUBuf m n).drop (m - k + 1)) <
      s * value (radix w) x (divModDivisor m n) := by
  set count := m - k + 1
  have hsp : value (radix w) s₅ (dmUBuf m n) =
      value (radix w) s₅ ((dmUBuf m n).take count) +
        radix w ^ count * value (radix w) s₅ ((dmUBuf m n).drop count) := by
    conv_lhs => rw [← List.take_append_drop count (dmUBuf m n)]
    rw [value_append, List.length_take_of_le (by
      simp [dmUBuf, Schoolbook.registers]
      omega)]
  have hu_lt := divModDividend_lt_pow hu
  have hv_lo := divModDivisor_ge_pow (by omega) hkn hv_eq htop_ne
  have hpow : radix w ^ count * radix w ^ (k - 1) = radix w ^ m := by
    rw [← pow_add, show count + (k - 1) = m by omega]
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) (by
    rw [← hsp, hu_val]
    calc s * value (radix w) x (divModDividend m n) < s * radix w ^ m :=
          Nat.mul_lt_mul_of_pos_left hu_lt hs_pos
      _ = radix w ^ count * (s * radix w ^ (k - 1)) := by rw [← hpow, Nat.mul_left_comm]
      _ ≤ radix w ^ count * (s * value (radix w) x (divModDivisor m n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hv_lo)))

private theorem divNorm_not_loop {m n k : ℕ} (hkn : k ≤ n) {i : Fin (divModRegs m n)}
    (hi : i.val < 4 + m + n ∨ i.val = 4 + 3 * m + 4 * n + 2) :
    i ∉ dmQHat m n :: dmFlag m n ::
      (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++
        ((dmProd m n).take k ++
          [(dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)])) := by
  rw [dmProd_take_append m n k hkn]
  simp only [List.mem_cons, List.mem_append, not_or]
  refine ⟨Fin.ne_of_val_ne (by dsimp [dmQHat]; omega), Fin.ne_of_val_ne (by dsimp [dmFlag]; omega),
    ⟨fun h => by
      have := Schoolbook.registers_bounds h
      omega,
     fun h => by
      have := Schoolbook.registers_bounds (List.mem_of_mem_take h)
      omega⟩,
    fun h => by
      have := Schoolbook.registers_bounds (List.mem_of_mem_take h)
      omega⟩

/-- Execute `divNormCode` computing exact quotient, remainder, and input framing. -/
theorem exec_divNormCode {w m n k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hkm : k ≤ m) (x : Data (divModRegs m n)) (hbase : x.regs base = radix w)
    (hone : x.regs (dmOne m n) = 1)
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0) :
    ∃ y, ExecWithin w (divNormCode m n k hk hkn) x y
        ((m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  set u := divModDividend m n
  set q := divModQuot m n
  set uBuf := dmUBuf m n
  set v' := (dmVBuf m n).take k
  set prodLo := (dmProd m n).take k
  set prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
  set vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
  set count := m - k + 1
  set s := radix w / (x.regs vTop + 1)
  obtain ⟨hs_pos, hs_lt, _, _⟩ :=
    norm_scale_bounds hw (Nat.pos_of_ne_zero htop_ne) (hv vTop (List.getElem_mem _))
  refine WP.exists_execWithin ?_
  dsimp only [divNormCode]
  wram_call (exec_divNormScaleV hw hk hkn x hbase hone hv hv_eq htop_ne) with
    s₃ ⟨hs₃v', hs₃v'_val, hv'_norm, hs₃s, hs₃b, hf₁₃⟩
  have hbn45 {d : Fin (divModRegs m n)} (hd : d ∈ uBuf ++ q.drop count) :
      4 + m + n ≤ d.val ∧ d.val < 4 + 3 * m + 2 * n + 1 := by
    rcases List.mem_append.mp hd with h | h
    · have := Schoolbook.registers_bounds h
      omega
    · have := mem_drop_slice h
      omega
  have hs₃_in : ∀ i ∈ u ++ divModDivisor m n, s₃.regs i = x.regs i := fun i hi =>
    dm_keep_in hf₁₃ (fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h
      · dsimp [dmS]
        omega
      · have := mem_take_slice h
        omega) hi
  wram_call (exec_divNormScaleU (k := k) (by omega) s hs_lt s₃ hs₃b hs₃s
    (fun i hi => hs₃_in i (List.mem_append_left _ hi) ▸ hu i hi)) with
    s₅ ⟨hs₅u, hs₅u_val, hs₅q0, hs₅b, hf₄₅⟩
  rw [value_congr fun i hi => hs₃_in i (List.mem_append_left _ hi)] at hs₅u_val
  have hkeep45 {i : Fin (divModRegs m n)} (hi : 4 + 3 * m + 2 * n + 1 ≤ i.val) :
      s₅.regs i = s₃.regs i :=
    hf₄₅.digit_regs (by dsimp [IsDigit]; omega) fun hm => by
      have := hbn45 hm
      omega
  have hs₅_v' : ∀ i ∈ v', s₅.regs i = s₃.regs i := fun i hi =>
    hkeep45 (by
      have := (mem_take_slice hi).1
      omega)
  have hs₅_one : s₅.regs (dmOne m n) = 1 :=
    (hkeep45 (by dsimp [dmOne]; omega)).trans <|
      (hf₁₃.digit_regs (by dsimp [IsDigit, dmOne]; omega) fun hm => by
        rcases List.mem_cons.mp hm with h | h
        · exact Fin.ne_of_val_ne (by dsimp [dmOne, dmS]; omega) h
        · have := mem_take_slice h
          dsimp [dmOne] at this
          omega).trans hone
  have htop_lt : value (radix w) s₅ (uBuf.drop count) < value (radix w) s₅ v' := by
    rw [value_congr hs₅_v', hs₃v'_val]
    exact divNorm_top_lt hk hkn hkm hs_pos x s₅ hu hv_eq htop_ne hs₅u_val
  wram_call (exec_divLoop hw hk v' prodLo prodHi (dmQHat m n) (dmFlag m n) (dmOne m n) uBuf
    (q.take count) (by simp [uBuf, Schoolbook.registers]; omega)
    (by simp [q, Schoolbook.registers, count]; omega)
    (by simp [v', dmVBuf, Schoolbook.registers, hkn])
    (by simp [prodLo, dmProd, Schoolbook.registers]; omega) (divNorm_loop_isDigit hkn)
    (divNorm_loop_nodup hkn) s₅ hs₅b hs₅_one hs₅u (fun i hi => hs₅_v' i hi ▸ hs₃v' i hi)
    (by
      rw [hs₅_v' _ (List.getElem_mem _)]
      exact hv'_norm) htop_lt) with
    s₆ ⟨hs₆u, hs₆q, hs₆rem_lt, hs₆eq, hs₆_b, hm₆, hf₆⟩
  have hs₆_s : s₆.regs (dmS m n) = s :=
    (hf₆ _ (by dsimp [IsDigit, dmS]; omega) (divNorm_not_loop hkn (Or.inr rfl))).trans
      ((hkeep45 (by dsimp [dmS]; omega)).trans hs₃s)
  have hs₆_qhi : ∀ i ∈ q.drop count, s₆.regs i = 0 := fun i hi => by
    have hqnd := List.nodup_append.mp (show (q.take count ++ q.drop count).Nodup by
      rw [List.take_append_drop]
      exact Schoolbook.nodup_registers (r := 3 * m + 4 * n + 6) (m + n) m (by omega))
    have bq := mem_drop_slice hi
    refine (hf₆ i (slice_isDigit _ i (List.mem_of_mem_drop hi)) ?_).trans (hs₅q0 i hi)
    rw [dmProd_take_append m n k hkn]
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨Fin.ne_of_val_ne (by dsimp [dmQHat]; omega),
      Fin.ne_of_val_ne (by dsimp [dmFlag]; omega),
      ⟨fun h => ?_, fun h => hqnd.2.2 i h i hi rfl⟩, fun h => ?_⟩
    · have := Schoolbook.registers_bounds h
      omega
    · have := mem_take_slice h
      omega
  rw [value_congr hs₅_v', hs₃v'_val] at hs₆rem_lt hs₆eq
  wram_call (exec_divNormUnnorm hkn s (value (radix w) x u)
    (value (radix w) x (divModDivisor m n)) hs_pos hs_lt s₆ hs₆_b hs₆_s hs₆u hs₆q hs₆_qhi
    hs₆rem_lt (hs₅u_val ▸ hs₆eq)) with y ⟨hyq, hyr, hqv, hrv, hmy, hy_keep⟩
  refine ⟨?_, hyq, hyr, hqv, hrv, hmy.trans (hm₆.trans (hf₄₅.1.trans hf₁₃.1)), fun i hi => ?_⟩
  · have hmul : (m - k + 1) * (32 * k + 35) ≤ m * (32 * n + 35) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · have bi := dm_in_bounds hi
    rw [hy_keep i bi.1 fun h => by
        have := Schoolbook.registers_bounds h
        omega,
      hf₆ i bi.1 (divNorm_not_loop hkn (Or.inl bi.2))]
    exact (dm_keep_in hf₄₅ (fun _ hd => (hbn45 hd).1) hi).trans (hs₃_in i hi)


end DivNorm

end Cslib.WordRAM.Multiword.Exact
