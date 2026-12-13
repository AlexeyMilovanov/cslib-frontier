/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
public import CslibFrontier.Computability.WordRAM.FourRussians.AlgoReduce
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.InputArray

/-!
# Friendly `L = w` & Log-Space Four-Russians Corollaries and End-to-End Witness

Specializes the `n`-free Four-Russians reductions in
`CslibFrontier/Computability/WordRAM/FourRussians/AlgoReduce.lean` to friendly `logWidth` and
full-word (`L = w`) regimes, and instantiates an end-to-end witness for array popcount:

## Main definitions

* `Cslib.WordRAM.FourRussians.popcountFamily`: minimal `MixedOpFamily` containing
  `popcountBitOp` as a `FullWordFriendly` operation.

## Main results

* `Cslib.WordRAM.FourRussians.elimFriendly_space_execBounded`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_execBounded`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_of_space_le_time`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_of_logTime`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_execCodeDist`: `L = w` and `logWidth`
  space-bounded corollaries within `O_δ((max M 1)^δ)` extra words and build instructions.
* `Cslib.WordRAM.FourRussians.popcountBitOp_fullWordFriendly`: `FullWordFriendly` witness for
  `popcountBitOp`.
* `Cslib.WordRAM.FourRussians.arrayPopcount_standard`: live end-to-end standard Word-RAM witness
  computing array popcount in `n + 1 + C * (n + 1)^δ` space (`ExecBounded`) and `C * (n + 1)`
  instructions (`ExecBounded` and `Executes`) for `Cw`- and `δ`-dependent constants under
  `w ≤ logWidth Cw (n + 1)`, `wMin ≤ w`, `InputFits w input`, and `Fits w (n * w)`.

## Implementation notes

* `Cslib.WordRAM.FourRussians.popcountFamily_op_eval` provides shared `capMixedOp` evaluation
  for the friendly `popcountBitOp` instruction of `popcountFamily`, used both by
  `arrayPopcount_standard` and by `ObliviousPopcountFilter`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.Probability
open scoped ENNReal

/-! ## §1. Friendly `L = w` & Log-Space Corollaries -/

private theorem friendly_rpow_pair {C cMax val₁ val₂ w Cw M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hw_log : w ≤ logWidth Cw M)
    (h0 : ((val₁ : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) +
        (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ))) ∧
      ((val₂ : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) +
        (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ)))) :
    ((val₁ : ℕ) : ℝ) ≤ ((3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ ∧
    ((val₂ : ℕ) : ℝ) ≤ ((3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ := by
  simp only [Nat.mul_zero, pow_zero] at h0
  exact ⟨bound_of_logWidth hδ hw_log h0.1, bound_of_logWidth hδ hw_log h0.2⟩

/-- Friendly space-bounded corollary setting compatible-operation bit cap `Lc = 0` and friendly
bit cap `Lf = L` (with no restriction on `F.qCompat`): when `L ≤ logWidth Cw M`, extra space and
build time are `≤ C * (max M 1) ^ δ` (`Cw = 0` gives `logWidth 0 M = 0`, restricting this size
estimate to `L = 0`), while the execution clause has no `logWidth` guard and lifts
`capMixedCode 0 L c` whenever `max (aMax * L) wMin ≤ w` and `Fits w (M + extra L)`. -/
theorem elimFriendly_space_execBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w L M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (aMax * L) wMin ≤ w → Fits w (M + extra L) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = L →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 L c) x y T →
        ∃ y', ExecBounded w (M + extra L) compiled d y' (K * T + build L) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, hnw, _, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  refine ⟨rAux, aMax, wMin, K, 3 * C, fun L => extra 0 L, fun L => build 0 L, compiled, hnw,
    fun hL_log => friendly_rpow_pair hδ hL_log (hbd 0 _),
    fun haw hfit hd hdr h0 hL hM hw hlt hge hex =>
      hrun haw hfit hd hdr h0 hL hM hw hlt hge hex⟩

private theorem elimMixed_widthOne_execBounded (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max Lf wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  obtain ⟨L, haOne⟩ := F.exists_lowering_widthOne StorageBackend.wordAligned h1 hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', _, hbd, hrun⟩ :=
    elimMixed_execBounded_of_lowering F c L
  refine ⟨rAux, L.cMax, wMin, K', C, extra, build, compiled, hnw', hbd, ?_⟩
  intro w Lc Lf M T x y d haw
  exact hrun (by simpa only [haOne, one_mul] using haw)

/-- Full-word (`Lc = 0`, `Lf = w`) specialization for any `MixedOpFamily` whose friendly
operations satisfy `FullWordFriendly`: under `w ≤ logWidth Cw M`, extra space and build time are
`≤ C * (max M 1) ^ δ` (`Cw = 0` gives `logWidth 0 M = 0`, restricting this extra-space/build
estimate to `w = 0`), while the execution clause has no `logWidth` guard and lifts
`capMixedCode 0 w c` whenever `wMin ≤ w` and `Fits w (M + extra w)`. -/
theorem elimFriendly_fullWord_execBounded (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (K * T + build w) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K, 3 * C, fun w => extra 0 w, fun w => build 0 w, compiled, hnw,
    fun hw_log => friendly_rpow_pair hδ hw_log (hbd 0 _),
    fun hw_min hfit hd hdr h0 hL hM hw hlt hge hex =>
      hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex⟩

private theorem fullWord_extra_le_rpow {cMax K C val M : ℕ} {ε δ w : ℝ}
    (h0 : ((val : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)))
    (hr : 1 + (2 : ℝ) ^ (ε * w) ≤ 3 * (max M 1 : ℝ) ^ δ) :
    ((val : ℕ) : ℝ) ≤ ((K + 3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ := by
  have h1' : ((val : ℕ) : ℝ) ≤ (C : ℝ) * (3 * (max M 1 : ℝ) ^ δ) := by
    simpa only [Nat.mul_zero, pow_zero] using
      h0.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have h2' : ((val : ℕ) : ℝ) ≤ (3 * (C : ℝ)) * (max M 1 : ℝ) ^ δ := by linarith
  exact h2'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : 3 * C ≤ K + 3 * C)) (by positivity))

private theorem fullWord_build_le_time {cMax C b val T : ℕ} {ε w : ℝ}
    (h0 : ((b : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)))
    (hr : 1 + (2 : ℝ) ^ (ε * w) ≤ 3 * (max val 1 : ℝ) ^ (1 : ℝ)) (hval : val ≤ T) :
    b ≤ 3 * C * (T + 1) := by
  have hM1 : (max val 1 : ℝ) ^ (1 : ℝ) ≤ (T + 1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (by omega : max val 1 ≤ T + 1)
  have h1' : ((b : ℕ) : ℝ) ≤ ((3 * C * (T + 1) : ℕ) : ℝ) := by
    calc ((b : ℕ) : ℝ)
        ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)) := h0
      _ ≤ (C : ℝ) * (3 * (max val 1 : ℝ) ^ (1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [Nat.mul_zero, pow_zero] using hr
      _ ≤ (C : ℝ) * (3 * (T + 1 : ℝ)) := by gcongr
      _ = ((3 * C * (T + 1) : ℕ) : ℝ) := by
          push_cast
          ring
  exact_mod_cast h1'

/-- Full-word (`Lc = 0`, `Lf = w`) corollary when working space `M ≤ T`: under `w ≤ logWidth Cw M`,
`wMin ≤ w`, `M ≤ T`, and `Fits w (M + extra w)`, extra space is `≤ C * (max M 1) ^ δ` and total
time is `≤ C * (T + 1)`. Both the extra-space estimate and the execution clause guard on
`w ≤ logWidth Cw M`, so `1 ≤ Cw` is the non-vacuous regime (`Cw = 0` restricts both to `w = 0`). -/
theorem elimFriendly_fullWord_of_space_le_time (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin C : ℕ) (extra : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        w ≤ logWidth Cw M → wMin ≤ w → M ≤ T → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (C * (T + 1)) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K + 3 * C, fun w => extra 0 w, compiled, hnw,
    fun hw_log => fullWord_extra_le_rpow (hbd 0 _).1 (two_pow_logWidth_rpow_le hδ hw_log), ?_⟩
  intro w M T x y d hw_log hw_min hMT hfit hd hdr h0 hL hM hw hlt hge hex
  have hε_le : ε ≤ 1 / (max Cw 1 : ℕ) :=
    div_le_div_of_nonneg_right (min_le_right δ 1) (by positivity)
  have h2w : (2 : ℝ) ^ (ε * (w : ℝ)) ≤
      (2 : ℝ) ^ ((min (1 : ℝ) 1 / (max Cw 1 : ℕ)) * (w : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by simpa only [min_self] using hε_le) (by positivity))
  have hb_nat : build 0 w ≤ 3 * C * (T + 1) :=
    fullWord_build_le_time (hbd 0 w).2
      ((add_le_add (le_refl (1 : ℝ)) h2w).trans
        (two_pow_logWidth_rpow_le (δ := 1) zero_lt_one hw_log))
      hMT
  obtain ⟨y', hy', hyr, hym⟩ :=
    hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex
  exact ⟨y', hy'.mono (by nlinarith), hyr, hym⟩

/-- Full-word (`Lc = 0`, `Lf = w`) corollary under `w ≤ logWidth Cw M` for extra space
(`≤ C * (max M 1) ^ δ`) and `w ≤ logWidth Ct T`, `wMin ≤ w`, `Fits w (M + extra w)` for total time
`≤ C * (T + 1)`: `Cw = 0` restricts only the extra-space estimate to `w = 0`, while `Ct = 0`
restricts the execution-time guard `w ≤ logWidth Ct T` to `w = 0`. -/
theorem elimFriendly_fullWord_of_logTime (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw Ct : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin C : ℕ) (extra : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        w ≤ logWidth Ct T → wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (C * (T + 1)) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min (min δ 1 / (max Cw 1 : ℕ)) (1 / (max Ct 1 : ℕ))
  have hε : 0 < ε := lt_min (div_pos (lt_min hδ zero_lt_one)
    (by exact_mod_cast (by omega : 0 < max Cw 1)))
    (div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < max Ct 1)))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K + 3 * C, fun w => extra 0 w, compiled, hnw, ?_, ?_⟩
  · intro w M hwM
    have hεM : (2 : ℝ) ^ (ε * (w : ℝ)) ≤ (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg w))
    exact fullWord_extra_le_rpow (hbd 0 w).1
      ((add_le_add_right hεM 1).trans (two_pow_logWidth_rpow_le hδ hwM))
  · intro w M T x y d hwT hw_min hfit hd hdr h0 hL hM hw hlt hge hex
    have hεT : (2 : ℝ) ^ (ε * (w : ℝ)) ≤ (2 : ℝ) ^ (((1 : ℝ) / (max Ct 1 : ℕ)) * (w : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg w))
    have hb_nat : build 0 w ≤ 3 * C * (T + 1) :=
      fullWord_build_le_time (hbd 0 w).2
        ((add_le_add_right hεT 1).trans
          (by simpa only [min_self] using two_pow_logWidth_rpow_le (δ := 1) zero_lt_one hwT))
        le_rfl
    obtain ⟨y', hy', hyr, hym⟩ :=
      hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex
    exact ⟨y', hy'.mono (by nlinarith), hyr, hym⟩

/-- Randomized full-word (`Lc = 0`, `Lf = w`) corollary via `elimMixed_execCodeDist_of_lowering`
when every friendly operation satisfies `FullWordFriendly`, guarding `opOk` operations and requiring
`w ≤ logWidth Cw M` for the `extra`/`build` estimates (`Cw = 0` restricts those estimates to
`w = 0`), while the distributional execution clause has no `logWidth` guard and applies whenever
`wMin ≤ w` and `Fits w (M + extra w)`. -/
theorem elimFriendly_fullWord_execCodeDist (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ (Inv : Data r → Prop) {w M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        ∀ (opOk : Op (F.toBasis .standard (some 0) (some w)) r → Prop),
          Code.AllOps opOk (capMixedCode 0 w c) →
          (∀ o, opOk o → ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
          ExecCodeDist w (capMixedCode 0 w c) x μ T →
          ∃ μ', ExecCodeDist w compiled d μ' ((K : ℝ≥0∞) * T + (build w : ℝ≥0∞)) ∧
            (μ'.map (projMixed M)) = μ := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨L, haOne⟩ := F.exists_lowering_widthOne StorageBackend.wordAligned h1 hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', _, hbd, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering F c L
  refine ⟨rAux, wMin, K', 3 * C, fun w => extra 0 w, fun w => build 0 w, compiled, hnw',
    fun hwM => friendly_rpow_pair hδ hwM (hbd 0 _), ?_⟩
  intro Inv w M x d μ T hw_min hfit hd hdr h0 hL hM hw hlt hge hx_ge hIxs hIs opOk hCode hIo hcd
  obtain ⟨μ', hμ', hpmf, _⟩ := hrun Inv (by simpa only [haOne, one_mul] using max_le le_rfl hw_min)
    hfit hd hdr h0 hL hM hw hlt hge hx_ge hIxs hIs opOk hCode hIo hcd
  exact ⟨μ', hμ', hpmf⟩

/-! ## §2. End-to-End Witness (`popcountBitOp` & `arrayPopcount_standard`) -/

private theorem shiftRight_lt_two_pow_of_lt {x k₁ k₂ : ℕ} (hx : x < 2 ^ (k₁ + k₂)) :
    x >>> k₁ < 2 ^ k₂ := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k₁)]
  rwa [mul_comm, ← pow_add]

private theorem popcountBitOp_split (k₁ k₂ x : ℕ) (hx : x < 2 ^ (k₁ + k₂)) :
    popcountBitOp (k₁ + k₂) ⟨x, hx⟩ =
      popcountBitOp k₁ ⟨x % 2 ^ k₁, Nat.mod_lt _ (Nat.two_pow_pos k₁)⟩ +
        popcountBitOp k₂ ⟨x >>> k₁, shiftRight_lt_two_pow_of_lt hx⟩ := by
  have hlt : x >>> k₁ < 2 ^ k₂ := shiftRight_lt_two_pow_of_lt hx
  have h1 := popcount_mod_add k₁ k₂ x
  rw [Nat.mod_eq_of_lt hx, ← Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt] at h1
  exact h1

private theorem popcountBitOp_congr {k₁ k₂ : ℕ}
    {x₁ : Fin (2 ^ k₁)} {x₂ : Fin (2 ^ k₂)} (hx : x₁.val = x₂.val) :
    popcountBitOp k₁ x₁ = popcountBitOp k₂ x₂ :=
  congrArg (fun v : ℕ => v.bitIndices.length) hx

private def popcountChunkBranch : Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  .branch (.lt 0 3) (.op (.copy 8 0)) (.op (.copy 8 3))

private def popcountChunkTail : Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  .seq (.op (.alu (Sum.inr 0) 5 ![8, 5]))
    (.seq (.op (.alu (Sum.inl (StandardOp.bin .add)) 2 ![2, 5]))
      (.seq (.op (.alu (Sum.inl (StandardOp.bin .shiftRight)) 1 ![1, 8]))
        (.op (.alu (Sum.inl (StandardOp.bin .sub)) 0 ![0, 8]))))

private def popcountChunkWithMask (cRest : Code (extendBitOps .standard ![popcountBitOp]) 9) :
    Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  .seq popcountChunkBranch
    (.seq (.op (.const 4 1))
      (.seq (.op (.alu (Sum.inl (StandardOp.bin .shiftLeft)) 4 ![4, 8]))
        (.seq (.op (.alu (Sum.inl (StandardOp.bin .sub)) 4 ![4, 7]))
          (.seq (.op (.alu (Sum.inl (StandardOp.bin .and)) 5 ![1, 4])) cRest))))

private def popcountChunkBody : Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  popcountChunkWithMask popcountChunkTail

private def popcountChunkWithInit (r : ℕ)
    (cRest : Code (extendBitOps .standard ![popcountBitOp]) 9) :
    Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  .seq (.op (.const 2 0))
    (.seq (.op (.const 6 0))
      (.seq (.op (.const 7 1))
        (.seq (.op (.const 8 r))
          (.seq (.op (.alu (Sum.inl (StandardOp.bin .div)) 3 ![0, 8]))
            (.seq (.op (.alu (Sum.inl (StandardOp.bin .add)) 3 ![3, 7])) cRest)))))

private def popcountChunkCode (r : ℕ) :
    Code (extendBitOps .standard ![popcountBitOp]) 9 :=
  popcountChunkWithInit r (.loop (.lt 6 0) popcountChunkBody)

private theorem popcountChunkCode_ok (r : ℕ) :
    IsRegOnlyCode (popcountChunkCode r) ∧ ¬(popcountChunkCode r).ReadsWidth := by
  refine ⟨?_, ?_⟩
  · dsimp only [popcountChunkCode, popcountChunkWithInit, popcountChunkBody,
      popcountChunkWithMask, popcountChunkBranch, popcountChunkTail, IsRegOnlyCode, IsRegOnlyOp]
    repeat' first | exact True.intro | constructor
  · intro h
    dsimp only [popcountChunkCode, popcountChunkWithInit, popcountChunkBody,
      popcountChunkWithMask, popcountChunkBranch, popcountChunkTail, Code.ReadsWidth,
      Op.ReadsWidth, extendBitOps, Basis.standard] at h
    repeat rcases h with h | h

private theorem popcountChunk_branch {L r w rem xCur acc b4 b5 b8 : ℕ}
    (m : ℕ → ℕ) :
    ExecWithin w (capBitOps (L / r + 1) popcountChunkBranch)
      { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m }
      { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, min rem (L / r + 1)], mem := m }
      3 := by
  let s0 : Data 9 := { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m }
  let s1 : Data 9 :=
    { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, min rem (L / r + 1)], mem := m }
  have mkCopy : ∀ (j : Fin 9), s0.set 8 (s0.regs j) = s1 →
      ExecWithin w (capBitOps (L / r + 1) (.op (.copy (r := 9) 8 j))) s0 s1 1 := fun j hs =>
    hs ▸ ExecWithin.copy
      (B := extendBitOps .standard ![popcountBitOp] (fun _ => some (L / r + 1)))
      (r := 9) (w := w) (d := 8) (s := j)
  by_cases hlt : rem < L / r + 1
  · have heq : s0.set 8 (s0.regs 0) = s1 := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> first | rfl | exact (min_eq_left hlt.le).symm
    exact ExecWithin.mono (ExecWithin.branch_pos (cond := .lt 0 3) hlt (mkCopy 0 heq)) (by omega)
  · have heq : s0.set 8 (s0.regs 3) = s1 := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> first | rfl | exact (min_eq_right (Nat.not_lt.mp hlt)).symm
    exact ExecWithin.mono (ExecWithin.branch_neg (cond := .lt 0 3) hlt (mkCopy 3 heq)) (by omega)

private theorem popcountChunk_mask {L r w rem xCur acc b4 b5 b8 : ℕ}
    (hw : 3 ≤ w) (hchunk : L / r + 1 < w) (m : ℕ → ℕ)
    {cRest : Code (extendBitOps .standard ![popcountBitOp]) 9} {u : Data 9} {Trest : ℕ}
    (hrest : ExecWithin w (capBitOps (L / r + 1) cRest)
      { regs := ![rem, xCur, acc, L / r + 1,
          2 ^ min rem (L / r + 1) - 1, xCur % 2 ^ min rem (L / r + 1), 0, 1,
          min rem (L / r + 1)],
        mem := m } u Trest) :
    ExecWithin w (capBitOps (L / r + 1) (popcountChunkWithMask cRest))
      { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m } u (7 + Trest) := by
  let use := min rem (L / r + 1)
  have huse_w : use < w := (min_le_right _ _).trans_lt hchunk
  have h1f : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h2u : Fits w (2 ^ use) := Nat.pow_lt_pow_right Nat.one_lt_two huse_w
  have hmask_f : Fits w (2 ^ use - 1) := (Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one).trans h2u
  have hand_eq : xCur &&& (2 ^ use - 1) = xCur % 2 ^ use :=
    Nat.and_two_pow_sub_one_eq_mod xCur use
  let s1 : Data 9 := { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, use], mem := m }
  have hbr := popcountChunk_branch (L := L) (r := r) (w := w) (rem := rem) (xCur := xCur)
    (acc := acc) (b4 := b4) (b5 := b5) (b8 := b8) m
  have hs2 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.const (B := extendBitOps .standard ![popcountBitOp]) (r := 9) 4 1)))
      s1 (s1.set 4 1) 1 :=
    ExecWithin.const h1f
  have hs3 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .shiftLeft)) 4 ![4, 8])))
      (s1.set 4 1) ((s1.set 4 1).set 4 (2 ^ use)) 1 := by
    refine ExecWithin.alu (v := 2 ^ use) ?_ h2u
    change some (1 <<< use) = some (2 ^ use)
    rw [Nat.shiftLeft_eq, one_mul]
  have hs4 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .sub)) 4 ![4, 7])))
      ((s1.set 4 1).set 4 (2 ^ use)) (s1.set 4 (2 ^ use - 1)) 1 := by
    have heq : (((s1.set 4 1).set 4 (2 ^ use)).set 4 (2 ^ use - 1)) = s1.set 4 (2 ^ use - 1) := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
    rw [← heq]
    exact ExecWithin.alu (v := 2 ^ use - 1) rfl hmask_f
  have hs5 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .and)) 5 ![1, 4])))
      (s1.set 4 (2 ^ use - 1))
      { regs := ![rem, xCur, acc, L / r + 1, 2 ^ use - 1, xCur % 2 ^ use, 0, 1, use],
        mem := m } 1 := by
    have heq : ((s1.set 4 (2 ^ use - 1)).set 5 (xCur % 2 ^ use)) =
        { regs := ![rem, xCur, acc, L / r + 1, 2 ^ use - 1, xCur % 2 ^ use, 0, 1, use],
          mem := m } := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
    rw [← heq]
    exact ExecWithin.alu (v := xCur % 2 ^ use) (congrArg some hand_eq)
      ((Nat.mod_lt _ (Nat.two_pow_pos use)).trans_le (Nat.pow_le_pow_right two_pos huse_w.le))
  exact (hbr.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hrest))))).mono (by omega)

private theorem popcountChunk_tail {L r w rem xCur acc : ℕ}
    (hLw : L ≤ w) (hchunk : L / r + 1 < w) (hrem_L : rem ≤ L)
    (hx : xCur < 2 ^ rem) (hacc : acc + popcountBitOp rem ⟨xCur, hx⟩ ≤ L) (m : ℕ → ℕ) :
    let use := min rem (L / r + 1)
    let pv := popcountBitOp use ⟨xCur % 2 ^ use, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ExecWithin w (capBitOps (L / r + 1) popcountChunkTail)
      { regs := ![rem, xCur, acc, L / r + 1, 2 ^ use - 1, xCur % 2 ^ use, 0, 1, use], mem := m }
      { regs := ![rem - use, xCur >>> use, acc + pv, L / r + 1, 2 ^ use - 1, pv, 0, 1, use],
        mem := m } 4 := by
  intro use pv
  have huse_chunk : use ≤ L / r + 1 := min_le_right _ _
  have hpc_f : Fits w pv :=
    ((popcountBitOp_le _ _).trans_lt (huse_chunk.trans_lt hchunk)).trans Nat.lt_two_pow_self
  have hpv_le : pv ≤ popcountBitOp rem ⟨xCur, hx⟩ := by
    have hx' : xCur < 2 ^ (use + (rem - use)) := by
      rwa [show use + (rem - use) = rem by omega]
    rw [popcountBitOp_congr (k₁ := rem) (k₂ := use + (rem - use)) (x₂ := ⟨xCur, hx'⟩) rfl,
      popcountBitOp_split use (rem - use) xCur hx']
    exact Nat.le_add_right _ _
  have hacc'_f : Fits w (acc + pv) :=
    ((by omega : acc + pv ≤ L).trans hLw).trans_lt Nat.lt_two_pow_self
  have hx'_f : Fits w (xCur >>> use) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self xCur _).trans_lt
      ((hx.trans_le (Nat.pow_le_pow_right two_pos hrem_L)).trans_le
        (Nat.pow_le_pow_right two_pos hLw))
  have hrem'_f : Fits w (rem - use) :=
    (((Nat.sub_le rem use).trans hrem_L).trans hLw).trans_lt Nat.lt_two_pow_self
  let s5 : Data 9 :=
    { regs := ![rem, xCur, acc, L / r + 1, 2 ^ use - 1, xCur % 2 ^ use, 0, 1, use], mem := m }
  let s6 := s5.set 5 pv
  let s7 := s6.set 2 (acc + pv)
  let s8 := s7.set 1 (xCur >>> use)
  let s9 : Data 9 :=
    { regs := ![rem - use, xCur >>> use, acc + pv, L / r + 1, 2 ^ use - 1, pv, 0, 1, use],
      mem := m }
  have hs6 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9) (Sum.inr 0) 5
        ![8, 5]))) s5 s6 1 := by
    refine ExecWithin.alu (v := pv) ?_ hpc_f
    have hcond : Option.all (fun y => decide (use ≤ y)) (some (L / r + 1)) = true ∧
        xCur % 2 ^ use < 2 ^ use := by
      simp only [Option.all_some, huse_chunk, decide_true, Nat.mod_lt _ (Nat.two_pow_pos use),
        and_self]
    exact dite_eq_left_of_eq_true (eq_true hcond)
  have hs7 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .add)) 2 ![2, 5]))) s6 s7 1 :=
    ExecWithin.alu (v := acc + pv) rfl hacc'_f
  have hs8 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .shiftRight)) 1 ![1, 8]))) s7 s8 1 :=
    ExecWithin.alu (v := xCur >>> use) rfl hx'_f
  have hs9 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .sub)) 0 ![0, 8]))) s8 s9 1 := by
    have heq : s8.set 0 (rem - use) = s9 := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
    rw [← heq]
    exact ExecWithin.alu (v := rem - use) rfl hrem'_f
  exact (hs6.seq (hs7.seq (hs8.seq hs9))).mono (by omega)

private theorem popcountChunk_step {L r w rem xCur acc b4 b5 b8 : ℕ}
    (hLw : L ≤ w) (hw : 3 ≤ w) (hchunk : L / r + 1 < w) (hrem_L : rem ≤ L)
    (hx : xCur < 2 ^ rem) (hacc : acc + popcountBitOp rem ⟨xCur, hx⟩ ≤ L)
    (m : ℕ → ℕ) :
    let use := min rem (L / r + 1)
    let x' := xCur >>> use
    let acc' := acc + popcountBitOp use ⟨xCur % 2 ^ use, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ∃ b4' b5', ExecWithin w (capBitOps (L / r + 1) popcountChunkBody)
      { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m }
      { regs := ![rem - use, x', acc', L / r + 1, b4', b5', 0, 1, use], mem := m } 11 ∧
      x' < 2 ^ (rem - use) ∧
      acc' + popcountBitOp (rem - use) ⟨x',
        shiftRight_lt_two_pow_of_lt ((Nat.add_sub_cancel' (min_le_left _ _)).symm ▸ hx)⟩ =
        acc + popcountBitOp rem ⟨xCur, hx⟩ := by
  intro use x' acc'
  have hx' : xCur < 2 ^ (use + (rem - use)) := (Nat.add_sub_cancel' (min_le_left _ _)).symm ▸ hx
  have hx'_lt : x' < 2 ^ (rem - use) := shiftRight_lt_two_pow_of_lt hx'
  have hsplit := popcountBitOp_split use (rem - use) xCur hx'
  have hsplit' : popcountBitOp rem ⟨xCur, hx⟩ =
      popcountBitOp use ⟨xCur % 2 ^ use, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ +
        popcountBitOp (rem - use) ⟨x', hx'_lt⟩ := by
    dsimp only [x']
    exact (popcountBitOp_congr (k₁ := rem) (k₂ := use + (rem - use)) rfl).trans hsplit
  have hrun := popcountChunk_mask (L := L) (r := r) (w := w) (rem := rem) (xCur := xCur)
    (acc := acc) (b4 := b4) (b5 := b5) (b8 := b8) hw hchunk m
    (popcountChunk_tail hLw hchunk hrem_L hx hacc m)
  refine ⟨2 ^ use - 1, popcountBitOp use ⟨xCur % 2 ^ use, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    hrun.mono (by omega), hx'_lt, ?_⟩
  dsimp only [acc']
  rw [add_assoc, ← hsplit']

private theorem popcountChunk_loop {L r w : ℕ} (hLw : L ≤ w) (hw : 3 ≤ w) (hchunk : L / r + 1 < w)
    (m : ℕ → ℕ) :
    ∀ q rem xCur acc b4 b5 b8 : ℕ,
      rem ≤ L → (hx : xCur < 2 ^ rem) → rem ≤ q * (L / r + 1) →
      acc + popcountBitOp rem ⟨xCur, hx⟩ ≤ L →
      ∃ b4' b5' b8', ExecWithin w (capBitOps (L / r + 1) (.loop (.lt 6 0) popcountChunkBody))
        { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m }
        { regs := ![0, 0, acc + popcountBitOp rem ⟨xCur, hx⟩, L / r + 1, b4', b5', 0, 1, b8'],
          mem := m }
        (13 * q + 2) := by
  intro q
  induction q with
  | zero =>
    intro rem xCur acc b4 b5 b8 _ hx hq _
    obtain rfl : rem = 0 := by omega
    have hx0 : xCur = 0 := Nat.lt_one_iff.mp hx
    subst hx0
    refine ⟨b4, b5, b8, ExecWithin.mono
      (ExecWithin.loop_exit (cond := .lt 6 0) (Nat.lt_irrefl 0)) (by omega)⟩
  | succ q ih =>
    intro rem xCur acc b4 b5 b8 hrem_L hx hq hacc
    by_cases h0 : rem = 0
    · subst h0
      have hx0 : xCur = 0 := Nat.lt_one_iff.mp hx
      subst hx0
      refine ⟨b4, b5, b8, ExecWithin.mono
        (ExecWithin.loop_exit (cond := .lt 6 0) (Nat.lt_irrefl 0)) (by omega)⟩
    · have hpos : 0 < rem := Nat.pos_of_ne_zero h0
      obtain ⟨b4', b5', hbody, hx', hsplit⟩ :=
        popcountChunk_step hLw hw hchunk hrem_L hx hacc m (b4 := b4) (b5 := b5) (b8 := b8)
      have hrem'_q : rem - min rem (L / r + 1) ≤ q * (L / r + 1) := by
        have hq' : rem ≤ q * (L / r + 1) + (L / r + 1) := Nat.succ_mul q (L / r + 1) ▸ hq
        rcases min_cases rem (L / r + 1) with ⟨hmin, _⟩ | ⟨hmin, hle⟩
        · rw [hmin, Nat.sub_self]
          exact Nat.zero_le _
        · rw [hmin]
          omega
      have hacc_rest : acc + popcountBitOp (min rem (L / r + 1))
          ⟨xCur % 2 ^ min rem (L / r + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ +
          popcountBitOp (rem - min rem (L / r + 1)) ⟨xCur >>> min rem (L / r + 1), hx'⟩ ≤ L :=
        (le_of_eq hsplit).trans hacc
      obtain ⟨b4'', b5'', b8'', hrest⟩ := ih (rem - min rem (L / r + 1))
        (xCur >>> min rem (L / r + 1))
        (acc + popcountBitOp (min rem (L / r + 1)) ⟨xCur % 2 ^ min rem (L / r + 1),
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        b4' b5' (min rem (L / r + 1)) ((Nat.sub_le _ _).trans hrem_L) hx' hrem'_q hacc_rest
      refine ⟨b4'', b5'', b8'', ?_⟩
      dsimp only [capBitOps, Cslib.Program.Code.map]
      have hiter := (ExecWithin.loop_iter (cond := .lt 6 0)
        (show Cond.Holds (.lt 6 0)
          { regs := ![rem, xCur, acc, L / r + 1, b4, b5, 0, 1, b8], mem := m } from hpos)
        hbody hrest).mono (by omega : 11 + (13 * q + 2) + 2 ≤ 13 * (q + 1) + 2)
      rwa [hsplit] at hiter

private theorem popcountChunk_init {L r w : ℕ} (x : Fin (2 ^ L)) (d : Data 9)
    (hLw : L ≤ w) (hw3 : 3 ≤ w) (hrw : r < w) (hchunk_lt : L / r + 1 < w)
    (h0 : d.regs 0 = L) (h1 : d.regs 1 = x.val)
    {cRest : Code (extendBitOps .standard ![popcountBitOp]) 9} {u : Data 9} {Trest : ℕ}
    (hrest : ExecWithin w (capBitOps (L / r + 1) cRest)
      { regs := ![L, x.val, 0, L / r + 1, d.regs 4, d.regs 5, 0, 1, r], mem := d.mem }
      u Trest) :
    ExecWithin w (capBitOps (L / r + 1) (popcountChunkWithInit r cRest))
      d u (6 + Trest) := by
  have h1f : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hs1 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.const (B := extendBitOps .standard ![popcountBitOp]) (r := 9) 2 0)))
      d (d.set 2 0) 1 :=
    ExecWithin.const (fits_zero w)
  have hs2 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.const (B := extendBitOps .standard ![popcountBitOp]) (r := 9) 6 0)))
      (d.set 2 0) ((d.set 2 0).set 6 0) 1 :=
    ExecWithin.const (fits_zero w)
  have hs3 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.const (B := extendBitOps .standard ![popcountBitOp]) (r := 9) 7 1)))
      ((d.set 2 0).set 6 0) (((d.set 2 0).set 6 0).set 7 1) 1 :=
    ExecWithin.const h1f
  have hs4 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.const (B := extendBitOps .standard ![popcountBitOp]) (r := 9) 8 r)))
      (((d.set 2 0).set 6 0).set 7 1) ((((d.set 2 0).set 6 0).set 7 1).set 8 r) 1 :=
    ExecWithin.const (hrw.trans Nat.lt_two_pow_self)
  have hs5 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .div)) 3 ![0, 8])))
      ((((d.set 2 0).set 6 0).set 7 1).set 8 r)
      (((((d.set 2 0).set 6 0).set 7 1).set 8 r).set 3 (L / r)) 1 := by
    refine ExecWithin.alu (v := L / r) ?_
      (((Nat.div_le_self L r).trans hLw).trans_lt Nat.lt_two_pow_self)
    change some (d.regs 0 / r) = some (L / r)
    rw [h0]
  have hs6 : ExecWithin w (capBitOps (L / r + 1)
      (.op (.alu (B := extendBitOps .standard ![popcountBitOp]) (r := 9)
        (Sum.inl (StandardOp.bin .add)) 3 ![3, 7])))
      (((((d.set 2 0).set 6 0).set 7 1).set 8 r).set 3 (L / r))
      { regs := ![L, x.val, 0, L / r + 1, d.regs 4, d.regs 5, 0, 1, r], mem := d.mem } 1 := by
    have heq : ((((((d.set 2 0).set 6 0).set 7 1).set 8 r).set 3 (L / r)).set 3 (L / r + 1)) =
        { regs := ![L, x.val, 0, L / r + 1, d.regs 4, d.regs 5, 0, 1, r], mem := d.mem } := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> first | rfl | exact h0 | exact h1
    rw [← heq]
    exact ExecWithin.alu (v := L / r + 1) rfl (hchunk_lt.trans Nat.lt_two_pow_self)
  exact (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hrest)))))).mono (by omega)

/-- Dynamic chunking witnesses that `popcountBitOp` is `FullWordFriendly`. -/
theorem popcountBitOp_fullWordFriendly : FullWordFriendly popcountBitOp := by
  refine ⟨1, ![popcountBitOp],
    fun i => by
      fin_cases i
      exact popcountBitOp_lookupTableCompatible, ?_⟩
  intro r hr1
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · refine ⟨0, 1, 3, 3, 0, 1, 2, .op (.alu (Sum.inr 0) 2 ![0, 1]), by decide, trivial, id, ?_⟩
    intro L w x d hmw hbd h0 h1
    have hLw : L ≤ w := one_mul L ▸ (le_max_left (1 * L) 3).trans hmw
    have hf : Fits w (popcountBitOp L x) :=
      (popcountBitOp_le L x).trans_lt (hLw.trans_lt Nat.lt_two_pow_self)
    refine ⟨d.set 2 (popcountBitOp L x), ⟨1, le_rfl, .op ?_⟩, ?_⟩
    · dsimp only [capBitOps, Cslib.Program.Code.map, Sum.map, Op.eval, Basis.interp,
        extendBitOps, Data.put, Bind.bind, Option.bind]
      have hcond : ((some (L / 1)).all fun y => decide (d.regs 0 ≤ y)) = true ∧
          d.regs 1 < 2 ^ d.regs 0 := by
        simp only [h0, h1, Nat.div_one, Option.all_some, le_refl, decide_true, x.isLt, and_self]
      split_ifs with hc
      · change (if Fits w (popcountBitOp (d.regs 0) ⟨d.regs 1, hc.2⟩) then
            some (d.set 2 (popcountBitOp (d.regs 0) ⟨d.regs 1, hc.2⟩)) else none) =
          some (d.set 2 (popcountBitOp L x))
        have hpc : popcountBitOp (d.regs 0) ⟨d.regs 1, hc.2⟩ = popcountBitOp L x :=
          popcountBitOp_congr h1
        rw [hpc]
        exact ite_eq_left_iff.mpr fun h => absurd hf h
      · exact absurd hcond hc
    · rw [Data.set_regs, Function.update_self]
  · refine ⟨1, 13 * r + 9, max 3 (r + 1), 9, 0, 1, 2, popcountChunkCode r, by decide,
      (popcountChunkCode_ok r).1, (popcountChunkCode_ok r).2, ?_⟩
    intro L w x d hmw hbd h0 h1
    have hLw : L ≤ w := one_mul L ▸ (le_max_left (1 * L) (max 3 (r + 1))).trans hmw
    have hw0 : max 3 (r + 1) ≤ w := (le_max_right _ _).trans hmw
    have hw3 : 3 ≤ w := (le_max_left _ _).trans hw0
    have hrw : r < w := (le_max_right _ _).trans hw0
    have hchunk_lt : L / r + 1 < w := by
      have hdiv2 : L / r ≤ L / 2 := Nat.div_le_div_left hr2 two_pos
      omega
    have hq_le : L ≤ r * (L / r + 1) := by
      have := Nat.lt_mul_div_succ L (by omega : 0 < r)
      omega
    obtain ⟨b4', b5', b8', hloop⟩ := popcountChunk_loop hLw hw3 hchunk_lt d.mem r L x.val 0
      (d.regs 4) (d.regs 5) r le_rfl x.isLt hq_le
      (by simpa only [Nat.zero_add] using popcountBitOp_le L x)
    exact ⟨_, (popcountChunk_init x d hLw hw3 hrw hchunk_lt h0 h1 hloop).mono (by omega),
      Nat.zero_add _⟩

/-- Minimal `MixedOpFamily` containing only `popcountBitOp` as a friendly operation. -/
@[expose] def popcountFamily : MixedOpFamily where
  qCompat := 0
  qFriendly := 1
  compat := Fin.elim0
  friendly := ![popcountBitOp]
  compat_ok i := i.elim0
  friendly_ok := by
    exact Fin.forall_fin_one.mpr
      (FullWordFriendly.toLookupTableFriendly popcountBitOp_fullWordFriendly)

private def arrayPopcountBody : Code (popcountFamily.toBasis .standard none none) 6 :=
  .seq (.op (.load 3 1))
    (.seq (.op (.alu (Sum.inl StandardOp.width) 5 Fin.elim0))
      (.seq (.op (.alu (Sum.inr ⟨0, Nat.zero_lt_one⟩) 3 ![5, 3]))
        (.seq (.op (.alu (Sum.inl (StandardOp.bin .add)) 2 ![2, 3]))
          (.op (.alu (Sum.inl (StandardOp.bin .add)) 1 ![1, 4])))))

private def arrayPopcountCode : Code (popcountFamily.toBasis .standard none none) 6 :=
  .seq (.op (.const 1 1))
    (.seq (.op (.const 4 1))
      (.seq (.op (.const 2 0))
        (.seq (.op (.const 3 0))
          (.seq (.op (.load 0 3))
            (.seq (.op (.alu (Sum.inl (StandardOp.bin .add)) 0 ![0, 4]))
              (.loop (.lt 1 0) arrayPopcountBody))))))

/-- Evaluating the friendly `popcountBitOp` instruction under `capMixedOp Lc Lf` when
`d.regs a0 = k ≤ Lf`, `d.regs a1 = v < 2 ^ k`, and `Fits w v.bitIndices.length`. -/
theorem popcountFamily_op_eval {Lc Lf w r k v : ℕ} {d : Data r}
    (dst a0 a1 : Fin r) (hk : k ≤ Lf) (h0 : d.regs a0 = k) (h1 : d.regs a1 = v)
    (hv : v < 2 ^ k) (hfit : Fits w v.bitIndices.length) :
    (capMixedOp Lc Lf (.alu (B := popcountFamily.toBasis .standard none none)
      (Sum.inr ⟨0, Nat.zero_lt_one⟩) dst ![a0, a1])).eval w d =
      some (d.set dst v.bitIndices.length) := by
  dsimp only [capMixedOp, Sum.map, Op.eval, MixedOpFamily.toBasis, extendBitOps, Basis.interp,
    popcountFamily]
  refine Option.bind_eq_some_iff.mpr ⟨v.bitIndices.length, ?_,
    by simp only [Data.put_of_fits hfit]⟩
  have hcond : Option.all (fun x => decide ((d.regs ∘ ![a0, a1]) 0 ≤ x))
      (Fin.addCases (m := popcountFamily.qCompat) (n := popcountFamily.qFriendly)
        (fun _ => some Lc) (fun _ => some Lf) ⟨0, Nat.zero_lt_one⟩) = true ∧
      (d.regs ∘ ![a0, a1]) 1 < 2 ^ (d.regs ∘ ![a0, a1]) 0 := by
    change ((some Lf).all fun x => decide (d.regs a0 ≤ x)) = true ∧ d.regs a1 < 2 ^ d.regs a0
    rw [h0, h1]
    simp only [Option.all_some, hk, decide_true, hv, and_self]
  exact (dite_eq_left_of_eq_true (eq_true hcond)).trans
    (congrArg some (popcountBitOp_congr (k₂ := k) (x₂ := ⟨v, hv⟩) h1))

private theorem exec_popcountFamily_alu {w M r v : ℕ} {d : Data r}
    (dst a0 a1 : Fin r) (h0 : d.regs a0 = w) (h1 : d.regs a1 = v) (hv : v < 2 ^ w)
    (hfit : Fits w v.bitIndices.length) :
    ExecBounded w M
      (capMixedCode 0 w (.op (.alu (B := popcountFamily.toBasis .standard none none)
        (Sum.inr ⟨0, Nat.zero_lt_one⟩)
        dst ![a0, a1])))
      d (d.set dst v.bitIndices.length) 1 :=
  ExecBounded.op trivial (popcountFamily_op_eval dst a0 a1 le_rfl h0 h1 hv hfit)

private theorem sum_map_bitIndices_le {w : ℕ} {input : List ℕ} (hif : InputFits w input) :
    ∀ l : List ℕ, (∀ v ∈ l, v ∈ input) →
      (l.map fun v => v.bitIndices.length).sum ≤ l.length * w := by
  intro l hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have hv := hif.2 v (hl v List.mem_cons_self)
    have hpc : v.bitIndices.length ≤ w := popcountBitOp_le w ⟨v, hv⟩
    have hrest := ih fun z hz => hl z (List.mem_cons_of_mem v hz)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem exec_capMixedCode_add {w M r v0 v1 : ℕ} {d : Data r}
    (dst a0 a1 : Fin r) (h0 : d.regs a0 = v0) (h1 : d.regs a1 = v1)
    (hfit : Fits w (v0 + v1)) :
    ExecBounded w M
      (capMixedCode 0 w (.op (.alu (B := popcountFamily.toBasis .standard none none) (r := r)
        (Sum.inl (StandardOp.bin .add)) dst ![a0, a1])))
      d (d.set dst (v0 + v1)) 1 := by
  refine .alu (v := v0 + v1) ?_ hfit
  change some (d.regs a0 + d.regs a1) = some (v0 + v1)
  rw [h0, h1]

private theorem arrayPopcountCode_step {w : ℕ} {input : List ℕ}
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1))
    (hfit_sum : Fits w (input.length * w)) {k acc b3 b5 : ℕ} (hk_lt : k < input.length)
    (hacc : acc = ((input.take k).map fun v => v.bitIndices.length).sum) :
    ExecBounded w (input.length + 1) (capMixedCode 0 w arrayPopcountBody)
      { regs := ![input.length + 1, k + 1, acc, b3, 1, b5],
        mem := (Data.init input : Data 6).mem }
      { regs := ![input.length + 1, k + 2, acc + input[k].bitIndices.length,
          input[k].bitIndices.length, 1, w],
        mem := (Data.init input : Data 6).mem } 5 ∧
      ((input.take (k + 1)).map fun v => v.bitIndices.length).sum =
        acc + input[k].bitIndices.length := by
  have hv_fit : Fits w input[k] := hif.2 input[k] (List.getElem_mem hk_lt)
  have hmem_k : (Data.init input : Data 6).mem (k + 1) = input[k] := by
    simp only [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
      Option.getD_some]
  have htake : ((input.take (k + 1)).map fun v => v.bitIndices.length).sum =
      acc + input[k].bitIndices.length := by
    rw [hacc, List.take_succ_eq_append_getElem hk_lt, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hsum_le := sum_map_bitIndices_le hif (input.take (k + 1))
    fun _ hv => List.mem_of_mem_take hv
  have hacc_bd : acc + input[k].bitIndices.length ≤ (k + 1) * w :=
    (htake ▸ hsum_le).trans (Nat.mul_le_mul_right w (List.length_take_le (k + 1) input))
  have hsum_fit : Fits w (acc + input[k].bitIndices.length) :=
    (hacc_bd.trans (Nat.mul_le_mul_right w (by omega))).trans_lt hfit_sum
  have hk2_fit : Fits w (k + 2) := (by omega : k + 2 ≤ input.length + 1).trans_lt hfit_len
  have hpc_fit : Fits w input[k].bitIndices.length :=
    (popcountBitOp_le w ⟨input[k], hv_fit⟩).trans_lt Nat.lt_two_pow_self
  let t0 : Data 6 :=
    { regs := ![input.length + 1, k + 1, acc, b3, 1, b5], mem := (Data.init input : Data 6).mem }
  have h1 : ExecBounded w (input.length + 1)
      (capMixedCode 0 w
        (.op (.load (B := popcountFamily.toBasis .standard none none) (r := 6) 3 1)))
      t0 (t0.set 3 input[k]) 1 := by
    dsimp only [capMixedCode, capMixedOp, Cslib.Program.Code.map, Sum.map]
    exact hmem_k ▸ .load (show k + 1 < input.length + 1 from Nat.succ_lt_succ hk_lt)
  have h2 : ExecBounded w (input.length + 1)
      (capMixedCode 0 w (.op (.alu (B := popcountFamily.toBasis .standard none none) (r := 6)
        (Sum.inl StandardOp.width) 5 Fin.elim0)))
      (t0.set 3 input[k]) ((t0.set 3 input[k]).set 5 w) 1 := by
    refine .alu (v := w) ?_ Nat.lt_two_pow_self
    change StandardOp.eval w .width Fin.elim0 = some w
    rfl
  have h3 := exec_popcountFamily_alu (M := input.length + 1) (d := (t0.set 3 input[k]).set 5 w)
    3 5 3 rfl rfl hv_fit hpc_fit
  have h4 := exec_capMixedCode_add (M := input.length + 1)
    (d := ((t0.set 3 input[k]).set 5 w).set 3 input[k].bitIndices.length)
    2 2 3 rfl rfl hsum_fit
  have h5 := exec_capMixedCode_add (M := input.length + 1) (v0 := k + 1) (v1 := 1)
    (d := (((t0.set 3 input[k]).set 5 w).set 3 input[k].bitIndices.length).set 2
      (acc + input[k].bitIndices.length))
    1 1 4 rfl rfl hk2_fit
  have heq : (((((t0.set 3 input[k]).set 5 w).set 3
      input[k].bitIndices.length).set 2 (acc + input[k].bitIndices.length)).set 1 (k + 2)) =
      { regs := ![input.length + 1, k + 2, acc + input[k].bitIndices.length,
          input[k].bitIndices.length, 1, w],
        mem := (Data.init input : Data 6).mem } := by
    refine Data.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  exact ⟨heq ▸ h1.seq (h2.seq (h3.seq (h4.seq h5))), htake⟩

private theorem arrayPopcountCode_loop {w : ℕ} {input : List ℕ}
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1))
    (hfit_sum : Fits w (input.length * w)) :
    ∀ k acc b3 b5 : ℕ, k ≤ input.length →
      acc = ((input.take k).map fun v => v.bitIndices.length).sum →
      ∃ b3' b5', ExecBounded w (input.length + 1)
        (capMixedCode 0 w (.loop (.lt 1 0) arrayPopcountBody))
        { regs := ![input.length + 1, k + 1, acc, b3, 1, b5],
          mem := (Data.init input : Data 6).mem }
        { regs := ![input.length + 1, input.length + 1,
            (input.map fun v => v.bitIndices.length).sum, b3', 1, b5'],
          mem := (Data.init input : Data 6).mem }
        (7 * (input.length - k) + 2) := by
  intro k acc b3 b5 hk hacc
  suffices h : ∀ rem k acc b3 b5 : ℕ, k + rem = input.length →
      acc = ((input.take k).map fun v => v.bitIndices.length).sum →
      ∃ b3' b5', ExecBounded w (input.length + 1) _
        { regs := ![input.length + 1, k + 1, acc, b3, 1, b5],
          mem := (Data.init input : Data 6).mem }
        { regs := ![input.length + 1, input.length + 1,
            (input.map fun v => v.bitIndices.length).sum, b3', 1, b5'],
          mem := (Data.init input : Data 6).mem }
        (7 * rem + 2) by
    simpa only [Nat.sub_eq_of_eq_add] using h (input.length - k) k acc b3 b5 (by omega) hacc
  intro rem
  induction rem with
  | zero =>
    intro k acc b3 b5 hkr hacc
    obtain rfl : k = input.length := by omega
    rw [List.take_length] at hacc
    subst hacc
    exact ⟨b3, b5, (ExecBounded.loop_exit (Nat.lt_irrefl _)).mono (by omega)⟩
  | succ rem ih =>
    intro k acc b3 b5 hkr hacc
    obtain ⟨hbody, htake⟩ := arrayPopcountCode_step hif hfit_len hfit_sum (by omega) hacc
    obtain ⟨b3', b5', hrest⟩ := ih (k + 1) (acc + input[k].bitIndices.length)
      input[k].bitIndices.length w (by omega) htake.symm
    exact ⟨b3', b5', ExecBounded.mono
      (ExecBounded.loop_iter (cond := .lt 1 0) (show k + 1 < input.length + 1 from by omega)
        hbody hrest) (by omega)⟩

private theorem arrayPopcountCode_execBounded {w : ℕ} {input : List ℕ} (hw : 1 ≤ w)
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1))
    (hfit_sum : Fits w (input.length * w)) :
    ∃ y, ExecBounded w (input.length + 1) (capMixedCode 0 w arrayPopcountCode) (.init input) y
        (7 * input.length + 8) ∧
      y.regs 2 = (input.map fun v => v.bitIndices.length).sum := by
  have h1f : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  let s0 : Data 6 := .init input
  let s1 := s0.set 1 1
  let s2 := s1.set 4 1
  let s3 := s2.set 2 0
  let s4 := s3.set 3 0
  let s5 := s4.set 0 (s4.mem (s4.regs 3))
  let mkConst {s : Data 6} (i : Fin 6) {v : ℕ} (hv : Fits w v) :
      ExecBounded w (input.length + 1)
        (capMixedCode 0 w (.op (.const (B := popcountFamily.toBasis .standard none none) i v)))
        s (s.set i v) 1 := .const hv
  have hs5 : ExecBounded w (input.length + 1)
      (capMixedCode 0 w (.op (.load (B := popcountFamily.toBasis .standard none none) 0 3)))
      s4 s5 1 := .load (Nat.zero_lt_succ _)
  have hs6 : ExecBounded w (input.length + 1)
      (capMixedCode 0 w (.op (.alu (B := popcountFamily.toBasis .standard none none)
        (Sum.inl (StandardOp.bin .add)) 0 ![0, 4])))
      s5 { regs := ![input.length + 1, 1, 0, 0, 1, 0], mem := s0.mem } 1 := by
    have heq : s5.set 0 (input.length + 1) =
        { regs := ![input.length + 1, 1, 0, 0, 1, 0], mem := s0.mem } := by
      refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
    rw [← heq]
    refine .alu (v := input.length + 1) ?_ hfit_len
    dsimp only [MixedOpFamily.toBasis, extendBitOps]
    exact congrArg (fun z => some (z + 1)) (Data.init_mem_zero (r := 6) input)
  obtain ⟨b3', b5', hloop⟩ := arrayPopcountCode_loop hif hfit_len hfit_sum 0 0 0 0
    (Nat.zero_le _) rfl
  exact ⟨_, (((mkConst (s := s0) 1 h1f).seq ((mkConst (s := s1) 4 h1f).seq
    ((mkConst (s := s2) 2 (fits_zero w)).seq ((mkConst (s := s3) 3 (fits_zero w)).seq
      (hs5.seq (hs6.seq hloop)))))).mono (by omega)), rfl⟩

private def arrayPopcountParamsCode : Code .standard 10 :=
  .seq (.op (.const 6 0))
    (.seq (.op (.alu .width 7 Fin.elim0))
      (.seq (.op (.const 9 0))
        (.seq (.op (.load 8 9))
          (.seq (.op (.const 9 1))
            (.op (Op.bin .add 8 8 9))))))

private theorem arrayPopcountParams_execBounded {rAux w : ℕ} {input : List ℕ} (hw : 1 ≤ w)
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1)) :
    ∃ d : Data (6 + (4 + rAux)),
      ExecBounded w (input.length + 1)
        (.seq (arrayPopcountParamsCode.rename (liftParamsReg 6 rAux))
          (.op (.alu .width ⟨9, by omega⟩ Fin.elim0)))
        (.init input) d 7 ∧
      d.Bounded w ∧
      (∀ i : Fin 6, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
      d.regs ⟨6, by omega⟩ = 0 ∧ d.regs ⟨7, by omega⟩ = w ∧
      d.regs ⟨8, by omega⟩ = input.length + 1 ∧ d.regs ⟨9, by omega⟩ = w ∧
      (∀ addr < input.length + 1, d.mem addr = (Data.init input : Data 6).mem addr) ∧
      (∀ addr, input.length + 1 ≤ addr → d.mem addr = 0) := by
  have h1f : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  let s0 : Data 10 := .init input
  let s1 := s0.set 6 0
  let s2 := s1.set 7 w
  let s3 := s2.set 9 0
  let s4 := s3.set 8 (s3.mem (s3.regs 9))
  let s5 := s4.set 9 1
  let y0 := s5.set 8 (input.length + 1)
  have hs1 : ExecBounded (r := 10) w (input.length + 1) (.op (.const (B := .standard) 6 0))
      s0 s1 1 := .const (fits_zero w)
  have hs2 : ExecBounded (r := 10) w (input.length + 1)
      (.op (.alu (B := .standard) .width 7 Fin.elim0)) s1 s2 1 :=
    .alu (v := w) rfl Nat.lt_two_pow_self
  have hs3 : ExecBounded (r := 10) w (input.length + 1) (.op (.const (B := .standard) 9 0))
      s2 s3 1 := .const (fits_zero w)
  have hs4 : ExecBounded (r := 10) w (input.length + 1) (.op (.load (B := .standard) 8 9))
      s3 s4 1 := .load (Nat.zero_lt_succ _)
  have hs5 : ExecBounded (r := 10) w (input.length + 1) (.op (.const (B := .standard) 9 1))
      s4 s5 1 := .const h1f
  have hs6 : ExecBounded (r := 10) w (input.length + 1) (.op (Op.bin (r := 10) .add 8 8 9))
      s5 y0 1 :=
    .alu (v := input.length + 1)
      (congrArg (fun z => some (z + 1)) (Data.init_mem_zero (r := 10) input)) hfit_len
  have hp : ExecBounded w (input.length + 1) arrayPopcountParamsCode s0 y0 6 :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
  have hinj : Function.Injective (liftParamsReg 6 rAux) := Fin.castLE_injective (by omega)
  have hcom : ((Data.init input : Data (6 + (4 + rAux))).comap (liftParamsReg 6 rAux)) = s0 :=
    Data.ext (funext fun _ => rfl) rfl
  have hp' : ExecBounded w (input.length + 1)
      (arrayPopcountParamsCode.rename (liftParamsReg 6 rAux)) (.init input)
      (y0.extend (liftParamsReg 6 rAux) (.init input)) 6 := by
    simpa only [hcom] using hp.rename hinj
  let d := (y0.extend (liftParamsReg 6 rAux) (.init input)).set ⟨6 + 3, by omega⟩ w
  have hd : ExecBounded w (input.length + 1)
      (.seq (arrayPopcountParamsCode.rename (liftParamsReg 6 rAux))
        (.op (.alu .width ⟨9, by omega⟩ Fin.elim0))) (.init input) d 7 :=
    hp'.seq (.alu (v := w) rfl Nat.lt_two_pow_self)
  obtain ⟨hdbd, hdr, hdlc, hdlf, hdm, hdw, hdmem⟩ :=
    liftParamsReg_width_post (r := 6) (rAux := rAux) (w := w) (Lc := 0) (Lf := w)
      (M := input.length + 1) (hp'.bounded (Data.Bounded.init hif)) rfl
      (fun i => by fin_cases i <;> rfl) rfl rfl rfl
  exact ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, fun _ _ => by rw [hdmem],
    fun addr haddr => hdmem ▸ Data.init_mem_of_length_lt (r := 6) (by omega)⟩

private theorem arrayPopcount_fits_extra {Cw C₀ n w ex : ℕ} (hw3 : 3 ≤ w)
    (hw_log : w ≤ logWidth Cw (n + 1))
    (hw_large : Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) + 1 ≤ w)
    (hfit_sum : Fits w (n * w))
    (hbd : (ex : ℝ) ≤ (C₀ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :
    Fits w (n + 1 + ex) := by
  have hCw : 0 < Cw := by
    rcases Cw with _ | c
    · simp only [logWidth, Nat.zero_mul] at hw_log
      omega
    · exact Nat.succ_pos _
  have hlog : Nat.log 2 (max (2 * C₀ ^ 2) 2) < Nat.log 2 (n + 1) := by
    have h1 : Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) < Cw * (Nat.log 2 (n + 1) + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (hw_large.trans hw_log)
    exact Nat.lt_sub_iff_add_lt.mpr (Nat.lt_of_mul_lt_mul_left h1)
  have hmax : max (2 * C₀ ^ 2) 2 < n + 1 := by
    by_contra hle
    exact absurd (Nat.log_mono_right (not_lt.mp hle)) (not_le_of_gt hlog)
  have he2 : (ex : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hsq_half : ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
        ((n + 1 : ℕ) : ℝ) :=
      (Real.rpow_add (by positivity : (0 : ℝ) < (n + 1 : ℕ)) _ _).symm.trans (by norm_num)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 2).trans ?_
    rw [mul_pow, sq (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)), hsq_half]
    exact_mod_cast (by nlinarith [le_max_left (2 * C₀ ^ 2) 2, le_max_right (2 * C₀ ^ 2) 2] :
      C₀ ^ 2 * (n + 1) ≤ n ^ 2)
  have he_le : ex ≤ n := by exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp he2
  exact (by nlinarith [le_max_right (2 * C₀ ^ 2) 2] : n + 1 + ex ≤ n * w).trans_lt hfit_sum

/-- Live end-to-end standard Word-RAM realization of array popcount (`n = input.length`)
within `n + 1 + extra w` space (`extra w ≤ C * (max M 1) ^ δ` when `w ≤ logWidth Cw M`) and
`C * (n + 1)` instructions (`ExecBounded` and `Executes`), where `wMin`, `C`, and `extra`
depend on `Cw` and `δ`. Admissible executions require `w ≤ logWidth Cw (n + 1)`, the
threshold `wMin ≤ w`, fitting input words (`InputFits w input`), and `Fits w (n * w)`
(`n * w < 2 ^ w`), discharging table addressability `Fits w (n + 1 + extra w)` internally.
Non-vacuous `Cw` choices for the execution clause require `2 ≤ Cw`: for `Cw ≤ 1`,
`3 ≤ wMin ≤ w` and `w ≤ logWidth Cw (n + 1)` force `3 ≤ n` and
`2 ^ w ≤ 2 * n + 2 < 3 * n ≤ n * w`, contradicting `Fits w (n * w)` (the `Cw = 2` regime is
witnessed inline). -/
theorem arrayPopcount_standard (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rTot wMin C : ℕ) (extra : ℕ → ℕ) (out : Fin rTot) (code : Code .standard rTot),
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ (input : List ℕ) (w : ℕ),
        w ≤ logWidth Cw (input.length + 1) → wMin ≤ w →
        InputFits w input → Fits w (input.length * w) →
        ∃ y, ExecBounded w (input.length + 1 + extra w) code (.init input) y
            (C * (input.length + 1)) ∧
          y.regs out = (input.map fun v => v.bitIndices.length).sum ∧
          ∃ n ≤ C * (input.length + 1),
            Executes w (code.program out) (.init input)
              ((input.map fun v => v.bitIndices.length).sum) n := by
  have hff : ∀ j : Fin popcountFamily.qFriendly, FullWordFriendly (popcountFamily.friendly j) :=
    Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly
  let δ' : ℝ := min δ (1 / 2)
  obtain ⟨rAux, wMin₀, C₀, extra, compiled, _, hbd_ext, hrun⟩ :=
    elimFriendly_fullWord_of_space_le_time popcountFamily hff arrayPopcountCode Cw (δ := δ')
      (lt_min hδ (by norm_num))
  let out : Fin (6 + (4 + rAux)) := Fin.castAdd (4 + rAux) 2
  let fullCode : Code .standard (6 + (4 + rAux)) :=
    .seq (.seq (arrayPopcountParamsCode.rename (liftParamsReg 6 rAux))
        (.op (.alu .width ⟨9, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨6 + (4 + rAux),
    max 3 (max wMin₀ (Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) + 1)),
    9 * C₀ + 8, extra, out, fullCode, ?_, ?_⟩
  · intro w M hw_log
    have hM1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ max M 1)
    exact (hbd_ext hw_log).trans (mul_le_mul
      (by exact_mod_cast (by omega : C₀ ≤ 9 * C₀ + 8))
      (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left _ _))
      (by positivity) (by positivity))
  · intro input w hw_log hw_min hif hfit_sum
    have hw3 : 3 ≤ w := (le_max_left _ _).trans hw_min
    have hwm : wMin₀ ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw_min)
    have hw_large := (le_max_right _ _).trans ((le_max_right _ _).trans hw_min)
    have hbd_half : ((extra w : ℕ) : ℝ) ≤
        (C₀ : ℝ) * ((input.length + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ ((input.length + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 input.length
      have hmax_eq : max ((input.length + 1 : ℕ) : ℝ) 1 = ((input.length + 1 : ℕ) : ℝ) :=
        max_eq_left hm1
      have hstep : (C₀ : ℝ) * max ((input.length + 1 : ℕ) : ℝ) 1 ^ δ' ≤
          (C₀ : ℝ) * ((input.length + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hmax_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)) (Nat.cast_nonneg _)
      exact (hbd_ext hw_log).trans hstep
    have hfit_ext : Fits w (input.length + 1 + extra w) :=
      arrayPopcount_fits_extra hw3 hw_log hw_large hfit_sum hbd_half
    have hfit_len : Fits w (input.length + 1) := (Nat.le_add_right _ _).trans_lt hfit_ext
    obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge⟩ :=
      arrayPopcountParams_execBounded (rAux := rAux) (by omega) hif hfit_len
    obtain ⟨y, hy, hy2⟩ := arrayPopcountCode_execBounded (by omega) hif hfit_len hfit_sum
    obtain ⟨y', hy', hy'r, _⟩ := hrun hw_log hwm (by omega) hfit_ext
      hdbd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy
    obtain ⟨n, hn, hex⟩ := (hd.mono_bound (Nat.le_add_right _ _)).seq hy'
    have hn_bound : 7 + C₀ * (7 * input.length + 8 + 1) + 1 ≤ (9 * C₀ + 8) * (input.length + 1) :=
      by nlinarith
    have hout : y'.regs out = (input.map fun v => v.bitIndices.length).sum := by rw [hy'r, hy2]
    exact ⟨y', ⟨n, by omega, hex⟩, hout, n + 1, by omega, hout ▸ hex.executes out⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def acTestInitData (rAux w M Lf : ℕ) : Data (2 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 5 else if i.val = 1 then Lf else if i.val = 2 then 0
    else if i.val = 3 then Lf else if i.val = 4 then M else if i.val = 5 then w else 0
  mem a := if a = 0 then 7 else 0

private theorem acTestInit_ok {rAux w Lf : ℕ} (hw : 4 ≤ w) (hLf : Lf ≤ w) :
    let M := 2 ^ (w - 1)
    w ≤ logWidth 1 M ∧ 2 ^ w = M + M ∧ (acTestInitData rAux w M Lf).Bounded w ∧
      ∀ a, M ≤ a → (if a = 0 then 7 else 0) = 0 := by
  intro M
  have h16 : ∀ n < 16, Fits w n := fun n hn => hn.trans_le (Nat.pow_le_pow_right two_pos hw)
  have hM : M < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  refine ⟨by simp only [M, logWidth, Nat.log_pow Nat.one_lt_two, one_mul]
             omega,
    by rw [← two_mul, ← pow_succ']
       exact congrArg (2 ^ ·) (by omega),
    ⟨fun _ => by
      dsimp only [acTestInitData]
      split_ifs <;> first
        | exact Nat.lt_two_pow_self
        | exact hLf.trans_lt Nat.lt_two_pow_self
        | exact hM
        | exact h16 _ (by decide),
     fun _ => by
      dsimp only [acTestInitData]
      split_ifs <;> exact h16 _ (by decide)⟩,
    fun _ ha => ite_eq_right_iff.mpr fun h0 =>
      absurd (h0 ▸ ha) (Nat.not_le_of_gt (Nat.two_pow_pos (w - 1)))⟩

private example :
    (0 : ℕ).bitIndices.length = 0 ∧ (13 : ℕ).bitIndices.length = 3 ∧
      (255 : ℕ).bitIndices.length = 8 ∧
      popcountBitOp 4 ⟨13, by decide⟩ = (13 : ℕ).bitIndices.length ∧
      popcountBitOp 4 ⟨13, by decide⟩ ≤ 4 ∧
      (1 : ℝ) + (2 : ℝ) ^ ((min (1 / 2 : ℝ) 1 / (max 2 1 : ℕ)) * (4 : ℝ)) ≤
        3 * (max 4 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ∃ (rAux : ℕ) (compiled : Code .standard (2 + (4 + rAux))), ¬compiled.ReadsWidth :=
  ⟨by decide, by decide, by decide, rfl, popcountBitOp_le 4 ⟨13, by decide⟩,
    two_pow_logWidth_rpow_le (L := 4) (Cw := 2) (M := 4) (δ := 1 / 2) (by norm_num) (by decide),
    match elimFriendly_fullWord_of_logTime popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly)
      (.op (.alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0])) 1 1 (by norm_num : (0 : ℝ) < 1 / 2) with
    | ⟨rAux, _, _, _, compiled, hnw, _, _⟩ => ⟨rAux, compiled, hnw id⟩⟩

private example :
    ∃ (rAux aMax wMin K C : ℕ) (extra build : ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 4 wMin) (max (aMax * 3) (extra 3 + 2))
      let M := 2 ^ (w - 1)
      let d := acTestInitData rAux w M 3
      ((extra 3 : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ((build 3 : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ∃ y', ExecBounded w (M + extra 3) compiled d y' (K * 1 + build 3) ∧
        y'.regs (Fin.castAdd (4 + rAux) 0) = 2 ∧ y'.mem 0 = 7 ∧ y' ≠ d := by
  let c : Code (popcountFamily.toBasis .standard none none) 2 :=
    .op (.alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0])
  obtain ⟨rAux, aMax, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimFriendly_space_execBounded popcountFamily c 1 (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 4 wMin) (max (aMax * 3) (extra 3 + 2))
  let M := 2 ^ (w - 1)
  have hw4 : 4 ≤ w := (le_max_left 4 wMin).trans (le_max_left _ _)
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos hw4)
  obtain ⟨hw_log, hpow, hdb, hge0⟩ := acTestInit_ok (rAux := rAux) (Lf := 3) hw4 (by omega)
  have hw_pow : w - 1 < M := Nat.lt_two_pow_self
  let x : Data 2 := ⟨![5, 3], fun a => if a = 0 then 7 else 0⟩
  have hargs : x.regs ∘ ![1, 0] = ![3, 5] := funext fun i => by fin_cases i <;> rfl
  have hex : ExecBounded w M (capMixedCode 0 3 c) x (x.set 0 2) 1 :=
    .alu (by
      simp only [popcountFamily, MixedOpFamily.toBasis, extendBitOps, hargs]
      decide) (hlt16 2 (by decide))
  obtain ⟨he, hb⟩ := hbd (L := 3) (M := M) ((by omega : 3 ≤ w).trans hw_log)
  obtain ⟨y', hy', hyr, hym⟩ := hrun
    (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right 4 wMin).trans (le_max_left _ _)))
    (show M + extra 3 < 2 ^ w by omega) hdb (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl
    (fun _ _ => rfl) hge0 hex
  exact ⟨rAux, aMax, wMin, K, C, extra, build, compiled, hnw id, he, hb, y', hy', hyr 0,
    hym 0 (by omega), fun heq => absurd ((hyr 0).symm.trans (congrArg
      (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 0)) heq)) (by decide : (2 : ℕ) ≠ 5)⟩

private example :
    ∃ (rTot C w m : ℕ) (extra : ℕ → ℕ) (out : Fin rTot) (code : Code .standard rTot),
      0 < m ∧ ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ∧
      (∃ y, ExecBounded w (m + 1 + extra w) code (.init (List.replicate m 5)) y (C * (m + 1)) ∧
        y.regs out = 2 * m) ∧
      ∃ n ≤ C * (m + 1), Executes w (code.program out) (.init (List.replicate m 5)) (2 * m) n := by
  obtain ⟨rTot, wMin, C, extra, out, code, hbd, hrun⟩ :=
    arrayPopcount_standard 2 (δ := 1 / 2) (by norm_num)
  let k := max 3 wMin
  let w := 2 * k
  let m := 2 ^ k
  have hk3 : 3 ≤ k := le_max_left 3 wMin
  have h2k : ∀ t, 3 ≤ t → 2 * t < 2 ^ t := fun t ht => by
    induction t with
    | zero => omega
    | succ n ih =>
      rcases le_or_gt 3 n with hn | hn
      · have := ih hn
        rw [pow_succ']
        omega
      · have : n = 2 := by omega
        subst this
        decide
  have hlog : w ≤ logWidth 2 (m + 1) := by
    have hk_log : k ≤ Nat.log 2 (m + 1) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.succ_ne_zero m)).mpr (Nat.le_succ m)
    dsimp only [logWidth, w]
    omega
  have hw_m : wMin ≤ w := (le_max_right 3 wMin).trans (by omega)
  have hfit_sum : Fits w (m * w) := by
    refine (Nat.mul_lt_mul_of_pos_left (h2k k hk3) (Nat.two_pow_pos k)).trans_eq ?_
    dsimp only [m, w]
    rw [← pow_add, ← two_mul]
  have hmw : Fits w m := by
    dsimp only [m, w]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hif : InputFits w (List.replicate m 5) := by
    refine ⟨by simpa only [List.length_replicate] using hmw, fun v hv => ?_⟩
    rw [(List.mem_replicate.mp hv).2]
    dsimp only [w]
    exact (by decide : 5 < 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have he : ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hmax_eq : max ((m + 1 : ℕ) : ℝ) 1 = ((m + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.le_add_left 1 m)
    exact (hbd hlog).trans_eq (by rw [hmax_eq])
  have hsum : ((List.replicate m 5).map fun v => v.bitIndices.length).sum = 2 * m := by
    rw [List.map_replicate, (by decide : (5 : ℕ).bitIndices.length = 2), List.sum_replicate,
      smul_eq_mul, mul_comm]
  obtain ⟨y, hy, hyr, n, hn, hex⟩ := hrun (List.replicate m 5) w
    (by simpa only [List.length_replicate] using hlog) hw_m hif
    (by simpa only [List.length_replicate] using hfit_sum)
  exact ⟨rTot, C, w, m, extra, out, code, Nat.two_pow_pos k, he,
    ⟨y, by simpa only [List.length_replicate] using hy, hyr.trans hsum⟩,
    n, by simpa only [List.length_replicate] using hn, hsum ▸ hex⟩

private example :
    ∃ (rAux wMin K C : ℕ) (build : ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 6 wMin) (2 * C + 1)
      let M := 2 ^ (w - 1)
      let x : Data 2 := ⟨![5, w], fun a => if a = 0 then 7 else 0⟩
      ∃ μ', ExecCodeDist w compiled (acTestInitData rAux w M w) μ' (K * 1 + build w) ∧
        μ'.map (projMixed M) = PMF.pure (x.set 0 2) ∧ (x.set 0 2).mem 0 = 7 ∧
        (x.set 0 2).regs 0 ≠ x.regs 0 := by
  let op0 : Op (popcountFamily.toBasis .standard none none) 2 :=
    .alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0]
  obtain ⟨rAux, wMin, K, C, extra, build, compiled, hnw2, hbd, hrun⟩ :=
    elimFriendly_fullWord_execCodeDist popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) (.op op0) 1
      (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 6 wMin) (2 * C + 1)
  let M := 2 ^ (w - 1)
  let x : Data 2 := ⟨![5, w], fun a => if a = 0 then 7 else 0⟩
  have h6 : 6 ≤ w := (le_max_left 6 wMin).trans (le_max_left _ _)
  have h01 : ∀ n < 16, Fits w n := fun n hn =>
    hn.trans_le (Nat.pow_le_pow_right two_pos (by omega : 4 ≤ w))
  obtain ⟨hw_log, h2M, hdb, hge0⟩ := acTestInit_ok (rAux := rAux) (Lf := w) (by omega) le_rfl
  obtain ⟨he, _⟩ := hbd hw_log
  have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M :=
    (Real.rpow_add (by positivity : (0 : ℝ) < M) _ _).symm.trans (by norm_num)
  have hcm : C ^ 2 < M := (Nat.pow_lt_pow_left Nat.lt_two_pow_self two_ne_zero).trans_le
    (pow_mul 2 C 2 ▸ Nat.pow_le_pow_right two_pos (by omega))
  have hrp : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hex_lt : extra w < M := Nat.cast_lt.mp <| he.trans_lt <| by
    rw [max_eq_left (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ M))]
    nlinarith [show (C : ℝ) ^ 2 < M by exact_mod_cast hcm]
  obtain ⟨μ', hμ', hmap⟩ := hrun (fun z => z.regs 0 < w + 1 ∧ z.regs 1 < w + 1) (M := M) (x := x)
    (d := acTestInitData rAux w M w) (μ := PMF.pure (x.set 0 2)) (T := 1)
    ((le_max_right 6 wMin).trans (le_max_left _ _))
    (show M + extra w < 2 ^ w by omega) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge0 hge0
    ⟨show 5 < w + 1 by omega, show w < w + 1 by omega⟩
    (fun z dst src v ⟨h0, h1⟩ hv =>
      have hv' : v < w + 1 := hv.trans_lt (by fin_cases src <;> assumption)
      have hg (i : Fin 2) (hi : z.regs i < w + 1) : (z.set dst v).regs i < w + 1 := by
        by_cases h : i = dst
        · simpa only [h, Data.set_regs, Function.update_self] using hv'
        · simpa only [Data.set_regs, Function.update_of_ne h] using hi
      ⟨hg 0 h0, hg 1 h1⟩)
    (· = .alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0]) rfl
    (by
      rintro _ rfl z y ⟨_, hz1⟩ ho
      rcases Option.bind_eq_some_iff.mp ho with ⟨v, hv, hp⟩
      dsimp only [popcountFamily, MixedOpFamily.toBasis, extendBitOps, Data.put] at hv hp
      split_ifs at hv
      split_ifs at hp
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := ⟨Option.some.inj hv, Option.some.inj hp⟩
      exact ⟨trivial, by rw [Data.set_regs, Function.update_self]
                         exact Nat.lt_of_le_of_lt (popcountBitOp_le _ _) hz1,
        by simpa only [Data.set_regs, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
          using hz1⟩)
    (by
      simpa only [Nat.cast_one] using (ExecCodeDist.of_execWithin (exec_popcountFamily_alu
        (w := w) (M := M) (d := x) (v := 5) 0 1 0 rfl rfl (h01 5 (by decide))
        (h01 2 (by decide))).toExecWithin :
        ExecCodeDist w (capMixedCode 0 w (.op op0)) x (PMF.pure (x.set 0 2)) ((1 : ℕ) : ℝ≥0∞)))
  exact ⟨rAux, wMin, K, C, build, compiled, hnw2 id, μ', hμ', hmap, rfl,
    show (2 : ℕ) ≠ 5 by decide⟩

end Cslib.WordRAM.FourRussians
