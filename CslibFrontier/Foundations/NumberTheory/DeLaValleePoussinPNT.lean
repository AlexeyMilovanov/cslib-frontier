/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
public import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion
public import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.PerronContour
public import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.QuantitativePNT

/-!
# Power-Log Zero-Free Region and Stretched-Exponential PNT (Step toward de la Vallée Poussin)

Umbrella module re-exporting the self-contained elementary analytic proof of a power-log zero-free
region `σ ≥ 1 - c / (log |t|) ^ 9` and the corresponding stretched-exponential Prime Number Theorem
error term `O(x * exp(-c * (log x) ^ (1 / 10)))` (an intermediate step toward the classical
`1 - c / log |t|` zero-free region and `O(x * exp(-c * √(log x)))` de la Vallée Poussin error
bound; #13863):

* `CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin`: first-order
  Euler–Maclaurin continuation for `riemannZeta` and `deriv riemannZeta` on `{s | 0 < s.re}`,
  together with explicit polynomial-in-`log` strip bounds and the real-axis pole bound.
* `CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion`: the 3-4-1
  trigonometric inequality, the `(log |t|) ^ (-9)` zero-free strip, and polynomial-in-`log` bounds
  on `-ζ'/ζ` and `-ζ₁'/ζ₁` (`ZetaOneLogDerivBound`).
* `CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.PerronContour`: the smoothed
  Chebyshev function `chebyshevPsi1`, its exact Perron/Mellin vertical-integral representation, and
  the Cauchy rectangle contour shift yielding the stretched-exponential error term for `ψ₁`.
* `CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.QuantitativePNT`: monotone
  unsmoothing from `ψ₁` to `Chebyshev.psi` and `Chebyshev.theta`, and arbitrary
  inverse-power-of-log error bounds `O(x / (log x) ^ k)` for every `k : ℕ`.

## Implementation notes

Every declaration lives in `Cslib.NumberTheory.DeLaValleePoussinPNT` so importing this umbrella
re-exports the complete public surface. The classical `1 - c / log |t|` zero-free region and
`O(x * exp(-c * √(log x)))` error bound remain open (#13863).
-/
