/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.CosystolicExpansion

/-!
# Local-to-global non-abelian 1-cosystolic and 1-coboundary expansion

Umbrella module re-exporting the local-to-global non-abelian `1`-cosystolic and `1`-coboundary
expansion formalization on finite pure `d`-uniform weighted simplicial complexes (`d ≥ 4`):

* `CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.GreedyBianchi`:
  explicit constants (`cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`),
  local edge votes (`edgeVoteWeight`), slack local minimality (`IsLocallyMinimal`), Step 1
  slack greedy descent (`exists_locallyMinimal`), and Step 2 non-abelian Bianchi edge-link
  bounds (`bianchi_vote_eq`, `bad_triangle_of_unique_bad_edge`, `bianchi_edge_link_bound`).
* `CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.CosystolicExpansion`:
  Step 3 light-vertex amplification (`light_vertex_amplification`), Step 4 heavy-vertex mass
  suppression, and the main local-to-global `1`-cosystolic and `1`-coboundary expansion theorems
  (`exists_cocycle_close_of_local_coboundary_expansion`, `coboundaryDist_le_of_h1_trivial`).

## Main definitions

* `Cslib.HighDimExpander.cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`:
  explicit numerical constants `α = 1 / (4 × 10⁷)`, `C₀ = 4 / (3 α)`, `δ₀ = β₀ α / 80`, and
  `λ_cosys = min(10⁻¹¹, β₀ √α / (80 √3))`.
* `Cslib.HighDimExpander.WeightedPureComplex.edgeVoteWeight`: probability weight of the local
  edge vote `φ(u, z) * φ(z, w) = γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsLocallyMinimal`: slack local-optimality structure
  combining single-edge flip optimality (`edgeVoteWeight_le`) and heavy-vertex star decoding
  optimality (`star_decoding_gt`).

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.exists_locallyMinimal`: slack greedy descent produces
  a locally minimal `φ*` within distance `C₀ * (wt(δφ) - wt(δφ*))`.
* `Cslib.HighDimExpander.WeightedPureComplex.bianchi_edge_link_bound`: non-abelian Bianchi
  identity and edge-link expansion lower bound `p_bad + p_{B_v} ≥ (4/5)(1 - λ) ρ({v, u})`.
* `Cslib.HighDimExpander.WeightedPureComplex.light_vertex_amplification`: `ν_v ≥ (11/10) μ_v` for
  every light vertex (`μ_v < α`).
* `Cslib.HighDimExpander.WeightedPureComplex.exists_cocycle_close_of_local_coboundary_expansion`:
  the full small-defect non-abelian local-to-global `1`-cosystolic expansion theorem.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_le_of_h1_trivial`: specialization to
  `1`-coboundary expansion when `Z¹(X; Γ) = B¹(X; Γ)`.

## Implementation notes

Internal vertex-link counting and `T₀` double-counting infrastructure lives in
`CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.LinkCounting`, which is
imported privately by `CosystolicExpansion` so downstream clients see only the public
local-to-global API.
-/
