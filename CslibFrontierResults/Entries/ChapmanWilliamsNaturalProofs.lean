/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible

/-!
# Chapman–Williams natural-proof equivalence against one-sided and self-certifying solvers
-/

open Cslib.Circuits.Boolean in
register_result "chapman-williams-one-sided-natural-proofs" where
  title := "Nonuniform-AC⁰ natural properties useful against one-sided solvers characterize \
    P/poly lower bounds and NP ⊄ P/poly"
  topic := "meta-complexity"
  original := true
  sources := []
  theorems := [
    notMem_PPoly_iff_exists_isNatural_oneSidedPPoly,
    forall_eventually_lt_complexity_iff_exists_isNatural_oneSidedPPoly,
    exists_selfCertifying_SAT_solver,
    NP_not_subset_PPoly_iff_exists_isNatural_SAT,
    NP_not_subset_PPoly_iff_exists_isNatural_PPoly_SAT
  ]
  corollaries := [
    SAT_mem_PPolyOn_iff_image_mem_PPoly
  ]
  scope := "Library-original nonuniform variant of the one-sided natural-proof equivalence of \
    ChapmanWilliams2015, following their circuit-input game argument. It is not their Theorem \
    1.1, which asks for constructiveness in uniform AC⁰ with subpolynomial advice in the \
    truth-table length N = 2^n; here AC0 and PPoly are the nonuniform classes of \
    NaturalProof.lean, and the uniform statement remains open (#12200). Proves that A ∉ PPoly \
    holds iff a nonuniform AC⁰-natural property accepts every slice of A and is \
    infinitely-often useful (NaturalProof.IsUsefulInfinitelyOften) against \
    OneSidedPPoly A = {L ∈ PPoly | L ≤ A}, with an almost-everywhere companion using \
    NaturalProof.IsUseful. Via SAT.search and SAT.verifier, upgrades any L ∈ PPoly to a \
    self-certifying solver in OneSidedPPoly (encCNF '' SAT), yielding both nonuniform AC⁰-natural \
    and P/poly-natural equivalences for NP ⊄ P/poly, contrasting with Razborov–Rudich \
    (RazborovRudich1997)."
