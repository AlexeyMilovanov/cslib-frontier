/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Tables

/-!
# Subclasses specified by finite distance tables

For Theorem 6.1 of [OpenAI2026HamiltonianPermanent], a closed condition on finite tables
which is invariant under positive rescaling determines a Hadamard subclass. In particular,
we may require every finite distance table to be power-realizable in the original class.
-/

public section

open Filter Topology

namespace Cslib.CAT0.HadamardClass

/-- A closed condition on distance tables holds in the ultralimit when it holds on all
placements at almost every index. -/
theorem table_mem_of_ultralimit {I A : Type*} (ω : Ultrafilter I) {X : I → Type*}
    [∀ k, MetricSpace (X k)] (o : ∀ k, X k) {P : Set (A → A → ℝ)} (hc : IsClosed P)
    (hX : ∀ᶠ k in (ω : Filter I), ∀ g : A → X k, (fun i j => dist (g i) (g j)) ∈ P)
    (f : A → Ultralimit ω o) : (fun i j => dist (f i) (f j)) ∈ P := by
  choose s h using fun i => Ultralimit.mk_surjective (f i)
  apply hc.mem_of_tendsto (f := fun k i j => dist ((s i).val k) ((s j).val k)) (b := ω)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
      simpa only [← h] using Ultralimit.tendsto_dist_mk (s i) (s j)
  · exact hX.mono fun _ hk => hk _

/-- Restrict a class to the members whose finite tuples all have tables in the given sets.
Closedness of the sets preserves the condition on taking pointed ultralimits. -/
@[expose] def restrictTables (M : HadamardClass) (P : ∀ n : ℕ, Set (Fin n → Fin n → ℝ))
    (hc : ∀ n, IsClosed (P n))
    (hs : ∀ n d, d ∈ P n → ∀ c : ℝ, 0 < c → (fun i j => c * d i j) ∈ P n) : HadamardClass where
  Mem Y := M.Mem Y ∧ ∀ n (f : Fin n → Y), (fun i j => dist (f i) (f j)) ∈ P n
  cat0 Y _ hY := M.cat0 Y hY.1
  rescale Y _ c _ hY := ⟨M.rescale Y c hY.1, fun n f =>
    hs n _ (hY.2 n fun i => (f i).val) c Fact.out⟩
  convex Y _ S hY hS hmid := ⟨M.convex Y S hY.1 hS hmid, fun n f => hY.2 n fun i => (f i).val⟩
  ultralimit X _ o hX := ⟨M.ultralimit X o (fun k => (hX k).1), fun n =>
    table_mem_of_ultralimit _ o (hc n) (Eventually.of_forall fun k => (hX k).2 n)⟩

/-- On a finite alphabet, power-realizable tables form a closed set. -/
theorem isClosed_powerRealizable (M : HadamardClass) {A : Type*} [Finite A] :
    IsClosed {d : A → A → ℝ | M.PowerRealizable d} := by
  apply IsSeqClosed.isClosed
  intro ds d hs ht
  exact powerRealizable_of_tendsto hs fun i j =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j

/-- The subclass of spaces whose finite tables are power-realizable in the ambient class. -/
@[expose] def powerSubclass (M : HadamardClass) : HadamardClass :=
  M.restrictTables (fun n => {d : Fin n → Fin n → ℝ | M.PowerRealizable d})
    (fun _ => M.isClosed_powerRealizable) (fun _ _ hd _ hc => PowerRealizable.smul hd hc)

/-- Every finite table realized in the power-realizable subclass is power-realizable
in the original class. -/
theorem powerRealizable_of_allowed_powerSubclass {M : HadamardClass} {A : Type*} [Finite A]
    {d : A → A → ℝ} (h : M.powerSubclass.Allowed d) : M.PowerRealizable d := by
  classical
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  obtain ⟨Y, _, f, hY, hf⟩ := h
  have hp := (hY.2 _ (f ∘ e.symm)).comp e
  simpa [Function.comp_def, hf] using hp

end Cslib.CAT0.HadamardClass
