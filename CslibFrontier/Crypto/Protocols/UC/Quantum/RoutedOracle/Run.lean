/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Theorem
import CslibFrontier.Probability.PMF.Expect

/-!
# Exact output laws for the routed typed oracle

The caller may start with quantum advice entangled with a finite reference. The oracle's own
wires start at zero. Uniformly sampling a typed table and running the compressed database give
the same distribution, including after adaptive queries and classical reads.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Cslib.Crypto.Protocols.UC.Quantum.OracleLayout Matrix Finset

open Cslib.Quantum.TableRegister

open scoped Kronecker NNReal ENNReal

variable {X : Type} [Fintype X] {n : ℕ} {WZ : Type} [Wires WZ]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

variable [DecidableEq X] {A : X → Type} [∀ x, Fintype (A x)]
  [∀ x, Nonempty (A x)] [∀ x, DecidableEq (A x)] {a : ℕ} {β : Type}
  (addr : (Fin a → Bool) → Option X) (enc : (x : X) → A x ↪ (Fin n → Bool))

private theorem run_eq_pure [Finite β]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    {ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)} (hψ : ‖ψ‖ = 1) :
    (CompressedRO A addr enc).run Z (pureDeviceState ψ hψ) =
      (TableRO A addr enc).run Z (pureDeviceState ψ hψ) := by
  classical
  let := Fintype.ofFinite β
  let ψ₀ := zeroExtVec (Wires.card Empty) ψ
  have h₀ : ‖ψ₀‖ = 1 := (norm_zeroExtVec _ ψ).trans hψ
  have h₁ := (norm_zeroExtVec (Wires.card (ROWires X n)) ψ).trans hψ
  rw [QMachine.run_of_init_pure _ Z _ () rfl, QMachine.run_eq_bind,
    zeroExtend_pureDeviceState, zeroExtend_pureDeviceState]
  ext b
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  change _ = (((ProbComp.uniform (Table A)).eval.bind _) b).toReal
  rw [ProbComp.eval_uniform, Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply,
    Fintype.expect_eq_sum_div_card, ← inv_mul_eq_div]
  let score (v : β) : ℝ := if v = b then 1 else 0
  have h := runFrom_pathMass_eq_histMass addr enc Z (PurifiedOracle.allPlus ψ₀) score
  rw [pathMass_allPlus_eq_expect (V := WZ ⊕ Empty) (Ref := Ref) (Val := A) _ ψ₀ h₀,
    DBLayout.typedBridge_allPlus,
    embedVec_devEmb_zeroExtVec roLayout,
    histMass_eq_sum_runWith (V := WZ ⊕ ROWires X n) _ _ h₁] at h
  simpa only [score, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h.symm

/-- The compressed and uniform-table oracles have the same output law from any mixed input. -/
private theorem run_eq_finite [Finite β]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (CompressedRO A addr enc).run Z ρ = (TableRO A addr enc).run Z ρ := by
  obtain ⟨p, φ, hφ, hρ⟩ := QMachine.run_eq_bind_pure ρ
  rw [hρ (CompressedRO A addr enc), hρ (TableRO A addr enc)]
  exact congrArg p.bind (funext fun i => run_eq_pure addr enc _ (hφ i))

/-- The two oracle machines agree for every adaptive caller, with arbitrary outputs and an
arbitrary joint input state on the caller and its reference. -/
theorem run_compressed_eq_table
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (CompressedRO A addr enc).run Z ρ = (TableRO A addr enc).run Z ρ :=
  QMachine.run_eq_of_bool _ _ ρ (fun B => run_eq_finite addr enc B ρ) Z

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

/-! ## A masked coherent query followed by a classical read -/

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.Probe

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle Cslib.Quantum.CompressedOracle

/-- Decode the one-bit address. -/
private def addr (c : Fin 1 → Bool) : Option Bool := some (c 0)

/-- Encode each Boolean table entry in one bit. -/
private def enc (_ : Bool) : Bool ↪ (Fin 1 → Bool) :=
  ⟨fun v _ => v, fun _ _ h => congrFun h 0⟩

/-- Both addresses carry a Boolean value. -/
private abbrev Values (_ : Bool) := Bool

/-- A query borrows the two wires for the address and answer. -/
private abbrev Ports := QPorts (Fin 2) (Port.Lend (X := Bool) 1 1) (Port.Reply Values)

/-- The answer wire of the caller. -/
private def response : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Compare the answer wire of a coherent query with a classical read at one. -/
private noncomputable def probe : ProbOracleComp Ports Bool := do
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inr ⟨.query (!·), Function.Embedding.refl _⟩)
  let x ← ProbOracleComp.query (spec := Ports)
    (.inl ⟨1, response, .measure⟩)
  let a ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  return x 0 == a

/-- The masked query preserves the address and adds the entry at one on the active branch. -/
private def answer (T : Bool → Bool) (c : Fin 1 → Bool) : Fin 1 → Bool :=
  fun _ => c 0 && T true

private theorem tableResponse (T : Bool → Bool) :
    ((TableRO Values addr enc).host (Fin 2)).runFrom probe T = (do
      let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 2 ⊕ Empty))
        (.inl ⟨2, Function.Embedding.inl, .unitary (xorGate (answer T))⟩)
      let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 2 ⊕ Empty))
        (.inl ⟨1, response.trans Function.Embedding.inl, .measure⟩)
      return (x 0 == T true, T)) := by
  have h : typedTableAnswer enc (routedAddr addr (!·)) T = answer T := by
    funext c j
    rw [typedTableAnswer_routedAddr]
    change _ = (c 0 && T true)
    cases hc : c 0 <;> simp [addr, hc]
    rfl
  rw [← h]
  rfl

/- From address one and answer zero, the measured answer agrees with the read with certainty. -/
private example :
    (CompressedRO Values addr enc).run probe (basis ![true, false]) = PMF.pure true := by
  rw [run_compressed_eq_table, QMachine.run_eq_bind]
  suffices ∀ T : Bool → Bool, (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ Empty))
      (Prod.fst <$> ((TableRO Values addr enc).host (Fin 2)).runFrom probe T)
      (zeroExtend (basis ![true, false]) (Wires.card Empty))).map Prod.fst = PMF.pure true by
    simp_rw [this]
    simp
  intro T
  rw [tableResponse, zeroExtend_basis]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  let w := Function.Embedding.inl.trans (Wires.equiv (W := Fin 2 ⊕ Empty)).toEmbedding
  have gate : (basis (zeroIndex 0 ![true, false])).evolve (place w (xorGate (answer T))) =
      basis ![true, T true] := by
    have hg : xorGate (answer T) = Gate.ofPerm (xorPerm (answer T)) := by
      apply Subtype.ext
      ext y z
      exact (xorGate_apply _ _ _).trans (Gate.ofPerm_apply _ _ _).symm
    rw [hg]
    apply evolve_basis_ofPerm w (xorPerm (answer T))
    · intro i
      rw [xorPerm_apply]
      fin_cases i
      · rfl
      · change T true = false + (true && T true)
        cases T true <;> rfl
    · intro j hj
      fin_cases j
      · exact (hj ⟨0, rfl⟩).elim
      · exact (hj ⟨1, rfl⟩).elim
  erw [gate, measure_basis]
  simp only [PMF.pure_bind, PMF.pure_map]
  change PMF.pure (T true == T true) = _
  simp

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.Probe
