/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Mapping replies of a quantum machine

A deterministic function on replies can act in the machine or in its caller. The resulting
executions agree. A port-cost bound for the caller also bounds the mapped caller.

## Main results

* `runFrom_mapReply` identifies the hosted programs from any classical state.
* `run_mapReply` gives equality of the closed runs from any caller and reference state.
* `isCostBounded_liftReply` preserves a bound for an arbitrary cost assigned to each port.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type} {E E' : ιE → Type}
  {WZ α : Type}

/-- The machine with its replies mapped: the same state, register and activations, each reply
`y` of the port `q` replaced by `f q y`. -/
abbrev QMachine.mapReply (M : QMachine O LI I LE E)
    (f : (q : ιE) → E q → E' q) : QMachine O LI I LE E' where
  State := M.State
  init := M.init
  handle q := fun s => (fun x => (f q x.1, x.2)) <$> (M.handle q).run s

namespace Extraction

/-- A call of the program, with the reply of a port call mapped by `f`. -/
@[expose] def replyMap (f : (q : ιE) → E q → E' q) :
    (q : QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)) → ProbOracleComp (QPorts WZ LE E) (QPorts WZ LE E' q)
  | .inl op => ProbOracleComp.query (spec := QPorts WZ LE E) (.inl op)
  | .inr ⟨q, e⟩ => f q <$> ProbOracleComp.query (spec := QPorts WZ LE E) (.inr ⟨q, e⟩)

/-- **The program whose port calls go through `f`**: a program for the replies `E'` run against
the replies `E`, each reply mapped by `f` before the program sees it. -/
@[expose] def liftReply (f : (q : ιE) → E q → E' q) (Z : ProbOracleComp (QPorts WZ LE E') α) :
    ProbOracleComp (QPorts WZ LE E) α :=
  ProbOracleComp.simulate (replyMap f) Z

/-- **Mapping the replies of the machine is mapping them in the program**, from every state. -/
theorem runFrom_mapReply (M : QMachine O LI I LE E) (f : (q : ιE) → E q → E' q)
    (Z : ProbOracleComp (QPorts WZ LE E') α) (s : M.State) :
    ((M.mapReply f).host WZ).runFrom Z s = (M.host WZ).runFrom (liftReply f Z) s := by
  have h := Machine.runFrom_simulate_left (M.host WZ) ((M.mapReply f).host WZ) id (replyMap f)
    (fun i => ProbOracleComp.query i) (fun q s => ?_) Z s
  · rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map] at h
    exact h.symm
  · rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
    rcases q with op | ⟨q, e⟩
    · rw [replyMap, Machine.runFrom_query]
      rfl
    · rw [replyMap, Machine.runFrom_map, Machine.runFrom_query]
      change _ = ProbOracleComp.simulate (wireMap (resolve e))
        ((fun x => (f q x.1, x.2)) <$> (M.handle q).run s)
      rw [ProbOracleComp.simulate_map]
      rfl

/-- Mapping replies in the caller or the machine gives the same closed output law. -/
theorem run_mapReply [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (f : (q : ιE) → E q → E' q)
    (Z : ProbOracleComp (QPorts WZ LE E') α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.mapReply f).run Z ρ = M.run (liftReply f Z) ρ := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (fun Y => PMF.map Prod.fst (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (Prod.fst <$> Y) (zeroExtend ρ (Wires.card O)))) (runFrom_mapReply M f Z s)

/-- Mapping replies preserves any upper bound on port cost. -/
theorem isCostBounded_liftReply (f : (q : ιE) → E q → E' q) (cost : ιE → ℕ)
    {Z : ProbOracleComp (QPorts WZ LE E') α} {k : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost (WZ := WZ) (LE := LE) cost) Z k) :
    OracleComp.IsCostBounded (portCost (WZ := WZ) (LE := LE) cost) (liftReply f Z) k := by
  induction hZ with
  | pure a k => exact .pure a k
  | liftBind qq cont k _ ih =>
    rcases qq with j | (op | ⟨q, e⟩)
    · exact .liftBind (Sum.inl j) _ k ih
    · exact .liftBind (Sum.inr (Sum.inl op)) _ k ih
    · exact .liftBind (Sum.inr (Sum.inr ⟨q, e⟩)) _ k fun y => ih (f q y)

end Extraction

end Cslib.Crypto.Protocols.UC.Quantum
