/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Tactic.EncLen

/-!
# A QPT output law needs only polynomially many wires

A word program over cslib's closed native device (`deviceOracle m Ref`) runs on a device of `m`
wires. This file proves that wires the program never addresses do not matter: if every device
request the program can issue addresses only positions below `m₀`, then on every device of
`m ≥ m₀` wires, started in `|0…0⟩`, the program has the same output law as on `m₀` wires. A strict
oracle-PPT program addresses only positions below a polynomial in `κ + |z|`, since its requests are
no longer than its clock and positions are written in unary. Hence an output law that a strict
oracle-PPT program has on every device of at least `size κ z` wires, for an arbitrary `size`, is
also its law on every device of at least `p (κ + |z|)` wires, for a polynomial `p`: the class with
an unbounded `size` is the class with a polynomially bounded one.

## Modelling decisions

* **Addressed positions.** A device word is read through `DeviceRequest`'s decoding on a device of
  any size `n`: the positions a decoded request addresses (`requestPositions`) are the wires of its
  gate code (`PhaseGateCode.qubits`) or its measured wire; a coherent query of the closed device
  (with empty query registers) and a service request address none. `AddressesBelow m₀` asks that
  on every size the decoded request addresses only positions below `m₀`. A word that decodes on no
  size (a malformed word) addresses nothing. The predicate does not depend on the device size, so
  one program satisfies it on every device.
* **In-range requests only.** The hypothesis excludes a measure request at a position `≥ m₀`,
  which is rejected (reply `[]`) on `m₀` wires but answered (reply `[false]`) on more, and a gate
  on such a position, which is skipped on `m₀` wires but applied on more.

## Main definitions

* `requestPositions`: the positions a typed device request addresses.
* `AddressesBelow`: a device word addresses only positions below `m₀`.

## Main results

* `zeroExtend_instruction_gate`, `zeroExtend_instruction_query`, `measure_wire_zeroExtend`: one
  device operation keeps appended idle wires idle.
* `deviceOracle_map_zeroExtend`: one device word addressing positions below `m₀`, on `m₀` wires and
  then appended idle wires, is the word on the larger device.
* `runWith_deviceOracle_zeroExtend`, `map_fst_runWith_deviceOracle_basis_of_le`: a word program
  addressing positions below `m₀` has the same output law on every device of `m ≥ m₀` wires.
* `addressesBelow_of_length_le`, `IsOraclePPT.exists_addressesBelow`: a strict oracle-PPT program
  addresses positions below a polynomial in `κ + |z|`.
* `exists_poly_size_of_law`: an output law witnessed on every
  device above an arbitrary size is witnessed on every device above a polynomial size.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Addressed positions -/

/-- The positions of a device of `n` wires that a typed device request addresses: the wires of a
gate code, and the measured wire. A coherent query of the closed device (whose query registers are
empty) and a service request address no position. -/
@[expose]
def requestPositions {n : ℕ} {Op : Type} : DeviceRequest n Op → List ℕ
  | .gate code => PhaseGateCode.qubits code
  | .query => []
  | .measure wire => [(wire : ℕ)]
  | .service _ _ => []

/-- A device word **addresses only positions below `m₀`**: on a device of any size `n`, the request
it decodes to by `DeviceRequest`'s codec, if any, addresses only positions below `m₀`. -/
@[expose]
def AddressesBelow {Op : Type} (m₀ : ℕ) (request : (DeviceOperation ⊕ Op) × List Bool) : Prop :=
  ∀ (n : ℕ) (r : DeviceRequest n Op), (DeviceRequest.codec n Op).decodeQuery request = some r →
    ∀ i ∈ requestPositions r, i < m₀

/-- A word decodes to a request exactly when it is that request's word. -/
private theorem decodeQuery_codec_eq_some_iff {n : ℕ} {Op : Type}
    (request : (DeviceOperation ⊕ Op) × List Bool) (r : DeviceRequest n Op) :
    (DeviceRequest.codec n Op).decodeQuery request = some r ↔ r.encode = request := by
  rw [OracleCodec.decodeQuery_eq_some_iff, DeviceRequest.codec_encodeQuery]

/-! ### One device operation keeps idle wires idle -/

section Operation

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A gate code whose wires are below `m₀` is well formed on `m₀` wires once it is on more. -/
private theorem wellFormed_of_qubits_lt {m₀ m : ℕ} {c : PhaseGateCode}
    (hc : ∀ i ∈ PhaseGateCode.qubits c, i < m₀) (hw : c.WellFormed m) : c.WellFormed m₀ := by
  obtain ⟨_ | _, _ | _, t, cs⟩ := c
  · exact ⟨hw.1, hw.2.1, hc⟩
  · exact ⟨hc t List.mem_cons_self, hw.2⟩
  · exact ⟨hw.1, hw.2.1, hc⟩
  · exact ⟨hw.1, hw.2.1, hc⟩

/-- **A gate keeps idle wires idle**: a gate request whose wires are below `m₀`, applied on `m₀`
wires and then `b` idle wires appended in `|0⟩`, is the gate request applied after appending them.
A code that is skipped on `m₀` wires is skipped on `m₀ + b` wires. -/
theorem zeroExtend_instruction_gate {m₀ : ℕ} (b : ℕ) {a' b' : ℕ}
    (H : (Fin a' → Bool) → Fin b' → Bool) (c : PhaseGateCode)
    (hc : ∀ i ∈ PhaseGateCode.qubits c, i < m₀) (s : DeviceState m₀ Ref Unit) :
    zeroExtend (s.instruction H (.gate c)) b = (zeroExtend s b).instruction H (.gate c) := by
  rw [DeviceState.instruction_apply, DeviceState.instruction_apply]
  simp only [OracleGateCode.toPlacedGate?]
  cases hg : PhaseGateCode.toPlacedGate? m₀ c with
  | none =>
    have hw : ¬ c.WellFormed m₀ := by
      rw [← PhaseGateCode.isSome_toPlacedGate?_iff, hg]
      simp
    have hg' : PhaseGateCode.toPlacedGate? (m₀ + b) c = none :=
      Option.not_isSome_iff_eq_none.mp fun h' =>
        hw (wellFormed_of_qubits_lt hc (PhaseGateCode.isSome_toPlacedGate?_iff.mp h'))
    simp only [hg']
  | some g =>
    have hg' := PhaseGateCode.toPlacedGate?_relabel_of_eq_some hg id
      (g.wires.trans (Fin.castAddEmb b)) (fun _ => rfl)
    rw [PhaseGateCode.relabel_id] at hg'
    simp only [hg']
    exact zeroExtend_evolve_place b g.wires g.gate s

/-- **A coherent query keeps idle wires idle**: a query whose registers fit in `m₀` wires, applied
on `m₀` wires and then `b` idle wires appended in `|0⟩`, is the query applied after appending
them. -/
theorem zeroExtend_instruction_query {m₀ : ℕ} (b : ℕ) {a' b' : ℕ}
    (H : (Fin a' → Bool) → Fin b' → Bool) (hab : a' + b' ≤ m₀) (s : DeviceState m₀ Ref Unit) :
    zeroExtend (s.instruction H .query) b = (zeroExtend s b).instruction H .query := by
  have hab' : a' + b' ≤ m₀ + b := hab.trans (Nat.le_add_right _ _)
  rw [DeviceState.instruction_apply, DeviceState.instruction_apply]
  simp only [OracleGateCode.toPlacedGate?, dite_eq_left hab, dite_eq_left hab', xorQuery_matrix]
  rw [zeroExtend_evolve_place, show (Fin.castLEEmb hab).trans (Fin.castAddEmb b) =
    Fin.castLEEmb hab' from Function.Embedding.ext fun _ => rfl]

/-- Reading one wire is reading the one-wire list of it. -/
private theorem measure_wire_eq_map {N : ℕ} {κ σ : Type} [Fintype κ] [DecidableEq κ] (j : Fin N)
    (s : DeviceState N κ σ) :
    s.measure (fun x => x j) =
      (s.measure (fun x => x ∘ wire1 j)).map (fun p => (p.1 0, p.2)) := by
  have key := measure_bind_measure (fun x => x j) (fun _ => (Fin.elim0 : Fin 0 → Bool))
    (fun a r => (Fin.cons a r : Fin 1 → Bool)) (fun _ _ _ _ e => Fin.cons_injective2 e) s
  simp only [measure_eq_pure_of_subsingleton _ (Fin.elim0 : Fin 0 → Bool), PMF.pure_map] at key
  have hread : (fun x : Fin N → Bool => (Fin.cons (x j) Fin.elim0 : Fin 1 → Bool)) =
      fun x => x ∘ wire1 j := by
    funext x i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  have hmap : (s.measure (fun x => x j)).map
      (fun p => ((Fin.cons p.1 Fin.elim0 : Fin 1 → Bool), p.2)) =
        s.measure (fun x => x ∘ wire1 j) := by
    rw [← PMF.bind_pure_comp]
    exact key.trans (congrArg (fun read => s.measure read) hread)
  rw [← hmap, PMF.map_comp]
  exact (PMF.map_id _).symm

/-- **A one-wire readout keeps idle wires idle**, and reads the same law. -/
theorem measure_wire_zeroExtend {m₀ : ℕ} (b : ℕ) (j : Fin m₀) (s : DeviceState m₀ Ref Unit) :
    (s.measure (fun x => x j)).map (fun p => (p.1, zeroExtend p.2 b)) =
      (zeroExtend s b).measure (fun y => y (Fin.castAdd b j)) := by
  have hw : (wire1 j).trans (Fin.castAddEmb b) = wire1 (Fin.castAdd b j) :=
    Function.Embedding.ext fun _ => rfl
  rw [measure_wire_eq_map j, measure_wire_eq_map (Fin.castAdd b j), ← hw,
    ← measure_zeroExtend b (wire1 j) s, PMF.map_comp, PMF.map_comp]
  rfl

end Operation

/-! ### One device word keeps idle wires idle -/

section Word

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A request on `m₀` wires, as a request on `m₀ + b` wires: the same gate code, query or service
word, and the same measured position. -/
private def liftRequest {m₀ : ℕ} {Op : Type} (b : ℕ) :
    DeviceRequest m₀ Op → DeviceRequest (m₀ + b) Op
  | .gate code => .gate code
  | .query => .query
  | .measure wire => .measure (Fin.castAdd b wire)
  | .service operation word => .service operation word

/-- Lifting a request keeps its word. -/
private theorem encode_liftRequest {m₀ : ℕ} {Op : Type} (b : ℕ) (r : DeviceRequest m₀ Op) :
    (liftRequest b r).encode = r.encode := by
  cases r <;> rfl

/-- A request addressing only positions below `m₀` is, as a word, a request on `m₀` wires. -/
private theorem exists_encode_eq_of_positions_lt {n m₀ : ℕ} {Op : Type} (r : DeviceRequest n Op)
    (hr : ∀ i ∈ requestPositions r, i < m₀) :
    ∃ r₀ : DeviceRequest m₀ Op, r₀.encode = r.encode := by
  cases r with
  | gate code => exact ⟨.gate code, rfl⟩
  | query => exact ⟨.query, rfl⟩
  | measure wire => exact ⟨.measure ⟨wire, hr wire (List.mem_singleton_self _)⟩, rfl⟩
  | service operation word => exact ⟨.service operation word, rfl⟩

/-- **One device word keeps idle wires idle**: a word addressing only positions below `m₀`,
answered on `m₀` wires and then `b` idle wires appended in `|0⟩`, is the word answered on `m₀ + b`
wires after appending them. -/
theorem deviceOracle_map_zeroExtend {m₀ : ℕ} (b : ℕ)
    {request : (DeviceOperation ⊕ Empty) × List Bool} (hq : AddressesBelow m₀ request)
    (s : DeviceState m₀ Ref Unit) :
    (deviceOracle m₀ Ref request s).map (fun x => (x.1, zeroExtend x.2 b)) =
      deviceOracle (m₀ + b) Ref request (zeroExtend s b) := by
  by_cases hr : ∃ r : DeviceRequest m₀ Empty, r.encode = request
  · obtain ⟨r, rfl⟩ := hr
    have hpos : ∀ i ∈ requestPositions r, i < m₀ :=
      hq m₀ r ((decodeQuery_codec_eq_some_iff _ _).mpr rfl)
    conv_rhs => rw [← encode_liftRequest b r]
    unfold deviceOracle
    rw [deviceWordHandler_encode, deviceWordHandler_encode]
    cases r with
    | gate code =>
      simp only [liftRequest, deviceHandler_gate, PMF.pure_map]
      rw [zeroExtend_instruction_gate b _ code hpos s]
    | query =>
      simp only [liftRequest, deviceHandler_query, PMF.pure_map]
      rw [zeroExtend_instruction_query b _ (Nat.zero_le _) s]
    | measure wire =>
      simp only [liftRequest, deviceHandler_measure]
      rw [← measure_wire_zeroExtend b wire s, PMF.map_comp, PMF.map_comp]
      rfl
    | service operation word => exact operation.elim
  · have h₀ : (DeviceRequest.codec m₀ Empty).decodeQuery request = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun r hr' =>
        hr ⟨r, (decodeQuery_codec_eq_some_iff _ _).mp hr'⟩
    have h₁ : (DeviceRequest.codec (m₀ + b) Empty).decodeQuery request = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun r hr' => by
        obtain ⟨r₀, hr₀⟩ := exists_encode_eq_of_positions_lt r (hq _ r hr')
        exact hr ⟨r₀, hr₀.trans ((decodeQuery_codec_eq_some_iff _ _).mp hr')⟩
    unfold deviceOracle
    rw [deviceWordHandler_of_invalid _ _ _ h₀, deviceWordHandler_of_invalid _ _ _ h₁,
      PMF.pure_map]

end Word

/-! ### Idle wires along a run -/

section Run

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Idle wires along a run**: a word program whose device requests all address positions below
`m₀`, run on `m₀` wires and then `b` idle wires appended in `|0⟩`, is the program run on `m₀ + b`
wires after appending them. -/
theorem runWith_deviceOracle_zeroExtend {β : Type} {m₀ : ℕ} (b : ℕ)
    (program : FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (h : program.QueriesSatisfy (AddressesBelow m₀)) (s : DeviceState m₀ Ref Unit) :
    ProbOracleComp.runWith (deviceOracle (m₀ + b) Ref) program (zeroExtend s b) =
      (ProbOracleComp.runWith (deviceOracle m₀ Ref) program s).map
        (fun x => (x.1, zeroExtend x.2 b)) := by
  have hsim := ProbOracleComp.runWith_simulation_of_queries
    (deviceOracle m₀ Ref) (deviceOracle (m₀ + b) Ref) (fun t => PMF.pure (zeroExtend t b))
    (AddressesBelow m₀) (fun _ => True) (by simp)
    (fun q t hq _ => by
      simp only [PMF.pure_map, PMF.pure_bind]
      exact deviceOracle_map_zeroExtend b hq t) program s h trivial
  simp only [PMF.pure_map, PMF.pure_bind] at hsim
  exact hsim.symm

/-- **Idle wires do not change the output law**: a word program whose device requests all address
positions below `m₀` has, from `|0…0⟩`, the same output law on every device of `m ≥ m₀` wires as on
`m₀` wires. -/
theorem map_fst_runWith_deviceOracle_basis_of_le {β : Type} {m₀ m : ℕ} (hm : m₀ ≤ m)
    (program : FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (h : program.QueriesSatisfy (AddressesBelow m₀)) :
    (ProbOracleComp.runWith (deviceOracle m Unit) program (basis fun _ => false)).map
        Prod.fst =
      (ProbOracleComp.runWith (deviceOracle m₀ Unit) program (basis fun _ => false)).map
        Prod.fst := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hz : (basis (fun _ => false) : DeviceState (m₀ + b) Unit Unit) =
      zeroExtend (basis fun _ => false) b := by
    rw [zeroExtend_basis, zeroIndex_zeros]
  rw [hz, runWith_deviceOracle_zeroExtend b program h, PMF.map_comp]
  rfl

end Run

/-! ### Strict oracle PPT addresses polynomially many positions -/

section Bound

/-- A device word no longer than `T` addresses only positions below `T + 1`: positions are unary in
a measure request and in the wires of a gate code. -/
theorem addressesBelow_of_length_le {Op : Type} {T : ℕ}
    {request : (DeviceOperation ⊕ Op) × List Bool} (hq : request.2.length ≤ T) :
    AddressesBelow (T + 1) request := by
  intro n r hr i hi
  obtain rfl := (decodeQuery_codec_eq_some_iff _ _).mp hr
  refine Nat.lt_succ_of_le (le_trans ?_ hq)
  cases r with
  | gate code =>
    obtain ⟨p, h, t, cs⟩ := code
    change i ∈ t :: cs at hi
    change i ≤ (encProd encBool (encProd encBool (encProd encUnary (encList encUnary)))
      (p, h, t, cs)).length
    rcases List.mem_cons.mp hi with rfl | hi
    · enc_len
    · have hmem := length_le_encList_of_mem encUnary hi
      enc_len at hmem ⊢
  | query => simp [requestPositions] at hi
  | measure wire =>
    obtain rfl : i = wire := List.mem_singleton.mp hi
    change (wire : ℕ) ≤ (encUnary (wire : ℕ)).length
    enc_len
  | service operation word => simp [requestPositions] at hi

-- The two-bit unary word for wire 2 needs at least three wires.
private example :
    AddressesBelow 3 ((.inl .measure : DeviceOperation ⊕ Empty), encUnary 2) ∧
      ¬ AddressesBelow 2 ((.inl .measure : DeviceOperation ⊕ Empty), encUnary 2) := by
  refine ⟨addressesBelow_of_length_le (T := 2) (by decide), ?_⟩
  intro h
  have hbad : 2 < 2 := h 3 (.measure ⟨2, by decide⟩)
    ((decodeQuery_codec_eq_some_iff _ _).mpr rfl) 2 (List.mem_singleton_self _)
  exact Nat.lt_irrefl _ hbad

/-- **Strict oracle PPT addresses polynomially many positions**: every device request of a strict
oracle-PPT program on input `(1^κ, z)` addresses only positions below `p (κ + |z|)`, for one
polynomial `p`. Requests are no longer than the clock (`IsOraclePPT.query_bounds`). -/
theorem IsOraclePPT.exists_addressesBelow {Op β : Type} [DecidableEq Op] {output : β ↪ List Bool}
    {program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Op) β}
    (h : IsOraclePPT output program) :
    ∃ p : Polynomial ℕ, ∀ κ z,
      (program κ z).QueriesSatisfy (AddressesBelow (p.eval (κ + z.length))) := by
  obtain ⟨c, d, hb⟩ := h.query_bounds
  refine ⟨Polynomial.C c * (Polynomial.X + Polynomial.C 2) ^ d + 1, fun κ z => ?_⟩
  have heval : (Polynomial.C c * (Polynomial.X + Polynomial.C 2) ^ d + 1 : Polynomial ℕ).eval
      (κ + z.length) = c * (κ + z.length + 2) ^ d + 1 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [heval]
  exact ProbOracleComp.QueriesSatisfy.mono (hb κ z).2 fun _ hq => addressesBelow_of_length_le hq

end Bound

/-! ### Output laws on polynomially many wires -/

section Law

/-- **An output law needs only polynomially many wires**: if the strict oracle-PPT program
`program` has the output law `law κ z` from `|0…0⟩` on every device of at least `size κ z` wires,
for an arbitrary `size`, then it has that law on every device of at least `p (κ + |z|)` wires, for
a polynomial `p`. -/
theorem exists_poly_size_of_law {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β}
    {law : ℕ → List Bool → PMF β} {size : ℕ → List Bool → ℕ}
    (hprogram : IsOraclePPT output program)
    (hlaw : ∀ κ z m, size κ z ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z) (basis fun _ => false)).map
        Prod.fst = law κ z) :
    ∃ p : Polynomial ℕ, ∀ κ z m, p.eval (κ + z.length) ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z) (basis fun _ => false)).map
        Prod.fst = law κ z := by
  obtain ⟨p, hp⟩ := IsOraclePPT.exists_addressesBelow hprogram
  refine ⟨p, fun κ z m hm => ?_⟩
  rw [map_fst_runWith_deviceOracle_basis_of_le hm _ (hp κ z),
    ← map_fst_runWith_deviceOracle_basis_of_le (le_max_left _ (size κ z)) _ (hp κ z)]
  exact hlaw κ z _ (le_max_right _ _)

end Law

end Cslib.Crypto.Protocols.UC.Quantum
