/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import Mathlib.Tactic.Linarith

/-!
# Compiling Frege and Extended Frege into Circuit Frege (`EF → CF`)

Constructs an internal propositional DAG compiler over `Cslib.Logic.PL.CF.PropGate` and proves:

* factor-`1` inclusion from `Frege.proofSize`-measured Frege refutations into Circuit Frege
  (`Cslib.Logic.PL.CF.RefutableInSize.of_frege`), and
* the quadratic simulation `EF → CF` (`80 * (s + 1) ^ 2`) eliminating extension variables by
  compiling each extension definition `v ↔ ψ` into a shared wire in an acyclic formula DAG
  (`Cslib.Logic.PL.EF.RefutableInSize.toCF`) [Krajicek1995, Jerabek2004].

## Main results

* `Cslib.Logic.PL.CF.RefutableInSize.of_frege`: factor-`1` inclusion `Frege ≤ CF`.
* `Cslib.Logic.PL.EF.RefutableInSize.toCF`: quadratic simulation `EF → CF` (`80 * (s + 1) ^ 2`).

## Implementation notes

* `compileDag` appends new gates monotonically via `dagSnoc`, keeping all earlier wire indices
  and unfolded formulas invariant (`compileDag_prefix`, `dagWireFormula_congr`).
* For an `EF` extension line `v ↔ ψ`, the compiler extends the shared DAG with `ψ`, updates the
  wire environment `env` at `v`, and emits an `8`-circuit `CF` derivation of `A ↔ A` sharing the
  DAG wire of `A = ψ[env]`, paying `≤ 8 * n + 28` total gates per extension step.

## References

* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.5][Krajicek1995]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### Internal DAG builder and `Frege → CF` inclusion -/

namespace CF

private abbrev PropDag (V : Type*) (n : ℕ) := (k : Fin n) → PropGate V k.val

private def dagWireFormula {n : ℕ} (D : PropDag V n) (k : Fin n) : Frege.Formula V :=
  match D k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

private theorem dagWireFormula_congr {n₁ n₂ : ℕ} {D₁ : PropDag V n₁} {D₂ : PropDag V n₂}
    (hle : n₁ ≤ n₂) (hpre : ∀ k : Fin n₁, D₂ (Fin.castLE hle k) = D₁ k) :
    ∀ k : Fin n₁, dagWireFormula D₂ (Fin.castLE hle k) = dagWireFormula D₁ k := by
  have haux : ∀ m : ℕ, ∀ (k : Fin n₁), k.val = m →
      dagWireFormula D₂ (Fin.castLE hle k) = dagWireFormula D₁ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      subst hk
      rw [dagWireFormula.eq_def, dagWireFormula.eq_def, hpre k]
      cases D₁ k <;>
        first
        | rfl
        | exact congrArg₂ _ (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
            (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
  intro k
  exact haux k.val k rfl

private theorem propCircuit_wireFormula_eq_dagWireFormula (C : PropCircuit V)
    (k : Fin (C.lastIdx + 1)) :
    C.wireFormula k = dagWireFormula C.gate k := by
  have haux : ∀ m : ℕ, ∀ (k : Fin (C.lastIdx + 1)), k.val = m →
      C.wireFormula k = dagWireFormula C.gate k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      subst hk
      rw [PropCircuit.wireFormula.eq_def, dagWireFormula.eq_def]
      cases C.gate k <;>
        first
        | rfl
        | exact congrArg₂ _ (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
            (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
  exact haux k.val k rfl

private def dagToCircuit {n : ℕ} (D : PropDag V n) (w : Fin n) : PropCircuit V where
  lastIdx := w.val
  gate k := D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩

private theorem dagToCircuit_gateCount {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).gateCount = w.val + 1 := rfl

private theorem dagToCircuit_gateCount_le {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).gateCount ≤ n := w.isLt

private def emptyDag : PropDag V 0 := fun k => k.elim0

private theorem dagToCircuit_wireFormula {n : ℕ} (D : PropDag V n) (w : Fin n)
    (k : Fin ((dagToCircuit D w).lastIdx + 1)) :
    (dagToCircuit D w).wireFormula k =
      dagWireFormula D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩ := by
  rw [propCircuit_wireFormula_eq_dagWireFormula]
  exact (dagWireFormula_congr (D₁ := (dagToCircuit D w).gate) (D₂ := D)
    (Nat.succ_le_of_lt w.isLt) (fun _ => rfl) k).symm

private theorem dagToCircuit_toFormula {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).toFormula = dagWireFormula D w :=
  dagToCircuit_wireFormula D w (Fin.last (dagToCircuit D w).lastIdx)

private def dagSnoc {n : ℕ} (D : PropDag V n) (g : PropGate V n) : PropDag V (n + 1) :=
  Fin.lastCases (motive := fun k => PropGate V k.val) g D

private theorem dagSnoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n) (k : Fin n) :
    dagSnoc D g k.castSucc = D k := by
  simp only [dagSnoc, Fin.lastCases_castSucc]

private theorem dagSnoc_last {n : ℕ} (D : PropDag V n) (g : PropGate V n) :
    dagSnoc D g (Fin.last n) = g := by
  simp only [dagSnoc, Fin.lastCases_last]

private theorem dagWireFormula_snoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n)
    (k : Fin n) :
    dagWireFormula (dagSnoc D g) k.castSucc = dagWireFormula D k :=
  dagWireFormula_congr (Nat.le_succ n) (dagSnoc_castSucc D g) k

private theorem dagWireFormula_snoc_falsum {n : ℕ} (D : PropDag V n) :
    dagWireFormula (dagSnoc D .falsum) (Fin.last n) = ⊥ := by
  rw [dagWireFormula.eq_def, dagSnoc_last]

private theorem dagWireFormula_snoc_atom {n : ℕ} (D : PropDag V n) (v : V) :
    dagWireFormula (dagSnoc D (.atom v)) (Fin.last n) = .atom v := by
  rw [dagWireFormula.eq_def, dagSnoc_last]

private theorem dagWireFormula_snoc_and {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.and i j)) (Fin.last n) =
      .and (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.and
    (dagWireFormula_snoc_castSucc D (.and i j) i)
    (dagWireFormula_snoc_castSucc D (.and i j) j)

private theorem dagWireFormula_snoc_or {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.or i j)) (Fin.last n) =
      .or (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.or
    (dagWireFormula_snoc_castSucc D (.or i j) i)
    (dagWireFormula_snoc_castSucc D (.or i j) j)

private theorem dagWireFormula_snoc_imp {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.imp i j)) (Fin.last n) =
      .imp (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.imp
    (dagWireFormula_snoc_castSucc D (.imp i j) i)
    (dagWireFormula_snoc_castSucc D (.imp i j) j)

private structure DagCompiled (V : Type*) (n : ℕ) where
  size : ℕ
  le : n ≤ size
  dag : PropDag V size
  out : Fin size

private def shiftEnv {W : Type*} {n m : ℕ} (h : n ≤ m) (env : W → Option (Fin n)) (w : W) :
    Option (Fin m) :=
  (env w).map (Fin.castLE h)

private def compileDag {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) :
    Frege.Formula W → DagCompiled V n
  | .falsum => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .atom w =>
      match env w with
      | some i => ⟨n, le_rfl, D, i⟩
      | none =>
          match base w with
          | some u => ⟨n + 1, Nat.le_succ n, dagSnoc D (.atom u), Fin.last n⟩
          | none => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .and A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.and (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .or A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.or (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .imp A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.imp (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩

private theorem compileDag_size_le {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    (compileDag D env base φ).size ≤ n + φ.size := by
  induction φ generalizing n with
  | falsum =>
    simp only [compileDag, Proposition.size]
    omega
  | atom w =>
    simp only [compileDag, Proposition.size]
    cases env w with
    | some i =>
      dsimp only
      omega
    | none =>
      cases base w <;> dsimp only <;> omega
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [compileDag, Proposition.size]
    have hA := ihA D env
    have hB := ihB (compileDag D env base A).dag (shiftEnv (compileDag D env base A).le env)
    omega

private theorem compileDag_prefix {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W)
    (k : Fin n) :
    (compileDag D env base φ).dag (Fin.castLE (compileDag D env base φ).le k) = D k := by
  induction φ generalizing n with
  | falsum => exact dagSnoc_castSucc D .falsum k
  | atom w =>
    cases h : env w with
    | some i =>
      have hstep : compileDag D env base (.atom w) = ⟨n, le_rfl, D, i⟩ := by
        simp only [compileDag, h]
      rw [hstep]
      rfl
    | none =>
      cases hb : base w with
      | some u =>
        have hstep : compileDag D env base (.atom w) =
            ⟨n + 1, Nat.le_succ n, dagSnoc D (.atom u), Fin.last n⟩ := by
          simp only [compileDag, h, hb]
        rw [hstep]
        exact dagSnoc_castSucc D (.atom u) k
      | none =>
        have hstep : compileDag D env base (.atom w) =
            ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩ := by
          simp only [compileDag, h, hb]
        rw [hstep]
        exact dagSnoc_castSucc D .falsum k
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    let rA := compileDag D env base A
    let rB := compileDag rA.dag (shiftEnv rA.le env) base B
    exact (dagSnoc_castSucc rB.dag _ (Fin.castLE rB.le (Fin.castLE rA.le k))).trans
      ((ihB rA.dag (shiftEnv rA.le env) (Fin.castLE rA.le k)).trans (ihA D env k))

private def envSubst {W : Type*} {n : ℕ} (D : PropDag V n) (env : W → Option (Fin n))
    (base : W → Option V) (w : W) : Frege.Formula V :=
  match env w with
  | some i => dagWireFormula D i
  | none =>
      match base w with
      | some u => .atom u
      | none => ⊥

private theorem compileDag_wireFormula {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    dagWireFormula (compileDag D env base φ).dag (compileDag D env base φ).out =
      φ.subst (envSubst D env base) := by
  -- Shared child-wire unfolding step for the three binary connectives.
  have hbin {m : ℕ} (D₀ : PropDag V m) (env₀ : W → Option (Fin m)) (A B : Frege.Formula W)
      (ihA : dagWireFormula (compileDag D₀ env₀ base A).dag (compileDag D₀ env₀ base A).out =
        A.subst (envSubst D₀ env₀ base))
      (ihB : ∀ {k} (D₁ : PropDag V k) (env₁ : W → Option (Fin k)),
        dagWireFormula (compileDag D₁ env₁ base B).dag (compileDag D₁ env₁ base B).out =
          B.subst (envSubst D₁ env₁ base))
      (rA : DagCompiled V m) (hrA : rA = compileDag D₀ env₀ base A)
      (rB : DagCompiled V rA.size) (hrB : rB = compileDag rA.dag (shiftEnv rA.le env₀) base B) :
      dagWireFormula rB.dag (Fin.castLE rB.le rA.out) = A.subst (envSubst D₀ env₀ base) ∧
        dagWireFormula rB.dag rB.out = B.subst (envSubst D₀ env₀ base) := by
    subst hrA hrB
    have hpreA := compileDag_prefix D₀ env₀ base A
    have hpreB := compileDag_prefix (compileDag D₀ env₀ base A).dag
      (shiftEnv (compileDag D₀ env₀ base A).le env₀) base B
    refine ⟨(dagWireFormula_congr _ hpreB _).trans ihA, ?_⟩
    rw [ihB]
    congr 1
    funext w
    simp only [envSubst, shiftEnv]
    cases env₀ w with
    | none => rfl
    | some i => exact dagWireFormula_congr _ hpreA i
  induction φ generalizing n with
  | falsum => exact dagWireFormula_snoc_falsum D
  | atom w =>
    simp only [compileDag, Proposition.subst, envSubst]
    cases hw : env w with
    | some i => rfl
    | none =>
      cases hb : base w with
      | some u => exact dagWireFormula_snoc_atom D u
      | none => exact dagWireFormula_snoc_falsum D
  | and A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB _ rfl _ rfl
    exact (dagWireFormula_snoc_and ..).trans (congrArg₂ Proposition.and hA hB)
  | or A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB _ rfl _ rfl
    exact (dagWireFormula_snoc_or ..).trans (congrArg₂ Proposition.or hA hB)
  | imp A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB _ rfl _ rfl
    exact (dagWireFormula_snoc_imp ..).trans (congrArg₂ Proposition.imp hA hB)

private def circuitOfFormula (φ : Frege.Formula V) : PropCircuit V :=
  let r := compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ
  dagToCircuit r.dag r.out

private theorem circuitOfFormula_toFormula (φ : Frege.Formula V) :
    (circuitOfFormula φ).toFormula = φ := by
  unfold circuitOfFormula
  rw [dagToCircuit_toFormula, compileDag_wireFormula]
  exact Frege.subst_var φ

private theorem circuitOfFormula_gateCount_le (φ : Frege.Formula V) :
    (circuitOfFormula φ).gateCount ≤ φ.size := by
  unfold circuitOfFormula
  dsimp only
  have h1 := dagToCircuit_gateCount_le
    (compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ).dag
    (compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ).out
  have h2 := compileDag_size_le (emptyDag : PropDag V 0) (fun _ => none) some φ
  omega

private theorem isProof_map_circuitOfFormula {Γ L : List (Frege.Formula V)}
    (h : Frege.IsProof Γ L) : IsProof Γ (L.map circuitOfFormula) := by
  induction h with
  | nil => exact .nil
  | hyp _ hφ ih =>
    exact ih.hyp ((circuitOfFormula_toFormula _).symm ▸ hφ)
  | ax _ hφ ih =>
    exact ih.ax ((circuitOfFormula_toFormula _).symm ▸ hφ)
  | mp _ h₁ h₂ ih =>
    exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (by simp only [circuitOfFormula_toFormula])

private theorem dagSize_map_circuitOfFormula_le (L : List (Frege.Formula V)) :
    dagSize (L.map circuitOfFormula) ≤ Frege.proofSize L := by
  induction L with
  | nil => exact le_rfl
  | cons φ L ih =>
    simp only [dagSize, List.map_cons, List.sum_cons, Frege.proofSize_cons] at ih ⊢
    exact Nat.add_le_add (circuitOfFormula_gateCount_le φ) ih

/-- Factor-`1` inclusion from `Frege.proofSize`-measured `Frege` refutations into
`Circuit Frege`. -/
theorem RefutableInSize.of_frege {Γ L : List (Frege.Formula V)} {s : ℕ}
    (hL : Frege.IsProof Γ L) (hbot : (⊥ : Frege.Formula V) ∈ L) (hs : Frege.proofSize L ≤ s) :
    RefutableInSize Γ s :=
  ⟨L.map circuitOfFormula, isProof_map_circuitOfFormula hL,
    ⟨circuitOfFormula ⊥, List.mem_map_of_mem hbot, circuitOfFormula_toFormula ⊥⟩,
    (dagSize_map_circuitOfFormula_le L).trans hs⟩

end CF

/-! ### Quadratic simulation `EF → CF` -/

section EFToCF

private theorem subst_relabel_toFormula [DecidableEq V] (c : Clause V) :
    ((c.relabel (Sum.inl : V → V ⊕ ℕ)).toFormula).subst
      (Sum.elim Proposition.atom (fun _ => ⊥)) = c.toFormula := by
  have hinj : Function.Injective (Prod.map (Sum.inl : V → V ⊕ ℕ) (id : Bool → Bool)) :=
    fun ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h => by
      simp only [Prod.map, id, Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
  simp only [Clause.toFormula, Clause.relabel, List.dedup_map_of_injective hinj, Frege.subst_imps,
    List.map_map]
  change Frege.Formula.imps _ ⊥ = Frege.Formula.imps _ ⊥
  congr 1
  refine List.map_congr_left fun ⟨v, b⟩ _ => ?_
  cases b <;> rfl

private theorem cf_derive_iff_self {Γ : List (Frege.Formula V)} {cs : List (CF.PropCircuit V)}
    (hcs : CF.IsProof Γ cs) {n : ℕ} (D : CF.PropDag V n) (w : Fin n) :
    ∃ cs', CF.IsProof Γ (cs' ++ cs) ∧
      (∃ C ∈ cs', C.toFormula = Frege.Formula.iff (CF.dagWireFormula D w) (CF.dagWireFormula D w)) ∧
      CF.dagSize cs' ≤ 8 * n + 28 := by
  -- Extend `D` with the shared DAG wires for `A → A` and `(A → A) ∧ (A → A)`.
  let D1 := CF.dagSnoc D (.imp w w)
  let w01 : Fin (n + 1) := w.castSucc
  let w11 : Fin (n + 1) := Fin.last n
  let D2 := CF.dagSnoc D1 (.imp w11 w01)
  let D3 := CF.dagSnoc D2 (.imp w01.castSucc (Fin.last (n + 1)))
  let D4 := CF.dagSnoc D3 (.imp w01.castSucc.castSucc w11.castSucc.castSucc)
  let D5 := CF.dagSnoc D4 (.imp (Fin.last (n + 3)) w11.castSucc.castSucc.castSucc)
  let D6 := CF.dagSnoc D5 (.imp (Fin.last (n + 2)).castSucc.castSucc (Fin.last (n + 4)))
  let E2 := CF.dagSnoc D1 (.and w11 w11)
  let E3 := CF.dagSnoc E2 (.imp w11.castSucc (Fin.last (n + 1)))
  let E4 := CF.dagSnoc E3 (.imp w11.castSucc.castSucc (Fin.last (n + 2)))
  set A := CF.dagWireFormula D w
  let c1 := CF.dagToCircuit D3 (Fin.last (n + 2))
  let c2 := CF.dagToCircuit D6 (Fin.last (n + 5))
  let c3 := CF.dagToCircuit D5 (Fin.last (n + 4))
  let c4 := CF.dagToCircuit D4 (Fin.last (n + 3))
  let c5 := CF.dagToCircuit D1 w11
  let c6 := CF.dagToCircuit E4 (Fin.last (n + 3))
  let c7 := CF.dagToCircuit E3 (Fin.last (n + 2))
  let c8 := CF.dagToCircuit E2 (Fin.last (n + 1))
  -- Compute the unfolded formula of each of the 8 DAG circuits.
  have hD1_w01 : CF.dagWireFormula D1 w01 = A := CF.dagWireFormula_snoc_castSucc D _ w
  have hD1_w11 : CF.dagWireFormula D1 w11 = .imp A A := CF.dagWireFormula_snoc_imp D w w
  have hD2 : CF.dagWireFormula D2 (Fin.last (n + 1)) = .imp (.imp A A) A := by
    rw [CF.dagWireFormula_snoc_imp, hD1_w11, hD1_w01]
  have hf1 : c1.toFormula = .imp A (.imp (.imp A A) A) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc,
      hD1_w01, hD2]
  have hf4 : c4.toFormula = .imp A (.imp A A) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc,
      CF.dagWireFormula_snoc_castSucc, hD1_w01, CF.dagWireFormula_snoc_castSucc,
      CF.dagWireFormula_snoc_castSucc, hD1_w11]
  have hf3 : c3.toFormula = .imp (.imp A (.imp A A)) (.imp A A) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, ← CF.dagToCircuit_toFormula D4, hf4,
      CF.dagWireFormula_snoc_castSucc, CF.dagWireFormula_snoc_castSucc,
      CF.dagWireFormula_snoc_castSucc, hD1_w11]
  have hf2 : c2.toFormula =
      .imp (.imp A (.imp (.imp A A) A)) (.imp (.imp A (.imp A A)) (.imp A A)) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc,
      CF.dagWireFormula_snoc_castSucc, ← CF.dagToCircuit_toFormula D3, hf1,
      ← CF.dagToCircuit_toFormula D5, hf3]
  have hf5 : c5.toFormula = .imp A A := (CF.dagToCircuit_toFormula ..).trans hD1_w11
  have hf8 : c8.toFormula = Frege.Formula.iff A A := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_and, hD1_w11]
    rfl
  have hf7 : c7.toFormula = .imp (.imp A A) (.and (.imp A A) (.imp A A)) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc,
      hD1_w11, CF.dagWireFormula_snoc_and, hD1_w11]
  have hf6 : c6.toFormula = .imp (.imp A A) (.imp (.imp A A) (.and (.imp A A) (.imp A A))) := by
    rw [CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc,
      CF.dagWireFormula_snoc_castSucc, hD1_w11, ← CF.dagToCircuit_toFormula E3, hf7]
  -- Replay the 8-line Hilbert proof of `(A → A) ∧ (A → A)` in `CF`.
  have hp1 := hcs.ax (hf1 ▸ Frege.IsAxiom.k A (.imp A A))
  have hp2 := hp1.ax (hf2 ▸ Frege.IsAxiom.s A (.imp A A) A)
  have hp3 := hp2.mp (C := c3) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (by rw [hf2, hf1, hf3])
  have hp4 := hp3.ax (hf4 ▸ Frege.IsAxiom.k A A)
  have hp5 := hp4.mp (C := c5) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [hf3, hf4, hf5])
  have hp6 := hp5.ax (hf6 ▸ Frege.IsAxiom.andIntro (.imp A A) (.imp A A))
  have hp7 := hp6.mp (C := c7) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (by rw [hf6, hf5, hf7])
  have hp8 := hp7.mp (C := c8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    List.mem_cons_self (by
      rw [hf7, hf5, hf8]
      rfl)
  refine ⟨[c8, c7, c6, c5, c4, c3, c2, c1], hp8, ⟨c8, List.mem_cons_self, hf8⟩, ?_⟩
  change c8.gateCount + (c7.gateCount + (c6.gateCount + (c5.gateCount +
    (c4.gateCount + (c3.gateCount + (c2.gateCount + (c1.gateCount + 0))))))) ≤ 8 * n + 28
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, CF.dagToCircuit_gateCount, w11, Fin.val_last]
  omega

private theorem length_le_proofSize {W : Type*} (L : List (Frege.Formula W)) :
    L.length ≤ Frege.proofSize L := by
  induction L with
  | nil => exact le_rfl
  | cons φ L ih =>
    have hφ := Frege.Formula.one_le_size φ
    simp only [List.length_cons, Frege.proofSize_cons]
    omega

/-- **Krajíček (1995, Section 4.5) / Jeřábek (2004, Lemma 2.4) Quadratic Simulation `EF → CF`.** -/
theorem EF.RefutableInSize.toCF [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) s) :
    CF.RefutableInSize (φ.map Clause.toFormula) (80 * (s + 1) ^ 2) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  set Γ₀ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set Γ := φ.map Clause.toFormula
  set base : V ⊕ ℕ → Option V := Sum.elim some (fun _ => none)
  -- Invariant maintained along the `EF` derivation: every prefix `L'` compiles into a shared DAG
  -- `D` with environment `env` and a `CF` derivation `cs` representing every substituted line.
  let Inv (L' : List (Frege.Formula (V ⊕ ℕ))) : Prop :=
    ∃ (n : ℕ) (D : CF.PropDag V n) (env : V ⊕ ℕ → Option (Fin n)) (cs : List (CF.PropCircuit V)),
      n ≤ Frege.proofSize L' ∧ (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) ∧
      CF.IsProof Γ cs ∧ (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) ∧
      CF.dagSize cs ≤ (8 * Frege.proofSize L' + 28) * L'.length + Frege.proofSize L'
  have hmain : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))}, EF.IsProof Γ₀ ⊥ L' → Inv L' := by
    intro L' hL'
    -- Common compilation step for hypotheses, Frege axioms, and modus ponens.
    have hstep : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))} {n : ℕ} {D : CF.PropDag V n}
        {env : V ⊕ ℕ → Option (Fin n)} {cs : List (CF.PropCircuit V)} {ψ : Frege.Formula (V ⊕ ℕ)},
        n ≤ Frege.proofSize L' → (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) →
        (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) →
        CF.dagSize cs ≤ (8 * Frege.proofSize L' + 28) * L'.length + Frege.proofSize L' →
        (∀ C : CF.PropCircuit V, C.toFormula = ψ.subst (CF.envSubst D env base) →
          CF.IsProof Γ (C :: cs)) → Inv (ψ :: L') := by
      intro L' n D env cs ψ hn hΓ hmem hsz hpf
      let r := CF.compileDag D env base ψ
      let C := CF.dagToCircuit r.dag r.out
      have hCform : C.toFormula = ψ.subst (CF.envSubst D env base) := by
        rw [CF.dagToCircuit_toFormula, CF.compileDag_wireFormula]
      have hCsz : C.gateCount ≤ n + ψ.size :=
        (CF.dagToCircuit_gateCount_le r.dag r.out).trans (CF.compileDag_size_le D env base ψ)
      refine ⟨n, D, env, C :: cs, hn.trans (Nat.le_add_left _ _), hΓ, hpf C hCform, ?_, ?_⟩
      · intro χ hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact ⟨C, List.mem_cons_self, hCform⟩
        · obtain ⟨C', hC'm, hC'f⟩ := hmem χ hχ
          exact ⟨C', List.mem_cons_of_mem _ hC'm, hC'f⟩
      · simp only [CF.dagSize, List.map_cons, List.sum_cons, Frege.proofSize_cons,
          List.length_cons] at hsz ⊢
        nlinarith [Frege.Formula.one_le_size ψ]
    -- Replay the `EF` derivation inductively into `CF`.
    induction hL' with
    | nil =>
      refine ⟨0, CF.emptyDag, fun _ => none, [], le_rfl, fun γ hγ => ?_, .nil,
        fun _ h => absurd h List.not_mem_nil, le_rfl⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      have hsub : CF.envSubst (CF.emptyDag : CF.PropDag V 0) (fun _ => none) base =
          Sum.elim Proposition.atom (fun _ => ⊥) := funext fun w => by cases w <;> rfl
      rw [hsub, subst_relabel_toFormula]
      exact List.mem_map_of_mem hc
    | @hyp L' ψ _ hψ ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun C hC => hcs.hyp (hC ▸ hΓ ψ hψ)
    | @ax L' ψ _ hax ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun C hC => hcs.ax (hC ▸ hax.subst _)
    | @mp L' ψ χ _ h₁ h₂ ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      obtain ⟨C₁, hC₁m, hC₁f⟩ := hmem ψ h₁
      obtain ⟨C₂, hC₂m, hC₂f⟩ := hmem (.imp ψ χ) h₂
      exact hstep hn hΓ hmem hsz fun C hC =>
        hcs.mp hC₁m hC₂m (hC₂f.trans (congrArg₂ Proposition.imp hC₁f.symm hC.symm))
    | @ext L' v ψ _ hvψ hvΓ _ hvL ih =>
      -- Extension step: compile `ψ` into the shared DAG, bind `v` to `r.out`, and derive `v ↔ ψ`.
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      let r := CF.compileDag D env base ψ
      let env' : V ⊕ ℕ → Option (Fin r.size) :=
        Function.update (CF.shiftEnv r.le env) v (some r.out)
      have hpre := CF.compileDag_prefix D env base ψ
      have hrsize : r.size ≤ n + ψ.size := CF.compileDag_size_le D env base ψ
      have hsub_ne (w : V ⊕ ℕ) (hw : w ≠ v) :
          CF.envSubst r.dag env' base w = CF.envSubst D env base w := by
        simp only [CF.envSubst, env', CF.shiftEnv, Function.update_of_ne hw]
        cases env w with
        | none => rfl
        | some i => exact CF.dagWireFormula_congr r.le hpre i
      have hsub_v : CF.envSubst r.dag env' base v = ψ.subst (CF.envSubst D env base) := by
        simp only [CF.envSubst, env', Function.update_self]
        exact CF.compileDag_wireFormula D env base ψ
      have hsub_ψ : ψ.subst (CF.envSubst r.dag env' base) = ψ.subst (CF.envSubst D env base) :=
        Frege.subst_congr fun w hw => hsub_ne w (fun h => hvψ (h ▸ hw))
      obtain ⟨cs', hcs', ⟨Ciff, hCiffm, hCifff⟩, hcs'sz⟩ := cf_derive_iff_self hcs r.dag r.out
      have hCifff' : Ciff.toFormula =
          (Frege.Formula.iff (.atom v) ψ).subst (CF.envSubst r.dag env' base) := by
        rw [hCifff, CF.compileDag_wireFormula]
        simp only [Frege.Formula.iff, Proposition.subst, hsub_v, hsub_ψ]
        rfl
      have hn' : r.size ≤ Frege.proofSize (Frege.Formula.iff (.atom v) ψ :: L') := by
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size]
        omega
      refine ⟨r.size, r.dag, env', cs' ++ cs, hn',
        fun γ hγ => (Frege.subst_congr fun w hw => hsub_ne w (fun h => hvΓ γ hγ (h ▸ hw))).symm ▸
          hΓ γ hγ, hcs', fun χ hχ => ?_, ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact ⟨Ciff, List.mem_append_left _ hCiffm, hCifff'⟩
        · obtain ⟨C', hC'm, hC'f⟩ := hmem χ hχ
          exact ⟨C', List.mem_append_right _ hC'm,
            hC'f.trans (Frege.subst_congr fun w hw => hsub_ne w (fun h => hvL χ hχ (h ▸ hw))).symm⟩
      · simp only [CF.dagSize, List.map_append, List.sum_append] at hcs'sz hsz ⊢
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size,
          List.length_cons] at hn' hsz ⊢
        nlinarith
  -- Extract the circuit for `⊥` and close the quadratic DAG-size bound.
  obtain ⟨_, _, _, cs, -, -, hcs, hmem, hsz⟩ := hmain hL
  obtain ⟨Cbot, hCbotm, hCbotf⟩ := hmem ⊥ hbot
  have hlen : L.length ≤ s := (length_le_proofSize L).trans hs
  exact ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, by nlinarith⟩

end EFToCF

end Cslib.Logic.PL
