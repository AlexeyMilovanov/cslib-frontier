/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary

/-!
# Pairwise lifting of two-party UC protocols and ideal functionalities

This module lifts any two-party UC protocol (`Protocol 2`) or ideal functionality
(`IdealFunctionality 2`) into an `n`-party setting on two distinct parties `p0 p1 : Fin n`
(`hne : p0 ≠ p1`), leaving every remaining party `i ∉ {p0, p1}` completely inert (`pure none`
without reading or mutating the embedded two-party state).

The lifting acts on party identities via the injective embedding `pairEmb p0 p1 hne : Fin 2 ↪ Fin n`
and restricts static corruption sets `C : Finset (Fin n)` to `pairCorrupt p0 p1 hne C : Finset
(Fin 2)`. Honest-party state isolation and per-activation call budgets (`Protocol.PolyBounded`) are
preserved verbatim. UC security (`EmulatesDummyWithin`, `EmulatesWithin`, `RealizesWithin`,
`Emulates`, and `Realizes`) lifts through the dummy-adversary equivalence: any `n`-party environment
restricts to a `2`-party environment with the same call budget, and any two-party dummy simulator
lifts to an `n`-party dummy simulator with the same call budget and exact execution equality.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pairEmb`, `Cslib.Crypto.Protocols.UC.pairIndex`,
  `Cslib.Crypto.Protocols.UC.pairCorrupt`: injective party embedding `Fin 2 ↪ Fin n`, its partial
  inverse on `Fin n`, and corruption-set restriction.
* `Cslib.Crypto.Protocols.UC.Protocol.embedPair`: lift a two-party `Protocol` onto `(p0, p1)`.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.embedPair`: lift a two-party `IdealFunctionality`
  onto `(p0, p1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.toProtocol_embedPair`: `embedPair` commutes with
  `IdealFunctionality.toProtocol`.
* `Cslib.Crypto.Protocols.UC.Protocol.embedPair_handle_inl_of_ne`: inert parties (`i ≠ p0`,
  `i ≠ p1`) return `pure none` without modifying state.
* `Cslib.Crypto.Protocols.UC.Protocol.PolyBounded.embedPair`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.embedPair_polyBounded`: exact budget preservation.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.RealizesWithin.embedPair`,
  `Cslib.Crypto.Protocols.UC.Emulates.embedPair`,
  `Cslib.Crypto.Protocols.UC.Realizes.embedPair`,
  `Cslib.Crypto.Protocols.UC.exists_embedPair_dummy_of_pointwise`,
  `Cslib.Crypto.Protocols.UC.exists_embedPair_dummy_of_pointwise_unbounded`: lifting of concrete and
  asymptotic UC emulation and realization.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness in this library's call-bounded static-corruption port model. The pairwise lifting
  combinator is original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Party index embedding and corruption restriction -/

/-- Injective embedding of two party roles `0, 1 : Fin 2` onto distinct parties `p0, p1 : Fin n`. -/
@[expose] def pairEmb {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) : Fin 2 ↪ Fin n where
  toFun j := if j = 0 then p0 else p1
  inj' j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [hne.symm]

/-- Partial inverse of `pairEmb p0 p1 hne`: maps `p0` to `some 0`, `p1` to `some 1`, and every
other party to `none`. -/
@[expose] def pairIndex {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (i : Fin n) : Option (Fin 2) :=
  if i = pairEmb p0 p1 hne 0 then some 0
  else if i = pairEmb p0 p1 hne 1 then some 1
  else none

/-- Restrict an `n`-party static corruption set `C` to the embedded pair `{p0, p1}`. -/
@[expose] def pairCorrupt {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (C : Finset (Fin n)) :
    Finset (Fin 2) :=
  Finset.univ.filter fun j : Fin 2 => pairEmb p0 p1 hne j ∈ C

@[simp] theorem pairEmb_zero {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairEmb p0 p1 hne 0 = p0 := rfl

@[simp] theorem pairEmb_one {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairEmb p0 p1 hne 1 = p1 := rfl

@[simp] theorem mem_pairCorrupt {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (C : Finset (Fin n))
    (j : Fin 2) : j ∈ pairCorrupt p0 p1 hne C ↔ pairEmb p0 p1 hne j ∈ C := by
  simp only [pairCorrupt, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem pairIndex_pairEmb {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (j : Fin 2) :
    pairIndex p0 p1 hne (pairEmb p0 p1 hne j) = some j := by
  fin_cases j
  · simp [pairIndex]
  · simp [pairIndex, hne.symm]

@[simp] theorem pairIndex_p0 {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairIndex p0 p1 hne p0 = some 0 :=
  pairIndex_pairEmb p0 p1 hne 0

@[simp] theorem pairIndex_p1 {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    pairIndex p0 p1 hne p1 = some 1 :=
  pairIndex_pairEmb p0 p1 hne 1

theorem pairIndex_of_ne {n : ℕ} {p0 p1 i : Fin n} (hne : p0 ≠ p1) (h0 : i ≠ p0) (h1 : i ≠ p1) :
    pairIndex p0 p1 hne i = none := by
  simp [pairIndex, h0, h1]

private theorem pairEmb_of_pairIndex_eq_some {n : ℕ} {p0 p1 i : Fin n} {hne : p0 ≠ p1} {j : Fin 2}
    (h : pairIndex p0 p1 hne i = some j) : pairEmb p0 p1 hne j = i := by
  dsimp only [pairIndex] at h
  split_ifs at h with h0 h1
  · cases h
    exact h0.symm
  · cases h
    exact h1.symm

/-! ### Protocol and ideal-functionality pairwise lifting -/

/-- Lift a two-party protocol `π` into an `n`-party protocol running on distinct parties `p0` and
`p1` (`hne : p0 ≠ p1`). Every party `i ∉ {p0, p1}` is completely inert (`pure none` with no state
change), preserving honest-party state isolation and call budgets. -/
@[expose] def Protocol.embedPair {n : ℕ} {In Out NQ NR : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (π : Protocol 2 In Out NQ NR) : Protocol n In Out NQ NR :=
  fun κ C =>
    let M := π κ (pairCorrupt p0 p1 hne C)
    { State := M.State
      init := M.init
      handle
        | .inl (i, x) =>
          match pairIndex p0 p1 hne i with
          | some j => M.handle (.inl (j, x))
          | none => pure none
        | .inr q => M.handle (.inr q) }

/-- Lift a two-party ideal functionality `F` into an `n`-party ideal functionality running on
distinct parties `p0` and `p1` (`hne : p0 ≠ p1`), with all other parties inert (`pure none`). -/
@[expose] def IdealFunctionality.embedPair {n : ℕ} {In Out BackQ BackR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (F : IdealFunctionality 2 In Out BackQ BackR) :
    IdealFunctionality n In Out BackQ BackR where
  State := F.State
  init κ C := F.init κ (pairCorrupt p0 p1 hne C)
  onInput i x :=
    match pairIndex p0 p1 hne i with
    | some j => F.onInput j x
    | none => pure none
  onBackdoor := F.onBackdoor

/-- Inert parties (`i ≠ p0`, `i ≠ p1`) in `π.embedPair p0 p1 hne` return `pure none` without
reading or mutating the embedded two-party state. -/
@[simp] theorem Protocol.embedPair_handle_inl_of_ne {n : ℕ} {In Out NQ NR : Type}
    {p0 p1 i : Fin n} (hne : p0 ≠ p1) (h0 : i ≠ p0) (h1 : i ≠ p1)
    (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n)) (x : In) :
    (π.embedPair p0 p1 hne κ C).handle (.inl (i, x)) = pure none := by
  simp only [Protocol.embedPair, pairIndex_of_ne hne h0 h1]
  rfl

/-- Lifting an ideal functionality commutes with `IdealFunctionality.toProtocol`. -/
theorem IdealFunctionality.toProtocol_embedPair {n : ℕ} {In Out BackQ BackR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (F : IdealFunctionality 2 In Out BackQ BackR) :
    (F.embedPair p0 p1 hne).toProtocol = F.toProtocol.embedPair p0 p1 hne := by
  funext κ C
  dsimp only [IdealFunctionality.toProtocol, IdealFunctionality.embedPair, Protocol.embedPair]
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | bq
  · dsimp only
    cases pairIndex p0 p1 hne i with
    | none => exact ProbOracleComp.sample_pure (none, s)
    | some j => rfl
  · rfl

/-- Pairwise lifting preserves any polynomial call budget on a two-party protocol. -/
theorem Protocol.PolyBounded.embedPair {n : ℕ} {In Out NQ NR : Type}
    {π : Protocol 2 In Out NQ NR} {p : Polynomial ℕ} (h : π.PolyBounded p)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) : (π.embedPair p0 p1 hne).PolyBounded p := by
  intro κ C
  have hM := h κ (pairCorrupt p0 p1 hne C)
  refine ⟨hM.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [Protocol.embedPair]
    cases pairIndex p0 p1 hne i with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some j => exact hM.2 (.inl (j, x)) s
  · exact hM.2 (.inr nq) s

/-- Pairwise lifting preserves any polynomial call budget on a two-party ideal functionality. -/
theorem IdealFunctionality.embedPair_polyBounded {n : ℕ} {In Out BackQ BackR : Type}
    {F : IdealFunctionality 2 In Out BackQ BackR} {p : Polynomial ℕ}
    (h : F.toProtocol.PolyBounded p) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (F.embedPair p0 p1 hne).toProtocol.PolyBounded p := by
  rw [IdealFunctionality.toProtocol_embedPair]
  exact h.embedPair p0 p1 hne

/-! ### Dummy-adversary lifting and environment restriction -/

private def embedRoutedNetQ {n : ℕ} {In NQ : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    RoutedNetQ 2 In NQ → RoutedNetQ n In NQ
  | .inl (j, x) => .inl (pairEmb p0 p1 hne j, x)
  | .inr q => .inr q

private def liftRoutedProgram {n : ℕ} {In Out NQ NR α : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    ProbOracleComp (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR))) (.inl k))
      fun q => queryNet (embedRoutedNetQ p0 p1 hne q))
    prog

private def embedDummySim {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) :
    Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂) :=
  fun κ C =>
    let S := S_D κ (pairCorrupt p0 p1 hne C)
    { State := S.State
      init := S.init
      handle
        | .inl (i, x) => fun s =>
          match pairIndex p0 p1 hne i with
          | some j => liftRoutedProgram p0 p1 hne ((S.handle (.inl (j, x))).run s)
          | none => pure (.inl none, s)
        | .inr q => fun s => liftRoutedProgram p0 p1 hne ((S.handle (.inr q)).run s) }

private def restrictQuery {n : ℕ} {In Out NQ NR : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ) →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) q)
  | .inl (i, x) =>
    match pairIndex p0 p1 hne i with
    | some j => queryParty j x
    | none => pure none
  | .inr (.inl (i, x)) =>
    match pairIndex p0 p1 hne i with
    | some j => queryAdv (.inl (j, x))
    | none => pure (.inl none)
  | .inr (.inr q) => queryAdv (.inr q)

private def restrictPairEnv {n : ℕ} {In Out NQ NR : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) :
    Environment 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) :=
  fun κ z =>
    OracleComp.interpret
      (sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)))
          (.inl k))
        (restrictQuery p0 p1 hne))
      (Z κ z)

private theorem embedDummySim_isBounded {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {κ qD : ℕ} {C : Finset (Fin n)} (hM : (S_D κ (pairCorrupt p0 p1 hne C)).IsBounded qD) :
    ((embedDummySim p0 p1 hne S_D) κ C).IsBounded qD := by
  have hlift : ∀ {α : Type} {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂)
      (RoutedNetR Out NR₂)) α}, prog.IsQueryBounded qD →
      (liftRoutedProgram p0 p1 hne prog).IsQueryBounded qD := fun h =>
    h.interpret fun | .inl _ => .query _ | .inr _ => .query _
  refine ⟨hM.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [embedDummySim]
    cases pairIndex p0 p1 hne i with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some j => exact hlift (hM.2 (.inl (j, x)) s)
  · exact hlift (hM.2 (.inr nq) s)

private theorem embedDummySim_polyBounded {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {pD : Polynomial ℕ} (hS : S_D.PolyBounded pD) :
    (embedDummySim p0 p1 hne S_D).PolyBounded pD := fun κ C =>
  embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C))

private theorem restrictPairEnv_isQueryBounded {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {κ qZ : ℕ} {z : List Bool} (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (restrictPairEnv p0 p1 hne Z κ z) qZ := by
  refine hZ.interpret fun q => ?_
  rcases q with k | ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩⟩
  · exact .query _
  · dsimp only [sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i with
    | none => exact .pure _ 1
    | some _ => exact .query _
  · dsimp only [sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i with
    | none => exact .pure _ 1
    | some _ => exact .query _
  · exact .query _

private theorem restrictPairEnv_polyBounded {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) :
    (restrictPairEnv p0 p1 hne Z).PolyBounded pZ := fun κ z =>
  restrictPairEnv_isQueryBounded p0 p1 hne (hZ κ z)

private theorem run_eq_restrict {n : ℕ} {In Out NQ NR S : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (init : ProbComp S)
    (h₁ : (q : (Fin n × In) ⊕ RoutedNetQ n In NQ) → StateT S (ProbOracleComp OracleSpec.empty)
      (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) q))
    (h₂ : (q : (Fin 2 × In) ⊕ RoutedNetQ 2 In NQ) → StateT S (ProbOracleComp OracleSpec.empty)
      (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) q))
    (hstep : ∀ q s, (h₁ q).run s =
      (Machine.mk S init h₂).runFrom (restrictQuery p0 p1 hne q) s)
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    (Machine.mk S init h₁).run (Z κ z) =
      (Machine.mk S init h₂).run (restrictPairEnv p0 p1 hne Z κ z) := by
  dsimp only [Machine.run, Machine.link, restrictPairEnv]
  congr 1
  refine bind_congr fun s => congrArg (Prod.fst <$> ·) ?_
  have h := Machine.runFrom_interpret_intertwine
    (Machine.mk S init h₁) (Machine.mk S init h₂)
    ProbOracleComp.query (restrictQuery p0 p1 hne) (fun _ => True) Eq (Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _) s s rfl pure pure
    (fun _ _ _ hR => hR ▸ rfl)
    (fun q s₁ s₂ k₁ k₂ _ hR hcont => by
      subst hR
      erw [Machine.runFrom_query, hstep q s₁]
      exact bind_congr fun ⟨r, s'⟩ => hcont r s' s' rfl)
  have hsum : sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)))
        (.inl k))
      ProbOracleComp.query = OracleComp.query := funext fun q => by cases q <;> rfl
  rw [hsum, OracleComp.interpret_query_eq_self] at h
  erw [bind_pure, bind_pure] at h
  exact h

private theorem corruptRouter_embedPair_handle_eq {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ RoutedNetQ n In NQ)
    (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    ((corruptRouter C (π.embedPair p0 p1 hne κ C)).handle q).run s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).runFrom
        (restrictQuery p0 p1 hne q) s := by
  let C₂ := pairCorrupt p0 p1 hne C
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi]
        rfl
      · rw [corruptRouter_handle_inl_of_notMem C _ hi]
        simp only [Protocol.embedPair, hj]
        rfl
    | some j =>
      have hi_eq := pairEmb_of_pairIndex_eq_some hj
      have hmem : i ∈ C ↔ j ∈ C₂ := by
        rw [← hi_eq]
        exact (mem_pairCorrupt p0 p1 hne C j).symm
      dsimp only
      erw [Machine.runFrom_query]
      by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi,
          corruptRouter_handle_inl_of_mem C₂ _ (hmem.mp hi)]
        rfl
      · rw [corruptRouter_handle_inl_of_notMem C _ hi,
          corruptRouter_handle_inl_of_notMem C₂ _ (mt hmem.mpr hi)]
        simp only [Protocol.embedPair, hj]
        rfl
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
        simp only [Protocol.embedPair, hj]
        rfl
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
        rfl
    | some j =>
      have hi_eq := pairEmb_of_pairIndex_eq_some hj
      have hmem : i ∈ C ↔ j ∈ C₂ := by
        rw [← hi_eq]
        exact (mem_pairCorrupt p0 p1 hne C j).symm
      dsimp only
      erw [Machine.runFrom_query]
      by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem C _ hi,
          corruptRouter_handle_inr_inl_of_mem C₂ _ (hmem.mp hi)]
        simp only [Protocol.embedPair, hj]
        rfl
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi,
          corruptRouter_handle_inr_inl_of_notMem C₂ _ (mt hmem.mpr hi)]
        rfl
  · dsimp only [restrictQuery]
    erw [Machine.runFrom_query]
    rfl

private theorem exec_embedPair_dummy {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    exec (π.embedPair p0 p1 hne) (dummyAdversary n _ _) C Z κ z =
      exec π (dummyAdversary 2 _ _) (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z)
        κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  exact run_eq_restrict p0 p1 hne (π κ (pairCorrupt p0 p1 hne C)).init
    (corruptRouter C (π.embedPair p0 p1 hne κ C)).handle
    (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).handle
    (corruptRouter_embedPair_handle_eq p0 p1 hne π κ C) Z κ z

private theorem runFrom_corruptRouter_embedPair_liftRouted {n : ℕ} {In Out NQ NR α : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ NR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α)
    (s : (φ κ (pairCorrupt p0 p1 hne C)).State) :
    (corruptRouter C (φ.embedPair p0 p1 hne κ C)).runFrom
        (liftNet (liftRoutedProgram p0 p1 hne prog)) s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (φ κ (pairCorrupt p0 p1 hne C))).runFrom
        (liftNet prog) s := by
  let C₂ := pairCorrupt p0 p1 hne C
  dsimp only [liftNet, Machine.liftRightProgram, liftRoutedProgram]
  rw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  simp only [OracleComp.interpret_query]
  have h := Machine.runFrom_interpret_intertwine
    (corruptRouter C (φ.embedPair p0 p1 hne κ C))
    (corruptRouter C₂ (φ κ C₂))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))
      (Sum.inr (embedRoutedNetQ p0 p1 hne q)))
    (fun q => ProbOracleComp.query
      (spec := protocolSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) (Sum.inr q))
    (fun _ => True) Eq prog (.of_forall (fun q => by cases q <;> trivial) _) s s rfl pure pure
    (fun _ _ _ hR => hR ▸ rfl)
    (fun q s₁ s₂ k₁ k₂ _ hR hcont => by
      subst hR
      erw [Machine.runFrom_query, Machine.runFrom_query]
      have hstep :
          ((corruptRouter C (φ.embedPair p0 p1 hne κ C)).handle
              (.inr (embedRoutedNetQ p0 p1 hne q))).run s₁ =
            ((corruptRouter C₂ (φ κ C₂)).handle (.inr q)).run s₁ := by
        rcases q with ⟨j, x⟩ | bq
        · dsimp only [embedRoutedNetQ]
          have hmem : pairEmb p0 p1 hne j ∈ C ↔ j ∈ C₂ := (mem_pairCorrupt p0 p1 hne C j).symm
          by_cases hj : j ∈ C₂
          · rw [corruptRouter_handle_inr_inl_of_mem C _ (hmem.mpr hj),
              corruptRouter_handle_inr_inl_of_mem C₂ _ hj]
            simp only [Protocol.embedPair, pairIndex_pairEmb]
            rfl
          · rw [corruptRouter_handle_inr_inl_of_notMem C _ (mt hmem.mp hj),
              corruptRouter_handle_inr_inl_of_notMem C₂ _ hj]
            rfl
        · rfl
      rw [hstep]
      exact bind_congr fun ⟨r, s'⟩ => hcont r s' s' rfl)
  erw [bind_pure, bind_pure] at h
  exact h

private theorem execMachine_embedPair_handle_eq {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ₁)
    (s : (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).State) :
    ((execMachine (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) κ C).handle q).run s =
      (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).runFrom (restrictQuery p0 p1 hne q) s := by
  let C₂ := pairCorrupt p0 p1 hne C
  rcases s with ⟨sS, sφ⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C
      · erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
        rfl
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
        simp only [Protocol.embedPair, hj]
        rfl
    | some j =>
      have hi_eq := pairEmb_of_pairIndex_eq_some hj
      have hmem : i ∈ C ↔ j ∈ C₂ := by
        rw [← hi_eq]
        exact (mem_pairCorrupt p0 p1 hne C j).symm
      dsimp only
      erw [Machine.runFrom_query]
      by_cases hi : i ∈ C
      · erw [execMachine_handle_inl_of_mem _ _ _ _ hi,
          execMachine_handle_inl_of_mem _ _ _ _ (hmem.mp hi)]
        rfl
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi,
          execMachine_handle_inl_of_notMem _ _ _ _ (mt hmem.mpr hi)]
        simp only [Protocol.embedPair, hj]
        rfl
  · dsimp only [restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      erw [execMachine_handle_inr]
      simp only [embedDummySim, hj, StateT.run, liftNet, Machine.liftRightProgram_pure]
      rfl
    | some j =>
      dsimp only
      erw [Machine.runFrom_query, execMachine_handle_inr, execMachine_handle_inr]
      simp only [embedDummySim, hj, StateT.run]
      exact congrArg (_ <$> ·) (runFrom_corruptRouter_embedPair_liftRouted p0 p1 hne φ κ C _ sφ)
  · dsimp only [restrictQuery]
    erw [Machine.runFrom_query, execMachine_handle_inr, execMachine_handle_inr]
    simp only [embedDummySim, StateT.run]
    exact congrArg (_ <$> ·) (runFrom_corruptRouter_embedPair_liftRouted p0 p1 hne φ κ C _ sφ)

private theorem exec_embedPair_sim {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁))
    (κ : ℕ) (z : List Bool) :
    exec (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) C Z κ z =
      exec φ S_D (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z :=
  run_eq_restrict p0 p1 hne
    (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).init
    (execMachine (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S_D) κ C).handle
    (execMachine φ S_D κ (pairCorrupt p0 p1 hne C)).handle
    (execMachine_embedPair_handle_eq p0 p1 hne φ S_D κ C) Z κ z

/-! ### Lifting UC emulation and realization -/

/-- Pointwise concrete dummy-adversary lifting for `embedPair`: if a simulator `S_D` of
per-activation budget `qD` achieves advantage `≤ ν C₂ κ qZ` whenever `hadv` holds over all
two-party corruption sets `C₂ : Finset (Fin 2)` and uniformly `qZ`-bounded two-party environments
`Z₂` (`∀ κ z, OracleComp.IsQueryBounded (Z₂ κ z) qZ`), then the lifted simulator preserves
per-activation budget `qD` and achieves advantage `≤ ν (pairCorrupt p0 p1 hne C) κ qZ` at `C`
against every `n`-party environment `Z` satisfying `OracleComp.IsQueryBounded (Z κ z) qZ`. -/
theorem exists_embedPair_dummy_of_pointwise {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    {qD : ℕ → ℕ} (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    {ν : Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hadv : ∀ C₂ Z₂ qZ, (∀ κ z, OracleComp.IsQueryBounded (Z₂ κ z) qZ) →
      ∀ κ z, advantage π φ (dummyAdversary 2 _ _) S_D C₂ Z₂ κ z ≤ ν C₂ κ qZ) :
    ∃ S_out : Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
        (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂),
      (∀ κ C, (S_out κ C).IsBounded (qD κ)) ∧
        ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
          advantage (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) (dummyAdversary n _ _) S_out
            C Z κ z ≤ ν (pairCorrupt p0 p1 hne C) κ qZ := by
  refine ⟨embedDummySim p0 p1 hne S_D, fun κ C =>
      embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C)),
    fun C Z qZ κ z hZ => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (fun _ _ => restrictPairEnv p0 p1 hne Z κ z) qZ
    (fun _ _ => restrictPairEnv_isQueryBounded p0 p1 hne hZ) κ z

/-- Pointwise dummy-adversary lifting under `Protocol.embedPair` without an environment query
bound: preserves simulator budget `qD` and maps corruption sets along `pairCorrupt p0 p1 hne`. -/
theorem exists_embedPair_dummy_of_pointwise_unbounded {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    (S_D : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    {qD : ℕ → ℕ} (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    {ν : Finset (Fin 2) → ℕ → ℝ≥0}
    (hadv : ∀ C₂ Z₂ κ z, advantage π φ (dummyAdversary 2 _ _) S_D C₂ Z₂ κ z ≤ ν C₂ κ) :
    ∃ S_out : Adversary n (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)
        (RoutedNetQ n In NQ₂) (RoutedNetR Out NR₂),
      (∀ κ C, (S_out κ C).IsBounded (qD κ)) ∧
        ∀ C Z κ z, advantage (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
          (dummyAdversary n _ _) S_out C Z κ z ≤ ν (pairCorrupt p0 p1 hne C) κ := by
  refine ⟨embedDummySim p0 p1 hne S_D, fun κ C =>
      embedDummySim_isBounded p0 p1 hne (hS κ (pairCorrupt p0 p1 hne C)),
    fun C Z κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z

/-- Pairwise lifting preserves concrete dummy-adversary UC emulation with unchanged simulator call
budget and error bound. -/
theorem EmulatesDummyWithin.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) pD ε := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨embedDummySim p0 p1 hne S_D, embedDummySim_polyBounded p0 p1 hne hS,
    fun C Z pZ hZ κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hadv (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) pZ
    (restrictPairEnv_polyBounded p0 p1 hne hZ) κ z

/-- Pairwise lifting preserves concrete UC emulation against arbitrary budgeted adversaries. -/
theorem EmulatesWithin.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (compSimPoly (g.comp (Polynomial.X + 1))) (fun pA pZ => ε 1 (absorbPoly pZ pA)) :=
  (h.emulatesDummyWithin_comp.embedPair hne).emulatesWithin

/-- Pairwise lifting preserves concrete UC realization of an ideal functionality. -/
theorem RealizesWithin.embedPair {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    {π : Protocol 2 In Out NQ NR} {F : IdealFunctionality 2 In Out BackQ BackR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : RealizesWithin π F g ε) :
    RealizesWithin (π.embedPair p0 p1 hne) (F.embedPair p0 p1 hne)
      (compSimPoly (g.comp (Polynomial.X + 1))) (fun pA pZ => ε 1 (absorbPoly pZ pA)) := by
  rw [RealizesWithin, IdealFunctionality.toProtocol_embedPair]
  exact EmulatesWithin.embedPair hne h

/-- Pairwise lifting preserves asymptotic call-bounded UC emulation. -/
theorem Emulates.embedPair {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : Emulates π φ) :
    Emulates (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  rw [emulates_iff_emulatesDummy] at h ⊢
  obtain ⟨S_D, pD, hS, hadv⟩ := h
  refine ⟨embedDummySim p0 p1 hne S_D, pD, embedDummySim_polyBounded p0 p1 hne hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun C Z hZ κ z => ?_⟩
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact hbound (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z)
    (restrictPairEnv_polyBounded p0 p1 hne hZ) κ z

/-- Pairwise lifting preserves asymptotic call-bounded UC realization. -/
theorem Realizes.embedPair {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    {π : Protocol 2 In Out NQ NR} {F : IdealFunctionality 2 In Out BackQ BackR}
    {p0 p1 : Fin n} (hne : p0 ≠ p1) (h : Realizes π F) :
    Realizes (π.embedPair p0 p1 hne) (F.embedPair p0 p1 hne) := by
  rw [Realizes, IdealFunctionality.toProtocol_embedPair]
  exact Emulates.embedPair hne h

/-! ### Checked boundary and non-vacuity witness (`n = 3`, `p0 = 0`, `p1 = 2`) -/

private def echoPairFunc : IdealFunctionality 2 Bool Bool Unit Unit where
  State := Option Bool
  init _ _ := pure none
  onInput i x s :=
    if i = 0 then pure (none, some x) else pure (s, s)
  onBackdoor _ s := pure ((), s)

private example :
    let F₃ := echoPairFunc.embedPair (0 : Fin 3) (2 : Fin 3) (by decide)
    -- Inert middle party `1` leaves state unchanged and returns `none`.
    ((F₃.onInput 1 true).run none = pure (none, none)) ∧
    -- Active party `0` writes `true`, inert party `1` returns `none`, party `2` reads `some true`.
    ((F₃.onInput 0 true).run none = pure (none, some true)) ∧
    ((F₃.onInput 1 false).run (some true) = pure (none, some true)) ∧
    ((F₃.onInput 2 false).run (some true) = pure (some true, some true)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private example :
    Realizes (echoPairFunc.toProtocol.embedPair (0 : Fin 3) (2 : Fin 3) (by decide))
      (echoPairFunc.embedPair (0 : Fin 3) (2 : Fin 3) (by decide)) :=
  Realizes.embedPair (by decide) (Emulates.refl echoPairFunc.toProtocol)

end Cslib.Crypto.Protocols.UC
