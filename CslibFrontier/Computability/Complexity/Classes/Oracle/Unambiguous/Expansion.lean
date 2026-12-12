/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TermCertificates

/-!
# Expanding clocked oracle computations into signed terms

A variable answer reads one address. When the address is enabled, this is either
preserved on going back to the base or witnessed by a cheaper clocked computation.
A run of clock `t` then has a signed certificate of width at most `t²`. It also
forces the same output at the base when all signed pairs match ignoring enablement.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Turing.MultiTapeTM

variable {A : Type*} {V : A → Type*} {ι : Type*}

private def Cert (e : (∀ a, V a) → Finset ι → A → Bool) (live : A → Prop)
    (X : ∀ a, V a) (Y T : Finset ι) (n : ℕ) (P : (∀ a, V a) → Finset ι → Prop) : Prop :=
  ∃ t : Term V, #t.pos + #t.neg ≤ n ∧ (∀ a ∈ t.addresses, live a) ∧ t.Holds X (e X Y) ∧
    ∀ Z D, (t.Holds Z (e Z D) ∨ (D = T ∧ t.Holds Z (fun _ => true))) → P Z D

variable {e : (∀ a, V a) → Finset ι → A → Bool} {live : A → Prop}
    {X : ∀ a, V a} {Y T : Finset ι} {n k : ℕ} {P Q : (∀ a, V a) → Finset ι → Prop}

private theorem Cert.mono (h : Cert e live X Y T n P) (hn : n ≤ k)
    (hp : ∀ Z D, P Z D → Q Z D) : Cert e live X Y T k Q := by
  obtain ⟨t, hs, hl, hh, hf⟩ := h
  exact ⟨t, hs.trans hn, hl, hh, fun Z D hd => hp Z D (hf Z D hd)⟩

private theorem Cert.const (hp : ∀ Z D, P Z D) : Cert e live X Y T n P := by
  refine ⟨⟨∅, ∅⟩, by simp, ?_, by simp [Term.Holds], fun Z D _ => hp Z D⟩
  simp [Term.addresses]

private theorem Cert.combine (h : Cert e live X Y T n P) (g : Cert e live X Y T k Q) :
    Cert e live X Y T (n+k) (fun Z D => P Z D ∧ Q Z D) := by
  classical
  obtain ⟨t, hs, hl, hh, hf⟩ := h
  obtain ⟨u, us, ul, uh, uf⟩ := g
  let v : Term V := ⟨t.pos ∪ u.pos, t.neg ∪ u.neg⟩
  have he (Z : ∀ a, V a) (b : A → Bool) :
      v.Holds Z b ↔ t.Holds Z b ∧ u.Holds Z b := by
    simp only [v, Term.Holds, forall_mem_union]
    tauto
  refine ⟨v, ?_, ?_, (he X _).mpr ⟨hh, uh⟩, fun Z D hD => ?_⟩
  · have h₁ := card_union_le t.pos u.pos
    have h₂ := card_union_le t.neg u.neg
    unfold v
    dsimp only
    omega
  · have heq : v.addresses = t.addresses ∪ u.addresses := by
      simp only [Term.addresses, v, image_union]
      ac_rfl
    rw [heq, forall_mem_union]
    exact ⟨hl, ul⟩
  · rcases hD with hD | ⟨rfl, hD⟩
    · exact ⟨hf Z _ (.inl ((he Z _).mp hD).1), uf Z _ (.inl ((he Z _).mp hD).2)⟩
    exact ⟨hf Z _ (.inr ⟨rfl, ((he Z _).mp hD).1⟩), uf Z _ (.inr ⟨rfl, ((he Z _).mp hD).2⟩)⟩

private theorem cert_queries (l : List (Unit × List Bool)) (c : ℕ)
    (Q : List Bool → (∀ a, V a) → Finset ι → Prop)
    (h : ∀ q ∈ l, Cert e live X Y T c (Q q.2)) :
    Cert e live X Y T (l.length * c) (fun Z D => ∀ q ∈ l, Q q.2 Z D) := by
  induction l with
  | nil => exact .const (by simp)
  | cons q l ih =>
    refine ((h q List.mem_cons_self).combine (ih fun r hr => h r (List.mem_cons_of_mem _ hr))).mono
      (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]) ?_
    exact fun Z D ⟨h₁, h₂⟩ => List.forall_mem_cons.mpr ⟨h₁, h₂⟩

/-- Acceptance of a fixed run when the array is `X` and the erasure set is `Y`. -/
@[expose] noncomputable def runBit (O : (∀ a, V a) → Finset ι → Set (List Bool))
    (M : ClockedOracleMachine) (x : List Bool) (X : ∀ a, V a) (Y : Finset ι) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle (O X Y)) (M.accept x)

/-- Every answer up to the horizon is constant or reads one possibly complemented
presence bit. Enabled addresses either stay enabled on fewer erasures (rows), or have
a witnessing computation whose squared clock fits strictly inside the query (codes). -/
@[expose] def RankedQueries (O : (∀ a, V a) → Finset ι → Set (List Bool))
    (e : (∀ a, V a) → Finset ι → A → Bool) (live : A → Prop) (m : ℕ) : Prop :=
  ∀ w : List Bool, w.length ≤ m →
    (∀ X Y Z D, w ∈ O Z D ↔ w ∈ O X Y) ∨
    ∃ p : Σ a, V a, live p.1 ∧
      (∀ X Y Z D, ((e Z D p.1 = true ∧ Z p.1 = p.2) ↔ (e X Y p.1 = true ∧ X p.1 = p.2)) →
        (w ∈ O Z D ↔ w ∈ O X Y)) ∧
      ∀ X Y, e X Y p.1 = true →
        (∀ Z T, T ⊆ Y → e Z T p.1 = true) ∨
        ∃ (M : ClockedOracleMachine) (x : List Bool), (M.clock x.length) ^ 2 < w.length ∧
          ∀ Z D, runBit O M x Z D = runBit O M x X Y → e Z D p.1 = true

private theorem cert_presence (p : Σ a, V a) (hp : live p.1) (hn : 0 < n)
    (hen : e X Y p.1 = true →
      Cert e live X Y T (n - 1) (fun Z D => D = T → e Z D p.1 = true)) :
    Cert e live X Y T n fun Z D =>
      (e Z D p.1 = true ∧ Z p.1 = p.2) ↔ (e X Y p.1 = true ∧ X p.1 = p.2) := by
  by_cases h : e X Y p.1 = true ∧ X p.1 = p.2
  · have hc : Cert e live X Y T 1
        (fun Z D => (e Z D p.1 = true ∨ D = T) ∧ Z p.1 = p.2) := by
      refine ⟨⟨{p}, ∅⟩, by simp, by simpa [Term.addresses] using hp,
        by simpa [Term.Holds] using h, fun Z D hh => ?_⟩
      simp only [Term.Holds, mem_singleton, forall_eq, notMem_empty, false_implies,
        implies_true, and_true, true_and] at hh
      tauto
    refine (hc.combine (hen h.1)).mono (by omega) ?_
    rintro Z D ⟨⟨he, hz⟩, ht⟩
    exact iff_of_true ⟨he.elim id ht, hz⟩ h
  refine ⟨⟨∅, {p}⟩, by simpa using Nat.succ_le_of_lt hn, by simpa [Term.addresses] using hp,
    by simpa [Term.Holds] using h, fun Z D hh => iff_of_false ?_ h⟩
  rintro ⟨he, hz⟩
  rcases hh with hh | ⟨_, hh⟩
  · exact hh.2 p (mem_singleton_self _) ⟨he, hz⟩
  exact hh.2 p (mem_singleton_self _) ⟨rfl, hz⟩

variable {O : (∀ a, V a) → Finset ι → Set (List Bool)} {m : ℕ}

private theorem cert_run (h : RankedQueries O e live m) (hT : T ⊆ Y)
    (M : ClockedOracleMachine) (x : List Bool) (hc : M.clock x.length ≤ n) (hm : n ≤ m) :
    Cert e live X Y T (n ^ 2) (fun Z D => runBit O M x Z D = runBit O M x X Y) := by
  induction n using Nat.strong_induction_on generalizing M x with
  | ind n ih =>
    let l := OracleComp.queriesWith (languageOracle (O X Y)) (M.run x)
    have hlen : l.length ≤ n := (M.length_queriesWith_run_le x _).trans hc
    let Q := fun w Z D => w ∈ O Z D ↔ w ∈ O X Y
    have hq : ∀ q ∈ l, Cert e live X Y T n (Q q.2) := by
      intro q hq
      have hw := (M.length_le_of_mem_queriesWith_run x _ q hq).trans hc
      have hn : 0 < n := (List.length_pos_of_mem hq).trans_le hlen
      rcases h q.2 (hw.trans hm) with hf | ⟨p, hp, hread, he⟩
      · exact .const (hf X Y)
      refine (cert_presence p hp hn ?_).mono le_rfl (hread X Y)
      intro ha
      rcases he X Y ha with hg | ⟨N, y, hcost, hg⟩
      · exact .const (fun Z _ hD => hD.symm ▸ hg Z T hT)
      have hs := hcost.trans_le hw
      have ht := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt hs
      exact (ih _ ht N y le_rfl (ht.le.trans hm)).mono (by omega)
        (fun Z D hv _ => hg Z D hv)
    refine (cert_queries l n Q hq).mono (by rw [sq]; exact Nat.mul_le_mul_right _ hlen) ?_
    intro Z D hz
    exact (interpret_languageOracle_congr (M.accept x) (A := O X Y) (B := O Z D)
      (by rw [ClockedOracleMachine.queriesWith_accept]; exact hz)).1

/-- A positive test has an accepting path of clock at most `m`. Reproducing the output
of this one path suffices. This covers an existential block and a negated universal block. -/
@[expose] def HasPath (O : (∀ a, V a) → Finset ι → Set (List Bool))
    (test : (∀ a, V a) → Finset ι → Bool) (m : ℕ) : Prop :=
  ∀ X Y, test X Y = true →
    ∃ (M : ClockedOracleMachine) (x : List Bool), M.clock x.length ≤ m ∧
      ∀ Z D, runBit O M x Z D = runBit O M x X Y → test Z D = true

/-- At each base `T`, the expansion of a test with clock `m` has width at most `m²`.
It uses only live addresses and is fixed before sampling the array. On a rejecting
base every active term has a matching negative pair. -/
theorem RankedQueries.exists_expansion [Finite (Σ a, V a)] (h : RankedQueries O e live m)
    {test : (∀ a, V a) → Finset ι → Bool} (hr : HasPath O test m) (T : Finset ι) :
    ∃ F : Finset (Term V), (∀ t ∈ F, #t.pos + #t.neg ≤ m ^ 2) ∧
      (∀ t ∈ F, Disjoint t.pos t.neg) ∧
      (∀ t ∈ F, ∀ a ∈ t.addresses, live a) ∧
      (∀ X Y, T ⊆ Y → (test X Y = true ↔ ∃ t ∈ F, t.Holds X (e X Y))) ∧
      ∀ X, test X T = false → ∀ t ∈ F, t.Active X → (t.hits X).Nonempty := by
  classical
  let := Fintype.ofFinite (Σ a, V a)
  let : Fintype (Term V) := Fintype.ofInjective (fun t => (t.pos, t.neg))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)
  let F := univ.filter fun t : Term V =>
    #t.pos + #t.neg ≤ m ^ 2 ∧ Disjoint t.pos t.neg ∧ (∀ a ∈ t.addresses, live a) ∧
      ∀ Z D, (t.Holds Z (e Z D) ∨ (D = T ∧ t.Holds Z (fun _ => true))) → test Z D = true
  refine ⟨F, fun _ ht => (mem_filter.mp ht).2.1, fun _ ht => (mem_filter.mp ht).2.2.1,
    fun _ ht => (mem_filter.mp ht).2.2.2.1, ?_, ?_⟩
  · intro X Y hT
    constructor
    · intro hy
      obtain ⟨M, x, hm, hf⟩ := hr X Y hy
      obtain ⟨t, hs, hl, hh, hg⟩ := cert_run (X := X) h hT M x hm le_rfl
      have hd : Disjoint t.pos t.neg :=
        disjoint_left.mpr fun p hp hn => hh.2 p hn (hh.1 p hp)
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hs, hd, hl, fun Z D H => hf Z D (hg Z D H)⟩, hh⟩
    rintro ⟨t, ht, hh⟩
    exact (mem_filter.mp ht).2.2.2.2 X Y (.inl hh)
  intro X hx t ht ha
  by_contra hn
  apply Bool.eq_false_iff.mp hx
  refine (mem_filter.mp ht).2.2.2.2 X T (.inr ⟨rfl, fun p hp => ⟨rfl, ha p hp⟩, ?_⟩)
  rintro ⟨a, y⟩ hp ⟨_, he⟩
  change X a = y at he
  subst y
  exact hn ⟨a, Term.mem_hits.mpr hp⟩

end Cslib.Complexity.HiddenValues
