/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Password
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel

/-!
# A finite range of variable password instances as a layered model

Only instances of ranks between the new input length `n` and the computation horizon `u`
can vary. Grouping open instances by doubly-exponential rank layers `n^(2^ℓ) ≤ r < n^(2^(ℓ+1))`
realizes the password oracle and candidate tests as a `HiddenValues.Model` of `d + 1` layers
and width `u`.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset Turing.MultiTapeTM Polynomial HiddenValues

/-- Rank includes time, tag, and input length. -/
@[expose] noncomputable def rank (v : Verifier) (x : List Bool) : ℕ :=
  v.machine.clock (2 * x.length + 1 + v.bound.eval x.length) + x.length + tag v + 1

/-- The free parameters at the current stage only include this range of instances. -/
abbrev Instance (n u : ℕ) :=
  {p : Verifier × List Bool // n ≤ rank p.1 p.2 ∧ rank p.1 p.2 ≤ u}

/-- The password has quadratically more bits than the rank. -/
theorem size_eq (v : Verifier) (x : List Bool) :
    (size v).eval x.length = 3 * rank v x ^ 2 := by
  simp [size, rank, ClockedOracleMachine.clock]

variable {ι : Type} {W : ι → Type} {n u : ℕ}

/-- An address denotes either an exceptional row or a password instance. -/
abbrev Address (ι : Type) (n u : ℕ) := ι ⊕ Instance n u

/-- A row holds a column, and an instance holds a password of exactly its coded length. -/
@[expose] def Value (W : ι → Type) {n u : ℕ} : Address ι n u → Type
  | .inl i => W i
  | .inr p => Fin ((size p.val.1).eval p.val.2.length) → Bool

/-- The array of independent choices for the entire stage. -/
abbrev Choices (W : ι → Type) (n u : ℕ) := ∀ a : Address ι n u, Value W a

open Classical in
/-- The suffix `f (i, y)` locates column `y` in row `i` of the free block.
The exceptional bit is `pol` and every other bit is its complement. -/
@[expose] noncomputable def stage (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n u) (Y : Finset ι) (i : ℕ) : Block :=
  if i < n then b i else
    ⟨{x | i = n ∧ ((∃ p, f p = x ∧ p.1 ∉ Y ∧ X (.inl p.1) = p.2) ↔ pol = true)},
      fun v x j => if h : n ≤ rank v x ∧ rank v x ≤ u then
        if hj : j < (size v).eval x.length then
          X (.inr ⟨(v, x), h⟩) ⟨j, hj⟩ else false else false⟩

/-- All previously chosen blocks below the current length are preserved. -/
theorem stage_lt (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n u) (Y : Finset ι) {i : ℕ} (hi : i < n) :
    stage b f pol X Y i = b i := by
  simp [stage, hi]

variable (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)

/-- Membership of a row suffix is precisely the exceptional-column test. -/
theorem stage_row (hf : Function.Injective f) (X : Choices W n u) (Y : Finset ι)
    (p : Σ i, W i) (hp : (f p).length + 1 = n) :
    false :: f p ∈ oracle (stage b f pol X Y) ↔
      ((p.1 ∉ Y ∧ X (.inl p.1) = p.2) ↔ pol = true) := by
  classical
  rw [mem_free, hp]
  simp only [stage, Nat.lt_irrefl, ↓reduceIte, Set.mem_ofPred, true_and]
  refine iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨q, hq, hy⟩
    exact hf hq ▸ hy
  exact fun h => ⟨p, rfl, h⟩

private theorem rank_le_size (v : Verifier) (x : List Bool) :
    rank v x ≤ (size v).eval x.length := by
  rw [size_eq]
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (rank v x)
  omega

/-- Reading a password in the chosen range recovers its array coordinate. -/
private theorem stage_password (X : Choices W n u) (Y : Finset ι) (p : Instance n u) :
    password (stage b f pol X Y) p.val.1 p.val.2 = List.ofFn (X (.inr p)) := by
  classical
  have hn := p.property.1.trans (rank_le_size p.val.1 p.val.2)
  unfold password
  congr 1
  funext i
  simp only [stage, ite_eq_right (not_lt.mpr hn), dite_eq_left p.property, dite_eq_left i.isLt]

open Classical in
/-- Rows can be erased directly. A code is enabled by its original verifier. -/
@[expose] noncomputable def enabled (X : Choices W n u) (Y : Finset ι) :
    Address ι n u → Bool
  | .inl i => decide (i ∉ Y)
  | .inr p => decide (accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2)

/-- Acceptance of a clocked machine run on `oracle (stage b f pol X Y)`. -/
@[expose] noncomputable def runBit (M : ClockedOracleMachine) (x : List Bool)
    (X : Choices W n u) (Y : Finset ι) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle (oracle (stage b f pol X Y))) (M.accept x)

/-- The clock on every legal witness for an instance is smaller than the rank. -/
private theorem clock_lt_rank (v : Verifier) (x w : List Bool)
    (hw : w.length = v.bound.eval x.length) :
    v.machine.clock (encProd encBits encBits (x, w)).length < rank v x := by
  simp only [length_encProd, encBits_apply, hw, rank]
  omega

private theorem fixed_short (X Z : Choices W n u) (Y D : Finset ι) (s : List Bool)
    (hs : s.length < n) :
    s ∈ oracle (stage b f pol X Y) ↔ s ∈ oracle (stage b f pol Z D) :=
  mem_congr (m := s.length) (fun _ hi =>
    (stage_lt _ _ _ _ _ (hi.trans_lt hs)).trans (stage_lt _ _ _ _ _ (hi.trans_lt hs)).symm) s le_rfl

private theorem fixed_old (v : Verifier) (x y : List Bool) (hr : rank v x < n)
    (X Z : Choices W n u) (Y D : Finset ι) :
    request v (x, y) ∈ oracle (stage b f pol X Y) ↔
      request v (x, y) ∈ oracle (stage b f pol Z D) := by
  have he : password (stage b f pol X Y) v x = password (stage b f pol Z D) v x := by
    by_cases h : (size v).eval x.length < n
    · simp only [password, stage_lt _ _ _ _ _ h]
    have hn : ¬(n ≤ rank v x ∧ rank v x ≤ u) := fun hp => hr.not_ge hp.1
    simp only [password, stage, ite_eq_right h, dite_eq_right hn]
  rw [request_iff, request_iff, he]
  exact and_congr_right fun _ => accepts_congr v x fun w hw s hs =>
    fixed_short b f pol X Z Y D s (hs.trans_lt ((clock_lt_rank v x w hw).trans hr))

/-- Every query of length at most `u` is either constant across all `(X, Y)` or reads a
single `(a, y)` pair whose rank (if a password) satisfies `3 * rank^2 ≤ s.length`. -/
private theorem query_classify (hf : Function.Injective f) (s : List Bool) (hs : s.length ≤ u) :
    (∀ (X : Choices W n u) (Y : Finset ι) (Z : Choices W n u) (D : Finset ι),
      s ∈ oracle (stage b f pol Z D) ↔ s ∈ oracle (stage b f pol X Y)) ∨
    ∃ p : Σ a : Address ι n u, Value W a,
      (match p.1 with | .inl _ => True | .inr q => 3 * rank q.val.1 q.val.2 ^ 2 ≤ s.length) ∧
      ∀ (X : Choices W n u) (Y : Finset ι) (Z : Choices W n u) (D : Finset ι),
        ((enabled b f pol Z D p.1 = true ∧ Z p.1 = p.2) ↔
          (enabled b f pol X Y p.1 = true ∧ X p.1 = p.2)) →
        (s ∈ oracle (stage b f pol Z D) ↔ s ∈ oracle (stage b f pol X Y)) := by
  classical
  by_cases h : ∃ (B : Choices W n u) (E : Finset ι), s ∈ oracle (stage b f pol B E)
  case neg =>
    exact .inl fun X Y Z D => iff_of_false
      (fun hz => h ⟨Z, D, hz⟩) (fun hx => h ⟨X, Y, hx⟩)
  obtain ⟨B, E, hb⟩ := h
  rcases (mem_iff _ _).mp hb with ⟨x, rfl, hx⟩ | ⟨v, x, rfl, _⟩
  · by_cases hlen : x.length + 1 < n
    · exact .inl fun X Y Z D => fixed_short b f pol Z X D Y _ hlen
    simp only [List.length_cons, stage, ite_eq_right hlen, Set.mem_ofPred] at hx
    by_cases hi : ∃ p, f p = x
    · obtain ⟨p, rfl⟩ := hi
      refine .inr ⟨⟨.inl p.1, p.2⟩, trivial, fun X Y Z D hread => ?_⟩
      rw [stage_row _ _ _ hf _ _ _ hx.1, stage_row _ _ _ hf _ _ _ hx.1]
      exact iff_congr (by simpa only [enabled, decide_eq_true_iff] using hread) Iff.rfl
    have no (X : Choices W n u) (Y : Finset ι) :
        false :: x ∈ oracle (stage b f pol X Y) ↔ (False ↔ pol = true) := by
      rw [mem_free]
      simp only [stage, ite_eq_right hlen, Set.mem_ofPred]
      rw [and_iff_right hx.1]
      exact iff_congr (iff_false_intro fun ⟨p, hp, _⟩ => hi ⟨p, hp⟩) Iff.rfl
    exact .inl fun X Y Z D => (no Z D).trans (no X Y).symm
  by_cases hr : rank v x < n
  · exact .inl fun X Y Z D => fixed_old b f pol v x _ hr Z X D Y
  have hsize : 3 * rank v x ^ 2 ≤ (request v (x, password (stage b f pol B E) v x)).length := by
    simp only [request, length_encProd, encBits_apply, List.length_cons, password_length, size_eq]
    omega
  have hle : rank v x ≤ u :=
    (rank_le_size v x).trans (by rw [size_eq]; exact hsize.trans hs)
  let p : Instance n u := ⟨(v, x), le_of_not_gt hr, hle⟩
  refine .inr ⟨⟨.inr p, B (.inr p)⟩, hsize, fun X Y Z D hread => ?_⟩
  have read (U : Choices W n u) (F : Finset ι) :
      request v (x, password (stage b f pol B E) v x) ∈ oracle (stage b f pol U F) ↔
        enabled b f pol U F (.inr p) = true ∧ U (.inr p) = B (.inr p) := by
    rw [request_iff, show password (stage b f pol U F) v x = _ from stage_password b f pol U F p,
      show password (stage b f pol B E) v x = _ from stage_password b f pol B E p]
    simp only [enabled, decide_eq_true_iff]
    exact and_comm.trans (and_congr_right fun _ => List.ofFn_injective.eq_iff.trans eq_comm)
  exact (read Z D).trans (hread.trans (read X Y).symm)

/-- A single clocked run of clock `≤ c ≤ u` at `(X, Y)` yields a term of width `≤ c`
using only rows and password instances `q` with `3 * rank(q)^2 ≤ c`. -/
private theorem exists_term_of_run (hf : Function.Injective f) {c : ℕ} (hcu : c ≤ u)
    (M : ClockedOracleMachine) (x : List Bool) (hc : M.clock x.length ≤ c)
    (X : Choices W n u) (Y : Finset ι) :
    ∃ τ : Term (Value W), #τ.pos + #τ.neg ≤ c ∧
      (∀ a ∈ τ.addresses, match a with
        | .inl _ => True
        | .inr q => 3 * rank q.val.1 q.val.2 ^ 2 ≤ c) ∧
      τ.Holds X (enabled b f pol X Y) ∧
      ∀ Z D, τ.Holds Z (enabled b f pol Z D) → runBit b f pol M x Z D = runBit b f pol M x X Y := by
  classical
  let l := OracleComp.queriesWith (languageOracle (oracle (stage b f pol X Y))) (M.run x)
  have hlen : l.length ≤ c := (M.length_queriesWith_run_le x _).trans hc
  have hstep : ∀ k : List (Unit × List Bool),
      (∀ q ∈ k, q.2.length ≤ c) →
      ∃ τ : Term (Value W), #τ.pos + #τ.neg ≤ k.length ∧
        (∀ a ∈ τ.addresses, match a with
          | .inl _ => True
          | .inr q => 3 * rank q.val.1 q.val.2 ^ 2 ≤ c) ∧
        τ.Holds X (enabled b f pol X Y) ∧
        ∀ Z D, τ.Holds Z (enabled b f pol Z D) →
          ∀ q ∈ k, q.2 ∈ oracle (stage b f pol Z D) ↔ q.2 ∈ oracle (stage b f pol X Y) := by
    intro k
    induction k with
    | nil =>
      intro _
      exact ⟨⟨∅, ∅⟩, by simp, by simp [Term.addresses], by simp [Term.Holds], by simp⟩
    | cons q qs ih =>
      intro hq
      have hq0 : q.2.length ≤ c := hq q List.mem_cons_self
      obtain ⟨τ', hw', haddr', hh', hcongr'⟩ := ih fun r hr => hq r (List.mem_cons_of_mem _ hr)
      rcases query_classify b f pol hf q.2 (hq0.trans hcu) with hconst | ⟨p, hprank, hpread⟩
      · exact ⟨τ', hw'.trans (Nat.le_succ _), haddr', hh', fun Z D hZ r hr => by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hconst X Y Z D
          · exact hcongr' Z D hZ r hr'⟩
      · by_cases hpos : enabled b f pol X Y p.1 = true ∧ X p.1 = p.2
        · let τ : Term (Value W) := ⟨insert p τ'.pos, τ'.neg⟩
          refine ⟨τ, ?_, ?_, ?_, ?_⟩
          · have := card_insert_le p τ'.pos
            simp only [τ, List.length_cons]; omega
          · intro a ha
            rcases Term.mem_addresses.mp ha with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
            · rcases mem_insert.mp hr with rfl | hr'
              · cases hp1 : r.1 with
                | inl _ => trivial
                | inr q' => rw [hp1] at hprank; exact hprank.trans hq0
              · exact haddr' r.1 (Term.mem_addresses_of_mem_pos hr')
            · exact haddr' r.1 (Term.mem_addresses_of_mem_neg hr)
          · exact ⟨fun r hr => by
              rcases mem_insert.mp hr with rfl | hr'
              · exact hpos
              · exact hh'.1 r hr', hh'.2⟩
          · intro Z D hZ r hr
            have hZ' : τ'.Holds Z (enabled b f pol Z D) :=
              ⟨fun s hs => hZ.1 s (mem_insert_of_mem hs), hZ.2⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hpread X Y Z D (iff_of_true (hZ.1 p (mem_insert_self p _)) hpos)
            · exact hcongr' Z D hZ' r hr'
        · let τ : Term (Value W) := ⟨τ'.pos, insert p τ'.neg⟩
          refine ⟨τ, ?_, ?_, ?_, ?_⟩
          · have := card_insert_le p τ'.neg
            simp only [τ, List.length_cons]; omega
          · intro a ha
            rcases Term.mem_addresses.mp ha with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
            · exact haddr' r.1 (Term.mem_addresses_of_mem_pos hr)
            · rcases mem_insert.mp hr with rfl | hr'
              · cases hp1 : r.1 with
                | inl _ => trivial
                | inr q' => rw [hp1] at hprank; exact hprank.trans hq0
              · exact haddr' r.1 (Term.mem_addresses_of_mem_neg hr')
          · exact ⟨hh'.1, fun r hr => by
              rcases mem_insert.mp hr with rfl | hr'
              · exact hpos
              · exact hh'.2 r hr'⟩
          · intro Z D hZ r hr
            have hZ' : τ'.Holds Z (enabled b f pol Z D) :=
              ⟨hZ.1, fun s hs => hZ.2 s (mem_insert_of_mem hs)⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hpread X Y Z D (iff_of_false (hZ.2 p (mem_insert_self p _)) hpos)
            · exact hcongr' Z D hZ' r hr'
  obtain ⟨τ, hw, haddr, hh, hcongr⟩ := hstep l fun q hq =>
    (M.length_le_of_mem_queriesWith_run x _ q hq).trans hc
  refine ⟨τ, hw.trans hlen, haddr, hh, fun Z D hZ => ?_⟩
  exact (interpret_languageOracle_congr (M.accept x)
    (A := oracle (stage b f pol X Y)) (B := oracle (stage b f pol Z D))
    (by rw [ClockedOracleMachine.queriesWith_accept]; exact hcongr Z D hZ)).1

/-- A test is witnessed by clocked runs of clock at most `u`. -/
@[expose] def HasPath (test : Choices W n u → Finset ι → Bool) : Prop :=
  ∀ X Y, test X Y = true →
    ∃ (M : ClockedOracleMachine) (x : List Bool), M.clock x.length ≤ u ∧
      ∀ Z D, runBit b f pol M x Z D = runBit b f pol M x X Y → test Z D = true

private theorem exists_rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) :
    ∃ ℓ : ℕ, rank p.val.1 p.val.2 < n ^ (2 ^ (ℓ + 1)) := by
  cases d with
  | zero =>
    simp only [pow_zero, pow_one] at hd
    exact (not_le_of_gt hd (p.property.1.trans p.property.2)).elim
  | succ d' => exact ⟨d', p.property.2.trans_lt hd⟩

/-- Layer index `ℓ < d` of an open instance `p : Instance n u`, chosen as the smallest `ℓ`
with `rank p < n ^ (2 ^ (ℓ + 1))`. -/
private noncomputable def rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) : Fin d :=
  ⟨Nat.find (exists_rankLayer hd p), by
    by_contra hge
    have hle : d ≤ Nat.find (exists_rankLayer hd p) := Nat.le_of_not_lt hge
    cases d with
    | zero =>
      simp only [pow_zero, pow_one] at hd
      exact not_le_of_gt hd (p.property.1.trans p.property.2)
    | succ d' =>
      exact Nat.find_min (exists_rankLayer hd p) (show d' < Nat.find _ by omega)
        (p.property.2.trans_lt hd)⟩

private theorem rank_lt_of_rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) :
    rank p.val.1 p.val.2 < n ^ (2 ^ ((rankLayer hd p).val + 1)) :=
  Nat.find_spec (exists_rankLayer hd p)

private theorem rankLayer_lt_of_sq_lt {d : ℕ} (hd : u < n ^ (2 ^ d))
    (p q : Instance n u) (hsq : 3 * rank q.val.1 q.val.2 ^ 2 < rank p.val.1 p.val.2) :
    (rankLayer hd q).val < (rankLayer hd p).val := by
  by_contra hge
  have hle : (rankLayer hd p).val ≤ (rankLayer hd q).val := Nat.le_of_not_lt hge
  cases hℓ : (rankLayer hd p).val with
  | zero =>
    have hlt := rank_lt_of_rankLayer hd p
    rw [hℓ, zero_add, pow_one] at hlt
    have hqn : n ≤ rank q.val.1 q.val.2 := q.property.1
    have hq2 : n ^ 2 ≤ rank q.val.1 q.val.2 ^ 2 := Nat.pow_le_pow_left hqn 2
    omega
  | succ k =>
    have hmin : ¬ rank q.val.1 q.val.2 < n ^ (2 ^ (k + 1)) :=
      Nat.find_min (exists_rankLayer hd q) (show k < Nat.find (exists_rankLayer hd q) by
        change k < (rankLayer hd q).val; omega)
    have hqge : n ^ (2 ^ (k + 1)) ≤ rank q.val.1 q.val.2 := Nat.le_of_not_lt hmin
    have hplt := rank_lt_of_rankLayer hd p
    rw [hℓ] at hplt
    have hpow : n ^ (2 ^ (k + 1 + 1)) = (n ^ (2 ^ (k + 1))) ^ 2 := by
      rw [pow_succ 2 (k + 1), pow_mul]
    rw [hpow] at hplt
    have hsq2 : (n ^ (2 ^ (k + 1))) ^ 2 ≤ rank q.val.1 q.val.2 ^ 2 := Nat.pow_le_pow_left hqge 2
    omega

/-- Realize the password oracle through horizon `u` and a family of candidate tests `Top`
as a layered `HiddenValues.Model` of `d + 1` layers and width `u`. -/
theorem exists_stage_model [Finite ι] [∀ i, Finite (W i)] [Finite (Instance n u)]
    {Top : Type} (hf : Function.Injective f) {d : ℕ} (hd : u < n ^ (2 ^ d))
    (test : Top → Choices W n u → Finset ι → Bool) (hpath : ∀ g, HasPath b f pol (test g)) :
    ∃ M : Model ι (Instance n u) Top (@Value ι W n u) d u,
      (∀ X Y a, M.enabled X Y a = enabled b f pol X Y a) ∧
      (∀ X Y g, M.evalTest X Y (.inr g) = test g X Y) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (Instance n u)
  have hval_fin : ∀ a : Address ι n u, Finite (@Value ι W n u a) := by
    rintro (i | p)
    · change Finite (W i); infer_instance
    · change Finite (Fin ((size p.val.1).eval p.val.2.length) → Bool); infer_instance
  let := fun a => Fintype.ofFinite (@Value ι W n u a)
  let : Fintype (Term (@Value ι W n u)) :=
    Fintype.ofInjective (fun t : Term (@Value ι W n u) => (t.pos, t.neg))
      (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)
  let lyr : Instance n u → Fin d := rankLayer hd
  let pTerms (p : Instance n u) : Finset (Term (@Value ι W n u)) :=
    univ.filter fun τ : Term (@Value ι W n u) =>
      #τ.pos + #τ.neg ≤ u ∧
      (∀ a ∈ τ.addresses, match a with | .inl _ => True | .inr q => (lyr q).val < (lyr p).val) ∧
      ∀ X Y, τ.Holds X (enabled b f pol X Y) → enabled b f pol X Y (.inr p) = true
  let topTerms (g : Top) : Finset (Term (@Value ι W n u)) :=
    univ.filter fun τ : Term (@Value ι W n u) =>
      #τ.pos + #τ.neg ≤ u ∧
      ∀ X Y, τ.Holds X (enabled b f pol X Y) → test g X Y = true
  let M : Model ι (Instance n u) Top (@Value ι W n u) d u :=
    { layer := lyr
      terms := Sum.elim pTerms topTerms
      width_le := by
        rintro (p | g) τ hτ
        · exact (mem_filter.mp hτ).2.1
        · exact (mem_filter.mp hτ).2.1
      layered := fun p τ hτ a ha => by
        have h := (mem_filter.mp hτ).2.2.1 a ha
        cases a with
        | inl _ => trivial
        | inr q => exact h }
  have hen : ∀ X Y a, M.enabled X Y a = enabled b f pol X Y a := by
    intro X Y
    suffices h : ∀ ℓ, ∀ a, M.addrBelow ℓ a → M.enabled X Y a = enabled b f pol X Y a by
      rintro (i | p)
      · simp [M.enabled_inl, enabled]
      · exact h d (.inr p) (M.layer p).isLt
    intro ℓ
    induction ℓ with
    | zero =>
      rintro (i | p) ha
      · simp [M.enabled_inl, enabled]
      · exact (Nat.not_lt_zero _ ha).elim
    | succ k ih =>
      rintro (i | p) ha
      · simp [M.enabled_inl, enabled]
      · have hagree_below {τ : Term (@Value ι W n u)}
            (hlyr : ∀ q, .inr q ∈ τ.addresses → (M.layer q).val < (M.layer p).val) :
            ∀ c ∈ τ.addresses, M.enabled X Y c = enabled b f pol X Y c := fun c hc =>
          ih c (by
            cases c with
            | inl _ => trivial
            | inr q => exact Nat.lt_of_lt_of_le (hlyr q hc) (Nat.lt_succ_iff.mp ha))
        rw [M.enabled_inr]
        refine Bool.eq_iff_iff.mpr ?_
        rw [M.evalTest_eq_true_iff]
        constructor
        · rintro ⟨τ, hτ, hholds⟩
          exact (mem_filter.mp hτ).2.2.2 X Y
            (hholds.of_agree fun c hc =>
              (hagree_below (fun q hq => M.layered p τ hτ (.inr q) hq) c hc).symm)
        · intro hacc
          obtain ⟨w, hw, hr⟩ := (show accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2 from
            of_decide_eq_true hacc)
          let c := p.val.1.machine.clock (encProd encBits encBits (p.val.2, w)).length
          have hclt : c < rank p.val.1 p.val.2 := clock_lt_rank _ _ _ hw
          have hcu : c ≤ u := hclt.le.trans p.property.2
          obtain ⟨τ, hτw, hτaddr, hτholds, hτrun⟩ :=
            exists_term_of_run b f pol hf hcu p.val.1.machine (encProd encBits encBits (p.val.2, w))
              le_rfl X Y
          have hτlyr : ∀ c' ∈ τ.addresses, match c' with
              | .inl _ => True | .inr q => (lyr q).val < (lyr p).val := fun c' hc' => by
            have h := hτaddr c' hc'
            cases c' with
            | inl _ => trivial
            | inr q => exact rankLayer_lt_of_sq_lt hd p q (h.trans_lt hclt)
          exact ⟨τ, mem_filter.mpr ⟨mem_univ _, hτw.trans hcu, hτlyr, fun Z D hZ =>
            decide_eq_true ⟨w, hw, (hτrun Z D hZ).trans hr⟩⟩,
            hτholds.of_agree (hagree_below fun q hq => hτlyr (.inr q) hq)⟩
  refine ⟨M, hen, fun X Y g => Bool.eq_iff_iff.mpr ?_⟩
  rw [M.evalTest_eq_true_iff]
  constructor
  · rintro ⟨τ, hτ, hholds⟩
    exact (mem_filter.mp hτ).2.2 X Y (hholds.of_agree fun a _ => (hen X Y a).symm)
  · intro hacc
    obtain ⟨Mac, x, hclock, hrun⟩ := hpath g X Y hacc
    obtain ⟨τ, hτw, _, hτholds, hτrun⟩ := exists_term_of_run b f pol hf le_rfl Mac x hclock X Y
    refine ⟨τ, mem_filter.mpr ⟨mem_univ _, hτw, fun Z D hZ => hrun Z D (hτrun Z D hZ)⟩, ?_⟩
    exact hτholds.of_agree fun a _ => hen X Y a

end Cslib.Complexity.PasswordOracle
