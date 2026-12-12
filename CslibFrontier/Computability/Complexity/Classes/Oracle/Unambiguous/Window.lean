/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Password
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Expansion

/-!
# A finite range of variable password instances

Only instances of ranks between the new input length and the computation horizon
can vary. Each password is an independent coordinate, as is each exceptional row.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Turing.MultiTapeTM Polynomial HiddenValues

/-- Rank includes time, tag, and input length. -/
@[expose] noncomputable def rank (v : Verifier) (x : List Bool) : ℕ :=
  v.machine.clock (2 * x.length + 1 + v.bound.eval x.length) + x.length + tag v + 1

/-- The free parameters at the current stage only include this range of instances. -/
abbrev Instance (n m : ℕ) :=
  {p : Verifier × List Bool // n ≤ rank p.1 p.2 ∧ rank p.1 p.2 ≤ m}

/-- The password has quadratically more bits than the rank. -/
theorem size_eq (v : Verifier) (x : List Bool) :
    (size v).eval x.length = 3 * rank v x ^ 2 := by
  simp [size, rank, ClockedOracleMachine.clock]

variable {ι : Type} {W : ι → Type} {n m : ℕ}

/-- An address denotes either an exceptional row or a password instance. -/
abbrev Address (ι : Type) (n m : ℕ) := ι ⊕ Instance n m

/-- A row holds a column, and an instance holds a password of exactly its coded length. -/
@[expose] def Value (W : ι → Type) {n m : ℕ} : Address ι n m → Type
  | .inl i => W i
  | .inr p => Fin ((size p.val.1).eval p.val.2.length) → Bool

/-- The array of independent choices for the entire stage. -/
abbrev Choices (W : ι → Type) (n m : ℕ) := ∀ a : Address ι n m, Value W a

open Classical in
/-- The suffix `f (i, y)` locates column `y` in row `i` of the free block.
The exceptional bit is `pol` and every other bit is its complement. -/
@[expose] noncomputable def stage (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n m) (Y : Finset ι) (i : ℕ) : Block :=
  if i < n then b i else
    ⟨{x | i = n ∧ ((∃ p, f p = x ∧ p.1 ∉ Y ∧ X (.inl p.1) = p.2) ↔ pol = true)},
      fun v x j => if h : n ≤ rank v x ∧ rank v x ≤ m then
        if hj : j < (size v).eval x.length then
          X (.inr ⟨(v, x), h⟩) ⟨j, hj⟩ else false else false⟩

/-- All previously chosen blocks below the current length are preserved. -/
theorem stage_lt (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n m) (Y : Finset ι) {i : ℕ} (hi : i < n) :
    stage b f pol X Y i = b i := by
  simp [stage, hi]

variable (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)

/-- Membership of a row suffix is precisely the exceptional-column test. -/
theorem stage_row (hf : Function.Injective f) (X : Choices W n m) (Y : Finset ι)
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
private theorem stage_password (X : Choices W n m) (Y : Finset ι) (p : Instance n m) :
    password (stage b f pol X Y) p.val.1 p.val.2 = List.ofFn (X (.inr p)) := by
  classical
  have hn := p.property.1.trans (rank_le_size p.val.1 p.val.2)
  unfold password
  congr 1
  funext i
  simp only [stage, ite_eq_right (not_lt.mpr hn), dite_eq_left p.property, dite_eq_left i.isLt]

open Classical in
/-- Rows can be erased directly. A code is enabled by its original verifier. -/
@[expose] noncomputable def enabled (X : Choices W n m) (Y : Finset ι) :
    Address ι n m → Bool
  | .inl i => decide (i ∉ Y)
  | .inr p => decide (accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2)

/-- The clock on every legal witness for an instance is smaller than the rank. -/
private theorem clock_lt_rank (v : Verifier) (x w : List Bool)
    (hw : w.length = v.bound.eval x.length) :
    v.machine.clock (encProd encBits encBits (x, w)).length < rank v x := by
  simp only [length_encProd, encBits_apply, hw, rank]
  omega

private theorem fixed_short (X Z : Choices W n m) (Y D : Finset ι) (s : List Bool)
    (hs : s.length < n) :
    s ∈ oracle (stage b f pol X Y) ↔ s ∈ oracle (stage b f pol Z D) :=
  mem_congr (m := s.length) (fun _ hi =>
    (stage_lt _ _ _ _ _ (hi.trans_lt hs)).trans (stage_lt _ _ _ _ _ (hi.trans_lt hs)).symm) s le_rfl

private theorem stage_free_eq (X Z : Choices W n m) (Y : Finset ι)
    (h : ∀ i ∉ Y, X (.inl i) = Z (.inl i)) (j : ℕ) :
    (stage b f pol X Y j).free = (stage b f pol Z Y j).free := by
  by_cases hj : j < n
  · rw [stage_lt _ _ _ _ _ hj, stage_lt _ _ _ _ _ hj]
  ext w
  simp only [stage, ite_eq_right hj, Set.mem_ofPred]
  exact and_congr_right fun _ => iff_congr (exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun hY => by rw [h _ hY]) Iff.rfl

private theorem stage_key_eq (X Z : Choices W n m) (Y : Finset ι) (v : Verifier) (x : List Bool)
    (h : ∀ p : Instance n m, p.val = (v, x) → X (.inr p) = Z (.inr p)) (i : ℕ) :
    (stage b f pol X Y i).key v x = (stage b f pol Z Y i).key v x := by
  by_cases hi : i < n
  · rw [stage_lt _ _ _ _ _ hi, stage_lt _ _ _ _ _ hi]
  simp only [stage, ite_eq_right hi]
  funext j
  split
  · next hp => rw [h ⟨(v, x), hp⟩ rfl]
  rfl

/-- Neither a disabled password nor an erased row can affect any enablement. -/
theorem enabled_update [DecidableEq (Address ι n m)] (X : Choices W n m) (Y : Finset ι)
    (a : Address ι n m) (v : Value W a) (ha : enabled b f pol X Y a = false) :
    enabled b f pol (Function.update X a v) Y = enabled b f pol X Y := by
  classical
  have hf : ∀ i ∉ Y, X (.inl i) = (Function.update X a v) (.inl i) := by
    intro i hi
    refine (Function.update_of_ne ?_ _ _).symm
    rintro rfl
    simp [enabled, hi] at ha
  have hfree := stage_free_eq b f pol X _ Y hf
  have hor : oracle (stage b f pol X Y) = oracle (stage b f pol (Function.update X a v) Y) := by
    cases a with
    | inl i =>
      have he : stage b f pol X Y = stage b f pol (Function.update X (.inl i) v) Y := by
        funext j
        have hk : (stage b f pol X Y j).key =
            (stage b f pol (Function.update X (.inl i) v) Y j).key := by
          funext u w
          exact stage_key_eq b f pol _ _ _ u w (fun p _ =>
            (Function.update_of_ne (Sum.inr_ne_inl) _ _).symm) j
        exact (show ∀ l r : Block, l.free = r.free → l.key = r.key → l = r from
          by rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl) _ _ (hfree j) hk
      rw [he]
    | inr p =>
      have hn : ¬ accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2 := by
        simpa [enabled] using ha
      refine oracle_eq_of_rejecting_password hfree (fun u w hne => ?_) hn
      have hk := stage_key_eq b f pol X (Function.update X (.inr p) v) Y u w
        (fun q hq => (Function.update_of_ne (fun he => hne
          (hq.symm.trans (congrArg Subtype.val (Sum.inr.inj he)))) _ _).symm)
      unfold password
      simp only [hk]
  funext j
  cases j with
  | inl => rfl
  | inr => simp only [enabled, hor]

/-- The only variable code queries that a run of clock `u` can afford. -/
@[expose] def affordable (u : ℕ) : Address ι n m → Prop
  | .inl _ => True
  | .inr p => 3 * rank p.val.1 p.val.2 ^ 2 ≤ u

private theorem fixed_old (v : Verifier) (x y : List Bool) (hr : rank v x < n)
    (X Z : Choices W n m) (Y D : Finset ι) :
    request v (x, y) ∈ oracle (stage b f pol X Y) ↔
      request v (x, y) ∈ oracle (stage b f pol Z D) := by
  have he : password (stage b f pol X Y) v x = password (stage b f pol Z D) v x := by
    by_cases h : (size v).eval x.length < n
    · simp only [password, stage_lt _ _ _ _ _ h]
    have hn : ¬(n ≤ rank v x ∧ rank v x ≤ m) := fun hp => hr.not_ge hp.1
    simp only [password, stage, ite_eq_right h, dite_eq_right hn]
  rw [request_iff, request_iff, he]
  exact and_congr_right fun _ => accepts_congr v x fun w hw s hs =>
    fixed_short b f pol X Z Y D s (hs.trans_lt ((clock_lt_rank v x w hw).trans hr))

/-- The machine expansion applies to every oracle obtained by varying the current array
and the erased rows. It only uses addresses affordable at the specified horizon. -/
theorem ranked_stage (hf : Function.Injective f) {u : ℕ} (hu : u ≤ m) :
    RankedQueries (fun (X : Choices W n m) Y => oracle (stage b f pol X Y))
      (enabled b f pol) (affordable u) u := by
  classical
  intro s hs
  by_cases h : ∃ (B : Choices W n m) (E : Finset ι), s ∈ oracle (stage b f pol B E)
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
      refine .inr ⟨⟨.inl p.1, p.2⟩, trivial, fun X Y Z D hread => ?_, fun X Y he => .inl ?_⟩
      · rw [stage_row _ _ _ hf _ _ _ hx.1, stage_row _ _ _ hf _ _ _ hx.1]
        exact iff_congr (by simpa only [enabled, decide_eq_true_iff] using hread) Iff.rfl
      intro Z T hT
      exact decide_eq_true (fun hi => of_decide_eq_true he (hT hi))
    have no (X : Choices W n m) (Y : Finset ι) :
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
  have hle : rank v x ≤ m :=
    (rank_le_size v x).trans (by rw [size_eq]; exact hsize.trans (hs.trans hu))
  let p : Instance n m := ⟨(v, x), le_of_not_gt hr, hle⟩
  refine .inr ⟨⟨.inr p, B (.inr p)⟩, hsize.trans hs, ?_, ?_⟩
  · intro X Y Z D hread
    have read (U : Choices W n m) (F : Finset ι) :
        request v (x, password (stage b f pol B E) v x) ∈ oracle (stage b f pol U F) ↔
          enabled b f pol U F (.inr p) = true ∧ U (.inr p) = B (.inr p) := by
      rw [request_iff, show password (stage b f pol U F) v x = _ from stage_password b f pol U F p,
        show password (stage b f pol B E) v x = _ from stage_password b f pol B E p]
      simp only [enabled, decide_eq_true_iff]
      exact and_comm.trans (and_congr_right fun _ => List.ofFn_injective.eq_iff.trans eq_comm)
    exact (read Z D).trans (hread.trans (read X Y).symm)
  intro X Y he
  have ha : accepts (oracle (stage b f pol X Y)) v x := of_decide_eq_true he
  obtain ⟨w, hw, hwit⟩ := ha
  refine .inr ⟨v.machine, encProd encBits encBits (x, w), ?_, fun Z D hrun =>
    decide_eq_true ⟨w, hw, hrun.trans hwit⟩⟩
  have hlt := clock_lt_rank v x w hw
  nlinarith

/-- Each enabled code has one accepting run certifying it. Its clock fits any upper
bound on the rank, regardless of the polynomial witness length. -/
theorem hasPath_enabled (p : Instance n m) {u : ℕ} (hu : rank p.val.1 p.val.2 ≤ u) :
    HasPath (fun (X : Choices W n m) Y => oracle (stage b f pol X Y))
      (fun X Y => enabled b f pol X Y (.inr p)) u := by
  classical
  intro X Y hy
  obtain ⟨w, hw, hr⟩ := (show accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2 from
    of_decide_eq_true hy)
  exact ⟨p.val.1.machine, encProd encBits encBits (p.val.2, w),
    (clock_lt_rank _ _ _ hw).le.trans hu, fun Z D he => decide_eq_true ⟨w, hw, he.trans hr⟩⟩

end Cslib.Complexity.PasswordOracle
