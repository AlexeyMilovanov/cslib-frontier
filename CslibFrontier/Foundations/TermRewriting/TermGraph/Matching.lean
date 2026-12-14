/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph.Correspondence
import CslibFrontier.Foundations.TermRewriting.Position

/-!
# One-sided matching on shared first-order terms

Starting at the two designated vertices, take the same argument position on
both sides as long as it exists. A function on the pattern side must meet
the same symbol. Every occurrence of a variable must meet the same *term*,
which may be represented by different vertices. Comparing two target terms
requires one more synchronized descent.

This is the path form of [DworkKanellakisMitchell1984], §5. It keeps target
variables rigid, so even a name shared by the pattern and the target requires
no renaming. `Valid.matches_iff` proves the criterion for actual substitution.

## Main definitions

* `TermGraph.MatchesByPaths` checks aligned heads and repeated images.
* `TermGraph.Valid.Matches` asks for one substitution on the pattern alone.

## Main results

* `TermGraph.Valid.term_eq_iff_agree` characterizes syntactic equality by paths.
* `TermGraph.Valid.matches_iff_finite_support` shows that finite support suffices.
* `TermGraph.Valid.matches_iff` tests matching by comparing labels and target terms.
* `TermGraph.Valid.matches_iff_homogeneous` proves DKM Lemma 1 for a ground target.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], pp. 39–40 and 46–48.
-/

public section

namespace Cslib.TermRewriting.TermGraph

open FirstOrder Relation

variable {S : Type*} [Inhabited S] (G : TermGraph S)

/-- Syntactic comparison by position, with variables treated as rigid names. -/
@[expose] def Agree (x y : ℕ) : Prop :=
  ∀ u < G.rows.length, ∀ v < G.rows.length, G.Aligned x y u v → G.SameHead u v

/-- At two in-range vertices, compare corresponding functions and require a consistent
image for each pattern vertex. The caller supplies both bounds separately. -/
@[expose] def MatchesByPaths (lhs rhs : ℕ) : Prop :=
  ∀ x < G.rows.length, ∀ y < G.rows.length, G.Aligned lhs rhs x y →
    ((G.row x).isVar = false → G.SameHead x y) ∧
      ∀ z < G.rows.length, G.Aligned lhs rhs x z → G.Agree y z

variable {G} {x y u v : ℕ}

/-- Can a substitution on the left alone make the terms at two vertices equal?
Check both indices separately. Outside the table `term` returns a default variable. -/
@[expose] def Valid.Matches (h : G.Valid) (lhs rhs : ℕ) : Prop :=
  ∃ σ : S → Term S, (h.term lhs).subst σ = h.term rhs

namespace Valid

variable (h : G.Valid)

private theorem subst_eq_of_aligned {σ : S → Term S}
    (he : (h.term x).subst σ = h.term y) (a : G.Aligned x y u v) :
    (h.term u).subst σ = h.term v := by
  have step : G.IsCorrespondence (fun i j => (h.term i).subst σ = h.term j) := by
    simpa only [subst_var] using h.subst_isCorrespondence σ Language.Term.var
  have sub : G.Aligned x y ≤ fun i j => (h.term i).subst σ = h.term j :=
    (G.isLeast_aligned x y).2 ⟨he, step⟩
  exact sub u v a

private theorem match_app (hx : x < G.rows.length) (hy : y < G.rows.length)
    (fx : (G.row x).isVar = false) (σ : S → Term S) :
    (h.term x).subst σ = h.term y ↔ G.SameHead x y ∧
      ∀ i < G.arity x, (h.term (G.child x i)).subst σ = h.term (G.child y i) := by
  cases fy : (G.row y).isVar with
  | false => simpa only [subst_var] using h.subst_func_eq_iff hx hy fx fy σ Language.Term.var
  | true =>
    rw [h.term_eq hx, h.term_eq hy]
    simp [fx, fy, SameHead, Language.Term.subst]

-- A single synchronized descent suffices once the substitution is known.
private theorem subst_eq_iff (hx : x < G.rows.length) (hy : y < G.rows.length) (σ : S → Term S) :
    (h.term x).subst σ = h.term y ↔
      ∀ u < G.rows.length, ∀ v < G.rows.length, G.Aligned x y u v →
        if (G.row u).isVar then σ (G.row u).name = h.term v else G.SameHead u v := by
  constructor
  · intro e u hu v hv a
    have eq := h.subst_eq_of_aligned e a
    cases f : (G.row u).isVar
    · exact ((h.match_app hu hv f σ).mp eq).1
    · rwa [h.term_eq hu, ite_eq_left f, Language.Term.subst] at eq
  · induction x, hx using h.induction generalizing y with
    | step x hx ih =>
      intro H
      have head := H x hx y hy .refl
      cases f : (G.row x).isVar with
      | true =>
        rw [h.term_eq hx, ite_eq_left f, Language.Term.subst]
        rwa [ite_eq_left f] at head
      | false =>
        rw [ite_eq_right (by simp [f])] at head
        refine (h.match_app hx hy f σ).mpr ⟨head, fun i hi => ?_⟩
        have hj : i < G.arity y := head.2.2 ▸ hi
        exact ih i hi (h.closed y hy i hj) fun u hu v hv a =>
          H u hu v hv (.head ⟨hx, hy, i, hi, hj, rfl⟩ a)

/-- Two subterms are equal exactly when the labels along all common paths agree. -/
theorem term_eq_iff_agree (hx : x < G.rows.length) (hy : y < G.rows.length) :
    h.term x = h.term y ↔ G.Agree x y := by
  rw [← subst_var (h.term x), h.subst_eq_iff hx hy]
  apply forall_congr' fun u => forall_congr' fun hu => forall_congr' fun v =>
    forall_congr' fun hv => forall_congr' fun _ => ?_
  cases fu : (G.row u).isVar with
  | false => rfl
  | true =>
    rw [h.term_eq hv]
    cases fv : (G.row v).isVar with
    | false => simp [SameHead, fu, fv]
    | true => simp [SameHead, fu, fv, h.leaf u hu fu, h.leaf v hv fv]

/-- A matcher can be restricted to the variables of the pattern. This recovers
the finite-support convention of [DworkKanellakisMitchell1984], §2.2. -/
theorem matches_iff_finite_support (lhs rhs : ℕ) :
    h.Matches lhs rhs ↔ ∃ σ : S → Term S, (h.term lhs).subst σ = h.term rhs ∧
      Set.Finite {a | σ a ≠ .var a} := by
  classical
  constructor
  · rintro ⟨σ, eq⟩
    let vars := (h.term lhs).varFinset
    let τ := fun a => if a ∈ vars then σ a else Language.Term.var a
    refine ⟨τ, ?_, vars.finite_toSet.subset ?_⟩
    · exact (subst_eq_of_eq_on_termVars fun a ha =>
        ite_eq_left ((mem_termVars_iff_mem_varFinset _ a).mp ha)).trans eq
    · intro a ha
      by_contra h
      exact ha (ite_eq_right h)
  · rintro ⟨σ, eq, _⟩
    exact ⟨σ, eq⟩

/-- The path criterion for matching. The variable test compares unfolded terms,
even when the two target vertices are distinct. -/
theorem matches_iff {lhs rhs : ℕ} (hl : lhs < G.rows.length) (hr : rhs < G.rows.length) :
    h.Matches lhs rhs ↔ G.MatchesByPaths lhs rhs := by
  classical
  constructor
  · rintro ⟨σ, e⟩ x hx y hy a
    refine ⟨fun fx => ?_, fun z hz b => ?_⟩
    · have head := (h.subst_eq_iff hl hr σ).mp e x hx y hy a
      simpa [fx] using head
    · exact (h.term_eq_iff_agree hy hz).mp
        ((h.subst_eq_of_aligned e a).symm.trans (h.subst_eq_of_aligned e b))
  · intro H
    -- Choose a target for each pattern variable encountered, leaving all others fixed.
    let hit (a : S) (y : ℕ) := y < G.rows.length ∧ ∃ x < G.rows.length,
      (G.row x).isVar ∧ (G.row x).name = a ∧ G.Aligned lhs rhs x y
    let σ (a : S) : Term S := if p : ∃ y, hit a y then h.term p.choose else .var a
    refine ⟨σ, (h.subst_eq_iff hl hr σ).mpr ?_⟩
    intro x hx y hy a
    split
    next fx =>
      have p : ∃ z, hit (G.row x).name z := ⟨y, hy, x, hx, fx, rfl, a⟩
      obtain ⟨hz, w, hw, fw, eq, b⟩ := p.choose_spec
      obtain rfl := h.unique w hw x hx fw fx eq
      unfold σ
      rw [dite_eq_left p]
      exact (h.term_eq_iff_agree hz hy).mpr ((H _ hw _ hz b).2 y hy a)
    next fx => exact (H x hx y hy a).1 (Bool.eq_false_iff.mpr fx)

/-- Lemma 1 of [DworkKanellakisMitchell1984], p. 47. With a ground target, let `R`
be alignment from the selected pair and `S` the equivalence it generates. Matching
holds exactly when propagating `S` to corresponding children gives a homogeneous
relation `T`. The path criterion in `matches_iff` avoids computing all of `S`. -/
theorem matches_iff_homogeneous {lhs rhs : ℕ}
    (hl : lhs < G.rows.length) (hr : rhs < G.rows.length)
    (ground : ∀ z, ReflTransGen G.Edge rhs z → (G.row z).isVar = false) :
    h.Matches lhs rhs ↔
      G.Homogeneous (G.correspondenceClosure (EqvGen (G.Aligned lhs rhs))) := by
  constructor
  · rintro ⟨σ, e⟩ u hu v hv pair fu fv
    have fix : (h.term rhs).subst σ = h.term rhs := by
      rw [h.subst_eq_iff hr hr]
      intro i hi j hj r
      rw [ite_eq_right (by simp [ground i r.paths.1])]
      exact (h.term_eq_iff_agree hr hr).mp rfl i hi j hj r
    let val i := (h.term i).subst σ
    have same : G.Aligned lhs rhs ≤ (Setoid.ker val).r :=
      (G.isLeast_aligned lhs rhs).2 ⟨e.trans fix.symm, h.subst_isCorrespondence σ σ⟩
    have sub : G.correspondenceClosure (EqvGen (G.Aligned lhs rhs)) ≤ (Setoid.ker val).r :=
      (G.isLeast_correspondenceClosure _).2 ⟨eqvGen_le same, h.subst_isCorrespondence σ σ⟩
    exact ((h.subst_func_eq_iff hu hv fu fv σ σ).mp (sub u v pair)).1
  · intro hom
    rw [h.matches_iff hl hr]
    intro x hx y hy a
    constructor
    · exact fun fx => hom x hx y hy ⟨x, y, .rel _ _ a, .refl⟩ fx (ground y a.paths.2)
    · intro z hz b u hu v hv r
      have yz : EqvGen (G.Aligned lhs rhs) y z :=
        .trans _ x _ (.symm _ _ (.rel _ _ a)) (.rel _ _ b)
      exact hom u hu v hv ⟨y, z, yz, r⟩ (ground u (a.paths.2.trans r.paths.1))
        (ground v (b.paths.2.trans r.paths.2))

end Valid
end Cslib.TermRewriting.TermGraph
