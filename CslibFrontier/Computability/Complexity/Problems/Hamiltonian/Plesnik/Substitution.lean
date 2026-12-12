/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Blocks
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Gadgets

/-!
# Replacing a pair of arcs by an exclusive-or gadget

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikSubstitution.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.ExclusiveOr

variable {A V I : Type} {m r : ℕ}

/-- The two named arcs are deleted from the outside multigraph. Any other arc
    (including parallel arcs with those endpoints) is represented by ordinary. -/
@[expose] def insert {V : Type} (ordinary : V → V → Prop) (src dst : Bool → V) :
    Sum V (Fin 8) → Sum V (Fin 8) → Prop
  | .inl u, .inl v => ordinary u v
  | .inl u, .inr i => (u = src true ∧ i = 0) ∨ (u = src false ∧ i = 7)
  | .inr i, .inl v => (i = 3 ∧ v = dst true) ∨ (i = 4 ∧ v = dst false)
  | .inr i, .inr j => j ∈ next i

private theorem trace_inside {V : Type} {D : V → V → Prop} {src dst : Bool → V}
    {v : V} {i : Fin 8} {xs : List (Fin 8)}
    (walk : Follow (insert D src dst) (.inl v) (.inr i) (xs.map Sum.inr))
    (nd : (i :: xs).Nodup) (seen : List (Fin 8)) (fresh : ∀ a ∈ i :: xs, a ∉ seen) :
    Trace next terminal seen i (i :: xs) := by
  induction xs generalizing seen i with
  | nil =>
    apply Trace.stop (fresh _ (by simp))
    rcases walk with ⟨rfl, _⟩|⟨rfl, _⟩ <;> decide
  | cons j xs ih =>
    obtain ⟨edge, rest⟩ := walk
    apply Trace.step (fresh _ (by simp)) edge
    apply ih rest (List.nodup_cons.mp nd).2 (i :: seen)
    intro a ha e
    rcases List.mem_cons.mp e with rfl|more
    · exact (List.nodup_cons.mp nd).1 ha
    · exact fresh _ (List.mem_cons_of_mem _ ha) more

private theorem containing_one {V : Type} {D : V → V → Prop} {src dst : Bool → V}
    {u v : V} {p : List (Fin 8)} (legal : segment (insert D src dst) u p v)
    (nd : p.Nodup) (inside : 1 ∈ p) : p = top ∨ p = bottom := by
  cases p with
  | nil => contradiction
  | cons i xs =>
    obtain ⟨ingress, t⟩ := legal
    have bounded := nd.length_le_of_subset (l₂ := List.finRange 8)
      (fun a _ => List.mem_finRange a)
    simp only [List.length_finRange] at bounded
    have h := (mem_traces _ _ _ _).mpr ⟨trace_inside t nd [] (by simp), bounded⟩
    rcases ingress with ⟨_, rfl⟩|⟨_, rfl⟩
    · rw [show traces next terminal 8 [] 0 = [[0, 4], top] by decide] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (fun e => ((by decide : (1 : Fin 8) ∉ [0, 4]) (e ▸ inside)).elim) Or.inl
    · rw [show traces next terminal 8 [] 7 = [[7, 3], bottom] by decide] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (fun e => ((by decide : (1 : Fin 8) ∉ [7, 3]) (e ▸ inside)).elim) Or.inr

/-- The list of internal XOR vertices traversed on the chosen side. -/
@[expose] def body (side : Bool) := if side then top else bottom

theorem body_all (side : Bool) : ∀ i : Fin 8, i ∈ body side := by cases side <;> decide
theorem body_nodup (side : Bool) : (body side).Nodup := by cases side <;> decide

private theorem links_mem {V I} {legal : V → List I → V → Prop} {root : V}
    {bs : List (Block V I)} (ok : links legal root bs) {b : Block V I} (hb : b ∈ bs) :
    ∃ v, legal b.1 b.2 v := by
  induction bs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hb with rfl|more
    · exact ⟨_, ok.1⟩
    · exact ih ok.2 more

/-- An ordinary host tour written with one distinguished step. Every other
    step must be an ordinary arc, even when its endpoints agree with one of
    the two distinguished (possibly parallel) arcs. -/
@[expose] def vacant {V I : Type} (xs : List V) : List (Block V I) := xs.map (fun u => (u,[]))
/-- A list of host blocks with a payload only at the indicated step. -/
@[expose] def withStep {V I : Type} (pre : List V) (u : V) (payload : List I) (post : List V) :=
  vacant pre ++ (u, payload) :: vacant post

theorem only_block {V : Type} {D : V → V → Prop} {src dst : Bool → V}
    {root : V} {bs : List (Block V (Fin 8))} (h : BlockTour (insert D src dst) root bs) :
    ∃ pre u side post, bs = withStep pre u (body side) post := by
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp (h.internalCover 1)
  obtain ⟨pre, post, split⟩ := List.append_of_mem hb
  have order : bs.Perm (b :: (pre++post)) := split ▸ List.perm_middle
  have nd := (order.flatMap_right Prod.snd).nodup_iff.mp h.internalNodup
  change (b.2++(pre++post).flatMap Prod.snd).Nodup at nd
  obtain ⟨own, _, apart⟩ := List.pairwise_append.mp nd
  obtain ⟨v, legal⟩ := links_mem h.steps hb
  obtain ⟨side, e⟩ : ∃ side, b.2 = body side := (containing_one legal own hi).elim
    (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)
  have empty (t) (ht : t ∈ pre++post) : t.2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i here
    exact apart i (e ▸ body_all side i) i (List.mem_flatMap.mpr ⟨t, ht, here⟩) rfl
  have vac (xs : List (Block V (Fin 8))) (hs : ∀ t ∈ xs, t ∈ pre++post) : xs = vacant (xs.map
    Prod.fst) := by
    unfold vacant
    rw [List.map_map]
    calc
      xs = xs.map id := (List.map_id _).symm
      _ = xs.map ((fun u => (u, ([] : List (Fin 8)))) ∘ Prod.fst) := by
        apply List.map_congr_left
        intro a ha
        exact Prod.ext rfl (empty a (hs a ha))
  refine ⟨pre.map Prod.fst, b.1, side, post.map Prod.fst,?_⟩
  calc
    bs = pre++b :: post := split
    _ = withStep _ _ _ _ := by
      unfold withStep
      have l := vac pre (fun _ hm => List.mem_append_left _ hm)
      have r := vac post (fun _ hm => List.mem_append_right _ hm)
      have m : b = (b.1, body side) := Prod.ext rfl e
      exact congr (congrArg List.append l) (congr (congrArg List.cons m) r)

theorem step_head {V I} (xs : List V) (u : V) (p : List I) (ys : List V) :
    ((withStep xs u p ys).head?.map Prod.fst) = (xs++u :: ys).head? := by cases xs <;> rfl

theorem step_hosts {V I} (xs : List V) (u : V) (p : List I) (ys : List V) :
    hostVertices (withStep xs u p ys) = xs++u :: ys := by
  simp [withStep, hostVertices, vacant, List.map_map, Function.comp_def]

theorem step_inside {V I} (xs : List V) (u : V) (p : List I) (ys : List V) :
    internalVertices (withStep xs u p ys) = p := by
  have empty (as : List V) : as.flatMap (fun _ => ([] : List I)) = [] := by induction as <;>
    simp_all
  simp [withStep, internalVertices, vacant, List.flatMap_map, empty]

end Cslib.Complexity.Plesnik.ExclusiveOr
