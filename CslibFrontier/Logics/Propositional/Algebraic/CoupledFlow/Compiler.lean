/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Signals
import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Gadgets

/-!
# Cyclic regularization with local decoding

A variable has a private copy of the cyclic gadget for its occurrence list.
Tagging internal rows by the variable keeps them disjoint. The external rows
consist of three copies of each clause. The forward substitution reads just
one input bit for each column, even at unbounded occurrence counts.

## Main results

* `compile_no` produces simple cubic unsatisfiable systems with local interpretations.
-/

namespace Cslib.Logic.PL.CoupledFlow.Cyclic

open Finset Cslib.Complexity.ThreeExactCoverRegular

variable {B : Type} {m : ℕ}

private abbrev Column (B : Type) := Σ _ : B, List ℕ

open scoped Classical in
private noncomputable def occ (f : Fin m → Finset B) (v : B) :=
  (((univ : Finset (Fin m)).filter fun j => v ∈ f j).image Fin.val).toList

variable (f : Fin m → Finset B)

private theorem bound (v : B) : ∀ j ∈ occ f v, 3 * j + 2 < 3 * m := by
  intro j hj
  simp only [occ, mem_toList, mem_image] at hj
  obtain ⟨i, _, rfl⟩ := hj
  omega

private theorem occurs (v : B) (j : Fin m) : j.val ∈ occ f v ↔ v ∈ f j := by
  simp [occ, Fin.val_inj]

private theorem unique_occ (v : B) : (occ f v).Nodup := nodup_toList _

open scoped Classical in
private noncomputable def block (v : B) := (varGadget (3 * m) (occ f v)).toFinset

variable [Fintype B]

open scoped Classical in
private noncomputable def columns : Finset (Column B) := univ.sigma (fun v => block f v)

open scoped Classical in
private theorem size (hf : ∀ j, #(f j) = 3) : #(columns f) = 21 * m := by
  have he (v : B) : #(block f v) = 7 * ∑ j, if v ∈ f j then 1 else 0 := by
    rw [block, List.toFinset_card_of_nodup (nodup_varGadget (bound f v)), length_varGadget]
    rw [occ, length_toList, card_image_of_injective _ Fin.val_injective, card_filter]
  rw [columns, card_sigma]
  simp_rw [he, ← mul_sum]
  rw [sum_comm]
  simp [hf]
  omega

private def tag (m : ℕ) (v : B) (i : ℕ) : Option B × ℕ := (if i < 3 * m then none else some v, i)

open scoped Classical in
private noncomputable def support (m : ℕ) (c : Column B) : Finset (Option B × ℕ) :=
  c.2.toFinset.image (tag m c.1)

open scoped Classical in
private theorem uniform {c : Column B} (hc : c ∈ columns f) : #(support m c) = 3 := by
  have ht := isTriple_of_mem_varGadget (bound f c.1)
    (List.mem_toFinset.mp (mem_sigma.mp hc).2)
  rw [support, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    List.toFinset_card_of_nodup ht.2, ht.1]

open scoped Classical in
private theorem simple {c d : Column B} (hc : c ∈ columns f) (hd : d ∈ columns f)
    (he : support m c = support m d) : c = d := by
  obtain ⟨v, s⟩ := c
  obtain ⟨w, t⟩ := d
  have hs : s ∈ varGadget (3 * m) (occ f v) := List.mem_toFinset.mp (mem_sigma.mp hc).2
  have ht : t ∈ varGadget (3 * m) (occ f w) := List.mem_toFinset.mp (mem_sigma.mp hd).2
  have internal : ∃ i ∈ s, 3 * m ≤ i := by
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.mp (isTriple_of_mem_varGadget (bound f v) hs).1
    exact ⟨b, by simp, second_ge_of_mem_varGadget hs⟩
  obtain ⟨i, hi, hb⟩ := internal
  have hh : tag m v i ∈ support m ⟨w, t⟩ := he ▸ mem_image_of_mem _ (List.mem_toFinset.mpr hi)
  obtain ⟨j, _, hj⟩ := mem_image.mp hh
  have eji : j = i := congrArg Prod.snd hj
  subst j
  have ew : w = v := by simpa [tag, not_lt.mpr hb] using congrArg Prod.fst hj
  subst w
  have eq := congrArg (Finset.image Prod.snd) he
  simp only [support, image_image, Function.comp_def, tag, image_id'] at eq
  have est := varGadget_ext (bound f v) hs ht (fun u => by
    simpa using (show u ∈ s.toFinset ↔ u ∈ t.toFinset from eq ▸ Iff.rfl))
  rw [est]

open scoped Classical in
private noncomputable def line (l : Option B × ℕ) := (columns f).filter fun c => l ∈ support m c

open scoped Classical in
omit [Fintype B] in
private theorem incident (l : Option B × ℕ) (v : B) (t : List ℕ) :
    l ∈ support m ⟨v, t⟩ ↔ tag m v l.2 = l ∧ l.2 ∈ t := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    have : i = l.2 := congrArg Prod.snd e
    subst i
    exact ⟨e, List.mem_toFinset.mp hi⟩
  · rintro ⟨e, ht⟩
    exact mem_image.mpr ⟨l.2, List.mem_toFinset.mpr ht, e⟩

open scoped Classical in
private noncomputable def part (v : B) (a : Column B → Bool) :=
  (block f v).filter (fun t => a ⟨v, t⟩)

private def count (s : Finset (List ℕ)) (i : ℕ) := #(s.filter (i ∈ ·))

private theorem list_count (s : List (List ℕ)) (h : s.Nodup) (i : ℕ) :
    count s.toFinset i = s.countP (fun t => decide (i ∈ t)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _),
    List.toFinset_filter]
  simp [count]

open scoped Classical in
private theorem tally_line (a : Column B → Bool) (l : Option B × ℕ) :
    tally (line f l) a =
    ∑ v, if tag m v l.2 = l then count (part f v a) l.2 else 0 := by
  rw [tally, line, filter_filter, card_filter, columns, sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : tag m v l.2 = l
  · simp only [incident, e, true_and, ite_true, count, part, filter_filter, card_filter]
    exact sum_congr rfl fun t _ => by simp only [and_comm]
  · simp [incident, e]

open scoped Classical in
private theorem tally_internal (a : Column B → Bool) (v : B) (i : ℕ) :
    tally (line f (some v, 3 * m + i)) a = count (part f v a) (3 * m + i) := by
  rw [tally_line]
  simp [tag]

open scoped Classical in
omit [Fintype B] in
private theorem external (j : Fin m) (c : Fin 3) (v : B) :
    count (block f v) (3 * j.val + c.val) = if v ∈ f j then 1 else 0 := by
  rw [block, list_count _ (nodup_varGadget (bound f v))]
  split
  · rename_i h
    exact countP_varGadget_clause (unique_occ f v) (bound f v) ((occurs f v j).mpr h) c.isLt
  · rename_i h
    apply countP_varGadget_lt (by omega)
    intro k hk d hd e
    have eq : k = j.val := by omega
    exact h ((occurs f v j).mp (eq ▸ hk))

open scoped Classical in
private theorem tally_external (a : Column B → Bool) (j : Fin m) (c : Fin 3) :
    tally (line f (none, 3 * j.val + c.val)) a =
      ∑ v ∈ f j, count (part f v a) (3 * j.val + c.val) := by
  rw [tally_line]
  simp only [tag, show 3 * j.val + c.val < 3 * m by omega, ite_true]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  have hb : count (part f v a) (3 * j.val + c.val) ≤ count (block f v) (3 * j.val + c.val) :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [external, ite_eq_right hv] at hb
  exact Nat.eq_zero_of_le_zero hb

end Cslib.Logic.PL.CoupledFlow.Cyclic

namespace Cslib.Logic.PL.CoupledFlow.Cyclic

open Finset Cslib.Complexity.ThreeExactCoverRegular

variable {B : Type} {m : ℕ} (f : Fin m → Finset B)

private inductive Active : Option B × ℕ → Prop
  | outer (j : Fin m) (c : Fin 3) : Active (none, 3 * j.val + c.val)
  | inner (v : B) (t : ℕ) (h : t < 6 * (occ f v).length) : Active (some v, 3 * m + t)

open scoped Classical in
private noncomputable def lift (b : B → Bool) (x : Column B) : Bool :=
  if b x.1 then decide (x.2 ∈ gadgetTrue (3 * m) (occ f x.1))
  else decide (x.2 ∈ gadgetFalse (3 * m) (occ f x.1))

open scoped Classical in
private theorem lifted (b : B → Bool) (v : B) : part f v (lift f b) =
    if b v then (gadgetTrue (3 * m) (occ f v)).toFinset
    else (gadgetFalse (3 * m) (occ f v)).toFinset := by
  ext t
  cases h : b v
  · simpa [part, lift, h, block] using
      (show t ∈ gadgetFalse (3 * m) (occ f v) → t ∈ varGadget (3 * m) (occ f v)
        from gadgetFalse_subset)
  · simpa [part, lift, h, block] using
      (show t ∈ gadgetTrue (3 * m) (occ f v) → t ∈ varGadget (3 * m) (occ f v)
        from gadgetTrue_subset)

variable [Fintype B]

open scoped Classical in
private theorem active_of_mem {x : Column B} (hx : x ∈ columns f)
    {l : Option B × ℕ} (hl : l ∈ support m x) : Active f l := by
  obtain ⟨v, t⟩ := x
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
  have ht : t ∈ varGadget (3 * m) (occ f v) := List.mem_toFinset.mp (mem_sigma.mp hx).2
  have hu := mem_flatten_varGadget (List.mem_flatten.mpr ⟨t, ht, List.mem_toFinset.mp hi⟩)
  change Active f (tag m v i)
  rcases hu with ⟨j, hj, c, hc, rfl⟩ | ⟨h₁, h₂⟩
  · have := bound f v j hj
    simpa [tag, show 3 * j + c < 3 * m by omega] using
      (Active.outer (f := f) (⟨j, by omega⟩ : Fin m) ⟨c, hc⟩)
  · simpa [tag, not_lt.mpr h₁, Nat.add_sub_of_le h₁] using
      Active.inner (f := f) v (i - 3 * m) (by omega)

open scoped Classical in
private theorem regular (hf : ∀ j, #(f j) = 3) {l} (hl : Active f l) : #(line f l) = 3 := by
  have h : #(line f l) = tally (line f l) (fun _ => true) := by simp [tally]
  rw [h]
  cases hl with
  | outer j c =>
    rw [tally_external]
    have eq (v) (hv : v ∈ f j) : count (part f v fun _ => true) (3 * j.val + c.val) = 1 := by
      simpa [part, hv] using external f j c v
    rw [sum_congr rfl eq]
    simp [hf]
  | inner v i hi =>
    rw [tally_internal]
    simp only [part, filter_true, block]
    rw [list_count _ (nodup_varGadget (bound f v))]
    exact countP_varGadget_internal (bound f v) hi

open scoped Classical in
private theorem inner_one (b : B → Bool) (v : B) (t : ℕ) (h : t < 6 * (occ f v).length) :
    tally (line f (some v, 3 * m + t)) (lift f b) = 1 := by
  rw [tally_internal, lifted]
  split
  · rw [list_count _ (nodup_gadgetTrue _ _)]
    exact countP_gadgetTrue_internal (bound f v) h
  · rw [list_count _ (nodup_gadgetFalse _ _)]
    exact countP_gadgetFalse_internal h

open scoped Classical in
private theorem outer_count (b : B → Bool) (j : Fin m) (c : Fin 3) :
    tally (line f (none, 3 * j.val + c.val)) (lift f b) = tally (f j) b := by
  rw [tally_external, tally, card_filter]
  refine sum_congr rfl fun v hv => ?_
  rw [lifted]
  split
  · rw [list_count _ (nodup_gadgetTrue _ _)]
    exact countP_gadgetTrue_clause (unique_occ f v) (bound f v) ((occurs f v j).mpr hv) c.isLt
  · rw [list_count _ (nodup_gadgetFalse _ _)]
    exact countP_gadgetFalse_lt (by omega)

open scoped Classical in
/-- Cyclic forcing applies with no bound on the number of occurrences. -/
private theorem decode (a : Column B → Bool) (h : ∀ l, Active f l → tally (line f l) a = 1) :
    ∃ b, ∀ j, tally (f j) b = 1 := by
  have step (v : B) : ∃ bit : Bool, ∀ j : Fin m, v ∈ f j →
      count (part f v a) (3 * j.val + 0) = if bit then 1 else 0 := by
    have sub (s) (hs : s ∈ part f v a) : s ∈ varGadget (3 * m) (occ f v) :=
      List.mem_toFinset.mp (mem_filter.mp hs).1
    have hi (t : ℕ) (ht : t < 6 * (occ f v).length) :
        count ((part f v a).filter (· ∈ varGadget (3 * m) (occ f v))) (3 * m + t) = 1 := by
      rw [filter_true_of_mem sub, ← tally_internal]
      exact h _ (.inner v t ht)
    have hg := varGadget_forcing (unique_occ f v) (bound f v) (D := part f v a) hi
    rw [filter_true_of_mem sub] at hg
    rcases hg with hon | hoff
    · exact ⟨true, fun j hj => hon _ ((occurs f v j).mpr hj) 0 (by decide)⟩
    · exact ⟨false, fun j hj => hoff _ ((occurs f v j).mpr hj) 0 (by decide)⟩
  choose b hb using step
  refine ⟨b, fun j => ?_⟩
  have he := h _ (.outer j 0)
  rw [tally_external] at he
  refine Eq.trans ?_ he
  rw [tally, card_filter]
  exact sum_congr rfl fun v hv => (hb v j hv).symm

end Cslib.Logic.PL.CoupledFlow.Cyclic

namespace Cslib.Logic.PL.CoupledFlow

open Finset Cyclic Local

variable {I J : Type} [Fintype I]

variable {L k q m : ℕ}

/-- A one-owner interpretation of every column, valid on locally consistent rows. -/
public structure Encoding (M : View (V L) (State L k q)) (H : I → Finset J) where
  /-- The unique vertex whose observations determine the column. -/
  owner : I → V L
  /-- Column values under an arbitrary pair of flow labelings. -/
  bits : State L k q → I → Bool
  local_eq : ∀ i w w', M.see (owner i) w = M.see (owner i) w' → bits w i = bits w' i
  correct : ∀ l, (incidentAt H l).Nonempty → ∀ w,
    (∀ i ∈ incidentAt H l, M.good (owner i) w) → tally (incidentAt H l) (bits w) = 1

section
variable {B : Type} [Fintype B] (f : Fin m → Finset B)

open scoped Classical in
private noncomputable def hyper (x : ↥(columns f)) := support m x.val

open scoped Classical in
private theorem image_line (l : Option B × ℕ) :
    (incidentAt (hyper f) l).image Subtype.val = line f l := by
  ext x
  rw [mem_image, line, mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.property, (at_iff (H := hyper f)).mp hi⟩
  · rintro ⟨hx, hl⟩
    exact ⟨⟨x, hx⟩, at_iff.mpr hl, rfl⟩

open scoped Classical in
private theorem tally_eq (l : Option B × ℕ) (a : Column B → Bool) :
    tally (incidentAt (hyper f) l) (fun x => a x.val) = tally (line f l) a := by
  rw [← image_line]
  unfold tally
  rw [filter_image, card_image_of_injective _ Subtype.val_injective]

open scoped Classical in
private theorem live (l : Option B × ℕ) (h : (incidentAt (hyper f) l).Nonempty) : Active f l := by
  obtain ⟨i, hi⟩ := h
  exact active_of_mem f i.property ((at_iff (H := hyper f)).mp hi)

open scoped Classical in
private theorem cubic (hf : ∀ j, #(f j) = 3) : Cubic (hyper f) := by
  refine ⟨fun x y h => Subtype.ext (simple f x.property y.property h),
    fun x => uniform f x.property, fun l h => ?_⟩
  have he := regular f hf (live f l h)
  rwa [← image_line, card_image_of_injective _ Subtype.val_injective] at he

open scoped Classical in
private theorem no_cover (hf : ∀ j, #(f j) = 3) (hn : ∀ b, (∀ j, tally (f j) b = 1) → False) :
    ¬ ∃ a, Cover (hyper f) a := by
  rintro ⟨a, ha⟩
  let b (c : Column B) := if h : c ∈ columns f then a ⟨c, h⟩ else false
  obtain ⟨σ, hσ⟩ := decode f b (by
    intro l hl
    have he := regular f hf hl
    rw [← image_line, card_image_of_injective _ Subtype.val_injective] at he
    rw [← tally_eq]
    simpa [b] using ha l (card_pos.mp (by omega)))
  exact hn σ hσ

open scoped Classical in
private theorem represents (j : Fin m) (c : Fin 3) (v : B) (hv : v ∈ f j) :
    ∃ i ∈ incidentAt (hyper f) (none, 3 * j.val + c.val), i.val.1 = v := by
  have he := external f j c v
  rw [ite_eq_left hv] at he
  unfold count at he
  obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < #((block f v).filter (3 * j.val + c.val ∈ ·)))
  obtain ⟨hb, hi⟩ := mem_filter.mp ht
  refine ⟨⟨⟨v, t⟩, mem_sigma.mpr ⟨mem_univ _, hb⟩⟩, at_iff.mpr ?_, rfl⟩
  exact (incident _ v t).mpr ⟨by simp [tag, show 3 * j.val + c.val < 3 * m by omega], hi⟩

end

variable [NeZero q]
local notation "W" => State L k q
local notation "B₀" => Bit (V L) W

open scoped Classical in
private noncomputable def compile (M : View (V L) W) (f : Fin m → Finset B₀)
    (hf : ∀ j, Legal M (f j)) : Encoding M (hyper f) where
  owner i := Local.owner i.val.1
  bits w i := lift f (readBit M w) i.val
  local_eq i w w' he := by
    simp only [Local.owner] at he
    simp [lift, readBit, he]
  correct l hl w hw := by
    rw [tally_eq]
    cases live f l hl with
    | inner v t h => exact inner_one f _ v t h
    | outer j c =>
      rw [outer_count]
      apply (hf j).2
      intro v hv
      obtain ⟨i, hi, rfl⟩ := represents f j c v hv
      exact hw i hi

/-- Upper bound on columns after cyclic regularization. -/
@[expose] public def budget (L q : ℕ) [NeZero q] :=
  21 * (Fintype.card (V L) * (25 * cost (ZMod 2) + 25 * cost (ZMod q)))

open scoped Classical in
public theorem compile_no (p : Switch k → V L) (sink : V L) (hp : Function.Injective p)
    (hq : k < q) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      Fintype.card I ≤ budget L q ∧ Cubic H ∧ (¬ ∃ a, Cover H a) ∧
      Nonempty (Encoding (view p sink q) H) := by
  obtain ⟨F, hF, hl, hn⟩ := raw_no (q := q) p sink hp hq
  let e := (Fintype.equivFin ↥F).symm
  let f (i) := (e i).val
  have hf (i) : Legal (view p sink q) (f i) := hl _ (e i).property
  have ht (i) := (hf i).1
  refine ⟨↥(columns f), Option B₀ × ℕ, inferInstance, hyper f, ?_, cubic f ht,
    no_cover f ht ?_, ⟨compile _ f hf⟩⟩
  · rw [Fintype.card_coe, size f ht, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ hF
  · intro b hb
    apply hn b
    intro s hs
    obtain ⟨i, he⟩ := e.surjective ⟨s, hs⟩
    simpa [f, he] using hb i

end Cslib.Logic.PL.CoupledFlow
