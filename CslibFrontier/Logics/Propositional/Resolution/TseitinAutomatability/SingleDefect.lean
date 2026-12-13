/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Logics.Propositional.Tseitin

/-!
# Single-defect Tseitin assignments and residual-charge cosets

Tseitin-specific single-defect assignment and residual-charge coset counting used in the
treewidth-parameterized regular Resolution lower bound (`TreewidthLB.lean`), following
[ItsyksonSmirnov2026]:

* `Cslib.Logic.PL.Tseitin.singleDefectSet ends χ v₀` consists of all edge assignments satisfying
  every vertex parity constraint except at the defect vertex `v₀` (whose constraint is flipped).
* `Cslib.Logic.PL.Tseitin.singleDefectExt ends χ v₀ F α` restricts to extensions of a partial
  assignment `α` on `F`. Every nonempty coset has exact size `#(Multigraph.cycleSpace ends F)`
  (`card_singleDefectExt_eq_of_nonempty`), and `singleDefectExt_nonempty_of_residualCharge` gives
  the sufficient residual-charge condition (`residualCharge`) on components of `graphWithout ends F`
  for `singleDefectExt` to be nonempty.

## Main definitions

* `Cslib.Logic.PL.Tseitin.singleDefectSet`: single-defect edge assignments with defect at `v₀`.
* `Cslib.Logic.PL.Tseitin.singleDefectExt`: single-defect assignments extending `α` on `F`.
* `Cslib.Logic.PL.Tseitin.residualCharge`: residual parity charge of a vertex subset `U` under `α`.

## Main results

* `Cslib.Logic.PL.Tseitin.card_singleDefectExt_eq_of_nonempty`: every nonempty single-defect coset
  has exact cardinality `#(Multigraph.cycleSpace ends F)`.
* `Cslib.Logic.PL.Tseitin.card_singleDefectExt_le`: `#(singleDefectExt) ≤ #(cycleSpace ends F)`.
* `Cslib.Logic.PL.Tseitin.card_singleDefectSet_eq`: on a connected multigraph with odd total
  charge, `#(singleDefectSet) = #(cycleSpace ends ∅)`.
* `Cslib.Logic.PL.Tseitin.singleDefectExt_nonempty_of_residualCharge`: residual-charge condition
  guaranteeing nonemptiness of `singleDefectExt`.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Multigraph

section SingleDefect

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Single-defect assignments: edge assignments satisfying all vertex constraints except `v₀`,
where `v₀`'s constraint is flipped (given odd total charge). -/
@[expose] def singleDefectSet (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) : Finset (E → Bool) :=
  Finset.univ.filter fun σ =>
    ∀ v : V, Cslib.parityOn (incidence ends v) σ = (decide (v = v₀) ^^ χ v)

/-- Single-defect assignments matching `α` on `F`. -/
@[expose] def singleDefectExt (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : Finset (E → Bool) :=
  (singleDefectSet ends χ v₀).filter fun σ => ∀ e ∈ F, σ e = α e

/-- Every nonempty `singleDefectExt` coset has exact cardinality `#(cycleSpace ends F)`. -/
theorem card_singleDefectExt_eq_of_nonempty {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} (hne : (singleDefectExt ends χ v₀ F α).Nonempty) :
    (singleDefectExt ends χ v₀ F α).card = (cycleSpace ends F).card := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter] at hσ₀
  symm
  refine Finset.card_bij (fun τ _ => σ₀ + τ) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_cycleSpace] at hτ
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩, fun e he => by
      simp only [Pi.add_apply, Bool.add_eq_xor, hτ.1 e he, Bool.xor_false, hσ₀.2 e he]⟩
    rw [Cslib.parityOn_add, hσ₀.1.2 v, hτ.2 v, Bool.xor_false]
  · intro τ₁ _ τ₂ _ h
    funext e
    have he := congrFun h e
    simp only [Pi.add_apply, Bool.add_eq_xor] at he
    cases h0 : σ₀ e <;> cases h1 : τ₁ e <;> cases h2 : τ₂ e <;> simp_all
  · intro σ hσ
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter] at hσ
    refine ⟨σ₀ + σ, mem_cycleSpace.2 ⟨fun e he => by
        simp only [Pi.add_apply, Bool.add_eq_xor, hσ₀.2 e he, hσ.2 e he, Bool.xor_self],
      fun v => ?_⟩, ?_⟩
    · rw [Cslib.parityOn_add, hσ₀.1.2 v, hσ.1.2 v, Bool.xor_self]
    · funext e
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases σ₀ e <;> cases σ e <;> rfl

/-- `#(singleDefectExt ends χ v₀ F α) ≤ #(cycleSpace ends F)`. -/
theorem card_singleDefectExt_le (ends : E → Sym2 V) (χ : V → Bool) (v₀ : V) (F : Finset E)
    (α : E → Bool) : (singleDefectExt ends χ v₀ F α).card ≤ (cycleSpace ends F).card := by
  rcases (singleDefectExt ends χ v₀ F α).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · exact (card_singleDefectExt_eq_of_nonempty hne).le

/-- On a connected multigraph with odd total charge, `#(singleDefectSet) = #(cycleSpace ends ∅)`. -/
theorem card_singleDefectSet_eq {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true) (v₀ : V) :
    (singleDefectSet ends χ v₀).card = (cycleSpace ends ∅).card := by
  obtain ⟨σ₀, hσ₀⟩ := exists_forall_parityOn_incidence_eq hG χ v₀
  have hmem : σ₀ ∈ singleDefectExt ends χ v₀ ∅ (fun _ => false) := by
    rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩, fun _ h => by simp at h⟩
    have hv := hσ₀ v
    rw [hodd, Bool.true_and] at hv
    exact hv
  have hEq : singleDefectSet ends χ v₀ = singleDefectExt ends χ v₀ ∅ (fun _ => false) := by
    ext σ; simp [singleDefectExt]
  rw [hEq]
  exact card_singleDefectExt_eq_of_nonempty ⟨σ₀, hmem⟩

/-- Residual parity charge of a vertex subset `U` under `α` on `edgeCut ends U`. -/
@[expose] def residualCharge (ends : E → Sym2 V) (χ : V → Bool) (U : Finset V) (α : E → Bool) :
    Bool :=
  Cslib.parityOn U χ ^^ Cslib.parityOn (edgeCut ends U) α

/-- Solve the Tseitin parity constraints inside a single connected component `compOf ends F u₀`
over internal edges outside `F`, given boundary assignment `α` on `F`. -/
private theorem exists_component_parity_solution {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool} {u₀ : V}
    (hcharge : residualCharge ends χ (compOf ends F u₀) α = decide (v₀ ∈ compOf ends F u₀)) :
    ∃ σU : E → Bool,
      ∀ v ∈ compOf ends F u₀,
        Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := by
  classical
  let U := compOf ends F u₀
  let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
  have hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he => (Finset.mem_filter.1 he).2.2
  let endsU := subgraphEnds hEU
  have hconnU : (toSimpleGraph endsU).Connected := connected_subgraphEnds_compOf F u₀
  let χU : {v // v ∈ U} → Bool := fun v => χ v.val ^^ Cslib.parityOn (incidence ends v.val ∩ F) α
  let rootU : {v // v ∈ U} := if h : v₀ ∈ U then ⟨v₀, h⟩ else ⟨u₀, self_mem_compOf ends F u₀⟩
  obtain ⟨σSub, hσSub⟩ := exists_forall_parityOn_incidence_eq hconnU χU rootU
  have htot : Cslib.parityOn Finset.univ χU = residualCharge ends χ U α := by
    have h1 : Cslib.parityOn Finset.univ χU =
        (Cslib.parityOn U χ ^^
          Cslib.parityOn U (fun v => Cslib.parityOn (incidence ends v ∩ F) α)) := by
      have hχU : χU = (fun v : {x // x ∈ U} => χ v.val) +
          (fun v : {x // x ∈ U} => Cslib.parityOn (incidence ends v.val ∩ F) α) := rfl
      rw [hχU, Cslib.parityOn_add]
      congr 1
      · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
        exact Finset.sum_coe_sort U χ
      · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
        exact Finset.sum_coe_sort U (fun v => Cslib.parityOn (incidence ends v ∩ F) α)
    rw [h1, residualCharge]
    congr 1
    have hcut_inter : Cslib.parityOn (edgeCut ends U) α =
        Cslib.parityOn (edgeCut ends U) (fun e => if e ∈ F then α e else false) :=
      Cslib.parityOn_congr fun e he => (ite_eq_left (edgeCut_compOf_subset ends F u₀ he)).symm
    rw [hcut_inter, parityOn_edgeCut_eq_parityOn_incidence]
    refine Cslib.parityOn_congr fun v _ => ?_
    simp only [Cslib.parityOn_eq_sum]
    change ∑ i ∈ incidence ends v ∩ F, α i =
      ∑ e ∈ incidence ends v, if e ∈ F then α e else (0 : Bool)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp [Finset.mem_inter]) fun _ _ => rfl
  let σU : E → Bool := fun e => if he : e ∈ EU then σSub ⟨e, he⟩ else false
  refine ⟨σU, fun v hv => ?_⟩
  have hpart : incidence ends v = (incidence ends v ∩ F) ∪ (incidence ends v \ F) := by
    ext e; by_cases he : e ∈ F <;> simp
  rw [hpart, Cslib.parityOn_union (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)]
  have hFpart : Cslib.parityOn (incidence ends v ∩ F) (fun e => if e ∈ F then α e else σU e) =
      Cslib.parityOn (incidence ends v ∩ F) α :=
    Cslib.parityOn_congr fun e he => ite_eq_left (Finset.mem_inter.1 he).2
  have hmemEU : ∀ e ∈ incidence ends v \ F, e ∈ EU := by
    intro e he
    obtain ⟨hvinc, heF⟩ := Finset.mem_sdiff.1 he
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    rw [mem_incidence_of_ends_eq hab] at hvinc
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => ?_⟩
    rw [hab, Sym2.mem_iff] at hw
    rcases hvinc.1 with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hv
    · exact mem_compOf.2 ((mem_compOf.1 hv).trans
        (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hvinc.2, e, heF, hab⟩))
    · exact mem_compOf.2 ((mem_compOf.1 hv).trans (SimpleGraph.Adj.reachable
        (G := graphWithout ends F) ⟨hvinc.2.symm, e, heF, hab.trans Sym2.eq_swap⟩))
    · exact hv
  have hnotFpart : Cslib.parityOn (incidence ends v \ F) (fun e => if e ∈ F then α e else σU e) =
      Cslib.parityOn (incidence endsU ⟨v, hv⟩) σSub := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, hmemEU e he⟩)
      (fun e he => (mem_incidence_subgraphEnds hEU ⟨v, hv⟩ _).2 (Finset.mem_sdiff.1 he).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨e, heEU⟩ heinc => ⟨e, Finset.mem_sdiff.2
        ⟨(mem_incidence_subgraphEnds hEU ⟨v, hv⟩ ⟨e, heEU⟩).1 heinc,
          (Finset.mem_filter.1 heEU).2.1⟩, rfl⟩)
      (fun e he => by
        rw [ite_eq_right (Finset.mem_sdiff.1 he).2]
        exact dite_eq_left (hmemEU e he))
  rw [hFpart, hnotFpart, hσSub ⟨v, hv⟩, htot, hcharge]
  by_cases hv₀ : v₀ ∈ U
  · have hreq : decide ((⟨v, hv⟩ : {x // x ∈ U}) = rootU) = decide (v = v₀) := by
      simp [rootU, hv₀, Subtype.ext_iff]
    rw [decide_eq_true hv₀, hreq]
    dsimp only [χU]
    cases decide (v = v₀) <;> cases χ v <;> cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl
  · have hvv₀ : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
    have hdec : decide (v₀ ∈ compOf ends F u₀) = false := decide_eq_false hv₀
    simp only [hdec, hvv₀, decide_false, Bool.false_and, Bool.false_xor, χU]
    cases χ v <;> cases Cslib.parityOn (incidence ends v ∩ F) α <;> rfl

/-- A partial assignment `α` on `F` extends to `singleDefectSet ends χ v₀` whenever every component
of `graphWithout ends F` not containing `v₀` has `residualCharge = false` and the component of `v₀`
has `residualCharge = true`. -/
theorem singleDefectExt_nonempty_of_residualCharge {ends : E → Sym2 V} {χ : V → Bool} {v₀ : V}
    {F : Finset E} {α : E → Bool}
    (hodd : residualCharge ends χ (compOf ends F v₀) α = true)
    (heven : ∀ U ∈ components ends F, U ≠ compOf ends F v₀ →
      residualCharge ends χ U α = false) :
    (singleDefectExt ends χ v₀ F α).Nonempty := by
  classical
  have hcomp_sol : ∀ U ∈ components ends F,
      ∃ σU : E → Bool,
        ∀ v ∈ U, Cslib.parityOn (incidence ends v) (fun e => if e ∈ F then α e else σU e) =
          (decide (v = v₀) ^^ χ v) := by
    intro U hU
    obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.1 hU
    refine exists_component_parity_solution ?_
    by_cases hv₀ : v₀ ∈ compOf ends F u₀
    · rw [decide_eq_true hv₀, (compOf_eq_of_mem hv₀).symm]
      exact hodd
    · rw [decide_eq_false hv₀]
      exact heven _ hU fun heq => hv₀ (heq ▸ self_mem_compOf ends F v₀)
  choose σComp hσComp_eq using hcomp_sol
  let σ : E → Bool := fun e =>
    if e ∈ F then α e
    else if h : ∃ a b, ends e = s(a, b) then
      σComp (compOf ends F (Classical.choose h)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) e
    else false
  refine ⟨σ, ?_⟩
  rw [singleDefectExt, Finset.mem_filter, singleDefectSet, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun v => ?_⟩, fun e he => by simp [σ, he]⟩
  have hvU : compOf ends F v ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hagree : ∀ e ∈ incidence ends v,
      σ e = (if e ∈ F then α e else σComp (compOf ends F v) hvU e) := by
    intro e he
    by_cases heF : e ∈ F
    · simp [σ, heF]
    · simp only [σ, heF, ↓reduceIte]
      have hex : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
      rw [dite_eq_left hex]
      let a := Classical.choose hex
      have hab : ends e = s(a, Classical.choose (Classical.choose_spec hex)) :=
        Classical.choose_spec (Classical.choose_spec hex)
      rw [mem_incidence_of_ends_eq hab] at he
      have hcomp_eq : compOf ends F a = compOf ends F v := by
        rcases he.1 with rfl | rfl
        · rfl
        · exact compOf_eq_of_mem (mem_compOf.2
            (SimpleGraph.Adj.reachable (G := graphWithout ends F)
              ⟨he.2.symm, e, heF, hab.trans Sym2.eq_swap⟩))
      congr 1
  rw [Cslib.parityOn_congr hagree]
  exact hσComp_eq (compOf ends F v) hvU v (self_mem_compOf ends F v)

end SingleDefect

end Cslib.Logic.PL.Tseitin
