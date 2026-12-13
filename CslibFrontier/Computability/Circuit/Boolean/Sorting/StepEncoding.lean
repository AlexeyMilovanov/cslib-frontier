/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import CslibFrontier.Tactic.PolyTime

/-!
# Native code composition for recursive bitonic stages

A split into halves and a sequential stage each wire the saved controls and records using their
flat offsets. A typed code already lists its output wires, so their count is available
in unary even when the separate record count and width are unknown.

## Main results

* `halves_uniform` and `chain_uniform` emit the forward codes given binary split positions.
* `unhalves_uniform` and `unchain_uniform` emit the reverse codes using the saved control counts.
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private theorem output_width {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}
    {c : (x : α) → Circuit signature (n x) (m x)}
    (hc : ComputableInPolyTime (fun x => (c x).code) enc encCode) :
    ComputableInPolyTime m enc encUnary := by
  have h : ComputableInPolyTime (fun x => (c x).code.2.length) enc encUnary := by polytime
  simpa only [Circuit.code, List.length_ofFn] using h

private theorem collect_val (a b n m r : ℕ)
    (i : Fin ((a + b) * 2 + (n + m) * r)) :
    ((let src := ((layout a n r).sumCongr (layout b m r)).trans finSumFinEquiv
     let dst := (((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr
        (finSumFinEquiv.prodCongr (Equiv.refl _))).trans (layout (a + b) (n + m) r))
     let perm := (((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr
        (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin r))).trans (Equiv.sumSumSumComm _ _ _ _))
     src (perm (dst.symm i))) : Fin ((a * 2 + n * r) + (b * 2 + m * r))).val =
      if i.val < (a + b) * 2 then
        if i.val < a * 2 then i.val else a * 2 + n * r + (i.val - a * 2)
      else
        let j := i.val - (a + b) * 2
        if j < n * r then a * 2 + j else (a * 2 + n * r) + b * 2 + (j - n * r) := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · have hl : bit.val + 2 * lo.val < a * 2 := by omega
      have hs : bit.val + 2 * lo.val < (a + b) * 2 := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, hl, hs]
    · have h : bit.val + 2 * (a + hi.val) < (a + b) * 2 := by omega
      have hl : ¬bit.val + 2 * (a + hi.val) < a * 2 := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h, hl]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · have h := (finProdFinEquiv (lo, bit)).isLt
      simp only [finProdFinEquiv_apply_val] at h
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h]
    · have h : ¬bit.val + (n * r + r * hi.val) < n * r := by omega
      simp [layout, Equiv.sumSumSumComm, -finProdFinEquiv_symm_apply,
        -Fin.natAdd_eq_addNat, h, Nat.mul_add, Nat.mul_comm r n]; omega

private theorem collect_uniform {α : Type} {enc : α ↪ List Bool} {input a b n r : α → ℕ}
    {left : (x : α) → Circuit signature (input x) (a x * 2 + n x * r x)}
    {right : (x : α) → Circuit signature (input x) (b x * 2 + n x * r x)}
    (hi : ComputableInPolyTime input enc encNat)
    (hw : ComputableInPolyTime (fun x => n x * r x) enc encUnary)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (collect (left x) (right x)).code) enc encCode := by
  have ha : ComputableInPolyTime (fun x => a x * 2) enc encUnary := by
    simpa only [Nat.add_sub_cancel] using unary_sub' (output_width hl) hw
  have hb : ComputableInPolyTime (fun x => b x * 2) enc encUnary := by
    simpa only [Nat.add_sub_cancel] using unary_sub' (output_width hh) hw
  unfold collect Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi _
    (Circuit.computableInPolyTime_code_append hi hl hh)
  apply Circuit.computableInPolyTime_code_wiring
  · simp only [Nat.add_mul]
    polytime
  · let ei := Circuit.encWithFinUnary enc (fun x => (a x + b x) * 2 + (n x + n x) * r x)
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hal := ha.comp hp
    have hbr := hb.comp hp
    have hnr := hw.comp hp
    simp only [Function.comp_def] at hal hbr hnr
    simp only [Function.comp_def, collect_val, Nat.add_mul]
    exact unary_to_binary.comp (by polytime)

/-- Emit the two halves given only their common input width in binary. -/
theorem halves_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {left : (x : α) → Circuit signature (n x * r x) (a x * 2 + n x * r x)}
    {right : (x : α) → Circuit signature (n x * r x) (b x * 2 + n x * r x)}
    (hw : ComputableInPolyTime (fun x => n x * r x) enc encNat)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (halves (left x) (right x)).code) enc encCode := by
  have hs := binary_to_unary_bounded hw (output_width hl) (fun _ => Nat.le_add_left ..)
  have hi : ComputableInPolyTime (fun x => (n x + n x) * r x) enc encNat := by
    simp only [Nat.add_mul]
    polytime
  unfold halves
  apply collect_uniform hi hs
  · apply Circuit.computableInPolyTime_code_comp hi hl
    apply Circuit.computableInPolyTime_code_wiring hs
    simp only [bitonicMergeCircuit.firstHalf_val]
    polytime
  · apply Circuit.computableInPolyTime_code_comp hi hh
    apply Circuit.computableInPolyTime_code_wiring hs
    simp only [bitonicMergeCircuit.secondHalf_val]
    have off := hw.comp (Circuit.computableInPolyTime_withFinUnary_fst
      (id' (encIn := Circuit.encWithFinUnary enc (fun x => n x * r x))))
    exact binary_add.comp (off.prod (by polytime))

private theorem chain_val (a b m r : ℕ) (i : Fin ((a + b) * 2 + m * r)) :
    ((let src := (finProdFinEquiv.sumCongr (layout b m r)).trans finSumFinEquiv
      let dst := (((finSumFinEquiv.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _)).trans
        (layout (a + b) m r))
      let perm := (((Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc _ _ _))
      src (perm (dst.symm i))) : Fin (a * 2 + (b * 2 + m * r))).val = i.val := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
    · simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]
    · simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp [layout, Equiv.sumAssoc, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]; omega

/-- Emit the traced composition from the binary input and first-stage control counts.
The remaining widths follow from the two lists of output wires. -/
theorem chain_uniform {α : Type} {enc : α ↪ List Bool} {input a b n m r : α → ℕ}
    {first : (x : α) → Circuit signature (input x) (a x * 2 + n x * r x)}
    {second : (x : α) → Circuit signature (n x * r x) (b x * 2 + m x * r x)}
    (hi : ComputableInPolyTime input enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hf : ComputableInPolyTime (fun x => (first x).code) enc encCode)
    (hs : ComputableInPolyTime (fun x => (second x).code) enc encCode) :
    ComputableInPolyTime (fun x => (chain (first x) (second x)).code) enc encCode := by
  have ht : ComputableInPolyTime (fun x => a x * 2) enc encUnary :=
    binary_to_unary_bounded (by polytime) (output_width hf) (fun _ => Nat.le_add_right ..)
  have hw : ComputableInPolyTime (fun x => n x * r x) enc encUnary := by
    simpa only [Nat.add_sub_cancel_left] using unary_sub' (output_width hf) ht
  have hparallel := computableInPolyTime_parallelCode (unary_to_binary.comp ht)
    (unary_to_binary.comp hw) (Circuit.computableInPolyTime_code_id (σ := signature) ht) hs
  simp only [parallelCode_code] at hparallel
  unfold chain Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi _
    (Circuit.computableInPolyTime_code_comp hi hparallel hf)
  apply Circuit.computableInPolyTime_code_wiring
  · simpa only [Nat.add_mul, Nat.add_assoc] using unary_add' ht (output_width hs)
  · simp only [Function.comp_def, chain_val]
    polytime

private theorem select_val {a t n m r : ℕ} {cs : Fin a → Fin t} {rs : Fin n → Fin m}
    {fc fr : ℕ} (hc : ∀ j, (cs j).val = fc + j.val) (hr : ∀ j, (rs j).val = fr + j.val)
    (i : Fin (a * 2 + n * r)) :
    ((layout t m r) (Sum.map (Prod.map cs id) (Prod.map rs id) ((layout a n r).symm i))).val =
      if i.val < a * 2 then fc * 2 + i.val else t * 2 + fr * r + (i.val - a * 2) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h := (finProdFinEquiv (j, bit)).isLt
    simp only [finProdFinEquiv_apply_val] at h
    simp [layout, -finProdFinEquiv_symm_apply, hc, h]; omega
  · obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp [layout, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat, hr, Nat.mul_add,
      Nat.mul_comm r fr]; omega

private theorem select_uniform {α : Type} {enc : α ↪ List Bool} {a t n m r fc fr : α → ℕ}
    {cs : (x : α) → Fin (a x) → Fin (t x)} {rs : (x : α) → Fin (n x) → Fin (m x)}
    (ha : ComputableInPolyTime a enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hw : ComputableInPolyTime (fun x => n x * r x) enc encUnary)
    (hf : ComputableInPolyTime fc enc encUnary)
    (hg : ComputableInPolyTime (fun x => fr x * r x) enc encUnary)
    (hcs : ∀ x j, (cs x j).val = fc x + j.val) (hrs : ∀ x j, (rs x j).val = fr x + j.val) :
    ComputableInPolyTime (fun x => (select (r := r x) (cs x) (rs x)).code) enc encCode := by
  unfold select Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_wiring (by polytime)
  have off := hg.comp (Circuit.computableInPolyTime_withFinUnary_fst
    (id' (encIn := Circuit.encWithFinUnary enc (fun x => a x * 2 + n x * r x))))
  simp only [Function.comp_def] at off
  simp only [Function.comp_def, select_val (hcs _) (hrs _)]
  exact unary_to_binary.comp (by polytime)

private theorem unhalves_val (n r : ℕ) (i : Fin ((n + n) * r)) :
    ((let src := (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv
      let dst := (finSumFinEquiv.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
      src (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin r) (dst.symm i))) :
        Fin (n * r + n * r)).val = i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
  · simp [Equiv.sumProdDistrib, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]
  · simp [Equiv.sumProdDistrib, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat,
      Nat.mul_add, Nat.mul_comm r n]; omega

/-- Emit the exact reverse circuit on both halves of the controls and records. -/
theorem unhalves_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {left : (x : α) → Circuit signature (a x * 2 + n x * r x) (n x * r x)}
    {right : (x : α) → Circuit signature (b x * 2 + n x * r x) (n x * r x)}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hl : ComputableInPolyTime (fun x => (left x).code) enc encCode)
    (hh : ComputableInPolyTime (fun x => (right x).code) enc encCode) :
    ComputableInPolyTime (fun x => (unhalves (left x) (right x)).code) enc encCode := by
  have hw := output_width hl
  have ht : ComputableInPolyTime (fun x => a x + b x) enc encUnary := by polytime
  have hrows : ComputableInPolyTime (fun x => (n x + n x) * r x) enc encUnary := by
    simp only [Nat.add_mul]
    polytime
  have hi : ComputableInPolyTime (fun x => (a x + b x) * 2 + (n x + n x) * r x) enc encNat :=
    by polytime
  unfold unhalves Circuit.wiringOn
  apply Circuit.computableInPolyTime_code_comp hi
  · apply Circuit.computableInPolyTime_code_wiring hrows
    simp only [Function.comp_def, unhalves_val]
    polytime
  · apply Circuit.computableInPolyTime_code_append hi
    · apply Circuit.computableInPolyTime_code_comp hi hl
      exact select_uniform (fr := fun _ => 0) ha ht hw (const 0) (by simp only [zero_mul]; polytime)
        (fun _ _ => by simp) (fun _ _ => by simp)
    · exact Circuit.computableInPolyTime_code_comp hi hh
        (select_uniform hb ht hw ha hw (fun _ _ => rfl) (fun _ _ => rfl))

private theorem unchain_val (a b n r : ℕ) (i : Fin (a * 2)) :
    ((layout (a + b) n r) (Sum.inl (Fin.castAdd b (finProdFinEquiv.symm i).1,
      (finProdFinEquiv.symm i).2))).val = i.val := by
  obtain ⟨⟨j, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [layout, -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

/-- Emit the exact reverse sequential circuit, feeding the first stage its saved decisions. -/
theorem unchain_uniform {α : Type} {enc : α ↪ List Bool} {a b n r : α → ℕ}
    {first : (x : α) → Circuit signature (a x * 2 + n x * r x) (n x * r x)}
    {second : (x : α) → Circuit signature (b x * 2 + n x * r x) (n x * r x)}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun x => (first x).code) enc encCode)
    (hs : ComputableInPolyTime (fun x => (second x).code) enc encCode) :
    ComputableInPolyTime (fun x => (unchain (first x) (second x)).code) enc encCode := by
  have hw := output_width hf
  have ht : ComputableInPolyTime (fun x => a x + b x) enc encUnary := by polytime
  have hi : ComputableInPolyTime (fun x => (a x + b x) * 2 + n x * r x) enc encNat := by
    polytime
  unfold unchain
  apply Circuit.computableInPolyTime_code_comp hi hf
  apply Circuit.computableInPolyTime_code_append hi
  · unfold Circuit.wiringOn
    apply Circuit.computableInPolyTime_code_wiring (by polytime)
    simp only [Function.comp_def, unchain_val]
    polytime
  · apply Circuit.computableInPolyTime_code_comp hi hs
    exact select_uniform (fr := fun _ => 0) hb ht hw ha (by simp only [zero_mul]; polytime)
      (fun _ _ => rfl) (fun _ _ => by simp)

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit
