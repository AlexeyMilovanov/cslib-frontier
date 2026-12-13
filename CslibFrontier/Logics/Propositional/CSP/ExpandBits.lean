/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction
public import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD

/-!
# Binary-code expansion for weighted finite-domain CSPs

A weighted constraint satisfaction problem over the finite domain `Fin q` can be compiled into a
weighted Boolean CSP over `Bool` without adding separate domain-validity constraints: each variable
`v : ℕ` is expanded into its `b = CSP.bitWidth q` Boolean bit variables `v * b, …, v * b + b - 1`
(`CSP.expandBits`), and each constraint table assigns weight `0` to every bit pattern containing an
unused code `≥ q` (`CSP.weightBoolean`).

Because every occurring variable of `F` appears in at least one constraint of `F`, any Boolean
assignment that places an invalid `b`-bit code at an occurring variable makes that constraint's
weight zero and kills the entire product. Hence the partition function is preserved identically over
any semiring `R` (`CSP.partitionFunction_expandBits`), with no auxiliary `Option Rel` alphabet, no
declared variable bound `N`, and zero occurrence blowup: every bit variable `x` occurs exactly as
many times as its original variable `x / b` (`CSP.count_vars_expandBits`), while the number of
variables and total variable occurrences scale by exactly `b` (`CSP.numVars_expandBits`,
`CSP.length_vars_expandBits`).

## Main definitions

* `Cslib.Logic.PL.CSP.expandBits`: replace each variable in every constraint scope by its
  `CSP.bitWidth q` bit variables.
* `Cslib.Logic.PL.CSP.weightBoolean`: lift a `Fin q`-domain weighting into a Boolean weighting that
  decodes `b`-bit blocks and assigns weight `0` to invalid bit codes `≥ q`.

## Main results

* `Cslib.Logic.PL.CSP.length_vars_expandBits`, `Cslib.Logic.PL.CSP.numVars_expandBits`,
  `Cslib.Logic.PL.CSP.count_vars_expandBits`: exact variable, occurrence, and multiplicity laws
  for `expandBits`.
* `Cslib.Logic.PL.CSP.length_mem_expandBits`, `Cslib.Logic.PL.CSP.weightBoolean_le`: scope-length
  and weight-bound preservation.
* `Cslib.Logic.PL.CSP.partitionFunction_expandBits`: exact preservation of `CSP.partitionFunction`
  over any semiring `R`.
-/

public section

namespace Cslib.Logic.PL.CSP

open Cslib.BitString

variable {Rel : Type*}

/-! ### Binary-code expansion and lifted weights -/

/-- Expand each variable `v` in every constraint scope of `F` into its `CSP.bitWidth q` Boolean
bit variables `v * b, …, v * b + b - 1`. -/
@[expose] def expandBits (q : ℕ) (F : CSP Rel ℕ) : CSP Rel ℕ :=
  F.map fun c => ⟨c.rel, c.scope.flatMap (CSP.bitScope (CSP.bitWidth q))⟩

/-- Lift a `Fin q`-domain weighting `wt` to a Boolean weighting: decode chunks of width
`b = CSP.bitWidth q` and give weight `0` whenever the length is not a multiple of `b`, any decoded
chunk is `≥ q`, or `q = 0`. -/
@[expose] def weightBoolean {R : Type*} [Zero R] (q : ℕ) (wt : Rel → List (Fin q) → R)
    (r : Rel) (bs : List Bool) : R :=
  let b := CSP.bitWidth q
  if hq : 0 < q then
    let vals := CSP.decodeChunks b (bs.length / b) bs
    if (bs.length % b == 0) && vals.all (decide <| · < q) then
      wt r (vals.map (CSP.toFin q hq))
    else 0
  else 0

/-! ### Variables, occurrences, arities, and weight bounds -/

/-- The variable list of `F.expandBits q` is obtained by expanding each variable occurrence of `F`
into its bit block. -/
theorem vars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).vars = F.vars.flatMap (CSP.bitScope (CSP.bitWidth q)) := by
  simp only [expandBits, CSP.vars, List.flatMap_map, List.flatMap_assoc]

/-- Expanding into `b`-bit blocks multiplies the total number of variable occurrences by `b`. -/
theorem length_vars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).vars.length = F.vars.length * CSP.bitWidth q := by
  rw [vars_expandBits, List.length_flatMap_of_forall_length_eq fun _ _ => CSP.bitScope_length _ _]

/-- For positive block width `b`, `x` belongs to the bit block of `v` iff `v = x / b`. -/
private theorem mem_bitScope_iff_div {b v x : ℕ} (hb : 0 < b) :
    x ∈ CSP.bitScope b v ↔ v = x / b := by
  rw [CSP.mem_bitScope_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (Nat.mul_add_div_of_lt v hj).symm
  · rintro rfl
    exact ⟨x % b, Nat.mod_lt x hb, (Nat.div_add_mod' x b).symm⟩

/-- A bit variable `x` occurs in `F.expandBits q` iff its original variable `x / bitWidth q` occurs
in `F`. -/
theorem mem_vars_expandBits_iff {q : ℕ} {F : CSP Rel ℕ} {x : ℕ} :
    x ∈ (F.expandBits q).vars ↔ x / CSP.bitWidth q ∈ F.vars := by
  rw [vars_expandBits, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hxv⟩
    rwa [← (mem_bitScope_iff_div (CSP.one_le_bitWidth q)).mp hxv]
  · intro hv
    exact ⟨x / CSP.bitWidth q, hv, (mem_bitScope_iff_div (CSP.one_le_bitWidth q)).mpr rfl⟩

/-- Every bit variable `x` occurs in `F.expandBits q` exactly as many times as `x / bitWidth q`
occurs in `F`. -/
theorem count_vars_expandBits (q : ℕ) (F : CSP Rel ℕ) (x : ℕ) :
    (F.expandBits q).vars.count x = F.vars.count (x / CSP.bitWidth q) := by
  set b := CSP.bitWidth q
  have hb : 0 < b := CSP.one_le_bitWidth q
  have hbit (v : ℕ) : (CSP.bitScope b v).count x = if v = x / b then 1 else 0 := by
    have hnd : (CSP.bitScope b v).Nodup :=
      List.nodup_range.map fun i j hij => by omega
    rw [List.Nodup.count hnd]
    simp only [mem_bitScope_iff_div hb]
  rw [vars_expandBits, List.count_flatMap, List.count_eq_length_filter, List.length_filter_eq_sum]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  simpa only [Function.comp_apply, beq_iff_eq] using hbit v

/-- Expanding into `b`-bit blocks multiplies the number of distinct occurring variables by `b`. -/
theorem numVars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).numVars = F.numVars * CSP.bitWidth q := by
  set b := CSP.bitWidth q
  have hb : 0 < b := CSP.one_le_bitWidth q
  rw [CSP.numVars, CSP.numVars, ← Finset.card_range b, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * b + p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
    fun x hx => ?_
  · obtain ⟨hv, hj⟩ := Finset.mem_product.mp hp
    rw [List.mem_toFinset, mem_vars_expandBits_iff,
      Nat.mul_add_div_of_lt _ (Finset.mem_range.mp hj)]
    exact List.mem_toFinset.mp hv
  · have ⟨h1, h2⟩ := Nat.mul_add_inj_right
      (Finset.mem_range.mp (Finset.mem_product.mp hp₁).2)
      (Finset.mem_range.mp (Finset.mem_product.mp hp₂).2) h
    exact Prod.ext h1 h2
  · refine ⟨(x / b, x % b), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt x hb)⟩,
      Nat.div_add_mod' x b⟩
    exact List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp hx))

/-- If every constraint of `F` has between `1` and `k` variables, then every constraint of
`F.expandBits q` has between `1` and `k * CSP.bitWidth q` variables. -/
theorem length_mem_expandBits {q k : ℕ} {F : CSP Rel ℕ}
    (hF : ∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) :
    ∀ c ∈ F.expandBits q, 1 ≤ c.scope.length ∧ c.scope.length ≤ k * CSP.bitWidth q := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  dsimp only
  rw [List.length_flatMap_of_forall_length_eq fun _ _ => CSP.bitScope_length _ _]
  have ⟨h1, h2⟩ := hF c₀ hc₀
  have hb := CSP.one_le_bitWidth q
  exact ⟨Nat.mul_pos h1 hb, Nat.mul_le_mul_right _ h2⟩

/-- A weight bound `W` on `Fin q`-tuples of length at most `k` transfers to `CSP.weightBoolean` on
bit words of length at most `k * CSP.bitWidth q`. -/
theorem weightBoolean_le {q k W : ℕ} {wt : Rel → List (Fin q) → ℕ}
    (hW : ∀ R w, w.length ≤ k → wt R w ≤ W) :
    ∀ R bs, bs.length ≤ k * CSP.bitWidth q → CSP.weightBoolean q wt R bs ≤ W := by
  intro R bs hbs
  unfold weightBoolean
  dsimp only
  split_ifs with hq hok
  · apply hW
    rw [List.length_map, CSP.decodeChunks_length]
    exact (Nat.div_le_div_right hbs).trans_eq (Nat.mul_div_cancel k (CSP.one_le_bitWidth q))
  · exact Nat.zero_le W
  · exact Nat.zero_le W

/-! ### Exact partition function preservation -/

/-- Encode a `Fin q`-assignment on the occurring variables of `F` into a Boolean assignment on the
occurring bit variables of `F.expandBits q`. -/
private def encodeBits {q : ℕ} {F : CSP Rel ℕ} (σ : F.vars.toFinset → Fin q) :
    (F.expandBits q).vars.toFinset → Bool := fun x =>
  (lowBits (CSP.bitWidth q)
    (σ ⟨x.val / CSP.bitWidth q,
      List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp x.property))⟩).val
    ).getD (x.val % CSP.bitWidth q) false

/-- The natural number encoded by the `b`-bit block of variable `v` under a Boolean assignment on
the occurring bit variables of `F.expandBits q`. -/
private def blockVal {q : ℕ} {F : CSP Rel ℕ} (τ : (F.expandBits q).vars.toFinset → Bool)
    (v : ℕ) : ℕ :=
  lsbValue ((CSP.bitScope (CSP.bitWidth q) v).map fun x =>
    if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default)

/-- Reading the bit block of an occurring variable `v` under `encodeBits σ` recovers the low-bit
representation of `σ v`. -/
private theorem map_bitScope_encodeBits {q : ℕ} {F : CSP Rel ℕ} (σ : F.vars.toFinset → Fin q)
    {v : ℕ} (hv : v ∈ F.vars.toFinset) :
    ((CSP.bitScope (CSP.bitWidth q) v).map fun x =>
      if h : x ∈ (F.expandBits q).vars.toFinset then encodeBits σ ⟨x, h⟩ else default) =
      lowBits (CSP.bitWidth q) (σ ⟨v, hv⟩).val := by
  set b := CSP.bitWidth q
  apply List.ext_getElem
  · simp only [List.length_map, CSP.bitScope_length, length_lowBits]
  · intro j hj1 _
    rw [List.length_map, CSP.bitScope_length] at hj1
    have hmem : v * b + j ∈ (F.expandBits q).vars.toFinset := by
      rw [List.mem_toFinset, mem_vars_expandBits_iff, Nat.mul_add_div_of_lt v hj1]
      exact List.mem_toFinset.mp hv
    simp only [CSP.bitScope, List.getElem_map, List.getElem_range, hmem, dite_true]
    dsimp only [encodeBits]
    have hsub : (⟨(v * b + j) / b,
        List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp hmem))⟩ :
        F.vars.toFinset) = ⟨v, hv⟩ := Subtype.ext (Nat.mul_add_div_of_lt v hj1)
    rw [hsub, Nat.mul_add_mod_of_lt hj1]
    exact List.getD_eq_getElem _ false (length_lowBits _ _ ▸ hj1)

/-- Evaluating `weightBoolean` on an expanded constraint under `τ` decodes each scope variable via
`blockVal τ`, returning `0` whenever any scope variable has an invalid code `≥ q`. -/
private theorem weightBoolean_eval_blockVal {R : Type*} [Zero R] {q : ℕ} (hq : 0 < q)
    (wt : Rel → List (Fin q) → R) {F : CSP Rel ℕ}
    (τ : (F.expandBits q).vars.toFinset → Bool) (c : Constraint Rel ℕ) :
    CSP.weightBoolean q wt c.rel
      ((c.scope.flatMap (CSP.bitScope (CSP.bitWidth q))).map fun x =>
        if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default) =
      if (c.scope.map (blockVal τ)).all (decide <| · < q) then
        wt c.rel ((c.scope.map (blockVal τ)).map (CSP.toFin q hq))
      else 0 := by
  set b := CSP.bitWidth q
  let τext := fun x => if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default
  let g := fun v : ℕ => (CSP.bitScope b v).map τext
  have hg : ∀ v ∈ c.scope, (g v).length = b := fun _ _ => by simp [g]
  have hlen : (c.scope.flatMap g).length = c.scope.length * b :=
    List.length_flatMap_of_forall_length_eq hg
  have hdiv : (c.scope.flatMap g).length / b = c.scope.length := by
    rw [hlen, Nat.mul_div_cancel _ (CSP.one_le_bitWidth q)]
  have hmod : ((c.scope.flatMap g).length % b == 0) = true := by simp [hlen]
  have hdec : CSP.decodeChunks b ((c.scope.flatMap g).length / b) (c.scope.flatMap g) =
      c.scope.map (blockVal τ) := by
    rw [hdiv, CSP.decodeChunks_flatMap b c.scope g hg]
    rfl
  change CSP.weightBoolean q wt c.rel ((c.scope.flatMap (CSP.bitScope b)).map τext) = _
  rw [List.map_flatMap]
  change CSP.weightBoolean q wt c.rel (c.scope.flatMap g) = _
  unfold weightBoolean
  simp only [hq, dite_true]
  change (if ((c.scope.flatMap g).length % b == 0) &&
      (CSP.decodeChunks b ((c.scope.flatMap g).length / b) (c.scope.flatMap g)).all
        (decide <| · < q) then
      wt c.rel ((CSP.decodeChunks b ((c.scope.flatMap g).length / b) (c.scope.flatMap g)).map
        (CSP.toFin q hq))
    else 0) = _
  rw [hmod, Bool.true_and, hdec]

/-- The binary-code expansion preserves the weighted partition function identically over any
semiring `R`, with invalid `b`-bit codes weighted `0` inside each constraint table. -/
theorem partitionFunction_expandBits {R : Type*} [Semiring R] {q : ℕ} [Inhabited (Fin q)]
    (wt : Rel → List (Fin q) → R) (F : CSP Rel ℕ) :
    (F.expandBits q).partitionFunction (CSP.weightBoolean q wt) = F.partitionFunction wt := by
  set b := CSP.bitWidth q
  have hq : 0 < q := Fin.pos default
  have hb : 0 < b := CSP.one_le_bitWidth q
  have hblock (σ : F.vars.toFinset → Fin q) (v : F.vars.toFinset) :
      blockVal (encodeBits σ) v.val = (σ v).val := by
    dsimp only [blockVal]
    rw [map_bitScope_encodeBits σ v.property]
    exact lsbValue_lowBits ((σ v).is_lt.trans_le (CSP.le_two_pow_bitWidth q))
  rw [partitionFunction, partitionFunction, ← Finset.sum_subset (Finset.filter_subset
      (fun τ : (F.expandBits q).vars.toFinset → Bool => ∀ v : F.vars.toFinset, blockVal τ v.val < q)
      Finset.univ) fun τ _ hτ => ?_]
  · symm
    refine Finset.sum_nbij' (encodeBits (q := q) (F := F))
      (fun τ v => CSP.toFin q hq (blockVal τ v.val))
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v =>
        (hblock σ v).symm ▸ (σ v).is_lt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun σ _ => funext fun v => by rw [hblock σ v, CSP.toFin_of_val])
      (fun τ hτ => funext fun x => ?_) (fun σ _ => ?_)
    · have hv : x.val / b ∈ F.vars.toFinset :=
        List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp x.property))
      let chunk := (CSP.bitScope b (x.val / b)).map fun y =>
        if h : y ∈ (F.expandBits q).vars.toFinset then τ ⟨y, h⟩ else default
      have hclen : chunk.length = b := by simp [chunk]
      dsimp only [encodeBits]
      rw [CSP.toFin_val_of_lt hq ((Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2 ⟨_, hv⟩)]
      change (lowBits b (lsbValue chunk)).getD (x.val % b) false = τ x
      rw [show lowBits b (lsbValue chunk) = chunk from hclen ▸ lowBits_lsbValue chunk,
        chunk.getD_eq_getElem false (hclen.symm ▸ Nat.mod_lt x.val hb)]
      have hx : (x.val / b) * b + x.val % b ∈ (F.expandBits q).vars.toFinset :=
        (Nat.div_add_mod' x.val b).symm ▸ x.property
      simp only [chunk, CSP.bitScope, List.getElem_map, List.getElem_range, hx, dite_true]
      exact congrArg τ (Subtype.ext (Nat.div_add_mod' x.val b))
    · set X' := (F.expandBits q).vars.toFinset
      change (F.map _).prod = ((F.map fun c => (⟨c.rel, c.scope.flatMap (CSP.bitScope b)⟩ :
          Constraint Rel ℕ)).map fun c => CSP.weightBoolean q wt c.rel
        (c.scope.map fun v => if h : v ∈ X' then encodeBits σ ⟨v, h⟩ else default)).prod
      rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
      dsimp only [Function.comp_def]
      rw [weightBoolean_eval_blockVal hq wt (encodeBits σ) c]
      have hscope (v : ℕ) (hv : v ∈ c.scope) : v ∈ F.vars.toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
      rw [ite_eq_left (List.all_eq_true.mpr fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact decide_eq_true ((hblock σ ⟨v, hscope v hv⟩).symm ▸ (σ ⟨v, hscope v hv⟩).is_lt)),
        List.map_map]
      exact congrArg (wt c.rel) (List.map_congr_left fun v hv => by
        simp only [Function.comp_apply, hscope v hv, dite_true, hblock σ ⟨v, hscope v hv⟩,
          CSP.toFin_of_val])
  · obtain ⟨v, hv, hvlt⟩ : ∃ x ∈ F.vars, q ≤ blockVal τ x := by simpa using hτ
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
    refine List.prod_eq_zero (List.mem_map.mpr ⟨⟨c.rel, _⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩)
    dsimp only
    rw [weightBoolean_eval_blockVal hq wt τ c]
    refine ite_eq_right fun hall => ?_
    exact Nat.not_lt_of_ge hvlt (decide_eq_true_iff.mp
      (List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨v, hvc, rfl⟩)))

end Cslib.Logic.PL.CSP
