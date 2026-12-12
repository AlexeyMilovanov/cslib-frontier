/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import CslibFrontier.Logics.Propositional.TseitinCNF
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Quadratic Simulation of Circuit Frege by Extended Resolution (`CF → ER`)

Proves the Tseitin / Jeřábek quadratic simulation `CF → ER` (`100 * (s + 1) ^ 2`), translating
any extension-free DAG Circuit Frege refutation of `φ.map Clause.toFormula` of total DAG size
`s` into an Extended Resolution refutation of `φ` of size at most `100 * (s + 1) ^ 2`
(`Cslib.Logic.PL.CF.RefutableInSize.toER`) [Tseitin1983, Jerabek2004].

## Main results

* `Cslib.Logic.PL.CF.RefutableInSize.toER`: quadratic simulation `CF → ER` (`100 * (s + 1) ^ 2`).

## Implementation notes

* Every compound gate wire `w` across the `CF` proof is assigned a fresh Tseitin extension atom
  `Sum.inr (wireIdx w)` with polarity encoding conjunction directly (`+`) and disjunction or
  implication via De Morgan negation (`-`), plus one shared falsity extension atom `Sum.inr 1`
  defined as `Sum.inr 0 ∧ ¬ Sum.inr 0`.
* Phase 1 derives pairwise equivalence clauses `[ū, v]` for all pairs of equal-formula wires in
  at most `4 * dagSize cs ^ 2` resolution steps by strong induction on formula size.
* Phase 2 replays every hypothesis clause, Frege axiom instance (in `≤ 15` steps each), and modus
  ponens inference as unit subclauses `[wireLit w]`, finally resolving the output of `⊥` against
  `[(.inr 1, false)]` to obtain `[]`.

## References

* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

/-! ### Resolution subclause and growth combinators -/

section ResSubclause

variable {W : Type*}

private def HasSubclause (ls : List (Clause W)) (S : List (Literal W)) : Prop :=
  ∃ c ∈ ls, ∀ l ∈ c, l ∈ S

private theorem hasSubclause_mono {ls : List (Clause W)} {S S' : List (Literal W)}
    (h : HasSubclause ls S) (hsub : ∀ l ∈ S, l ∈ S') : HasSubclause ls S' :=
  let ⟨c, hc, hcs⟩ := h
  ⟨c, hc, fun l hl => hsub l (hcs l hl)⟩

private theorem hasSubclause_of_mem {ls : List (Clause W)} {c : Clause W}
    (hc : c ∈ ls) : HasSubclause ls c :=
  ⟨c, hc, fun _ hl => hl⟩

private theorem nil_mem_of_hasSubclause_nil {ls : List (Clause W)}
    (h : HasSubclause ls []) : [] ∈ ls := by
  obtain ⟨c, hc, hsub⟩ := h
  have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    List.not_mem_nil (hsub l hl)
  exact hnil ▸ hc

private def EquivAvail (ls : List (Clause W)) (a b : Literal W) : Prop :=
  a = b ∨ HasSubclause ls [a.negate, b]

private theorem EquivAvail.negate {ls : List (Clause W)} {a b : Literal W}
    (h : EquivAvail ls b a) : EquivAvail ls a.negate b.negate := by
  rcases h with rfl | hcl
  · exact Or.inl rfl
  · refine Or.inr (hasSubclause_mono hcl fun l hl => ?_)
    simp only [List.mem_cons, negate_negate] at hl ⊢
    tauto

variable [DecidableEq W] {ψ : CNF W}

private abbrev ResGrows (ψ : CNF W) (ls ls' : List (Clause W)) (n : ℕ) : Prop :=
  LineProof.Grows (CNF.resolutionRules W) {c | c ∈ ψ} ls ls' n

private theorem ResGrows.refl {ls : List (Clause W)} (h : ψ.IsProof ls) : ResGrows ψ ls ls 0 :=
  LineProof.Grows.refl (CNF.isProof_iff_lineProof.1 h)

private theorem ResGrows.proof {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) :
    ψ.IsProof ls' :=
  CNF.isProof_iff_lineProof.2 h.lineProof

private theorem ResGrows.trans {ls₁ ls₂ ls₃ : List (Clause W)} {m n : ℕ}
    (h₁ : ResGrows ψ ls₁ ls₂ m) (h₂ : ResGrows ψ ls₂ ls₃ n) : ResGrows ψ ls₁ ls₃ (m + n) :=
  LineProof.GrowsWith.trans h₁ h₂

private theorem ResGrows.hasSubclause {ls ls' : List (Clause W)} {n : ℕ}
    (h : ResGrows ψ ls ls' n) {S : List (Literal W)} (hs : HasSubclause ls S) :
    HasSubclause ls' S :=
  let ⟨c, hc, hsub⟩ := hs
  ⟨c, h.subset hc, hsub⟩

private theorem EquivAvail.of_grows {ls ls' : List (Clause W)} {n : ℕ}
    (g : ResGrows ψ ls ls' n) {a b : Literal W} (h : EquivAvail ls a b) : EquivAvail ls' a b :=
  h.imp_right fun hs => g.hasSubclause hs

private theorem resGrows_cut {ls : List (Clause W)} (h : ψ.IsProof ls)
    {a : Literal W} {S : List (Literal W)}
    (h₁ : HasSubclause ls (a :: S)) (h₂ : HasSubclause ls (a.negate :: S)) :
    ∃ ls', ResGrows ψ ls ls' 1 ∧ HasSubclause ls' S := by
  obtain ⟨c₁, hc₁, hsub₁⟩ := h₁
  obtain ⟨c₂, hc₂, hsub₂⟩ := h₂
  by_cases ha₁ : a ∈ c₁
  · by_cases ha₂ : a.negate ∈ c₂
    · rcases a with ⟨v, b⟩
      cases b with
      | true =>
        refine ⟨c₁.resolvent c₂ v :: ls, LineProof.Grows.step (CNF.isProof_iff_lineProof.1 h)
          ⟨c₁, c₂, v, ha₁, ha₂, rfl⟩ (by simp [hc₁, hc₂]),
          ⟨c₁.resolvent c₂ v, List.mem_cons_self, ?_⟩⟩
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
        · exact (List.mem_cons.1 (hsub₁ l hl₁)).resolve_left hne
        · exact (List.mem_cons.1 (hsub₂ l hl₂)).resolve_left hne
      | false =>
        refine ⟨c₂.resolvent c₁ v :: ls, LineProof.Grows.step (CNF.isProof_iff_lineProof.1 h)
          ⟨c₂, c₁, v, ha₂, ha₁, rfl⟩ (by simp [hc₁, hc₂]),
          ⟨c₂.resolvent c₁ v, List.mem_cons_self, ?_⟩⟩
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl₂, hne⟩ | ⟨hl₁, hne⟩
        · exact (List.mem_cons.1 (hsub₂ l hl₂)).resolve_left hne
        · exact (List.mem_cons.1 (hsub₁ l hl₁)).resolve_left hne
    · refine ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), ⟨c₂, hc₂, fun l hl => ?_⟩⟩
      exact (List.mem_cons.1 (hsub₂ l hl)).resolve_left fun heq => ha₂ (heq ▸ hl)
  · refine ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), ⟨c₁, hc₁, fun l hl => ?_⟩⟩
    exact (List.mem_cons.1 (hsub₁ l hl)).resolve_left fun heq => ha₁ (heq ▸ hl)

private theorem resGrows_rewrite {ls : List (Clause W)} (h : ψ.IsProof ls)
    {a b : Literal W} {S : List (Literal W)}
    (heq : EquivAvail ls a b) (hS : HasSubclause ls (a :: S)) :
    ∃ ls', ResGrows ψ ls ls' 1 ∧ HasSubclause ls' (b :: S) := by
  rcases heq with rfl | hcl
  · exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), hS⟩
  · refine resGrows_cut h
      (hasSubclause_mono hS fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
      (hasSubclause_mono hcl fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact List.mem_cons_self
        · rcases List.mem_singleton.1 hl with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)

end ResSubclause

/-! ### Gate inversion lemmas for `CF.PropCircuit.wireFormula` -/

section WireInversion

variable {V : Type*}

private theorem wireFormula_eq_bot {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    (h : C.wireFormula k = ⊥) : C.gate k = .falsum := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | falsum => rfl
  | atom _ | and _ _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_atom {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)} {v : V}
    (h : C.wireFormula k = .atom v) : C.gate k = .atom v := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | atom u =>
    rw [hg] at h
    injection h with huv
    rw [huv]
  | falsum | and _ _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_and {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .and A B) :
    ∃ i j : Fin k.val, C.gate k = .and i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | and i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_or {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .or A B) :
    ∃ i j : Fin k.val, C.gate k = .or i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | or i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | and _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_imp {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .imp A B) :
    ∃ i j : Fin k.val, C.gate k = .imp i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | imp i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | and _ _ | or _ _ =>
    rw [hg] at h
    cases h

end WireInversion

/-! ### Wire indexing and `ValidExtSeq` construction for `CF → ER` -/

section WireEncoding

variable {V : Type*}

private abbrev WireAddr (cs : List (CF.PropCircuit V)) :=
  Sigma fun i : Fin cs.length => Fin (cs[i].lastIdx + 1)

private abbrev childAddr {cs : List (CF.PropCircuit V)} (i : Fin cs.length)
    {k : Fin (cs[i].lastIdx + 1)} (a : Fin k.val) : WireAddr cs :=
  ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩

private def prefixGates (cs : List (CF.PropCircuit V)) (i : ℕ) : ℕ :=
  ((cs.take i).map CF.PropCircuit.gateCount).sum

private theorem prefixGates_succ {cs : List (CF.PropCircuit V)} (i : Fin cs.length) :
    prefixGates cs (i.val + 1) = prefixGates cs i.val + cs[i].gateCount := by
  unfold prefixGates
  rw [List.take_succ_eq_append_getElem i.isLt, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton]
  rfl

private theorem prefixGates_mono {cs : List (CF.PropCircuit V)} {i j : ℕ} (h : i ≤ j) :
    prefixGates cs i ≤ prefixGates cs j := by
  induction h with
  | refl => exact le_rfl
  | @step m hle ih =>
    by_cases hm : m < cs.length
    · have h1 : prefixGates cs (m + 1) = prefixGates cs m + cs[m].gateCount :=
        prefixGates_succ (cs := cs) ⟨m, hm⟩
      change prefixGates cs i ≤ prefixGates cs (m + 1)
      omega
    · have htake : cs.take (m + 1) = cs.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      change prefixGates cs i ≤ prefixGates cs (m + 1)
      simp only [prefixGates, htake] at ih ⊢
      exact ih

private def wireIdx {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : ℕ :=
  2 + prefixGates cs w.1.val + w.2.val

private def litOfGate (idx : ℕ) {k : ℕ} : CF.PropGate V k → Literal (V ⊕ ℕ)
  | .falsum => (.inr 1, true)
  | .atom v => (.inl v, true)
  | .and _ _ => (.inr idx, true)
  | .or _ _ => (.inr idx, false)
  | .imp _ _ => (.inr idx, false)

private def wireLit {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Literal (V ⊕ ℕ) :=
  litOfGate (wireIdx w) (cs[w.1].gate w.2)

private def wireFormulaOf {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Frege.Formula V :=
  cs[w.1].wireFormula w.2

private def LitIdxLt (l : Literal (V ⊕ ℕ)) (N : ℕ) : Prop :=
  ∀ k : ℕ, l.1 = .inr k → k < N

private theorem litIdxLt_negate {l : Literal (V ⊕ ℕ)} {N : ℕ} (h : LitIdxLt l N) :
    LitIdxLt l.negate N := by
  intro k hk
  rcases l with ⟨v, b⟩
  exact h k hk

private theorem wireLit_idxLt {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    LitIdxLt (wireLit w) (wireIdx w + 1) := by
  intro k hk
  unfold wireLit at hk
  cases hg : cs[w.1].gate w.2 with
  | falsum =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    unfold wireIdx
    omega
  | atom v =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    cases hk
  | and _ _ | or _ _ | imp _ _ =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    omega

private theorem wireLit_child_idxLt {cs : List (CF.PropCircuit V)} {i : Fin cs.length}
    {k : Fin (cs[i].lastIdx + 1)} (a : Fin k.val) :
    LitIdxLt (wireLit (childAddr i a)) (wireIdx (cs := cs) ⟨i, k⟩) := by
  intro m hm
  have h1 := wireLit_idxLt (childAddr i a) m hm
  simp only [wireIdx] at h1 ⊢
  have ha : a.val < k.val := a.isLt
  omega

private def extDefOfGate {cs : List (CF.PropCircuit V)} (i : Fin cs.length)
    (k : Fin (cs[i].lastIdx + 1)) (idx : ℕ) : CF.PropGate V k.val → Option (ER.ExtDef V)
  | .falsum => none
  | .atom _ => none
  | .and a b => some ⟨idx, wireLit (childAddr i a), wireLit (childAddr i b)⟩
  | .or a b => some ⟨idx, (wireLit (childAddr i a)).negate, (wireLit (childAddr i b)).negate⟩
  | .imp a b => some ⟨idx, wireLit (childAddr i a), (wireLit (childAddr i b)).negate⟩

private def gateExtDef? {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    Option (ER.ExtDef V) :=
  extDefOfGate w.1 w.2 (wireIdx w) (cs[w.1].gate w.2)

private def allWires (cs : List (CF.PropCircuit V)) : List (WireAddr cs) :=
  (List.finRange cs.length).flatMap fun i =>
    (List.finRange (cs[i].lastIdx + 1)).map fun k => ⟨i, k⟩

private theorem mem_allWires {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    w ∈ allWires cs := by
  simp only [allWires, List.mem_flatMap, List.mem_map]
  exact ⟨w.1, List.mem_finRange w.1, w.2, List.mem_finRange w.2, rfl⟩

private theorem length_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).length = CF.dagSize cs := by
  simp only [allWires, CF.dagSize, List.length_flatMap, List.length_map, List.length_finRange]
  have hmap : (List.finRange cs.length).map (fun i : Fin cs.length => cs[i].lastIdx + 1) =
      cs.map CF.PropCircuit.gateCount := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_finRange]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  rw [hmap]

private theorem pairwise_wireIdx_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).Pairwise (fun u v => wireIdx u < wireIdx v) := by
  have hfin : ∀ n : ℕ, (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
    intro n
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  rw [allWires, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (hfin (cs[i].lastIdx + 1)).imp fun {a b} hab => ?_
    simp only [wireIdx]
    omega
  · refine (hfin cs.length).imp fun {i j} hij => ?_
    intro u hu v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
    have hsucc := prefixGates_succ (cs := cs) i
    have hmono : prefixGates cs (i.val + 1) ≤ prefixGates cs j.val :=
      prefixGates_mono (cs := cs) (Nat.succ_le_of_lt hij)
    have ha : a.val < cs[i].gateCount := a.isLt
    change 2 + prefixGates cs i.val + a.val < 2 + prefixGates cs j.val + b.val
    omega

private def botExtDef (V : Type*) : ER.ExtDef V :=
  ⟨1, (.inr 0, true), (.inr 0, false)⟩

private def csExtDefs (cs : List (CF.PropCircuit V)) : List (ER.ExtDef V) :=
  ((allWires cs).filterMap gateExtDef?).reverse ++ [botExtDef V]

private theorem length_csExtDefs_le (cs : List (CF.PropCircuit V)) :
    (csExtDefs cs).length ≤ CF.dagSize cs + 1 := by
  simp only [csExtDefs, List.length_append, List.length_reverse, List.length_singleton]
  have h1 : ((allWires cs).filterMap gateExtDef?).length ≤ (allWires cs).length :=
    List.length_filterMap_le _ _
  rw [length_allWires] at h1
  omega

private theorem validExtSeq_of_desc {ds : List (ER.ExtDef V)}
    (hlhs : ∀ d ∈ ds, LitIdxLt d.lhs d.idx) (hrhs : ∀ d ∈ ds, LitIdxLt d.rhs d.idx)
    (hdesc : ds.Pairwise (fun d e => e.idx < d.idx)) :
    ER.ValidExtSeq ds := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.pairwise_cons] at hdesc
    have hdl := hlhs d List.mem_cons_self
    have hdr := hrhs d List.mem_cons_self
    refine .cons
      (ih (fun e he => hlhs e (List.mem_cons_of_mem _ he))
        (fun e he => hrhs e (List.mem_cons_of_mem _ he)) hdesc.2)
      (fun h => Nat.lt_irrefl d.idx (hdl d.idx h))
      (fun h => Nat.lt_irrefl d.idx (hdr d.idx h)) ?_
    intro e he
    have hed : e.idx < d.idx := hdesc.1 e he
    have hel := hlhs e (List.mem_cons_of_mem _ he)
    have her := hrhs e (List.mem_cons_of_mem _ he)
    exact ⟨Nat.ne_of_lt hed,
      fun h => Nat.lt_irrefl d.idx (Nat.lt_trans (hel d.idx h) hed),
      fun h => Nat.lt_irrefl d.idx (Nat.lt_trans (her d.idx h) hed)⟩

private theorem validExtSeq_csExtDefs (cs : List (CF.PropCircuit V)) :
    ER.ValidExtSeq (csExtDefs cs) := by
  -- Characterize indices and child-index bounds for every gate extension definition.
  have hgate_idx : ∀ w : WireAddr cs, ∀ d : ER.ExtDef V, gateExtDef? w = some d →
      d.idx = wireIdx w ∧ 2 ≤ d.idx ∧ LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro w d hd
    unfold gateExtDef? at hd
    have h2 : 2 ≤ wireIdx w :=
      Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_add_right _ _)
    cases hg : cs[w.1].gate w.2 with
    | falsum | atom _ =>
      rw [hg, extDefOfGate] at hd
      cases hd
    | and a b =>
      rw [hg, extDefOfGate] at hd
      obtain rfl := Option.some.inj hd
      exact ⟨rfl, h2, wireLit_child_idxLt a, wireLit_child_idxLt b⟩
    | or a b =>
      rw [hg, extDefOfGate] at hd
      obtain rfl := Option.some.inj hd
      exact ⟨rfl, h2, litIdxLt_negate (wireLit_child_idxLt a),
        litIdxLt_negate (wireLit_child_idxLt b)⟩
    | imp a b =>
      rw [hg, extDefOfGate] at hd
      obtain rfl := Option.some.inj hd
      exact ⟨rfl, h2, wireLit_child_idxLt a, litIdxLt_negate (wireLit_child_idxLt b)⟩
  -- Verify strict acyclicity (`lhs` and `rhs` indices strictly below `d.idx`).
  have hself : ∀ d ∈ csExtDefs cs, LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro d hd
    simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap,
      List.mem_singleton] at hd
    rcases hd with ⟨w, -, hdw⟩ | rfl
    · exact ⟨(hgate_idx w d hdw).2.2.1, (hgate_idx w d hdw).2.2.2⟩
    · refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
      · simp only [botExtDef] at hk ⊢
        injection hk with hk'
        omega
  -- Verify strictly descending extension indices across `csExtDefs cs`.
  have hfm_aux : ∀ ws : List (WireAddr cs),
      ws.Pairwise (fun u v => wireIdx u < wireIdx v) →
      (ws.filterMap gateExtDef?).Pairwise (fun d e => d.idx < e.idx) := by
    intro ws hp
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      rw [List.pairwise_cons] at hp
      cases hd : gateExtDef? w with
      | none =>
        simp only [List.filterMap_cons, hd]
        exact ih hp.2
      | some d =>
        simp only [List.filterMap_cons, hd, List.pairwise_cons]
        refine ⟨fun e he => ?_, ih hp.2⟩
        obtain ⟨u, hu, heu⟩ := List.mem_filterMap.1 he
        rw [(hgate_idx w d hd).1, (hgate_idx u e heu).1]
        exact hp.1 u hu
  have hfm := hfm_aux (allWires cs) (pairwise_wireIdx_allWires cs)
  have hdesc : (csExtDefs cs).Pairwise (fun d e => e.idx < d.idx) := by
    rw [csExtDefs, List.pairwise_append]
    refine ⟨List.pairwise_reverse.2 hfm, List.pairwise_singleton _ _, ?_⟩
    intro d hd e he
    rw [List.mem_singleton.1 he]
    obtain ⟨w, -, hdw⟩ := List.mem_filterMap.1 (List.mem_reverse.1 hd)
    have h2 := (hgate_idx w d hdw).2.1
    simp only [botExtDef]
    omega
  exact validExtSeq_of_desc (fun d hd => (hself d hd).1) (fun d hd => (hself d hd).2) hdesc

private theorem gateExtDef?_mem_csExtDefs {cs : List (CF.PropCircuit V)} (w : WireAddr cs)
    {d : ER.ExtDef V} (hd : gateExtDef? w = some d) : d ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap]
  exact Or.inl ⟨w, mem_allWires w, hd⟩

private theorem botExtDef_mem_csExtDefs (cs : List (CF.PropCircuit V)) :
    botExtDef V ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_singleton, or_true]

/-! ### Gate defining clauses available in `ls` -/

private structure GateClausesAvail {cs : List (CF.PropCircuit V)} (ls : List (Clause (V ⊕ ℕ))) :
    Prop where
  botNeg : HasSubclause ls [(.inr 1, false)]
  memExt : ∀ d ∈ csExtDefs cs, ∀ c ∈ d.clauses, c ∈ ls

private theorem GateClausesAvail.of_grows [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls ls' : List (Clause (V ⊕ ℕ))} {n : ℕ}
    (g : ResGrows ψ ls ls' n) (h : GateClausesAvail (cs := cs) ls) :
    GateClausesAvail (cs := cs) ls' :=
  ⟨g.hasSubclause h.botNeg, fun d hd c hc => g.subset (h.memExt d hd c hc)⟩

private theorem GateClausesAvail.extTriple {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    (w : WireAddr cs) {lhs rhs : Literal (V ⊕ ℕ)}
    (hdw : gateExtDef? w = some ⟨wireIdx w, lhs, rhs⟩) :
    HasSubclause ls [(.inr (wireIdx w), false), lhs] ∧
      HasSubclause ls [(.inr (wireIdx w), false), rhs] ∧
      HasSubclause ls [(.inr (wireIdx w), true), lhs.negate, rhs.negate] := by
  let d : ER.ExtDef V := ⟨wireIdx w, lhs, rhs⟩
  have hd : d ∈ csExtDefs cs := gateExtDef?_mem_csExtDefs w hdw
  exact ⟨hasSubclause_of_mem (h.memExt d hd _ List.mem_cons_self),
    hasSubclause_of_mem (h.memExt d hd _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    hasSubclause_of_mem (h.memExt d hd _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

private theorem GateClausesAvail.andClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .and a b) :
    HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate, wireLit (childAddr i a)] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate, wireLit (childAddr i b)] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩,
        (wireLit (childAddr i a)).negate, (wireLit (childAddr i b)).negate] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), true) := by
    simp only [wireLit, hg, litOfGate]
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, wireLit (childAddr i a), wireLit (childAddr i b)⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ hdw
  rw [hu]
  exact ⟨h1, h2, h3⟩

private theorem GateClausesAvail.orClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .or a b) :
    HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i a)).negate] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i b)).negate] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate,
        wireLit (childAddr i a), wireLit (childAddr i b)] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    simp only [wireLit, hg, litOfGate]
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, (wireLit (childAddr i a)).negate,
        (wireLit (childAddr i b)).negate⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ hdw
  rw [negate_negate, negate_negate] at h3
  rw [hu]
  exact ⟨h1, h2, h3⟩

private theorem GateClausesAvail.impClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .imp a b) :
    HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, wireLit (childAddr i a)] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i b)).negate] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate,
        (wireLit (childAddr i a)).negate, wireLit (childAddr i b)] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    simp only [wireLit, hg, litOfGate]
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, wireLit (childAddr i a),
        (wireLit (childAddr i b)).negate⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ hdw
  rw [negate_negate] at h3
  rw [hu]
  exact ⟨h1, h2, h3⟩

end WireEncoding

/-! ### Phase 1: Pairwise equivalence clauses `[ū, v]` for equal-formula wires -/

section Phase1Equiv

variable {V : Type*} [DecidableEq V]

private theorem resGrows_equiv_disj {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))}
    (h : ψ.IsProof ls) {u v a₁ a₂ b₁ b₂ : Literal (V ⊕ ℕ)}
    (heqa : EquivAvail ls a₁ a₂) (heqb : EquivAvail ls b₁ b₂)
    (hu3 : HasSubclause ls [u.negate, a₁, b₁])
    (hv1 : HasSubclause ls [v, a₂.negate]) (hv2 : HasSubclause ls [v, b₂.negate]) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' u v := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_rewrite (a := a₁) (b := a₂) (S := [u.negate, b₁]) h heqa
    (hasSubclause_mono hu3 (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite (a := b₁) (b := b₂) (S := [u.negate, a₂]) g1.proof
    (heqb.of_grows g1) (hasSubclause_mono h1 (by grind))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := a₂) (S := [u.negate, v, b₂]) g2.proof
    (hasSubclause_mono h2 (by grind))
    (hasSubclause_mono ((g1.trans g2).hasSubclause hv1) (by grind))
  obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := b₂) (S := [u.negate, v]) g3.proof
    (hasSubclause_mono h3 (by grind))
    (hasSubclause_mono (((g1.trans g2).trans g3).hasSubclause hv2) (by grind))
  exact ⟨ls4, (((g1.trans g2).trans g3).trans g4).mono (by omega), Or.inr h4⟩

private theorem resGrows_equiv_pair {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) (u v : WireAddr cs)
    (hform : wireFormulaOf u = wireFormulaOf v)
    (hprev : ∀ u' v' : WireAddr cs, wireFormulaOf u' = wireFormulaOf v' →
      (wireFormulaOf u').size < (wireFormulaOf u).size →
      EquivAvail ls (wireLit u') (wireLit v')) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' (wireLit u) (wireLit v) := by
  rcases u with ⟨i₁, k₁⟩
  rcases v with ⟨i₂, k₂⟩
  have hleaf (hleafEq : wireLit (cs := cs) ⟨i₁, k₁⟩ = wireLit ⟨i₂, k₂⟩) :
      ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' (wireLit ⟨i₁, k₁⟩) (wireLit ⟨i₂, k₂⟩) :=
    ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 4), Or.inl hleafEq⟩
  have hsub {a₁ b₁ : Fin k₁.val} {a₂ b₂ : Fin k₂.val}
      (hsa : (wireFormulaOf (childAddr i₁ a₁)).size < (wireFormulaOf ⟨i₁, k₁⟩).size)
      (hsb : (wireFormulaOf (childAddr i₁ b₁)).size < (wireFormulaOf ⟨i₁, k₁⟩).size)
      (ha : wireFormulaOf (childAddr i₂ a₂) = wireFormulaOf (childAddr i₁ a₁))
      (hb : wireFormulaOf (childAddr i₂ b₂) = wireFormulaOf (childAddr i₁ b₁)) :
      EquivAvail ls (wireLit (childAddr i₁ a₁)) (wireLit (childAddr i₂ a₂)) ∧
      EquivAvail ls (wireLit (childAddr i₂ a₂)) (wireLit (childAddr i₁ a₁)) ∧
      EquivAvail ls (wireLit (childAddr i₁ b₁)) (wireLit (childAddr i₂ b₂)) :=
    ⟨hprev _ _ ha.symm hsa, hprev _ _ ha (ha.symm ▸ hsa), hprev _ _ hb.symm hsb⟩
  -- Dispatch on the gate kind of `u`, matching the forced gate kind of `v`.
  cases hg₁ : cs[i₁].gate k₁ with
  | falsum =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = ⊥ := by
      simpa only [wireFormulaOf, hg₁] using CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
    have hg₂ : cs[i₂].gate k₂ = .falsum := wireFormula_eq_bot (hform.symm.trans hf₁)
    refine hleaf ?_
    simp only [wireLit, hg₁, hg₂, litOfGate]
  | atom x =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .atom x := by
      simpa only [wireFormulaOf, hg₁] using CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
    have hg₂ : cs[i₂].gate k₂ = .atom x := wireFormula_eq_atom (hform.symm.trans hf₁)
    refine hleaf ?_
    simp only [wireLit, hg₁, hg₂, litOfGate]
  | and a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .and (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_and (hform.symm.trans hf₁)
    obtain ⟨heqa, -, heqb⟩ := hsub
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    obtain ⟨hu1, hu2, -⟩ := hg.andClauses hg₁
    obtain ⟨-, -, hv3⟩ := hg.andClauses hg₂
    obtain ⟨ls', g', heq'⟩ := resGrows_equiv_disj
      (u := (wireLit (cs := cs) ⟨i₂, k₂⟩).negate) (v := (wireLit (cs := cs) ⟨i₁, k₁⟩).negate) h
      heqa.negate heqb.negate (by simpa only [negate_negate] using hv3)
      (by simpa only [negate_negate] using hu1) (by simpa only [negate_negate] using hu2)
    exact ⟨ls', g', by simpa only [negate_negate] using heq'.negate⟩
  | or a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .or (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_or (hform.symm.trans hf₁)
    obtain ⟨heqa, -, heqb⟩ := hsub
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    obtain ⟨-, -, hu3⟩ := hg.orClauses hg₁
    obtain ⟨hv1, hv2, -⟩ := hg.orClauses hg₂
    exact resGrows_equiv_disj h heqa heqb hu3 hv1 hv2
  | imp a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .imp (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_imp (hform.symm.trans hf₁)
    obtain ⟨-, heqa', heqb⟩ := hsub
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    obtain ⟨-, -, hu3⟩ := hg.impClauses hg₁
    obtain ⟨hv1, hv2, -⟩ := hg.impClauses hg₂
    exact resGrows_equiv_disj h heqa'.negate heqb hu3 (by simpa only [negate_negate] using hv1) hv2

private theorem resGrows_equiv_all {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) :
    ∃ ls', ResGrows ψ ls ls' (4 * CF.dagSize cs ^ 2) ∧
      ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
        EquivAvail ls' (wireLit u) (wireLit v) := by
  -- Enumerate all ordered wire pairs `(u, v)`.
  let allPairs : List (WireAddr cs × WireAddr cs) :=
    (allWires cs).flatMap fun u => (allWires cs).map fun v => (u, v)
  have hmem_pairs (u v : WireAddr cs) : (u, v) ∈ allPairs :=
    List.mem_flatMap.2 ⟨u, mem_allWires u, List.mem_map.2 ⟨v, mem_allWires v, rfl⟩⟩
  have hlen_pairs : allPairs.length = CF.dagSize cs ^ 2 := by
    simp [allPairs, length_allWires, sq]
  -- Derive equivalence clauses for all equal-formula pairs of exact formula size `M`.
  have hstep_list (M : ℕ) (ps : List (WireAddr cs × WireAddr cs)) :
      ∀ (ls0 : List (Clause (V ⊕ ℕ))), ψ.IsProof ls0 → GateClausesAvail (cs := cs) ls0 →
        (∀ u' v' : WireAddr cs, wireFormulaOf u' = wireFormulaOf v' →
          (wireFormulaOf u').size < M → EquivAvail ls0 (wireLit u') (wireLit v')) →
        ∃ ls1, ResGrows ψ ls0 ls1
            (4 * ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
              (wireFormulaOf p.1).size = M))) ∧
          ∀ p ∈ ps, wireFormulaOf p.1 = wireFormulaOf p.2 → (wireFormulaOf p.1).size = M →
            EquivAvail ls1 (wireLit p.1) (wireLit p.2) := by
    induction ps with
    | nil =>
      intro ls0 h0 _ _
      exact ⟨ls0, ResGrows.refl h0, fun _ h => absurd h List.not_mem_nil⟩
    | cons p ps ih =>
      intro ls0 h0 hg0 hprev
      obtain ⟨ls1, g1, h1⟩ := ih ls0 h0 hg0 hprev
      by_cases hp : wireFormulaOf p.1 = wireFormulaOf p.2 ∧ (wireFormulaOf p.1).size = M
      · obtain ⟨ls2, g2, h2⟩ := resGrows_equiv_pair g1.proof (hg0.of_grows g1) p.1 p.2 hp.1
          fun u' v' hf hlt => (hprev u' v' hf (hp.2 ▸ hlt)).of_grows g1
        have hpos : decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
            (wireFormulaOf p.1).size = M) = true := decide_eq_true hp
        refine ⟨ls2, (g1.trans g2).mono ?_, fun q hq hqf hqsz => (List.mem_cons.1 hq).elim
          (fun h => h ▸ h2) fun h => (h1 q h hqf hqsz).of_grows g2⟩
        simp only [List.countP_cons, hpos, ↓reduceIte]
        omega
      · refine ⟨ls1, g1.mono ?_, fun q hq hqf hqsz => (List.mem_cons.1 hq).elim
          (fun h => absurd ⟨h ▸ hqf, h ▸ hqsz⟩ hp) fun h => h1 q h hqf hqsz⟩
        rw [List.countP_cons_of_neg (by simpa only [decide_eq_true_eq] using hp)]
  -- Accumulate the step counts inductively over formula size `M`.
  have hcnt_aux (M : ℕ) (ps : List (WireAddr cs × WireAddr cs)) :
      ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size < M)) +
        ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size = M)) =
        ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size < M + 1)) := by
    induction ps with
    | nil => rfl
    | cons p ps ihp =>
      by_cases hf : wireFormulaOf p.1 = wireFormulaOf p.2
      · simp only [List.countP_cons, hf, true_and, decide_eq_true_eq]
        split_ifs <;> omega
      · simp only [List.countP_cons, hf, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  have hbyM : ∀ M : ℕ, ∃ ls1, ResGrows ψ ls ls1
      (4 * allPairs.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
        (wireFormulaOf p.1).size < M))) ∧
      ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v → (wireFormulaOf u).size < M →
        EquivAvail ls1 (wireLit u) (wireLit v) := by
    intro M
    induction M with
    | zero => exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le _), fun _ _ _ hlt => by omega⟩
    | succ M ih =>
      obtain ⟨ls1, g1, h1⟩ := ih
      obtain ⟨ls2, g2, h2⟩ := hstep_list M allPairs ls1 g1.proof (hg.of_grows g1) h1
      have hcnt := hcnt_aux M allPairs
      refine ⟨ls2, (g1.trans g2).mono (by omega), fun u v hform hlt => ?_⟩
      by_cases hltM : (wireFormulaOf u).size < M
      · exact (h1 u v hform hltM).of_grows g2
      · exact h2 (u, v) (hmem_pairs u v) hform
          (Nat.eq_of_le_of_lt_succ (Nat.not_lt.1 hltM) hlt)
  -- Instantiate at `Mmax`, strictly above every wire formula size.
  let Mmax := 1 + ((allWires cs).map (fun w => (wireFormulaOf w).size)).foldr max 0
  have hfold : ∀ (xs : List (WireAddr cs)) (w : WireAddr cs), w ∈ xs →
      (wireFormulaOf w).size ≤ (xs.map (fun u => (wireFormulaOf u).size)).foldr max 0 := by
    intro xs w
    induction xs with
    | nil =>
      intro hw
      exact absurd hw List.not_mem_nil
    | cons x xs ih =>
      intro hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_max_left _ _
      · exact (ih hw).trans (le_max_right _ _)
  obtain ⟨ls', g', h'⟩ := hbyM Mmax
  have hle : allPairs.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
      (wireFormulaOf p.1).size < Mmax)) ≤ CF.dagSize cs ^ 2 := hlen_pairs ▸ List.countP_le_length
  exact ⟨ls', g'.mono (by omega),
    fun u v hf => h' u v hf (Nat.lt_one_add_iff.2 (hfold (allWires cs) u (mem_allWires u)))⟩

end Phase1Equiv

/-! ### Phase 2: Replaying hypotheses, the 9 Frege axioms, and modus ponens in `ER` -/

section Phase2Replay

variable {V : Type*} [DecidableEq V]

private theorem resGrows_hyp_imps {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {i : Fin cs.length} (Δ : List (Literal V)) :
    ∀ {k : Fin (cs[i].lastIdx + 1)} {S : List (Literal (V ⊕ ℕ))} {ls : List (Clause (V ⊕ ℕ))},
      ψ.IsProof ls → GateClausesAvail (cs := cs) ls →
      cs[i].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
      HasSubclause ls (Δ.map (Prod.map Sum.inl id) ++ S) →
      ∃ ls', ResGrows ψ ls ls' (4 * Δ.length) ∧
        HasSubclause ls' (wireLit (cs := cs) ⟨i, k⟩ :: S) := by
  induction Δ with
  | nil =>
    intro k S ls h _ _ hS
    exact ⟨ls, ResGrows.refl h, hasSubclause_mono hS fun _ hl => List.mem_cons_of_mem _ hl⟩
  | cons l Δ ih =>
    intro k S ls h hg hk hS
    simp only [List.map_cons, Frege.Formula.imps_cons] at hk
    obtain ⟨a, b, hab, ha, hb⟩ := wireFormula_eq_imp hk
    let wa : WireAddr cs := childAddr i a
    let wb : WireAddr cs := childAddr i b
    let w : WireAddr cs := ⟨i, k⟩
    obtain ⟨hw1, hw2, -⟩ := hg.impClauses hab
    rcases l with ⟨v, pol⟩
    cases pol with
    | false =>
      -- Negative literal `(v, false)`: antecedent `wa` unfolds to `.atom v`.
      have hwa : wireLit wa = (.inl v, true) := by
        simp only [wireLit, wa, wireFormula_eq_atom ha, litOfGate]
      have hS' : HasSubclause ls
          (Std.Sat.Literal.negate (.inl v, true) ::
            (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono hS fun x hx => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      have hw1'' : HasSubclause ls
          ((.inl v, true) :: (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono (hwa ▸ hw1) fun x hx => by
          simp only [List.mem_cons, List.mem_append] at hx ⊢
          tauto
      obtain ⟨ls1, g1, h1⟩ := resGrows_cut h hw1'' hS'
      obtain ⟨ls2, g2, h2⟩ := ih g1.proof (hg.of_grows g1) hb h1
      have hw2' : HasSubclause ls2 ((wireLit wb).negate :: (wireLit w :: S)) :=
        hasSubclause_mono ((g1.trans g2).hasSubclause hw2) (by grind)
      obtain ⟨ls3, g3, h3⟩ := resGrows_cut g2.proof h2 hw2'
      refine ⟨ls3, ((g1.trans g2).trans g3).mono ?_, h3⟩
      simp only [List.length_cons]
      omega
    | true =>
      -- Positive literal `(v, true)`: antecedent `wa` unfolds to `.atom v → ⊥`.
      obtain ⟨a1, a2, ha12, ha1, ha2⟩ := wireFormula_eq_imp ha
      let wa1 : WireAddr cs := childAddr i (k := wa.2) a1
      let wa2 : WireAddr cs := childAddr i (k := wa.2) a2
      have hlit1 : wireLit wa1 = (.inl v, true) := by
        simp only [wireLit, wa1, wireFormula_eq_atom ha1, litOfGate]
      have hlit2 : wireLit wa2 = (.inr 1, true) := by
        simp only [wireLit, wa2, wireFormula_eq_bot ha2, litOfGate]
      obtain ⟨-, -, ha3⟩ := hg.impClauses ha12
      have ha3' : HasSubclause ls [(.inr 1, true), (wireLit wa).negate, (.inl v, false)] := by
        have h' : HasSubclause ls [(wireLit wa).negate, (wireLit wa1).negate, wireLit wa2] := ha3
        rw [hlit1, hlit2] at h'
        exact hasSubclause_mono h' (by grind)
      have hbot' : HasSubclause ls
          [Std.Sat.Literal.negate (.inr 1, true), (wireLit wa).negate, (.inl v, false)] :=
        hasSubclause_mono hg.botNeg (by grind)
      obtain ⟨ls1, g1, h1⟩ := resGrows_cut h ha3' hbot'
      obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit wa) (S := [wireLit w, (.inl v, false)])
        g1.proof
        (hasSubclause_mono (g1.hasSubclause hw1) (by grind))
        (hasSubclause_mono h1 (by grind))
      have h2' : HasSubclause ls2
          (Std.Sat.Literal.negate (.inl v, true) ::
            (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono h2 fun x hx => by
          simp only [List.mem_cons, List.mem_append] at hx ⊢
          rcases hx with rfl | rfl | hx
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact absurd hx List.not_mem_nil
      have hS' : HasSubclause ls2
          ((.inl v, true) :: (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono ((g1.trans g2).hasSubclause hS) fun x hx => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      obtain ⟨ls3, g3, h3⟩ := resGrows_cut g2.proof hS' h2'
      obtain ⟨ls4, g4, h4⟩ := ih g3.proof (hg.of_grows ((g1.trans g2).trans g3)) hb h3
      have hw2' : HasSubclause ls4 ((wireLit wb).negate :: (wireLit w :: S)) :=
        hasSubclause_mono ((((g1.trans g2).trans g3).trans g4).hasSubclause hw2) (by grind)
      obtain ⟨ls5, g5, h5⟩ := resGrows_cut g4.proof h4 hw2'
      refine ⟨ls5, ((((g1.trans g2).trans g3).trans g4).trans g5).mono ?_, h5⟩
      simp only [List.length_cons]
      omega

/-! #### Resolution combinators for the 9 Frege axiom schemes -/

/-- Shared 4-step outer implication unpacking for nested `X → (Y → (Z → W))` axioms (`S` and
`orElim`). -/
private theorem resGrows_imp_chain4 {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) {lw lw2 lw21 lw22 lx ly : Literal W}
    (hwI2 : HasSubclause ls [lw, lw2.negate])
    (hw2I1 : HasSubclause ls [lw2, lw21]) (hw2I2 : HasSubclause ls [lw2, lw22.negate])
    (hw22I1 : HasSubclause ls [lw22, lx]) (hw22I2 : HasSubclause ls [lw22, ly.negate]) :
    ∃ ls4, ResGrows ψ ls ls4 4 ∧ HasSubclause ls4 [lw, lw21] ∧
      HasSubclause ls4 [lw, lx] ∧ HasSubclause ls4 [lw, ly.negate] := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := lw2) (S := [lw, lw21]) h
    (hasSubclause_mono hw2I1 (by grind))
    (hasSubclause_mono hwI2 (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := lw2) (S := [lw, lw22.negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hw2I2) (by grind))
    (hasSubclause_mono (g1.hasSubclause hwI2) (by grind))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := lw22) (S := [lw, lx]) g2.proof
    (hasSubclause_mono ((g1.trans g2).hasSubclause hw22I1) (by grind))
    (hasSubclause_mono h2 (by grind))
  obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := lw22) (S := [lw, ly.negate]) g3.proof
    (hasSubclause_mono (((g1.trans g2).trans g3).hasSubclause hw22I2) (by grind))
    (hasSubclause_mono (g3.hasSubclause h2) (by grind))
  exact ⟨ls4, ((g1.trans g2).trans g3).trans g4,
    ((g2.trans g3).trans g4).hasSubclause h1, g4.hasSubclause h3, h4⟩

/-- Shared 2-step implication discharge: from `[lw, wImp]`, `[wImp.negate, a.negate, b]`, and
`a :: S` (with `lw ∈ S`), derive `b :: S` in 2 resolution steps. -/
private theorem resGrows_imp_elim {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) {lw wImp a b : Literal W} {S : List (Literal W)}
    (hlw : lw ∈ S) (hwImp : HasSubclause ls [lw, wImp])
    (hgate : HasSubclause ls [wImp.negate, a.negate, b])
    (ha : HasSubclause ls (a :: S)) :
    ∃ ls', ResGrows ψ ls ls' 2 ∧ HasSubclause ls' (b :: S) := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := wImp) (S := [lw, a.negate, b]) h
    (hasSubclause_mono hwImp (by grind))
    (hasSubclause_mono hgate (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := a) (S := b :: S) g1.proof
    (hasSubclause_mono (g1.hasSubclause ha) (by grind))
    (hasSubclause_mono h1 fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with rfl | rfl | rfl
      · exact Or.inr (Or.inr hlw)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  exact ⟨ls2, g1.trans g2, h2⟩

/-- Shared 3-step implication discharge plus literal rewrite. -/
private theorem resGrows_imp_elim_rewrite {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) {lw wImp a b b' : Literal W} {S : List (Literal W)}
    (hlw : lw ∈ S) (hwImp : HasSubclause ls [lw, wImp])
    (hgate : HasSubclause ls [wImp.negate, a.negate, b])
    (ha : HasSubclause ls (a :: S)) (heq : EquivAvail ls b b') :
    ∃ ls', ResGrows ψ ls ls' 3 ∧ HasSubclause ls' (b' :: S) := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_imp_elim h hlw hwImp hgate ha
  obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite (a := b) (b := b') (S := S) g1.proof
    (heq.of_grows g1) h1
  exact ⟨ls2, g1.trans g2, h2⟩

/-- Shared 3-step cut–rewrite–cut derivation of `[lw]` for two-clause elimination/introduction
axioms (`andElim`, `orIntro`). -/
private theorem resGrows_chain3 {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) {lw p r s : Literal W}
    (hp : HasSubclause ls [lw, p]) (hpr : HasSubclause ls [p.negate, r])
    (heq : EquivAvail ls r s) (hs : HasSubclause ls [lw, s.negate]) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧ HasSubclause ls' [lw] := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := p) (S := [lw, r]) h
    (hasSubclause_mono hp (by grind))
    (hasSubclause_mono hpr (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite (a := r) (b := s) (S := [lw]) g1.proof
    (heq.of_grows g1) (hasSubclause_mono h1 (by grind))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := s) (S := [lw]) g2.proof h2
    (hasSubclause_mono ((g1.trans g2).hasSubclause hs) (by grind))
  exact ⟨ls3, ((g1.trans g2).trans g3).mono (by omega), h3⟩

/-! #### Individual axiom scheme derivations -/

private theorem resGrows_ax_k {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B A)) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨b, a2, hgw1, -, ha2⟩ := wireFormula_eq_imp hw1
  let wa1 : WireAddr cs := childAddr i a1
  let ww1 : WireAddr cs := childAddr i w1
  let wa2 : WireAddr cs := childAddr i (k := ww1.2) a2
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, hw1I2, -⟩ := hg.impClauses hgw1
  have h1_in : HasSubclause ls [wireLit wa1, lw] := hasSubclause_mono hwI1 (by grind)
  obtain ⟨ls1, g1, h1⟩ := resGrows_rewrite h (heq wa1 wa2 (ha1.trans ha2.symm)) h1_in
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit wa2) (S := [lw, wireLit ww1]) g1.proof
    (hasSubclause_mono h1 (by grind))
    (hasSubclause_mono (g1.hasSubclause hw1I2) (by grind))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit ww1) (S := [lw]) g2.proof
    (hasSubclause_mono h2 (by grind))
    (hasSubclause_mono ((g1.trans g2).hasSubclause hwI2) (by grind))
  exact ⟨ls3, ((g1.trans g2).trans g3).mono (by omega), h3⟩

private theorem resGrows_ax_s {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
      (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  -- Unpack the nested implication gates and collect wire equivalences.
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, w11, hgw1, ha1, hw11⟩ := wireFormula_eq_imp hw1
  obtain ⟨b1, c1, hgw11, hb1, hc1⟩ := wireFormula_eq_imp hw11
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨a2, b2, hgw21, ha2, hb2⟩ := wireFormula_eq_imp hw21
  obtain ⟨a3, c2, hgw22, ha3, hc2⟩ := wireFormula_eq_imp hw22
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw11I3⟩ := hg.impClauses hgw11
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  have heq32 := heq (childAddr i a3) (childAddr i a2) (ha3.trans ha2.symm)
  have heq31 := heq (childAddr i a3) (childAddr i a1) (ha3.trans ha1.symm)
  have heqb := heq (childAddr i b2) (childAddr i b1) (hb2.trans hb1.symm)
  have heqc := heq (childAddr i c1) (childAddr i c2) (hc1.trans hc2.symm)
  -- Abstract wire literals before running the 15-step resolution derivation.
  generalize wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩ = lw at hwI1 hwI2 ⊢
  generalize wireLit (childAddr i w1) = lw1 at hwI1 hw1I3
  generalize wireLit (childAddr i w2) = lw2 at hwI2 hw2I1 hw2I2
  generalize wireLit (childAddr i a1) = la1 at hw1I3 heq31
  generalize wireLit (childAddr i w11) = lw11 at hw1I3 hw11I3
  generalize wireLit (childAddr i b1) = lb1 at hw11I3 heqb
  generalize wireLit (childAddr i c1) = lc1 at hw11I3 heqc
  generalize wireLit (childAddr i w21) = lw21 at hw2I1 hw21I3
  generalize wireLit (childAddr i w22) = lw22 at hw2I2 hw22I1 hw22I2
  generalize wireLit (childAddr i a2) = la2 at hw21I3 heq32
  generalize wireLit (childAddr i b2) = lb2 at hw21I3 heqb
  generalize wireLit (childAddr i a3) = la3 at hw22I1 heq32 heq31
  generalize wireLit (childAddr i c2) = lc2 at hw22I2 heqc
  obtain ⟨ls4, g04, h1, h3, h4⟩ := resGrows_imp_chain4 h hwI2 hw2I1 hw2I2 hw22I1 hw22I2
  obtain ⟨ls5, g5, h5⟩ := resGrows_rewrite (a := la3) (b := la2) (S := [lw]) g04.proof
    (heq32.of_grows g04) (hasSubclause_mono h3 (by grind))
  obtain ⟨ls6, g6, h6⟩ := resGrows_rewrite (a := la3) (b := la1) (S := [lw]) g5.proof
    (heq31.of_grows (g04.trans g5)) (hasSubclause_mono (g5.hasSubclause h3) (by grind))
  have g06 := (g04.trans g5).trans g6
  obtain ⟨ls9, g79, h9⟩ := resGrows_imp_elim_rewrite (S := [lw]) g6.proof List.mem_cons_self
    ((g5.trans g6).hasSubclause h1) (g06.hasSubclause hw21I3) (g6.hasSubclause h5)
    (heqb.of_grows g06)
  have g09 := g06.trans g79
  obtain ⟨ls11, g1011, h11⟩ := resGrows_imp_elim (S := [lw]) g79.proof List.mem_cons_self
    (g09.hasSubclause hwI1) (g09.hasSubclause hw1I3) (g79.hasSubclause h6)
  have g011 := g09.trans g1011
  obtain ⟨ls14, g1214, h14⟩ := resGrows_imp_elim_rewrite (S := [lw]) g1011.proof List.mem_cons_self
    (hasSubclause_mono h11 (by grind))
    (g011.hasSubclause hw11I3) (g1011.hasSubclause h9) (heqc.of_grows g011)
  have g414 := ((((g5.trans g6).trans g79).trans g1011).trans g1214)
  obtain ⟨ls15, g15, h15⟩ := resGrows_cut (a := lc2) (S := [lw]) g1214.proof h14
    (hasSubclause_mono (g414.hasSubclause h4) (by grind))
  exact ⟨ls15, ((g011.trans g1214).trans g15).mono (by omega), h15⟩

private theorem resGrows_ax_dne {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Proposition.neg (Proposition.neg A)) A) :
    ∃ ls', ResGrows ψ ls ls' 5 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨w1, a2, hgw, hw1, ha2⟩ := wireFormula_eq_imp hform
  obtain ⟨w2, f1, hgw1, hw2, hf1⟩ := wireFormula_eq_imp hw1
  obtain ⟨a1, _, hgw2, ha1, -⟩ := wireFormula_eq_imp hw2
  let ww1 : WireAddr cs := childAddr i w1
  let wa2 : WireAddr cs := childAddr i a2
  let ww2 : WireAddr cs := childAddr i (k := ww1.2) w2
  let wf1 : WireAddr cs := childAddr i (k := ww1.2) f1
  let wa1 : WireAddr cs := childAddr i (k := ww2.2) a1
  have hgf1 : cs[i].gate wf1.2 = .falsum := wireFormula_eq_bot hf1
  have hlitf1 : wireLit wf1 = (.inr 1, true) := by
    simp only [wireLit, wf1, hgf1, litOfGate]
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, -, -⟩ := hg.impClauses hgw2
  have hw1I3' : HasSubclause ls [(.inr 1, true), (wireLit ww1).negate, (wireLit ww2).negate] := by
    have h' : HasSubclause ls [(wireLit ww1).negate, (wireLit ww2).negate, wireLit wf1] := hw1I3
    rw [hlitf1] at h'
    exact hasSubclause_mono h' (by grind)
  -- Cut away `⊥`, peel the two negations, rewrite `wa1` to `wa2`, and discharge `hwI2`.
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := (.inr 1, true))
    (S := [(wireLit ww1).negate, (wireLit ww2).negate]) h hw1I3'
    (hasSubclause_mono hg.botNeg (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, (wireLit ww2).negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hwI1) (by grind))
    (hasSubclause_mono h1 (by grind))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit ww2) (S := [lw, wireLit wa1]) g2.proof
    (hasSubclause_mono ((g1.trans g2).hasSubclause hw2I1) (by grind))
    (hasSubclause_mono h2 (by grind))
  have g03 := (g1.trans g2).trans g3
  obtain ⟨ls4, g4, h4⟩ := resGrows_rewrite (a := wireLit wa1) (b := wireLit wa2) (S := [lw])
    g3.proof ((heq wa1 wa2 (ha1.trans ha2.symm)).of_grows g03)
    (hasSubclause_mono h3 (by grind))
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := wireLit wa2) (S := [lw]) g4.proof h4
    (hasSubclause_mono ((g03.trans g4).hasSubclause hwI2) (by grind))
  exact ⟨ls5, ((g03.trans g4).trans g5).mono (by omega), h5⟩

private theorem resGrows_ax_andElim {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (.and A B) X) (hX : X = A ∨ X = B) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, x2, hgw, hw1, hx2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, b1, hgw1, ha1, hb1⟩ := wireFormula_eq_and hw1
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1A1, hw1A2, -⟩ := hg.andClauses hgw1
  rcases hX with rfl | rfl
  · exact resGrows_chain3 h hwI1 hw1A1 (heq (childAddr i a1) (childAddr i x2) (ha1.trans hx2.symm))
      hwI2
  · exact resGrows_chain3 h hwI1 hw1A2 (heq (childAddr i b1) (childAddr i x2) (hb1.trans hx2.symm))
      hwI2

private theorem resGrows_ax_andIntro {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B (.and A B))) :
    ∃ ls', ResGrows ψ ls ls' 7 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨b1, w2, hgw1, hb1, hw2⟩ := wireFormula_eq_imp hw1
  obtain ⟨a2, b2, hgw2, ha2, hb2⟩ := wireFormula_eq_and hw2
  let wa1 : WireAddr cs := childAddr i a1
  let ww1 : WireAddr cs := childAddr i w1
  let wb1 : WireAddr cs := childAddr i (k := ww1.2) b1
  let ww2 : WireAddr cs := childAddr i (k := ww1.2) w2
  let wa2 : WireAddr cs := childAddr i (k := ww2.2) a2
  let wb2 : WireAddr cs := childAddr i (k := ww2.2) b2
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1I1, hw1I2, -⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw2A3⟩ := hg.andClauses hgw2
  -- Unpack both outer implications, align `A` and `B`, then discharge the conjunction gate.
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, wireLit wb1]) h
    (hasSubclause_mono hw1I1 (by grind))
    (hasSubclause_mono hwI2 (by grind))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, (wireLit ww2).negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hw1I2) (by grind))
    (hasSubclause_mono (g1.hasSubclause hwI2) (by grind))
  have g02 := g1.trans g2
  obtain ⟨ls3, g3, h3⟩ := resGrows_rewrite (a := wireLit wa1) (b := wireLit wa2) (S := [lw])
    g2.proof ((heq wa1 wa2 (ha1.trans ha2.symm)).of_grows g02)
    (hasSubclause_mono (g02.hasSubclause hwI1) (by grind))
  obtain ⟨ls4, g4, h4⟩ := resGrows_rewrite (a := wireLit wb1) (b := wireLit wb2) (S := [lw])
    g3.proof ((heq wb1 wb2 (hb1.trans hb2.symm)).of_grows (g02.trans g3))
    (hasSubclause_mono ((g2.trans g3).hasSubclause h1) (by grind))
  have g04 := (g02.trans g3).trans g4
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := wireLit ww2)
    (S := [lw, (wireLit wa2).negate, (wireLit wb2).negate]) g4.proof
    (hasSubclause_mono (g04.hasSubclause hw2A3) (by grind))
    (hasSubclause_mono ((g3.trans g4).hasSubclause h2) (by grind))
  obtain ⟨ls6, g6, h6⟩ := resGrows_cut (a := wireLit wa2) (S := [lw, (wireLit wb2).negate]) g5.proof
    (hasSubclause_mono ((g4.trans g5).hasSubclause h3) (by grind))
    (hasSubclause_mono h5 (by grind))
  obtain ⟨ls7, g7, h7⟩ := resGrows_cut (a := wireLit wb2) (S := [lw]) g6.proof
    (hasSubclause_mono ((g5.trans g6).hasSubclause h4) (by grind))
    (hasSubclause_mono h6 (by grind))
  exact ⟨ls7, (((g04.trans g5).trans g6).trans g7).mono (by omega), h7⟩

private theorem resGrows_ax_orIntro {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp X (.or A B)) (hX : X = A ∨ X = B) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨x1, w1, hgw, hx1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨a2, b2, hgw1, ha2, hb2⟩ := wireFormula_eq_or hw1
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1O1, hw1O2, -⟩ := hg.orClauses hgw1
  have h1 : HasSubclause ls [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩,
      (wireLit (childAddr i x1)).negate.negate] := by
    simpa only [negate_negate] using hwI1
  rcases hX with rfl | rfl
  · exact resGrows_chain3 h hwI2 (by simpa only [negate_negate] using hw1O1)
      (heq (childAddr i x1) (childAddr i a2) (hx1.trans ha2.symm)).negate h1
  · exact resGrows_chain3 h hwI2 (by simpa only [negate_negate] using hw1O2)
      (heq (childAddr i x1) (childAddr i b2) (hx1.trans hb2.symm)).negate h1

private theorem resGrows_ax_orElim {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A C)
      (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  -- Unpack the nested implication and disjunction gates and collect wire equivalences.
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, c1, hgw1, ha1, hc1⟩ := wireFormula_eq_imp hw1
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨b1, c2, hgw21, hb1, hc2⟩ := wireFormula_eq_imp hw21
  obtain ⟨w3, c3, hgw22, hw3, hc3⟩ := wireFormula_eq_imp hw22
  obtain ⟨a2, b2, hgw3, ha2, hb2⟩ := wireFormula_eq_or hw3
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  obtain ⟨-, -, hw3O3⟩ := hg.orClauses hgw3
  have heqa := heq (childAddr i a2) (childAddr i a1) (ha2.trans ha1.symm)
  have heqb := heq (childAddr i b2) (childAddr i b1) (hb2.trans hb1.symm)
  have heqc1 := heq (childAddr i c1) (childAddr i c3) (hc1.trans hc3.symm)
  have heqc2 := heq (childAddr i c2) (childAddr i c3) (hc2.trans hc3.symm)
  -- Abstract wire literals before running the 15-step resolution derivation.
  generalize wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩ = lw at hwI1 hwI2 ⊢
  generalize wireLit (childAddr i w1) = lw1 at hwI1 hw1I3
  generalize wireLit (childAddr i w2) = lw2 at hwI2 hw2I1 hw2I2
  generalize wireLit (childAddr i a1) = la1 at hw1I3 heqa
  generalize wireLit (childAddr i c1) = lc1 at hw1I3 heqc1
  generalize wireLit (childAddr i w21) = lw21 at hw2I1 hw21I3
  generalize wireLit (childAddr i w22) = lw22 at hw2I2 hw22I1 hw22I2
  generalize wireLit (childAddr i b1) = lb1 at hw21I3 heqb
  generalize wireLit (childAddr i c2) = lc2 at hw21I3 heqc2
  generalize wireLit (childAddr i w3) = lw3 at hw22I1 hw3O3
  generalize wireLit (childAddr i c3) = lc3 at hw22I2 heqc1 heqc2
  generalize wireLit (childAddr i a2) = la2 at hw3O3 heqa
  generalize wireLit (childAddr i b2) = lb2 at hw3O3 heqb
  obtain ⟨ls4, g04, h1, h3, h4⟩ := resGrows_imp_chain4 h hwI2 hw2I1 hw2I2 hw22I1 hw22I2
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := lw3) (S := [lw, la2, lb2]) g04.proof
    (hasSubclause_mono h3 (by grind))
    (hasSubclause_mono (g04.hasSubclause hw3O3) (by grind))
  obtain ⟨ls6, g6, h6⟩ := resGrows_rewrite (a := la2) (b := la1) (S := [lw, lb2]) g5.proof
    (heqa.of_grows (g04.trans g5)) (hasSubclause_mono h5 (by grind))
  obtain ⟨ls7, g7, h7⟩ := resGrows_rewrite (a := lb2) (b := lb1) (S := [lw, la1]) g6.proof
    (heqb.of_grows ((g04.trans g5).trans g6)) (hasSubclause_mono h6 (by grind))
  have g07 := ((g04.trans g5).trans g6).trans g7
  obtain ⟨ls10, g810, h10⟩ := resGrows_imp_elim_rewrite (S := [lw, lb1]) g7.proof List.mem_cons_self
    (g07.hasSubclause hwI1) (g07.hasSubclause hw1I3)
    (hasSubclause_mono h7 (by grind)) (heqc1.of_grows g07)
  have g410 := (((g5.trans g6).trans g7).trans g810)
  obtain ⟨ls11, g11, h11⟩ := resGrows_cut (a := lc3) (S := [lw, lb1]) g810.proof h10
    (hasSubclause_mono (g410.hasSubclause h4) (by grind))
  have g011 := (g07.trans g810).trans g11
  obtain ⟨ls14, g1214, h14⟩ := resGrows_imp_elim_rewrite (S := [lw]) g11.proof List.mem_cons_self
    ((g410.trans g11).hasSubclause h1) (g011.hasSubclause hw21I3)
    (hasSubclause_mono h11 (by grind)) (heqc2.of_grows g011)
  have g414 := ((g410.trans g11).trans g1214)
  obtain ⟨ls15, g15, h15⟩ := resGrows_cut (a := lc3) (S := [lw]) g1214.proof h14
    (hasSubclause_mono (g414.hasSubclause h4) (by grind))
  exact ⟨ls15, ((g011.trans g1214).trans g15).mono (by omega), h15⟩

private theorem resGrows_axiom {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) (hax : Frege.IsAxiom cs[i].toFormula) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  generalize hform : cs[i].toFormula = F at hax
  cases hax with
  | k A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_k h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | s A B C =>
    exact resGrows_ax_s h hg heq i hform
  | dne A =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_dne h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | andElimL A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andElim h hg heq i hform (Or.inl rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | andElimR A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andElim h hg heq i hform (Or.inr rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | andIntro A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andIntro h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | orIntroL A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_orIntro h hg heq i hform (Or.inl rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | orIntroR A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_orIntro h hg heq i hform (Or.inr rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | orElim A B C =>
    exact resGrows_ax_orElim h hg heq i hform

/-! #### Replaying a `CF` derivation line by line -/

private theorem resGrows_replay_cf {φ : CNF V} {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} (hφ : ∀ c ∈ φ, c.relabel Sum.inl ∈ ψ)
    {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls) (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    {cs0 : List (CF.PropCircuit V)} (hcs0 : CF.IsProof (φ.map Clause.toFormula) cs0)
    (idxOf : Fin cs0.length → Fin cs.length) (hidx : ∀ j : Fin cs0.length, cs[idxOf j] = cs0[j]) :
    ∃ ls', ResGrows ψ ls ls' (15 * CF.dagSize cs0) ∧
      ∀ j : Fin cs0.length, HasSubclause ls' [wireLit (cs := cs) ⟨idxOf j, Fin.last _⟩] := by
  induction hcs0 with
  | nil => exact ⟨ls, ResGrows.refl h, fun j => j.elim0⟩
  | @hyp cs1 C _ hC ih =>
    -- Hypothesis line: introduce the relabelled clause and peel its implication chain.
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    have hj0 : cs[j0] = C := hidx ⟨0, Nat.succ_pos _⟩
    obtain ⟨c, hc, hcf⟩ := List.mem_map.1 hC
    have hcf' : cs[j0].toFormula = Frege.Formula.imps (c.dedup.map Literal.negFormula) ⊥ :=
      hj0 ▸ hcf.symm
    have g2 : ResGrows ψ ls1 (c.relabel Sum.inl :: ls1) 1 :=
      LineProof.Grows.hyp g1.lineProof (hφ c hc)
    have hS : HasSubclause (c.relabel Sum.inl :: ls1) (c.dedup.map (Prod.map Sum.inl id) ++ []) :=
      ⟨c.relabel Sum.inl, List.mem_cons_self, fun _ hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact List.append_nil _ ▸ List.mem_map.2 ⟨l0, List.mem_dedup.2 hl0, rfl⟩⟩
    obtain ⟨ls3, g3, h3⟩ := resGrows_hyp_imps (cs := cs) (i := j0) c.dedup g2.proof
      (hg.of_grows (g1.trans g2)) hcf' hS
    have hlen : ∀ (Δ : List (Literal V)) (k : Fin (cs[j0].lastIdx + 1)),
        cs[j0].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
          Δ.length ≤ k.val := by
      intro Δ
      induction Δ with
      | nil => exact fun _ _ => Nat.zero_le _
      | cons _ Δ ihΔ =>
        intro k hk
        obtain ⟨_, b, -, -, hb⟩ := wireFormula_eq_imp (by simpa [Frege.Formula.imps_cons] using hk)
        have hsub := ihΔ ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩ hb
        have hb_lt : b.val < k.val := b.isLt
        dsimp only at hsub
        simp only [List.length_cons]
        omega
    have hdedup_le : c.dedup.length ≤ cs[j0].lastIdx := hlen c.dedup (Fin.last cs[j0].lastIdx) hcf'
    have hgate : cs[j0].lastIdx = C.lastIdx := congrArg CF.PropCircuit.lastIdx hj0
    refine ⟨ls3, ((g1.trans g2).trans g3).mono ?_,
      Fin.cases h3 fun j => (g2.trans g3).hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega
  | @ax cs1 C _ hax ih =>
    -- Axiom line: discharge in at most 15 resolution steps via `resGrows_axiom`.
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    obtain ⟨ls2, g2, h2⟩ := resGrows_axiom g1.proof (hg.of_grows g1)
      (fun u v hf => (heq u v hf).of_grows g1) j0 (hidx ⟨0, Nat.succ_pos _⟩ ▸ hax)
    refine ⟨ls2, (g1.trans g2).mono ?_, Fin.cases h2 fun j => g2.hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega
  | @mp cs1 A B C _ hA hB himp ih =>
    -- Modus ponens line: align antecedent/consequent wires of `B` with `A` and `C`.
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    obtain ⟨mA, hmA, hAeq⟩ := List.mem_iff_getElem.1 hA
    obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hB
    let jA : Fin cs.length := idxOf (⟨mA, hmA⟩ : Fin cs1.length).succ
    let jB : Fin cs.length := idxOf (⟨mB, hmB⟩ : Fin cs1.length).succ
    have himp' : cs[jB].toFormula = Frege.Formula.imp cs[jA].toFormula cs[j0].toFormula := by
      rw [(hidx (⟨mB, hmB⟩ : Fin cs1.length).succ).trans hBeq,
        (hidx (⟨mA, hmA⟩ : Fin cs1.length).succ).trans hAeq, hidx ⟨0, Nat.succ_pos _⟩, himp]
      rfl
    obtain ⟨a, b, hgb, ha, hb⟩ := wireFormula_eq_imp himp'
    let wA : WireAddr cs := ⟨jA, Fin.last cs[jA].lastIdx⟩
    let wB : WireAddr cs := ⟨jB, Fin.last cs[jB].lastIdx⟩
    let wC : WireAddr cs := ⟨j0, Fin.last cs[j0].lastIdx⟩
    let wa : WireAddr cs := childAddr jB a
    let wb : WireAddr cs := childAddr jB b
    obtain ⟨-, -, hBI3⟩ := (hg.of_grows g1).impClauses hgb
    obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite g1.proof
      ((heq wA wa ha.symm).of_grows g1) (h1 ⟨mA, hmA⟩)
    obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit wB) (S := [(wireLit wa).negate, wireLit wb])
      g2.proof
      (hasSubclause_mono (g2.hasSubclause (h1 ⟨mB, hmB⟩)) (by grind))
      (hasSubclause_mono (g2.hasSubclause hBI3) (by grind))
    obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := wireLit wa) (S := [wireLit wb]) g3.proof
      (hasSubclause_mono (g3.hasSubclause h2) (by grind)) h3
    obtain ⟨ls5, g5, h5⟩ := resGrows_rewrite g4.proof
      ((heq wb wC hb).of_grows (((g1.trans g2).trans g3).trans g4)) h4
    refine ⟨ls5, ((((g1.trans g2).trans g3).trans g4).trans g5).mono ?_,
      Fin.cases h5 fun j => (((g2.trans g3).trans g4).trans g5).hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega

end Phase2Replay

/-- **Tseitin (1968) / Jeřábek (2004) Quadratic Simulation `CF → ER`.** -/
theorem CF.RefutableInSize.toER {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : CF.RefutableInSize (φ.map Clause.toFormula) s) :
    ER.RefutableInSize φ (100 * (s + 1) ^ 2) := by
  obtain ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, hsz⟩ := h
  let ds := csExtDefs cs
  let ψ : CNF (V ⊕ ℕ) := φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses
  -- Phase 0: load all extension defining clauses and derive `[(.inr 1, false)]`.
  obtain ⟨ls0, (g0 : ResGrows ψ [] ls0 _), hmem0⟩ := LineProof.Grows.collect
    (R := CNF.resolutionRules (V ⊕ ℕ)) (Γ := {c | c ∈ ψ}) .nil (xs := ds.flatMap ER.ExtDef.clauses)
    fun c hc => Or.inl (List.mem_append_right _ hc)
  have hbot_mem : botExtDef V ∈ ds := botExtDef_mem_csExtDefs cs
  have hbot1 : [(.inr 1, false), (.inr 0, true)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp [ER.ExtDef.clauses, botExtDef]⟩)
  have hbot2 : [(.inr 1, false), (.inr 0, false)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp [ER.ExtDef.clauses, botExtDef]⟩)
  obtain ⟨ls1, g1, hbotNeg⟩ := resGrows_cut (a := (.inr 0, true)) (S := [(.inr 1, false)]) g0.proof
    (hasSubclause_mono (hasSubclause_of_mem hbot1) (by grind))
    (hasSubclause_mono (hasSubclause_of_mem hbot2) (by grind))
  have hg1 : GateClausesAvail (cs := cs) ls1 :=
    ⟨hbotNeg, fun d hd c hc => g1.subset (hmem0 c (List.mem_flatMap.2 ⟨d, hd, hc⟩))⟩
  -- Phase 1: derive pairwise equivalences for all equal-formula wires.
  obtain ⟨ls2, g2, heq2⟩ := resGrows_equiv_all g1.proof hg1
  -- Phase 2: replay `CF.IsProof` line by line.
  obtain ⟨ls3, g3, h3⟩ := resGrows_replay_cf (cs := cs) (φ := φ)
    (fun c hc => List.mem_append_left _ (List.mem_map_of_mem hc))
    g2.proof (hg1.of_grows g2) heq2 hcs id (fun _ => rfl)
  -- Phase 3: derive the empty clause `[]` from `Cbot` and bound total size.
  obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hCbotm
  let jB : Fin cs.length := ⟨mB, hmB⟩
  have hsubB : HasSubclause ls3 [wireLit (cs := cs) ⟨jB, Fin.last cs[jB].lastIdx⟩] := h3 jB
  have hbot_gate : cs[jB].gate (Fin.last cs[jB].lastIdx) = .falsum := by
    apply wireFormula_eq_bot
    change cs[mB].toFormula = ⊥
    rw [hBeq]
    exact hCbotf
  have hbot_lit : wireLit (cs := cs) ⟨jB, Fin.last cs[jB].lastIdx⟩ = (.inr 1, true) := by
    simp only [wireLit, hbot_gate, litOfGate]
  rw [hbot_lit] at hsubB
  obtain ⟨ls4, g4, hnilSub⟩ := resGrows_cut (a := (.inr 1, true)) (S := []) g3.proof hsubB
    ((g2.trans g3).hasSubclause hbotNeg)
  have hgall := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlen_ext : (ds.flatMap ER.ExtDef.clauses).length = 3 * ds.length := by
    clear hgall g0 g1 g2 g3 g4 hmem0 hbot1 hbot2 hbotNeg hg1 heq2 h3 hsubB hnilSub
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.length_append, ER.ExtDef.clauses, List.length_cons,
        List.length_nil]
      omega
  have hds_le : ds.length ≤ s + 1 := (length_csExtDefs_le cs).trans (Nat.add_le_add_right hsz 1)
  have hls4_le := hgall.length_of_nil
  refine ⟨ds, ls4, validExtSeq_csExtDefs cs, hgall.proof,
    nil_mem_of_hasSubclause_nil hnilSub, ?_⟩
  nlinarith

end Cslib.Logic.PL
