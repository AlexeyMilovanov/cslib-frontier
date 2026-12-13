/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-First Proof-Tree Verification Correctness for `UniformScan`

Proves the continuation-passing correctness and halting-time specification for the pushdown DFS
subroutine of `scanMachine`: pushing and popping bit-encoded right-child gate indices, branching
over binary OR-child guesses, and summing continuation counts over every `ProofTree` rooted at a
given gate.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.dfsTime`: per-layer upper bound on DFS step count.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.dfsTime_mono`: monotonicity of `dfsTime bits` in layer.
* `Cslib.Complexity.LogCFL.UniformScan.dfsTime_le`: exponential-in-layer bound
  `dfsTime bits L ≤ 2 ^ (L + 1) * (2 * bits + 10)`.
* `Cslib.Complexity.LogCFL.UniformScan.dfs_lift`: continuation-passing DFS theorem showing that
  starting at gate `cur` of layer `L` halts within `dfsTime gateBits L + T_k` steps and sums the
  leaf-continuation count over every proof tree `t : ProofTree circuitW cur` weighted by `weightW`.

## Implementation notes

The proof of `dfs_lift` proceeds by strong induction on the circuit layer `L`, decomposing
`ProofTree C cur` at each internal gate kind via explicit equivalences (`proofTreeAndUnaryEquiv`,
`proofTreeAndBinaryEquiv`, `proofTreeOrEquiv`) so the branch-count sum aligns directly with
`Equiv.sum_comp`.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section DfsProofs

attribute [local instance low] Classical.propDecidable

/-! ### `ProofTree` decomposition equivalences -/

section ProofTreeEquivs

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {cur : G}

private def proofTreeAndUnaryEquiv {c : G} (hk : C.kind cur = .and (.unary c)) :
    ProofTree C c ≃ ProofTree C cur where
  toFun := ProofTree.andUnary hk
  invFun
    | @ProofTree.andUnary _ _ _ _ h sub => by
        cases h.symm.trans hk
        exact sub
    | .leaf h | .andBinary h _ _ | .orChoice h _ _ => by cases hk.symm.trans h
  left_inv _ := rfl
  right_inv
    | @ProofTree.andUnary _ _ _ _ h _ => by
        cases hk.symm.trans h
        rfl
    | .leaf h | .andBinary h _ _ | .orChoice h _ _ => by cases hk.symm.trans h

private def proofTreeAndBinaryEquiv {l r : G} (hk : C.kind cur = .and (.binary l r)) :
    ProofTree C l × ProofTree C r ≃ ProofTree C cur where
  toFun p := ProofTree.andBinary hk p.1 p.2
  invFun
    | @ProofTree.andBinary _ _ _ _ _ h tl tr => by
        cases h.symm.trans hk
        exact (tl, tr)
    | .leaf h | .andUnary h _ | .orChoice h _ _ => by cases hk.symm.trans h
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv
    | @ProofTree.andBinary _ _ _ _ _ h _ _ => by
        cases hk.symm.trans h
        rfl
    | .leaf h | .andUnary h _ | .orChoice h _ _ => by cases hk.symm.trans h

private def proofTreeOrEquiv (hk : C.kind cur = .or) :
    (Σ c : {c : G // C.orChild cur c}, ProofTree C c.val) ≃ ProofTree C cur where
  toFun p := ProofTree.orChoice hk p.1.property p.2
  invFun
    | .orChoice (c := c) _ hch sub => ⟨⟨c, hch⟩, sub⟩
    | .leaf h | .andUnary h _ | .andBinary h _ _ => by cases hk.symm.trans h
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv
    | .orChoice _ _ _ => rfl
    | .leaf h | .andUnary h _ | .andBinary h _ _ => by cases hk.symm.trans h

end ProofTreeEquivs

/-! ### Stack push, stack pop, and OR-child guess lifting -/

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

private theorem pushNat_lift (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit)
    (hcont : ∀ pv pb,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with pushVal := pv, pushBit := pb } }
        ((bitsOfNat st.dfs.pushVal).map some ++ stk) K) :
    RunsTo (scanMachine M cSpace targetAccept) w (Nat.size st.dfs.pushVal + 1 + t) st stk K := by
  induction hn : st.dfs.pushVal using Nat.strong_induction_on generalizing st stk with
  | ind r ih =>
    have hdet : st.phase.isDet = true := by
      rcases hph with h | h <;> rw [h] <;> rfl
    cases r with
    | zero =>
      have hc := hcont st.dfs.pushVal st.dfs.pushBit
      have h0 : (bitsOfNat st.dfs.pushVal).map some ++ stk = stk := by simp [hn, bitsOfNat]
      rw [h0] at hc
      exact scan_det_le M cSpace targetAccept w hdet (st' := { st with phase := .dfsStep })
        (stk' := stk)
        (by rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, h, hn])
        rfl hc (by simp)
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hsz : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 :=
        (Nat.size_div_two_add_one (Nat.succ_ne_zero m)).symm
      let st' : ScanState := { st with
        phase := .dfsPushBit
        dfs := { st.dfs with pushBit := decide ((m + 1) % 2 = 1), pushVal := (m + 1) / 2 } }
      refine scan_det_le M cSpace targetAccept w hdet (st' := st')
        (by rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, h, hn, st'])
        (rfl : applySafeStackOp _ stk = some (decide ((m + 1) % 2 = 1)) :: stk)
        (ih ((m + 1) / 2) hlt st' (some (decide ((m + 1) % 2 = 1)) :: stk) (Or.inr rfl)
          (fun pv pb => ?_) rfl) (by omega)
      have hlist : (bitsOfNat ((m + 1) / 2)).map some ++
          (some (decide ((m + 1) % 2 = 1)) :: stk) =
          (bitsOfNat (m + 1)).map some ++ stk := by
        rw [bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hlist]
      simpa [st', hn] using hcont pv pb

private theorem popDone_step (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopDone)
    (hcont : RunsTo (scanMachine M cSpace targetAccept) w t { st with phase := .dfsStep } stk K) :
    RunsTo (scanMachine M cSpace targetAccept) w (t + 1) st stk K :=
  scan_det_le M cSpace targetAccept w (hph ▸ rfl)
    (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph]) rfl hcont

private theorem popBits_lift (bs : List Bool) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopBit)
    (hcont : ∀ pa,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc, popAcc := pa } }
        stk K) :
    RunsTo (scanMachine M cSpace targetAccept) w (bs.length + 2 + t) st
      (bs.map some ++ (none :: stk))
      K := by
  induction bs generalizing st with
  | nil =>
    let st1 : ScanState :=
      { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := st.dfs.popAcc } }
    exact scan_det_le M cSpace targetAccept w (hph ▸ rfl) (st' := st1)
      (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, st1]) rfl
      (popDone_step M cSpace targetAccept w st1 stk rfl (by simpa [st1] using hcont st.dfs.popAcc))
      (by omega)
  | cons b bs ih =>
    let st' : ScanState :=
      { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := 2 * st.dfs.popAcc + b.toNat } }
    exact scan_det_le M cSpace targetAccept w (hph ▸ rfl) (st' := st')
      (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, st']) rfl
      (ih st' rfl fun pa => by simpa [st', List.foldl_cons] using hcont pa)
      (by
        rw [List.length_cons]
        omega)

private theorem popNat_from_leaf_lift (r : ℕ) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsStep) (hcur : st.dfs.dfsCur = 0)
    (hcont : ∀ pa,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with dfs := { st.dfs with dfsCur := r, popAcc := pa } } stk K) :
    RunsTo (scanMachine M cSpace targetAccept) w (Nat.size r + 2 + t) st
      (pushEncodedNat r stk) K := by
  have hdet : st.phase.isDet = true := hph ▸ rfl
  have htag0 : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 0 := by
    simp [hcur, gateKindTag]
  have hlen := bitsOfNat_length r
  have hfold := foldl_bitsOfNat r
  cases hbits : bitsOfNat r with
  | nil =>
    have hr0 : r = 0 := by
      rw [← hfold, hbits]
      rfl
    subst hr0
    let st1 : ScanState := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := 0 } }
    exact scan_det_le M cSpace targetAccept w hdet (st' := st1)
      (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, htag0,
        pushEncodedNat, bitsOfNat, st1])
      (by simp [pushEncodedNat, bitsOfNat, st1, scanMachine, scanStackOp, applySafeStackOp])
      (popDone_step M cSpace targetAccept w st1 stk rfl
        (by simpa [st1, hph] using hcont st.dfs.popAcc))
      (by omega)
  | cons b bs =>
    have hsz : Nat.size r = bs.length + 1 := by rw [← hlen, hbits, List.length_cons]
    let st1 : ScanState := { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := b.toNat } }
    have hpushEq : pushEncodedNat r stk = some b :: (bs.map some ++ (none :: stk)) := by
      simp [pushEncodedNat, hbits]
    refine scan_det_le M cSpace targetAccept w hdet (st' := st1)
      (by
        rw [hpushEq]
        simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, htag0, st1])
      (by
        rw [hpushEq]
        rfl)
      (popBits_lift M cSpace targetAccept w bs st1 stk (t := t) rfl fun pa => ?_) (by omega)
    have hval : bs.foldl (fun a x => 2 * a + x.toNat) b.toNat = r := by
      have := hfold
      rw [hbits] at this
      simpa [List.foldl_cons] using this
    simpa [st1, hval, hph] using hcont pa

private theorem guessOr_lift (rem : ℕ) (st : ScanState) (stk : List BitStackSym)
    {t : ℕ} {K : ℕ → ℕ}
    (hph : st.phase = .dfsGuessOr) (hrem : st.dfs.guessRem = rem)
    (hcont : ∀ v < 2 ^ rem,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with dfs := { st.dfs with guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ rem + v } }
        stk (K v)) :
    RunsTo (scanMachine M cSpace targetAccept) w (rem + t) st stk
      (∑ v ∈ Finset.range (2 ^ rem), K v) := by
  induction rem generalizing st K with
  | zero =>
    simp only [zero_add, pow_zero, Finset.sum_range_one]
    have hst : ({ st with dfs := { st.dfs with
        guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ 0 + 0 } } : ScanState) = st := by
      cases st with
      | mk c p r o sc d =>
        cases d
        simp only [pow_zero, mul_one, add_zero] at hrem ⊢
        simp [hrem]
    exact hst ▸ hcont 0 (by decide)
  | succ rem ih =>
    have hstep (b : Bool) :
        (scanMachine M cSpace targetAccept).stepState w st stk b =
          { st with dfs := { st.dfs with
              guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } } := by
      simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hrem]
    have hstk (b : Bool) : applySafeStackOp ((scanMachine M cSpace targetAccept).stackOp
        { st with dfs := { st.dfs with
            guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } }) stk = stk := by
      simp [scanMachine, scanStackOp, hph, applySafeStackOp]
    have hbranch (b : Bool) :
        RunsTo (scanMachine M cSpace targetAccept) w (rem + t)
          { st with dfs := { st.dfs with
              guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } }
          stk (∑ v ∈ Finset.range (2 ^ rem), K (b.toNat * 2 ^ rem + v)) :=
      ih _ hph rfl fun v hv => by
        have hlt : b.toNat * 2 ^ rem + v < 2 ^ (rem + 1) := by
          rw [pow_succ, mul_two]
          cases b <;> simp <;> omega
        have heq : (2 * st.dfs.guessVal + b.toNat) * 2 ^ rem + v =
            st.dfs.guessVal * 2 ^ (rem + 1) + (b.toNat * 2 ^ rem + v) := by
          rw [pow_succ]
          ring
        simpa [heq] using hcont (b.toNat * 2 ^ rem + v) hlt
    exact (RunsTo.branch
      (by simp [scanMachine, scanHalted, hph])
      (by simp [scanMachine, scanBranches, hph, hrem])
      (hstep false) (hstk false) (hbranch false)
      (hstep true) (hstk true) (hbranch true)).mono_eq (by omega)
      (by simp [pow_succ, mul_two, Finset.sum_range_add])

/-! ### Per-layer DFS time bound and continuation-passing DFS theorem -/

/-- Per-layer DFS time upper bound (linear in `2 ^ layer * gateBits`). -/
@[expose] def dfsTime (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => (bits + 5) + 2 * dfsTime bits L + (bits + 5)

theorem dfsTime_mono (bits : ℕ) : Monotone (dfsTime bits) :=
  monotone_nat_of_le_succ fun _ => by
    simp only [dfsTime]
    omega

theorem dfsTime_le (bits L : ℕ) : dfsTime bits L ≤ 2 ^ (L + 1) * (2 * bits + 10) := by
  have haux : ∀ n, dfsTime bits n + (2 * bits + 10) ≤ 2 ^ n * (2 * bits + 10) := by
    intro n
    induction n with
    | zero => simp [dfsTime]
    | succ n ih =>
      simp only [dfsTime, pow_succ]
      nlinarith
  have h1 := haux L
  have h2 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ L)
  nlinarith

/-- Continuation-passing DFS theorem: from any gate `cur` at layer `L` with arbitrary stack `stk`,
if reaching the true leaf `0` with stack `stk` and accumulated weight `st.dfs.dfsW + t.weight wt`
(for any proof tree `t : ProofTree circuitW cur`) halts in `T_k` steps with count `K d0.dfsW`, then
starting at `cur` halts in `dfsTime gateBits L + T_k` steps and sums `K (dfsW + t.weight wt)` over
every `t : ProofTree circuitW cur`. -/
theorem dfs_lift {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) :
    ∀ (L : ℕ) (cur : Fin (gatesW M cSpace At Dt w))
      [Fintype (ProofTree (circuitW M cSpace At Dt w) cur)],
      (circuitW M cSpace At Dt w).layer cur = L →
      ∀ (st : ScanState) (stk : List BitStackSym) (T_k : ℕ) (K : ℕ → ℕ),
        st.cfg = cfgW M cSpace At Dt w →
        st.outer.seed = seed →
        st.phase = .dfsStep →
        st.dfs.dfsCur = cur.val →
        (∀ (t : ProofTree (circuitW M cSpace At Dt w) cur) (d0 : DfsState),
          d0.dfsCur = 0 →
          d0.dfsW = st.dfs.dfsW + t.weight (weightW M cSpace At Dt w seed hseed) →
          RunsTo (scanMachine M cSpace targetAccept) w T_k { st with dfs := d0 } stk (K d0.dfsW)) →
        RunsTo (scanMachine M cSpace targetAccept) w
          (dfsTime (cfgW M cSpace At Dt w).gateBits L + T_k)
          st stk (∑ t : ProofTree (circuitW M cSpace At Dt w) cur,
            K (st.dfs.dfsW + t.weight (weightW M cSpace At Dt w seed hseed))) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro cur instCur hL st stk T_k K hcfg hsd hph hcur hleaf
    classical
    let C := circuitW M cSpace At Dt w
    let wt := weightW M cSpace At Dt w seed hseed
    let bits := (cfgW M cSpace At Dt w).gateBits
    have hLC : C.layer cur = L := hL
    have hdet : st.phase.isDet = true := hph ▸ rfl
    have hwEq : evalGateWeight (cfgW M cSpace At Dt w) seed cur.val = wt cur :=
      evalGateWeight_eq_wt M cSpace At Dt w hseed cur
    have hgk := gateKind_circuitW M cSpace At Dt w cur
    change match C.kind cur with | _ => _ at hgk
    match hk : C.kind cur with
    -- Case 1: false leaf (impossible in `balancedCircuitFin`) and true leaf (gate `0`).
    | .leaf false =>
      rw [hk] at hgk
      exact hgk.elim
    | .leaf true =>
      have hL0 : L = 0 :=
        hL.symm.trans ((circuitW_inNormalForm M cSpace At Dt w).layer_zero_of_leaf hk)
      subst hL0
      have hcur0 : cur.val = 0 := by
        rw [hk] at hgk
        dsimp only [gateKindTag] at hgk
        split_ifs at hgk
        assumption
      have huniq : (Finset.univ : Finset (ProofTree C cur)) = {ProofTree.leaf hk} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases t with
        | leaf _ => rfl
        | andUnary h _ | andBinary h _ _ | orChoice h _ _ => cases hk.symm.trans h
      have hrun := hleaf (ProofTree.leaf hk) st.dfs (hcur.trans hcur0)
        (by simp [ProofTree.weight, wt_leaf_zero M cSpace At Dt w hseed cur true hk])
      exact hrun.mono_eq (by simp [dfsTime])
        (by
          rw [huniq, Finset.sum_singleton]
          simp [ProofTree.weight, wt_leaf_zero M cSpace At Dt w hseed cur true hk])
    -- Case 2: unary AND gate — add `wt cur` and step directly to child `c`.
    | .and (.unary c) =>
      rw [hk] at hgk
      obtain ⟨htag1, hc1⟩ := hgk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer c, (hL ▸ C.layer_andUnary hk).symm⟩
      let st1 : ScanState :=
        { st with dfs := { st.dfs with dfsCur := c.val, dfsW := st.dfs.dfsW + wt cur } }
      let _ : Fintype (ProofTree C c) := Fintype.ofFinite _
      have hcL : C.layer c = L' := Nat.succ.inj ((C.layer_andUnary hk).trans hLC)
      have hsub := ih L' (Nat.lt_succ_self L') c hcL st1 stk T_k K hcfg hsd hph rfl
        fun sub d0 hd0 hw0 =>
          hleaf (ProofTree.andUnary hk sub) d0 hd0 (by
            simpa [st1, ProofTree.weight, Nat.add_assoc] using hw0)
      have h1 := scan_det_le M cSpace targetAccept w hdet (st' := st1) (stk := stk) (stk' := stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hcfg,
          hsd, hcur, cfgW_fields, htag1, hc1, hwEq, st1])
        (by simp [st1, scanMachine, scanStackOp, hph, applySafeStackOp])
        hsub (by
          simp only [dfsTime, bits]
          omega)
      exact h1.mono_eq le_rfl (by
        rw [← Equiv.sum_comp (proofTreeAndUnaryEquiv hk)]
        exact Finset.sum_congr rfl fun sub _ => by
          simp [proofTreeAndUnaryEquiv, st1, ProofTree.weight, wt, Nat.add_assoc])
    -- Case 3: binary AND gate — push right child `r`, recurse on `l`, pop `r`, recurse on `r`.
    | .and (.binary l r) =>
      rw [hk] at hgk
      obtain ⟨htag2, hc1, hc2⟩ := hgk
      have hlr := C.layer_andBinary hk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer l, (hL ▸ hlr.1).symm⟩
      let _ : Fintype (ProofTree C l) := Fintype.ofFinite _
      let _ : Fintype (ProofTree C r) := Fintype.ofFinite _
      let stPush : ScanState := { st with
        phase := .dfsPushDelim
        dfs := { st.dfs with dfsCur := l.val, dfsW := st.dfs.dfsW + wt cur, pushVal := r.val } }
      let T_r := Nat.size r.val + 2 + (dfsTime bits L' + T_k)
      let K_r : ℕ → ℕ := fun wAcc => ∑ tr : ProofTree C r, K (wAcc + tr.weight wt)
      have hlL : C.layer l = L' := Nat.succ.inj (hlr.1.trans hLC)
      have hrL : C.layer r = L' := Nat.succ.inj (hlr.2.trans hLC)
      have hpush := pushNat_lift M cSpace targetAccept w stPush (none :: stk) (Or.inl rfl)
        (t := dfsTime bits L' + T_r)
        (K := ∑ tl : ProofTree C l, K_r (st.dfs.dfsW + wt cur + tl.weight wt)) fun pv pb => by
          refine ih L' (Nat.lt_succ_self L') l hlL
            { stPush with
              phase := .dfsStep
              dfs := { stPush.dfs with pushVal := pv, pushBit := pb } }
            (pushEncodedNat r.val stk) T_r K_r hcfg hsd rfl rfl fun tl d0 hd0 hw0 => ?_
          refine popNat_from_leaf_lift M cSpace targetAccept w r.val
            { stPush with phase := .dfsStep, dfs := d0 } stk rfl hd0 fun pa => ?_
          refine ih L' (Nat.lt_succ_self L') r hrL
            { stPush with phase := .dfsStep, dfs := { d0 with dfsCur := r.val, popAcc := pa } }
            stk T_k K hcfg hsd rfl rfl fun tr d0' hd0' hw0' => ?_
          have hstEq : ({ stPush with phase := .dfsStep, dfs := d0' } : ScanState) =
              { st with dfs := d0' } := by
            cases st
            simp only [stPush] at *
            simp [hph]
          have hres' := hleaf (ProofTree.andBinary hk tl tr) d0' hd0' (by
            have h1 : d0.dfsW = st.dfs.dfsW + wt cur + tl.weight wt := by simpa [stPush] using hw0
            have h2 : d0'.dfsW = d0.dfsW + tr.weight wt := by simpa using hw0'
            simp [ProofTree.weight, h1, h2, wt, Nat.add_assoc])
          simpa [hstEq] using hres'
      have hrSz : Nat.size r.val ≤ bits := Nat.size_le_size r.isLt.le
      have h1 := scan_det_le M cSpace targetAccept w hdet (st' := stPush) (stk' := none :: stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hcfg,
          hsd, hcur, cfgW_fields, htag2, hc1, hc2, hwEq, stPush])
        rfl hpush (by
          dsimp only [stPush, dfsTime, T_r, bits] at hrSz ⊢
          omega)
      exact h1.mono_eq le_rfl (by
        rw [← Equiv.sum_comp (proofTreeAndBinaryEquiv hk), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun tl _ => Finset.sum_congr rfl fun tr _ => by
          simp [proofTreeAndBinaryEquiv, ProofTree.weight, wt, Nat.add_assoc])
    -- Case 4: OR gate — guess candidate child bits, check `orChildBool`, and recurse on valid kids.
    | .or =>
      rw [hk] at hgk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := by
        have hpos := (circuitW_inNormalForm M cSpace At Dt w).pos_even_of_or hk
        exact ⟨L - 1, by omega⟩
      let stGuess : ScanState := { st with
        phase := .dfsGuessOr, dfs := { st.dfs with guessRem := bits, guessVal := 0 } }
      let T_after := dfsTime bits L' + T_k + 3
      let K_cand : ℕ → ℕ := fun v =>
        if hv : v < gatesW M cSpace At Dt w then
          if C.orChild cur ⟨v, hv⟩ then
            letI : Fintype (ProofTree C ⟨v, hv⟩) := Fintype.ofFinite _
            ∑ sub : ProofTree C ⟨v, hv⟩, K (st.dfs.dfsW + sub.weight wt)
          else 0
        else 0
      -- Branch over all `2 ^ bits` guesses and verify membership + `orChildBool`.
      have hguess := guessOr_lift M cSpace targetAccept w bits stGuess stk (t := T_after)
        (K := K_cand) rfl rfl fun v _ => by
          simp only [stGuess, zero_mul, zero_add]
          let st0 : ScanState :=
            { stGuess with dfs := { stGuess.dfs with guessRem := 0, guessVal := v } }
          by_cases hvN : v < gatesW M cSpace At Dt w
          · let stQ1 : ScanState := { st0 with phase := .dfsOrQ1 }
            let b1 := (w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
              (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) cur.val]?).getD false
            let stQ2 : ScanState :=
              { stQ1 with phase := .dfsOrQ2, dfs := { stQ1.dfs with qBit1 := b1 } }
            have horEq := orChildBool_query_eq M cSpace At Dt w cur ⟨v, hvN⟩
            let stC : ScanState :=
              { stQ2 with phase := .dfsStep, dfs := { stQ2.dfs with dfsCur := v } }
            let stR : ScanState := { stQ2 with phase := .haltReject }
            refine RunsTo.det rfl rfl (s' := stQ1)
              (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, st0,
                stGuess, stQ1, hcfg, cfgW_fields, hvN]) (rfl : applySafeStackOp _ stk = stk)
              (scan_det_le M cSpace targetAccept w rfl (st' := stQ2) (stk' := stk)
                (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                  scanQuery, stQ1, st0, stGuess, stQ2, hcfg, hcur, cfgW_fields, b1])
                rfl
                (scan_det_le M cSpace targetAccept w rfl
                  (st' := if C.orChild cur ⟨v, hvN⟩ then stC else stR) (stk' := stk)
                  (by
                    simp only [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                      scanQuery, stQ2, stQ1, st0, stGuess, hcfg, hcur, cfgW_fields,
                      reduceCtorEq, ↓reduceIte]
                    have horEq' : orChildBool M.withEmptyStackHalt (surfW M cSpace w)
                        (roundsW At Dt w) w.length (cSpace * (Nat.log2 w.length + 1)) cur.val v b1
                        ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
                          (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
                          cur.val]?).getD false) = decide (C.orChild cur ⟨v, hvN⟩) := horEq
                    rw [horEq']
                    by_cases hch : C.orChild cur ⟨v, hvN⟩ <;>
                      simp [stC, stR, stQ2, stQ1, st0, stGuess, hch, hcfg, hcur])
                  (by split_ifs <;> rfl) ?_))
            by_cases hch : C.orChild cur ⟨v, hvN⟩
            · simp only [hch, ↓reduceIte]
              have hvL : C.layer ⟨v, hvN⟩ = L' :=
                Nat.succ.inj ((C.layer_orChild hk hch).trans hLC)
              let _ : Fintype (ProofTree C ⟨v, hvN⟩) := Fintype.ofFinite _
              have hsub := ih L' (Nat.lt_succ_self L') ⟨v, hvN⟩ hvL stC stk T_k K hcfg hsd rfl rfl
                fun sub d0 hd0' hw0' => by
                  have hstEq : ({ stC with dfs := d0 } : ScanState) = { st with dfs := d0 } := by
                    cases st
                    simp only [stC, stQ2, stQ1, st0, stGuess] at *
                    simp [hph]
                  have hres' := hleaf (ProofTree.orChoice hk hch sub) d0 hd0' (by
                    simpa [stC, stQ2, stQ1, st0, stGuess, ProofTree.weight, wt,
                      wt_or_zero M cSpace At Dt w hseed cur hk] using hw0')
                  simpa [hstEq] using hres'
              simpa [K_cand, hvN, hch, stC, stQ2, stQ1, st0, stGuess] using hsub
            · simp only [hch, ↓reduceIte]
              simpa only [K_cand, hvN, hch, ↓reduceDIte, ↓reduceIte] using
                haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k) stR stk rfl
          · let stR : ScanState := { st0 with phase := .haltReject }
            refine RunsTo.det rfl rfl (s' := stR)
              (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, st0,
                stGuess, stR, hcfg, cfgW_fields, hvN]) (rfl : applySafeStackOp _ stk = stk) ?_
            simpa only [K_cand, hvN, ↓reduceDIte] using
              haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k + 2) stR stk rfl
      -- Reindex the `Finset.range (2 ^ bits)` sum to `ProofTree C cur` via `proofTreeOrEquiv`.
      have h1 := scan_det_le M cSpace targetAccept w hdet (st' := stGuess) (stk' := stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hcfg,
          hcur, cfgW_fields, hgk, bits, stGuess])
        rfl hguess (by
          dsimp only [dfsTime, T_after, bits]
          omega)
      refine h1.mono_eq le_rfl ?_
      have hNlt : gatesW M cSpace At Dt w < 2 ^ bits := Nat.lt_size_self _
      have hsumFin : ∑ v ∈ Finset.range (2 ^ bits), K_cand v =
          ∑ c : Fin (gatesW M cSpace At Dt w),
            if C.orChild cur c then
              letI : Fintype (ProofTree C c) := Fintype.ofFinite _
              ∑ sub : ProofTree C c, K (st.dfs.dfsW + sub.weight wt)
            else 0 := by
        rw [← Finset.sum_subset (Finset.range_mono hNlt.le) (fun v _ hnot => by
          have hge : ¬(v < gatesW M cSpace At Dt w) := by simpa [Finset.mem_range] using hnot
          simp [K_cand, hge]), ← Fin.sum_univ_eq_sum_range (fun v => K_cand v)]
        exact Finset.sum_congr rfl fun c _ => by simp [K_cand, c.isLt]
      rw [hsumFin]
      let _ : ∀ c : {c : Fin (gatesW M cSpace At Dt w) // C.orChild cur c},
          Fintype (ProofTree C c.val) :=
        fun _ => Fintype.ofFinite _
      rw [← Equiv.sum_comp (proofTreeOrEquiv hk), Fintype.sum_sigma, ← Finset.sum_filter,
        ← Finset.sum_subtype_eq_sum_filter]
      refine Finset.sum_congr (by
        ext x
        simp) fun c _ => Finset.sum_congr rfl fun sub _ => ?_
      simp [proofTreeOrEquiv, ProofTree.weight, wt, wt_or_zero M cSpace At Dt w hseed cur hk]

end DfsProofs

end Cslib.Complexity.LogCFL.UniformScan
