/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.BernoulliSimulation
public import CslibFrontier.Algorithms.WordRAM.DFS.Visit
public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.ReachabilityCost
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Online reverse exploration on the word RAM

The root instruction is uniform. An indexed Bernoulli instruction reads each incoming
slot just before the DFS would follow it. Only two words per active row are needed,
the cursor and the end offset. We record vertices on discovery to reset the flags in
time proportional to the size of the sample.

## Main definitions

* `rrBias` indexes real edge probabilities by location in the incoming adjacency lists.
* `rrSearch` implements a single search from a uniform root.

## Main results

* `rrBias_slot` identifies the activation probability at each address.
* `rrSearch_spec` couples the completed machine search to `rrDraw` and bounds its cost.
-/

public section

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM Cslib.GameTheory.Network Cslib.OracleComp Reg
open scoped unitInterval

variable {n : ℕ} {G : Digraph (Fin n)} (IC : IndependentCascadeModel G)
  (rows : Fin n → List (Fin n))

/-- The real-valued input table in the order of the incoming CSR slots.
Each row lists predecessors. A dummy self-slot at a vertex of indegree zero has
probability zero because edge probabilities vanish outside the graph. -/
@[expose] noncomputable def rrBias (j : ℕ) : I :=
  let row (v : Fin n) := (rows v).map fun u => IC.edgeBias u v
  ((List.finRange n).flatMap row)[j]?.getD 0

/-- The edge at offset k in the incoming list of v uses the probability from its
predecessor to v, independently of the order and lengths of the other rows. -/
theorem rrBias_slot (v : Fin n) (k : ℕ) (hk : k < (rows v).length) :
    (rrBias IC rows (csrOffset rows v.val + k) : ℝ) = IC.edgeProb (rows v)[k] v := by
  dsimp only [rrBias]
  rw [getElem?_csrOffset rows (fun v u => IC.edgeBias u v) v k hk]
  rfl

private def testVertex : Code .standard 28 := ram[
  addr ← visB + vReg; jReg ← *addr ]

private def discover : Code .standard 28 := ram[
  *addr ← cOne;
  addr ← finB + finCnt; *addr ← vReg; finCnt ← finCnt + cOne;
  addr ← offB + vReg; jReg ← *addr;
  addr ← addr + cOne; jEndReg ← *addr;
  vReg ← jEndReg - jReg; iReg ← iReg + vReg;
  *pReg ← jReg; pReg ← pReg + cOne;
  *pReg ← jEndReg; pReg ← pReg + cOne ]

private def readTop : Code .standard 28 := ram[
  addr ← pReg - cOne; jEndReg ← *addr;
  addr ← addr - cOne; jReg ← *addr ]

private def advance : Code .standard 28 := ram[
  vReg ← jReg + cOne; *addr ← vReg ]

private def successor : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr ]

private def pop : Code .standard 28 := ram[ pReg ← addr ]

/-- The root draw is untagged. Tag the instruction at offset 26, which indexes the
input bias table by the current edge slot. The segment exits at offset 33. -/
def rrSearch (b : ℕ) : Program .standard 28 :=
  .rand vReg oldFinReg ::
  (testVertex.assemble (b + 1) ++
  (.branch (.eq jReg cOne) (b + 18) ::
  (discover.assemble (b + 4) ++
  (.branch (.eq pReg stkB) (b + 33) ::
  (readTop.assemble (b + 19) ++
  (.branch (.eq jReg jEndReg) (b + 31) ::
  (advance.assemble (b + 24) ++
  (.rand jEndReg jReg :: .branch (.eq jEndReg cZero) (b + 18) ::
  (successor.assemble (b + 28) ++
  (.jump (b + 1) :: (pop.assemble (b + 31) ++ [.jump (b + 18)])))))))))))

theorem length_rrSearch (b : ℕ) : (rrSearch b).length = 33 := by
  simp only [rrSearch, List.length_cons, List.length_append, Code.length_assemble]
  rfl

variable {b w : ℕ} {p : Bernoulli.Code .standard 28}

private structure Segments (p : Bernoulli.Code .standard 28) (b : ℕ) : Prop where
  root : p.program[b]? = some (.rand vReg oldFinReg)
  test : p.program.Contains (b + 1) (testVertex.assemble (b + 1))
  seen : p.program[b + 3]? = some (.branch (.eq jReg cOne) (b + 18))
  enter : p.program.Contains (b + 4) (discover.assemble (b + 4))
  done : p.program[b + 18]? = some (.branch (.eq pReg stkB) (b + 33))
  top : p.program.Contains (b + 19) (readTop.assemble (b + 19))
  exhausted : p.program[b + 23]? = some (.branch (.eq jReg jEndReg) (b + 31))
  save : p.program.Contains (b + 24) (advance.assemble (b + 24))
  trial : p.program[b + 26]? = some (.rand jEndReg jReg)
  failed : p.program[b + 27]? = some (.branch (.eq jEndReg cZero) (b + 18))
  load : p.program.Contains (b + 28) (successor.assemble (b + 28))
  visit : p.program[b + 30]? = some (.jump (b + 1))
  leave : p.program.Contains (b + 31) (pop.assemble (b + 31))
  restart : p.program[b + 32]? = some (.jump (b + 18))

private theorem segments (hp : p.program.Contains b (rrSearch b)) : Segments p b := by
  unfold rrSearch at hp
  have h := hp.cons_tail
  have h' := h.append_right
  rw [Code.length_assemble] at h'
  have a := h'.cons_tail
  have a' := a.append_right
  rw [Code.length_assemble] at a'
  have c := a'.cons_tail
  have c' := c.append_right
  rw [Code.length_assemble] at c'
  have d := c'.cons_tail
  have d' := d.append_right
  rw [Code.length_assemble] at d'
  have e := d'.cons_tail.cons_tail
  have e' := e.append_right
  rw [Code.length_assemble] at e'
  have f := e'.cons_tail
  have f' := f.append_right
  rw [Code.length_assemble] at f'
  exact ⟨hp.head, h.append_left, h'.head, a.append_left, a'.head, c.append_left, c'.head,
    d.append_left, d'.head, d'.cons_tail.head, e.append_left, e'.head, f.append_left, f'.head⟩

end Cslib.Algorithms.WordRAM.DFS

end

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM Cslib.GameTheory.Network Cslib.OracleComp Reg
variable {n : ℕ} {G : Digraph (Fin n)} (IC : IndependentCascadeModel G)
  {incoming : Fin n → List (Fin n)} {b w : ℕ} {p : Bernoulli.Code .standard 28}

private structure Layout (w : ℕ)
    (incoming : Fin n → List (Fin n)) where
  off : ℕ
  edge : ℕ
  vis : ℕ
  fin : ℕ
  stk : ℕ
  init : Data 28
  offs : off + n + 1 ≤ vis
  edges : edge + csrOffset (rrRow incoming) n ≤ vis
  flags : vis + n ≤ fin
  output : fin + n ≤ stk
  width : Fits w (stk + 2 * n + init.regs iReg + rrCost incoming Finset.univ + 2)
  regs : DfsRegs off edge vis fin stk init
  csr : CSRAt (rrRow incoming) off edge init.mem

private def Fixed (r : Fin 28) : Prop := r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg

private structure SearchInv (l : Layout w incoming) (Z : Finset (Fin n)) (stack : List ℕ)
    (x : Data 28) : Prop where
  regs : ∀ r, Fixed r → x.regs r = l.init.regs r
  mem : ∀ a, a < l.vis ∨ l.stk + 2 * n ≤ a → x.mem a = l.init.mem a
  seen : VisAt Z l.vis x.mem
  count : x.regs finCnt = Z.card
  cost : x.regs iReg = l.init.regs iReg + rrCost incoming Z
  vertices : ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
    ∀ i (hi : i < L.length), x.mem (l.fin + i) = L[i].val
  depth : stack.length ≤ 2 * Z.card
  ptr : x.regs pReg = l.stk + stack.length
  saved : ∀ i (hi : i < stack.length), x.mem (l.stk + i) = stack[i]

variable {l : Layout w incoming} {Z : Finset (Fin n)} {st : List ℕ} {x y : Data 28}

private theorem SearchInv.dfs (h : SearchInv l Z st x) : DfsRegs l.off l.edge l.vis l.fin l.stk x :=
  dfsRegs_of_frame l.regs (fun r hr => h.regs r (.inl hr))

private theorem SearchInv.temp (h : SearchInv l Z st x) (hm : y.mem = x.mem)
    (hr : ∀ r : Fin 28, r.val < 23 → y.regs r = x.regs r) : SearchInv l Z st y := by
  refine ⟨fun r h' => (hr r ?_).trans (h.regs r h'), hm ▸ h.mem, hm ▸ h.seen,
    (hr _ (by decide)).trans h.count, (hr _ (by decide)).trans h.cost, hm ▸ h.vertices,
    h.depth, (hr _ (by decide)).trans h.ptr, hm ▸ h.saved⟩
  rcases h' with h' | rfl | rfl
  · omega
  · decide
  · decide

private theorem test_spec (h : SearchInv l Z st x) (v : Fin n) (hv : x.regs vReg = v.val) :
    ∃ y, ExecWithin w testVertex x y 2 ∧ SearchInv l Z st y ∧ y.regs vReg = v.val ∧
      y.regs addr = l.vis + v.val ∧ y.regs jReg = (decide (v ∈ Z)).toNat := by
  have := l.flags
  have := l.output
  have := l.width
  have hread := h.seen v
  wram_exec * [testVertex, h.dfs.hvis, hv, hread]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), by wram_simp [hv], rfl, rfl⟩

private theorem grow_cost {v : Fin n} (hv : v ∉ Z) :
    rrCost incoming (insert v Z) = rrCost incoming Z + (rrRow incoming v).length := by
  rw [rrCost, Finset.sum_insert hv, Nat.add_comm, rrCost]

private theorem discover_spec (h : SearchInv l Z st x) (v : Fin n) (hv : v ∉ Z)
    (hval : x.regs vReg = v.val) (ha : x.regs addr = l.vis + v.val) :
    ∃ y, ExecWithin w discover x y 14 ∧ SearchInv l (insert v Z)
      (st ++ [csrOffset (rrRow incoming) v.val,
        csrOffset (rrRow incoming) v.val + (rrRow incoming v).length]) y := by
  have ho := l.offs
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  have hw := l.width
  have hd := h.depth
  have hc := Finset.card_insert_of_notMem hv
  have hb : (insert v Z).card ≤ n := by simpa using Finset.card_le_univ (insert v Z)
  have hcost := grow_cost (incoming := incoming) hv
  have hm := rrCost_le_univ incoming (insert v Z)
  have hout := csrOffset_mono (rrRow incoming) v.isLt
  rw [csrOffset_succ (rrRow incoming) v.isLt] at hout
  have h₀ := (h.mem (l.off + v.val) (by omega)).trans (l.csr.1 _ v.isLt.le)
  have h₁ : x.mem (l.off + v.val + 1) =
      csrOffset (rrRow incoming) v.val + (rrRow incoming v).length := by
    rw [Nat.add_assoc, h.mem _ (by omega), l.csr.1 _ v.isLt, csrOffset_succ (rrRow incoming) v.isLt]
  obtain ⟨L, hnd, heq, harr⟩ := h.vertices
  have hlen : L.length = Z.card := (List.toFinset_card_of_nodup hnd).symm.trans
    (congrArg Finset.card heq)
  wram_exec * [discover, hval, ha, h.dfs.cone, h.dfs.hfin, h.dfs.hoff, h.count, h.cost,
    h.ptr, h₀, h₁]
  refine ⟨fun r hr => ?_, fun a ha => ?_, fun u => ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [← h.regs r hr]
    rcases hr with hr | rfl | rfl <;> regs_lt
  · update_simp using h.mem a ha
  · have := u.isLt
    update_simp using visAt_insert h.seen v u
  · wram_simp [hc]
  · wram_simp [hcost]
    omega
  · refine ⟨L ++ [v], ?_, by simp [heq], fun i hi => ?_⟩
    · simpa [List.nodup_append, hnd, List.disjoint_singleton, ← List.mem_toFinset,
        heq] using hv
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < L.length
      · rw [List.getElem_append_left hi']
        update_simp using harr i hi'
      · obtain rfl : i = L.length := by omega
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        update_simp
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · wram_simp
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hprev : Block.HoldsList l.stk st x.mem := fun j => h.saved j j.isLt
    refine (Block.HoldsList.append (hprev.frame ?_) ?_).get i hi
    · intro a ha hb
      update_simp
    · intro j
      fin_cases j <;> simp [Block.read]

variable {i j : ℕ}

private theorem top_spec (h : SearchInv l Z (st ++ [i, j]) x) :
    ∃ y, ExecWithin w readTop x y 4 ∧ SearchInv l Z (st ++ [i, j]) y ∧
      y.regs addr = l.stk + st.length ∧ y.regs jReg = i ∧ y.regs jEndReg = j := by
  have hd := h.depth
  have hp := h.ptr
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hp
  have h₀ : x.mem (l.stk + st.length) = i := by
    rw [h.saved _ (by simp), List.getElem_append_right le_rfl]
    simp
  have h₁ : x.mem (l.stk + st.length + 1) = j := by
    rw [Nat.add_assoc, h.saved _ (by simp), List.getElem_append_right (by omega)]
    simp
  have hsub : l.stk + (st.length + 2) - 1 = l.stk + st.length + 1 := by omega
  wram_exec * [readTop, h.dfs.cone, hp, h₀, h₁, hsub]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), rfl, rfl, rfl⟩

private theorem pop_spec (h : SearchInv l Z (st ++ [i, j]) x)
    (ha : x.regs addr = l.stk + st.length) :
    ∃ y, ExecWithin w pop x y 1 ∧ SearchInv l Z st y := by
  have hd := h.depth
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  wram_exec * [pop, ha]
  refine ⟨fun r hr => ?_, h.mem, h.seen, h.count, h.cost, h.vertices, by omega, rfl,
    fun k hk => ?_⟩
  · rw [← h.regs r hr]
    rcases hr with hr | rfl | rfl <;> regs_lt
  · rw [Data.set_mem, h.saved _ (by simp; omega), List.getElem_append_left hk]

private theorem advance_spec (h : SearchInv l Z (st ++ [i, j]) x)
    (ha : x.regs addr = l.stk + st.length) (hi : x.regs jReg = i)
    (hlt : i < csrOffset (rrRow incoming) n) :
    ∃ y, ExecWithin w advance x y 2 ∧ SearchInv l Z (st ++ [i + 1, j]) y ∧
      y.regs jReg = i := by
  have hd := h.depth
  have hp := h.ptr
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  wram_exec * [advance, h.dfs.cone, ha, hi]
  refine ⟨⟨fun r hr => ?_, fun a ha => ?_, fun u => ?_, h.count, h.cost, ?_,
    by simpa using h.depth, by simpa using hp, fun k hk => ?_⟩, hi⟩
  · rw [← h.regs r hr]
    rcases hr with hr | rfl | rfl <;> regs_lt
  · update_simp using h.mem a ha
  · have := u.isLt
    update_simp using h.seen u
  · obtain ⟨L, hnd, heq, harr⟩ := h.vertices
    have hlen := List.toFinset_card_of_nodup hnd
    rw [heq] at hlen
    refine ⟨L, hnd, heq, fun a ha => ?_⟩
    update_simp using harr a ha
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    have hread := h.saved k (by simpa using hk)
    by_cases hk' : k < st.length
    · rw [List.getElem_append_left hk'] at hread ⊢
      update_simp using hread
    rw [List.getElem_append_right (by omega)] at hread ⊢
    rcases (show k = st.length ∨ k = st.length + 1 by omega) with rfl | rfl
    · simp only [Nat.sub_self, List.getElem_cons_zero]
      update_simp
    · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        at hread ⊢
      update_simp using hread

private theorem successor_spec (h : SearchInv l Z st x) (u : Fin n)
    {k : ℕ} (hk : k < (rrRow incoming u).length)
    (hi : x.regs jReg = csrOffset (rrRow incoming) u.val + k) :
    ∃ y, ExecWithin w successor x y 2 ∧ SearchInv l Z st y ∧
      y.regs vReg = (rrRow incoming u)[k].val := by
  have hw := l.width
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  have ht := csrOffset_add_lt (rrRow incoming) u hk
  have hr : x.mem (l.edge + (csrOffset (rrRow incoming) u.val + k)) =
      (rrRow incoming u)[k].val := by
    rw [h.mem _ (by omega), ← Nat.add_assoc, l.csr.2 u k hk]
  wram_exec * [successor, h.dfs.hedge, hi, hr]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), rfl⟩

open Bernoulli

private abbrev SearchState (n : ℕ) := Cslib.Algorithms.Lean.DFS.State (Fin n)

-- A continuation starts at the stack test. Each pending slot pays for a trial and
-- the local control flow. New rows pay for their own tests, scans and final pops.
private structure Return (l : Layout w incoming) (b : ℕ) (st : List ℕ)
    (Z required : Finset (Fin n)) (pending extra : ℕ)
    (t : SearchState n) (out : State 28) (time : ℕ) : Prop where
  atTest : out.pc = b + 18
  inv : SearchInv l t.visited st out.data
  grows : required ⊆ t.visited
  lower : pending + rrCost incoming t.visited ≤ rrCost incoming Z + time
  upper : time + 64 * rrCost incoming Z ≤ 64 * rrCost incoming t.visited + 16 * pending + extra

variable {lay : Layout w incoming}
  {depth : ℕ} {s : SearchState n}

-- `depth` is the remaining recursion depth of `rrVisit`. Its initial value is n.
private def Visits (IC : IndependentCascadeModel G) (lay : Layout w incoming)
    (p : Bernoulli.Code .standard 28) (b depth : ℕ) : Prop :=
  ∀ (v : Fin n) (s : SearchState n) (st : List ℕ) (x : Data 28),
    n ≤ s.visited.card + depth → SearchInv lay s.visited st x → x.regs vReg = v.val →
    Simulates (rrBias IC (rrRow incoming)) w p ⟨b + 1, x⟩
      (evalWith (spec := fun _ : Fin n × Fin n => Bool) IC.edgeTrial (rrVisit incoming depth v s))
      (Return lay b st s.visited (insert v s.visited) 0 3)

private theorem visit_seen (u : Fin n) (hu : u ∈ s.visited) (depth : ℕ) :
    rrVisit incoming depth u s = pure s := by
  cases depth <;> simp [rrVisit, hu]

private theorem trial_spec (hp : Segments p b) (htag : b + 26 ∈ p.tagged)
    (ih : Visits IC lay p b depth) (u : Fin n) (hu : u ∈ s.visited)
    (hDepth : n ≤ s.visited.card + depth) (h : SearchInv lay s.visited st x)
    (hi : i < (rrRow incoming u).length)
    (hj : x.regs jReg = csrOffset (rrRow incoming) u.val + i) :
    Simulates (rrBias IC (rrRow incoming)) w p ⟨b + 26, x⟩
      ((IC.edgeTrial ((rrRow incoming u)[i], u)).bind fun a =>
        evalWith (spec := fun _ : Fin n × Fin n => Bool) IC.edgeTrial
          (rrVisit incoming depth (if a then (rrRow incoming u)[i] else u) s))
      (Return lay b st s.visited s.visited 0 8) := by
  have hw := lay.width
  have he := lay.edges
  have hf := lay.flags
  have hs := lay.output
  have ht := csrOffset_add_lt (rrRow incoming) u hi
  have hw' : 0 < w := hw.lt_of_pow_le (k := 0) (by omega)
  have hfit : Fits w (x.regs jReg) := by fits
  have hd := eval_trial (rrBias IC (rrRow incoming)) (p := p) (s := ⟨b + 26, x⟩)
    hp.trial htag hw' hfit
  have hslot : rrBias IC (rrRow incoming) (x.regs jReg) =
      IC.edgeBias (rrRow incoming u)[i] u := by
    rw [hj]
    exact Subtype.ext (rrBias_slot IC _ u i hi)
  simp only [hslot] at hd
  refine Simulates.instr (next := fun a : Bool => ⟨b + 27, x.set jEndReg a.toNat⟩) hd ?_
  intro a
  apply Simulates.branch hp.failed
  have h' : SearchInv lay s.visited st (x.set jEndReg a.toNat) :=
    h.temp rfl (by intro r hr; regs_lt)
  simp only [Cond.Holds, Data.set_regs]
  update_simp
  rw [h.dfs.czero]
  cases a with
  | false =>
    simp only [Bool.toNat_false, ↓reduceIte, Bool.false_eq_true, visit_seen u hu, evalWith_pure]
    exact .done ⟨rfl, h', Finset.Subset.refl _, by omega, by omega⟩
  | true =>
    simp only [Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte]
    obtain ⟨y, hy, hy', hv⟩ := successor_spec h' u hi (by wram_simp [hj])
    refine Simulates.block hp.load hy fun m hm => ?_
    apply Simulates.jump hp.visit
    refine (ih _ _ _ _ hDepth hy' hv).mono ?_
    rintro t o time ⟨pc, inv, grows, lo, up⟩
    exact ⟨pc, inv, (Finset.subset_insert _ _).trans grows, by omega, by omega⟩

private theorem row_spec (hp : Segments p b) (htag : b + 26 ∈ p.tagged)
    (ih : Visits IC lay p b depth) (u : Fin n) (es : List (Fin n))
    (hu : u ∈ s.visited) (hDepth : n ≤ s.visited.card + depth)
    (he : (rrRow incoming u).drop i = es) (hlen : i + es.length = (rrRow incoming u).length)
    (h : SearchInv lay s.visited
      (st ++ [csrOffset (rrRow incoming) u.val + i,
        csrOffset (rrRow incoming) u.val + (rrRow incoming u).length]) x) :
    Simulates (rrBias IC (rrRow incoming)) w p ⟨b + 18, x⟩
      (evalWith (spec := fun _ : Fin n × Fin n => Bool) IC.edgeTrial
        (es.foldlM (rrScanStep (rrVisit incoming depth) u) s))
      (Return lay b st s.visited s.visited es.length 8) := by
  induction es generalizing i s x
  all_goals
    apply Simulates.branch hp.done
    have hne : x.regs pReg ≠ x.regs stkB := by
      rw [h.ptr, h.dfs.hstk, List.length_append]
      simp
    simp only [Cond.Holds, hne, ↓reduceIte]
    obtain ⟨y, hy, hy', ha, hcur, hend⟩ := top_spec h
    refine Simulates.block hp.top hy fun m hm => ?_
    apply Simulates.branch hp.exhausted
    simp only [Cond.Holds, hcur, hend, Nat.add_right_inj]
  case nil =>
    simp only [List.length_nil, Nat.add_zero] at hlen
    simp only [hlen, ↓reduceIte, List.foldlM_nil, evalWith_pure]
    obtain ⟨z, hz, hz'⟩ := pop_spec hy' ha
    refine Simulates.block hp.leave hz fun r hr => ?_
    apply Simulates.jump hp.restart
    refine .done ⟨rfl, hz', Finset.Subset.refl _, ?_, ?_⟩ <;>
      simp only [List.length_nil] <;> omega
  case cons v es il =>
    rw [List.length_cons] at hlen
    have hi : i < (rrRow incoming u).length := by omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [hi.ne, ↓reduceIte, List.foldlM_cons, rrScanStep, evalWith_bind, evalWith_query]
    obtain ⟨z, hz, hz', hj⟩ := advance_spec hy' ha hcur
      (csrOffset_add_lt (rrRow incoming) u hi)
    refine Simulates.block hp.save hz fun r hr => ?_
    refine (trial_spec IC hp htag ih u hu hDepth hz' hi hj).bind ?_
    rintro t ⟨pc, data⟩ time ⟨hpc, inv, grows, lo, up⟩
    change pc = b + 18 at hpc
    subst pc
    have hcard := Finset.card_le_card grows
    have tail := il (i := i + 1) (s := t) (x := data) (grows hu) (by omega) he
      (by omega) inv
    refine tail.mono ?_
    rintro a o q ⟨hpc, hinv, hg, hl, hu'⟩
    refine ⟨hpc, hinv, grows.trans hg, ?_, ?_⟩ <;> rw [List.length_cons] <;> omega

private theorem visits (hp : Segments p b) (htag : b + 26 ∈ p.tagged) (depth : ℕ) :
    Visits IC lay p b depth := by
  induction depth
  all_goals
    intro v s st x hDepth hx hv
    obtain ⟨y, hy, hy', hv', ha, hseen⟩ := test_spec hx v hv
    refine Simulates.block hp.test hy fun m hm => ?_
    apply Simulates.branch hp.seen
    by_cases hs : v ∈ s.visited
    · simp only [Cond.Holds, hseen, hs, decide_true, Bool.toNat_true, hy'.dfs.cone,
        ↓reduceIte, visit_seen v hs, evalWith_pure, Finset.insert_eq_of_mem hs]
      exact .done ⟨rfl, hy', Finset.Subset.refl _, by omega, by omega⟩
    have hsize : (insert v s.visited).card ≤ n := by
      simpa using Finset.card_le_univ (insert v s.visited)
    have hcard := Finset.card_insert_of_notMem hs
  · omega
  · rename_i depth ih
    simp only [Cond.Holds, hseen, hs, decide_false, Bool.toNat_false, hy'.dfs.cone,
      Nat.zero_ne_one, ↓reduceIte, rrVisit, evalWith_bind, evalWith_pure]
    obtain ⟨z, hz, hz'⟩ := discover_spec hy' v hs hv' ha
    refine Simulates.block hp.enter hz fun r hr => ?_
    have row := row_spec IC hp htag ih v (rrRow incoming v)
      (s := ⟨insert v s.visited, s.finished⟩) (i := 0) (st := st) (x := z)
      (Finset.mem_insert_self _ _) (by change n ≤ (insert v s.visited).card + depth; omega)
      (List.drop_zero) (Nat.zero_add _) hz'
    refine row.bind ?_
    rintro t o time ⟨pc, inv, grows, lo, up⟩
    have hd := grow_cost (incoming := incoming) hs
    have hp : 1 ≤ (rrRow incoming v).length := by
      simpa [rrCost] using card_le_rrCost incoming {v}
    change (rrRow incoming v).length + rrCost incoming t.visited ≤
      rrCost incoming (insert v s.visited) + time at lo
    change time + 64 * rrCost incoming (insert v s.visited) ≤ _ at up
    refine .done ⟨pc, inv, grows, ?_, ?_⟩ <;> dsimp only <;> omega

public section

/-- Sample one RR set by a uniform root draw and online reverse DFS. The actual
instruction count lies between the number of inspected slots and 64 times that
number plus five. The list stored at `fin` enumerates the RR set without duplicates.
No initialization of the discovery array or the stack is required. -/
theorem rrSearch_spec [Nonempty (Fin n)] (hp : p.program.Contains b (rrSearch b))
    (hroot : b ∉ p.tagged) (htag : b + 26 ∈ p.tagged)
    (off edge vis fin stk : ℕ)
    (ho : off + n + 1 ≤ vis) (he : edge + csrOffset (rrRow incoming) n ≤ vis)
    (hf : vis + n ≤ fin) (hs : fin + n ≤ stk)
    (hw : Fits w (stk + 2 * n + x.regs iReg + rrCost incoming Finset.univ + 2))
    (hr : DfsRegs off edge vis fin stk x) (hc : CSRAt (rrRow incoming) off edge x.mem)
    (hv : VisAt (∅ : Finset (Fin n)) vis x.mem)
    (hn : x.regs oldFinReg + 1 = n) (hcnt : x.regs finCnt = 0) (hptr : x.regs pReg = stk) :
    Simulates (rrBias IC (rrRow incoming)) w p ⟨b, x⟩ (evalWith IC.rrHandler (rrDraw incoming))
      fun Z o time => o.pc = b + 33 ∧ Z.Nonempty ∧
        rrCost incoming Z ≤ time ∧ time ≤ 64 * rrCost incoming Z + 5 ∧
        VisAt Z vis o.data.mem ∧ o.data.regs finCnt = Z.card ∧ o.data.regs pReg = stk ∧
        o.data.regs iReg = x.regs iReg + rrCost incoming Z ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg →
          o.data.regs r = x.regs r) ∧
        (∀ a, a < vis ∨ stk + 2 * n ≤ a → o.data.mem a = x.mem a) ∧
        ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
          ∀ i (hi : i < L.length), o.data.mem (fin + i) = L[i].val := by
  let lay : Layout w incoming :=
    ⟨off, edge, vis, fin, stk, x, ho, he, hf, hs, hw, hr, hc⟩
  have start : SearchInv lay ∅ [] x := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, hv, hcnt, ?_, ⟨[], by simp⟩, le_rfl, hptr, ?_⟩
    · simp [lay, rrCost]
    · simp
  have seg := segments hp
  have hfit : Fits w (x.regs oldFinReg) := by fits
  have unif : Bernoulli.eval (rrBias IC (rrRow incoming)) w p 1 ⟨b, x⟩ =
      (Probability.PMF.uniformOfFintype (Fin n)).map fun v =>
        RandCfg.running ⟨b + 1, x.set vReg v.val⟩ := by
    rw [eval_uniform _ (s := ⟨b, x⟩) seg.root hroot hfit]
    relabel_uniform (finCongr hn)
  simp only [rrDraw, IndependentCascadeModel.rrHandler, evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_uniform,
    evalWith_sumHandler_liftRight, evalWith_pure, Fintype.card_fin]
  refine Simulates.instr (next := fun v : Fin n => ⟨b + 1, x.set vReg v.val⟩) unif ?_
  intro v
  have visit := visits IC (lay := lay) seg htag n v ⟨∅, []⟩ [] (x.set vReg v.val)
    (by simp) (start.temp rfl (by intro r hr; regs_lt)) (by wram_simp)
  refine visit.bind ?_
  rintro t ⟨pc, data⟩ time ⟨hpc, inv, grows, lo, up⟩
  change pc = b + 18 at hpc
  subst pc
  have htop : data.regs pReg = stk := inv.ptr
  have hb : data.regs stkB = stk := inv.dfs.hstk
  apply Simulates.branch seg.done
  simp only [Cond.Holds, htop, hb, ↓reduceIte]
  simp only [Finset.insert_empty, Finset.singleton_subset_iff] at grows
  have hc0 : rrCost incoming ∅ = 0 := by simp [rrCost]
  simp only [hc0] at lo up
  exact .done ⟨rfl, ⟨v, grows⟩, by omega, by omega, inv.seen, inv.count, htop, inv.cost,
    inv.regs, inv.mem, inv.vertices⟩

end

end Cslib.Algorithms.WordRAM.DFS
