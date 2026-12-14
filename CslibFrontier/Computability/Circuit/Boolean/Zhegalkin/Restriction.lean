/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.Communication.ParityDecisionTree
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Decomposition
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Preserving a second computation under parity queries

Follow two restrictions of one circuit. On one slice the output still depends on the queried
bits. On the other it is independent of them and must compute a function of the remaining bits.
A gate whose operand contains a nonempty parity can pay for a query. The pivot bit must be
flipped by a *signal* on the second slice, since earlier gates may depend on the remaining bits.

This original argument works directly with program traces, so sharing is unrestricted.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.add_parityDecisionTree_le_of_restriction`: if fixing the
  switch block to `off` leaves `g y`, then `multiplicativeComplexity` of `f` is at least that of
  `g` plus the parity decision tree complexity of any slice of the first block.
* `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity_and_xor`: XOR with a disjoint
  conjunction of `r + 1` bits adds exactly `r` to `multiplicativeComplexity`.
-/

open Cslib.Communication

namespace Cslib.Circuits.Boolean.Zhegalkin

variable {n m r l : ℕ}

private abbrev Sources (m : ℕ) := Set (BooleanFunction m)

private def Free (s : Sources m) (f : BooleanFunction m) : Prop :=
  ∃ a, CostSynthesis interpretation andCost s {f} a 0

private theorem free_const (b : Bool) : Free (inputs m) (fun _ => b) := by
  refine ⟨2, (synth_consts m).mono Set.Subset.rfl ?_ le_rfl le_rfl⟩
  cases b
  · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
  · exact Set.singleton_subset_iff.mpr (Or.inr rfl)

private theorem Free.add {s : Sources m} {f g : BooleanFunction m}
    (hf : Free s f) (hg : Free s g) : Free s (fun y => f y ^^ g y) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, (ha.union hb).trans (add_two_of_mem (addOp := Op.xor) (G := Bool)
    rfl (fun _ => rfl) rfl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))⟩

private theorem Free.mono {s t : Sources m} {f : BooleanFunction m}
    (hf : Free s f) (hst : s ⊆ t) : Free t f := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, ha.mono hst Set.Subset.rfl le_rfl le_rfl⟩

-- The distinguished slice is indexed by none. The other slices keep y symbolic.
private abbrev Slice (m : ℕ) := Option (BitString m)

private def Paired (s : Sources m) (f : Slice m → BooleanFunction r) : Prop :=
  ∃ (S : Finset (Fin r)) (a : Slice m → Bool), Free s (fun y => a (some y)) ∧
    ∀ z x, f z x = (a z ^^ parityOn S x)

private theorem Paired.add {s : Sources m} {f g : Slice m → BooleanFunction r}
    (hf : Paired s f) (hg : Paired s g) : Paired s (fun z x => f z x ^^ g z x) := by
  obtain ⟨S, a, ha, hf⟩ := hf
  obtain ⟨T, b, hb, hg⟩ := hg
  refine ⟨symmDiff S T, fun z => a z ^^ b z, ha.add hb, fun z x => ?_⟩
  simp only [hf, hg, parityOn_symmDiff]
  simp only [← Bool.add_eq_xor]
  ac_rfl

private def pivot (i : Fin r) (f : Slice m → BooleanFunction r) (b : Bool)
    (z : Slice m) (x : BitString r) : BitString r :=
  if f z x = b then x else Function.update x i (!x i)

private theorem Paired.pivot {s : Sources m} {f g : Slice m → BooleanFunction r}
    (hf : Paired s f) (hg : Paired s g) (i : Fin r) (b : Bool)
    (hb : Free s (fun _ => b)) :
    Paired s (fun z x => g z (Zhegalkin.pivot i f b z x)) := by
  obtain ⟨T, c, hc, he⟩ := hg
  have hbase : Paired s (fun z x => c z ^^ parityOn T x) := ⟨T, c, hc, fun _ _ => rfl⟩
  have hconst : Paired s (fun (_ : Slice m) (_ : BitString r) => b) :=
    ⟨∅, fun _ => b, hb, by simp⟩
  by_cases hi : i ∈ T
  · convert hbase.add (hf.add hconst) using 1
    funext z x
    rw [he]
    unfold Zhegalkin.pivot
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [parityOn_update_not hi]
      revert h
      generalize f z x = d, c z = v, parityOn T x = w
      exact (by decide : ∀ d v w b : Bool, d ≠ b → (v ^^ !w) = (v ^^ w ^^ (d ^^ b))) d v w b
  · convert hbase using 1
    funext z x
    rw [he]
    unfold Zhegalkin.pivot
    split
    · rfl
    · rw [parityOn_update_of_notMem hi]

private def Solves (g : BooleanFunction m) (h : BooleanFunction r)
    (D : Set (BitString r)) (k : ℕ) : Prop :=
  ∃ t : ParityDecisionTree (Fin r) Bool, (∀ x ∈ D, t.eval x = h x) ∧
    multiplicativeComplexity (single g) + t.depth ≤ k

private structure State (F : BooleanFunction n) (g : BooleanFunction m) (h : BooleanFunction r)
    (p : Program signature n l) where
  D : Set (BitString r)
  input : Slice m → BitString r → BitString n
  fixed : ∀ y x, F (input (some y) x) = g y
  active : ∀ x ∈ D, F (input none x) = h x
  s : Sources m
  paid : ℕ
  built : ∃ a, CostSynthesis interpretation andCost (inputs m) s a paid
  const : ∀ b, Free s (fun _ => b)
  wire : ∀ w, Paired s (fun z x => p.trace interpretation (input z x) w)

variable {F : BooleanFunction n} {g : BooleanFunction m} {h : BooleanFunction r}
    {p : Program signature n l} {k : ℕ}

private abbrev Continue (F : BooleanFunction n) (g : BooleanFunction m) (h : BooleanFunction r)
    (p : Program signature n l) (k : ℕ) :=
  ∀ st : State F g h p, Solves g h st.D (st.paid + k)

private theorem query (st : State F g h p)
    (u v : Wire n l) (S : Finset (Fin r)) (a : Slice m → Bool)
    (he : ∀ z x, p.trace interpretation (st.input z x) u = (a z ^^ parityOn S x))
    (hs : S.Nonempty)
    (next : ∀ (D : Set (BitString r)) (input : Slice m → BitString r → BitString n),
      (∀ y x, F (input (some y) x) = g y) →
      (∀ x ∈ D, F (input none x) = h x) →
      (∀ w, Paired st.s (fun z x => p.trace interpretation (input z x) w)) →
      Paired st.s (fun z x => p.trace interpretation (input z x) u &&
        p.trace interpretation (input z x) v) → Solves g h D (st.paid + k)) :
    Solves g h st.D (st.paid + (1 + k)) := by
  obtain ⟨i, hi⟩ := hs
  let f := fun z x => p.trace interpretation (st.input z x) u
  have branch (q : Bool) : Solves g h {x ∈ st.D | parityOn S x = q} (st.paid + k) := by
    let b := a none ^^ q
    let A := fun z x => st.input z (pivot i f b z x)
    have hw (w) : Paired st.s (fun z x => p.trace interpretation (A z x) w) :=
      (st.wire u).pivot (st.wire w) i b (st.const b)
    apply next _ A (fun y x => st.fixed y _) _ hw
    · have hu (z x) : p.trace interpretation (A z x) u = b := by
        change f z (pivot i f b z x) = b
        unfold pivot
        split
        · assumption
        · rename_i hn
          unfold f at *
          rw [he, parityOn_update_not hi]
          rw [he] at hn
          revert hn
          generalize a z = c, parityOn S x = d
          generalize b = e
          decide +revert
      simp only [hu]
      cases b
      · exact ⟨∅, fun _ => false, st.const false, by simp⟩
      · simpa only [Bool.true_and] using hw v
    · rintro x ⟨hx, hq⟩
      have hf : f none x = b := by rw [show f none x = _ from he none x, hq]
      simpa only [A, pivot, hf, ↓reduceIte] using st.active x hx
  obtain ⟨t, ht, dt⟩ := branch false
  obtain ⟨u', hu', du⟩ := branch true
  refine ⟨.node S t u', fun x hx => ?_, ?_⟩
  · rw [ParityDecisionTree.eval]
    split
    · exact hu' x ⟨hx, by assumption⟩
    · exact ht x ⟨hx, by simpa using ‹¬parityOn S x = true›⟩
  · rw [ParityDecisionTree.depth]
    omega

private theorem step (st : State F g h p) (line : Line signature n l)
    (next : Continue F g h (p.gate line) k) :
    Solves g h st.D (st.paid + (andCost line.op + k)) := by
  have extend (D : Set (BitString r)) (A : Slice m → BitString r → BitString n)
      (fixed : ∀ y x, F (A (some y) x) = g y)
      (active : ∀ x ∈ D, F (A none x) = h x)
      (wire : ∀ w, Paired st.s (fun z x => p.trace interpretation (A z x) w))
      (last : Paired st.s (fun z x => interpretation line.op (fun j =>
        p.trace interpretation (A z x) (line.wires j)))) :
      Solves g h D (st.paid + k) := by
    refine next ⟨D, A, fixed, active, st.s, st.paid, st.built, st.const, ?_⟩
    intro w
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simpa only [Program.trace_gate_last] using last
    · simpa only [Program.trace_gate_castSucc] using wire w'
  obtain ⟨op, w⟩ := line
  cases op with
  | one =>
    rw [show andCost (Line.op (⟨Op.one, w⟩ : Line signature n l)) = 0 from rfl, zero_add]
    exact extend _ _ st.fixed st.active st.wire ⟨∅, fun _ => true, st.const true, by simp⟩
  | xor =>
    rw [show andCost (Line.op (⟨Op.xor, w⟩ : Line signature n l)) = 0 from rfl, zero_add]
    exact extend _ _ st.fixed st.active st.wire ((st.wire (w 0)).add (st.wire (w 1)))
  | and =>
    obtain ⟨S, a, ha, ea⟩ := st.wire (w 0)
    obtain ⟨T, b, hb, eb⟩ := st.wire (w 1)
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rcases T.eq_empty_or_nonempty with rfl | ht
      · let c := fun y => a (some y) && b (some y)
        obtain ⟨a₁, h₁⟩ := ha
        obtain ⟨a₂, h₂⟩ := hb
        obtain ⟨_, h₀⟩ := st.built
        have hc : CostSynthesis interpretation andCost st.s {c} (a₁ + a₂ + 1) 1 :=
          (h₁.union h₂).trans (CostSynthesis.gate (I := interpretation) (w := andCost) Op.and
            (fun i => if i.val = 0 then fun y => a (some y) else fun y => b (some y))
            (fun i => by
              split
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)))
        have build := h₀.comp (hc.mono Set.subset_union_right Set.Subset.rfl le_rfl le_rfl)
        change Solves _ _ _ (st.paid + (1 + k))
        rw [← Nat.add_assoc]
        refine next ⟨_, _, st.fixed, st.active, _, _, ⟨_, build⟩,
          fun d => (st.const d).mono Set.subset_union_left, ?_⟩
        intro v
        refine Wire.lastCases ?_ (fun v' => ?_) v
        · refine ⟨∅, fun z => a z && b z, ⟨0, CostSynthesis.of_mem (Or.inr rfl)⟩, ?_⟩
          intro z x
          simp only [Program.trace_gate_last, interpretation_and, ea, eb, parityOn_empty,
            Bool.xor_false]
        · obtain ⟨U, d, hd, ed⟩ := st.wire v'
          exact ⟨U, d, hd.mono Set.subset_union_left, fun z x => by
            simp only [Program.trace_gate_castSucc, ed]⟩
      · apply query st (w 1) (w 0) T b eb ht
        intro D A hf hg hw hp
        apply extend D A hf hg hw
        simpa only [interpretation_and, Bool.and_comm] using hp
    · exact query st (w 0) (w 1) S a ea hs extend

private theorem simulate (A : Slice m → BitString r → BitString n)
    (fixed : ∀ y x, F (A (some y) x) = g y) (active : ∀ x, F (A none x) = h x)
    (wire : ∀ i, Paired (inputs m) (fun z x => A z x i))
    (next : Continue F g h p k) : Solves g h Set.univ (p.cost andCost + k) := by
  induction p generalizing k with
  | empty =>
    refine next ⟨Set.univ, A, fixed, fun x _ => active x, inputs m, 0,
      ⟨0, CostSynthesis.of_subset Set.Subset.rfl⟩, free_const, ?_⟩
    rintro (i | j)
    · exact wire i
    · exact j.elim0
  | gate p line ih =>
    rw [Program.cost_gate, Nat.add_assoc]
    exact ih (fun st => step st line next)

/-- If fixing the switch block to `off` leaves just `g y`, then the AND count also pays for
the parity decision tree on the first block at any fixed setting of the other two blocks. -/
public theorem add_parityDecisionTree_le_of_restriction {q : ℕ}
    (f : BooleanFunction (r + (q + m))) (g : BooleanFunction m)
    (off on' : BitString q) (y₀ : BitString m)
    (hoff : ∀ x y, f (Fin.append x (Fin.append off y)) = g y) :
    multiplicativeComplexity (single g) +
      ParityDecisionTree.complexity (fun x : BitString r => f (Fin.append x (Fin.append on' y₀))) ≤
    multiplicativeComplexity (single f) := by
  let A (z : Slice m) (x : BitString r) :=
    Fin.append x (Fin.append (if z.isSome then off else on') (z.getD y₀))
  have hw (i) : Paired (inputs m) (fun z x => A z x i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact ⟨{j}, fun _ => false, free_const false, by simp [A]⟩
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) j
      · exact ⟨∅, fun z => if z.isSome then off u else on' u, free_const (off u), by
          intro z x
          cases z <;> simp [A]⟩
      · exact ⟨∅, fun z => z.getD y₀ u, ⟨0, CostSynthesis.of_mem ⟨u, rfl⟩⟩, by simp [A]⟩
  obtain ⟨c, he, hcost⟩ := exists_computes_cost_eq_multiplicativeComplexity (single f)
  let b := fun x : BitString r => f (A none x)
  suffices Cont : Continue f g b c.program 0 by
    obtain ⟨t, ht, dt⟩ := simulate A (fun y x => hoff x y) (fun _ => rfl) hw Cont
    rw [Nat.add_zero, hcost] at dt
    exact (Nat.add_le_add_left (ParityDecisionTree.complexity_le_of_computes
      (f := b) (t := t) (fun x => ht x trivial)) _).trans dt
  intro st
  obtain ⟨S, a, ⟨u, hu⟩, eq⟩ := st.wire (c.outputs 0)
  have ef (z x) : f (st.input z x) = (a z ^^ parityOn S x) :=
    (congrFun (he _) 0).symm.trans (eq z x)
  have hf (y x) := (st.fixed y x).symm.trans (ef (some y) x)
  have hz : parityOn S 0 = false := map_zero (parityOnAddMonoidHom S)
  have hg (y) : g y = a (some y) := by simpa only [hz, Bool.xor_false] using hf y 0
  have hp (x) : parityOn S x = false := by
    have hh := hf 0 x
    rw [hg] at hh
    revert hh
    generalize a (some 0) = c, parityOn S x = d
    decide +revert
  refine ⟨.leaf (a none), fun x hx => ?_, ?_⟩
  · simpa only [ParityDecisionTree.eval, hp, Bool.xor_false] using
      ((ef none x).symm.trans (st.active x hx))
  · obtain ⟨_, hs⟩ := st.built
    obtain ⟨d, hd, _, hle⟩ := (hs.trans (hu.mono Set.subset_union_right Set.Subset.rfl
      le_rfl le_rfl)).exists_circuit
    have hcomp : d.Computes interpretation (single g) := by rw [funext hg]; exact hd
    simpa only [ParityDecisionTree.depth, Nat.add_zero] using
      (multiplicativeComplexity_le_of_computes d hcomp).trans hle


-- The masks seen on the path of a single point suffice to recognize that point
-- whenever it is alone in its output fiber.
private theorem pathMasks (t : ParityDecisionTree (Fin r) Bool) (x : BitString r) :
    ∃ S : Finset (Finset (Fin r)), S.card ≤ t.depth ∧
      ∀ y, (∀ T ∈ S, parityOn T y = parityOn T x) → t.eval y = t.eval x := by
  induction t with
  | leaf => exact ⟨∅, le_rfl, fun _ _ => rfl⟩
  | node T u v hu hv =>
    let w := if parityOn T x then v else u
    have hw : ∃ S : Finset (Finset (Fin r)), S.card ≤ w.depth ∧
        ∀ y, (∀ U ∈ S, parityOn U y = parityOn U x) → w.eval y = w.eval x := by
      unfold w
      split <;> assumption
    obtain ⟨S, hs, he⟩ := hw
    refine ⟨insert T S, ?_, fun y hy => ?_⟩
    · have hc := Finset.card_insert_le T S
      rw [ParityDecisionTree.depth]
      unfold w at hs
      split at hs <;> omega
    · have eq := he y fun U hU => hy U (Finset.mem_insert_of_mem hU)
      rw [ParityDecisionTree.eval, ParityDecisionTree.eval, hy T (Finset.mem_insert_self _ _)]
      unfold w at eq
      split <;> rename_i hq <;> simpa [hq] using eq

private theorem le_parityDepth_of_unique {f : BooleanFunction r} (x : BitString r)
    (h : ∀ y, f y = f x → y = x) : r ≤ ParityDecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := ParityDecisionTree.exists_computes_complexity f
  obtain ⟨S, hs, he⟩ := pathMasks t x
  have hinj : Function.Injective (fun y : BitString r => fun T : S => parityOn T.val y) := by
    intro y z hyz
    have eq : x + y + z = x := by
      apply h
      rw [← ht, ← ht]
      apply he
      intro T hT
      have e : parityOn T y = parityOn T z := congrFun hyz ⟨T, hT⟩
      rw [parityOn_add, parityOn_add, e]
      simp
    rw [add_assoc] at eq
    have hy := add_left_cancel (eq.trans (add_zero x).symm)
    funext i
    have e : (y i ^^ z i) = false := congrFun hy i
    simpa using e
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two |>.mp hc).trans (hs.trans hd)

private theorem and_chain (S : Finset (Fin n)) (j : Fin n) :
    ∃ c : Circuit signature n 1, c.Computes interpretation
      (single fun x => if ∀ i ∈ S, x i = true then x j else false) ∧
      c.program.cost andCost ≤ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Circuit.wiring signature (fun _ => j), fun x => by
      funext u
      simp [single], le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨c, hc, hle⟩ := ih
    let d := Circuit.wiring signature (fun _ : Fin 1 => i)
    refine ⟨(Circuit.oneGate (σ := signature) Op.and id).comp (c.append d), ?_, ?_⟩
    · intro x
      rw [Circuit.eval_comp, Circuit.eval_append, hc, Circuit.eval_wiring]
      funext u
      change ((if ∀ a ∈ S, x a = true then x j else false) && x i) = _
      simp only [single, Finset.forall_mem_insert]
      split_ifs <;> simp_all
    · rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate,
        Circuit.cost_program_append, Circuit.cost_program_wiring, Finset.card_insert_of_notMem hi]
      exact Nat.add_le_add_right (by simpa using hle) _

/-- XOR with a disjoint conjunction of `r + 1` bits costs exactly `r` extra ANDs.
The switch bit is the last conjunct. The case `r = 0` adds a free input XOR. -/
public theorem multiplicativeComplexity_and_xor (r : ℕ) (g : BooleanFunction m) :
    multiplicativeComplexity (single fun u : BitString (r + (1 + m)) =>
      (if ∀ i : Fin r, u (Fin.castAdd (1 + m) i) = true then u (Fin.natAdd r 0) else false) ^^
        g (fun i => u (Fin.natAdd r (Fin.natAdd 1 i)))) =
      multiplicativeComplexity (single g) + r := by
  let f : BooleanFunction (r + (1 + m)) := fun u =>
    (if ∀ i : Fin r, u (Fin.castAdd (1 + m) i) = true then u (Fin.natAdd r 0) else false) ^^
      g (fun i => u (Fin.natAdd r (Fin.natAdd 1 i)))
  change multiplicativeComplexity (single f) = _
  have eval (x : BitString r) (b : BitString 1) (y : BitString m) :
      f (Fin.append x (Fin.append b y)) =
        ((if ∀ i, x i = true then b 0 else false) ^^ g y) := by
    simp [f, show (0 : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) from rfl]
  apply le_antisymm
  · let S := Finset.univ.image (Fin.castAdd (1 + m) : Fin r → _)
    obtain ⟨c, hc, hcost⟩ := and_chain S (Fin.natAdd r 0)
    obtain ⟨d, hd, hdc⟩ := exists_computes_cost_eq_multiplicativeComplexity (single g)
    let w := Circuit.wiring signature (fun i : Fin m => Fin.natAdd r (Fin.natAdd 1 i))
    let e := (Circuit.oneGate (σ := signature) Op.xor id).comp (c.append (d.comp w))
    have he : e.Computes interpretation (single f) := by
      intro x
      unfold e w
      rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring, hc, hd]
      funext u
      change ((if ∀ i ∈ S, x i = true then x (Fin.natAdd r 0) else false) ^^
        g (fun i => x (Fin.natAdd r (Fin.natAdd 1 i)))) = f x
      simp [f, S]
    apply (multiplicativeComplexity_le_of_computes e he).trans
    unfold e w
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Circuit.cost_program_oneGate, hdc, andCost_xor]
    have hs : S.card ≤ r := Finset.card_image_le.trans (by simp)
    omega
  · have h₀ := add_parityDecisionTree_le_of_restriction (r := r) (q := 1)
      f g (fun _ => false) (fun _ => true) 0 (fun x y => by rw [eval]; simp)
    refine le_trans (Nat.add_le_add_left (le_parityDepth_of_unique (fun _ => true) ?_) _) h₀
    intro y hy
    simp only [eval] at hy
    by_cases h : ∀ i, y i = true
    · exact funext h
    · simp [h] at hy

end Cslib.Circuits.Boolean.Zhegalkin
