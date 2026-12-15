/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
public import CslibFrontier.Computability.WordRAM.Trace.PairSweepSemantics
import Mathlib.Tactic.FinCases

/-!
# Terminal ports of the ordered fan-out sweep

Each original wire starts at its own third port. Serving a consumer links the current
third port to a fresh junction and leaves the junction's third port for the next consumer.
The residual upstream table therefore enumerates precisely the unmatched third ports.

## Main definitions

* `terminalFanoutPorts` selects a terminal port per wire. `packedTerminalFanoutPorts`
  places the same ports in the physical layout.

## Main results

* `unmatched_third_port_iff` identifies the surviving third ports of the raw sweep.
* `packed_unmatched_third_port_iff` characterizes the unmatched third ports after packing.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Jobs
open scoped Nat

private theorem upstream_prefix_lt (L : Layout) (m : ℕ → ℕ) (w k : ℕ)
    (hw : w < L.wireCount) :
    upstream L m w k < 3 * (L.wireCount + k) := by
  rcases upstream_last L m w k with ⟨he, _⟩ | ⟨z, hz, _, he, _⟩ <;> rw [he] <;> omega

private theorem upstream_injective_at (L : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.Injective (fun w : Fin L.wireCount => upstream L m w.val k) := by
  intro w v he
  change upstream L m w.val k = upstream L m v.val k at he
  have hw := w.isLt
  have hv := v.isLt
  apply Fin.ext
  rcases upstream_last L m w.val k with ⟨ha, _⟩ | ⟨i, hi, hwi, ha, _⟩ <;>
    rcases upstream_last L m v.val k with ⟨hb, _⟩ | ⟨j, hj, hvj, hb, _⟩ <;>
    rw [ha, hb] at he
  · omega
  · omega
  · omega
  · have hij : i = j := by omega
    subst j
    exact hwi.symm.trans hvj

private theorem unmatched_prefix (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (k v : ℕ) (hk : k ≤ L.count) (hv : v < L.wireCount + k) :
    (∀ i < k, upstream L m (m (L.useBase + 2 * i)) i ≠ 3 * v + 2) ↔
      ∃ w : Fin L.wireCount, upstream L m w.val k = 3 * v + 2 := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro _
      exact ⟨⟨v, by omega⟩, rfl⟩
    · intro _ i hi
      omega
  | succ k ih =>
    let w : Fin L.wireCount := ⟨m (L.useBase + 2 * k), h.wire k (by omega)⟩
    by_cases hnew : v = L.wireCount + k
    · subst v
      constructor
      · intro _
        exact ⟨w, ite_eq_left (rfl : m (L.useBase + 2 * k) = w.val)⟩
      · intro _ i hi he
        have hb := upstream_prefix_lt L m (m (L.useBase + 2 * i)) i (h.wire i (by omega))
        omega
    · have hprev : v < L.wireCount + k := by omega
      have hfresh : 3 * (L.wireCount + k) + 2 ≠ 3 * v + 2 := by omega
      constructor
      · intro hopen
        obtain ⟨z, hz⟩ := (ih v (by omega) hprev).mp fun i hi => hopen i (by omega)
        have hdiff : m (L.useBase + 2 * k) ≠ z.val := by
          intro he
          apply hopen k (by omega)
          rwa [he]
        refine ⟨z, ?_⟩
        simpa only [upstream, ite_eq_right hdiff] using hz
      · rintro ⟨z, hz⟩ i hi
        have hdiff : m (L.useBase + 2 * k) ≠ z.val := by
          intro he
          exact hfresh (by simpa only [upstream, ite_eq_left he] using hz)
        have hp : upstream L m z.val k = 3 * v + 2 := by
          simpa only [upstream, ite_eq_right hdiff] using hz
        by_cases hlt : i < k
        · exact (ih v (by omega) hprev).mpr ⟨z, hp⟩ i hlt
        · have hei : i = k := by omega
          subst i
          intro he
          have hz' : w = z := upstream_injective_at L m k (he.trans hp.symm)
          exact hdiff (congrArg Fin.val hz')

/-- Read the distinct final upstream ports in their original wire order. -/
def terminalFanoutPorts (L : Layout) (m : ℕ → ℕ) :
    Fin L.wireCount ↪ Fin (3 * (L.wireCount + L.count)) where
  toFun w := ⟨upstream L m w.val L.count, upstream_prefix_lt L m w.val L.count w.isLt⟩
  inj' _ _ he := upstream_injective_at L m L.count (congrArg Fin.val he)

/-- The surviving port of each wire is the corresponding entry of the final upstream table. -/
theorem terminalFanoutPorts_val (L : Layout) (m : ℕ → ℕ) (w : Fin L.wireCount) :
    (terminalFanoutPorts L m w).val = upstream L m w.val L.count := by rfl

/-- A third port is unused by the physical pairs exactly when it survives in the terminal table. -/
theorem unmatched_third_port_iff (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (v : Fin (L.wireCount + L.count)) :
    (∀ p, (matchedPorts L m h p).val ≠ 3 * v.val + 2) ↔
      ∃ w : Fin L.wireCount, (terminalFanoutPorts L m w).val = 3 * v.val + 2 := by
  rw [show (∃ w : Fin L.wireCount, (terminalFanoutPorts L m w).val = 3 * v.val + 2) ↔
      ∃ w : Fin L.wireCount, upstream L m w.val L.count = 3 * v.val + 2 from Iff.rfl]
  rw [← unmatched_prefix L m h L.count v.val (Nat.le_refl _) v.isLt]
  constructor
  · intro hp i hi
    have ht := hp (⟨i, hi⟩, 0)
    rw [matchedPorts_val] at ht
    exact ht
  · rintro hu ⟨i, j⟩
    have hi := i.isLt
    rw [matchedPorts_val]
    fin_cases j
    · exact hu i.val hi
    · change 3 * (L.wireCount + i.val) ≠ 3 * v.val + 2
      omega
    · change 3 * (L.wireCount + i.val) + 1 ≠ 3 * v.val + 2
      omega
    · have ho := h.inputPort i.val hi
      change m (L.useBase + 2 * i.val + 1) ≠ 3 * v.val + 2
      omega

/-- The terminal third port carries its original wire's bit. This uses only the
emitted pair equations and the junction truth tables, including for unused wires. -/
theorem terminalFanoutPorts_bit (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (w : Fin L.wireCount) :
    bits (terminalFanoutPorts L m w).val = bits (3 * w.val + 2) :=
  junctions_copy L m bits hp hj w.val L.count (Nat.le_refl _)

/-- The terminal table's unmatched ports in the native checker rectangle's numbering. -/
@[expose]
def packedTerminalFanoutPorts (L : Layout) (m : ℕ → ℕ) (program : Desc) (n : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    Fin L.wireCount ↪ Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24)) × Fin n :=
  (terminalFanoutPorts L m).trans ((rawCoordinates (L.wireCount + L.count)).toEmbedding.trans
    (packedIncidenceSlot program n (L.wireCount + L.count) hn hh))

/-- The physical slots for dangling third ports are exactly the third-incidence slots
outside the actual pair tape's endpoint range. Each such slot has one original wire. -/
theorem packed_unmatched_third_port_iff (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (v : Fin (L.wireCount + L.count)) :
    packedIncidenceSlot program n _ hn hh (v, 2) ∉
      Set.range (matchedPackedPorts L m h program n hn hh) ↔
    ∃ w : Fin L.wireCount,
      packedTerminalFanoutPorts L m program n hn hh w =
        packedIncidenceSlot program n _ hn hh (v, 2) := by
  let place := packedIncidenceSlot program n (L.wireCount + L.count) hn hh
  let index := rawCoordinates (L.wireCount + L.count)
  let p := index.symm (v, 2)
  have hp : p.val = 3 * v.val + 2 := by
    have h := rawCoordinates_val (L.wireCount + L.count) p
    change 3 * (index p).1.val + (index p).2.val = p.val at h
    rw [show index p = (v, 2) from index.apply_symm_apply (v, 2)] at h
    exact h.symm
  have he (q : Fin (3 * (L.wireCount + L.count))) :
      place (index q) = place (v, 2) ↔ q.val = 3 * v.val + 2 := by
    rw [← hp]
    constructor
    · intro h
      apply congrArg Fin.val
      exact index.injective ((place.injective h).trans (index.apply_symm_apply _).symm)
    · intro h
      rw [Fin.ext h]
      exact congrArg place (index.apply_symm_apply _)
  exact (show (¬ ∃ p, place (index (matchedPorts L m h p)) = place (v, 2)) ↔
      ∃ w : Fin L.wireCount, place (index (terminalFanoutPorts L m w)) = place (v, 2) from by
    simp only [he, not_exists]
    exact unmatched_third_port_iff L m h v)

/-- Every terminal table entry occupies the third port of its last vertex. -/
theorem packedTerminalFanoutPorts_third (L : Layout) (m : ℕ → ℕ) (program : Desc)
    (n : ℕ) (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (w : Fin L.wireCount) :
    ∃ v : Fin (L.wireCount + L.count),
      packedTerminalFanoutPorts L m program n hn hh w =
        packedIncidenceSlot program n _ hn hh (v, 2) := by
  let a := terminalFanoutPorts L m w
  let q := rawCoordinates (L.wireCount + L.count) a
  have hval : 3 * q.1.val + q.2.val = a.val := rawCoordinates_val _ _
  have hmod : a.val % 3 = 2 := by
    rw [terminalFanoutPorts_val]
    exact (upstream_bound L m w.val L.count w.isLt le_rfl).2
  have hthird : q.2 = 2 := by
    apply Fin.ext
    have hj := q.2.isLt
    change q.2.val = 2
    omega
  refine ⟨q.1, ?_⟩
  change packedIncidenceSlot program n _ hn hh q =
    packedIncidenceSlot program n _ hn hh (q.1, 2)
  rw [← hthird]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

end
