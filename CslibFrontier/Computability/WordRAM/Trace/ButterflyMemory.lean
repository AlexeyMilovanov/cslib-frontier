/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNeighbors
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit

/-!
# Chronological memory replay on the closed butterfly

Each row enters with an address/time key, its operation, its word and the initial
word at its address. Terminal buckets check the sorted reads locally, using the
physical predecessor copy at the first row of each noninitial bucket.

## Main definitions

* `nearby` reads a predecessor within a bucket or across its boundary.
* `bucket` checks local memory consistency. `network` contracts the butterfly.

## Main results

* `nearby_row` identifies the global predecessor. `sort_keyed` relates keys to time.
* `contraction_replay` identifies the contracted value with chronological replay.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory

open Layers Probe BitonicSort Circuits Circuits.Boolean BitString

variable {h low : ℕ}

/-- A row's predecessor in chronological array order. -/
@[expose] def before {n : ℕ} {α : Type*} (v : Fin n → α) (i : Fin n) : Option α :=
  if hi : 0 < i.val then some (v ⟨i.val - 1, by omega⟩) else none

/-- Predecessor from this bucket or from its returning carry slot. -/
@[expose]
def nearby {α : Type*} (v : Offset low → α) (edge : Option α) (o : Offset low) : Option α :=
  if ho : 0 < o.val then some (v ⟨o.val - 1, by omega⟩) else edge

/-- A physical carry and the local offset agree with the global predecessor. -/
theorem nearby_row {α : Type*} (v : Fin (2 ^ (h + low)) → α) (l : Lane h)
    (o : Offset low) :
    nearby (fun j => v (Batcher.row l j))
      (if 0 < l.val then some (v (Batcher.row (Neighbors.previous l) (Neighbors.last low)))
       else none) o = before v (Batcher.row l o) := by
  have index (l : Lane h) (o : Offset low) :
      (Batcher.row l o).val = o.val + 2 ^ low * l.val := rfl
  by_cases ho : 0 < o.val
  · have pos : 0 < (Batcher.row l o).val := by rw [index]; omega
    simp only [nearby, before, ho, pos, ↓reduceDIte, Option.some.injEq]
    apply congrArg v
    apply Fin.ext
    change o.val - 1 + 2 ^ low * l.val = (o.val + 2 ^ low * l.val) - 1
    omega
  · have hz : o.val = 0 := by omega
    by_cases hl : 0 < l.val
    · have he : l.val = (Neighbors.previous l).val + 1 := by change _ = l.val - 1 + 1; omega
      have powpos := Nat.two_pow_pos low
      have hi : (Batcher.row l o).val =
          2 ^ low * (Neighbors.previous l).val + 2 ^ low := by
        rw [index, hz, Nat.zero_add, he, Nat.mul_succ]
      have pos : 0 < (Batcher.row l o).val := by omega
      simp only [nearby, before, ho, hl, pos, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
      apply congrArg v
      apply Fin.ext
      change 2 ^ low - 1 + 2 ^ low * (Neighbors.previous l).val = (Batcher.row l o).val - 1
      omega
    · have hlz : l.val = 0 := by omega
      simp [nearby, before, index, hlz, hz]

/-- Width of a serialized memory event, excluding its sorting key. -/
abbrev fields (a w : ℕ) := (a + (w + w)) + 1

/-- Address bits of a serialized memory event. -/
@[expose] def addr (a w : ℕ) (r : BitString (fields a w)) : BitString a :=
  fun j => r (Fin.succ (Fin.castAdd (w + w) j))

/-- Observed value bits of a serialized memory event. -/
@[expose] def value (a w : ℕ) (r : BitString (fields a w)) : BitString w :=
  fun j => r (Fin.succ (Fin.natAdd a (Fin.castAdd w j)))

/-- Initial value bits of a serialized memory event. -/
@[expose] def initial (a w : ℕ) (r : BitString (fields a w)) : BitString w :=
  fun j => r (Fin.succ (Fin.natAdd a (Fin.natAdd w j)))

/-- Check one physical event word against the previous event or the initial word. -/
@[expose]
def check (a w : ℕ) (r : BitString (fields a w)) (prev : Option (BitString (fields a w))) : Prop :=
  r 0 = true ∨ value a w r = match prev with
    | none => initial a w r
    | some q => if addr a w q = addr a w r then value a w q else initial a w r

private theorem check_row {n : ℕ} (a w : ℕ) (v : Fin n → Probe) (m : ℕ → ℕ)
    (ha : ∀ i, (v i).address < 2 ^ a) (hv : ∀ i, (v i).value < 2 ^ w)
    (hm : ∀ i, m (v i).address < 2 ^ w) (i : Fin n) :
    check a w (memoryRow a w m (v i)) (before (memoryRow a w m ∘ v) i) ↔
      (v i).isWrite = true ∨ (v i).value = Probe.incoming v m i := by
  have A (j : Fin n) : addr a w (memoryRow a w m (v j)) = highBits a (v j).address := by
    funext b; simp [addr, memoryRow]
  have V (j : Fin n) : value a w (memoryRow a w m (v j)) = highBits w (v j).value := by
    funext b; simp [value, memoryRow]
  have I (j : Fin n) : initial a w (memoryRow a w m (v j)) = highBits w (m (v j).address) := by
    funext b; simp only [initial, memoryRow, Fin.cons_succ, Fin.append_right]
  have tag : memoryRow a w m (v i) 0 = (v i).isWrite := rfl
  by_cases hi : 0 < i.val
  · simp only [check, tag, before, Probe.incoming, hi, ↓reduceDIte, Function.comp_apply, A, V, I,
      highBits_eq_iff (ha _) (ha _)]
    split <;> simp [highBits_eq_iff (hv _) (hv _), highBits_eq_iff (hv _) (hm _)]
  · simp [check, tag, before, Probe.incoming, hi, V, I, highBits_eq_iff (hv _) (hm _)]

/-- Sorting actual timestamped probe words gives the chronological within-address order
for their arbitrary attached payload, through the same comparator used on the butterfly. -/
theorem sort_keyed {d v : ℕ} (a : ℕ) (probes : Fin (2 ^ d) → Probe)
    (payload : Fin (2 ^ d) → BitString v) (ha : ∀ i, (probes i).address < 2 ^ a) :
    let R := keyedRow a probes payload
    let key := fun r : BitString ((a + d) + v) => toLex (r ∘ Fin.castAdd v)
    flatBitonicSort key d d true R = R ∘ bitonicOrder d probes := by
  intro R key
  let E := finArityEquiv d
  have hs := eval_sort_keyedRows a probes payload ha
  have ht := congrArg BitString.block hs
  rw [eval_bitonicSortCircuit] at ht
  simp only [packRows, BitString.block_blocksEquiv_symm] at ht
  have hf := flatBitonicSort_eq_bitonicSort key d d le_rfl true (R ∘ E)
  funext i
  have hh := congrFun hf i
  have hv : (R ∘ E) ∘ E.symm = R := funext fun j => congrArg R (E.apply_symm_apply j)
  rw [show (finArityEquiv d).symm = E.symm from rfl, hv] at hh
  exact hh.trans ((congrFun ht (E.symm i)).trans (congrArg (R ∘ bitonicOrder d probes)
    (E.apply_symm_apply i)))

/-- Address/time prefix used by the actual comparator. -/
@[expose] def sortKey (d a w : ℕ) (r : BitString ((a + d) + fields a w)) :=
  toLex (r ∘ Fin.castAdd (fields a w))

/-- Drop the sorting key from a terminal row. -/
@[expose] def payload (d a w : ℕ) (r : BitString ((a + d) + fields a w)) : BitString (fields a w) :=
  r ∘ Fin.natAdd (a + d)

private theorem payload_keyed {d a w : ℕ} (probes : Fin (2 ^ d) → Probe) (m : ℕ → ℕ)
    (i : Fin (2 ^ d)) :
    payload d a w (keyedRow a probes (memoryRow a w m ∘ probes) i) =
      memoryRow a w m (probes i) := by
  funext j
  exact Fin.append_right _ _ j

/-- All read tests for one real bucket, with the boundary read using its carry port. -/
@[expose] def bucket (d a w : ℕ) (v : Offset low → BitString ((a + d) + fields a w))
    (edge : Option (BitString ((a + d) + fields a w))) : Prop :=
  ∀ o, check a w (payload d a w (v o))
    (nearby (payload d a w ∘ v) (edge.map (payload d a w)) o)

open Classical in
/-- The complete physical sorter and adjacent-read checks for the supplied chronological rows. -/
@[expose] noncomputable def network (R : Type*) [Zero R] [One R] (h low a w : ℕ)
    (probes : Fin (2 ^ (h + low)) → Probe) (m : ℕ → ℕ) :=
  let d := h + low
  let p := Batcher.schedule (sortKey d a w) h low
  let x := keyedRow a probes (memoryRow a w m ∘ probes)
  Butterfly.network (Neighbors.mask p) (fun _ _ => true)
    (Neighbors.factor p (fun l o => x (Batcher.row l o))
      (fun _ v e => if bucket d a w v e then (1 : R) else 0))

private theorem row_surjective (i : Fin (2 ^ (h + low))) :
    ∃ l : Lane h, ∃ o : Offset low, Batcher.row l o = i := by
  obtain ⟨⟨l, o⟩, hi⟩ := (Batcher.coordinates h low).symm.surjective i
  exact ⟨l, o, hi⟩

/-- The contraction is the indicator of successful chronological memory replay
over any commutative semiring. -/
theorem contraction_replay (R : Type*) [CommSemiring R] (hh : 0 < h) (a w : ℕ)
    (probes : Fin (2 ^ (h + low)) → Probe) (m : ℕ → ℕ)
    (ha : ∀ i, (probes i).address < 2 ^ a) (hv : ∀ i, (probes i).value < 2 ^ w)
    (hm : ∀ i, m (probes i).address < 2 ^ w) :
    (network R h low a w probes m).contraction =
      if (replayMemory (List.ofFn probes) m).isSome then 1 else 0 := by
  classical
  let d := h + low
  let sorted := probes ∘ bitonicOrder d probes
  let x := keyedRow a probes (memoryRow a w m ∘ probes)
  let p := Batcher.schedule (sortKey d a w) h low
  let final := Layers.rows p (fun l o => x (Batcher.row l o)) (Fin.last (d * d))
  let edge (l : Lane h) :=
    if 0 < l.val then some (final (Neighbors.previous l) (Neighbors.last low)) else none
  have hword (l o) : payload d a w (final l o) = memoryRow a w m (sorted (Batcher.row l o)) := by
    dsimp only [final, p]
    rw [Batcher.rows_last, show flatBitonicSort (sortKey d a w) d d true x =
      x ∘ bitonicOrder d probes from sort_keyed a probes _ ha]
    exact payload_keyed probes m _
  have prev (l o) : nearby (payload d a w ∘ final l) ((edge l).map (payload d a w)) o =
      before (memoryRow a w m ∘ sorted) (Batcher.row l o) := by
    unfold edge
    simp only [Function.comp_def]
    simpa only [apply_ite, Option.map_some, Option.map_none, hword, Function.comp_apply] using
      (nearby_row (fun i => memoryRow a w m (sorted i)) l o)
  have ok : (∀ l, bucket d a w (final l) (edge l)) ↔
      (replayMemory (List.ofFn probes) m).isSome := by
    have point (l : Lane h) (o : Offset low) := check_row a w sorted m
      (fun i => ha _) (fun i => hv _) (fun i => hm _) (Batcher.row l o)
    simp only [bucket, hword, prev, point]
    have same : (replayMemory (List.ofFn sorted) m).isSome ↔
        (replayMemory (List.ofFn probes) m).isSome := by
      simp only [Option.isSome_iff_exists, replayMemory_iff_blocks, sorted,
        addressBlock_bitonic d probes]
    rw [← same, replay_sorted_iff_adjacent sorted m (monotone_bitonic_address d probes)]
    constructor
    · intro H i
      obtain ⟨l, o, rfl⟩ := row_surjective (h := h) (low := low) i
      exact H l o
    · exact fun H l o => H _
  unfold network
  rw [Neighbors.contraction _ hh]
  change (∏ l, if bucket d a w (final l) (edge l) then (1 : R) else 0) = _
  by_cases passes : (replayMemory (List.ofFn probes) m).isSome = true
  · simp [passes, ok.mpr passes]
  · obtain ⟨l, fail⟩ : ∃ l, ¬ bucket d a w (final l) (edge l) := by
      by_contra! Hall
      exact passes (ok.mp Hall)
    rw [ite_eq_right passes]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right fail)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory
