/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Replay a physical tape of heterogeneous compressor occurrences

One fixed row actor reads a tagged register frame and adds its selected
scalar labels to the common bank. The supervisor combines the native verdicts,
charges every loaded word and preserves the protected image on every visit.

## Main definitions

* `Actor` and `Row` describe one visit. `Runs` specifies the actor at a `Layout`.
* `initial` and `code` implement the supervisor. `count` and `ticks` summarize the tape.

## Main results

* `exec` combines the row verdicts, counter updates and protected memory guarantee.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

open Cslib.WordRAM

/-- The fixed native row code and register that reports its acceptance. -/
structure Actor (r : ℕ) where
  /-- The static row interpreter, including its runtime dispatch if needed. -/
  code : Code .exact r
  /-- The one-bit admission output of that interpreter. -/
  verdict : Fin r

/-- The packed arguments of one occurrence and its exact selected labels. -/
structure Row (r k : ℕ) where
  /-- The literal words to be loaded into the row actor's registers. -/
  words : Fin r → ℕ
  /-- Runtime cost charged for this actual row. -/
  clock : ℕ
  /-- Number of copies for an admitted row. -/
  copies : ℕ
  /-- The actual list of globally numbered accepted parameters. -/
  selected : Option (Fin copies → Fin k)

variable {r k : ℕ}

/-- Exact increment of one shared counter on the given row. -/
@[expose] def Row.count (row : Row r k) (j : Fin k) : ℕ :=
  row.selected.elim 0 (fun labels => Cslib.Circuits.Frontier.SixPartyLayout.exponent labels j)

/-- A coordinate count is at most the row's number of copies. -/
theorem Row.count_le (row : Row r k) (j : Fin k) : row.count j ≤ row.copies := by
  unfold Row.count
  cases row.selected with
  | none => exact Nat.zero_le _
  | some labels => exact Cslib.Circuits.Frontier.SixPartyLayout.exponent_le labels j

/-- Start of the register tape, end of the immutable prefix and shared counter base. -/
structure Layout where
  /-- First address of the physical register frames. -/
  frames : ℕ
  /-- Exclusive end of all protected inputs. -/
  inputsEnd : ℕ
  /-- First global counter address. -/
  counters : ℕ

/-- A concrete row uses its loaded registers and current protected memory. -/
@[expose] def Runs (A : Actor r) (L : Layout) (w : ℕ) (row : Row r k) (mem : ℕ → ℕ) : Prop :=
  ∃ y, ExecWithin w A.code ⟨row.words, mem⟩ y row.clock ∧
    y.regs A.verdict = row.selected.isSome.toNat ∧
    (∀ j : Fin k, y.mem (L.counters + j.val) = mem (L.counters + j.val) + row.count j) ∧
    ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a

/-- Exact total scalar multiplicity over the scheduled occurrences. -/
@[expose] def count (xs : List (Row r k)) (j : Fin k) : ℕ :=
  (xs.map fun o => o.count j).sum

/-- Clock for the entire runtime scan, including the frame load and loop control. -/
@[expose] def ticks (xs : List (Row r k)) : ℕ :=
  (xs.map fun o => o.clock + (2 * r + 5)).sum + 2

private abbrev bank : Fin r → Fin (r + 5) := Fin.castAdd 5
private abbrev cursor : Fin (r + 5) := Fin.natAdd r (0 : Fin 5)
private abbrev remaining : Fin (r + 5) := Fin.natAdd r (1 : Fin 5)

/-- The running conjunction of the visited rows' literal admission bits. -/
abbrev verdict : Fin (r + 5) := Fin.natAdd r (2 : Fin 5)

private abbrev zero : Fin (r + 5) := Fin.natAdd r (3 : Fin 5)
private abbrev one : Fin (r + 5) := Fin.natAdd r (4 : Fin 5)

private def close (A : Actor r) : Code .exact (r + 5) :=
  .seq (.op (.exactBin .mul verdict verdict (bank A.verdict)))
    (.op (.exactBin .sub remaining remaining one))

private def step (A : Actor r) : Code .exact (r + 5) :=
  .seq (RegisterLoad.code cursor one bank) (.seq (A.code.rename bank) (close A))

/-- The same machine visits the physical frames of all admitted row types. -/
def code (A : Actor r) : Code .exact (r + 5) := .loop (.lt zero remaining) (step A)

/-- The row arguments are loaded from memory at runtime, one frame per iteration. -/
@[expose] def initial (frames length : ℕ) (mem : ℕ → ℕ) : Data (r + 5) :=
  ⟨fun j => Fin.addCases (fun _ : Fin r => 0) ![frames, length, 1, 0, 1] j, mem⟩

private def closed (A : Actor r) (x : Data (r + 5)) : Data (r + 5) :=
  (x.set verdict (x.regs verdict * x.regs (bank A.verdict))).set
    remaining (x.regs remaining - 1)

private theorem close_exec {w : ℕ} (A : Actor r) (x : Data (r + 5)) (hone : x.regs one = 1)
    (hPos : 0 < x.regs remaining) (hFits : Fits w (x.regs remaining - 1))
    (hProduct : Fits w (x.regs verdict * x.regs (bank A.verdict))) :
    ExecWithin w (close A) x (closed A x) 2 := by
  refine WP.execWithin ?_
  wram_exec [close, closed, hone, hPos, hFits, hProduct]
  rfl

private theorem step_exec {w k : ℕ} (A : Actor r) (L : Layout) (row : Row r k)
    (x : Data (r + 5)) (run : Runs A L w row x.mem)
    (hRow : ∀ i : Fin r, x.mem (x.regs cursor + i.val) = row.words i)
    (hRoom : Fits w (x.regs cursor + r)) (hone : x.regs one = 1)
    (hPos : 0 < x.regs remaining) (hRem : Fits w (x.regs remaining))
    (hBit : x.regs verdict ≤ 1) :
    ∃ y, ExecWithin w (step A) x y (row.clock + (2 * r + 3)) ∧
      y.regs cursor = x.regs cursor + r ∧ y.regs remaining = x.regs remaining - 1 ∧
      y.regs one = 1 ∧ y.regs zero = x.regs zero ∧
      y.regs verdict = x.regs verdict * row.selected.isSome.toNat ∧
      (∀ j : Fin k, y.mem (L.counters + j.val) =
        x.mem (L.counters + j.val) + row.count j) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = x.mem a := by
  have inj := Fin.castAdd_injective r 5
  obtain ⟨a, ha, hm, hPointer, hLoaded, hKeeps⟩ := RegisterLoad.exec cursor one bank x inj
    (fun i => Fin.castAdd_ne_natAdd i 0) (fun i => Fin.castAdd_ne_natAdd i 4)
    (by simp [cursor, one]) hone hRoom
  have view : a.comap bank = ⟨row.words, x.mem⟩ :=
    Data.ext (funext fun i => (hLoaded i).trans (hRow i)) hm
  obtain ⟨b, hb, hAdmit, hTally, hFrame⟩ := run
  let z := b.extend bank a
  have hRun := ExecWithin.rename inj (view.symm ▸ hb)
  have bit : z.regs (bank A.verdict) = row.selected.isSome.toNat :=
    (Data.extend_regs_of_eq inj b a _ _ rfl).trans hAdmit
  have hPtr : z.regs cursor = x.regs cursor + r :=
    (Data.extend_regs_of_forall_ne b a _ (fun i => Fin.castAdd_ne_natAdd i 0)).trans hPointer
  have keep (j : Fin 5) (h : j ≠ 0) : z.regs (Fin.natAdd r j) = x.regs (Fin.natAdd r j) :=
    (Data.extend_regs_of_forall_ne b a _ (fun i => Fin.castAdd_ne_natAdd i j)).trans
      (hKeeps _ (fun e => h (Fin.natAdd_injective 5 r e)) (fun i => Fin.castAdd_ne_natAdd i j))
  have hRemaining := keep 1 (by decide)
  have hVerdict := keep 2 (by decide)
  have hZero := keep 3 (by decide)
  have hOne := keep 4 (by decide)
  have product : Fits w (z.regs verdict * z.regs (bank A.verdict)) := by
    rw [hVerdict, bit]
    exact hRem.of_le ((Nat.mul_le_mul hBit (Bool.toNat_le _)).trans hPos)
  have hClose := close_exec A z (hOne.trans hone) (by rwa [hRemaining])
    (hRemaining.symm ▸ hRem.of_le (Nat.sub_le _ 1)) product
  refine ⟨closed A z, (ha.seq (hRun.seq hClose)).mono (by omega), ?_, ?_, ?_, ?_, ?_,
    hTally, hFrame⟩
  all_goals wram_simp [closed, hPtr, hRemaining, hVerdict, bit, hZero, hOne, hone]

/-- Run the fixed supervisor over rows with different actual table shapes.
Every row shares the common bank and the protected input prefix. -/
theorem exec {w k : ℕ} (A : Actor r) (L : Layout) (xs : List (Row r k))
    (mem : ℕ → ℕ) (hEnd : Fits w (L.frames + r * xs.length))
    (hFrames : L.frames + r * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, ∀ m, (∀ a < L.inputsEnd, m a = mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + o.copies)) → Runs A L w o m)
    (hWords : ∀ (i : Fin xs.length) (j : Fin r),
      mem (L.frames + r * i.val + j.val) = xs[i.val].words j)
    (hCap : ∀ e : Fin k, Fits w (mem (L.counters + e.val) + (xs.map Row.copies).sum)) :
    ∃ y, ExecWithin w (code A) (initial L.frames xs.length mem) y (ticks xs) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o ∈ xs, o.selected.isSome) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) =
        mem (L.counters + e.val) + count xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  let I (rest : List (Row r k)) (x : Data (r + 5)) : Prop :=
    ∃ pre, pre ++ rest = xs ∧ x.regs cursor = L.frames + r * pre.length ∧
      x.regs remaining = rest.length ∧ x.regs one = 1 ∧ x.regs zero = 0 ∧
      x.regs verdict = (pre.all fun o => o.selected.isSome).toNat ∧
      (∀ e : Fin k, x.mem (L.counters + e.val) = mem (L.counters + e.val) + count pre e) ∧
      (∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → x.mem a = mem a) ∧
      ∀ e : Fin k, Fits w (x.mem (L.counters + e.val) + (rest.map Row.copies).sum)
  unfold code
  refine WP.exists_execWithin (WP.loop_list I (fun o => o.clock + (2 * r + 3)) xs ?_ ?_ ?_ ?_)
  · exact ⟨[], by simp [initial, cursor, remaining, one, zero, verdict, count, hCap]⟩
  · rintro v m ⟨_, _, _, h, _, hz, _⟩
    simp [hz, h]
  · rintro o rest v m h
    generalize hx : (initial L.frames xs.length mem).havoc (step A) v m = x at *
    obtain ⟨pre, rfl, hPtr, hRem, hone, hz, hv, ht, hf, hc⟩ := h
    have hlen : pre.length < (pre ++ o :: rest).length := by simp
    have hroom := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hlen)
    rw [Nat.mul_succ] at hroom
    have hr : Fits w (x.regs cursor + r) := by fits
    have hl : Fits w (x.regs remaining) := by
      have := Nat.le_mul_of_pos_left (pre ++ o :: rest).length A.verdict.pos
      simp only [List.length_append, List.length_cons] at *
      fits
    have read (j : Fin r) : x.mem (x.regs cursor + j.val) = o.words j := by
      rw [hf _ (Or.inl (by omega)), hPtr]
      simpa using hWords ⟨pre.length, hlen⟩ j
    have ready := hReady o (by simp) x.mem (fun a ha => hf a (Or.inl ha)) fun j => by
      have := hc j
      simp only [List.map_cons, List.sum_cons] at this
      fits
    have pos : 0 < x.regs remaining := by simp [hRem]
    obtain ⟨y, run, ptr, rem, one', zero', bit, add, frame⟩ :=
      step_exec A L o x ready read hr hone pos hl (hv ▸ Bool.toNat_le _)
    refine ⟨by simpa [hz] using pos, WP.of_execWithin run ⟨le_rfl, pre ++ [o], by simp,
      ?_, ?_, one', zero'.trans hz, ?_, ?_, fun a ha => (frame a ha).trans (hf a ha), ?_⟩⟩
    · simp [ptr, hPtr, Nat.mul_succ, Nat.add_assoc]
    · simp [rem, hRem]
    · cases h : o.selected.isSome <;> simp [bit, hv, h]
    · intro e
      simp [add, ht, count, Nat.add_assoc]
    · intro e
      have := hc e
      have := o.count_le e
      simp only [List.map_cons, List.sum_cons] at *
      rw [add]
      fits
  · rintro v m ⟨pre, h, _, _, _, _, hv, ht, hf, _⟩
    rw [List.append_nil] at h
    subst pre
    exact ⟨le_rfl, hv ▸ Bool.toNat_le _, by simp [hv], ht, hf⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay
