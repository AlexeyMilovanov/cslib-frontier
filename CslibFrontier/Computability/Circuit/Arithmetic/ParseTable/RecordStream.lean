/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordStack
public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native traversal of a preorder certificate

The fixed program consumes a stream of six-word records below a separate stack of pending
nodes. It rejects extra or missing records and malformed rows. With space for the initial
agenda and at most one additional node per record, the whole traversal is linear in the
number of records and preserves every word outside the stack reservation.

## Main results

* `scanWords_eq` identifies the streaming result with decoding followed by scanning.
* `rootTraversal_exec` verifies the program from a single root.
* `scanWords_batch_iff` characterizes acceptance across a fixed batch of streams.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal

open Cslib.WordRAM

/-- Scan a physical record stream, stopping at its first invalid record. -/
@[expose] def scanWords (m s n : ℕ) (todo : List (PendingNode s)) :
    List (Fin 6 → ℕ) → Option (List (PendingNode s))
  | [] => some todo
  | z :: xs => do
    let a ← decode m s n z
    let new ← scan todo [a]
    scanWords m s n new xs

private theorem scan_cons {m s n : ℕ} (todo : List (PendingNode s)) (a : Param m s n)
    (xs : List (Param m s n)) :
    scan todo (a :: xs) = (scan todo [a]).bind (fun new => scan new xs) := by
  cases todo with
  | nil => rfl
  | cons node rest =>
    obtain ⟨d, g⟩ := node
    rcases a with ⟨k, i⟩ | ⟨k, v, e, l, r⟩ <;> simp only [scan] <;> split <;> rfl

/-- Streaming the words gives the same result as decoding all records and running the scanner. -/
theorem scanWords_eq {m s n : ℕ} (todo : List (PendingNode s)) (xs : List (Fin 6 → ℕ)) :
    scanWords m s n todo xs = (xs.mapM (decode m s n)).bind (scan todo) := by
  induction xs generalizing todo with
  | nil => rfl
  | cons z xs ih =>
    simp only [scanWords, List.mapM_cons]
    cases hz : decode m s n z with
    | none => simp
    | some a =>
      change (scan todo [a]).bind (fun new => scanWords m s n new xs) = _
      cases ht : xs.mapM (decode m s n) with
      | none =>
        cases hn : scan todo [a] <;> simp [ih, ht]
      | some records =>
        change _ = scan todo (a :: records)
        rw [scan_cons todo a records]
        cases hn : scan todo [a] <;> simp [ih, ht]

private def abort : Code .exact 20 := .seq (.op (.copy 17 9)) (.op (.copy 13 9))
private def aborted (q : State) : State := { q with remaining := 0, verdict := 0 }

private theorem abort_exec {w m s n : ℕ} (q : State) :
    Exec w abort (q.data m s n) ((aborted q).data m s n) 2 := by
  refine WP.Exact.exec ?_
  wram_exec [abort, State.data]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def dec : Code .exact 20 := .op (.exactBin .sub 17 17 10)
private def decremented (q : State) : State := { q with remaining := q.remaining - 1}

private theorem dec_exec {w m s n : ℕ} (q : State) (h : 0 < q.remaining)
    (hf : Fits w q.remaining) :
    Exec w dec (q.data m s n) ((decremented q).data m s n) 1 := by
  have hs := hf.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [dec, State.data, h, hs]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def body : Code .exact 20 := .branch (.eq 14 15) abort
  (.seq step (.branch (.eq 13 9) abort dec))

private def loop : Code .exact 20 := .loop (.lt 9 17) body

private def close : Code .exact 20 :=
  .branch (.eq 14 15) (.op (.copy 13 13)) (.op (.copy 13 9))

/-- The certificate loop rejects extra records, premature exhaustion and invalid rows. -/
def traversal : Code .exact 20 := .seq loop close

private theorem scanWords_cons {m s n : ℕ} (q : State) (todo : List (PendingNode s))
    (xs : List (Fin 6 → ℕ)) :
    scanWords m s n todo (rowAt q :: xs) =
      (next m s n q todo).bind (fun pending => scanWords m s n pending xs) := by
  cases h : decode m s n (rowAt q) <;> simp [scanWords, next, h]

private theorem next_bounds {m s n w d : ℕ} (q : State) (g : Fin (s + 1))
    (todo items : List (PendingNode s))
    (h : next m s n q (⟨d, g⟩ :: todo) = some items)
    (hd : ∀ a ∈ ⟨d, g⟩ :: todo, Fits w a.degree) :
    items.length ≤ todo.length + 2 ∧ ∀ a ∈ items, Fits w a.degree := by
  have hf := hd ⟨d, g⟩ (by simp)
  unfold next at h
  cases hz : decode m s n (rowAt q) with
  | none => simp [hz] at h
  | some a =>
    rcases a with ⟨k, i⟩ | ⟨k, kdeg, e, l, r⟩ <;>
      simp only [hz, Option.bind_some, scan] at h
    · split at h <;> try contradiction
      cases h
      exact ⟨by omega, fun a ha => hd a (List.mem_cons_of_mem _ ha)⟩
    · split at h <;> try contradiction
      rename_i hcut
      cases h
      refine ⟨by simp, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf.of_le hcut.2.2.2.le
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf.of_le (Nat.sub_le _ _)
      · exact hd a (List.mem_cons_of_mem _ ha)

private def finalBit (q : State) := if q.base = q.top then q.verdict else 0

private theorem close_exec {m s n w : ℕ} (q : State) :
    ExecWithin w close (q.data m s n) (({ q with verdict := finalBit q}).data m s n) 3 := by
  by_cases h : q.base = q.top
  · have he := ExecWithin.branch_pos (w := w) (x := q.data m s n) (cond := .eq 14 15)
      (neg := (.op (.copy 13 9) : Code .exact 20)) h (ExecWithin.copy_self (d := 13))
    have hz : finalBit q = q.verdict := ite_eq_left h
    rw [hz]
    exact he.mono (by decide)
  · have he := ExecWithin.branch_neg (w := w) (x := q.data m s n) (cond := .eq 14 15)
      (pos := (.op (.copy 13 13) : Code .exact 20)) h (ExecWithin.copy (d := 13) (s := 9))
    unfold close
    convert he using 2
    apply Data.ext
    · funext i
      fin_cases i <;> simp [finalBit, h, State.data, Data.set]
    · rfl

private theorem runLoop {m s n w : ℕ} (xs : List (Fin 6 → ℕ)) (q : State)
    (todo : List (PendingNode s)) (hs : StackAt q todo) (hr : q.remaining = xs.length)
    (hv : q.verdict = 1) (hd : ∀ a ∈ todo, Fits w a.degree)
    (hsrc : Realization.HoldsRecords 6 q.cursor xs q.mem)
    (hsep : q.cursor + 6 * xs.length ≤ q.base)
    (hcap : Fits w (q.base + 2 * (todo.length + xs.length))) :
    ∃ y : State, ExecWithin w loop (q.data m s n) (y.data m s n) (54 * xs.length + 2) ∧
      finalBit y = (decide (scanWords m s n todo xs = some [])).toNat ∧
      ∀ a, a < q.base ∨ q.base + 2 * (todo.length + xs.length) ≤ a → y.mem a = q.mem a := by
  induction xs generalizing q todo with
  | nil =>
    have he : ¬(Cond.lt 9 17).Holds (q.data m s n) := by change ¬0 < q.remaining; simp [hr]
    refine ⟨q, ExecWithin.loop_exit he, ?_, fun _ _ => rfl⟩
    have ht := hs.1
    cases todo <;> simp_all [finalBit, scanWords]
  | cons z xs ih =>
    have hlen : q.remaining = xs.length + 1 := hr
    have hn : (Cond.lt 9 17).Holds (q.data m s n) := by change 0 < q.remaining; omega
    have hx : Fits w q.remaining := by simp only [List.length_cons] at hcap; fits
    have hz : rowAt q = z := funext fun j => hsrc 0 (by simp) j
    rw [← hz, scanWords_cons]
    cases todo with
    | nil =>
      have hp : q.base = q.top := by simpa [StackAt] using hs.1.symm
      have he : ExecWithin w body (q.data m s n) ((aborted q).data m s n) 3 :=
        ExecWithin.branch_pos (cond := .eq 14 15) hp (abort_exec q).within
      have hc : ExecWithin w loop ((aborted q).data m s n) ((aborted q).data m s n) 2 :=
        ExecWithin.loop_exit (show ¬(0 < (0 : ℕ)) by omega)
      refine ⟨_, (ExecWithin.loop_iter hn he hc).mono (by simp; omega), ?_, fun _ _ => rfl⟩
      cases hz' : decode m s n (rowAt q) <;> simp [next, scan, hz', finalBit, aborted, hp]
    | cons u todo =>
      obtain ⟨d, g⟩ := u
      have htop := hs.1
      simp only [List.length_cons, Nat.succ_mul] at htop
      have hne : q.base ≠ q.top := by omega
      have hsep' : q.cursor + 6 + 6 * xs.length ≤ q.base := by
        simp only [List.length_cons, Nat.mul_succ] at hsep
        omega
      have hcap' : Fits w (q.top + 2) := by simp only [List.length_cons] at hcap; fits
      have hcursor : Fits w (q.cursor + 6) := by fits
      obtain ⟨v, ev, vv, va, vc, vb, vr, vm⟩ := step_refines_scan (m := m) (n := n)
        q g todo hs (hd ⟨d, g⟩ (by simp)) hcap' hcursor
      have hframe (a : ℕ)
          (ha : a < q.base ∨ q.base + 2 * ((⟨d, g⟩ :: todo).length + (z :: xs).length) ≤ a) :
          v.mem a = q.mem a := vm a (by simp only [List.length_cons] at ha; omega)
      cases hnxt : next m s n q (⟨d, g⟩ :: todo) with
      | none =>
        have hbad : v.verdict = 0 := by simpa [hnxt] using vv
        have he : ExecWithin w body (q.data m s n) ((aborted v).data m s n) 49 :=
          ExecWithin.branch_neg (cond := .eq 14 15) hne (ev.seq (ExecWithin.branch_pos
            (cond := .eq 13 9) hbad (abort_exec v).within))
        have hc : ExecWithin w loop ((aborted v).data m s n) ((aborted v).data m s n) 2 :=
          ExecWithin.loop_exit (show ¬(0 < (0 : ℕ)) by omega)
        refine ⟨_, (ExecWithin.loop_iter hn he hc).mono (by simp; omega), ?_, hframe⟩
        by_cases heq : v.base = v.top <;> simp [finalBit, aborted, heq]
      | some items =>
        have hgood : v.verdict = 1 := by simpa [hnxt] using vv
        let u := decremented v
        have he : ExecWithin w body (q.data m s n) (u.data m s n) 49 :=
          ExecWithin.branch_neg (cond := .eq 14 15) hne (ev.seq (ExecWithin.branch_neg
            (cond := .eq 13 9) (by change v.verdict ≠ 0; omega)
              (dec_exec v (by omega) (vr ▸ hx)).within))
        have hau : StackAt u items := va items hnxt
        obtain ⟨hi, hfit⟩ := next_bounds q g todo items hnxt hd
        have hcu : Fits w (u.base + 2 * (items.length + xs.length)) := by
          change Fits w (v.base + _)
          rw [vb]
          exact by simp only [List.length_cons] at hcap; fits
        have hsu : Realization.HoldsRecords 6 u.cursor xs u.mem := by
          intro i hi j
          change v.mem (v.cursor + 6 * i + j.val) = xs[i] j
          rw [vc, vm _ (Or.inl (by have := j.isLt; omega))]
          have hh := hsrc (i + 1) (by simpa using hi) j
          simpa [Nat.mul_add, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using hh
        obtain ⟨y, ey, hy, hm⟩ := ih u items hau (by change v.remaining - 1 = _; omega)
          hgood hfit hsu (by change v.cursor + _ ≤ v.base; omega) hcu
        refine ⟨_, (ExecWithin.loop_iter hn he ey).mono (by simp; omega), by simpa using hy, ?_⟩
        intro a ha
        refine (hm a ?_).trans (hframe a ha)
        change a < v.base ∨ v.base + 2 * (items.length + xs.length) ≤ a
        simp only [List.length_cons] at ha
        omega

/-- Starting with a represented agenda and a read-only stream below it, the complete fixed
program recognizes exactly the successful parses ending with an empty agenda. It preserves
all memory outside the reserved stack and takes at most 54 ticks per record plus five. -/
theorem traversal_exec {m s n w : ℕ} (xs : List (Fin 6 → ℕ)) (q : State)
    (todo : List (PendingNode s)) (hs : StackAt q todo) (hr : q.remaining = xs.length)
    (hv : q.verdict = 1) (hd : ∀ a ∈ todo, Fits w a.degree)
    (hsrc : Realization.HoldsRecords 6 q.cursor xs q.mem)
    (hsep : q.cursor + 6 * xs.length ≤ q.base)
    (hcap : Fits w (q.base + 2 * (todo.length + xs.length))) :
    ∃ y : State, ExecWithin w traversal (q.data m s n) (y.data m s n) (54 * xs.length + 5) ∧
      y.verdict = (decide ((xs.mapM (decode m s n)).bind (scan todo) = some [])).toNat ∧
      ∀ a, a < q.base ∨ q.base + 2 * (todo.length + xs.length) ≤ a → y.mem a = q.mem a := by
  obtain ⟨y, he, hy, hm⟩ := runLoop xs q todo hs hr hv hd hsrc hsep hcap
  exact ⟨_, he.seq (close_exec y), (scanWords_eq todo xs) ▸ hy, hm⟩

private def rootInit : Code .exact 20 :=
  .seq (.op (.exactBin .sub 11 8 10)) <| .seq (.op (.exactBin .sub 12 7 10)) <|
    .seq (.op (.store 14 11)) <| .seq (.op (.exactBin .add 15 14 10)) <|
      .seq (.op (.store 15 12)) <| .seq (.op (.exactBin .add 15 15 10)) (.op (.copy 13 10))

private def rootState (s n : ℕ) (q : State) : State :=
  { q with degree := n, gate := s, top := q.base + 2, verdict := 1,
           mem := (nodeSpec s).write q.base ⟨n, Fin.last s⟩ q.mem }

private theorem rootInit_exec {m s n w : ℕ} (q : State) (hf : Fits w (q.base + 2))
    (hs : Fits w s) (hn : Fits w n) :
    Exec w rootInit (q.data m s n) ((rootState s n q).data m s n) 7 := by
  have h1 : Fits w (q.base + 1) := by fits
  refine WP.Exact.exec ?_
  wram_exec [rootInit, State.data, hs, hn, h1, hf]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals first | assumption | change 1 ≤ _ + 1; omega

/-- Initialize the root degree and gate in memory, then traverse the entire certificate. -/
def rootTraversal : Code .exact 20 := .seq rootInit traversal

/-- The native root checker accepts exactly the complete preorders of degree `n` at the
last gate. The caller supplies the six-word stream and space for at most one additional
pending node per record. The program initializes its own stack and verdict. -/
theorem rootTraversal_exec {m s n w : ℕ} (xs : List (Fin 6 → ℕ)) (q : State)
    (hr : q.remaining = xs.length) (hs : Fits w s) (hn : Fits w n)
    (hsrc : Realization.HoldsRecords 6 q.cursor xs q.mem)
    (hsep : q.cursor + 6 * xs.length ≤ q.base)
    (hcap : Fits w (q.base + 2 * (1 + xs.length))) :
    ∃ y : State, ExecWithin w rootTraversal (q.data m s n) (y.data m s n) (54 * xs.length + 12) ∧
      y.verdict = (decide
        ((xs.mapM (decode m s n)).bind (scan [⟨n, Fin.last s⟩]) = some [])).toNat ∧
      ∀ a, a < q.base ∨ q.base + 2 * (1 + xs.length) ≤ a → y.mem a = q.mem a := by
  let u := rootState s n q
  have he := rootInit_exec (m := m) q (hf := by fits) hs hn
  have stack : StackAt u [⟨n, Fin.last s⟩] := by
    refine ⟨rfl, ?_⟩
    change WordStack.Holds (nodeSpec s) q.base [⟨n, Fin.last s⟩]
      ((nodeSpec s).write q.base ⟨n, Fin.last s⟩ q.mem)
    simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using
      (WordStack.holds_nil (nodeSpec s) q.base q.mem).push_write ⟨n, Fin.last s⟩
  have frame (a : ℕ) (ha : a < q.base ∨ q.base + 2 ≤ a) : u.mem a = q.mem a :=
    writeWords_of_not_owns (by change ¬(q.base ≤ a ∧ a < q.base + 2); omega)
  have src : Realization.HoldsRecords 6 u.cursor xs u.mem :=
    Realization.HoldsRecords.congr (base := q.cursor)
      (fun a _ ha => frame a (Or.inl (by omega))) hsrc
  obtain ⟨y, ey, hval, hmem⟩ := traversal_exec (m := m) (n := n) xs u [⟨n, Fin.last s⟩]
    stack hr rfl (by simpa using hn) src hsep hcap
  refine ⟨y, (he.within.seq ey).mono (by omega), hval, fun a ha => ?_⟩
  exact (hmem a ha).trans (frame a (by omega))

private theorem mapM_decode_iff {m s n : ℕ} (xs : List (Fin 6 → ℕ)) (as : List (Param m s n)) :
    xs.mapM (decode m s n) = some as ↔ as.map encode = xs := by
  induction xs generalizing as with
  | nil => cases as <;> simp
  | cons z xs ih =>
    cases as with
    | nil =>
      cases ha : decode m s n z <;> cases ht : xs.mapM (decode m s n) <;>
        simp [ha, ht]
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq]
      constructor
      · intro h
        cases ha : decode m s n z with
        | none => simp [ha] at h
        | some a' =>
          cases ht : xs.mapM (decode m s n) with
          | none => simp [ha, ht] at h
          | some as' =>
            obtain ⟨rfl, rfl⟩ : a' = a ∧ as' = as := by simpa [ha, ht] using h
            exact ⟨encode_of_decode ha, (ih _).mp ht⟩
      · rintro ⟨rfl, h⟩
        simp [((ih _).mpr h)]

/-- At the output gate the accepted raw streams are exactly the encodings of complete trees. -/
theorem scanWords_root_iff {m s n : ℕ} (xs : List (Fin 6 → ℕ)) :
    scanWords m s n [⟨n, Fin.last s⟩] xs = some [] ↔
      ∃ t : (derivations m s n n (Fin.last s)).Choice,
        ((derivations m s n n (Fin.last s)).preorder t).map encode = xs := by
  rw [scanWords_eq]
  constructor
  · intro h
    cases ht : xs.mapM (decode m s n) with
    | none => simp [ht] at h
    | some as =>
      rw [ht] at h
      obtain ⟨t, rfl⟩ := (scan_eq_some_nil_iff n le_rfl _ as).mp h
      exact ⟨t, (mapM_decode_iff xs _).mp ht⟩
  · rintro ⟨t, ht⟩
    rw [(mapM_decode_iff xs _).mpr ht]
    exact (scan_eq_some_nil_iff n le_rfl _ _).mpr ⟨t, rfl⟩

/-- Typed rows extracted from a successful physical parse. -/
theorem scanWords_ofFn_iff {k m s n : ℕ} (z : Fin k → Fin 6 → ℕ) :
    scanWords m s n [⟨n, Fin.last s⟩] (List.ofFn z) = some [] ↔
      ∃ rows : Fin k → Param m s n, (∀ j, encode (rows j) = z j) ∧
        scan [⟨n, Fin.last s⟩] (List.ofFn rows) = some [] := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (scanWords_root_iff _).mp h
    let tree := (derivations m s n n (Fin.last s)).preorder t
    have hl : tree.length = k := by
      have eq := congrArg List.length ht
      simpa only [List.length_map, List.length_ofFn] using eq
    let rows (j : Fin k) := tree.get (j.cast hl.symm)
    have hlist : List.ofFn rows = tree := by
      apply List.ext_getElem
      · simpa using hl.symm
      · intros
        simp [rows, List.getElem_ofFn]
    refine ⟨rows, ?_, ?_⟩
    · have hm : List.ofFn (fun j => encode (rows j)) = List.ofFn z := by
        change List.ofFn (encode ∘ rows) = _
        rw [← List.map_ofFn, hlist]
        exact ht
      exact congrFun (List.ofFn_injective hm)
    · rw [hlist]
      exact (scan_eq_some_nil_iff n le_rfl _ _).mpr ⟨t, rfl⟩
  · rintro ⟨rows, h, ht⟩
    obtain ⟨t, he⟩ := (scan_eq_some_nil_iff n le_rfl _ _).mp ht
    apply (scanWords_root_iff _).mpr
    refine ⟨t, ?_⟩
    rw [he, List.map_ofFn]
    exact congrArg List.ofFn (funext h)

/-- A rectangular verifier accepts precisely the decodable processor arrays with a complete
root parse at every processor. The decoded array is uniquely determined by the six words. -/
theorem scanWords_batch_iff {p k m s n : ℕ} (z : Fin p → Fin k → Fin 6 → ℕ) :
    (∀ i, scanWords m s n [⟨n, Fin.last s⟩] (List.ofFn (z i)) = some []) ↔
      ∃ rows : Fin p → Fin k → Param m s n,
        (∀ i j, encode (rows i j) = z i j) ∧
          ∀ i, scan [⟨n, Fin.last s⟩] (List.ofFn (rows i)) = some [] := by
  constructor
  · intro h
    choose rows henc hscan using fun i => (scanWords_ofFn_iff (z i)).mp (h i)
    exact ⟨rows, henc, hscan⟩
  · rintro ⟨rows, henc, hscan⟩ i
    exact (scanWords_ofFn_iff _).mpr ⟨rows i, henc i, hscan i⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal
