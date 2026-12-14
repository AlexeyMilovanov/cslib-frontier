/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshSelectors
public import CslibFrontier.Computability.WordRAM.ArrayCompare
public import CslibFrontier.Computability.WordRAM.ReadOnlyTests
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Native agreement of the incident selector headers at a refresh port

Every incident raw header is compared to the distinguished outgoing header.
The checks use the same protected memory and one bank per fixed incident
slot, and retain exactly the Boolean agreement of the selected bit strings.

## Main definitions

* `code` compares each incident header against the same anchor.
* `initial` supplies tape addresses for the comparison banks.

## Main results

* `exec` proves the exact agreement test with a tick bound and unchanged memory.
-/

public section

namespace Cslib.RotationMap.NativeRefreshHeader

open Cslib.WordRAM Cslib.Circuits.Frontier.SixPartyLayout

variable {V D : Type*} (G : RotationMap V D) (v : V) (i₀ : D) {u s probes : ℕ}
  (number : Fin probes → G.PortArcs v) (base : G.PortArcs v → ℕ)

/-- One read-only comparison for every incident arc of the fixed port graph. -/
def code (probes : ℕ) : Code .exact (probes * 8 + 1) :=
  ReadOnlyTests.code probes ArrayCompare.code ArrayCompare.verdict

/-- Install the numbered incident and anchor tape bases in the comparison banks. -/
@[expose] def initial (length : ℕ) (mem : ℕ → ℕ) : Data (probes * 8 + 1) :=
  ReadOnlyTests.initial (fun j =>
    (ArrayCompare.initial (base (number j)) (base ⟨(v, i₀), Or.inl rfl⟩) length mem).regs) mem

/-- With every incident arc covered, possibly more than once, the result is one exactly
when every incident header matches the anchor. -/
theorem exec {w : ℕ} (covers : Function.Surjective number) (payload : V × D → ℕ)
    (fields : (e : G.PortArcs v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (hFit : ∀ e, Fits w (base e + u * s)) (hOne : Fits w 1)
    (hMem : ∀ (e : G.PortArcs v) (i : Fin u) (j : Fin s),
      mem (base e + (finProdFinEquiv (i, j)).val) = ((fields e).header i j).toNat) :
    ∃ y, ExecWithin w (code probes) (initial G v i₀ number base (u * s) mem) y
        ((10 * (u * s) + 3) * probes + 1) ∧
      y.mem = mem ∧ y.regs (ReadOnlyTests.verdict probes 8) ≤ 1 ∧
      (y.regs (ReadOnlyTests.verdict probes 8) = 1 ↔
        ∀ e, (fields e).header = anchorHeader G v i₀ payload fields) := by
  let anchor : G.PortArcs v := ⟨(v, i₀), Or.inl rfl⟩
  let test (j : Fin probes) := ArrayCompare.initial (base (number j)) (base anchor) (u * s) mem
  let expect (j : Fin probes) := ∀ i < u * s,
    mem (base (number j) + i) = mem (base anchor + i)
  obtain ⟨y, run, frame, bit, accept⟩ :=
    ReadOnlyTests.exec ArrayCompare.code ArrayCompare.verdict
    test expect mem (fun _ => rfl)
    (fun j => ArrayCompare.exec (base (number j)) (base anchor) (u * s) mem (hFit _) (hFit _)) hOne
  refine ⟨y, run, frame, bit, accept.trans ?_⟩
  constructor
  · intro all e
    obtain ⟨k, rfl⟩ := covers e
    funext i j
    have same := all k (finProdFinEquiv (i, j)).val (finProdFinEquiv (i, j)).isLt
    change mem (base (number k) + _) = mem (base anchor + _) at same
    rw [hMem, hMem] at same
    exact Bool.toNat_inj.mp same
  · intro all k a ha
    obtain ⟨⟨i, j⟩, h⟩ := (finProdFinEquiv (m := u) (n := s)).surjective ⟨a, ha⟩
    have eq : a = (finProdFinEquiv (i, j)).val := (congrArg Fin.val h).symm
    change mem (base (number k) + a) = mem (base anchor + a)
    rw [eq, hMem, hMem]
    exact congrArg (fun raw : Fin u → BitString s => (raw i j).toNat) (all (number k))

end Cslib.RotationMap.NativeRefreshHeader
