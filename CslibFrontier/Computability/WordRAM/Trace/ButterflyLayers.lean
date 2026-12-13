/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
public import Cslib.Foundations.Data.BitString

/-!
# Layered row checks on the cyclic butterfly

One bucket holds a block of low row offsets. For each layer the bucket emits its
current rows. The return port gives the corresponding rows at the prescribed
partner lane. Each transition reads its own row and the routed partner row.
The complete array of intermediate row bits has exactly one admissible extension.

This is a deterministic layer calculation for the routing step of
[OpenAI2026HamiltonianPermanent, §14.3], with every slot occupied.

## Main definitions

* `Schedule` specifies a mask, partner offset and local update for each layer.
* `Checks` constrains launch and return bits inside a single bucket.

## Main results

* `history_unique` recovers the complete history from the local checks.
* `contraction` evaluates the physical network as the product of terminal row weights.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, “Routing the rows” (24 November 2026, gap.tex, lines 190–222)
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Layers

variable {h low width layers : ℕ}

/-- High row bits naming a bucket. -/
abbrev Lane (h : ℕ) := Fin (2 ^ h)
/-- Low row bits naming a row within a bucket. -/
abbrev Offset (low : ℕ) := Fin (2 ^ low)
/-- Layer, source offset and payload bit assigned to one physical slot. -/
abbrev Cell (layers low width : ℕ) := Fin (layers + 1) × Offset low × Fin width

/-- Fixed communication schedule and local update for a sequence of row checks. -/
structure Schedule (h low width layers : ℕ) where
  /-- Lane displacement for bits leaving this layer. -/
  mask : Fin (layers + 1) → Lane h
  /-- Offset in the source bucket of the partner row. -/
  offset : Fin layers → Offset low → Offset low
  /-- Row operation with its local word and its physical partner word. -/
  update : Fin layers → Lane h → Offset low → BitString width → BitString width → BitString width

variable (p : Schedule h low width layers)

/-- Source lane of the incoming bits at a bucket. -/
@[expose] def source (t : Fin (layers + 1)) (l : Lane h) : Lane h := (route (p.mask t) h).symm l

/-- Unique mathematical row values obtained by starting at the input and applying
the local two-row operation at every scheduled partner. -/
@[expose] def rows (x : Lane h → Offset low → BitString width) :
    Fin (layers + 1) → Lane h → Offset low → BitString width :=
  Fin.induction x fun t prev l o => p.update t l o (prev l o)
    (prev (source p t.castSucc l) (p.offset t o))

/-- One layer uses the previous row at exactly the two scheduled positions. -/
theorem rows_succ (x : Lane h → Offset low → BitString width) (t : Fin layers)
    (l : Lane h) (o : Offset low) :
    rows p x t.succ l o = p.update t l o (rows p x t.castSucc l o)
      (rows p x t.castSucc (source p t.castSucc l) (p.offset t o)) := by
  simp only [rows, Fin.induction_succ]

/-- Constrain only the local launch and return ports at a single bucket. -/
@[expose] def Checks (x : Lane h → Offset low → BitString width) (l : Lane h)
    (out inc : Cell layers low width → Bool) : Prop :=
  (∀ o b, out (0, o, b) = x l o b) ∧
    ∀ (t : Fin layers) o b, out (t.succ, o, b) =
      p.update t l o (fun j => out (t.castSucc, o, j))
        (fun j => inc (t.castSucc, p.offset t o, j)) b

/-- Every reserved layer cell carries its own row bit. -/
abbrev full (_ : Lane h) (_ : Cell layers low width) : Bool := true

/-- The canonical launch bits of all rows. -/
@[expose] def history (x : Lane h → Offset low → BitString width) :
    BucketBits (full (h := h) (layers := layers) (low := low) (width := width)) :=
  ⟨fun l ⟨t, o, b⟩ => rows p x t l o b, by simp [full]⟩

/-- Values returned by all scheduled masks. -/
@[expose] def incoming (d : Lane h → Cell layers low width → Bool) (l : Lane h)
    (s : Cell layers low width) : Bool := d (source p s.1 l) s

/-- The canonical rows satisfy all bucket checks. -/
theorem checks_history (x : Lane h → Offset low → BitString width) (l : Lane h) :
    Checks p x l ((history p x).val l) (incoming p (history p x).val l) := by
  constructor
  · simp [history, rows]
  · intro t o b
    exact congrFun (rows_succ p x t l o) b

/-- Passing every bucket check forces all intermediate rows. -/
theorem history_unique (x : Lane h → Offset low → BitString width)
    (d : BucketBits (full (h := h) (layers := layers) (low := low) (width := width)))
    (hd : ∀ l, Checks p x l (d.val l) (incoming p d.val l)) : d = history p x := by
  have eqn (t : Fin (layers + 1)) : ∀ l o b, d.val l (t, o, b) = rows p x t l o b := by
    induction t using Fin.induction with
    | zero => intro l o b; simpa [rows] using (hd l).1 o b
    | succ t ih =>
      intro l o b
      rw [(hd l).2]
      simp only [rows_succ, incoming, ih]
  apply Subtype.ext
  funext l ⟨t, o, b⟩
  exact eqn t l o b

open scoped Classical in
/-- The local tensor checks the row updates and applies the bucket's final weight. -/
@[expose] noncomputable def factor {R : Type*} [Zero R] (x : Lane h → Offset low → BitString width)
    (weight : Lane h → (Offset low → BitString width) → R) (l : Lane h)
    (out inc : Cell layers low width → Bool) : R :=
  if Checks p x l out inc then weight l (fun o b => out (Fin.last layers, o, b)) else 0

/-- Contracting all physical row and relay bits gives the weight on the deterministic
final rows. Every accepting bucket trace and its physical relays have multiplicity one. -/
theorem contraction {R : Type*} [CommSemiring R] (hh : 0 < h)
    (x : Lane h → Offset low → BitString width)
    (weight : Lane h → (Offset low → BitString width) → R) :
    (network (fun s : Cell layers low width => p.mask s.1) (fun _ _ => true)
      (factor p x weight)).contraction =
      ∏ l, weight l (rows p x (Fin.last layers) l) := by
  classical
  let mask := fun s : Cell layers low width => p.mask s.1
  let occ := full (h := h) (low := low) (width := width) (layers := layers)
  let : Fintype (BucketBits occ) := Fintype.ofFinite _
  rw [contraction_network (R := R) hh mask occ]
  let d := history p x
  rw [Finset.sum_eq_single d]
  · apply Finset.prod_congr rfl
    intro l _
    exact ite_eq_left (checks_history p x l)
  · intro a _ hne
    obtain ⟨l, hl⟩ := not_forall.mp (mt (history_unique p x a) hne)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)
  · simp

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Layers
