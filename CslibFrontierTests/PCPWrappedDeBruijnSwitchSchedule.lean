/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule

/-!
Checked client for static wrapped de Bruijn routing. At width two (`k = 1`), one switch setting
sends the distinct words `00`, `01` and `10` along their images under a non-identity permutation,
including after the layers wrap. On five layers that same switch setting and its wire carry two
different colorings. On four layers the route still exists, and the wire collides with the
starting layer. Width one on a single layer is the `(k, m) = (0, 0)` routing boundary.
The gate-port client routes both inputs of each of two gates to the other gate's output ports.
The circuit CNF client distinguishes the two inputs of an ordered Boolean gate and rejects a
valid gate assignment with a false designated output.
-/

namespace CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule

open Cslib.PCP

/-- Swap the two-bit words `00` and `01`, and fix `10`. Four steps from layer `0` on a graph with
five layers (`m = 4`) realize that permutation with one switch setting. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4).word = ![0, 1] ∧
      (wrappedDeBruijnRoute dir ⟨![0, 1], 0⟩ 4).word = ![0, 0] ∧
      (wrappedDeBruijnRoute dir ⟨![1, 0], 0⟩ 4).word = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (0 : Fin 5) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Five layers (`m = 4`) give four wired steps, so `(k + 1) ^ 2 ≤ m`. One switch setting and
one wire for the swap of `00` and `01` carry two colorings. The wire fact is required, so the
empty wire does not satisfy the conclusion. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      ∃ wire : WrappedDeBruijnVertex 1 4 → Option (ZMod 2),
        (∀ w, ∀ s < (1 + 1) ^ 2,
          wire (wrappedDeBruijnRoute dir ⟨w, (0 : Fin 5)⟩ s) =
            some (dir (wrappedDeBruijnRoute dir ⟨w, 0⟩ s))) ∧
          ∃ color₀ color₁ : WrappedDeBruijnVertex 1 4 → Bool,
            color₀ ⟨![0, 0], 0⟩ = false ∧ color₀ ⟨![0, 1], 0⟩ = true ∧
              color₁ ⟨![0, 0], 0⟩ = true ∧ color₁ ⟨![0, 1], 0⟩ = false ∧
              (∀ v, (wrappedDeBruijnWireInstance Bool 1 4 wire).Valid color₀ v) ∧
              (∀ v, (wrappedDeBruijnWireInstance Bool 1 4 wire).Valid color₁ v) ∧
              color₀ (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ ((1 + 1) ^ 2)) = false ∧
              color₀ (wrappedDeBruijnRoute dir ⟨![0, 1], 0⟩ ((1 + 1) ^ 2)) = true ∧
              color₁ (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ ((1 + 1) ^ 2)) = true ∧
              color₁ (wrappedDeBruijnRoute dir ⟨![0, 1], 0⟩ ((1 + 1) ^ 2)) = false ∧
              (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ ((1 + 1) ^ 2)).word = ![0, 1] ∧
              (wrappedDeBruijnRoute dir ⟨![0, 1], 0⟩ ((1 + 1) ^ 2)).word = ![0, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, wire, hon, _hoff, hroute, hcolor⟩ :=
    exists_color_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (0 : Fin 5) (by decide)
  obtain ⟨color₀, hsrc₀, hvalid₀, hend₀⟩ := hcolor (fun w => decide (w = ![0, 1]))
  obtain ⟨color₁, hsrc₁, hvalid₁, hend₁⟩ := hcolor (fun w => decide (w = ![0, 0]))
  refine ⟨dir, wire, hon, color₀, color₁, ?_, ?_, ?_, ?_, hvalid₀, hvalid₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc₀ ![0, 0]]
    decide
  · rw [hsrc₀ ![0, 1]]
    decide
  · rw [hsrc₁ ![0, 0]]
    decide
  · rw [hsrc₁ ![0, 1]]
    decide
  · rw [hend₀ ![0, 0]]
    decide
  · rw [hend₀ ![0, 1]]
    decide
  · rw [hend₁ ![0, 0]]
    decide
  · rw [hend₁ ![0, 1]]
    decide
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]

/-- Four layers (`m = 3`) still route this swap, and `(k + 1) ^ 2 = m + 1`. The endpoint is
back on layer `0`, so a wire on each earlier step identifies the colors of `00` and `01`. The
bound `(k + 1) ^ 2 ≤ m` cannot be relaxed to `m + 1`. -/
example :
    ¬ ∃ dir : WrappedDeBruijnVertex 1 3 → ZMod 2,
      ∃ wire : WrappedDeBruijnVertex 1 3 → Option (ZMod 2),
        (∀ w, ∀ s < (1 + 1) ^ 2,
          wire (wrappedDeBruijnRoute dir ⟨w, (0 : Fin 4)⟩ s) =
            some (dir (wrappedDeBruijnRoute dir ⟨w, 0⟩ s))) ∧
          (∀ w, (wrappedDeBruijnRoute dir ⟨w, 0⟩ ((1 + 1) ^ 2)).word =
            (Equiv.swap ![0, 0] ![0, 1] : Equiv.Perm (Fin 2 → ZMod 2)) w) ∧
          ∀ val : (Fin 2 → ZMod 2) → Bool,
            ∃ color : WrappedDeBruijnVertex 1 3 → Bool,
              (∀ w, color ⟨w, 0⟩ = val w) ∧
                ∀ v, (wrappedDeBruijnWireInstance Bool 1 3 wire).Valid color v := by
  rintro ⟨dir, _wire, hon, hroute, hcolor⟩
  obtain ⟨color, hsrc, hvalid⟩ := hcolor (fun w => decide (w = ![0, 1]))
  have hpow : (1 + 1) ^ 2 = 4 := by decide
  have hconst : color (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4) = color ⟨![0, 0], 0⟩ :=
    color_wrappedDeBruijnRoute_eq
      (fun s hs => by
        have hs' : s < (1 + 1) ^ 2 := by simpa [hpow] using hs
        simpa [hpow] using hon ![0, 0] s hs')
      (fun s _ => hvalid (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ s))
  have hlayer : (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4).layer = 0 := by
    apply Fin.ext
    rw [val_wrappedDeBruijnRoute_layer]
    decide
  have hword : (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4).word = ![0, 1] := by
    have h := hroute ![0, 0]
    rw [hpow] at h
    simpa [Equiv.swap_apply_left] using h
  have hvertex : wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4 = ⟨![0, 1], 0⟩ :=
    WrappedDeBruijnVertex.ext hword hlayer
  rw [hvertex, hsrc ![0, 1], hsrc ![0, 0]] at hconst
  exact absurd hconst (by decide)

/-- The same swap from layer `2` on `m = 4`. The four steps visit layers `2, 3, 4, 0`. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      (wrappedDeBruijnRoute dir ⟨![0, 0], 2⟩ 4).word = ![0, 1] ∧
      (wrappedDeBruijnRoute dir ⟨![0, 1], 2⟩ 4).word = ![0, 0] ∧
      (wrappedDeBruijnRoute dir ⟨![1, 0], 2⟩ 4).word = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (2 : Fin 5) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Four layers (`m = 3`) are enough for four steps from layer `0`. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 3 → ZMod 2,
      (wrappedDeBruijnRoute dir ⟨![0, 0], 0⟩ 4).word = ![0, 1] ∧
      (wrappedDeBruijnRoute dir ⟨![0, 1], 0⟩ 4).word = ![0, 0] ∧
      (wrappedDeBruijnRoute dir ⟨![1, 0], 0⟩ 4).word = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 3) π (0 : Fin 4) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Width one on a single layer: one step swaps the two words. -/
example :
    ∃ dir : WrappedDeBruijnVertex 0 0 → ZMod 2,
      (wrappedDeBruijnRoute dir ⟨![0], 0⟩ 1).word = ![1] ∧
      (wrappedDeBruijnRoute dir ⟨![1], 0⟩ 1).word = ![0] := by
  let π : Equiv.Perm (Fin 1 → ZMod 2) := Equiv.swap ![0] ![1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 0) (m := 0) π (0 : Fin 1) (by decide)
  refine ⟨dir, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![1]

/-- Two gates exchange both wires. The edge into the other gate also checks that the port
bits have the stated meaning at the end of the routing segment. -/
private example :
    ∃ dir : WrappedDeBruijnVertex 2 10 → ZMod 2,
      ∀ p : (Fin 1 → ZMod 2) × ZMod 2,
        wrappedDeBruijnSuccessor p.2
          (wrappedDeBruijnRoute dir
            (wrappedDeBruijnSuccessor p.2 ⟨wrappedDeBruijnGateWord 1 p.1, 10⟩) 9) =
          ⟨wrappedDeBruijnGateWord 1 (fun i => p.1 i + 1), 10⟩ := by
  let swap : ((Fin 1 → ZMod 2) × ZMod 2) ↪ ((Fin 1 → ZMod 2) × ZMod 2) :=
    ((Equiv.addRight (1 : Fin 1 → ZMod 2)).prodCongr (.refl _)).toEmbedding
  obtain ⟨dir, hroute, _⟩ := exists_wrappedDeBruijnRoute_gatePorts
    (m := 10) (Function.Embedding.refl _) swap (by decide)
  refine ⟨dir, fun p => ?_⟩
  have hin : wrappedDeBruijnSuccessor p.2 ⟨wrappedDeBruijnGateWord 1 p.1, (10 : Fin 11)⟩ =
      ⟨wrappedDeBruijnGateInputWord 1 p, 0⟩ :=
    WrappedDeBruijnVertex.ext (wrappedDeBruijnWordStep_gateWord p) rfl
  have hend : wrappedDeBruijnRoute dir ⟨wrappedDeBruijnGateInputWord 1 p, 0⟩ 9 =
      ⟨wrappedDeBruijnGateOutputWord 1 (swap p), 9⟩ := hroute p
  rw [hin, hend]
  exact WrappedDeBruijnVertex.ext (wrappedDeBruijnWordStep_gateOutputWord (swap p)) rfl

/-- One gate computes `a && !b` from two free labels on the verifier's padded clock. The same
CNF admits `true, false` with output `true`, rejects two false inputs with output `true`, and
rejects the gate-consistent all-false assignment at the designated output. -/
private example :
    let m := wrappedDeBruijnClockOrder 18
    let good : (Fin 2 → ZMod 2) → Bool := fun w => decide (w = ![0, 0] ∨ w = ![1, 1])
    let bad : (Fin 2 → ZMod 2) → Bool := fun w => decide (w = ![1, 1])
    ∃ clauses : List (WrappedDeBruijnClause 3 m),
      (∃ color, (∀ w, color ⟨wrappedDeBruijnGateWord 2 w, Fin.last m⟩ = good w) ∧
        (wrappedDeBruijnCNFOfClauses clauses).eval color = true) ∧
      ¬ (∃ color, (∀ w, color ⟨wrappedDeBruijnGateWord 2 w, Fin.last m⟩ = bad w) ∧
        (wrappedDeBruijnCNFOfClauses clauses).eval color = true) ∧
      ¬ (∃ color, (∀ w, color ⟨wrappedDeBruijnGateWord 2 w, Fin.last m⟩ = false) ∧
        (wrappedDeBruijnCNFOfClauses clauses).eval color = true) := by
  let gate : (Fin 2 → ZMod 2) → Option (Bool → Bool → Bool) := fun w =>
    if w = ![1, 1] then some (fun a b => a && !b) else none
  have hlabel (g : {g // (gate g).isSome}) : g.val = ![1, 1] := by
    have h := g.property
    by_contra hne
    simp [gate, hne] at h
  let supply : ({g // (gate g).isSome} × ZMod 2) ↪ ((Fin 2 → ZMod 2) × ZMod 2) :=
    ⟨fun p => (![0, p.2], p.2), fun p q h =>
      Prod.ext (Subtype.ext ((hlabel p.1).trans (hlabel q.1).symm))
        (congrArg (fun z : (Fin 2 → ZMod 2) × ZMod 2 => z.2) h)⟩
  intro m good bad
  have hm : 17 ≤ m := by
    obtain ⟨_, _, _, _, _, horder, hlo, _⟩ := wrappedDeBruijnClockTail_spec 18
    rw [horder] at hlo
    change 18 ≤ m + 1 at hlo
    omega
  obtain ⟨clauses, _, hcolor⟩ := exists_wrappedDeBruijnCNF_gatePorts gate supply ![1, 1] hm
  refine ⟨clauses, (hcolor _).mpr ⟨?_, by decide⟩, ?_, fun hoff => Bool.false_ne_true
    ((hcolor (fun _ => false)).mp hoff).2⟩
  · intro g f hf
    have hg : g = ![1, 1] := hlabel ⟨g, by simp [hf]⟩
    subst g
    have he : (fun a b => a && !b) = f := by simpa [gate] using hf
    subst f
    rfl
  · intro hbad
    have h := ((hcolor _).mp hbad).1 (![1, 1] : Fin 2 → ZMod 2) (fun a b => a && !b)
      (by simp [gate])
    exact Bool.false_ne_true h.symm

end CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule
