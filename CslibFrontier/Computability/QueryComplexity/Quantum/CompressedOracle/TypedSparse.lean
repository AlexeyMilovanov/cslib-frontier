/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout

/-!
# Sparsity of the typed compressed oracle on wires

One coherent query increases the number of occupied database registers by at most one,
for every address decoder and every family of injective value encodings. On the image of the
typed layout this follows from the abstract query bound. The query acts as the identity on
the orthogonal complement. For a classical read the same increase holds separately for each
measured scratch word, since the read gate acts on a single database register.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

variable {X : Type*} [Fintype X] {V : X → Type*} {w : ℕ}

/-- Counting occupied wire registers agrees with counting nonempty typed cells. -/
@[simp] theorem dbSize_dbDec_typedDbEmbed (enc : (x : X) → V x ↪ (Fin w → Bool))
    (b : Database V) : dbSize (dbDec (typedDbEmbed enc b)) = dbSize b := by
  unfold dbSize
  congr 1
  apply filter_congr
  intro x _
  change (regDec (regEmbed w ((b x).map (enc x))) ≠ none) ↔ b x ≠ none
  rw [regDec_regEmbed]
  cases b x <;> simp

variable [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  {Ctrl R : Type*} [Fintype Ctrl] [DecidableEq Ctrl] [Fintype R] [DecidableEq R]

/-- Every nonzero matrix entry of a typed query adds at most one occupied wire register.
The decoder can route any set of addresses to `none`. -/
theorem dbSize_le_of_typedDenseQuery_apply_ne_zero (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : Ctrl → Option X) {i j : Ctrl × (((Fin w → Bool) × R) × DenseWires X w)}
    (h : typedDenseQuery R enc addr i j ≠ 0) :
    dbSize (dbDec (queryDatabase i)) ≤ dbSize (dbDec (queryDatabase j)) + 1 := by
  let e := typedCtrlDbEmbed ((Fin w → Bool) × R) Ctrl enc
  let : DecidableEq (EmbCompl e) := Subtype.instDecidableEq
  obtain ⟨s, rfl⟩ := (embedEquiv e).surjective i
  obtain ⟨t, rfl⟩ := (embedEquiv e).surjective j
  change blockEmbed e (typedXorQuery R enc addr) 1 _ _ ≠ 0 at h
  rcases s with b | c <;> rcases t with b' | c'
  · rw [embedEquiv_inl, embedEquiv_inl, blockEmbed_apply_embed] at h
    simpa [e] using dbSize_le_of_query_apply_ne_zero h
  · rw [embedEquiv_inl, embedEquiv_inr, blockEmbed_apply_embed_compl] at h
    exact (h rfl).elim
  · rw [embedEquiv_inr, embedEquiv_inl, blockEmbed_apply_compl_embed] at h
    exact (h rfl).elim
  · rw [embedEquiv_inr, embedEquiv_inr, blockEmbed_apply_compl, Matrix.one_apply] at h
    split_ifs at h with hh
    · subst c'
      exact Nat.le_succ _
    · exact (h rfl).elim

end Cslib.Quantum.CompressedOracle
