/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin

/-!
# Total decoding for fixed finite types

`Turing.MultiTapeTM.Decoder.finite` reads the unary rank used by `encFinite`. It reduces
the word length modulo the cardinality, so decoding is total even on malformed words.
-/

public section

namespace Turing.MultiTapeTM.Decoder

/-- Decode the fixed unary enumeration by word length modulo the positive cardinality. -/
noncomputable def finite (α : Type) [Finite α] [Nonempty α] :
    Decoder (encFinite α) :=
  letI : Fintype α := Fintype.ofFinite α
  { decode := fun w =>
      (Fintype.equivFin α).symm ⟨w.length % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩
    decode_enc := fun a => by
      change (Fintype.equivFin α).symm
        ⟨(encUnary ((Fintype.equivFin α a).val)).length % Fintype.card α, _⟩ = a
      simp only [encUnary_apply, List.length_replicate,
        Nat.mod_eq_of_lt (Fintype.equivFin α a).isLt, Fin.eta, Equiv.symm_apply_apply]
    computable := by
      have hmod : ComputableInPolyTime
          (fun w : List Bool => (⟨w.length % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin (Fintype.card α))) encBits (encFinite (Fin (Fintype.card α))) :=
        (ComputableInPolyTime.unary_finMod Fintype.card_pos
          (encFinite (Fin (Fintype.card α)))).comp ComputableInPolyTime.length_bits
      exact ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin (Fintype.card α)))
        (encOut := encFinite α) (Fintype.equivFin α).symm).comp hmod).exists_degree }

end Turing.MultiTapeTM.Decoder
