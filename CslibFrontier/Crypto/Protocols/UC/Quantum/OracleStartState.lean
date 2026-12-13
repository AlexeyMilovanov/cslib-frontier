/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.PureState
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleEmbedding

/-!
# Appending a zero register to a pure caller state

The basis embedding for fresh wires agrees with the density-state initialization of
`QMachine.run`. This identifies the initial vector in a compressed execution with the
caller state embedded beside the empty database.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Matrix Finset

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The basis states with `b` fresh wires at `0` appended. -/
@[expose]
def zeroExtEmb {a : ℕ} (b : ℕ) : (Fin a → Bool) × Ref ↪ (Fin (a + b) → Bool) × Ref :=
  ⟨Prod.map (zeroIndex b) id, (zeroIndex_injective b).prodMap Function.injective_id⟩

/-- **A vector with `b` fresh wires at `0`** appended to its wires. -/
@[expose]
noncomputable def zeroExtVec {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    EuclideanSpace ℂ ((Fin (a + b) → Bool) × Ref) :=
  embedVec (zeroExtEmb b) ψ

theorem norm_zeroExtVec {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    ‖zeroExtVec b ψ‖ = ‖ψ‖ :=
  norm_embedVec ψ

theorem toEuclideanLin_embedMatrix_zeroIndex {a : ℕ} (b : ℕ)
    (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    (embedMatrix (Prod.map (zeroIndex (a := a) b) (id : Ref → Ref))).toEuclideanLin ψ =
      zeroExtVec b ψ := by
  ext w
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, embedMatrix, ite_mul,
    one_mul, zero_mul]
  by_cases hw : ∃ p, zeroExtEmb b p = w
  · obtain ⟨p, rfl⟩ := hw
    rw [zeroExtVec, embedVec_apply_embed, Finset.sum_eq_single p]
    · exact ite_eq_left rfl
    · intro p' _ hp'
      exact ite_eq_right fun h => hp' ((zeroExtEmb b).injective h).symm
    · simp
  · rw [zeroExtVec, embedVec_apply_of_not ψ hw]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hw ⟨p, h.symm⟩

/-- **Zero-extending a pure state** (`zeroExtend`, as `QMachine.run` uses it): the pure state of
the vector with the fresh wires at `0`. -/
theorem zeroExtend_pureDeviceState {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref))
    (hψ : ‖ψ‖ = 1) :
    zeroExtend (pureDeviceState ψ hψ) b =
      pureDeviceState (zeroExtVec b ψ) ((norm_zeroExtVec b ψ).trans hψ) := by
  apply DeviceState.ext
  · change densityConj _ (pureState _) = pureState _
    rw [densityConj_pureState, toEuclideanLin_embedMatrix_zeroIndex]
  · rfl

private theorem wires_equiv_inl {A B : Type} [Wires A] [Wires B] (w : A) :
    Wires.equiv (W := A ⊕ B) (Sum.inl w) = Fin.castAdd (Wires.card B) (Wires.equiv w) :=
  rfl

section Joint

open OracleHistory

variable {X : Type} {n : ℕ} {O : Type} [Wires O] (L : DBLayout O X n)

variable (WZ : Type) [Wires WZ]

/-- The oracle register occupies the right summand of a hosted client's wires. -/
@[expose]
noncomputable def jointLayout : DBLayout (WZ ⊕ O) X n :=
  L.map Function.Embedding.inr

/-- The client wires in the table execution embed in the compressed execution. -/
@[expose]
def progEmb : WZ ⊕ Empty ↪ WZ ⊕ O :=
  Function.Embedding.sumMap (Function.Embedding.refl WZ) Function.Embedding.ofIsEmpty

/-- The lifted client wires avoid the database and read scratch. -/
theorem avoids_progEmb : (jointLayout L WZ).Avoids (progEmb WZ) := by
  rintro (w | e)
  · exact ⟨fun _ => Sum.inl_ne_inr, fun _ => Sum.inl_ne_inr⟩
  · exact e.elim

variable {WZ}

/-- The program's wires of the table oracle's joint register sit first in the compressed
oracle's. -/
private theorem progPos_progEmb (i : Fin (Wires.card WZ)) :
    progPos (progEmb (O := O) WZ) (Fin.castAdd 0 i) =
      Fin.castAdd (Wires.card O) i := by
  have h1 : Wires.equiv (W := WZ ⊕ Empty) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) =
      Fin.castAdd 0 i := by
    rw [wires_equiv_inl, Equiv.apply_symm_apply]
    rfl
  rw [← h1, progPos_equiv]
  change Wires.equiv (W := WZ ⊕ O) (Sum.inl ((Wires.equiv (W := WZ)).symm i)) = _
  rw [wires_equiv_inl, Equiv.apply_symm_apply]

omit [Fintype Ref] [DecidableEq Ref] in
/-- **The program's register alone, in the compressed oracle's joint register**: its wires
first, every other wire `0`. -/
private theorem devEmb_progEmb (zW : Fin (Wires.card (WZ ⊕ Empty)) → Bool) (r : Ref) :
    DBLayout.devEmb Ref (jointLayout L WZ) (progEmb WZ) (zW, r) =
      (zeroIndex (Wires.card O)
        (fun i : Fin (Wires.card WZ) => zW (Fin.castAdd 0 i)), r) := by
  refine Prod.ext ?_ rfl
  funext j
  change DBLayout.assemble (jointLayout L WZ) (progEmb WZ) zW (dbEmbed X n fun _ => none) j = _
  induction j using Fin.addCases with
  | left i =>
    have h := DBLayout.assemble_progPos (jointLayout L WZ) (progEmb WZ) zW
      (dbEmbed X n fun _ => none) (Fin.castAdd 0 i)
    rw [progPos_progEmb] at h
    rw [h]
    exact (Fin.append_left (fun i => zW (Fin.castAdd 0 i)) (fun _ => false) i).symm
  | right k =>
    by_cases hdb : ∃ p, (jointLayout L WZ).dbPos p = Fin.natAdd _ k
    · obtain ⟨p, hp⟩ := hdb
      rw [← hp, (avoids_progEmb L WZ).assemble_dbPos, hp]
      simp [zeroIndex]
    · rw [DBLayout.assemble_of_not _ _ _ _ _ hdb]
      · simp [zeroIndex]
      · rintro ⟨i, hi⟩
        rw [show i = Fin.castAdd 0 (i : Fin (Wires.card WZ)) from rfl, progPos_progEmb] at hi
        exact absurd (congrArg Fin.val hi) (by simp; omega)

/-- **The bridge's start state is the compressed oracle's**: the program's state with the table
oracle's (empty) register, embedded with every other wire `0`, is the program's state with the
compressed oracle's register at `0`. -/
theorem embedVec_devEmb_zeroExtVec (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) :
    embedVec (DBLayout.devEmb Ref (jointLayout L WZ) (progEmb WZ))
        (zeroExtVec (Wires.card Empty) ψ) =
      zeroExtVec (Wires.card O) ψ := by
  ext ⟨z, r⟩
  by_cases hz : ∃ x, zeroIndex (Wires.card O) x = z
  · obtain ⟨x, rfl⟩ := hz
    have h1 : ((zeroIndex (Wires.card O) x, r) :
        ClosedDev (WZ ⊕ O) Ref) =
        DBLayout.devEmb Ref (jointLayout L WZ) (progEmb WZ)
          (zeroIndex (Wires.card Empty) x, r) := by
      rw [devEmb_progEmb]
      congr 2
      funext i
      exact (Fin.append_left x (fun _ => false) i).symm
    have hR : (zeroExtVec (Wires.card O) ψ).ofLp
        (zeroIndex (Wires.card O) x, r) = ψ.ofLp (x, r) :=
      embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
    rw [hR, h1, embedVec_apply_embed]
    exact embedVec_apply_embed (e := zeroExtEmb _) ψ (x, r)
  · rw [embedVec_apply_of_not, zeroExtVec, embedVec_apply_of_not]
    · rintro ⟨⟨x, r'⟩, h⟩
      exact hz ⟨x, congrArg Prod.fst h⟩
    · rintro ⟨⟨zW, r'⟩, h⟩
      rw [devEmb_progEmb] at h
      exact hz ⟨_, congrArg Prod.fst h⟩

end Joint

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout
