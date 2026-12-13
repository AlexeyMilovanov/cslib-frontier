/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleEmbedding

/-!
# The typed table isometry on a routed oracle's wires

The value at each address has its own injective encoding. The isometry sends a purified table
to the compressed database of [Zhandry2019], then places each register in its encoded subspace
beside the caller's wires.

## Main results

* `DBLayout.norm_typedBridge` shows that this placement preserves the norm.
* `DBLayout.typedBridge_allPlus` identifies the initial uniform table with empty registers.
* `DBLayout.typedBridge_query` intertwines a placed coherent query and the table-controlled XOR.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout.DBLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Matrix Finset

open Cslib.Quantum.TableRegister

open scoped Kronecker

variable {W : Type} [Wires W] {V : Type} [Wires V] {X : Type} {n : ℕ}
  {L : DBLayout V X n} {ι : W ↪ V} {A : X → Type} (Ref : Type)
  (enc : (x : X) → A x ↪ (Fin n → Bool))

/-- **The embedding of the basis states** of the program's register with the reference, next to a
database, into the register of `V`: the program's wires on `ι`, the database on the database wires
in the dense layout, and every other wire `0`. -/
@[expose]
noncomputable def typedBridgeEmb (hι : L.Avoids ι) :
    ClosedDev W Ref × Database A ↪ ClosedDev V Ref where
  toFun p :=
    (L.assemble ι (callerBits (W := W) Ref p) (typedDbEmbed enc p.2),
      callerRef (W := W) Ref p)
  inj' := by
    rintro ⟨⟨z, r⟩, b⟩ ⟨⟨z', r'⟩, b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hz : z = z' := by
      rw [← L.assemble_comp_progPos ι z (typedDbEmbed enc b), h1, L.assemble_comp_progPos]
    have hb : b = b' := (typedDbEmbed enc).injective (by
      rw [← hι.dbWires_assemble z (typedDbEmbed enc b), h1, hι.dbWires_assemble])
    rw [hz, hb]

theorem typedBridgeEmb_apply (hι : L.Avoids ι) (p : ClosedDev W Ref × Database A) :
    typedBridgeEmb Ref enc hι p =
      (L.assemble ι (callerBits (W := W) Ref p) (typedDbEmbed enc p.2),
      callerRef (W := W) Ref p) :=
  rfl

/-- A basis state that is `0` off the program's wires and the database wires, and whose database
wires are valid, is in the range of the embedding. -/
theorem Avoids.exists_typedBridgeEmb_eq (hι : L.Avoids ι) {c : ClosedDev V Ref}
    (h0 : ∀ j, (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → c.1 j = false)
    (hb : ∃ b, typedDbEmbed enc b = L.dbWires c.1) : ∃ p, typedBridgeEmb Ref enc hι p = c := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨((c.1 ∘ progPos ι, c.2), b), ?_⟩
  rw [typedBridgeEmb_apply, hb, ← hι.eq_assemble h0]

/-- A basis state that agrees with an assembled one off a set `S` of positions, is `0` on the
positions of `S` off the program's wires and the database wires, and whose database wires are
valid, is in the range of the embedding. -/
theorem Avoids.exists_typedBridgeEmb_eq_of_agree (hι : L.Avoids ι) {c : ClosedDev V Ref}
    {zW : Fin (Wires.card W) → Bool} {y : DenseWires X n} (S : Fin (Wires.card V) → Prop)
    (hS : ∀ j, S j → (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → c.1 j = false)
    (hag : ∀ j, ¬S j → c.1 j = L.assemble ι zW y j)
    (hb : ∃ b, typedDbEmbed enc b = L.dbWires c.1) : ∃ p, typedBridgeEmb Ref enc hι p = c :=
  hι.exists_typedBridgeEmb_eq Ref enc (fun j h1 h2 => by
    by_cases hj : S j
    · exact hS j hj h1 h2
    · rw [hag j hj, L.assemble_of_not ι _ _ h1 h2]) hb

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  [∀ x, Nonempty (A x)] [Fintype Ref] [DecidableEq Ref]

/-- Compression of a purified typed table, followed by placement on the oracle's wires. -/
@[expose]
noncomputable def typedBridge (hι : L.Avoids ι) :
    EuclideanSpace ℂ (ClosedDev W Ref × Table A) →ₗ[ℂ] EuclideanSpace ℂ (ClosedDev V Ref) :=
  (embedVecLin (typedBridgeEmb Ref enc hι)).comp (J (ClosedDev W Ref) A).toEuclideanLin

/-- The placement of the typed compressed table preserves the norm of every joint state. -/
theorem norm_typedBridge (hι : L.Avoids ι) (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) :
    ‖typedBridge Ref enc hι φ‖ = ‖φ‖ := by
  change ‖embedVec _ ((J _ A).toEuclideanLin φ)‖ = ‖φ‖
  rw [norm_embedVec, norm_J_apply]

/-- The uniform table maps to the empty database with zero scratch. -/
theorem typedBridge_allPlus (hι : L.Avoids ι) (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) :
    typedBridge Ref enc hι (PurifiedOracle.allPlus ψ) = embedVec (devEmb Ref L ι) ψ := by
  change embedVec _ ((J _ A).toEuclideanLin _) = _
  rw [J_allPlus, initDB]
  exact embedVec_prodState_single _ _ _ (fun _ => rfl) ψ

omit [∀ x, Nonempty (A x)] in
/-- A placed operator acting inside the encoded subspace intertwines through compression if its
abstract action intertwines through `J`. -/
theorem typedBridge_intertwine (hι : L.Avoids ι)
    {B : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    {M : Matrix (ClosedDev W Ref × Database A) (ClosedDev W Ref × Database A) ℂ}
    {K : Matrix (ClosedDev W Ref × Table A)
      (ClosedDev W Ref × Table A) ℂ}
    (h1 : ∀ p p', B (typedBridgeEmb Ref enc hι p) (typedBridgeEmb Ref enc hι p') = M p p')
    (h2 : ∀ (c : EmbCompl (typedBridgeEmb Ref enc hι)) p',
      B c.val (typedBridgeEmb Ref enc hι p') = 0)
    (hMJ : M * J (ClosedDev W Ref) A =
      J (ClosedDev W Ref) A * K)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) :
    B.toEuclideanLin (typedBridge Ref enc hι φ) = typedBridge Ref enc hι (K.toEuclideanLin φ) := by
  change B.toEuclideanLin (embedVec _ ((J _ A).toEuclideanLin φ)) =
    embedVec _ ((J _ A).toEuclideanLin (K.toEuclideanLin φ))
  rw [toEuclideanLin_embedVec_of_apply h1 h2]
  exact congrArg (embedVec _) (by
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun A : Matrix _ _ ℂ => A.toEuclideanLin φ) hMJ)

omit [DecidableEq X] [∀ x, Nonempty (A x)] [∀ x, Fintype (A x)] [Fintype Ref] in
private theorem placedGate_typedBridgeEmb (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (p p' : ClosedDev W Ref × Database A) :
    placedGate Ref (w.trans ι) U (typedBridgeEmb Ref enc hι p) (typedBridgeEmb Ref enc hι p') =
      onDevice (W := fun x => Option (A x)) (placedGate Ref w U) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  have key := hι.assemble_agree_iff (w.trans (Wires.equiv (W := W)).toEmbedding) z z'
    (typedDbEmbed enc b) (typedDbEmbed enc b')
  rw [typedBridgeEmb_apply, typedBridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedGate, kronecker_apply, trans_equiv_eq, place_apply, onDevice, kronecker_apply,
    placedGate, kronecker_apply, place_apply, L.assemble_comp_trans, L.assemble_comp_trans]
  split_ifs with h1 h2 h2
  · obtain ⟨-, hdb⟩ := key.1 h1
    rw [(typedDbEmbed enc).injective hdb, Matrix.one_apply_eq, mul_one]
  · exact absurd (key.1 h1).1 h2
  · by_cases hb : b = b'
    · exact absurd (key.2 ⟨h2, by rw [hb]⟩) h1
    · rw [Matrix.one_apply_ne hb, mul_zero, zero_mul]
  · simp

omit [Fintype X] [DecidableEq X] [∀ x, Nonempty (A x)] [∀ x, Fintype (A x)]
  [∀ x, DecidableEq (A x)] [Fintype Ref] in
private theorem placedGate_typedCompl (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (c : EmbCompl (typedBridgeEmb Ref enc hι)) (p' : ClosedDev W Ref × Database A) :
    placedGate Ref (w.trans ι) U c.val (typedBridgeEmb Ref enc hι p') = 0 := by
  obtain ⟨⟨zc, rc⟩, hc⟩ := c
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  by_contra hne
  apply hc
  rw [typedBridgeEmb_apply, placedGate, kronecker_apply, trans_equiv_eq, place_apply] at hne
  dsimp only [callerBits, callerRef] at hne
  split_ifs at hne with hag
  · refine hι.exists_typedBridgeEmb_eq_of_agree Ref enc
      (fun j => ∃ i, ((w.trans (Wires.equiv (W := W)).toEmbedding).trans (progPos ι)) i = j)
      ?_ hag ⟨b', ?_⟩
    · rintro j ⟨i, rfl⟩ h1 -
      exact absurd ⟨_, (Function.Embedding.trans_apply _ _ _).symm⟩ h1
    · funext x i
      refine ((hag (L.dbPos (x, i)) ?_).trans (hι.assemble_dbPos z' _ (x, i))).symm
      rintro ⟨i', hi'⟩
      exact hι.progPos_ne_dbPos _ (x, i) ((Function.Embedding.trans_apply _ _ _).symm.trans hi')
  · exact absurd (zero_mul _) hne

omit [∀ x, Nonempty (A x)] in
/-- A gate on the caller's wires commutes with the typed bridge. -/
theorem typedBridge_same (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) :
    (placedGate Ref (w.trans ι) U).toEuclideanLin (typedBridge Ref enc hι φ) =
      typedBridge Ref enc hι ((onDevice (placedGate Ref w U)).toEuclideanLin φ) :=
  typedBridge_intertwine Ref enc hι (placedGate_typedBridgeEmb Ref enc hι w U)
    (placedGate_typedCompl Ref enc hι w U) (onDevice_mul_J _) φ

omit [DecidableEq X] [∀ x, Nonempty (A x)] [∀ x, Fintype (A x)] [Fintype Ref] in
private theorem placedOutcome_typedBridgeEmb (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W)
    (x : Fin k → Bool) (p p' : ClosedDev W Ref × Database A) :
    placedOutcome Ref (w.trans ι) x (typedBridgeEmb Ref enc hι p) (typedBridgeEmb Ref enc hι p') =
      onDevice (W := fun x => Option (A x)) (placedOutcome Ref w x) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  rw [typedBridgeEmb_apply, typedBridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal, onDevice, kronecker_apply,
    placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal]
  simp only [diagonal_apply, trans_equiv_eq, L.assemble_comp_trans]
  by_cases hz : z = z'
  · subst hz
    by_cases hb : b = b'
    · subst hb
      simp
    · have hne : L.assemble ι z (typedDbEmbed enc b) ≠ L.assemble ι z (typedDbEmbed enc b') :=
        fun h => hb ((typedDbEmbed enc).injective (by
          rw [← hι.dbWires_assemble z (typedDbEmbed enc b), h, hι.dbWires_assemble]))
      simp [hne, hb]
  · have hne : L.assemble ι z (typedDbEmbed enc b) ≠ L.assemble ι z' (typedDbEmbed enc b') :=
      fun h => hz (by
        rw [← L.assemble_comp_progPos ι z (typedDbEmbed enc b), h, L.assemble_comp_progPos])
    simp [hne, hz]

omit [∀ x, Nonempty (A x)] in
/-- Each measured outcome on the caller's wires commutes with the typed bridge. -/
theorem typedBridge_measure (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (x : Fin k → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) :
    (placedOutcome Ref (w.trans ι) x).toEuclideanLin (typedBridge Ref enc hι φ) =
      typedBridge Ref enc hι ((onDevice (placedOutcome Ref w x)).toEuclideanLin φ) := by
  refine typedBridge_intertwine Ref enc hι (placedOutcome_typedBridgeEmb Ref enc hι w x)
    (fun c p' => ?_) (onDevice_mul_J _) φ
  rw [placedOutcome_eq, outcomeProjection_eq_diagonal]
  exact diagonal_apply_ne _ fun h => c.property ⟨p', h.symm⟩

section Query

variable {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}

omit [DecidableEq X] [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
private theorem typedQueryWiresEquiv_assemble (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (zW : Fin (Wires.card W) → Bool)
    (b : Database A) :
    queryWiresEquiv X a n (L.assemble ι zW (typedDbEmbed enc b) ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding)) =
      typedCtrlDbEmbed ((Fin n → Bool) × Unit) (Fin a → Bool) enc
        ((addrOutEquiv a n (zW ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))).1,
          (addrOutEquiv a n (zW ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))).2, b) := by
  have hdb := L.queryWiresEquiv_comp_queryEmb (aw.trans ι) (ow.trans ι) hq
    (L.assemble ι zW (typedDbEmbed enc b))
  rw [hι.dbWires_assemble] at hdb
  have hpos : ∀ i : Fin (a + n), L.assemble ι zW (typedDbEmbed enc b)
      (Wires.equiv (W := V) (L.queryEmb (aw.trans ι) (ow.trans ι) hq (Fin.castAdd _ i))) =
      zW (Wires.equiv (W := W) (appendEmb aw ow hq.ne_of_trans i)) := by
    intro i
    rw [L.queryEmb_castAdd hq, ← progPos_equiv, assemble_progPos]
  exact Prod.ext (funext fun i => hpos (Fin.castAdd n i))
    (Prod.ext (Prod.ext (funext fun i => hpos (Fin.natAdd a i)) rfl) hdb)

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  [∀ x, Nonempty (A x)] in
/-- On an encoded database, the classical query made by the typed compression procedure is
the query to the bit strings stored in its occupied cells. -/
private theorem coe_encodedDbQueryGate (addr : (Fin a → Bool) → Option X) (b : Database A) :
    (dbQueryGate addr (fun x => (b x).map (enc x)) : Matrix _ _ ℂ) =
      (dbQuery addr (fun _ x => typedXorCtrl Unit (enc x)) (fun _ => 1) b).submatrix
        (addrOutEquiv a n) (addrOutEquiv a n) := by
  rw [coe_dbQueryGate]
  unfold dbQuery
  congr 2
  funext c
  cases hc : addr c with
  | none => rfl
  | some x =>
    change typedXorCtrl Unit (Function.Embedding.refl _) ((b x).map (enc x)) =
      typedXorCtrl Unit (enc x) (b x)
    cases b x <;> rfl

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  [∀ x, Nonempty (A x)] in
private theorem typedTableGate_eq (addr : (Fin a → Bool) → Option X) (T : Table A) :
    xorGate (typedTableAnswer enc addr T) =
      dbQueryGate addr (fun x => (some (T x)).map (enc x)) := by
  rfl

private theorem placedGate_typedQuery_bridgeEmb (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
    (p p' : ClosedDev W Ref × Database A) :
    placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq) (typedQueryGate enc addr)
        (typedBridgeEmb Ref enc hι p) (typedBridgeEmb Ref enc hι p') =
      (FAllD (ClosedDev W Ref) A *
        ctrl (fun b : Database A => placedGate Ref (appendEmb aw ow hq.ne_of_trans)
          (dbQueryGate addr (fun x => (b x).map (enc x)))) *
        FAllD (ClosedDev W Ref) A) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  have hcond : (∀ j, (¬∃ i, ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans
        (Wires.equiv (W := V)).toEmbedding) i = j) →
        L.assemble ι z (typedDbEmbed enc b) j = L.assemble ι z' (typedDbEmbed enc b') j) ↔
      ∀ j, (¬∃ i, ((appendEmb aw ow hq.ne_of_trans).trans (Wires.equiv (W := W)).toEmbedding) i =
        j) → z j = z' j := by
    rw [← hι.assemble_agree_db_iff _ z z' (typedDbEmbed enc b) (typedDbEmbed enc b')]
    exact forall_congr' fun j => imp_congr_left (not_congr (exists_queryPos_iff hq j))
  have hentry : (typedQueryGate enc addr : Matrix _ _ ℂ)
      (L.assemble ι z (typedDbEmbed enc b) ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding))
      (L.assemble ι z' (typedDbEmbed enc b') ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding)) =
      ∑ b₁, FAll A b b₁ *
        dbQuery (V := A) addr (fun _ x => typedXorCtrl Unit (enc x)) (fun _ => 1) b₁
          (addrOutEquiv a n (z ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)))
          (addrOutEquiv a n (z' ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))) *
        FAll A b₁ b' := by
    rw [typedQueryGate_coe, submatrix_apply, typedQueryWiresEquiv_assemble enc hι,
      typedQueryWiresEquiv_assemble enc hι, typedDenseQuery, embedOp, blockEmbed_apply_embed]
    change tableQuery (V := A) addr (fun _ x => typedXorCtrl Unit (enc x))
      (fun _ => 1) (addrOutEquiv a n (z ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)), b)
        (addrOutEquiv a n (z' ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)), b') = _
    rw [tableQuery_eq, FAllD_mul_ctrl_mul_FAllD_apply]
  rw [typedBridgeEmb_apply, typedBridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedGate, kronecker_apply, place_apply, FAllD_mul_ctrl_mul_FAllD_apply]
  simp only [placedGate, kronecker_apply, place_apply]
  by_cases hw : ∀ j, (¬∃ i, ((appendEmb aw ow hq.ne_of_trans).trans
      (Wires.equiv (W := W)).toEmbedding) i = j) → z j = z' j
  · rw [ite_eq_left (hcond.2 hw), hentry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [ite_eq_left hw, coe_encodedDbQueryGate, submatrix_apply]
    ring
  · rw [ite_eq_right (mt hcond.1 hw), zero_mul]
    refine (Finset.sum_eq_zero fun b₁ _ => ?_).symm
    rw [ite_eq_right hw, zero_mul, mul_zero, zero_mul]

omit [Fintype Ref] in
private theorem placedGate_typedQuery_compl (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
    (c : EmbCompl (typedBridgeEmb Ref enc hι)) (p' : ClosedDev W Ref × Database A) :
    placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq) (typedQueryGate enc addr) c.val
      (typedBridgeEmb Ref enc hι p') = 0 := by
  obtain ⟨⟨zc, rc⟩, hc⟩ := c
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  by_contra hne
  apply hc
  rw [typedBridgeEmb_apply, placedGate, kronecker_apply, place_apply] at hne
  dsimp only [callerBits, callerRef] at hne
  split_ifs at hne with hag
  · have hq0 := left_ne_zero_of_mul hne
    rw [typedQueryGate_coe, submatrix_apply, typedQueryWiresEquiv_assemble enc hι,
      typedDenseQuery, embedOp] at hq0
    have hrange : ∃ u, typedCtrlDbEmbed ((Fin n → Bool) × Unit) (Fin a → Bool) enc u =
        queryWiresEquiv X a n (zc ∘
          ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans
            (Wires.equiv (W := V)).toEmbedding)) := by
      by_contra hn
      exact hq0 (blockEmbed_apply_compl_embed _ _ ⟨_, hn⟩ _)
    obtain ⟨u, hu⟩ := hrange
    refine hι.exists_typedBridgeEmb_eq_of_agree Ref enc (fun j => ∃ i, ((L.queryEmb (aw.trans ι)
      (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding) i = j) ?_ hag ⟨u.2.2, ?_⟩
    · intro j hj h1 h2
      rcases (exists_queryPos_iff hq j).1 hj with ⟨i, hi⟩ | hd
      · exact absurd ⟨_, hi⟩ h1
      · exact absurd hd h2
    · have := congrArg (fun q => q.2.2) hu
      simp only [typedCtrlDbEmbed_apply] at this
      rw [this]
      exact L.queryWiresEquiv_comp_queryEmb _ _ hq zc
  · exact absurd (zero_mul _) hne

/-- One step toward the exact execution law. The placed query carries the embedded state
to the embedding of the table query result. This is the wire-level identity used here to
obtain a routed analogue of Don et al. [DonFehrMajenzSchaffner2022, Theorem 4.3, part 1]. -/
theorem typedBridge_query (hι : L.Avoids ι) (hq : L.QueryWires (aw.trans ι) (ow.trans ι))
    (addr : (Fin a → Bool) → Option X)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) :
    (placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq)
      (typedQueryGate enc addr)).toEuclideanLin
        (typedBridge Ref enc hι φ) =
      typedBridge Ref enc hι ((ctrl fun T => placedGate Ref (appendEmb aw ow hq.ne_of_trans)
        (xorGate (typedTableAnswer enc addr T))).toEuclideanLin φ) := by
  simp only [typedTableGate_eq]
  exact typedBridge_intertwine Ref enc hι (placedGate_typedQuery_bridgeEmb Ref enc hι hq addr)
    (placedGate_typedQuery_compl Ref enc hι hq addr) (conj_ctrl_mul_J _) φ

end Query

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout.DBLayout
