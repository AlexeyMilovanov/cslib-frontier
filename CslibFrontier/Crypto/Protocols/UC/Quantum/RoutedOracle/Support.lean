/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Run
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Sparse

/-!
# Reachable database support of the routed oracle

On every classical history, at the boundary of a linked caller's program, the scratch is zero
and the database is supported on valid typed encodings. After at most `t` oracle activations,
these encodings span a database subspace of dimension
`∑ S, ∏ x ∈ S, |V x|`, where the sum runs over sets of at most `t` addresses.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Quantum.TableRegister
  OracleLayout OracleHistory Matrix Finset

open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {A : X → Type} [∀ x, Fintype (A x)]
  [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] {n : ℕ}
  (enc : (x : X) → A x ↪ (Fin n → Bool))

section Basis

omit [DecidableEq X] [∀ x, Nonempty (A x)] in
/-- The valid encoded database words with at most `t` occupied cells. -/
def sparseBasis (t : ℕ) : Finset (DenseWires X n) :=
  (univ.filter fun b : Database A => dbSize b ≤ t).map (typedDbEmbed enc)

omit [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
theorem mem_sparseBasis (t : ℕ) (w : DenseWires X n) :
    w ∈ sparseBasis enc t ↔ ∃ b : Database A, dbSize b ≤ t ∧ typedDbEmbed enc b = w := by
  simp [sparseBasis]

private def assembleCells (S : Finset X) (v : (x : S) → A x.val) : Database A :=
  fun x => if hx : x ∈ S then some (v ⟨x, hx⟩) else none

omit [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
private theorem occupied_assembleCells (S : Finset X) (v : (x : S) → A x.val) :
    (univ.filter fun x => assembleCells S v x ≠ none) = S := by
  ext x
  by_cases hx : x ∈ S <;> simp [assembleCells, hx]

omit [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
/-- The size of the coordinate basis, also the dimension of its complex coordinate space.
Each occupied address contributes exactly its own number of possible values. -/
theorem card_sparseBasis (t : ℕ) :
    (sparseBasis enc t).card = ∑ S : {S : Finset X // S.card ≤ t},
      ∏ x : S.val, Fintype.card (A x.val) := by
  classical
  let cells := fun b : Database A => univ.filter fun x => b x ≠ none
  let f : (Σ S : {S : Finset X // S.card ≤ t}, (x : S.val) → A x.val) →
      {b : Database A // dbSize b ≤ t} := fun ⟨S, v⟩ => ⟨assembleCells S.val v, by
        simpa only [dbSize, occupied_assembleCells] using S.property⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨S, hS⟩, v⟩ ⟨⟨T, hT⟩, w⟩ he
      have hb : assembleCells S v = assembleCells T w := congrArg Subtype.val he
      have hst := congrArg cells hb
      change (univ.filter fun x => assembleCells S v x ≠ none) =
        (univ.filter fun x => assembleCells T w x ≠ none) at hst
      rw [occupied_assembleCells, occupied_assembleCells] at hst
      subst T
      have hv : v = w := by
        funext x
        simpa [assembleCells, x.property] using congrFun hb x.val
      cases hv
      rfl
    · rintro ⟨b, hb⟩
      let S := cells b
      let v := fun x : S => (b x.val).get (Option.isSome_iff_ne_none.mpr
        (Finset.mem_filter.mp x.property).2)
      refine ⟨⟨⟨S, hb⟩, v⟩, Subtype.ext (funext fun x => ?_)⟩
      change assembleCells S v x = b x
      cases hx : b x with
      | none => simp [assembleCells, S, cells, hx]
      | some y => simp [assembleCells, S, cells, hx, v]
  have hc := Fintype.card_congr (Equiv.ofBijective f hbij)
  simpa [sparseBasis, Fintype.card_subtype] using hc.symm

omit [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
/-- Dimension of the sparse basis embedded by zero extension in the full wire space. -/
theorem finrank_sparseBasis_range (t : ℕ) :
    Module.finrank ℂ (LinearMap.range (embedVecLin
      (Function.Embedding.subtype (fun b => b ∈ sparseBasis enc t)))) =
        ∑ S : {S : Finset X // S.card ≤ t}, ∏ x : S.val, Fintype.card (A x.val) := by
  let e := Function.Embedding.subtype (fun b => b ∈ sparseBasis enc t)
  have hi : Function.Injective (embedVecLin e) := by
    intro f g h
    simpa only [embedVecLin_apply, restrictVec_embedVec] using congrArg (restrictVec e) h
  change Module.finrank ℂ (embedVecLin e).range = _
  rw [LinearMap.finrank_range_of_inj hi, finrank_euclideanSpace, Fintype.card_coe]
  exact card_sparseBasis enc t

omit [DecidableEq X] [∀ x, DecidableEq (A x)] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)] in
private theorem exists_slots {t : ℕ} (b : Database A) (hb : dbSize b ≤ t) :
    ∃ word : Fin t → Option (Σ x, A x), ∀ x v, b x = some v ↔ ∃ i, word i = some ⟨x, v⟩ := by
  classical
  let S := univ.filter fun x => b x ≠ none
  have hs : Fintype.card S ≤ t := by
    rw [Fintype.card_coe]
    simpa only [S, dbSize] using hb
  let pos : S ↪ Fin t := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hs)
  let write := fun x : S => (b x.val).map (Sigma.mk x.val)
  refine ⟨Function.extend pos write (fun _ => none), fun x v => ⟨?_, ?_⟩⟩
  · intro hx
    have hm : x ∈ S := mem_filter.mpr ⟨mem_univ _, by rw [hx]; simp⟩
    exact ⟨pos ⟨x, hm⟩, (pos.injective.extend_apply _ _ _).trans (by simp [write, hx])⟩
  · rintro ⟨i, hi⟩
    by_cases hp : ∃ p, pos p = i
    · obtain ⟨p, rfl⟩ := hp
      rw [pos.injective.extend_apply] at hi
      change (b p.val).map (Sigma.mk p.val) = some ⟨x, v⟩ at hi
      cases he : b p.val with
      | none => simp [he] at hi
      | some y =>
        have hxy : (⟨p.val, y⟩ : Σ x, A x) = ⟨x, v⟩ := Option.some.inj (by simpa [he] using hi)
        cases hxy
        exact he
    · rw [Function.extend_apply' _ _ _ hp] at hi
      contradiction

omit [∀ x, DecidableEq (A x)] [∀ x, Nonempty (A x)] in
/-- An upper bound using `t` slots, each empty or holding an address with a value of its type. -/
theorem card_sparseBasis_le_slots (t : ℕ) :
    (sparseBasis enc t).card ≤ (1 + ∑ x, Fintype.card (A x)) ^ t := by
  classical
  let D := {b : Database A // dbSize b ≤ t}
  let code := fun b : D => (exists_slots b.val b.property).choose
  have hinj : Function.Injective code := by
    intro b c h
    apply Subtype.ext
    funext x
    have same (v : A x) : b.val x = some v ↔ c.val x = some v := by
      rw [(exists_slots b.val b.property).choose_spec x v,
        (exists_slots c.val c.property).choose_spec x v]
      change (∃ i, code b i = _) ↔ ∃ i, code c i = _
      rw [h]
    cases hb : b.val x <;> cases hc : c.val x <;> simp_all
  simpa [sparseBasis, D, Fintype.card_subtype, Fintype.card_pi_const, Nat.add_comm] using
    Fintype.card_le_of_injective code hinj

end Basis

section History

variable {W V Ref : Type} [Wires W] [Wires V] [Fintype Ref] [DecidableEq Ref]
  {L : DBLayout V X n} {ι : W ↪ V} {α : Type}

/-- Every individual history of a coupled program preserves the range of the typed bridge. -/
theorem Coupled.exists_typedBridge_placedKraus {enc : (x : X) → A x ↪ (Fin n → Bool)}
    {Y : Table A → ProbOracleComp (ClosedPorts W) α} {Y' : ProbOracleComp (ClosedPorts V) α}
    (hc : Coupled enc L ι Y Y') (hι : L.Avoids ι)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A)) (b : History Y') :
    ∃ χ, (placedKraus Ref Y' b).toEuclideanLin (DBLayout.typedBridge Ref enc hι φ) =
      DBLayout.typedBridge Ref enc hι χ := by
  induction hc generalizing φ with
  | pure y =>
    refine ⟨φ, ?_⟩
    rw [show placedKraus Ref (PFunctor.FreeM.pure y : ProbOracleComp (ClosedPorts V) α) b = 1 from
      placedKraus_pure y, Matrix.toLpLin_one, LinearMap.id_apply]
  | sample k cont cont' _ ih =>
    obtain ⟨i, b⟩ := b
    exact ih i φ b
  | measure w cont cont' _ ih =>
    obtain ⟨v, b⟩ := b
    rw [placedKraus_measure, toEuclideanLin_mul_apply, DBLayout.typedBridge_measure]
    exact ih v _ b
  | same w U cont cont' _ ih =>
    rw [placedKraus_unitary (Ref := Ref) _ U cont' b, toEuclideanLin_mul_apply,
      DBLayout.typedBridge_same]
    exact ih _ b
  | query aw ow hq addr cont cont' _ ih =>
    rw [placedKraus_unitary (Ref := Ref) _ _ cont' b, toEuclideanLin_mul_apply,
      DBLayout.typedBridge_query]
    exact ih _ b
  | read x cont cont' _ ih =>
    obtain ⟨s, b⟩ := b
    have he : placedKraus Ref (readStep enc L x cont') ⟨s, b⟩ =
        placedKraus Ref (cont' (typedDecode (enc x) s)) b *
          placedGate Ref L.scr (xorConstGate s) * placedOutcome Ref L.scr s *
          placedGate Ref (L.readEmb x) (typedReadGate (enc x)) := by
      simp only [placedKraus, placedGate, placedOutcome, ← mul_kronecker_mul, Matrix.mul_one]
      rfl
    rw [he, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      DBLayout.typedBridge_read]
    exact ih (typedDecode (enc x) s) _ b

end History

section Link

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] {a : ℕ} {α : Type}

private theorem exists_typedBridge_link (addr : (Fin a → Bool) → Option X)
    (Z : ProbOracleComp (QPorts W (Port.Lend a n) (Port.Reply A)) α)
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref))
    (h : History (((CompressedRO A addr enc).host W).link Z)) :
    ∃ χ, (placedKraus Ref _ h).toEuclideanLin (zeroExtVec (Wires.card (ROWires X n)) ψ) =
      DBLayout.typedBridge Ref enc (avoids_progEmb W) χ := by
  let M := (CompressedRO A addr enc).host W
  have hl : M.link Z = Prod.fst <$> M.runFrom Z () := by
    simp only [Machine.link, show M.init = pure () from rfl, ProbOracleComp.sample_pure, pure_bind]
  have hs := DBLayout.typedBridge_allPlus Ref enc (avoids_progEmb W)
    (zeroExtVec (Wires.card Empty) ψ)
  rw [embedVec_devEmb_zeroExtVec (roLayout (X := X) (w := n))] at hs
  revert h
  change ∀ h : History (M.link Z), _
  rw [hl, ← hs]
  exact (hosts_coupled addr enc Z).exists_typedBridge_placedKraus (avoids_progEmb W) _

omit [DecidableEq X] in
private theorem cSparse_initial (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) :
    (jointLayout (X := X) (n := n) W).CSparse Ref 0 (zeroExtVec (Wires.card (ROWires X n)) ψ) := by
  classical
  rw [← embedVec_devEmb_zeroExtVec (roLayout (X := X) (w := n))]
  intro z hz
  apply embedVec_apply_of_not
  rintro ⟨d, rfl⟩
  change 0 < dbSize (dbDec ((jointLayout W).dbWires ((jointLayout W).assemble (progEmb W)
    d.1 (dbEmbed X n fun _ => none)))) at hz
  rw [(avoids_progEmb W).dbWires_assemble, dbDec_dbEmbed] at hz
  simp [dbSize] at hz

/-- On every linked history, each computational-basis state of nonzero amplitude has zero
scratch and its database belongs to the finite typed basis of size `card_sparseBasis enc t`.
The caller starts in any joint pure state with its reference and the oracle starts at zero.
The budget charges one per query or read, including repeated addresses. -/
theorem support_link (addr : (Fin a → Bool) → Option X)
    {Z : ProbOracleComp (QPorts W (Port.Lend a n) (Port.Reply A)) α} {t : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost (fun _ => 1)) Z t)
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref))
    (h : History (((CompressedRO A addr enc).host W).link Z))
    (z : ClosedDev (W ⊕ ROWires X n) Ref)
    (hz : ((placedKraus Ref _ h).toEuclideanLin
      (zeroExtVec (Wires.card (ROWires X n)) ψ)).ofLp z ≠ 0) :
    (jointLayout W).scrBits z.1 = (fun _ => false) ∧
      (jointLayout W).dbWires z.1 ∈ sparseBasis enc t := by
  obtain ⟨χ, hχ⟩ := exists_typedBridge_link enc addr Z ψ h
  have hs := cSparse_link enc addr hZ (cSparse_initial (X := X) (n := n) ψ) h
  have hsize : dbSize (dbDec ((jointLayout W).dbWires z.1)) ≤ t := by
    by_contra! hgt
    apply hz (hs z ?_)
    change 0 + t < dbSize (dbDec ((jointLayout W).dbWires z.1))
    omega
  rw [hχ] at hz
  have hp : ∃ p, DBLayout.typedBridgeEmb Ref enc (avoids_progEmb W) p = z := by
    by_contra hn
    exact hz (embedVec_apply_of_not _ hn)
  obtain ⟨⟨d, b⟩, rfl⟩ := hp
  rw [DBLayout.typedBridgeEmb_apply] at hsize ⊢
  change dbSize (dbDec ((jointLayout W).dbWires (_))) ≤ t at hsize
  rw [(avoids_progEmb W).dbWires_assemble, dbSize_dbDec_typedDbEmbed] at hsize
  refine ⟨(avoids_progEmb W).scrBits_assemble _ _, ?_⟩
  change (jointLayout W).dbWires ((jointLayout W).assemble (progEmb W) d.1 (typedDbEmbed enc b)) ∈ _
  rw [(avoids_progEmb W).dbWires_assemble]
  exact (mem_sparseBasis enc t _).2 ⟨b, hsize, rfl⟩

end Link

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
