/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OraclePlacement
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Compressed
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout

/-!
# Placing a table and a caller in the joint register

The embedding combines the caller bits and an encoded database while setting unused
wires to zero. The placement lemmas transport gates and outcome projectors across it.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Matrix Finset

open Cslib.Quantum.TableRegister

open scoped Kronecker

section Generic

/-- **Extension by zero along an embedding**, as a linear map. -/
@[expose]
noncomputable def embedVecLin {A B : Type} [Fintype A] [DecidableEq B] (e : A ↪ B) :
    EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ B where
  toFun := embedVec e
  map_add' ψ φ := by
    ext w
    simp only [embedVec, WithLp.ofLp_add, PiLp.add_apply]
    generalize (embedEquiv e).symm w = s
    cases s <;> simp
  map_smul' c ψ := by
    ext w
    simp only [embedVec, WithLp.ofLp_smul, PiLp.smul_apply, RingHom.id_apply]
    generalize (embedEquiv e).symm w = s
    cases s <;> simp

theorem embedVecLin_apply {A B : Type} [Fintype A] [DecidableEq B] (e : A ↪ B)
    (ψ : EuclideanSpace ℂ A) : embedVecLin e ψ = embedVec e ψ :=
  rfl

/-- Extending a product state `ψ ⊗ |b₀⟩` by zero is extending `ψ` along `a ↦ e (a, b₀)`. -/
theorem embedVec_prodState_single {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableEq C] (e : A × B ↪ C) (b₀ : B) (e₀ : A ↪ C) (he₀ : ∀ a, e₀ a = e (a, b₀))
    (ψ : EuclideanSpace ℂ A) :
    embedVec e (prodState ψ (EuclideanSpace.single b₀ 1)) = embedVec e₀ ψ := by
  ext c
  by_cases hc : ∃ p, e p = c
  · obtain ⟨⟨a, b⟩, rfl⟩ := hc
    rw [embedVec_apply_embed, prodState_apply]
    by_cases hb : b = b₀
    · subst hb
      rw [← he₀, embedVec_apply_embed]
      simp
    · rw [embedVec_apply_of_not]
      · simp [hb]
      · rintro ⟨a', ha'⟩
        rw [he₀] at ha'
        exact hb (congrArg Prod.snd (e.injective ha')).symm
  · rw [embedVec_apply_of_not _ hc, embedVec_apply_of_not]
    rintro ⟨a, ha⟩
    exact hc ⟨(a, b₀), by rw [← he₀, ha]⟩

section Database

variable {X : Type} [Fintype X] [DecidableEq X] {Vx : X → Type} [∀ x, Fintype (Vx x)]
  [∀ x, DecidableEq (Vx x)] {D : Type} [Fintype D] [DecidableEq D]

/-- The entries of `F^{⊗X} · ctrl K · F^{⊗X}` next to a device. -/
theorem FAllD_mul_ctrl_mul_FAllD_apply (K : Database Vx → Matrix D D ℂ) (d d' : D)
    (b b' : Database Vx) :
    (FAllD D Vx * ctrl K * FAllD D Vx) (d, b) (d', b') =
      ∑ b₁, FAll Vx b b₁ * K b₁ d d' * FAll Vx b₁ b' := by
  have h1 : ∀ d₁ b₁, (FAllD D Vx * ctrl K) (d, b) (d₁, b₁) = FAll Vx b b₁ * K b₁ d d₁ := by
    intro d₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single b₁]
      · simp [FAllD, ctrl_apply]
      · intro b₂ _ hb₂
        simp [ctrl_apply, hb₂]
      · simp
    · intro d₂ _ hd₂
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      simp [FAllD, Matrix.one_apply_ne (Ne.symm hd₂)]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d']
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [h1]
    simp [FAllD]
  · intro d₁ _ hd₁
    refine Finset.sum_eq_zero fun b₁ _ => ?_
    simp [FAllD, Matrix.one_apply_ne hd₁]
  · simp

end Database

/-- The entries of `(|s₀⟩⟨v| ⊗ 1) M`. -/
theorem single_kronecker_one_mul_apply {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (s₀ v : S) (M : Matrix (S × B) (S × B) ℂ) (s : S) (y : B) (q : S × B) :
    ((Matrix.single s₀ v (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) * M) (s, y) q =
      if s₀ = s then M (v, y) q else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single y]
    · by_cases h : s₀ = s <;> simp [h]
    · intro y₁ _ hy₁
      simp [Matrix.one_apply_ne (Ne.symm hy₁)]
    · simp
  · intro s₁ _ hs₁
    refine Finset.sum_eq_zero fun y₁ _ => ?_
    simp [Ne.symm hs₁]
  · simp

end Generic

section TableQuery

variable {X : Type} {a n : ℕ}

variable (a n) in
/-- The `a + n` wires of a query gate: the `a` address wires, then the `n` output wires next to an
empty reference, the layout of `xorCompressedQuery Unit n`. -/
@[expose]
def addrOutEquiv : (Fin (a + n) → Bool) ≃ (Fin a → Bool) × ((Fin n → Bool) × Unit) :=
  (Fin.appendEquiv a n).symm.trans ((Equiv.refl _).prodCongr (Equiv.prodPUnit _).symm)

theorem addrOutEquiv_apply (z : Fin (a + n) → Bool) :
    addrOutEquiv a n z = (BitString.fstBits z, (BitString.sndBits z, ())) :=
  rfl

/-- The answer of the database `b` to the address string `s`: the value at the address `addr s`,
and `0` when there is no address or the register is empty. -/
@[expose]
def dbAnswer (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) (s : Fin a → Bool) :
    Fin n → Bool :=
  match addr s with
  | some x => (b x).getD fun _ => false
  | none => fun _ => false

theorem eq_xorPerm_iff (f : (Fin a → Bool) → Fin n → Bool) (y z : Fin (a + n) → Bool) :
    y = xorPerm f z ↔ BitString.fstBits y = BitString.fstBits z ∧
      BitString.sndBits y = BitString.sndBits z + f (BitString.fstBits z) := by
  constructor
  · rintro rfl
    exact ⟨fstBits_xorPerm f z, sndBits_xorPerm f z⟩
  · rintro ⟨h1, h2⟩
    rw [← BitString.append_fstBits_sndBits y, h1, h2, xorPerm_apply]

private theorem xorCtrl_unit_apply (o : Option (Fin n → Bool)) (y z : Fin n → Bool) :
    typedXorCtrl Unit (Function.Embedding.refl (Fin n → Bool)) o (y, ()) (z, ()) =
      if y = z + o.getD (fun _ => false) then 1 else 0 := by
  have hxor : ∀ v : Fin n → Bool, ((fun i => Bool.xor (y i) (v i)) = z) ↔ y = z + v := by
    intro v
    simp only [funext_iff, Pi.add_apply]
    exact forall_congr' fun i => by cases y i <;> cases z i <;> cases v i <;> decide
  cases o with
  | none =>
    have h0 : z + (fun _ => false : Fin n → Bool) = z := funext fun i => by
      simp only [Pi.add_apply]
      cases z i <;> rfl
    simp only [Option.getD_none, h0, typedXorCtrl, Option.elim_none, Matrix.one_apply,
      Prod.mk.injEq, and_true]
  | some v =>
    rw [typedXorCtrl, Option.elim_some, kronecker_apply, xorMat_apply, Matrix.one_apply_eq, mul_one,
      Option.getD_some]
    exact if_congr (hxor v) rfl rfl

/-- **The query to a database is an XOR gate**: on the address and output wires, the classical
query to `b` with `xorCtrl` is the XOR oracle gate of the database's answers. -/
theorem dbQuery_submatrix_addrOutEquiv (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    (dbQuery (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => typedXorCtrl Unit (Function.Embedding.refl _)) (fun _ => 1)
        b).submatrix (addrOutEquiv a n) (addrOutEquiv a n) =
      (xorGate (dbAnswer addr b) : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) := by
  ext y z
  rw [submatrix_apply, addrOutEquiv_apply, addrOutEquiv_apply, xorGate_apply, dbQuery,
    controlled_apply]
  simp only [eq_xorPerm_iff]
  by_cases hi : BitString.fstBits y = BitString.fstBits z
  · rw [ite_eq_left hi, hi]
    simp only [true_and]
    unfold dbAnswer
    cases addr (BitString.fstBits z) with
    | none => exact xorCtrl_unit_apply none _ _
    | some x => exact xorCtrl_unit_apply (b x) _ _
  · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]

/-- The gate of a query to the database `b` on the `a` address wires and the `n` output wires. -/
@[expose]
noncomputable def dbQueryGate (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    Gate (a + n) :=
  xorGate (dbAnswer addr b)

theorem coe_dbQueryGate (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    (dbQueryGate addr b : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) =
      (dbQuery (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => typedXorCtrl Unit (Function.Embedding.refl _)) (fun _ => 1)
        b).submatrix (addrOutEquiv a n) (addrOutEquiv a n) :=
  (dbQuery_submatrix_addrOutEquiv addr b).symm

end TableQuery

section Wires

variable {W : Type} [Wires W] {V : Type} [Wires V] (ι : W ↪ V)

/-- The positions in the register of `V` of the program's wires `ι`. -/
@[expose]
def progPos : Fin (Wires.card W) ↪ Fin (Wires.card V) :=
  ((Wires.equiv (W := W)).symm.toEmbedding.trans ι).trans (Wires.equiv (W := V)).toEmbedding

@[simp] theorem progPos_equiv (w : W) :
    progPos ι (Wires.equiv (W := W) w) = Wires.equiv (W := V) (ι w) := by
  simp [progPos]

/-- The wires `ι ∘ w` sit at the positions of `w`, moved by `progPos`. -/
theorem trans_equiv_apply {k : ℕ} (w : Fin k ↪ W) (i : Fin k) :
    ((w.trans ι).trans (Wires.equiv (W := V)).toEmbedding) i =
      progPos ι ((w.trans (Wires.equiv (W := W)).toEmbedding) i) := by
  simp

theorem trans_equiv_eq {k : ℕ} (w : Fin k ↪ W) :
    (w.trans ι).trans (Wires.equiv (W := V)).toEmbedding =
      (w.trans (Wires.equiv (W := W)).toEmbedding).trans (progPos ι) :=
  Function.Embedding.ext (trans_equiv_apply ι w)

end Wires

namespace DBLayout

variable {W : Type} [Wires W] {V : Type} [Wires V] {X : Type}
  {n : ℕ} (L : DBLayout V X n) (ι : W ↪ V)

/-- **The program's wires are not the oracle's**: the embedding `ι` of the program's wires misses
the database and the scratch of the layout. -/
@[expose]
def Avoids : Prop :=
  ∀ w, (∀ p, ι w ≠ L.db p) ∧ ∀ j, ι w ≠ L.scr j

variable {L ι}

omit [Wires W] in
/-- The query wires `ι ∘ aw` and `ι ∘ ow` are disjoint, so `aw` and `ow` are. -/
theorem QueryWires.ne_of_trans {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (i : Fin a) (j : Fin n) : aw i ≠ ow j :=
  fun h => hq.2.2 i j (by simp [h])

theorem Avoids.progPos_ne_dbPos (hι : L.Avoids ι) (i : Fin (Wires.card W))
    (p : X × Fin (n + 1)) : progPos ι i ≠ L.dbPos p := by
  intro h
  simp only [progPos, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at h
  exact (hι _).1 p ((Wires.equiv (W := V)).injective h)

theorem Avoids.progPos_ne_scrPos (hι : L.Avoids ι) (i : Fin (Wires.card W)) (j : Fin n) :
    progPos ι i ≠ L.scrPos j := by
  intro h
  simp only [progPos, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, scrPos_apply] at h
  exact (hι _).2 j ((Wires.equiv (W := V)).injective h)

variable (L ι)

/-- **A basis state of the layout from the program's wires and the database wires**: `zW` on the
wires `ι`, `y` on the database wires, and `0` on every other wire (the scratch among them). -/
@[expose]
noncomputable def assemble (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) :
    Fin (Wires.card V) → Bool :=
  Function.extend (progPos ι) zW (Function.extend L.dbPos (fun p => y p.1 p.2) fun _ => false)

@[simp] theorem assemble_progPos (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n)
    (i : Fin (Wires.card W)) : L.assemble ι zW y (progPos ι i) = zW i :=
  (progPos ι).injective.extend_apply _ _ _

theorem assemble_comp_progPos (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) :
    L.assemble ι zW y ∘ progPos ι = zW :=
  funext fun i => L.assemble_progPos ι zW y i

theorem assemble_comp_trans (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) {k : ℕ}
    (A : Fin k ↪ Fin (Wires.card W)) : L.assemble ι zW y ∘ (A.trans (progPos ι)) = zW ∘ A :=
  funext fun i => L.assemble_progPos ι zW y (A i)

theorem assemble_of_not (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n)
    {j : Fin (Wires.card V)} (h1 : ¬∃ i, progPos ι i = j) (h2 : ¬∃ p, L.dbPos p = j) :
    L.assemble ι zW y j = false := by
  rw [assemble, Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]

variable {L ι}

theorem Avoids.assemble_dbPos (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) (p : X × Fin (n + 1)) : L.assemble ι zW y (L.dbPos p) = y p.1 p.2 := by
  rw [assemble, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hι.progPos_ne_dbPos i p hi,
    L.dbPos.injective.extend_apply]

theorem Avoids.dbWires_assemble (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) : L.dbWires (L.assemble ι zW y) = y :=
  funext fun x => funext fun i => hι.assemble_dbPos zW y (x, i)

theorem Avoids.scrBits_assemble (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) : L.scrBits (L.assemble ι zW y) = fun _ => false :=
  funext fun j => L.assemble_of_not ι zW y (fun ⟨i, hi⟩ => hι.progPos_ne_scrPos i j hi)
    fun ⟨p, hp⟩ => L.db_ne_scr p j ((Wires.equiv (W := V)).injective hp)

/-- A basis state that is `0` off the program's wires and the database wires is assembled from its
own wires. -/
theorem Avoids.eq_assemble (hι : L.Avoids ι) {z : Fin (Wires.card V) → Bool}
    (h0 : ∀ j, (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → z j = false) :
    z = L.assemble ι (z ∘ progPos ι) (L.dbWires z) := by
  funext j
  by_cases h1 : ∃ i, progPos ι i = j
  · obtain ⟨i, rfl⟩ := h1
    rw [assemble_progPos]
    rfl
  · by_cases h2 : ∃ p, L.dbPos p = j
    · obtain ⟨p, rfl⟩ := h2
      rw [hι.assemble_dbPos]
      rfl
    · rw [L.assemble_of_not ι _ _ h1 h2, h0 j h1 h2]

/-- Off the positions of the wires `A`, two assembled basis states agree iff the program's wires
agree off `A` and the database wires agree. -/
theorem Avoids.assemble_agree_iff (hι : L.Avoids ι) {k : ℕ} (A : Fin k ↪ Fin (Wires.card W))
    (zW zW' : Fin (Wires.card W) → Bool) (y y' : DenseWires X n) :
    (∀ j, (¬∃ i, (A.trans (progPos ι)) i = j) → L.assemble ι zW y j = L.assemble ι zW' y' j) ↔
      (∀ j, (¬∃ i, A i = j) → zW j = zW' j) ∧ y = y' := by
  simp only [Function.Embedding.trans_apply]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, funext fun x => funext fun i => ?_⟩
    · have := h (progPos ι j) fun ⟨i, hi⟩ => hj ⟨i, (progPos ι).injective hi⟩
      rwa [assemble_progPos, assemble_progPos] at this
    · have := h (L.dbPos (x, i)) fun ⟨i', hi'⟩ => hι.progPos_ne_dbPos _ _ hi'
      rwa [hι.assemble_dbPos, hι.assemble_dbPos] at this
  · rintro ⟨h1, rfl⟩ j hj
    by_cases hp : ∃ i, progPos ι i = j
    · obtain ⟨i, rfl⟩ := hp
      rw [assemble_progPos, assemble_progPos]
      exact h1 i fun ⟨i', hi'⟩ => hj ⟨i', by rw [hi']⟩
    · by_cases hd : ∃ p, L.dbPos p = j
      · obtain ⟨p, rfl⟩ := hd
        rw [hι.assemble_dbPos, hι.assemble_dbPos]
      · rw [L.assemble_of_not ι _ _ hp hd, L.assemble_of_not ι _ _ hp hd]

/-- Off the positions of the wires `A` and all the database wires, two assembled basis states
agree iff the program's wires agree off `A`. -/
theorem Avoids.assemble_agree_db_iff (hι : L.Avoids ι) {k : ℕ} (A : Fin k ↪ Fin (Wires.card W))
    (zW zW' : Fin (Wires.card W) → Bool) (y y' : DenseWires X n) :
    (∀ j, ¬((∃ i, progPos ι (A i) = j) ∨ ∃ p, L.dbPos p = j) →
      L.assemble ι zW y j = L.assemble ι zW' y' j) ↔
      ∀ j, (¬∃ i, A i = j) → zW j = zW' j := by
  constructor
  · intro h j hj
    have := h (progPos ι j) fun hor => hor.elim (fun ⟨i, hi⟩ => hj ⟨i, (progPos ι).injective hi⟩)
      fun ⟨p, hp⟩ => hι.progPos_ne_dbPos j p hp.symm
    rwa [assemble_progPos, assemble_progPos] at this
  · intro h j hj
    obtain ⟨hj1, hj2⟩ := not_or.1 hj
    by_cases hp : ∃ i, progPos ι i = j
    · obtain ⟨i, rfl⟩ := hp
      rw [assemble_progPos, assemble_progPos]
      exact h i fun ⟨i', hi'⟩ => hj1 ⟨i', by rw [hi']⟩
    · rw [L.assemble_of_not ι _ _ hp hj2, L.assemble_of_not ι _ _ hp hj2]

/-- Off the scratch and the database, two assembled basis states agree iff the program's wires
agree. -/
theorem Avoids.offSD_assemble_eq_iff (hι : L.Avoids ι) (zW zW' : Fin (Wires.card W) → Bool)
    (y y' : DenseWires X n) :
    ((fun j : L.OffSD => L.assemble ι zW y j.val) = fun j => L.assemble ι zW' y' j.val) ↔
      zW = zW' := by
  constructor
  · intro h
    funext i
    have hi : ¬∃ s, L.sdPos s = progPos ι i := by
      rintro ⟨k | p, hk⟩
      · exact hι.progPos_ne_scrPos i k hk.symm
      · exact hι.progPos_ne_dbPos i p hk.symm
    have := congrFun h ⟨progPos ι i, hi⟩
    simpa only [assemble_progPos] using this
  · rintro rfl
    funext j
    by_cases hp : ∃ i, progPos ι i = j.val
    · obtain ⟨i, hi⟩ := hp
      rw [← hi, assemble_progPos, assemble_progPos]
    · have hd : ¬∃ p, L.dbPos p = j.val := fun ⟨p, hp'⟩ => j.property ⟨Sum.inr p, hp'⟩
      rw [L.assemble_of_not ι _ _ hp hd, L.assemble_of_not ι _ _ hp hd]

section QueryWires

variable [Fintype X] {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}

omit [Wires W] in
variable (L) in
/-- The address and output wires of the query gate on `V` are the program's wires `aw ++ ow`,
moved by `ι`. -/
theorem queryEmb_castAdd (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (i : Fin (a + n)) :
    L.queryEmb (aw.trans ι) (ow.trans ι) hq (Fin.castAdd _ i) =
      ι (appendEmb aw ow hq.ne_of_trans i) := by
  rw [queryEmb, appendEmb_castAdd]
  induction i using Fin.addCases with
  | left i =>
    rw [appendEmb_castAdd, appendEmb_castAdd]
    rfl
  | right i =>
    rw [appendEmb_natAdd, appendEmb_natAdd]
    rfl

/-- **The positions of the query gate on `V`** are those of the program's address and output
wires and all the database wires. -/
theorem exists_queryPos_iff (hq : L.QueryWires (aw.trans ι) (ow.trans ι))
    (j : Fin (Wires.card V)) :
    (∃ i, ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding) i =
        j) ↔
      (∃ i, progPos ι (((appendEmb aw ow hq.ne_of_trans).trans
        (Wires.equiv (W := W)).toEmbedding) i) = j) ∨ ∃ p, L.dbPos p = j := by
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i, ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, progPos_equiv,
        L.queryEmb_castAdd hq]
    | right k =>
      refine Or.inr ?_
      obtain ⟨⟨x', i'⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨x, rfl⟩ := (Fintype.equivFin X).surjective x'
      refine ⟨(x, i'), ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
        appendEmb_natAdd, dbEnum_finProdFinEquiv, dbPos_apply]
  · rintro (⟨i, rfl⟩ | ⟨⟨x, i'⟩, rfl⟩)
    · refine ⟨Fin.castAdd _ i, ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, progPos_equiv,
        L.queryEmb_castAdd hq]
    · refine ⟨Fin.natAdd _ (finProdFinEquiv (Fintype.equivFin X x, i')), ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
        appendEmb_natAdd, dbEnum_finProdFinEquiv, dbPos_apply]

end QueryWires

variable (Ref : Type)

/-- Caller wire values in a basis coordinate of the device and an oracle database. -/
abbrev callerBits {B : Type} (p : ClosedDev W Ref × B) : Fin (Wires.card W) → Bool := p.1.1

/-- Reference component in a basis coordinate of the device and an oracle database. -/
abbrev callerRef {B : Type} (p : ClosedDev W Ref × B) : Ref := p.1.2

/-- Embed the caller and its reference with an empty database and zero scratch. -/
@[expose]
noncomputable def devEmb (L : DBLayout V X n) (ι : W ↪ V) : ClosedDev W Ref ↪ ClosedDev V Ref where
  toFun d := (L.assemble ι d.1 (dbEmbed X n fun _ => none), d.2)
  inj' := by
    rintro ⟨z, r⟩ ⟨z', r'⟩ h
    obtain ⟨hz, rfl⟩ := Prod.mk.inj h
    have he := congrArg (fun y => y ∘ progPos ι) hz
    simp only [assemble_comp_progPos] at he
    exact Prod.ext he rfl

variable [Fintype X] [Fintype Ref] [DecidableEq Ref]

variable (L) in
/-- The scratch measurement with outcome `v` followed by the reset `xorConstGate v`, under the read
splitting: `|0⟩⟨v|` on the scratch. -/
theorem placedGate_scr_mul_placedOutcome (v : Fin n → Bool) :
    placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v =
      ((Matrix.single (fun _ => false) v (1 : ℂ) ⊗ₖ
          (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  have hs : ∀ z : Fin (Wires.card V) → Bool,
      z ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding) = L.scrBits z := fun _ => rfl
  have hself : ∀ s : Fin n → Bool, xorMat v s v = if (fun _ => false) = s then 1 else 0 := by
    intro s
    rw [xorMat_apply]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff]
    exact forall_congr' fun i => by cases s i <;> cases v i <;> decide
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [placedOutcome_eq, outcomeProjection_eq_diagonal, mul_diagonal, placedGate, kronecker_apply,
    place_apply, submatrix_apply, readSplit_apply, readSplit_apply, kronecker_apply,
    kronecker_apply, Matrix.single_apply]
  simp only [Function.comp_apply, hs]
  change (if _ then xorMat v (L.scrBits z) (L.scrBits z') else 0) * _ * _ = _
  by_cases hC : ∀ j, (¬∃ i, (L.scr.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · obtain ⟨hdb, hoff⟩ := (L.agree_off_scr_iff z z').1 hC
    rw [ite_eq_left hC, hdb, hoff, Matrix.one_apply_eq, mul_one]
    by_cases hr : r = r'
    · subst hr
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
      by_cases hv : L.scrBits z' = v
      · subst hv
        rw [hself, ite_eq_left rfl, mul_one]
        exact if_congr (and_iff_left rfl).symm rfl rfl
      · rw [ite_eq_right hv, mul_zero, ite_eq_right fun h => hv h.2.symm]
    · rw [Matrix.one_apply_ne hr, Matrix.one_apply_ne fun h => hr (congrArg Prod.snd h)]
      simp
  · rw [ite_eq_right hC, zero_mul, zero_mul]
    by_cases hdb : L.dbWires z = L.dbWires z'
    · have hoff : (fun j : L.OffSD => z j.val) ≠ fun j => z' j.val :=
        fun h => hC ((L.agree_off_scr_iff z z').2 ⟨hdb, h⟩)
      rw [Matrix.one_apply_ne fun h => hoff (congrArg Prod.fst h), mul_zero]
    · rw [Matrix.one_apply_ne hdb, mul_zero, zero_mul]

end DBLayout

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout
