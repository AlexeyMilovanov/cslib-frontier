/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Code

/-!
# Circuits on parts of a larger register

A circuit on `m` qubits runs on the qubits `e : Fin m ↪ Fin N` of a larger register
(`Cslib.Quantum.Circuit.mapWires`). Its entries are those of the small circuit on the qubits `e`,
provided the basis strings agree off `e` (`Cslib.Quantum.Circuit.matrix_mapWires`). Copies of one
circuit on pairwise disjoint sets of qubits act independently: an entry of the whole is the product
of the entries of the copies (`Cslib.Quantum.Circuit.matrix_flatMap_mapWires`). This is the tensor
product structure behind running independent copies of a quantum computation in parallel.

For gate codes, relabelling every qubit number (`Cslib.Quantum.GateCode.relabel`, and its shift
specialization `Cslib.Quantum.GateCode.shift`) places the circuit along an embedding or on the block
of qubits `o, …, o + m - 1` (`Cslib.Quantum.GateCode.toPlacedGate?_relabel`,
`Cslib.Quantum.Circuit.ofCodes_map_relabel`, `Cslib.Quantum.Circuit.ofCodes_map_shift`).

## Main definitions

* `Cslib.Quantum.AgreeOff`: two basis strings agree off the range of an embedding.
* `Cslib.Quantum.glue`: a basis string with part of it replaced.
* `Cslib.Quantum.PlacedGate.mapWires`, `Cslib.Quantum.Circuit.mapWires`: running on a part of a
  larger register.
* `Cslib.Quantum.GateCode.relabel`, `Cslib.Quantum.GateCode.shift`, `Cslib.Quantum.blockEmb`,
  `Cslib.Quantum.wire1`, `Cslib.Quantum.wire2`:
  relabelled and shifted gate codes, blocks of qubits, and one- and two-qubit wire embeddings.

## Main results

* `Cslib.Quantum.sum_agreeOff`: summing over the basis strings that agree with `x` off `e`.
* `Cslib.Quantum.Circuit.matrix_mapWires`: the entries of a circuit on part of a register.
* `Cslib.Quantum.Circuit.matrix_append_mapWires_of_disjoint`: circuits on disjoint parts act
  independently.
* `Cslib.Quantum.Circuit.matrix_flatMap_mapWires_indexed`,
  `Cslib.Quantum.Circuit.matrix_flatMap_mapWires`: copies on disjoint parts act independently.
* `Cslib.Quantum.PlacedGate.matrix_comm_of_disjoint`,
  `Cslib.Quantum.Circuit.matrix_comm_of_disjoint`: placed gates and circuits on disjoint wires
  commute.
* `Cslib.Quantum.GateCode.toPlacedGate?_relabel`, `Cslib.Quantum.Circuit.ofCodes_map_relabel`,
  `Cslib.Quantum.Circuit.ofCodes_map_shift`:
  relabelled and shifted gate codes denote circuits mapped along an embedding or on a block.
* `Cslib.Quantum.GateCode.WellFormed.shift`: shifted gate codes are well formed on a larger
  register.
-/

@[expose] public section

namespace Cslib.Quantum

open Finset

variable {ι : Type*} {m N : ℕ}

/-! ### Agreeing off part of a register -/


/-- The basis strings `y` and `x` **agree off** the qubits `e`. -/
def AgreeOff (e : ι ↪ Fin N) (y x : Fin N → Bool) : Prop :=
  ∀ j, (∀ i, e i ≠ j) → y j = x j

instance [Fintype ι] (e : ι ↪ Fin N) (y x : Fin N → Bool) : Decidable (AgreeOff e y x) := by
  unfold AgreeOff; infer_instance

theorem AgreeOff.refl (e : ι ↪ Fin N) (x : Fin N → Bool) : AgreeOff e x x := fun _ _ => rfl

theorem AgreeOff.symm {e : ι ↪ Fin N} {y x : Fin N → Bool} (h : AgreeOff e y x) :
    AgreeOff e x y := fun j hj => (h j hj).symm

theorem AgreeOff.trans {e : ι ↪ Fin N} {z y x : Fin N → Bool} (h₁ : AgreeOff e z y)
    (h₂ : AgreeOff e y x) : AgreeOff e z x := fun j hj => (h₁ j hj).trans (h₂ j hj)

section Glue

variable [Fintype ι]

/-- The basis string `x` with the bits `z` on the qubits `e`. -/
noncomputable def glue (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) : Fin N → Bool :=
  fun j => if h : ∃ i, e i = j then z h.choose else x j

@[simp] theorem glue_apply_emb (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) (i : ι) :
    glue e z x (e i) = z i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [glue, dite_eq_left h, e.injective h.choose_spec]

theorem glue_of_not (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {j : Fin N}
    (hj : ∀ i, e i ≠ j) : glue e z x j = x j := by
  rw [glue, dite_eq_right (by simpa using hj)]

@[simp] theorem glue_comp (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) :
    glue e z x ∘ e = z :=
  funext fun i => glue_apply_emb e z x i

theorem agreeOff_glue (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) :
    AgreeOff e (glue e z x) x := fun _ hj => glue_of_not e z x hj

theorem glue_comp_of_agreeOff {e : ι ↪ Fin N} {y x : Fin N → Bool} (h : AgreeOff e y x) :
    glue e (y ∘ e) x = y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨_, rfl⟩ := hj
    simp
  · rw [glue_of_not e _ x (forall_not_of_not_exists hj), h j (forall_not_of_not_exists hj)]

@[simp] theorem glue_self (e : ι ↪ Fin N) (x : Fin N → Bool) :
    glue e (x ∘ e) x = x :=
  glue_comp_of_agreeOff (.refl e x)

theorem glue_update_of_not (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {q : Fin N}
    (hq : ∀ i, e i ≠ q) (b : Bool) :
    Function.update (glue e z x) q b = glue e z (Function.update x q b) := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Function.update_of_ne (hq i), glue_apply_emb, glue_apply_emb]
  · have hnot := forall_not_of_not_exists hj
    rw [glue_of_not e _ _ hnot]
    by_cases hq' : j = q
    · subst hq'
      simp
    · rw [Function.update_of_ne hq', Function.update_of_ne hq', glue_of_not e _ _ hnot]

/-- **Summing over the basis strings that agree with `x` off `e`** is summing over their bits on
`e`. -/
theorem sum_agreeOff [DecidableEq ι] {R : Type*} [AddCommMonoid R] (e : ι ↪ Fin N)
    (x : Fin N → Bool) (H : (Fin N → Bool) → R) :
    ∑ y, (if AgreeOff e y x then H y else 0) = ∑ z : ι → Bool, H (glue e z x) := by
  rw [← sum_filter]
  refine sum_nbij' (· ∘ e) (glue e · x) (fun _ _ => mem_univ _)
    (fun z _ => mem_filter.mpr ⟨mem_univ _, agreeOff_glue e z x⟩)
    (fun y hy => glue_comp_of_agreeOff (mem_filter.mp hy).2) (fun z _ => glue_comp e z x)
    (fun y hy => by rw [glue_comp_of_agreeOff (mem_filter.mp hy).2])

/-- Summing a function of the bits on `e` over the basis strings that agree with `x` off `e`. -/
theorem sum_agreeOff_comp [DecidableEq ι] {R : Type*} [AddCommMonoid R]
    (e : ι ↪ Fin N) (x : Fin N → Bool) (F : (ι → Bool) → R) :
    ∑ y, (if AgreeOff e y x then F (y ∘ e) else 0) = ∑ z, F z := by
  rw [sum_agreeOff e x fun y => F (y ∘ e)]
  simp

end Glue

/-! ### Circuits on part of a register -/

/-- The placed gate `g` on the qubits `e` of a larger register. -/
def PlacedGate.mapWires (e : Fin m ↪ Fin N) (g : PlacedGate m) : PlacedGate N :=
  ⟨g.arity, g.gate, g.wires.trans e⟩

/-- **The entries of a gate on part of a register** are those of the gate on the qubits `e`, when
the basis strings agree off `e`. -/
theorem PlacedGate.matrix_mapWires (e : Fin m ↪ Fin N) (g : PlacedGate m) (y x : Fin N → Bool) :
    ((g.mapWires e).matrix : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (g.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix_apply, matrix_apply]
  have hiff : (∀ j, (¬∃ i, (g.mapWires e).wires i = j) → y j = x j) ↔
      AgreeOff e y x ∧ ∀ j, (¬∃ i, g.wires i = j) → (y ∘ e) j = (x ∘ e) j :=
    ⟨fun h => ⟨fun j hj => h j fun ⟨_, hi⟩ => hj _ hi,
      fun j hj => h (e j) fun ⟨i, hi⟩ => hj ⟨i, e.injective hi⟩⟩,
      fun ⟨h₁, h₂⟩ j hj => by
        by_cases hj' : ∃ j', e j' = j
        · obtain ⟨j', rfl⟩ := hj'
          exact h₂ j' fun ⟨i, hi⟩ => hj ⟨i, congrArg e hi⟩
        · exact h₁ j (forall_not_of_not_exists hj')⟩
  rw [if_congr hiff rfl rfl, ite_and]
  rfl

/-- A circuit maps the basis state `|x⟩` to its column `x`. -/
theorem Circuit.eval_ket_apply (C : Circuit m) (x y : Fin m → Bool) :
    (Circuit.eval C (ket x)).ofLp y = (Circuit.matrix C : Matrix _ _ ℂ) y x := by
  simp [Circuit.eval, Matrix.mulVec, dotProduct]

/-- A circuit on `m` qubits with a list of gate codes; the codes of a concatenation of lists. -/
theorem Circuit.ofCodes_flatMap {β : Type*} (l : List β) (f : β → List GateCode) :
    Circuit.ofCodes m (l.flatMap f) = l.flatMap fun b => Circuit.ofCodes m (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.flatMap_cons, Circuit.ofCodes_append, ih]

/-- The circuit `C` on the qubits `e` of a larger register. -/
def Circuit.mapWires (e : Fin m ↪ Fin N) (C : Circuit m) : Circuit N :=
  C.map (PlacedGate.mapWires e)

@[simp] theorem Circuit.mapWires_nil (e : Fin m ↪ Fin N) : Circuit.mapWires e [] = [] := rfl

@[simp] theorem Circuit.mapWires_cons (e : Fin m ↪ Fin N) (g : PlacedGate m) (C : Circuit m) :
    Circuit.mapWires e (g :: C) = g.mapWires e :: Circuit.mapWires e C := rfl

@[simp] theorem Circuit.mapWires_append (e : Fin m ↪ Fin N) (C₁ C₂ : Circuit m) :
    Circuit.mapWires e (C₁ ++ C₂) = Circuit.mapWires e C₁ ++ Circuit.mapWires e C₂ :=
  List.map_append

theorem Circuit.mapWires_mapWires {k : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin N)
    (C : Circuit k) :
    Circuit.mapWires e₂ (Circuit.mapWires e₁ C) = Circuit.mapWires (e₁.trans e₂) C := by
  simp only [Circuit.mapWires, List.map_map]
  exact List.map_congr_left fun g _ => by
    simp only [Function.comp_apply, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => rfl

/-- Placing a gate along `e₁` and then along `e₂` is the same as placing it along `e₁.trans e₂`. -/
theorem place_place {k : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin N) (U : Gate k) :
    place e₂ (place e₁ U) = place (e₁.trans e₂) U := by
  apply Subtype.ext
  ext y x
  have h := PlacedGate.matrix_mapWires e₂ (⟨k, U, e₁⟩ : PlacedGate m) y x
  change (place e₂ (place e₁ U) : Matrix _ _ ℂ) y x =
    (((⟨k, U, e₁⟩ : PlacedGate m).mapWires e₂).matrix : Matrix _ _ ℂ) y x
  rw [place_apply, h]
  exact if_congr (forall_congr' fun _ => imp_congr_left not_exists) rfl rfl

/-- **The entries of a circuit on part of a register** are those of the circuit on the qubits `e`,
when the basis strings agree off `e`. -/
theorem Circuit.matrix_mapWires (e : Fin m ↪ Fin N) (C : Circuit m) (y x : Fin N → Bool) :
    (Circuit.matrix (Circuit.mapWires e C) : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  induction C generalizing y x with
  | nil =>
    simp only [mapWires_nil, matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · simp [hyx, AgreeOff.refl]
    · rw [ite_eq_right hyx]
      split_ifs with h h' <;> first | rfl |
        exact absurd ((glue_comp_of_agreeOff h).symm.trans
          (h' ▸ glue_comp_of_agreeOff (.refl e x))) hyx
  | cons g C ih =>
    simp only [mapWires_cons, matrix_cons, Submonoid.coe_mul, Matrix.mul_apply, ih,
      PlacedGate.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with hyx
    · have hiff (z : Fin N → Bool) : AgreeOff e y z ↔ AgreeOff e z x :=
        ⟨fun h => h.symm.trans hyx, fun h => hyx.trans h.symm⟩
      simp only [hiff, ← ite_and, and_self]
      exact sum_agreeOff_comp e x fun w =>
        (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) w * (g.matrix : Matrix _ _ ℂ) w (x ∘ e)
    · refine sum_eq_zero fun z _ => ?_
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₂.trans h₁) hyx

/-- **Circuits on disjoint parts of a register act independently**: placing circuits `C a` on
pairwise disjoint embeddings `e a` yields the product of their matrix entries when the basis
strings agree off all parts. -/
theorem Circuit.matrix_flatMap_mapWires_indexed {α : Type*} (L : List α)
    (e : α → Fin m ↪ Fin N) (C : α → Circuit m)
    (hL : L.Pairwise fun a b => ∀ i j, e a i ≠ e b j) (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C a)) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ a ∈ L, ∀ i, e a i ≠ j) → y j = x j then
        (L.map fun a => (Circuit.matrix (C a) : Matrix _ _ ℂ) (y ∘ e a) (x ∘ e a)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    rw [List.flatMap_cons, matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hL, matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    -- the only intermediate basis string is `y` on `e a` and `x` elsewhere
    let z₀ (j : Fin N) : Bool := if ∃ i, e a i = j then y j else x j
    have hdisj (b : α) (hb : b ∈ L) (i i' : Fin m) : e b i ≠ e a i' :=
      fun h => ha b hb i' i h.symm
    rw [sum_eq_single z₀]
    · have hz₀e : z₀ ∘ e a = y ∘ e a := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff (e a) z₀ x := fun j hj => ite_eq_right (by simpa using hj)
      have hcond : (∀ j, (∀ b ∈ L, ∀ i, e b i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ b ∈ a :: L, ∀ i, e b i ≠ j) → y j = x j :=
        ⟨fun h j hj => (h j fun b hb => hj b (List.mem_cons_of_mem _ hb)).trans
            (ite_eq_right fun ⟨i, hi⟩ => hj a List.mem_cons_self i hi),
          fun h j hj => by
            by_cases hj' : ∃ i, e a i = j
            · exact (ite_eq_left hj').symm
            · exact (h j (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hj', hj⟩)).trans
                (ite_eq_right hj').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀e, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (b : α) (hb : b ∈ L) : z₀ ∘ e b = x ∘ e b :=
          funext fun i => ite_eq_right fun ⟨i', hi'⟩ => hdisj b hb i i' hi'.symm
        rw [List.map_congr_left fun b hb => by rw [hz₀L b hb], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, e a i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (e a i) fun b hb i' => hdisj b hb i' i).symm.trans (ite_eq_left ⟨i, rfl⟩).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans (ite_eq_right hj).symm
    · exact fun h => absurd (mem_univ _) h

/-- **Copies of a circuit on disjoint parts of a register act independently**: an entry of the
whole is the product of the entries of the copies, when the basis strings agree off all parts. -/
theorem Circuit.matrix_flatMap_mapWires (C : Circuit m) (L : List (Fin m ↪ Fin N))
    (hL : L.Pairwise fun e e' => ∀ i i', e i ≠ e' i') (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap (Circuit.mapWires · C)) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ e ∈ L, ∀ i, e i ≠ j) → y j = x j then
        (L.map fun e : Fin m ↪ Fin N => (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ ⇑e) (x ∘ ⇑e)).prod
      else 0 :=
  by convert Circuit.matrix_flatMap_mapWires_indexed L (fun e => e) (fun _ => C) hL y x

/-- **Circuits on disjoint parts of a register act independently**: an entry of
`Circuit.mapWires e₁ C₁ ++ Circuit.mapWires e₂ C₂` is the product of the entries of `C₁` on `e₁`
and `C₂` on `e₂`, when the basis strings agree off both parts. -/
theorem Circuit.matrix_append_mapWires_of_disjoint {m₁ m₂ : ℕ}
    (e₁ : Fin m₁ ↪ Fin N) (e₂ : Fin m₂ ↪ Fin N) (hdisj : ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂)
    (C₁ : Circuit m₁) (C₂ : Circuit m₂) (y x : Fin N → Bool) :
    (Circuit.matrix (Circuit.mapWires e₁ C₁ ++ Circuit.mapWires e₂ C₂) : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ i₁, e₁ i₁ ≠ j) → (∀ i₂, e₂ i₂ ≠ j) → y j = x j then
        (Circuit.matrix C₁ : Matrix _ _ ℂ) (y ∘ e₁) (x ∘ e₁) *
          (Circuit.matrix C₂ : Matrix _ _ ℂ) (y ∘ e₂) (x ∘ e₂)
      else 0 := by
  rw [matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  let z₀ : Fin N → Bool := glue e₂ (x ∘ e₂) y
  rw [sum_eq_single_of_mem z₀ (mem_univ z₀)]
  · rw [matrix_mapWires, ite_eq_left (agreeOff_glue e₂ _ y).symm, glue_comp, matrix_mapWires,
      show z₀ ∘ e₁ = y ∘ e₁ from funext fun i => glue_of_not e₂ _ y fun i₂ => (hdisj i i₂).symm,
      mul_ite, mul_zero]
    refine if_congr ⟨fun h j h₁ h₂ => (glue_of_not e₂ _ y h₂).symm.trans (h j h₁),
      fun h j h₁ => by
        dsimp only [z₀]
        by_cases hj : ∃ i₂, e₂ i₂ = j
        · obtain ⟨i₂, rfl⟩ := hj
          exact glue_apply_emb e₂ _ y i₂
        · rw [glue_of_not e₂ _ y (forall_not_of_not_exists hj)]
          exact h j h₁ (forall_not_of_not_exists hj)⟩ (mul_comm _ _) rfl
  · intro z _ hz
    rw [matrix_mapWires, matrix_mapWires]
    split_ifs with h₂ h₁
    · refine absurd (funext fun j => ?_) hz
      dsimp only [z₀]
      by_cases hj : ∃ i₂, e₂ i₂ = j
      · obtain ⟨i₂, rfl⟩ := hj
        rw [glue_apply_emb]
        exact h₁ (e₂ i₂) fun i₁ => hdisj i₁ i₂
      · rw [glue_of_not e₂ _ y (forall_not_of_not_exists hj)]
        exact (h₂ j (forall_not_of_not_exists hj)).symm
    all_goals simp

/-! ### Disjoint-wire commutation -/

/-- Product entry formula for two placed gates acting on disjoint wire sets. -/
theorem PlacedGate.matrix_mul_apply_of_disjoint {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) (y x : Fin N → Bool) :
    ((g₁.matrix * g₂.matrix : Matrix.unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  split_ifs with hP
  · let z₀ : Fin N → Bool := glue g₁.wires (x ∘ g₁.wires) y
    rw [Finset.sum_eq_single z₀]
    · have hz1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj =>
        (glue_of_not g₁.wires _ y (forall_not_of_not_exists hj)).symm
      have hz2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := fun j hj => by
        by_cases h1 : ∃ i, g₁.wires i = j
        · obtain ⟨i, rfl⟩ := h1
          exact glue_apply_emb g₁.wires (x ∘ g₁.wires) y i
        · exact (glue_of_not g₁.wires _ y (forall_not_of_not_exists h1)).trans (hP j h1 hj)
      have hzw1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := glue_comp g₁.wires _ y
      have hzw2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := funext fun j =>
        glue_of_not g₁.wires _ y fun i => hdisj i j
      rw [ite_eq_left ⟨hz2, hz1⟩, hzw1, hzw2]
    · intro z _ hz
      refine ite_eq_right fun ⟨h2, h1⟩ => hz (funext fun j => ?_)
      by_cases hj1 : ∃ i, g₁.wires i = j
      · obtain ⟨i, rfl⟩ := hj1
        dsimp only [z₀]
        rw [glue_apply_emb]
        exact h2 _ fun ⟨k, hk⟩ => hdisj i k hk.symm
      · dsimp only [z₀]
        rw [glue_of_not g₁.wires _ y (forall_not_of_not_exists hj1)]
        exact (h1 j hj1).symm
    · exact fun h => absurd (Finset.mem_univ z₀) h
  · refine Finset.sum_eq_zero fun z _ => ite_eq_right fun ⟨h2, h1⟩ =>
      hP fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)

/-- Two placed gates on disjoint wires have commuting unitary matrices. -/
theorem PlacedGate.matrix_comm_of_disjoint {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_mul_apply_of_disjoint hdisj,
    PlacedGate.matrix_mul_apply_of_disjoint (fun i j => (hdisj j i).symm)]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- A circuit and a placed gate acting on disjoint wire sets have commuting unitary matrices. -/
theorem Circuit.matrix_comm_gate_of_disjoint {C : Circuit N} {g : PlacedGate N}
    (hdisj : ∀ g₁ ∈ C, ∀ i j, g₁.wires i ≠ g.wires j) :
    Circuit.matrix C * g.matrix = g.matrix * Circuit.matrix C := by
  induction C with
  | nil => simp
  | cons g₁ C ih =>
    rw [Circuit.matrix_cons, mul_assoc,
      PlacedGate.matrix_comm_of_disjoint (hdisj g₁ List.mem_cons_self),
      ← mul_assoc, ih fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'), mul_assoc]

/-- Two circuits whose gates act on pairwise disjoint wires have commuting unitary matrices. -/
theorem Circuit.matrix_comm_of_disjoint {C₁ C₂ : Circuit N}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₂ with
  | nil => simp
  | cons g₂ C₂ ih =>
    rw [Circuit.matrix_cons, ← mul_assoc,
      ih fun g₁ hg₁ g' hg' => hdisj g₁ hg₁ g' (List.mem_cons_of_mem _ hg'),
      mul_assoc,
      Circuit.matrix_comm_gate_of_disjoint fun g₁ hg₁ => hdisj g₁ hg₁ g₂ List.mem_cons_self,
      ← mul_assoc]

/-- Two circuits mapped onto disjoint embeddings have commuting unitary matrices. -/
theorem Circuit.matrix_comm_mapWires_of_disjoint {m₁ m₂ : ℕ}
    (e₁ : Fin m₁ ↪ Fin N) (e₂ : Fin m₂ ↪ Fin N) (hdisj : ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂)
    (C₁ : Circuit m₁) (C₂ : Circuit m₂) :
    Circuit.matrix (Circuit.mapWires e₁ C₁) * Circuit.matrix (Circuit.mapWires e₂ C₂) =
      Circuit.matrix (Circuit.mapWires e₂ C₂) * Circuit.matrix (Circuit.mapWires e₁ C₁) :=
  Circuit.matrix_comm_of_disjoint fun _ hg₁ _ hg₂ _ _ h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg₂
    exact hdisj _ _ h

/-! ### Relabelled and shifted gate codes -/

/-- The gate code with every qubit number relabelled by `ρ`. -/
def GateCode.relabel (ρ : ℕ → ℕ) (g : GateCode) : GateCode :=
  ⟨g.isHadamard, ρ g.target, g.controls.map ρ⟩

/-- The gate code `g` with every qubit number increased by `o`. -/
def GateCode.shift (o : ℕ) (g : GateCode) : GateCode := g.relabel (· + o)

@[simp] theorem GateCode.shift_zero (g : GateCode) : g.shift 0 = g := by
  rcases g with ⟨h, t, cs⟩
  simp [GateCode.shift, GateCode.relabel]

@[simp] theorem GateCode.qubits_relabel (ρ : ℕ → ℕ) (g : GateCode) :
    (g.relabel ρ).qubits = g.qubits.map ρ := by
  rcases g with ⟨_, _, _⟩
  rfl

@[simp] theorem GateCode.qubits_shift (o : ℕ) (g : GateCode) :
    (g.shift o).qubits = g.qubits.map (· + o) :=
  GateCode.qubits_relabel (· + o) g

/-- The block of qubits `o, …, o + m - 1` of an `N`-qubit register. -/
def blockEmb (o : ℕ) (h : o + m ≤ N) : Fin m ↪ Fin N :=
  ⟨fun i => ⟨i + o, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩

@[simp] theorem blockEmb_apply_val (o : ℕ) (h : o + m ≤ N) (i : Fin m) :
    (blockEmb o h i : ℕ) = i + o := rfl

/-- Single-qubit wire embedding selecting qubit `a` inside an `n`-qubit register. -/
def wire1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : wire1 a i = a := rfl

/-- Two-qubit wire embedding selecting distinct qubits `a` and `b` inside an `n`-qubit register. -/
def wire2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, fun i j h => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h hab
    · simp only [hi, hj, ↓reduceIte] at h
      exact absurd h.symm hab
    · exact Fin.ext (by omega)⟩

@[simp] theorem wire2_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 0 = a := rfl

@[simp] theorem wire2_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 1 = b := rfl

/-- The bits of `glue (blockEmb o h) r X`: those of `r` on the block `o, …, o + m - 1` and those
of `X` elsewhere. -/
theorem glue_blockEmb_apply {o : ℕ} (h : o + m ≤ N) (r : Fin m → Bool) (X : Fin N → Bool)
    (i : Fin N) :
    glue (blockEmb o h) r X i =
      if h' : o ≤ i ∧ (i : ℕ) < o + m then r ⟨i - o, by omega⟩ else X i := by
  split_ifs with h'
  · have : i = blockEmb o h ⟨i - o, by omega⟩ := Fin.ext (Nat.sub_add_cancel h'.1).symm
    conv_lhs => rw [this]
    rw [glue_apply_emb]
  · refine glue_of_not _ _ _ fun j hj => h' ?_
    rw [← hj, blockEmb_apply_val]
    omega

/-- Relabelling preserves the decoded gate when the new labels agree with an embedding of
just its occupied wires. Other labels may coincide or lie outside the destination register. -/
theorem GateCode.toPlacedGate?_relabel_of_eq_some {c : GateCode} {g : PlacedGate m}
    (hg : toPlacedGate? m c = some g) (ρ : ℕ → ℕ) (w : Fin g.arity ↪ Fin N)
    (hw : ∀ i, ρ (g.wires i) = (w i : ℕ)) :
    toPlacedGate? N (c.relabel ρ) = some ⟨g.arity, g.gate, w⟩ := by
  obtain ⟨h, t, cs⟩ := c
  match cs, h, hg with
  | [], h, hg =>
    cases h
    all_goals
      simp only [toPlacedGate?] at hg
      split_ifs at hg
      obtain rfl := Option.some.inj hg
      change Fin 1 ↪ Fin N at w
      have h0 : ρ t = (w ⟨0, by decide⟩ : ℕ) := hw (0 : Fin 1)
      have fit : ρ t < N := by
        rw [h0]
        exact (w _).isLt
      simp only [relabel, toPlacedGate?, List.map_nil,
        dite_eq_left fit, Option.some.injEq]
      simp only [PlacedGate.mk.injEq, heq_eq_eq, true_and]
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact Fin.ext h0
  | [c], false, hg =>
    simp only [toPlacedGate?] at hg
    split_ifs at hg
    obtain rfl := Option.some.inj hg
    change Fin 2 ↪ Fin N at w
    have h0 : ρ c = (w ⟨0, by decide⟩ : ℕ) := hw (0 : Fin 2)
    have h1 : ρ t = (w ⟨1, by decide⟩ : ℕ) := hw (1 : Fin 2)
    have fit : ρ c < N ∧ ρ t < N ∧ ρ c ≠ ρ t := by
      rw [h0, h1]
      simp [Fin.val_inj, w.injective.eq_iff]
    simp only [relabel, toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left fit, Option.some.injEq]
    simp only [PlacedGate.mk.injEq, heq_eq_eq, true_and]
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
  | [c₁, c₂], false, hg =>
    simp only [toPlacedGate?] at hg
    split_ifs at hg
    obtain rfl := Option.some.inj hg
    change Fin 3 ↪ Fin N at w
    have h0 : ρ c₁ = (w ⟨0, by decide⟩ : ℕ) := hw (0 : Fin 3)
    have h1 : ρ c₂ = (w ⟨1, by decide⟩ : ℕ) := hw (1 : Fin 3)
    have h2 : ρ t = (w ⟨2, by decide⟩ : ℕ) := hw (2 : Fin 3)
    have fit : ρ c₁ < N ∧ ρ c₂ < N ∧ ρ t < N ∧ ρ c₁ ≠ ρ c₂ ∧ ρ c₁ ≠ ρ t ∧ ρ c₂ ≠ ρ t := by
      rw [h0, h1, h2]
      simp [Fin.val_inj, w.injective.eq_iff]
    simp only [relabel, toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left fit, Option.some.injEq]
    simp only [PlacedGate.mk.injEq, heq_eq_eq, true_and]
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
  | _ :: _, true, hg => simp [toPlacedGate?] at hg
  | _ :: _ :: _ :: _, false, hg => simp [toPlacedGate?] at hg

/-- **A relabelled well-formed gate code denotes the gate mapped along the embedding** with which
`ρ` agrees on the source register. -/
theorem GateCode.toPlacedGate?_relabel (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : GateCode} (hg : WellFormed m g) :
    toPlacedGate? N (g.relabel ρ) = (toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
  rw [hp, Option.map_some]
  exact toPlacedGate?_relabel_of_eq_some hp ρ (p.wires.trans e) fun i => hρ (p.wires i)

/-- **A shifted well-formed gate code denotes the gate on the shifted block.** -/
theorem GateCode.toPlacedGate?_shift {o : ℕ} (h : o + m ≤ N) {g : GateCode}
    (hg : WellFormed m g) :
    toPlacedGate? N (g.shift o) = (toPlacedGate? m g).map (PlacedGate.mapWires (blockEmb o h)) :=
  toPlacedGate?_relabel (blockEmb o h) (· + o) (fun _ => rfl) hg

/-- Relabelling a well-formed gate code by a function that maps its wires injectively into
`0, …, N - 1` produces a well-formed gate code on `N` qubits. -/
theorem GateCode.WellFormed.relabel {ρ : ℕ → ℕ} {g : GateCode} (hg : WellFormed m g)
    (hρ_lt : ∀ q ∈ g.qubits, ρ q < N)
    (hρ_inj : ∀ q₁ ∈ g.qubits, ∀ q₂ ∈ g.qubits, ρ q₁ = ρ q₂ → q₁ = q₂) :
    WellFormed N (g.relabel ρ) := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, _⟩ := hg
    refine ⟨by simpa [GateCode.relabel] using hlen,
      by simpa [GateCode.relabel, GateCode.qubits, List.map_cons] using hnd.map_on hρ_inj, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨q, hq, rfl⟩
    · exact hρ_lt t List.mem_cons_self
    · exact hρ_lt q (List.mem_cons_of_mem _ hq)
  · obtain ⟨_, rfl⟩ := hg
    exact ⟨hρ_lt t List.mem_cons_self, rfl⟩

/-- A well-formed gate code, shifted by `o`, is well formed on a register of at least `o + m`
qubits. -/
theorem GateCode.WellFormed.shift {o : ℕ} (h : o + m ≤ N) {g : GateCode} (hg : WellFormed m g) :
    WellFormed N (g.shift o) :=
  hg.relabel (fun _ hq => by have := hg.lt_of_mem_qubits hq; omega)
    (fun _ _ _ _ hab => Nat.add_right_cancel hab)

/-- **Relabelled gate codes denote the circuit mapped along an embedding**: relabelling a
well-formed circuit's qubit numbers by a function agreeing with `e : Fin m ↪ Fin N` runs it on the
qubits `e`. -/
theorem Circuit.ofCodes_map_relabel (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) :
    Circuit.ofCodes N (gs.map (GateCode.relabel ρ)) =
      (Circuit.ofCodes m gs).mapWires e := by
  simp only [ofCodes, mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr rfl fun g hg => GateCode.toPlacedGate?_relabel e ρ hρ (hgs g hg)

/-- **Shifted gate codes denote the circuit on a block**: shifting a well-formed circuit's qubit
numbers by `o` runs it on the qubits `o, …, o + m - 1`. -/
theorem Circuit.ofCodes_map_shift {o : ℕ} (h : o + m ≤ N) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) :
    Circuit.ofCodes N (gs.map (GateCode.shift o)) =
      (Circuit.ofCodes m gs).mapWires (blockEmb o h) :=
  ofCodes_map_relabel (blockEmb o h) (· + o) (fun _ => rfl) hgs

end Cslib.Quantum
