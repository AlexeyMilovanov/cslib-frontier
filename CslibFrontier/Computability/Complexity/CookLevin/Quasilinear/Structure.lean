/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Defining
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Decode
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds
import CslibFrontier.Foundations.Data.List.FlatMapRange

/-!
# Structure of the constraint gadgets of the quasilinear formula

The constraints of `Cslib.Complexity.CookLevin.Quasilinear.Layout` come in eight families. This file
proves what the rest of the reduction needs to know about them: the families other than the switches
have at most `MAXI` constraints each, a constraint has at most `8` assertion gates, the gates
defining its fresh variables number at most `A R`, so that the blocks of fresh variables of
different constraints do not overlap, and these gates define their variables in order from smaller
ones. A switch has no fresh variables. The machine data read from a machine fits its layout
(`MachineData.Fits`).

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.count_le_MAXI`,
  `Layout.length_famCons_le`, `Layout.length_famDefs_le`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.defining_famDefs`.
* `Cslib.Complexity.CookLevin.Quasilinear.machineData_fits`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Cslib.BitonicSort

/-- The data of a machine fits a layout: state codes have `S` bits and patterns `2 C` bits. -/
structure MachineData.Fits (Λ : Layout) (D : MachineData) : Prop where
  /-- the bits of the initial state -/
  q0 : D.q0.length = Λ.S
  /-- the bits of the halted state -/
  halt : D.halt.length = Λ.S
  /-- the bits of the allowed pairs -/
  pairs : ∀ bs ∈ D.pairs, bs.length = 2 * Λ.C

namespace Layout

variable (Λ : Layout)

/-- The constraints of each family other than the switches are at most `MAXI`. -/
theorem count_le_MAXI {fam : Family} (hfam : fam ≠ .switch) : Λ.count fam ≤ Λ.MAXI := by
  have : (Λ.N - 1) * Λ.k ≤ Λ.N * Λ.k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  cases fam <;> grind

/-- A constraint has at most eight assertion gates. -/
theorem length_famCons_le (D : MachineData) (X : ℕ → Option Bool) (fam : Family) (inst : ℕ) :
    (Λ.famCons D X fam inst).length ≤ 8 := by
  cases fam <;> grind [famCons]

/-- The finite part fits in a record. -/
theorem C_le_RB : Λ.C ≤ Λ.RB := by grind

/-- Literals about the bits of a record in range are below the fresh variables. -/
private theorem fieldLits_lt {t off : ℕ} {bs : List Bool} (ht : t < Λ.N)
    (h : off + bs.length ≤ Λ.RB) {l : ℕ × Bool} (hl : l ∈ Λ.fieldLits t off bs) :
    l.1 < Λ.AUX := by
  grind [fieldLits]

/-- The number of literals about a field. -/
@[simp, scoped grind =] theorem length_fieldLits (t off : ℕ) (bs : List Bool) :
    (Λ.fieldLits t off bs).length = bs.length := by simp [fieldLits]

variable (D : MachineData) (X : ℕ → Option Bool)

/-- The length of the literals of the first record. -/
private theorem length_initLits (hD : D.Fits Λ) :
    (Λ.initLits D).length = Λ.S + Λ.k * Λ.W + 2 := by
  have h := List.length_flatMap_range (α := ℕ × Bool)
    (T := fun j => Λ.fieldLits 0 (Λ.offPos j) (BitString.lowBits Λ.W Λ.N)) (K := Λ.W)
    (fun _ => by simp) Λ.k
  simp only [initLits, List.length_append, length_fieldLits, length_two, hD.q0, h, Nat.mul_comm Λ.W]

/-- The length of the literals of the last record. -/
private theorem length_finalLits (hD : D.Fits Λ) : (Λ.finalLits D).length = Λ.S + 2 := by
  simp [finalLits, hD.halt]

/-- The literals of the first record are below the fresh variables. -/
private theorem initLits_lt (hD : D.Fits Λ) : ∀ l ∈ Λ.initLits D, l.1 < Λ.AUX := by
  intro l hl
  simp only [initLits, List.mem_append, List.mem_flatMap, List.mem_range] at hl
  rcases hl with (hl | ⟨j, hj, hl⟩) | hl
  · exact Λ.fieldLits_lt (by grind) (by have := hD.q0; grind) hl
  · exact Λ.fieldLits_lt (by grind) (by simpa using Λ.offPos_add_W_le_RB hj) hl
  · exact Λ.fieldLits_lt (by grind) (by grind) hl

/-- The literals of the last record are below the fresh variables. -/
private theorem finalLits_lt (hD : D.Fits Λ) : ∀ l ∈ Λ.finalLits D, l.1 < Λ.AUX := by
  intro l hl
  simp only [finalLits, List.mem_append] at hl
  rcases hl with hl | hl
  · exact Λ.fieldLits_lt (by grind) (by have := hD.halt; grind) hl
  · exact Λ.fieldLits_lt (by grind) (by grind) hl

/-- The literals of the symbol under the input head of a record are below the fresh variables. -/
private theorem inSymLits_lt {t : ℕ} (ht : t < Λ.N) : ∀ l ∈ Λ.inSymLits X t, l.1 < Λ.AUX :=
  fun _ hl => Λ.fieldLits_lt ht (by grind) hl

/-- The match gadget of literals below the fresh variables, from a base at or above them,
defines its variables in order: the literals and the true constant are below the base. -/
private theorem defining_matchGadget_of_lt {β : ℕ} (hβ : Λ.AUX ≤ β) {lits : List (ℕ × Bool)}
    (hl : ∀ l ∈ lits, l.1 < Λ.AUX) : Defining β (matchGadget β vTT lits) :=
  defining_matchGadget (fun l h => (hl l h).trans_le hβ) (by grind)

/-- The gates defining the fresh variables of a constraint number at most `A R`. -/
theorem length_famDefs_le (hD : D.Fits Λ) (fam : Family) (inst : ℕ) :
    (Λ.famDefs D X fam inst).length ≤ Λ.A D.pairs.length := by
  cases fam <;> simp only [famDefs]
  · grind
  · simp only [length_matchGadget, length_initLits Λ D hD]; grind
  · simp only [length_matchGadget, length_finalLits Λ D hD]; grind
  · rw [length_tableGadget _ _ _ _ (by simp +contextual [stepPats])]
    grind
  · simp only [length_matchGadget, inSymLits, length_fieldLits, length_two]; grind
  · simp only [length_addGadget, length_posPairs]; grind
  · split_ifs <;> simp only [List.length_append, length_ltGadget, length_eqGadget,
      length_keyPairs, length_samePairs, List.length_cons, List.length_nil] <;> grind
  · simp

/-- The block of fresh variables of a constraint other than a switch ends below
`AUX + 7 * MAXI * A R`. -/
private theorem vAux_add_A_le (R : ℕ) {fam : Family} (hfam : fam ≠ .switch) {inst : ℕ}
    (hinst : inst < Λ.count fam) :
    Λ.vAux R fam inst 0 + Λ.A R ≤ Λ.AUX + 7 * Λ.MAXI * Λ.A R := by
  have hcm := Λ.count_le_MAXI hfam
  have hf : fam.index ≤ 6 := by cases fam <;> simp_all [Family.index]
  have h1 : fam.index * Λ.MAXI + inst + 1 ≤ 7 * Λ.MAXI := by
    have := Nat.mul_le_mul_right Λ.MAXI hf; omega
  have h2 := Nat.mul_le_mul_right (Λ.A R) h1
  grind

/-- The gates defining the fresh variables of a constraint define them in order, from smaller
variables, so any assignment of the primary variables extends. -/
theorem defining_famDefs (hD : D.Fits Λ) {fam : Family} {inst : ℕ}
    (hinst : inst < Λ.count fam) :
    Defining (Λ.vAux D.pairs.length fam inst 0) (Λ.famDefs D X fam inst) := by
  have hβ : Λ.AUX ≤ Λ.vAux D.pairs.length fam inst 0 := by grind
  cases fam <;> simp only [famDefs]
  · simp only [defining_cons_iff, defining_nil, Gate.Op.IsDefining]; grind
  · exact Λ.defining_matchGadget_of_lt hβ (Λ.initLits_lt D hD)
  · exact Λ.defining_matchGadget_of_lt hβ (Λ.finalLits_lt D hD)
  · refine defining_tableGadget (fun π hπ => ?_) (by grind) (by grind)
    grind [stepPats]
  · exact Λ.defining_matchGadget_of_lt hβ (Λ.inSymLits_lt X (by grind))
  · have hk : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [count, h] at hinst
    have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk).2 hinst
    have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk
    exact defining_addGadget (by grind [posPairs]) (by grind) (by grind) (by grind)
  · have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul Λ.N_pos).2 hinst
    have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
    split_ifs with h0
    · simp only [defining_cons_iff, defining_nil, Gate.Op.IsDefining]; grind
    · refine defining_append (defining_append
          (defining_ltGadget (by grind [keyPairs]) (by grind)) ?_) ?_
      · simp only [length_ltGadget, length_keyPairs]
        exact defining_eqGadget (by grind [samePairs]) (by grind)
      · simp only [List.length_append, length_ltGadget, length_eqGadget, length_keyPairs,
          length_samePairs, defining_cons_iff, defining_nil, Gate.Op.IsDefining]
        grind
  · exact defining_nil _

/-- The assertion gates of a constraint only mention variables below the end of the fresh
variables. -/
private theorem vars_famCons_lt (hD : D.Fits Λ) {fam : Family} {inst : ℕ}
    (hinst : inst < Λ.count fam) {g : Gate} (hg : g ∈ Λ.famCons D X fam inst) :
    g.out < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.a < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.b < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.c < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length := by
  by_cases hsw : fam = .switch
  · subst hsw
    have hb : inst % Λ.P < Λ.P := Nat.mod_lt _ Λ.P_pos
    have h1 : inst / Λ.P < Λ.k * Λ.L * Λ.N := (Nat.div_lt_iff_lt_mul Λ.P_pos).2 hinst
    have hw : inst / Λ.P % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
    have h2 : inst / Λ.P / Λ.N < Λ.k * Λ.L := (Nat.div_lt_iff_lt_mul Λ.N_pos).2 h1
    have hℓ : inst / Λ.P / Λ.N % Λ.L < Λ.L := Nat.mod_lt _ Λ.L_pos
    have hj : inst / Λ.P / Λ.N / Λ.L < Λ.k := (Nat.div_lt_iff_lt_mul Λ.L_pos).2 h2
    have hpw : partner (Λ.expo (inst / Λ.P / Λ.N % Λ.L)) (inst / Λ.P % Λ.N) < Λ.N :=
      partner_lt (Λ.expo_lt hℓ) hw
    have hlw := low_le (Λ.expo (inst / Λ.P / Λ.N % Λ.L)) (inst / Λ.P % Λ.N)
    simp only [famCons, List.mem_singleton] at hg
    subst hg
    grind
  · have hβB := Λ.vAux_add_A_le D.pairs.length hsw hinst
    cases fam <;> simp only [famCons] at hg
    · grind
    · grind [matchOut, length_initLits]
    · grind [matchOut, length_finalLits]
    · grind [tableOut]
    · grind [matchOut, inSymLits]
    · grind [addOut]
    · have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul Λ.N_pos).2 hinst
      have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
      grind [ltOut, eqOut]
    · exact absurd rfl hsw

/-- **Every variable of every gate of a constraint is below the end of the fresh variables.** -/
theorem vars_famGates_lt (hD : D.Fits Λ) {fam : Family} {inst : ℕ}
    (hinst : inst < Λ.count fam) {g : Gate} (hg : g ∈ Λ.famGates D X fam inst) :
    g.out < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.a < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.b < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length ∧
      g.c < Λ.AUX + 7 * Λ.MAXI * Λ.A D.pairs.length := by
  rcases List.mem_append.1 hg with hg | hg
  · have hfam : fam ≠ .switch := by rintro rfl; simp [famDefs] at hg
    have hβB := Λ.vAux_add_A_le D.pairs.length hfam hinst
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
    have hdef := Λ.defining_famDefs D X hD hinst i hi
    have hlen := Λ.length_famDefs_le D X hD fam inst
    grind
  · exact Λ.vars_famCons_lt D X hD hinst hg

end Layout

/-- The data read from a machine fits the layout of the machine. -/
theorem machineData_fits {k : ℕ} {State : Type} [Fintype State]
    (ntm : Turing.MultiTapeNTM k Bool State) (κ : ℕ) :
    (machineData ntm).Fits (layoutOf k State κ) where
  q0 := by simp [machineData]
  halt := by simp [machineData]
  pairs := by simp +contextual [machineData]

end Cslib.Complexity.CookLevin.Quasilinear
