/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.StateTransition

import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# Register-Count Reductions for Fixed-Memory Word-RAM Data Structures

This file lifts the core `3`-register Word-RAM reduction in
`CslibFrontier.Computability.WordRAM.RegisterReduce` to fixed-memory data structures while keeping
the repository's register-based calling conventions intact:

1. **Reusable doorstep entry/exit bridge (`parkPairs`, `unparkPairs`, `wrapBody`):** Uses slot
   `base + 0` (`off = 1`, `slots = r + 1`) as a temporary `1`-word doorstep so operation arguments
   can be copied from arbitrary caller-facing registers into parked virtual-register slots
   `base + 1, …, base + r` without overwriting unread arguments, restoring `mem[base] = 0` before
   invoking `compileCode` renamed onto `coreMap p0 p1 pBase`. Results are loaded back via
   `unparkPairs` without touching memory.
2. **Standalone `DynamicProgram` and `DynamicCertificate`:** Reduces any `r`-register program with
   `k_in` input registers and `k_out` output registers to
   `physRegs k_in k_out = max 3 (1 + max k_in k_out)` physical registers, with a single persistent
   register `physBase`. Provides both `reduceDynamicCertificate` (arbitrary `subWidth : Bool` with
   `L`-bounded source executions) and an unconditional `w + 1`-width specialization requiring no
   read-address bound on `P.code` (`reduceDynamicCertificateSuccWidth`), together with
   `DataStructure.Amortized` and `DataStructure.Bound` transport.
3. **Fixed-memory `SubroutineCode` and deterministic `StateTransitionImpl`:** Absorbs the `r_ds + 1`
   parked register and doorstep slots directly into reported capacity
   `space' = C.space + (r_ds + 1)` and collapses persistent register state to the single register
   `L.pBase` (`input' q = decide (q ≠ L.pBase)`). Callers supply a `SubroutineLayout` capturing the
   five distinct `zeroFillCode` registers (`clear_nodup`), `initParams`, operation I/O pairs, and a
   write-free `allocSpanPhys` (`span_exec` asserts `x₁.mem = x.mem`).
## Main definitions

* `Cslib.DataStructure.WordRAM.RegisterReduce.coreMap`, `parkPairs`, `unparkPairs`, `wrapBody`:
  reusable doorstep register-parking and unparking bridge (`off = 1, slots = r + 1`).
* `Cslib.DataStructure.WordRAM.RegisterReduce.physRegs`, `reduceDynamicProgram`,
  `initDynamicData`, `reduceDynamicCertificate`: reduction for standalone `DynamicProgram`.
* `Cslib.DataStructure.WordRAM.RegisterReduce.SubroutineLayout`, `reduceSubroutineCode`,
  `reduceStateTransition`, `reduceStateTransitionBlock`: reduction for fixed-memory deterministic
  `StateTransitionImpl`.
-/

public section

namespace Cslib.DataStructure.WordRAM.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM

universe u v z

/-! ## §1. Core register map and doorstep entry/exit bridge -/

private theorem exists_find?_eq_some {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hpx : p x = true) : ∃ u, l.find? p = some u ∧ u ∈ l ∧ p u = true := by
  cases hf : l.find? p with
  | none => exact absurd hpx (List.find?_eq_none.mp hf x hx)
  | some u => exact ⟨u, rfl, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

private theorem length_filter_ne_add_eq {α β : Type*} [DecidableEq β] (f : α → β) (b : β)
    (l : List α) :
    (l.filter fun x => decide (f x ≠ b)).length +
      (l.filter fun x => decide (f x = b)).length = l.length := by
  have h := List.length_eq_length_filter_add (fun x => decide (f x = b)) (l := l)
  simpa only [decide_not, Nat.add_comm] using h.symm

/-- Embed the `3` core working registers `(r0, r1, rBase)` into `Fin r_phys`. -/
@[expose] def coreMap {r_phys : ℕ} (p0 p1 pBase : Fin r_phys) : Fin 3 → Fin r_phys :=
  ![p0, p1, pBase]

/-- `coreMap p0 p1 pBase` is injective whenever the three chosen registers are distinct. -/
theorem coreMap_injective {r_phys : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase) :
    (coreMap p0 p1 pBase).Injective := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [coreMap, h01, h01.symm, h0b, h0b.symm, h1b, h1b.symm] at hij
  all_goals rfl

/-- Exact instruction count executed by `parkPairs` for a list of `k` register pairs. -/
abbrev parkSteps (k : ℕ) : ℕ := 5 + 3 * k

/-- Exact instruction count executed by `unparkPairs` for a list of `k` register pairs. -/
abbrev unparkSteps (k : ℕ) : ℕ := 3 * k

/-- Combined doorstep entry/exit instruction overhead for `k_in` input and `k_out` output pairs. -/
abbrev callOverhead (k_in k_out : ℕ) : ℕ := parkSteps k_in + unparkSteps k_out

/-- Canonical virtual `r`-register state decoded from the doorstep layout (`off = 1, slots = r + 1`)
in an `r_phys`-register machine configuration. -/
@[expose] def decodePhys {r_phys : ℕ} (base r : ℕ) (z : Data r_phys) : Data r where
  regs j := z.mem (base + 1 + j.val)
  mem a := z.mem (shiftAddr base (r + 1) a)

/-- Decoding `decodePhys` inverts `embMem base 1 (r + 1) door`. -/
theorem decodePhys_embMem {r_phys r : ℕ} (base door : ℕ) (regs : Fin r_phys → ℕ) (x : Data r) :
    decodePhys base r ⟨regs, embMem base 1 (r + 1) door x⟩ = x := by
  ext j
  · exact embMem_slot (by omega) x j
  · exact embMem_shiftAddr base 1 (r + 1) door x j

private theorem embMem_decodePhys_of_not_mem {r base : ℕ} (x : Data r) (m : ℕ → ℕ)
    (hm : x.mem = fun a => m (shiftAddr base (r + 1) a)) {a : ℕ}
    (hout : ¬(base ≤ a ∧ a < base + (r + 1))) :
    embMem base 1 (r + 1) 0 x a = m a := by
  by_cases hlt : a < base
  · rw [embMem_eq_of_lt _ _ _ _ _ hlt, hm]
    simp [shiftAddr, hlt]
  · have hsh : a = shiftAddr base (r + 1) (a - (r + 1)) := by
      rw [shiftAddr_ge (by omega)]
      omega
    conv_lhs => rw [hsh, embMem_shiftAddr]
    simp only [hm, ← hsh]

/-- Re-embedding `decodePhys base r z` with `door = 0` recovers `z.mem` whenever `z.mem base = 0`.
-/
theorem embMem_decodePhys {r_phys r : ℕ} {base : ℕ} {z : Data r_phys} (hdoor : z.mem base = 0) :
    embMem base 1 (r + 1) 0 (decodePhys base r z) = z.mem := by
  funext a
  by_cases hwin : base ≤ a ∧ a < base + (r + 1)
  · by_cases heq : a = base
    · subst heq
      rw [embMem_door (by omega) (by omega), hdoor]
    · let j : Fin r := ⟨a - base - 1, by omega⟩
      have ha : a = base + 1 + j.val := by
        dsimp only [j]
        omega
      rw [ha, embMem_slot (by omega)]
      rfl
  · exact embMem_decodePhys_of_not_mem (decodePhys base r z) z.mem rfl hwin

/-- `decodePhys` preserves word-boundedness. -/
theorem decodePhys_bounded {r_phys r w : ℕ} {base : ℕ} {z : Data r_phys} (hz : z.Bounded w) :
    (decodePhys base r z).Bounded w :=
  ⟨fun j => hz.2 (base + 1 + j.val), fun a => hz.2 (shiftAddr base (r + 1) a)⟩

/-- Shifted embedding lifts a `Modifies` guarantee on `[base, base + space)` to
`[base, base + (space + slots))`. -/
theorem embMem_modifies {r base off slots door space : ℕ} {x y : Data r}
    (hmod : Modifies (Block.mk base space).footprint x.mem y.mem) :
    Modifies (Block.mk base (space + slots)).footprint
      (embMem base off slots door x) (embMem base off slots door y) := by
  intro a ha
  simp only [Block.mem_footprint, Block.Owns] at ha
  by_cases hlt : a < base
  · rw [embMem_eq_of_lt _ _ _ _ _ hlt, embMem_eq_of_lt _ _ _ _ _ hlt]
    exact hmod a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  · have hsh : a = shiftAddr base slots (a - slots) := by
      rw [shiftAddr_ge (by omega)]
      omega
    have hmod_a := hmod (a - slots) (by simp only [Block.mem_footprint, Block.Owns]; omega)
    rw [hsh, embMem_shiftAddr, embMem_shiftAddr]
    exact hmod_a

private def storeOnePair {B : Basis} {r_phys r : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase src : Fin r_phys) (dst : Fin r) : Code B r_phys :=
  .seq (.op (.const p0 (1 + dst.val)))
    (.seq (.op (addOp φ p0 p0 pBase))
      (.op (.store p0 src)))

private def parkList {B : Basis} {r_phys r : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase : Fin r_phys) : List (Fin r_phys × Fin r) → Code B r_phys
  | [] => .skip
  | (src, dst) :: rest => .seq (storeOnePair φ p0 pBase src dst) (parkList φ p0 pBase rest)

/-- Park arbitrary `(src, dst)` pairs into slots `base + 1 + dst.val` via doorstep `mem[base]`,
then clear `p0`, `p1`, and `mem[base]` to `0` (`5 + 3 * pairs.length` instructions). -/
def parkPairs {B : Basis} {r_phys r : ℕ} (φ : exactAdditive.Simulates B)
    (p0 p1 pBase : Fin r_phys) (pairs : List (Fin r_phys × Fin r)) : Code B r_phys :=
  let neList := pairs.filter (fun p => decide (p.1 ≠ p0))
  let eqList := (pairs.filter (fun p => decide (p.1 = p0))).map (fun p => (p1, p.2))
  .seq (.op (.store pBase p0))
    (.seq (parkList φ p0 pBase neList)
      (.seq (.op (.load p1 pBase))
        (.seq (parkList φ p0 pBase eqList)
          (.seq (.op (.const p0 0))
            (.seq (.op (.const p1 0))
              (.op (.store pBase p0)))))))

private theorem foldSeq_not_readsWidth {B : Basis} {r_phys : ℕ} {α : Type*}
    (step : α → Code B r_phys) (build : List α → Code B r_phys) (hnil : build [] = .skip)
    (hcons : ∀ a l, build (a :: l) = .seq (step a) (build l))
    (hstep : ∀ a, ¬(step a).ReadsWidth) (l : List α) : ¬(build l).ReadsWidth := by
  induction l with
  | nil => simp [hnil, Code.ReadsWidth]
  | cons a tl ih => simp [hcons, Code.ReadsWidth, hstep a, ih]

/-- `parkPairs` never reads the machine word width. -/
theorem parkPairs_not_readsWidth {B : Basis} {r_phys r : ℕ} (φ : exactAdditive.Simulates B)
    (p0 p1 pBase : Fin r_phys) (pairs : List (Fin r_phys × Fin r)) :
    ¬(parkPairs φ p0 p1 pBase pairs).ReadsWidth := by
  have hpl := foldSeq_not_readsWidth (fun p : Fin r_phys × Fin r => storeOnePair φ p0 pBase p.1 p.2)
    (parkList φ p0 pBase) rfl (fun _ _ => rfl) fun _ => by
      simpa only [storeOnePair, Code.ReadsWidth, not_or] using
        ⟨id, addOp_not_readsWidth φ p0 p0 pBase, id⟩
  simp [parkPairs, Code.ReadsWidth, Op.ReadsWidth, hpl]

private def parkMem {r_phys r : ℕ} (base : ℕ) (regs : Fin r_phys → ℕ) :
    List (Fin r_phys × Fin r) → (ℕ → ℕ) → (ℕ → ℕ)
  | [], m => m
  | (src, dst) :: rest, m =>
      parkMem base regs rest (Function.update m (base + 1 + dst.val) (regs src))

/-- Virtual register update produced by parking `pairs` from physical register file `phys`. -/
@[expose] def updateVirtRegs {r_phys r : ℕ} (pairs : List (Fin r_phys × Fin r))
    (phys : Fin r_phys → ℕ) (x : Data r) : Data r where
  regs j := match pairs.find? (fun p => decide (p.2 = j)) with
    | some p => phys p.1
    | none => x.regs j
  mem := x.mem

/-- Updating parked virtual registers with word-bounded physical values preserves boundedness. -/
theorem updateVirtRegs_bounded {r_phys r w : ℕ} (pairs : List (Fin r_phys × Fin r))
    {phys : Fin r_phys → ℕ} {x : Data r} (hp : ∀ q, Fits w (phys q)) (hx : x.Bounded w) :
    (updateVirtRegs pairs phys x).Bounded w := by
  refine ⟨fun j => ?_, hx.2⟩
  simp only [updateVirtRegs]
  cases pairs.find? (fun u => decide (u.2 = j)) with
  | none => exact hx.1 j
  | some u => exact hp u.1

/-- Register file obtained by clearing `p0` and `p1` to `0`. -/
@[expose] def clearCoreRegs {r_phys : ℕ} (p0 p1 : Fin r_phys) (regs : Fin r_phys → ℕ) :
    Fin r_phys → ℕ :=
  Function.update (Function.update regs p0 0) p1 0

private theorem clearCoreRegs_bounded {r_phys w : ℕ} {p0 p1 : Fin r_phys}
    {regs : Fin r_phys → ℕ} (hr : ∀ q, Fits w (regs q)) (q : Fin r_phys) :
    Fits w (clearCoreRegs p0 p1 regs q) := by
  by_cases h1 : q = p1
  · subst h1
    simp [clearCoreRegs, Fits]
  · by_cases h0 : q = p0
    · subst h0
      simp [clearCoreRegs, h1, Fits]
    · simpa [clearCoreRegs, h1, h0] using hr q

private theorem parkMem_congr_regs {r_phys r : ℕ} (base : ℕ) {regs₁ regs₂ : Fin r_phys → ℕ}
    {l : List (Fin r_phys × Fin r)} (h : ∀ p ∈ l, regs₁ p.1 = regs₂ p.1) (m : ℕ → ℕ) :
    parkMem base regs₁ l m = parkMem base regs₂ l m := by
  induction l generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [parkMem, h hd List.mem_cons_self]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) _

private theorem parkMem_of_forall_ne {r_phys r : ℕ} (base : ℕ) (regs : Fin r_phys → ℕ)
    (l : List (Fin r_phys × Fin r)) (m : ℕ → ℕ) {a : ℕ}
    (ha : ∀ p ∈ l, a ≠ base + 1 + p.2.val) :
    parkMem base regs l m a = m a := by
  induction l generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    rw [parkMem, ih _ (fun p hp => ha p (List.mem_cons_of_mem _ hp)),
      Function.update_of_ne (ha hd List.mem_cons_self)]

private theorem parkMem_slot_of_mem {r_phys r : ℕ} (base : ℕ) (regs : Fin r_phys → ℕ)
    (l : List (Fin r_phys × Fin r)) (m : ℕ → ℕ) {j : Fin r} {v : ℕ}
    (hmem : ∃ p ∈ l, p.2 = j) (hval : ∀ p ∈ l, p.2 = j → regs p.1 = v) :
    parkMem base regs l m (base + 1 + j.val) = v := by
  induction l generalizing m with
  | nil =>
    obtain ⟨_, hp, _⟩ := hmem
    cases hp
  | cons hd tl ih =>
    by_cases htl : ∃ p ∈ tl, p.2 = j
    · exact ih _ htl (fun p hp => hval p (List.mem_cons_of_mem _ hp))
    · obtain ⟨p, hp, hpj⟩ := hmem
      rcases List.mem_cons.mp hp with rfl | hptl
      · rw [parkMem, parkMem_of_forall_ne]
        · simp [hpj, hval p List.mem_cons_self hpj]
        · intro q hq heq
          exact htl ⟨q, hq, Fin.ext (by omega)⟩
      · exact absurd ⟨p, hptl, hpj⟩ htl

private theorem parkList_execBoundedExact {B : Basis} {r_phys r w' L' base : ℕ}
    (φ : exactAdditive.Simulates B) {p0 pBase : Fin r_phys} (h0b : p0 ≠ pBase)
    (hfit : Fits w' (base + (r + 1))) (hL : base + (r + 1) ≤ L')
    (l : List (Fin r_phys × Fin r)) (hne : ∀ p ∈ l, p.1 ≠ p0) (x : Data r_phys)
    (hb : x.regs pBase = base) :
    ∃ r0', ExecBoundedExact w' L' (parkList φ p0 pBase l) x
      ⟨Function.update x.regs p0 r0', parkMem base x.regs l x.mem⟩ (3 * l.length) := by
  induction l generalizing x with
  | nil =>
    refine ⟨x.regs p0, ?_⟩
    simpa [parkList, parkMem, Function.update_eq_self] using ExecBoundedExact.skip
  | cons hd tl ih =>
    obtain ⟨src, dst⟩ := hd
    have hdst : dst.val < r := dst.isLt
    have hsrc_ne : src ≠ p0 := hne (src, dst) List.mem_cons_self
    have h1 : ExecBoundedExact (B := B) w' L' (.op (.const p0 (1 + dst.val))) x
        (x.set p0 (1 + dst.val)) 1 :=
      .op trivial (by simp [Op.eval, Data.put_of_fits (hfit.of_le (by omega : 1 + dst.val ≤ _))])
    have hadd_eval := eval_addOp φ p0 p0 pBase (x.set p0 (1 + dst.val)) (by
      simp only [Data.set, Function.update_self, Function.update_of_ne h0b.symm, hb]
      exact hfit.of_le (by omega))
    have h2 : ExecBoundedExact (B := B) w' L' (.op (addOp φ p0 p0 pBase)) (x.set p0 (1 + dst.val))
        (x.set p0 (base + 1 + dst.val)) 1 := .op trivial (by
      simpa only [Data.set, Function.update_idem, Function.update_self,
        Function.update_of_ne h0b.symm, hb, Nat.add_comm (1 + dst.val) base, Nat.add_assoc]
        using hadd_eval)
    let x₁ : Data r_phys := ⟨Function.update x.regs p0 (base + 1 + dst.val),
      Function.update x.mem (base + 1 + dst.val) (x.regs src)⟩
    have h3 : ExecBoundedExact (B := B) w' L' (.op (.store p0 src))
        (x.set p0 (base + 1 + dst.val)) x₁ 1 :=
      .op (by simp [Op.BoundedAccess, Data.set]; omega)
        (by simp [Op.eval, Data.set, Data.write, Function.update_of_ne hsrc_ne, x₁])
    obtain ⟨r0', htl⟩ := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) x₁
      (by simp [x₁, Function.update_of_ne h0b.symm, hb])
    have hm_eq : parkMem base x₁.regs tl x₁.mem = parkMem base x.regs ((src, dst) :: tl) x.mem :=
      parkMem_congr_regs base
        (fun p hp => Function.update_of_ne (hne p (List.mem_cons_of_mem _ hp)) _ _) _
    have hr_eq : Function.update x₁.regs p0 r0' = Function.update x.regs p0 r0' := by
      simp [x₁, Function.update_idem]
    refine ⟨r0', ?_⟩
    rw [← hr_eq, ← hm_eq, List.length_cons]
    simpa [parkList, storeOnePair, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using (h1.seq (h2.seq h3)).seq htl

private theorem parkMem_parkPairs {r_phys r : ℕ} (base : ℕ) {p0 p1 : Fin r_phys}
    (pairs : List (Fin r_phys × Fin r)) (x : Data r_phys) (r₃ : Fin r_phys → ℕ)
    (hr₃ : r₃ p1 = x.regs p0)
    (hagree : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 = p₂.2 → x.regs p₁.1 = x.regs p₂.1) :
    let neList := pairs.filter (fun p => decide (p.1 ≠ p0))
    let eqList := (pairs.filter (fun p => decide (p.1 = p0))).map (fun p => (p1, p.2))
    Function.update (parkMem base r₃ eqList
      (parkMem base x.regs neList (Function.update x.mem base (x.regs p0)))) base 0 =
      embMem base 1 (r + 1) 0 (updateVirtRegs pairs x.regs (decodePhys base r x)) := by
  intro neList eqList
  funext a
  by_cases hwin : base ≤ a ∧ a < base + (r + 1)
  · by_cases hbase : a = base
    · subst hbase
      rw [Function.update_self, embMem_door (by omega) (by omega)]
    · let j : Fin r := ⟨a - base - 1, by omega⟩
      have ha : a = base + 1 + j.val := by
        dsimp only [j]
        omega
      rw [ha, Function.update_of_ne (by omega), embMem_slot (by omega)]
      simp only [updateVirtRegs]
      cases hfind : pairs.find? (fun p => decide (p.2 = j)) with
      | none =>
        have hno : ∀ p ∈ pairs, p.2 ≠ j := fun p hp h =>
          List.find?_eq_none.mp hfind p hp (decide_eq_true h)
        rw [parkMem_of_forall_ne _ _ _ _ (fun p hp heq => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            dsimp only at heq
            exact hno q (List.mem_filter.mp hq).1 (Fin.ext (by omega))),
          parkMem_of_forall_ne _ _ _ _ (fun p hp heq =>
            hno p (List.mem_filter.mp hp).1 (Fin.ext (by omega))),
          Function.update_of_ne (by omega)]
        rfl
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hp_j : p.2 = j := of_decide_eq_true
          (List.find?_some (p := fun q : Fin r_phys × Fin r => decide (q.2 = j)) hfind)
        by_cases heq_m : ∃ q ∈ eqList, q.2 = j
        · exact parkMem_slot_of_mem base r₃ eqList _ heq_m fun q hq hqj => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
            have ⟨hu_m, hu0⟩ := List.mem_filter.mp hu
            rw [hr₃, ← of_decide_eq_true hu0]
            exact hagree u hu_m p hp_mem (hqj.trans hp_j.symm)
        · rw [parkMem_of_forall_ne _ _ _ _ fun q hq heq => heq_m ⟨q, hq, Fin.ext (by omega)⟩]
          have hp_ne : p.1 ≠ p0 := fun hp0 => heq_m ⟨(p1, p.2),
            List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true hp0⟩, rfl⟩, hp_j⟩
          exact parkMem_slot_of_mem base x.regs neList _
            ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true hp_ne⟩, hp_j⟩
            fun q hq hqj => hagree q (List.mem_filter.mp hq).1 p hp_mem (hqj.trans hp_j.symm)
  · have hne : a ≠ base := by omega
    have hslot : ∀ (q : Fin r_phys × Fin r), q ∈ neList ∨ q ∈ eqList → a ≠ base + 1 + q.2.val :=
      fun _ _ => by omega
    rw [embMem_decodePhys_of_not_mem _ x.mem rfl hwin, Function.update_of_ne hne,
      parkMem_of_forall_ne _ _ _ _ (fun q hq => hslot q (Or.inr hq)),
      parkMem_of_forall_ne _ _ _ _ (fun q hq => hslot q (Or.inl hq)), Function.update_of_ne hne]

/-- Exact bounded execution of `parkPairs`, updating only slots in `[base, base + (r + 1))` and
restoring `p0`, `p1`, and the doorstep `mem[base]` to `0`. -/
theorem parkPairs_execBoundedExact {B : Basis} {r_phys r w' L' base : ℕ}
    (φ : exactAdditive.Simulates B) {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (hfit : Fits w' (base + (r + 1))) (hL : base + (r + 1) ≤ L')
    (pairs : List (Fin r_phys × Fin r)) (x : Data r_phys) (hb : x.regs pBase = base)
    (hagree : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 = p₂.2 → x.regs p₁.1 = x.regs p₂.1) :
    ExecBoundedExact w' L' (parkPairs φ p0 p1 pBase pairs) x
      ⟨clearCoreRegs p0 p1 x.regs,
        embMem base 1 (r + 1) 0 (updateVirtRegs pairs x.regs (decodePhys base r x))⟩
      (parkSteps pairs.length) := by
  let neList := pairs.filter (fun p => decide (p.1 ≠ p0))
  let eqList := (pairs.filter (fun p => decide (p.1 = p0))).map (fun p => (p1, p.2))
  let x₁ : Data r_phys := x.write base (x.regs p0)
  have h1 : ExecBoundedExact (B := B) w' L' (.op (.store pBase p0)) x x₁ 1 :=
    .op (by simp [Op.BoundedAccess, hb]; omega) (by simp [Op.eval, hb, x₁])
  obtain ⟨r0a, h2⟩ := parkList_execBoundedExact φ h0b hfit hL neList
    (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2) x₁ hb
  let x₂ : Data r_phys := ⟨Function.update x.regs p0 r0a, parkMem base x.regs neList x₁.mem⟩
  have hx₂_b : x₂.regs pBase = base := by
    simp [x₂, h0b.symm, hb]
  have hx₂_door : x₂.mem base = x.regs p0 := by
    dsimp only [x₂]
    rw [parkMem_of_forall_ne _ _ _ _ (fun _ _ => by omega)]
    simp [x₁, Data.write]
  let x₃ : Data r_phys := x₂.set p1 (x.regs p0)
  have h3 : ExecBoundedExact (B := B) w' L' (.op (.load p1 pBase)) x₂ x₃ 1 :=
    .op (by simp [Op.BoundedAccess, hx₂_b]; omega) (by simp [Op.eval, x₃, hx₂_b, hx₂_door])
  obtain ⟨r0b, h4⟩ := parkList_execBoundedExact φ h0b hfit hL eqList
    (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact h01.symm) x₃
    (by simp [x₃, Data.set, h1b.symm, hx₂_b])
  let x₄ : Data r_phys := ⟨Function.update x₃.regs p0 r0b, parkMem base x₃.regs eqList x₂.mem⟩
  have h0f : Fits w' 0 := hfit.of_le (Nat.zero_le _)
  have h5 : ExecBoundedExact (B := B) w' L' (.op (.const p0 0)) x₄ (x₄.set p0 0) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits h0f])
  have h6 : ExecBoundedExact (B := B) w' L' (.op (.const p1 0)) (x₄.set p0 0)
      ((x₄.set p0 0).set p1 0) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits h0f])
  let x₇ : Data r_phys := ((x₄.set p0 0).set p1 0).write base 0
  have hpb : ((x₄.set p0 0).set p1 0).regs pBase = base := by
    simp [x₄, x₃, Data.set, h1b.symm, h0b.symm, hx₂_b]
  have hp0 : ((x₄.set p0 0).set p1 0).regs p0 = 0 := by simp [Data.set, h01]
  have h7 : ExecBoundedExact (B := B) w' L' (.op (.store pBase p0))
      ((x₄.set p0 0).set p1 0) x₇ 1 :=
    .op (by simp [Op.BoundedAccess, hpb]; omega) (by simp [Op.eval, hpb, hp0, x₇])
  have hlen : neList.length + eqList.length = pairs.length := by
    simpa only [neList, eqList, List.length_map] using length_filter_ne_add_eq Prod.fst p0 pairs
  have hx₇_eq : x₇ = ⟨clearCoreRegs p0 p1 x.regs,
      embMem base 1 (r + 1) 0 (updateVirtRegs pairs x.regs (decodePhys base r x))⟩ := by
    refine Data.ext (funext fun a => ?_)
      (parkMem_parkPairs base pairs x x₃.regs (by simp [x₃]) hagree)
    simp only [x₇, x₄, x₃, x₂, Data.write, Data.set, clearCoreRegs]
    by_cases h1a : a = p1
    · subst h1a
      simp
    · by_cases h0a : a = p0
      · subst h0a
        simp [h01]
      · simp [h1a, h0a]
  have hsteps : 1 + (3 * neList.length + (1 + (3 * eqList.length + (1 + (1 + 1))))) =
      parkSteps pairs.length := by
    simp only [parkSteps]
    omega
  rw [← hsteps, ← hx₇_eq]
  exact h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))

private def loadOnePair {B : Basis} {r r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase : Fin r_phys) (src : Fin r) (dst : Fin r_phys) : Code B r_phys :=
  .seq (.op (.const p0 (1 + src.val)))
    (.seq (.op (addOp φ p0 p0 pBase))
      (.op (.load dst p0)))

private def unparkList {B : Basis} {r r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase : Fin r_phys) : List (Fin r × Fin r_phys) → Code B r_phys
  | [] => .skip
  | (src, dst) :: rest => .seq (loadOnePair φ p0 pBase src dst) (unparkList φ p0 pBase rest)

/-- Unpark `(src, dst)` pairs from slots `base + 1 + src.val`, deferring any write to scratch
register `p0` until last (`3 * pairs.length` instructions; preserves memory). -/
def unparkPairs {B : Basis} {r r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase : Fin r_phys) (pairs : List (Fin r × Fin r_phys)) : Code B r_phys :=
  let neList := pairs.filter (fun p => decide (p.2 ≠ p0))
  let eqList := pairs.filter (fun p => decide (p.2 = p0))
  .seq (unparkList φ p0 pBase neList) (unparkList φ p0 pBase eqList)

/-- `unparkPairs` never reads the machine word width. -/
theorem unparkPairs_not_readsWidth {B : Basis} {r r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 pBase : Fin r_phys) (pairs : List (Fin r × Fin r_phys)) :
    ¬(unparkPairs φ p0 pBase pairs).ReadsWidth := by
  have hul := foldSeq_not_readsWidth (fun p : Fin r × Fin r_phys => loadOnePair φ p0 pBase p.1 p.2)
    (unparkList φ p0 pBase) rfl (fun _ _ => rfl) fun _ => by
      simpa only [loadOnePair, Code.ReadsWidth, not_or] using
        ⟨id, addOp_not_readsWidth φ p0 p0 pBase, id⟩
  simp [unparkPairs, Code.ReadsWidth, hul]

private def unparkListRegs {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ) :
    List (Fin r × Fin r_phys) → (Fin r_phys → ℕ) → (Fin r_phys → ℕ)
  | [], regs => regs
  | (src, dst) :: rest, regs =>
      unparkListRegs base p0 mem rest
        (Function.update (Function.update regs p0 (base + 1 + src.val))
          dst (mem (base + 1 + src.val)))

/-- Pure register-file transition performed by `unparkPairs`. -/
def unparkPairsRegs {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (pairs : List (Fin r × Fin r_phys)) (regs : Fin r_phys → ℕ) : Fin r_phys → ℕ :=
  let neList := pairs.filter (fun p => decide (p.2 ≠ p0))
  let eqList := pairs.filter (fun p => decide (p.2 = p0))
  unparkListRegs base p0 mem eqList (unparkListRegs base p0 mem neList regs)

private theorem unparkListRegs_of_ne {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (l : List (Fin r × Fin r_phys)) (regs : Fin r_phys → ℕ) {q : Fin r_phys}
    (hq0 : q ≠ p0) (hql : ∀ p ∈ l, q ≠ p.2) :
    unparkListRegs base p0 mem l regs q = regs q := by
  induction l generalizing regs with
  | nil => rfl
  | cons hd tl ih =>
    rw [unparkListRegs, ih _ (fun p hp => hql p (List.mem_cons_of_mem _ hp)),
      Function.update_of_ne (hql hd List.mem_cons_self), Function.update_of_ne hq0]

private theorem unparkListRegs_mem {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (l : List (Fin r × Fin r_phys)) (regs : Fin r_phys → ℕ)
    (hnd : (l.map Prod.snd).Nodup) {src : Fin r} {dst : Fin r_phys}
    (hmem : (src, dst) ∈ l) (hlast : dst = p0 → ∀ p ∈ l, p = (src, dst)) :
    unparkListRegs base p0 mem l regs dst = mem (base + 1 + src.val) := by
  induction l generalizing regs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · by_cases hdp : dst = p0
      · cases tl with
        | nil => simp [unparkListRegs]
        | cons hd₂ _ =>
          have heq := hlast hdp hd₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact absurd ⟨hd₂, List.mem_cons_self, congrArg Prod.snd heq⟩ hnd.1
      · rw [unparkListRegs, unparkListRegs_of_ne base p0 mem tl _ hdp
          (fun p hp h => hnd.1 ⟨p, hp, h.symm⟩), Function.update_self]
    · exact ih _ hnd.2 htl (fun hdp p hp => hlast hdp p (List.mem_cons_of_mem _ hp))

private theorem unparkListRegs_bounded {r r_phys w' : ℕ} (base : ℕ) (p0 : Fin r_phys)
    (mem : ℕ → ℕ) (hfit : Fits w' (base + (r + 1)))
    (hm : ∀ j : Fin r, Fits w' (mem (base + 1 + j.val)))
    (l : List (Fin r × Fin r_phys)) {regs : Fin r_phys → ℕ} (hr : ∀ q, Fits w' (regs q)) :
    ∀ q, Fits w' (unparkListRegs base p0 mem l regs q) := by
  induction l generalizing regs with
  | nil => exact hr
  | cons hd tl ih =>
    refine ih fun q => ?_
    by_cases h1 : q = hd.2
    · subst h1
      simpa using hm hd.1
    · by_cases h2 : q = p0
      · subst h2
        simpa [h1] using hfit.of_le (by omega)
      · simpa [h1, h2] using hr q

/-- `unparkPairsRegs` leaves every register other than `p0` and the target slots unchanged. -/
theorem unparkPairsRegs_of_ne {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (pairs : List (Fin r × Fin r_phys)) (regs : Fin r_phys → ℕ) {q : Fin r_phys}
    (hq0 : q ≠ p0) (hqp : ∀ p ∈ pairs, q ≠ p.2) :
    unparkPairsRegs base p0 mem pairs regs q = regs q := by
  unfold unparkPairsRegs
  rw [unparkListRegs_of_ne base p0 mem _ _ hq0 (fun p hp => hqp p (List.mem_filter.mp hp).1),
    unparkListRegs_of_ne base p0 mem _ _ hq0 (fun p hp => hqp p (List.mem_filter.mp hp).1)]

/-- `unparkPairsRegs` loads `mem (base + 1 + src)` into `dst` for each `(src, dst) ∈ pairs`. -/
theorem unparkPairsRegs_mem {r r_phys : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (pairs : List (Fin r × Fin r_phys)) (regs : Fin r_phys → ℕ)
    (hnd : (pairs.map Prod.snd).Nodup) {src : Fin r} {dst : Fin r_phys}
    (hmem : (src, dst) ∈ pairs) :
    unparkPairsRegs base p0 mem pairs regs dst = mem (base + 1 + src.val) := by
  unfold unparkPairsRegs
  by_cases hdp : dst = p0
  · refine unparkListRegs_mem base p0 mem _ _ ?_
      (List.mem_filter.mpr ⟨hmem, decide_eq_true hdp⟩) fun _ p hp => ?_
    · have hf : (pairs.filter fun p : Fin r × Fin r_phys => decide (p.2 = p0)).map Prod.snd =
          (pairs.map Prod.snd).filter (fun q => decide (q = p0)) :=
        (List.filter_map (f := Prod.snd) (p := fun q => decide (q = p0)) (l := pairs)).symm
      rw [hf]
      exact hnd.filter _
    · have ⟨hp_mem, hp_eq⟩ := List.mem_filter.mp hp
      exact List.inj_on_of_nodup_map hnd hp_mem hmem ((of_decide_eq_true hp_eq).trans hdp.symm)
  · rw [unparkListRegs_of_ne base p0 mem _ _ hdp
      (fun p hp h => hdp (h.trans (of_decide_eq_true (List.mem_filter.mp hp).2)))]
    refine unparkListRegs_mem base p0 mem _ _ ?_
      (List.mem_filter.mpr ⟨hmem, decide_eq_true hdp⟩) (fun h => absurd h hdp)
    have hf : (pairs.filter fun p : Fin r × Fin r_phys => decide (p.2 ≠ p0)).map Prod.snd =
        (pairs.map Prod.snd).filter (fun q => decide (q ≠ p0)) :=
      (List.filter_map (f := Prod.snd) (p := fun q => decide (q ≠ p0)) (l := pairs)).symm
    rw [hf]
    exact hnd.filter _

/-- `unparkPairsRegs` preserves `w'`-bit boundedness across all physical registers. -/
theorem unparkPairsRegs_bounded {r r_phys w' : ℕ} (base : ℕ) (p0 : Fin r_phys) (mem : ℕ → ℕ)
    (hfit : Fits w' (base + (r + 1))) (hm : ∀ j : Fin r, Fits w' (mem (base + 1 + j.val)))
    (pairs : List (Fin r × Fin r_phys)) {regs : Fin r_phys → ℕ} (hr : ∀ q, Fits w' (regs q)) :
    ∀ q, Fits w' (unparkPairsRegs base p0 mem pairs regs q) :=
  unparkListRegs_bounded base p0 mem hfit hm _ (unparkListRegs_bounded base p0 mem hfit hm _ hr)

private theorem unparkList_execBoundedExact {B : Basis} {r r_phys w' L' base : ℕ}
    (φ : exactAdditive.Simulates B) {p0 pBase : Fin r_phys} (h0b : p0 ≠ pBase)
    (hfit : Fits w' (base + (r + 1))) (hL : base + (r + 1) ≤ L')
    (l : List (Fin r × Fin r_phys)) (hne : ∀ p ∈ l, p.2 ≠ pBase)
    (x : Data r_phys) (hb : x.regs pBase = base) :
    ExecBoundedExact w' L' (unparkList φ p0 pBase l) x
      ⟨unparkListRegs base p0 x.mem l x.regs, x.mem⟩ (3 * l.length) := by
  induction l generalizing x with
  | nil => simpa [unparkList, unparkListRegs] using ExecBoundedExact.skip
  | cons hd tl ih =>
    obtain ⟨src, dst⟩ := hd
    have hsrc : src.val < r := src.isLt
    have h1 : ExecBoundedExact (B := B) w' L' (.op (.const p0 (1 + src.val))) x
        (x.set p0 (1 + src.val)) 1 :=
      .op trivial (by simp [Op.eval, Data.put_of_fits (hfit.of_le (by omega : 1 + src.val ≤ _))])
    have h2 : ExecBoundedExact (B := B) w' L' (.op (addOp φ p0 p0 pBase)) (x.set p0 (1 + src.val))
        (x.set p0 (base + 1 + src.val)) 1 := .op trivial (by
      simpa only [Data.set, Function.update_idem, Function.update_self,
        Function.update_of_ne h0b.symm, hb, Nat.add_comm (1 + src.val) base, Nat.add_assoc]
        using eval_addOp φ p0 p0 pBase (x.set p0 (1 + src.val)) (by
          simp only [Data.set, Function.update_self, Function.update_of_ne h0b.symm, hb]
          exact hfit.of_le (by omega)))
    let x₁ := (x.set p0 (base + 1 + src.val)).set dst (x.mem (base + 1 + src.val))
    have h3 : ExecBoundedExact (B := B) w' L' (.op (.load dst p0))
        (x.set p0 (base + 1 + src.val)) x₁ 1 :=
      .op (by simp [Op.BoundedAccess, Data.set]; omega) (by simp [Op.eval, Data.set, x₁])
    have htl := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) x₁ (by
      simp [x₁, Data.set, Function.update_of_ne (hne (src, dst) List.mem_cons_self).symm,
        Function.update_of_ne h0b.symm, hb])
    simpa [unparkList, loadOnePair, unparkListRegs, x₁, Data.set, List.length_cons,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (h1.seq (h2.seq h3)).seq htl

/-- Exact bounded execution of `unparkPairs` (`3 * pairs.length` instructions; preserves memory). -/
theorem unparkPairs_execBoundedExact {B : Basis} {r r_phys w' L' base : ℕ}
    (φ : exactAdditive.Simulates B) {p0 pBase : Fin r_phys} (h0b : p0 ≠ pBase)
    (hfit : Fits w' (base + (r + 1))) (hL : base + (r + 1) ≤ L')
    (pairs : List (Fin r × Fin r_phys)) (hne : ∀ p ∈ pairs, p.2 ≠ pBase)
    (x : Data r_phys) (hb : x.regs pBase = base) :
    ExecBoundedExact w' L' (unparkPairs φ p0 pBase pairs) x
      ⟨unparkPairsRegs base p0 x.mem pairs x.regs, x.mem⟩ (unparkSteps pairs.length) := by
  let neList := pairs.filter (fun p => decide (p.2 ≠ p0))
  let eqList := pairs.filter (fun p => decide (p.2 = p0))
  have h1 := unparkList_execBoundedExact φ h0b hfit hL neList
    (fun p hp => hne p (List.mem_filter.mp hp).1) x hb
  have h2 := unparkList_execBoundedExact φ h0b hfit hL eqList
    (fun p hp => hne p (List.mem_filter.mp hp).1)
    ⟨unparkListRegs base p0 x.mem neList x.regs, x.mem⟩ (by
      dsimp only
      rw [unparkListRegs_of_ne base p0 x.mem neList x.regs h0b.symm
        (fun p hp => (hne p (List.mem_filter.mp hp).1).symm), hb])
  have hlen : neList.length + eqList.length = pairs.length :=
    length_filter_ne_add_eq Prod.snd p0 pairs
  have hsteps : 3 * neList.length + 3 * eqList.length = unparkSteps pairs.length := by
    simp only [unparkSteps]
    omega
  simpa only [unparkPairs, unparkPairsRegs, hsteps] using h1.seq h2

/-- Compile a data-structure body `c : Code B r` with doorstep argument parking and output
unparking over `r_phys` physical registers (`off = 1, slots = r + 1`). -/
@[expose] def wrapBody {B : Basis} {r r_phys : ℕ} (φ : exactAdditive.Simulates B) (subWidth : Bool)
    (p0 p1 pBase : Fin r_phys) (inPairs : List (Fin r_phys × Fin r))
    (outPairs : List (Fin r × Fin r_phys)) (c : Code B r) : Code B r_phys :=
  .seq (parkPairs φ p0 p1 pBase inPairs)
    (.seq ((compileCode φ subWidth 1 (r + 1) c).rename (coreMap p0 p1 pBase))
      (unparkPairs φ p0 pBase outPairs))

/-- Deterministic physical post-state of `wrapBody` given entry register file `initRegs` and
virtual post-state `y`. -/
@[expose] def exitData {r r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r × Fin r_phys)) (initRegs : Fin r_phys → ℕ) (y : Data r) :
    Data r_phys :=
  let m := embMem base 1 (r + 1) 0 y
  ⟨unparkPairsRegs base p0 m outPairs (clearCoreRegs p0 p1 initRegs), m⟩

/-- `decodePhys` recovers `y` verbatim from `exitData`. -/
theorem decodePhys_exitData {r r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r × Fin r_phys)) (initRegs : Fin r_phys → ℕ) (y : Data r) :
    decodePhys base r (exitData base p0 p1 outPairs initRegs y) = y :=
  decodePhys_embMem base 0 _ y

/-- `exitData` leaves `pBase` equal to `base`. -/
theorem exitData_base {r r_phys : ℕ} {base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase) (outPairs : List (Fin r × Fin r_phys))
    (hne : ∀ p ∈ outPairs, p.2 ≠ pBase) {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base)
    (y : Data r) :
    (exitData base p0 p1 outPairs initRegs y).regs pBase = base := by
  simp only [exitData]
  rw [unparkPairsRegs_of_ne base p0 _ outPairs _ h0b.symm (fun p hp => (hne p hp).symm)]
  simp [clearCoreRegs, h1b.symm, h0b.symm, hb]

/-- `exitData` restores the doorstep slot `mem[base]` to `0`. -/
theorem exitData_door {r r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r × Fin r_phys)) (initRegs : Fin r_phys → ℕ) (y : Data r) :
    (exitData base p0 p1 outPairs initRegs y).mem base = 0 :=
  embMem_door (by omega) (by omega) y

/-- `exitData` exposes each requested virtual output register `src` in `dst`. -/
theorem exitData_out {r r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r × Fin r_phys)) (hnd : (outPairs.map Prod.snd).Nodup)
    (initRegs : Fin r_phys → ℕ) (y : Data r) {src : Fin r} {dst : Fin r_phys}
    (hmem : (src, dst) ∈ outPairs) :
    (exitData base p0 p1 outPairs initRegs y).regs dst = y.regs src := by
  simp only [exitData]
  rw [unparkPairsRegs_mem base p0 _ outPairs _ hnd hmem, embMem_slot (by omega)]

/-- `exitData` is `w'`-bounded whenever the slot ceiling, initial registers, and `y` fit in `w'`.
-/
theorem exitData_bounded {r r_phys w' : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (hfit : Fits w' (base + (r + 1))) (outPairs : List (Fin r × Fin r_phys))
    {initRegs : Fin r_phys → ℕ} (hr : ∀ q, Fits w' (initRegs q))
    {y : Data r} (hy : y.Bounded w') :
    (exitData base p0 p1 outPairs initRegs y).Bounded w' := by
  have hm : (emb base 1 (r + 1) 0 y).Bounded w' :=
    emb_bounded (hfit.of_le (Nat.le_add_right base _)) (hfit.of_le (Nat.zero_le _)) hy
  exact ⟨unparkPairsRegs_bounded base p0 _ hfit (fun _ => hm.2 _) outPairs
    (clearCoreRegs_bounded hr), hm.2⟩

/-- Extending a cleared physical register bank with an embedded `3`-register state preserves it. -/
theorem coreMap_extend_clear {r r_phys : ℕ} {base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (m : ℕ → ℕ) (y : Data r) :
    (emb base 1 (r + 1) 0 y).extend (coreMap p0 p1 pBase) ⟨clearCoreRegs p0 p1 initRegs, m⟩ =
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r + 1) 0 y⟩ := by
  have hinj := coreMap_injective h01 h0b h1b
  ext q
  · by_cases h0 : q = p0
    · subst h0
      rw [Data.extend_regs_of_eq hinj _ _ 0 q rfl]
      simp [emb, embWith, clearCoreRegs, h01]
    · by_cases h1 : q = p1
      · subst h1
        rw [Data.extend_regs_of_eq hinj _ _ 1 q rfl]
        simp [emb, embWith, clearCoreRegs]
      · by_cases hpb : q = pBase
        · subst hpb
          rw [Data.extend_regs_of_eq hinj _ _ 2 q rfl]
          simp [emb, embWith, clearCoreRegs, h1b.symm, h0b.symm, hb]
        · rw [Data.extend_regs_of_forall_ne _ _ q fun i => by fin_cases i <;> tauto]
  · rfl

/-- Restricting a cleared embedded physical state along `coreMap` recovers `emb`. -/
theorem coreMap_comap_clear {r r_phys : ℕ} {base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (x : Data r) :
    Data.comap (coreMap p0 p1 pBase) ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r + 1) 0 x⟩ =
      emb base 1 (r + 1) 0 x := by
  ext i
  · fin_cases i <;>
      simp [Data.comap, coreMap, clearCoreRegs, emb, embWith, h01, h0b.symm, h1b.symm, hb]
  · rfl

/-- Deterministic bounded exact lifting through `wrapBody`. -/
theorem wrapBody_execBoundedExact {B : Basis} {r r_phys w L base n : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    (hw : subWidth = true → WidthSuccSpec B w)
    {p0 p1 pBase : Fin r_phys} (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    (inPairs : List (Fin r_phys × Fin r)) (outPairs : List (Fin r × Fin r_phys))
    (hout_ne : ∀ p ∈ outPairs, p.2 ≠ pBase)
    {c : Code B r} {z : Data r_phys} {y : Data r} (hb : z.regs pBase = base)
    (hagree : ∀ p₁ ∈ inPairs, ∀ p₂ ∈ inPairs, p₁.2 = p₂.2 → z.regs p₁.1 = z.regs p₂.1)
    (h : ExecBoundedExact w L c (updateVirtRegs inPairs z.regs (decodePhys base r z)) y n) :
    ∃ n' ≤ dilation * n + callOverhead inPairs.length outPairs.length,
      ExecBoundedExact (targetWidth subWidth w) (targetBound base (r + 1) L)
        (wrapBody φ subWidth p0 p1 pBase inPairs outPairs c)
        z (exitData base p0 p1 outPairs z.regs y) n' := by
  have hL : base + (r + 1) ≤ targetBound base (r + 1) L := Nat.le_max_left _ _
  have h1 := parkPairs_execBoundedExact φ h01 h0b h1b hlay.base_add_fits hL inPairs z hb hagree
  obtain ⟨nc, hnc, hc⟩ := compileCode_execBoundedExact φ hArity hw hlay (door := 0) h
  let zMid : Data r_phys := ⟨clearCoreRegs p0 p1 z.regs,
    embMem base 1 (r + 1) 0 (updateVirtRegs inPairs z.regs (decodePhys base r z))⟩
  have h2 := ExecBoundedExact.rename (coreMap_injective h01 h0b h1b)
    (x' := zMid) (by simpa only [zMid, coreMap_comap_clear h01 h0b h1b hb] using hc)
  rw [coreMap_extend_clear h01 h0b h1b hb] at h2
  have h3 := unparkPairs_execBoundedExact φ h0b hlay.base_add_fits hL outPairs hout_ne
    ⟨clearCoreRegs p0 p1 z.regs, embMem base 1 (r + 1) 0 y⟩
    (by simp [clearCoreRegs, h1b.symm, h0b.symm, hb])
  refine ⟨parkSteps inPairs.length + (nc + unparkSteps outPairs.length), ?_, h1.seq (h2.seq h3)⟩
  simp only [callOverhead]
  omega

/-! ## §2. Standalone `DynamicProgram` and `DynamicCertificate` -/

/-- Physical register count `max 3 (1 + max k_in k_out)` used by `reduceDynamicProgram`. -/
abbrev physRegs (k_in k_out : ℕ) : ℕ := max 3 (1 + max k_in k_out)

/-- First scratch register in `Fin (physRegs k_in k_out)`. -/
abbrev phys0 {k_in k_out : ℕ} : Fin (physRegs k_in k_out) :=
  ⟨0, by simp only [physRegs]; omega⟩

/-- Second scratch register in `Fin (physRegs k_in k_out)`. -/
abbrev phys1 {k_in k_out : ℕ} : Fin (physRegs k_in k_out) :=
  ⟨1, by simp only [physRegs]; omega⟩

/-- Single persistent base-address register in `Fin (physRegs k_in k_out)`. -/
abbrev physBase {k_in k_out : ℕ} : Fin (physRegs k_in k_out) :=
  ⟨physRegs k_in k_out - 1, by simp only [physRegs]; omega⟩

/-- Pair physical argument registers `0, …, inRegs.length - 1` with `inRegs`. -/
@[expose] def indexedIn {r : ℕ} (inRegs : List (Fin r)) (k_out : ℕ) :
    List (Fin (physRegs inRegs.length k_out) × Fin r) :=
  (List.finRange inRegs.length).map fun idx =>
    (⟨idx.val, by simp only [physRegs]; have := idx.isLt; omega⟩, inRegs[idx.val])

/-- Pair virtual output registers `outRegs` with physical registers `0, …, outRegs.length - 1`. -/
@[expose] def indexedOut {r : ℕ} (k_in : ℕ) (outRegs : List (Fin r)) :
    List (Fin r × Fin (physRegs k_in outRegs.length)) :=
  (List.finRange outRegs.length).map fun idx =>
    (outRegs[idx.val], ⟨idx.val, by simp only [physRegs]; have := idx.isLt; omega⟩)

/-- Map a virtual register to its first position in `outRegs` (or `phys0` if absent). -/
@[expose] def lookupOut {r : ℕ} (k_in : ℕ) (outRegs : List (Fin r)) (i : Fin r) :
    Fin (physRegs k_in outRegs.length) :=
  match outRegs.findIdx? (fun j => decide (j = i)) with
  | some t => if h : t < outRegs.length then ⟨t, by simp only [physRegs]; omega⟩ else phys0
  | none => phys0

private theorem mem_indexedOut_lookupOut {r : ℕ} (k_in : ℕ) (outRegs : List (Fin r))
    {i : Fin r} (hi : i ∈ outRegs) :
    (i, lookupOut k_in outRegs i) ∈ indexedOut k_in outRegs := by
  have his : (outRegs.findIdx? (fun j => decide (j = i))).isSome :=
    List.findIdx?_isSome.trans (List.any_eq_true (p := fun j => decide (j = i)) |>.mpr
      ⟨i, hi, decide_eq_true rfl⟩)
  obtain ⟨t, hf⟩ := Option.isSome_iff_exists.mp his
  obtain ⟨hlt, hget, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  simp only [lookupOut, hf, hlt, ↓reduceDIte, indexedOut, List.mem_map]
  exact ⟨⟨t, hlt⟩, List.mem_finRange _, by simp [of_decide_eq_true hget]⟩

private theorem indexedOut_nodup {r : ℕ} (k_in : ℕ) (outRegs : List (Fin r)) :
    ((indexedOut k_in outRegs).map Prod.snd).Nodup := by
  simp only [indexedOut, List.map_map]
  exact (List.nodup_finRange outRegs.length).map fun _ _ hab => Fin.ext (Fin.mk.inj hab)

private theorem indexedOut_ne_base {r : ℕ} (k_in : ℕ) (outRegs : List (Fin r))
    {p : Fin r × Fin (physRegs k_in outRegs.length)} (hp : p ∈ indexedOut k_in outRegs) :
    p.2 ≠ physBase := by
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp
  intro h
  have h1 := Fin.mk.inj h
  have h2 := idx.isLt
  dsimp only [physRegs] at h1
  omega

/-- Compile a standalone `DynamicProgram S r B` down to `physRegs inRegs.length outRegs.length`
registers (`1` persistent register `physBase`). -/
@[expose] def reduceDynamicProgram {S : PFunctor.{v, 0}} {r : ℕ} {B : Basis}
    (φ : exactAdditive.Simulates B) (subWidth : Bool)
    (P : DynamicProgram S r B) (inRegs outRegs : List (Fin r)) :
    DynamicProgram S (physRegs inRegs.length outRegs.length) B where
  code := wrapBody φ subWidth phys0 phys1 physBase
    (indexedIn inRegs outRegs.length) (indexedOut inRegs.length outRegs) P.code
  output := lookupOut inRegs.length outRegs P.output
  input q := decide (q.val < inRegs.length)
  encode o q := if h : q.val < inRegs.length then P.encode o inRegs[q.val] else 0
  resultBank t := lookupOut inRegs.length outRegs (P.resultBank t)
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Initial physical machine configuration embedding a virtual `Data r` state at split address
`base` (`physBase = base`, all other registers `0`, doorstep slot `base` set to `0`). -/
@[expose] def initDynamicData {r : ℕ} (base k_in k_out : ℕ) (x₀ : Data r) :
    Data (physRegs k_in k_out) where
  regs q := if q = physBase then base else 0
  mem := embMem base 1 (r + 1) 0 x₀

/-- Representation invariant induced on `Data (physRegs k_in k_out)` for a reduced
`DynamicCertificate`. Only register `physBase` persists across calls (doorstep `z.mem base = 0` is
implied by `z.mem = embMem base 1 (r + 1) 0 x` via `embMem_door`). -/
@[expose] def dynamicRep {D : StateTransitionSpec.{u, 0, 0}} {r : ℕ}
    (rep : D.State → Data r → Prop) (subWidth : Bool) (w base k_in k_out : ℕ)
    (s : D.State) (z : Data (physRegs k_in k_out)) : Prop :=
  z.regs physBase = base ∧ (∀ q, Fits (targetWidth subWidth w) (z.regs q)) ∧
    ∃ x, rep s x ∧ z.mem = embMem base 1 (r + 1) 0 x

/-- `initDynamicData` satisfies `dynamicRep` whenever `x₀` satisfies `rep s₀` and `base` fits. -/
theorem initDynamicData_rep {D : StateTransitionSpec.{u, 0, 0}} {r : ℕ}
    {rep : D.State → Data r → Prop} {subWidth : Bool} {w base k_in k_out : ℕ}
    {s₀ : D.State} {x₀ : Data r} (hbase : Fits (targetWidth subWidth w) base)
    (hr : rep s₀ x₀) :
    dynamicRep rep subWidth w base k_in k_out s₀ (initDynamicData base k_in k_out x₀) := by
  refine ⟨by simp [initDynamicData], fun q => ?_, x₀, hr, rfl⟩
  by_cases hq : q = physBase
  · simpa [initDynamicData, hq] using hbase
  · simp [initDynamicData, hq]

private theorem dynamic_updateVirtRegs {S : PFunctor.{v, 0}} {r : ℕ} {B : Basis}
    (φ : exactAdditive.Simulates B) (subWidth : Bool)
    (P : DynamicProgram S r B) (inRegs outRegs : List (Fin r))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true) (base : ℕ) (o : S.A)
    (z : Data (physRegs inRegs.length outRegs.length)) (x : Data r)
    (hmem : z.mem = embMem base 1 (r + 1) 0 x) :
    updateVirtRegs (indexedIn inRegs outRegs.length)
      ((reduceDynamicProgram φ subWidth P inRegs outRegs).prepare o z).regs
      (decodePhys base r z) = P.prepare o x := by
  have hdec : decodePhys base r z = x := by
    cases z
    dsimp only at hmem
    subst hmem
    exact decodePhys_embMem base 0 _ x
  rw [hdec]
  ext j
  · simp only [updateVirtRegs, DynamicProgram.prepare, Data.prepare, reduceDynamicProgram]
    cases hfind : (indexedIn inRegs outRegs.length).find? (fun p => decide (p.2 = j)) with
    | none =>
      have hnot : P.input j = false := Bool.eq_false_iff.mpr fun hj => by
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp (hin_cov j hj)
        have hm : (⟨t, by simp only [physRegs]; omega⟩, inRegs[t]) ∈
            indexedIn inRegs outRegs.length :=
          List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_finRange _, rfl⟩
        exact absurd (decide_eq_true hget) (List.find?_eq_none.mp hfind _ hm)
      simp [hnot]
    | some p =>
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
      have hp_j : inRegs[idx.val] = j := of_decide_eq_true
        (List.find?_some (p := fun q : _ × Fin r => decide (q.2 = j)) hfind)
      have hj : P.input j = true := hin_only j (hp_j ▸ List.getElem_mem idx.isLt)
      simp [idx.isLt, hp_j, hj]
  · rfl

private theorem dynamicCert_bounded {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} (C : DynamicCertificate P w) (subWidth : Bool)
    (inRegs outRegs : List (Fin r))
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    {s : D.State} {z : Data (physRegs inRegs.length outRegs.length)}
    (hr : dynamicRep C.rep subWidth w base inRegs.length outRegs.length s z) :
    z.Bounded (targetWidth subWidth w) := by
  obtain ⟨_, hregs, x, hx, hmem⟩ := hr
  have hx' : x.Bounded (targetWidth subWidth w) :=
    ⟨fun i => fits_targetWidth ((C.bounded hx).1 i), fun a => fits_targetWidth ((C.bounded hx).2 a)⟩
  exact ⟨hregs, hmem ▸ (emb_bounded (hlay.base_add_fits.of_le (Nat.le_add_right _ _))
    (hlay.base_add_fits.of_le (Nat.zero_le _)) hx').2⟩

private theorem dynamicCert_arguments_fit {D : StateTransitionSpec.{u, 0, 0}} {r w : ℕ}
    {P : DynamicProgram D r} (C : DynamicCertificate P w) (subWidth : Bool)
    (inRegs outRegs : List (Fin r)) (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (o : D.Op) {s : D.State} (hv : D.valid s o) (q : Fin (physRegs inRegs.length outRegs.length))
    (hq : (reduceDynamicProgram exactAdditiveSimStandard subWidth P inRegs outRegs).input q =
      true) :
    Fits (targetWidth subWidth w)
      ((reduceDynamicProgram exactAdditiveSimStandard subWidth P inRegs outRegs).encode o q) := by
  have hq' : q.val < inRegs.length := of_decide_eq_true hq
  simp only [reduceDynamicProgram, hq', ↓reduceDIte]
  exact fits_targetWidth (C.arguments_fit o hv inRegs[q.val] (hin_only _ (List.getElem_mem hq')))

private theorem dynamicCert_step {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} (C : DynamicCertificate P w) (subWidth : Bool)
    (inRegs outRegs : List (Fin r))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    (haccess : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o →
      Exec w P.code (P.prepare o x) y n → ExecBoundedExact w L P.code (P.prepare o x) y n)
    {s : D.State} {z : Data (physRegs inRegs.length outRegs.length)} {x y : Data r} {n : ℕ}
    (o : D.Op) (hb : z.regs physBase = base)
    (hregs : ∀ q, Fits (targetWidth subWidth w) (z.regs q))
    (hx : C.rep s x) (hmem : z.mem = embMem base 1 (r + 1) 0 x) (hv : D.valid s o)
    (hex : Exec w P.code (P.prepare o x) y n) {a : D.Result o} (hdec : P.decode o y.regs = some a) :
    let P' := reduceDynamicProgram exactAdditiveSimStandard subWidth P inRegs outRegs
    let z' := exitData base phys0 phys1 (indexedOut inRegs.length outRegs) (P'.prepare o z).regs y
    ∃ n' ≤ dilation * n + callOverhead inRegs.length outRegs.length,
      Exec (targetWidth subWidth w) P'.code (P'.prepare o z) z' n' ∧
      P'.decode o z'.regs = some a ∧
      (∀ {s'}, C.rep s' y →
        dynamicRep C.rep subWidth w base inRegs.length outRegs.length s' z') := by
  let P' := reduceDynamicProgram exactAdditiveSimStandard subWidth P inRegs outRegs
  have hprep_eq := dynamic_updateVirtRegs exactAdditiveSimStandard subWidth P inRegs outRegs
    hin_cov hin_only base o z x hmem
  have h01 : (phys0 (k_in := inRegs.length) (k_out := outRegs.length)) ≠ phys1 := by
    intro h
    exact absurd (Fin.mk.inj h) (by decide)
  have h0b : (phys0 (k_in := inRegs.length) (k_out := outRegs.length)) ≠ physBase := by
    intro h
    have := Fin.mk.inj h
    simp only [physRegs] at this
    omega
  have h1b : (phys1 (k_in := inRegs.length) (k_out := outRegs.length)) ≠ physBase := by
    intro h
    have := Fin.mk.inj h
    simp only [physRegs] at this
    omega
  have hpb : (P'.prepare o z).regs physBase = base := by
    simp [P', reduceDynamicProgram, DynamicProgram.prepare, Data.prepare,
      show ¬physRegs inRegs.length outRegs.length - 1 < inRegs.length by
        simp only [physRegs]; omega, hb]
  have hprep_regs : ∀ q, Fits (targetWidth subWidth w) ((P'.prepare o z).regs q) :=
    (P'.prepare_bounded (dynamicCert_bounded C subWidth inRegs outRegs hlay
        ⟨hb, hregs, x, hx, hmem⟩)
      (dynamicCert_arguments_fit C subWidth inRegs outRegs hin_only o hv)).1
  have hagree : ∀ p₁ ∈ indexedIn inRegs outRegs.length, ∀ p₂ ∈ indexedIn inRegs outRegs.length,
      p₁.2 = p₂.2 → (P'.prepare o z).regs p₁.1 = (P'.prepare o z).regs p₂.1 := by
    intro p₁ h₁ p₂ h₂ heq
    obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp h₂
    simp only [P', reduceDynamicProgram, DynamicProgram.prepare, Data.prepare, i₁.isLt, i₂.isLt,
      decide_true, ↓reduceIte, ↓reduceDIte]
    exact congrArg (P.encode o) heq
  obtain ⟨n', hn', hrun⟩ := wrapBody_execBoundedExact exactAdditiveSimStandard arity_le_two_standard
    (fun _ => widthSuccSpec_standard w) h01 h0b h1b hlay (indexedIn inRegs outRegs.length)
    (indexedOut inRegs.length outRegs) (fun _ => indexedOut_ne_base _ _) hpb hagree
    (hprep_eq ▸ haccess o hx hv hex)
  let z' := exitData base phys0 phys1 (indexedOut inRegs.length outRegs) (P'.prepare o z).regs y
  refine ⟨n', by simpa [indexedIn, indexedOut] using hn', hrun.toExec, ?_, fun hrep' => ?_⟩
  · have hcongr : (P.resultType o).decode
        (z'.regs ∘ lookupOut inRegs.length outRegs ∘ P.resultBank) 0 =
        (P.resultType o).decode (y.regs ∘ P.resultBank) 0 :=
      ResultType.decode_congr fun t _ ht =>
        exitData_out base phys0 phys1 (indexedOut inRegs.length outRegs) (indexedOut_nodup _ _) _ y
          (mem_indexedOut_lookupOut _ _ (hout_cov o t (by omega)))
    exact congrArg (Option.map _) hcongr |>.trans hdec
  · have hy' : y.Bounded (targetWidth subWidth w) :=
      ⟨fun i => fits_targetWidth ((C.bounded hrep').1 i),
        fun a => fits_targetWidth ((C.bounded hrep').2 a)⟩
    exact ⟨exitData_base h0b h1b _ (fun _ => indexedOut_ne_base _ _) hpb y,
      (exitData_bounded base phys0 phys1 hlay.base_add_fits _ hprep_regs hy').1, y, hrep', rfl⟩

private theorem dynamicCert_execute {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} (C : DynamicCertificate P w) (subWidth : Bool)
    (inRegs outRegs : List (Fin r))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    (haccess : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o →
      Exec w P.code (P.prepare o x) y n → ExecBoundedExact w L P.code (P.prepare o x) y n)
    {s : D.State} {z : Data (physRegs inRegs.length outRegs.length)} (o : D.Op)
    (hr : dynamicRep C.rep subWidth w base inRegs.length outRegs.length s z) (hv : D.valid s o) :
    let P' := reduceDynamicProgram exactAdditiveSimStandard subWidth P inRegs outRegs
    ∃ y s' a n, Exec (targetWidth subWidth w) P'.code (P'.prepare o z) y n ∧
      D.step s o s' a ∧ P'.decode o y.regs = some a ∧
      dynamicRep C.rep subWidth w base inRegs.length outRegs.length s' y := by
  obtain ⟨hb, hregs, x, hx, hmem⟩ := hr
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep'⟩ := C.execute o hx hv
  obtain ⟨n', _, hrun, hdec', hdyn'⟩ := dynamicCert_step C subWidth inRegs outRegs hin_cov hin_only
    hout_cov hlay haccess o hb hregs hx hmem hv hex hdec
  exact ⟨_, s', a, n', hrun, hstep, hdec', hdyn' hrep'⟩

/-- Lift a `DynamicCertificate` at `targetWidth subWidth w` given layout headroom and `L`-bounded
source executions. -/
@[expose] def reduceDynamicCertificate {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} (C : DynamicCertificate P w) (subWidth : Bool)
    (inRegs outRegs : List (Fin r))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    (haccess : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o →
      Exec w P.code (P.prepare o x) y n → ExecBoundedExact w L P.code (P.prepare o x) y n) :
    DynamicCertificate (reduceDynamicProgram exactAdditiveSimStandard
      subWidth P inRegs outRegs) (targetWidth subWidth w) where
  rep := dynamicRep C.rep subWidth w base inRegs.length outRegs.length
  bounded := by exact dynamicCert_bounded C subWidth inRegs outRegs hlay
  arguments_fit o hv := by exact dynamicCert_arguments_fit C subWidth inRegs outRegs hin_only o hv
  execute o := by
    exact dynamicCert_execute C subWidth inRegs outRegs hin_cov hin_only hout_cov hlay haccess o

/-- Unconditional `w + 1`-width `DynamicCertificate` reduction (no read-address bound required). -/
abbrev reduceDynamicCertificateSuccWidth {D : StateTransitionSpec.{u, 0, 0}}
    {r w base : ℕ} {P : DynamicProgram D r} (C : DynamicCertificate P w)
    (inRegs outRegs : List (Fin r))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hbase : base ≤ 2 ^ w) (hr : r + 1 < 2 ^ w) :=
  reduceDynamicCertificate C true inRegs outRegs hin_cov hin_only hout_cov
    (FitsLayout.of_succWidth (by omega) hbase hr)
    (fun {_ _} o {_ _} hx hv hex => ExecBoundedExact.of_exec_bounded
      (P.prepare_bounded (C.bounded hx) (C.arguments_fit o hv)) hex)

/-- Transport an `Amortized` native instruction bound through `reduceDynamicCertificate`. -/
theorem reduceDynamicCertificate_amortized {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} {C : DynamicCertificate P w} {subWidth : Bool}
    {inRegs outRegs : List (Fin r)}
    {hin_cov : ∀ i, P.input i = true → i ∈ inRegs}
    {hin_only : ∀ i ∈ inRegs, P.input i = true}
    {hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs}
    {hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L}
    {haccess : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o →
      Exec w P.code (P.prepare o x) y n → ExecBoundedExact w L P.code (P.prepare o x) y n}
    {potential : D.State → Data r → ℕ} {charge : D.State → D.Op → ℕ}
    (A : DataStructure.Amortized C.impl DynamicProgram.OperationTrace.instructions
      potential charge) :
    DataStructure.Amortized
      (reduceDynamicCertificate C subWidth inRegs outRegs hin_cov hin_only hout_cov hlay
        haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s z => dilation * potential s (decodePhys base r z))
      (fun s o => dilation * charge s o + callOverhead inRegs.length outRegs.length) where
  step {s z o a z' trace} hr hv he := by
    obtain ⟨hb, hregs, x, hx, hmem⟩ := hr
    obtain ⟨y, _, a₀, n, hex, _, hdec, _⟩ := C.execute o hx hv
    obtain ⟨ts, hts⟩ := hex.exists_trace
    have he₀ : P.ExecOp w x o a₀ y ⟨n + 1, ts⟩ :=
      ⟨P.prepare_bounded (C.bounded hx) (C.arguments_fit o hv), n, hts, hdec, rfl⟩
    obtain ⟨s', hstep, hrep', hpot⟩ := A.step hx hv he₀
    obtain ⟨n', hn', hrun, hdec', hdyn'⟩ := dynamicCert_step C subWidth inRegs outRegs hin_cov
      hin_only hout_cov hlay haccess o hb hregs hx hmem hv hex hdec
    obtain ⟨rfl, hinst⟩ := he.eq_of_exec hrun
    obtain rfl : a = a₀ := by
      obtain ⟨_, _, _, ha_tr, _⟩ := he
      exact Option.some.inj (ha_tr.symm.trans hdec')
    have hdec_z : decodePhys base r z = x := by
      cases z
      dsimp only at hmem
      subst hmem
      exact decodePhys_embMem base 0 _ x
    refine ⟨s', hstep, hdyn' hrep', ?_⟩
    rw [hinst, decodePhys_exitData, hdec_z]
    simp only [dilation] at hpot hn' ⊢
    omega

/-- Transport a worst-case native instruction `Bound` through `reduceDynamicCertificate`. -/
theorem reduceDynamicCertificate_bound {D : StateTransitionSpec.{u, 0, 0}} {r w L base : ℕ}
    {P : DynamicProgram D r} {C : DynamicCertificate P w} {subWidth : Bool}
    {inRegs outRegs : List (Fin r)}
    {hin_cov : ∀ i, P.input i = true → i ∈ inRegs}
    {hin_only : ∀ i ∈ inRegs, P.input i = true}
    {hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs}
    {hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L}
    {haccess : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o →
      Exec w P.code (P.prepare o x) y n → ExecBoundedExact w L P.code (P.prepare o x) y n}
    {charge : D.State → D.Op → ℕ}
    (Bnd : DataStructure.Bound C.impl DynamicProgram.OperationTrace.instructions charge) :
    DataStructure.Bound
      (reduceDynamicCertificate C subWidth inRegs outRegs hin_cov hin_only hout_cov hlay
        haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s o => dilation * charge s o + callOverhead inRegs.length outRegs.length) := by
  have hA := reduceDynamicCertificate_amortized (hin_cov := hin_cov)
    (hin_only := hin_only) (hout_cov := hout_cov) (hlay := hlay) (haccess := haccess)
    (potential := fun _ _ => 0) ⟨fun hr hv he => by
      obtain ⟨s', hstep, hr'⟩ := C.impl.correct hr hv he
      exact ⟨s', hstep, hr', by simpa using Bnd hr hv he⟩⟩
  intro s z o a z' trace hr hv he
  obtain ⟨_, _, _, h⟩ := hA.step hr hv he
  simpa using h

/-! ## §3. Fixed-memory `SubroutineCode` layout and compilation -/

/-- Boundary register assignment for compiling a fixed-memory `SubroutineCode B r_ds k_init` onto
`r_phys` physical registers with a single persistent register `pBase`. -/
structure SubroutineLayout (r_ds k_init r_phys : ℕ) where
  /-- First working scratch register (also `zeroReg` in `zeroFillCode`). -/
  p0 : Fin r_phys
  /-- Second working scratch register (also `oneReg` in `zeroFillCode`). -/
  p1 : Fin r_phys
  /-- The unique persistent register storing `base`. -/
  pBase : Fin r_phys
  /-- Bump-pointer frontier register used during initialization. -/
  pFrontier : Fin r_phys
  /-- Loop cursor register used by `zeroFillCode`. -/
  pCur : Fin r_phys
  /-- Physical initialization-parameter registers. -/
  initPhys : Fin k_init → Fin r_phys
  /-- Operation input register mapping `(physical, virtual)` copied on call entry. -/
  inPairs : List (Fin r_phys × Fin r_ds)
  /-- Operation output register mapping `(virtual, physical)` loaded on call exit. -/
  outPairs : List (Fin r_ds × Fin r_phys)
  /-- Primary output register returned on `halt`. -/
  output : Fin r_phys
  /-- Pairwise distinctness of the five `zeroFillCode` helper/boundary registers. -/
  clear_nodup : [pCur, p0, p1, pBase, pFrontier].Nodup
  /-- Initialization parameter registers avoid `zeroFillCode`'s scratch registers. -/
  params_not_clear : ∀ j, initPhys j ∉ [pCur, p0, p1]
  /-- Initialization parameter registers avoid `pFrontier`, which is shifted by `r_ds + 1`. -/
  params_not_frontier : ∀ j, initPhys j ≠ pFrontier
  /-- Distinct input pairs read from distinct physical registers. -/
  in_src_nodup : (inPairs.map Prod.fst).Nodup
  /-- Distinct input pairs populate distinct virtual registers. -/
  in_dst_nodup : (inPairs.map Prod.snd).Nodup
  /-- Operation argument delivery never touches the persistent base register. -/
  in_ne_base : ∀ p ∈ inPairs, p.1 ≠ pBase
  /-- Distinct output pairs write to distinct physical registers. -/
  out_nodup : (outPairs.map Prod.snd).Nodup
  /-- Operation output loading never touches the persistent base register. -/
  out_ne_base : ∀ p ∈ outPairs, p.2 ≠ pBase

/-- `baseReg` differs from `frontierReg` under `clear_nodup`. -/
theorem base_ne_frontier_of_clear_nodup {α : Type*} {a b c d e : α}
    (h : [a, b, c, d, e].Nodup) : d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.1

namespace SubroutineLayout

/-- Scratch register `p0` differs from scratch register `p1`. -/
theorem p0_ne_p1 {r_ds k_init r_phys : ℕ} (L : SubroutineLayout r_ds k_init r_phys) :
    L.p0 ≠ L.p1 := by
  have h := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.1.1

/-- Scratch register `p0` differs from persistent base register `pBase`. -/
theorem p0_ne_pBase {r_ds k_init r_phys : ℕ} (L : SubroutineLayout r_ds k_init r_phys) :
    L.p0 ≠ L.pBase := by
  have h := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.1.2.1

/-- Scratch register `p1` differs from persistent base register `pBase`. -/
theorem p1_ne_pBase {r_ds k_init r_phys : ℕ} (L : SubroutineLayout r_ds k_init r_phys) :
    L.p1 ≠ L.pBase := by
  have h := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.1.1

private theorem p0_ne_pFrontier {r_ds k_init r_phys : ℕ} (L : SubroutineLayout r_ds k_init r_phys) :
    L.p0 ≠ L.pFrontier := by
  have h := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.1.2.2

private theorem pBase_ne_pFrontier {r_ds k_init r_phys : ℕ}
    (L : SubroutineLayout r_ds k_init r_phys) : L.pBase ≠ L.pFrontier :=
  base_ne_frontier_of_clear_nodup L.clear_nodup

end SubroutineLayout

/-- Compatibility of `params` whenever two virtual initialization registers alias. -/
@[expose] def InitParamsCompat {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init)
    (base space : ℕ) (params : Fin k_init → ℕ) : Prop :=
  (∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂) ∧
  (∀ j, P.initParams j = P.baseReg → params j = base) ∧
  (∀ j, P.initParams j = P.frontierReg → params j = base + space)

/-- Distinct virtual initialization registers are trivially compatible for any parameter tuple. -/
theorem InitParamsCompat.of_nodup {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (base space : ℕ) (params : Fin k_init → ℕ)
    (hnd : (P.baseReg :: P.frontierReg :: List.ofFn P.initParams).Nodup) :
    InitParamsCompat P base space params := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_ofFn, not_or, not_exists] at hnd
  exact ⟨fun _ _ h => congrArg params (List.nodup_ofFn.mp hnd.2.2 h),
    fun j h => absurd h (hnd.1.2 j), fun j h => absurd h (hnd.2.1 j)⟩

/-- Physical-to-virtual register pairs parked before invoking `P.initSetup`. -/
@[expose] def initPairs {B : Basis} {r_ds k_init r_phys : ℕ} (P : SubroutineCode B r_ds k_init)
    (L : SubroutineLayout r_ds k_init r_phys) : List (Fin r_phys × Fin r_ds) :=
  (List.finRange k_init).map (fun j => (L.initPhys j, P.initParams j)) ++
    [(L.pBase, P.baseReg), (L.pFrontier, P.frontierReg)]

/-- Constant instruction overhead added to `initSetup` (`18 + 3 * k_init` instructions). -/
abbrev initSetupOverhead (k_init : ℕ) : ℕ :=
  2 + parkSteps (k_init + 2) + unparkSteps 1 + 2

/-- Compile a fixed-memory `SubroutineCode B r_ds k_init` onto `r_phys` physical registers using
`allocSpanPhys` (for the write-free span computation) and layout `L`. Only `L.pBase` persists. -/
@[expose] def reduceSubroutineCode {B : Basis} {r_ds k_init r_phys : ℕ}
    (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (L : SubroutineLayout r_ds k_init r_phys)
    (allocSpanPhys : Code B r_phys) : SubroutineCode B r_phys k_init where
  allocSpan :=
    .seq allocSpanPhys
      (.seq (.op (.const L.p0 (r_ds + 1)))
        (.op (addOp φ L.pFrontier L.pFrontier L.p0)))
  initSetup :=
    .seq (.seq (.op (.const L.p0 (r_ds + 1)))
        (.seq (.op (subOp φ L.pFrontier L.pFrontier L.p0))
          (parkPairs φ L.p0 L.p1 L.pBase (initPairs P L))))
      (.seq ((compileCode φ false 1 (r_ds + 1) P.initSetup).rename
          (coreMap L.p0 L.p1 L.pBase))
        (.seq (unparkPairs φ L.p0 L.pBase [(P.frontierReg, L.pFrontier)])
          (.seq (.op (.const L.p0 (r_ds + 1)))
            (.op (addOp φ L.pFrontier L.pFrontier L.p0)))))
  code := wrapBody φ false L.p0 L.p1 L.pBase L.inPairs L.outPairs P.code
  frontierReg := L.pFrontier
  baseReg := L.pBase
  initParams := L.initPhys
  curReg := L.pCur
  zeroReg := L.p0
  oneReg := L.p1
  incCur := addOp φ L.pCur L.pCur L.p1
  input q := decide (q ≠ L.pBase)
  output := L.output

/-- Encoded standalone physical arguments derived from `encode` via `inPairs`. -/
@[expose] def encodePhys {O : Type*} {r_ds r_phys : ℕ}
    (inPairs : List (Fin r_phys × Fin r_ds)) (encode : O → Fin r_ds → ℕ)
    (o : O) (q : Fin r_phys) : ℕ :=
  match inPairs.find? (fun p => decide (p.1 = q)) with
  | some p => encode o p.2
  | none => 0

/-- Physical inline argument-matching predicate induced by `argMatch` via `inPairs`. -/
@[expose] def argMatchPhys {O : Type*} {r_ds r_phys : ℕ}
    (inPairs : List (Fin r_phys × Fin r_ds)) (argMatch : O → (Fin r_ds → ℕ) → Prop)
    (o : O) (regs : Fin r_phys → ℕ) : Prop :=
  ∀ rv : Fin r_ds → ℕ, (∀ p ∈ inPairs, rv p.2 = regs p.1) → argMatch o rv

/-- Physical output decoder derived from `decode` via `outPairs`. -/
@[expose] def decodeOutPhys {O : Type*} {Result : O → Type*} {r_ds r_phys : ℕ}
    (outPairs : List (Fin r_ds × Fin r_phys))
    (decode : (o : O) → (Fin r_ds → ℕ) → Option (Result o))
    (o : O) (regs : Fin r_phys → ℕ) : Option (Result o) :=
  decode o fun i =>
    match outPairs.find? (fun p => decide (p.1 = i)) with
    | some p => regs p.2
    | none => 0

/-- Evaluating `incCur` on `reduceSubroutineCode` increments `L.pCur` by `1`. -/
theorem incCur_eval_reduced {B : Basis} {r_ds k_init r_phys w : ℕ}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    {x : Data r_phys} (h1 : x.regs L.p1 = 1) (hfit : Fits w (x.regs L.pCur + 1)) :
    (reduceSubroutineCode φ P L allocSpanPhys).incCur.eval w x =
      some (x.set L.pCur (x.regs L.pCur + 1)) := by
  dsimp only [reduceSubroutineCode]
  rw [← h1] at hfit
  simpa [h1] using eval_addOp φ L.pCur L.pCur L.p1 x hfit

/-- Physical encoded arguments fit in `w` bits when virtual input encodings fit. -/
theorem encodePhys_fit {O : Type*} {r_ds r_phys w : ℕ}
    {inPairs : List (Fin r_phys × Fin r_ds)} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {o : O} (hfit : ∀ i, input i = true → Fits w (encode o i))
    (honly : ∀ p ∈ inPairs, input p.2 = true) (q : Fin r_phys) :
    Fits w (encodePhys inPairs encode o q) := by
  unfold encodePhys
  cases hf : inPairs.find? (fun p => decide (p.1 = q)) with
  | none => exact fits_zero w
  | some p => exact hfit p.2 (honly p (List.mem_of_find?_eq_some hf))

/-- `encodePhys` satisfies `argMatchPhys` whenever `inPairs` covers `argMatch`. -/
theorem encodePhys_matches {O : Type*} {r_ds r_phys : ℕ}
    {inPairs : List (Fin r_phys × Fin r_ds)} {pBase : Fin r_phys}
    (hne : ∀ p ∈ inPairs, p.1 ≠ pBase) (hnd : (inPairs.map Prod.fst).Nodup)
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop} {o : O}
    (hcov : ∀ rv : Fin r_ds → ℕ, (∀ p ∈ inPairs, rv p.2 = encode o p.2) → argMatch o rv)
    (regs : Fin r_phys → ℕ) :
    argMatchPhys inPairs argMatch o
      (fun q => if decide (q ≠ pBase) = true then encodePhys inPairs encode o q else regs q) := by
  intro rv hrv
  refine hcov rv fun p hp => ?_
  rw [hrv p hp]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h => absurd (decide_eq_true (hne p hp)) h, encodePhys,
    List.find?_eq_some_of_nodup_map hnd hp]

/-- Parking `inPairs` from a matching physical register file satisfies virtual `argMatch`. -/
theorem updateVirtRegs_argMatch {O : Type*} {r_ds r_phys : ℕ}
    {inPairs : List (Fin r_phys × Fin r_ds)} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    {o : O} {regs : Fin r_phys → ℕ} (harg : argMatchPhys inPairs argMatch o regs)
    (hnd : (inPairs.map Prod.snd).Nodup) (x : Data r_ds) :
    argMatch o (updateVirtRegs inPairs regs x).regs :=
  harg _ fun p hp => by
    simp only [updateVirtRegs, List.find?_eq_some_of_nodup_map hnd hp]

/-- Parking `inPairs` leaves non-input virtual registers unchanged. -/
theorem updateVirtRegs_of_not_input {r_ds r_phys : ℕ}
    {inPairs : List (Fin r_phys × Fin r_ds)} {input : Fin r_ds → Bool}
    (honly : ∀ p ∈ inPairs, input p.2 = true) (regs : Fin r_phys → ℕ) (x : Data r_ds)
    {i : Fin r_ds} (hi : input i = false) :
    (updateVirtRegs inPairs regs x).regs i = x.regs i := by
  simp only [updateVirtRegs]
  cases hf : inPairs.find? (fun u => decide (u.2 = i)) with
  | none => rfl
  | some u =>
    have hus : u.2 = i := of_decide_eq_true
      (List.find?_some (p := fun v : Fin r_phys × Fin r_ds => decide (v.2 = i)) hf)
    exact absurd (hus ▸ honly u (List.mem_of_find?_eq_some hf)) (by simp [hi])

/-- Decoding `exitData` via `decodeOutPhys` agrees with virtual `decode` on `y.regs`. -/
theorem decodeOutPhys_exitData {O : Type*} {Result : O → Type*} {r_ds r_phys : ℕ}
    {p0 p1 : Fin r_phys} {outPairs : List (Fin r_ds × Fin r_phys)}
    (hnd : (outPairs.map Prod.snd).Nodup)
    {decode : (o : O) → (Fin r_ds → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ outPairs, r₁ p.1 = r₂ p.1) → decode o r₁ = decode o r₂)
    (base : ℕ) (initRegs : Fin r_phys → ℕ) (o : O) (y : Data r_ds) :
    decodeOutPhys outPairs decode o (exitData base p0 p1 outPairs initRegs y).regs =
      decode o y.regs :=
  hout_cov o _ _ fun p hp => by
    obtain ⟨u, hf, hu, huf⟩ :=
      exists_find?_eq_some (p := fun v => decide (v.1 = p.1)) hp (decide_eq_true rfl)
    simp only [hf]
    rw [exitData_out base p0 p1 outPairs hnd initRegs y hu, of_decide_eq_true huf]

/-- The reduced `allocSpan` reserves `space + (r_ds + 1)` cells without modifying memory. -/
theorem span_exec_reduced {B : Basis} {r_ds k_init r_phys w base space spanTime : ℕ}
    {params : Fin k_init → ℕ} (φ : exactAdditive.Simulates B)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hfit_end : Fits w (base + (space + (r_ds + 1))))
    (hspan : ∀ {x : Data r_phys}, x.Bounded w → x.regs L.pFrontier = base →
      (∀ j, x.regs (L.initPhys j) = params j) →
      ∃ x₁, ExecWithin w allocSpanPhys x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + space ∧
        (∀ j, x₁.regs (L.initPhys j) = params j))
    {x : Data r_phys} (hx : x.Bounded w) (hfr : x.regs L.pFrontier = base)
    (hpar : ∀ j, x.regs (L.initPhys j) = params j) :
    ∃ x₂, ExecWithin w
        (.seq allocSpanPhys
          (.seq (.op (.const L.p0 (r_ds + 1))) (.op (addOp φ L.pFrontier L.pFrontier L.p0))))
        x x₂ (spanTime + 2) ∧
      x₂.mem = x.mem ∧ x₂.regs L.pBase = base ∧
      x₂.regs L.pFrontier = base + (space + (r_ds + 1)) ∧
      (∀ j, x₂.regs (L.initPhys j) = params j) := by
  obtain ⟨x₁, he₁, hm₁, hb₁, hfr₁, hpar₁⟩ := hspan hx hfr hpar
  have hc1 : Exec (B := B) w (.op (.const L.p0 (r_ds + 1))) x₁ (x₁.set L.p0 (r_ds + 1)) 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (hfit_end.of_le (by omega : r_ds + 1 ≤ _))])
  let x₂ := (x₁.set L.p0 (r_ds + 1)).set L.pFrontier (base + (space + (r_ds + 1)))
  have hc2 : Exec (B := B) w (.op (addOp φ L.pFrontier L.pFrontier L.p0))
      (x₁.set L.p0 (r_ds + 1)) x₂ 1 := .op (by
    simpa only [x₂, Data.set, Function.update_of_ne L.p0_ne_pFrontier.symm, Function.update_self,
      hfr₁, Nat.add_assoc] using eval_addOp φ L.pFrontier L.pFrontier L.p0
      (x₁.set L.p0 (r_ds + 1)) (by
        simp only [Data.set, Function.update_of_ne L.p0_ne_pFrontier.symm, Function.update_self,
          hfr₁]
        exact hfit_end.of_le (by omega)))
  refine ⟨x₂, he₁.seq (hc1.seq hc2).within, hm₁, ?_, by simp [x₂, Data.set], fun j => ?_⟩
  · simp [x₂, Data.set, L.pBase_ne_pFrontier, L.p0_ne_pBase.symm, hb₁]
  · have hjp0 : L.initPhys j ≠ L.p0 := fun h => L.params_not_clear j (by simp [h])
    simp [x₂, Data.set, L.params_not_frontier j, hjp0, hpar₁]

/-- Prefix execution decrementing `L.pFrontier` by `r_ds + 1` and parking `initPairs`. -/
theorem setup_prefix_exec {B : Basis} {r_ds k_init r_phys w base space : ℕ}
    {params : Fin k_init → ℕ} (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (L : SubroutineLayout r_ds k_init r_phys)
    (hbf : P.baseReg ≠ P.frontierReg)
    (hcompat : InitParamsCompat P base space params)
    {x₂ : Data r_phys} (hx₂ : x₂.Bounded w) (hb₂ : x₂.regs L.pBase = base)
    (hfr₂ : x₂.regs L.pFrontier = base + (space + (r_ds + 1)))
    (hpar₂ : ∀ j, x₂.regs (L.initPhys j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (space + (r_ds + 1))).footprint, x₂.mem a = 0) :
    let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + space)
    let xVirt := updateVirtRegs (initPairs P L) x₃.regs (decodePhys base r_ds x₂)
    ExecBoundedExact w (base + (r_ds + 1))
      (.seq (.op (.const L.p0 (r_ds + 1)))
        (.seq (.op (subOp φ L.pFrontier L.pFrontier L.p0))
          (parkPairs φ L.p0 L.p1 L.pBase (initPairs P L))))
      x₂ ⟨clearCoreRegs L.p0 L.p1 x₃.regs, embMem base 1 (r_ds + 1) 0 xVirt⟩
      (2 + parkSteps (k_init + 2)) ∧
      x₃.Bounded w ∧ x₃.regs L.pBase = base ∧ xVirt.Bounded w ∧
      xVirt.regs P.baseReg = base ∧ xVirt.regs P.frontierReg = base + space ∧
      (∀ j, xVirt.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk base space).footprint, xVirt.mem a = 0) ∧
      Modifies (Block.mk base (space + (r_ds + 1))).footprint
        x₂.mem (embMem base 1 (r_ds + 1) 0 xVirt) := by
  let L' := base + (r_ds + 1)
  let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + space)
  let xVirt := updateVirtRegs (initPairs P L) x₃.regs (decodePhys base r_ds x₂)
  have hx₃_b : x₃.regs L.pBase = base := by
    simp [x₃, Data.set, L.pBase_ne_pFrontier, L.p0_ne_pBase.symm, hb₂]
  have hx₃_fr : x₃.regs L.pFrontier = base + space := by simp [x₃, Data.set]
  have hx₃_par : ∀ j, x₃.regs (L.initPhys j) = params j := fun j => by
    have hjp0 : L.initPhys j ≠ L.p0 := fun h => L.params_not_clear j (by simp [h])
    simp [x₃, Data.set, L.params_not_frontier j, hjp0, hpar₂]
  have hfit_end : Fits w (base + (space + (r_ds + 1))) := hfr₂ ▸ hx₂.1 L.pFrontier
  have hslots : Fits w (r_ds + 1) := hfit_end.of_le (by omega)
  have hx₃_bdd : x₃.Bounded w := (hx₂.set hslots).set (hfit_end.of_le (by omega))
  have hdoor : x₂.mem base = 0 := hz₂ base (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hagree : ∀ p₁ ∈ initPairs P L, ∀ p₂ ∈ initPairs P L, p₁.2 = p₂.2 →
      x₃.regs p₁.1 = x₃.regs p₂.1 := by
    intro p₁ h₁ p₂ h₂ heq
    simp only [initPairs, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with ⟨j₁, rfl⟩ | rfl | rfl <;> rcases h₂ with ⟨j₂, rfl⟩ | rfl | rfl
    · simpa only [hx₃_par] using hcompat.1 j₁ j₂ heq
    · simpa only [hx₃_par, hx₃_b] using hcompat.2.1 j₁ heq
    · simpa only [hx₃_par, hx₃_fr] using hcompat.2.2 j₁ heq
    · simpa only [hx₃_par, hx₃_b] using (hcompat.2.1 j₂ heq.symm).symm
    · rfl
    · exact absurd heq hbf
    · simpa only [hx₃_par, hx₃_fr] using (hcompat.2.2 j₂ heq.symm).symm
    · exact absurd heq.symm hbf
    · rfl
  have hc1 : ExecBoundedExact (B := B) w L' (.op (.const L.p0 (r_ds + 1))) x₂
      (x₂.set L.p0 (r_ds + 1)) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits hslots])
  have hc2 : ExecBoundedExact w L' (.op (subOp φ L.pFrontier L.pFrontier L.p0))
      (x₂.set L.p0 (r_ds + 1)) x₃ 1 := .op trivial (by
    have hsub : (x₂.set L.p0 (r_ds + 1)).regs L.pFrontier - (x₂.set L.p0 (r_ds + 1)).regs L.p0 =
        base + space := by
      simp only [Data.set, Function.update_of_ne L.p0_ne_pFrontier.symm, Function.update_self, hfr₂]
      omega
    simpa only [hsub] using eval_subOp φ L.pFrontier L.pFrontier L.p0 (x₂.set L.p0 (r_ds + 1))
      (by simp [Data.set, L.p0_ne_pFrontier.symm, hfr₂]; omega)
      (hsub ▸ hfit_end.of_le (by omega)))
  have hpark := parkPairs_execBoundedExact φ L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase
    (hfit_end.of_le (by omega)) (L' := L') le_rfl (initPairs P L) x₃ hx₃_b hagree
  have hlookup : ∀ p ∈ initPairs P L, xVirt.regs p.2 = x₃.regs p.1 := fun p hp => by
    obtain ⟨u, hf, hu, hueq⟩ := exists_find?_eq_some (p := fun u => decide (u.2 = p.2)) hp
      (decide_eq_true rfl)
    simp only [xVirt, updateVirtRegs, hf]
    exact hagree u hu p hp (of_decide_eq_true hueq)
  have hmod : Modifies (Block.mk base (space + (r_ds + 1))).footprint
      x₂.mem (embMem base 1 (r_ds + 1) 0 xVirt) :=
    embMem_decodePhys (r := r_ds) hdoor ▸ embMem_modifies (Modifies.refl _ _)
  have hst : 1 + (1 + parkSteps (initPairs P L).length) = 2 + parkSteps (k_init + 2) := by
    simp only [initPairs, parkSteps, List.length_append, List.length_map, List.length_finRange,
      List.length_cons, List.length_nil]
    omega
  refine ⟨?_, hx₃_bdd, hx₃_b, updateVirtRegs_bounded _ hx₃_bdd.1 (decodePhys_bounded hx₂),
    (hlookup (L.pBase, P.baseReg) (by simp [initPairs])).trans hx₃_b,
    (hlookup (L.pFrontier, P.frontierReg) (by simp [initPairs])).trans hx₃_fr,
    fun j => (hlookup (L.initPhys j, P.initParams j)
      (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))).trans (hx₃_par j),
    fun a ha => ?_, hmod⟩
  · rw [← hst]
    exact hc1.seq (hc2.seq (by simpa only [x₃, Data.set, decodePhys] using hpark))
  · simp only [Block.mem_footprint, Block.Owns] at ha
    simp only [updateVirtRegs, decodePhys, shiftAddr_ge (by omega : base ≤ a)]
    exact hz₂ _ (by simp only [Block.mem_footprint, Block.Owns]; omega)

/-- Final physical state produced after `P.initSetup` terminates at virtual state `y`. -/
@[expose] def mkSetupOut {B : Basis} {r_ds k_init r_phys : ℕ} (P : SubroutineCode B r_ds k_init)
    (L : SubroutineLayout r_ds k_init r_phys) (base space : ℕ) (initRegs : Fin r_phys → ℕ)
    (y : Data r_ds) : Data r_phys :=
  let m := embMem base 1 (r_ds + 1) 0 y
  let r₁ := unparkPairsRegs base L.p0 m [(P.frontierReg, L.pFrontier)]
    (clearCoreRegs L.p0 L.p1 initRegs)
  ⟨Function.update (Function.update r₁ L.p0 (r_ds + 1)) L.pFrontier (base + (space + (r_ds + 1))),
    m⟩

/-- `mkSetupOut` preserves `w`-bit word-boundedness across registers and memory. -/
theorem mkSetupOut_bounded {B : Basis} {r_ds k_init r_phys w base space : ℕ}
    (P : SubroutineCode B r_ds k_init) (L : SubroutineLayout r_ds k_init r_phys)
    (hfit_end : Fits w (base + (space + (r_ds + 1)))) {initRegs : Fin r_phys → ℕ}
    (hr : ∀ q, Fits w (initRegs q)) {y : Data r_ds} (hy : y.Bounded w) :
    (mkSetupOut P L base space initRegs y).Bounded w := by
  have hfit_slot : Fits w (base + (r_ds + 1)) := hfit_end.of_le (by omega)
  have hm := (emb_bounded (off := 1) (slots := r_ds + 1) (door := 0)
    (hfit_slot.of_le (Nat.le_add_right _ _)) (hfit_slot.of_le (Nat.zero_le _)) hy).2
  have hinner : Data.Bounded w
      ⟨unparkPairsRegs base L.p0 (embMem base 1 (r_ds + 1) 0 y) [(P.frontierReg, L.pFrontier)]
        (clearCoreRegs L.p0 L.p1 initRegs), embMem base 1 (r_ds + 1) 0 y⟩ :=
    ⟨unparkPairsRegs_bounded base L.p0 _ hfit_slot (fun _ => hm _) _
      (clearCoreRegs_bounded hr), hm⟩
  exact (hinner.set (hfit_end.of_le (by omega))).set hfit_end

/-- Suffix execution unparking `P.frontierReg` and restoring `L.pFrontier` after `initSetup`. -/
theorem setup_suffix_exec {B : Basis} {r_ds k_init r_phys w base space : ℕ}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (L : SubroutineLayout r_ds k_init r_phys)
    (hfit_end : Fits w (base + (space + (r_ds + 1))))
    (initRegs : Fin r_phys → ℕ) (hb : initRegs L.pBase = base) (y : Data r_ds)
    (hfr : y.regs P.frontierReg = base + space) :
    let m := embMem base 1 (r_ds + 1) 0 y
    let zOut := mkSetupOut P L base space initRegs y
    ExecBoundedExact w (base + (r_ds + 1))
      (.seq (unparkPairs φ L.p0 L.pBase [(P.frontierReg, L.pFrontier)])
        (.seq (.op (.const L.p0 (r_ds + 1)))
          (.op (addOp φ L.pFrontier L.pFrontier L.p0))))
      ⟨clearCoreRegs L.p0 L.p1 initRegs, m⟩ zOut (unparkSteps 1 + 2) ∧
      zOut.regs L.pBase = base ∧ zOut.regs L.pFrontier = base + (space + (r_ds + 1)) ∧
      zOut.mem = m := by
  let L' := base + (r_ds + 1)
  have hslots : Fits w (r_ds + 1) := hfit_end.of_le (by omega)
  let m := embMem base 1 (r_ds + 1) 0 y
  let x₁ : Data r_phys := ⟨clearCoreRegs L.p0 L.p1 initRegs, m⟩
  have hx₁_b : x₁.regs L.pBase = base := by
    simp [x₁, clearCoreRegs, L.p1_ne_pBase.symm, L.p0_ne_pBase.symm, hb]
  have h1 := unparkPairs_execBoundedExact φ L.p0_ne_pBase (hfit_end.of_le (by omega)) (L' := L')
    le_rfl [(P.frontierReg, L.pFrontier)] (by simp [L.pBase_ne_pFrontier.symm]) x₁
    hx₁_b
  let r₁ := unparkPairsRegs base L.p0 m [(P.frontierReg, L.pFrontier)] x₁.regs
  have hr₁_b : r₁ L.pBase = base := by
    dsimp only [r₁]
    rw [unparkPairsRegs_of_ne base L.p0 m _ _ L.p0_ne_pBase.symm
      (by simp [L.pBase_ne_pFrontier]), hx₁_b]
  have hr₁_fr : r₁ L.pFrontier = base + space := by
    dsimp only [r₁, m]
    rw [unparkPairsRegs_mem base L.p0 _ _ _ (by simp) (List.mem_singleton_self _),
      embMem_slot (by omega) y, hfr]
  have h2 : ExecBoundedExact (B := B) w L' (.op (.const L.p0 (r_ds + 1))) ⟨r₁, m⟩
      ((⟨r₁, m⟩ : Data r_phys).set L.p0 (r_ds + 1)) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits hslots])
  have h3 : ExecBoundedExact (B := B) w L' (.op (addOp φ L.pFrontier L.pFrontier L.p0))
      ((⟨r₁, m⟩ : Data r_phys).set L.p0 (r_ds + 1)) (mkSetupOut P L base space initRegs y) 1 :=
    .op trivial (by
      simpa only [mkSetupOut, r₁, x₁, m, Data.set, Function.update_of_ne L.p0_ne_pFrontier.symm,
        Function.update_self, hr₁_fr, Nat.add_assoc] using eval_addOp φ L.pFrontier L.pFrontier L.p0
        ((⟨r₁, m⟩ : Data r_phys).set L.p0 (r_ds + 1)) (by
          simp only [Data.set, Function.update_of_ne L.p0_ne_pFrontier.symm, Function.update_self,
            hr₁_fr]
          exact hfit_end.of_le (by omega)))
  refine ⟨by simpa [Nat.add_assoc] using h1.seq (h2.seq h3), ?_, by simp [mkSetupOut], rfl⟩
  simp only [mkSetupOut]
  rw [Function.update_of_ne L.pBase_ne_pFrontier, Function.update_of_ne L.p0_ne_pBase.symm]
  exact hr₁_b

/-- Canonical deterministic physical representation invariant: `L.pBase = base`, doorstep
`mem[base] = 0`, word-bounded at `w`, and `decodePhys base r_ds z` satisfies `rep s`. -/
@[expose] def subRep {State : Type u} {r_ds k_init r_phys : ℕ}
    (L : SubroutineLayout r_ds k_init r_phys) (rep : State → Data r_ds → Prop)
    (w base : ℕ) (s : State) (z : Data r_phys) : Prop :=
  z.Bounded w ∧ z.regs L.pBase = base ∧ z.mem base = 0 ∧ rep s (decodePhys base r_ds z)

/-- `subRep` depends only on `L.pBase` and the shifted block footprint. -/
theorem subRep_supported {State : Type u} {r_ds k_init r_phys : ℕ}
    {L : SubroutineLayout r_ds k_init r_phys} {input : Fin r_ds → Bool}
    {rep : State → Data r_ds → Prop} {w base space : ℕ}
    (hrep_sup : ∀ {s x x'},
      (∀ i, input i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
      x'.Bounded w → rep s x → rep s x')
    {s : State} {z z' : Data r_phys}
    (hreg : ∀ q, decide (q ≠ L.pBase) = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (space + (r_ds + 1))).footprint, z'.mem a = z.mem a)
    (hb' : z'.Bounded w) (hr : subRep L rep w base s z) :
    subRep L rep w base s z' := by
  have hb_eq : z'.regs L.pBase = base := (hreg L.pBase (by simp)).trans hr.2.1
  have hdoor : z'.mem base = 0 :=
    (hmem base (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans hr.2.2.1
  refine ⟨hb', hb_eq, hdoor, hrep_sup (fun i _ => ?_) (fun a ha => ?_) (decodePhys_bounded hb')
    hr.2.2.2⟩
  · exact hmem (base + 1 + i.val) (by simp only [Block.mem_footprint, Block.Owns]; omega)
  · simp only [Block.mem_footprint, Block.Owns] at ha
    simp only [decodePhys, shiftAddr_ge (by omega : base ≤ a)]
    exact hmem (a + (r_ds + 1)) (by simp only [Block.mem_footprint, Block.Owns]; omega)

/-- `decodePhys`-pulled potential depends only on `L.pBase` and the shifted block footprint. -/
theorem subPotential_supported {State : Type u} {r_ds k_init r_phys : ℕ}
    {L : SubroutineLayout r_ds k_init r_phys} {input : Fin r_ds → Bool}
    {rep : State → Data r_ds → Prop} {potential : Data r_ds → ℕ} {w base space : ℕ}
    (hpot_sup : ∀ {s x x'},
      (∀ i, input i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk base space).footprint, x'.mem a = x.mem a) →
      rep s x → potential x' = potential x)
    {s : State} {z z' : Data r_phys}
    (hmem : ∀ a ∈ (Block.mk base (space + (r_ds + 1))).footprint, z'.mem a = z.mem a)
    (hr : subRep L rep w base s z) :
    dilation * potential (decodePhys base r_ds z') =
      dilation * potential (decodePhys base r_ds z) := by
  congr 1
  refine hpot_sup (fun i _ => ?_) (fun a ha => ?_) hr.2.2.2
  · exact hmem (base + 1 + i.val) (by simp only [Block.mem_footprint, Block.Owns]; omega)
  · simp only [Block.mem_footprint, Block.Owns] at ha
    simp only [decodePhys, shiftAddr_ge (by omega : base ≤ a)]
    exact hmem (a + (r_ds + 1)) (by simp only [Block.mem_footprint, Block.Owns]; omega)

private theorem detSub_setup_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w → x₁.regs P.baseReg = base →
      x₁.regs P.frontierReg = base + C.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      Exec w P.initSetup x₁ y n → ExecBoundedExact w L_addr P.initSetup x₁ y n)
    {x₂ : Data r_phys} (hx₂ : x₂.Bounded w) (hb₂ : x₂.regs L.pBase = base)
    (hfr₂ : x₂.regs L.pFrontier = base + (C.space + (r_ds + 1)))
    (hpar₂ : ∀ j, x₂.regs (L.initPhys j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (C.space + (r_ds + 1))).footprint, x₂.mem a = 0) :
    ∃ zOut, ExecWithin w (reduceSubroutineCode φ P L allocSpanPhys).initSetup x₂ zOut
        (dilation * C.setupTime + initSetupOverhead k_init) ∧
      zOut.regs L.pFrontier = base + (C.space + (r_ds + 1)) ∧
      subRep L C.rep w base s₀ zOut ∧
      dilation * C.potential (decodePhys base r_ds zOut) ≤ dilation * C.initPotential ∧
      Modifies (Block.mk base (C.space + (r_ds + 1))).footprint x₂.mem zOut.mem := by
  obtain ⟨hpre, _, hx₃_b, hxV_bdd, hxV_b, hxV_fr, hxV_par, hxV_z, hmod_pre⟩ :=
    setup_prefix_exec φ P L (base_ne_frontier_of_clear_nodup C.clear_nodup) hcompat
      hx₂ hb₂ hfr₂ hpar₂ hz₂
  obtain ⟨y, ⟨ns, hns, hse⟩, hy_fr, hy_rep, hy_pot, hmod_s⟩ :=
    C.setup_exec hxV_bdd hxV_b hxV_fr hxV_par hxV_z
  obtain ⟨nc, hnc, hc⟩ := compileCode_execBoundedExact φ hArity (subWidth := false)
    (fun h => by cases h) hlay (door := 0) (hsetup_acc hxV_bdd hxV_b hxV_fr hxV_par hxV_z hse)
  let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + C.space)
  let xVirt := updateVirtRegs (initPairs P L) x₃.regs (decodePhys base r_ds x₂)
  have hmid := ExecBoundedExact.rename (coreMap_injective L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase)
    (x' := ⟨clearCoreRegs L.p0 L.p1 x₃.regs, embMem base 1 (r_ds + 1) 0 xVirt⟩)
    (by
      dsimp only [targetWidth, Bool.false_eq_true, ↓reduceIte] at hc
      rwa [coreMap_comap_clear L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hx₃_b])
  rw [coreMap_extend_clear L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hx₃_b] at hmid
  obtain ⟨hsuf, hz_b, hz_fr, hz_m⟩ := setup_suffix_exec φ P L hfit_end x₃.regs hx₃_b y hy_fr
  have hseq := hpre.toExec.seq (hmid.toExec.seq hsuf.toExec)
  have hmod_all := hmod_pre.trans (embMem_modifies hmod_s)
  rw [Finset.union_self] at hmod_all
  refine ⟨_, ⟨_, ?_, hseq⟩, hz_fr,
    ⟨hseq.bounded hx₂, hz_b, hz_m ▸ embMem_door (by omega) (by omega) y,
      by rwa [mkSetupOut, decodePhys_embMem]⟩,
    by simpa only [mkSetupOut, decodePhys_embMem] using Nat.mul_le_mul_left dilation hy_pot,
    hz_m ▸ hmod_all⟩
  simp only [initSetupOverhead, dilation] at hnc ⊢
  omega

private theorem detSub_step_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hstep_acc : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o → C.argMatch o x.regs →
      Exec w P.code x y n → ExecBoundedExact w L_addr P.code x y n)
    {s : D.State} {z : Data r_phys} (o : D.Op)
    (hr : subRep L C.rep w base s z) (hv : D.valid s o)
    (harg : argMatchPhys L.inPairs C.argMatch o z.regs) :
    ∃ z' s' a n', Exec w (reduceSubroutineCode φ P L allocSpanPhys).code z z' n' ∧
      D.step s o s' a ∧ decodeOutPhys L.outPairs C.decode o z'.regs = some a ∧
      subRep L C.rep w base s' z' ∧
      Modifies (Block.mk base (C.space + (r_ds + 1))).footprint z.mem z'.mem ∧
      n' + dilation * C.potential (decodePhys base r_ds z') ≤
        dilation * C.charge s o + callOverhead L.inPairs.length L.outPairs.length +
          dilation * C.potential (decodePhys base r_ds z) := by
  let xIn := updateVirtRegs L.inPairs z.regs (decodePhys base r_ds z)
  have hxIn_reg : ∀ i, P.input i = false → xIn.regs i = (decodePhys base r_ds z).regs i :=
    fun _ hi => updateVirtRegs_of_not_input hin_only z.regs _ hi
  have hxIn_bdd : xIn.Bounded w :=
    updateVirtRegs_bounded L.inPairs hr.1.1 (decodePhys_bounded (base := base) hr.1)
  have hxIn_rep := C.rep_supported hxIn_reg (fun _ _ => rfl) hxIn_bdd hr.2.2.2
  have hxIn_pot := C.potential_supported hxIn_reg (fun _ _ => rfl) hr.2.2.2
  have hxIn_arg := updateVirtRegs_argMatch harg L.in_dst_nodup (decodePhys base r_ds z)
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep', hmod, hpot⟩ := C.step_exec o hxIn_rep hv hxIn_arg
  obtain ⟨n', hn', hrun⟩ := wrapBody_execBoundedExact φ hArity (subWidth := false)
    (fun h => by cases h) L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hlay L.inPairs L.outPairs
    L.out_ne_base hr.2.1 fun _ h₁ _ h₂ heq => by
      rw [List.inj_on_of_nodup_map L.in_dst_nodup h₁ h₂ heq]
    (hstep_acc o hxIn_rep hv hxIn_arg hex)
  have hmod' : Modifies (Block.mk base C.space).footprint (decodePhys base r_ds z).mem y.mem := hmod
  refine ⟨exitData base L.p0 L.p1 L.outPairs z.regs y, s', a, n', hrun.toExec, hstep,
    decodeOutPhys_exitData L.out_nodup hout_cov base z.regs o y ▸ hdec,
    ⟨hrun.toExec.bounded hr.1, exitData_base L.p0_ne_pBase L.p1_ne_pBase _ L.out_ne_base hr.2.1 y,
      exitData_door base L.p0 L.p1 _ _ y, by rwa [decodePhys_exitData]⟩,
    embMem_decodePhys hr.2.2.1 ▸ embMem_modifies (r := r_ds) (off := 1) (slots := r_ds + 1)
      (door := 0) hmod', ?_⟩
  rw [decodePhys_exitData, ← hxIn_pot]
  simp only [dilation] at hn' ⊢
  omega

/-- Reduce a fixed-memory deterministic `StateTransitionImpl` onto layout `L` (`1` persistent
register `L.pBase`, capacity `C.space + (r_ds + 1)`, time scaled by `dilation = 14`). -/
@[expose] def reduceStateTransition {B : Basis} {r_ds k_init r_phys w L_addr base spanTimePhys : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ),
      (∀ p ∈ L.inPairs, rv p.2 = C.encode o p.2) → C.argMatch o rv)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hspan : ∀ {x : Data r_phys}, x.Bounded w → x.regs L.pFrontier = base →
      (∀ j, x.regs (L.initPhys j) = params j) →
      ∃ x₁, ExecWithin w allocSpanPhys x x₁ spanTimePhys ∧ x₁.mem = x.mem ∧
        x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + C.space ∧
        (∀ j, x₁.regs (L.initPhys j) = params j))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w → x₁.regs P.baseReg = base →
      x₁.regs P.frontierReg = base + C.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      Exec w P.initSetup x₁ y n → ExecBoundedExact w L_addr P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o → C.argMatch o x.regs →
      Exec w P.code x y n → ExecBoundedExact w L_addr P.code x y n) :
    StateTransitionImpl (reduceSubroutineCode φ P L allocSpanPhys) D w base params s₀ where
  space := C.space + (r_ds + 1)
  spanTime := spanTimePhys + 2
  setupTime := dilation * C.setupTime + initSetupOverhead k_init
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead L.inPairs.length L.outPairs.length
  rep := subRep L C.rep w base
  potential z := dilation * C.potential (decodePhys base r_ds z)
  encode := encodePhys L.inPairs C.encode
  argMatch := argMatchPhys L.inPairs C.argMatch
  decode := decodeOutPhys L.outPairs C.decode
  bounded hr := hr.1
  arguments_fit o hv q _ := encodePhys_fit (C.arguments_fit o hv) hin_only q
  encode_matches o := encodePhys_matches L.in_ne_base L.in_src_nodup (hin_cov o)
  rep_supported := subRep_supported (input := P.input) (rep := C.rep) C.rep_supported
  potential_supported _ :=
    subPotential_supported (input := P.input) (rep := C.rep) C.potential_supported
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  incCur_eval := incCur_eval_reduced φ P L allocSpanPhys
  span_exec := span_exec_reduced φ L allocSpanPhys hfit_end hspan
  setup_exec := by
    exact detSub_setup_exec φ hArity C L allocSpanPhys hcompat hlay hfit_end hsetup_acc
  step_exec o := by
    exact detSub_step_exec φ hArity C L allocSpanPhys hin_only hout_cov hlay hstep_acc o

/-- Block-bounded corollary of `reduceStateTransition` setting `L_addr = base + C.space`, so the
only extra word-width condition is `Fits w (base + (C.space + (r_ds + 1)))`. -/
abbrev reduceStateTransitionBlock {B : Basis} {r_ds k_init r_phys w base spanTimePhys : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ),
      (∀ p ∈ L.inPairs, rv p.2 = C.encode o p.2) → C.argMatch o rv)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hcompat : InitParamsCompat P base C.space params)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hspan : ∀ {x : Data r_phys}, x.Bounded w → x.regs L.pFrontier = base →
      (∀ j, x.regs (L.initPhys j) = params j) →
      ∃ x₁, ExecWithin w allocSpanPhys x x₁ spanTimePhys ∧ x₁.mem = x.mem ∧
        x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + C.space ∧
        (∀ j, x₁.regs (L.initPhys j) = params j))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w → x₁.regs P.baseReg = base →
      x₁.regs P.frontierReg = base + C.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      Exec w P.initSetup x₁ y n → ExecBoundedExact w (base + C.space) P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, C.rep s x → D.valid s o → C.argMatch o x.regs →
      Exec w P.code x y n → ExecBoundedExact w (base + C.space) P.code x y n) :=
  reduceStateTransition φ hArity C L allocSpanPhys hin_cov hin_only hout_cov hcompat
    (FitsLayout.of_bound (by omega) (hfit_end.of_le (by omega))
      (by rw [fits_iff] at hfit_end; omega))
    hfit_end hspan hsetup_acc hstep_acc

end Cslib.DataStructure.WordRAM.RegisterReduce
