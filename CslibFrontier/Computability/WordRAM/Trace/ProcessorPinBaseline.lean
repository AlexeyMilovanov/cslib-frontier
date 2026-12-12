/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed native initialization of physical processor framing slots

A native loop repeats one literal prefix across the processor rectangle.
After the prefix it writes true delimiter tags paired with zero payload in the
reserved data positions, then writes false into the terminator and padding.
Each row contains only the positions below its width, even when the prefix or the
requested data region would extend farther. Checker baselines reserve no data pairs
and begin with false in every field following the header.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

/-- One pinned prefix, an active region of tag/payload pairs, and trailing zero padding. -/
structure Layout where
  /-- Address of the literal prefix bits in memory. -/
  source : ℕ
  /-- Number of fixed prefix bits. -/
  prefixLen : ℕ
  /-- Base of the rectangular array of processor words. -/
  target : ℕ
  /-- Width of one processor word. -/
  width : ℕ
  /-- Number of words. -/
  count : ℕ
  /-- Number of payload positions to reserve after the prefix. -/
  data : ℕ

/-- Row-major rectangle size in single-bit memory words. -/
@[expose] def Layout.cells (L : Layout) : ℕ := L.count * L.width

/-- The prefix is copied literally. Data positions have true tags and a zero baseline,
and the terminator and padding are false. For a checker word the data count is zero. -/
@[expose] def Layout.field (L : Layout) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.prefixLen then m (L.source + j)
  else if j < L.prefixLen + 2 * L.data then 1 - (j - L.prefixLen) % 2 else 0

private abbrev index : Fin 13 := 0
private abbrev stop : Fin 13 := 1
private abbrev width : Fin 13 := 2
private abbrev source : Fin 13 := 3
private abbrev pre : Fin 13 := 4
private abbrev dataEnd : Fin 13 := 5
private abbrev target : Fin 13 := 6
private abbrev one : Fin 13 := 7
private abbrev two : Fin 13 := 8
private abbrev zero : Fin 13 := 9
private abbrev slot : Fin 13 := 10
private abbrev address : Fin 13 := 11
private abbrev value : Fin 13 := 12

private def getSlot : Code .exact 13 := .op (.exactBin .mod slot index width)

private def copyPrefix : Code .exact 13 :=
  .seq (.op (.exactBin .add address source slot)) (.op (.load value address))

private def getTag : Code .exact 13 :=
  .seq (.op (.exactBin .sub address slot pre)) <|
    .seq (.op (.exactBin .mod address address two)) (.op (.exactBin .sub value one address))

private def getField : Code .exact 13 :=
  .branch (.lt slot pre) copyPrefix
    (.branch (.lt slot dataEnd) getTag (.op (.copy value zero)))

private def save : Code .exact 13 :=
  .seq (.op (.exactBin .add address target index)) <|
    .seq (.op (.store address value)) (.op (.exactBin .add index index one))

private def body : Code .exact 13 := .seq getSlot (.seq getField save)

/-- The same native code initializes checker headers and private processor frames. -/
def code : Code .exact 13 := .loop (.lt index stop) body

/-- Supply the reserved rectangle and the single literal prefix range to the fixed loop. -/
@[expose] def initial (L : Layout) (m : ℕ → ℕ) : Data 13 :=
  ⟨![0, L.cells, L.width, L.source, L.prefixLen, L.prefixLen + 2 * L.data, L.target,
    1, 2, 0, 0, 0, 0], m⟩

private structure Config (L : Layout) (x : Data 13) : Prop where
  stop_eq : x.regs stop = L.cells
  width_eq : x.regs width = L.width
  source_eq : x.regs source = L.source
  pre_eq : x.regs pre = L.prefixLen
  end_eq : x.regs dataEnd = L.prefixLen + 2 * L.data
  target_eq : x.regs target = L.target
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2
  zero_eq : x.regs zero = 0

private theorem initial_config (L : Layout) (m : ℕ → ℕ) : Config L (initial L m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def gotField (x : Data 13) (L : Layout) (j : ℕ) : Data 13 :=
  (if j < L.prefixLen then x.set address (L.source + j)
    else if j < L.prefixLen + 2 * L.data then x.set address ((j - L.prefixLen) % 2)
    else x).set value (L.field x.mem j)

private theorem gotFields_exec (w : ℕ) (L : Layout) (x : Data 13) (j : ℕ)
    (h : Config L x) (hj : x.regs slot = j) (hslot : Fits w j)
    (hpre : Fits w (L.source + L.prefixLen)) (h2 : Fits w 2) :
    ExecWithin w getField x (gotField x L j) 7 := by
  obtain ⟨_, _, hs, hp, he, _, h1, ht, hz⟩ := h
  by_cases hpre' : j < L.prefixLen
  · have haddr := hpre.of_le (by omega : L.source + j ≤ L.source + L.prefixLen)
    wram_exec [getField, copyPrefix, hj, hp, hs, hpre', haddr]
    simp [gotField, Layout.field, hpre']
  · by_cases hdata : j < L.prefixLen + 2 * L.data
    · have hdiff := hslot.of_le (Nat.sub_le j L.prefixLen)
      have hdiff' := Nat.le_of_not_gt hpre'
      have hm := Nat.mod_lt (j - L.prefixLen) (by decide : 0 < 2)
      have hmod := h2.of_le (by omega : (j - L.prefixLen) % 2 ≤ 2)
      have hsub := h2.of_le (by omega : 1 - (j - L.prefixLen) % 2 ≤ 2)
      wram_exec [getField, getTag, hj, hp, he, h1, ht, hpre', hdata,
        hdiff, hdiff', hm, hmod, hsub]
      simp [gotField, Layout.field, hpre', hdata, Data.set_set]
    · wram_exec [getField, hj, hp, he, hz, hpre', hdata]
      simp [gotField, Layout.field, hpre', hdata]

private def advanced (x : Data 13) (L : Layout) (i b : ℕ) : Data 13 :=
  ((x.set address (L.target + i)).write (L.target + i) b).set index (i + 1)

private theorem save_exec (w : ℕ) (L : Layout) (x : Data 13) (i b : ℕ)
    (h1 : x.regs one = 1) (ht : x.regs target = L.target) (hi : x.regs index = i)
    (hb : x.regs value = b) (haddr : Fits w (L.target + i)) (hidx : Fits w (i + 1)) :
    Exec w save x (advanced x L i b) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [save, h1, ht, hi, hb, haddr, hidx]
  rfl

private theorem body_exec (w : ℕ) (L : Layout) (x : Data 13) (i : ℕ)
    (h : Config L x) (hi : x.regs index = i) (hw : 0 < L.width) (h2 : Fits w 2)
    (hpre : Fits w (L.source + L.prefixLen)) (hout : Fits w (L.target + i + 1)) :
    ∃ y, ExecWithin w body x y 11 ∧ Config L y ∧ y.regs index = i + 1 ∧
      y.mem = Function.update x.mem (L.target + i) (L.field x.mem (i % L.width)) := by
  let j := i % L.width
  let a := x.set slot j
  let z := gotField a L j
  let b := L.field x.mem j
  have hmod := hout.of_le ((Nat.mod_le i L.width).trans (by omega))
  have ha : Exec w getSlot x a 1 := by
    have hwid := h.width_eq
    refine WP.Exact.exec ?_
    have hwidth := Nat.ne_of_gt hw
    wram_exec [getSlot, hi, hwid, hwidth, hmod]
    rfl
  have haCfg : Config L a := by
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
    constructor <;> wram_simp [a] <;> assumption
  have hz := gotFields_exec w L a j haCfg (Data.set_regs_self ..) hmod hpre h2
  have hkeep (k : Fin 13) (hk : k ≠ slot) (ha : k ≠ address) (hv : k ≠ value) :
      z.regs k = x.regs k := by
    unfold z gotField
    rw [Data.set_regs_of_ne hv]
    split
    · rw [Data.set_regs_of_ne ha, Data.set_regs_of_ne hk]
    · split
      · rw [Data.set_regs_of_ne ha, Data.set_regs_of_ne hk]
      · rw [Data.set_regs_of_ne hk]
  have hval : z.regs value = b := by unfold z gotField; exact Data.set_regs_self ..
  have hs := save_exec w L z i b ((hkeep _ (by decide) (by decide) (by decide)).trans h.one_eq)
    ((hkeep _ (by decide) (by decide) (by decide)).trans h.target_eq)
    ((hkeep _ (by decide) (by decide) (by decide)).trans hi) hval
    (hout.of_le (by omega)) (hout.of_le (by omega))
  have hm : z.mem = x.mem := by
    unfold z gotField
    split
    · simp [a]
    · split <;> simp [a]
  refine ⟨advanced z L i b, ha.within.seq (hz.seq hs.within), ?_, Data.set_regs_self .., ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
    constructor <;> wram_simp [advanced] <;> rw [hkeep _ (by decide) (by decide) (by decide)] <;>
      assumption
  · change Function.update z.mem (L.target + i) b = _
    rw [hm]

private theorem field_congr (L : Layout) (m m' : ℕ → ℕ)
    (h : ∀ p < L.source + L.prefixLen, m' p = m p) (j : ℕ) :
    L.field m' j = L.field m j := by
  unfold Layout.field
  split
  · rw [h _ (by omega)]
  · rfl

/-- Initialize every processor slot in row-major order from the exact frame prefix and preserve
the source and all surrounding memory. The clock is linear in the rectangle's bit capacity. -/
theorem code_exec (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hw : 0 < L.width) (h2 : Fits w 2)
    (hsep : L.source + L.prefixLen ≤ L.target) (hfit : Fits w (L.target + L.cells)) :
    ∃ y, ExecWithin w code (initial L m) y (13 * L.cells + 2) ∧
      (∀ p < L.cells, y.mem (L.target + p) = L.field m (p % L.width)) ∧
      ∀ a, a < L.target ∨ L.target + L.cells ≤ a → y.mem a = m a := by
  let P (i : ℕ) (x : Data 13) := Config L x ∧
    (∀ p < i, x.mem (L.target + p) = L.field m (p % L.width)) ∧
    (∀ a, a < L.target ∨ L.target + i ≤ a → x.mem a = m a)
  have hstep (x : Data 13) (hx : P (x.regs index) x) (hi : x.regs index < L.cells) :
      ∃ y, ExecWithin w body x y 11 ∧ P (x.regs index + 1) y ∧
        y.regs index = x.regs index + 1 := by
    let i := x.regs index
    obtain ⟨y, hcode, hy, hidx, hm⟩ := body_exec w L x i hx.1 rfl hw h2
      (hfit.of_le (by omega)) (hfit.of_le (by omega))
    refine ⟨y, hcode, ⟨hy, ?_, ?_⟩, hidx⟩
    · intro p hp
      rw [hm]
      by_cases he : p = i
      · subst p
        rw [Function.update_self]
        exact field_congr L m x.mem (fun a ha => hx.2.2 a (.inl (ha.trans_le hsep))) _
      · rw [Function.update_of_ne (by omega)]
        exact hx.2.1 p (by omega)
    · intro a ha
      rw [hm, Function.update_of_ne (by rcases ha with h | h <;> omega)]
      exact hx.2.2 a (ha.imp_right fun h => by omega)
  have hinit : P ((initial L m).regs index) (initial L m) :=
    ⟨initial_config L m, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  obtain ⟨y, hy, h, _⟩ := ExecWithin.loop_count (index := index) (limit := stop)
    (N := L.cells) P (fun _ h => h.1.stop_eq) hstep (Nat.zero_le _) hinit
  refine ⟨y, hy.mono ?_, h.2.1, h.2.2⟩
  change (L.cells - 0) * (11 + 2) + 2 ≤ 13 * L.cells + 2
  omega

/-- Every processor and bit slot is written at its literal flat address. -/
theorem code_rows (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hw : 0 < L.width) (h2 : Fits w 2)
    (hsep : L.source + L.prefixLen ≤ L.target) (hfit : Fits w (L.target + L.cells)) :
    ∃ y, ExecWithin w code (initial L m) y (13 * L.cells + 2) ∧
      (∀ (p : Fin L.count) (j : Fin L.width),
        y.mem (L.target + p.val * L.width + j.val) = L.field m j.val) ∧
      ∀ a, a < L.target ∨ L.target + L.cells ≤ a → y.mem a = m a := by
  obtain ⟨y, hy, hslots, hframe⟩ := code_exec w L m hw h2 hsep hfit
  refine ⟨y, hy, ?_, hframe⟩
  intro p j
  have hl := Nat.mul_le_mul_right L.width (Nat.succ_le_of_lt p.isLt)
  rw [Nat.succ_mul] at hl
  have hp : p.val * L.width + j.val < L.cells := by
    have hj := j.isLt
    unfold Layout.cells
    omega
  have hm : (p.val * L.width + j.val) % L.width = j.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
  rw [Nat.add_assoc, hslots _ hp, hm]

end Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline
