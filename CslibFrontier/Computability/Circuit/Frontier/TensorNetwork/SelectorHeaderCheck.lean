/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.ArrayCompare
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Native agreement test for the six-party map headers

The check compares the actual selector tape of each incident
supply edge to its party's anchor tape. The largest degree of the motif is four,
so three vector comparisons suffice. Unused comparisons read the anchor twice.
The tape stays unchanged and the verdict is one exactly when the headers agree.

## Main results

* `exec` verifies the test for arbitrary word arrays.
* `exec_selectors` identifies the verdict with agreement of the packed selector headers.

Two multiplications combine the three verdicts in the first bank, keeping the entire
test within 24 registers.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeHeader

open Cslib.WordRAM

/-- Three entries cover the non-anchor edges at a party, padding by the anchor. -/
@[expose] def probes : (v : Party) → Fin 3 → Incident v
  | .a => ![⟨.am, Or.inl rfl⟩, anchor .a, anchor .a]
  | .b => ![⟨.bn, Or.inl rfl⟩, anchor .b, anchor .b]
  | .c => ![⟨.bc, Or.inr rfl⟩, ⟨.cm, Or.inl rfl⟩, ⟨.cn, Or.inl rfl⟩]
  | .d => ![⟨.dm, Or.inl rfl⟩, anchor .d, anchor .d]
  | .m => ![⟨.cm, Or.inr rfl⟩, ⟨.dm, Or.inr rfl⟩, anchor .m]
  | .n => ![⟨.bn, Or.inr rfl⟩, ⟨.cn, Or.inr rfl⟩, anchor .n]

private theorem covers (v : Party) :
    ∀ e : Incident v, e = anchor v ∨ ∃ j, e = probes v j := by
  cases v <;> decide

/-- The three prescribed probe vectors detect agreement of all incident headers. -/
theorem agree_iff_probes {A : Type*} (v : Party) (header : Incident v → A) :
    HeadersAgree v header ↔ ∀ j, header (probes v j) = header (anchor v) := by
  refine ⟨fun h j => h _, fun h e => ?_⟩
  rcases covers v e with rfl | ⟨j, rfl⟩
  · rfl
  · exact h j

private abbrev bank (j : Fin 3) (i : Fin 8) : Fin 24 := finProdFinEquiv (j, i)

/-- The Boolean result is in the first comparison bank. -/
abbrev verdict : Fin 24 := finProdFinEquiv ((0 : Fin 3), ArrayCompare.verdict)

/-- Compare all three physical probe tapes and conjoin their Boolean verdicts. -/
def code : Code .exact 24 :=
  .seq (ArrayCompare.code.rename (bank 0)) <|
  .seq (ArrayCompare.code.rename (bank 1)) <|
  .seq (ArrayCompare.code.rename (bank 2)) <|
  .seq (.op (.exactBin .mul verdict verdict (bank 1 ArrayCompare.verdict)))
    (.op (.exactBin .mul verdict verdict (bank 2 ArrayCompare.verdict)))

/-- Three fixed comparison loops and two conjunction instructions suffice. -/
theorem code_size : code.size = 38 := by
  simp only [code, Program.Code.size, Code.size_rename, ArrayCompare.code_size]

/-- Put the probe and anchor addresses into the three comparator banks. -/
@[expose] def initial (v : Party) (base : Incident v → ℕ) (length : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨fun i =>
    let p := (finProdFinEquiv (m := 3) (n := 8)).symm i
    (ArrayCompare.initial (base (probes v p.1)) (base (anchor v)) length mem).regs p.2, mem⟩

private theorem initial_comap (v : Party) (base : Incident v → ℕ) (length : ℕ) (mem : ℕ → ℕ)
    (j : Fin 3) : (initial v base length mem).comap (bank j) =
      ArrayCompare.initial (base (probes v j)) (base (anchor v)) length mem := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, initial, bank, Equiv.symm_apply_apply]
  · rfl

private theorem different_banks {i j : Fin 3} (hne : i ≠ j) (a b : Fin 8) :
    bank i a ≠ bank j b :=
  fun he => hne (congrArg Prod.fst (finProdFinEquiv.injective he))

private theorem test {w : ℕ} (v : Party) (base : Incident v → ℕ) (length : ℕ)
    (j : Fin 3) (x : Data 24) (hFit : ∀ e, Fits w (base e + length))
    (hView : x.comap (bank j) =
      ArrayCompare.initial (base (probes v j)) (base (anchor v)) length x.mem) :
    ∃ y, ExecWithin w (ArrayCompare.code.rename (bank j)) x y (10 * length + 2) ∧
      y.mem = x.mem ∧
      y.regs (bank j ArrayCompare.verdict) ≤ 1 ∧
      (y.regs (bank j ArrayCompare.verdict) = 1 ↔
        ∀ i < length, x.mem (base (probes v j) + i) = x.mem (base (anchor v) + i)) ∧
      ∀ k, k ≠ j → y.comap (bank k) = x.comap (bank k) := by
  have hinj : (bank j).Injective := fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)
  have call := ArrayCompare.exec (w := w) (base (probes v j)) (base (anchor v)) length x.mem
    (hFit _) (hFit _)
  rw [← hView] at call
  obtain ⟨y, run, ⟨hm, bit, accept⟩, keep⟩ := ExecWithin.rename_post hinj call
  refine ⟨y, run, hm, bit, accept, fun k hk => ?_⟩
  exact Data.ext (funext fun i => keep _ (fun t => different_banks hk.symm t i)) hm

/-- Compare the three literal tape intervals in at most `30*length+8` ticks, preserving all cells.
The statement includes the empty-tape case. -/
theorem exec {w : ℕ} (v : Party) (base : Incident v → ℕ) (length : ℕ) (mem : ℕ → ℕ)
    (hFit : ∀ e, Fits w (base e + length)) (hOne : Fits w 1) :
    ∃ y, ExecWithin w code (initial v base length mem) y (30 * length + 8) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        HeadersAgree v (fun e => fun i : Fin length => mem (base e + i.val))) := by
  let x := initial v base length mem
  obtain ⟨x₀, h₀, hm₀, hv₀, he₀, hframe₀⟩ := test v base length 0 x hFit
    (initial_comap v base length mem 0)
  obtain ⟨x₁, h₁, hm₁, hv₁, he₁, hframe₁⟩ := test v base length 1 x₀ hFit (by
    rw [hframe₀ 1 (by decide), initial_comap, hm₀]
    rfl)
  obtain ⟨x₂, h₂, hm₂, hv₂, he₂, hframe₂⟩ := test v base length 2 x₁ hFit (by
    rw [hframe₁ 2 (by decide), hframe₀ 2 (by decide), initial_comap, hm₁, hm₀]
    rfl)
  have read {a b : Data 24} {j : Fin 3} (he : a.comap (bank j) = b.comap (bank j)) :
      a.regs (bank j ArrayCompare.verdict) = b.regs (bank j ArrayCompare.verdict) :=
    congrArg (fun y : Data 8 => y.regs ArrayCompare.verdict) he
  let a := x₂.regs verdict
  let b := x₂.regs (bank 1 ArrayCompare.verdict)
  let c := x₂.regs (bank 2 ArrayCompare.verdict)
  have ha : a = x₀.regs verdict :=
    (read (hframe₂ 0 (by decide))).trans (read (hframe₁ 0 (by decide)))
  have hb : b = x₁.regs (bank 1 ArrayCompare.verdict) := read (hframe₂ 1 (by decide))
  have abSmall : a * b ≤ 1 := Nat.mul_le_mul (ha.le.trans hv₀) (hb.le.trans hv₁)
  have abcSmall : a * b * c ≤ 1 := Nat.mul_le_mul abSmall hv₂
  let y := (x₂.set verdict (a * b)).set verdict (a * b * c)
  have join : ExecWithin w (.seq
      (.op (.exactBin .mul verdict verdict (bank 1 ArrayCompare.verdict)))
      (.op (.exactBin .mul verdict verdict (bank 2 ArrayCompare.verdict)))) x₂ y 2 := by
    apply WP.execWithin
    wram_exec [hOne.of_le abSmall, hOne.of_le abcSmall]
    rfl
  refine ⟨y, (h₀.seq (h₁.seq (h₂.seq join))).mono (by omega), hm₂.trans (hm₁.trans hm₀),
    by simpa only [y, Data.set_regs, Function.update_self] using abcSmall, ?_⟩
  have hBool : a * b * c = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
    grind [Nat.eq_one_of_mul_eq_one_left, Nat.eq_one_of_mul_eq_one_right]
  simp only [y, Data.set_regs, Function.update_self]
  rw [hBool, ha, hb, he₀, he₁, he₂, hm₁, hm₀, agree_iff_probes,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [funext_iff, Fin.forall_iff]
  rfl

/-- The check reads the selector copies in the actual packed bit order.
The first local admission predicate is exactly its native verdict. -/
theorem exec_selectors {w u s : ℕ} (v : Party) (base : Incident v → ℕ) (mem : ℕ → ℕ)
    (payload : Supply → ℕ) (x : (e : Incident v) → SelectorField u s (payload e.val))
    (hFit : ∀ e, Fits w (base e + u * s)) (hOne : Fits w 1)
    (hMem : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (base e + (finProdFinEquiv (i, j)).val) = ((x e).header i j).toNat) :
    ∃ y, ExecWithin w code (initial v base (u * s) mem) y (30 * (u * s) + 8) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ HeadersAgree v (fun e => (x e).header)) := by
  obtain ⟨y, hRun, hm, hs, hv⟩ := exec v base (u * s) mem hFit hOne
  refine ⟨y, hRun, hm, hs, hv.trans ?_⟩
  constructor
  · intro h e
    funext i j
    have he := congrFun (h e) (finProdFinEquiv (i, j))
    dsimp only at he
    rw [hMem, hMem] at he
    exact Bool.toNat_inj.mp he
  · intro h e
    funext a
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := u) (n := s)).surjective a
    dsimp only
    rw [hMem, hMem]
    exact congrArg (fun h : Fin u → BitString s => (h i j).toNat) (h e)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeHeader

end
