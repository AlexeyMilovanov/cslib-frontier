/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.While

/-!
# Glue and counted-loop realization over simulating bases

Lifts register-word glue and runtime-bounded `iterate` realization rules from `Basis.exact` and
`Basis.standard` to any target basis `B` equipped with a defined-evaluation simulation
`Basis.Simulates`.

Scalar `GlueComputable` certificates transfer directly by `Code.mapSimulates`, and binary
arithmetic/bitwise closure over `B` composes existing `B`-basis operand certificates with the
simulated `StandardOp.bin` instruction via `GlueComputes.binary`, so expressions mixing custom
`B`-basis scalar intrinsics with ordinary word arithmetic are certified without leaving `B`.

Counted loops (`iterate`) are derived from the already basis-polymorphic `boundedWhile` rules by
staging a constant zero register, running the `B`-basis body followed by an exact-basis counter
decrement lifted along `φ : Basis.exact.Simulates B`, and projecting out the final loop state.
This covers both `Realizes` and `RealizesBounded` through one shared derivation over
`Realizes.With`.

All results are original infrastructure over the existing Word-RAM simulation and realization
interfaces.

## Main results

* `Cslib.WordRAM.GlueComputable.mapSimulates`: transport a scalar glue certificate along a
  `Basis.Simulates` witness.
* `Cslib.WordRAM.GlueComputable.bin_exact_of_simulates`,
  `Cslib.WordRAM.GlueComputable.bin_standard_of_simulates`: binary operation closure on any basis
  simulating `Basis.exact` (retaining explicit definedness) or `Basis.standard` (total semantics).
* `Cslib.WordRAM.Realization.Realizes.iterateRuntime_of_simulates`,
  `Cslib.WordRAM.Realization.Realizes.iterate₀_of_simulates`: graded and query-paid `iterate`
  realization over any basis simulating `Basis.exact`.
* `Cslib.WordRAM.Realization.RealizesBounded.iterateRuntime_of_simulates`,
  `Cslib.WordRAM.Realization.RealizesBounded.iterate₀_of_simulates`: frontier-bounded counterparts.
-/

public section

namespace Cslib.WordRAM

private theorem isGlue_mapSimulates {B B' : Basis} {r : ℕ} (φ : B.Simulates B')
    {c : Code B r} (h : c.IsGlue) : (c.mapSimulates φ).IsGlue := by
  induction c using Code.induct with
  | skip => trivial
  | op o =>
    cases o with
    | const _ _ | copy _ _ => trivial
    | alu f _ _ => exact fun hr => h (φ.readsWidth_of_map f hr)
    | load _ _ | store _ _ => exact h.elim
  | seq _ _ iha ihb | branch _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | loop _ _ _ | loopUntil _ _ _ | rand _ _ => exact h.elim

namespace GlueComputable

variable {B B' : Basis} {k : ℕ} {P : (Fin k → ℕ) → Prop} {f g bound : (Fin k → ℕ) → ℕ}

/-- Transport a scalar register-glue certificate along a defined-evaluation basis simulation,
preserving its domain and value envelope. -/
theorem mapSimulates (h : GlueComputable B f P bound) (φ : B.Simulates B') :
    GlueComputable B' f P bound := by
  obtain ⟨t, hb, n, emit, he⟩ := h
  refine ⟨t, hb, n, fun src tmp => (emit src tmp).mapSimulates φ, fun src tmp hi hd => ?_⟩
  obtain ⟨hg, hrun⟩ := he src tmp hi hd
  exact ⟨isGlue_mapSimulates φ hg, fun w x hx hw =>
    (hrun w x hx hw).imp fun _ ⟨hy, hrest⟩ => ⟨hy.mapSimulates φ, hrest⟩⟩

/-- Apply an exact-basis binary operation to two `B`-basis glue computations whenever `B`
simulates `Basis.exact`, keeping the operation's definedness premise explicit. -/
theorem bin_exact_of_simulates (φ : Basis.exact.Simulates B)
    (hf : GlueComputable B f P bound) (hg : GlueComputable B g P bound) (op : BinOp)
    (hv : ∀ v, P v → op.evalExact (f v) (g v) = some (op.eval (f v) (g v)))
    (hb : ∀ v, P v → op.eval (f v) (g v) ≤ bound v) :
    GlueComputable B (fun v => op.eval (f v) (g v)) P bound := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact (hf.binary hg (φ.map (.bin op)) (Fin.cast (φ.arity_map (.bin op)))
    (fun hr => StandardOp.noConfusion (φ.readsWidth_of_map (.bin op) hr))
    (fun v hp w => φ.eval_some w (.bin op) ![f v, g v] (hv v hp)) hb).computable

/-- Apply a standard-basis binary operation to two `B`-basis glue computations whenever `B`
simulates `Basis.standard`, using the standard basis's total natural-number semantics. -/
theorem bin_standard_of_simulates (φ : Basis.standard.Simulates B)
    (hf : GlueComputable B f P bound) (hg : GlueComputable B g P bound) (op : BinOp)
    (hb : ∀ v, P v → op.eval (f v) (g v) ≤ bound v) :
    GlueComputable B (fun v => op.eval (f v) (g v)) P bound := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact (hf.binary hg (φ.map (.bin op)) (Fin.cast (φ.arity_map (.bin op)))
    (fun hr => StandardOp.noConfusion (φ.readsWidth_of_map (.bin op) hr))
    (fun v _ w => φ.eval_some w (.bin op) ![f v, g v] rfl) hb).computable

end GlueComputable

namespace Realization

open Cslib.DataStructure

section CountedLoop

variable {B : Basis} {δ σ : Type} {k l : ℕ}

private abbrev oneWord : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private theorem appendWords_left {α β : Type} {m n : ℕ} (e₁ : α ↪ (Fin m → ℕ))
    (e₂ : β ↪ (Fin n → ℕ)) (a : α) (b : β) (i : Fin m) :
    appendWords e₁ e₂ (a, b) (Fin.castAdd n i) = e₁ a i := by
  simp only [appendWords, Function.Embedding.trans_apply, Function.Embedding.coe_prodMap,
    Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left]

private theorem appendWords_right {α β : Type} {m n : ℕ} (e₁ : α ↪ (Fin m → ℕ))
    (e₂ : β ↪ (Fin n → ℕ)) (a : α) (b : β) (j : Fin n) :
    appendWords e₁ e₂ (a, b) (Fin.natAdd m j) = e₂ b j := by
  simp only [appendWords, Function.Embedding.trans_apply, Function.Embedding.coe_prodMap,
    Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right]

private theorem freeM_pure_bind {α β : Type} (a : α) (f : α → Memory.Prog β) :
    PFunctor.FreeM.bind (pure a : Memory.Prog α) f = f a := by
  simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]

private def countStep (body : δ × σ → Memory.Prog σ) :
    (δ × ℕ) × (σ × ℕ) → Memory.Prog (σ × ℕ)
  | ((d, _), (a, c)) => (body (d, a)).bind fun a' => pure (a', c - 1)

private def countCond (k l : ℕ) : Cond ((k + 1) + (l + 1)) :=
  .lt (Fin.castAdd (l + 1) (Fin.natAdd k 0)) (Fin.natAdd (k + 1) (Fin.natAdd l 0))

private theorem countCond_iff (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    (d : δ) (z : ℕ) (a : σ) (c : ℕ) :
    test (countCond k l)
      (appendWords (appendWords input oneWord) (appendWords output oneWord) ((d, z), (a, c))) ↔
      z < c := by
  simp only [test, countCond, Cond.Holds, appendWords, Function.Embedding.trans_apply,
    Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
    Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, oneWord, Equiv.funUnique_symm_apply,
    uniqueElim_const]

private theorem boundedWhile_countStep_eq {G : δ × ℕ → σ × ℕ → Prop}
    [∀ e st, Decidable (G e st)] (body : δ × σ → Memory.Prog σ) (d : δ)
    (hG : ∀ a c, G (d, 0) (a, c) ↔ 0 < c) (n : ℕ) (a : σ) :
    (boundedWhile G (countStep body) (d, 0) n (a, n)).bind (fun (r, _) => pure r) =
      iterate body d n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hg : G (d, 0) (a, n + 1) := (hG a (n + 1)).mpr (Nat.succ_pos n)
    simp only [boundedWhile, hg, ↓reduceIte, countStep, Nat.add_sub_cancel, iterate,
      PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
    exact congrArg (Bind.bind (body (d, a))) (funext ih)

private theorem whileSafe_countStep {G : δ × ℕ → σ × ℕ → Prop}
    [∀ e st, Decidable (G e st)] (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → δ × σ → Memory.State → Prop) (w : ℕ) (d : δ)
    (hG : ∀ a c, G (d, 0) (a, c) ↔ 0 < c) (n : ℕ) (a : σ) (s : Memory.State)
    (hs : iterationSafe body safe w d n a s) :
    whileSafe G (countStep body) (fun w ((d, _), (a, c)) s => safe w (d, a) s ∧ 1 ≤ c)
      w (d, 0) n (a, n) s := by
  induction n generalizing a s with
  | zero => exact fun hg => Nat.lt_irrefl 0 ((hG a 0).mp hg)
  | succ n ih =>
    have hg : G (d, 0) (a, n + 1) := (hG a (n + 1)).mpr (Nat.succ_pos n)
    simp only [whileSafe, hg, ↓reduceIte, countStep, Nat.add_sub_cancel,
      PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact ⟨⟨hs.1, Nat.succ_pos n⟩, ih _ _ hs.2⟩

private theorem whileWork_countStep {G : δ × ℕ → σ × ℕ → Prop}
    [∀ e st, Decidable (G e st)] (body : δ × σ → Memory.Prog σ)
    (work : δ × σ → Memory.State → ℕ) (d : δ)
    (hG : ∀ a c, G (d, 0) (a, c) ↔ 0 < c) (n : ℕ) (a : σ) (s : Memory.State) :
    whileWork G (countStep body) (fun ((d, _), (a, _)) s => work (d, a) s)
      (d, 0) n (a, n) s = iterationWork body work d n a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    have hg : G (d, 0) (a, n + 1) := (hG a (n + 1)).mpr (Nat.succ_pos n)
    simp only [whileWork, hg, ↓reduceIte, countStep, Nat.add_sub_cancel, iterationWork,
      PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure, ih]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]

private theorem realizesBounded_countDec (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ)) :
    RealizesBounded .exact
      (fun (((_, _), (_, c)), a') => pure (a', c - 1) :
        ((δ × ℕ) × (σ × ℕ)) × σ → Memory.Prog (σ × ℕ))
      (appendWords (appendWords (appendWords input oneWord) (appendWords output oneWord)) output)
      (appendWords output oneWord)
      (fun _ (((_, _), (_, c)), _) _ => 1 ≤ c) (fun _ _ => 0) := by
  let ePair := appendWords (appendWords input oneWord) (appendWords output oneWord)
  let ixC : Fin (((k + 1) + (l + 1)) + l) :=
    Fin.castAdd l (Fin.natAdd (k + 1) (Fin.natAdd l 0))
  have hle : ∀ (v : Fin (((k + 1) + (l + 1)) + l) → ℕ) i, v i ≤ Finset.univ.sup v :=
    fun _ i => Finset.le_sup (Finset.mem_univ i)
  refine (RealizesBounded.pure₀ (B := .exact) (appendWords ePair output)
    (appendWords output oneWord)
    (fun (((_, _), (_, c)), a') => (a', c - 1))
    (Fin.addCases (fun i v => v (Fin.natAdd ((k + 1) + (l + 1)) i)) (fun _ v => v ixC - 1))
    (P := fun v => 1 ≤ v ixC) (bound := fun v => Finset.univ.sup v) (fun _ _ => True)
    (fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => Fin.addCases
      (fun i => by
        simp only [Fin.addCases_left, appendWords, Function.Embedding.trans_apply,
          Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
          Equiv.coe_fn_mk, Fin.append_left, Fin.append_right])
      (fun j => by
        simp only [Fin.addCases_right, ixC, ePair, appendWords, Function.Embedding.trans_apply,
          Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
          Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, oneWord,
          Equiv.funUnique_symm_apply, uniqueElim_const]))
    (Fin.addCases
      (fun i => by
        simpa only [Fin.addCases_left] using GlueComputable.proj _ fun v _ => hle v _)
      (fun _ => by
        simpa only [Fin.addCases_right] using
          GlueComputable.sub (GlueComputable.proj ixC fun v _ => hle v ixC)
            (GlueComputable.const 1 fun v hv => hv.trans (hle v ixC))
            (fun _ hv => hv) (fun v _ => (Nat.sub_le _ _).trans (hle v ixC))))
    (fun w _ hw _ _ => (Finset.sup_lt_iff (Nat.two_pow_pos w)).mpr fun j _ => hw j)).consequence
    (fun _ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ _ _ _ hc => ⟨by
      simpa only [ixC, ePair, appendWords, Function.Embedding.trans_apply,
        Function.Embedding.coe_prodMap, Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv,
        Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, oneWord,
        Equiv.funUnique_symm_apply, uniqueElim_const] using hc, trivial⟩)
    (fun _ _ => le_rfl)

private theorem realizesBounded_pureZero {ε : Type} {m : ℕ} (enc : ε ↪ (Fin m → ℕ)) :
    RealizesBounded B (fun _ : ε => pure (0 : ℕ)) enc oneWord
      (fun _ _ _ => True) (fun _ _ => 0) :=
  (RealizesBounded.pure₀ enc oneWord (fun _ => 0) (fun _ _ => 0)
    (P := fun _ => True) (bound := fun _ => 0) (fun _ _ => True)
    (fun _ _ => rfl) (fun _ => GlueComputable.const 0 fun _ _ => le_rfl)
    (fun w _ _ _ _ => fits_zero w)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

private theorem realizesBounded_projState {ε : Type} {m : ℕ} (enc : ε ↪ (Fin m → ℕ))
    (output : σ ↪ (Fin l → ℕ)) :
    RealizesBounded B (fun (_, (a, _)) => pure a : ε × (σ × ℕ) → Memory.Prog σ)
      (appendWords enc (appendWords output oneWord)) output
      (fun _ _ _ => True) (fun _ _ => 0) :=
  (RealizesBounded.pure₀ (appendWords enc (appendWords output oneWord)) output
    (fun (_, (a, _)) => a) (fun i v => v (Fin.natAdd m (Fin.castAdd 1 i)))
    (P := fun _ => True) (bound := fun v => Finset.univ.sup v) (fun _ _ => True)
    (fun ⟨_, ⟨_, _⟩⟩ i => by
      simp only [appendWords, Function.Embedding.trans_apply, Function.Embedding.coe_prodMap,
        Prod.map_apply, Equiv.coe_toEmbedding, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left,
        Fin.append_right])
    (fun _ => GlueComputable.proj _ fun _ _ => Finset.le_sup (Finset.mem_univ _))
    (fun w _ hw _ _ => (Finset.sup_lt_iff (Nat.two_pow_pos w)).mpr fun j _ => hw j)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

private theorem iterateRuntime_with
    {exec : ∀ {r : ℕ}, ℕ → Fin r → Code B r → Data r → Data r → ℕ → Prop}
    (hmono : ∀ {r w : ℕ} {frontier : Fin r} {c : Code B r} {x y : Data r} {T₁ T₂ : ℕ},
      T₁ ≤ T₂ → exec w frontier c x y T₁ → exec w frontier c x y T₂)
    (hofB : ∀ {ε α : Type} {m n : ℕ} {p : ε → Memory.Prog α}
      {e₁ : ε ↪ (Fin m → ℕ)} {e₂ : α ↪ (Fin n → ℕ)}
      {sf : ℕ → ε → Memory.State → Prop} {wk : ε → Memory.State → ℕ},
      RealizesBounded B p e₁ e₂ sf wk → Realizes.With B exec p e₁ e₂ sf wk)
    (hbind : ∀ {ε α β : Type} {m n q : ℕ} {p : ε → Memory.Prog α} {f : ε × α → Memory.Prog β}
      {e₁ : ε ↪ (Fin m → ℕ)} {e₂ : α ↪ (Fin n → ℕ)} {e₃ : β ↪ (Fin q → ℕ)}
      {sP : ℕ → ε → Memory.State → Prop} {sQ : ℕ → ε × α → Memory.State → Prop}
      {wP : ε → Memory.State → ℕ} {wQ : ε × α → Memory.State → ℕ},
      Realizes.With B exec p e₁ e₂ sP wP →
      Realizes.With B exec f (appendWords e₁ e₂) e₃ sQ wQ →
      Realizes.With B exec (fun d => (p d).bind fun a => f (d, a)) e₁ e₃
        (fun w d s => sP w d s ∧
          sQ w (d, (Memory.spec 0).clientResult s (p d)) ((Memory.spec 0).clientState s (p d)))
        (fun d s => wP d s +
          wQ (d, (Memory.spec 0).clientResult s (p d)) ((Memory.spec 0).clientState s (p d)) + 1))
    (hwhile : ∀ {ε τ : Type} {m n : ℕ} (e₁ : ε ↪ (Fin m → ℕ)) (e₂ : τ ↪ (Fin n → ℕ))
      (cond : Cond (m + n)) (cutoff : ε × τ → ℕ) {step : ε × τ → Memory.Prog τ}
      {sf : ℕ → ε × τ → Memory.State → Prop} {wk : ε × τ → Memory.State → ℕ},
      Realizes.With B exec step (appendWords e₁ e₂) e₂ sf wk →
      Realizes.With B exec (fun (d, a) => boundedWhile
          (fun d a => test cond (appendWords e₁ e₂ (d, a))) step d (cutoff (d, a)) a)
        (appendWords e₁ e₂) e₂
        (fun w (d, a) s => whileSafe
          (fun d a => test cond (appendWords e₁ e₂ (d, a))) step sf w d (cutoff (d, a)) a s)
        (fun (d, a) s => whileWork
          (fun d a => test cond (appendWords e₁ e₂ (d, a))) step wk d (cutoff (d, a)) a s))
    (φ : Basis.exact.Simulates B) (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {work : δ × σ → Memory.State → ℕ}
    (h : Realizes.With B exec body (appendWords input output) output safe work) :
    Realizes.With B exec (fun ((d, a), fuel) => iterate body d fuel a)
      (appendWords (appendWords input output) oneWord) output
      (fun w ((d, a), fuel) s => iterationSafe body safe w d fuel a s)
      (fun ((d, a), fuel) s => iterationWork body work d fuel a s) := by
  let eEnv := appendWords input oneWord
  let eSt := appendWords output oneWord
  let ePair := appendWords eEnv eSt
  let eIn := appendWords (appendWords input output) oneWord
  let eWithZero := appendWords eIn oneWord
  have hBody := h.reindex (fun ((d, _), (a, _)) => (d, a)) ePair
    (Fin.addCases (fun i => Fin.castAdd (l + 1) (Fin.castAdd 1 i))
      (fun j => Fin.natAdd (k + 1) (Fin.castAdd 1 j)))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ i => by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
        simp only [ePair, eEnv, eSt, Fin.addCases_left, Fin.addCases_right,
          appendWords_left, appendWords_right])
  have hDec := hofB ((realizesBounded_countDec input output).mapSimulates φ)
  have hStep : Realizes.With B exec (countStep body) ePair eSt
      (fun w ((d, _), (a, c)) s => safe w (d, a) s ∧ 1 ≤ c)
      (fun ((d, _), (a, _)) s => work (d, a) s) :=
    (((hbind hBody hDec).congr fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl).consequence hmono
      (fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ _ _ hs => hs) (fun _ _ => le_rfl)).mono_mul hmono 1
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => by
        dsimp only
        omega
  have hWhile := hwhile eEnv eSt (countCond k l) (fun (_, (_, c)) => c) hStep
  have hLoop := hWhile.reindex (fun (((d, a), fuel), z) => ((d, z), (a, fuel))) eWithZero
    (Fin.addCases
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd l i)))
        (fun j => Fin.natAdd (k + l + 1) j))
      (Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd k i)))
        (fun j => Fin.castAdd 1 (Fin.natAdd (k + l) j))))
    (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ i => by
      refine Fin.addCases (Fin.addCases (fun _ => ?_) (fun _ => ?_))
        (Fin.addCases (fun _ => ?_) (fun _ => ?_)) i <;>
        simp only [eEnv, eSt, eWithZero, eIn, Fin.addCases_left, Fin.addCases_right,
          appendWords_left, appendWords_right])
  have hAll := hbind (hofB (realizesBounded_pureZero eIn))
    (hbind hLoop (hofB (realizesBounded_projState eWithZero output)))
  have hG (d : δ) (a : σ) (c : ℕ) := countCond_iff input output d 0 a c
  refine ((hAll.congr (p' := fun ((d, a), fuel) => iterate body d fuel a)
      fun ⟨⟨d, a⟩, fuel⟩ => ?heq).consequence hmono
    (fun w ⟨⟨d, a⟩, fuel⟩ s _ _ hs => ⟨trivial, ?hsafe, trivial⟩)
    (fun _ _ => le_rfl)).mono_mul hmono 2 fun ⟨⟨d, a⟩, fuel⟩ s => ?hwork
  case heq =>
    refine (freeM_pure_bind (0 : ℕ) _).trans (Eq.trans ?_ (boundedWhile_countStep_eq
      (G := fun e st => test (countCond k l) (appendWords eEnv eSt (e, st))) body d (hG d) fuel a))
    dsimp only
  case hsafe =>
    dsimp only
    rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
    exact whileSafe_countStep
      (G := fun e st => test (countCond k l) (appendWords eEnv eSt (e, st)))
      body safe w d (hG d) fuel a s hs
  case hwork =>
    dsimp only
    rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
    refine Nat.le_trans (Nat.le_of_eq (congrArg (fun t : ℕ => 0 + (t + 0 + 1) + 1)
      (whileWork_countStep (G := fun e st => test (countCond k l) (appendWords eEnv eSt (e, st)))
        body work d (hG d) fuel a s))) ?_
    omega

end CountedLoop

namespace Realizes

variable {B : Basis} {δ σ : Type} {k l : ℕ}

/-- Realize a runtime-bounded `iterate` loop over any basis simulating `Basis.exact`, retaining
`iterationSafe` and `iterationWork`. -/
theorem iterateRuntime_of_simulates (φ : Basis.exact.Simulates B)
    (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → (δ × σ) → Memory.State → Prop}
    {work : (δ × σ) → Memory.State → ℕ}
    (h : Realizes B body (appendWords input output) output safe work) :
    Realizes B (fun ((d, a), fuel) => iterate body d fuel a)
      (((appendWords input output).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => iterationSafe body safe w d fuel a s)
      (fun ((d, a), fuel) s => iterationWork body work d fuel a s) :=
  iterateRuntime_with (fun hT h => h.mono hT) RealizesBounded.toRealizes
    Realizes.bind Realizes.whileBounded φ input output h

/-- Absorbed runtime-bounded `iterate` rule over any basis simulating `Basis.exact` when every
body execution issues at least one memory query. -/
theorem iterate₀_of_simulates (φ : Basis.exact.Simulates B)
    (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → (δ × σ) → Memory.State → Prop}
    (h : Realizes B body ((input.prodMap output).trans (Fin.appendEquiv k l).toEmbedding)
      output safe (fun _ _ => 0))
    (hquery : ∀ x s, 1 ≤ memoryCost (body x) s) :
    Realizes B (fun ((d, a), fuel) => iterate body d fuel a)
      ((((input.prodMap output).trans (Fin.appendEquiv k l).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => iterationSafe body safe w d fuel a s) (fun _ _ => 0) :=
  (iterateRuntime_of_simulates φ input output h).mono_mul 1 fun ((d, a), fuel) s => by
    have := iterationWork_zero_le body hquery d fuel a s
    dsimp only
    omega

end Realizes

namespace RealizesBounded

variable {B : Basis} {δ σ : Type} {k l : ℕ}

/-- Frontier-bounded realization of a runtime-bounded `iterate` loop over any basis simulating
`Basis.exact`, retaining `iterationSafe` and `iterationWork`. -/
theorem iterateRuntime_of_simulates (φ : Basis.exact.Simulates B)
    (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → (δ × σ) → Memory.State → Prop}
    {work : (δ × σ) → Memory.State → ℕ}
    (h : RealizesBounded B body (appendWords input output) output safe work) :
    RealizesBounded B (fun ((d, a), fuel) => iterate body d fuel a)
      (((appendWords input output).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => iterationSafe body safe w d fuel a s)
      (fun ((d, a), fuel) s => iterationWork body work d fuel a s) :=
  iterateRuntime_with (fun hT h => h.mono hT) id
    RealizesBounded.bind RealizesBounded.whileBounded φ input output h

/-- Absorbed frontier-bounded `iterate` rule over any basis simulating `Basis.exact` when every
body execution issues at least one memory query. -/
theorem iterate₀_of_simulates (φ : Basis.exact.Simulates B)
    (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → (δ × σ) → Memory.State → Prop}
    (h : RealizesBounded B body
      ((input.prodMap output).trans (Fin.appendEquiv k l).toEmbedding)
      output safe (fun _ _ => 0))
    (hquery : ∀ x s, 1 ≤ memoryCost (body x) s) :
    RealizesBounded B (fun ((d, a), fuel) => iterate body d fuel a)
      ((((input.prodMap output).trans (Fin.appendEquiv k l).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => iterationSafe body safe w d fuel a s) (fun _ _ => 0) :=
  (iterateRuntime_of_simulates φ input output h).mono_mul 1 fun ((d, a), fuel) s => by
    have := iterationWork_zero_le body hquery d fuel a s
    dsimp only
    omega

end RealizesBounded

end Realization

end Cslib.WordRAM
