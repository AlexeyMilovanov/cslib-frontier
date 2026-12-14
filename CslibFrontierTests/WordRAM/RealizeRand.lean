/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Tactic.RealizeRand

set_option linter.privateModule false
/-! ## WordRAMRealizePort -/

section WordRAMRealizePortSection

/-! Randomized realization of staged arguments and named projections. -/


namespace CslibFrontierTests.WordRAMRealizePort

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Staged call arguments (R15) -/

/-- A client of large definitional height: each level calls the previous one three times. -/
def deep0 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← pure (x.1 + 1)
  let b ← pure (a + x.2)
  pure (a + b)

/-- The next level. -/
def deep1 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep0 x
  let b ← deep0 (a, x.1)
  deep0 (b, a)

/-- The next level. -/
def deep2 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep1 x
  let b ← deep1 (a, x.1)
  deep1 (b, a)

/-- The next level. -/
def deep3 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep2 x
  let b ← deep2 (a, x.1)
  deep2 (b, a)

/-- The next level. -/
def deep4 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep3 x
  let b ← deep3 (a, x.1)
  deep3 (b, a)

/-- The next level. -/
def deep5 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep4 x
  let b ← deep4 (a, x.1)
  deep4 (b, a)

/-- A callee by pattern matching that computes addresses and calls `deep5`, as the sampler's
arena client does. -/
def arena : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (m, n, r) => do
    let keys ← pure (7 + 2 * (m * m))
    let live ← pure (keys + r)
    let scratch ← pure (live + m * (n + 1))
    let x ← deep5 (scratch, live)
    deep5 (x, keys)

/-- A staged call skips an earlier certificate with the wrong output encoding. -/
example (other : ℕ ↪ (Fin 2 → ℕ))
    (hOther : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      other (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0))
    (h : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
        let lw ← (pure (d.1 + d.2, d.1) : ProbOracleComp Memory.Op.Result (ℕ × ℕ))
        OracleComp.liftRight (arena (d.1, lw.1, 8 * d.2 + 1)))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0)
      (fun _ _ => 0) := by
  realize [hOther, h]

/-- A method argument with an explicit one-word encoding. -/
structure Address where
  /-- The address to pass to the method. -/
  value : ℕ

/-- Store the address in the sole input word. -/
def addressEncoding : Address ↪ (Fin 1 → ℕ) :=
  ⟨fun a _ => a.value, fun {a b} h => by
    cases a
    cases b
    exact congrArg Address.mk (congrFun h 0)⟩

/-- A staged call uses the method's embedding even without a `WordEncoding` instance. -/
example (method : Address → ProbOracleComp Memory.Op.Result ℕ)
    (hm : RealizesRand .exact method addressEncoding WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact (fun n : ℕ => method ⟨n + 1⟩) WordEncoding.encode WordEncoding.encode
      (fun w n _ => Fits w (n + 1)) (fun _ _ => 0) (fun _ _ => 1) := by
  realize [hm]

/-! ## Equal-printing atoms in time goals (R13) -/

/-- A client by pattern matching: unfolding its `match` yields raw projections `d.2.1`. -/
def callPair (c : ℕ × ℕ → Memory.Prog ℕ) : ℕ × ℕ × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (_, a, b) => OracleComp.liftRight (c (a, b))

/-- The time goal states the callee's cost with named projections (`realize.namedProjections`),
as the instantiated cost lemma does, so that `omega` sees one atom. With the raw projections
of the unfolded `match`, the two terms print alike but are different atoms. -/
example (c : ℕ × ℕ → Memory.Prog ℕ)
    (hc : Realizes .exact c WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0))
    (hcost : ∀ a b s, memoryCost (c (a, b)) s ≤ a + b) :
    RealizesRand .exact (callPair c) WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun d _ => d.2.1 + d.2.2 + 1) (fun _ _ => 0) := by
  realize [hc]
  have := hcost d.2.1 d.2.2 s
  omega

end CslibFrontierTests.WordRAMRealizePort

end WordRAMRealizePortSection

/-! ## WordRAMRealizeRand -/

section WordRAMRealizeRandSection

/-! `realize` on memory clients with private coins. -/


namespace CslibFrontierTests.WordRAMRealizeRand

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- A coin over a live word. -/
example : RealizesRand .exact (fun n : ℕ => coinWord n) WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1) := by
  realize

/-- A coin, then a read at a computed address: the continuation is needed at every `i ≤ n`. -/
example : RealizesRand .exact
    (fun d : ℕ × ℕ => do
      let i ← coinWord d.2
      OracleComp.liftRight (Memory.read (d.1 + i)))
    WordEncoding.encode WordEncoding.encode
    (fun _ d s => d.1 + d.2 < s.frontier) (fun _ _ => 1) (fun _ _ => 1) := by
  realize with history
  · have _ := history
    intro i hi
    exact hmem.fits_of_lt_frontier (by omega)
  · simp

end CslibFrontierTests.WordRAMRealizeRand

end WordRAMRealizeRandSection

/-! ## WordRAMRealizeRandCalls -/

section WordRAMRealizeRandCallsSection

/-! Randomized realization for wide structure environments. -/


namespace CslibFrontierTests.WordRAMRealizeRandCalls

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## A wide structure environment -/

/-- Seventeen words. -/
structure Wide where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ
  a14 : ℕ
  a15 : ℕ
  a16 : ℕ

/-- One word per field. -/
private word_enc_structure encWide : Wide where
  a0 : wordWords, a1 : wordWords, a2 : wordWords, a3 : wordWords, a4 : wordWords,
  a5 : wordWords, a6 : wordWords, a7 : wordWords, a8 : wordWords, a9 : wordWords,
  a10 : wordWords, a11 : wordWords, a12 : wordWords, a13 : wordWords, a14 : wordWords,
  a15 : wordWords, a16 : wordWords

instance : WordEncoding Wide := ⟨17, encWide⟩

/-- A coin over a word, added to another. -/
def callee (x : (ℕ × ℕ × ℕ) × ℕ) : ProbOracleComp Memory.Op.Result ℕ := do
  let c ← coinWord x.2
  pure (x.1.1 + c)

/-- Two calls on words of a 17-word structure environment and live words. -/
def wideStep : (Wide × ℕ × ℕ) × (ℕ × ℕ) → ProbOracleComp Memory.Op.Result ℕ
  | ((e, j, p), (r, _)) => do
    let c' ← callee ((e.a3, j, e.a16), e.a12 + p)
    callee ((e.a7, r, e.a9), c')

/-- `realize` locates the words of a wide environment by its pair structure (R4). -/
example (h : RealizesRand .exact callee WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact wideStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => Fits w (x.1.1.a12 + x.1.2.2)) (fun _ _ => 0) (fun _ _ => 2) := by
  set_option realize.namedProjections false in realize [h]

/-- A method taking a whole 17-word structure, three words and two constants. -/
def wideTail (x : Wide × ℕ × ℕ × ℕ × ℕ × ℕ) : ProbOracleComp Memory.Op.Result ℕ := do
  let c ← coinWord x.2.1
  pure (x.1.a5 + c + x.2.2.2.2.1)

/-- R8: a call passing the whole structure `d.1` and the environment's words, with constants,
is wired by the structure's field tuple. -/
example (h : RealizesRand .exact wideTail WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact (fun d : Wide × ℕ × ℕ × ℕ => wideTail (d.1, d.2.1, d.2.2.1, d.2.2.2, 0, 0))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0)
      (fun _ _ => 1) := by
  realize [h]

/-- Extended-basis `RealizesRand`: a local `Basis.exact.Simulates B` witness lifts both a local
`RealizesRand .exact` helper certificate and deterministic `liftRight` allocation/arithmetic. -/
example (B : Basis) (φ : Basis.exact.Simulates B)
    (helper : ℕ → ProbOracleComp Memory.Op.Result ℕ)
    (hHelper : RealizesRand .exact helper WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand B (fun n : ℕ => do
      let _ ← OracleComp.liftRight (Memory.alloc n)
      let c ← coinWord n
      helper (c + 1))
      WordEncoding.encode WordEncoding.encode
      (fun w n _ => Fits w (n + 1)) (fun n _ => n + 1) (fun _ _ => 2) := by
  realize
  intro _ _ _ i hi
  exact h.of_le (Nat.add_le_add_right hi 1)

end CslibFrontierTests.WordRAMRealizeRandCalls

end WordRAMRealizeRandCallsSection
