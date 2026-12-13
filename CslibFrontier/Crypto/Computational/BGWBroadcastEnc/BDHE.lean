/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Word-level Decision `ℓ`-BDHE assumption for Boneh–Gentry–Waters broadcast encryption

Definitions and interface lemmas only: punctured `G₀` generator power tables (`bdheG₁Powers`) and
the novel word-level asymmetric Decision `ℓ`-Bilinear Diffie–Hellman Exponent (`DecisionBDHEHard`)
assumption over a `PairingGroupFamily`. Unpunctured generator power tables
`PrimeOrderGroupFamily.powerTable` live in
`CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable`.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.BDHEInput`, `Cslib.Crypto.BGWBroadcastEnc.encBDHEInput`,
  `Cslib.Crypto.BGWBroadcastEnc.BDHEAdversary`, `Cslib.Crypto.BGWBroadcastEnc.BDHEAdversary.IsPPT`:
  word-level Decision `ℓ`-BDHE challenge tuple and uniform strict-PPT adversary interface.
* `Cslib.Crypto.BGWBroadcastEnc.bdheG₁Powers`: punctured `G₀` power table omitting exponent
  `ℓ + 1` (with length and indexing interface lemmas `length_bdheG₁Powers` and
  `getD_bdheG₁Powers`).
* `Cslib.Crypto.BGWBroadcastEnc.bdheRealGame`, `Cslib.Crypto.BGWBroadcastEnc.bdheRandomGame`,
  `Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard`: real and random Decision `ℓ`-BDHE games and
  hardness assumption.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Probability Turing.MultiTapeTM

/-! ### Decision `ℓ`-BDHE experiment and assumption -/

/-- A word-level Decision `ℓ`-BDHE challenge tuple `(d, pk₁*, pk₂*, h, Z)` where `pk₁*` omits
exponent `ℓ + 1`, `pk₂*` holds `[g₁, α•g₁, …, α^ℓ•g₁]`, `h = t•g₁`, and `Z` is either
`(t * α^(ℓ+1)) • e(g₀, g₁)` or a uniform element of `GT`. -/
structure BDHEInput (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Base-group power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
  g₁Powers : List (List Bool)
  /-- Companion-group power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
  g₂Powers : List (List Bool)
  /-- Challenge companion element `t • g₁`. -/
  hWord : List Bool
  /-- Target pairing element word (real session key or uniform `GT` element). -/
  candWord : List Bool

/-- Bit-string encoding of a word-level Decision `ℓ`-BDHE challenge tuple. -/
enc_structure encBDHEInput (P : PairingGroupFamily) : BDHEInput P where
  desc : P.G₀.encDesc,
  g₁Powers : (encList encBits),
  g₂Powers : (encList encBits),
  hWord : encBits,
  candWord : encBits

/-- Word-level Decision `ℓ`-BDHE distinguisher taking `(n, inp)` and returning `Bool`. -/
abbrev BDHEAdversary (P : PairingGroupFamily) := ℕ → BDHEInput P → ProbComp Bool

/-- Uniform strict-PPT predicate on Decision `ℓ`-BDHE distinguishers. -/
@[expose] def BDHEAdversary.IsPPT {P : PairingGroupFamily} (A : BDHEAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encBDHEInput P)) encBool (fun input => A input.1 input.2)

/-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
@[expose] noncomputable def bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.range (2 * ℓ + 1)).map fun k =>
    if k = ℓ + 1 then [] else P.G₀.encode d (pkPow (P.G₀.generator d) α k)

/-- `bdheG₁Powers` has length `2 * ℓ + 1`. -/
@[simp] theorem length_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) : (bdheG₁Powers P d ℓ α).length = 2 * ℓ + 1 := by
  simp [bdheG₁Powers]

/-- Indexing into `bdheG₁Powers` at `k ≤ 2 * ℓ` with `k ≠ ℓ + 1` yields
`P.G₀.encode d (pkPow (P.G₀.generator d) α k)`. -/
theorem getD_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) {k : ℕ} (hk : k ≤ 2 * ℓ) (hne : k ≠ ℓ + 1) :
    (bdheG₁Powers P d ℓ α).getD k [] = P.G₀.encode d (pkPow (P.G₀.generator d) α k) := by
  simp only [bdheG₁Powers, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hk), Option.map_some, Option.getD_some, hne,
    ↓reduceIte]

/-- Real-key world of the Decision `ℓ`-BDHE game: `candWord` is the encoded session key
`((t * α ^ (ℓ n + 1)) • P.pair d (P.G₀.generator d) (P.G₁.generator d))`. -/
@[expose] noncomputable def bdheRealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let key := sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t
  let inp : BDHEInput P := ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
    P.G₁.encode d (t • P.G₁.generator d), P.GT.encode d key⟩
  ProbComp.eval (A n inp)

/-- Random-key world of the Decision `ℓ`-BDHE game: `candWord` is `z • P.GT.generator d`
for an independently drawn uniform `z : ZMod (P.G₀.order d)` (uniform over `P.GT.Carrier d`). -/
@[expose] noncomputable def bdheRandomGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : BDHEAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : BDHEInput P := ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
    P.G₁.encode d (t • P.G₁.generator d), P.GT.encode d (z • P.GT.generator d)⟩
  ProbComp.eval (A n inp)

/-- The word-level asymmetric Decision `ℓ`-Bilinear Diffie–Hellman Exponent assumption for a
pairing family `P` and setup law `setup`: for every polynomially bounded user-count schedule `ℓ`
with `1 ≤ ℓ n`, every uniform strict-PPT distinguisher has negligible advantage between
`bdheRealGame` and `bdheRandomGame`. This is novel to this library and is a hypothesis, not a
theorem.

*Relation to standard assumptions:* on symmetric pairings (`P.G₁ = P.G₀.self`), the companion
power table `P.G₁.toFamily.powerTable d (ℓ n) α` becomes a prefix of the unpunctured table;
however, the decision experiment still differs from Boneh–Gentry–Waters (§2.3, Definition 3):
BGW05 samples both `g` and `h` uniformly as generators, whereas here `g` (`P.G₀.generator d` and
`P.G₁.generator d`) is fixed by the sampled descriptor `d ← setup n`,
`h = t • P.G₁.generator d` draws `t` uniformly in `ZMod (P.G₀.order d)` (allowing `t = 0`), and
`DecisionBDHEHard` quantifies universally over polynomially bounded schedules `ℓ` with `1 ≤ ℓ n`.
No implication in either direction with BGW05 Decision `ℓ`-BDHE or `PairingGroupFamily.DecisionBDH`
is proved here.

*Plausibility:* as formal polynomials in `α` and `t`, the bilinear pairing products of
`G₀`-exponents `{0, …, ℓ, ℓ + 2, …, 2ℓ}` with `G₁`-exponents `{0, …, ℓ, t}` do not span the
monomial `t · α ^ (ℓ + 1)`. Over a finite prime-order group `ZMod q`, accidental coincidences
still occur—for example `t = 0` or `α = 0` forces `(t * α ^ (ℓ + 1)) • e(g₀, g₁) = 0`, giving the
identity-element test exact distinguishing advantage `(q - 1) / q ^ 2` (`6 / 49` at `q = 7`).
Plausibility therefore relies on superpolynomially growing group orders and nondegenerate
asymmetric pairing families without algebraic shortcuts (and fails under every constant setup). -/
@[expose] def DecisionBDHEHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
    ∀ A : BDHEAdversary P, A.IsPPT →
      Negligible fun n => Game.advantage (bdheRealGame P ℓ setup A n)
        (bdheRandomGame P ℓ setup A n)

end Cslib.Crypto.BGWBroadcastEnc
