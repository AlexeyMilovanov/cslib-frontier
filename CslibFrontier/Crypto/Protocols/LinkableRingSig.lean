/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# Linkable Spontaneous Anonymous Group (LSAG) Ring Signatures: cyclic challenge chain and linking

This module formalizes the cyclic challenge-chain construction and linking of the linkable ring
signatures of Liu, Wei, and Wong (*Linkable Spontaneous Anonymous Group Signature for Ad Hoc
Groups*, ACISP 2004) over an additive `ZMod q`-module `G` with generators `g` and `h`.

A ring is `ring : Fin n → G`; a signer at position `π` with `ring π = sk • g` publishes the key
image `I = sk • h`. The signature `⟨I, c₀, s⟩` is accepted when the challenge chain
`c (i + 1) = H ring I m (s i • g + c i • ring i) (s i • h + c i • I)`, started at `c₀` and walked
once around the ring, returns to `c₀`. Each step is a Chaum–Pedersen equation for the pair
`(ring i, I)` relative to the bases `(g, h)`. The signer closes the chain at its own position with
`s π = u - c π * sk` for a nonce `u`; the other responses are arbitrary.

## Main definitions

* `Cslib.Crypto.Protocols.LinkableRingSig.stepChal`: one step of the challenge chain.
* `Cslib.Crypto.Protocols.LinkableRingSig.Signature`, `Cslib.Crypto.Protocols.LinkableRingSig.walk`,
  `Cslib.Crypto.Protocols.LinkableRingSig.verify`: signatures `⟨keyImage, c0, resp⟩`, the chain
  walk from a start position, and verification.
* `Cslib.Crypto.Protocols.LinkableRingSig.signChal`,
  `Cslib.Crypto.Protocols.LinkableRingSig.sign`: the honest signer's challenges and signature.
* `Cslib.Crypto.Protocols.LinkableRingSig.link`: two signatures are linked when their key images
  agree.

## Main results

* `Cslib.Crypto.Protocols.LinkableRingSig.verify_of_cyclic`: any closed challenge chain gives an
  accepted signature; `Cslib.Crypto.Protocols.LinkableRingSig.signChal_add_one` shows the honest
  chain is closed, and `Cslib.Crypto.Protocols.LinkableRingSig.verify_sign` is completeness.
* `Cslib.Crypto.Protocols.LinkableRingSig.link_sign_iff`: for `h ≠ 0` (prime `q`), two honest
  signatures link exactly when they use the same secret key.

## Scope

The tag base `h` is fixed, which models linkability within one scope or event (Liu, Wei, and Wong
take `h` to be a hash of the ring); per-key tags as in later one-time ring signatures are not
modeled. The hash `H` is an arbitrary function, and all results hold for every `H`: dual-base
Chaum–Pedersen extraction and fixed-challenge simulation live in
`SigmaProtocol.chaumPedersen_specialSoundness` and `SigmaProtocol.chaumPedersen_specialHVZK`, while
random-oracle unforgeability, rewinding, and full signer anonymity are out of scope. The ring is
nonempty (`[NeZero n]`). With `h = 0` every key image is `0`, so all signatures link; with `g = 0`
every ring key is `0`.
-/

public section

namespace Cslib.Crypto.Protocols.LinkableRingSig

open Fin.NatCast

/-- An LSAG signature: key image, initial challenge, and one response per ring position. -/
structure Signature (G : Type*) (q n : ℕ) where
  /-- Key image `I = sk • h`. -/
  keyImage : G
  /-- Challenge `c 0` at position `0`. -/
  c0 : ZMod q
  /-- Responses `s i`. -/
  resp : Fin n → ZMod q

section Chain

variable {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- One chain step at a ring key `pk` with response `s` and challenge `c`: the next challenge
`H ring I m (s • g + c • pk) (s • h + c • I)`. -/
@[expose] def stepChal (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (I : G) (m : M) (pk : G) (s c : ZMod q) : ZMod q :=
  H ring I m (s • g + c • pk) (s • h + c • I)

variable [NeZero n]

/-- The challenge after `k` chain steps from position `start` with challenge `c`. -/
@[expose] def walk (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (I : G) (m : M) (s : Fin n → ZMod q) (start : Fin n) (c : ZMod q) : ℕ → ZMod q
  | 0 => c
  | k + 1 => stepChal g h H ring I m (ring (start + (k : Fin n))) (s (start + (k : Fin n)))
      (walk g h H ring I m s start c k)

/-- Verification: walking once around the ring from position `0` returns to `c0`. -/
@[expose] def verify (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (m : M) (σ : Signature G q n) : Prop :=
  walk g h H ring σ.keyImage m σ.resp 0 σ.c0 n = σ.c0

/-- Decidability of `verify`. -/
instance instDecidableVerify (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q)
    (ring : Fin n → G) (m : M) (σ : Signature G q n) : Decidable (verify g h H ring m σ) :=
  inferInstanceAs (Decidable (walk g h H ring σ.keyImage m σ.resp 0 σ.c0 n = σ.c0))

/-- The honest signer's challenge at position `i`: the chain started at `π + 1` with
`H ring I m (u • g) (u • h)` and responses `sOthers`, walked to position `i`. -/
@[expose] def signChal (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (I : G) (m : M) (π : Fin n) (u : ZMod q) (sOthers : Fin n → ZMod q) (i : Fin n) : ZMod q :=
  walk g h H ring I m sOthers (π + 1) (H ring I m (u • g) (u • h)) (i - (π + 1)).val

/-- The honest LSAG signature at position `π` with secret key `sk`, nonce `u`, and responses
`sOthers` at the other positions (its entry at `π` is ignored). -/
@[expose] def sign (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk u : ZMod q) (sOthers : Fin n → ZMod q) : Signature G q n where
  keyImage := sk • h
  c0 := signChal g h H ring (sk • h) m π u sOthers 0
  resp := Function.update sOthers π (u - signChal g h H ring (sk • h) m π u sOthers π * sk)

/-- **Closed chains verify**: if challenges `c` satisfy every chain step,
`c (i + 1) = stepChal … (ring i) (s i) (c i)`, then `⟨I, c 0, s⟩` is accepted. -/
theorem verify_of_cyclic (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q)
    (ring : Fin n → G) (I : G) (m : M) (s c : Fin n → ZMod q)
    (hc : ∀ i, c (i + 1) = stepChal g h H ring I m (ring i) (s i) (c i)) :
    verify g h H ring m ⟨I, c 0, s⟩ := by
  have hwalk : ∀ k : ℕ, walk g h H ring I m s 0 (c 0) k = c (k : Fin n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change stepChal g h H ring I m (ring (0 + (k : Fin n))) (s (0 + (k : Fin n)))
        (walk g h H ring I m s 0 (c 0) k) = c ((k + 1 : ℕ) : Fin n)
      rw [ih, zero_add, Nat.cast_succ, hc]
  change walk g h H ring I m s 0 (c 0) n = c 0
  rw [hwalk, Fin.natCast_self]

/-- Positions other than `π` are reached before the chain from `π + 1` wraps around. -/
theorem val_sub_add_one {π i : Fin n} (hi : i ≠ π) :
    (i + 1 - (π + 1)).val = (i - (π + 1)).val + 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos n)).symm⟩
  have hne : i - (π + 1) ≠ Fin.last n' := fun hx => hi (sub_eq_zero.mp (by
    have hzero : i - (π + 1) + 1 = 0 := by rw [hx, Fin.last_add_one]
    rw [← hzero]
    abel))
  have hlt : (i - (π + 1)).val + 1 < n' + 1 := by
    have := Fin.val_lt_last hne
    omega
  rw [show i + 1 - (π + 1) = i - (π + 1) + 1 by abel, Fin.val_add_one_of_lt' hlt]

/-- **The honest chain is closed**: with `ring π = sk • g`, the signer's challenges satisfy every
chain step for the responses of `sign`. -/
theorem signChal_add_one (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q)
    (ring : Fin n → G) (m : M) {π : Fin n} {sk : ZMod q} (hπ : ring π = sk • g) (u : ZMod q)
    (sOthers : Fin n → ZMod q) (i : Fin n) :
    signChal g h H ring (sk • h) m π u sOthers (i + 1) =
      stepChal g h H ring (sk • h) m (ring i) ((sign g h H ring m π sk u sOthers).resp i)
        (signChal g h H ring (sk • h) m π u sOthers i) := by
  by_cases hi : i = π
  · subst i
    simp only [sign, Function.update_self]
    change walk g h H ring (sk • h) m sOthers (π + 1) _ (π + 1 - (π + 1)).val = _
    rw [sub_self, Fin.val_zero]
    simp only [walk, stepChal, hπ, sub_smul, mul_smul, sub_add_cancel]
  · simp only [sign, Function.update_of_ne hi]
    change walk g h H ring (sk • h) m sOthers (π + 1) _ (i + 1 - (π + 1)).val = _
    rw [val_sub_add_one hi]
    change stepChal g h H ring (sk • h) m (ring (π + 1 + ((i - (π + 1)).val : Fin n)))
      (sOthers (π + 1 + ((i - (π + 1)).val : Fin n))) _ = _
    rw [Fin.cast_val_eq_self, add_sub_cancel]
    rfl

/-- **Completeness**: an honest signer at a position with `ring π = sk • g` produces an accepted
signature with key image `sk • h`. -/
theorem verify_sign (g h : G) (H : (Fin n → G) → G → M → G → G → ZMod q) (ring : Fin n → G)
    (m : M) {π : Fin n} {sk : ZMod q} (hπ : ring π = sk • g) (u : ZMod q)
    (sOthers : Fin n → ZMod q) :
    verify g h H ring m (sign g h H ring m π sk u sOthers) :=
  verify_of_cyclic g h H ring (sk • h) m _ _ (signChal_add_one g h H ring m hπ u sOthers)

end Chain

/-! ### Linkability -/

section Link

variable {q n : ℕ} {G : Type*}

/-- Two signatures are linked when their key images agree. -/
@[expose] def link (σ₁ σ₂ : Signature G q n) : Prop :=
  σ₁.keyImage = σ₂.keyImage

/-- Decidability of `link`. -/
instance instDecidableLink [DecidableEq G] (σ₁ σ₂ : Signature G q n) : Decidable (link σ₁ σ₂) :=
  inferInstanceAs (Decidable (σ₁.keyImage = σ₂.keyImage))

variable [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime]

/-- **Deterministic linkability**: for `h ≠ 0`, two honest signatures (on any rings, messages,
positions, nonces, and responses) are linked exactly when they use the same secret key. -/
theorem link_sign_iff [NeZero n] {M : Type*} {g h : G} (hh : h ≠ 0)
    (H : (Fin n → G) → G → M → G → G → ZMod q) (ring₁ ring₂ : Fin n → G) (m₁ m₂ : M)
    (π₁ π₂ : Fin n) (sk₁ sk₂ u₁ u₂ : ZMod q) (s₁ s₂ : Fin n → ZMod q) :
    link (sign g h H ring₁ m₁ π₁ sk₁ u₁ s₁) (sign g h H ring₂ m₂ π₂ sk₂ u₂ s₂) ↔ sk₁ = sk₂ := by
  refine ⟨fun hl => ?_, fun hsk => congrArg (· • h) hsk⟩
  by_contra hne
  have hsub : (sk₁ - sk₂) • h = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hl
  have hzero : h = 0 := by
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne) h] using congrArg ((sk₁ - sk₂)⁻¹ • ·) hsub
  exact hh hzero

end Link

end Cslib.Crypto.Protocols.LinkableRingSig
