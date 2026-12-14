/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/OmegaLanguage.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Topology.GDelta.Basic
import Cslib.Computability.Languages.Language

/-!
# Topology, quotients, and ω-power algebra of ω-languages

Extends `Cslib.ωLanguage` with core operations, Cantor-topology characterizations, and ω-power
algebraic identities from [Staiger1997] and [Landweber1969]:

1. **Preimages, left quotients, and finite prefixes:** `ωLanguage.preimage` (pullback along a
   letter map), `ωLanguage.leftQuot` (left derivative `u⁻¹ p`), and `ωLanguage.prefixes`
   (`pref(p)`).
2. **Cantor-topology characterizations:** open sets are precisely `l * ⊤`
   (`isOpen_iff_exists_hmul_top`), topological closure coincides with the ω-limit of finite
   prefixes (`closure_eq_prefixes_omegaLim`), and `G_δ` sets are precisely ω-limits `l↗ω`
   (`isGδ_iff_exists_omegaLim`), over arbitrary alphabets (including empty and infinite types).
3. **Letter-map and ω-power algebra:** distributivity of `map` over `⊔`, `⨆`, `*`, and `^ω`, the
   unconditional rotation law `l * (m * l)^ω = (l * m)^ω` (`hmul_mul_omegaPow`), positive-power
   invariance `(l ^ n)^ω = l^ω` (`pow_omegaPow`), and ω-power sum denesting
   `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` (`add_omegaPow`).

## Main definitions

* `Cslib.ωLanguage.preimage`: pullback of an ω-language along a letter map `f : α → β`.
* `Cslib.ωLanguage.leftQuot`: left quotient `{s | u ++ω s ∈ p}` by a finite word `u`.
* `Cslib.ωLanguage.prefixes`: language of finite prefixes `{u | ∃ s, u ++ω s ∈ p}`.

## Main results

* `Cslib.ωLanguage.isOpen_iff_exists_hmul_top`: an ω-language is open iff it equals `l * ⊤`.
* `Cslib.ωLanguage.closure_eq_prefixes_omegaLim`: `p.closure = p.prefixes↗ω`.
* `Cslib.ωLanguage.isGδ_iff_exists_omegaLim`: an ω-language is `G_δ` iff it equals `l↗ω`
  [Landweber1969, Staiger1997].
* `Cslib.ωLanguage.map_omegaPow`: `(l^ω).map f = (Language.map f l)^ω`.
* `Cslib.ωLanguage.hmul_mul_omegaPow`: `l * (m * l)^ω = (l * m)^ω` [Staiger1997].
* `Cslib.ωLanguage.pow_omegaPow`: `(l ^ n)^ω = l^ω` for `0 < n`.
* `Cslib.ωLanguage.add_omegaPow`: `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997].

## References

* [L. H. Landweber, *Decision Problems for ω-Automata*][Landweber1969]
* [L. Staiger, *ω-Languages*][Staiger1997]
-/

public section

namespace Cslib.ωLanguage

open Set Filter ωSequence
open scoped Computability

variable {α β γ : Type*}

/-! ### Part 1: Preimages, left quotients, and prefixes -/

/-- Pullback of an ω-language along a letter map `f : α → β`. -/
@[expose] def preimage (f : α → β) (p : ωLanguage β) : ωLanguage α :=
  ⟨ωSequence.map f ⁻¹' p.toSet⟩

@[simp]
theorem mem_preimage (f : α → β) (p : ωLanguage β) (s : ωSequence α) :
    s ∈ p.preimage f ↔ s.map f ∈ p :=
  Iff.rfl

@[simp]
theorem preimage_bot (f : α → β) : (⊥ : ωLanguage β).preimage f = ⊥ := rfl

@[simp]
theorem preimage_top (f : α → β) : (⊤ : ωLanguage β).preimage f = ⊤ := rfl

@[simp]
theorem preimage_sup (f : α → β) (p q : ωLanguage β) :
    (p ⊔ q).preimage f = p.preimage f ⊔ q.preimage f := rfl

@[simp]
theorem preimage_inf (f : α → β) (p q : ωLanguage β) :
    (p ⊓ q).preimage f = p.preimage f ⊓ q.preimage f := rfl

@[simp]
theorem preimage_compl (f : α → β) (p : ωLanguage β) :
    pᶜ.preimage f = (p.preimage f)ᶜ := rfl

@[simp]
theorem preimage_id (p : ωLanguage α) : p.preimage id = p := by
  apply mem_ext
  intro s
  simp only [mem_preimage, ωSequence.map_id]

theorem preimage_comp (g : β → γ) (f : α → β) (p : ωLanguage γ) :
    p.preimage (g ∘ f) = (p.preimage g).preimage f := rfl

/-- The preimage of an ω-limit along a letter map is the ω-limit of the word-map preimage. -/
theorem preimage_omegaLim (f : α → β) (l : Language β) :
    (l↗ω).preimage f = (Language.preimage (List.map f) l)↗ω := by
  apply mem_ext
  intro s
  simp only [mem_preimage, mem_omegaLim, Language.mem_preimage, extract_eq_take, ← map_take]

/-- Left quotient (state / derivative) `u⁻¹ p = {s | u ++ω s ∈ p}` of an ω-language `p` by a
finite word `u` [Staiger1997]. -/
@[expose] def leftQuot (u : List α) (p : ωLanguage α) : ωLanguage α :=
  ⟨{s | u ++ω s ∈ p}⟩

@[simp]
theorem mem_leftQuot (u : List α) (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.leftQuot u ↔ u ++ω s ∈ p :=
  Iff.rfl

@[simp]
theorem leftQuot_nil (p : ωLanguage α) : p.leftQuot [] = p := rfl

theorem leftQuot_append (u v : List α) (p : ωLanguage α) :
    p.leftQuot (u ++ v) = (p.leftQuot u).leftQuot v := by
  apply mem_ext
  intro s
  simp only [mem_leftQuot, append_append_ωSequence]

@[simp]
theorem leftQuot_bot (u : List α) : (⊥ : ωLanguage α).leftQuot u = ⊥ := rfl

@[simp]
theorem leftQuot_top (u : List α) : (⊤ : ωLanguage α).leftQuot u = ⊤ := rfl

@[simp]
theorem leftQuot_sup (u : List α) (p q : ωLanguage α) :
    (p ⊔ q).leftQuot u = p.leftQuot u ⊔ q.leftQuot u := rfl

@[simp]
theorem leftQuot_inf (u : List α) (p q : ωLanguage α) :
    (p ⊓ q).leftQuot u = p.leftQuot u ⊓ q.leftQuot u := rfl

@[simp]
theorem leftQuot_compl (u : List α) (p : ωLanguage α) :
    pᶜ.leftQuot u = (p.leftQuot u)ᶜ := rfl

/-- The left quotient of an ω-limit `l↗ω` by `u` is the ω-limit of `Language.preimage (u ++ ·) l`
[Staiger1997]. -/
theorem leftQuot_omegaLim (u : List α) (l : Language α) :
    (l↗ω).leftQuot u = (Language.preimage (u ++ ·) l)↗ω := by
  apply mem_ext
  intro s
  rw [mem_leftQuot, mem_omegaLim, mem_omegaLim, frequently_atTop, frequently_atTop]
  constructor
  · intro h N
    obtain ⟨k, hk, hkmem⟩ := h (u.length + N)
    refine ⟨k - u.length, by omega, ?_⟩
    rw [Language.mem_preimage, extract_eq_take, append_take,
      show u.length + (k - u.length) = k by omega, ← extract_eq_take]
    exact hkmem
  · intro h N
    obtain ⟨k, hk, hkmem⟩ := h N
    refine ⟨u.length + k, by omega, ?_⟩
    rw [Language.mem_preimage] at hkmem
    rw [extract_eq_take, ← append_take, ← extract_eq_take]
    exact hkmem

/-- The finite-word prefix language `pref(p) = {u | ∃ s, u ++ω s ∈ p}` of an ω-language `p`
[Staiger1997]. -/
@[expose] def prefixes (p : ωLanguage α) : Language α :=
  {u | ∃ s, u ++ω s ∈ p}

@[simp]
theorem mem_prefixes (p : ωLanguage α) (u : List α) :
    u ∈ p.prefixes ↔ ∃ s, u ++ω s ∈ p :=
  Iff.rfl

/-- `p.prefixes` is closed under taking prefixes. -/
theorem prefixes_of_prefix {p : ωLanguage α} {u v : List α} (huv : u <+: v) (hv : v ∈ p.prefixes) :
    u ∈ p.prefixes := by
  obtain ⟨w, rfl⟩ := huv
  obtain ⟨s, hs⟩ := hv
  exact ⟨w ++ω s, by rwa [← append_append_ωSequence]⟩

/-! ### Part 2: Cantor topology and ω-limit characterizations -/

/-- Every ω-language of the form `l * ⊤` is open in the Cantor topology [Staiger1997]. -/
theorem isOpen_hmul_top (l : Language α) : IsOpen (l * (⊤ : ωLanguage α)).toSet := by
  rw [ωSequence.isOpen_iff]
  rintro s ⟨x, hx, t, -, rfl⟩
  refine ⟨x.length, fun y => ?_⟩
  change (x ++ω t).take x.length ++ω y ∈ l * (⊤ : ωLanguage α)
  rw [take_append_of_le_length x.length x t le_rfl, List.take_length]
  exact append_mem_hmul hx (mem_top y)

/-- Every open ω-language equals `(pᶜ.prefixes)ᶜ * ⊤`. -/
theorem isOpen_eq_compl_prefixes_compl_hmul_top {p : ωLanguage α} (hp : IsOpen p.toSet) :
    p = (pᶜ.prefixes)ᶜ * (⊤ : ωLanguage α) := by
  apply mem_ext
  intro s
  rw [mem_hmul]
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff p.toSet).mp hp s hs
    refine ⟨s.take n, ?_, s.drop n, mem_top _, append_take_drop n s⟩
    rintro ⟨y, hy⟩
    exact hy (hn y)
  · rintro ⟨x, hx, t, -, rfl⟩
    by_contra hnot
    exact hx ⟨t, hnot⟩

/-- An ω-language is open in the Cantor topology iff it has the form `l * ⊤` [Staiger1997]. -/
theorem isOpen_iff_exists_hmul_top (p : ωLanguage α) :
    IsOpen p.toSet ↔ ∃ l : Language α, p = l * (⊤ : ωLanguage α) :=
  ⟨fun hp => ⟨(pᶜ.prefixes)ᶜ, isOpen_eq_compl_prefixes_compl_hmul_top hp⟩,
    fun ⟨l, hl⟩ => hl ▸ isOpen_hmul_top l⟩

/-- Membership in the topological closure `p.closure` is equivalent to having every finite prefix
extend to an element of `p` [Staiger1997]. -/
theorem mem_closure_iff_forall_take_mem_prefixes (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.closure ↔ ∀ n : ℕ, s.take n ∈ p.prefixes := by
  change s ∈ _root_.closure p.toSet ↔ ∀ n : ℕ, ∃ t, s.take n ++ω t ∈ p
  rw [mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨t, ht_cyl, ht_p⟩ := h (s.cylinder n) (isOpen_cylinder s n) (by
      rw [cylinder_def]
      intro _ _; rfl)
    rw [cylinder_eq_prepend_range] at ht_cyl
    obtain ⟨y, rfl⟩ := ht_cyl
    exact ⟨y, ht_p⟩
  · intro h U hU hsU
    obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff U).mp hU s hsU
    obtain ⟨y, hy⟩ := h n
    exact ⟨s.take n ++ω y, hn y, hy⟩

/-- The topological closure of any ω-language equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem closure_eq_prefixes_omegaLim (p : ωLanguage α) : p.closure = p.prefixes↗ω := by
  apply mem_ext
  intro s
  rw [mem_closure_iff_forall_take_mem_prefixes, mem_omegaLim, frequently_atTop]
  constructor
  · intro h n
    exact ⟨n, le_rfl, by simpa only [extract_eq_take] using h n⟩
  · intro h n
    obtain ⟨m, hnm, hm⟩ := h n
    rw [extract_eq_take] at hm
    exact prefixes_of_prefix (take_prefix_take_left n m s hnm) hm

/-- An ω-language is closed (a safety property) iff it equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem isClosed_iff_eq_prefixes_omegaLim (p : ωLanguage α) :
    IsClosed p.toSet ↔ p = p.prefixes↗ω := by
  rw [← closure_eq_prefixes_omegaLim, ← closure_eq_iff_isClosed]
  constructor
  · intro h; exact ωLanguage.ext h.symm
  · intro h; exact (congrArg ωLanguage.toSet h).symm

/-- Monotonicity of `omegaLim`. -/
theorem omegaLim_mono {l₁ l₂ : Language α} (h : l₁ ≤ l₂) : l₁↗ω ≤ l₂↗ω :=
  fun _ hs => hs.mono fun _ hm => h hm

/-- The ω-limit distributes over finite unions. -/
theorem omegaLim_add (l m : Language α) : (l + m)↗ω = l↗ω ⊔ m↗ω := by
  apply mem_ext
  intro s
  simp only [mem_omegaLim, mem_sup, Language.mem_add, frequently_or_distrib]

/-- Every open ω-language `l * ⊤` equals the ω-limit of `l * ⊤` (words with a prefix in `l`)
[Staiger1997]. -/
theorem hmul_top_eq_mul_top_omegaLim (l : Language α) :
    l * (⊤ : ωLanguage α) = (l * (⊤ : Language α))↗ω := by
  apply mem_ext
  intro s
  rw [mem_hmul, mem_omegaLim, frequently_atTop]
  constructor
  · rintro ⟨x, hx, t, -, rfl⟩ N
    refine ⟨x.length + N, Nat.le_add_left N x.length, ?_⟩
    rw [extract_eq_take, ← append_take]
    exact Language.append_mem_mul hx trivial
  · intro h
    obtain ⟨n, -, x, hx, v, -, hxv⟩ := h 0
    dsimp only at hxv
    refine ⟨x, hx, v ++ω s.drop n, mem_top _, ?_⟩
    rw [← append_append_ωSequence, hxv, extract_eq_take, append_take_drop]

/-- Every ω-limit `l↗ω` is a `G_δ` set in the Cantor topology [Landweber1969, Staiger1997]. -/
theorem isGδ_omegaLim (l : Language α) : IsGδ (l↗ω).toSet := by
  have heq : (l↗ω).toSet = ⋂ n : ℕ, {s : ωSequence α | ∃ m ≥ n, s.extract 0 m ∈ l} := by
    ext s
    simp only [omegaLim_def, mem_ofPred_eq, frequently_atTop, mem_iInter]
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun n => ?_
  rw [ωSequence.isOpen_iff]
  rintro s ⟨m, hmn, hm⟩
  refine ⟨m, fun y => ⟨m, hmn, ?_⟩⟩
  rw [extract_eq_take] at hm ⊢
  have htake : (s.take m ++ω y).take m = s.take m := by
    rw [take_append_of_le_length m (s.take m) y (by simp only [length_take, le_refl]),
      take_take, min_self]
  rwa [htake]

/-- **Landweber's topological characterization of `G_δ` ω-languages:** an ω-language is a `G_δ`
set in the Cantor topology iff it is the ω-limit `l↗ω` of some finite-word language `l`
[Landweber1969, Staiger1997]. -/
theorem isGδ_iff_exists_omegaLim (p : ωLanguage α) :
    IsGδ p.toSet ↔ ∃ l : Language α, p = l↗ω := by
  refine ⟨fun hp => ?_, fun ⟨l, hl⟩ => hl ▸ isGδ_omegaLim l⟩
  classical
  obtain ⟨U, hUopen, hpU⟩ := isGδ_iff_eq_iInter_nat.mp hp
  let V : ℕ → Set (ωSequence α) := fun n => ⋂ k ∈ Finset.range (n + 1), U k
  have hVopen : ∀ n, IsOpen (V n) := fun n => isOpen_biInter_finset fun k _ => hUopen k
  have hVanti : ∀ {a b}, a ≤ b → V b ⊆ V a := fun hab s hs => by
    simp only [V, mem_iInter, Finset.mem_range] at hs ⊢
    exact fun k hk => hs k (by omega)
  have hVinter : p.toSet = ⋂ n, V n := by
    rw [hpU]
    ext s
    simp only [V, mem_iInter, Finset.mem_range]
    exact ⟨fun h _ k _ => h k, fun h k => h k k (Nat.lt_succ_self k)⟩
  let l : Language α := {w | ∃ n ≤ w.length, (∀ y, w ++ω y ∈ V n) ∧
    ∀ k, n ≤ k → k < w.length → ¬ ∀ y, w.take k ++ω y ∈ V n}
  refine ⟨l, mem_ext fun s => ?_⟩
  rw [mem_def, hVinter, mem_iInter, mem_omegaLim, frequently_atTop]
  constructor
  · intro hs N
    obtain ⟨r, hr⟩ := (ωSequence.isOpen_iff (V N)).mp (hVopen N) s (hs N)
    have hex : ∃ d : ℕ, ∀ y, s.take (N + d) ++ω y ∈ V N := ⟨r, fun y => by
      have hsplit : s.take (N + r) ++ω y = s.take r ++ω ((s.drop r).take N ++ω y) := by
        rw [← append_append_ωSequence, ← take_add, Nat.add_comm]
      exact hsplit ▸ hr _⟩
    refine ⟨N + Nat.find hex, Nat.le_add_right N _, N, by simp only [length_extract, Nat.sub_zero,
      Nat.le_add_right], by simpa only [extract_eq_take] using Nat.find_spec hex,
      fun k hNk hklt htake => ?_⟩
    simp only [length_extract, Nat.sub_zero] at hklt
    rw [extract_eq_take, take_take, Nat.min_eq_right (le_of_lt hklt)] at htake
    exact Nat.find_min hex (show k - N < Nat.find hex by omega)
      (by simpa only [show N + (k - N) = k by omega] using htake)
  · intro hinf N
    let P (n m : ℕ) : Prop := n ≤ m ∧ (∀ y, s.take m ++ω y ∈ V n) ∧
      ∀ k, n ≤ k → k < m → ¬ ∀ y, s.take k ++ω y ∈ V n
    have huniq : ∀ {n m₁ m₂}, P n m₁ → P n m₂ → m₁ = m₂ := fun {n m₁ m₂} h₁ h₂ => by
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · exact (h₂.2.2 _ h₁.1 hlt h₁.2.1).elim
      · exact heq
      · exact (h₁.2.2 _ h₂.1 hgt h₂.2.1).elim
    let B : ℕ := (Finset.range N).sup fun n => if h : ∃ m, P n m then Classical.choose h else 0
    obtain ⟨m, hmB, n, hnm, hVm, hmin⟩ := hinf (B + 1)
    simp only [extract_eq_take, length_take] at hnm hVm hmin
    have hNn : N ≤ n := by
      by_contra hlt
      have hP : P n m := ⟨hnm, hVm, fun k hnk hkm hVk =>
        hmin k hnk hkm (by rwa [take_take, Nat.min_eq_right (le_of_lt hkm)])⟩
      have hle : m ≤ B := by
        have hsup := Finset.le_sup (f := fun i => if h : ∃ j, P i j then Classical.choose h else 0)
          (Finset.mem_range.mpr (not_le.mp hlt))
        have hex : ∃ j, P n j := ⟨m, hP⟩
        simp only [hex, ↓reduceDIte] at hsup
        rwa [huniq (Classical.choose_spec hex) hP] at hsup
      omega
    exact hVanti hNn (by simpa only [append_take_drop] using hVm (s.drop m))

/-! ### Part 3: Letter-map and ω-power algebra -/

@[simp]
theorem map_bot (f : α → β) : (⊥ : ωLanguage α).map f = ⊥ := by
  ext : 1
  exact image_empty _

theorem map_sup (f : α → β) (p q : ωLanguage α) : (p ⊔ q).map f = p.map f ⊔ q.map f := by
  ext : 1
  exact image_union _ _ _

theorem map_iSup {ι : Sort*} (f : α → β) (p : ι → ωLanguage α) :
    (⨆ i, p i).map f = ⨆ i, (p i).map f := by
  ext : 1
  simp only [map_def, iSup_def]
  exact image_iUnion

/-- Letter maps distribute over finite-word concatenation `l * p`. -/
theorem map_hmul (f : α → β) (l : Language α) (p : ωLanguage α) :
    (l * p).map f = l.map f * p.map f := by
  apply mem_ext
  intro s
  change (∃ t ∈ l * p, t.map f = s) ↔ s ∈ l.map f * p.map f
  rw [mem_hmul]
  constructor
  · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩
    exact ⟨x.map f, ⟨x, hx, rfl⟩, t.map f, ⟨t, ht, rfl⟩, (map_append_ωSequence f x t).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨x ++ω t, ⟨x, hx, t, ht, rfl⟩, map_append_ωSequence f x t⟩

/-- Letter maps distribute over ω-powers [Staiger1997]. -/
theorem map_omegaPow [Inhabited α] [Inhabited β] (f : α → β) (l : Language α) :
    (l^ω).map f = (l.map f)^ω := by
  apply mem_ext
  intro s
  change (∃ t ∈ l^ω, t.map f = s) ↔ s ∈ (l.map f)^ω
  simp only [omegaPow_seq_prop, mem_def, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨g, hg, hg0, ht⟩, rfl⟩
    refine ⟨g, hg, hg0, fun m => ⟨t.extract (g m) (g (m + 1)), ht m, ?_⟩⟩
    rw [extract_eq_drop_take, extract_eq_drop_take, drop_map, map_take]
  · rintro ⟨g, hg, hg0, hs⟩
    have hex : ∀ m, ∃ u ∈ l, u.map f = s.extract (g m) (g (m + 1)) := hs
    choose u hu hmap using hex
    let us : ωSequence (List α) := ⟨u⟩
    have hlen : ∀ m, (us m).length = g (m + 1) - g m := fun m => by
      have h := congrArg List.length (hmap m)
      simpa only [us, get_fun, List.length_map, length_extract] using h
    have hpos : ∀ m, 0 < (us m).length := fun m => by
      rw [hlen m]
      have hlt : g m < g (m + 1) := hg (Nat.lt_add_one m)
      omega
    have hcum : us.cumLen = g := by
      ext m
      induction m with
      | zero => exact hg0.symm
      | succ m ih =>
        rw [cumLen_succ, ih, hlen m]
        have hlt : g m < g (m + 1) := hg (Nat.lt_add_one m)
        omega
    refine ⟨us.flatten, ⟨g, hg, hg0, fun m => ?_⟩, ?_⟩
    · rw [← hcum, extract_flatten hpos m]
      exact hu m
    · apply take_theorem
      intro n
      have hle : n ≤ g (n + 1) := le_trans (Nat.le_succ n) (hg.id_le (n + 1))
      have hpre : ∀ k, (us.flatten.map f).take (g k) = s.take (g k) := by
        intro k
        induction k with
        | zero => simp only [hg0, take_zero]
        | succ k ih =>
          have hgk : g k ≤ g (k + 1) := le_of_lt (hg (Nat.lt_add_one k))
          have h1 : (us.flatten.map f).take (g (k + 1)) =
              (us.flatten.map f).take (g k) ++ (us.flatten.map f).extract (g k) (g (k + 1)) := by
            rw [← extract_eq_take, ← extract_eq_take, append_extract_extract (Nat.zero_le _) hgk]
          have h2 : s.take (g (k + 1)) = s.take (g k) ++ s.extract (g k) (g (k + 1)) := by
            rw [← extract_eq_take, ← extract_eq_take, append_extract_extract (Nat.zero_le _) hgk]
          rw [h1, h2, ih]
          congr 1
          rw [extract_eq_drop_take, drop_map, ← map_take, ← extract_eq_drop_take, ← hcum,
            extract_flatten hpos k, hcum]
          exact hmap k
      have h := congrArg (List.take n) (hpre (n + 1))
      simpa only [take_take, Nat.min_eq_right hle] using h

/-- Unconditional ω-power rotation law `l * (m * l)^ω = (l * m)^ω` [Staiger1997]. -/
theorem hmul_mul_omegaPow [Inhabited α] (l m : Language α) :
    l * (m * l)^ω = (l * m)^ω := by
  have hle : ∀ l m : Language α, l * (m * l)^ω ≤ (l * m)^ω := fun l m =>
    omegaPow_coind fun s ⟨u, hu, t₀, ht₀, hst⟩ => by
      subst hst
      obtain ⟨x₁, hx₁, t₁, ht₁, rfl⟩ := omegaPow_le_hmul_omegaPow' (m * l) ht₀
      obtain ⟨⟨v₁, hv₁, w₁, hw₁, rfl⟩, hne⟩ := (Language.mem_sub_one x₁).mp hx₁
      by_cases huv : u ++ v₁ = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
        have hw₁ne : w₁ ≠ [] := fun h => hne (by simp only [List.nil_append, h])
        obtain ⟨_, ⟨v₂, hv₂, w₂, hw₂, rfl⟩, t₂, ht₂, rfl⟩ :=
          omegaPow_le_hmul_omegaPow (m * l) ht₁
        refine ⟨w₁ ++ v₂, (Language.mem_sub_one _).mpr
            ⟨Language.append_mem_mul hw₁ hv₂, fun h => hw₁ne (List.append_eq_nil_iff.mp h).1⟩,
          w₂ ++ω t₂, append_mem_hmul hw₂ ht₂, ?_⟩
        simp only [List.nil_append, nil_append_ωSequence, append_append_ωSequence]
      · exact ⟨u ++ v₁, (Language.mem_sub_one _).mpr ⟨Language.append_mem_mul hu hv₁, huv⟩,
          w₁ ++ω t₁, append_mem_hmul hw₁ ht₁, by simp only [append_append_ωSequence]⟩
  refine le_antisymm (hle l m) ?_
  calc (l * m)^ω ≤ (l * m) * (l * m)^ω := omegaPow_le_hmul_omegaPow _
    _ = l * (m * (l * m)^ω) := mul_hmul
    _ ≤ l * (m * l)^ω := le_hmul_congr le_rfl (hle m l)

private theorem extract_mem_pow_of_mono {l : Language α} {s : ωSequence α} {f : ℕ → ℕ}
    (hf : StrictMono f) (hmem : ∀ k, s.extract (f k) (f (k + 1)) ∈ l) (a : ℕ) :
    ∀ d, s.extract (f a) (f (a + d)) ∈ l ^ d
  | 0 => by simp only [Nat.add_zero, extract_eq_nil, pow_zero, Language.mem_one]
  | d + 1 => by
    rw [pow_succ, ← Nat.add_assoc,
      ← append_extract_extract (hf.monotone (Nat.le_add_right a d))
        (le_of_lt (hf (Nat.lt_add_one (a + d))))]
    exact Language.append_mem_mul (extract_mem_pow_of_mono hf hmem a d) (hmem (a + d))

/-- Positive-power invariance of ω-powers: `(l ^ n)^ω = l^ω` for `0 < n` [Staiger1997]. -/
theorem pow_omegaPow [Inhabited α] (l : Language α) {n : ℕ} (hn : 0 < n) :
    (l ^ n)^ω = l^ω := by
  apply le_antisymm
  · have hle : l ^ n ≤ l∗ := by
      rw [Language.kstar_eq_iSup_pow]
      exact le_iSup (fun i => l ^ i) n
    calc (l ^ n)^ω ≤ (l∗)^ω := le_omegaPow_congr hle
      _ = l^ω := kstar_omegaPow_eq_omegaPow l
  · intro s hs
    rw [omegaPow_seq_prop] at hs ⊢
    obtain ⟨f, hf, hf0, hmem⟩ := hs
    refine ⟨fun m => f (m * n), fun a b hab => hf (Nat.mul_lt_mul_of_pos_right hab hn),
      by simp only [Nat.zero_mul, hf0], fun m => ?_⟩
    simpa only [Nat.add_mul, Nat.one_mul] using extract_mem_pow_of_mono hf hmem (m * n) n

/-- ω-power sum denesting `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997]. -/
theorem add_omegaPow [Inhabited α] (l m : Language α) :
    (l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω := by
  have hlm : l∗ * m ≤ (l + m)∗ := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← Language.one_add_kstar_mul_self_eq_kstar (l + m)]
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp ha
    exact Or.inr (Language.append_mem_mul
      (Language.mem_kstar.mpr ⟨L, rfl, fun y hy => Or.inl (hL y hy)⟩) (Or.inr hb))
  have hq : (l + m)^ω ⊓ ((l∗ * m - 1) * (l + m)^ω)ᶜ ≤ l^ω :=
    omegaPow_coind fun s ⟨hs, hnot⟩ => by
      obtain ⟨u, hu, t, ht, rfl⟩ := omegaPow_le_hmul_omegaPow' (l + m) hs
      obtain ⟨hulm, hune⟩ := (Language.mem_sub_one u).mp hu
      have hul : u ∈ l := hulm.resolve_right fun hum =>
        hnot ⟨u, (Language.mem_sub_one u).mpr
          ⟨by
            simpa only [List.nil_append] using
              Language.append_mem_mul (Language.nil_mem_kstar l) hum,
            hune⟩, t, ht, rfl⟩
      refine ⟨u, (Language.mem_sub_one u).mpr ⟨hul, hune⟩, t, ⟨ht, ?_⟩, rfl⟩
      rintro ⟨v, hv, t', ht', rfl⟩
      obtain ⟨⟨a, ha, b, hb, rfl⟩, -⟩ := (Language.mem_sub_one v).mp hv
      have hua : u ++ a ∈ l∗ := (mul_kstar_le_kstar : l * l∗ ≤ l∗) (Language.append_mem_mul hul ha)
      refine hnot ⟨u ++ (a ++ b), (Language.mem_sub_one _).mpr
          ⟨List.append_assoc u a b ▸ Language.append_mem_mul hua hb,
            fun h => hune (List.append_eq_nil_iff.mp h).1⟩,
        t', ht', by simp only [append_append_ωSequence]⟩
  have hp : (l + m)^ω ⊓ ((l + m)∗ * l^ω)ᶜ ≤ (l∗ * m)^ω :=
    omegaPow_coind fun s ⟨hs, hnot⟩ => by
      have hstep : s ∈ (l∗ * m - 1) * (l + m)^ω := by
        by_contra hno
        exact hnot ⟨[], Language.nil_mem_kstar (l + m), s, hq ⟨hs, hno⟩, nil_append_ωSequence s⟩
      obtain ⟨u, hu, t, ht, rfl⟩ := hstep
      refine ⟨u, hu, t, ⟨ht, ?_⟩, rfl⟩
      rintro ⟨v, hv, t', ht', rfl⟩
      exact hnot ⟨u ++ v, kstar_mul_kstar (l + m) ▸
        Language.append_mem_mul (hlm ((Language.mem_sub_one u).mp hu).1) hv,
        t', ht', append_append_ωSequence u v t'⟩
  refine le_antisymm (fun s hs => ?_) (sup_le ?_ ?_)
  · by_cases h : s ∈ (l + m)∗ * l^ω
    · exact Or.inr h
    · exact Or.inl (hp ⟨hs, h⟩)
  · calc (l∗ * m)^ω ≤ ((l + m)∗)^ω := le_omegaPow_congr hlm
      _ = (l + m)^ω := kstar_omegaPow_eq_omegaPow (l + m)
  · calc (l + m)∗ * l^ω ≤ (l + m)∗ * (l + m)^ω :=
          le_hmul_congr le_rfl (le_omegaPow_congr le_sup_left)
      _ = (l + m)^ω := kstar_hmul_omegaPow_eq_omegaPow (l + m)

/-! ### Boundary and non-vacuity witnesses -/

private example : IsOpen (⊥ : ωLanguage Empty).toSet :=
  (isOpen_iff_exists_hmul_top ⊥).mpr ⟨0, by simp only [zero_hmul]⟩

private example :
    (({[], [true]} : Language Bool) * (({[false]} : Language Bool) * {[], [true]})^ω) =
    (({[], [true]} : Language Bool) * ({[false]} : Language Bool))^ω :=
  hmul_mul_omegaPow _ _

private example : (({[true]} : Language Bool) ^ 2)^ω = ({[true]} : Language Bool)^ω :=
  pow_omegaPow _ (by decide)

end Cslib.ωLanguage
