/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW
import CslibFrontier.Computability.Communication.Announce

/-!
# Upper bounds for XOR composition with the universal relation

For a fixed vector table, and also when each player holds a private table, the
communication cost is at most `n + ⌈n/2⌉ + O(log n)` for positive n.

This original upper bound groups arguments by the first half of their table output
and splits large groups into bounded buckets. Alice sends a bucket name and
the last half of her masked output. Depending on agreement, Bob needs only
the first half of her mask or her rank in the bucket. He then announces a
coordinate. For private tables, a final comparison prevents a decoding error
from ever producing a false coordinate.

The score is `x + g y` as in [MihajlinSmal2020Rev1], Definitions 29 and 30.
The fixed-table relation here permits any coordinate on equal scores. The
private-table relation has an explicit rejection symbol. Definition 22 of
[MihajlinSmal2021] prints a different score, `g x + g y`.

## Main results

* `Cslib.Communication.ecomplexity_urXorFuncCompose_le` bounds the fixed-table game.
* `Cslib.Communication.ecomplexity_urXorMux_le` allows private tables and explicit rejection.
* `Cslib.Communication.ecomplexity_urXorFuncCompose_le_urXorMux` transfers fixed-table
  lower bounds to the private-table game.

## References

* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*, ECCC revision 1][MihajlinSmal2020Rev1]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*, CCC][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open BitString Protocol Finset

/-- A player's mask, table argument and private vector-valued table. -/
structure UrXorMuxInput (n : ℕ) where
  /-- Mask applied to the table value. -/
  x : BitString n
  /-- Argument of the table. -/
  y : BitString n
  /-- The player's own table. -/
  g : BitString n → BitString n

variable {n h l : ℕ}

/-- The vector XOR multiplexor game, [MihajlinSmal2020Rev1], Definition 30, p. 13.
A coordinate must always be genuine. Rejection is allowed for unequal tables or
equal masked outputs. -/
@[expose] def urXorMux (n : ℕ) (a b : UrXorMuxInput n) : Option (Fin n ⊕ Fin n) → Prop
  | none => a.g ≠ b.g ∨ a.x + a.g a.y = b.x + b.g b.y
  | some (.inl i) => DiffersAt a.x b.x i
  | some (.inr i) => DiffersAt a.y b.y i

-- Different tables allow rejection but cannot justify a false coordinate.
private example :
    let a : UrXorMuxInput 1 := ⟨0, 0, fun _ => 0⟩
    let b : UrXorMuxInput 1 := ⟨0, 0, fun _ _ => true⟩
    urXorMux 1 a b none ∧ ¬urXorMux 1 a b (some (.inl 0)) := by
  refine ⟨Or.inl ?_, ?_⟩
  · intro he
    have := congrFun (congrFun he 0) 0
    contradiction
  · exact fun h => h rfl

/-! ### Splitting the fibers of the high output bits -/

/-- Each fiber gets at most one spare bucket beyond the number of full ones.
Thus h + 1 bits suffice for the bucket even when the fibers are very uneven. -/
private theorem bucket_code (f : BitString (h + l) → BitString h) :
    ∃ c : BitString (h + l) → BitString (h + 1) × BitString l, Function.Injective c ∧
      ∀ y z, (c y).1 = (c z).1 → f y = f z := by
  let F (i : BitString h) := {y // f y = i}
  let m (i) := Fintype.card (F i)
  let B (i) := Fin (m i / 2 ^ l + 1)
  have size : ∑ i, m i = 2 ^ (h + l) := by
    simpa only [Fintype.card_sigma, BitString.card] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have full : ∑ i, m i / 2 ^ l ≤ 2 ^ h := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos l)
    rw [sum_mul, ← pow_add, ← size]
    exact sum_le_sum fun i _ => Nat.div_mul_le_self _ _
  obtain ⟨index⟩ : Nonempty ((Σ i, B i) ↪ BitString (h + 1)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sigma, B, Fintype.card_fin, sum_add_distrib, sum_const,
      card_univ, smul_eq_mul, mul_one, BitString.card, pow_succ]
    omega
  have room (i) : Nonempty (F i ↪ B i × BitString l) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, BitString.card, Fintype.card_fin]
    exact ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).mp (Nat.lt_succ_self (m i / 2 ^ l))).le
  let e := fun i => (room i).some
  let code (z : Σ i, F i) := (index ⟨z.1, (e z.1 z.2).1⟩, (e z.1 z.2).2)
  have inj : Function.Injective code := by
    rintro ⟨i, u⟩ ⟨j, v⟩ he
    have eq := index.injective (congrArg Prod.fst he)
    have hij : i = j := congrArg Sigma.fst eq
    subst j
    have h₁ : (e i u).1 = (e i v).1 := by simpa using eq
    exact congrArg (Sigma.mk i) ((e i).injective (Prod.ext h₁
      (congrArg (fun z : BitString (h + 1) × BitString l => z.2) he)))
  exact ⟨code ∘ (Equiv.sigmaFiberEquiv f).symm, inj.comp (Equiv.sigmaFiberEquiv f).symm.injective,
    fun _ _ he => congrArg Sigma.fst (index.injective he)⟩

/-- Read the indicated coordinate of the concatenation of the two words. -/
private def atBit (a : UrXorMuxInput n) : Fin n ⊕ Fin n → Bool
  | .inl i => a.x i
  | .inr i => a.y i

private def score (a : UrXorMuxInput n) := a.x + a.g a.y

private abbrev Code (h l : ℕ) :=
  (BitString (h + l) → BitString (h + l)) → BitString (h + l) →
    BitString (h + 1) × BitString l

private def header (c : Code h l) (a : UrXorMuxInput (h + l)) :
    BitString (h + 1) × BitString l :=
  ((c a.g a.y).1, sndBits (score a))

/-- On matching headers, the high bits of Alice's mask suffice. -/
private theorem high_reply (c : Code h l) (hh : 0 < h)
    (prefix_eq : ∀ g y z, (c g y).1 = (c g z).1 → fstBits (g y) = fstBits (g z))
    (u : BitString h) (b : UrXorMuxInput (h + l)) :
    ∃ i, ∀ a : UrXorMuxInput (h + l), a.g = b.g → score a ≠ score b →
      header c a = header c b → fstBits a.x = u → atBit a i ≠ atBit b i := by
  by_cases e : u = fstBits b.x
  · refine ⟨.inl ⟨0, by omega⟩, ?_⟩
    intro a hg hs he hu
    obtain ⟨hb, hl⟩ := Prod.mk.inj he
    rw [hg] at hb
    have hu' := hu.trans e
    have hp := prefix_eq _ _ _ hb
    have high : fstBits (score a) = fstBits (score b) := by
      change fstBits a.x + fstBits (a.g a.y) = fstBits b.x + fstBits (b.g b.y)
      rw [hg, hu', hp]
    exact (hs (by
      conv_lhs => rw [← append_fstBits_sndBits (score a)]
      rw [high, hl, append_fstBits_sndBits])).elim
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp e
    refine ⟨.inl (Fin.castAdd l j), ?_⟩
    intro a _ _ _ hu
    rw [← hu] at hj
    exact hj

/-- On different headers Bob recovers Alice's argument. If the arguments
agree, only the low masked outputs could have caused the mismatch. -/
private theorem rank_reply (c : Code h l) (hh : 0 < h) (hinj : ∀ g, Function.Injective (c g))
    (msg : BitString (h + 1) × BitString l) (v : BitString l)
    (b : UrXorMuxInput (h + l)) :
    ∃ i, msg ≠ header c b → ∀ a : UrXorMuxInput (h + l),
      a.g = b.g → header c a = msg → (c a.g a.y).2 = v → atBit a i ≠ atBit b i := by
  let y := Function.invFun (c b.g) (msg.1, v)
  have recovers (a : UrXorMuxInput (h + l)) (hg : a.g = b.g) (hm : header c a = msg)
      (hv : (c a.g a.y).2 = v) : a.y = y := by
    unfold y
    rw [← hm, ← hv, ← hg]
    exact (Function.leftInverse_invFun (hinj a.g) a.y).symm
  by_cases hy : y = b.y
  · by_cases he : msg.2 = sndBits (score b)
    · refine ⟨.inr ⟨0, by omega⟩, ?_⟩
      intro hne a hg hm hv
      have ha := (recovers a hg hm hv).trans hy
      apply False.elim
      apply hne
      refine Prod.ext ?_ he
      rw [← hm]
      simp only [header, hg, ha]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
      refine ⟨.inl (Fin.natAdd h j), ?_⟩
      intro _ a hg hm hv eq
      have ha := (recovers a hg hm hv).trans hy
      rw [← hm] at hj
      apply hj
      change a.x (Fin.natAdd h j) = b.x (Fin.natAdd h j) at eq
      simp only [header, score, sndBits_apply, Pi.add_apply, hg, ha, eq]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    refine ⟨.inr j, ?_⟩
    intro _ a hg hm hv
    rw [← recovers a hg hm hv] at hj
    exact hj

/-- The common protocol only has to make a correct proposal when the tables
agree and the scores differ. Every message depends on its sender's own input
and the earlier messages. -/
private theorem proposal_split (hh : 0 < h) (hl : l ≤ h) :
    ∃ p : Protocol (UrXorMuxInput (h + l)) (UrXorMuxInput (h + l))
        (Fin (h + l) ⊕ Fin (h + l)),
      p.depth ≤ h + l + h + Nat.clog 2 (2 * (h + l)) + 2 ∧
      ∀ a b : UrXorMuxInput (h + l), a.g = b.g → score a ≠ score b →
        atBit a (p.run a b) ≠ atBit b (p.run a b) := by
  classical
  let A := UrXorMuxInput (h + l)
  let Z := Fin (h + l) ⊕ Fin (h + l)
  have : Nonempty Z := ⟨.inl ⟨0, by omega⟩⟩
  choose c hc hp using fun g : BitString (h + l) → BitString (h + l) =>
    bucket_code (h := h) (l := l) (fun y => fstBits (g y))
  choose high high_ok using high_reply c hh hp
  choose rank rank_ok using rank_reply c hh hc
  choose send cost sent using fun f : A → Z => exists_run_eq_right (X := A) f
  obtain ⟨first, hfirst, run⟩ := exists_run_eq_left (Y := A) (header c)
  let cont (msg : BitString (h + 1) × BitString l) : Protocol A A Z :=
    bob (fun b => decide (msg = header c b))
      (aliceSend l (fun a => (c a.g a.y).2) fun v => send (rank msg v))
      (aliceSend h (fun a => fstBits a.x) fun u => send (high u))
  refine ⟨first.bind cont, ?_, ?_⟩
  · have eq : Fintype.card Z = 2 * (h + l) := by
      simp only [Z, Fintype.card_sum, Fintype.card_fin, two_mul]
    rw [Fintype.card_prod, BitString.card, BitString.card, ← pow_add,
      Nat.clog_pow _ _ one_lt_two] at hfirst
    have hc' (msg) : (cont msg).depth ≤ h + Nat.clog 2 (Fintype.card Z) + 1 := by
      unfold cont
      rw [depth_bob]
      exact Nat.succ_le_succ (max_le
        ((depth_aliceSend_le (fun v => cost (rank msg v))).trans (Nat.add_le_add_right hl _))
        (depth_aliceSend_le fun u => cost (high u)))
    exact (depth_bind_le hc').trans (by rw [eq]; omega)
  · intro a b hg hs
    simp only [run_bind, run, cont, run_bob, run_aliceSend, sent]
    by_cases e : header c a = header c b
    · simpa only [e, decide_true, Bool.cond_true] using high_ok (fstBits a.x) b a hg hs e rfl
    · simpa only [decide_eq_false e, Bool.cond_false] using
        rank_ok (header c a) (c a.g a.y).2 b e a hg rfl rfl

private theorem proposal (hn : 1 ≤ n) :
    ∃ p : Protocol (UrXorMuxInput n) (UrXorMuxInput n) (Fin n ⊕ Fin n),
      p.depth ≤ n + (n + 1) / 2 + Nat.clog 2 (2 * n) + 2 ∧
      ∀ a b : UrXorMuxInput n, a.g = b.g → score a ≠ score b →
        atBit a (p.run a b) ≠ atBit b (p.run a b) := by
  obtain ⟨h, l, rfl, he, hl⟩ : ∃ h l : ℕ, n = h + l ∧ h = (n + 1) / 2 ∧ l ≤ h :=
    ⟨(n + 1) / 2, n / 2, by omega⟩
  rw [← he]
  exact proposal_split (by omega) hl

private def fixed (g : BitString n → BitString n)
    (z : BitString n × BitString n) : UrXorMuxInput n := ⟨z.1, z.2, g⟩

/-- For every vector function, unshared XOR composition with the universal
relation costs at most `n + ⌈n/2⌉ + ⌈log₂(2n)⌉ + 2` bits. -/
theorem ecomplexity_urXorFuncCompose_le (hn : 1 ≤ n) (g : BitString n → BitString n) :
    ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      ((n + (n + 1) / 2 + Nat.clog 2 (2 * n) + 2 : ℕ) : ℕ∞) := by
  obtain ⟨p, hd, hp⟩ := proposal hn
  refine ecomplexity_le_iff.mpr ⟨p.comap (fixed g) (fixed g), ?_, by rwa [depth_comap]⟩
  intro a _ b _
  rw [run_comap, urXorFuncCompose_iff]
  intro h
  have he := hp (fixed g a) (fixed g b) rfl h
  cases e : p.run (fixed g a) (fixed g b) <;> rw [e] at he <;> exact he

/-- Exchange the two candidate bits. A private-table mismatch must never
cause a false coordinate to be reported. -/
private def verify (i : Fin n ⊕ Fin n) :
    Protocol (UrXorMuxInput n) (UrXorMuxInput n) (Option (Fin n ⊕ Fin n)) :=
  alice (fun a => atBit a i)
    (bob (fun b => atBit b i) (output none) (output (some i)))
    (bob (fun b => atBit b i) (output (some i)) (output none))

private theorem run_verify (a b : UrXorMuxInput n) (i : Fin n ⊕ Fin n) :
    (verify i).run a b = if atBit a i = atBit b i then none else some i := by
  cases ha : atBit a i <;> cases hb : atBit b i <;> simp [verify, ha, hb]

/-- With private vector tables the same proposal plus two verification bits
suffices for the explicit-rejection game. -/
theorem ecomplexity_urXorMux_le (n : ℕ) :
    ecomplexity (urXorMux n) Set.univ Set.univ ≤
      ((n + (n + 1) / 2 + Nat.clog 2 (2 * n) + 4 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ecomplexity_le_iff.mpr ⟨output none, ?_, Nat.zero_le _⟩
    exact fun _ _ _ _ => Or.inr (Subsingleton.elim _ _)
  obtain ⟨p, hd, hp⟩ := proposal hn
  refine ecomplexity_le_iff.mpr ⟨p.bind verify, ?_, ?_⟩
  · intro a _ b _
    rw [run_bind, run_verify]
    split
    · rename_i e
      exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' =>
        hp a b (not_not.mp h) h' e
    · rename_i ne
      cases h : p.run a b <;> rw [h] at ne <;> exact ne
  · exact (depth_bind_le (p := p) (q := verify) (d := 2) (fun _ => by
      simp [verify])).trans (by omega)

/-- Fixing the same table on both sides transfers every lower bound for
`urXorFuncCompose` to the explicit-rejection multiplexor game. -/
theorem ecomplexity_urXorFuncCompose_le_urXorMux (hn : 1 ≤ n)
    (g : BitString n → BitString n) :
    ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      ecomplexity (urXorMux n) Set.univ Set.univ := by
  refine le_ecomplexity_iff.mpr ?_
  intro p hp
  let q := (p.comap (fixed g) (fixed g)).map (fun ans => ans.getD (.inl ⟨0, hn⟩))
  have ok : q.Solves (urXorFuncCompose n g) Set.univ Set.univ := by
    intro a _ b _
    have h := hp (fixed g a) (Set.mem_univ _) (fixed g b) (Set.mem_univ _)
    simp only [q, run_map, run_comap, urXorFuncCompose_iff]
    intro he
    cases e : p.run (fixed g a) (fixed g b) with
    | none =>
      rw [e, urXorMux] at h
      exact (he (h.resolve_left (not_not.mpr rfl))).elim
    | some i =>
      rw [e] at h
      cases i <;> exact h
  simpa only [q, depth_map, depth_comap] using ecomplexity_le_depth ok

end Cslib.Communication
