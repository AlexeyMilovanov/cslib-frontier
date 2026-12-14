/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# UC Public-Key Encryption: Core State-Growth Bounds and Semantic Agreement

Internal proof plumbing under `Cslib.Crypto.Protocols.UC.UCPKEInternal` proving the reachable
field-length invariant (`CoreBound`), additive encoded-length state growth bounds for
`coreExecStep`, and exact semantic evaluation agreement between `coreExecStep` (defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep`) and `coreHybridOracle`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCPKEInternal

open Cslib.Probability Turing.MultiTapeTM

/-! ### Reachable field invariant and additive state growth -/

/-- Reachable field-length invariant on `CorePKEState` bounding stored inputs by `inCap` and
delivered reply slots by `outCap`. -/
structure CoreBound (inCap outCap : ℕ) (s : CorePKEState) : Prop where
  /-- Pending decryption ciphertexts have bit length at most `inCap`. -/
  p0_dec : ∀ c, s.pending0 = some (.decrypt c) → c.length ≤ inCap
  /-- Pending encryption public keys and messages have bit length at most `inCap`. -/
  p1_len : ∀ pk' m, s.pending1 = some (pk', m) → pk'.length ≤ inCap ∧ m.length ≤ inCap
  /-- Recorded plaintext values in `table` have bit length at most `inCap`. -/
  tbl_val : ∀ entry ∈ s.table, entry.2.length ≤ inCap
  /-- Encoded `ready0` slot has bit length at most `outCap`. -/
  r0_len : (encSilentOption encPKEReady0 s.ready0).length ≤ outCap
  /-- Encoded `ready1` slot has bit length at most `outCap`. -/
  r1_len : (encSilentOption pkeInputPort.reply s.ready1).length ≤ outCap

/-- Monotonicity of `CoreBound` in both capacity bounds. -/
theorem CoreBound.mono {in₁ out₁ in₂ out₂ : ℕ} {s : CorePKEState}
    (h : CoreBound in₁ out₁ s) (hi : in₁ ≤ in₂) (ho : out₁ ≤ out₂) :
    CoreBound in₂ out₂ s :=
  ⟨fun c hc => (h.p0_dec c hc).trans hi,
   fun pk m hp => ⟨(h.p1_len pk m hp).1.trans hi, (h.p1_len pk m hp).2.trans hi⟩,
   fun e he => (h.tbl_val e he).trans hi, h.r0_len.trans ho, h.r1_len.trans ho⟩

/-- Every `CorePKEState` satisfies `CoreBound` with both capacities set to its encoded length. -/
theorem coreBound_of_encCore (s : CorePKEState) :
    CoreBound (encCorePKEState s).length (encCorePKEState s).length s := by
  have hL := length_encCorePKEState s
  refine ⟨fun c hc => ?_, fun pk' m hp => ?_, fun e he => ?_, by omega, by omega⟩
  · have : (encSilentOption encPKEPending0 s.pending0).length = c.length + 2 := by
      rw [hc]; change (true :: true :: c).length = c.length + 2; simp
    omega
  · have h1 : pk'.length ≤ (encSilentOption (encProd encBits encBits) s.pending1).length := by
      rw [hp]; enc_len
    have h2 : m.length ≤ (encSilentOption (encProd encBits encBits) s.pending1).length := by
      rw [hp]; enc_len
    omega
  · exact (length_snd_le_encFirstWriteTable he).trans (by omega)

private theorem length_encCore_growth {s s' : CorePKEState} {inCap outCap encCap : ℕ}
    (hs' : CoreBound inCap outCap s') (hcnt : s'.encCount ≤ s.encCount + 1)
    (htbl : (encFirstWriteTable s'.table).length ≤
      (encFirstWriteTable s.table).length + encCap) :
    (encCorePKEState s').length ≤ (encCorePKEState s).length +
      (8 * inCap + 4 * outCap + encCap + 30) := by
  have h1 := length_encCorePKEState s; have h2 := length_encCorePKEState s'
  have hki : (encBool s'.keyInstalled).length = 1 := by cases s'.keyInstalled <;> rfl
  have hp0 : (encSilentOption encPKEPending0 s'.pending0).length ≤ inCap + 3 := by
    rcases h : s'.pending0 with _ | (_ | c)
    · change ([] : List Bool).length ≤ _; simp
    · change [true, false].length ≤ _; simp
    · have hc := hs'.p0_dec c h
      change (true :: true :: c).length ≤ _; simp; omega
  have hp1 : (encSilentOption (encProd encBits encBits) s'.pending1).length ≤ 3 * inCap + 3 := by
    rcases h : s'.pending1 with _ | ⟨pk', m⟩
    · change ([] : List Bool).length ≤ _; simp
    · obtain ⟨hpk, hm⟩ := hs'.p1_len pk' m h
      have : (encSilentOption (encProd encBits encBits) (some (pk', m))).length =
          (encProd encBits encBits (pk', m)).length + 1 := rfl
      enc_len [this]
  have hr0 := hs'.r0_len; have hr1 := hs'.r1_len; omega

private theorem length_encOption_ready0_pk (w : List Bool) :
    (encSilentOption encPKEReady0 (some (.publicKey w))).length = w.length + 2 := by
  change (true :: false :: w).length = _; simp

private theorem length_encOption_ready0_tab (w : List Bool) :
    (encSilentOption encPKEReady0 (some (.decryptTable w))).length = w.length + 3 := by
  change (true :: true :: false :: w).length = _; simp

private theorem length_encOption_ready0_pl (m? : Option (List Bool)) :
    (encSilentOption encPKEReady0 (some (.plaintext m?))).length =
      (encSilentOption encBits m?).length + 3 := by
  change (true :: true :: true :: encSilentOption encBits m?).length = _; simp

private theorem length_encOption_reply_ct (c : List Bool) :
    (encSilentOption pkeInputPort.reply (some (.ciphertext c))).length = c.length + 3 := by
  change (true :: true :: false :: c).length = _; simp

private theorem coreBound_setReady0 {inC outC : ℕ} {s : CorePKEState} (hs : CoreBound inC outC s)
    (r0' : PKEReady0) (ki' : Bool)
    (hr0' : (encSilentOption encPKEReady0 (some r0')).length ≤ outC) :
    let s' : CorePKEState :=
      { s with keyInstalled := ki', pending0 := none, ready0 := some r0' }
    CoreBound inC outC s' ∧ pkeAckWord.length ≤ outC + inC + 20 ∧
      (encCorePKEState s').length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  have hs' : CoreBound inC outC
      { s with keyInstalled := ki', pending0 := none, ready0 := some r0' } :=
    { p0_dec := fun _ h => (by cases h)
      p1_len := hs.p1_len
      tbl_val := hs.tbl_val
      r0_len := hr0'
      r1_len := hs.r1_len }
  exact ⟨hs', by omega,
    (length_encCore_growth (s := s) (encCap := 0) hs' (Nat.le_succ _) (by simp)).trans (by omega)⟩

private theorem corePartyStep_bound {inC outC : ℕ} {s : CorePKEState} (hs : CoreBound inC outC s)
    (validMsg : List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (hxlen : (pkeInputPort.query x).length ≤ inC) :
    let p := corePartyStep validMsg i x s
    CoreBound inC outC p.2 ∧ (pkePartyPort.reply p.1).length ≤ outC + inC + 10 ∧
      p.2.encCount = s.encCount ∧ p.2.table = s.table := by
  have hNoneLen : (pkePartyPort.reply none).length = 0 := rfl
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases x with
    | keyGen =>
      simp only [corePartyStep, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p0_dec := fun _ h => (by cases h) }, by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | decrypt c =>
      have hc : c.length ≤ inC := by
        have : (pkeInputPort.query (.decrypt c)).length = c.length + 3 := by
          change (true :: true :: false :: c).length = _; simp
        omega
      simp only [corePartyStep, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p0_dec := fun _ h => (by cases h; exact hc) },
          by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | encrypt _ _ =>
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [↓reduceIte]; rw [hNoneLen]; omega,
        rfl, rfl⟩
    | poll =>
      simp only [corePartyStep, ↓reduceIte]
      rcases hr : s.ready0 with _ | (pk0 | c0 | m?)
      · exact ⟨hs, by dsimp only; rw [hNoneLen]; omega, rfl, rfl⟩
      · have hr0 := hs.r0_len; rw [hr, length_encOption_ready0_pk] at hr0
        have hl : (pkePartyPort.reply (some (.publicKey pk0))).length = pk0.length + 2 := by
          change (true :: false :: pk0).length = _; simp
        exact ⟨hs, by dsimp only; omega, rfl, rfl⟩
      · rcases hlu : s.table.lookup c0 with _ | m0
        · have hl : (pkePartyPort.reply (some (.plaintext none))).length = 3 := rfl
          exact ⟨hs, by dsimp only; rw [hlu]; omega, rfl, rfl⟩
        · obtain ⟨_, _, htbl, _⟩ := List.lookup_eq_some_iff.mp hlu
          have hm0 : m0.length ≤ inC :=
            hs.tbl_val (c0, m0) (htbl ▸ List.mem_append_right _ List.mem_cons_self)
          have hl : (pkePartyPort.reply (some (.plaintext (some m0)))).length = m0.length + 4 := by
            change (true :: true :: true :: true :: m0).length = _; simp
          exact ⟨hs, by dsimp only; rw [hlu]; omega, rfl, rfl⟩
      · have hr0 := hs.r0_len; rw [hr, length_encOption_ready0_pl] at hr0
        have hl : (pkePartyPort.reply (some (.plaintext m?))).length =
            (encSilentOption encBits m?).length + 3 := by
          change (true :: true :: true :: encSilentOption encBits m?).length = _; simp
        exact ⟨hs, by dsimp only; omega, rfl, rfl⟩
  · cases x with
    | encrypt pk' m =>
      have hpm : pk'.length ≤ inC ∧ m.length ≤ inC := by
        have h1 : (pkeInputPort.query (.encrypt pk' m)).length =
            (encProd encBits encBits (pk', m)).length + 2 := rfl
        enc_len at h1
      simp only [corePartyStep, one_ne_zero, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p1_len := fun _ _ h => (by cases h; exact hpm) },
          by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | poll =>
      have hr1 := hs.r1_len
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [one_ne_zero, ↓reduceIte]
                    exact hr1.trans (by omega), rfl, rfl⟩
    | keyGen | decrypt _ =>
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [one_ne_zero, ↓reduceIte]
                    rw [hNoneLen]; omega, rfl, rfl⟩

private theorem coreDeliver0_bound {decBound : ℕ → List Bool → ℕ} {κ inC outC : ℕ}
    {pk : List Bool} {s : CorePKEState} (hs : CoreBound inC outC s)
    (hpk : pk.length + 2 ≤ outC) (hct : inC + 3 ≤ outC) (hnone : 3 ≤ outC)
    (hdec : ∀ c, c.length ≤ inC → ∀ w : List Bool,
      (encSilentOption encBits ((Decoder.option Decoder.bits).decode
        (List.take (decBound κ c) w))).length + 3 ≤ outC)
    {res : List Bool × CorePKEState}
    (hres : res ∈ OracleComp.support (coreDeliver0 decBound κ pk s)) :
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  unfold coreDeliver0 at hres
  rcases hp : s.pending0 with _ | (_ | c)
  · supp_cases hres [hp]
    exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
  · supp_cases hres [hp]
    exact coreBound_setReady0 hs (.publicKey pk) true
      (by rw [length_encOption_ready0_pk]; exact hpk)
  · rw [hp] at hres; dsimp only at hres; have hc : c.length ≤ inC := hs.p0_dec c hp
    split_ifs at hres with hhit hki
    · supp_cases hres
      exact coreBound_setReady0 hs (.decryptTable c) s.keyInstalled
        (by rw [length_encOption_ready0_tab]; omega)
    · supp_cases hres with ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact coreBound_setReady0 hs (.plaintext _) s.keyInstalled
        (by rw [length_encOption_ready0_pl]; exact hdec c hc w)
    · supp_cases hres
      exact coreBound_setReady0 hs (.plaintext none) s.keyInstalled
        (by rw [length_encOption_ready0_pl]; change ([] : List Bool).length + 3 ≤ _; simp; omega)

/-- `coreInject` preserves `CoreBound` and adds at most `10 * inC + 8 * outC + 40` bits to the
encoded state. -/
theorem coreBound_coreInject {inC outC : ℕ} {s : CorePKEState} (hs : CoreBound inC outC s)
    {m c : List Bool} (hm : m.length ≤ inC) (hcl : c.length + 3 ≤ outC)
    (req : pkeExecWire.Channel × List Bool) :
    let s' := (coreInject req s m c).2
    CoreBound inC outC s' ∧
      (encCorePKEState s').length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  let s' := (coreInject req s m c).2
  have hs' : CoreBound inC outC s' :=
    { hs with p1_len := fun _ _ h => by cases h
              tbl_val := fun e he => by
                dsimp only [s', coreInject] at he; unfold insertTableIfAbsent at he
                split_ifs at he
                · exact hs.tbl_val e he
                · rcases List.mem_cons.mp he with rfl | ht
                  · exact hm
                  · exact hs.tbl_val e ht
              r1_len := by dsimp only [s', coreInject]; rw [length_encOption_reply_ct]; exact hcl }
  have htblLen : (encFirstWriteTable s'.table).length ≤
      (encFirstWriteTable s.table).length + (4 * outC + 2 * inC + 5) :=
    (length_encFirstWriteTable_insertTableIfAbsent_le s.table c m).trans (by omega)
  exact ⟨hs', (length_encCore_growth hs' le_rfl htblLen).trans (by omega)⟩

private theorem coreDeliver1_bound {E : WordPKEScheme} {κ inC outC : ℕ} {pk : List Bool}
    {useDummy : Bool} {s : CorePKEState} (hs : CoreBound inC outC s)
    (henc : ∀ pk' m msg c, pk'.length ≤ inC → m.length ≤ inC →
      (msg = m ∨ msg = E.dummy κ m) → c ∈ (E.encrypt κ pk' msg).eval.support → c.length + 3 ≤ outC)
    {res : List Bool × CorePKEState}
    (hres : res ∈ OracleComp.support (coreDeliver1 E κ pk useDummy s)) :
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  unfold coreDeliver1 at hres
  rcases hp : s.pending1 with _ | ⟨pk', m⟩
  · supp_cases hres [hp]
    exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
  · rw [hp] at hres; dsimp only at hres; obtain ⟨hpk', hm⟩ := hs.p1_len pk' m hp
    by_cases hhon : (s.keyInstalled && (pk == pk')) = true
    · supp_cases hres [hhon, ↓reduceIte] with ⟨c, hc, rfl⟩
      rw [← OracleComp.support, ProbOracleComp.support_sample] at hc
      have hcl := henc pk' m _ c hpk' hm (by cases useDummy <;> simp) hc
      obtain ⟨hs', hcg⟩ := coreBound_coreInject hs hm hcl (.inl (), [])
      exact ⟨hs', by dsimp only; omega, hcg⟩
    · supp_cases hres [hhon, Bool.false_eq_true, ↓reduceIte] with ⟨c, hc, rfl⟩
      rw [← OracleComp.support, ProbOracleComp.support_sample] at hc
      have hcl := henc pk' m m c hpk' hm (Or.inl rfl) hc
      let s' : CorePKEState := { s with pending1 := none, ready1 := some (.ciphertext c) }
      have hs' : CoreBound inC outC s' :=
        { hs with p1_len := fun _ _ h => by cases h
                  r1_len := by dsimp only [s']; rw [length_encOption_reply_ct]; exact hcl }
      exact ⟨hs', by dsimp only; omega,
        (length_encCore_growth (s := s) (encCap := 0) hs' (Nat.le_succ _)
          (by dsimp only [s']; simp)).trans (by omega)⟩

private theorem corePartyWordStep_bound {E : WordPKEScheme} {C : Finset (Fin 2)}
    {κ inC outC : ℕ} {req : pkeExecWire.Channel × List Bool} {s : CorePKEState}
    (hs : CoreBound inC outC s)
    (hpLen : (pkePartyPort.query (pkePartyPort.queryDecoder.decode req.2)).length ≤ inC)
    (hnLen : (pkeRealNetPort.query (pkeRealNetPort.queryDecoder.decode req.2)).length ≤ inC) :
    let res := corePartyWordStep E C κ req s
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  rcases req with ⟨ch, w⟩; rcases pkeChan_eq ch with rfl | rfl
  · dsimp only [corePartyWordStep]; set q := pkePartyPort.queryDecoder.decode w
    have hqLen : (pkeInputPort.query q.2).length ≤ inC := by
      have h1 : (pkeInputPort.query q.2).length ≤ (pkePartyPort.query q).length := by
        simp only [pkePartyPort, WordPort.party]; enc_len
      exact h1.trans hpLen
    split_ifs
    · exact ⟨hs, by change ([] : List Bool).length ≤ _; simp, by dsimp only; omega⟩
    · obtain ⟨hb, hr, hc, ht⟩ := corePartyStep_bound hs (E.validMsg κ) q.1 q.2 hqLen
      exact ⟨hb, by dsimp only; omega,
        (length_encCore_growth (s := s) (encCap := 0) hb (by omega) (by rw [ht]; simp)).trans
          (by omega)⟩
  · dsimp only [corePartyWordStep]
    cases hq : pkeRealNetPort.queryDecoder.decode w with
    | inr _ => exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
    | inl q =>
      dsimp only
      have hqLen : (pkeInputPort.query q.2).length ≤ inC := by
        rw [hq] at hnLen
        have h1 : (pkeInputPort.query q.2).length ≤ (pkeRealNetPort.query (.inl q)).length := by
          simp only [pkeRealNetPort, WordPort.sum, pkePartyPort, WordPort.party]; enc_len
        exact h1.trans hnLen
      split_ifs
      · obtain ⟨hb, hr, hc, ht⟩ := corePartyStep_bound hs (E.validMsg κ) q.1 q.2 hqLen
        have hr' : (pkeRealNetPort.reply (.inl (corePartyStep (E.validMsg κ)
            q.1 q.2 s).1)).length =
            (pkePartyPort.reply (corePartyStep (E.validMsg κ) q.1 q.2 s).1).length + 1 := rfl
        exact ⟨hb, by dsimp only; omega,
          (length_encCore_growth (s := s) (encCap := 0) hb (by omega) (by rw [ht]; simp)).trans
            (by omega)⟩
      · exact ⟨hs, by change [false].length ≤ _; simp, by dsimp only; omega⟩

/-- Uniform polynomial field-capacity and additive encoded-state growth bounds for `coreExecStep`.
-/
theorem coreExecStep_bound_and_growth {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    ∃ (inPoly : ℕ → ℕ) (outPoly : ℕ → ℕ → ℕ → ℕ),
      PolynomiallyBounded inPoly ∧
      PolyBounded (fun (⟨⟨κ, pkL⟩, inC⟩ : (ℕ × ℕ) × ℕ) => κ + pkL + inC)
        (fun ⟨⟨κ, pkL⟩, inC⟩ => outPoly κ pkL inC) ∧
      ∀ (κ : ℕ) (pk : List Bool) (useDummy : Bool) (cap inC outC : ℕ)
        (req : pkeExecWire.Channel × List Bool) (s : CorePKEState),
        req.2.length ≤ cap → inPoly cap ≤ inC → outPoly κ pk.length inC ≤ outC →
        CoreBound inC outC s →
        ∀ res ∈ OracleComp.support (coreExecStep E C decBound κ pk useDummy req s),
          CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
          (encCorePKEState res.2).length ≤ (encCorePKEState s).length +
            (10 * inC + 8 * outC + 40) := by
  obtain ⟨cp, dp, hcp⟩ :=
    pkePartyPort.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cn, dn, hcn⟩ :=
    pkeRealNetPort.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cdm, ddm, hcdm⟩ := hLeak.dummy.polyBounded_length.exists_le
  obtain ⟨ce, de, hce⟩ := hPPT.encrypt.length_le
  obtain ⟨cdb, ddb, hcdb⟩ := hdecB.polyBounded_length.exists_le
  obtain ⟨cdo, ddo, hcdo⟩ :=
    (Decoder.option Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  let inPoly (cap : ℕ) := cp * (cap + 1) ^ dp + cn * (cap + 1) ^ dn
  let dumCap (κ inC : ℕ) := inC + cdm * (2 * κ + inC + 3) ^ ddm
  let encCap (κ inC : ℕ) := ce * (2 * κ + 2 * inC + dumCap κ inC + 4) ^ de
  let decCap (κ inC : ℕ) := cdo * (cdb * (2 * κ + inC + 3) ^ ddb + 1) ^ ddo
  let outPoly (κ pkL inC : ℕ) := pkL + inC + encCap κ inC + decCap κ inC + 20
  refine ⟨inPoly, outPoly, by growth_poly, (PolyBounded.of_polynomiallyBounded_comp
      (show PolynomiallyBounded fun n => outPoly n n n by
        dsimp only [outPoly, encCap, dumCap, decCap]; fun_prop) .self).mono fun ⟨⟨_, _⟩, _⟩ => by
      dsimp only [outPoly, encCap, dumCap, decCap]; gcongr <;> omega, fun κ pk useDummy cap inC outC
        req s hreq hin hout hs res hres => ?_⟩
  have hpow : ∀ {x a b c d : ℕ}, x ≤ c * a ^ d → a ≤ b → x ≤ c * b ^ d :=
    fun hx hab => hx.trans (by gcongr)
  dsimp only [outPoly] at hout; unfold coreExecStep at hres; split_ifs at hres with hd0 hd1
  · refine coreDeliver0_bound hs (by omega) (by omega) (by omega) (fun c hc w => ?_) hres
    have hdb : decBound κ c ≤ cdb * (2 * κ + inC + 3) ^ ddb :=
      hpow (by simpa [length_encProd] using hcdb (κ, c)) (by omega)
    have hdo := hpow (by simpa using hcdo (List.take (decBound κ c) w))
      (show (List.take (decBound κ c) w).length + 1 ≤ cdb * (2 * κ + inC + 3) ^ ddb + 1 by
        have := List.length_take_le (decBound κ c) w; omega)
    dsimp only [decCap] at hout; omega
  · refine coreDeliver1_bound hs (fun pk' m msg c hpk' hm hmsg hc => ?_) hres
    have hml : msg.length ≤ dumCap κ inC := by
      rcases hmsg with rfl | rfl
      · dsimp only [dumCap]; omega
      · have : (E.dummy κ m).length ≤ cdm * (2 * κ + inC + 3) ^ ddm :=
          hpow (by simpa [length_encProd] using hcdm (κ, m)) (by omega)
        dsimp only [dumCap]; omega
    have hcl : c.length ≤ encCap κ inC :=
      hpow (by simpa [length_encProd] using hce (κ, pk', msg) c hc) (by omega)
    omega
  · supp_cases hres
    have hpLen : (pkePartyPort.query (pkePartyPort.queryDecoder.decode req.2)).length ≤ inC :=
      (hpow (by simpa using hcp req.2) (by omega)).trans (le_trans (Nat.le_add_right _ _) hin)
    have hnLen : (pkeRealNetPort.query (pkeRealNetPort.queryDecoder.decode req.2)).length ≤ inC :=
      (hpow (by simpa using hcn req.2) (by omega)).trans (le_trans (Nat.le_add_left _ _) hin)
    exact corePartyWordStep_bound hs hpLen hnLen

/-! ### Semantic evaluation helpers -/

/-- Exact single-step agreement between `coreExecStep` interpreted with decryption oracle `ext` and
`pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys)`. -/
theorem eval_coreExecStep (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (keys : List Bool × List Bool)
    (ext : Unit × List Bool → StateT Unit ProbComp (List Bool))
    (useDummy : Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool) (s : CorePKEState)
    (hdum : s.keyInstalled = true → ∀ pk' m, s.pending1 = some (pk', m) → keys.1 = pk' →
      useDummy = decide (s.encCount < split))
    (hext : ∀ c, s.pending0 = some (.decrypt c) → (s.table.lookup c).isSome = false →
      s.keyInstalled = true →
      ProbComp.eval (ext ((), c) ()) =
        PMF.pure (encSilentOption encBits (E.decrypt κ keys.2 c), ()))
    (hdb : ∀ c, (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) ext)
      (coreExecStep E C decBound κ keys.1 useDummy req s)).run ())).map Prod.fst =
      pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys) req s := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  rcases req with ⟨ch, w⟩
  rw [WordInterface.encodeOracle_apply]
  rcases pkeChan_eq ch with rfl | rfl
  · change _ = (coreHybridOracle E split κ C keys
      (Sum.inl (pkePartyPort.queryDecoder.decode w)) s).map fun p =>
      (pkePartyPort.reply p.1, p.2)
    unfold coreExecStep isDeliverReq corePartyWordStep coreHybridOracle coreProtocolStep
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [pkeEmptyPartyWord]
  · change _ = (coreHybridOracle E split κ C keys
      (Sum.inr (pkeRealNetPort.queryDecoder.decode w)) s).map fun p =>
      (pkeRealNetPort.reply p.1, p.2)
    cases hq : pkeRealNetPort.queryDecoder.decode w with
    | inl q =>
      unfold coreExecStep isDeliverReq corePartyWordStep coreHybridOracle coreProtocolStep
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [pkeEmptyNetPartyWord]
    | inr nq => cases nq with
      | deliver0 =>
        unfold coreExecStep isDeliverReq coreDeliver0 coreHybridOracle coreProtocolStep
        simp only [hq, pkeNetQEquiv, Equiv.coe_fn_mk, beq_self_eq_true, ↓reduceIte]
        rcases hp : s.pending0 with _ | (_ | c)
        · simp [pkeAckWord]
        · simp [pkeAckWord]
        · cases hlu : (s.table.lookup c).isSome with
          | true => simp [pkeAckWord, hlu]
          | false => cases hki : s.keyInstalled with
            | false => simp [pkeAckWord, hlu]
            | true =>
              simp only [hlu, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, hext c hp hlu hki, PMF.pure_map, Prod.map, id_eq,
                List.take_of_length_le (hdb c), (Decoder.option Decoder.bits).decode_enc]
              rfl
      | deliver1 =>
        unfold coreExecStep isDeliverReq coreDeliver1 coreHybridOracle coreProtocolStep
        have hbf : (true == false) = false := rfl
        simp only [hq, pkeNetQEquiv, Equiv.coe_fn_mk, hbf, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        rcases hp : s.pending1 with _ | ⟨pk', m⟩
        · simp [pkeAckWord]
        · by_cases hhon : (s.keyInstalled && (keys.1 == pk')) = true
          · obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon; have heq := eq_of_beq hpk
            simp only [hhon, ↓reduceIte, hdum hki pk' m hp heq, decide_eq_true_eq,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp]
            rfl
          · simp only [hhon, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_sample, PMF.map_comp]
            rfl

end Cslib.Crypto.Protocols.UC.UCPKEInternal
