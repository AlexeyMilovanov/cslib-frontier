/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PCG
public import CslibFrontier.Crypto.Protocols.VOLE.PCG
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Subfield-VOLE PCG with random global key and reverse-sampleable security

Instantiates the reverse-sampleable PCG framework (`CslibFrontier/Crypto/Computational/PCG.lean`,
Definitions 10–12 of [BoyleCouteauGilboaIshaiKohlScholl2019]) for `G_sVOLE` over `𝔽₂ ⊆ 𝔽₂^n`
(Fig. 3, §5.1, pp. 24–25, HAL `hal-03373123v1`), upgrading
`CslibFrontier/Crypto/Protocols/VOLE/PCG.lean` with uniform `Δ ← {0, 1}^n` in the receiver's seed,
polynomial-time expansion (`svoleExpandWord`), and Definition 12 `PCG.Secure` for both parties.

* **Corrupted sender (`σ = false`, `subfieldVOLEPCG_secureAt_false`):** replaces the `t` real
  sender DPF keys by uniform keys via `ComputationallyIndistinguishable.bind_replicate_bind`
  (decoupling `k₀` from `Δ`), swaps in a fresh uniform `Δ'`, and switches back to real `k₀` —
  filling the two-hop reduction omitted in the sketch on p. 25 of the paper.
* **Corrupted receiver (`σ = true`, `subfieldVOLEPCG_secureAt_true`):** replaces the `t` real
  receiver DPF keys by uniform keys while keeping `Δ` revealed in `k₁`, replaces `u = e · H` by
  uniform bits via `C.DualLPN`, and switches back to real receiver keys in `k₁`.

## Scope

Tracked under `#13167` and `#5293`: `subfieldVOLEPCG_secure` proves the Security half of Theorem 24
(regular weight-`t` noise of Remark 9, polynomially bounded `2 ^ C.blockDepth n`). `PCG.Correct`
(GGM-DPF full-domain pseudorandomness and Remark 8 full-rank of `C`) and silent random OT `G_OT`
(Fig. 4, Definition 25, Theorem 26) are left open under `#13167` and `#5293`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.svoleGenWord`, `Cslib.Crypto.Protocols.VOLE.svoleCompressWord`,
  `Cslib.Crypto.Protocols.VOLE.svoleExpandWord`, `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG`:
  word-level `G_sVOLE` seed generation, compression, expansion, and `PCG` bundle with uniform
  random `Δ`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.svoleCompressWord_eq_pcgCompress`,
  `Cslib.Crypto.Protocols.VOLE.eval_svoleGenWord`,
  `Cslib.Crypto.Protocols.VOLE.svoleExpandWord_of_seeds`,
  `Cslib.Crypto.Protocols.VOLE.svoleExpandWord_valid_of_mem_support`: word-to-typed bridges and
  exact word-level VOLE relation on every supported seed of `svoleGenWord`.
* `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_false`,
  `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_true`,
  `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secure`: Definition 12 PCG security steps toward
  Theorem 24 for both corrupted parties.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §4.1 (Definitions 10–12, pp. 17–18) and §5.1 (Fig. 3, Theorem 24, pp. 24–25, full
  version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability Turing.MultiTapeTM

/-! ### Word-level seed generation and polynomial-time local expansion -/

private def svoleKeyLen (C : RegularCode) (n : ℕ) : ℕ :=
  n + C.blockDepth n * (n + 2) + n

private noncomputable def svoleBlockGenWord (generator : List Bool → List Bool)
    (C : RegularCode) (n : ℕ) (delta : List Bool) : ProbComp (List Bool × List Bool) := do
  let point ← BitString.sampleList (C.blockDepth n)
  let (k0, k1) ← dpfGenPairWord generator n point delta
  return (k0 ++ point, k1)

/-- Word-level seed generation for `G_sVOLE` with uniform random `Δ`: returns `(k₀, k₁)` where
`k₀` flattens the `t` pairs `(senderKey_j ++ point_j)` and `k₁` is `Δ` followed by the `t`
flattened `receiverKey_j`. -/
noncomputable def svoleGenWord (generator : List Bool → List Bool)
    (C : RegularCode) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let delta ← BitString.sampleList n
  let blocks ← OracleComp.replicate (C.blocks n) (svoleBlockGenWord generator C n delta)
  return ((blocks.map Prod.fst).flatten, delta ++ (blocks.map Prod.snd).flatten)

private def svoleTermsWord (generator : List Bool → List Bool) (C : RegularCode)
    (b : Bool) (n : ℕ) (keys : List (List Bool)) : List (List Bool × List Bool) :=
  (List.range (C.blocks n)).flatMap fun j =>
    let key := keys.getD j []
    (BitString.enumList (C.blockDepth n)).map fun x =>
      (C.column n j x, dpfEvalWord generator n (C.blockDepth n) b key x)

/-- Word-level full-domain DPF evaluation compressed by the columns of `C`, returning `C.length n`
concatenated `n`-bit blocks (length `C.length n * n`). -/
def svoleCompressWord (generator : List Bool → List Bool) (C : RegularCode)
    (b : Bool) (n : ℕ) (keys : List (List Bool)) : List Bool :=
  let terms := svoleTermsWord generator C b n keys
  ((List.range (C.length n)).map fun m =>
    BitString.listXor n (terms.map fun p => if p.1.getD m false then p.2 else [])).flatten

/-- Word-level local expansion `Expand(σ, n, seed)` for `G_sVOLE`:
- `σ = false` (VOLE sender): parses `t` blocks `(senderKey_j, point_j)` and outputs `u ++ v`;
- `σ = true` (VOLE receiver): parses `Δ` and `t` `receiverKey_j` and outputs `Δ ++ w`. -/
def svoleExpandWord (generator : List Bool → List Bool) (C : RegularCode)
    (σ : Bool) (n : ℕ) (seed : List Bool) : List Bool :=
  let L := svoleKeyLen C n
  let d := C.blockDepth n
  if σ then
    let delta := seed.take n
    let keys := BitString.listRows (C.blocks n) L (seed.drop n)
    delta ++ svoleCompressWord generator C true n keys
  else
    let blocks := BitString.listRows (C.blocks n) (L + d) seed
    let keys := blocks.map (·.take L)
    let pts := blocks.map (·.drop L)
    C.syndrome n pts ++ svoleCompressWord generator C false n keys

/-- Uniform strict-PPT certificate for `svoleGenWord`. -/
@[program_certificate]
theorem isPPTOn_svoleGenWord {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) :
    IsPPTOn encUnary (encProd encBits encBits) (svoleGenWord generator C) := by
  have _ := isPPTOn_dpfGenPairWord hgen
  have _ := hC.blocks
  have _ := hC.blockDepth
  realize_ppt [svoleGenWord, svoleBlockGenWord]

private theorem svoleTermsWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (b : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => svoleTermsWord generator C b p.1 p.2)
      (encProd encUnary (encList encBits)) (encList (encProd encBits encBits)) := by
  have hfst : PolyBounded (fun p : ℕ × List (List Bool) =>
      (encProd encUnary (encList encBits) p).length) Prod.fst :=
    ⟨id, PolynomiallyBounded.id, fun p => by
      simp only [id_eq, length_encProd, encUnary_apply, List.length_replicate]
      omega⟩
  have henum : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => BitString.enumList (C.blockDepth p.1))
      (encProd encUnary (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded
      (hC.blockDepth.comp (ComputableInPolyTime.fst' .id'))
      ((PolyBounded.of_polynomiallyBounded id hblockLen).comp hfst)
  have _ := dpfEvalWord_polyTime hgen b
  have ⟨_, _, _, _⟩ := hC
  refine ComputableInPolyTime.flatMapWithInput (by realize_ppt) ?_
  have _ := henum.comp (ComputableInPolyTime.fst' (enc₂ := encUnary) .id')
  realize_ppt

private theorem svoleCompressWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (b : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => svoleCompressWord generator C b p.1 p.2)
      (encProd encUnary (encList encBits)) encBits := by
  have _ := svoleTermsWord_polyTime hgen hC hblockLen b
  have _ := hC.length
  realize_ppt [svoleCompressWord]

/-- Polynomial-time certificate for `svoleExpandWord`. -/
theorem svoleExpandWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (σ : Bool) :
    ComputableInPolyTime (fun p : ℕ × List Bool => svoleExpandWord generator C σ p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := svoleCompressWord_polyTime hgen hC hblockLen false
  have _ := svoleCompressWord_polyTime hgen hC hblockLen true
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.syndrome
  cases σ <;> realize_ppt [svoleExpandWord, svoleKeyLen]

/-- Subfield-VOLE PCG ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3) packaged as a
`PCG (subfieldVOLECorrelation C.length hC.length)`. -/
@[expose] noncomputable def subfieldVOLEPCG {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    PCG (subfieldVOLECorrelation C.length hC.length) where
  gen := svoleGenWord generator C
  isPPT_gen := isPPTOn_svoleGenWord hgen hC
  expand := svoleExpandWord generator C
  polyTime_expand := svoleExpandWord_polyTime hgen hC hblockLen

/-! ### Exact word-level subfield-VOLE validity -/

/-- Word-level full-domain DPF compression matches `pcgCompress` on encoded keys. -/
theorem svoleCompressWord_eq_pcgCompress (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (b : Bool) (n : ℕ)
    (keys : Fin (C.blocks n) → DPFTreeKey n (C.blockDepth n) (BitString n)) :
    svoleCompressWord generator C b n (List.ofFn fun j => encodeDPFTreeKey (keys j)) =
      (List.ofFn fun m : Fin (C.length n) =>
        List.ofFn (pcgCompress (pcgCode C n)
          (fun j x => (treeDPF (wordPRG generator n) id).eval b (keys j) x) m)).flatten := by
  dsimp only [svoleCompressWord, svoleTermsWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro m hm _
  have hm' : m < C.length n := by simpa using hm
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  set ws := List.map (fun p : List Bool × List Bool => if p.1.getD m false then p.2 else [])
    ((List.range (C.blocks n)).flatMap fun j =>
      (BitString.enumList (C.blockDepth n)).map fun x =>
        (C.column n j x, dpfEvalWord generator n (C.blockDepth n) b
          ((List.ofFn fun k => encodeDPFTreeKey (keys k)).getD j []) x))
  have hxor : BitString.listXor n ws = List.ofFn (ws.map (BitString.ofList n)).sum := by
    have h1 := BitString.listXor_eq_ofFn_sum n (fun i : Fin ws.length => ws[i.val])
    rw [List.ofFn_getElem, ← List.sum_ofFn] at h1
    simpa [List.ofFn_getElem_eq_map] using h1
  rw [hxor]
  congr 1
  simp only [ws, List.map_map, List.map_flatMap, Function.comp_def]
  rw [show ((List.range (C.blocks n)).flatMap _) = ((List.range (C.blocks n)).map _).flatten from
    rfl, List.sum_flatten, pcgCompress, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  have hj' : j < C.blocks n := by simpa using hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hmap : List.map (fun x => BitString.ofList n (if (C.column n j x).getD m false then
        dpfEvalWord generator n (C.blockDepth n) b
          ((List.ofFn fun k => encodeDPFTreeKey (keys k)).getD j []) x else []))
      (BitString.enumList (C.blockDepth n)) =
      (BitString.enum (C.blockDepth n)).map fun x =>
        if pcgCode C n ⟨j, hj'⟩ x ⟨m, hm'⟩ then
          (treeDPF (wordPRG generator n) id).eval b (keys ⟨j, hj'⟩) x else 0 := by
    rw [BitString.enumList_eq_map_ofFn, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj',
      ↓reduceDIte, Option.getD_some, pcgCode]
    split_ifs
    · rw [dpfEvalWord_eq generator hlen, BitString.ofList_ofFn]
    · ext i
      rfl
  have hall : (BitString.enum (C.blockDepth n)).toFinset = Finset.univ := by
    ext x
    simp
  rw [hmap, ← List.sum_toFinset _ (BitString.nodup_enum (C.blockDepth n)), hall]

/-- Word-level `svoleGenWord` denotes the encoded seed distribution of `pcgGen`. -/
theorem eval_svoleGenWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (n : ℕ) :
    ProbComp.eval (svoleGenWord generator C n) =
      (ProbComp.eval (pcgGen (wordPRG generator n) (C.blocks n) (d := C.blockDepth n))).map
        fun s => (pcgSenderSeedWord s, List.ofFn s.delta ++ pcgReceiverKeyWord s) := by
  have hblk (Δ : BitString n) :
      ProbComp.eval (svoleBlockGenWord generator C n (List.ofFn Δ)) =
        (ProbComp.eval (pcgBlockGen (wordPRG generator n) (d := C.blockDepth n) Δ)).map
          fun blk => (encodeDPFTreeKey blk.senderKey ++ List.ofFn blk.point,
            encodeDPFTreeKey blk.receiverKey) := by
    simp only [svoleBlockGenWord, pcgBlockGen, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, BitString.uniformList, PMF.bind_map]
    refine congrArg _ (funext fun pt => ?_)
    dsimp only [Function.comp_def]
    rw [eval_dpfGenPairWord generator hlen n (C.blockDepth n) (List.ofFn pt) (List.ofFn Δ)
      (by simp) (by simp), BitString.ofList_ofFn, BitString.ofList_ofFn, PMF.bind_map]
    simp [PMF.pure_map, Function.comp_def]
  simp only [svoleGenWord, pcgGen, pcgGenWithDelta, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, BitString.uniformList, PMF.bind_map]
  refine congrArg _ (funext fun Δ => ?_)
  dsimp only [Function.comp_def]
  rw [ProbComp.eval_replicate_map (hblk Δ) (C.blocks n), ← OracleComp.map_ofFn_replicateFin,
    ProbComp.eval_map, PMF.bind_map, PMF.bind_map]
  exact congrArg _ (funext fun blks => by
    simp [pcgSenderSeedWord, pcgReceiverKeyWord, PMF.pure_map, Function.comp_def, List.map_ofFn])

/-- Word-level `svoleExpandWord` on encoded `PCGSeeds` matches `pcgExpand`. -/
theorem svoleExpandWord_of_seeds (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (n : ℕ)
    (s : PCGSeeds n (C.blockDepth n) (C.blocks n)) :
    let ex := pcgExpand (wordPRG generator n) (pcgCode C n) s
    svoleExpandWord generator C false n (pcgSenderSeedWord s) =
        List.ofFn (pcgSenderBits (pcgCode C n) s) ++
          (List.ofFn fun m => List.ofFn (ex.v m)).flatten ∧
      svoleExpandWord generator C true n (List.ofFn s.delta ++ pcgReceiverKeyWord s) =
        List.ofFn s.delta ++ (List.ofFn fun m => List.ofFn (ex.w m)).flatten := by
  intro ex
  let row (j : Fin (C.blocks n)) :=
    encodeDPFTreeKey (s.blocks j).senderKey ++ List.ofFn (s.blocks j).point
  have hblks : BitString.listRows (C.blocks n) (svoleKeyLen C n + C.blockDepth n)
      (pcgSenderSeedWord s) = List.ofFn row := by
    simpa [pcgSenderSeedWord] using BitString.listRows_flatten (width := svoleKeyLen C n +
      C.blockDepth n) (List.ofFn row) fun w hw => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
        simp [row, length_encodeDPFTreeKey, svoleKeyLen]
  have hk0 : (List.ofFn row).map (·.take (svoleKeyLen C n)) =
      List.ofFn fun j => encodeDPFTreeKey (s.blocks j).senderKey := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => List.take_left' (length_encodeDPFTreeKey _))
  have hpts : (List.ofFn row).map (·.drop (svoleKeyLen C n)) =
      List.ofFn fun j => List.ofFn (s.blocks j).point := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => List.drop_left' (length_encodeDPFTreeKey _))
  have hk1 : BitString.listRows (C.blocks n) (svoleKeyLen C n)
      ((List.ofFn s.delta ++ pcgReceiverKeyWord s).drop n) =
      List.ofFn fun j => encodeDPFTreeKey (s.blocks j).receiverKey := by
    rw [List.drop_left' (by simp : (List.ofFn s.delta).length = n)]
    simpa [pcgReceiverKeyWord] using BitString.listRows_flatten (width := svoleKeyLen C n)
      (List.ofFn fun j => encodeDPFTreeKey (s.blocks j).receiverKey) fun w hw => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
        exact length_encodeDPFTreeKey _
  refine ⟨?_, ?_⟩
  · dsimp only [svoleExpandWord, Bool.false_eq_true, ↓reduceIte]
    rw [hblks, hk0, hpts, C.syndrome_ofFn, svoleCompressWord_eq_pcgCompress generator hlen]
    rfl
  · dsimp only [svoleExpandWord, ↓reduceIte]
    rw [List.take_left' (by simp : (List.ofFn s.delta).length = n), hk1,
      svoleCompressWord_eq_pcgCompress generator hlen]
    rfl

/-- Exact word-level subfield-VOLE validity: on every seed pair `(k₀, k₁)` in the support of
`svoleGenWord`, the expanded words satisfy `w = subfieldVOLEMask n M u v Δ` and
`v = subfieldVOLEMask n M u w Δ`. -/
theorem svoleExpandWord_valid_of_mem_support (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (n : ℕ)
    {k0 k1 : List Bool} (hmem : (k0, k1) ∈ (ProbComp.eval (svoleGenWord generator C n)).support) :
    let r0 := svoleExpandWord generator C false n k0
    let r1 := svoleExpandWord generator C true n k1
    let u := r0.take (C.length n)
    let v := r0.drop (C.length n)
    let delta := r1.take n
    let w := r1.drop n
    r1 = delta ++ subfieldVOLEMask n (C.length n) u v delta ∧
      r0 = u ++ subfieldVOLEMask n (C.length n) u w delta := by
  rw [eval_svoleGenWord generator hlen, PMF.mem_support_map_iff] at hmem
  obtain ⟨s, hs, hpair⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  set ex := pcgExpand (wordPRG generator n) (pcgCode C n) s
  set vs := (List.ofFn fun m => List.ofFn (ex.v m)).flatten
  have hvalid := pcgExpand_valid_of_mem_support (pcgCode C n) hs
  obtain ⟨hr0, hr1⟩ := svoleExpandWord_of_seeds generator hlen C n s
  have hw_mask : (List.ofFn fun m => List.ofFn (ex.w m)).flatten =
      subfieldVOLEMask n (C.length n) (List.ofFn (pcgSenderBits (pcgCode C n) s)) vs
        (List.ofFn s.delta) := by
    dsimp only [subfieldVOLEMask]
    congr 1
    apply List.ext_getElem (by simp)
    intro m hm _
    have hm' : m < C.length n := by simpa using hm
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hm', ↓reduceDIte, Option.getD_some]
    have hrow_v : BitString.listRow n m vs = List.ofFn (ex.v ⟨m, hm'⟩) :=
      BitString.listRow_flatten_ofFn (fun k => List.ofFn (ex.v k)) (fun _ => by simp) ⟨m, hm'⟩
    rw [hrow_v]
    cases hb : pcgSenderBits (pcgCode C n) s ⟨m, hm'⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hvalid ⟨m, hm'⟩, show ex.u ⟨m, hm'⟩ = 0 from funext fun _ => hb, zero_mul, zero_add]
    · simp only [↓reduceIte, BitString.listXor_pair, BitString.ofList_ofFn]
      rw [hvalid ⟨m, hm'⟩, show ex.u ⟨m, hm'⟩ = 1 from funext fun _ => hb, one_mul, add_comm]
      rfl
  have hv_len : vs.length = C.length n * n := by
    simp [vs, List.length_flatten, List.map_ofFn, Function.comp_def]
  dsimp only
  rw [hr0, hr1, List.take_left' (by simp : (List.ofFn (pcgSenderBits (pcgCode C n) s)).length =
      C.length n),
    List.drop_left' (by simp : (List.ofFn (pcgSenderBits (pcgCode C n) s)).length = C.length n),
    List.take_left' (by simp : (List.ofFn s.delta).length = n),
    List.drop_left' (by simp : (List.ofFn s.delta).length = n)]
  exact ⟨by rw [hw_mask], by rw [hw_mask, subfieldVOLEMask_involutive _ hv_len]⟩

/-! ### Definition 12 PCG security for both corrupted parties (BCGIKS '19 Theorem 24 Security) -/

private noncomputable def svoleSingleBlock (generator : List Bool → List Bool)
    (C : RegularCode) (b : Bool) (n : ℕ) (delta : List Bool) : ProbComp (List Bool) := do
  let point ← BitString.sampleList (C.blockDepth n)
  let (k0, k1) ← dpfGenPairWord generator n point delta
  return (if b then k1 else k0) ++ point

private noncomputable def svoleIdealBlock (C : RegularCode) (n : ℕ) :
    ProbComp (List Bool) := do
  let point ← BitString.sampleList (C.blockDepth n)
  let key ← BitString.sampleList (svoleKeyLen C n)
  return key ++ point

private noncomputable def svoleRun (C : RegularCode)
    (blk : ℕ → List Bool → ProbComp (List Bool))
    (proc : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let delta ← BitString.sampleList n
    let xs ← OracleComp.replicate (C.blocks n) (blk n delta)
    proc n delta xs

private theorem eval_svoleSingleBlock_eq_sampled (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (b : Bool) (n : ℕ) :
    let L := svoleKeyLen C n
    let sample : ℕ → ProbComp (List Bool) := fun k => do
      let delta ← BitString.sampleList k
      let pt ← BitString.sampleList (C.blockDepth k)
      return delta ++ pt
    (ProbComp.eval (treeDPFSampledKeyWord generator b sample (fun k r => r.drop k)
        (fun k r => r.take k) (fun _ r => r) n)).map
        (fun w => encProd encBits encBits ((w.drop L).take n, w.take L ++ w.drop (L + n))) =
      ProbComp.eval (do
        let delta ← BitString.sampleList n
        let x ← svoleSingleBlock generator C b n delta
        return encProd encBits encBits (delta, x)) := by
  simp only [treeDPFSampledKeyWord, svoleSingleBlock, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun delta hdelta =>
    PMF.bind_congr_on_support _ _ _ fun pt hpt => ?_
  have hd := BitString.length_of_mem_support_uniformList hdelta
  have hp := BitString.length_of_mem_support_uniformList hpt
  rw [List.drop_left' hd, List.take_left' hd, eval_treeDPFKeyWord generator hlen b _ _ n _ hp hd,
    eval_dpfGenPairWord generator hlen n (C.blockDepth n) pt delta hp hd,
    eval_treeDPFKeyProg, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ks _ => ?_
  have hk := length_encodeDPFTreeKey (if b then ks.2 else ks.1)
  simp only [PMF.pure_map, Function.comp_def, Prod.map, svoleKeyLen, List.take_left' hk,
    List.drop_left' hk, List.take_left' hd]
  rw [← List.append_assoc, List.drop_left' (by simp [hk, hd]), apply_ite encodeDPFTreeKey]

private theorem svoleReplicate_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hC : C.IsEfficient) (b : Bool)
    {process : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)}
    (hproc : IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encBits
      fun p => process p.1 p.2.1 p.2.2) :
    ComputationallyIndistinguishable
      (svoleRun C (svoleSingleBlock generator C b) process)
      (svoleRun C (fun n _ => svoleIdealBlock C n) process) := by
  let sample : ℕ → ProbComp (List Bool) := fun k => do
    let delta ← BitString.sampleList k
    let pt ← BitString.sampleList (C.blockDepth k)
    return delta ++ pt
  have hmem_sample {k r} (hr : r ∈ (ProbComp.eval (sample k)).support) :
      ∃ delta pt, delta.length = k ∧ pt.length = C.blockDepth k ∧ r = delta ++ pt := by
    dsimp only [sample] at hr
    supp_cases hr with ⟨delta, hdelta, pt, hpt, rfl⟩
    rw [BitString.eval_sampleList] at hdelta hpt
    exact ⟨delta, pt, BitString.length_of_mem_support_uniformList hdelta,
      BitString.length_of_mem_support_uniformList hpt, rfl⟩
  have _ := hC.blockDepth
  have hdpf := treeDPF_word_indistinguishable_of_sampler hprg b (depth := C.blockDepth)
    (sample := sample) (point := fun k r => r.drop k) (payload := fun k r => r.take k)
    (aux := fun _ r => r) (by realize_ppt [sample]) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
    (fun k r hr => by
      obtain ⟨_, _, hd, hp, rfl⟩ := hmem_sample hr
      simpa [hd] using hp)
    (fun k r hr => by
      obtain ⟨_, _, hd, _, rfl⟩ := hmem_sample hr
      simp [hd])
  let post : ℕ → List Bool → List Bool := fun k w =>
    let L := svoleKeyLen C k
    encProd encBits encBits ((w.drop L).take k, w.take L ++ w.drop (L + k))
  have hsingle := hdpf.map (f := post) (by realize_ppt [post, svoleKeyLen])
  have hL : (fun n => (ProbComp.eval (treeDPFSampledKeyWord generator b sample
      (fun k r => r.drop k) (fun k r => r.take k) (fun _ r => r) n)).map (post n)) =
      fun n => ProbComp.eval do
        let delta ← BitString.sampleList n
        let x ← svoleSingleBlock generator C b n delta
        return encProd encBits encBits (delta, x) :=
    funext fun n => eval_svoleSingleBlock_eq_sampled generator hprg.length_eq C b n
  have hR : (fun n => (ProbComp.eval do
      let r ← sample n
      let key ← BitString.sampleList (n + C.blockDepth n * (n + 2) + n)
      return key ++ r).map (post n)) =
      fun n => ProbComp.eval do
        let delta ← BitString.sampleList n
        let x ← svoleIdealBlock C n
        return encProd encBits encBits (delta, x) := by
    funext n
    simp only [sample, svoleIdealBlock, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun delta hdelta => ?_
    have hd := BitString.length_of_mem_support_uniformList hdelta
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pt _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
    have hk : key.length = svoleKeyLen C n := BitString.length_of_mem_support_uniformList hkey
    dsimp only [post]
    rw [List.take_left' hk, List.drop_left' hk, List.take_left' hd, ← List.append_assoc,
      List.drop_left' (by simp [hk, hd])]
  rw [hL, hR] at hsingle
  have _ := isPPTOn_dpfGenPairWord hprg.polyTime
  exact ComputationallyIndistinguishable.bind_replicate_bind
    (repl := fun n _ => svoleIdealBlock C n) (by realize_ppt [svoleSingleBlock])
    (by realize_ppt [svoleIdealBlock, svoleKeyLen]) hsingle hC.blocks hproc

private theorem eval_replicate_svoleSingleBlock (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (b : Bool) (n : ℕ)
    {delta : List Bool} (hd : delta.length = n) :
    ProbComp.eval (OracleComp.replicate (C.blocks n) (svoleSingleBlock generator C b n delta)) =
      (ProbComp.eval (OracleComp.replicate (C.blocks n)
        (svoleBlockGenWord generator C n delta))).map fun blks =>
          blks.map fun p => if b then p.2 ++ p.1.drop (svoleKeyLen C n) else p.1 := by
  have h1 : ProbComp.eval (svoleSingleBlock generator C b n delta) =
      (ProbComp.eval (svoleBlockGenWord generator C n delta)).map fun p =>
        if b then p.2 ++ p.1.drop (svoleKeyLen C n) else p.1 := by
    simp only [svoleSingleBlock, svoleBlockGenWord, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pt hpt => ?_
    have hpt_len := BitString.length_of_mem_support_uniformList hpt
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ks hks => ?_
    cases b
    · rfl
    · rw [eval_dpfGenPairWord generator hlen n (C.blockDepth n) pt delta hpt_len hd,
        PMF.mem_support_map_iff] at hks
      obtain ⟨⟨k0, k1⟩, _, rfl⟩ := hks
      simp only [↓reduceIte, Prod.map]
      rw [svoleKeyLen, List.drop_left' (length_encodeDPFTreeKey k0)]
  exact ProbComp.eval_replicate_map h1 (C.blocks n)

private theorem eval_svoleRun_singleBlock (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (b : Bool) (n : ℕ)
    (proc : ℕ → List Bool → List (List Bool) → ProbComp (List Bool))
    (g : List Bool × List Bool → PMF (List Bool))
    (hfg : ∀ delta blks, delta.length = n →
      blks ∈ (ProbComp.eval (OracleComp.replicate (C.blocks n)
        (svoleBlockGenWord generator C n delta))).support →
      ((blks.map Prod.fst).flatten, delta ++ (blks.map Prod.snd).flatten) ∈
        (ProbComp.eval (svoleGenWord generator C n)).support →
      (svoleExpandWord generator C true n (delta ++ (blks.map Prod.snd).flatten)).take n = delta →
      ProbComp.eval (proc n delta (blks.map fun p =>
          if b then p.2 ++ p.1.drop (svoleKeyLen C n) else p.1)) =
        g ((blks.map Prod.fst).flatten, delta ++ (blks.map Prod.snd).flatten)) :
    svoleRun C (svoleSingleBlock generator C b) proc n =
      (ProbComp.eval (svoleGenWord generator C n)).bind g := by
  simp only [svoleRun, svoleGenWord, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun delta hdelta => ?_
  have hd_len := BitString.length_of_mem_support_uniformList hdelta
  rw [eval_replicate_svoleSingleBlock generator hlen C b n hd_len, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun blks hblks => ?_
  refine hfg delta blks hd_len hblks ?_ (by simp [svoleExpandWord, List.take_left' hd_len])
  simp only [svoleGenWord, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨delta, hdelta, blks, hblks, rfl⟩

/-- Corrupted-sender (`σ = false`) step toward [BoyleCouteauGilboaIshaiKohlScholl2019],
Theorem 24 (Security half only, not the full cited result; `#13167`, `#5293`). The sender's seed
`k₀` together with the receiver's expanded output `(Δ, w)` is computationally indistinguishable from
`k₀` together with `(Δ', v ⊕ u · Δ')` for a fresh uniform `Δ'`. Full Theorem 24 (`PCG.Correct` /
`PCG.IsSecure`) remains open under `#13167`, `#5293`. -/
theorem subfieldVOLEPCG_secureAt_false {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    (subfieldVOLEPCG hprg.polyTime hC hblockLen).SecureAt false := by
  let mkView (n : ℕ) (delta : List Bool) (xs : List (List Bool)) : List Bool :=
    let k0 := xs.flatten
    let r0 := svoleExpandWord generator C false n k0
    encProd encBits encBits (k0, delta ++
      subfieldVOLEMask n (C.length n) (r0.take (C.length n)) (r0.drop (C.length n)) delta)
  let procReal (n : ℕ) (delta : List Bool) (xs : List (List Bool)) : ProbComp (List Bool) :=
    pure (mkView n delta xs)
  let procIdeal (n : ℕ) (_delta : List Bool) (xs : List (List Bool)) : ProbComp (List Bool) := do
    let delta' ← BitString.sampleList n
    return mkView n delta' xs
  have _ := svoleExpandWord_polyTime hprg.polyTime hC hblockLen false
  have _ := hC.length
  have h1 := svoleReplicate_indistinguishable hprg hC false (process := procReal)
    (by realize_ppt [procReal, mkView])
  have h2 := (svoleReplicate_indistinguishable hprg hC false (process := procIdeal)
    (by realize_ppt [procIdeal, mkView])).symm
  have hmid : svoleRun C (fun n _ => svoleIdealBlock C n) procReal =
      svoleRun C (fun n _ => svoleIdealBlock C n) procIdeal := by
    funext n
    simp only [svoleRun, procReal, procIdeal, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    rw [PMF.bind_const, PMF.bind_comm]
  have hL : svoleRun C (svoleSingleBlock generator C false) procReal =
      (subfieldVOLEPCG hprg.polyTime hC hblockLen).realView false := by
    funext n
    rw [PCG.realView, PMF.map]
    refine eval_svoleRun_singleBlock generator hprg.length_eq C false n procReal _
      fun delta blks _ _ hmem htd => ?_
    have hval := (svoleExpandWord_valid_of_mem_support generator hprg.length_eq C n hmem).1
    rw [htd] at hval
    simp only [subfieldVOLEPCG, procReal, mkView, ProbComp.eval_pure, Bool.false_eq_true,
      ↓reduceIte, Function.comp_def, ← hval]
  have hR : svoleRun C (svoleSingleBlock generator C false) procIdeal =
      (subfieldVOLEPCG hprg.polyTime hC hblockLen).idealView false := by
    funext n
    simp only [PCG.idealView, subfieldVOLEPCG, subfieldVOLECorrelation_rsample, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    exact eval_svoleRun_singleBlock generator hprg.length_eq C false n procIdeal _
      fun _ _ _ _ _ _ => by simp [procIdeal, mkView, PMF.map, Function.comp_def]
  rw [PCG.SecureAt, ← hL, ← hR]
  exact h1.trans (hmid ▸ h2)

private theorem eval_replicate_svoleIdealBlock_bind {α : Type} (C : RegularCode) (n : ℕ)
    (f : List (List Bool) → List (List Bool) → PMF α) :
    (ProbComp.eval (OracleComp.replicate (C.blocks n) (svoleIdealBlock C n))).bind
      (fun xs => f (xs.map (·.take (svoleKeyLen C n))) (xs.map (·.drop (svoleKeyLen C n)))) =
    (ProbComp.eval (OracleComp.replicate (C.blocks n)
      (BitString.sampleList (svoleKeyLen C n)))).bind fun keys =>
        (ProbComp.eval (OracleComp.replicate (C.blocks n)
          (BitString.sampleList (C.blockDepth n)))).bind fun pts => f keys pts := by
  have h := congrArg (fun d => d.bind fun kp => f kp.1 kp.2)
    (eval_replicate_append_split (BitString.sampleList (C.blockDepth n))
      (BitString.sampleList (svoleKeyLen C n)) (svoleKeyLen C n)
      (fun _ hk => BitString.length_of_mem_support_uniformList
        (by simpa only [BitString.eval_sampleList] using hk)) (C.blocks n))
  simpa only [svoleIdealBlock, PMF.bind_map, PMF.bind_bind, Function.comp_def] using h

private theorem svoleTrue_real_ideal_eq (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (C : RegularCode) (n : ℕ)
    {delta : List Bool} (hd : delta.length = n) {blks : List (List Bool × List Bool)}
    (hblks : blks ∈ (ProbComp.eval (OracleComp.replicate (C.blocks n)
      (svoleBlockGenWord generator C n delta))).support) :
    let L := svoleKeyLen C n
    let xs := blks.map fun p => p.2 ++ p.1.drop L
    xs.map (·.take L) = blks.map Prod.snd ∧
      C.syndrome n (xs.map (·.drop L)) =
        (svoleExpandWord generator C false n (blks.map Prod.fst).flatten).take (C.length n) := by
  intro L xs
  obtain ⟨hblks_len, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hblks
  have hall (p : List Bool × List Bool) (hp : p ∈ blks) :
      p.1.length = L + C.blockDepth n ∧ p.2.length = L := by
    have hps := hmem p hp
    supp_cases hps [svoleBlockGenWord] with ⟨pt, hpt, ks, hks, rfl⟩
    have hpt_len := BitString.length_of_mem_support_uniformList (by simpa using hpt)
    rw [eval_dpfGenPairWord generator hlen n (C.blockDepth n) pt delta hpt_len hd,
      PMF.mem_support_map_iff] at hks
    rcases hks with ⟨⟨k0, k1⟩, _, rfl⟩
    simp [Prod.map, length_encodeDPFTreeKey, hpt_len, L, svoleKeyLen]
  have hrows : BitString.listRows (C.blocks n) (L + C.blockDepth n) (blks.map Prod.fst).flatten =
      blks.map Prod.fst := by
    simpa [hblks_len] using BitString.listRows_flatten (width := L + C.blockDepth n)
      (blks.map Prod.fst) fun w hw => by
        rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
        exact (hall p hp).1
  refine ⟨?_, ?_⟩
  · simpa [xs] using List.map_congr_left fun p hp =>
      List.take_left' (l₂ := p.1.drop L) (hall p hp).2
  · change C.syndrome n (xs.map (·.drop L)) =
      (C.syndrome n ((BitString.listRows (C.blocks n) (L + C.blockDepth n)
        (blks.map Prod.fst).flatten).map (·.drop L)) ++ _).take (C.length n)
    rw [hrows, List.take_left' (by simp [RegularCode.syndrome])]
    congr 1
    simpa [xs] using List.map_congr_left fun p hp =>
      List.drop_left' (l₂ := p.1.drop L) (hall p hp).2

private def svoleTrueView (generator : List Bool → List Bool) (C : RegularCode) (n : ℕ)
    (delta u : List Bool) (keys : List (List Bool)) : List Bool :=
  let k1 := delta ++ keys.flatten
  let w := (svoleExpandWord generator C true n k1).drop n
  encProd encBits encBits (k1, u ++ subfieldVOLEMask n (C.length n) u w delta)

/-- Corrupted-receiver (`σ = true`) step toward [BoyleCouteauGilboaIshaiKohlScholl2019],
Theorem 24 (Security half only, not the full cited result; `#13167`, `#5293`). Under a
length-doubling PRG and regular dual-LPN (`C.DualLPN`, Remark 9), the receiver's seed
`k₁ = (Δ, receiverKeys)` together with the sender's expanded output `(u, v)` is computationally
indistinguishable from `k₁` together with `(u', w ⊕ u' · Δ)` for uniform `u'`. Full Theorem 24
(`PCG.Correct` / `PCG.IsSecure`) remains open under `#13167`, `#5293`. -/
theorem subfieldVOLEPCG_secureAt_true {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hC : C.IsEfficient) (hLPN : C.DualLPN)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    (subfieldVOLEPCG hprg.polyTime hC hblockLen).SecureAt true := by
  let procReal (n : ℕ) (delta : List Bool) (xs : List (List Bool)) : ProbComp (List Bool) :=
    pure (svoleTrueView generator C n delta (C.syndrome n (xs.map (·.drop (svoleKeyLen C n))))
      (xs.map (·.take (svoleKeyLen C n))))
  let procIdeal (n : ℕ) (delta : List Bool) (xs : List (List Bool)) : ProbComp (List Bool) := do
    let u ← BitString.sampleList (C.length n)
    return svoleTrueView generator C n delta u (xs.map (·.take (svoleKeyLen C n)))
  let lpnPost (n : ℕ) (u : List Bool) : ProbComp (List Bool) := do
    let delta ← BitString.sampleList n
    let keys ← OracleComp.replicate (C.blocks n) (BitString.sampleList (svoleKeyLen C n))
    return svoleTrueView generator C n delta u keys
  have _ := svoleExpandWord_polyTime hprg.polyTime hC hblockLen true
  have ⟨_, _, _, _⟩ := hC
  have _ := hC.syndrome
  have h1 := svoleReplicate_indistinguishable hprg hC true (process := procReal)
    (by realize_ppt [procReal, svoleTrueView, svoleKeyLen])
  have h2 := ComputationallyIndistinguishable.bind hLPN (process := lpnPost)
    (by realize_ppt [lpnPost, svoleTrueView, svoleKeyLen])
  have h3 := (svoleReplicate_indistinguishable hprg hC true (process := procIdeal)
    (by realize_ppt [procIdeal, svoleTrueView, svoleKeyLen])).symm
  have hmid1 : svoleRun C (fun n _ => svoleIdealBlock C n) procReal =
      fun n => (ProbComp.eval (C.syndromeSample n)).bind fun u => ProbComp.eval (lpnPost n u) := by
    funext n
    simp only [svoleRun, procReal, lpnPost, RegularCode.syndromeSample, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    simp_rw [fun delta => eval_replicate_svoleIdealBlock_bind C n (f := fun keys pts =>
      PMF.pure (svoleTrueView generator C n delta (C.syndrome n pts) keys))]
    pmf_swap
  have hmid2 : (fun n => (BitString.uniformList (C.length n)).bind fun u =>
        ProbComp.eval (lpnPost n u)) = svoleRun C (fun n _ => svoleIdealBlock C n) procIdeal := by
    funext n
    simp only [svoleRun, procIdeal, lpnPost, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    simp_rw [fun delta => eval_replicate_svoleIdealBlock_bind C n (f := fun keys _ =>
      (BitString.uniformList (C.length n)).bind fun u =>
        PMF.pure (svoleTrueView generator C n delta u keys)), PMF.bind_const]
    pmf_swap
  have hL : svoleRun C (svoleSingleBlock generator C true) procReal =
      (subfieldVOLEPCG hprg.polyTime hC hblockLen).realView true := by
    funext n
    rw [PCG.realView, PMF.map]
    exact eval_svoleRun_singleBlock generator hprg.length_eq C true n procReal _
      fun delta blks hd hblks hmem htd => by
        obtain ⟨htake_k1, hsyn⟩ := svoleTrue_real_ideal_eq generator hprg.length_eq C n hd hblks
        have hval := (svoleExpandWord_valid_of_mem_support generator hprg.length_eq C n hmem).2
        simp only [subfieldVOLEPCG, procReal, svoleTrueView, ProbComp.eval_pure, ↓reduceIte,
          Function.comp_def, htake_k1, hsyn, ← htd ▸ hval]
  have hR : svoleRun C (svoleSingleBlock generator C true) procIdeal =
      (subfieldVOLEPCG hprg.polyTime hC hblockLen).idealView true := by
    funext n
    simp only [PCG.idealView, subfieldVOLEPCG, subfieldVOLECorrelation_rsample, ↓reduceIte,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    exact eval_svoleRun_singleBlock generator hprg.length_eq C true n procIdeal _
      fun delta blks hd hblks _ htd => by
        simp only [procIdeal, svoleTrueView, ProbComp.eval_bind, BitString.eval_sampleList,
          ProbComp.eval_pure, ↓reduceIte,
          (svoleTrue_real_ideal_eq generator hprg.length_eq C n hd hblks).1, htd]
  rw [PCG.SecureAt, ← hL, ← hR]
  exact h1.trans (hmid1.symm ▸ h2.trans (hmid2 ▸ h3))

/-- Step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 24 (Security half only, not the
full cited result; `#13167`, `#5293`): `subfieldVOLEPCG` satisfies Definition 12 `PCG.Secure`
against both a corrupted sender (`false`) and a corrupted receiver (`true`), with uniform random
`Δ` and regular noise of Remark 9.

Open gaps relative to Theorem 24 (`#13167`, `#5293`): `PCG.Correct` / `PCG.IsSecure` remain open,
the code `C` is a fixed efficient family with polynomially bounded `2 ^ C.blockDepth n`, and the
dual-LPN assumption uses regular weight-`t` noise (Remark 9) rather than `HW_t`. -/
theorem subfieldVOLEPCG_secure {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hC : C.IsEfficient) (hLPN : C.DualLPN)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    (subfieldVOLEPCG hprg.polyTime hC hblockLen).Secure := fun corrupt => by
  cases corrupt
  · exact subfieldVOLEPCG_secureAt_false hprg hC hblockLen
  · exact subfieldVOLEPCG_secureAt_true hprg hC hLPN hblockLen

end Cslib.Crypto.Protocols.VOLE
