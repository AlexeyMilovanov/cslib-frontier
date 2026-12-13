/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Languages.Electrical.NetlistPrint.Cards

/-!
# Printing netlists, with a round-trip theorem

A printer `Cslib.Electrical.Text.print` for the netlists read by
`Cslib.Electrical.Text.parse`, and the theorem that the reader reads back what the printer
writes: `parse (print P) = .ok P` for every `P` in the printable normal form
(`Cslib.Electrical.Text.parse_print`). This is one direction only: it is not proved here that
every netlist that `parse` returns is in the normal form, so the theorem applies to a netlist
once its normal form is checked (`isPrintable` is decidable; the tests check it for the RC
filter read from its text). With it, the guarantee of the end-to-end checker holds
for a netlist built in Lean from the acceptance of a certificate against its printed text, so
that for such netlists the reader drops out of the trusted base: what remains is this printer,
which writes one line per branch and per probe in the grammar of
`CslibFrontier.Languages.Electrical.NetlistText` (with decimal formatting in
`CslibFrontier.Languages.Electrical.NetlistPrint.Value` and card-level printing/parsing in
`CslibFrontier.Languages.Electrical.NetlistPrint.Cards`, both re-exported here).

**The text.** `print P` writes the title line `.title netlist`, then a line per branch,
`name n+ n- [nc+ nc-] [dc] value [ac]` (with `dc` for a source), a line `.probe v p q` or
`.probe i name` per probe, and `.end`. Nodes are written with their names in `P.nodeNames`
(`0` for the ground). A value `q` whose denominator divides a power of ten is written as the
integer `q 10ᵏ` followed by `e-k` (or as an integer).

**The normal form** (`Cslib.Electrical.Text.ParsedNetlist.isPrintable`) is the form the reader
is designed to produce (not proved here): the node names are well formed, not `0` and distinct
up to case, and the nodes are numbered in order of first appearance; the branch names are well
formed, distinct up to case, one per branch, and start with the letter of their element; the
input ports are numbered in the order of their sources; every value has a decimal expansion; and
every probe refers to an existing node or branch.

## Main definitions

* `Cslib.Electrical.Text.print`, `Cslib.Electrical.Text.printValue`.
* `Cslib.Electrical.Text.ParsedNetlist.isPrintable`.

## Main statements

* `Cslib.Electrical.Text.value?_printValue`: values are read back.
* `Cslib.Electrical.Text.parse_printCards`: the reader reads back printed cards before resolving
  their names (`Card.Printable`).
* `Cslib.Electrical.Text.parse_print`: the round trip.
* `Cslib.Electrical.Text.guarantee_of_checkText_print`: the end-to-end guarantee for a netlist
  from the acceptance of a certificate against its printed text.
-/

public section

namespace Cslib.Electrical.Text

/-! ### The printer -/

/-- The name of node `k`. -/
@[expose] def nodeName (names : List (List Char)) (k : ℕ) : List Char :=
  if k = 0 then ['0'] else names.getD (k - 1) []

/-- The value of an element. -/
@[expose] def elemValue : Element → ℚ
  | .resistor v | .capacitor v | .inductor v | .voltageSource v _ | .currentSource v _
  | .vccs v _ _ | .vcvs v _ _ => v

/-- The input port of an element. -/
@[expose] def elemInput : Element → Option ℕ
  | .voltageSource _ input | .currentSource _ input => input
  | _ => none

/-- The nodes of a branch: its terminals, then the control nodes of a controlled source. -/
@[expose] def branchNodes (br : Branch) : List ℕ :=
  br.pos :: br.neg :: match br.elem with
    | .vccs _ cp cn | .vcvs _ cp cn => [cp, cn]
    | _ => []

/-- The element card of a branch with name `name`. -/
@[expose] def branchCard (names : List (List Char)) (name : List Char) (br : Branch) : Card :=
  .element name ((branchNodes br).map (nodeName names)) (elemValue br.elem)
    (elemInput br.elem).isSome

/-- The card of a probe. -/
@[expose] def probeCardOf (P : ParsedNetlist) : Probe → Card
  | .voltage p q => .probeV (nodeName P.nodeNames p) (nodeName P.nodeNames q)
  | .current b => .probeI (P.branchNames.getD b [])

/-- The cards of a netlist: its branches, then its probes. -/
@[expose] def toCards (P : ParsedNetlist) : List Card :=
  List.zipWith (branchCard P.nodeNames) P.branchNames P.netlist.branches ++
    P.probes.map (probeCardOf P)

/-- **The printer.** -/
@[expose] def print (P : ParsedNetlist) : String := String.ofList (printCards (toCards P))

/-! ### The normal form -/

/-- The letter of an element. -/
@[expose] def elemLetter : Element → Char
  | .resistor _ => 'r' | .capacitor _ => 'c' | .inductor _ => 'l'
  | .voltageSource _ _ => 'v' | .currentSource _ _ => 'i' | .vccs _ _ _ => 'g'
  | .vcvs _ _ _ => 'e'

/-- The nonzero node numbers of the branches, in order. -/
@[expose] def nodeRefIdx (c : Netlist) : List ℕ :=
  c.branches.flatMap fun br => (branchNodes br).filter (· != 0)

/-- **The printable normal form**, the form the reader is designed to produce (that every parse
has it is not proved); see the module documentation. -/
@[expose] def ParsedNetlist.isPrintable (P : ParsedNetlist) : Bool :=
  P.netlist.nodes == P.nodeNames.length &&
    P.nodeNames.all (fun w => isNodeName w && w != ['0']) && (P.nodeNames.map lower).Nodup &&
    (nodeRefIdx P.netlist).eraseDups == List.range' 1 P.nodeNames.length &&
    P.branchNames.length == P.netlist.branches.length &&
    (List.zip P.branchNames P.netlist.branches).all (fun nb =>
      isName nb.1 && (nb.1.head?.map Char.toLower) == some (elemLetter nb.2.elem)) &&
    (P.branchNames.map lower).Nodup &&
    P.netlist.branches.filterMap (fun br => elemInput br.elem) == List.range P.netlist.inputs &&
    P.netlist.branches.all (fun br => isDecimal (elemValue br.elem)) &&
    P.probes.all (·.check P.netlist)

section RoundTrip


/-! ### Resolving the printed names -/

/-- `eraseDups` commutes with a map that is injective on the list. -/
private theorem eraseDups_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) : ∀ (l : List α), Set.InjOn f {x | x ∈ l} →
      (l.map f).eraseDups = l.eraseDups.map f
  | [], _ => rfl
  | a :: l, hf => by
    have hfil : (l.map f).filter (fun b => !b == f a) = (l.filter fun b => !b == a).map f := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun x hx => ?_
      simp only [Function.comp, Bool.not_inj_iff, beq_eq_beq]
      exact ⟨fun h => hf (List.mem_cons_of_mem _ hx) List.mem_cons_self h, fun h => h ▸ rfl⟩
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, hfil,
      eraseDups_map f _ fun x hx y hy => hf (List.mem_cons_of_mem _ (List.mem_of_mem_filter hx))
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hy))]
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem map_nodeName_range' (names : List (List Char)) :
    (List.range' 1 names.length).map (nodeName names) = names := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [nodeName, List.getD_eq_getElem?_getD, h₂]

private theorem nodeIndex_nodeName {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names) {k : ℕ} (hk : k ≤ names.length) :
    nodeIndex names (nodeName names k) = k := by
  rcases k with _ | k
  · rfl
  · have hk' : k < names.length := by omega
    have hne : names[k] ≠ ['0'] := fun h => h0 (h ▸ List.getElem_mem hk')
    simp [nodeName, nodeIndex, List.getD_eq_getElem?_getD, hk', hne, hnd.idxOf_getElem k hk']

private theorem nodeName_eq_zero {names : List (List Char)} (h0 : ['0'] ∉ names) {k : ℕ} :
    nodeName names k = ['0'] ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, nodeName]⟩
  by_contra hk
  simp only [nodeName, hk, ↓reduceIte, List.getD_eq_getElem?_getD] at h
  rcases hg : names[k - 1]? with _ | w
  · rw [hg] at h; simp at h
  · rw [hg, Option.getD_some] at h
    exact h0 (h ▸ List.mem_of_getElem? hg)

private theorem nodeName_injOn {names : List (List Char)} (hnd : names.Nodup) :
    Set.InjOn (nodeName names) {k | k ∈ List.range' 1 names.length} := by
  intro x hx y hy he
  simp only [Set.mem_ofPred_eq, List.mem_range'_1] at hx hy
  simp only [nodeName, show x ≠ 0 by omega, show y ≠ 0 by omega, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x - 1 < names.length by omega),
    List.getElem?_eq_getElem (show y - 1 < names.length by omega), Option.getD_some] at he
  have := (hnd.getElem_inj_iff).1 he
  omega

private theorem toBranch_branchCard {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names)
    {nm : List Char} {br : Branch} {k : ℕ} (hk : ∀ j ∈ branchNodes br, j ≤ names.length)
    (hl : (nm.headD 'x').toLower = elemLetter br.elem)
    (hin : ∀ j, elemInput br.elem = some j → j = k) :
    toBranch names k (branchCard names nm br) = br := by
  obtain ⟨pos, neg, elem⟩ := br
  have hp : nodeIndex names (nodeName names pos) = pos :=
    nodeIndex_nodeName hnd h0 (hk pos (by simp [branchNodes]))
  have hn : nodeIndex names (nodeName names neg) = neg :=
    nodeIndex_nodeName hnd h0 (hk neg (by simp [branchNodes]))
  cases elem with
  | voltageSource v input | currentSource v input =>
    have hi : (if input.isSome then some k else none) = input := by
      cases input with
      | none => rfl
      | some j => simp [hin j rfl]
    simp_all [toBranch, branchCard, branchNodes, elemLetter, elemValue, elemInput]
  | vccs g cp cn | vcvs g cp cn =>
    have hcp : nodeIndex names (nodeName names cp) = cp :=
      nodeIndex_nodeName hnd h0 (hk cp (by simp [branchNodes]))
    have hcn : nodeIndex names (nodeName names cn) = cn :=
      nodeIndex_nodeName hnd h0 (hk cn (by simp [branchNodes]))
    simp_all [toBranch, branchCard, branchNodes, elemLetter, elemValue, elemInput]
  | _ => simp_all [toBranch, branchCard, branchNodes, elemLetter, elemValue, elemInput]

private theorem branchesOf_probeCards (P : ParsedNetlist) (names : List (List Char)) (k : ℕ) :
    ∀ ps : List Probe, branchesOf names k (ps.map (probeCardOf P)) = []
  | [] => rfl
  | .voltage _ _ :: ps => by simp only [List.map_cons, probeCardOf, branchesOf,
      branchesOf_probeCards P names k ps]
  | .current _ :: ps => by simp only [List.map_cons, probeCardOf, branchesOf,
      branchesOf_probeCards P names k ps]

private theorem branchesOf_zipWith {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names)
    (rest : List Card) (hrest : ∀ k, branchesOf names k rest = []) :
    ∀ (nms : List (List Char)) (bs : List Branch) (k m : ℕ), nms.length = bs.length →
      (∀ br ∈ bs, ∀ j ∈ branchNodes br, j ≤ names.length) →
      (∀ nb ∈ List.zip nms bs, (nb.1.headD 'x').toLower = elemLetter nb.2.elem) →
      bs.filterMap (fun br => elemInput br.elem) = List.range' k m →
      branchesOf names k (List.zipWith (branchCard names) nms bs ++ rest) = bs
  | [], [], k, _, _, _, _, _ => by simpa using hrest k
  | nm :: nms, br :: bs, k, m, hl, hk, hn, hin => by
    have hl' : nms.length = bs.length := by simpa using hl
    simp only [List.zipWith_cons_cons, List.cons_append, branchCard, branchesOf]
    rw [← branchCard]
    have hk' := fun b hb => hk b (List.mem_cons_of_mem _ hb)
    have hn' := fun nb hnb => hn nb (List.mem_cons_of_mem _ hnb)
    rcases hi : elemInput br.elem with _ | j
    · rw [List.filterMap_cons, hi] at hin
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [toBranch_branchCard hnd h0 (hk br List.mem_cons_self) (hn _ List.mem_cons_self)
        (by simp [hi]), branchesOf_zipWith hnd h0 rest hrest nms bs k m hl' hk' hn' hin]
    · rw [List.filterMap_cons, hi] at hin
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        rcases m with _ | m'
        · simp at hin
        · exact ⟨m', rfl⟩
      rw [List.range'_succ, List.cons.injEq] at hin
      simp only [Option.isSome_some, ↓reduceIte]
      rw [toBranch_branchCard hnd h0 (hk br List.mem_cons_self) (hn _ List.mem_cons_self)
        (by intro j' hj'; rw [hi] at hj'; cases hj'; exact hin.1),
        branchesOf_zipWith hnd h0 rest hrest nms bs (k + 1) m' hl' hk' hn' (by simpa using hin.2)]

private theorem nodeRefs_toCards {P : ParsedNetlist} (h0 : ['0'] ∉ P.nodeNames)
    (hl : P.branchNames.length = P.netlist.branches.length) :
    nodeRefs (toCards P) = (nodeRefIdx P.netlist).map (nodeName P.nodeNames) := by
  have hp : nodeRefs (P.probes.map (probeCardOf P)) = [] := by
    simp only [nodeRefs, List.flatMap_eq_nil_iff, List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    cases p <;> rfl
  have key : ∀ (nms : List (List Char)) (bs : List Branch), nms.length = bs.length →
      nodeRefs (List.zipWith (branchCard P.nodeNames) nms bs) =
        (bs.flatMap fun br => (branchNodes br).filter (· != 0)).map (nodeName P.nodeNames) := by
    intro nms bs h
    induction nms generalizing bs with
    | nil => cases bs <;> simp_all [nodeRefs]
    | cons nm nms ih =>
      rcases bs with _ | ⟨br, bs⟩
      · simp at h
      · simp only [List.zipWith_cons_cons, nodeRefs, List.flatMap_cons, List.map_append] at ih ⊢
        rw [ih bs (by simpa using h), branchCard]
        dsimp only
        rw [List.filter_map]
        congr 2
        refine List.filter_congr fun k _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp, bne_iff_ne, ne_eq, nodeName_eq_zero h0]
  rw [toCards, show nodeRefs (List.zipWith (branchCard P.nodeNames) P.branchNames
      P.netlist.branches ++ P.probes.map (probeCardOf P)) =
      nodeRefs (List.zipWith (branchCard P.nodeNames) P.branchNames P.netlist.branches) ++
        nodeRefs (P.probes.map (probeCardOf P)) from List.flatMap_append,
    hp, List.append_nil, key _ _ hl, nodeRefIdx]

private theorem elementNames_toCards {P : ParsedNetlist}
    (hl : P.branchNames.length = P.netlist.branches.length) :
    elementNames (toCards P) = P.branchNames := by
  have hp : elementNames (P.probes.map (probeCardOf P)) = [] := by
    simp only [elementNames, List.filterMap_eq_nil_iff, List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    cases p <;> rfl
  have key : ∀ (nms : List (List Char)) (bs : List Branch), nms.length = bs.length →
      elementNames (List.zipWith (branchCard P.nodeNames) nms bs) = nms := by
    intro nms bs h
    induction nms generalizing bs with
    | nil => rfl
    | cons nm nms ih =>
      rcases bs with _ | ⟨br, bs⟩
      · simp at h
      · simp only [List.zipWith_cons_cons, elementNames, List.filterMap_cons, branchCard] at ih ⊢
        rw [ih bs (by simpa using h)]
  rw [toCards, elementNames, List.filterMap_append, ← elementNames, ← elementNames, hp,
    List.append_nil, key _ _ hl]

private theorem inputCount_toCards {P : ParsedNetlist}
    (hl : P.branchNames.length = P.netlist.branches.length) :
    inputCount (toCards P) =
      (P.netlist.branches.filterMap fun br => elemInput br.elem).length := by
  have key : ∀ (nms : List (List Char)) (bs : List Branch), nms.length = bs.length →
      inputCount (List.zipWith (branchCard P.nodeNames) nms bs ++
          P.probes.map (probeCardOf P)) =
        (bs.filterMap fun br => elemInput br.elem).length := by
    intro nms bs h
    induction nms generalizing bs with
    | nil =>
      cases bs
      · simp only [inputCount, List.zipWith_nil_left, List.nil_append, List.filterMap_nil,
          List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_map]
        rintro _ ⟨p, -, rfl⟩
        cases p <;> simp [probeCardOf]
      · simp at h
    | cons nm nms ih =>
      rcases bs with _ | ⟨br, bs⟩
      · simp at h
      · have := ih bs (by simpa using h)
        simp only [inputCount, List.zipWith_cons_cons, List.cons_append, List.filter_cons,
          branchCard, List.filterMap_cons, List.filter_append, List.length_append] at this ⊢
        rcases elemInput br.elem with _ | j <;> simp [this]
  exact key _ _ hl

private theorem mapM_toProbe {P : ParsedNetlist} (hnd : P.nodeNames.Nodup)
    (h0 : ['0'] ∉ P.nodeNames)
    (hbnd : P.branchNames.Nodup) (hn : P.netlist.nodes = P.nodeNames.length)
    (hl : P.branchNames.length = P.netlist.branches.length) :
    ∀ ps : List Probe, (∀ p ∈ ps, p.check P.netlist = true) →
      (ps.map (probeCardOf P)).mapM (toProbe P.nodeNames P.branchNames) = .ok ps
  | [], _ => rfl
  | p :: ps, h => by
    have ih := mapM_toProbe hnd h0 hbnd hn hl ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have hmem : ∀ {k}, k ≤ P.nodeNames.length →
        nodeName P.nodeNames k = ['0'] ∨ nodeName P.nodeNames k ∈ P.nodeNames := by
      intro k hk
      rcases k with _ | k
      · exact .inl rfl
      · refine .inr ?_
        have hk' : k < P.nodeNames.length := by omega
        simp only [nodeName, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hk', Option.getD_some]
        exact List.getElem_mem _
    rw [List.map_cons, List.mapM_cons, ih]
    cases p with
    | voltage a b =>
      simp only [Probe.check, Bool.and_eq_true, decide_eq_true_eq, hn] at hp
      simp only [probeCardOf, toProbe, hmem hp.1, hmem hp.2, and_self, ↓reduceIte,
        nodeIndex_nodeName hnd h0 hp.1, nodeIndex_nodeName hnd h0 hp.2]
      rfl
    | current b =>
      simp only [Probe.check, decide_eq_true_eq, ← hl] at hp
      have he : P.branchNames.getD b [] = P.branchNames[b] := by
        simp [List.getD_eq_getElem?_getD, hp]
      simp only [probeCardOf, toProbe, he, List.getElem_mem, ↓reduceIte,
        hbnd.idxOf_getElem b hp]
      rfl

theorem arity_elemLetter (br : Branch) :
    arity (elemLetter br.elem) = (branchNodes br).length := by
  obtain ⟨pos, neg, elem⟩ := br
  cases elem <;> rfl

theorem nodeBound {P : ParsedNetlist}
    (horder : (nodeRefIdx P.netlist).eraseDups = List.range' 1 P.nodeNames.length)
    {br : Branch} (hbr : br ∈ P.netlist.branches) {j : ℕ} (hj : j ∈ branchNodes br) :
    j ≤ P.nodeNames.length := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact Nat.zero_le _
  · have hmem : j ∈ nodeRefIdx P.netlist :=
      List.mem_flatMap.2 ⟨br, hbr, List.mem_filter.2 ⟨hj, by simp; omega⟩⟩
    have := List.mem_eraseDups.2 hmem
    rw [horder, List.mem_range'_1] at this
    omega

theorem isNodeName_nodeName {names : List (List Char)}
    (hv : ∀ w ∈ names, isNodeName w = true) {k : ℕ} (hk : k ≤ names.length) :
    isNodeName (nodeName names k) = true := by
  rcases k with _ | k
  · change isNodeName ['0'] = true; decide
  · have hk' : k < names.length := by omega
    simp only [nodeName, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk', Option.getD_some]
    exact hv _ (List.getElem_mem _)

/-- A branch name of the normal form starts with its element's letter. -/
private theorem branchName_cons {P : ParsedNetlist}
    (hbn : ∀ nb ∈ List.zip P.branchNames P.netlist.branches, isName nb.1 = true ∧
      Option.map Char.toLower nb.1.head? = some (elemLetter nb.2.elem)) :
    ∀ nb ∈ List.zip P.branchNames P.netlist.branches,
      ∃ c rest, nb.1 = c :: rest ∧ c.toLower = elemLetter nb.2.elem := by
  intro nb hnb
  obtain ⟨h1, h2⟩ := hbn nb hnb
  rcases hnm : nb.1 with _ | ⟨c, rest⟩
  · rw [hnm] at h2; simp at h2
  · rw [hnm] at h2; exact ⟨c, rest, rfl, by simpa using h2⟩

/-- **The cards of a printable netlist are printable.** -/
theorem toCards_printable {P : ParsedNetlist} (h : P.isPrintable = true) :
    ∀ c ∈ toCards P, c.Printable := by
  simp only [ParsedNetlist.isPrintable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hv⟩, -⟩, horder⟩, hl⟩, hbn⟩, -⟩, -⟩, hval⟩, hpr⟩ := h
  have hv' : ∀ w ∈ P.nodeNames, isNodeName w = true := fun w hw => (hv w hw).1
  have hzip := branchName_cons hbn
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hc
    obtain ⟨⟨nm, br⟩, hnb, rfl⟩ := hc
    obtain ⟨d, rest, hnm, hd⟩ := hzip _ hnb
    have hbr : br ∈ P.netlist.branches := (List.of_mem_zip hnb).2
    dsimp only at hnm hd
    refine ⟨d, rest, hnm, (hbn _ hnb).1, ?_, ?_, ?_, hval br hbr, ?_⟩
    · rw [hd, arity_elemLetter, List.length_map]
    · rw [List.length_map]; obtain ⟨pos, neg, elem⟩ := br; cases elem <;> simp [branchNodes]
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      exact isNodeName_nodeName hv' (nodeBound horder hbr hj)
    · intro hac
      rw [hd]
      obtain ⟨pos, neg, elem⟩ := br
      cases elem <;> simp_all [elemInput, elemLetter, isSource]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have hpc := hpr p hp
    cases p with
    | voltage a b =>
      simp only [Probe.check, Bool.and_eq_true, decide_eq_true_eq, hn] at hpc
      exact ⟨isNodeName_nodeName hv' hpc.1, isNodeName_nodeName hv' hpc.2⟩
    | current b =>
      simp only [Probe.check, decide_eq_true_eq, ← hl] at hpc
      have hmem : (P.branchNames[b], P.netlist.branches[b]'(hl ▸ hpc)) ∈
          List.zip P.branchNames P.netlist.branches := by
        rw [List.mem_iff_getElem]
        exact ⟨b, by simp [hpc, ← hl], by simp⟩
      have he : P.branchNames.getD b [] = P.branchNames[b] := by
        simp [List.getD_eq_getElem?_getD, hpc]
      change isName (P.branchNames.getD b []) = true
      rw [he]
      exact (hbn _ hmem).1

/-- **The round trip** for netlists in the printable normal form: the reader reads back the
text that the printer writes for such a netlist. The converse, that every netlist `parse`
returns is printable, is not stated. -/
theorem parse_print {P : ParsedNetlist} (h : P.isPrintable = true) : parse (print P) = .ok P := by
  have hprint := toCards_printable h
  simp only [ParsedNetlist.isPrintable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hv⟩, hlow⟩, horder⟩, hl⟩, hbn⟩, hblow⟩, hin⟩, hval⟩, hpr⟩ := h
  have hnd : P.nodeNames.Nodup := hlow.of_map _
  have hbnd : P.branchNames.Nodup := hblow.of_map _
  have h0 : ['0'] ∉ P.nodeNames := fun h => by simpa using (hv _ h).2
  have hzip := branchName_cons hbn
  have hfo : ((nodeRefIdx P.netlist).map (nodeName P.nodeNames)).eraseDups =
      P.nodeNames := by
    rw [eraseDups_map (nodeName P.nodeNames) (nodeRefIdx P.netlist) (by
      intro x hx y hy hxy
      refine nodeName_injOn hnd ?_ ?_ hxy
      · have := List.mem_eraseDups.2 hx
        rwa [horder] at this
      · have := List.mem_eraseDups.2 hy
        rwa [horder] at this), horder, map_nodeName_range']
  have hfilter : (toCards P).filter isProbeCard =
      P.probes.map (probeCardOf P) := by
    rw [toCards, List.filter_append, List.filter_eq_nil_iff.2, List.nil_append,
      List.filter_eq_self.2]
    · rintro _ hc
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
      cases p <;> rfl
    · intro c hc
      rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hc
      obtain ⟨_, -, rfl⟩ := hc
      simp [isProbeCard, branchCard, Function.uncurry]
  have hletter : ∀ nb ∈ List.zip P.branchNames P.netlist.branches,
      (nb.1.headD 'x').toLower = elemLetter nb.2.elem := by
    intro nb hnb
    obtain ⟨c, rest, h1, h2⟩ := hzip nb hnb
    rw [h1, List.headD_cons, h2]
  rw [print, parse_printCards hprint, resolve, nodeRefs_toCards h0 hl, hfo,
    elementNames_toCards hl]
  -- `rw [resolve]` keeps the `let`s of `resolve` as `have`s; zeta-reduce them to rewrite below.
  dsimp only
  rw [probesOf, hfilter, mapM_toProbe hnd h0 hbnd hn hl P.probes hpr]
  simp only [hlow, hblow, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [inputCount_toCards hl, hin, List.length_range, toCards,
    branchesOf_zipWith hnd h0 _ (fun k => branchesOf_probeCards P _ k _) _ _ 0
      P.netlist.inputs hl (fun br hbr j hj => nodeBound horder hbr hj) hletter
      (by rw [hin, List.range_eq_range']), ← hn]

/-- **The guarantee from the printed text.** If a certificate is accepted against the printed
text of a printable netlist `P`, the guarantee holds for `P` itself: the reader is not in the
statement. -/
theorem guarantee_of_checkText_print {P : ParsedNetlist} {cert : NetlistCert}
    (hP : P.isPrintable = true) (h : checkText (print P) cert = true) : cert.Guarantee P :=
  guarantee_of_checkText_of_parse (parse_print hP) h

end RoundTrip

end Cslib.Electrical.Text
