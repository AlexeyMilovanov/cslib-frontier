/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistDevices.Core
public import CslibFrontier.Languages.Electrical.NetlistPrint
import Mathlib.Data.List.TakeWhile

/-!
# Netlist text with device models: `.model` cards, diodes and level-1 MOSFETs

Readers for netlists with semiconductor devices whose models the netlist itself carries:
`Cslib.Electrical.Text.parseDevices` (the flat format of
`CslibFrontier.Languages.Electrical.NetlistText`) and `Cslib.Electrical.Text.parseHierDevices`
(the hierarchical format of `CslibFrontier.Languages.Electrical.NetlistSubckt`, so that model
cards may come from `.include`d files), a printer `Cslib.Electrical.Text.printDevices` with a
round-trip theorem, and the circuit a parsed netlist describes
(`Cslib.Electrical.Text.ParsedDeviceNetlist.circuit`), with ngspice's device laws
(`CslibFrontier.Languages.Electrical.NonlinearCircuit`). A statement about that circuit is
relative to the models the netlist carries, the same trust as a SPICE simulation of the text.

## The grammar, beyond the linear formats

* **Model cards** (§2.5 of [Vogt2026], p. 55): `.model name type params…`, where `type` is
  `D`, `NMOS` or `PMOS` (in either case) and each parameter is one word `key=value`, with the
  value in the reader's number format. The parameters may be enclosed in parentheses, attached
  to the type (`D(is=1e-14 n=1)`) or not (`D (is=1e-14 n=1)`), as in §2.5, or written without
  them, as in the example of §7.1 (p. 131). Supported parameters, with ngspice's defaults:
  * `D`: `IS` (`10⁻¹⁴` A) and `N` (`1`) (§7.2.1, p. 134), with `N > 0` and `IS ≥ 0`;
  * `NMOS`, `PMOS`: `LEVEL` (`1`, the only level accepted), `VTO` (`0` V), `KP` (`2·10⁻⁵` A/V²),
    `LAMBDA` (`0` 1/V) and `IS` (`10⁻¹⁴` A) (§7.6.2.5, pp. 163–164), with `KP, IS ≥ 0`.

  Any other type, level or parameter (for instance `BV`, `RS`, `GAMMA`, `TOX`), a repeated
  parameter and a malformed card are rejected with a message. Model names are compared up to
  case, and two models whose names differ only in case are rejected.
* **Diodes** (§7.2, p. 132): `Dname n+ n- model [area=value] [m=value]`, with positive area
  (default `1`) and multiplier (default `1`); the model must be a `D` model.
* **MOSFETs** (§7.6.1, p. 159): `Mname nd ng ns nb model [w=value] [l=value] [m=value]`, with
  positive width and length (default `100 µm`, ngspice's `DEFW`, `DEFL`, §11.1.5, p. 320) and
  multiplier (default `1`); the model must be an `NMOS` or `PMOS` model.

  Other instance parameters (`ic=`, `off`, `temp=`, `ad=`, …) are rejected.

Model and device lines may appear anywhere before `.end`; the other lines form a linear netlist
read exactly as by `Cslib.Electrical.Text.parse` (or `parseHier`), so its probes can name only
its own nodes and elements. In the hierarchical reader, model and device lines are read at the
top level and in included files; inside a `.subckt` definition they are rejected (by the linear
reader, as unsupported lines). Device names must differ, up to case, from each other and from
the linear elements' names, and all node names must be distinct up to case.

**Nodes.** The nodes of the linear netlist keep their numbers; the nodes that only devices name
are numbered after them, in order of first appearance on the device lines
(`ParsedDeviceNetlist.nodeNames`).

**Not modelled.** Temperature (`.temp`, `.options` are rejected, so the circuit is at ngspice's
default `27 °C`, which is also the parameters' nominal temperature) and the simulator options
(`GMIN` is its default `10⁻¹²`).

## Main definitions

* `Cslib.Electrical.Text.ParsedDeviceNetlist`, `Cslib.Electrical.Text.parseDevices`,
  `Cslib.Electrical.Text.parseHierDevices`, `Cslib.Electrical.Text.printDevices`.
* `Cslib.Electrical.Text.ParsedDeviceNetlist.devicesOf`, `ParsedDeviceNetlist.circuit`.

## Main statements

* `Cslib.Electrical.Text.parseDevices_printDevices`: the round trip.
* `Cslib.Electrical.Text.parseDevices_eq_parse`: on a text without model and device lines,
  `parseDevices` is `parse`.

## References

* [Vogt2026]: H. Vogt, G. Atkinson, D. Warning, P. Nenzi, *Ngspice User's Manual, Version 46*,
  March 31st, 2026: §2.5 (p. 55), §7.1 (p. 131), §7.2 (p. 132), §7.2.1 (p. 134), §7.6.1
  (p. 159), §7.6.2.5 (pp. 163–164), §11.1.5 (p. 320).
-/

public section

namespace Cslib.Electrical.Text

open Cslib.Electrical.Device

/-! ### Printing -/

/-- The word `key=value`. -/
@[expose] def paramWord (k : List Char) (q : ℚ) : List Char := k ++ '=' :: printValue q

/-- The type word of a MOSFET model. -/
@[expose] def Polarity.word : Polarity → List Char
  | .nmos => "nmos".toList
  | .pmos => "pmos".toList

/-- The words of a model card. -/
@[expose] def modelCardWords (c : ModelCard) : List (List Char) :=
  ".model".toList :: c.name :: match c.kind with
    | .diode is n => ["d".toList, paramWord "is".toList is, paramWord "n".toList n]
    | .mos1 pol vto kp lambda is =>
      [Polarity.word pol, paramWord "level".toList 1,
        paramWord "vto".toList vto, paramWord "kp".toList kp, paramWord "lambda".toList lambda,
        paramWord "is".toList is]

/-- The words of a device line. -/
@[expose] def deviceCardWords : DeviceCard → List (List Char)
  | .diode name a c m area mult =>
    [name, a, c, m, paramWord "area".toList area, paramWord "m".toList mult]
  | .mos1 name d g s b m w l mult =>
    [name, d, g, s, b, m, paramWord "w".toList w, paramWord "l".toList l,
      paramWord "m".toList mult]

/-- **The printer**: the title, the model cards, the device lines, then the linear netlist's
lines as `print` writes them, and `.end`. -/
@[expose] def printDevices (P : ParsedDeviceNetlist) : String :=
  String.ofList (line [".title".toList, "netlist".toList] ++
    (P.models.map modelCardWords ++ P.devices.map deviceCardWords).flatMap line ++
    ((toCards P.linear).flatMap (fun c => line (cardWords c)) ++ line [".end".toList]))

/-- Whether a model card is printable: a well-formed name, decimal and supported values. -/
@[expose] def ModelCard.printable (c : ModelCard) : Bool :=
  isName c.name && c.kind.valid && match c.kind with
    | .diode is n => isDecimal is && isDecimal n
    | .mos1 _ vto kp lambda is => isDecimal vto && isDecimal kp && isDecimal lambda && isDecimal is

/-- Whether a device line is printable: a well-formed name starting with its letter, well-formed
nodes and model name, decimal and supported values. -/
@[expose] def DeviceCard.printable (d : DeviceCard) : Bool :=
  isName d.name && d.nodes.all isNodeName && isName d.model && d.valid && match d with
    | .diode name _ _ _ area mult =>
      (name.headD ' ').toLower == 'd' && isDecimal area && isDecimal mult
    | .mos1 name _ _ _ _ _ w l mult =>
      (name.headD ' ').toLower == 'm' && isDecimal w && isDecimal l && isDecimal mult

/-- **The printable normal form**: a printable linear netlist, printable cards, and the checks
of `checkDevices`. -/
@[expose] def ParsedDeviceNetlist.isPrintable (P : ParsedDeviceNetlist) : Bool :=
  P.linear.isPrintable && P.models.all ModelCard.printable && P.devices.all DeviceCard.printable &&
    (checkDevices P.linear P.models P.devices).toBool

/-! ### The round trip -/

section RoundTrip

private theorem span_append_eq {k : List Char} (hk : '=' ∉ k) (r : List Char) :
    (k ++ '=' :: r).span (· != '=') = (k, '=' :: r) := by
  induction k with
  | nil => simp [List.span_eq_takeWhile_dropWhile]
  | cons c k ih =>
    have hc : c ≠ '=' := fun h => hk (h ▸ List.mem_cons_self)
    have := ih fun h => hk (List.mem_cons_of_mem _ h)
    simp only [List.span_eq_takeWhile_dropWhile, List.cons_append, List.takeWhile_cons,
      List.dropWhile_cons, bne_iff_ne, ne_eq, hc, not_false_eq_true,
      ↓reduceIte, Prod.mk.injEq] at this ⊢
    exact ⟨by rw [this.1], this.2⟩

private theorem param?_paramWord {k : List Char} (hk : isName k = true) (he : '=' ∉ k)
    (hl : lower k = k) {q : ℚ} (hq : isDecimal q = true) :
    param? (paramWord k q) = some (k, q) := by
  rw [param?, paramWord, span_append_eq he]
  simp [hk, value?_printValue hq, hl]

private theorem isWord_paramWord {k : List Char}
    (hk : k.all (fun c => !isBlank c && c != '\n') = true) {q : ℚ} (hq : isDecimal q = true) :
    IsWord (paramWord k q) := by
  refine ⟨by simp [paramWord], fun c hc => ?_⟩
  simp only [paramWord, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · simpa using List.all_eq_true.1 hk c hc
  · decide
  · exact (isWord_printValue hq).2 c hc

/-- The parameter word of a literal key reads back. -/
private theorem param?_lit (k : List Char) (h : isName k = true ∧ '=' ∉ k ∧ lower k = k)
    {q : ℚ} (hq : isDecimal q = true) : param? (paramWord k q) = some (k, q) :=
  param?_paramWord h.1 h.2.1 h.2.2 hq

private theorem modelWords_plain {t : List Char} (ht : '(' ∉ t) {ps : List (List Char)}
    (hps : ∀ w ∈ ps.head?, w.head? ≠ some '(') : modelWords t ps = .ok (t, ps) := by
  have hs : t.span (· != '(') = (t, []) := by
    rw [List.span_eq_takeWhile_dropWhile, List.takeWhile_eq_self_iff.2,
      List.dropWhile_eq_nil_iff.2]
    · intro c hc; simp only [bne_iff_ne, ne_eq]; rintro rfl; exact ht hc
    · intro c hc; simp only [bne_iff_ne, ne_eq]; rintro rfl; exact ht hc
  unfold modelWords
  rw [hs]
  rcases ps with _ | ⟨w, ps⟩
  · rfl
  · rcases w with _ | ⟨c, w⟩
    · rfl
    · have hc : c ≠ '(' := fun h => hps _ rfl (by simp [h])
      simp only
      split
      · rename_i h; cases h; exact absurd rfl hc
      · rfl

private theorem params_ok {ws : List (List Char)} {kv : List (List Char × ℚ)}
    (h : List.Forall₂ (fun w p => param? w = some p) ws kv) : params ws = .ok kv := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    simp only [params, List.mapM_cons, hp] at ih ⊢
    rw [ih]; rfl

private theorem modelCard_modelCardWords {c : ModelCard} (h : c.printable = true) :
    modelCard (modelCardWords c).tail = .ok c := by
  obtain ⟨name, kind⟩ := c
  simp only [ModelCard.printable, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hv⟩, hd⟩ := h
  cases kind with
  | diode is n =>
    simp only [Bool.and_eq_true] at hd
    have hw := modelWords_plain (t := "d".toList) (by decide)
      (ps := [paramWord "is".toList is, paramWord "n".toList n])
      (by simp [paramWord])
    have hp := params_ok (.cons (param?_lit "is".toList (by decide) hd.1)
      (.cons (param?_lit "n".toList (by decide) hd.2) .nil))
    simp only [modelCardWords, List.tail_cons, modelCard, hn, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hw, hp]
    have hk : modelKind (lower "d".toList) [("is".toList, is), ("n".toList, n)] =
        .ok (.diode is n) := by
      simp [modelKind, checkKeys, lookupParam, lower]; rfl
    rw [hk]
    simp [hv]
  | mos1 pol vto kp lambda is =>
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    have hp := params_ok (.cons (param?_lit "level".toList (by decide) (by decide : isDecimal 1))
      (.cons (param?_lit "vto".toList (by decide) h1) (.cons (param?_lit "kp".toList (by decide) h2)
      (.cons (param?_lit "lambda".toList (by decide) h3)
      (.cons (param?_lit "is".toList (by decide) h4) .nil)))))
    have hw := modelWords_plain (t := Polarity.word pol) (by cases pol <;> decide)
      (ps := [paramWord "level".toList 1, paramWord "vto".toList vto, paramWord "kp".toList kp,
        paramWord "lambda".toList lambda, paramWord "is".toList is]) (by simp [paramWord])
    simp only [modelCardWords, List.tail_cons, modelCard, hn, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hw, hp]
    have hk : modelKind (lower (Polarity.word pol)) [("level".toList, 1), ("vto".toList, vto),
        ("kp".toList, kp), ("lambda".toList, lambda), ("is".toList, is)] =
        .ok (.mos1 pol vto kp lambda is) := by
      cases pol <;> simp [modelKind, checkKeys, lookupParam, lower, Polarity.word]
    rw [hk]
    simp [hv]

private theorem deviceCard_deviceCardWords {d : DeviceCard} (h : d.printable = true) :
    deviceCard d.name (deviceCardWords d).tail = .ok d := by
  cases d with
  | diode name a c m area mult =>
    simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
      DeviceCard.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.headD_eq_head?_getD] at h
    have h1 : isDecimal area = true := by simp_all
    have h2 : isDecimal mult = true := by simp_all
    have hp := params_ok (.cons (param?_lit "area".toList (by decide) h1)
      (.cons (param?_lit "m".toList (by decide) h2) .nil))
    simp only [deviceCard, deviceCardWords, DeviceCard.name, List.tail_cons, hp]
    simp [checkKeys, lookupParam, DeviceCard.valid, h]
  | mos1 name dn g sn b m w l mult =>
    simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
      DeviceCard.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.headD_eq_head?_getD] at h
    have h1 : isDecimal w = true := by simp_all
    have h2 : isDecimal l = true := by simp_all
    have h3 : isDecimal mult = true := by simp_all
    have hp := params_ok (.cons (param?_lit "w".toList (by decide) h1)
      (.cons (param?_lit "l".toList (by decide) h2)
      (.cons (param?_lit "m".toList (by decide) h3) .nil)))
    simp only [deviceCard, deviceCardWords, DeviceCard.name, List.tail_cons, hp]
    simp [checkKeys, lookupParam, DeviceCard.valid, h]

private theorem isWord_modelCardWords {c : ModelCard} (h : c.printable = true) :
    ∀ w ∈ modelCardWords c, IsWord w := by
  obtain ⟨name, kind⟩ := c
  simp only [ModelCard.printable, Bool.and_eq_true] at h
  obtain ⟨⟨hn, -⟩, hd⟩ := h
  have hk : ∀ k : List Char, k.all (fun c => !isBlank c && c != '\n') = true →
      ∀ q, isDecimal q = true → IsWord (paramWord k q) := fun k hk q hq => isWord_paramWord hk hq
  cases kind with
  | diode is n =>
    simp only [Bool.and_eq_true] at hd
    intro w hw
    simp only [modelCardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact isWord_lit (by decide) (by decide)
    · exact isWord_of_name hn
    · exact isWord_lit (by decide) (by decide)
    · exact hk _ (by decide) _ hd.1
    · exact hk _ (by decide) _ hd.2
  | mos1 pol vto kp lambda is =>
    simp only [Bool.and_eq_true] at hd
    intro w hw
    simp only [modelCardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isWord_lit (by decide) (by decide)
    · exact isWord_of_name hn
    · cases pol <;> exact isWord_lit (by decide) (by decide)
    · exact hk _ (by decide) _ (by decide)
    · exact hk _ (by decide) _ hd.1.1.1
    · exact hk _ (by decide) _ hd.1.1.2
    · exact hk _ (by decide) _ hd.1.2
    · exact hk _ (by decide) _ hd.2

private theorem isWord_deviceCardWords {d : DeviceCard} (h : d.printable = true) :
    ∀ w ∈ deviceCardWords d, IsWord w := by
  have hk : ∀ k : List Char, k.all (fun c => !isBlank c && c != '\n') = true →
      ∀ q, isDecimal q = true → IsWord (paramWord k q) := fun k hk q hq => isWord_paramWord hk hq
  cases d with
  | diode name a c m area mult =>
    simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
      DeviceCard.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    intro w hw
    simp only [deviceCardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isWord_of_name (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_name (by simp_all)
    · exact hk _ (by decide) _ (by simp_all)
    · exact hk _ (by decide) _ (by simp_all)
  | mos1 name dn g sn b m w l mult =>
    simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
      DeviceCard.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    intro x hx
    simp only [deviceCardWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isWord_of_name (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_isNodeName (by simp_all)
    · exact isWord_of_name (by simp_all)
    · exact hk _ (by decide) _ (by simp_all)
    · exact hk _ (by decide) _ (by simp_all)
    · exact hk _ (by decide) _ (by simp_all)

private theorem headD_toLower_of_lower_eq {w v : List Char} (h : lower w = v) (hv : v ≠ []) :
    (w.headD ' ').toLower = v.headD ' ' := by
  cases w with
  | nil => simp only [lower, List.map_nil] at h; exact absurd h.symm hv
  | cons c w => subst h; simp [lower]

/-- The first letter of a printable device's name, in lower case, is `d` or `m`. -/
private theorem DeviceCard.head_of_printable {d : DeviceCard} (h : d.printable = true) :
    (d.name.headD ' ').toLower = 'd' ∨ (d.name.headD ' ').toLower = 'm' := by
  cases d <;> simp_all [DeviceCard.printable, DeviceCard.name]

private theorem lower_ne_of_head {w v : List Char} (hv : v.headD ' ' = '.') (hv0 : v ≠ [])
    (hw : (w.headD ' ').toLower ≠ '.') : (lower w == v) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  exact hw ((headD_toLower_of_lower_eq h hv0).trans hv)

private theorem deviceCardWords_eq (d : DeviceCard) :
    deviceCardWords d = d.name :: (deviceCardWords d).tail := by
  cases d <;> rfl

private theorem devCard_model {c : ModelCard} (h : c.printable = true) :
    devCard ([' '].intercalate (modelCardWords c)) = .ok (.inl c) := by
  have hcw : modelCardWords c = ".model".toList :: (modelCardWords c).tail := rfl
  rw [devCard, words_line (isWord_modelCardWords h), hcw]
  simp only
  rw [ite_eq_left (by decide), modelCard_modelCardWords h]
  rfl

private theorem devCard_device {d : DeviceCard} (h : d.printable = true) :
    devCard ([' '].intercalate (deviceCardWords d)) = .ok (.inr d) := by
  rw [devCard, words_line (isWord_deviceCardWords h), deviceCardWords_eq]
  simp only
  have hne : ¬lower d.name = ".model".toList := by
    intro he
    have := headD_toLower_of_lower_eq he (by decide)
    rcases DeviceCard.head_of_printable h with h' | h' <;> rw [h'] at this <;> exact
      absurd this (by decide)
  rw [ite_eq_right hne, deviceCard_deviceCardWords h]
  rfl

private theorem devCards_printed {ms : List ModelCard} {ds : List DeviceCard}
    (hm : ∀ c ∈ ms, c.printable = true) (hd : ∀ d ∈ ds, d.printable = true) :
    devCards ((ms.map modelCardWords ++ ds.map deviceCardWords).map ([' '].intercalate ·)) =
      .ok (ms, ds) := by
  induction ms with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.map_cons, devCards, devCard_device (hd d List.mem_cons_self),
        ih fun e he => hd e (List.mem_cons_of_mem _ he)]
  | cons c ms ih =>
    rw [List.map_cons, List.cons_append, List.map_cons, devCards,
      devCard_model (hm c List.mem_cons_self), ih fun e he => hm e (List.mem_cons_of_mem _ he)]

/-! #### Separating the lines -/

/-- A line that is neither `.end`, `.subckt` nor `.ends`, and is (`dev = true`) or is not a
model or device line. -/
@[expose] def PlainLine (dev : Bool) (l : List Char) : Prop :=
  isEndLine l = false ∧ startsWith ".subckt".toList l = false ∧
    startsWith ".ends".toList l = false ∧ isDevLine l = dev

private theorem splitDev_append_dev : ∀ {A : List (List Char)} (B : List (List Char)),
    (∀ l ∈ A, PlainLine true l) →
      splitDev false (A ++ B) = (A ++ (splitDev false B).1, (splitDev false B).2)
  | [], _, _ => rfl
  | l :: A, B, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h l List.mem_cons_self
    rw [List.cons_append, splitDev, h1]
    simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self,
      splitDev_append_dev B fun m hm => h m (List.mem_cons_of_mem _ hm), List.cons_append]

private theorem splitDev_append_lin : ∀ {A : List (List Char)} (B : List (List Char)),
    (∀ l ∈ A, PlainLine false l) →
      splitDev false (A ++ B) = ((splitDev false B).1, A ++ (splitDev false B).2)
  | [], _, _ => rfl
  | l :: A, B, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h l List.mem_cons_self
    rw [List.cons_append, splitDev, h1]
    simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false,
      splitDev_append_lin B fun m hm => h m (List.mem_cons_of_mem _ hm), List.cons_append]

private theorem plainLine_of_words {ws : List (List Char)} (hw : ∀ w ∈ ws, IsWord w)
    {w : List Char} {rest : List (List Char)} (hws : ws = w :: rest) {dev : Bool}
    (h1 : (lower w == ".end".toList) = false) (h2 : (lower w == ".subckt".toList) = false)
    (h3 : (lower w == ".ends".toList) = false) (h4 : isDevWord w = dev) :
    PlainLine dev ([' '].intercalate ws) := by
  subst hws
  simp only [PlainLine, isEndLine, startsWith, isDevLine, words_line hw, List.head?_cons,
    Option.map_some, Option.some_beq_some]
  exact ⟨h1, h2, h3, h4⟩

private theorem plainLine_model {c : ModelCard} (h : c.printable = true) :
    PlainLine true ([' '].intercalate (modelCardWords c)) :=
  plainLine_of_words (isWord_modelCardWords h) rfl (by decide) (by decide) (by decide)
    (by decide)

private theorem plainLine_device {d : DeviceCard} (h : d.printable = true) :
    PlainLine true ([' '].intercalate (deviceCardWords d)) := by
  have hd := DeviceCard.head_of_printable h
  have hdot : (d.name.headD ' ').toLower ≠ '.' := by rcases hd with h' | h' <;> rw [h'] <;> decide
  refine plainLine_of_words (isWord_deviceCardWords h) (deviceCardWords_eq d)
    (lower_ne_of_head rfl (by decide) hdot) (lower_ne_of_head rfl (by decide) hdot)
    (lower_ne_of_head rfl (by decide) hdot) ?_
  rcases hd with h' | h' <;>
    simp only [isDevWord, h', beq_self_eq_true, Bool.or_true, Bool.true_or]

private theorem plainLine_card {c : Card} (hc : c.Printable) :
    PlainLine false ([' '].intercalate (cardWords c)) := by
  cases c with
  | element name nodes v ac =>
    have hc' := hc
    obtain ⟨d, rest, rfl, -, har, hne, -⟩ := hc'
    have ha : arity d.toLower ≠ 0 := har ▸ hne
    have hdot' : d.toLower ≠ '.' := by intro h; rw [h] at ha; exact ha (by decide)
    have hdot : ((d :: rest).headD ' ').toLower ≠ '.' := hdot'
    refine plainLine_of_words (isWord_cardWords hc) rfl (lower_ne_of_head rfl (by decide) hdot)
      (lower_ne_of_head rfl (by decide) hdot) (lower_ne_of_head rfl (by decide) hdot) ?_
    have hd' : d.toLower ≠ 'd' := by intro h; rw [h] at ha; exact ha (by decide)
    have hm' : d.toLower ≠ 'm' := by intro h; rw [h] at ha; exact ha (by decide)
    simp [isDevWord, lower, hd', hm', hdot']
  | probeV p q =>
    exact plainLine_of_words (isWord_cardWords hc) rfl (by decide) (by decide) (by decide)
      (by decide)
  | probeI n =>
    exact plainLine_of_words (isWord_cardWords hc) rfl (by decide) (by decide) (by decide)
      (by decide)

/-! #### The lines of the printed text -/

private theorem lines_head_flatMap (T : List (List Char)) (hT : ∀ w ∈ T, IsWord w)
    (X : List (List (List Char))) (hX : ∀ ws ∈ X, ∀ w ∈ ws, IsWord w) (R : List Char) :
    lines (line T ++ X.flatMap line ++ R) =
      [' '].intercalate T :: (X.map ([' '].intercalate ·) ++ lines R) := by
  have h : line T ++ X.flatMap line ++ R =
      (([' '].intercalate T :: X.map ([' '].intercalate ·)).flatMap (· ++ ['\n'])) ++ R := by
    simp only [line, List.flatMap_cons, List.flatMap_map, List.append_assoc]; rfl
  rw [h, lines_flatMap]
  · rfl
  · intro l hl
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨ws, hws, rfl⟩
    · exact newline_not_mem_line hT
    · exact newline_not_mem_line (hX ws hws)

/-- The linear lines of the printed text, after the title. -/
private def linText (L : ParsedNetlist) : List Char :=
  (toCards L).flatMap (fun c => line (cardWords c)) ++ line [".end".toList]

private theorem title_words : ∀ w ∈ [".title".toList, "netlist".toList], IsWord w := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact isWord_lit (by decide) (by decide)

private theorem lines_print (L : ParsedNetlist) :
    (lines (print L).toList).tail = lines (linText L) := by
  have h := lines_head_flatMap _ title_words [] (by simp) (linText L)
  simp only [List.flatMap_nil, List.append_nil, List.map_nil, List.nil_append] at h
  rw [print, printCards, String.toList_ofList, List.append_assoc]
  exact congrArg List.tail h

private theorem lines_linText {L : ParsedNetlist} (hL : L.isPrintable = true) :
    lines (linText L) = (toCards L).map (fun c => [' '].intercalate (cardWords c)) ++
      [' '].intercalate [".end".toList] :: [[]] := by
  have h := lines_head_flatMap [".end".toList] (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw; exact isWord_lit (by decide) (by decide))
    [] (by simp) []
  simp only [List.flatMap_nil, List.append_nil, List.map_nil, List.nil_append] at h
  have hc : ∀ c ∈ toCards L, ∀ c' ∈ [' '].intercalate (cardWords c), (c' == '\n') = false :=
    fun c hc => newline_not_mem_line (isWord_cardWords (toCards_printable hL c hc))
  have he : (toCards L).flatMap (fun c => line (cardWords c)) =
      ((toCards L).map fun c => [' '].intercalate (cardWords c)).flatMap (· ++ ['\n']) := by
    simp [line, List.flatMap_map]
  rw [linText, he, lines_flatMap _ (by simpa using hc), h]
  rfl

private theorem splitDev_linText {L : ParsedNetlist} (hL : L.isPrintable = true) :
    splitDev false (lines (linText L)) = ([], lines (linText L)) := by
  rw [lines_linText hL, splitDev_append_lin]
  · rw [splitDev, ite_eq_left (by decide)]
  · intro l hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    exact plainLine_card (toCards_printable hL c hc)

/-- **The round trip**: the reader with devices reads back the text that `printDevices` writes
for a netlist in the printable normal form. -/
theorem parseDevices_printDevices {P : ParsedDeviceNetlist} (h : P.isPrintable = true) :
    parseDevices (printDevices P) = .ok P := by
  simp only [ParsedDeviceNetlist.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hL, hm⟩, hd⟩, hc⟩ := h
  have hX : ∀ ws ∈ P.models.map modelCardWords ++ P.devices.map deviceCardWords,
      ∀ w ∈ ws, IsWord w := by
    intro ws hws
    rcases List.mem_append.1 hws with h' | h'
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 h'; exact isWord_modelCardWords (hm c hc')
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 h'; exact isWord_deviceCardWords (hd d hd')
  have hlines : (lines (printDevices P).toList).tail =
      (P.models.map modelCardWords ++ P.devices.map deviceCardWords).map
        ([' '].intercalate ·) ++ lines (linText P.linear) := by
    rw [printDevices, String.toList_ofList, lines_head_flatMap _ title_words _ hX]
    rfl
  have hdev : ∀ l ∈ (P.models.map modelCardWords ++ P.devices.map deviceCardWords).map
      ([' '].intercalate ·), PlainLine true l := by
    intro l hl
    obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_append.1 hws with h' | h'
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 h'; exact plainLine_model (hm c hc')
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 h'; exact plainLine_device (hd d hd')
  have hpar := parse_print hL
  rw [parse, lines_print] at hpar
  have hchk : checkDevices P.linear P.models P.devices = .ok () := by
    revert hc
    cases checkDevices P.linear P.models P.devices with
    | error e => intro hc; simp [Except.toBool] at hc
    | ok u => intro _; rfl
  rw [parseDevices, hlines, splitDev_append_dev _ hdev, splitDev_linText hL]
  simp only [List.append_nil]
  cases hcs : cards (lines (linText P.linear)) with
  | error e => simp [hcs] at hpar
  | ok cs =>
    simp only [hcs] at hpar ⊢
    rw [hpar]
    simp only [readDevices, devCards_printed hm hd, hchk]

/-- **Agreement with the flat reader**: on a text none of whose lines after the title is a model
or device line, `.subckt` or `.ends` line, `parseDevices` reads the linear netlist that `parse`
reads, with no models and no devices. -/
theorem parseDevices_eq_parse (s : String)
    (h : ∀ l ∈ (lines s.toList).tail, PlainLine false l ∨ isEndLine l = true) :
    parseDevices s = (parse s).map fun L => ⟨L, [], []⟩ := by
  have hs : ∀ ls : List (List Char), (∀ l ∈ ls, PlainLine false l ∨ isEndLine l = true) →
      splitDev false ls = ([], ls) := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons l ls ih =>
      intro hl
      rcases hl l List.mem_cons_self with ⟨h1, h2, h3, h4⟩ | he
      · rw [splitDev, h1]
        simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false,
          ih fun m hm => hl m (List.mem_cons_of_mem _ hm)]
      · rw [splitDev, he]; rfl
  rw [parseDevices, hs _ h, parse]
  simp only
  cases cards (lines s.toList).tail with
  | error e => rfl
  | ok cs =>
    simp only
    cases resolve cs with
    | error e => rfl
    | ok L => simp [readDevices, devCards, checkDevices, Except.map]

end RoundTrip

end Cslib.Electrical.Text
