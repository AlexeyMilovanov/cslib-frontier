/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Foundations.Data.List.Append

/-!
# Hierarchical netlist text: subcircuits and included files

A reader (`Cslib.Electrical.Text.parseHier`) for netlists with subcircuit definitions
(`.subckt` … `.ends`), subcircuit calls (`X` lines) and included files (`.include`), in the
syntax of the ngspice manual [Vogt2026] (§2.6, §2.6.1–§2.6.3 and §2.8). It reads a superset of
the flat format of `Cslib.Electrical.Text.parse` (documented in
`CslibFrontier.Languages.Electrical.NetlistText`): the hierarchical text is flattened to the flat
cards of that reader, which are then resolved by `Cslib.Electrical.Text.resolve`, unchanged.

## The grammar, beyond the flat format

* **Included files.** A line `.include name` (in either case, §2.8) is replaced by the lines of
  the file `name`, which is looked up in a given list of file names and texts; the reader does
  no input or output. The name is one word, optionally in double quotes, which are removed (the
  form KiCad writes); it is compared exactly. An included file has no title line, may include
  further files, and may not contain a `.end` line. A file that includes itself, directly or
  through others, and a file not in the list are rejected.
* **Definitions** (§2.6.1, §2.6.2). `.subckt name n1 n2 …` starts the definition of the
  subcircuit `name` with the ports `n1, n2, …` (at least one, none of them `0`, pairwise distinct
  up to case), and the next `.ends` or `.ends name` line ends it; a name on the `.ends` line must
  be the definition's (up to case; ngspice does not check it). The lines between are element
  lines and subcircuit calls. Definitions inside definitions, `.probe` lines inside definitions,
  a `.ends` outside a definition, a definition without `.ends` and two definitions whose names
  differ only in case (ngspice requires subcircuit names to be unique, §2.11.4) are rejected.
  Subcircuit parameters (§2.11.3) are not supported: a word `name=value` is rejected.
* **Subcircuit calls** (§2.6.3). `Xname n1 … nk sub` is an instance of the subcircuit `sub`
  (looked up up to case) with the nodes `n1, …, nk`, which must be as many as `sub` has ports.
  Definitions may come before or after their calls. A call of an undefined subcircuit, a call
  with the wrong number of nodes and a recursive call (a subcircuit that calls itself, directly
  or through others) are rejected with a message.
* **Flattening** is the text expansion of §2.6: the instance `Xname` of `sub` is replaced by the
  lines of `sub`'s definition, in place, with the port `n_i` renamed to the instance's `i`-th
  node, the ground `0` left as it is, every other node `n` renamed to `Xname.n`, and every
  element `Rname` renamed to `R.Xname.Rname`; nested instances prefix their own names in turn,
  so the element `R21` of the instance `Xsub2` inside the instance `Xsub1` is
  `R.Xsub1.Xsub2.R21` and its internal node `int2` is `Xsub1.Xsub2.int2`. These are the names
  ngspice gives (§13.8.3, up to case: ngspice converts its input to lower case), so `.probe`
  lines can refer to them. The element order is that of the expanded text.
* **Names in a hierarchical netlist.** Inside a definition, and at the top level of a netlist
  with a subcircuit call, node, element and instance names may not contain `.`, the separator
  of the qualified names above; then no qualified name can coincide with another name (see the
  hygiene lemmas below). Inside a definition, node names (ports included) that differ only in
  case, and element or instance names that differ only in case, are rejected, as at the top
  level. `.probe` lines may name qualified nodes and elements.

Every other line is read as by `Cslib.Electrical.Text.parse`. On a text without `.subckt`,
`.ends`, `.include` and `X` lines and without the node `gnd` (below), `parseHier` is `parse`
(`Cslib.Electrical.Text.parseHier_eq_parse`).

Readings and rejections of `parseHier` are checked as those of `parse` are, with `decide_parse`,
which reports the reader's message when a text expected to be read is rejected.

**The ground `gnd`.** ngspice reads the node `gnd`, in any case, as the ground `0` (§2.1.3.5);
`parse` rejects it. This reader replaces it by `0` in the node positions of element, `.probe v`
and subcircuit-call lines (`Cslib.Electrical.Text.mapGnd`), since KiCad's standard ground symbol
names the ground `GND`; a value `gnd` (as in `R1 a b gnd`) is still rejected. A port named `gnd`
is still rejected.

**KiCad.** The SPICE export of KiCad 10.0.8 (`kicad-cli sch export netlist --format spice`) is
flat apart from subcircuit-bound symbols: KiCad expands hierarchical sheets itself (nets
`/sheet/net`, elements renumbered `R101`, `R201`, …) and writes each symbol bound to a
`.subckt` model as a call `XU1 … name`, with a line `.include "<absolute path>"` per model file.
It starts with `.title KiCad schematic` (read as the title), ends with `.end`, and may leave
blanks at the ends of lines. The included files are given to this reader as a list of names and
texts, the name as written in the export (the absolute path, without the quotes). The tests
read two such exports. Not accepted from KiCad's output: analysis and output directives the
schematic carries (`.tran`, `.save`, `.probe alli`, …), which are rejected as by `parse`, and
non-constant sources (`SINE(…)`). KiCad writes no `.probe` lines of this reader's form; the
`spicemodel` export format, which wraps the netlist in an unnamed `.subckt`, is not supported.

## Main definitions

* `Cslib.Electrical.Text.Subckt`, `Cslib.Electrical.Text.Deck`: the definitions and the top
  level of a hierarchical netlist.
* `Cslib.Electrical.Text.expand`: flattening.
* `Cslib.Electrical.Text.parseHier`: the reader.

The include and grouping steps (`expandIncludes`, `group`, …) are public only because the
exposed body of `parseHier`, which the kernel evaluates in importing modules, refers to them;
the lemmas about them that serve only `parseHier_eq_parse` are private.

## Main results

* `Cslib.Electrical.Text.parseHier_eq_parse`: agreement with `parse` on flat texts.
* `Cslib.Electrical.Text.ports_dotFree_of_checkDeck`: an accepted deck meets the hypothesis of
  `expand_eq_map`.
* `Cslib.Electrical.Text.expand_eq_map`, `Cslib.Electrical.Text.expand_inst`: flattening
  commutes with renaming, so an instance flattens as its subcircuit flattened first and then
  renamed.
* `Cslib.Electrical.Text.Env.enter_node_zero`, `Cslib.Electrical.Text.Env.enter_node_port`,
  `Cslib.Electrical.Text.Env.enter_node_internal`,
  `Cslib.Electrical.Text.qualNode_ne_dotFree`, `Cslib.Electrical.Text.qualNode_inj`,
  `Cslib.Electrical.Text.qualify_inj_instance`, `Cslib.Electrical.Text.qualify_ne_dotFree`:
  hygiene of the renaming.

## References

* [Vogt2026]: H. Vogt, G. Atkinson, D. Warning, P. Nenzi, *Ngspice User's Manual, Version 46*,
  March 31st, 2026: §2.1.3.5 (ground), §2.6 (pp. 56–57), §2.8 (p. 58), §2.11.4 (p. 62),
  §13.8.3 (pp. 462–463).
-/

public section

namespace Cslib.Electrical.Text

/-! ### Lines of a hierarchical netlist -/

/-- A line of a hierarchical netlist. -/
inductive HLine where
  /-- An element or probe line of the flat format. -/
  | card (c : Card)
  /-- A subcircuit call `Xname nodes… sub`. -/
  | inst (name : List Char) (nodes : List (List Char)) (sub : List Char)
  /-- `.subckt name ports…`. -/
  | subckt (name : List Char) (ports : List (List Char))
  /-- `.ends [name]`. -/
  | ends (name : Option (List Char))
  deriving @[expose] DecidableEq

/-- Whether `w` contains no `.`. -/
@[expose] def isDotFree (w : List Char) : Bool := !w.contains '.'

/-- Whether `w` starts with `x` or `X`, the letter of a subcircuit call. -/
@[expose] def isInstWord (w : List Char) : Bool := w.head?.map Char.toLower == some 'x'

/-- A subcircuit call, after its name. -/
@[expose] def instLine (name : List Char) (ws : List (List Char)) : Except String HLine :=
  match ws.getLast? with
  | some sub =>
    if isName name && !ws.dropLast.isEmpty && ws.dropLast.all isNodeName && isName sub then
      .ok (.inst name ws.dropLast sub)
    else .error ("malformed subcircuit call: " ++ String.ofList name)
  | none => .error ("malformed subcircuit call: " ++ String.ofList name)

/-- A `.subckt` line, after `.subckt`. -/
@[expose] def subcktLine : List (List Char) → Except String HLine
  | name :: ports =>
    if isName name && !ports.isEmpty && ports.all (fun p => isNodeName p && p != ['0']) then
      .ok (.subckt name ports)
    else .error "malformed .subckt"
  | [] => .error "malformed .subckt"

/-- A `.ends` line, after `.ends`. -/
@[expose] def endsLine : List (List Char) → Except String HLine
  | [] => .ok (.ends none)
  | [n] => .ok (.ends (some n))
  | _ => .error "malformed .ends"

/-- A line of a hierarchical text other than a blank, comment or `.end` line, with first word
`w` and further words `ws`: as `Cslib.Electrical.Text.cardOf` reads it, and also `.subckt`,
`.ends` and subcircuit calls. -/
@[expose] def hcardOf (w : List Char) (ws : List (List Char)) : Except String HLine :=
  if lower w == ".probe".toList then (probeCard ws).map .card
  else if lower w == ".subckt".toList then subcktLine ws
  else if lower w == ".ends".toList then endsLine ws
  else if w.head? == some '.' then .error ("unsupported directive: " ++ String.ofList w)
  else if isInstWord w then instLine w ws
  else (elementCard w ws).map .card

/-- The lines after the title, up to the `.end` line, as `Cslib.Electrical.Text.cards` reads
them (`Cslib.Electrical.Text.readCards`), and also `.subckt`, `.ends` and subcircuit calls. -/
@[expose] def hcards : List (List Char) → Except String (List HLine) := readCards hcardOf

/-- Whether a word is `gnd`, in any case. -/
@[expose] def isGnd (w : List Char) : Bool := lower w == "gnd".toList

/-- **The ground `gnd`**: a node `gnd`, in any case, is replaced by `0`, as ngspice does by
default (ngspice treats `gnd` as the ground, §2.1.3.5 of [Vogt2026]). Only node positions are
rewritten: the nodes of an element line (its first `arity` words after the name), the nodes of a
subcircuit call (all words after the name but the last, the subcircuit), and the nodes of a
`.probe v` line. A value, a subcircuit name or a `.probe i` element named `gnd` is left as it
is. A line with a word `gnd` after its first is rebuilt from its words, separated by single
spaces; other lines, directives other than `.probe` and comment lines are unchanged. -/
@[expose] def mapGnd (l : List Char) : List Char :=
  match words l with
  | w :: ws =>
    if (w.head? != some '.' || lower w == ".probe".toList) && w.head? != some '*' && ws.any isGnd
    then
      let g (v : List Char) : List Char := if isGnd v then ['0'] else v
      let n := arity (w.headD ' ').toLower
      [' '].intercalate (w ::
        if lower w == ".probe".toList then
          (match ws with
          | k :: ps => if lower k == ['v'] then k :: ps.map g else ws
          | [] => ws)
        else if isInstWord w then ws.dropLast.map g ++ ws.getLast?.toList
        else (ws.take n).map g ++ ws.drop n)
    else l
  | [] => l

/-- Whether a line is one of the lines this reader adds to the flat format: `.subckt`, `.ends`,
`.include`, a subcircuit call, or a line that names the ground `gnd` after its first word. -/
@[expose] def isHierLine (l : List Char) : Bool :=
  match words l with
  | w :: ws => lower w == ".subckt".toList || lower w == ".ends".toList ||
      lower w == ".include".toList || isInstWord w || ws.any isGnd
  | [] => false

/-! ### Included files -/

/-- A file name, without surrounding double quotes. -/
@[expose] def unquote (w : List Char) : List Char :=
  match w with
  | '"' :: r@(_ :: _) => if r.getLast? == some '"' then r.dropLast else w
  | _ => w

/-- Whether a line is a `.end` line. -/
@[expose] def isEndLine (l : List Char) : Bool := (words l).head?.map lower == some ".end".toList

/-- One level of include expansion, with `rec` expanding the lines of an included file in the
list of files without it; `all` holds the names of all files, for the messages. -/
@[expose] def includeWith (rec : List (List Char × String) → List (List Char) →
      Except String (List (List Char)))
    (all : List (List Char)) (files : List (List Char × String)) :
    List (List Char) → Except String (List (List Char))
  | [] => .ok []
  | l :: ls =>
    match words l with
    | w :: ws =>
      if lower w == ".include".toList then
        match ws with
        | [f] =>
          match files.find? (·.1 == unquote f) with
          | some (_, t) =>
            let fl := lines t.toList
            if fl.any isEndLine then .error ("`.end` in included file " ++ String.ofList f)
            else
              match rec (files.filter (·.1 != unquote f)) fl, includeWith rec all files ls with
              | .ok a, .ok b => .ok (a ++ b)
              | .error e, _ => .error e
              | _, .error e => .error e
          | none =>
            .error ((if unquote f ∈ all then "recursive .include: " else "unknown file: ") ++
              String.ofList (unquote f))
        | _ => .error "malformed .include"
      else (includeWith rec all files ls).map (l :: ·)
    | [] => (includeWith rec all files ls).map (l :: ·)

/-- Include expansion, with `n` levels of nesting. -/
@[expose] def expandIncludes (all : List (List Char)) :
    ℕ → List (List Char × String) → List (List Char) → Except String (List (List Char))
  | 0 => includeWith (fun _ _ => .error "includes nested too deeply") all
  | n + 1 => includeWith (expandIncludes all n) all

/-! ### Definitions and the top level -/

/-- An element line or a subcircuit call of a hierarchical netlist (the top level may also have
probe lines). -/
inductive HItem where
  /-- An element or probe line. -/
  | card (c : Card)
  /-- A subcircuit call `Xname nodes… sub`. -/
  | inst (name : List Char) (nodes : List (List Char)) (sub : List Char)
  deriving @[expose] DecidableEq

/-- A subcircuit definition. -/
structure Subckt where
  /-- The subcircuit name. -/
  name : List Char
  /-- The ports. -/
  ports : List (List Char)
  /-- The element lines and subcircuit calls of the definition. -/
  body : List HItem
  deriving @[expose] DecidableEq

/-- A hierarchical netlist: its definitions and its top level. -/
structure Deck where
  /-- The subcircuit definitions. -/
  defs : List Subckt
  /-- The top level. -/
  top : List HItem
  deriving @[expose] DecidableEq

/-- Grouping lines into definitions and the top level; `cur` is the open definition (its name,
ports and lines so far, in reverse). -/
@[expose] def group :
    Option (List Char × List (List Char) × List HItem) → List HLine → Except String Deck
  | none, [] => .ok ⟨[], []⟩
  | some (n, _, _), [] => .error ("missing .ends for " ++ String.ofList n)
  | none, .card c :: ls => (group none ls).map fun d => { d with top := .card c :: d.top }
  | none, .inst x ns s :: ls => (group none ls).map fun d => { d with top := .inst x ns s :: d.top }
  | none, .subckt n ps :: ls => group (some (n, ps, [])) ls
  | none, .ends _ :: _ => .error ".ends without .subckt"
  | some (n, ps, acc), .card c :: ls =>
    match c with
    | .element .. => group (some (n, ps, .card c :: acc)) ls
    | _ => .error ".probe inside .subckt"
  | some (n, ps, acc), .inst x ns s :: ls => group (some (n, ps, .inst x ns s :: acc)) ls
  | some _, .subckt _ _ :: _ => .error "nested .subckt definition"
  | some (n, ps, acc), .ends e :: ls =>
    if e.all (fun e => lower e == lower n) then
      (group none ls).map fun d => { d with defs := ⟨n, ps, acc.reverse⟩ :: d.defs }
    else .error ".ends name does not match .subckt"

/-- The node names of element lines and subcircuit calls. -/
@[expose] def itemNodes (is : List HItem) : List (List Char) :=
  is.flatMap fun
    | .card (.element _ ns _ _) => ns
    | .inst _ ns _ => ns
    | _ => []

/-- The names of element lines and subcircuit calls. -/
@[expose] def itemNames (is : List HItem) : List (List Char) :=
  is.flatMap fun
    | .card (.element n _ _ _) => [n]
    | .inst n _ _ => [n]
    | _ => []

/-- Whether an item is a subcircuit call. -/
@[expose] def HItem.isInst : HItem → Bool
  | .inst .. => true
  | _ => false

/-- The checks of a definition: no `.` in its names, no two node names or two element names
that differ only in case, and distinct ports. -/
@[expose] def checkSubckt (S : Subckt) : Except String Unit :=
  let msg := fun m => Except.error (m ++ " in .subckt " ++ String.ofList S.name)
  if !(S.ports ++ itemNodes S.body ++ itemNames S.body).all isDotFree then msg "`.` in a name"
  else if !(S.ports.map lower).Nodup then msg "duplicate ports"
  else if !((S.ports ++ itemNodes S.body).eraseDups.map lower).Nodup then
    msg "node names that differ only in case"
  else if !((itemNames S.body).map lower).Nodup then msg "duplicate element names"
  else .ok ()

/-- The checks of all definitions; the first error wins. -/
@[expose] def checkSubckts : List Subckt → Except String Unit
  | [] => .ok ()
  | S :: Ss =>
    match checkSubckt S with
    | .error e => .error e
    | .ok _ => checkSubckts Ss

/-- The checks of a deck: subcircuit names distinct up to case, every definition checked, and,
if the top level has a subcircuit call, no `.` in its node, element and instance names and no
two instance names that differ only in case. -/
@[expose] def checkDeck (d : Deck) : Except String Unit :=
  if !((d.defs.map (lower ·.name))).Nodup then .error "duplicate subcircuit names" else
  match checkSubckts d.defs with
  | .error e => .error e
  | .ok _ =>
    if d.top.any HItem.isInst then
      if !(itemNodes d.top ++ itemNames d.top).all isDotFree then
        .error "`.` in a name of a netlist with subcircuit calls"
      else if !((itemNames d.top).map lower).Nodup then .error "duplicate element names"
      else .ok ()
    else .ok ()

/-! ### Flattening -/

/-- The renaming in force while expanding a definition: the prefix of the instance path
(`Xsub1.Xsub2.`, or empty at the top level) and the ports with the actual nodes they stand
for. -/
structure Env where
  /-- The prefix of qualified names. -/
  pre : List Char
  /-- The ports of the definition being expanded. -/
  ports : List (List Char)
  /-- The actual nodes of the ports, in order. -/
  actual : List (List Char)

/-- The top level: no prefix, no ports. -/
@[expose] def Env.top : Env := ⟨[], [], []⟩

/-- The renaming of a node: the ground stays the ground, a port becomes its actual node, and any
other node `n` becomes `pre ++ n`. -/
@[expose] def Env.node (e : Env) (n : List Char) : List Char :=
  if n = ['0'] then ['0'] else if n ∈ e.ports then e.actual.getD (e.ports.idxOf n) []
  else e.pre ++ n

/-- **The qualified name of an element** with the prefix `pre`: the type letter, a dot, the
prefix and the name, `R1 ↦ R.Xsub1.R1`; a name already qualified (its second letter is a dot)
gets the prefix after its type letter, `R.Xsub2.R21 ↦ R.Xsub1.Xsub2.R21`. -/
@[expose] def qualify (pre name : List Char) : List Char :=
  if pre = [] then name else
  match name with
  | [] => []
  | c :: r => c :: '.' :: (pre ++ if r.head? = some '.' then r.tail else c :: r)

/-- The renaming of a card: element names qualified, nodes renamed; probes unchanged. -/
@[expose] def Env.card (e : Env) : Card → Card
  | .element n ns v ac => .element (qualify e.pre n) (ns.map e.node) v ac
  | c => c

/-- The renaming for the instance `x` of `S` with the actual nodes `ns` (renamed by `e`). -/
@[expose] def Env.enter (e : Env) (x : List Char) (ns : List (List Char)) (S : Subckt) : Env :=
  ⟨e.pre ++ x ++ ['.'], S.ports, ns.map e.node⟩

/-- One level of flattening, with `rec` flattening the body of an instance in the definitions
without it; `all` holds the (lower-case) names of all definitions, for the messages. -/
@[expose] def expandWith (rec : List Subckt → Env → List HItem → Except String (List Card))
    (all : List (List Char)) (D : List Subckt) (e : Env) :
    List HItem → Except String (List Card)
  | [] => .ok []
  | .card c :: is => (expandWith rec all D e is).map (e.card c :: ·)
  | .inst x ns s :: is =>
    match D.find? (fun S => lower S.name == lower s) with
    | none =>
      .error ((if lower s ∈ all then "recursive subcircuit call: " else
        "undefined subcircuit: ") ++ String.ofList s)
    | some S =>
      if ns.length != S.ports.length then
        .error ("wrong number of nodes in " ++ String.ofList x)
      else
        match rec (D.filter (fun T => lower T.name != lower s)) (e.enter x ns S) S.body,
          expandWith rec all D e is with
        | .ok a, .ok b => .ok (a ++ b)
        | .error m, _ => .error m
        | _, .error m => .error m

/-- **Flattening** with `n` levels of nesting: the cards of the items `is` in the definitions
`D`, renamed by `e`. -/
@[expose] def expand (all : List (List Char)) : ℕ → List Subckt → Env → List HItem →
    Except String (List Card)
  | 0 => expandWith (fun _ _ _ => .error "subcircuits nested too deeply") all
  | n + 1 => expandWith (expand all n) all

/-- The flat cards of the lines of a hierarchical text after include expansion. -/
@[expose] def flattenLines (ls : List (List Char)) : Except String (List Card) :=
  match hcards (ls.map mapGnd) with
  | .error e => .error e
  | .ok hs =>
    match group none hs with
    | .error e => .error e
    | .ok d =>
      match checkDeck d with
      | .error e => .error e
      | .ok _ => expand (d.defs.map (lower ·.name)) (d.defs.length + 1) d.defs Env.top d.top

/-- The flat cards of a hierarchical text, with the files `files` for `.include`. -/
@[expose] def flatCards (files : List (List Char × String)) (s : String) :
    Except String (List Card) :=
  match expandIncludes (files.map (·.1)) files.length files (lines s.toList).tail with
  | .error e => .error e
  | .ok ls => flattenLines ls

/-- **The hierarchical reader**: the netlist described by a text with subcircuits, with the
files `files` (names and texts) for `.include`, or the reason it is rejected. -/
@[expose] def parseHier (files : List (List Char × String)) (s : String) :
    Except String ParsedNetlist :=
  match flatCards files s with
  | .ok cs => resolve cs
  | .error e => .error e

/-! ### Agreement with the flat reader -/

private theorem hcards_eq_map_cards (ls : List (List Char))
    (h : ∀ l ∈ ls, isHierLine l = false) : hcards ls = (cards ls).map (List.map HLine.card) :=
  readCards_map HLine.card ls fun l hl w ws hw _ _ => by
    have hl := h l hl
    simp only [isHierLine, hw, Bool.or_eq_false_iff] at hl
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩ := hl
    simp only [hcardOf, cardOf, h1, h2, h4, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

private theorem includeWith_eq_ok {rec} {all files} : ∀ ls : List (List Char),
    (∀ l ∈ ls, isHierLine l = false) → includeWith rec all files ls = .ok ls
  | [], _ => rfl
  | l :: ls, h => by
    have ih := includeWith_eq_ok (rec := rec) (all := all) (files := files) ls
      fun l hl => h l (.tail _ hl)
    have hl := h l (.head _)
    unfold isHierLine at hl
    rw [includeWith]
    cases hw : words l with
    | nil => simp [ih, Except.map]
    | cons w ws =>
      simp only [hw, Bool.or_eq_false_iff] at hl
      simp only [hl.1.1.2, Bool.false_eq_true, ite_false, ih]
      rfl

private theorem expandIncludes_eq_ok {all} {ls : List (List Char)}
    (h : ∀ l ∈ ls, isHierLine l = false) :
    ∀ n files, expandIncludes all n files ls = .ok ls
  | 0, _ => includeWith_eq_ok ls h
  | _ + 1, _ => includeWith_eq_ok ls h

private theorem mapGnd_eq {l : List Char} (h : isHierLine l = false) : mapGnd l = l := by
  unfold isHierLine at h
  unfold mapGnd
  cases hw : words l with
  | nil => rfl
  | cons w ws =>
    simp only [hw, Bool.or_eq_false_iff] at h
    simp [h.2]

private theorem group_map_card : ∀ cs : List Card,
    group none (cs.map HLine.card) = .ok ⟨[], cs.map HItem.card⟩
  | [] => rfl
  | c :: cs => by simp [group, group_map_card cs, Except.map]

theorem Env.top_node : Env.top.node = id := by
  funext n
  simp only [Env.node, Env.top, List.not_mem_nil, ite_false, List.nil_append, id]
  split_ifs <;> simp_all

theorem Env.top_card (c : Card) : Env.top.card c = c := by
  cases c with
  | element n ns v ac =>
    simp only [Env.card, Env.top_node, List.map_id]
    simp [qualify, Env.top]
  | _ => rfl

theorem Env.top_enter (x : List Char) (ns : List (List Char)) (S : Subckt) :
    Env.top.enter x ns S = ⟨x ++ ['.'], S.ports, ns⟩ := by
  simp only [Env.enter, Env.top_node, List.map_id]
  simp [Env.top]

private theorem expandWith_map_card {rec all D} : ∀ cs : List Card,
    expandWith rec all D Env.top (cs.map HItem.card) = .ok cs
  | [] => rfl
  | c :: cs => by simp [expandWith, expandWith_map_card cs, Env.top_card, Except.map]

/-- **Agreement with the flat reader.** On a text none of whose lines after the title is a
`.subckt`, `.ends` or `.include` line, a subcircuit call or a line naming `gnd`, the
hierarchical reader is `Cslib.Electrical.Text.parse`, whatever the files. -/
theorem parseHier_eq_parse (files : List (List Char × String)) (s : String)
    (h : ∀ l ∈ (lines s.toList).tail, isHierLine l = false) : parseHier files s = parse s := by
  unfold parseHier flatCards flattenLines parse
  rw [expandIncludes_eq_ok h]
  dsimp only
  rw [List.map_congr_left (fun l hl => mapGnd_eq (h l hl)), List.map_id',
    hcards_eq_map_cards _ h]
  cases cards (lines s.toList).tail with
  | error e => rfl
  | ok cs =>
    simp only [Except.map, group_map_card]
    have hd : checkDeck ⟨[], cs.map HItem.card⟩ = .ok () := by
      simp [checkDeck, checkSubckts, HItem.isInst]
    rw [hd]
    cases n : ([] : List Subckt).length + 1 with
    | zero => simp at n
    | succ m => simp [expand, expandWith_map_card]

/-! ### Flattening commutes with renaming -/

theorem qualify_qualify (pre q n : List Char) :
    qualify pre (qualify q n) = qualify (pre ++ q) n := by
  by_cases hq : q = []
  · simp [hq, qualify]
  unfold qualify
  by_cases hp : pre = []
  · simp [hp]
  · cases n with
    | nil => simp [hp, hq]
    | cons c r => simp [hp, hq]

private theorem not_mem_of_dotFree {ps : List (List Char)} (hp : ∀ p ∈ ps, isDotFree p = true)
    (x n : List Char) : x ++ '.' :: n ∉ ps := fun hm => by
  have := hp _ hm
  simp [isDotFree] at this

/-- The renaming for an instance is the renaming for the instance at the top level followed by
the renaming of the enclosing definition. -/
theorem Env.node_enter {e : Env} {x : List Char} {ns : List (List Char)} {S : Subckt}
    (hl : ns.length = S.ports.length) (he : ∀ p ∈ e.ports, isDotFree p = true) (m : List Char) :
    (e.enter x ns S).node m = e.node ((Env.top.enter x ns S).node m) := by
  rw [Env.top_enter]
  simp only [Env.node, Env.enter]
  by_cases h0 : m = ['0']
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases hm : m ∈ S.ports
    · have hi : S.ports.idxOf m < ns.length := hl ▸ List.idxOf_lt_length_of_mem hm
      simp only [hm, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, ↓Char.isValue]
      rfl
    · have hx : x ++ ['.'] ++ m = x ++ '.' :: m := by simp
      have hne : x ++ '.' :: m ≠ ['0'] := fun h => by
        have : '.' ∈ x ++ '.' :: m := by simp
        rw [h] at this
        simp at this
      simp [hm, hx, hne, not_mem_of_dotFree he]

theorem Env.card_enter {e : Env} {x : List Char} {ns : List (List Char)} {S : Subckt}
    (hl : ns.length = S.ports.length) (he : ∀ p ∈ e.ports, isDotFree p = true) (c : Card) :
    (e.enter x ns S).card c = e.card ((Env.top.enter x ns S).card c) := by
  cases c with
  | element n nodes v ac =>
    simp only [Env.card, List.map_map]
    congr 1
    · rw [Env.top_enter]
      simp only [Env.enter]
      rw [qualify_qualify, List.append_assoc]
    · exact List.map_congr_left fun m _ => Env.node_enter hl he m
  | _ => rfl

/-- One level of flattening commutes with renaming, if the nested level does. -/
private theorem expandWith_eq_map
    {rec : List Subckt → Env → List HItem → Except String (List Card)}
    (hrec : ∀ D e is, (∀ S ∈ D, ∀ p ∈ S.ports, isDotFree p = true) →
      (∀ p ∈ e.ports, isDotFree p = true) →
      rec D e is = (rec D Env.top is).map (List.map e.card))
    (all : List (List Char)) (D : List Subckt) (e : Env)
    (hD : ∀ S ∈ D, ∀ p ∈ S.ports, isDotFree p = true) (he : ∀ p ∈ e.ports, isDotFree p = true) :
    ∀ is, expandWith rec all D e is = (expandWith rec all D Env.top is).map (List.map e.card)
  | [] => rfl
  | .card c :: is => by
    have ih := expandWith_eq_map hrec all D e hD he is
    simp only [expandWith, ih]
    cases expandWith rec all D Env.top is <;> simp [Except.map, Env.top_card]
  | .inst x ns s :: is => by
    have ih := expandWith_eq_map hrec all D e hD he is
    simp only [expandWith]
    cases hf : D.find? (fun S => lower S.name == lower s) with
    | none => rfl
    | some S =>
      simp only
      split_ifs with hl
      · rfl
      · have hl' : ns.length = S.ports.length := by simpa using hl
        have hS : S ∈ D := List.mem_of_find?_eq_some hf
        have hD' : ∀ T ∈ D.filter (fun T => lower T.name != lower s), ∀ p ∈ T.ports,
            isDotFree p = true := fun T hT => hD T (List.mem_of_mem_filter hT)
        rw [hrec _ (e.enter x ns S) _ hD' (hD S hS), hrec _ (Env.top.enter x ns S) _ hD'
          (hD S hS), ih]
        cases rec (D.filter (fun T => lower T.name != lower s)) Env.top S.body <;>
          cases expandWith rec all D Env.top is <;>
          simp [Except.map, List.map_map, Function.comp_def, Env.card_enter hl' he]

/-- **Flattening commutes with renaming**: flattening items in the renaming `e` is flattening
them at the top level and then renaming the result by `e`, when no port contains a `.`
(which `Cslib.Electrical.Text.checkDeck` ensures). -/
theorem expand_eq_map (all : List (List Char)) :
    ∀ (n : ℕ) (D : List Subckt) (e : Env) (is : List HItem),
      (∀ S ∈ D, ∀ p ∈ S.ports, isDotFree p = true) → (∀ p ∈ e.ports, isDotFree p = true) →
      expand all n D e is = (expand all n D Env.top is).map (List.map e.card)
  | 0, D, e, is, hD, he => expandWith_eq_map (fun _ _ _ _ _ => rfl) all D e hD he is
  | n + 1, D, e, is, hD, he => expandWith_eq_map (expand_eq_map all n) all D e hD he is

/-- **An instance flattens as its subcircuit flattened first**: the cards of the instance `x`
of `S` with the nodes `ns`, in the renaming `e`, are the cards of `S`'s body flattened on its
own (at the top level, with its port names), renamed by `e.enter x ns S`: ports to the
instance's actual nodes, the ground to the ground, other nodes and element names qualified by
the instance path. -/
theorem expand_inst (all : List (List Char)) (n : ℕ) (D : List Subckt) (e : Env)
    (x : List Char) (ns : List (List Char)) (s : List Char) {S : Subckt}
    (hD : ∀ S ∈ D, ∀ p ∈ S.ports, isDotFree p = true)
    (hS : D.find? (fun S => lower S.name == lower s) = some S)
    (hl : ns.length = S.ports.length) :
    expand all (n + 1) D e [.inst x ns s] =
      (expand all n (D.filter fun T => lower T.name != lower s) Env.top S.body).map
        (List.map (e.enter x ns S).card) := by
  have hS' : S ∈ D := List.mem_of_find?_eq_some hS
  have hD' : ∀ T ∈ D.filter (fun T => lower T.name != lower s), ∀ p ∈ T.ports,
      isDotFree p = true := fun T hT => hD T (List.mem_of_mem_filter hT)
  rw [show expand all (n + 1) = expandWith (expand all n) all from rfl]
  simp only [expandWith, hS, hl, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [expand_eq_map all n _ _ _ hD' (hD S hS')]
  cases expand all n (D.filter fun T => lower T.name != lower s) Env.top S.body <;>
    simp [Except.map]

/-! ### Hygiene of the renaming -/

/-- The ground stays the ground. -/
theorem Env.enter_node_zero (e : Env) (x : List Char) (ns : List (List Char)) (S : Subckt) :
    (e.enter x ns S).node ['0'] = ['0'] := by
  simp [Env.node]

/-- The `i`-th port is renamed to the instance's `i`-th actual node. -/
theorem Env.enter_node_port (e : Env) (x : List Char) (ns : List (List Char)) (S : Subckt)
    (hp : S.ports.Nodup) (h0 : ['0'] ∉ S.ports) (hl : ns.length = S.ports.length) (i : ℕ)
    (hi : i < S.ports.length) :
    (e.enter x ns S).node S.ports[i] = e.node ns[i] := by
  have hne : S.ports[i] ≠ ['0'] := fun h => h0 (h ▸ List.getElem_mem hi)
  simp [Env.node, Env.enter, hne, List.Nodup.idxOf_getElem hp, List.getElem?_eq_getElem (hl ▸ hi)]

/-- Every other node `m` of the instance `x` is renamed to `pre ++ x ++ "." ++ m`. -/
theorem Env.enter_node_internal (e : Env) (x : List Char) (ns : List (List Char)) (S : Subckt)
    {m : List Char} (h0 : m ≠ ['0']) (hm : m ∉ S.ports) :
    (e.enter x ns S).node m = e.pre ++ x ++ '.' :: m := by
  simp [Env.node, Env.enter, h0, hm]

/-- **Internal nodes are fresh**: a name without `.` (a top-level node of a netlist with
subcircuit calls) is never the name `x.m` of an internal node. -/
theorem qualNode_ne_dotFree {w : List Char} (hw : isDotFree w = true) (x m : List Char) :
    w ≠ x ++ '.' :: m := by
  rintro rfl
  simp [isDotFree] at hw

/-- **Internal nodes of distinct instances are distinct**: for instance names without `.`, the
qualified name `x.m` determines the instance `x` and the node `m`. -/
theorem qualNode_inj {x y m m' : List Char} (hx : isDotFree x = true)
    (hy : isDotFree y = true) (h : x ++ '.' :: m = y ++ '.' :: m') : x = y ∧ m = m' :=
  (List.append_cons_inj_of_notMem_prefix (by simpa [isDotFree] using hx)
    (by simpa [isDotFree] using hy)).1 h

/-- **Element names of distinct instances are distinct**: the qualified names
`c.x.…` of elements of the instance `x` and `d.y.…` of the instance `y` (instance names
without `.`) coincide only if `x = y`. -/
theorem qualify_inj_instance {x y a b : List Char} (hx : isDotFree x = true)
    (hy : isDotFree y = true) (ha : a ≠ []) (hb : b ≠ [])
    (h : qualify (x ++ ['.']) a = qualify (y ++ ['.']) b) : x = y := by
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hb
  simp only [qualify, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ite_false,
    List.cons.injEq, List.append_assoc, List.cons_append, List.nil_append, true_and] at h
  exact (qualNode_inj hx hy h.2).1

/-- **Element names of instances are fresh**: a name without `.` (a top-level element of a
netlist with subcircuit calls) is never the qualified name of an element of an instance. -/
theorem qualify_ne_dotFree {w : List Char} (hw : isDotFree w = true) (x a : List Char)
    (ha : a ≠ []) : w ≠ qualify (x ++ ['.']) a := by
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil ha
  rintro rfl
  simp [qualify, isDotFree] at hw

/-- The checks of a deck ensure the hypothesis of `Cslib.Electrical.Text.expand_eq_map`: no
port contains a `.`. -/
theorem ports_dotFree_of_checkDeck {d : Deck} (h : checkDeck d = .ok ()) :
    ∀ S ∈ d.defs, ∀ p ∈ S.ports, isDotFree p = true := by
  have key : ∀ Ss : List Subckt, checkSubckts Ss = .ok () →
      ∀ S ∈ Ss, ∀ p ∈ S.ports, isDotFree p = true := by
    intro Ss
    induction Ss with
    | nil => simp
    | cons S Ss ih =>
      intro hc T hT p hp
      unfold checkSubckts at hc
      cases hS : checkSubckt S with
      | error e => simp [hS] at hc
      | ok u =>
        rw [hS] at hc
        rcases List.mem_cons.1 hT with rfl | hT
        · unfold checkSubckt at hS
          by_contra hp'
          have h2 : ∃ x ∈ T.ports, isDotFree x = false := ⟨p, hp, by simpa using hp'⟩
          simp [h2] at hS
        · exact ih hc T hT p hp
  unfold checkDeck at h
  cases hc : checkSubckts d.defs with
  | error e =>
    rw [hc] at h
    split_ifs at h
  | ok u => exact key _ hc

end Cslib.Electrical.Text
