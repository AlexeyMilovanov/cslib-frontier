/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortWiring.OpenSemantics
public import CslibFrontier.Languages.Electrical.NetlistDecomposition

/-!
# Joined netlists with paired port currents and ground-referenced parts

Formalizes Brune's paired-port-currents condition `Text.Decomposition.Paired` on a checked
decomposition and proves the structural sufficient condition `Text.Decomposition.GroundReferenced`.

## Main definitions

* `Cslib.Electrical.Text.Decomposition.Paired`: Brune's condition on a decomposition wiring.
* `Cslib.Electrical.Text.Decomposition.GroundReferenced`: each port of a part has one terminal at
  the ground and the part's terminals are exactly the non-ground terminals of its ports.

## Main results

* `Cslib.Electrical.Part.sum_injection_rename`: port currents summed over local nodes sent to a
  global node match the renamed ports' injection.
* `Cslib.Electrical.Text.Decomposition.exists_isPortOperatingPoint_of_parts`: part operating points
  with balancing port currents join into a netlist operating point.
* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_iff_of_paired`: joined port behaviour under
  `Paired`.
* `Cslib.Electrical.Text.Decomposition.paired_of_groundReferenced`: ground-referenced parts always
  satisfy `Paired`.
* `Cslib.Electrical.Text.Decomposition.dcPortBehavior_iff_of_groundReferenced`: joined port
  behaviour of ground-referenced parts in terms of the parts' port behaviours.
-/

public section

open Set Finset

namespace Cslib.Electrical

/-- The ground node `0` of a part maps to global ground `0`. -/
theorem Part.node_zero (P : Part) : P.node 0 = 0 := by
  simp [Part.node]

/-- Reading `potential ψ` at successor index `k + 1`. -/
private theorem Netlist.potential_succ {a : ℕ} (ψ : Fin a → ℝ) (k : Fin a) :
    potential ψ ((k : ℕ) + 1) = ψ k := by
  simp [potential]

/-- **Port currents summed over the local nodes sent to a global node** are the currents that the
renamed ports inject there. -/
theorem Part.sum_injection_rename (P : Part) {m : ℕ} (ports : Fin m → Port) (J : Fin m → ℝ)
    {g : ℕ} (hg : g ≠ 0) :
    ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        Port.injection ports J ((k : ℕ) + 1) =
      Port.injection (fun j => (ports j).rename P.node) J g := by
  simp only [Port.injection]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have key : (Port.rename P.node (ports j)).incidence g =
      ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        (ports j).incidence ((k : ℕ) + 1) :=
    P.incidence_rename ⟨(ports j).pos, (ports j).neg, .resistor 1⟩ hg
  rw [key, Rat.cast_sum]

namespace Text.Decomposition

variable {N : ParsedNetlist} {D : Decomposition} {n : ℕ} {m : Fin D.parts.length → ℕ}

variable (N D) in
/-- **Brune's condition for a wiring, stated on the joined netlist.** `D` decomposes the joined
netlist `N` into parts, part `r` with the ports `ports r` (in its local names), and `G` are the
ports of `N`. The wiring keeps the port currents of the parts paired if at every DC operating
point of `N` with its ports driven (any port currents), the terminal currents of every part are
those that some port currents of that part inject: no current circulates between the parts
except through their ports. -/
@[expose] def Paired (ports : ∀ r, Fin (m r) → Port) (G : Fin n → Port)
    (u : Fin N.netlist.inputs → ℝ) : Prop :=
  ∀ φ i I, N.netlist.IsPortOperatingPoint G u φ i I → ∀ r, ∃ J : Fin (m r) → ℝ,
    ∀ k : Fin (D.part r).netlist.nodes,
      (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) ((k : ℕ) + 1) =
        Port.injection (ports r) J ((k : ℕ) + 1)

/-- **Part operating points join into an operating point of the joined netlist** (no condition
on the wiring): potentials `Φ` of the joined netlist, and for every part an operating point with
the potentials of `Φ` at its nodes and port currents `J r`, give an operating point of the joined
netlist with port currents `I` whenever the currents balance at every node. -/
theorem exists_isPortOperatingPoint_of_parts (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ}
    {I : Fin n → ℝ} {J : ∀ r, Fin (m r) → ℝ}
    (hparts : ∀ r, ∃ i, (D.part r).netlist.IsPortOperatingPoint (ports r)
      ((D.part r).inputSignal (fun _ => u) 0)
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i (J r))
    (hkcl : ∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
      (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
        Port.injection G I ((g : ℕ) + 1)) :
    ∃ i, N.netlist.IsPortOperatingPoint G u Φ i I := by
  choose ip hip using hparts
  obtain ⟨Ig, hIg⟩ := restrictCur_surjective h (fun r _ => ip r)
  have hi : ∀ r τ, D.restrictCur (fun _ => Ig 0) r τ = ip r := fun r τ => by
    rw [← congrFun (congrFun hIg r) 0]
    rfl
  refine ⟨Ig 0, fun t j => ?_, fun g => ?_⟩
  · refine (forall_law_iff (u := fun _ => u) (Φ := fun _ => Φ) (s := univ) h
      (fun _ => Ig 0) t).2 (fun r l => ?_) j
    have := (hip r).law t l
    simp only [hi]
    exact this
  · rw [terminalCurrent_eq_sum h (fun _ => Ig 0) 0 g, ← hkcl g]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Part.sum_injection_rename _ _ _ (Nat.add_one_ne_zero _), hi]
    exact Finset.sum_congr rfl fun k _ => (hip r).kcl k

/-- **Under Brune's condition, an operating point of the joined netlist splits into part
operating points** whose port currents balance at every node. -/
private theorem exists_parts_of_isPortOperatingPoint (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ}
    (hpaired : Paired N D ports G u) {Φ : Fin N.netlist.nodes → ℝ}
    {i : Fin N.netlist.branches.length → ℝ} {I : Fin n → ℝ}
    (hop : N.netlist.IsPortOperatingPoint G u Φ i I) :
    ∃ J : ∀ r, Fin (m r) → ℝ, (∀ r, (D.part r).netlist.IsPortOperatingPoint (ports r)
      ((D.part r).inputSignal (fun _ => u) 0)
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1)))
      (D.restrictCur (fun _ => i) r 0) (J r)) ∧
      ∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1) := by
  choose J hJ using hpaired Φ i I hop
  refine ⟨J, fun r => ⟨fun t l => ?_, hJ r⟩, fun g => ?_⟩
  · exact (forall_law_iff (u := fun _ => u) (Φ := fun _ => Φ) (s := univ) h
      (fun _ => i) t).1 (hop.law t) r l
  · rw [← hop.kcl g, terminalCurrent_eq_sum h (fun _ => i) 0 g]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Part.sum_injection_rename _ _ _ (Nat.add_one_ne_zero _)]
    exact Finset.sum_congr rfl fun k _ => (hJ r k).symm

/-- **Wiring netlists at ports, under Brune's condition.** If the decomposition `D` of the
joined netlist `N` is checked and the wiring keeps the parts' port currents paired, then the DC
port behaviour of `N` at its ports `G` consists of the port voltages of node potentials `Φ` of
`N` and the port currents `I` for which every part has an operating point with the potentials of
`Φ` and some port currents `J r`, balancing at every node. Without Brune's condition, the
right-hand side is still contained in the left-hand side
(`exists_isPortOperatingPoint_of_parts`). -/
theorem dcPortBehavior_iff_of_paired (h : D.check N = true) {G : Fin n → Port}
    (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {u : Fin N.netlist.inputs → ℝ} (hpaired : Paired N D ports G u) (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (J : ∀ r, Fin (m r) → ℝ),
      (∀ r, ∃ i, (D.part r).netlist.IsPortOperatingPoint (ports r)
        ((D.part r).inputSignal (fun _ => u) 0)
        (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i (J r)) ∧
      (∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  rw [Netlist.dcPortBehavior_iff_isPortOperatingPoint (check_netlist_of_check h) hG]
  constructor
  · rintro ⟨Φ, i, hop, hV⟩
    obtain ⟨J, hJ, hkcl⟩ := exists_parts_of_isPortOperatingPoint h hpaired hop
    exact ⟨Φ, J, fun r => ⟨_, hJ r⟩, hkcl, hV⟩
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    obtain ⟨i, hi⟩ := exists_isPortOperatingPoint_of_parts h hJ hkcl
    exact ⟨Φ, i, hi, hV⟩

/-! ### A structural sufficient condition: parts referenced to the common ground -/

/-- A part is **referenced to the ground** by its ports if every port has one terminal at the
ground, the other terminal of every port is a terminal of the part, and every terminal of the
part is a terminal of some port. The ground is the terminal common to all ports, and is shared
with every other part. -/
@[expose] def GroundReferenced (P : Part) {m : ℕ} (ports : Fin m → Port) : Prop :=
  (∀ j, ((ports j).pos = 0 ∨ (ports j).neg = 0) ∧
    ((ports j).pos ≠ 0 → (ports j).pos ∈ P.terminals) ∧
    ((ports j).neg ≠ 0 → (ports j).neg ∈ P.terminals)) ∧
  ∀ t ∈ P.terminals, ∃ j, (ports j).pos = t ∨ (ports j).neg = t

/-- `GroundReferenced` is decidable, so concrete parts are checked by `decide`. -/
instance (P : Part) {m : ℕ} (ports : Fin m → Port) :
    Decidable (GroundReferenced P ports) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A global node that is the image of a terminal is not the image of a non-terminal. -/
private theorem node_ne_of_mem_terminals (h : D.check N = true) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes} (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) {t : ℕ}
    (ht : t ∈ (D.part q).terminals) : (D.part q).node t ≠ (D.part p).node ((k : ℕ) + 1) := by
  intro he
  have h0 := (node_ne_zero_of_check h p k).1
  have ht' : t ≠ 0 ∧ t ≤ (D.part q).netlist.nodes := by
    by_contra hc
    exact h0 (he ▸ by simp [Part.node, hc])
  refine node_ne_of_not_mem_terminals h (q := q) (k' := ⟨t - 1, by omega⟩) hk ?_ ?_
  · rintro ⟨rfl, hkk⟩
    exact hk (by rw [hkk]; simpa [show t - 1 + 1 = t by omega] using ht)
  · simpa [show t - 1 + 1 = t by omega] using he

/-- At a local node that is not a terminal, a part of a joined netlist at an operating point has
no terminal current, provided every non-ground terminal of a port of the joined netlist is the
image of a terminal of some part. -/
private theorem terminalCurrent_eq_zero_of_not_mem (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x)
    {u : Fin N.netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ}
    {i : Fin N.netlist.branches.length → ℝ} {I : Fin n → ℝ}
    (hop : N.netlist.IsPortOperatingPoint G u Φ i I) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) :
    (D.part p).netlist.terminalCurrent (D.restrictCur (fun _ => i) p 0) ((k : ℕ) + 1) = 0 := by
  obtain ⟨h0, hn⟩ := node_ne_zero_of_check h p k
  have e : (((D.part p).node ((k : ℕ) + 1) - 1 : ℕ) + 1) = (D.part p).node ((k : ℕ) + 1) := by
    omega
  have hk0 := hop.kcl ⟨(D.part p).node ((k : ℕ) + 1) - 1, by omega⟩
  rw [terminalCurrent_eq_sum h (fun _ => i) 0] at hk0
  simp only [e] at hk0
  rw [Finset.sum_eq_single p, Finset.sum_eq_single_of_mem k (by simp)] at hk0
  · rw [hk0]
    refine Port.injection_eq_zero I fun j => ?_
    have hx : ∀ x ∈ [(G j).pos, (G j).neg], x ≠ (D.part p).node ((k : ℕ) + 1) := by
      intro x hx he
      obtain ⟨q, t, ht, hq⟩ := hGt j x hx (he ▸ h0)
      exact node_ne_of_mem_terminals h hk ht (hq.trans he)
    exact ⟨hx _ (by simp), hx _ (by simp)⟩
  · intro k' hk' hne
    exact absurd (Finset.mem_filter.1 hk').2
      (node_ne_of_not_mem_terminals h hk fun h => hne (Fin.ext h.2.symm))
  · intro q _ hq
    refine Finset.sum_eq_zero fun k' hk' => absurd (Finset.mem_filter.1 hk').2
      (node_ne_of_not_mem_terminals h hk ?_)
    exact fun h => hq h.1.symm
  · simp

/-- **Parts referenced to the common ground are always wired with paired port currents.** If
every part's ports have one terminal at the ground and its terminals are the other terminals of
its ports, then whatever enters a part through a terminal is the current of a port of that part,
returning through the ground; and the ports of the joined netlist must end at terminals of the
parts. Then Brune's condition holds. -/
theorem paired_of_groundReferenced (h : D.check N = true) {G : Fin n → Port}
    {ports : ∀ r, Fin (m r) → Port} {u : Fin N.netlist.inputs → ℝ}
    (hgr : ∀ r, GroundReferenced (D.part r) (ports r))
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x) :
    Paired N D ports G u := by
  classical
  intro Φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  obtain ⟨hports, hterm⟩ := hgr r
  let ch : ℕ → Option (Fin (m r)) := fun t =>
    if hx : ∃ j, (ports r j).pos = t ∨ (ports r j).neg = t then some hx.choose else none
  have hch : ∀ t j, ch t = some j → (ports r j).pos = t ∨ (ports r j).neg = t := by
    intro t j hj
    simp only [ch] at hj
    split_ifs at hj with hx
    · cases hj
      exact hx.choose_spec
  let J : Fin (m r) → ℝ := fun j =>
    if (ports r j).pos ≠ 0 then (if ch (ports r j).pos = some j then tc (ports r j).pos else 0)
    else if ch (ports r j).neg = some j then -tc (ports r j).neg else 0
  refine ⟨J, fun k => ?_⟩
  by_cases hk : (k : ℕ) + 1 ∈ (D.part r).terminals
  · obtain ⟨j₀, hj₀⟩ := hterm _ hk
    have hx : ∃ j, (ports r j).pos = (k : ℕ) + 1 ∨ (ports r j).neg = (k : ℕ) + 1 := ⟨j₀, hj₀⟩
    have hc : ch ((k : ℕ) + 1) = some hx.choose := by
      simp only [ch]
      rw [dite_eq_left hx]
    have hterm' : ∀ j, ((ports r j).incidence ((k : ℕ) + 1) : ℝ) * J j =
        if ch ((k : ℕ) + 1) = some j then tc ((k : ℕ) + 1) else 0 := by
      intro j
      obtain ⟨h0, -, -⟩ := hports j
      by_cases hp : (ports r j).pos = (k : ℕ) + 1
      · have hn : (ports r j).neg = 0 := by omega
        simp [J, Port.incidence, hp, hn]
      · by_cases hn : (ports r j).neg = (k : ℕ) + 1
        · have hp0 : (ports r j).pos = 0 := by omega
          simp [J, Port.incidence, hn, hp0]
        · have : ch ((k : ℕ) + 1) ≠ some j := fun he => (hch _ _ he).elim hp hn
          simp [Port.incidence, hp, hn, this]
    simp only [Port.injection, hterm', hc]
    simp [tc]
  · rw [terminalCurrent_eq_zero_of_not_mem h hGt hop r k hk]
    refine (Port.injection_eq_zero J fun j => ?_).symm
    obtain ⟨-, h1, h2⟩ := hports j
    exact ⟨fun he => hk (he ▸ h1 (by omega)), fun he => hk (he ▸ h2 (by omega))⟩

private theorem potential_part (P : Part) {Nn : ℕ} (Φ : Fin Nn → ℝ) (x : ℕ) :
    potential (fun k : Fin P.netlist.nodes => potential Φ (P.node ((k : ℕ) + 1))) x =
      potential Φ (P.node x) :=
  P.potential_eq (fun _ => rfl) x

/-- The ports of a part referenced to the ground end at local nodes of the part. -/
theorem check_of_groundReferenced (h : D.check N = true) {r : Fin D.parts.length}
    {k : ℕ} {ports : Fin k → Port} (hgr : GroundReferenced (D.part r) ports) (j : Fin k) :
    (ports j).check (D.part r).netlist = true := by
  obtain ⟨-, h1, h2⟩ := hgr.1 j
  have bound : ∀ x, (x ≠ 0 → x ∈ (D.part r).terminals) → x ≤ (D.part r).netlist.nodes :=
    fun x hx => if h0 : x = 0 then by omega else (terminal_range_of_check h r (hx h0)).2
  simp [Port.check, bound _ h1, bound _ h2]

/-- Ports whose non-ground terminals are images of terminals of parts end at nodes of the joined
netlist. -/
private theorem check_of_mem_terminals (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x) (j : Fin n) :
    (G j).check N.netlist = true := by
  have hx : ∀ x ∈ [(G j).pos, (G j).neg], x ≤ N.netlist.nodes := by
    intro x hx
    if h0 : x = 0 then omega
    else
      obtain ⟨q, _, -, rfl⟩ := hGt j x hx h0
      exact node_le_of_check h q _
  simp [Port.check, hx (G j).pos (by simp), hx (G j).neg (by simp)]

/-- An operating point of part `r` with injected currents `J` yields a part DC port behaviour. -/
theorem dcPortBehavior_part (h : D.check N = true) (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (hports : ∀ j, (ports j).check (D.part r).netlist = true)
    {u : Fin (D.part r).netlist.inputs → ℝ} {Φ : Fin N.netlist.nodes → ℝ} {J : Fin (m r) → ℝ}
    {i : Fin (D.part r).netlist.branches.length → ℝ}
    (hi : (D.part r).netlist.IsPortOperatingPoint ports u
      (fun k => potential Φ ((D.part r).node ((k : ℕ) + 1))) i J) :
    (D.part r).netlist.DCPortBehavior ports u
      (fun j => potential Φ ((ports j).rename (D.part r).node).pos -
        potential Φ ((ports j).rename (D.part r).node).neg) J := by
  have hc : (D.part r).netlist.check = true :=
    (netlist_check_of_check h _ (List.getElem_mem r.isLt)).1
  rw [Netlist.dcPortBehavior_iff_isPortOperatingPoint hc hports]
  exact ⟨_, _, hi, fun j => by simp only [Port.rename, potential_part]⟩

/-- **Gluing part potentials.** Part potentials `ψ` that agree with the global potentials `Φ` at
the terminals glue into global potentials `Φ'` that give every part its potentials and agree with
`Φ` at every node that is not the image of a non-terminal. -/
private theorem exists_glued_potential (h : D.check N = true)
    (ψ : ∀ r : Fin D.parts.length, Fin (D.part r).netlist.nodes → ℝ) (Φ : Fin N.netlist.nodes → ℝ)
    (hterm : ∀ r (k : Fin (D.part r).netlist.nodes), (k : ℕ) + 1 ∈ (D.part r).terminals →
      ψ r k = potential Φ ((D.part r).node ((k : ℕ) + 1))) :
    ∃ Φ' : Fin N.netlist.nodes → ℝ,
      (∀ r, ψ r = fun k : Fin (D.part r).netlist.nodes =>
        potential Φ' ((D.part r).node ((k : ℕ) + 1))) ∧
      ∀ x, (∀ r (k : Fin (D.part r).netlist.nodes),
        (k : ℕ) + 1 ∉ (D.part r).terminals → (D.part r).node ((k : ℕ) + 1) ≠ x) →
        potential Φ' x = potential Φ x := by
  let Dom := { p : Σ r : Fin D.parts.length, Fin (D.part r).netlist.nodes //
    (p.2 : ℕ) + 1 ∉ (D.part p.1).terminals }
  let f : Dom → ℕ := fun ⟨⟨r, k⟩, _⟩ => (D.part r).node ((k : ℕ) + 1)
  have hf : Function.Injective f := fun ⟨⟨r, k⟩, hk⟩ ⟨⟨r', k'⟩, _⟩ he => by
    by_contra hne
    refine node_ne_of_not_mem_terminals h hk ?_ he.symm
    rintro ⟨rfl, hkk⟩
    exact hne (Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hkk))))
  let Φ' : Fin N.netlist.nodes → ℝ :=
    fun g => Function.extend f (fun ⟨⟨r, k⟩, _⟩ => ψ r k) (potential Φ) ((g : ℕ) + 1)
  have hpot : ∀ x, (∀ r (k : Fin (D.part r).netlist.nodes),
      (k : ℕ) + 1 ∉ (D.part r).terminals → (D.part r).node ((k : ℕ) + 1) ≠ x) →
      potential Φ' x = potential Φ x := fun x hx => by
    by_cases h0 : x ≠ 0 ∧ x ≤ N.netlist.nodes
    · rw [Netlist.potential_of Φ' h0.1 h0.2]
      simp only [Φ', show x - 1 + 1 = x by omega]
      exact Function.extend_apply' _ _ _ fun ⟨⟨⟨r, k⟩, hk⟩, he⟩ => hx r k hk he
    · unfold potential
      simp [show ¬ (x ≠ 0 ∧ x - 1 < N.netlist.nodes) by omega]
  refine ⟨Φ', fun r => funext fun k => ?_, hpot⟩
  obtain ⟨h0, hn⟩ := node_ne_zero_of_check h r k
  by_cases hk : (k : ℕ) + 1 ∈ (D.part r).terminals
  · rw [hpot _ fun q k' hk' => (node_ne_of_mem_terminals h hk' hk).symm]
    exact hterm r k hk
  · rw [Netlist.potential_of Φ' h0 hn]
    simp only [Φ', show (D.part r).node ((k : ℕ) + 1) - 1 + 1 = (D.part r).node ((k : ℕ) + 1)
      by omega]
    exact (hf.extend_apply (fun ⟨⟨r, k⟩, _⟩ => ψ r k) (potential Φ) ⟨⟨r, k⟩, hk⟩).symm

/-- **Wiring parts referenced to the common ground.** If every part of a checked decomposition of
the joined netlist `N` is referenced to the ground by its ports (`GroundReferenced`), and every
non-ground terminal of a port of `N` is the image of a terminal of a part, then the DC port
behaviour of `N` consists of the port voltages of node potentials `Φ` and the port currents `I`
such that every part's port behaviour contains the voltages of its renamed ports under `Φ`, with
port currents `J r` that balance at every node. No condition on the wiring is needed
(`paired_of_groundReferenced`), and the parts enter only through their port behaviours. -/
theorem dcPortBehavior_iff_of_groundReferenced (h : D.check N = true) {G : Fin n → Port}
    (hGt : ∀ j, ∀ x ∈ [(G j).pos, (G j).neg], x ≠ 0 →
      ∃ q, ∃ t ∈ (D.part q).terminals, (D.part q).node t = x)
    {ports : ∀ r, Fin (m r) → Port} (hgr : ∀ r, GroundReferenced (D.part r) (ports r))
    {u : Fin N.netlist.inputs → ℝ} (V I : Fin n → ℝ) :
    N.netlist.DCPortBehavior G u V I ↔ ∃ (Φ : Fin N.netlist.nodes → ℝ) (J : ∀ r, Fin (m r) → ℝ),
      (∀ r, (D.part r).netlist.DCPortBehavior (ports r) ((D.part r).inputSignal (fun _ => u) 0)
        (fun j => potential Φ ((ports r j).rename (D.part r).node).pos -
          potential Φ ((ports r j).rename (D.part r).node).neg) (J r)) ∧
      (∀ g : Fin N.netlist.nodes, ∑ r, Port.injection
        (fun j => (ports r j).rename (D.part r).node) (J r) ((g : ℕ) + 1) =
          Port.injection G I ((g : ℕ) + 1)) ∧
      ∀ j, V j = potential Φ (G j).pos - potential Φ (G j).neg := by
  classical
  rw [dcPortBehavior_iff_of_paired h (check_of_mem_terminals h hGt)
    (paired_of_groundReferenced h hgr hGt)]
  have hports := fun r => check_of_groundReferenced h (hgr r)
  constructor
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    exact ⟨Φ, J, fun r => (hJ r).elim fun _ hi => dcPortBehavior_part h r (hports r) hi, hkcl, hV⟩
  · rintro ⟨Φ, J, hJ, hkcl, hV⟩
    have hc : ∀ r, (D.part r).netlist.check = true := fun r =>
      (netlist_check_of_check h _ (List.getElem_mem r.isLt)).1
    have hJ' := fun r => (Netlist.dcPortBehavior_iff_isPortOperatingPoint (hc r) (hports r)).1
      (hJ r)
    choose ψ ip hip hψ using hJ'
    obtain ⟨Φ', hψΦ, hpot⟩ := exists_glued_potential h ψ Φ fun r k hk => by
      obtain ⟨j, hj⟩ := (hgr r).2 _ hk
      obtain ⟨hz, -, -⟩ := (hgr r).1 j
      have e := hψ r j
      simp only [Port.rename] at e
      rcases hj with hj | hj <;> rcases hz with hz | hz <;>
        simp only [hj, hz, Netlist.potential_succ, Part.node_zero, Netlist.potential_zero,
          sub_zero, zero_sub, neg_inj] at e <;> first | omega | linarith
    refine ⟨Φ', J, fun r => ⟨ip r, hψΦ r ▸ hip r⟩, hkcl, fun j => ?_⟩
    have hend : ∀ x ∈ [(G j).pos, (G j).neg], potential Φ' x = potential Φ x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        rfl
      obtain ⟨q, t, ht, hq⟩ := hGt j x hx hx0
      exact hpot x fun r k hk => hq ▸ (node_ne_of_mem_terminals h hk ht).symm
    rw [hV j, hend _ (by simp), hend _ (by simp)]

end Text.Decomposition

end Cslib.Electrical
