/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.FastLeaves

/-!
# Fast tensor-network contraction tests

Consolidated checked instances for the fast contraction algorithm, schedule
analysis, packet leaves, and polynomial-time components.
-/

set_option linter.privateModule false

/-! ## The fast contraction machine: checked instances -/
namespace Section_FastContraction
namespace CslibFrontierTests.FastContraction

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.FastContraction
  Cslib.Complexity.CountingSimulation

-- At `m = 4`: `t = ⌊log₂ 10⌋ = 3`, so the modulus has `2 ⬝ 27 = 54` coefficients, `1` at `0` and
-- at `27`, which gives `2 ^ 54` interpolation residues.
example : modulusExp 4 = 3 := by decide
example : (modulus 4).length = 54 := by decide
example : (modulus 4).getD 0 0 = 1 ∧ (modulus 4).getD 27 0 = 1 ∧ (modulus 4).getD 1 0 = 0 := by
  decide

-- The modulus is irreducible modulo `2`, at every size.
example (m : ℕ) : Irreducible ((Cslib.GaloisRingArith.monicOf (modulus m)).map
    (Int.castRingHom (ZMod 2))) := irreducible_modulus m

/-- One row `0` and one column `1` joined by edge `0`, with full tables. -/
def tiny : ℕ × ExplicitTensorNetwork ℕ := (1, ⟨1, [([0], [1, 2]), ([0], [3, 4])]⟩)

-- The guard holds: rows first, full tables, degree `1 ≤ degreeBound 1 = 4`.
example : fastGuard tiny = true := by decide

-- The root of `⟨P, r, G⟩` at `P = 3`: scale `1`, depth `0`, bound `2`, capped precision `3`.
example : (root ⟨3, tiny.1, tiny.2⟩).scale = 1 ∧ (root ⟨3, tiny.1, tiny.2⟩).depth = 0 ∧
    (root ⟨3, tiny.1, tiny.2⟩).bound = 2 ∧ (root ⟨3, tiny.1, tiny.2⟩).prec = 3 := by decide

-- `encParams`, `encCall`, and `encFrame` agree bit-for-bit with the former tuple encodings.
example (p : Params) :
    encParams p =
      Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
                Turing.MultiTapeTM.encNat))))
        (p.scale, p.depth, p.bound, p.prec, p.fl, p.rows) := rfl

example {T : Type} (encT : T ↪ List Bool) (x : Call T) :
    encCall encT x =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
                (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
                  Turing.MultiTapeTM.encNat)))))
        (DescribedNetwork.encDescribed (VertexDesc.enc encT))
        ((x.scale, x.depth, x.bound, x.prec, x.fl, x.rows), x.net) := rfl

example (f : Frame) :
    encFrame f =
      Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encSilentOption ChildCursor.encState)
        (ChildCursor.encAcc (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
        (f.cursor, f.acc) := rfl

-- A call this small is a leaf: `leafSize 1 = 1`, so it has no more edges than the leaf size.
example : active (root ⟨3, tiny.1, tiny.2⟩) = false := by decide

-- The contraction of `tiny` is `1 ⬝ 3 + 2 ⬝ 4 = 11`, and the machine's result is `11 mod 2 ^ P`
-- whenever its root is well-formed (`fastValue_eq`).
example : tiny.2.contraction = 11 := by decide

end CslibFrontierTests.FastContraction
end Section_FastContraction

/-! ## The resource analysis of the native recursion: checked instances -/
namespace Section_FastContractionAnalysis
namespace CslibFrontierTests.FastContractionAnalysis

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.FastContraction
  Cslib.Complexity.CountingSimulation Cslib.Circuits.Frontier.ContractionSchedule

/-- One row `0` and one column `1` joined by edge `0`, with full tables. -/
def tiny : ℕ × ExplicitTensorNetwork ℕ := (1, ⟨1, [([0], [1, 2]), ([0], [3, 4])]⟩)

example : fastGuard tiny = true := by decide

/-- The root of `tiny` at precision `3`. -/
abbrev tinyRoot : Call (List ℕ) :=
  root (ExplicitTensorNetwork.capPrecision ⟨3, tiny.1, tiny.2⟩)

-- The root is reached, and it is the only reached call at depth `0`.
example : Reach nativeMk tinyRoot tinyRoot := .root
example (x : Call (List ℕ)) (hx : Reach nativeMk tinyRoot x) (h0 : x.depth = 0) : x = tinyRoot :=
  hx.eq_root_of_depth_le (by rw [h0]; rfl)

-- The root is a leaf, so its derivation has one node and no open call.
example : active tinyRoot = false := by decide

-- The shape invariant holds at every reached call; at the root it is the root itself.
example : Shape tinyRoot tinyRoot :=
  Reach.shape rfl rfl (wf_root 3 (by decide)) .root

-- The root is on the schedule for `C = 3`: its precision `3` is at most `3 ⬝ 1`.
example : OnSchedule 3 tiny.2.numEdges tinyRoot :=
  onSchedule_root_capPrecision (by decide) (by norm_num) (by decide)

-- Values are reduced at their precision: at most `e` coordinates below `2 ^ p`.
example : ReducedAt tinyRoot.prec tinyRoot.fl (value tableEntry nativeMk tinyRoot) :=
  reducedAt_value tableEntry nativeMk tinyRoot

-- The modulus at `m = 1` has `2 ⬝ 3 ^ 1 = 6` coefficients, within `32 (m + 1) ^ 2`.
example : (modulus 1).length = 6 := by decide
example : (modulus 1).length ≤ 32 * (1 + 1) ^ 2 := length_modulus_le 1

-- The clock arithmetic: with `m = 100` edges, precision `p = 50 ≤ 1 ⬝ m` and `D = 1`, a derivation
-- within the call count of `C' = ⌊50 / 100⌋ + 1 = 1` fits in the clock.
example (N : ℕ) (hN : N ≤ 2 ^ ((70218 * (50 / 100 + 1) + 37) * 100 / Nat.sqrt (Nat.log 2 100))) :
    2 * N - 1 ≤ 2 ^ (fuelConst * (100 + 50) / Nat.sqrt (Nat.log 2 (100 + 50))) :=
  two_mul_sub_one_le_fuel (D := 1) (by norm_num) (by norm_num) (by decide) hN

-- A child of a parent with `M` edges under (D.6) has at most `M / 16` edges.
example {r a i Δ : ℕ} {D : DescribedNetwork (VertexDesc (List ℕ))} (hD : D.IsRowsFirstBipartite r)
    (hK : 64 ^ a ≤ D.numEdges) (hia : i < a) (hdeg : ∀ v ∈ D.vertices, v.1.length ≤ Δ)
    (hM : 2 * Δ * (64 ^ (2 * a)) ^ 2 ≤ D.numEdges) (fl : List ℕ) (pt : ℕ) (t : ℤ)
    (ζ β : List ℕ) (g : Fin 64) :
    16 * (NativeChild.nativeChild fl a i pt t ζ r D (NativeChild.nativeParentPacking r a D) β
      g).numEdges ≤ D.numEdges :=
  NativeChild.sixteen_mul_numEdges_nativeChild_le hD hK hia hdeg hM fl pt t ζ β g

-- The sizes are proved; the resource analysis needs only the leaf bounds.
example : FastSizes := fastSizes
end CslibFrontierTests.FastContractionAnalysis
end Section_FastContractionAnalysis

/-! ## The leaves of the fast contraction machine: checked instances -/
namespace Section_FastContractionLeaf
namespace CslibFrontierTests.FastContractionLeaf

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.FastContraction
  Cslib.Circuits.Frontier.NativePacket Cslib.Circuits.Frontier.ContractionSchedule

/-- Two rows `0, 1` and two columns `2, 3`, joined by edges `0 : 0 → 2` and `1 : 1 → 3`. -/
def pair : ℕ × ExplicitTensorNetwork ℕ :=
  (2, ⟨2, [([0], [1, 2]), ([1], [3, 4]), ([0], [1, 1]), ([1], [1, 0])]⟩)

-- The root of `⟨1, pair.1, pair.2⟩`: scale `2`, two edges, precision `1`.
example : (root ⟨1, pair.1, pair.2⟩).scale = 2 ∧ (root ⟨1, pair.1, pair.2⟩).edges = 2 ∧
    (root ⟨1, pair.1, pair.2⟩).prec = 1 := by decide

-- The root has the packet shape: its vertices are tables.
example : PacketShape (root ⟨1, pair.1, pair.2⟩) := packetShape_root _

-- At `s = 2`, the root meets every hypothesis of `exists_leafCertificate_le` with `C = 1` and
-- `c = 2`, for every `s₀`: `leafSize 2 = 2` and `1 ≤ 2 ^ 2`.
example (s₀ : ℕ) : 2 ≤ 2 ∧ 2 ≤ (root ⟨1, pair.1, pair.2⟩).scale ∧
    (root ⟨1, pair.1, pair.2⟩).scale ≤ 1 * 2 ∧
    PacketShape (root ⟨1, pair.1, pair.2⟩) ∧
    (root ⟨1, pair.1, pair.2⟩).edges ≤ 2 * (root ⟨1, pair.1, pair.2⟩).scale ∧
    (s₀ ≤ 2 → (root ⟨1, pair.1, pair.2⟩).edges ≤ leafSize (root ⟨1, pair.1, pair.2⟩).scale ∧
      (root ⟨1, pair.1, pair.2⟩).prec ≤ (root ⟨1, pair.1, pair.2⟩).scale ^ 2) :=
  ⟨le_rfl, by decide, by decide, packetShape_root _, by decide, fun _ => by decide⟩

/-- A packet context with `a = 1` slot bit, `i = 0`, two tiles, precision `1` and one exponent per
tile. -/
def ctx : PacketCtx where
  p := 1
  fl := [1]
  a := 1
  L := 2
  i := 0
  tiles := 2
  t := 1
  nb := 1
  e₁ := true
  e₂ := false
  differ := true
  cols := []
  ζ := [0]

/-- A packet vertex with a row port in slot `0` and a column port in slot `1`. -/
def packetVertex : List ℕ × VertexDesc (List ℕ) :=
  ([0, 1], .inr ⟨ctx, [(true, 0), (false, 1)], [0, 0]⟩)

/-- A call at scale `4` and precision `1` whose network is the packet vertex alone. -/
def packetCall : Call (List ℕ) := ⟨⟨4, 1, 3, 1, [1], 0⟩, ⟨2, [packetVertex]⟩⟩

-- The packet vertex has one row port, and at most `2 ⬝ 1` target modes.
example : packetVertex.2.rowPorts [true, false] = 1 := by decide
example : packetVertex.2.modes ≤ 2 := by decide

-- The packet shape is not vacuous on packets. Here `a = 1` exceeds `⌊log₂ 4⌋ / 32768 = 0`, so the
-- shape fails; a call one level down the schedule has `a ≤ ⌊log₂ s⌋ / 32768`.
example : ¬ PacketShape packetCall := by
  intro h
  have h1 : 1 ≤ Nat.log 2 4 / 32768 := (h packetVertex (by simp [packetCall]) _ rfl).2.1
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)] at h1
  omega

-- From scale `2 ^ 32768` on, the same vertex has the packet shape.
example (s : ℕ) (hs : 32768 ≤ Nat.log 2 s) :
    PacketShape ⟨⟨s, 1, 3, 1, [1], 0⟩, ⟨2, [packetVertex]⟩⟩ := by
  intro v hv d hd
  simp only [List.mem_singleton] at hv
  subst hv
  simp only [packetVertex, Sum.inr.injEq] at hd
  subst hd
  refine ⟨by decide, ?_, by decide, le_rfl, by decide, by decide⟩
  change 1 ≤ Nat.log 2 s / 32768
  omega

end CslibFrontierTests.FastContractionLeaf
end Section_FastContractionLeaf

/-! ## The components of the native contraction recursion in polynomial time: checked instances -/
namespace Section_FastContractionPolyTime
namespace CslibFrontierTests.FastContractionPolyTime

open Turing.MultiTapeTM Cslib.Circuits.Frontier Cslib.Circuits.Frontier.FastContraction
  Cslib.Circuits.Frontier.ContractionSchedule Cslib.Complexity.CountingSimulation

/-- One row `0` and one column `1` joined by edge `0`, with full tables. -/
def tiny : ExplicitTensorNetwork ℕ := ⟨1, [([0], [1, 2]), ([0], [3, 4])]⟩

-- The number of rows is stored in binary, so a call may claim `2 ^ 100` rows; the cap keeps the
-- two vertices, and on the rows-first root it is inactive.
example : rowCap (root ⟨3, 2 ^ 100, tiny⟩) = 2 := by decide
example : rowCap (root ⟨3, 1, tiny⟩) = 1 := by decide

-- The packing of the root: one packet of `2 ^ 0` slots, within the bound `M (2 ^ a) ^ 12`.
example : slots (root ⟨3, 1, tiny⟩) = 0 := by decide
example : (packing (root ⟨3, 1, tiny⟩)).2.1 = 1 := by decide
example : (packing (root ⟨3, 1, tiny⟩)).2.1 ≤
    (root ⟨3, 1, tiny⟩).edges * (2 ^ slots (root ⟨3, 1, tiny⟩)) ^ 12 :=
  NativeChild.numPackets_nativeParentPacking_le _ _ _

-- On every call, `2 ^ a ≤ s + 1`, and the levels are at most `a + 1`.
example {T : Type} (x : Call T) : 2 ^ slots x ≤ x.scale + 1 := two_pow_slots_le x
example {T : Type} (x : Call T) (k : ℕ) : level x k ≤ slots x + 1 := level_le x k

-- The cap on the exponents leaves the tuples of weight below the budget unchanged.
example : ([1, 0, 1] : List ℕ).map (min · 3) = [1, 0, 1] :=
  map_min_of_mem_budgetTuples (ws := [1, 1, 1]) (by decide) (by decide)

-- The components of the scheme of the native child builder are polynomial-time, for every type
-- of root descriptors and every entry procedure.
example {T : Type} (encT : T ↪ List Bool) (ev : T → List Bool → List ℕ) :
    (scheme ev (nativeMk (T := T))).PolyTime (encCall encT) encFrame encValue :=
  scheme_nativeMk_polyTime ev

-- The contraction interface for admissible explicit networks, from the resource analysis alone.
noncomputable example (hana : FastAnalysis nativeMk) :
    ContractionAlgorithm (encProd encNat ExplicitTensorNetwork.encExplicitNetwork)
      (fun G => G.2.contraction) ExplicitAdmissible :=
  contractionAlgorithmOfNative hana

end CslibFrontierTests.FastContractionPolyTime
end Section_FastContractionPolyTime

/-! ## The leaf bounds of the native recursion: checked instances -/
namespace Section_FastLeaves
namespace CslibFrontierTests.FastLeaves

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.FastContraction
  Cslib.Complexity.CountingSimulation

/-- Two rows `0, 1` and two columns `2, 3`, joined by edges `0 : 0 → 2` and `1 : 1 → 3`. -/
def pair : ℕ × ExplicitTensorNetwork ℕ :=
  (2, ⟨2, [([0], [1, 2]), ([1], [3, 4]), ([0], [1, 1]), ([1], [1, 0])]⟩)

example : fastGuard pair = true := by decide

-- The root of a guarded input is reached, well-formed, and has the packet shape.
example : WF (root (ExplicitTensorNetwork.capPrecision ⟨1, pair.1, pair.2⟩)) ∧
    PacketShape (root (ExplicitTensorNetwork.capPrecision ⟨1, pair.1, pair.2⟩)) :=
  (Reach.root (mk := nativeMk)).wf_packetShape (wf_root 1 (by decide)) (packetShape_root _)

-- Reached calls have at most twice the scale in edges, on every input.
example (P : ℕ) (G : ℕ × ExplicitTensorNetwork ℕ) (x : Call (List ℕ))
    (hx : Reach nativeMk (root (ExplicitTensorNetwork.capPrecision ⟨P, G.1, G.2⟩)) x) :
    x.edges ≤ 2 * x.scale :=
  hx.edges_le_two_mul_scale rfl rfl

-- The resource analysis of the native recursion holds, with no remaining hypothesis.
example : FastAnalysis nativeMk := fastAnalysis_nativeMk_holds

-- The contraction algorithm of Theorem D.1, with no remaining hypothesis.
noncomputable example : ContractionAlgorithm (Cslib.Encoding.encProd Turing.MultiTapeTM.encNat
    ExplicitTensorNetwork.encExplicitNetwork) (fun G => G.2.contraction) ExplicitAdmissible :=
  fastContractionAlgorithm

end CslibFrontierTests.FastLeaves
end Section_FastLeaves
