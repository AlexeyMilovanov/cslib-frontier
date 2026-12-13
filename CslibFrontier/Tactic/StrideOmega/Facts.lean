/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.WramOmega.Init
public meta import CslibFrontier.Tactic.StrideOmega.Atoms

/-!
# Nonlinear fact generation for `stride_omega`

Defines the four kernel helper lemmas (`mul_add_le_of_lt`, `mul_trichotomy`,
`two_mul_pow_le_of_lt`, `two_pow_trichotomy`) and the modular Phase-1/Phase-2 nonlinear fact
builders for `stride_omega`: baseline positivity, variable-divisor `div`/`mod` bounds,
single-product simplifications, pairwise strided bounds, and monotone powers.

## Main definitions

* `Cslib.Tactic.StrideOmega.mul_add_le_of_lt` / `mul_trichotomy`: right-aligned strided product
  step bound and trichotomy.
* `Cslib.Tactic.StrideOmega.two_mul_pow_le_of_lt` / `two_pow_trichotomy`: strict power-of-two
  doubling bound and trichotomy.
* `Cslib.Tactic.StrideOmega.buildNonlinearFacts`: generate non-branching nonlinear facts and
  candidate trichotomy facts from collected syntactic atoms.
-/

public section

namespace Cslib.Tactic.StrideOmega

/-- Step bound `a * s + s ≤ b * s` from `a < b`. -/
protected theorem mul_add_le_of_lt {a b s : ℕ} (h : a < b) : a * s + s ≤ b * s := by
  have h1 := Nat.mul_le_mul_right s h
  rwa [Nat.succ_mul] at h1

/-- Three-way step comparison for right-aligned products `a * s` and `b * s`. -/
protected theorem mul_trichotomy (a b s : ℕ) :
    (a < b ∧ a * s + s ≤ b * s) ∨ (a = b ∧ a * s = b * s) ∨ (b < a ∧ b * s + s ≤ a * s) := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact Or.inl ⟨h, StrideOmega.mul_add_le_of_lt h⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, StrideOmega.mul_add_le_of_lt h⟩)

/-- Tight doubling bound `2 * 2 ^ e₁ ≤ 2 ^ e₂` from `e₁ < e₂`. -/
protected theorem two_mul_pow_le_of_lt {e₁ e₂ : ℕ} (h : e₁ < e₂) : 2 * 2 ^ e₁ ≤ 2 ^ e₂ := by
  have h1 : 2 ^ (e₁ + 1) ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) h
  rwa [Nat.pow_succ, Nat.mul_comm] at h1

/-- Three-way order comparison for `2 ^ e₁` and `2 ^ e₂`. -/
protected theorem two_pow_trichotomy (e₁ e₂ : ℕ) :
    (e₁ < e₂ ∧ 2 * 2 ^ e₁ ≤ 2 ^ e₂) ∨ (e₁ = e₂ ∧ 2 ^ e₁ = 2 ^ e₂) ∨
      (e₂ < e₁ ∧ 2 * 2 ^ e₂ ≤ 2 ^ e₁) := by
  rcases Nat.lt_trichotomy e₁ e₂ with h | rfl | h
  · exact Or.inl ⟨h, StrideOmega.two_mul_pow_le_of_lt h⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, StrideOmega.two_mul_pow_le_of_lt h⟩)

end Cslib.Tactic.StrideOmega

end

public meta section

namespace Cslib.Tactic.StrideOmega

open Lean Meta
open Cslib.Tactic.WramOmega (natAddArgs? natMulArgs?)

private def pushFact (fs : Array Expr) (p? : Option Expr) : Array Expr :=
  match p? with | some p => fs.push p | none => fs

/-- Add Euclidean quotient and remainder identities when `a` has the form `q * s + r`, `s * q + r`,
`r + q * s`, or `r + s * q` with `hr : r < s`. -/
private def pushEuclideanDivMod (facts : Array Expr) (q s r hr : Expr)
    (mulOnRight sumLeft : Bool) : MetaM (Array Expr) := do
  let mut fs := facts
  let hs ← mkAppOptM ``Nat.zero_lt_of_lt #[some r, some s, some hr]
  fs := pushFact fs (← tryMkProof (mkAppOptM ``Nat.div_eq_of_lt #[some r, some s, some hr]))
  fs := pushFact fs (← tryMkProof (mkAppOptM ``Nat.mod_eq_of_lt #[some r, some s, some hr]))
  match sumLeft, mulOnRight with
  | false, true =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_right #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_right #[r, q, s]))
  | false, false =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_left #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_left #[r, s, q]))
  | true, false =>
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.mul_add_div #[some s, some hs, some q, some r]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.mul_add_mod #[s, q, r]))
  | true, true =>
    let qMulS ← mkAppM ``HMul.hMul #[q, s]
    let hcomm ← mkAppM ``Nat.add_comm #[qMulS, r]
    fs := pushFact fs (← tryMkProof (mkDivCongrLeft s hcomm))
    fs := pushFact fs (← tryMkProof (mkModCongrLeft s hcomm))
    fs := pushFact fs
      (← tryMkProof (mkAppOptM ``Nat.add_mul_div_right #[some r, some q, some s, some hs]))
    fs := pushFact fs (← tryMkProof (mkAppM ``Nat.add_mul_mod_self_right #[r, q, s]))
  return fs

/-- Emit `Fin.isLt`, `2 ^ e` positivity / `e < 2 ^ e`, and product-factor positivity when a factor
appears as a divisor. -/
private def addBaselineFacts (atoms : Atoms) (seedHyps : Array Expr) (divProbes : IO.Ref Nat) :
    MetaM (Array Expr) := do
  let mut facts : Array Expr := #[]
  for x in atoms.fins do
    facts := pushFact facts (← tryMkProof (mkAppM ``Fin.isLt #[x]))
  for e in atoms.pow2s do
    facts := pushFact facts (← tryMkProof (pure (mkApp (mkConst ``Nat.two_pow_pos) e)))
    facts := pushFact facts (← tryMkProof (mkAppOptM ``Nat.lt_two_pow_self #[some e]))
  let initForPos := seedHyps ++ facts
  let initTypes ← annotateTypes initForPos
  let isDivisor (s : Expr) : Bool :=
    atoms.divs.any (·.2 == s) || atoms.mods.any (·.2 == s) || atoms.divCmps.any (·.2.1 == s)
  for (orig, l, r) in atoms.muls do
    if isDivisor l || isDivisor r then
      if let some hmulPos ← probeLt? initForPos initTypes (mkNatLit 0) orig divProbes then
        if isDivisor r then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.pos_of_mul_pos_left #[some l, some r, some hmulPos]))
        if isDivisor l then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.pos_of_mul_pos_right #[some l, some r, some hmulPos]))
  return facts

/-- Emit variable-divisor `div`/`mod` identities, Euclidean forms, quotient monotonicity, and
comparison bridges, returning `(newFacts, divMuls, goalDivMuls)`. -/
private def addDivModFacts (atoms goalAtoms : Atoms) (baseForProbes : Array Expr)
    (baseTypes : Array (Expr × Expr)) (divProbes : IO.Ref Nat) :
    MetaM (Array Expr × Array (Expr × Expr × Expr) × Array Expr) := do
  let mut facts : Array Expr := #[]
  let mut seenDivMod : Array (Expr × Expr) := #[]
  let mut divMuls : Array (Expr × Expr × Expr) := #[]
  let mut goalDivMuls : Array Expr := #[]
  for (a, s) in atoms.divs ++ atoms.mods do
    if seenDivMod.any (fun p => p.1 == a && p.2 == s) then continue
    seenDivMod := seenDivMod.push (a, s)
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.div_add_mod #[a, s]))
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.div_add_mod' #[a, s]))
    if let some divExpr ← tryMkProof (mkAppM ``HDiv.hDiv #[a, s]) then
      if let some divMul ← tryMkProof (mkAppM ``HMul.hMul #[divExpr, s]) then
        divMuls := pushUniq3 divMuls (divMul, divExpr, s)
        if goalAtoms.divs.any (fun p => p.1 == a && p.2 == s) ||
            goalAtoms.mods.any (fun p => p.1 == a && p.2 == s) then
          goalDivMuls := pushUniq goalDivMuls divMul
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.div_le_self #[a, s]))
    facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mod_le #[a, s]))
    if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) s divProbes then
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mod_lt #[a, hpos]))
    if let some (l, r) := natAddArgs? a then
      if let some (q, s') := natMulArgs? l then
        if s' == s then
          if let some hr ← probeLt? baseForProbes baseTypes r s divProbes then
            facts ← pushEuclideanDivMod facts q s r hr (mulOnRight := true) (sumLeft := true)
        else if q == s then
          if let some hr ← probeLt? baseForProbes baseTypes r s divProbes then
            facts ← pushEuclideanDivMod facts s' s r hr (mulOnRight := false) (sumLeft := true)
      if let some (q, s') := natMulArgs? r then
        if s' == s then
          if let some hl ← probeLt? baseForProbes baseTypes l s divProbes then
            facts ← pushEuclideanDivMod facts q s l hl (mulOnRight := true) (sumLeft := false)
        else if q == s then
          if let some hl ← probeLt? baseForProbes baseTypes l s divProbes then
            facts ← pushEuclideanDivMod facts s' s l hl (mulOnRight := false) (sumLeft := false)
  for i in [:atoms.divs.size] do
    let (a₁, s₁) := atoms.divs[i]!
    for j in [i + 1 : atoms.divs.size] do
      let (a₂, s₂) := atoms.divs[j]!
      if s₁ == s₂ then
        if let some h ← probeLe? baseForProbes baseTypes a₁ a₂ divProbes then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.div_le_div_right #[some a₁, some a₂, some s₁, some h]))
        else if let some h ← probeLe? baseForProbes baseTypes a₂ a₁ divProbes then
          facts := pushFact facts
            (← tryMkProof (mkAppOptM ``Nat.div_le_div_right #[some a₂, some a₁, some s₁, some h]))
  for (a, s, m) in atoms.divCmps do
    if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) s divProbes then
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.div_lt_iff_lt_mul #[some s, some a, some m, some hpos]))
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.le_div_iff_mul_le #[some s, some m, some a, some hpos]))
      let mSucc ← mkAppM ``HAdd.hAdd #[m, mkNatLit 1]
      facts := pushFact facts
        (← tryMkProof (mkAppOptM ``Nat.le_div_iff_mul_le #[some s, some mSucc, some a, some hpos]))
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.add_one_mul #[m, s]))
      facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[m, s]))
  return (facts, divMuls, goalDivMuls)

/-- Emit single-product distributivity and `≤ 1`/`> 0` bounds for goal products. -/
private def addSingleProductFacts (muls : Array (Expr × Expr × Expr)) (inGoalMul : Expr → Bool)
    (baseForProbes : Array Expr) (baseTypes : Array (Expr × Expr)) : MetaM (Array Expr) := do
  let mut facts : Array Expr := #[]
  let singleProbes ← IO.mkRef 0
  for (orig, l, r) in muls do
    if !isNatLit r then
      if let some (x, y) := natAddArgs? l then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.add_mul #[x, y, r]))
    if !isNatLit l then
      if let some (x, y) := natAddArgs? r then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_add #[l, x, y]))
    if inGoalMul orig && !isNatLit r && !isNatLit l then
      if let some hle1 ← probeLe? baseForProbes baseTypes l (mkNatLit 1) singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[r, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.one_mul #[r]))
      if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) l singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.le_mul_of_pos_left #[r, hpos]))
      if let some hle1 ← probeLe? baseForProbes baseTypes r (mkNatLit 1) singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_left #[l, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_one #[l]))
      if let some hpos ← probeLt? baseForProbes baseTypes (mkNatLit 0) r singleProbes then
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.le_mul_of_pos_right #[l, hpos]))
  return facts

/-- Emit pairwise strided bounds and candidate `mul_trichotomy` branches across shared factors. -/
private def addPairwiseStrideFacts (allMuls : Array (Expr × Expr × Expr))
    (inGoalMul : Expr → Bool) (baseForProbes : Array Expr) (baseTypes : Array (Expr × Expr))
    (mulProbes : IO.Ref Nat) (goalOnly : Bool) : MetaM (Array Expr × Array Expr) := do
  let mut facts : Array Expr := #[]
  let mut mulBranch : Array Expr := #[]
  for (s, occs) in groupByFactor allMuls do
    for i in [:occs.size] do
      let o₁ := occs[i]!
      for j in [i + 1 : occs.size] do
        let o₂ := occs[j]!
        if o₁.orig == o₂.orig then continue
        if goalOnly && !(inGoalMul o₁.orig || inGoalMul o₂.orig) then continue
        let a := o₁.coeff
        let b := o₂.coeff
        if !o₁.onRight then
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[s, a]))
        if !o₂.onRight then
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_comm #[s, b]))
        if a == b then continue
        let mut ordered := false
        if let some h ← probeLt? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts
            (← tryMkProof
              (mkAppOptM ``StrideOmega.mul_add_le_of_lt #[some a, some b, some s, some h]))
        else if let some h ← probeLt? baseForProbes baseTypes b a mulProbes then
          ordered := true
          facts := pushFact facts
            (← tryMkProof
              (mkAppOptM ``StrideOmega.mul_add_le_of_lt #[some b, some a, some s, some h]))
        else if let some h ← probeEq? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkMulCongrLeft s h))
        else if let some h ← probeLe? baseForProbes baseTypes a b mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[s, h]))
        else if let some h ← probeLe? baseForProbes baseTypes b a mulProbes then
          ordered := true
          facts := pushFact facts (← tryMkProof (mkAppM ``Nat.mul_le_mul_right #[s, h]))
        if !ordered && mulBranch.size < maxTrichotomies && !isNatLit a && !isNatLit b then
          mulBranch := pushFact mulBranch
            (← tryMkProof (mkAppM ``StrideOmega.mul_trichotomy #[a, b, s]))
  return (facts, mulBranch)

/-- Emit monotone `2 ^ e` bounds, candidate `two_pow_trichotomy` branches, and same-exponent
`b₁ ^ k ≤ b₂ ^ k` monotonicity bounds. -/
private def addPowerMonotonicityFacts (atoms goalAtoms : Atoms) (powSeed : Array Expr)
    (powProbesRef : IO.Ref Nat) (goalOnly : Bool) : MetaM (Array Expr × Array Expr) := do
  let mut facts : Array Expr := #[]
  let mut powBranch : Array Expr := #[]
  let powTypes ← annotateTypes powSeed
  let twoPos ← mkTwoPos
  let inGoalPow2 (e : Expr) : Bool := goalAtoms.pow2s.contains e
  for e in atoms.pow2s do
    if inGoalPow2 e || !goalOnly then
      if let some hpos ← probeLt? powSeed powTypes (mkNatLit 0) e powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, hpos]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.pow_one #[mkNatLit 2]))
      if let some hle1 ← probeLe? powSeed powTypes e (mkNatLit 1) powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, hle1]))
        facts := pushFact facts (← tryMkProof (mkAppM ``Nat.pow_one #[mkNatLit 2]))
  for i in [:atoms.pow2s.size] do
    let e₁ := atoms.pow2s[i]!
    for j in [i + 1 : atoms.pow2s.size] do
      let e₂ := atoms.pow2s[j]!
      if e₁ == e₂ then continue
      if goalOnly && !(inGoalPow2 e₁ || inGoalPow2 e₂) then continue
      if let some h ← probeLt? powSeed powTypes e₁ e₂ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``StrideOmega.two_mul_pow_le_of_lt #[h]))
      else if let some h ← probeLt? powSeed powTypes e₂ e₁ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``StrideOmega.two_mul_pow_le_of_lt #[h]))
      else if let some h ← probeLe? powSeed powTypes e₁ e₂ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, h]))
      else if let some h ← probeLe? powSeed powTypes e₂ e₁ powProbesRef then
        facts := pushFact facts
          (← tryMkProof (mkAppM ``Nat.pow_le_pow_right #[twoPos, h]))
      else if !goalOnly && powBranch.size < 2 then
        powBranch := pushFact powBranch
          (← tryMkProof (mkAppM ``StrideOmega.two_pow_trichotomy #[e₁, e₂]))
  for i in [:atoms.powOthers.size] do
    let (b₁, k₁) := atoms.powOthers[i]!
    for j in [i + 1 : atoms.powOthers.size] do
      let (b₂, k₂) := atoms.powOthers[j]!
      if k₁ == k₂ && b₁ != b₂ then
        if let some h ← probeLe? powSeed powTypes b₁ b₂ powProbesRef then
          facts := pushFact facts
            (← tryMkProof (mkAppM ``Nat.pow_le_pow_left #[h, k₁]))
        else if let some h ← probeLe? powSeed powTypes b₂ b₁ powProbesRef then
          facts := pushFact facts
            (← tryMkProof (mkAppM ``Nat.pow_le_pow_left #[h, k₁]))
  return (facts, powBranch)

/-- Generate Phase-1 (non-branching) nonlinear facts and candidate Phase-2 trichotomies from
collected syntactic atoms. When `goalOnly` is `true`, only pairs involving at least one atom
from `goalAtoms` are probed (dramatically reducing heartbeat cost on huge contexts). -/
def buildNonlinearFacts (atoms goalAtoms : Atoms) (seedHyps : Array Expr)
    (goalOnly : Bool := false) : MetaM (Array Expr × Array Expr) := do
  let divProbes ← IO.mkRef 0
  let mulProbes ← IO.mkRef 0
  let powProbesRef ← IO.mkRef 0
  let mut facts ← addBaselineFacts atoms seedHyps divProbes
  let baseForProbes := seedHyps ++ facts
  let baseTypes ← annotateTypes baseForProbes
  let (divFacts, divMuls, goalDivMuls) ←
    addDivModFacts atoms goalAtoms baseForProbes baseTypes divProbes
  facts := facts ++ divFacts
  let inGoalMul (e : Expr) : Bool :=
    goalAtoms.muls.any (fun p => p.1 == e) || goalDivMuls.contains e
  facts := facts ++ (← addSingleProductFacts atoms.muls inGoalMul baseForProbes baseTypes)
  let (strideFacts, mulBranch) ←
    addPairwiseStrideFacts (atoms.muls ++ divMuls) inGoalMul baseForProbes baseTypes mulProbes
      goalOnly
  facts := facts ++ strideFacts
  let (powFacts, powBranch) ←
    addPowerMonotonicityFacts atoms goalAtoms (seedHyps ++ facts) powProbesRef goalOnly
  return (facts ++ powFacts, mulBranch ++ powBranch)

end Cslib.Tactic.StrideOmega

end
