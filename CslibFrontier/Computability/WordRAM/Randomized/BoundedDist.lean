/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Frontier-bounded compositional distributional execution (`ExecCodeDistBounded`)

Instantiates `Cslib.WordRAM.ExecCodeDistBy` with `Cslib.WordRAM.ExecRandBounded w L`,
requiring every load and store inside its base randomized leaves to address memory strictly below
`L`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- Access-bounded compositional distributional execution requiring all leaf loads and stores to
stay strictly below address `L`. -/
abbrev ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
  ExecCodeDistBy (ExecRandBounded w L)

namespace ExecCodeDistBounded

variable {B : Basis} {r w L : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y : Data r}
  {μ μ₁ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Alias for `ExecCodeDistBy.of_execRand` specialized to `ExecRandBounded w L`. -/
theorem of_execRandBounded {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) :=
  ExecCodeDistBy.of_execRand h

/-- Alias for `ExecCodeDistBy.mono` specialized to `ExecCodeDistBounded w L`. -/
theorem mono (h : ExecCodeDistBounded w L c x μ T) (hle : T ≤ T') :
    ExecCodeDistBounded w L c x μ T' :=
  ExecCodeDistBy.mono h hle

/-- Alias for `ExecCodeDistBy.seq` specialized to `ExecCodeDistBounded w L`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ExecCodeDistBy.seq h₁ h₂

/-- Alias for `ExecCodeDistBy.branch_pos` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecCodeDistBounded w L pos x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1) :=
  ExecCodeDistBy.branch_pos hc h

/-- Alias for `ExecCodeDistBy.branch_neg` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecCodeDistBounded w L neg x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2) :=
  ExecCodeDistBy.branch_neg hc h

/-- Alias for `ExecCodeDistBy.loop_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loop_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loopUntil_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loopUntil_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : ¬cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loopUntil cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loopUntil_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loop_geometric` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_geometric (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x) :
    ExecCodeDistBounded w L (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
      ((B_body + 2) / p_exit + 2) :=
  ExecCodeDistBy.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDistBounded w L c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDistBounded w L c x μ' T' :=
  ExecCodeDistBy.congr_dist h hμ hT

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDistBounded w L c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w L c₂ y μ T₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem toExecCodeDist (h : ExecCodeDistBounded w L c x μ T) : ExecCodeDist w c x μ T :=
  h.mono_leaf fun hm => hm.toExecRand

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem of_execBoundedExact {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (ExecRandBounded.of_execBoundedExact h)

/-- Lift a deterministic `ExecBounded` derivation into `ExecCodeDistBounded`. -/
theorem of_execBounded {T : ℕ} (h : ExecBounded w L c x y T) :
    ExecCodeDistBounded w L c x (PMF.pure y) (T : ℝ≥0∞) :=
  let ⟨_, hn, hex⟩ := h
  (of_execBoundedExact hex).mono (Nat.cast_le.mpr hn)

/-- Exiting a loop immediately when `¬cond.Holds x` takes `2` steps at any address bound `L`. -/
theorem loop_exit (hc : ¬cond.Holds x) :
    ExecCodeDistBounded w L (.loop cond body) x (PMF.pure x) 2 := by
  simpa using of_execBounded (ExecBounded.loop_exit hc)

/-- Exiting an until-loop immediately when `cond.Holds x` takes `1` step at any address bound `L`.
-/
theorem loopUntil_exit (hc : cond.Holds x) :
    ExecCodeDistBounded w L (.loopUntil cond body) x (PMF.pure x) 1 := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (ExecRandBounded.loopUntil_exit (B := B) (w := w) (L := L) (body := body)
      hc)

/-- Sequencing with a uniform continuation expected-step bound `B₂`. -/
theorem seq_const {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y))
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) :=
  (h₁.seq h₂).mono (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_le_of_support μ₁ hB₂))

/-- Weaken the memory-access frontier `L₁` to any `L₂ ≥ L₁`. -/
theorem mono_bound {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (h : ExecCodeDistBounded w L₁ c x μ T) :
    ExecCodeDistBounded w L₂ c x μ T :=
  h.mono_leaf fun hm => by
    induction hm with
    | skip => exact Cslib.Program.ExecRand.skip
    | op hb ho => exact .op (hb.mono hL) ho
    | rand hf => exact .rand hf
    | seq _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.seq ih₁ ih₂
    | branch_pos hc _ ih => exact Cslib.Program.ExecRand.branch_pos hc ih
    | branch_neg hc _ ih => exact Cslib.Program.ExecRand.branch_neg hc ih
    | loop_exit hc => exact Cslib.Program.ExecRand.loop_exit hc
    | loop_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loop_iter hc ih₁ ih₂
    | loopUntil_exit hc => exact Cslib.Program.ExecRand.loopUntil_exit hc
    | loopUntil_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loopUntil_iter hc ih₁ ih₂

/-- Every state in the support of an `ExecCodeDistBounded w L` derivation matches initial memory
at all addresses `a ≥ L`. -/
theorem mem_eq_of_ge (h : ExecCodeDistBounded w L c x μ T) :
    ∀ y ∈ μ.support, ∀ a, L ≤ a → y.mem a = x.mem a := by
  induction h with
  | of_execRand hm =>
    intro y hy a ha
    rw [ProbComp.support_eval] at hy
    supp_cases hy with ⟨z, hz, rfl⟩
    exact execRandBounded_mem_tail hm z hz a ha
  | mono _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz a ha
    supp_cases hz with ⟨y, hy, hzy⟩
    exact (ih₂ y hy z hzy a ha).trans (ih₁ y hy a ha)
  | @loop_geometric t _ I Q μ_body _ _ _ x₀ hp _ _ _ hinv hpx hx ihb =>
    intro y hy a ha
    let same (u : Data r) : Prop := u.mem a = x₀.mem a
    have liftS {u} (hs : Probability.PMF.LoopStateInv t.Holds I Q u) (hu : same u) :
        Probability.PMF.LoopStateInv t.Holds (fun z => I z ∧ same z) (fun z => Q z ∧ same z) u :=
      hs.imp (fun h => ⟨h.1, h.2, hu⟩) (fun h => ⟨h.1, h.2, hu⟩)
    exact (Probability.PMF.mem_support_loopExit hp
      (fun z ⟨hI, hs⟩ hc u hu => liftS (hinv z hI hc u hu) ((ihb z hI hc u hu a ha).trans hs))
      (fun z ⟨hI, _⟩ => hpx z hI) (liftS hx rfl) hy).1.2.2

/-- Rename registers in an `ExecCodeDistBounded w L` derivation along an injective embedding `f`. -/
theorem rename {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective) {x : Data r'}
    (h : ExecCodeDistBounded w L c (x.comap f) μ T) :
    ExecCodeDistBounded w L (c.rename f) x (μ.map fun y => y.extend f x) T := by
  have stepBind {x' : Data r'} {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)} :
      (μ₁.map fun y => y.extend f x').bind
        (fun y' => (μ₂ (y'.comap f)).map fun z => z.extend f x') =
      (μ₁.bind μ₂).map fun z => z.extend f x' := by
    rw [PMF.map_bind, PMF.bind_map]
    exact congrArg (μ₁.bind ·) (funext fun _ => by simp [Data.comap_extend hf])
  generalize hx₀ : x.comap f = x₀ at h
  induction h generalizing x with
  | of_execRand hm =>
    subst hx₀
    exact (of_execRandBounded (hm.rename hf)).congr_dist
      (by rw [Functor.map_map, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]; rfl)
      (le_of_eq (ProbComp.expect_map ..))
  | mono _ hle ih => exact (ih hx₀).mono hle
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih₁ ih₂ =>
    subst hx₀
    refine ((ih₁ rfl).seq (T₂ := fun y' => T₂ (y'.comap f)) fun y' hy' => by
      supp_cases hy' with ⟨y₁, hy₁, rfl⟩
      simpa only [Code.rename, Data.comap_extend hf, Data.extend_extend hf] using
        ih₂ y₁ hy₁ (Data.comap_extend hf y₁ x)).congr_dist stepBind (le_of_eq ?_)
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp [Data.comap_extend hf]
  | branch_pos hc _ ih => subst hx₀; exact branch_pos ((Cond.holds_rename _ _).2 hc) (ih rfl)
  | branch_neg hc _ ih =>
    subst hx₀; exact branch_neg (mt (Cond.holds_rename _ _).1 hc) (ih rfl)
  | @loop_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl
  | @loopUntil_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl =>
    subst hx₀
    first
      | refine (loop_iter ((Cond.holds_rename _ _).2 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist stepBind (le_of_eq ?_)
      | refine (loopUntil_iter (mt (Cond.holds_rename _ _).1 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist stepBind (le_of_eq ?_)
    · intro y' hy'
      supp_cases hy' with ⟨y₁, hy₁, rfl⟩
      simpa only [Code.rename, Code.loop, Code.loopUntil, Cslib.Program.Code.map,
        Data.comap_extend hf, Data.extend_extend hf] using
        ihl y₁ hy₁ (Data.comap_extend hf y₁ x)
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      simp [Data.comap_extend hf]
  | loop_geometric _ _ hp hpt _ hB hinv hpx hx ihb =>
    subst hx₀
    simpa only [Code.rename, Code.loop, Cslib.Program.Code.map, Data.extend_comap hf x] using
      ExecCodeDist.loop_geometric_map
      (leaf' := ExecRandBounded w L) (g := fun y => y.extend f x)
      (fun u v huv => by simpa only [Data.comap_extend hf] using congrArg (Data.comap f) huv)
      (fun u => by rw [Cond.holds_rename, Data.comap_extend hf]) hp hpt
      (fun z hI hc => by
        simpa only [Code.rename, Data.extend_extend hf] using
          ihb z hI hc (Data.comap_extend hf z x)) hB hinv hpx hx

private theorem execRandBounded_of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  have stepPure {a : Data r} {k : ℕ} (ha : Inv a) {z : Data r × ℕ}
      (hz : z ∈ (pure (a, k) : ProbComp (Data r × ℕ)).support) : Inv z.1 := by
    supp_cases hz
    exact ha
  have stepMap {m₁ : ProbComp (Data r × ℕ)} (f : ℕ → ℕ) (hi₁ : ∀ z ∈ m₁.support, Inv z.1)
      {z : Data r × ℕ} (hz : z ∈ ((fun u => (u.1, f u.2)) <$> m₁).support) : Inv z.1 := by
    supp_cases hz with ⟨u, hu, rfl⟩
    exact hi₁ u hu
  have stepBind {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
      (f : ℕ → ℕ → ℕ) (hi₂ : ∀ z ∈ m₁.support, ∀ u ∈ (m₂ z.1).support, Inv u.1)
      {z : Data r × ℕ}
      (hz : z ∈ (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, f a.2 b.2)).support) : Inv z.1 := by
    supp_cases hz with ⟨a, ha, b, hb, rfl⟩
    exact hi₂ a ha b hb
  induction h with
  | skip => exact ⟨Cslib.Program.ExecRand.skip, fun _ => stepPure hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨.op hb hy, fun _ => stepPure hyi⟩
  | @rand dst src a hfit =>
    refine ⟨.rand hfit, fun z hz => ?_⟩
    supp_cases hz with ⟨k, rfl⟩
    exact hRand a dst src k.val hx (Nat.lt_succ_iff.mp k.isLt)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.seq h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (· + ·) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩
  | branch_pos ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_pos ht h1, fun _ => stepMap (· + 1) hi1⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun _ => stepMap (· + 2) hi1⟩
  | loop_exit ht => exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun _ => stepPure hx⟩
  | loop_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (fun a b => a + b + 2) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩
  | loopUntil_exit ht => exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht, fun _ => stepPure hx⟩
  | loopUntil_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      fun _ => stepBind (fun a b => a + b + 2) fun a ha => (ih₂ a ha (hi1 a ha)).2⟩

/-- Convert an `ExecCodeDist` derivation preserved by an invariant `Inv` enforcing `BoundedAccess L`
into `ExecCodeDistBounded w L` (useful unconditionally at `L = 2 ^ w` with `Inv := Data.Bounded w`).
-/
theorem of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    (hx : Inv x) (h : ExecCodeDist w c x μ T) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, Inv y := by
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hi⟩ := execRandBounded_of_inv Inv hOp hRand hx hm
    exact ⟨.of_execRandBounded hmb, fun y hy => by
      rw [ProbComp.support_eval] at hy
      supp_cases hy
      exact hi _ ‹_›⟩
  | mono _ hle ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.mono hb hle, hi⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | branch_pos hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_pos hc hb, hi⟩
  | branch_neg hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_neg hc hb, hi⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | loopUntil_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loopUntil_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | @loop_geometric t _ I Q μ_body _ _ _ a hp hpt _ hB hinv hpx ha ihb =>
    have liftS {z} (hs : Probability.PMF.LoopStateInv t.Holds I Q z) (hi : Inv z) :
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) z :=
      hs.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2, hi⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hi⟩)
    have hinv' : ∀ z, I z ∧ Inv z → t.Holds z → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) y :=
      fun z ⟨hzI, hzInv⟩ hc y hy => liftS (hinv z hzI hc y hy) ((ihb z hzI hc hzInv).2 y hy)
    exact ⟨.loop_geometric (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1) (fun z ⟨hzI, _⟩ => hB z hzI)
      hinv' (fun z ⟨hzI, _⟩ => hpx z hzI) (liftS ha hx),
      fun y hy => (Probability.PMF.mem_support_loopExit hp hinv' (fun z ⟨hzI, _⟩ => hpx z hzI)
        (liftS ha hx) hy).1.2.2⟩

end ExecCodeDistBounded

end Cslib.WordRAM
end
