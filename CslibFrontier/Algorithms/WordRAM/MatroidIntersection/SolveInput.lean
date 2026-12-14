/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Solve
import Mathlib.Tactic.FinCases

/-!
# Input states for the native matroid-intersection solver

The register convention admits every bounded initial memory for every legal layout, including
dirty set, graph, path and certificate storage. Only address, dimension and unit words enter
the construction.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.WordRAM.EdmondsKarp

private theorem fits_addCases {w a b : ℕ} {f : Fin a → ℕ} {g : Fin b → ℕ}
    (hf : ∀ i, Fits w (f i)) (hg : ∀ j, Fits w (g j)) :
    ∀ i, Fits w (Fin.addCases f g i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hf, hg]

private theorem fits_extend {w a b : ℕ} (f : Fin a ↪ Fin b) (v : Fin a → ℕ) (extra : Fin b → ℕ)
    (hv : ∀ i, Fits w (v i)) (he : ∀ j, Fits w (extra j)) :
    ∀ j, Fits w (Function.extend f v extra j) := by
  intro j
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    simpa [f.injective.extend_apply] using hv i
  · simpa [Function.extend_apply' _ _ _ hj] using he j

/-- Realize all of the solver's static register preconditions over any bounded memory. The
returned bank is the one used by `exists_solver_code`, for arbitrary supplied register embeddings.
The four reset arguments and saved phase bank are available before its charged execution. -/
theorem exists_solver_input {s r w : ℕ} (fr : Fin s) (args : Fin 5 ↪ Fin s)
    (dis : ∀ i, args i ≠ fr) (g : Fin 9 ↪ Fin r) (b : Block) (mb sb : ℕ)
    (m : ℕ → ℕ) (hm : ∀ j, Fits w (m j)) (hc : CtxFits w ⟨2 + b.length, mb, sb, 1⟩)
    (hlo : b.base + b.length ≤ mb) :
    let k := 13 + searchRegisters s r
    ∃ d : Data (4 + (k + k)), d.mem = m ∧ d.Bounded w ∧
      PhaseRegisters fr args g b mb sb (d.comap savedReg) ∧
      ∀ i : Fin 4, d.regs (i.castAdd (k + k)) = ![b.base, b.base + b.length, 0, 1] i := by
  let n := b.length
  let c : Ctx := ⟨2 + n, mb, sb, 1⟩
  let top := sb + ekScratch (2 + n)
  let init : Fin 4 → ℕ := ![b.base, b.base + n, 0, 1]
  let terminal : Fin 5 → ℕ := ![distAddr c 2, distAddr c 2 + n, 2 + n, 1, 0]
  let trace : Fin 8 → ℕ := ![predAddr c 0, 0, 0, 0, 0, 0, b.base, top]
  let matrix : Fin 16 → ℕ := ![mb, 0, 0, 0, 0, 0, 2 + n, 1, 2, 0, 0, 0,
    sb, sb + (2 + n) ^ 2, 0, 1]
  let bfs := Function.extend args (WordEncoding.encode (c, 0)) (fun i => if i = fr then top else 0)
  let ports : Fin 9 → ℕ := ![b.base, 0, 0, 0, 1, 0, n, top, 0]
  let oracle := Function.extend g ports (fun _ => 0)
  let saved : Fin (13 + searchRegisters s r) → ℕ :=
    Fin.addCases (Fin.addCases (m := 5) (n := 8) terminal trace)
      (Fin.addCases (Fin.addCases matrix bfs) (Fin.addCases (fun _ : Fin 5 => 0) oracle))
  let d : Data (4 + ((13 + searchRegisters s r) + (13 + searchRegisters s r))) :=
    ⟨Fin.addCases init (Fin.addCases saved (fun _ => 0)), m⟩
  have ha (i : Fin 5) : bfs (args i) = WordEncoding.encode (c, 0) i :=
    args.injective.extend_apply ..
  have hf : bfs fr = top := by
    simp [bfs, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact dis i hi)]
  have hg (i : Fin 9) : oracle (g i) = ports i := g.injective.extend_apply ..
  have bound : Fits w top := hc.2.1
  have sep : mb + (2 + n) * (2 + n) ≤ sb := hc.1
  have b0 : Fits w 0 := bound.of_le (Nat.zero_le _)
  have hib : ∀ i, Fits w (init i) := by
    intro i
    apply bound.of_le
    fin_cases i <;> dsimp [init, top, ekScratch] <;> omega
  have htb : ∀ i, Fits w (terminal i) := by
    intro i
    apply bound.of_le
    fin_cases i <;> dsimp [terminal, top, ekScratch, c, distAddr] <;> omega
  have hab : ∀ i, Fits w (trace i) := by
    intro i
    apply bound.of_le
    fin_cases i <;> dsimp [trace, top, ekScratch, c, predAddr] <;> omega
  have hmb : ∀ i, Fits w (matrix i) := by
    intro i
    apply bound.of_le
    fin_cases i <;> dsimp [matrix, top, ekScratch]
    all_goals try rw [pow_two]
    all_goals omega
  have hbb : ∀ i, Fits w (bfs i) := by
    apply fits_extend
    · intro i
      apply bound.of_le
      fin_cases i
      all_goals first | change 2 + n ≤ top | change mb ≤ top | change sb ≤ top | change 1 ≤ top |
        change 0 ≤ top
      all_goals dsimp only [top, ekScratch]; omega
    · intro i
      split <;> assumption
  have hob : ∀ i, Fits w (oracle i) := by
    apply fits_extend
    · intro i
      apply bound.of_le
      fin_cases i <;> dsimp [ports, top, ekScratch] <;> omega
    · exact fun _ => b0
  have hs : ∀ i, Fits w (saved i) := fits_addCases (fits_addCases htb hab)
    (fits_addCases (fits_addCases hmb hbb) (fits_addCases (fun _ => b0) hob))
  have term (i : Fin 5) : (d.comap savedReg).regs (finishReg i) = terminal i := by
    simp only [Data.comap_regs, d, savedReg, finishReg, saved, Fin.addCases_left,
      Fin.addCases_right]
  have aug (i : Fin 8) : (d.comap savedReg).regs (augmentReg i) = trace i := by
    simp only [Data.comap_regs, d, savedReg, augmentReg, saved, Fin.addCases_left,
      Fin.addCases_right]
  refine ⟨d, rfl, ⟨fits_addCases hib (fits_addCases hs (fun _ => b0)), hm⟩, ?_, ?_⟩
  · constructor
    · constructor
      · simp [Data.comap, savedReg, d, saved, matrix, n]
      · funext i
        fin_cases i <;> simp [Data.comap, savedReg, d, saved, matrix, n]
      · funext i
        simpa [Data.comap, savedReg, d, saved] using ha i
      · simp [Data.comap, savedReg, d, saved, hf, top, n]
    · constructor
      · simp [Data.comap, savedReg, d, saved, hg, ports]
      · simp
      · simp [Data.comap, savedReg, d, saved, hg, ports]
      · simp [Data.comap, savedReg, d, saved, hg, ports]
      · simp [Data.comap, savedReg, d, saved, hg, ports, n]
    · simp [Data.comap, savedReg, d, saved, hg, ports, top, n]
    · intro ctx i
      rw [term]
      fin_cases i <;> rfl
    · simp only [aug]
      exact ⟨rfl, rfl, rfl⟩
  · intro i
    simp [d, init, n]

end Cslib.Algorithms.WordRAM.MatroidIntersection
