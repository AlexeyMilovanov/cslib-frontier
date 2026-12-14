/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Bridge

/-! Boundary witnesses for the flat single-memory bridge in
`CslibFrontier.Computability.WordRAM.AddressSpace.Bridge`: canonical `flatStore` boundedness,
forward `executes_to_demonicHalts` with exact `2 * n` budget and a non-fitting `outVal`, and reverse
`demonicHalts_to_executes` on a state with a non-fitting idle register. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceBridge

open Cslib.WordRAM (Fits AddressSpace)
open Cslib.WordRAM.AddressSpace
open Cslib

private def flatProg : WordRAM.Program .standard 2 :=
  [ .op (.const 0 3)
  , .op (.const 1 11)
  , .op (.store 0 1)
  , .op (.const 1 0)
  , .op (.load 1 0)
  , .halt 1 ]

private def flatInit : WordRAM.State 2 :=
  ⟨0, ⟨fun _ => 0, fun _ => 0⟩⟩

private theorem flatProg_executes : WordRAM.Executes 4 flatProg flatInit 11 6 := by
  refine WordRAM.Executes.of_run (fuel := 6) ?_
  simp [WordRAM.run, WordRAM.step, flatProg, flatInit, WordRAM.Op.eval, WordRAM.Data.put,
    WordRAM.Data.set, WordRAM.Data.write, Fits]

example : (flatStore 4 (fun _ => 0) 5).Bounded := fun
  | .mem => ⟨fun _ _ => WordRAM.fits_zero 4, fun _ _ => rfl⟩
  | .out => AddressSpace.bounded_ofList_iff.mpr (by simp [Fits])

example :
    DemonicHalts 4 (compileFlat flatProg) (liftFlatState 4 flatInit 99)
      (fun fin => (fin .out).read? 0 = some 11) 12 :=
  executes_to_demonicHalts (outVal := 99) (fun _ => WordRAM.fits_zero 4)
    (fun _ _ => WordRAM.fits_zero 4) flatProg_executes

example :
    ∃ n, 2 * n ≤ 4 ∧
      WordRAM.Executes 4 ([.op (.const 0 5), .halt 0] : WordRAM.Program .standard 2)
        ⟨0, ⟨fun i => if i.val = 0 then 0 else 99, fun _ => 0⟩⟩ 5 n ∧ Fits 4 5 := by
  let s₀ : WordRAM.State 2 := ⟨0, ⟨fun i => if i.val = 0 then 0 else 99, fun _ => 0⟩⟩
  let x₀ := liftFlatData 4 s₀.data 99
  let x₁ := x₀.set 0 5
  let x₂ := x₁.setAddressSpace .out ⟨4, 1, Function.update (AddressSpace.ofList 4 [99]).mem 0 5⟩
  have hlast : Fin.snoc (α := fun _ => ℕ) s₀.data.regs 0 (2 : Fin (2 + 1)) = 0 := rfl
  have hd : DemonicHalts 4 (compileFlat ([.op (.const 0 5), .halt 0] : WordRAM.Program .standard 2))
      (liftFlatState 4 s₀ 99) (fun fin => (fin .out).read? 0 = some 5) 4 :=
    .op rfl (x := x₁)
      (by simp [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatState, x₁, x₀,
        Data.put, Fits])
      (.op rfl (x := x₁) (by simp [Op.eval, Data.set])
        (.op rfl (x := x₂)
          (by simp [Op.eval, x₂, x₁, x₀, liftFlatData, flatStore, AddressSpace.ofList,
            AddressSpace.write?, Data.set, Data.setAddressSpace, hlast, Fits])
          (.halt rfl (by simp [x₂, Data.setAddressSpace, AddressSpace.read?]))))
  exact demonicHalts_to_executes hd

end CslibFrontierTests.WordRAMAddressSpaceBridge
