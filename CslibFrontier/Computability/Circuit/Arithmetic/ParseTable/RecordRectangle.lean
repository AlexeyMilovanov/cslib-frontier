/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords

/-!
# Flatten a rectangular array of parse records

Row-major order matches the physical six-word rectangle and collects the parameter histogram
of all processors by pointwise addition.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable {m s n p rows : ℕ}

/-- The row-major record stream of a rectangular processor array. -/
def flattenRecords (records : Fin p → Fin rows → Param m s n) : List (Param m s n) :=
  List.ofFn (Function.uncurry records ∘ finProdFinEquiv.symm)

/-- The flattened stream has one record at every physical row. -/
@[simp] theorem flattenRecords_length (records : Fin p → Fin rows → Param m s n) :
    (flattenRecords records).length = p * rows := List.length_ofFn

/-- The flat stream occupies the same addresses as the raw rectangle. -/
theorem flattenRecords_memory (records : Fin p → Fin rows → Param m s n)
    (src : ℕ) (mem : ℕ → ℕ)
    (h : ∀ (i : Fin p) (j : Fin rows) (f : Fin 6),
      mem (src + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i j) f) :
    ∀ k (hk : k < (flattenRecords records).length) (f : Fin 6),
      mem (src + 6 * k + f.val) = encode (flattenRecords records)[k] f := by
  intro k hk f
  let i : Fin (p * rows) := ⟨k, flattenRecords_length records ▸ hk⟩
  obtain ⟨⟨u, v⟩, hu⟩ := finProdFinEquiv.surjective i
  have hidx : k = u.val * rows + v.val := by
    have hx := congrArg Fin.val hu.symm
    simpa [i, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using hx
  rw [show src + 6 * k + f.val = src + u.val * (6 * rows) + 6 * v.val + f.val by rw [hidx]; ring,
    h u v f]
  apply congrArg (fun a => encode a f)
  symm
  simp only [flattenRecords, List.getElem_ofFn, Function.comp_apply]
  change records ((finProdFinEquiv.symm i).1) ((finProdFinEquiv.symm i).2) = records u v
  rw [← hu, Equiv.symm_apply_apply]

/-- Tallying the flat rectangle adds the individual parameter histograms. -/
theorem toFinsupp_flattenRecords (records : Fin p → Fin rows → Param m s n) :
    Multiset.toFinsupp (flattenRecords records : Multiset (Param m s n)) =
      ∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset (Param m s n)) := by
  have tally (xs : List (Param m s n)) : Multiset.toFinsupp (xs : Multiset (Param m s n)) =
      (xs.map fun x => Finsupp.single x 1).sum := by
    simpa only [Multiset.map_coe, Multiset.sum_coe, map_list_sum, List.map_map,
      Function.comp_def, Multiset.toFinsupp_singleton] using
      congrArg Multiset.toFinsupp (Multiset.sum_map_singleton
        (xs : Multiset (Param m s n))).symm
  simp only [tally, flattenRecords, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [← Fintype.sum_prod_type' (fun i j => Finsupp.single (records i j) 1)]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
