/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Ext

/-!
# Comparing Optional Distributions

Extensionality for `PMF (Option α)` via the successful outcomes `some a`.

## Main results

* `Cslib.Probability.PMF.ext_of_apply_some`: optional distributions agreeing on every `some a`
  are equal.
-/

public section

namespace Cslib.Probability.PMF

/-- Two optional distributions agreeing on every `some a` are equal. -/
theorem ext_of_apply_some {α : Type*} {p q : PMF (Option α)}
    (h : ∀ a, p (some a) = q (some a)) : p = q :=
  ext_of_forall_ne none fun
    | none, hn => absurd rfl hn
    | some a, _ => h a

end Cslib.Probability.PMF
