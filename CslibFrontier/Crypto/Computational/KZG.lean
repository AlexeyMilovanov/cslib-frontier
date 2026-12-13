/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Computational.KZG.Security

/-!
# Word-Level KZG Polynomial Commitments and Security

Barrel module exporting word-level KZG polynomial commitment algorithms, uniform strict-PPT
certificates, algebraic bridges (`CslibFrontier.Crypto.Computational.KZG.Scheme`), and the
asymptotic `t`-SDH evaluation-binding reduction (`CslibFrontier.Crypto.Computational.KZG.Security`).
-/
