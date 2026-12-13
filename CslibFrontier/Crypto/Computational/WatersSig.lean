/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WatersSig.Scheme
public import CslibFrontier.Crypto.Computational.WatersSig.Counting
public import CslibFrontier.Crypto.Computational.WatersSig.Security

/-!
# Waters (2005) Standard-Model Signatures

Barrel module exporting the Waters (2005) signature scheme
(`CslibFrontier.Crypto.Computational.WatersSig.Scheme`), Waters hash counting bounds
(`CslibFrontier.Crypto.Computational.WatersSig.Counting`), and adaptive standard-model
EUF-CMA reductions (`CslibFrontier.Crypto.Computational.WatersSig.Security`) from CDH
for the fixed-length scheme `watersSignatureScheme` and from CDH plus a collision-resistant
`HashFamily` for the arbitrary-length `watersWordScheme`.
-/
