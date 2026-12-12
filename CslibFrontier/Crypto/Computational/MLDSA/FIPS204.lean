/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Encoding
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Expansion
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Verification

/-!
# ML-DSA verification on byte keys and signatures

Umbrella module re-exporting the FIPS 204 byte-level specification and key-only reduction
([NISTFIPS204], Algorithms 3, 6, 8, and Appendix C output limits):

* `CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Encoding`: XOF interface (`Xofs`), Table 1
  parameter levels (`Level`), coefficient bit-packing, public/private key and canonical hint /
  signature byte encodings (Algorithms 17, 19–22, 24–27), and commitment-input packing.
* `CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Expansion`: matrix expansion
  (Algorithms 14, 30, 32), bounded secret-vector expansion (Algorithms 15, 31, 33), seeded key
  generation (Algorithm 6), and sparse challenge sampling with explicit rejection traces
  (Algorithm 29).
* `CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Verification`: pure-mode message formatting
  and byte verification (Algorithms 3 and 8), self-target witness extraction and raw-stream
  witness opening, the seeded key-only reduction, and classical self-target digest forking.

## Implementation notes

Verification distinguishes a malformed signature (`some false`) from XOF exhaustion (`none`),
keeps signing digests and challenge polynomials as distinct types, and operates in the
coefficient form of Algorithm 8, line 9. All public declarations stay in the
`Cslib.Crypto.MLDSA.FIPS204` namespace so downstream modules importing `FIPS204` see an
unchanged public API.

## References

* [NIST FIPS 204, *Module-Lattice-Based Digital Signature Standard*][NISTFIPS204],
  Algorithms 3, 6, 8, 14–15, 17, 19–22, 24–27, 29–33, and Appendix C.
-/
