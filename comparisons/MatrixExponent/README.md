# Circuit bounds from the OpenAI matrix exponent proof

This optional comparison uses Frontier's existing circuit and network definitions. It
builds the external proof from Lean source with Frontier's toolchain. The ordinary
`CslibFrontier` target and its dependency manifest stay unchanged.

## Running the comparison

From the repository root, with the usual Frontier dependencies installed, run

```sh
python3 comparisons/MatrixExponent/check.py
```

Use `--distinctness` for the Boolean result alone. To skip downloading the archive, pass
`--source /path/to/math` with a checkout of
[openai/math at 3344da5999](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).
The full target [checks both clients and a network with a self-loop](Check.lean).
It reports the axioms used by the four results and fails on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`.
The comparison modules use the same non-module import mode as the external proof.

The checker collects the 511 Lean files reachable from
[`FieldFormula`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/FieldFormula.lean).
It verifies a SHA-256 digest of the sorted paths and file hashes before applying
[the compatibility changes](toolchain.patch) in a temporary directory. These update imports,
lemma applications, elaboration and proof scripts for Lean 4.37.0-rc2. A few internal
names used across files are made visible because this toolchain lacks `open private`.
The patch incorporates porting work from [#8449](https://github.com/cslib-community/cslib-frontier/pull/8449).
The external development uses the Apache 2.0 license. No external proof modules are copied
into the source tree tracked by Git.

## Boolean circuits

1. [Network.lean](Network.lean) converts a trivalent `OpenBitNetwork` to the source's
   `Net`. Each vertex contributes one local table. The two ends of a loop occupy distinct
   ports with the same assigned bit. The contraction is preserved for every exterior input.
2. [Tagged.lean](Tagged.lean) identifies the two encodings of the tagged permutation.
   It permutes the output rows to match the source's order of addresses. The source
   [`BatchDescent.hard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L17-L18)
   lower-bounds vertex count. Frontier also charges internal and exterior wires, so the
   same bound proves `taggedPermutationHard_of_finiteField` for every finite field in `Type`.
3. [Distinctness.lean](Distinctness.lean) specializes to `ZMod 2`. Frontier's transfer
   gives hardness for joint networks, including batches of one. Its circuit compiler
   and padding argument give `elementDistinctness_circuit_lower_bound`. For some fixed
   positive `c` and `ε`, all sufficiently large record counts `m` require more than
   `c N (log₂ N)^ε` gates, where `N = m · 2⌈log₂ m⌉`. The basis contains all binary
   Boolean gates. Depth and fan-out are unrestricted. The minimum size eventually
   exceeds every fixed multiple of `N`.

## Square matrix multiplication

[Square.lean](Square.lean) proves `omega_eq_nine_quarters` for every field.
A smaller Frontier exponent would give a rank decomposition with `r < n^(9/4)` at
some `n ≥ 2`. Expanding the restriction of the unit tensor and transposing the output
coefficients gives precisely the source's
[`RankLE` equations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/RationalCircuits.lean#L46-L51).
The source's rank criterion would then violate its exponent lower bound.
In the external
[`contact_of_installations`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Realization.lean#L15-L20),
the same `BatchDescent.hard` supplies tagged hardness over prime fields. The other
input is the source's compression construction. The Boolean gate bound alone would
not supply this input.

Frontier already supplies the matching upper bound. The theorem
`ComputesMatMul.nine_quarters_le_two_mul_nonscalarMulCost` gives `n^(9/4) ≤ 2M` at
every side length. Here `M` counts multiplications of two nonconstant formal polynomials in a
division-free circuit. It applies even over finite fields, where pointwise agreement
alone would be a weaker requirement.

The native ports of the external arguments are tracked in
[#8448](https://github.com/cslib-community/cslib-frontier/issues/8448) and
[#9127](https://github.com/cslib-community/cslib-frontier/issues/9127).
