# Lean formalization of Theorems 1.1 and 5.1

This directory contains exact comparison statements in [Challenge.lean](Challenge.lean), independent proof declarations in [Solution.lean](Solution.lean), and supporting [Lean modules](Fuller/). The [statement map](STATEMENT-MAP.tsv) and [proof map](PROOF-MAP.tsv) document the mathematical correspondence and dependency roles. The original comparison-side placeholders are deliberate; the solution does not import Challenge.

| Paper statement | Lean result |
|---|---|
| Theorem 1.1 | [`Fuller.theorem_1_1`](Solution.lean#L54) |
| Theorem 5.1 | [`Fuller.theorem_5_1`](Solution.lean#L28) |

The statement audit checked the original [60-page PDF revision](https://github.com/h-lu/fuller-singularities-arbitrary-inputs/blob/ea66299565692718273ae1afa0a9f27fc0b01e7d/manuscript/Fuller.pdf) and the equivalent unified-bound editorial revision preserved in this repository. The code retains the original odd/even definition and natural subtraction, which express the same bound as the current unified formula in the stated ranges.

**Local verification:** 129 proof-side modules passed Lean 4.36.0 elaboration and native kernel replay. A separate Lean4Lean replay checked 1,932 local logical declarations against the locked external dependencies. Each principal result uses only `propext`, `Classical.choice`, and `Quot.sound`; there are no open proof-side obligations. These are local checks, not a Palomar registry acceptance. The current [official independent CI](https://github.com/h-lu/fuller-singularities-arbitrary-inputs/actions/workflows/lean.yml) status is tracked by the workflow badge in the top-level README.

## Build and check

Use the [locked Lean toolchain](lean-toolchain) and [locked Lake dependency versions](lake-manifest.json). From this directory:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
```

The official workflow uses [comparator.json](comparator.json) to compare the two independently compiled statements and verify their proofs, and [formalization.yaml](formalization.yaml) records the scope and provenance.

Only the two named principal theorems are comparison targets; the other results of the paper, including the separate time-minimizer theorem, are not claimed as formalized by this package. Original Lean code is Apache-2.0, and the paper remains CC BY 4.0; see [license scope](../LICENSE-SCOPE.md).
