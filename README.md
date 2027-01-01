# Finite Fuller order for generic control-affine systems with a control ball of arbitrary dimension

[![Lean formal verification](https://github.com/h-lu/fuller-singularities-arbitrary-inputs/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/fuller-singularities-arbitrary-inputs/actions/runs/52726025466)

**Formalization scope:** Theorems 1.1 and 5.1: both exact principal statements passed official verification. [official run](https://github.com/h-lu/fuller-singularities-arbitrary-inputs/actions/runs/52726025466).

**Haibo Lu · Shanghai Institute of Technology**



[Read the paper (PDF, 60 pages)](manuscript/Fuller.pdf) · [LaTeX source](manuscript/Fuller.tex) · [Source and reproducibility archive](artifacts/Fuller-source.zip) · [Release checksums](SHA256SUMS)
**Public archives (original version):** [Hexagon 2612.11747v1](https://hexagonmath.org/2612.11747v1) · [Zenodo](https://doi.org/10.5281/zenodo.25772937)

The GitHub manuscript includes a December 30, 2026 editorial update unifying the odd- and even-input bounds. The mathematical statements, proof arguments, and numbering are unchanged.


## Research problem and context

An optimal control can switch infinitely often in finite time. Fuller order measures how many times the accumulation of nonsmooth times can itself accumulate. Boarotto and Sigalotti established generic finite order in the scalar-input case. [Boarotto, Chitour and Sigalotti, SIAM Journal on Control and Optimization (2020)](https://doi.org/10.1137/19M1258305), Theorem 6 and §1.3, proved a finite bound for even-dimensional control balls and explicitly asked about the odd-dimensional case. The obstacle is the necessarily singular skew-symmetric bracket matrix for an odd number of controls.

## Main results

For the smooth control-affine minimum-time problem with a unit Euclidean control ball,

$$
\dot q=f_0(q)+\sum_{i=1}^k u_i f_i(q),\qquad \lVert u\rVert\le1,
$$

let $\Sigma_q$ be the closed set of times at which no associated control for the same trajectory has a smooth local representative, and let $\Sigma_u$ be the singular set for the selected control. The derived-set notation $D^{(j)}$ denotes repeated relative removal of isolated points from $D$ on the compact time interval.

### Arbitrary input dimension (Theorem 1.1)

On a relatively open dense subset of independent drift/control frames, with $1\le k<n$, every time-extremal trajectory on every compact time interval satisfies $\Sigma_q^{(K+1)}=\varnothing$, where

$$
K=2n-2\lceil k/2\rceil-1.
$$

The exact layers and dimension-only bound are

$$
\Sigma_q=\bigcup_{j=0}^{K}(\Sigma_q^{(j)}\setminus\Sigma_q^{(j+1)}),\qquad \Sigma_q^{(2n-2)}=\varnothing.
$$

This resolves the odd-input extension and supplies an explicit bound in the even case.

### Dependent vector fields (Theorem 5.1)

In the full product space of smooth vector fields, with the drift free to vary and no independence or constant-rank assumption, put

$$
K=\max(0,2n-2\lceil k/2\rceil-1).
$$

One open dense set works for every positive time horizon and every extremal triple. The $(K+1)$-st derived sets of the singular times of the selected control and of the associated trajectory are both empty. If $k\ge 2n$, the entire switching zero set and both singular-time sets are empty.

### Time minimizers (Theorem 1.2)

For $k\ge2$, generically the control is unique almost everywhere and the maximizing covector ray is unique. The switching zero-set has bounded order. When $k(k+1)/2+1\ge2n$, the jump count and total variation are uniformly bounded for a fixed generic tuple, compact state region and bounded time horizon.

### Quantitative and sharpness results

The manuscript develops short-interval estimates, sublevel-set bounds, and examples of strict minimizers. The exponent sharpness results concern the measure of small switching values, not the optimal Fuller order.

The central mechanism is an endpoint condition for the segment of controls compatible with the singular switching equations, combined with a jet-space codimension argument that accounts for repeated returns and possible rank changes. [A supplementary guide](SHORT-INTERVAL-TESTS.md) summarizes three short-interval tests used in the proof.

## Scope and limitations

The genericity is relative to the strong Whitney smooth topology; it is not a fixed-drift or driftless result. The optimal generic Fuller order remains open. A finite order bound is not a count bound on all isolated nonsmooth times. The stronger uniform jump and total-variation estimates have the stated dimensional threshold; below it, the best quantitative exponent and uniform bounds remain open. The results cover Pontryagin extremals and time minimizers with the distinctions made in the paper.

## Reproduction

The manuscript is self-contained LaTeX. Run `bash scripts/reproduce.sh` using pdfLaTeX, latexmk, Ghostscript, Python 3 and SymPy. The finite checks reproduce selected dimension/rank, exact symbolic and rational identities, tangent variation, and local persistence examples. They are not a formal proof certificate. The paper has undergone three stages of AI-assisted internal independent review and a final editorial declaration-only check.

## Lean formalization

The exact principal statements of **Theorems 1.1 and 5.1** are formalized in Lean. Their [formalization guide](formalization/README.md) provides the model, build instructions, [comparison statements](formalization/Challenge.lean), [closed proof declarations](formalization/Solution.lean), and theorem correspondence. The two theorem statements were independently audited before formal proof development; the original and unified-bound editorial statements are equivalent. Local checking and native replay passed for all 129 proof-side modules, with a separate Lean4Lean replay of the local logical declarations. The dynamic badge above reflects the separately tracked official CI; no Palomar registration is asserted. The separate time-minimizer theorem and quantitative extensions are outside this formalization scope.

The manuscript and original LaTeX remain CC BY 4.0; see [PAPER-LICENSE.md](PAPER-LICENSE.md), the unchanged paper license. The original Lean formalization code is Apache-2.0; see [LICENSE](LICENSE) and [license scope](LICENSE-SCOPE.md). External literature is cited rather than redistributed. Existing third-party tools retain their licenses.
