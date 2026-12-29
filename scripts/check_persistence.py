#!/usr/bin/env python3
"""Build examples as polynomial germs and check the transverse incidence ranks in §12."""
from itertools import combinations
from math import comb
import sympy as sy


def test(k, second):
    # Write the fields in the basis (W, E1, ..., Ek, Z1, ...), g0=f0+f1.
    # The first coordinate covector is normalized on W. All brackets have
    # components only along W and the extra directions, so solving h=0
    # for the control components of p does not affect the computed rows.
    D = comb(k+1, 2)
    needed = D + 1 if second else D - (k-2)
    n = max(k+1, needed//2+1)
    extra = tuple(range(k+1, n))
    x = sy.symbols(f"x0:{n}")
    p = dict(zip(extra, sy.symbols(f"p0:{len(extra)}")))
    one = sy.Integer(1)
    g = [{i: one} for i in range(k+1)]
    g[1][0] = x[2]  # H_21 = 1
    V = (0, *range(3, k+1))
    rows = [*combinations(V, 2), (0, 2)]
    labels = [('x', i) for i in range(n)] + [('p', i) for i in extra]
    chosen = {}

    def endpoint(i, j):
        chosen[tuple(sorted((i,j)))] = ('x', i)
        g[j][0] = g[j].get(0, 0) + x[i]**2/2

    if second:
        for i in range(2, k+1):
            endpoint(i, 0)
    else:
        endpoint(2, 0)
        if len(V) == 2:
            endpoint(*V)
        if len(V) >= 3:
            for i, j in zip(V, (*V[1:], V[0])):
                endpoint(i, j)

    outside = [('p', i) for i in extra] + [('x', i) for i in extra]
    if not second:
        outside.append(('x', 1))
    for i, j in rows:
        if (i,j) in chosen:
            continue
        kind, q = outside.pop(0)
        chosen[i,j] = (kind,q)
        if kind == 'x':
            g[j][0] = g[j].get(0, 0)+x[q]*x[i]
        else:
            g[j][q] = g[j].get(q, 0)+x[i]
    if second:
        left = [u for u in labels if u not in chosen.values()]
        for i in range(2, k+1):
            kind, q = left.pop(0)
            if kind == 'p':
                g[i][q] = g[i].get(q, 0)+x[0]**2/2
            else:
                g[i][0] = g[i].get(0, 0)+x[0]**2*x[q]/(6 if q == 0 else 2)

    def bracket(G, H):
        out = {}
        for coord, f in H.items():
            for j in G:
                if x[j] in f.free_symbols:
                    out[coord] = out.get(coord, 0)+G[j]*f.diff(x[j])
        for coord, f in G.items():
            for j in H:
                if x[j] in f.free_symbols:
                    out[coord] = out.get(coord, 0)-H[j]*f.diff(x[j])
        return out

    def pair(F):
        return sum((v if i == 0 else p[i]*v for i, v in F.items()), sy.Integer(0))

    variables = (*x, *p.values())
    zeros = dict.fromkeys(variables, sy.Integer(0))

    def jac(exprs):
        return sy.Matrix([[f.diff(y).xreplace(zeros) if y in f.free_symbols else 0
                           for y in variables] for f in exprs])

    gamma = {(i,j): pair(bracket(g[i], g[j])) for i, j in combinations(range(k+1), 2)}
    for ij, f in gamma.items():
        if f.xreplace(zeros) != (-1 if ij == (1,2) else 0):
            raise AssertionError(("prescribed first jet", k, n, ij))
    eqs = [gamma[i,j] for i,j in rows]
    if jac(eqs).rank() != len(rows):
        raise AssertionError(("first incidence", k, n, second))
    if second:
        # At these particular examples the derivative of all of Gamma is zero
        # on the tangent space of the first incidence. Therefore dw=0 there.
        first = jac(eqs)
        if jac(gamma.values())*sy.Matrix.hstack(*first.nullspace()) != sy.zeros(D, len(variables)-len(eqs)):
            raise AssertionError(("feedback derivative on tangent directions", k, n))
        B = [pair(bracket(g[0], bracket(g[0], g[i]))) for i in range(1, k+1)]
        if any(f.xreplace(zeros) != 0 for f in B):
            raise AssertionError(("second-jet values", k, n))
        eqs.extend(B[1:])
    rank = jac(eqs).rank()
    if rank != needed-k:
        raise AssertionError(("combined rank", k, n, rank, needed-k))
    return (k, n, rank)


if __name__ == "__main__":
    for second in [False, True]:
        results = [test(k, second) for k in range(2, 10)]
        print(f"Polynomial examples for order {1+int(second)}, (k, n, rank after h=0) {results}.")

