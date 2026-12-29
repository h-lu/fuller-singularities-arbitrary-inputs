#!/usr/bin/env python3
"""Exact matrix and total-derivative checks for the jet arguments."""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random
import sympy as sy


def require(ok, witness):
    if not ok:
        raise AssertionError(witness)


def shear(m, rng):
    """Generate a deterministic invertible integer matrix."""
    M = sy.eye(m)
    if m >= 2:
        for _ in range(2*m):
            i, j = rng.sample(range(m), 2)
            M[i, :] += rng.choice([-1, 1])*M[j, :]
    return M


def skew_map(F):
    # The variables are the rows p Df_i, in field order.
    n, m = F.shape
    pairs = list(combinations(range(m), 2))
    J = sy.zeros(len(pairs), n*m)
    for row, (i, j) in enumerate(pairs):
        J[row, n*j:n*(j+1)] = F[:, i].T
        J[row, n*i:n*(i+1)] = -F[:, j].T
    return J, pairs


def contraction_on_controls(J, pairs, u):
    k = len(u) - 1
    Q = sy.zeros(k, len(pairs))
    for col, (i, j) in enumerate(pairs):
        Q[j-1, col] = u[i]
        if i > 0:
            Q[i-1, col] = -u[j]
    return Q*J


def first_derivatives():
    rng = Random(309431)
    tests = moving = stationary = 0
    for k in range(1, 9):
        m = k + 1
        for r in range(m+1):
            # n = r+1. Values in an r-plane annihilated by the last covector.
            n = r + 1
            F = sy.eye(n, m)
            F[-1, :] = sy.zeros(1, m)
            F = F*shear(m, rng)
            J, pairs = skew_map(F)
            target = comb(m, 2) - comb(m-r, 2)
            require(J.rank() == target, ("first derivative image", k, r))
            tests += 1
            if r:
                u = sy.Matrix([1] + [rng.randint(-3, 3) for _ in range(k)])
                if F*u == sy.zeros(n, 1):
                    u[next(j for j in range(1, m) if F[:, j] != sy.zeros(n, 1))] += 1
                Q = contraction_on_controls(J, pairs, u)
                require(Q.rank() == k, ("variation of a-Hw", k, r))
                moving += 1
            if r > k:
                continue
            # Now choose F0 = -C v. Check the augmented form identity,
            # and that stationarity constraints do not limit available H.
            C = sy.eye(n, k)
            C[-1, :] = sy.zeros(1, k)
            C = C*shear(k, rng)
            v = sy.Matrix([rng.randint(-3, 3) for _ in range(k)])
            u = sy.Matrix([1, *v])
            F = (-C*v).row_join(C)
            J, pairs = skew_map(F)
            Q = contraction_on_controls(J, pairs, u)
            PA = sy.kronecker_product(u.T, sy.eye(n))
            require(Q == -C.T*PA, ("stationary bracket identity", k, r))
            Hrows = [i for i, (a, _) in enumerate(pairs) if a > 0]
            Hdiff = J.extract(Hrows, list(range(J.cols)))
            forms = comb(k, 2) - comb(k-r, 2)
            require(Hdiff.col_join(PA).rank() == forms+n, ("independence from p A_v", k, r))
            require(Hdiff.col_join(Q).rank() == forms+r, ("stationarity count", k, r))
            stationary += 1
    print(f"First-derivative images {tests}, moving variations {moving}, stationary identities {stationary} passed.")


def contractions():
    count = 0
    for n in range(1, 5):
        for a in range(3):
            for i in range(1, 4):
                low = list(combinations_with_replacement(range(n), a))
                high = list(combinations_with_replacement(range(n), a+i))
                W = sy.Matrix([(-1)**j*(j+1) for j in range(n)])
                D = sy.zeros(len(low), len(high))
                # Contract a general symmetric tensor with W in i slots.
                for l, row in enumerate(low):
                    for slots in combinations_with_replacement(range(n), i):
                        factor = sy.factorial(i)
                        for j in range(n):
                            factor *= W[j]**slots.count(j)/sy.factorial(slots.count(j))
                        D[l, high.index(tuple(sorted(slots+row)))] += factor
                require(D.rank() == len(low), ("symmetric contraction", n, a, i))
                count += 1
    print(f"{count} symmetric-tensor contraction matrices have full row rank, including the order-zero case.")


def total_derivative(a, N=3):
    # Two variable fields f0=(f(x,y),0), f1=(0,g(x,y)). One control
    # v=p1*f_x + g_y + z depends on the adjoint and first-order jets.
    # f[d,j], g[d,j] denote partial derivatives with j y-slots and d-j x-slots.
    R = a + N
    def array(name):
        return {(d,j): sy.Symbol(f"{name}_{d}_{j}") for d in range(R+1) for j in range(d+1)}
    f, g = array("f"), array("g")
    p1, p2 = sy.symbols("p1 p2")
    z = sy.symbols(f"z0:{N+1}")
    v = p1*f[1,0] + g[1,1] + z[0]
    W = (f[0,0], v*g[0,0])
    rate = {p1: -p1*f[1,0]-p2*v*g[1,0], p2: -p1*f[1,1]-p2*v*g[1,1]}
    rate.update({z[j]: z[j+1] for j in range(N)})
    for arr in (f, g):
        rate.update({arr[d,l]: W[0]*arr[d+1,l]+W[1]*arr[d+1,l+1]
                     for d in range(R) for l in range(d+1)})

    def D(expr):
        return sum(sy.diff(expr, x)*rate[x] for x in expr.free_symbols)
    G = sy.Matrix([f[a,0]+p2*g[a,1], p1*g[a,a]+f[a,1]])
    Gi = G
    checks = 0
    for i in range(1, N+1):
        Gi = Gi.applyfunc(D)
        require(not (set(z[i:]) & Gi.free_symbols), ("auxiliary order", a, i))
        for arr in (f, g):
            for l in range(a+i+1):
                predicted = sy.zeros(2, 1)
                for j in range(a+1):
                    if 0 <= l-j <= i:
                        predicted += G.diff(arr[a,j])*comb(i,l-j)*W[0]**(i-l+j)*W[1]**(l-j)
                discrepancy = Gi.diff(arr[a+i,l])-predicted
                require(discrepancy.applyfunc(sy.expand) == sy.zeros(2,1), ("highest array", a, i, l))
                checks += 2
    print(f"Order {a}, {N} differentiations with a first-jet feedback and free parameter. "
          f"All {checks} leading coefficients passed.")


if __name__ == "__main__":
    first_derivatives()
    contractions()
    total_derivative(1)
    total_derivative(2)
