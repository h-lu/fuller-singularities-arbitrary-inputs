#!/usr/bin/env python3
"""Finite integer audit of the case split in the proof. There is no cutoff in the proof."""
from collections import Counter
from math import comb
import argparse


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def test_counts(nmax):
    checks = Counter()
    for n in range(1, nmax + 1):
        for k in range(1, 2 * n + 3):
            m = k + 1
            delta = 1 + k % 2
            target = min(2*n, k + delta)
            order = max(0, 2*n - k - delta)
            require(target + order >= 2*n and order <= max(0, 2*n-3),
                    ("end of iteration", n, k, target, order))
            if k >= 2*n:
                require(k - n + 1 > n, ("no switching zeros", n, k))
                checks["h-alone"] += 1
                continue
            # p != 0, h = 0. Control columns take values in ker p, dimension n-1.
            for c_rank in range(0, min(k, n-1) + 1):
                for independent_drift in [0, 1]:
                    r = c_rank + independent_drift
                    s, cod = m - r, n - r
                    # Cost in the values and p (includes h=0). Fixed rank in ker p,
                    # and cost of putting the drift in the span if required.
                    val = k + (n-1-c_rank)*(k-c_rank) + (n-c_rank)*(1-independent_drift)
                    base = (n, k, c_rank, independent_drift, r, s, cod)
                    if k >= 2:
                        # §§7–9. The alternating form must have rank 0 or 2.
                        D = comb(m, 2)
                        B = D - (k-2)
                        require(B == k + comb(k-1, 2) + 1 and B >= k+delta,
                                ("rank-two count", base))
                        require(B+(k-2) == D and B+(k-1) == D+1 and
                                max(0,2*n-D-1) <= max(0,2*n-D) <= order,
                                ("refined orders", base))
                        if s <= 1:
                            require(val >= k and val+D >= D+1,
                                    ("zero form",base))
                            if s == 1 and not independent_drift:
                                require(n >= k and B+n >= D+1,
                                        ("stationary rank two",base))
                            checks["short-relation"] += 1
                        elif r == 0:
                            require(val == n*m and val >= 2*n, ("zero values",base))
                        else:
                            # Count decomposable forms through a line annihilating D.
                            M = D-comb(s,2)-(r-1+k)
                            require(2*M == (r-1)*(r+2*s-4), ("decomposable",base))
                            least = k+s*(cod-1)+1
                            require(val >= least and D-comb(s,2) >= M+1, ("rank costs",base))
                            surplus = (r-1)*(r+2*s-6)//2+(s-2)*cod
                            require(least+M+1-2*n == surplus and surplus >= 0,
                                    ("minimum codimension",base,surplus))
                            checks["decomposable-avoidance"] += 1
                        if n == k+1:
                            require((D+1 >= 2*n) == (k >= 4)
                                    and (B >= 2*n) == (k >= 5), ("frame thresholds",base))
                        if k < n and independent_drift and c_rank == k:
                            m0 = comb(k-1, 2)+1
                            avail = n-k-1
                            require((B < 2*n) == (m0 <= n+avail),
                                    ("first incidence persistence",base))
                            require((D+1 < 2*n) == (m0+k-1 <= n+avail),
                                    ("second incidence persistence",base))
                            if B < 2*n:
                                cyclic = (k-1 if k >= 4 else k-2)
                                require(0 <= m0-1-cyclic <= 2*avail+1,
                                        ("unassigned first edges",base))
                                checks["persistence-first"] += 1
                            if D+1 < 2*n:
                                require(comb(k-2, 2) <= 2*avail,
                                        ("unassigned second edges",base))
                                checks["persistence-second"] += 1
                        checks["optimal-thresholds"] += 1
                    if not independent_drift and r and k <= 2*n-2:
                        # Stationary incidence, adjoin k controls and then forget them.
                        require(s >= 1 and cod >= 1, ("stationary regime", base))
                        stat = (n-r)*(k-r) + n + r + r - k
                        require(stat == 2*n-1+(s-2)*(cod-1), ("stationary identity", base, stat))
                        if s == 1:
                            for a in range(1, cod + 1):
                                inv = n + r - k + a*(n-a) - (a-1)*(cod-a)
                                require(inv == 2*n-1+(a-1)*(r-1) and inv >= 2*n-1,
                                        ("invariant subspace", base, inv, a))
                                checks["invariant-subspace"] += 1
                        else:
                            require(stat >= 2*n-1, ("stationary threshold", base, stat))
                            checks["basic-stationary"] += 1
                        if s == 1 or stat < 2*n:
                            # full column rank of the control off-diagonal block is possible
                            require(k-r <= r, ("extra condition for stationarity", base))
                            checks["stationary-extra"] += 1
                    # l_B is the rank of the off-diagonal block on ker F.
                    for ell in range(min(r, s) + 1):
                        t = s - ell
                        size = r - ell
                        # j is nullity of a skew matrix of order size.
                        for j in range(size % 2, size + 1, 2):
                            d = t + j - 1
                            if d < 0 or (independent_drift and j == 0):
                                continue   # no compatible vector with initial component one
                            witness = base + (ell, t, size, j, d)
                            require((k-d) % 2 == 0 and 0 <= d <= k, ("parity", witness))
                            m1 = (r-ell)*(s-ell) + comb(j, 2)
                            # Independently count the codimension of the alternating-form stratum.
                            all_forms = comb(m, 2) - comb(s, 2)
                            b_dim = ell*(r+s-ell)
                            skew_dim = comb(r, 2) - comb(size, 2)
                            rank_skew = size - j
                            # pick the kernel in the size-dimensional space, then the
                            # nondegenerate alternating form on the quotient
                            skew_dim += j*rank_skew + comb(rank_skew, 2)
                            require(all_forms - b_dim - skew_dim == m1, ("skew stratum", witness))
                            if k >= 2 and s >= 2 and r and k-d == 2:
                                require(m1 >= M, ("independent rank-two audit",witness,m1,M))
                                checks["rank-two-vs-block"] += 1
                            checks["skew-stratum"] += 1
                            # If K_0 injects and j is 1 or 2, the norm/endpoint test
                            # supplies another independent condition as proved separately.
                            extra = int(t == 0 and j in (1, 2))
                            require(val + m1 + extra >= target,
                                    ("initial estimate", witness, val, m1, extra, target))
                            checks["initial-codimension"] += 1
                            if j == 0 or k == 2*n-1:
                                continue  # no moving state, or threshold already reached
                            require(m1-d == t*(size-1) + (j-1)*(j-2)//2 and m1 >= d,
                                    ("moving excess", witness))
                            if m1 > d:
                                checks["strict-excess"] += 1
                            elif t == 0:
                                require((j, d) in [(1, 0), (2, 1)], ("injective tie", witness))
                                checks["injective-tie"] += 1
                            else:
                                require(j == 1 and size == 1 and 1 <= r <= s,
                                        ("rank tie", witness))
                                constraints = s*cod if r < n else (n-c_rank)*(k-c_rank)
                                require(constraints > r-1, ("reparametrized count", witness))
                                checks["value-tie"] += 1
    return checks


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--nmax", type=int, default=32)
    nmax = args.parse_args().nmax
    if nmax < 1:
        args.error("--nmax must be positive")
    totals = test_counts(nmax)
    print(f"1 <= n <= {nmax}, 1 <= k <= 2n+2. Integer count checks passed.")
    for key, value in sorted(totals.items()):
        print(f"{key:28s} {value:10d}")
