#!/usr/bin/env python3
"""Exact checks of the local identities and tangent variations in §§7–10."""
from itertools import combinations
from random import Random
import sympy as sy

M = sy.Matrix
R = sy.Rational


def eq(left, right, name):
    result = left - right
    if not isinstance(result, sy.MatrixBase):
        result = [result]
    bad = [(i, t) for i, t in enumerate(result) if sy.simplify(t) != 0]
    if bad:
        raise AssertionError((name, bad[:2]))


def projections_and_area():
    # Test the frozen alternating algebra with moving coordinate fields
    # g_i(X) = C_i + J_i X, and p(X0) = dx_n at X0 = 0. The controls
    # chosen for the projection test need not be maximizing.
    # All computations are rational. An independent kernel computation
    # leaves the sum of the integrated correction components exactly zero.
    rng = Random(44091)
    for n in range(2, 9):
        k = 5
        j = 0
        v = sy.eye(k)[:, j]
        b, c = sy.eye(k)[:, 1], sy.eye(k)[:, 2]
        C = M(n, k, lambda i, a: rng.randint(-4, 4))
        # Evaluate p Dg_i g_j with freely chosen first derivatives,
        # then test the ordered expansion and its alternating difference.
        p = sy.eye(n)[-1, :]
        mats = [M(n, n, lambda i, j: rng.randint(-4, 4)) for _ in range(k)]
        # Make C_0, C_1 independent and g_2's contribution nonzero.
        C[:, 0] = sy.eye(n)[:, 0]
        C[:, 1] = sy.eye(n)[:, 1]
        C[:, 2] = sy.zeros(n, 1)
        mats[0] = sy.zeros(n, n)
        mats[1][-1, 0] = 0
        mats[2][-1, 0] = 0
        mats[2][-1, 1] = n + 1
        B = M(k, k, lambda a, d: (p * mats[d] * C[:, a])[0])
        H = B-B.T
        eq(b.dot(H*v), 0, "b lies in the required hyperplane")
        eq(c.dot(H*v), 0, "c lies in the required hyperplane")
        blocks = []
        cols = []
        for _ in range(n+1):
            block = []
            for z in [b, c, -b, -c]:
                u = M([1] + [rng.randint(-4, 4) for _ in range(k-1)])
                # A rescaling of u does not affect the tangency correction.
                d = z - v*u.dot(z)/u.dot(v)
                eq(u.dot(d), 0, "exact tangency")
                block.append(d)
            blocks.append(block)
            cols.append(C*sum(block, sy.zeros(k, 1)))
        weights = M.hstack(*cols).nullspace()[0]
        # Directly integrate on unit slots, including the diagonal triangles.
        cumulative = sy.zeros(k, 1)
        ordered = 0
        alternating = 0
        for w, block in zip(weights, blocks):
            for d in block:
                d = d*w
                ordered += (cumulative+d/2).dot(B*d)
                alternating += cumulative.dot(H*d)
                cumulative += d
        eq(C*cumulative, sy.zeros(n, 1), "kernel of first variation")
        eq(ordered, weights.dot(weights)*(n+1), "frozen endpoint variation")
        eq(alternating, 2*ordered, "ordered integral and skew form")
    # Check normalization and the sign of the radial term independently.
    eps, phi = sy.symbols("eps phi", real=True)
    u = M([R(3,5), R(4,5), 0])
    d = M([-4, 3, 2])
    b = M([8, -6, 1])
    candidate = u+eps*d+eps**2*b
    path = (1-eps**2*phi)*candidate/sy.sqrt(candidate.dot(candidate))
    eq(path.diff(eps).subs(eps,0), d, "first coefficient")
    eq(path.diff(eps,2).subs(eps,0)/2, b-(d.dot(d)/2+phi)*u, "radial coefficient")
    print("Projected four-slot loops in the exact first-variation kernel passed for state dimensions 2 through 8.")
    print("Normalized variation coefficients and alternating-integral factor two passed.")


def angular_and_tensor():
    rng = Random(872437)
    tests = 0
    for k in range(2, 9):
        for _ in range(4):
            vec = M([rng.randint(-4, 4) for _ in range(k)])
            vec[0] = 1
            Q = sy.eye(k)-2*vec*vec.T/vec.dot(vec)
            u = Q[:, 0]
            H = sy.zeros(k)
            for (i, j) in combinations(range(k), 2):
                H[i, j] = rng.randint(-5, 5)
                H[j, i] = -H[i, j]
            a = M([rng.randint(-6, 6) for _ in range(k)])
            r = R(2,3)
            h = r*u
            hdot = a-H*u
            rdot = hdot.dot(u)
            X = hdot - rdot*u
            udot = X/r
            Xdot = -H*udot - a.dot(udot)*u - a.dot(u)*udot
            eq(X.dot(rdot*X+r*Xdot), 0, "angular cancellation with frozen coefficients")
            t = sy.Symbol('t', real=True)
            curve = h+t*hdot
            # Differentiate one entry with the quotient rule using a
            # directional derivative of the denominator.
            length_deriv = sy.sqrt(curve.dot(curve)).diff(t).subs(t,0)
            tensor = (hdot*h.T+h*hdot.T)/r - h*h.T*length_deriv/r**2
            eq(tensor, hdot*u.T+u*hdot.T-rdot*u*u.T, "switching tensor derivative")
            # The rank-two angular size and the mixed component derivative.
            w, e = sy.eye(k)[:, 0], sy.eye(k)[:, 1]
            sig = R(7,4)
            H2 = sig*(e*w.T-w*e.T)
            rate = H2*(w-u)
            X2 = rate-rate.dot(u)*u
            D = 1-u[0]
            eq(X2.dot(X2), sig**2*D**2, "frozen angular size")
            mixed = D*rate[1]-u[1]*rate[0]+u[0]*u[1]*rate.dot(u)
            eq(mixed, sig*D*(D-u[1]**2), "mixed deficit derivative")
            eq(2*D, D**2+1-u[0]**2, "measure comparison")
            # A rank-one second moment on the leading plane.
            m = M([R(3,5), R(4,5)]+[0]*(k-2))
            lam = sy.Symbol("lambda", real=True)
            T = (lam**2-1)*m*m.T
            eq((H2*T+T*H2.T)*m, (lam**2-1)*H2*m, "rank-one limit")
            tests += 1
    print(f"Frozen angular, rank-two, tensor and mixed-component identities passed in {tests} rational samples.")


def scaled_system():
    A, Z2, X, sigma = sy.symbols('A Z2 X sigma', positive=True)
    B, Y, speed = sy.symbols('B Y speed', real=True)
    field = M([2*Y-6*A, (Y**2+Z2)/(2*A)+2*B-4*Y])
    jac = field.jacobian([A, Y]).subs(Y, 3*A)
    eq(sy.trace(jac), -7, "linear trace")
    eq(jac.det(), 15+Z2/A**2, "linear determinant")
    eq(-2*A*field[1].subs(Y, 3*A), 15*A**2-4*B*A-Z2, "equilibrium")
    acc = (M([field[0]]).jacobian([A,Y])*field)[0].subs(Y, speed/2+3*A)
    eq(acc, speed**2/(4*A)-7*speed-15*A+Z2/A+4*B, "planar elimination")
    D = A**R(3,4)
    eq(D.diff(A,2)*speed**2+D.diff(A)*acc+7*D.diff(A)*speed,
       -R(3,4)*A**R(-1,4)*(15*A-Z2/A-4*B), "energy substitution")
    eq((X/sigma)*(2*sigma*Y/X-3*X), field[0].subs(A, X**2/(2*sigma)),
       "first scaled row")
    eq(sigma*(Y**2+Z2)/X**2+2*B-4*Y, field[1].subs(A, X**2/(2*sigma)),
       "second scaled row")
    eq(sigma*(3*A)/X/2-X*R(3,4), R(3,2)*sigma*(A-X**2/(2*sigma))/X,
       "square-root coefficient")
    print("Scaled system, equilibrium, characteristic polynomial and mechanical energy identities passed.")


def weighted_test():
    s = sy.Symbol('s', positive=True)
    def value(phi, l, h):
        # Direct sign as obtained before integration by parts, using
        # 2 sigma Y_*/X_* = 3 X_* and dividing through by X_*.
        area = -3*sy.sqrt(s)*phi*sy.diff(phi,s)
        cost = s**R(3,2)*sy.diff(phi,s)**2
        return sy.integrate(area-cost, (s,l,h))
    eq(value(1-s, 0, 1), R(2,5), "uncut weighted integral")
    # An explicit cutoff with both endpoints zero, no singular controls.
    delta = R(1,4096)
    f1, f2 = (1-s)*(s-delta)/delta, 1-s
    exact = sy.simplify(value(f1, delta, 2*delta)+value(f2, 2*delta, 1))
    if not (exact > R(1,4)):
        raise AssertionError(("insufficient margin", exact))
    print("Positive weighted switching test at cutoff 1/4096, exact value", exact, "> 1/4.")


if __name__ == "__main__":
    projections_and_area()
    angular_and_tensor()
    scaled_system()
    weighted_test()

