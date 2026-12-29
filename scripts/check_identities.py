#!/usr/bin/env python3
"""Exact cross-checks of selected formulas in the manuscript. No numerical tolerances."""
from random import Random
from pathlib import Path
import re
import sympy as sy

R = sy.Rational
M = sy.Matrix


def equals(a, b, test):
    residual = a-b
    if not isinstance(residual, sy.MatrixBase):
        residual = [residual]
    for i, entry in enumerate(residual):
        if sy.simplify(entry) != 0:
            raise AssertionError((test, i, entry))


def scalar(y):
    return y[0, 0]


def audit_chord():
    # Read the coordinates actually drawn in the TeX source.
    text = Path("manuscript/chord.tex").read_text()
    def points(fragment):
        line, = (line for line in text.splitlines() if fragment in line)
        return [M([R(x), R(y)]) for x, y in re.findall(r"\(([-\d.]+),([-\d.]+)\)", line)]
    low, high = points("line width=1.7pt")
    u, = points("fill=white")
    w, = points("1.5pt")
    equals(w, (low+high)/2, "drawn chord midpoint")
    equals(w, M([R(3,5), 0]), "drawn location w")
    equals(u, M([R(7,25), R(24,25)]), "drawn sample u")
    equals(u.dot(u), 1, "sample on sphere")
    if not u[1] > high[1]:
        raise AssertionError("sample height")
    for v, prefix in [(low, "(.08,-"), (high, "(.08,1")]:
        a, b = points(prefix)
        equals(v.dot(v), 1, "endpoint on circle")
        equals(v.dot(a), 1, "start of support line")
        equals(v.dot(b), 1, "end of support line")
        if not (a[0] < v[0] < b[0]):
            raise AssertionError("support segment")
    print("Figure 1. The chord, sample and both drawn supporting lines passed exact rational tests.")


def audit_energy():
    # Check the symbolic residual after all leading terms cancel.
    y, b, c, nu, s, db, dc, eP, es, ey = sy.symbols("y b c nu s db dc e_P e_s e_y")
    ell = -b/c
    dell = sy.diff(ell, b)*db+sy.diff(ell, c)*dc
    dE = (y*nu+eP) - dell*s - ell*(y+es) - y*(b+c*nu+ey)/c + dc*y**2/(2*c**2)
    equals(dE, eP - dell*s - ell*es - y*ey/c + dc*y**2/(2*c**2), "energy residual")
    print("Energy residual, including the variable-coefficient terms, vanishes exactly.")


def audit_rotation():
    # Sample algebraic identities with rotating kernels, with nonzero transverse
    # velocity, exact unit maximizing controls, and nonconstant coefficients.
    rng = Random(178135)
    def arbitrary(r, c):
        return M(r, c, lambda i, j: rng.randint(-7, 7))
    def reflect(k):
        v = arbitrary(k, 1)
        return sy.eye(k) - 2*v*v.T/(v.dot(v))
    count = 0
    for k in (3, 5, 7, 9):
        for index in range(10):
            Q = reflect(k)
            e = Q[:, -1]
            blocks = [M([[0, j+2], [-j-2, 0]]) for j in range((k-1)//2)]
            H = Q*sy.diag(*blocks, 0)*Q.T
            Hp = (H + e*e.T).inv()-e*e.T
            equals(Hp*H, sy.eye(k)-e*e.T, "inverse on normal space")
            equals(H*e, sy.zeros(k, 1), "kernel")
            u = reflect(k)[:, 0]
            r = R(1, index+4)
            h = r*u
            alpha = R(index-4, 17)
            w, rho = R(3, 5)*Q[:, 0], R(4, 5)
            a = H*w+alpha*e
            dh = a-H*u
            nu = e.dot(u)
            equals(u, w+nu*e-Hp*dh, "projection sign")
            # w, e, H rotate together plus a free change within e-perp for w.
            A = arbitrary(k, k)
            A = A-A.T
            de = A*e
            dH = A*H-H*A
            dw = A*w+Q[:, 1]/3
            dHp = A*Hp-Hp*A
            g, dg = arbitrary(1, k), arbitrary(1, k)
            g0 = R(index-2, 13)
            b = g0+scalar(g*w)
            c = scalar(g*e)
            dalpha = g0+scalar(g*u)
            da = dH*w+H*dw+dalpha*e+alpha*de
            equals(dalpha, de.dot(a)+e.dot(da), "kernel derivative")
            y = alpha+scalar(g*Hp*h)
            dy = dalpha+scalar((dg*Hp+g*dHp)*h+g*Hp*dh)
            equals(dy, b+c*nu+scalar((dg*Hp+g*dHp)*h), "corrected derivative")
            equals(de.dot(h)+e.dot(dh), y + de.dot(h)-scalar(g*Hp*h), "s derivative")
            equals(u.dot(dh)-w.dot(dh)-dw.dot(h), alpha*nu-dw.dot(h), "support derivative")
            for sign in (-1, 1):
                endpoint = w+sign*rho*e
                equals(endpoint.dot(endpoint), 1, "unit endpoint")
                # Slack in the key inequality is the support deficit divided by rho.
                lhs = w.dot(Hp*dh)/rho - (sign*nu-rho)
                equals(lhs, (1-endpoint.dot(u))/rho, "support inequality identity")
                if lhs < 0:
                    raise AssertionError("negative support deficit")
            count += 1
    print(f"Projection, correction and both signed support identities passed for {count} rational samples.")


def audit_variation():
    # In the stationary/degenerate cases the corrected alpha includes the
    # first variation of the kernel. Differentiate an exact family at zero.
    t = sy.Symbol("t", real=True)
    I = sy.eye(3)
    J = M([[0, 2, 1], [-2, 0, -1], [-1, 1, 0]])
    Q = (I-t*J)*(I+t*J).inv()
    e = Q[:, 2]
    w = Q[:, 0]*(1+3*t)+Q[:, 1]*t
    H = Q*M([[0, 2+t, 0], [-2-t, 0, 0], [0, 0, 0]])*Q.T
    a = H*w+7*t*e
    H0, e0, w0 = [x.subs(t, 0) for x in (H, e, w)]
    Hp = (H0+e0*e0.T).inv()-e0*e0.T
    delta = a.diff(t).subs(t, 0)-H.diff(t).subs(t, 0)*w0
    equals(sy.diff(e.dot(a), t).subs(t, 0), e0.dot(delta), "variation alpha")
    equals(sy.diff(w.dot(w)/2, t).subs(t, 0), w0.dot(Hp*delta), "variation norm")
    print("First variations at the unit-length stratum passed in a moving-kernel family.")


def audit_example(m):
    # Direct bracket and adjoint computation from the vector fields in the example.
    # Choose a rational transverse offset with several nonzero entries.
    k = 2*m+1
    x, y, z = sy.symbols("x y z")
    xi = M(sy.symbols(f"u0:{2*m}"))
    coords = M([x, y, *xi, z])
    basis = sy.eye(len(coords))
    psi = sy.Function('psi')(x)
    g, v = sy.symbols('g v', real=True)
    omega = M([R(9,25), R(12,25)]+[0]*(2*m-2))
    rho = R(4, 5)
    equals(omega.dot(omega)+rho**2, 1, "offset")
    Om = sy.diag(*[M([[0,i+1],[-i-1,0]]) for i in range(m)])
    Y = y+omega.dot(xi)/rho**2
    V = -Y**2/2+psi*Y
    trans = basis[:, 2:-1]+basis[:, -1]*(xi.T*Om)/2
    f0 = basis[:, 0]-trans*omega+basis[:, -1]*V
    C = trans.row_join(basis[:, 1]/rho)
    on_path = dict.fromkeys(xi, 0)
    P = M([1-V.subs(on_path)-g, g, *(omega*g/rho**2), 1])
    U = M([*omega, rho*v])
    F = f0+C*U
    equals(F.subs(on_path), M([1, v]+[0]*(k-1)+[V.subs(on_path)]), "state")
    equals(C.T.subs(on_path)*P, (g/rho**2)*M([*omega, rho]), "switching")
    adj = -F.jacobian(coords).T.subs(on_path)*P
    gp = y-psi
    path_derivative = P.diff(x)+v*P.diff(y)+gp*P.diff(g)
    # The only remaining term before imposing g'(v-1)=0 is the first one.
    equals(path_derivative-adj, gp*(v-1)*basis[:, 0], "adjoint")
    def bracket(X, Z):
        return (Z.jacobian(coords)*X-X.jacobian(coords)*Z)
    def pairing(X, Z):
        return P.dot(bracket(X, Z).subs(on_path))
    H = M(k, k, lambda i,j: pairing(C[:, i], C[:, j]))
    equals(H, sy.diag(Om, 0), "Goh matrix")
    a = M([pairing(f0, C[:, j]) for j in range(k)])
    equals(a.subs(y, psi), H*M([*omega, 0]), "compatibility on accumulation set")
    # Differentiate alpha on the whole space before restricting to the path.
    alpha = bracket(f0, C[:, -1])[-1]  # p_z=1, all remaining components vanish
    equals(bracket(f0, C[:, -1]), basis[:, -1]*(Y-psi)/rho, "kernel bracket")
    b0 = scalar(M([alpha]).jacobian(coords)*(f0+trans*omega))
    c0 = scalar(M([alpha]).jacobian(coords)*C[:, -1])
    equals(b0.subs(on_path).subs(psi.diff(x), 1), -1/rho, "endpoint b")
    equals(c0, 1/rho**2, "endpoint c")
    equals(P.dot(F.subs(on_path)), 1+g*(v-1), "maximized level")
    print(f"Extremal construction at k={k}: state, adjoint, Lie brackets, endpoint signs and Hamiltonian passed.")


def audit_profile():
    u = sy.Symbol("s")
    tau = (u-R(1,3))**2*(u-R(2,3))**2
    t2 = tau.diff(u, 2)
    equals(t2, 12*(u-R(1, 2))**2-R(1, 9), "profile curvature")
    for endpoint in [R(1,3), R(2,3)]:
        for i, expected in enumerate([0, 0, R(2,9)]):
            equals(tau.diff(u, i).subs(u, endpoint), expected, "profile jump")
    print("The profile has the asserted second derivative and jumps.")


def audit_pulses():
    # Unit-length slots. Rows of the second iterated integral are the
    # differentiated field, columns the earlier field in Dg_i g_j.
    e, f = sy.eye(2).col(0), sy.eye(2).col(1)
    for a, b, sign in [(e, f, 1), (f, e, -1)]:
        path = [a, b, -a, -b, -a, -b, a, b]
        avg, moment = sy.zeros(2, 1), sy.zeros(2, 1)
        second = sy.zeros(2, 2)
        for j, direction in enumerate(path):
            moment += (j + R(1, 2))*direction
            second += direction*(avg + direction/2).T
            avg += direction
        equals(avg, sy.zeros(2, 1), "pulse mean")
        equals(moment, sy.zeros(2, 1), "pulse first moment")
        equals(second, 2*sign*(f*e.T - e*f.T), "commutator sign and magnitude")
    print("Eight-pulse moments, ordered integrals and both bracket signs passed.")


if __name__ == "__main__":
    print("SymPy", sy.__version__)
    audit_chord()
    audit_energy()
    audit_rotation()
    audit_variation()
    audit_profile()
    audit_pulses()
    for pairs in (1, 2, 3):
        audit_example(pairs)
