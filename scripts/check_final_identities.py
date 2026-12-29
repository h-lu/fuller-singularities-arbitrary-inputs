"""Exact local algebra for the comparison, p. 23 notation and the reader table."""
import sympy as s


def equal(a, b):
    if s.simplify(a-b) != (s.zeros(*a.shape) if isinstance(a, s.MatrixBase) else 0):
        raise ArithmeticError((a, b))


# Lemma 7.2. A finite two-slot check of the linear algebra, no ODE claim.
# State dimension 4, three inputs. The last covector component pairs with h.
I = s.eye(3)
w, e, z = I.columnspace()
X, Y, Z, p = s.eye(4).columnspace()
u, v = w, (3*w+4*e)/5
P, Q = I-u*u.T, I-v*v.T
g = Y*e.T + Z*z.T + p*u.T
f = X*(-4*w+3*e).T/5 + Z*z.T + 2*p*v.T
equal(g.T*p, u)
equal(f.T*p, 2*v)
tangent = (g*P).row_join(f*Q)
equal(tangent.T*p, s.zeros(6, 1))
equal(tangent.rank(), 3)
equal(g.row_join(f).rank(), 4)
equal(p.dot(g*u + f*v), 3)
# Two independent covectors have collinear switching values at the first slot.
pt = X+2*p
sigma = (g.T*pt).dot(g.T*p)/(g.T*p).dot(g.T*p)
zeta = pt-sigma*p
equal(zeta, X)
equal(g.T*zeta, s.zeros(3, 1))
# Each column prescribes one independent variation of df_i W in direction X.
equal((P*(zeta.dot(X)*I)).rank(), 2)
print("Lemma 7.2 example, two slots. Tangent rank 3, unrestricted rank 4, radial pairing 3.")
print("Page 23 independent adjoints. Collinear switching vectors, nonzero difference covector, projected rank 2.")

# Lemma 7.3, last tensor identity on the nondegenerate plane.
a, d, c = s.symbols("sigma d c", positive=True)
H = a*(e*w.T-w*e.T)
nu = (3*w+4*e)/5
T = (c**2-1)*nu*nu.T
equal((H*T+T*H.T)*nu, (c**2-1)*H*nu)
equal((H*nu).dot(H*nu), a**2)
print("Lemma 7.3. Rank-two tensor applied to a unit vector gives (c^2-1) H nu.")

# Lemma 9.2. Substitute only the leading terms in (9.10).
x,y = s.symbols("u_x u_y", real=True)
D, A = 1-x, 1-x**2
equal(D*a*D - y*a*y + x*y*a*y, a*D*(D-y**2))
equal(2*D, D**2+A)
equal(2*A-D*y**2, (1+x)*y**2 + 2*(A-y**2))
# (9.12) in the leading plane, recording y and x/d, respectively.
U = x*w+y*e+s.Symbol("u_z")*z
B = I-U*U.T
equal(s.Matrix.vstack(e.T,w.T/d) * B * s.Matrix.hstack(e,w/d),
      s.Matrix([[1-y**2, -x*y/d],[-x*y/d, A/d**2]]))
# Normalized limiting slot integrals in original x,y coordinates. Check
# arbitrary weights, cross terms, and orientation before dividing by d.
alpha,beta = s.symbols("alpha beta", real=True)
block = [e,d*w,-e,-d*w]
equal(sum(block,s.zeros(3,1)),s.zeros(3,1))
slots = [t*q for t in (alpha,beta) for q in block]
area = sum(q.dot(H*r) for i,q in enumerate(slots) for r in slots[i+1:])
equal(area/d, 2*a*(alpha**2+beta**2))
print("Lemma 9.2. Mixed derivative, both mass identities and scaled projection entries agree.")
print("Two normalized limiting blocks give +2 sigma (alpha^2 + beta^2) after division by d.")

# Lemma 10.3. Initial transverse estimate and the limiting density.
r,h,t,L,sigma0,by = s.symbols("r h_x t L sigma_0 B_y", real=True)
equal(2*r*(r-h) - (r**2-h**2), (r-h)**2)
equal((s.Rational(3,2)+s.Rational(5,2))/2, 2)
equal(s.Rational(1,2)+s.Rational(3,2), 2)
q = s.Symbol("q", real=True)
cumulative = -s.integrate(t*by, (t,0,L*q))/(sigma0*L**2)
equal(cumulative.diff(q), -by*q/sigma0)
print("Lemma 10.3. Transverse exponent 2. The negative B_y branch gives density -B_y s / sigma_*.")
print("Algebra and finite examples only. The kernel, estimates and limits require the analytical arguments.")
