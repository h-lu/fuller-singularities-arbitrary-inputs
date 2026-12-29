# Three tests on shrinking minimizing intervals

This guide supplements [Figure 2](manuscript/Fuller.pdf#page=40).
The assumptions of each linked lemma apply. In particular $k\ge2$, the tuple
is fixed in the open dense set used in the relevant section, and the lifts are
maximizing lifts of time minimizers. Only Lemma 10.3 below gives a second-jet
conclusion.

Write $L\to0$ for interval length, $r=\lVert h\rVert$ and $s=t/L$.
In the last two rows use the orthogonal splitting $(w,e,\{w,e\}^{\perp})$
from §9, fixed on each interval, with components $x,y,z$.
Write $D=1-u_x$. For this table put $J_L=\int_0^L D\,dt$ and
$E(t)=\lvert h_y(t)\rvert+\lVert h_z(t)\rVert$.
The skew matrix $H_0=H(0)+O(L)$ has $H_0w=\sigma e$,
$H_0 e=-\sigma w$ and complementary block $S$.

| Test | Required errors and data | Conclusion |
|---|---|---|
| [Lemma 7.3, pp. 24–26](manuscript/Fuller.pdf#page=24) | Initial lifts converge in a chart with $p_*\ne0$. Either $r=o(L)$ at both ends, or $r=o(L)$ at one end and $a_*\in H_*\overline{\mathbb B}^k$. | The first jet lies in $\mathcal R$ (§9.5). Either $H_*=a_*=0$ or (7.5) holds and the rescaled controls converge in $L^2(0,1)$ to the unit vector $H_*^\dagger a_*$. |
| [Lemma 9.2, pp. 31–32](manuscript/Fuller.pdf#page=31) | Compact chart and normalization as in Lemma 8.1. Take $d>0$, $d\to0$, $L=o(d)$, $0<c\le\sigma\le C$, $\lVert S\rVert=o(d)$. Uniformly $r=o(Ld)$, $h_y=o(Ld^2)$, with the three a.e. derivative estimates (9.10) below. | $D\,ds/d^2$ cannot converge weakly to an atomless measure positive on every nontrivial interval. |
| [Lemma 10.3, pp. 36–37](manuscript/Fuller.pdf#page=36) | Initial lifts converge in a compact chart with $p_*\ne0$. Both axes converge and $\sigma\to\sigma_*>0$. Assume $\lVert S\rVert=o(\sqrt L)$, $\lVert a(0)-H(0)w\rVert=o(L)$, $r(0)=o(L^{3/2})$, $(r-h_x)(0)=o(L^{5/2})$ and $E(L)=o(L^2+J_L)$. | The limiting second jet lies in $\mathcal T_+$. In this rank-two case (9.13) gives $B\in\mathbb R w_*$, with $B$ defined in §9. |

In (9.10) the required derivative estimates are

$$
 \dot h_x=\sigma u_y+O(d^2),\qquad
 \dot h_y=\sigma D+O(d^2),\qquad
 \dot r=\sigma u_y+O(d^2).
$$

**Why the powers differ in Lemma 10.3.** At the initial time,
$h_y^2+\lVert h_z\rVert^2=(r+h_x)(r-h_x)\le 2r(r-h_x)=o(L^4)$,
so $E(0)=o(L^2)$. The terminal hypothesis still allows $J_L$.
Integrating $\dot h_y=\sigma D+O(L)$ and absorbing $o(J_L)$ gives
$J_L=O(L^2)$ and then $E(L)=o(L^2)$. In the branch $B_y<0$, the
tilted gap estimate on p. 37 gives the uniform errors in (9.10) for
$d=\sqrt L$. The resulting limit $(-B_y/\sigma_*)s\,ds$ is excluded
by Lemma 9.2.
