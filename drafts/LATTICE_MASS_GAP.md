# A mass bound for the Wilson lattice theory

Work on the four-dimensional unit lattice with the [Wilson law](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89)
$$
 \mu(dU)=Z^{-1}e^{\beta S(U)}\prod_e dU_e,\qquad
 S(U)=\sum_p s_p(U),\quad s_p(U)=\operatorname{Re}\operatorname{tr} U(\partial p),\quad \beta=g_0^{-2}.
$$
Haar measure and the trace are normalised. Count each unoriented edge and elementary plaquette once. Use periodic boxes with each side at least five and let all periods tend to infinity. Write $\rho$ for the Ricci constant in the metric $-\operatorname{tr}(XY)$ on the Lie algebra of the compact connected simple group $G$. Thus $4\rho$ is the adjoint Casimir, by the [Killing form identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L980).

On the gauge-invariant reflection space of any such subsequential limit, the time transfer operator has a simple vacuum eigenvalue and a mass gap in each of the following ranges.
$$
\begin{array}{ll}
 0<\beta<3\rho/32 & \text{any such } G,\\
 0<\beta<3N^2/64 & SU(N)\text{ in its defining representation},\\
 0<\beta\le 7/20 & SU(2)\text{ in its defining representation}.
\end{array}
$$
For comparison, [Shen, Zhu and Zhu, (1.2)–(1.3)](https://arxiv.org/pdf/2204.12737#page=4) use $N\beta_{\rm SZZ}\operatorname{Re}\operatorname{Tr}$, so their $SU(N)$ assumption in four dimensions is $\beta=N^2\beta_{\rm SZZ}<N^2/48$. The general bound follows from the signed plaquette sum (4d) below. The two-link bound for $SU(2)$ uses (4). These bounds concern the physical time transfer operator at fixed lattice spacing.

## An integrated estimate

Let $L=\Delta+\beta\nabla S\cdot\nabla$ on the product group. Use real smooth gauge-invariant functions $f$. Write $v_e=\nabla_e f$ and $H_{ij}=\nabla_j v_i$. The site gauges act by left and right translations on each edge, hence by isometries. The gradients and Hessians transform by their differentials, so all the squared norms and contracted quadratic forms below are gauge invariant. Use $\|\cdot\|_2$ for the integrated norm under $\mu$.

Suppose $\ell>0$ is a common Poincaré gap of the one-link laws given the other links, meaning $\ell\operatorname{Var} a\le\int|\nabla a|^2$ under each conditional law, with the integral against that same law. One may take $\ell=\rho-6\beta$ when positive. Indeed with $\mu_i$ the conditional law and $L_i$ its generator the integrated Bochner identity gives
$$
 \int (L_i f)^2\,d\mu_i
 =\int\!\left(|\nabla_i^2 f|^2+\rho|v_i|^2-\beta\nabla_i^2 S(v_i,v_i)\right)d\mu_i .
$$
The six incident plaquettes have one-link Hessian norm at most one each. Indeed along a link geodesic the second derivative of one trace has modulus at most $\operatorname{tr}(X^*X)$ by unitarity. Each mixed block also has operator norm at most one by trace Cauchy–Schwarz. Throughout, a lower bound on $\int (Lf)^2$ by a constant times $\int|\nabla f|^2$ gives the same Poincaré gap by testing eigenfunctions on the compact manifold.

For positive numbers $w_e$ define
$$
 E_w=\sum_e w_e^2\|v_e\|_2^2,\qquad
 J_w=\sum_{i\ne j} w_i^2\|H_{ij}\|_2^2 .
$$
In edge sums below write $i,j$ for distinct edges. Along $\partial_t f=Lf$, differentiation and integration by parts give
$$
 -\tfrac12\dot E_w
 =\sum_i w_i^2\|L_i f\|_2^2+J_w
 -\beta\sum_p\sum_{i\ne j\in p}w_i^2
       \int \nabla^2_{ij}s_p(v_i,v_j)\,d\mu ,
\tag{1}
$$
where $L_i$ denotes the summand of $L$ differentiating link $i$. Indeed the diagonal term is the one-link identity $\int\nabla_i f\cdot\nabla_i L_i f=-\int(L_i f)^2$. For $i\ne j$, commuting $\nabla_i$ through $L_j$ leaves just the mixed Hessian of the drift. Applying the one-link spectral inequality at fixed exterior links and integrating gives a first term of at least $\ell E_w$.

For fixed $i=xy$, let $A_i$ consist of the fourteen other links incident to $x$ or $y$. We claim
$$
 J_w\ge s E_w,\qquad s=\max(2\rho/7,\ell-6\beta).
\tag{2}
$$
Condition on the complement of $A_i$, including $U_i$. A gauge transformation $g$ at $x$ and $U_i^{-1}gU_i$ at $y$ keeps that complement fixed. It preserves the conditional law and conjugates $v_i U_i^{-1}$ by $g$, so the conditional mean vanishes. Infinitesimally, orthonormal generators give orthogonal directions of squared length fourteen on $A_i$. Summing the squares of the derivatives in these directions gives $4\rho |v_i|^2$ by the adjoint Casimir. This proves the first bound pointwise.

Each plaquette meeting $A_i$ contains two of its links. If it contains $i$, the other two links at its endpoints belong to $A_i$. Otherwise the two links at the incident vertex do. Apply (1) with unit weights to the conditional generator on these fourteen links, now on arbitrary scalar functions. With constant weights the left side at time zero is the squared $L^2$ norm of the conditional generator applied to the test function. Each link has only six mixed contributions, so $2ab\le a^2+b^2$ gives the gap $\ell-6\beta$ when positive. Apply this Poincaré inequality componentwise to $v_i$ in its fixed tangent space and sum over $i$ to obtain (2).

## The mixed derivatives

For each plaquette and unordered pair $i,j$ on it write $M$ for its mixed Hessian as a map from the tangent space at $j$ to that at $i$. Put
$$
 T=\begin{pmatrix}0&M\\M^*&0\end{pmatrix},\qquad v=(w_i v_i,w_j v_j).
$$
Freeze every link except either one or both of the remaining two links of that plaquette. Let $P$ be conditional expectation over the unfrozen links. Assume $\|PTP\|\le a\le1$ on their conditional $L^2$ space and let $\lambda>0$ be a common conditional Poincaré gap. For one link take $\lambda=\ell$ and average the estimates for the two choices. For two links take $\lambda=\ell-\beta$ when positive, by (1) since they share just one plaquette. Write $k=1,2$ for the number integrated.

For $D\ge0$ we have
$$
 T\le c I+D(1-P),\qquad
 c=c(D,a)=\frac{\sqrt{D^2+4Da+4}-D}{2}.
\tag{3}
$$
Indeed $T$ is a self-adjoint contraction. For $D>0$ put $b=c+D>1$. The secant bound for $1/(b-x)$ on $[-1,1]$ gives
$$
 D P(b-T)^{-1}P\le D\frac{b+a}{b^2-1}P=P,
$$
using $c^2+Dc=1+Da$. This is equivalent to $DP\le b-T$ by taking the norm of $\sqrt D P(b-T)^{-1/2}$. The case $D=0$ is immediate.

Apply (3) and bound the squared norm of $(1-P)v$ by the conditional Dirichlet form divided by $\lambda$. In the sum over unordered pairs, each edge occurs eighteen times. For each $i$ and other edge $g$ of a plaquette there are two possible partners $j\ne i,g$. Thus each $w_i^2\|H_{ig}\|_2^2$ occurs at most $k$ times, counting the average when $k=1$. With $0\le u\le1$ set
$$
 D=\frac{u\lambda}{k\beta},\qquad
 \gamma=\ell+(1-u)s-18\beta c(D,a).
\tag{4}
$$
Summing (3) gives
$$
 \beta\sum_p\sum_{i\ne j\in p}w_iw_j
       \int \nabla^2_{ij}s_p(v_i,v_j)\,d\mu
 \le 18\beta c E_w+\frac{k\beta D}{\lambda}J_w
 =18\beta c E_w+uJ_w.
$$
With $u=0$ this needs no conditional estimate. Then $\ell=\rho-6\beta$ and $s\ge\ell-6\beta$ give $\gamma\ge2\rho-36\beta$.

## From (4) to a mass

Suppose $\gamma>0$. Take $f=e^{tL}F$ for a smooth invariant $F$ supported on finitely many links. Gauge invariance is preserved by the heat flow. With $t_i$ the time of the midpoint of edge $i$, take $w_i=\exp(\alpha\,\operatorname{dist}(t_i,A))$ where $A$ contains the midpoint times of the support and distance is periodic. In (1), adding the two orders of a pair replaces $w_iw_j$ by $w_iw_j\cosh(\log(w_i/w_j))$. The extra cost is at most $3\beta(\cosh\alpha-1) E_w$. Indeed for a spatial edge the nonzero time offsets are two of length one and four of length $1/2$. For a time edge there are twelve of length $1/2$. Applying $2ab\le a^2+b^2$ and $\cosh(\alpha/2)-1\le(\cosh\alpha-1)/4$ in (1)–(4) gives
$$
 E_w(t)^{1/2}\le e^{-\gamma_\alpha t}\|\nabla F\|_2,\qquad
 \gamma_\alpha=\gamma-3\beta(\cosh\alpha-1).
$$
For $\gamma_\alpha>0$ and a second smooth invariant test function $B$ supported at time distance at least $R$ from $A$, integrate $-\partial_t\int(e^{tL}F)B\,d\mu$ from zero to infinity. The finite product is connected and the density is positive, so the heat flow converges to the mean. We obtain
$$
 |\operatorname{Cov}_\mu(F,B)|\le
 \gamma_\alpha^{-1}e^{-\alpha R}\|\nabla F\|_2\|\nabla B\|_2 .
\tag{5}
$$
The real and imaginary parts give the same exponent for complex test functions. The right side can be bounded using the supremum of each gradient, uniformly in the volume.

Take any local weak limit along periodic boxes. Reflection positivity at site and link cuts follows from the [half-action identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4325) and [positive Wilson convolution](INFINITE_VOLUME.tex#L3502). At a site cut the two halves are conjugate given the face links. At a cut between layers the crossing links can be set to identity by a gauge change on one half and each crossing plaquette then gives the positive convolution kernel. On a periodic box the second cut is of one of these two types. Both inequalities therefore pass to the limit. With $\Theta$ the site reflection and conjugation, complete the positive-time test functions for $\langle[F],[B]\rangle=\mathbb E[(\Theta F)B]$ modulo its null space. The one-step time translation $\mathcal T$ is a positive contraction. Indeed link reflection gives positivity, and site reflection gives symmetry and log convexity of the norms of successive translates, which are bounded by the supremum of the test function. This also gives descent through null vectors by Cauchy–Schwarz. For a centred positive-time test function $F$ use (5) on its reflected conjugate and its $n$-step translate. Thus
$$
 0\le\langle[F],\mathcal T^n[F]\rangle\le C_{F,\alpha}e^{-\alpha n}.
$$
The spectral measure of $[F]$ is supported in $[0,e^{-\alpha}]$. Smooth invariant cylinder functions are dense in the gauge-invariant space by smooth approximation and gauge averaging. Their centred vectors span a dense subspace orthogonal to the vacuum. Write $\Omega=[1]$. Letting $\alpha$ increase to the endpoint gives the mass in lattice units
$$
 m_{\rm lat}=-\log\|\mathcal T|_{\Omega^\perp}\|\ge\operatorname{arcosh}(1+\gamma/(3\beta)).
\tag{6}
$$

## The sum around a plaquette

Here we keep all four variations in the same trace. Write
$$
 D_0=\sum_i\big(\|H_{ii}\|_2^2+\rho\|v_i\|_2^2\big),\qquad J=J_1,\qquad \mathcal E=E_1 .
$$
There is an improvement on (2) for unit weights,
$$
 J\ge \frac{2}{7}(D_0-\rho\mathcal E)+\frac{\rho}{2}\mathcal E .
 \tag{4a}
$$
At a site identify the eight incident tangent spaces with the Lie algebra by the infinitesimal gauge actions there. Let $B_{ij}$ be the blocks of the Hessian of $f$ in these frames. For each incident $i$, summing over the other seven links at this site, invariance gives
$$
 \sum_{j\ne i}B_{ij}=-B_{ii}+K_i ,
$$
where $K_i Z$ is the covariant derivative in direction $v_i$ of the Killing field for $Z$ on link $i$. Indeed the gradient transforms by the differential of the gauge action. For a bi-invariant metric this derivative in the chosen frame is, up to sign, half the bracket with the framed gradient. Thus $K_i$ is skew-adjoint and $|K_i|_{\rm HS}^2=\rho|v_i|^2$ by the adjoint Casimir. The sum of the squared norms of the symmetric parts of the seven blocks is at least $|B_{ii}|_{\rm HS}^2/7$. Their skew parts $S_{ij}$ satisfy $S_{ji}=-S_{ij}$ since $B_{ji}=B_{ij}^*$. Hence
$$
 \sum_i |K_i|_{\rm HS}^2
 =\sum_{i<j}\langle S_{ij},K_i-K_j\rangle,\qquad
 \sum_{i<j}|K_i-K_j|_{\rm HS}^2\le8\sum_i|K_i|_{\rm HS}^2 .
$$
Cauchy–Schwarz gives $\sum_{i\ne j}|S_{ij}|_{\rm HS}^2\ge\sum_i|K_i|_{\rm HS}^2/4$. Summing over sites counts each diagonal twice and each incident ordered pair once. This proves (4a).

On a plaquette with ordered product $U$ use the link geodesics in directions $v_i$. Inverting any reversed link still gives a geodesic. Moving the four exponentials to the left gives $(\prod_{i=1}^4 e^{t_i X_i})U$, with $|X_i|=|v_i|$. Write $h_{ij}=\nabla^2_{ij}s_p(v_i,v_j)$ and let $h_d,h_a,h_o$ denote the sums on the diagonal, adjacent pairs and opposite pairs, counting both orders. For $i\le j$ we have $h_{ij}=\operatorname{Re}\operatorname{tr}(X_iX_jU)$.

On four-tuples of matrices with the real trace inner product let
$$
 T X=(X_2,X_3,X_4,UX_1U^{-1}),\qquad R_U X=XU,\qquad
 B=\tfrac12(T+T^*),\qquad C=-\tfrac12(R_U T^2+(R_U T^2)^*).
$$
The two orthogonal maps commute, so $B,C$ are commuting self-adjoint contractions. We have
$$
 h_d=\langle X,C(2B^2-1)X\rangle,\qquad
 h_a=\langle X,2CBX\rangle,\qquad
 h_o=\langle X,CX\rangle .
 \tag{4b}
$$
Indeed $-\langle X,R_U T^j X\rangle$ for $j=0,1,2,3,4$ gives respectively $h_d,h_a/2,h_o,h_a/2,h_d$. For terms crossing the initial vertex the factor $UX_iU^{-1}U=UX_i$ puts the two variations back in cyclic order.

At a vertex let $a_{\mu,\pm}$ be the outgoing variations in the site frames above. Each consecutive pair in $\langle X,BX\rangle$ gives minus the inner product of the two outgoing variations since one link enters the vertex. Summing all corners at this vertex gives
$$
 \tfrac12\sum_\mu|a_{\mu,+}+a_{\mu,-}|^2-
 \tfrac12\left|\sum_{\mu,\pm} a_{\mu,\pm}\right|^2
 \le\sum_{\mu,\pm}|a_{\mu,\pm}|^2 .
$$
Consequently
$$
 \sum_p\int|X|^2\,d\mu=6\mathcal E,\qquad
 \sum_p\int\langle X,BX\rangle\,d\mu\le2\mathcal E .
 \tag{4c}
$$
The full Hessian in (4b) has operator $2CB(1+B)\le2(1+B)$ by joint spectral calculus. Hence its integrated sum is at most $16\mathcal E$. By (1) at unit weights and (4a),
$$
 \|Lf\|_2^2
 =D_0+J-\beta\sum_p\int(h_d+h_a+h_o)\,d\mu
 \ge (\tfrac32\rho-16\beta)\mathcal E .
 \tag{4d}
$$
This gives a uniform invariant gap for $\beta<3\rho/32$. For the weights in the proof of (5), (4b)–(4c) apply to $w_i v_i$ since the corner bound holds for arbitrary variations. At each vertex the smallest squared weight is at least $e^{-2\alpha}$ times the largest, so the skew part in (4a) gives $J_w\ge e^{-2\alpha}\rho E_w/2$. Thus (5) holds with $\gamma_\alpha=(1+e^{-2\alpha}/2)\rho-16\beta-3\beta(\cosh\alpha-1)$, positive for sufficiently small $\alpha>0$ in this range, and the reflection argument gives $m_{\rm lat}\ge\alpha$. In the defining representation of $SU(N)$ we have $\rho=N^2/2$ in the normalised trace metric.

## Two links for $SU(2)$

In the defining representation the unit quaternions identify the group with the round unit three-sphere in the chosen metric. To prove the uniform bound $\ell=3$, rotate the one-link conditional density to a multiple of $e^{h\cos\theta}$ with $h\ge0$ and polar angle $\theta$. In the first nonconstant spherical harmonic on the angular two-sphere the positive generator is
$$
 A_1=-\partial_\theta^2-(2\cot\theta-h\sin\theta)\partial_\theta
           +2/\sin^2\theta.
$$
Higher angular degrees increase the last potential. For a radial eigenfunction of positive eigenvalue, differentiation gives the same eigenvalue for its derivative under $A_1+h\cos\theta$. In both problems write the radial factor as $\sin\theta\,u$. Subtracting three times its squared norm from the quadratic form gives
$$
 \int_0^\pi (|u'|^2+c h\cos\theta\,u^2)\,w\,d\theta,\qquad
 w=\sin^4\theta\,e^{h\cos\theta},
$$
with $c=1,2$ respectively. Use $(w\sin\theta)'=(5\cos\theta-h\sin^2\theta)w$ to rewrite this as
$$
 \int_0^\pi\left[\left|u'-\frac{ch}{5}\sin\theta\,u\right|^2
   +\frac{c(5-c)}{25}h^2\sin^2\theta\,u^2\right]w\,d\theta\ge0.
$$
The endpoint terms vanish for the smooth eigenfunctions by regularity at the poles. This proves the asserted gap.

Let $m_n(h)$ be the mean of the first coordinate on $S^{n-1}$ tilted by $h$ times that coordinate in the exponent. Write $m=m_4$. The mean vector under parameter $a$ is $b_*(a)=m(|a|)a/|a|$, extended by zero. Its differential has eigenvalues $m'(h)$ and $m(h)/h$, both at most $1/4$. Indeed $m'$ is a variance and integration by parts in the first coordinate gives $m'=1-3m/h-m^2$. Thus $(h^3(hm'-m))'=-2h^4 m m'\le0$ and $m'(0)=1/4$. Also
$$
 m(h)\le M(h)=\frac{h}{4+h^2/(6+h^2/8)}.
$$
To see this, for the normalised generating integral $Z_n$ the density proportional to $(1-x^2)^{(n-3)/2}$ gives $Z_n'=h Z_{n+2}/n$ by integration by parts. Hence $Z_n=Z_{n+2}+h Z'_{n+2}/n$ by the second derivative identity $Z_n-Z_n''=(n-1)Z_{n+2}/n$. This gives $m_n(h)=h/(n+h m_{n+2}(h))$. Apply it three times, using $m_{10}\ge0$.

Given the other links, the two unused links $x,y$ have joint density proportional to
$$
 e^{a\cdot x+b\cdot y+\beta x\cdot R y},\qquad |a|,|b|\le5\beta,
$$
where $R$ is orthogonal. For fixed unit tangent vectors on the two differentiated links the mixed trace is $x\cdot O y$ with another orthogonal $O$, since multiplication by a unit quaternion and inversion on the sphere are orthogonal maps. Condition first on $y$. Replacing $b_*(a+\beta R y)$ by $b_*(a)$ costs at most $\beta/4$. Also $|\mathbb E y|\le m(6\beta)$ by conditioning on $x$. We may therefore take
$$
 a_{\rm pair}=\beta/4+m(5\beta)m(6\beta)
$$
in (3). For $\beta\le7/20$, monotonicity of $m$ and the rational bounds at $7/4,21/10$ give $a_{\rm pair}<33/125$. With $k=2$, $u=1$ and $\lambda=3-\beta$ we obtain $D\ge53/14$ and $c(D,a_{\rm pair})<47/100$. Thus $\gamma\ge3-18(7/20)(47/100)=39/1000>0$.

## Keeping the signs at weak coupling

There is a specific obstruction to pushing (4) alone to large $\beta$. In $SU(N)$ the best uniform one-link gap is at most $N^2-1$. Indeed the six complementary paths can be assigned independently to make their matrix sum zero. Use two triples $1,A,A^2$ with $A$ diagonal, its entries primitive cube roots of unity and their multiplicities differing by zero for even $N$ and three for odd $N$. The conditional law is then Haar. In contrast, with all frozen fields equal to the identity, the conditional law for either choice of $k$ concentrates at the identity by the five remaining plaquettes on each free link. The mixed Hessian there is an isometry up to sign. Thus the best uniform $a$ tends to one and $c(D,a)\ge a$ for every $D$. With $s$ as in (2), (4) is negative for large $\beta$ even with optimal one-link constants. At the identity the actual Hessian of $-S$ is a sum of squared linearised plaquette curls. Estimating its terms separately loses this cancellation.

Instead fix $R\ge2$. Take the links starting in $\{1,\ldots,R\}^4$ in each of the four positive directions. Freeze only the other links and retain all incident plaquettes. For each link $i$ in the box with starting point $x_i$, put
$$
 \phi_i=\phi(x_i),\qquad
 \phi(x)=\prod_{\nu=1}^4\sin\frac{\pi x_\nu}{R+1}
$$
inside the box, zero outside. Set $L_\phi=\sum_i\phi_iL_i$. Define $\Lambda_R(\beta)$ to be the largest common constant in
$$
 \int |L_\phi f|^2\,d\mu_{\rm box}
 \ge \Lambda_R(\beta)\sum_i\phi_i^2\int|\nabla_i f|^2\,d\mu_{\rm box},
\tag{7}
$$
for all frozen boundary fields and smooth test functions invariant under site gauges fixing the exterior. For this definition take only gauges supported at sites all of whose incident links lie in the box. Restricting a global invariant test function then gives an admissible test function.

A sufficient condition for a mass at the given $\beta$ is
$$
 \delta=\Lambda_R(\beta)-\beta(12(1-c_R)+3(1-c_R^2))>0,\qquad
 c_R=\cos\frac{\pi}{R+1}.
\tag{8}
$$
Here is the proof. Apply (7) for every translate, average the conditional laws over the exterior and divide the sum by $\sum_x\phi(x)^2$. Use periods larger than $2R+4$. The terms $\int(L_i f)^2$ have coefficient one. Each cross term $\int(L_i f)(L_j f)$ has coefficient $c_{ij}$, the normalised autocorrelation of $\phi$ at $x_i-x_j$, between zero and one. By the calculation in (1),
$$
 \int(L_i f)(L_j f)\,d\mu
 =\|H_{ij}\|_2^2-\beta\sum_{p\ni i,j}\int\nabla^2_{ij}s_p(v_i,v_j)\,d\mu .
$$
To recover $\|Lf\|_2^2$ we add these terms with coefficients $1-c_{ij}$. Only pairs on a plaquette can cost anything. A unit offset has autocorrelation $c_R$ by the one-dimensional Dirichlet eigenfunction equation. Two unit offsets in distinct axes give $c_R^2$. For a fixed edge and each other axis the six neighbours on the two plaquettes have one zero offset, four single offsets and one double offset. This gives (8) by $2ab\le a^2+b^2$, and hence the global invariant Poincaré gap $\delta$. The cost is at most $9\pi^2\beta/(R+1)^2$.

For completeness the global gap here still gives a transfer mass. At weight one $\|\nabla e^{tL}F\|_2\le e^{-\delta t}\|\nabla F\|_2$ by the global inequality. At weight exponent one, (1) with absolute Hessian estimates gives $E_w(t)^{1/2}\le e^{Ct}\|\nabla F\|_2$ with $C=\beta(24+3(\cosh 1-1))$. For support distance $r$ integrate the weighted estimate up to $r/(C+\delta)$ and the unweighted estimate afterwards. This gives (5) with prefactor $C^{-1}+\delta^{-1}$ and exponent $\delta/(C+\delta)$, which suffices by the same reflection argument.

### A necessary box size in the presence of frozen links

The uniformity over frozen fields in (7) imposes a restriction on $R$ itself. In the defining representation of $SU(N)$, $N\ge3$, for every $\epsilon>0$ there is $C_{N,\epsilon}$ such that
$$
 \Lambda_R(\beta)\le C_{N,\epsilon}
       \exp\!\left[-\left(\frac1{2N}-\epsilon\right)\beta\right]
 \quad(R\ge2,\;\beta\ge1).
\tag{9}
$$
For $SU(2)$ we obtain $\Lambda_R(\beta)\le3$. The examples use only the links at one corner and their incident plaquettes.

First, (7) implies the ordinary Poincaré inequality with constant $\Lambda_R$. For a smooth centred admissible $F$ solve $-L_\phi f=F$ with mean zero. The finite product is compact and connected, every weight on the box is positive and the generator commutes with the interior site gauges. Thus the solution is smooth and admissible. With all integrals taken in the conditional law,
$$
 \|F\|_2^2
 =\sum_i\phi_i\langle\nabla_i f,\nabla_i F\rangle
 \le\Lambda_R^{-1/2}\|F\|_2
       \left(\sum_i\|\nabla_i F\|_2^2\right)^{1/2}.
$$
In particular making the weights at the corner very small does not remove an obstruction there.

Let $z=(1,1,1,1)$ and write $U_i$ for the four positive links leaving $z$. Each $U_i$ occurs in three plaquettes with all other links frozen, one for each negative transverse direction $-e_j$. Write their sum in $S$ as $\operatorname{Re}\operatorname{tr}(A_i^*U_i)$. All twelve complementary transports making up the four sums $A_i$ can be prescribed independently. Keep the incoming links at $z$ and at $z+e_i$ from the corresponding negative sides equal to one and prescribe the distinct frozen links from $z-e_j$ to $z-e_j+e_i$. The other three plaquettes incident to $U_i$ use two outgoing corner links and are invariant under common left translation of all four.

Choose $A_2=A_3=A_4=0$ using the triples described above. Before inserting the term for $A_1$, the marginal of $U_1$ is exactly Haar by common left translation. Its actual density is therefore proportional to $\exp(\beta\operatorname{Re}\operatorname{tr}(A_1^*U_1))$, independently of $R$. Both ends of $U_1$ are boundary sites. For $SU(2)$ take $A_1=0$ also. The real normalised trace around one of the frozen returns is a Haar eigenfunction with eigenvalue three, proving the assertion.

For $N\ge3$ take for $A_1$ the sum of the three diagonal special unitary matrices with two minus signs among the first three entries and all other signs positive. Thus
$$
 A_1=QD,\quad Q=\operatorname{diag}(-1,-1,-1,1,\ldots,1),\quad
 D=\operatorname{diag}(1,1,1,3,\ldots,3).
$$
The polar factor $Q$ transforms at the two endpoints like $U_1$, so $V=Q^*U_1$ transforms by conjugation. It has determinant $-1$. Use the unnormalised trace in
$$
 W=\operatorname{Tr}D-\operatorname{Re}\operatorname{Tr}(DV),
 \qquad y=\operatorname{Im}\operatorname{Tr}V.
$$
The density on this coset is proportional to $e^{-\beta W/N}$. For eigenangles $\theta_j\in[-\pi,\pi]$ their sum is an odd multiple of $\pi$. Since $D\ge I$ and $I-\operatorname{Re} V\ge0$, with the Hermitian real part,
$$
 W\ge\sum_j(1-\cos\theta_j)
 \ge\frac2\pi\sum_j|\theta_j-\sin\theta_j|
 \ge 2-\frac2\pi|y|.
$$
The middle inequality follows on $[0,\pi]$ by differentiation, since $\sin t/(1-\cos t)$ decreases. On the other hand $V=\operatorname{diag}(e^{i\pi/3}I_3,I_{N-3})$ has $W=3/2$. Any fixed neighbourhood small enough that $W\le3/2+\eta$ has positive Haar mass on the coset. Consequently
$$
 \mu_{\rm box}(|y|\le h)
 \le C_{N,\eta}\exp[-\beta(1/2-2h/\pi-\eta)/N].
$$
Take $F$ a smooth odd function of $y$ equal to the sign outside this interval. Complex conjugation preserves the marginal and changes the sign of $y$. Thus $F$ has mean zero, variance at least $1-\mu_{\rm box}(|y|\le h)$ and squared gradient bounded by $C_{N,h}\mathbf1_{|y|\le h}$. Choose $h,\eta$ small enough and apply the ordinary inequality above. This proves (9), enlarging the constant on bounded $\beta$ intervals.

Since $1-c_R\ge2/(R+1)^2$, (8) requires $R+1>\sqrt{8\beta}$ for $SU(2)$. For $N\ge3$ any successful choice of radii for unbounded $\beta$ must satisfy
$$
 \liminf_{\beta\to\infty}\frac{\log(R+1)}{\beta}\ge\frac1{4N}.
\tag{10}
$$
This is a restriction on the original finite-box method. The exterior in this proof is imposed by hand and need not be typical of the infinite-volume state.

### A box with all incident links

There is a way of removing the preceding corner from the mass criterion. Write $V=\{1,\ldots,R\}^4$ and now keep **every link with at least one end in $V$**. Freeze the other links, retain every plaquette meeting the variable links and require invariance under all site transformations in $V$. Every incident plaquette uses at least two variable links, since it passes through a vertex of $V$. In particular all one-link marginals are Haar and a nonconstant function of a single link is inadmissible.

Extend $\phi$ by zero as before and put
$$
 w_{xy}=\frac{\phi(x)+\phi(y)}{\sqrt{2+2c_R}},\qquad L_w=\sum_i w_i L_i .
$$
Let $I$ be the links with both ends in $V$. Let $\lambda_R^\circ$ be the best constant, uniform in the frozen links, in
$$
 \int |L_w f|^2\,d\mu_{\rm box}
 \ge \lambda_R^\circ \sum_{i\in I} w_i^2
       \int|\nabla_i f|^2\,d\mu_{\rm box}.
\tag{11}
$$
A sufficient condition for a positive mass is
$$
 \theta_R\lambda_R^\circ>12\beta(1-c_R),\qquad
 \theta_R=1-\frac{2(1-c_R)}{R+1}.
\tag{12}
$$

Indeed the sum over translates of $w_i^2$ equals $\|\phi\|_{\ell^2}^2$ for every edge. For parallel opposite edges of a plaquette the corresponding normalised cross sum is $c_R$ by separation of the four variables. For adjacent edges take their common endpoint as origin. The four products of endpoint values give normalised sums $1,c_R,c_R,c_R^2$, so the cross sum for $w$ is $(1+c_R)/2$. The two omitted end layers in the sum of squares on the right of (11) have relative weight
$$
 \frac{2\sin^2(\pi/(R+1))}{(2+2c_R)(R+1)/2}=1-\theta_R .
$$
Apply the proof of (8). There are six opposite edges and twelve adjacent edges counted with their plaquettes, giving a global gap of at least $\theta_R\lambda_R^\circ-12\beta(1-c_R)$. This suffices by the same time estimate. The cost on the right of (12) is at most $6\pi^2\beta/(R+1)^2$.

More generally one can restrict $I$ to links with both ends in $\{1+h,\ldots,R-h\}^4$ for an integer $h\ge0$ with $2h+2\le R$. Use the corresponding retained fraction of the sum of squares in place of $\theta_R$. It is the same in every direction. The lost fraction is $O(((h+1)/R)^3)$ by summing squared sines at both ends of each coordinate interval. Thus one can take $h\to\infty$ with $h/R\to0$ while retaining a fraction tending to one.

### Using the ordinary box gap directly

Write $\sigma_R$ for the ordinary Poincaré gap of the box of all incident links, uniform in the frozen fields, restricted to test functions invariant at the vertices in $V$. A positive mass follows if
$$
 \eta_R\sigma_R>12\beta(1-c_R),\qquad
 \eta_R=\frac{2}{1+c_R}
   \frac{\cot^8(\pi/(2(R+1)))}{(R+1)R^3\,((R+1)/2)^4}.
\tag{13}
$$
In particular $\eta_R\to(8/\pi^2)^4$.

For the translate by $z$ let $P_z$ denote conditional expectation given the exterior and $L_z$ the translated weighted generator $L_w$. For each direction put $n_R=(R+1)R^3$, the number of links of that direction, $W_1=\sum_i w_i$ and $W_2=\sum_i w_i^2$ with sums in that direction only. These are independent of the direction. Set $\mathcal E=\sum_i\|\nabla_i f\|_2^2$ on the whole torus. The conditional integral of $L_z f$ is zero. Summing the integration by parts identities before applying Cauchy–Schwarz gives
$$
 W_1\mathcal E=\sum_z\langle-L_z f,f-P_z f\rangle
 \le\left(\sum_z\|L_z f\|_2^2\right)^{1/2}
      \left(\frac{n_R}{\sigma_R}\mathcal E\right)^{1/2}.
$$
The conditional Poincaré inequality gives the second factor since each link occurs in $n_R$ boxes. Squaring and cancelling one energy gives
$$
 W_2^{-1}\sum_z\|L_z f\|_2^2
 \ge \frac{W_1^2}{n_R W_2}\sigma_R\mathcal E.
$$
Here $W_1=2\sum_x\phi(x)/\sqrt{2+2c_R}$ and $W_2=\sum_x\phi(x)^2$. The sine sums give $W_1^2/(n_R W_2)=\eta_R$. The same cross term calculation as in (12) yields the global gap $\eta_R\sigma_R-12\beta(1-c_R)$. The only use of $\sigma_R$ was to bound the sum of the conditional variances. Thus one may instead prove, for some $R$ and $\epsilon>0$ independent of the periods and all smooth invariant $f$,
$$
 \sum_z\|f-P_z f\|_2^2
 \le (1-\epsilon)\frac{n_R\eta_R}{12\beta(1-c_R)}
       \sum_i\|\nabla_i f\|_2^2 .
\tag{14}
$$
This estimate uses the actual torus law throughout.

### A lower bound uniform in the frozen fields

For either box the conditional law has an ordinary Poincaré gap of at least $\lambda_G e^{-C\beta(R+1)^3}$, where $\lambda_G$ is the first positive Haar Laplace eigenvalue. Group the variable links by their starting sites in $\{0,\ldots,R\}^4$. Bisect the set of sites in each coordinate in turn, cutting between consecutive layers. At one split of a rectangle of maximum side $n$, delete just those plaquette terms containing variable links in both children. There are at most $3(n+1)^3$ such terms, since the plaquette must span the cut and use one of the three other axes. The remaining law is a product on the two sets of links, also when the retained terms involve frozen links.

For a product the smaller gap suffices by conditioning on one factor. Reinserting the deleted terms costs at most a factor $e^{6\beta(n+1)^3}$ on the Poincaré constant by comparing the energy and variance with the maximum and minimum density ratios. At a single site there are at most four links and twenty-four terms, so comparison to product Haar costs at most $e^{48\beta}$. Along any branch the maximum side after $4j$ cuts is at most $\lceil(R+1)2^{-j}\rceil$ until the last split. The sum of the log costs on this branch is $O(\beta(R+1)^3)$. Only the maximum over branches enters.

Substituting the comparison bound into (13) gives
$$
 \eta_R\lambda_G e^{-C\beta(R+1)^3}-12\beta(1-c_R)
$$
as a lower bound on the global gap. It is negative at large $\beta$ for every $R$, since $\eta_R\le1$ and $1-c_R\ge2/(R+1)^2$. In particular the failure is no longer due to the small weights at the edge of the box.

## The action on the boundary of a box

We now restrict the exteriors in (14). Fix $0<\delta<1$ and write $d_p=1-s_p$. A patch of side $l$ consists of plaquettes of one orientation whose lower corners fill a translate of $\{1,\ldots,l\}^3\times\{0\}$, allowing permutations of the axes. It is bad if its total defect $D_P=\sum_{p\in P}d_p$ exceeds $\delta l^3$. Using patches of dimension three matters here, since a four-dimensional mean can miss an entire layer of bad plaquettes.

### A local estimate with arbitrary exterior

There is a fixed integer $r=r(\delta)$ such that for a patch of side $r$, given all links except those with both endpoints in a concentric site cube of side $8r$ (rounding its centre to the grid),
$$
 \mathbb P(D_P>\delta r^3/2\mid\text{exterior})\le e^{-c\delta\beta r^3}
 \tag{15}
$$
for all sufficiently large $\beta$, uniformly in the exterior.

Minimise the sum of all defects meeting the internal links, with the exterior held fixed. Its minimum is at most $Cr^3$ by setting the internal links to one. Among concentric site cubes of radii $2r,\ldots,3r$, one has sum of defects of plaquettes lying on its faces at most $Cr^2$, since these boundary plaquette sets are disjoint. We show that its interior can be filled at cost at most
$$
 C r^3/t+C_t r^2
$$
in addition to the terms containing no interior link, for any fixed integer $2\le t<r$.

On each face partition the sites off the intersections into disjoint coordinate boxes of side at most $t$, taking length $t$ except at the final interval. In each box choose a coordinate tree gauge. A remaining edge in the box closes along the tree to a circuit filled by at most $C t^2$ plaquettes there, by commuting coordinate steps. The squared chord distance to identity in this gauge is bounded by $C t^2$ times the sum of the corresponding plaquette defects by telescoping and unitarity. The sum over all such edges costs at most $C_t r^2$ since each face box contains at most $Ct^3$ edges. The other face edges cross the divisions or meet an intersection. There are at most $C(r^3/t+r^2)$ of them and their defects are bounded by two. Use one frame per site, taking identity on the intersections. Set the interior links to one in these frames, then undo the frame changes. All face values are restored. A changed plaquette now costs at most a constant times the sum of the squared chord distances of its face edges in the chosen frames. Bounded incidence proves the filling estimate.

Apply the same shell argument to any configuration of cost at most the minimum plus $\delta r^3/8$, increasing $C$ once. Choose $t$ and then $r$ so the filling costs at most $\delta r^3/4$. The patch lies strictly inside the shell. Replacing its interior shows that its patch cost is at most $3\delta r^3/8$. A fixed product neighbourhood of a minimiser has cost at most the minimum plus $\delta r^3/16$, by the uniform first derivative bounds at fixed $r$. Its Haar mass has a positive lower bound independent of the exterior. Comparing the two integrals gives (15).

### Weighting by the gradient of the test function

Write $B_z$ for the links incident to $z+V$ and $w_{zi}$ for the translated weights in (11). Set $B_R^{\rm cost}=12\beta(1-c_R)$. We only need to consider invariant test functions with $\|Lf\|_2^2\le B_R^{\rm cost}\mathcal E$, since a global gap of this order would suffice. For such a test function (1) at unit weights gives
$$
 J=\sum_{i\ne j}\|H_{ij}\|_2^2
 \le\|Lf\|_2^2+18\beta\mathcal E\le C\beta\mathcal E.
$$

Take $l=mr$ with $m$ a large fixed integer. For an edge $i$ outside the $10r$ neighbourhood in the maximum norm of a patch $P$ of side $l$ we have
$$
 \int_{\{P\ {\rm bad}\}}|v_i|^2\,d\mu
 \le C e^{-c_\delta\beta l^3}\|v_i\|_2^2+
 C e^{C\beta r^3}\sum_{\operatorname{dist}(j,P)\le10r}\|H_{ij}\|_2^2 .
\tag{16}
$$
The two different lengths in the exponents are needed. Partition $P$ into $m^3$ patches of side $r$. At least $\delta m^3/4$ of them must have defect sum greater than $\delta r^3/2$ if $P$ is bad. Colour the small patches by their three indices modulo twenty. Within one colour the enlarged cubes of (15) share no plaquette. In some colour at least $\delta m^3/(4\cdot20^3)$ of the small patches exceed the threshold. Condition on all links except those internal to the enlarged cubes of that colour. Their laws are independent. By (15) and a sum over at most $2^{m^3}$ choices the conditional probability of this event is at most $e^{-c_\delta\beta l^3}$ for large $\beta$. The conditional Poincaré constant is at most $Ce^{C\beta r^3}$ by the bisection estimate and tensorisation. Split $v_i$ in its fixed tangent space into its conditional mean and the difference. Use the probability bound and Jensen on the mean and the conditional Poincaré inequality on the difference. Summing over colours proves (16).

Let $\mathcal A_z$ consist of patches of side $l$ whose vertex sets are disjoint from $z+V$ but at maximum-norm distance at most two from it. Let $\mathcal I_z$ consist of all patches of that size meeting $z+V$. Set
$$
 A_z=\{\text{no bad patch in }\mathcal A_z\},\qquad
 T_z=l^{-3}\sum_{P\in\mathcal I_z}
              (\sqrt{D_P}-\sqrt{\delta l^3})_+^2 .
$$
The event $A_z$ involves only frozen links. Choose $R=\lceil e^{a\beta}\rceil$, first fixing $a>2Cr^3$ with $C$ from (16) and then $m$ with $c_\delta l^3>8a$. Use periods greater than $6R+12$. For fixed $M\ge1$ and the test functions above, uniformly in the periods as $\beta\to\infty$,
$$
 \frac1{W_1}\sum_{z,i}w_{zi}
   \int\left(\mathbf1_{A_z^c}+\frac{\beta T_z}{M^2 R^2}\right)|v_i|^2\,d\mu
 \le o(1)\mathcal E.
\tag{17}
$$

Indeed, sum (16) over patches, using the trivial bound $\|v_i\|_2^2$ for those within $10r$ of $i$. There are $O_l(R^3)$ exterior patches per translate. Each edge belongs to the enlarged neighbourhoods of $O_l(1)$ patches, and each such patch occurs as an exterior patch for $O_l(R^3)$ translates. Since $W_1\asymp R^4$, the first term of (17) is at most
$$
 C_l\big[(R^3e^{-c_\delta\beta l^3}+R^{-1})\mathcal E
               +R^{-1}e^{C\beta r^3}J\big].
$$
For the second term use $T_z\le2\sum_{P\in\mathcal I_z}\mathbf1_{\{P\ {\rm bad}\}}$. The same counts with $R^4$ in place of $R^3$ give the bound
$$
 \frac{C_l\beta}{M^2R^2}
 \big[(R^4e^{-c_\delta\beta l^3}+1)\mathcal E+e^{C\beta r^3}J\big].
$$
The choices of $a,m$ and the bound on $J$ give (17).

### The remaining estimate

Fix $0<\epsilon<1/2$ and choose $M$ sufficiently large in terms of $\epsilon$ and the group. It suffices to prove, for exteriors in $A_z$, the inequality below with $\mu_z$ the conditional Wilson law given the links off $B_z$.
$$
 \inf_{b\in\mathbb R}\int_{\{T_z\le4M^2R^2/\beta\}}|f-b|^2\,d\mu_z
 \le \frac{\eta_R}{(1+\epsilon)B_R^{\rm cost}}
       \int\sum_{i\in B_z}|\nabla_i f|^2\,d\mu_z .
\tag{18}
$$
Only smooth test functions invariant at the sites of $z+V$ are needed. The restricted measure on the left is not renormalised. The energy on the right uses the full law. As in (14) one may instead integrate the left sides over the indicated exteriors and sum over $z$, using the same coefficient times $n_R\mathcal E$ on the right.

To see this, let $\chi$ be a smooth cutoff between zero and one, equal to one on $[0,1]$ and zero on $[2,\infty)$, with $|\chi'|\le2$. Put
$$
 g_z=\mathbf1_{A_z}\chi(\sqrt{\beta T_z}/(MR)).
$$
The squared chord formula gives $|\nabla_i d_p|\le\sqrt{2d_p}$ on incident links, where $d_p=1-s_p$. Bounded incidence gives $\sum_i|\nabla_i\sqrt{D_P}|^2\le C$. Each link occurs in $O(l^3)$ patches. In differentiating $\sqrt{T_z}$ apply Cauchy–Schwarz at each link, cancelling this multiplicity against $l^{-3}$. Thus
$$
 \sum_{i\in B_z}|\nabla_i g_z|^2\le C\beta/(M^2R^2).
$$
These are weak derivatives, with $A_z$ fixed in this differentiation.

Suppose a nonconstant invariant $f$ satisfies $\|Lf\|_2^2\le(\epsilon/4)B_R^{\rm cost}\mathcal E$. By (17) and $1-g_z^2\le\mathbf1_{A_z^c}+\beta T_z/(M^2R^2)$ we have for sufficiently large $\beta$
$$
 (1-\epsilon/16) W_1\mathcal E
 \le \sum_{z,i} w_{zi}\int g_z^2|v_i|^2\,d\mu.
$$
Take $b_z$ to be the conditional minimiser in (18), zero on sets of conditional measure zero or excluded exteriors. By integration by parts in the box the right side equals
$$
 \sum_z\int g_z(f-b_z)
   \left(-g_z L_z f-2\sum_i w_{zi}\langle\nabla_i g_z,v_i\rangle\right)d\mu.
$$
The sum of squared norms of the first factors is bounded by $n_R\eta_R\mathcal E/((1+\epsilon)B_R^{\rm cost})$ by (18). Use the derivative estimate and the cross term calculation of (12),
$$
 \sum_z\|L_z f\|_2^2\le W_2(\|Lf\|_2^2+B_R^{\rm cost}\mathcal E).
$$
Cauchy–Schwarz, the triangle inequality and $W_1^2=n_R W_2\eta_R$ now give
$$
 (1-\epsilon/16)\sqrt{(1+\epsilon)B_R^{\rm cost}}
 \le\sqrt{(1+\epsilon/4)B_R^{\rm cost}}+\frac{C\sqrt\beta}{MR}.
$$
Since $B_R^{\rm cost}\ge24\beta/(R+1)^2$, this is impossible for $M$ sufficiently large. Thus (18) would give a global invariant gap of at least $\epsilon B_R^{\rm cost}/4$, and a mass by the time estimate following (8).

### A uniform estimate by diagonal cuts

For every frozen field and every smooth test function invariant in the box of incident links, if $\beta$ is sufficiently large and $R\ge\beta^2$, then
$$
 \operatorname{Var}_{\mu_z}f
 \le \exp\!\left[C\beta R^3(\log\beta/\beta)^{1/12}\right]
               \int\sum_{i\in B_z}|\nabla_i f|^2\,d\mu_z .
 \tag{19}
$$
This gives a smaller coefficient of $\beta R^3$ than direct bisection. The polynomial bound in (18) remains open.

We use a coordinate tree with uniform random root in a rectangular grid of side lengths at most $t$. Follow the coordinates in order from the root. In the tree gauge the expected sum of squared chord distances of internal links to one is bounded by $Ct^2$ times the sum of internal plaquette defects. Indeed for a link in direction $i$, comparing the two root paths fills the loop by strips of plaquettes in planes $i,j$ with $j>i$, of total length at most $4t$. Telescoping and Cauchy–Schwarz cost $Ct$. For a given tile in the $i,j$ strip the link coordinates before $j$ are fixed. There are at most $t$ choices of its $j$ coordinate. Each coordinate after $j$ is free but the corresponding root coordinate is prescribed, cancelling that multiplicity in expectation. This proves the estimate in both three and four dimensions.

For large fixed $C_0,B$ put $b=B(\log\beta/\beta)^{1/4}$, $q=\lfloor b^{-1/3}\rfloor$ and take $r$ the next multiple of $q$ above $C_0 b^{-3}$. For a site cube $C$ of side $r$ let $D_C$ be its total internal defect. Condition on all links except those internal to a concentric cube of side $8r$ contained in $z+V$. With $H$ the cost meeting those links and $H_*$ its minimum,
$$
 D_C\le C_1 b r^3+C_1(H-H_*) .
$$
Indeed $H_*\le Cr^3$, so for $H-H_*>r^3$ this follows directly. Otherwise take the shell of (15). On each face use the tree estimate just proved with $t=\lceil b^{-1}\rceil$, choosing roots attaining the bound. Filling costs at most $C(r^3/t+t^2r^2)\le Cbr^3$. The saving from replacing the interior is at least $D_C$ minus this cost and at most $H-H_*$. A product of balls of radius $\beta^{-1}$ at a minimiser has Haar mass at least $e^{-Cr^4\log\beta}$ and cost at most $H_*+Cr^4/\beta$. Since $r\log\beta\le C\beta b$, comparison with this neighbourhood gives, for a fixed small $c>0$,
$$
 \mathbb E_{\mu_z}\!\left[e^{c\beta D_C}\mid\text{exterior of the enlarged cube}\right]
 \le e^{C_2\beta b r^3}.
$$

Order the links by $m=x_1+x_2$ at their initial vertex. Divide the box into cubes of side $r$, leaving the incomplete cubes and those without the required enlargement in a boundary strip of width $O(r)$. For each $m$ use all the remaining cubes meeting $|x_1+x_2-m|\le4$. There are at most $C(R/r)^3$ of them. Colour them by their indices modulo twenty. Conditional on the complement of the enlarged cubes of one colour the laws there are independent. By the exponential moment bound the probability that the sum of $D_C$ in this colour exceeds $C_3 bR^3$ is at most $e^{-c\beta bR^3}$ for $C_3$ sufficiently large.

Let $G$ be the event that all these bounds hold. For a centred $f$, splitting at the conditional mean for each colour as in (16) and applying bisection on the enlarged cubes gives
$$
 \int_{G^c} f^2\,d\mu_z\le CR e^{-c\beta bR^3}\int f^2\,d\mu_z
 +CR e^{C\beta r^3}\int\sum_{i\in B_z}|\nabla_i f|^2\,d\mu_z .
$$
The first coefficient is $o(1)$ and $r^3\le CR^3/q$. It remains to compare two independent fields in $G$.

In each retained cube take independent uniform roots on its subcubes of side $q$, using the same trees for both fields. For each $m$ sum the squared chord distances of the internal tree-gauged links of all subcubes meeting the indicated strip, in both fields. At fixed fields in $G$ the mean over roots is at most $C q^2 bR^3\le CR^3/q$. The variance is at most $C(R/q)^3q^8$ by independence and boundedness. Chebyshev's inequality and a union bound over $m$ cost $Cq^7/R^2=o(1)$. Thus with probability at least $1/2$ every such sum is at most $C'R^3/q$. The links crossing subcube boundaries contribute $O(R^3/q+R^2)$ per strip by counting the coordinate divisions. The entire boundary strip, including frozen links in incident plaquettes, contributes $O(rR^2)$ there, since fixing any one coordinate leaves at most $CR^2$ sites in the diagonal strip. This is why the cut can be used with arbitrary exterior.

Fix the roots. Integrating the tree variables leaves product Haar measure on the other links with the Wilson density in these frames. Invariance preserves the test function and the gradient norms at the remaining links. Exchange these links between the two fields in the indicated order. At any step only plaquettes straddling the cut can change the sum of the two actions. They lie in the strip just counted. Each new plaquette defect is at most twice the sum of the squared chord distances of its links to one. Thus on the successful pairs the increase is at most $CR^3/q$ throughout.

For a single exchange omit the plaquettes containing the exchanged link from the two intermediate densities, keeping their normalisers. The original product density on the successful pairs is at most $e^{C\beta R^3/q}$ times this product. Drop the restriction and exchange the preceding coordinates, preserving Haar measure. Integrate the two values of the current link by the Haar Poincaré inequality with factor $2/\lambda_G$. Restoring the omitted terms costs at most $e^{24\beta}$, and the complementary density integrates to one. Cauchy–Schwarz over the $O(R^4)$ exchanges and averaging over roots now bound the squared difference integral on $G\times G$ by $CR^4 e^{C\beta R^3/q}$ times the energy, including the factor two for the successful fraction of roots. In the full variance identity the pairs off $G\times G$ cost at most $2\int_{G^c}f^2\,d\mu_z+2\mu_z(G^c)\int f^2\,d\mu_z$. Absorption proves (19).

### A necessary correlation between two faces

We estimate the averaged variance in (14) by projecting onto two layers. All constants below can depend on $G$ and a fixed $0<\delta<1$. Write $B(Q)$ for all links incident to a site rectangle $Q$, $P_Q$ for conditional expectation given the other links, and put
$$
 V(Q)=\sum_z\|f-P_{Q+z}f\|_2^2,\qquad Y(Q)=V(Q)/|Q|^{23/16}.
$$
The sum is over all translations on the torus, $|Q|$ counts sites and we normalise $\mathcal E(f)=1$.

Suppose (14) fails for $f$ with $\epsilon=1/2$, $\beta$ sufficiently large, $R\ge e^{A\beta}$ and periods greater than $6R+12$, with $A$ a sufficiently large constant. Then some rectangle $Q$ with longest side $n\le 2R$ and shortest side at least $n/2$ satisfies
$$
 Y(Q)\ge c R^{1/4}/\beta,\qquad n^3\ge c(\log R)/\beta .
 \tag{20}
$$
Number the layers in a longest direction from $1$ to $n$. Put $k=\lfloor5n/9\rfloor$. By tangential links of a layer we mean those in $B(Q)$ lying in its hyperplane. On layers $n-k$ and $k+1$, at distance at least $n/10$, there are two real gauge-invariant functions with conditional correlation greater than $1/8$ for some translate and exterior. Each reads only the tangential links of its layer and the exterior. We can impose the following restrictions.

* Every patch of side $l=r\lceil K n^{2/3}/r\rceil$ with all vertices outside the rectangle and inside its two-layer enlargement has defect sum at most $\delta l^3$.
* Before conditional centring the two functions can be taken zero when their own layer has a bad tangential patch of side $s=r\lceil(1+K\log n/\beta)^{1/3}\rceil$ at distance at least $12r+12$ from the sides. Here $r$ is as in (15) and $K$ is fixed sufficiently large.

For a translate write $A_Q$ for the first restriction. Put $d=12r+12$ and enlarge each side by $d$ at both ends to obtain $Q^+$. For $n$ sufficiently large,
$$
 B(Q;f):=\sum_z\int_{A_{Q+z}^c}|f-P_{Q+z}f|^2\,d\mu
 \le e^{-c_\delta K^3\beta n^2}V(Q^+)+e^{C_K\beta}n^5 .
 \tag{21}
$$
Indeed the exceptional event is exterior measurable, so replacing $P_Q f$ by $P_{Q^+} f$ increases its squared error. For each bad patch use the colours of (16). All the small cubes resampled in a colour lie inside $Q^+$, so the larger conditional mean is constant in their variables. Splitting $f-P_{Q^+}f$ at its conditional mean in those cubes costs $Ce^{-c_\delta\beta l^3}$ times its squared norm and $Ce^{C\beta r^3}$ times the energy on the resampled links, as in (16). This holds for all multiples $l$ of $r$ since the count $2^{(l/r)^3}$ is absorbed uniformly by decreasing $c_\delta$ at large $\beta$. There are at most $Cn^3$ patches per translate and $C_r l^3$ such links per patch. Summing translates counts each gradient at most $C_r n^3 l^3$ times. This proves (21), reducing $c_\delta$ independently of $K$.

Let $Y_{\max}(N)$ be the maximum of $Y$ for rectangles of aspect ratio at most two and longest side at most $N$. Failure of (14) gives $Y_{\max}(R)\ge cR^{1/4}/\beta$. The bisection bound above gives $V(Q)\le 2|Q|e^{C\beta n^3}$, since each link occurs in at most $2|Q|$ translates. Thus every maximiser for $R\le N\le 2R$ satisfies (20). We choose $K$ before $A$, so $n$ exceeds any required fixed minimum.

Some such maximiser has $B(Q;f)\le V(Q)/100$. Otherwise the last term in (21) is at most $V(Q)/200$ by (20) and the choice of $A$. For each $R\le N\le 2R-2d$ this forces $Y(Q^+)>Y_{\max}(N)$, hence $n>N-2d$, and
$$
 Y_{\max}(N+2d)\ge \exp(c_\delta K^3\beta N^2) Y_{\max}(N)
$$
with a smaller $c_\delta$. Iteration from $R$ contradicts $Y_{\max}(2R)\le 2e^{8C\beta R^3}$ for $K$ sufficiently large.

Use the chosen rectangle and the direct sum over translates, restricting each integral to $A_Q$ and suppressing $z$. Let $Q_1,Q_2$ be its first and last $k$ layers. Write $F=f-P_Qf$, $u_i=P_{Q_i}F$, $V=\|F\|^2$ and $S=\sum_i\|u_i\|^2$ in this direct sum. The exterior restriction commutes with both projections. Since both children have aspect ratio at most two and $Y(Q_i)\le Y(Q)$,
$$
 2V-S\le V(Q_1)+V(Q_2)\le 2(5/9)^{23/16}V(Q),
 \qquad V\ge0.99 V(Q).
$$
Consequently $S/V>1.13$. Since $S=\langle F,u_1+u_2\rangle$, Cauchy–Schwarz gives
$$
 2\langle u_1,u_2\rangle\ge S(S/V-1)>0.13S .
 \tag{22}
$$
Given the exterior, the tangential layers form a Markov chain. Indeed each normal link belongs to just one interval between layers, and integrating all such links there leaves a kernel on the two adjacent layers. The variables left by $P_{Q_2}$ end at layer $n-k$, those left by $P_{Q_1}$ start at $k+1$. Thus projecting each $u_i$ further onto its end layer and the exterior leaves their inner product unchanged. These projections are the conditional means of $F$ given the respective layer and exterior. They remain gauge invariant by change of variables and centred given the exterior.

On a bad tangential patch Jensen bounds the squared norm of the corresponding projection by the integral of $|F|^2$ on that event. Now the resampled cubes lie inside $Q$ itself. The proof of (21) with $s$ in place of $l$ bounds the total removed squared norm by
$$
 C n^3 e^{-c_\delta\beta s^3}V(Q)+C_r n^3s^3 e^{C\beta r^3}=o(V)
$$
by (20), first choosing $K$ and then $A$ large. Set each projection to zero there and centre again given the exterior. Centring is contractive. The left side of (22) changes by $o(S)$ and the new sum of squared norms is at most $S$. Hence twice the new inner product exceeds $S/8$. This holds after summing over translates and integrating the good exteriors. For some translate and exterior it therefore exceeds one eighth of the sum of the two conditional squared norms, proving the correlation assertion.

Thus it suffices to bound this correlation by $1/8$ for the indicated Wilson laws. An alternative is to estimate two consecutive layers.

### Adjacent layers

For the same exterior, on at least half the consecutive pairs of layers between $n-k$ and $k+1$, there must be events $D,E$ of the two respective tangential fields invariant under the site gauges there, with conditional probabilities satisfying
$$
 0<\mathbb P(D)+\mathbb P(E)\le 1,\qquad
 \mathbb P(D\mathbin{\triangle}E)
 <\frac{10}{\sqrt n}\big(\mathbb P(D)+\mathbb P(E)\big).
 \tag{23}
$$

Indeed propagate the first centred face function by successive conditional expectations onto the next layer. Its final norm exceeds one eighth of its initial norm by the correlation bound and the Markov property. For the successive norm ratios $r_i$ we have $0<r_i\le1$ and $\sum_i(1-r_i)\le-\log\prod_i r_i<\log 8$. There are at least $n/10$ ratios. On at least half the pairs $1-r_i<20\log(8)/n$.

Take the two successive functions on such a pair, each normalised in $L^2$, and call them $a,b$. Their inner product is $r_i$ by conditional expectation. Subtract a common median for the equal mixture of their laws. Split both into positive and negative parts. The squared differences of the two parts add to at most $(a-b)^2$, and their four squared norms add to at least two by centring of $a,b$. Thus for one sign we have nonnegative functions $u,v$ with
$$
 0<S=\mathbb E(u^2+v^2),\qquad
 \mathbb E(u-v)^2\le(1-r_i)S,\qquad
 \mathbb P(u>0)+\mathbb P(v>0)\le1 .
$$
For $D=\{u^2>t\}$, $E=\{v^2>t\}$ the integral of the disagreement probability over $t\ge0$ is $\mathbb E|u^2-v^2|\le\sqrt{2(1-r_i)}S$. The integral of the sum of the probabilities is $S$. This gives (23) at some threshold.

### Resampling parallel tubes

Partition part of the transverse section into sets $C_\alpha$ of at most $s^3$ sites, at pairwise lattice distance at least three. Take the tubes $C_\alpha\times\{1,\ldots,n\}$ and let $\mathcal B$ be the links not incident to any tube. The following bound holds for every exterior, any adjacent pair of layers and any real functions $a,b$ of their respective tangential fields. All expectations are under the same conditional box law.
$$
 \mathbb E(a-b)^2\ge e^{-24\beta s^3}
 \mathbb E\big[\operatorname{Var}(a\mid\mathcal B)+
                  \operatorname{Var}(b\mid\mathcal B)\big].
 \tag{24}
$$
In particular the exponent is independent of the number and length of the tubes.

Given $\mathcal B$ the tubes are independent since a plaquette cannot meet two of them. Within one tube the adjacent marginal has density proportional to $a_0(X)K(X,Y)b_0(Y)$ against product Haar on the two tangential fields. Terms on either side have been integrated into the positive factors $a_0,b_0$. The kernel integrates the terms between the layers over the normal links there. At most six plaquettes meet each such link, and any crossing plaquette containing a variable tangential link also contains a variable normal link. Hence $e^{-6\beta s^3}\le K\le e^{6\beta s^3}$. The ratio of the joint density to the product of its marginals is
$$
 \frac{K(X,Y)\iint K\,d\lambda\,d\nu}
      {\int K(X,y)\,d\nu(y)\int K(x,Y)\,d\lambda(x)}
 \ge e^{-24\beta s^3}=:\gamma ,
$$
where $\lambda,\nu$ are the normalised measures with densities proportional to $a_0,b_0$. Subtract $\gamma$ times the product of the marginals and divide by $1-\gamma$. The result is a probability law with the same marginals, so conditional expectation across the layer has norm at most $1-\gamma$ on centred functions. In the tensor product split each factor into constants and centred functions. Every nonconstant summand contains at least one centred factor and the summands remain orthogonal after conditioning. The same norm bound thus holds on the whole centred space. Expanding the conditional square and using $2uv\le u^2+v^2$ gives (24).

On the pairs above, the same centred unit functions $a,b$ satisfy
$$
 \mathbb E\big[\operatorname{Var}(a\mid\mathcal B)+
                  \operatorname{Var}(b\mid\mathcal B)\big]
 \le \frac{40\log 8}{n}\,e^{24\beta s^3}
 \tag{25}
$$
for every such choice of tubes. For fixed $\beta$ and $n$ large take $s=\lfloor(\log n/(48\beta))^{1/3}\rfloor$. Divide each transverse interval into pieces of length $s+2$, allowing a shorter final piece, and omit the last two sites of each piece or the entire piece if shorter. The products of the retained intervals have the required separation. The fraction of links of the box in $\mathcal B$ is $O(1/s)$ for every offset of the divisions. Thus projection onto these remaining links loses at most $40(\log 8)n^{-1/2}$ of the two unit variances. For indicators of the events in (23), (24) bounds the same loss by $10n^{-1/2}e^{24\beta s^3}(\mathbb P(D)+\mathbb P(E))$.

For the events take $s=\lfloor(\log n/(96\beta))^{1/3}\rfloor$. Rounding their conditional probabilities at $1/2$ gives two events measurable on $\mathcal B$. The sum of the probabilities of their symmetric differences from $D,E$ is at most
$$
 20n^{-1/4}\big(\mathbb P(D)+\mathbb P(E)\big),
$$
since $\min(p,1-p)\le2p(1-p)$. Thus the error is relative even for events of vanishing probability.

If the uniform invariant gap fails at a fixed sufficiently large $\beta$, then (14) must fail for arbitrarily large $R$ by (13)–(14). By (20) this produces $n\to\infty$. The same layer events must admit the preceding approximation for every offset, although the fraction of links kept tends to zero. What remains is to exclude such concentration of the conditional means on the links between tubes.

### Smooth test functions on three layers

Failure of (14) under the hypotheses of (20) gives smooth test functions of low energy for the **marginal** on three consecutive layers with the same exterior. For the normalised functions $a,b$ in the proof of (23) put $D=\mathbb E(a-b)^2=2(1-r_i)$. Run the conditional Wilson heat flow only on the tangential links $X$ of the layer of $a$, with generator $L_X=\sum_{e\in X}L_e$, and set $u_t=e^{tL_X}a$. This leaves $b$ fixed. The only other variables $u_t$ can read are the tangential links of the two neighbouring layers and the intervening normal links. The flow preserves gauge invariance and the mean. By the spectral theorem on $a-b$,
$$
 \|a-u_t\|_2^2\le D,\qquad
 t\|\nabla_Xu_t\|_2^2
 \le\int_0^t\|\nabla_Xu_v\|_2^2\,dv\le D/2 .
$$
Here and below the norms use the conditional box law. In fixed frames on the other links $Y$, differentiation gives
$$
 (\partial_t-L_X)\nabla_Yu_t
 =\beta(\nabla^2_{YX} S)\nabla_Xu_t,\qquad \nabla_Yu_0=0 .
$$
The mixed Hessian has norm at most $18$ before multiplication by $\beta$, by the mixed derivative bound and the row and column counts in (1). Duhamel's formula and contraction in $L^2$ give $\|\nabla_Yu_t\|_2^2\le(18\beta)^2tD/2$. The initial functions can be taken smooth by approximation on the compact layers and gauge averaging, since the correlation inequality is strict. The iterated conditional means are then smooth by integration of the positive Wilson density. Thus at $t=1/(18\beta)$,
$$
 \mathcal E(u_t)\le18\beta D,\qquad
 \operatorname{Var}u_t\ge(1-\sqrt D)^2\quad(D\le1).
 \tag{26}
$$
In particular the marginal gap on each of the indicated triples is at most $C\beta/n$. The same smooth function works for every choice in (25), since the distance to the subspace of $\mathcal B$-measurable functions increases by at most $\sqrt D$.

Averaging these $u_t$ over the indicated pairs gives a test function of energy at most $C\beta/n^2$ with variance bounded below. Indeed each link occurs in at most three gradients and $\sum_i D_i\le2\log 8$. The inner product of each initial $a$ with the normalised first face function is the product of all preceding norm ratios, at least $1/8$. Smoothing changes it by $O(n^{-1/2})$.

### Averaging the projections

For the cube $Q=\{1,\ldots,R\}^4$ write $I=B(Q)$ for all incident links and $P=P_Q$. Let $J$ consist of the exterior links in plaquettes meeting $I$. These are the tangential links on the eight outside faces one step beyond $Q$, with at least one endpoint neighbouring $Q$. For a smooth invariant $f$ write
$$
 m=P\nabla_J f,\qquad F=\beta(\nabla_J S-P\nabla_J S),\qquad r=P[F f].
$$
The exterior gradients are in fixed link frames. Differentiation of the normalised conditional integral gives
$$
 \nabla_J Pf=m+r .
 \tag{27}
$$
On other exterior links differentiation commutes with $P$. In each direction $I$ has $n_R=(R+1)R^3$ links and $J$ has $6(R+1)R^2$. Indeed for $J$ choose a transverse direction and sign, one of $R+1$ initial coordinates along the link and the other two coordinates in the box. Thus $\sum_z\|m_z\|_2^2\le(6/R)n_R\mathcal E(f)$ by Jensen.

Take a nonconstant invariant eigenfunction $-Lf=\lambda f$. Integration by parts against $f-Pf$ gives
$$
 \|\nabla_I f\|_2^2+
 \sum_{e\notin I}\|(1-P)\nabla_e f\|_2^2
 =\lambda\|f-Pf\|_2^2+\int\langle m,r\rangle\,d\mu .
 \tag{28}
$$

Let $D$ send site potentials on the eight outside faces to their infinitesimal gauge variations on $J$, with potentials zero at the corners where two faces meet. Here each face has $R^3$ sites and carries three tangential directions. Let $D_{\rm in}$ be the action of these same potentials on $I$. Gauge covariance of the conditional law gives
$$
 D^*r=P(D_{\rm in}^*\nabla_I f).
$$
Indeed $f$ and $Pf$ are both invariant. Subtract the conditional mean of the first gauge derivative from the second. Exterior links off $J$ cancel and (27) gives the identity. Each site potential acts on precisely one crossing link of $I$ by an isometry. Also $D^*D\ge6(1-c_R)$, since on each link the norm of the covariant difference dominates the absolute difference of the norms, and the scalar Dirichlet eigenvalue on a face is $6(1-c_R)$.

For $\Pi=D(D^*D)^{-1}D^*$, summing over translates counts each crossing link $2R^3$ times. Consequently
$$
 \sum_z\|\Pi_z r_z\|_2^2
 \le\frac{n_R\mathcal E(f)}{3(R+1)(1-c_R)} .
 \tag{29}
$$
Multiplication of the coefficient by $6/R$ gives a limit $4/\pi^2<1$. Only the component in $\ker D^*$ remains to be bounded.

### The low eigenvalues seen by the boundary

Put $A=-L_I$ and take its inverse on the conditionally centred space. Each $F_a$ is invariant at the sites of $Q$. For a fixed sufficiently large $K_0$, the following estimate at one sufficiently large $R$, uniformly in the exterior, gives a global invariant gap of at least $\sigma_R/16$.
$$
 (1-\Pi) C^{<}(1-\Pi)\le (R/16)\mathbf1,
 \qquad C^{<}_{ab}=P\!\left[F_a A^{-1}
    \mathbf1_{(0,K_0\beta R^{-4/5})}(A)F_b\right].
 \tag{30}
$$
Only positivity of the ordinary box gap $\sigma_R$ of (13) is needed. We estimate the complementary contribution after summing translates.

Fix a smooth function $0\le\chi\le1$ equal to one near zero and zero on $[1,\infty)$. For $t>0$ the part $r^{>}=P[F(1-\chi(tA))f]$ satisfies
$$
 \sum_z\|r_z^{>}\|_2^2\le
 C(\beta t)^2\frac{\sqrt{1+\beta t}}{R}\,n_R\mathcal E(f).
 \tag{31}
$$

Use the graph joining links in $I$ on a common plaquette. Write $D$ now for the operator multiplying each component by its distance to the links sharing a plaquette with $J$, and $W=e^{-aD}$ for $0<a\le1$. Work first at fixed exterior. On one-forms of the variable links write $K=d^*d+dd^*$ with adjoint in the conditional law, so $Kd=dA$. Its quadratic form $q$ is nonnegative. The off-diagonal blocks are $-\beta\nabla^2_{ij}S$ since the mixed second derivatives cancel between the two summands and differentiating the drift leaves this multiplication operator. The diagonal blocks commute with $D$.

For $H=WK W^{-1}$ we have
$$
 |\operatorname{Re}\langle u,Hu\rangle-q(u)|\le C\beta a^2\|u\|^2,\qquad
 |\operatorname{Im}\langle u,Hu\rangle|
 \le Ca\sqrt{\beta q(u)}\|u\|+C\beta a^2\|u\|^2 .
$$
Indeed the linear term $a[K,D]$ is skew-adjoint and the remainder costs $C\beta a^2$ by bounded incidence and distance increments at most one. The linear term is controlled by expanding $q(e^{ivD}u)\ge0$ for both signs of real $v$. The error is at most $C\beta v^2\|u\|^2$ for every $v$ by $|e^{iy}-1-iy|\le y^2/2$. Optimising gives $|\langle u,[K,D]u\rangle|\le C\sqrt{\beta q(u)}\|u\|$.

Apply these bounds to $u=W d e^{-(1+i\tau)v A} f$ for $0\le v\le t$. Differentiating the squared norm and absorbing the mixed term into $q(u)$ gives
$$
 \|u\|^2\le \exp(C\beta t a^2(1+\tau^2))\|Wdf\|^2 .
$$
With $a=((1+\beta t)(1+\tau^2))^{-1/2}$ integrate over the exteriors and sum over translates. For a fixed link at most $CR^3(1+j)$ translates have distance at most $j$, by counting the boundary layers. Summing the weights therefore costs $CR^3/a$ per link. Hence the sum of squared norms of these gradients on $D=0$ is bounded by $C R^3\sqrt{1+\beta t}(1+|\tau|)\mathcal E(f)$.

This bound with $\tau=0$, up to a fixed factor, applies also to $d g(tA)f$ on $D=0$ for $g(y)=(1-\chi(y))/y$. Indeed
$$
 g(y)=\int_0^1 e^{-vy}\,dv+e^{-y}h(y),\qquad
 h(y)=(1-e^y\chi(y))/y .
$$
Extend $h$ smoothly with bounded support to the left. It equals $1/y$ for $y\ge1$, so $h,h',h''$ are square integrable and $\int(1+|\tau|)^{1/2}|\widehat h(\tau)|\,d\tau<\infty$ by Cauchy–Schwarz and Plancherel. The triangle inequality in the direct sum therefore gives the asserted bound on the Fourier integral. By $tA g(tA)=1-\chi(tA)$ and integration by parts,
$$
 r^{>}_b=tP\langle dF_b,d(g(tA)f)\rangle .
$$
The matrix $dF$ has norm at most $18\beta$ and is supported on $D=0$. Jensen gives (31).

Take $t=R^{4/5}/(K_0\beta)$. By (31) the direct sum norm of $r^{>}$ is at most $\sqrt{R n_R\mathcal E(f)}/64$ for large $K_0$ and then large $R$, since $(\beta t)^2\sqrt{1+\beta t}/R^2\le C K_0^{-5/2}$. For a unit $b\in\ker D^*$, conditional Cauchy–Schwarz between $A^{-1/2}\chi(tA)\langle F,b\rangle$ and $A^{1/2}f$ bounds $|P[\langle F,b\rangle\chi(tA)f]|^2$ by $(R/16)P|\nabla_I f|^2$ under (30). Thus the direct sum norm of $(1-\Pi)r$ is at most $(17/64)\sqrt{R n_R\mathcal E(f)}$. By orthogonality, (29) and the bound on $m$,
$$
 \frac{\sum_z\int\langle m_z,r_z\rangle\,d\mu}{n_R\mathcal E(f)}
 \le \left(\frac{2}{R(R+1)(1-c_R)}+6(17/64)^2\right)^{1/2}<15/16
$$
for $R$ large. Summing (28) and using $\sum_z\|f-P_z f\|_2^2\le n_R\mathcal E(f)/\sigma_R$ proves the assertion.

### Removing rough exteriors from (30)

Take $r_0$ from (15) for threshold $\delta/2$ with $\delta\in(0,1)$ fixed. After choosing sufficiently large $B,A_0$ in this order, for large $\beta$ and $R\ge e^{A_0\beta}$ use the patch side
$$
 l=r_0\left\lceil B R(\log\beta/\beta)^{1/36}/r_0\right\rceil .
$$
It suffices to prove (30) on the exteriors where $D_P\le\delta l^3$ for every patch of side $l$ outside $Q$ and contained in its two-layer enlargement. The resulting gap is at least $\min(\beta,\sigma_R/32)$.

Let $g$ be a Lipschitz cutoff of the maximum of $D_P/l^3$ over these patches, equal to one below $\delta/2$ and zero above $\delta$, with values in $[0,1]$. Denote the event that the maximum exceeds $\delta/2$ by $B_Q$. All its links are exterior. At differentiability points we can use a maximising patch, so bounded incidence gives $|\nabla g|^2\le C_\delta/l^3$. The derivative is supported in the exterior strip of width two. We claim
$$
 \sum_z\int_{B_{Q+z}}|f-P_z f|^2\,d\mu
 \le C_\delta e^{C_\delta\beta}R^3 l^3\mathcal E(f).
 \tag{32}
$$
Indeed the proof of (21) with this $l$ gives the right side plus $C R^3 e^{-c_\delta\beta l^3}V(Q^+)$. Here $Q^+$ has a fixed extra width $12r_0+12$. By (19) and translation counting,
$$
 V(Q^+)\le CR^4\exp\!\left[C\beta R^3(\log\beta/\beta)^{1/12}\right]\mathcal E(f).
$$
Choosing $c_\delta B^3>2C$ absorbs this term. This is where uniformity of (19) in the frozen links is used.

Test the eigenfunction equation in (28) against $g_z^2(f-P_z f)$ for each translate. The same identity holds with $g_z^2$ inside each integral, apart from the derivative of the cutoff. Summed in absolute value this extra term is at most
$$
 2\sum_z\int g_z|f-P_z f|\,|\nabla g_z\cdot\nabla f|\,d\mu
 \le C_\delta e^{C_\delta\beta} R^3\mathcal E(f)
$$
by (32) and Cauchy–Schwarz, since each link belongs to at most $CR^3$ translated strips. We may assume $\lambda\le\beta$. As in (17), the loss from inserting $g_z^2$ in the sum of the interior energies is at most
$$
 C_\delta\left(R^7e^{-c_\delta\beta l^3}+R^3e^{C_\delta\beta}(1+\beta)\right)\mathcal E(f).
$$
Indeed use (16) for each exterior patch, the trivial bound near it, and $J\le19\beta\mathcal E(f)$ from (1), with $J$ here the sum of mixed squared derivatives in (17). Both losses together are at most $n_R\mathcal E(f)/32$ for the stated choices. On the support of $g_z$ the low modes satisfy (30), and (31) can be used without the cutoff. Summing the weighted identity gives $1-1/32\le\lambda/\sigma_R+15/16$.

### What the gauge cancellation leaves

For the identity exterior and any fixed $K_0>0$,
$$
 \liminf_{R\to\infty}\liminf_{\beta\to\infty}
 \frac1R\|(1-\Pi)C^{<}(1-\Pi)\|\ge\frac16 .
 \tag{33}
$$
In particular the coefficient $6/R$ in the estimate on $m$ can leave no strict margin by this argument. The order of the limits matters.

Choose a unit Lie algebra element $Z$ and set $b_j=Z$ on the positive first-direction links of $J$, zero on the others. Then $|b|^2=6(R+1)R^2$ and $D^*b=0$ by cancellation at each face site. Allowing the potentials to vary also at the corners, $b$ is the gauge derivative of $x_1Z$ on the exterior, in the convention $U_{xy}\mapsto g_x^{-1}U_{xy}g_y$. Put the potential zero in $Q$ and denote its variation of the crossing links by $W$. Then $|W|^2\le C R^5$. For any test function $h$ of the variable links, changing variables by these gauges in the conditional law gives
$$
 P[h\langle b,F\rangle]=P[dh(W)].
 \tag{34}
$$
Indeed only $J$ enters the derivative of the normalised density, and the test function is held fixed when varying the exterior.

Choose $\psi\in C_c^\infty((0,1)^3)$ nonzero, set $w_y=\psi(y/(R+1))$ for $y\in\{1,\ldots,R\}^3$ and extend by zero. Use loops going from $(0,y)$ to $(R+1,y)$ in the first direction and returning along the exterior, with holonomies $U_y$. Take all exterior links equal to one. With the exterior held fixed, $h=\sum_y w_y\operatorname{Re}\operatorname{tr}(Z^*U_y)$ is invariant under gauges in $Q$. At fixed $R$ the law concentrates on the flat orbit as $\beta\to\infty$. Indeed a neighbourhood of the identity has positive Haar measure and the complement of any neighbourhood of the zero set has strictly positive minimum defect. Every zero is gauge equivalent to the identity with exterior sites fixed, by path independence in the enlarged cube and connectedness of its exterior shell.

At identity the gradient is $w_y Z$ along each column and zero elsewhere. The gauge variation of the column ends gives $(R+1)Z$. Thus
$$
 P[dh(W)]\longrightarrow(R+1)\sum_y w_y,\qquad
 P|\nabla_I h|^2\longrightarrow(R+1)\sum_y w_y^2.
$$
The integrated Bochner identity at fixed $R$ gives
$$
 \lim_{\beta\to\infty}\beta^{-1}P|Ah|^2
 =(R+1)\sum_{y,j}(w_{y+e_j}-w_y)^2\le C_\psi R^2 ,
$$
where $j$ runs over the three transverse directions. The Hessian of $h$ and the Ricci term are bounded at fixed $R$. The Hessian of $-S$ at identity is the squared plaquette curl, giving the displayed sum. The quantities evaluated on the flat orbit are invariant under interior gauges.

For the high spectral projection $h_{>}=\mathbf1_{[K_0\beta R^{-4/5},\infty)}(A)h$ the spectral theorem gives
$$
 P|\nabla_I h_>|^2\le \frac{R^{4/5}}{K_0\beta}P|Ah|^2 .
$$
By (34), which extends by energy approximation, the upper limit of $|P[h_{>}\langle b,F\rangle]|$ is at most $C_{\psi,K_0}R^{5/2+7/5}=o(R^4)$. Since $PF=0$, Cauchy–Schwarz on the remaining positive spectrum gives
$$
 \langle b,C^{<}b\rangle\,P|\nabla_I h|^2
 \ge |P[(h-h_>)\langle b,F\rangle]|^2 .
$$
Dividing by $R|b|^2$ and the energy, then taking the two limits, gives $(\int\psi)^2/(6\int\psi^2)$ by Riemann summation. Approximation of one in $L^2$ proves (33).

This tests the whole conditional matrix. For a globally invariant scalar $f$ at the identity exterior, $m$ and $r$ themselves vanish by constant conjugation and simplicity. The matrix estimate (30) therefore fails on large fixed boxes at sufficiently weak coupling, even with trivial exterior. This does not decide it for $R\ge e^{A_0\beta}$. The averaged identity (28) retains the actual pairing with $m$, which the matrix estimate replaces by a supremum.

### The signed sum over translates

Use (4a)–(4c) before estimating the boundary term of (28). On a cube of side $s$ take either the sine product of (7) or the indicator, extended by zero. Let $w_{zi}$ be the mean of the translated endpoint values at link $i$, $A_z=-\sum_i w_{zi} L_i$, $W_2=\sum_z w_{zi}^2$ and
$$
 b_{ij}=W_2-\sum_z w_{zi}w_{zj}.
$$
Write $b$ for this number on adjacent sides of a plaquette. On opposite sides it equals $2b$, and $b_{ij}\ge b$ for all distinct links. Indeed let $a_j$ denote the autocorrelation at shift $j$ of one one-dimensional factor divided by its squared norm. The correlations decrease up to half the period by writing the symmetric decreasing factor as a sum of centred interval indicators. Averaging the endpoints gives the largest cross sum for perpendicular links at a common end. For distinct parallel links the largest is at a transverse unit offset or a collinear unit offset. Dividing by $W_2$, these three sums are
$$
 (1+a_1)/2,\qquad a_1,\qquad (1+2a_1+a_2)/(2+2a_1).
$$
For periods larger than $2s+4$ both profiles satisfy $a_2\le a_1^2$. The indicator has $a_j=(1-j/s)_+$ up to half the period, while the addition formula gives $a_1=c_s$ and $a_2=2c_s^2-1+2(1-c_s^2)/(s+1)$ for the sine.

Expanding the square by the mixed identity after (8) gives
$$
 \sum_z\|A_z f\|_2^2
 = W_2\|Lf\|_2^2-\sum_{i\ne j}b_{ij}\|H_{ij}\|_2^2
       +\beta b\sum_p\int(h_a+2h_o)\,d\mu .
 \tag{35}
$$
By (4a) the subtracted sum is at least $bJ\ge b[2(D_0+J)/9+\rho\mathcal E/6]$. Substituting $D_0+J=\|Lf\|_2^2+\beta\sum_p\int(h_d+h_a+h_o)\,d\mu$ leaves the plaquette integrand
$$
 \tfrac19(7h_a+16h_o-2h_d)
   =\tfrac19\langle X,Cg(B)X\rangle,\qquad
 g(y)=18+14y-4y^2 .
$$
Since $g(y)=(1+y)(18-4y)\ge0$ on $[-1,1]$, we may replace $C$ by one for an upper bound. The tangent to $g$ at $1/3$ majorises $g$, and (4c) bounds the sum by $6g(1/3)\mathcal E/9$. Thus
$$
 \sum_z\|A_z f\|_2^2\le
 (W_2-2b/9)\|Lf\|_2^2+
 b\left(\frac{400}{27}\beta-\frac{\rho}{6}\right)\mathcal E .
 \tag{36}
$$
For the sine, $b/W_2=(1-c_s)/2$. Hence (12)–(14) hold with $12\beta$ replaced by $200\beta/27-\rho/12$ when positive, by the same lower estimates on the sum of squares. In particular $\eta_s\sigma_s$ exceeding $(1-c_s)(200\beta/27-\rho/12)$ suffices. For $s\to\infty$ the sufficient upper bound on $V_s/(n_s\mathcal E)$ in (14) thus tends, in units of $s^2/\beta$ and as $\epsilon\downarrow0$, to
$$
 \frac{2(8/\pi^2)^4}{\pi^2(200/27-\rho/(12\beta))}.
$$

### The variance gained in one layer

Take concentric cubes of sides $R,s=R+2$, writing $P_{z,R},P_{z,s}$ for their conditional expectations, $V_R,V_s$ for the sums of conditional variances and $d_z=P_{z,R}f-P_{z,s}f$. Use the indicator of the larger cube in (35). The weight is one on $I_z$ and $J_z$ of the smaller cube, including the tangential links ending at corners. The weights range from zero to one and sum over translates to $s^4$ on each link. For an invariant eigenfunction $-Lf=\lambda f$ put
$$
 \mathcal N_R=\sum_z\int\langle m_z,r_z\rangle\,d\mu ,
 \qquad
 K_R=\sum_{z,i\notin I_z}(1-w_{zi})\|(1-P_{z,R})v_i\|_2^2 .
$$
The conditional mean of $A_z f$ given the exterior of the larger cube is zero by integration by parts. By (27)
$$
 \begin{aligned}
 \sum_z\langle A_z f,d_z\rangle
 &=\mathcal N_R+\sum_{z,i\notin I_z}w_{zi}\|P_{z,R}v_i\|_2^2\\
 &=s^4\mathcal E-\lambda V_R+K_R .
 \end{aligned}
 \tag{37}
$$
In the first line we integrated by parts against $P_{z,R}f$. In the second, (28) restores the missing variances on exterior links. Their coefficients vanish on $J_z$. Since the projections are nested, $\sum_z\|d_z\|_2^2=V_s-V_R$. Cauchy–Schwarz now gives
$$
 \big[s^4\mathcal E-\lambda V_R+K_R\big]_+^2
 \le (V_s-V_R)
 \left(\sum_z\|A_z f\|_2^2-\sum_z\|(1-P_{z,R})A_z f\|_2^2\right).
 \tag{38}
$$
The subtracted term is exact because $d_z$ is measurable outside the smaller cube.

For the indicator $W_2=s^4-s^3/2$ and $b=W_2/(2s)$. If the uniform invariant gap fails, use eigenfunctions with $\mathcal E=1$, periods tending to infinity and $\lambda\to0$. For each fixed $R$ the bisection estimate bounds $V_R$ independently of the periods. Thus, for $200\beta/27>\rho/12$, (36)–(38) imply
$$
 \liminf_{\lambda\to0}(V_{R+2}-V_R)
 \ge \frac{s^9}{W_2(200\beta/27-\rho/12)} .
 \tag{39}
$$
The right side is asymptotic to $R^5/(200\beta/27-\rho/12)$. This tests only the added layer. It uses the actual Wilson law and no supremum over exterior fields.

### Retaining the signed pairing at the scale of the box

The change from (28) to (30) can be avoided. Average over inner cubes of sides $R$ between $s/2$ and $3s/4$, concentric with the cube of side $s$ and of the same parity. Write $A_{z,s}=-L_{I_{z,s}}$ for the ordinary conditional generator with positive sign. For fixed $K$ large put
$$
 \Lambda=K\beta/s^2,\qquad
 h_z=\mathbf1_{(0,\Lambda)}(A_{z,s})f,\qquad
 u_z=\mathbf1_{[\Lambda,\infty)}(A_{z,s})f .
$$
Here $f$ is an invariant eigenfunction of the full generator as in (28). The two projections use the exterior of the larger cube and are the same for every inner side. Write $r_{z,R}(g)=P_{z,R}[F_{z,R}g]$, $m_{z,R}=P_{z,R}\nabla_{J_{z,R}}f$ and use $\Pi_{z,R}$ of (29). Set $N=\sum_R n_R\mathcal E$ over these inner sides. If the uniform gap fails at a fixed finite $\beta$, then along the sequence in (39)
$$
 \liminf_{s\to\infty}\liminf_{\lambda\to0}\frac1N\sum_{R,z}
 \int\langle(1-\Pi_{z,R})m_{z,R},r_{z,R}(h_z)\rangle\,d\mu
 \ \ge\ 1-CK^{-1/2}.
 \tag{40}
$$
Thus any fixed upper bound strictly below one suffices if it holds for sufficiently large $K$, then sufficiently large $s$ and all sufficiently small $\lambda$. The constants in the passage to large $s$ may depend on $\beta$.

For the proof put $b_0=\lfloor s/\sqrt K\rfloor$ and take $4\le b_0\le s/16$. Use endpoint means $w$ of products of four identical interval functions in $[0,1]$, each one up to a linear taper of width $b_0$ and zero outside. We use two choices. The first tapers inside the outer cube. The second equals one on the inner cube enlarged by one layer and tapers to zero in the next $b_0$ layers. For $B_z=-\sum_i w_{zi}L_i$, either choice satisfies
$$
 \sum_z\|B_z f\|_2^2
 \le C n_s\mathcal E\,(\lambda+\beta/(s b_0)).
 \tag{41}
$$
Indeed (35) holds for both products since opposite sides still have deficit $2b$. The adjacent deficit $b$ is half the sum of squared weight differences, at most $Cs^3/b_0$ by counting the taper. Drop the nonpositive Hessian term. In the remaining sum $h_a+2h_o=2\langle X,C(1+B)X\rangle$ in the notation of (4b), so (4c) gives the bound.

Write $H=\sum_z\|\nabla_{I_{z,s}}u_z\|_2^2$ and $E_s=n_s\mathcal E$. Spectral orthogonality gives $\sum_z\|u_z\|_2^2\le H/\Lambda$ and
$$
 H=\sum_z\langle B_z f,u_z\rangle
  +\sum_{z,i\in I_{z,s}}(1-w_{zi})
           \langle\nabla_i f,\nabla_i u_z\rangle
$$
with the first choice of taper. Only $O(s^3b_0)$ translates per link contribute to the last sum. By (41) and Cauchy–Schwarz,
$$
 H^{1/2}\le C\eta E_s^{1/2},\qquad
 \eta=\sqrt{\frac{\lambda+\beta/(s b_0)}{\Lambda}}
          +\sqrt{\frac{b_0}{s}}
 \le C\big(\sqrt{\lambda/\Lambda}+K^{-1/4}\big).
 \tag{42}
$$

Now use the second taper. Integration by parts and (27) give the exact identity
$$
 \begin{aligned}
 \sum_z\int\langle m_{z,R},r_{z,R}(u_z)\rangle\,d\mu
 &=\sum_z\langle B_z f,P_{z,R}u_z\rangle\\
 &\quad-\sum_{z,i\in I_{z,s}\setminus I_{z,R}} w_{zi}
      \langle P_{z,R}\nabla_i f,P_{z,R}\nabla_i u_z\rangle .
 \end{aligned}
 \tag{43}
$$
All derivatives are inside the larger cube, where the spectral expansion converges in the energy norm. Thus this calculation only requires approximation at fixed outer fields. The first sum costs at most $C\eta\sqrt{E_s H}$ by (41). The second has the same bound by the count of links in the taper and contraction of conditional expectation. By (42) the signed contribution at each $R$ is at most $C\eta^2 E_s$ in modulus.

We next prove that at fixed $\beta,K$ the contribution of $\Pi_{z,R}r_{z,R}(h_z)$ is $o(N)$ as $s\to\infty$. At each face site $x$ choose $d=\dim\mathfrak g$ square loops based along a common path. Take $d$ successive sites starting at $x$ in one tangential direction and at each site traverse a plaquette in the other two directions, returning to $x$ along the path. Choose the signs towards the interior of the face. The loops use only $J_{z,R}$, have bounded length and bounded overlap within a face. For their holonomies $U_j$ put
$$
 \kappa_x=\min_{|Z|=1}\sum_{j=1}^d |(1-\operatorname{Ad}_{U_j})Z|^2 .
$$
Telescoping the covariant differences of any face potential $\phi$ around the loops gives $\sum_x\kappa_x|\phi_x|^2\le C\|D\phi\|^2$ with $D$ as in (29). Choose one distinct link of each square off the common path. With the other links fixed and product Haar on the chosen links, the $U_j$ are independent Haar. Whenever the common fixed space is nonzero, its dimension drops almost surely on adding the next holonomy. Indeed the stabiliser of any nonzero vector in that space is a proper closed subgroup by simplicity and has Haar measure zero by connectedness. Thus the Haar probability $p(a)$ of $\kappa_x<a$ tends to zero with $a$.

Let $i$ be the crossing link at $x$ and $v_i=\nabla_i h_z$ in the exterior frame. For the chosen links $J_x$,
$$
 \int_{\kappa_x<a}|v_i|^2\,d\mu
 \le \omega_\beta(a)\left(\|v_i\|_2^2+
           \sum_{j\in J_x}\|\nabla_j v_i\|_2^2\right),
 \qquad \omega_\beta(a)\longrightarrow0 .
 \tag{44}
$$
Indeed their conditional density relative to product Haar lies between $e^{-C\beta}$ and $e^{C\beta}$ by bounded incidence. Under Haar, translate the argument of $v_i$ by a uniform element of a ball of radius $b$ in $G^d$. The integrated squared change is at most $Cb^2\sum_{j\in J_x}\|\nabla_jv_i\|_2^2$ by integration along geodesics. On the exceptional set the translated square integrates in mean to at most $Cb^{-d^2}p(a)\|v_i\|_2^2$. Take $b$ small and then $a$ small. All these links lie in the larger cube, so its exterior is fixed during differentiation.

By the change of variables in (34), $\langle D\phi,r_{z,R}(h_z)\rangle$ pairs $\phi$ with the conditional means of the crossing gradients. Split the sites at $\kappa_x=a$. On the good sites use the loop bound and on the others use $\|\phi\|\le Cs\|D\phi\|$ from (29). Conditional Jensen applies since $\kappa_x$ is exterior measurable. Taking the supremum over $\|D\phi\|\le1$ only now, squaring and summing gives
$$
 \sum_{R,z}\|\Pi_{z,R}r_{z,R}(h_z)\|_2^2
 \le C\left[a^{-1}+s^2\omega_\beta(a)(1+18\beta+\Lambda)\right]E_s .
$$
Indeed each crossing link occurs for at most one inner side at fixed centre. By (1) on the larger cube the mixed squared derivatives of $h_z$ sum to at most $(18\beta+\Lambda)\|\nabla_{I_{z,s}}h_z\|_2^2$, using $\|A_{z,s}h_z\|_2^2\le\Lambda\|\nabla_{I_{z,s}}h_z\|_2^2$. The energies sum to at most $E_s$. Divide by $s^2 E_s$, let $s$ grow and then let $a$ decrease to zero. Since $\sum_{R,z}\|m_{z,R}\|_2^2\le CE_s$ and $N\asymp sE_s$, the asserted $o(N)$ follows.

Write $B_{s,K}(f)$ for the normalised pairing in (40) before taking limits. The outer conditional mean contributes zero to $r_{z,R}$. Hence (28), (42) and (43) give
$$
 B_{s,K}(f)=1+
 \frac1N\sum_{R,z}\sum_{i\notin I_{z,R}}\|(1-P_{z,R})v_i(f)\|_2^2
 -\frac{\lambda}{N}\sum_R V_R+O(\eta^2)+o_{s\to\infty}(1),
 \tag{45}
$$
where $v_i(f)=\nabla_i f$. At fixed $s$ bisection makes the third term tend to zero with $\lambda$. This proves (40).

One may keep the exterior cutoffs of (32) in (40). For sufficiently large fixed $\beta$ insert $g_{z,R}^2$ in each integral, taking $s$ sufficiently large in terms of $\beta$. The proof after (32) bounds the loss in the lower bound from (28) by $C_\delta e^{C_\delta\beta}N/s$. The only new derivative in (43) is on the cutoff. For each $R$ its contribution is at most
$$
 C_\delta\sqrt{H/\Lambda}\,
       \sqrt{s^3\mathcal E/l^3}
 \le C_\delta\eta E_s/\sqrt{\Lambda s l^3}
$$
by the exterior strip count and $|\nabla g|^2\le C_\delta/l^3$. The patch side $l$ is comparable to $s$ at fixed $\beta,\delta$. After summing over $R$ and dividing by $N$, both errors vanish as $\lambda\to0$ and then $s\to\infty$. The bounds on the projected terms persist since $0\le g_{z,R}\le1$.

### The correlation under conditional Langevin evolution

Write $A_z=A_{z,s}$ in this section. For the same eigenfunction $f$ put
$$
 G_{z,R}=\langle(1-\Pi_{z,R})m_{z,R},F_{z,R}\rangle,\qquad
 G_z=\sum_R G_{z,R},\qquad
 \mathcal B(g)=N^{-1}\sum_z\langle G_z,g_z\rangle_\mu .
$$
We have $P_{z,R}G_{z,R}=0$. For $R'>R$ the links read by $G_{z,R'}$ are exterior to the smaller box, including those of its boundary plaquettes since $R'\ge R+2$. Thus the terms in $G_z$ are orthogonal at time zero, even given the exterior of the larger box. At positive time we keep the sum inside the correlation.

Let $U_t^z$ evolve by the Wilson Langevin equation in the larger box with the exterior fixed, starting at $U_0\sim\mu$. With $t=s^2/(K\beta)$ the conclusion (40) holds for
$$
 \mathcal B(g)=\frac1N\sum_z\mathbb E\big[G_z(U_0) f(U_t^z)\big],
 \qquad g_z=(e^{-tA_z}-P_{z,s})f .
 \tag{46}
$$
Indeed take $u_z=(1-e^{-tA_z})f$ and replace $H$ in (42) by $\sum_z\langle A_z f,u_z\rangle$. It bounds both $\sum_z\|\nabla_{I_{z,s}}u_z\|_2^2$ and $t^{-1}\sum_z\|u_z\|_2^2$ since $0\le1-e^{-y}\le\min(1,y)$ for $y\ge0$. This proves (42)–(43) with the same estimates. The proof after (44) applies to $g_z$ since $\|A_z g_z\|_2^2\le (2et)^{-1}\|\nabla_{I_{z,s}} f\|_2^2$ and the energy decreases. The constant part gives zero.

The same proof bounds a general contribution. Write $d_z$ for the gradient in $I_{z,s}$ and suppose, in the order of limits of (40),
$$
 \sum_z\|g_z-P_{z,s}g_z\|_2^2=o(s^2 E_s),\qquad
 \sum_z\left(\|d_zg_z\|_2^2+
      \sum_{i\ne j\in I_{z,s}}\|\nabla_i\nabla_j g_z\|_2^2\right)=O_\beta(E_s).
 \tag{47}
$$
Then $\mathcal B(g)=o(1)$. The gauge part tends to zero by (44) and the crossing count. In (43) centre $g_z$ at $P_{z,s}g_z$ and take taper width $\lfloor a s\rfloor$ with $0<a<1/16$. After summing over $R$ and dividing by $N$, the first term tends to zero by (41) at each fixed $a$. The second is $O_\beta(\sqrt a)$ by the link count. Now let $a$ decrease to zero. This uses only the signed product with the given $m_{z,R}$.

Both bounds in (47) also suffice after applying $e^{-tA_z}$ or $\mathbf1_{(0,1/t)}(A_z)$ to every $g_z$. For the mixed derivatives use (1) and the corresponding spectral bound as in (46). These implications allow a direct check of which proposed slow variables can contribute to (40).

### Local topological charge

Take the unflowed clover density, using the [four oriented squares of Lüscher and Schaefer](https://arxiv.org/pdf/1105.4749#page=15) on the original links. Write $P_{i,j}(x)$ for the based plaquette in signed directions $i,j$ and $\pi_{\mathfrak g}$ for real orthogonal projection onto the Lie algebra. Up to a fixed nonzero normalisation put
$$
 C_{ij}(x)=\sum_{\sigma,\tau=\pm1}\sigma\tau\,
     \pi_{\mathfrak g}P_{\sigma i,\tau j}(x),\qquad
 q_x=\langle C_{12},C_{34}\rangle-\langle C_{13},C_{24}\rangle+
      \langle C_{14},C_{23}\rangle .
$$
All three products are at $x$. This is a smooth local scalar odd under each coordinate reflection through $x$. It need not be integer valued.

Let $Q(a)=\sum_x a_x q_x$ with real deterministic coefficients and all its links in $I_{z,s}$. For periods sufficiently large compared with $s$,
$$
 \|Q(a)\|_2^2+\|d_z Q(a)\|_2^2+
       \sum_{i,j\in I_{z,s}}\|\nabla_i\nabla_j Q(a)\|_2^2
 \le C_\beta\sum_x a_x^2,\qquad
 \|d_z Q(a)\|_2^2\ge c_\beta\sum_x a_x^2 .
 \tag{48}
$$

For the first term split the centres into residue classes modulo three in each coordinate. Work along one axis within a class. Let $M_j$ be the matrix of correlations between the two arrays of densities on planes $3j$ apart with the same transverse index set. Reflection in the midway plane gives $M_j=M_j^*\le0$ for $j\ge1$ up to half the period in separation, by the two reflection inequalities used in (6). For $m$ consecutive planes, testing the variance with identical coefficients on every plane gives
$$
 2\sum_{j=1}^{m-1}(1-j/m)(-M_j)\le M_0.
$$
Take twice as many planes as needed, so $\sum_{j\le m/2}(-M_j)\le M_0$. For arbitrary coefficients on the original planes use $2|\langle a,M_j b\rangle|\le-\langle a,M_j a\rangle-\langle b,M_j b\rangle$ after summing the transverse correlations. The variance is at most three times the sum of the within-plane variances. Iterate along the four axes and sum the finitely many classes. Bounded derivatives and bounded incidence give the other upper bounds.

For the lower bound fix a differentiated link. The conditional density on the bounded neighbourhood read by its derivative is bounded below relative to product Haar by a positive constant at fixed $\beta$. Each summand of $q_x$ uses two plaquettes meeting only at $x$. Its integral over any one of its eight links is zero, since the Haar average of the projected plaquette is zero. Distinct such products have distinct link sets, since the common vertex and the two cycles are determined by the set. After differentiating at the fixed link the surviving terms remain orthogonal under product Haar by integration over a link in the symmetric difference. Each product is nonconstant since the two plaquettes can be varied independently near one. Summing the Haar bounds over the differentiated links proves (48).

Project the family $h_z$ of (40) or $g_z$ of (46) in the energy inner product $\sum_z\langle d_z\cdot,d_z\cdot\rangle_\mu$ onto these linear combinations, allowing different coefficients for every $z$. Write $p_z$ for the projection. By (48), integration by parts and the spectral bound,
$$
 \sum_z\|d_z p_z\|_2^2
 =\sum_z\langle p_z,A_z h_z\rangle_\mu
 \le C_\beta\left(\sum_z\|d_z p_z\|_2^2\right)^{1/2}
                 (\Lambda E_s)^{1/2},
$$
with $g_z$ in place of $h_z$ for (46). Thus even the fraction of energy in the projection tends to zero. Equations (47)–(48) give $\mathcal B(p)=o(1)$. The projection here uses the actual torus law. A projection with coefficients depending on the exterior would require conditional estimates.

### Functions of charges in subboxes

In the concentric cube of the largest side at most $s/2-6$ of the same parity as $s$, take a fixed number $k$ of disjoint site boxes with side lengths comparable to $s$. They may partition this cube. For each box $B_j$ let $Y_{z,j}=|B_j|^{-1/2}\sum_{x\in B_j}q_x$. The charge vector $Y_z$ has bounded second moment by (48). Let $D_z$ be its differential in $I_{z,s}$. For each fixed $M$ and large $s$ we have the matrix inequality
$$
 \mathbb E[D_z D_z^*\,\mathbf1_{\{Y_z\in dy\}}]
 \ge c_{\beta,M}\mathbf1_{[-M,M]^k}(y)\,dy\,\mathbf1_k .
 \tag{49}
$$
Moreover the law of $Y_z$ is the sum of a measure with bounded density and a positive measure of mass $o(1)$ as $s$ grows. Constants may depend on $k$ and the side ratios.

To prove this, in each $B_j$ of volume $m$ choose at least $cm$ disjoint blocks of fixed size at distance at least four from its boundary, separated so that no plaquette or density meets two sets of variable links. Leave the internal links of each block free and condition on the others. The conditional laws are independent with densities bounded below relative to product Haar at fixed $\beta$. In each block choose a central link $e$ far enough inside that all terms meeting $e$ read only internal links. The contribution to $\sqrt m Y_{z,j}$ from all terms meeting the block has a nonzero derivative in $e$ somewhere by the Haar orthogonality in (48). This derivative is independent of the fixed links. On a fixed product of coordinate intervals a derivative along one coordinate of $e$ is therefore bounded above and below by positive constants. Keeping all other coordinates in smaller fixed intervals gives an image interval of fixed length common to these coordinates, with centre allowed to depend on the exterior. Indeed all first derivatives are bounded uniformly in the exterior.

Changing that coordinate gives a component of each block law of fixed mass $p>0$ on which the contribution is uniform on this interval and the squared gradient in the chosen link is bounded below. Use independent mixture choices. Condition further on these choices and the unsuccessful blocks. Except on an event of probability $o(1)$ each box has at least $c'm$ successful blocks by the binomial bound. Then $D_z D_z^*\ge c''\mathbf1_k$ since the chosen links in each box affect only that coordinate. Given this conditioning the centred coordinates are independent sums of uniforms divided by $\sqrt m$. For $l$ successes, the characteristic function of the sum divided by $\sqrt l$ is $\operatorname{sinc}(at/\sqrt l)^l$ with fixed half-width $a$. It converges in $L^1$ to $e^{-a^2t^2/6}$ by the Gaussian bound near zero in the argument of the sinc and, elsewhere, the strict bound below one and integrability of its square. Since $c'm\le l\le m$, Fourier inversion gives a uniform density bound and a positive lower bound on each fixed compact set after centring. The conditional mean stays in a fixed compact set with probability at least $1/2$ by Jensen and (48). This proves both assertions.

We claim that after extraction along the sequence in (39), for all smooth functions $p_z=p_z(Y_z)$ with deterministic coefficients and $\sum_z\|d_zp_z\|_2^2\le E_s$,
$$
 \lim_{s\to\infty}\limsup_{\lambda\to0}
       \frac1{E_s}\left|\sum_z\langle d_z f,d_z p_z\rangle_\mu\right|=0 .
 \tag{50}
$$
This includes the untruncated square of the total charge and products of charges in different boxes.

Choose the eigenfunctions to be translation eigenvectors, possible since the finite translation group commutes with $L$. Use complex functions if needed, conjugating the first entry in the inner products. Take real parts in (40) and (45), applying the bounds to the two parts separately. Normalise $\mathcal E(f)$ to the number of sites. Then the sum of the four link energies at each site is one. By (1) and translation invariance the sum of the mixed squared derivative norms for these four rows is at most $18\beta+\lambda$. The diagonal ones are bounded too by the integrated Bochner identity and the Hessian row bound $24$.

For each of the four links $i$ at zero, condition $v_i(f)$ in a fixed frame on the links of a fixed finite neighbourhood $D$ of $i$. These conditional means are bounded in $H^1$ of product Haar on $D$. Indeed their derivatives are the conditional means of the derivatives plus the conditional covariance with the corresponding score $\beta\nabla_j S$, bounded linkwise by $6\beta$. The marginal density on $D$ is bounded above and away from zero uniformly in the periods by bounded incidence, and its log derivatives satisfy the same score bound. Extract on increasing neighbourhoods so that the densities converge uniformly and the conditional means converge strongly in $L^2$ by compactness. Their limits are consistent by testing against functions of the smaller neighbourhoods. They are therefore conditional expectations of a single $L^2$ vector $v_i^*$ per direction under the limiting law, by the bounded martingale theorem.

For real $p_z$ with $e_z=\|d_z p_z(Y_z)\|_2>0$, subtract its Lebesgue mean on $[-M,M]^k$. Equation (49) and the Poincaré inequality on this cube bound $\int_{[-M,M]^k} |p_z(y)|^2\,dy$ by $C_{\beta,M}e_z^2$. Applying the density bound there and (48) on the complement gives, for $L>0$,
$$
 \mathbb P\{|p_z(Y_z)|>L e_z\}\le C/M^2+C_{\beta,M}/L^2+o_s(1).
$$
Clip the profile at $\pm L e_z$. The gradient of the difference is supported on this event and its $L^2$ norm is at most $e_z$. At fixed $s$ condition each $v_i(f)$ on a finite neighbourhood containing the charges and translate the link to zero. The translation phase disappears in the squared norm. Strong $L^2$ convergence and uniform convergence of the marginal densities allow the exceptional event to vary with the period. Conditional Jensen bounds the upper limit of the integral of its squared norm there by the supremum of the integrals of $|v_i^*|^2$ on sets of the indicated probability. This tends to zero by absolute continuity, first choosing $M$ and then $L$ large. Since at most $4n_s$ links occur per box and $\mathcal E$ equals the number of translates, Cauchy–Schwarz makes the contribution of the discarded derivatives to (50) arbitrarily small.

For the clipped profiles use $d_z f=d_z h_z+d_z u_z$ from (40). Integration by parts against $h_z$ costs at most $L\sqrt\Lambda E_s$ since $\sum_z\|A_z h_z\|_2^2\le\Lambda E_s$. The other term costs $C\eta E_s$ by (42). Take $\lambda\to0$ and $s\to\infty$ at fixed $M,L,K$, then increase $K$. This proves (50), also for complex profiles by taking the two parts separately. The uniform bound extends to the energy closure by approximation.

Every charge is strictly inside every inner cube. Consequently $P_{z,R}p_z$ reads only $J_{z,R}$, its gradient there is $r_{z,R}(p_z)$, and that gradient is orthogonal to gauge variations by invariance. Hence the exact signed identity
$$
 \begin{aligned}
 \langle (1-\Pi_{z,R})m_{z,R},r_{z,R}(p_z)\rangle_\mu
 &=\lambda\langle f,P_{z,R}p_z\rangle_\mu\\
 &=\langle d_zf,d_zp_z\rangle_\mu
       -\lambda\langle f-P_{z,R}f,p_z-P_{z,R}p_z\rangle_\mu .
 \end{aligned}
 \tag{51}
$$
The last term summed over $z$ costs at most $\lambda(n_R\mathcal E E_s)^{1/2}/\sigma_R$ by the conditional gap. Since $N$ is comparable to the number of inner sides times $E_s$, (50) gives $\mathcal B(p)=o(1)$ in the same limits.

In particular take $H_z$ to be the low spectral part in (40) or the Langevin evolution in (46). Let $p$ be its energy projection onto functions of $Y_z$, separately at each $z$, in the actual torus law. The projection exists modulo constants by taking the closure of these gradients, with the ordinary finite-volume gap giving representatives. Its energy is at most $E_s$. We obtain
$$
 \mathcal B(H)=\mathcal B(H-p)+o(1).
 \tag{52}
$$
The remainder is energy orthogonal to all functions of this charge vector. The number of boxes is fixed and the profiles are independent of the exterior.

### Spectral weight and charge sectors

Here is a bound on the boundary observable itself. Write $M_s$ for the number of inner sides and $\|\cdot\|_\oplus$ for the direct sum of $L^2(\mu)$ over $z$. For any cutoff $a>0$,
$$
 \big\|\big(\mathbf1_{(0,a]}(A_z)G_z\big)_z\big\|_\oplus
 \le C M_s\sqrt{E_s}\,\sqrt{\lambda+\beta/s^2+a}.
 \tag{53}
$$
Indeed pair with an arbitrary family $v_z$ in this spectral subspace. Apply (43) with width $\lfloor s/16\rfloor$. By (41) and contraction of conditional expectation the two sums at each $R$ cost at most $C\sqrt{E_s}(\sqrt{\lambda+\beta/s^2}\|v\|_\oplus+\|dv\|_\oplus)$ together. For the gauge part the crossing count and the face Dirichlet inequality give
$$
 \sum_{z,R}\|\Pi_{z,R}r_{z,R}(v_z)\|_2^2\le Cs^2\|dv\|_\oplus^2 .
$$
Use $\sum_{z,R}\|m_{z,R}\|_2^2\le CE_s$, $M_s\asymp s$ and $\|dv\|_\oplus\le\sqrt a\|v\|_\oplus$ before taking the dual norm. The same proof applies to $e^{-tA_z}G_z$ with $a=1/(2et)$. For $a=K\beta/s^2$ the squared norm divided by $M_s^2 E_s$ tends to zero in the ordered limits. The norm bound is still of order $\sqrt{\beta E_s}$ at fixed $K$ in the cutoff limit, and pairing with a vector of norm of order $s\sqrt{E_s/\beta}$ can still give order $N$.

Let $T_z$ now be any measurable sector label read strictly inside every inner cube, possibly also using the exterior of the larger cube. Include this exterior in the conditioning and write $P_T$ for conditional expectation given it and the label, acting separately for each $z$. Then
$$
 \|P_T G\|_\oplus\le C M_s\sqrt{E_s}\,\sqrt{\lambda+\beta/s^2}.
 \tag{54}
$$
For a test function of the label and the exterior, $P_{z,R}$ of the test function varies inside the large cube only through $J_{z,R}$. Its derivative there is the conditional covariance with $F_{z,R}$ and is orthogonal to the gauge directions by the change of variables in (34). Thus only the first sum in (43) remains. This proves (54) first for bounded test functions, then by density. No smoothness of the label is required.

In particular one can round the interior clover charge and retain all values of the resulting integer. For $H$ as in (52), the between-sector and within-sector contributions are exactly
$$
 \mathcal B(H)=N^{-1}\langle P_T G,P_T H\rangle_\oplus+
          N^{-1}\langle(1-P_T)G,(1-P_T)H\rangle_\oplus .
 \tag{55}
$$
A nonvanishing first term requires $\|P_T H\|_\oplus^2$ at least of order $s^2E_s/\beta$ along a subsequence. This is an $L^2$ projection, distinct from the energy projection in (52). At fixed volume every integer-valued function of finite energy is constant almost everywhere. Indeed applying the Sobolev chain rule to $\sin(2\pi u)/(2\pi)$ for such a function $u$ gives zero gradient for $u$, and the link space is connected with strictly positive density. Thus a nonconstant rounded charge must be treated in $L^2$. The estimate leaves open the size of the slow conditional means and the signed pairing within sectors.

There is a stronger conclusion for the odd sector without conditioning on the exterior. Take any real gauge-invariant label $T_z$ supported strictly inside the smallest inner cube and odd under each of its four coordinate reflections. The same observable is translated to all centres. This includes the charge on the concentric cube and its symmetric rounding. Denote $L^2$ projection onto odd functions of this label alone by $P_-$. Then
$$
 \|P_-G\|_\oplus\le C M_s\sqrt{\lambda E_s}.
 \tag{56}
$$
Indeed take arbitrary odd profiles $p_z=p_z(T_z)$. The first equality of (51) holds by conditioning even for bounded measurable profiles, since only the smooth density is differentiated, and then by $L^2$ approximation. For fixed $R$ each $P_{z,R}p_z$ is supported on $J_{z,R}$ and is still odd in all four reflections about its centre. Use the reflection argument of (48) with spacing $s+4$ and the arrays of all the profiles at every transverse position. The finite Gram matrices suffice since there are only finitely many profiles at each volume. In each direction group the centres by residue after splitting the period into intervals of length at most one eighth of the period, so twice the required number of equally spaced planes fits. There are $O(s^4)$ classes altogether. Thus
$$
 \left\|\sum_z P_{z,R}p_z\right\|_2^2
 \le C s^4\sum_z\|P_{z,R}p_z\|_2^2
 \le C s^4\|p\|_\oplus^2 .
$$
Summing the signed identity before applying Cauchy–Schwarz, and using $\lambda\|f\|_2^2=\mathcal E$, gives (56). At fixed $s$, $\|H\|_\oplus^2\le E_s/\sigma_s$ by the outer conditional gap. Hence $N^{-1}\langle P_-G,P_-H\rangle_\oplus$ tends to zero already as $\lambda\to0$.

The part still to estimate in (40) is the signed correlation orthogonal to the deterministic charge profiles in (52). In the separate decomposition (55), (56) leaves the reflection-even functions of charge and the dependence on the exterior, as well as the within-sector correlation.

## A correlation inequality on the whole torus

Choose one direction as time and let $V$ count the spatial sites. Take $m\ge3$. Write $Z_j$ for the Wilson partition function at time period $j$, keeping the spatial periods fixed. On the torus of length $2m$ let $S_i$ be the sum of the real normalised plaquette traces across the cut from time $i$ to $i+1$. Set
$$
 X_i=e^{-\beta S_i},\qquad
 D_m=2\log Z_{2m}-\log Z_{4m},\qquad
 B_m=\log\frac{\mathbb E_{2m}[X_0X_m]}{(\mathbb E_{2m}X_0)^2}.
$$
For a bounded complex function $F$ write $\operatorname{osc}F=\sup_{u,v}|F(u)-F(v)|$. Bounded gauge-invariant functions $F,G$ of the spatial links on opposite slices satisfy
$$
 |\operatorname{Cov}_{2m}(F_0,G_m)|
 \le\frac{\operatorname{osc}F\,\operatorname{osc}G}{2}
            \sqrt{1-e^{-2D_m}}
 \le\operatorname{osc}F\,\operatorname{osc}G\sqrt{B_m}.
 \tag{57}
$$
Here $\operatorname{Cov}(F,G)=\mathbb E(FG)-\mathbb E F\,\mathbb E G$. In particular $B_m$ uses a single reflected pair of gauge-invariant observables in the original measure.

Let $T_a$ be the one-step transfer with coupling $a\ge0$ on the crossing plaquettes and $\beta$ on the two spatial half weights. We use [Wilson transfer positivity](https://doi.org/10.1007/BF01614090). In temporal gauge the crossing kernel is the product of $e^{a\operatorname{Re}\operatorname{tr}(UV^*)}$ on corresponding links, positive definite by the exponential series. Integrating the time links averages over spatial site gauges. This compresses the convolution to the invariant subspace, and the two spatial weights act by the same positive multiplication on both sides. With $T=T_\beta$ we have $Z_j=\operatorname{Tr}T^j$. The continuous strictly positive kernel gives a simple largest eigenvalue $\lambda_0$ and the remaining eigenvalues $\lambda_i$ are nonnegative.

For two copies let $P_\pm$ be the symmetric and antisymmetric projections, $W=T^m\otimes T^m$ and $\Delta F=F\otimes1-1\otimes F$ for the multiplication operators. Exchanging the two copies in the trace joins their time circles. Thus
$$
 \operatorname{Tr}P_\pm W^2=\tfrac12(Z_{2m}^2\pm Z_{4m}),
 \qquad
 2Z_{2m}^2\operatorname{Cov}_{2m}(F_0,G_m)
 =\operatorname{Tr}(\Delta F\, W\,\Delta G\, W).
$$
Each difference exchanges the two subspaces. Apply Hilbert–Schmidt Cauchy–Schwarz to the two terms of the trace with one factor $P_+W$ and one $P_-W$ each. Since $\|\Delta F\|\le\operatorname{osc}F$, this proves the first bound in (57).

The Wilson action gives two useful forms of the second bound. Inserting $X_i$ removes exactly the crossing plaquettes, so $T_0$ has kernel $d(U)d(U')$ with $d$ the spatial half weight. Put $H_a=T^{(m-1)/2}T_aT^{(m-1)/2}$ and $Z(a,b)=\operatorname{Tr}(H_aH_b)$. This last partition function has couplings $a,b$ at the two cuts. Since $H_\beta=T^m$ and $H_0$ is positive of rank one,
$$
 e^{-B_m}=\frac{Z(0,\beta)^2}{Z(0,0)Z(\beta,\beta)}
 \le\frac{\lambda_0^{2m}}{Z_{2m}} .
$$
Here $\operatorname{Tr}(H_0 T^m)\le\lambda_0^m\operatorname{Tr}H_0$ and $(\operatorname{Tr}H_0)^2=\operatorname{Tr}H_0^2$. Writing $q_i=\lambda_i/\lambda_0$ and using $1\le\sum_i q_i^{4m}\le\sum_i q_i^{2m}$ gives
$$
 \log\Big(1+\sum_{i>0}q_i^{2m}\Big)\le D_m
 \le2\log\Big(1+\sum_{i>0}q_i^{2m}\Big)\le2 B_m .
 \tag{58}
$$
This proves (57). Differentiating $\log Z(a,b)$ in both couplings gives the signed formula
$$
 B_m=\int_0^\beta\!\!\int_0^\beta
           \operatorname{Cov}_{a,b}(S_0,S_m)\,da\,db,\qquad
 \sqrt{1-e^{-B_m}}\le\int_0^\beta
           \sqrt{\operatorname{Cov}_{a,a}(S_0,S_m)}\,da .
 \tag{59}
$$
Indeed $H_a/\|H_a\|_{\rm HS}$ traces a curve of unit vectors with squared speed $\partial_a\partial_b\log Z(a,b)|_{b=a}$. Its endpoint inner product is $e^{-B_m/2}$. Thus the length controls the angle and hence $\sqrt{1-e^{-B_m}}$. In fact $\sqrt{1-e^{-B_m}}$ can replace $\sqrt{B_m}$ in (57) since $1-e^{-4B_m}\le4(1-e^{-B_m})$.

### A criterion at one size

Let $Z(l;\mathbf b)$ have period $l$ in one direction and the three periods $\mathbf b$ in the others. Define
$$
 x(l;\mathbf b)=\frac{Z(l;\mathbf b)^2}{Z(2l;\mathbf b)}-1 .
$$
At the given coupling suppose that for one integer $L\ge12$ divisible by four,
$$
 x_* = x(L/2;L,L,L)\le1/48 .
 \tag{60}
$$
Then all periodic boxes have the same local limit as their shortest period tends to infinity. In the gauge-invariant reflection space the vacuum is simple and
$$
 m_{\rm lat}\ge \frac2L\log\frac1{42 x_*} .
 \tag{61}
$$
We use the limiting interpretation for $x_*=0$.

For fixed transverse periods put $a_i=\lambda_i^l$. Squaring the sum over unordered pairs gives
$$
 \frac{x(2l;\mathbf b)}{1+x(2l;\mathbf b)}
 =\frac{2\sum_{i<j}a_i^2a_j^2}{(\sum_i a_i^2)^2}
 \le \tfrac12 x(l;\mathbf b)^2 .
$$
Thus $x(2l;\mathbf b)\le f(x(l;\mathbf b))$ with $f(x)=x^2/(2-x^2)$ for $x<1$.

The pressure $P$ (log partition function divided by the number of sites) decreases in each separate period since $(\operatorname{Tr}T^l)^{1/l}$ decreases and the Wilson transfer is positive in every direction. For $r\le y\le2r$ and the other two periods $b,c$,
$$
 \begin{aligned}
 \log(1+x(r/2;y,b,c))
 &=r ybc\,[P(r/2;y,b,c)-P(r;y,b,c)]\\
 &\le 2r^2bc\,[P(r/2;r,b,c)-P(r;2r,b,c)]\\
 &=2\log(1+x(r/2;r,b,c))+\log(1+x(r;r,b,c)).
 \end{aligned}
 \tag{62}
$$
Insert $P(r;r,b,c)$ for the last equality, interchanging the first two directions in the second difference. Increasing one transverse period from $r$ to any such $y$ therefore replaces an upper bound $x$ by
$$
 h(x)=(1+x)^2(1+f(x))-1=\frac{4x+3x^2}{2-x^2}.
$$

For $r=2^j L$ let $d_r$ be the largest $x(r/2;\mathbf b)$ with every $b_i$ between $L$ and $r$. Starting at $d_L=x_*$, apply (62) only to the periods exceeding $r$, starting those periods at $r$. With $h^{\circ3}$ denoting three iterations,
$$
 x(r/2;\mathbf b)\le h^{\circ3}(d_r)\le9d_r
 \quad(L\le b_i\le2r),\qquad
 d_{2r}\le f(h^{\circ3}(d_r))\le42d_r^2 .
 \tag{63}
$$
Indeed $h(x)/x$ increases and $h^{\circ3}(1/48)<3/16$, while $f(9x)\le42x^2$ for $0\le x\le1/48$. Thus $d_r\le(42x_*)^{r/L}/42$. In particular for every $\mathbf b$ in (63),
$$
 \sum_{i>0}q_i^{r/2}\le x(r/2;\mathbf b)
 \le \frac9{42}(42x_*)^{r/L}.
$$
The first inequality follows by dividing by the leading eigenvalue and using $q_i^r\le q_i^{r/2}$. Taking the $2/r$ power gives $q_1\le(42x_*)^{2/L}$ since $r=2^jL$.

For a bounded insertion $F$ occupying $w$ time steps, its transfer kernel is bounded in modulus by $\|F\|_\infty$ times the kernel of $T^w$. Its norm after division by $\lambda_0^w$ is thus at most $\|F\|_\infty$. Whenever the other three periods lie in $[L,2r]$ and the complementary interval has length at least $r/2$, its normalised transfer differs from the vacuum projection in trace norm by at most the last displayed bound. This also bounds the error in the normalised partition function. Hence changing one period between $r$ and $2r$ in this range changes any fixed local expectation by $O_F((42x_*)^{r/L})$ for large $r$. To compare an arbitrary box to a cube, reduce every side exceeding $r$ to $r$ in descending dyadic scales, starting with $r$ such that the largest side belongs to $(r,2r]$. Stop at the largest dyadic scale $2^jL$ at most the shortest original side. At most four changes per scale give a summable error tending to zero. The same comparison between successive cubes proves convergence.

For two fixed insertions with $n$ empty steps between them, take the limit along cubes with time chosen along the separation. Replacing the complementary transfer by the vacuum projection and subtracting the product leaves only the excited transfer on the $n$ steps. Its norm is at most $(42x_*)^{2n/L}$. This gives the corresponding exponential covariance bound with prefactor $\|F\|_\infty\|G\|_\infty$. The spectral argument after (5) gives (61) and simplicity.

For the plane observable in (57) take $V=L^3$, $m=L/4$. By (58) a sufficient condition for (60) is
$$
 \frac{\operatorname{Cov}_{2m}(X_0,X_m)}
      {(\mathbb E_{2m}X_0)^2}
 \le \sqrt{49/48}-1 .
 \tag{64}
$$
There is also a signed criterion using only plaquette means at uniform coupling. Let $p_j(b)$ be the mean real normalised plaquette trace averaged over all $6jV$ plaquettes at coupling $b$. Differentiating the two periodic partition functions and using their value one at zero gives
$$
 \log(1+x_*)=3L^4\int_0^\beta\big(p_{L/2}(b)-p_L(b)\big)\,db .
 \tag{65}
$$
The open estimate at weak coupling is to bound (65) by $\log(49/48)$ for one $L$ depending on $\beta$. By (58) and (60), failure of a positive physical gap along periodic cubes would force $2B_{L/4}\ge D_{L/4}>\log(49/48)$ for every such $L$. This criterion leaves the uniform Langevin gap as a separate question.

### Prescribing the boundary field

Put $m=L/4$ and write $K_n$ for the kernel of $T^n$ and $f_n(A)=K_n(A,A)/Z_n$ for the density of a spatial slice. Prescribe the same field $A$ at times zero and $m$. The ratio of the joint density to the product of the marginal densities is
$$
 R_A=\frac{Z_{2m}K_m(A,A)^2}{K_{2m}(A,A)^2},\qquad
 \sqrt{1+x_*}\le\frac{Z_{2m}}{\lambda_0^{2m}}\le R_A\;.
 \tag{65.1}
$$
Indeed $T^{2m}\le\lambda_0^mT^m$ gives the diagonal inequality by testing against approximate point masses. Thus $R_A\le\sqrt{49/48}$ for one $A$ suffices for (60). Prescribing $A=1$ keeps the plaquettes adjacent to the slice. The [free boundary construction](FREE_BOUNDARY_CONDITION.tex#L73) omits plaquettes crossing a wall.

The periodic normalisation can be retained using only two independent fields $X,Y$ of density $K_m(A,x)^2/K_{2m}(A,A)$, the midpoint law with both ends fixed to $A$. Put
$$
 C_A(x,y)=\frac{K_m(A,A)K_m(x,y)}{K_m(A,x)K_m(A,y)}-1\;.
$$
This kernel is positive semidefinite by the Schur complement at $A$. Cancelling the densities gives $R_A=\mathbb E(1+C_A(X,Y))^2$. Thus
$$
 \mathbb E C_A(X,Y)^2\le R_A-1\le
 2\sqrt{\mathbb E C_A(X,Y)^2}+\mathbb E C_A(X,Y)^2\;.
$$

#### Joining two intervals with the same boundary

For an interval of length $t$ let $\mu_t(dx)=K_t(A,x)^2\,dx/K_{2t}(A,A)$. Write $C_t$ for the kernel $C_A$ above with $m=t$, acting on $L^2(\mu_t)$, $P$ for projection onto constants and $Q=1-P$. Then at fixed spatial volume,
$$
 \|C_{2t}\|_{\rm HS}^2
 \le\frac{\|C_t Q\|^2\,\|C_t Q\|_{\rm HS}^2}
          {\|(P+C_t)1\|_2^4}
 \le \|C_t\|_{\rm HS}^4\;.
 \tag{65.1a}
$$
Indeed put $B=P+C_t$ and $v=B1$. The semigroup law gives
$$
 1+C_{2t}(x,y)=\frac{B^2(x,y)}{v(x)v(y)},\qquad
 d\mu_{2t}=\frac{v^2}{\|v\|_2^2}\,d\mu_t\;,
$$
where $B^2(x,y)$ is the kernel of the operator square. Thus multiplication by $v/\|v\|_2$ conjugates $C_{2t}$ to $(B^2-v\otimes v)/\|v\|_2^2=C_t Q C_t/\|v\|_2^2$. Since $C_t\ge0$, $\|v\|_2\ge1$, proving the bound. This cancels the entire constant component at the join. Spatial enlargement in (60) changes the operator.

#### The response of a plaquette to a wall

Write $\ast$ for an unrestricted slice and $ij$ for the conditions at $0,m$ respectively. With independent plaquette couplings the local form of the [lattice action sum rule](https://arxiv.org/abs/hep-lat/9504016) gives
$$
 \partial_{\beta_p}\log R_A
 =\langle s_p\rangle_{AA}-\langle s_p\rangle_{A*}
  -\langle s_p\rangle_{*A}+\langle s_p\rangle_{**}\;,
$$
where $R_A$ is the ratio of the joint density to the two marginal densities. This follows by differentiating the four partition functions. We keep the subtraction intact by reflecting at the two middle slices.

Take uniform coupling and $L$ divisible by eight. Let $P_{ij}$ be the joint law on the slices at $\pm m/2$ and $P=P_{A*}$. Given the middle slices the two halves are independent. Reflection identifies their integrals for matching conditions. Writing $u,v$ for a half integral with and without the central field fixed to $A$, including half the action on the cuts, the densities of $P_{AA},P,P_{**}$ are proportional to $u^2,uv,v^2$. Their normalising integrals give $\int\sqrt{dP_{AA}\,dP_{**}}=R_A^{-1/2}$. Thus with relative entropy in nats,
$$
 \log R_A=D(P\|P_{AA})+D(P\|P_{**})\;.
 \tag{65.1b}
$$

Reveal first the three coordinate circles through the origin in each middle slice, denoting their union by $W$. Continue in the order before (65u), taking the first two links at each remaining vertex in perpendicular directions. The first has conditional Haar law by a gauge change at the new vertex. Each subsequent link $e$ completes a plaquette since one earlier link there is perpendicular to $e$ and the opposite corner precedes both neighbours. Use its based holonomy $H$ in place of $U_e$, a change preserving Haar measure given the past.

For the same past let $p,q$ be the conditional densities of $H$ under $P,Q$ respectively, where $Q=P_{AA}$ or $P_{**}$. Write $\mathbb E_P$ for averaging the past in the one-wall law. Then
$$
 \log R_A=E_W+\sum_{Q,e}\mathbb E_P D(p\|q),
 \qquad 0\le E_W\le C_{\beta,G}e^{-c_{\beta,G}L}\;.
 \tag{65.1c}
$$
Indeed apply the chain rule to (65.1b), summing over the two $Q$ and the links completing plaquettes. The contribution $E_W$ obeys the estimate for the circles after (65.2) on both slices simultaneously. Neither the internal site gauges nor the convolution integrations change a prescribed field.

##### A bound with a source of bounded strength

With the real normalised Hilbert–Schmidt product put
$$
 Z_p(z)=\int e^{\langle z,H\rangle}p(H)\,dH,\qquad
 M_p(z)=\nabla\log Z_p(z),\qquad b_p(z)=Z_p(z)/Z_1(z)\;,
$$
where $1$ denotes Haar density. Thus $M_p(z)$ is the mean holonomy in the presence of a source on a single plaquette. To choose the source use the six plaquettes incident to $e$. Orient and base them so the new link comes first. If $H=U_e B$ and the other three links of an incident plaquette have product $B_j$, then
$$
 a=\beta\sum_{j=1}^6 B_j^* B,\qquad
 \langle a,H\rangle=\beta\sum_{j=1}^6\operatorname{Re}\operatorname{tr}(U_e B_j),
 \qquad \|a\|\le6\beta\;.
$$
Denote by $\nu_p,\nu_q$ the laws of $a$ given the same past in the two ensembles. Define $w(a)$ as the logarithmic mean of $b_p(a),b_q(a)$, that is, their difference divided by the difference of their logarithms, with the common value at equality. Then
$$
 \begin{aligned}
 S_e(Q)&=\int w(a)\int_0^1\!
  \langle a,M_p(ta)-M_q(ta)\rangle\,dt\,d(\nu_p-\nu_q)(a)
     =\|p-q\|_2^2\;,\\
 \frac{e^{-12\beta}}{2}\sum_{Q,e}\mathbb E_P S_e(Q)
 &\le\log R_A-E_W
 \le\frac{e^{12\beta}}{2}\sum_{Q,e}\mathbb E_P S_e(Q)\;.
 \end{aligned}
 \tag{65.1d}
$$

Indeed, conditioning on all other links and then integrating them gives
$$
 p(H)-q(H)=\int\frac{e^{\langle a,H\rangle}}{Z_1(a)}\,d(\nu_p-\nu_q)(a)\;.
$$
Pair with $p-q$ to obtain the integral of $b_p-b_q$. The integral in $t$ in (65.1d) equals $\log b_p(a)-\log b_q(a)$. The entropy bounds now follow from Taylor's formula for $x\log x$ since both densities lie between $e^{-12\beta}$ and $e^{12\beta}$. Every $B_j^*B$ is a closed holonomy at the base of $H$. The pairing is invariant under common changes of frame in the two fields sharing the past.

For an exact squared response formula take $H$ of density $p$ and an independent standard Gaussian $\xi$ in the real matrix space. With $Y_s=sH+\sqrt{s}\,\xi$ we have
$$
 D(p\|q)=\frac{1}{2}\int_0^\infty
    \mathbb E_{p,\xi}\|M_p(Y_s)-M_q(Y_s)\|^2\,ds\;.
$$
Indeed the density ratio for $Y_s$ is $Z_p/Z_q$ since $\|H\|=1$. Differentiate the mean log ratio and integrate by parts in $\xi$. Using $\mathbb E_p[H\mid Y_s]=M_p(Y_s)$ and $\Delta\log Z_p=1-\|M_p\|^2$, and the latter formula for $q$, gives the integrand including the factor $1/2$. The log ratio is bounded, the derivatives in the source are bounded, and the mean tends to zero at zero. At infinity $Y_s/s$ converges to $H$ in probability, so lower semicontinuity and data processing give convergence of the entropy to $D(p\|q)$.

Denote the sum of these squared response integrals, without the factor $1/2$ and averaged over the past as in (65.1c), by $\mathcal I_A$. Then $\mathcal I_A=2(\log R_A-E_W)$. If $A$ is sampled from $f_{2m}$, the mean of $D(P\|P_{**})$ alone is the mutual information between $U$ and the middle slices. This dominates $I(U;V)$ by separation, so this single term already gives an upper bound in (65a).

The [Wilson loop and plaquette profile](https://arxiv.org/abs/1302.3633) measures a vacuum-subtracted trace. Here both means use a common history and source. At fixed $\beta$ a mean $o(L^{-3})$ for $S_e(Q)$, averaged over the links and histories, would suffice for (60).

#### The scale required for any prescribed field

Let $P(r)$ denote the log partition function per site on a cube of side $r$. With $D(r,s)=r^4(P(r)-P(s))$, for every integer $S\ge L$ we have
$$
 \frac{D(L,S)}{30}\le\min_A\log R_A
 \le \log(1+x(m;L,L,L))\le128 D(m,L)\;.
 \tag{65.2}
$$
For the upper bound integrate the identity
$$
 f_{2m}(A)\sqrt{R_A}=\frac{Z_m}{\sqrt{Z_{2m}}}f_m(A)\;,
$$
and use separate period monotonicity. The log ratio in the middle is $2mL^3$ times the pressure difference between time periods $m,2m$.

For the lower bound lengthen the four periods from $L$ to $S$ one at a time. Let $d_i$ be the pressure drop after $i$ changes, multiplied by $L^4$, and set $a=\log(1+x_*)$. With all transverse periods fixed, the pressure drop from $L$ to $S$ is at most that from $L/2$ to $L$. Indeed the log partition function at period $t$ is $t\log\|T\|+k(t)$ with $k$ nonnegative and decreasing. Since $a=L^4[P(L/2;L,L,L)-P(L)]$, reducing the other periods to $L$ in the pressure at $L/2$ gives $d_{i+1}-d_i\le a+d_i$. Thus $D(L,S)\le15a$, and (65.1) gives (65.2).

The upper bound on $\min_A\log R_A$ still holds with an additive $O_\beta(e^{-c_\beta L})$ if the three coordinate circles through the origin are prescribed to be identity. Indeed integrate the density identity only over the remaining links. By the proof of (72i) without a phase indicator, at either period the density on the three circles differs uniformly from one by $O_\beta(e^{-c_\beta L})$. Keep the middle $L-2$ links of each circle free in the convolution estimate. No plaquette meets two of these links and site gauges at the internal vertices preserve the slice law. This fixes all three winding holonomies without requiring the local curvature to vanish.

Apply the [native pressure estimate](INFINITE_VOLUME.tex#L3408) on the bare coupling sequence of the infinite-volume manuscript. Write $B$ for its blocking factor, $h_K=uB^{-K}$ and $N_j=2B^{p+K-j}$ for fixed sufficiently large $p$. If the index $j$ determined by $L\le N_j<BL$ satisfies $j,K-j\to\infty$, then
$$
 c\log j\le\min_A\log R_A\le C\log j\;.
 \tag{65.3}
$$
Indeed $D(N_j,B^2N_j)\asymp\log j$ by the [two bounds before subtraction](INFINITE_VOLUME.tex). The inverse coupling at the stop is comparable to $j$, its logarithm is $h$, the terminal side is $O(h^2)$ and the leading lower coefficient after subtraction is $d(1-3B^{-8})/2>0$, with $d=\dim G$. The pressure difference is unchanged by the extensive shift of the action. In (65.2) use
$$
 D(L,B^2N_j)\ge B^{-4}D(N_j,B^2N_j),\qquad
 D(m,L)\le(m/N_{j+2})^4 D(N_{j+2},N_j)\;,
$$
by period monotonicity and $N_{j+2}\le m$, since $B\ge65$. For bounded $L$ the lower bound in (65.2) still diverges by choosing instead $K-j=\lfloor(\log_B\log K)/8\rfloor$, since $(L/N_j)^4\log j\to\infty$. Thus no prescribed field can satisfy the smallness condition after (65.1) with $Lh_K\to0$. For $Lh_K$ in a fixed compact subinterval of $(0,\infty)$ the fixed-$j$ upper estimate gives only $\min_A\log R_A=O(1)$.

In fact on the same compact interval of physical sizes, for $L$ divisible by eight,
$$
 \mathbb E_{A\sim f_{2m}}\exp(\mathcal I_A/4)
 \le\mathbb E_{A\sim f_{2m}}\sqrt{R_A}
 =\frac{Z_m}{\sqrt{Z_{2m}}}\le C\;.
 \tag{65.3a}
$$
The last bound follows from the upper pressure comparison in (65.2) with $N_{j+2}\le m$ as above. Thus the mean integrated squared response per plaquette is $O(L^{-3})$ by Jensen, uniformly in the cutoff. This gives neither a small constant for (60) nor a bound for the exceptional prescribed field $A=1$.

#### The identity boundary

For the Wilson action of the fixed faithful representation there is an $\epsilon>0$ such that, uniformly for $12\le L\le\beta^\epsilon$ divisible by four and $\beta$ sufficiently large,
$$
 \frac{d}{2}\log\beta-C\log L
 \le \log R_1\le \frac{3d}{2}\log\beta+C\log L\;.
 \tag{65.4}
$$
In particular $\epsilon$ can be chosen so that $\log R_1\asymp\log\beta$ throughout this range.

Use weights $e^{-\beta(1-s_p)}$ in both kernels and traces for this calculation. The change leaves $R_1$ unchanged. Put $V=L^3$, let $J_0$ be the exponential Haar density at zero in orthonormal coordinates and write
$$
 \gamma=\log J_0+\frac{d}{2}\log(2\pi/\beta),\qquad
 B_\beta=3\gamma-d\int_{[-\pi,\pi]^4}
        \log\left(4\sum_{\mu=1}^4\sin^2(k_\mu/2)\right)
                 \frac{dk}{(2\pi)^4}\;.
$$
We first show
$$
 \log\frac{K_m(1,1)}{K_{2m}(1,1)}=-mV B_\beta+O(1)\;.
 \tag{65.5}
$$
For $n=m,2m$ set all temporal links except the last in each column to one by interior site gauges. The remaining products $g_x$ give the final spatial pure gauge $g_x g_y^{-1}$. Common right translation fixes one $g_x$ to one. These changes preserve product Haar on the remaining variables, numbering $3(n-1)V+V-1$.

In logarithmic coordinates $a_t,\phi$ for the interior spatial links and the $g_x$, the Hessian form per colour is
$$
 \sum_{t=1}^n\|a_t-a_{t-1}\|^2+
 \sum_{t=1}^{n-1}\|\operatorname{curl}a_t\|^2,\qquad
 a_0=0,\quad a_n=\nabla\phi\;,
$$
where the gradient on $xy$ is $\phi_x-\phi_y$. On spatial gradients change variables to time increments, giving a determinant independent of $n$ since only the map $\phi\mapsto\nabla\phi$ at the last time has nonunit Jacobian. At zero spatial momentum the three Dirichlet determinants are $n$ each. For each nonzero spatial momentum $p$ the two transverse determinants are $\sinh(n\omega(p))/\sinh\omega(p)$ each, by the tridiagonal recurrence with diagonal $2\cosh\omega(p)=2+4\sum_i\sin^2(p_i/2)$. Hence
$$
 \log\frac{K_m(1,1)}{K_{2m}(1,1)}
 =-3mV\gamma+d\sum_{p\ne0}\log(2\cosh(m\omega(p)))
       +\frac{3d}{2}\log 2+o(1)\;.
$$
The sum differs from $mV$ times the zone average of $\omega$ by $O(1)$. Indeed $\omega(p)\asymp|p|$ in the centred zone, so the sum of $\log(1+e^{-2m\omega})$ is bounded. Cutting $\omega$ off inside $|p|<1/L$ costs $O(1/L)$ in the unnormalised quadrature. Its sixth derivatives then have $L^1$ norm $O(L^2)$, since derivatives of order $k$ near zero are $O(|p|^{1-k})$. Summing the Fourier coefficients at nonzero multiples of $L$ costs $O(VL^{-6}L^2)$. The zone average is the integral in $B_\beta$ by averaging $\log(2\cosh\omega-2\cos t)$ in $t$, proving (65.5).

For the error estimate in both geometries discard configurations with $\|U(\partial p)-1\|>\beta^{-1/3}$ for some $p$. This costs at most $e^{-\beta^{1/3}/2}$ against a lower bound $e^{-CL^4\log\beta}$ from balls of radius $\beta^{-1/2}$ about one. In the pinned geometry the temporal plaquettes bound every spatial link distance by $CL\beta^{-1/3}$, and paths from the pinned site bound the distances of $g_x$ by $CL^2\beta^{-1/3}$. The same linear estimates give a polynomial inverse bound for the Hessian. On the enclosing coordinate ball of radius $CL^4\beta^{-1/3}$ its relative variation is at most $CL^C\beta^{-1/3}$ by Taylor expansion and bounded incidence. This times the dimension is $o(1)$ for small enough $\epsilon$, as is the variation of the log Haar density. The Gaussian outside the ball has mass $o(1)$ by the inverse bound and the second moment. Integrating over the whole ball for the lower bound and using the discarded mass for the upper bound justifies the $o(1)$ above.

On the periodic rectangle of volume $N=2mV$, fix the [coordinate tree](INFINITE_VOLUME.tex) and the four axial returns. Use logarithmic coordinates $Y$ on the $3(N-1)$ remaining links. The coordinate path fillings give $\|Y\|_2\le CL^4\beta^{-1/3}$ about the field with these returns on the seams and identity elsewhere. The return commutators have distance at most $CL^2\beta^{-1/3}$ from one. By the [commuting tuple estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5306) there is a flat reference within $CL^C\beta^{-\alpha/3}$ for some fixed $\alpha>0$. The [determinant calculation](INFINITE_VOLUME.tex) gives a polynomial inverse bound at this reference and
$$
 \log\det H_{YY}=2dN\int_{[-\pi,\pi]^4}
 \log\left(4\sum_{\mu=1}^4\sin^2(k_\mu/2)\right)
              \frac{dk}{(2\pi)^4}+O(\log L)\;.
$$
Indeed at order zero the transverse symbol is the scalar Laplacian, with three transverse directions and one gradient determinant to cancel. The four side lengths lie in $[L/2,L]$, so the shifted momentum spacings and the cutoff radius in the Fourier estimate are comparable to $1/L$, and the tree paths and fillings have the same bounds. The relative Hessian error times the dimension is $O(L^C\beta^{-\alpha/3})=o(1)$ after decreasing $\epsilon$.

For the upper bound expand at a minimum on the coordinate ball. The linear term into the ball is nonnegative. Integrate the Gaussian over the full space and the returns with Haar probability. For the lower bound restrict the four returns to radius $r=\beta^{-1/4}L^{-a}$ about one. At $Y=0$ only commutators occur, so the action and its gradient are bounded by $CL^C r^4$ and $CL^C r^2$, respectively. On $\beta Y^tH_{YY}(1)Y\le6dN$ the inverse bound gives $\|Y\|\le CL^C/\sqrt\beta$. This ellipsoid has Gaussian probability at least one half. The constant and linear costs in the exponent are bounded for sufficiently large fixed $a$, and the quadratic comparison with the identity Hessian costs $o(1)$ as above. Thus
$$
 \log Z_{2m}=3(N-1)\gamma
       +N(B_\beta-3\gamma)+O(\log L)+E,\qquad
       -d\log\beta\le E\le0\;,
$$
where the lower endpoint accounts for the return volume of order $r^{4d}$. Combining this with (65.5) proves (65.4).

#### Larger boxes

At fixed $\beta$ return to the original weights and separate the cost of the flat walls from the periodic pressure. Write $P_\infty=\lim_{r\to\infty}P(r)$, $a=\log(1+x_*)$ and
$$
 b_n(L)=L^{-3}\log K_n(1,1)-nP_\infty,\qquad
 b_n=\lim_{L\to\infty}b_n(L)\;.
$$
Here the kernel uses spatial side $L$. The sequence $b_n$ is bounded and decreasing. For $3\le t\le m$,
$$
 \log R_1\le16a+2L^3(b_t-b_{2m})+C\beta t L^2\;.
 \tag{65.6}
$$

Indeed $0\le b_n(L)-b_n\le C\beta n/L$. For the lower bound use transfer in a spatial direction as in (57). On a transverse slice keep the links in the two walls fixed to one. Their crossing factors are constant, and the gauge projection integrates site gauges only at the interior sites, preserving the fixed links. Thus the transfer is positive and the pressure decreases in each spatial period. For the upper bound tile a larger spatial torus by copies of side $L$ and restore the separate periodic identifications. Only $O(nL^2)$ plaquettes change per copy. Also $|\log K_n(1,1)-\log Z_n|\le C\beta L^3$ by varying one slice. Tiling in time gives $|\log Z_n-nL^3 P_\infty|\le C\beta(L^3+nL^2)$ in the same way, proving boundedness of $b_n$.

Since $K_{n+1}(1,1)\le\|T\|K_n(1,1)$ and $L^{-3}\log\|T\|\le P(L)$,
$$
 b_{n+1}(L)-b_n(L)\le P(L)-P_\infty\;.
$$
Taking $L$ to infinity proves monotonicity. Summing from $t$ to $m-1$ bounds $b_m(L)-b_{2m}(L)$ by $b_t-b_{2m}+C\beta t/L+m(P(L)-P_\infty)$. In (65.1) the remaining term $\log Z_{2m}-2mL^3P_\infty$ equals $(a+D(L,\infty))/2$. Now use $D(L,\infty)\le15a$ from the proof of (65.2). This proves (65.6).

For $L$ large, taking $t=\lfloor\sqrt L\rfloor$ gives $\log R_1\le16a+o_\beta(L^3)$. The wall error must be controlled in absolute size to use (65.1). Neither this estimate nor the bounded pressure difference at fixed physical size yields the required $\log R_A\le\frac{1}{2}\log(49/48)$ at arbitrarily weak coupling.

### Conditional force correlations at fixed coupling

Take $L$ as in (60) and write $U,V$ for the spatial links at times $0,L/4$ on the torus of time length $l=L/2$. Use the ordinary Wilson law at $\beta$. With mutual information in nats,
$$
 \log(1+x_*)\le 2I(U;V)\;.
 \tag{65a}
$$
Indeed $H=T^{l/2}/\sqrt{Z_l}$ has nonnegative kernel whose square is the joint density relative to product Haar. If $g$ is the square root of the common marginal density, Jensen under the joint law gives $e^{-I/2}\le\langle g,Hg\rangle$. Now $\|H\|^4\le\operatorname{Tr}H^4=1/(1+x_*)$.

In each slice order the vertices by increasing sum of their three circular distances from zero, breaking ties arbitrarily. At a vertex reveal the links to vertices of lower height in any order, using outgoing orientations. Every link occurs once since $L$ is even. Two revealed links at the current vertex either are opposite or span a plaquette already revealed in full, since its fourth vertex is two levels lower.

For $e$ on the first slice and $f$ on the second, condition on the links strictly before $e$ in the first order and strictly before $f$ in the second. Given this history let $h(u,v)$ be the conditional density of $U_e,V_f$ relative to product Haar and $q$ the product of its marginals. At the vertex where a link is revealed, write $D_i^X$ for differentiation by left multiplication by $\exp(tX)$, $F_i$ for the force $\langle F_i,X\rangle=\beta D_i^X S$ and $G_e$ for the sum of $F_i$ over links so far revealed at the current vertex, including $e$. Define $G_f$ likewise. The subscript $*$ below conditions also on $U_e=u,V_f=v$.

In an orthonormal Lie algebra basis the matrix of mixed derivatives satisfies
$$
 D_e D_f\log h
 =\operatorname{Cov}_*(F_e,F_f)
 =\frac1{4\rho^2}\operatorname{Cov}_*([F_e,G_e],[F_f,G_f])\;.
 \tag{65b}
$$
The last covariance is the contraction of a fourth cumulant. To see this, let $w$ be the log density of both lists up to and including $e,f$. No plaquette meets both slices, giving the first equality by differentiation. Gauge invariance at the current vertex gives $\sum_i D_i^Y w=0$ over the links in $G_e$. Differentiate in $e$ and antisymmetrise, using $D_e^Y D_e^X-D_e^X D_e^Y=D_e^{[X,Y]}$, to obtain
$$
 D_e^{[X,Y]}w=\sum_{i\ne e}(D_e^X D_i^Y-D_e^Y D_i^X)w\;.
$$
Apply this identity at both ends. Each fourth derivative with the four distinct links is the conditional fourth cumulant of the four force components. Indeed mixed derivatives of the action within an end are fixed by the revealed plaquettes, so any cumulant containing one of them and another argument vanishes. Mixed derivatives across ends are zero. Contract at each end with $\langle[X_a,X_b],Z\rangle$ in the orthonormal basis $(X_a)$. The left side at that end gives $4\rho D_e^Z$ by the adjoint Casimir. The two terms on the right give twice the contraction with $\langle[F_e,G_e],Z\rangle$, since the repeated $F_e$ term vanishes by antisymmetry. Finally $\mathbb E_*G_e=0$ and $\operatorname{Cov}_*(G_e,F_j)=0$ for every revealed opposite link $j$, by differentiating the gauge identity. Thus all cross pairings in the fourth cumulant vanish, proving (65b).

Take any smooth $\psi$ with $D_eD_f\psi=D_eD_f\log h$. Put $w_0=(h-q)/(\log h-\log q)$ with its continuous value at equality. Define
$$
 J_{ef}=\inf_{a,b}\int_{G^2}|\psi(u,v)-a(u)-b(v)|^2 w_0(u,v)\,du\,dv\;.
$$
The infimum over square-integrable functions of one variable equals $\int(h-q)\log(h/q)$, since $\psi-\log(h/q)$ is additive by connectedness and both marginals of $w_0\log(h/q)=h-q$ vanish. Consequently
$$
 I(U;V)\le\sum_{e,f}\mathbb E J_{ef}\le(2+24\beta)I(U;V)\;.
 \tag{65c}
$$
Indeed the double chain rule gives $I=\sum_{e,f}\mathbb E D(h\|q)$. The ratio $h/q$ lies between $e^{-24\beta}$ and $e^{24\beta}$ by the six incident plaquettes and averaging one-link densities. For $t>0$, $(t-1)\log t\le(2+|\log t|)(t\log t-t+1)$ by the exponential series. This gives (65c).

For a bound directly in terms of correlations, let $B_{ef}$ be the covariance of the brackets in (65b) and $d=\dim G$. Then
$$
 \log(1+x_*)\le
 \frac{C_G(1+\beta)^{d-2}}{\rho^4}\sum_{e,f}
 \mathbb E\int_{G^2}\|B_{ef}(u,v)\|_{\rm HS}^2\,du\,dv\;.
 \tag{65d}
$$
Here only the two displayed links use Haar and the history has its Wilson marginal. Choose $\psi$ with both Haar marginals zero by subtracting one-variable functions. Since $w_0\le(h+q)/2$ and $h,q\le C_G(1+\beta)^d$ by the one-link maximum estimate used in (72i), Hölder gives $J_{ef}\le C_G(1+\beta)^{d-2}\|\psi\|_{2d/(d-2)}^2$. Apply the mean-zero Sobolev inequality in $u$, then Minkowski to move the $L^2_u$ norm outside the $L^{2d/(d-2)}_v$ norm, then Sobolev in $v$ to $D_e\psi$. This bounds the last squared norm by $C_G\|D_eD_f\psi\|_2^2$, proving (65d).

At each vertex except the origin the first link contributes zero, since a gauge change at the new vertex fixes both histories and the opposite slice. By (60) and (65a)–(65c) it suffices that $\sum_{e,f}\mathbb E J_{ef}\le\frac12\log(49/48)$ on one box. There are $(2L^3+1)^2$ remaining pairs. The cancellation in (65b) gives no decay by itself.

We can bound the sum in (65d) by revealing $V$ one link at a time. Write $A_e$ for the first list through $e$ and put
$$
 R=\sum_e\mathbb E\left|
       \mathbb E[F_e\mid A_e,V]-\mathbb E[F_e\mid A_e]\right|^2\;.
$$
For fixed $\beta$ and $k=\lceil6\log L/\log\log L\rceil$,
$$
 \begin{aligned}
 I(U;V)&\le C_\beta R,\qquad R\le C_\beta L^3\;,\\
 \sum_{e,f}\mathbb E\int_{G^2}\|B_{ef}\|_{\rm HS}^2\,du\,dv
 &\le C_\beta k^2 R+O_\beta(L^{-2})\;.
 \end{aligned}
 \tag{65e}
$$
Indeed for the conditional densities $p_1,p_0$ of $U_e$ given its predecessors with and without $V$, respectively, the score $D_e\log(p_1/p_0)$ is the difference in $R$. Both densities are between $e^{-12\beta}$ and $e^{12\beta}$. Bound $D(p_1\|p_0)$ by $\operatorname{Var}_{p_0}(p_1/p_0)$ and apply the Haar Poincaré inequality by comparison, using $D_e(p_1/p_0)=(p_1/p_0)D_e\log(p_1/p_0)$. Summing gives the first bound by the chain rule. The second uses boundedness of $F_e$.

Fix $A_e$ and the predecessors of $f$ on the second list. Write $w(v)$ for the conditional density of $V_f$ and $m(v)$ for the conditional mean of $F_e$ after revealing $V_f=v$, with previous mean $\bar m$. Then $D_f m$ is the mixed covariance in (65b). We have
$$
 \int_G |D_f m|^2\,dv
 \le C_\beta k^2\int_G |m-\bar m|^2 w\,dv+
 C_\beta(C_\beta^k/k!)^2\;.
$$
Indeed $w(m-\bar m)$ is a normalised integral of $F_e-\bar m$ against the Wilson weight. Only six plaquettes in the exponent depend on $v$, through real linear functions, and $F_e$ is unchanged on varying $v$ with the other links fixed. Truncating their exponential at degree $k$ gives a polynomial approximation with $C^1$ error at most $C_\beta^{k+1}/k!$, by boundedness of that exponent before normalisation. Differentiation has Haar $L^2$ norm at most $C_G k$ on these polynomials. Indeed they lie in the matrix coefficients of tensor powers up to degree $k$ of the real representation, with infinitesimal generators sums of at most $k$ terms, and inequivalent coefficient spaces are orthogonal. Use also the uniform $C^1$ bounds on $w,1/w$.

In (65e), Haar integration in $u$ costs at most $e^{12\beta}$ times conditional integration. The increments $m(V_f)-\bar m$ are orthogonal for fixed $e$ and their squared norms sum over $e,f$ to $R$. This proves (65e) by (65b) and $L^6(C_\beta^k/k!)^2=O_\beta(L^{-2})$.

The resulting root mean square of $B_{ef}$ is $O_\beta(kL^{-3/2})$. This uses no separation beyond the absence of a shared plaquette. A bound $o_\beta(L^{-3})$ would suffice in (65d), or directly $R=o_\beta(1)$ in (65e).

#### A correlation inequality through successive cuts

On the time circle of length $2m=L/2$ separate $U$ from $V$ by the spatial links on the two slices at times $\pm t$. Order them as in (65b), one slice after the other. Use several such cuts at increasing distances, with at least three steps between successive cuts and from the end slices. At a link $g$ in any list put
$$
 J_g=\frac{[F_g,G_g]}{2\rho}\;.
$$
We propagate the covariance by these local insertions alone. In particular no derivative of a previously propagated coefficient occurs.

Let $H$ record any previously fixed links on earlier cuts or the end slices. At the current cut let $H_g^-$ add the links before $g$ to $H$ and $H_g$ include $g$ as well. For a bounded insertion $X$ supported away from the cut and invariant under site gauges there, set
$$
 \Delta_g X=\mathbb E[X\mid H_g]-\mathbb E[X\mid H_g^-],\qquad
 B_g(X)=\operatorname{Cov}(X,J_g\mid H_g)\;.
$$
The response to varying $g$ is
$$
 \nabla_g\Delta_g X=B_g(X)\;.
 \tag{65e.1}
$$
Indeed tilt by $\exp(sX)$ for a real component of $X$. The gauge identity in (65b) at the current vertex holds for the log density of $H_g$ under the tilt. Differentiation in $s$ at zero followed by the same antisymmetrisation yields (65e.1). More explicitly, the mixed action derivatives for a pair of revealed links at the vertex are fixed by $H_g$, so their covariances with $X$ vanish. The remaining third cumulant contracts to $B_g(X)$ since $\mathbb E[G_g\mid H_g]=\operatorname{Cov}(G_g,X\mid H_g)=0$ by the tilted gauge identity. Earlier cuts do not meet this vertex. Direct differentiation also gives $B_g(X)=\operatorname{Cov}(X,F_g\mid H_g)$.

Given $H_g^-$ let $D_g$ invert the gradient in the conditional one-link $L^2$ space, with centred output and zero on the orthogonal complement of the range. The Poincaré argument before (65p) applies since the density relative to Haar is between $e^{-12\beta}$ and $e^{12\beta}$, uniformly in the history. Put
$$
 M_g(X)=D_g^*D_g B_g(X)\;,
$$
acting on each row when $X$ is a vector. For two such real insertions $X,Y$ on opposite sides we have
$$
 \operatorname{Cov}(X,Y\mid H)=
 \sum_g\mathbb E\left[M_g(X)B_g(Y)^{\mathsf T}\mid H\right]\;.
 \tag{65e.2}
$$
Indeed given the full cut the sides are independent. The conditional covariance is therefore the sum of the pairings of the martingale differences $\Delta_g X,\Delta_g Y$. Substitute $D_g B_g$ for each and take the adjoint conditional on $H_g^-$. In particular taking $X,Y$ to be end commutators expresses their covariance in terms of commutator covariances over two shorter distances.

Start at $g_0=e$ with $H=A_e$, using at least one cut. Along a list $\pi=(g_1,\ldots,g_k)$ choosing one link of each successive cut, replace $H$ by $H_{g_i}$ after step $i$. Define
$$
 W_\pi=M_{g_1}(J_e) M_{g_2}(J_{g_1})\cdots M_{g_k}(J_{g_{k-1}}),\qquad
 Y_e=\sum_\pi W_\pi\big(J_{g_k}-\mathbb E[J_{g_k}\mid H_{g_k}]\big)\;.
$$
All terms are evaluated in the same Wilson field, each with its own indicated history. Then
$$
 R\le\sum_e\mathbb E|Y_e|^2\;.
 \tag{65e.3}
$$
Indeed pair $F_e$ with any bounded function of $V$ at fixed $A_e$. By (65e.1) at the initial slice its conditional covariance equals that of $J_e$. Apply (65e.2) successively. Each matrix already produced is measurable under the next conditioning. The resulting pairing is that of $Y_e$ with the function of $V$, so the difference defining $R$ before (65e) equals $\mathbb E[Y_e\mid A_e,V]$. Conditional Jensen gives (65e.3). The products are square integrable by successive conditioning, since
$$
 \sum_g\mathbb E[\|M_g(X)\|_{\rm HS}^2\mid H]
 \le C_{\beta,G}\mathbb E[|X-\mathbb E[X\mid H]|^2\mid H]\;,
$$
by $M_g(X)=D_g^*\Delta_g X$ and orthogonality. This bound on individual steps does not give a contraction of the signed sum in (65e.3).

#### Loss across a single layer

Write $\Sigma_t$ for the spatial links at $\pm t$, with $\Sigma_m=V$. To measure how much of the response to $e$ reaches distance $t$, define for $2\le t\le m$
$$
 h_{e,t}=\mathbb E[J_e\mid A_e,\Sigma_t]-\mathbb E[J_e\mid A_e],
 \qquad W_t=\sum_e\mathbb E|h_{e,t}|^2\;.
$$
Here $W_m=R$ by (65e.1). For $t<m$ take the whole current cut as revealed and write $J_g^{\rm full}$ for the commutator at $g\in\Sigma_t$ using every spatial link incident to its initial vertex. Put
$$
 B_{e,t}=\left(\operatorname{Cov}(J_e,J_g^{\rm full}\mid A_e,\Sigma_t)\right)_{g\in\Sigma_t}
        =\nabla_{\Sigma_t}h_{e,t}\;.
$$
Indeed the proof of (65e.1) applies with $g$ varied in the full cut since every spatial plaquette there is known. On covector fields along this cut use the nonnegative operator $\mathcal D_t=\nabla_{\Sigma_t}^*\nabla_{\Sigma_t}$ with covariant derivatives and adjoint in the full Wilson law. Then
$$
 W_t-W_{t+1}\ge
 I_t:=\sum_e\left\langle B_{e,t},
        (\mathcal D_t+\rho+18\beta)^{-1}B_{e,t}\right\rangle\;.
 \tag{65e.4}
$$
All inner products include Wilson expectation. The Markov property gives $\mathbb E[h_{e,t}\mid A_e,\Sigma_{t+1}]=h_{e,t+1}$. Thus the left side is the sum of squared norms of the differences. For a smooth one-form $v$ along the cut, writing $d$ for exterior differentiation there, integration by parts gives
$$
 \langle B_{e,t},v\rangle
 =\langle h_{e,t}-h_{e,t+1},d^*v\rangle,\qquad
 \|d^*v\|^2+\|dv\|^2
 =\|\nabla_{\Sigma_t}v\|^2+
 \langle v,(\rho-\beta\nabla_{\Sigma_t}^2 S)v\rangle\;.
$$
The second identity follows by commuting the two covariant derivatives in the cross term after integration by parts. The curvature gives the Ricci tensor and differentiation of the drift gives the negative action Hessian. Each spatial link meets four spatial plaquettes with four varied links each and two temporal plaquettes with only one varied link each. By the block bounds before (1) the Hessian norm is at most $18$. Cauchy–Schwarz with $v=(\mathcal D_t+\rho+18\beta)^{-1}B_{e,t}$ componentwise gives (65e.4).

In particular, unless some $W_t$ already vanishes,
$$
 R\le W_2\exp\left(-\sum_{t=2}^{m-1}\frac{I_t}{W_t}\right),
 \qquad W_2\le18\beta(\dim G)L^3\;.
 \tag{65e.5}
$$
For the second bound use (65e.1) to replace $J_e$ by $F_e$ in $h_{e,2}$, then integrate by parts in $e$ using the six incident plaquettes. Hence failure of (60) forces
$$
 \sum_{t=2}^{m-1}\frac{I_t}{W_t}\le 3\log L+C_{\beta,G}\;,
$$
by (65a) and (65e). To obtain (60) it would suffice to beat this logarithmic bound at one size.

Only the outward temporal plaquettes contribute to the following estimate of the loss. Write $X=\Sigma_t$, $Y=\Sigma_{t+1}$ and let $d_X^*$ be the adjoint of the gradient in the marginal law of $X$ given $A_e$. Consider vector fields $v_e(A_e,X)$ satisfying
$$
 d_X^*v_e=h_{e,t}\;.
$$
The right side is centred and the marginal is smooth and positive on a compact connected manifold. Thus the weighted Poisson equation gives such a field for each component. With $F^+$ the force on $X$ from the plaquettes joining $X$ to $Y$, define
$$
 s_e=\mathbb E[F^+\mid A_e,X,Y]-\mathbb E[F^+\mid A_e,X],\qquad
 N_t=\inf_v\sum_e\mathbb E|v_e s_e|^2\;,
$$
with one row of $v_e$ per component. Whenever $W_t>0$,
$$
 \frac{W_t-W_{t+1}}{W_t}\ge \frac{W_t}{W_t+N_t}\;.
 \tag{65e.6}
$$
Indeed $s_e$ is the gradient in $X$ of the log conditional density of $Y$ given $A_e,X$. The spatial forces are fixed by $X$ and the inward forces have the same conditional mean with or without $Y$ by separation. This includes $t=m-1$, when both outgoing sets of plaquettes end on $V$. Thus the adjoint derivative in the joint law given $A_e$, applied to $v_e$, is $h_{e,t}-v_e s_e$ by the product rule. It is orthogonal to functions of $A_e,Y$, and $\mathbb E[s_e\mid A_e,X]=0$. Consequently
$$
 W_t=\sum_e\langle h_{e,t}-h_{e,t+1},h_{e,t}-v_e s_e\rangle\;.
$$
Cauchy–Schwarz followed by the infimum gives (65e.6).

Thus in (65e.5) we may replace $I_t/W_t$ by $\max(I_t/W_t,W_t/(W_t+N_t))$. For instance, a bound $N_t\le C_{\beta,G}W_t$ on a fixed positive fraction of layers would give exponential decay up to the initial $L^3$ factor. The estimate on this cost for the specific sources $h_{e,t}$ remains open.

##### Rotations between two cuts

Apply the [divergence argument for the pinned spin model](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/build/sections/preliminary.tex#L496-L572) to the response in (65e.4). Site gauges leave it unchanged, so we vary the links themselves. For $2\le s<t<r\le m$ put $X=\Sigma_t$ and write $h_t=(h_{e,t})_e$, $B_t=(B_{e,t})_e$. Let $\delta$ be the adjoint of the gradient in the full Wilson law. We use one field per source component, transforming by the differential of the site action and by the source adjoint action. Sum the pairings and squared norms over these indices.

Let $Z$ be the divergence of any smooth field varying only links strictly between $\Sigma_s$ and $\Sigma_r$, with component $v$ at $X$. For $D_-=W_s-W_t$, $D_+=W_t-W_r$,
$$
 \frac{|\langle B_t,v\rangle|^2}{\|Z\|_2^2}
 \le \Gamma_{s,t,r}:=\sum_e\mathbb E\operatorname{Var}
 (h_{e,t}\mid A_e,\Sigma_s,\Sigma_r)
 \le \frac{D_-D_+}{D_-+D_+}\;.
 \tag{65e.6a}
$$
Use zero for a vanishing denominator. Indeed $Z$ has conditional mean zero and $\langle h_t,Z\rangle=\langle B_t,v\rangle$ by parts. The supremum on the left equals $\Gamma_{s,t,r}$. With the two cuts fixed, solve the weighted Poisson equation on the intervening links with right hand side $h_{e,t}$ minus its conditional mean and take the gradient. This centring suffices by separation. At fixed volume the density is smooth and strictly positive on a compact connected product, so the mean-zero solution exists and depends smoothly on the fixed links by ellipticity. Uniqueness gives the gauge transformation law.

For the upper bound approximate $h_t$ by a linear combination of $h_s,h_r$ with coefficients summing to one and minimise the error, using orthogonality of $h_s-h_t$ and $h_t-h_r$. Taking $s=t-1$ for $t\ge3$, every variation confined to the outward side including $X$ gains at most $W_{t-1}-W_t$, regardless of how far it extends.

Take $t_j=2^{j+1}$, $t_n=m$, $n\ge2$, and $\gamma_j=\Gamma_{t_{j-1},t_j,t_{j+1}}/W_{t_j}$. If (60) fails then
$$
 \frac1{n-1}\sum_{j=1}^{n-1}\gamma_j
 \le \tanh\left(\frac{\log(W_2/W_m)}{2(n-1)}\right)
 \le \frac79+O_\beta(n^{-1})\;.
 \tag{65e.6b}
$$
Indeed put $a_j=\log(W_{t_{j-1}}/W_{t_j})$. By (65e.6a) each $\gamma_j$ is at most the harmonic mean of $\tanh(a_j/2)$ and $\tanh(a_{j+1}/2)$. Use the arithmetic mean and concavity, then $W_2\le C_\beta L^3$ and $W_m\ge c_\beta$ by (65a) and (65e). Thus a mean gain exceeding $7/9$ by a fixed amount for large $n$ suffices.

Take $t-s,r-t\ge2$ and start with $v=v(A_e,X)$ in each source. Extend it successively along both arms of the time interval up to but excluding the fixed cuts. For two successive cuts $x,y$ in this order write $a$ for the intervening temporal links oriented from $x$ to $y$ and put
$$
 W(x,a,y)=\prod_{l=ij}w_\beta(x_l a_j y_l^{-1}a_i^{-1}),
 \qquad w_\beta(U)=e^{\beta(\operatorname{Re}\operatorname{tr}U-1)},
 \qquad M_{xy}u=\nabla_y\partial_u\log W(x,a,y)\;.
$$
Each holonomy transforms by conjugation at $i$. Set $u_X=v$, $u_y=\alpha M_{xy}u_x$, with $\alpha=1/[C_G(1+\beta)]$. For $Z=\sum_y\delta_y u_y$, including $Z_0=\delta_Xv$, we have
$$
 \|Z\|_2^2\le \|Z_0\|_2^2-\alpha^{-1}\sum_{y\ne X}\|u_y\|_2^2
 \le\|\nabla_Xv\|_2^2+
 (\rho+18\beta-c_G\beta^2/(1+\beta))\|v\|_2^2\;.
 \tag{65e.6c}
$$
Indeed nonadjacent terms are orthogonal by parts in the later cut, or in either cut on different arms. For adjacent cuts $\nabla_y\delta_x u_x=-M_{xy}u_x$, so the cross pairing is $-\alpha^{-1}\|u_y\|_2^2$. For $y\ne X$ each component of $u_y$ in invariant frames depends on just its own link of $y$ and there belongs to a fixed span of matrix coefficients. Apply the one-link estimate before (68u) conditionally, then the divergence identity in (65e.4), to get $\|\delta_yu_y\|_2^2\le\alpha^{-1}\|u_y\|_2^2$ for $C_G$ large. This argument keeps the signed mixed Hessian at every step.

For the last bound in (65e.6c) write $v_l=V_l x_l$ at $X$. The outward temporal part of the Hessian cost is the pairing of $M_{Xy}v$ with the variation $(\operatorname{Ad}_{a_i^{-1}}V_l)y_l$. It is bounded above both by $\beta\|v\|_2^2$ and by $\|M_{Xy}v\|_2\|v\|_2$. Split at $\|M_{Xy}v\|_2=\beta\|v\|_2/2$ and use $17\beta$ for the other plaquettes.

##### Cost at the first neighbouring cuts

We now bound the gain for a class containing (65e.6c) by the loss across a single layer. Write $Y$ for the two cuts neighbouring $X$, $a$ for the temporal links from $X$ to $Y$ and $W$ for the product of the two crossing weights. At each source put $H=(A_e,X,a)$ and allow, for $v=v(A_e,X)$,
$$
 Z=Z_0+\delta_Y w+Z',\qquad
 w_l=b_l(H)y_l+w_l^0(H,Y)+\nabla_{y_l}\Phi_l(H,y_l)\;.
$$
Here $Z'$ is any sum of divergences in the free links beyond $Y$ on either arm. The first temporal links $a$ are not varied. Each term transforms covariantly under the full gauge action. At fixed $H$, $w^0$ must also be equivariant under site gauges on $Y$ alone. Each $\Phi_l$ uses a fixed finite list $\Lambda$ of link representations with the trivial one omitted. This includes transported left rotations and the mixed Hessians in (65e.6c), since $\partial_v\log W$ is a sum of functions of individual $Y$ links at fixed $H$. Uniformly in the extension,
$$
 \|Z_0\|_2^2\le C_{\beta,\Lambda}\|Z\|_2^2,\qquad
 \frac{|\langle B_t,v\rangle|^2}{\|Z\|_2^2}
 \le C_{\beta,\Lambda}(W_t-W_{t+1})\;.
 \tag{65e.6d}
$$

To prove this, condition $Z$ on $H,Y$. The terms $Z'$ disappear by parts. The density of $Y$ given $H$ is proportional to $W b(Y)$ where $b$ consists of the spatial weight at $Y$ and the integral over the remaining links. Both factors of $b$ are invariant under independent site gauges on $Y$. The conditional expectation of $Z$ is
$$
 c(H)-\partial_v\log W-\operatorname{div}_Y w
                   -\partial_w\log b-\partial_w\log W\;.
 \tag{65e.6e}
$$
Here $\operatorname{div}_Y$ uses Haar measure. Under $y_l\mapsto k_i y_l k_j^{-1}$, (65e.6e) is a sum of functions of at most two adjacent site rotations. Indeed the divergence with density $b$ of $w^0$ is invariant, and a derivative of $\log b$ in the starting frame transforms at the starting site alone.

Even after subtracting any function of $H$ and the gauge orbit of $Y$, the mean square of (65e.6e) bounds, up to $C_\beta$, the sum of the squared Haar norms of its one-site and two-site components of mean zero in each argument, averaged over $H,Y$. To see this, average on the gauge orbit with density proportional to $W(X,a,kY)$ in the rotations $k$. This leaves the law unchanged. Colour the sites so neighbours have different colours. Given the other colours, the rotations in one colour are independent, and the variance is the sum of their individual variances. Each dominates a constant times its Haar variance by bounded incidence. Integrate also the neighbours of each site against Haar at bounded cost by the same density comparison. Orthogonality now separates the centred terms containing this site. Sum over colours.

First remove $\Phi_l$. In the two-site component of $l$, keep the representations at both ends beyond the largest weight of the Wilson trace, ordering weights by a generic strictly dominant linear functional and labelling a coefficient of $y_l$ by its left type and the dual of its right type. Only
$$
 -\langle\nabla_{y_l}\Phi_l,\nabla_{y_l}\log w_\beta(U_l)\rangle
$$
can contribute to the highest equal pair produced by a nonzero $\Phi_l$. Indeed its Haar Laplacian preserves the type, and pairing its gradient with the derivative of $\log b$ leaves the type at $j$ unchanged. The other terms have at most the Wilson types at both ends or involve just one site.

More precisely let $\lambda,\mu$ be the highest types present in $\Phi_l$ and the Wilson trace, respectively. At type $\lambda+\mu$ the gradient pairing is the product projected onto this type times
$\beta(C_\lambda+C_\mu-C_{\lambda+\mu})/2=-\beta(\lambda,\mu)$.
This follows by applying the link Laplacian to the product. The inner product is strictly positive for two nonzero dominant weights of a simple group. The projected product of two nonzero coefficients cannot vanish. Indeed evaluate their coefficient matrices between translates of highest weight vectors on the left and right. The product of these two matrix elements is the corresponding matrix element of the compression to the highest weight summand, since the tensor of the highest vectors generates it. Both factors are nonzero analytic functions of the two translations by irreducibility. The Wilson coefficient here is an invertible matrix times a fixed nonzero scalar. Compactness and finite dimensionality therefore bound the norm of the top coefficient of $\Phi_l$ by a constant times the extracted norm. The Haar norm on the orbit gives its full link norm since $k_i y_l k_j^{-1}$ is Haar. Remove this coefficient and descend the finite list. At each removal the divergence on that link costs at most $C_{\beta,\Lambda}$ times the coefficient norm since the first derivatives of $\log b$ are bounded linkwise. Thus
$$
 \sum_l\mathbb E\|\Phi_l(H,\cdot)\|_{L^2(G)}^2
 \le C_{\beta,\Lambda}\|Z\|_2^2\;.
$$
The divergence identity used in (65e.6c) bounds the squared norm of the full divergence of the removed fields by the same right hand side. We may therefore assume $\Phi=0$.

In the remaining two-site term the fixed rotation $b_l$ replaces $V_l$ by $V_l-\operatorname{Ad}_{a_i}b_l$. Its contribution and that of $w_l^0$ are orthogonal under the two Haar rotations. Indeed in each nontrivial irreducible summand the crossing trace pairs two matrices through the independent left and right rotations. Differentiating the first matrix or the second gives orthogonal coefficient tensors by Schur orthogonality, since the infinitesimal generators are traceless. Take the real trace by adjoining the dual and collecting multiplicities. Each nontrivial summand has injective differential by simplicity. Hence the two-site estimate controls
$$
 \sum_l\mathbb E\left(|V_l-\operatorname{Ad}_{a_i} b_l|^2+
                              |w_l^0|^2\right)
 \le C_\beta\|Z\|_2^2\;.
$$

It remains to bound the fixed rotations themselves. Write $F_l^b$ for the starting-frame derivative of $\log b$. At site $i$ the squared one-site Haar norm is
$$
 (\dim G)^{-1}\left|\sum_{l=ij}b_l\otimes F_l^b\right|^2
$$
by irreducibility of the adjoint action. For arbitrary real coefficients $c_l$ on the three positive outgoing links,
$$
 \mathbb E\left[\left|\sum_{l=ij}c_l F_l^b\right|^2\mid H\right]
 \ge c_\beta\sum_l c_l^2\;.
$$
Indeed let $M>0$ be the maximum norm of the derivative of the real normalised trace. The exterior integral contributes at most $\beta M$ to each force since only one remaining temporal plaquette meets that link. In the spatial action set the six incident links to one. Each pair of perpendicular outgoing directions has its own two remaining links on the square, disjoint from the remaining links of the other pairs. Set the holonomies for two positive directions to one. For each positive link choose the two holonomies pairing it with negative perpendicular directions so both give derivative $M\operatorname{sgn} c_l$ in one common unit direction, using inversion for the opposite sign. The spatial contribution in this direction is $2\beta M\sum_l|c_l|$. A fixed neighbourhood retains at least $3/4$ of this and has conditional probability bounded below uniformly in the exterior by bounded incidence. This proves the estimate. Apply it to each coordinate of the $b_l$.

In fact with $P_a$ denoting integration of $a$ conditional on all other links we have proved
$$
 \|v\|_2^2+\|w\|_2^2\le C_{\beta,\Lambda}\|Z-P_aZ\|_2^2\;.
 \tag{65e.6f}
$$
Indeed in the angular estimate subtract $\mathbb E[P_a Z\mid H,Y]$ throughout. This equals $\mathbb E[Z\mid A_e,X,Y]$ since the law of $a$ depends only on $X,Y$. It is invariant under the rotations of $Y$ by the change of variables on the incident temporal links. The bound for the removed potentials uses the same subtraction and the $L^2$ contraction of $1-P_a$. Since $Z'$ is orthogonal to $Z_0$ and each of the two mixed Hessians has norm at most $\beta$, we obtain
$$
 \|Z_0\|_2^2\le \|Z_0\|_2\|Z\|_2+\sqrt2\beta\|v\|_2\|w\|_2\;.
$$
This proves the first bound in (65e.6d). For the second use $\langle B_t,v\rangle=\langle h_t-h_{t+1},Z_0\rangle$.

Vary the starting radius in (65e.6b). Take $t_j=\lfloor u2^{j+1}\rfloor$ with $1\le u<2$, for $0\le j\le n-1$ so that $t_j\le m$. The same upper bound holds with the new number of steps, since the final $W$ is at least $W_m$. Let $G_t$ be the supremum of the quotient in (65e.6d) for the two-sided extensions, allowing any endpoints at least two steps away. If (60) fails,
$$
 \sum_{t=4}^{\lfloor m/2\rfloor}\frac{G_t}{tW_t}
 \le C_{\beta,\Lambda}(1+\log\log L)\;.
$$
Use $G_t\le W_t$ up to $\log L$, then (65e.6d) and
$\sum_t(W_t-W_{t+1})/W_t\le\log(W_2/W_m)$. Thus the mean gain certified by these fields, averaged also over $u$, is $O_{\beta,\Lambda}((1+\log\log L)/\log L)$ in this case.

##### Averaging the temporal links

For the fields in (65e.6c) let $\bar Z$ be the conditional expectation of $Z$ given all spatial links. This preserves its pairing with $h_t$ and its conditional centring in (65e.6a). We obtain a further gain at every interface $x\to y$ of the extension for which $y$ lies strictly inside the interval, giving
$$
 \|\bar Z\|_2^2
 \le \|Z_0\|_2^2-\alpha^{-1}\sum_{y\ne X}\|u_y\|_2^2
                 -c_{\beta,G}\sum_{x\to y}\|u_x\|_2^2\;.
 \tag{65e.6g}
$$
Indeed given all spatial links, the temporal links at distinct interfaces are independent. Reveal them in order away from $X$ along each arm. The squared norms of the increments of the conditional mean of $Z$ sum to $\|Z-\bar Z\|_2^2$. For the increment at $x\to y$, condition back on $A_e$, the path of cuts through $x$, their intervening temporal links, the new temporal links and $y$. Earlier divergences cancel from the difference since they do not use the new temporal links. Divergences beyond $y$ disappear by parts. At $X$ the contribution from the other arm also cancels. The two remaining terms are precisely the difference used in (65e.6f), with $u_x$ in place of $v$ and $u_y=\alpha M_{xy}u_x$ on just this interface. The single-interface proof is unchanged, since at $y$ only one further temporal plaquette meets each link. Conditional Jensen therefore bounds the squared increment below by $c_{\beta,G}\|u_x\|_2^2$. Sum and use (65e.6c).

For these coefficients $\|u_y\|_2\le\alpha\beta\|u_x\|_2\le\|u_x\|_2/2$, so the guaranteed subtractions in (65e.6g) sum geometrically. Although (65e.6d) concerns the unaveraged divergence, we can still bound the gain after averaging. For $0<d<r-t$ and nonzero denominator the gain $g_t=|\langle B_t,v\rangle|^2/(W_t\|\bar Z\|_2^2)$ satisfies
$$
 \sqrt{g_t}\le
 \sqrt{1-W_{t+d}/W_t}+
 C_\beta 2^{-d}\frac{\|v\|_2}{\|\bar Z\|_2}\;.
 \tag{65e.6h}
$$
Indeed pair $\bar Z$ first with $h_t-h_{t+d}$ and then with $h_{t+d}$. In the second pairing return to $Z$. Only the divergence at $t+d$ contributes, and its norm is bounded by $\alpha^{-1/2}(\alpha\beta)^d\|v\|_2$ by (65e.6c).

For instance, suppose (60) fails and restrict to $\|\bar Z\|_2\ge2^{-t/8}\|v\|_2$. The mean of the best $g_t$ in this class over the shifted doublings above, using $du/(u\log 2)$, is at most
$$
 3\log(5/4)+O_\beta(1/n)<7/9
$$
for large $n$. Take $d=\lfloor t/4\rfloor$. The error after squaring is summable in $t$. Bound the first squared term by $\sum_{i=t}^{t+d-1}\log(W_i/W_{i+1})$. Before division by the number of doublings each $t$ has weight $\log(1+1/t)/\log2$. Each $i$ occurs only for $4(i+1)/5\le t\le i$, with total weight at most $\log(5/4)/\log2$. Use $\log(W_2/W_m)\le3\log L+C_\beta$. With a uniformly subexponential ratio $\|v\|_2/\|\bar Z\|_2$ the same argument with $d=\lfloor\delta t\rfloor$ for every fixed $0<\delta<1$ gives a vanishing mean.

Suppose the fields $v$ are orthogonal to the site gauge directions at $X$ and $\|\nabla_X v\|_2\le M\|v\|_2$ for fixed $M$. For sufficiently small $\alpha>0$ depending on $\beta,M$, we have $\|\bar Z\|_2\ge c_{\beta,M}\|v\|_2$. Indeed let $\bar Z_0$ be $Z_0$ averaged over the temporal links. Given the history and $X$, the two arms are independent. The conditional variance of $\bar Z_0$ therefore dominates that of the averaged outward force paired with $v$. The proof of (68z) applies to this force conditionally on $A_e$, using the next two cuts outwards. All the density comparisons on fixed spatial patches in (68y) hold with the history fixed by bounded incidence. The patch argument there uses only transversality and gives
$$
 \|v\|_2^2\le C_{\beta,\epsilon}\|\bar Z_0\|_2^2+
 \epsilon(\|v\|_2^2+\|\nabla_X v\|_2^2)\;.
$$
Choose $\epsilon$ small. The one-link bound in the proof of (65e.6c) and geometric summation give $\|\bar Z-\bar Z_0\|_2\le C_\beta\alpha\|v\|_2$, proving the claim.

These bounds do not control general fields depending jointly on the links throughout the two intervals. A lower bound on the mean of $\Gamma_{s,t,r}/W_t$ beating (65e.6b) remains open.

#### Colour representations on the separating slices

The adjoint index of $J_e$ remains at the initial vertex. At a free intermediate slice $X=\Sigma_t$, $h_{e,t}$ is invariant under every site gauge by a change of variables. In the expansion in matrix coefficients on the links of $X$, each nonzero term therefore requires the incident representations at each vertex to contain the trivial representation in their tensor product, using duals for incoming links. This follows by averaging over that vertex. In particular the links carrying nontrivial representations have no vertex of degree one. Every nonempty support contains a cycle, hence at least four links. A plaquette trace already satisfies this condition.

The following estimate includes the spatial plaquettes. Let $E$ be any set of links, let $\mathcal B$ record any links off $E$, and write $P$ for conditional expectation given $\mathcal B$. Use $\mathcal C_g=-\Delta_g$ for the positive link Casimir, where $\Delta_g$ is the group Laplacian, and $\mathcal C_S=\prod_{g\in S}\mathcal C_g$. For $f$ smooth in the links of $E$ and depending otherwise only on the recorded links, with $a=c_G/(1+\beta)^2$,
$$
 \sum_{\varnothing\ne S\subset E}a^{|S|}|P\mathcal C_S f|^2
 \le P|f-Pf|^2\;.
 \tag{65e.7}
$$
In particular for $E$ the links of $X$, $f=h_{e,t}$ and $\mathcal B=(A_e,\Sigma_{t+1})$ the right side sums after expectation to $W_t-W_{t+1}$. The term for $g$ alone uses the negative divergence in $g$ of the full commutator covariance in (65e.4).

To prove (65e.7) put $w=\exp(\beta S_{\rm W})$ with $S_{\rm W}$ the sum of plaquette traces and $z_S=w^{-1}\mathcal C_S w$. Haar integration by parts gives $P\mathcal C_S f=P(fz_S)$. The conditional mean of $z_S$ given all links except any one in $S$ vanishes since the integral of a Laplacian is zero. Join links on a common plaquette and write $N[S]$ for $S$ and its neighbours. Since $z_S$ depends only on $N[S]$,
$$
 P(z_S z_D)=0
 \quad\text{unless}\quad D\subset N[S]\text{ and } S\subset N[D]\;.
$$

For $k=|S|$ we have $P|z_S|^2\le[C_G(1+\beta)^2]^k$. Indeed expand the $2k$ invariant derivatives of the exponential by partitions. Each part differentiates one plaquette and contributes at most $C_G\beta$. There are at most $C_G^k$ terms since a derivative has six plaquettes to choose from and at most eight derivatives can use a given plaquette. Keep singleton parts summed as components of the force $F_g$. For integers $p\ge1$, given all other links,
$$
 \mathbb E_g |F_g|^{2p}\le 6\beta(\dim G+2p-2)\mathbb E_g |F_g|^{2p-2}\;,
$$
by integrating the divergence of $|F_g|^{2p-2}F_g$ against the one-link density. Colour the links with at most 19 colours so no plaquette contains two of one colour. Apply Hölder across colours and condition on the other colours for each factor. The remaining links are conditionally independent. The moment estimate thus costs at most $C_G\sqrt{1+\beta}$ per singleton in $L^2$ since each link occurs at most twice. All other parts use at least two derivatives, giving the claimed bound.

The conditional Gram matrix of $a^{|S|/2}z_S$ now has absolute row sums at most one for small enough $c_G$. Indeed there are at most $2^{19k}$ possible $D$ in row $S$, and Cauchy–Schwarz bounds each entry by $(aC_G(1+\beta)^2)^{(k+|D|)/2}$. Apply the resulting Bessel inequality to $f-Pf$.

Suppose $f$ is a linear combination of products of matrix coefficients. Each product uses $n$ distinct links among $M$ possible links in $E$, with one nontrivial factor of Casimir $\lambda$ on each of the $n$ links. This includes sums of simple Wilson loops of length $n$ in a fixed irreducible representation. Then
$$
 P|f|^2\ge (1+a\lambda^2)^{n^2/M}|Pf|^2\;.
 \tag{65e.8}
$$
Indeed $\sum_{|S|=j}\mathcal C_S f=\binom nj\lambda^j f$. Sum (65e.7) by cardinality and use Cauchy–Schwarz, adding $|Pf|^2$. The resulting factor
$$
 \sum_{j=0}^n(a\lambda^2)^j\frac{\binom nj^2}{\binom Mj}
 =\mathbb E(1+a\lambda^2)^{|I\cap J|}
$$
uses independent uniform $n$-subsets $I,J$ of the $M$ links. Jensen gives (65e.8).

For arbitrary mixtures let $\Pi_{S,\pi}$ be the product of Haar projections onto the matrix coefficients of irreducibles $\pi_g\ne1$ on $g\in S$, acting as identity elsewhere. For a scalar $f$,
$$
 \sum_{\varnothing\ne S\subset E}
 (c e^{-12\beta})^{|S|}
 \left(\sum_\pi |P\Pi_{S,\pi}f|\right)^2\le P|f-Pf|^2\;.
 \tag{65e.9}
$$
Indeed replace $\mathcal C_S$ by $T_S=\sum_\pi b_\pi\Pi_{S,\pi}$ for finitely many coefficients of modulus at most one. Haar orthogonality gives $\|T_S\|\le1$. In the Gram argument use $z_S=w^{-1}T_S^*w$ and complex inner products. It has the same locality and zero conditional means. Given the links off $S$, the density $p$ on $S$ satisfies $\max p/\min p\le e^{12\beta |S|}$ by bounded incidence. Thus
$$
 \int \frac{|T_S^*p|^2}{p}\,dU_S\le\|p\|_2^2/\min p\le e^{12\beta |S|}\;.
$$
The same row bound applies. Optimise the phases separately in each conditional law and take increasing finite lists. In particular (65e.8) holds with $ce^{-12\beta}$ in place of $a\lambda^2$ for mixtures with exactly $n$ occupied links, by summing the projections at each $S$.

To apply (65e.8) to the full response, for each $e,t$ choose a space on $\Sigma_t$ with fixed $n,M,\lambda$ as in that bound. Allow coefficients depending on $A_e$ and centre its elements given $A_e$. Write $\Pi_t$ for orthogonal projection onto the direct sum of the closed spaces in Wilson $L^2$, $h_t=(h_{e,t})_e$ and $\theta_t$ for a common upper bound on $(1+a\lambda^2)^{-n^2/M}$. If (60) fails then
$$
 \sum_{t=2}^{m-1}
 \left(\frac{\|\Pi_t h_t\|_2}{\sqrt{W_t}}-\sqrt{\theta_t}\right)_+^2
 \le 3\log L+C_{\beta,G}\;.
 \tag{65e.10}
$$
Indeed take $P_t$ componentwise conditional on $A_e,\Sigma_{t+1}$. Subtracting the conditional mean given $A_e$ subtracts the same squared norm from both $\|f\|_2^2$ and $\|P_t f\|_2^2$. Thus $\|\Pi_t P_t\|=\|P_t\Pi_t\|\le\sqrt{\theta_t}$ by (65e.8). Apply $\Pi_t$ to $h_t=P_t h_t+(1-P_t)h_t$. Each summand is at most $(W_t-W_{t+1})/W_t$, whose sum is bounded by $\log(W_2/R)$ as in (65e.5).

The dependence on $M$ cannot in general be removed even for centred functions. In the irreducible coexistence example of (72), with $b_R$ in a fixed compact interval, take $k$ separated parallel spatial plaquettes in the same coordinate plane. Their mean trace $f$ has variance bounded below by a constant, by the same mark comparison for any two positions. Take them at mutual distance at least three. Let $E$ be their $4k$ links and reveal the complement. The plaquettes are then conditionally independent, so $\mathbb E P|f-Pf|^2\le1/k$. Conversely, (65e.8) gives a lower bound of order $1/k$ since $\mathbb E|Pf|^2$ stays bounded below. Subtracting the mean leaves the loss unchanged. This example uses the full complement. For the particular conditioning and responses in (65e.4), the unresolved issue is to prevent the contribution from spreading over many supports or cancelling between different completions of the same labels on $S$.

##### Summing over shapes on a slice

A loop can change its shape without changing the region that carries the flux. Count the possible regions by marking a few occupied links. This keeps the signs of all amplitudes before estimating their sum.

Use $E,P$ from (65e.7). A network is a product of matrix coefficients with indices contracted at the vertices, with one nontrivial irreducible representation on each occupied link. Write $Q_S$ for the product over $g\in S$ of identity minus Haar averaging on $g$. By (65e.9),
$$
 \sum_{S\ne\varnothing} b^{|S|}|P Q_S f|^2\le P|f-Pf|^2
$$
with $b=ce^{-12\beta}$. If every occupied link has the same Casimir $\lambda$, take $b=\min(1,a\lambda^2)$ instead by (65e.7), since $\mathcal C_S f=\lambda^{|S|}Q_S f$.

Let $f$ be any linear combination of networks occupying between $n$ and $n+j$ links of $E$. Suppose their supports lie in a union of families, each family using at most $M$ possible links. Take $M\ge n$. Let $H$ be the logarithm of the number of families. For numerical $c_0>0$ sufficiently small and $1\le j\le c_0 b n^2/M$,
$$
 |Pf|^2\le e^{H-j}P|f-Pf|^2\;.
 \tag{65e.10a}
$$
The estimate charges no entropy for the number of shapes, splittings or contractions within a family.

For integers $n\le x\le n+j$ use coefficients $c_\ell$ independent of $x$ satisfying
$$
 \sum_{\ell=0}^j c_\ell\binom{x}{j+\ell}=1\;,\qquad
 |c_\ell|\le \frac{C^j}{\binom nj}\left(\frac{j}{n}\right)^\ell\;.
$$
Indeed the Newton expansion of $1/\binom{x}{j}$ on these integers is
$$
 \frac{1}{\binom nj}\sum_{k=0}^j(-1)^k
 \frac{j(j+1)\cdots(j+k-1)}{(n+1)(n+2)\cdots(n+k)}
 \binom{x-n}{k}
$$
by successive differences. After expanding the last binomial by Vandermonde with $x-n=(x-j)+(j-n)$, multiply by $\binom{x}{j}$ and use $\binom{x}{j}\binom{x-j}{\ell}=\binom{j+\ell}{j}\binom{x}{j+\ell}$. The coefficient bound follows from $\binom{j+\ell}j\le4^j$ and
$$
 \sum_{k=\ell}^j(2j/n)^k\left|\binom{j-n}{k-\ell}\right|
 \le(2j/n)^\ell e^{4j}\;.
$$

On a network with $x$ occupied links the sum of $Q_S$ over $|S|=k$ acts by $\binom xk$. At most $e^H\binom Mk$ sets contribute. Applying the interpolation to $f$ and using Cauchy–Schwarz therefore bounds $|Pf|^2$ by $P|f-Pf|^2$ times
$$
 e^H\sum_{\ell=0}^j |c_\ell|^2\binom M{j+\ell} b^{-j-\ell}
 \le e^H\left(\frac{CMj}{bn^2}\right)^j
      \sum_{\ell=0}^j\left(\frac{CMj}{bn^2}\right)^\ell
 \le e^{H-j}
$$
after reducing $c_0$. Here $\binom nj\ge(n/j)^j$ and $\binom M{k}\le(eM/k)^k$.

Partition a spatial slice into cubes of side $s$ dividing $L$, assigning links by their starting points. If a connected network meets at most $k$ cubes, take $M=3ks^3$ and $H\le\log((L/s)^3)+Ck$ by counting traversals of spanning trees. In particular if $k\le A n/s^2$, for fixed $A\ge1$, choose
$$
 s\ge C_1 A^2/b,\qquad j=\lfloor c_1 b n/(As)\rfloor\;.
$$
For $c_1$ small, $C_1$ large and $j\ge1$, we have $j\le c_0 b n^2/M$ and $Ck\le j/2$ up to rounding. Thus (65e.10a) gives
$$
 |Pf|^2\le C (L/s)^3\exp[-c b n/(As)]\,P|f-Pf|^2\;.
 \tag{65e.10b}
$$
For networks through a specified cube the volume factor drops out. At fixed Casimir one may thus take $s$ of order $(1+\beta)^2$ and obtain an exponent of order $n/(1+\beta)^4$ with $A$ fixed.

Apply this on successive cuts of (65e.4), with any such family at each step. Centre over the Wilson field given $A_e$, and let $\Pi_t$ project onto the corresponding closed space as in (65e.10). Centring leaves the conditional variance in (65e.10a) unchanged and only decreases the integrated squared mean. Consequently for $P_t$ as in (65e.10),
$$
 \|(P_v\Pi_v)\cdots(P_u\Pi_u)\|
 \le\prod_{t=u}^v(1+e^{j_t-H_t})^{-1/2}\;.
$$
This sums the allowed changes of shape at a slice before passing to the next one. The intervening projections are essential. Nothing in the estimate confines the full response $h_t$ to these spaces.

#### The scalar response at zero momentum

A spatially extended state can be a superposition of translates of a small excitation. For this mechanism the relevant quantity is the susceptibility. On the periodic box of time length $l$ and spatial volume $V$ put
$$
 Y_t=S_t+(M_t+M_{t+1})/2,\qquad
 \chi=\frac{(1+\beta)^2}{lV}\operatorname{Var} S_{\rm W}\;,
$$
where $S_t$ sums the temporal plaquette traces between $t,t+1$ and $M_t$ the spatial ones at $t$. Thus $\sum_tY_t=S_{\rm W}$. With $P$ the conditional expectation given $A_e,\Sigma_{t+1}$ as in (65e.4), for $2\le t<m$ we have
$$
 \frac{\mathbb E|Y_t-PY_t|^2}{\operatorname{Var}Y_t}
 \ge\frac{c_G}{\chi}\;.
 \tag{65e.11}
$$

For each spatial plaquette $p$ at $t$ choose two adjacent links $g,h$ oriented out of a common vertex. In an orthonormal basis set
$$
 B_p^{ab}=D_g^aD_h^b s_p,\qquad
 z_p=w^{-1}\sum_{a,b}D_g^aD_h^b(w B_p^{ab})\;.
$$
Its conditional mean given all but $g$ vanishes. The two links occur together only in $p$, so for $F=\sum_q u_q s_q$ with deterministic coefficients,
$$
 \mathbb E[(F-PF)z_p]=u_p\,\mathbb E\|B_p\|_{\rm HS}^2\;.
$$
The last expectation is bounded below uniformly. At identity holonomy $B_p$ is the identity matrix. For bounded coupling use the conditional Haar lower bound on one link. As $\beta\to\infty$ the mean plaquette defect tends uniformly to zero by convexity and restriction of every link to a ball of radius $\beta^{-1/2}$, which gives mean total defect at most $ClV\log(\beta)/\beta$. Use translation invariance and positivity of the defects for each orientation.

By the force moment bound in (65e.7), $\|z_p\|_2\le C_G(1+\beta)$ since at most two force components occur. The Gram matrix has boundedly many nonzero entries per row by locality and the zero conditional means. Hence
$$
 \mathbb E|F-PF|^2\ge\frac{c_G}{(1+\beta)^2}
                  \sum_{p\ \mathrm{spatial\ at}\ t}|u_p|^2\;.
$$
Apply this to $Y_t$. For $1\le j<l$ its covariance with $Y_{t+j}$ is
$$
 C(j)=Z_l^{-1}\operatorname{Tr}(D T^{j-1}D T^{l-j-1}),\qquad
 D=T'-\mathbb E[Y_t]T\;,
$$
where the derivative varies the common coupling. Since $D$ is self-adjoint, expansion in transfer eigenvectors gives $C(j)\ge0$ and $C(j)$ decreases up to $l/2$ by pairing opposite orders of the indices. Thus $\operatorname{Var}Y_t\le\operatorname{Var}S_{\rm W}/l$, proving (65e.11), and for $1\le j\le l/2$,
$$
 0\le\frac{C(j)}{\operatorname{Var}Y_t}\le\frac{C_G\chi}{j}\;.
$$

For $B\ge2$ and $l\ge\log(2B)$ we have $B^{-1}\int_B^{2B}\chi(b)\,db\le C_G$. Indeed the two partition bounds before (72b.2) with $N^4,(N-1)N^3$ replaced by $lV,(l-1)V$ give $\log(Z^-(B/2)/Z^-(B))\le C_G lV$. Convexity then bounds the mean total defect at $B$ by $2C_G lV/B$, which bounds the integral of the action variance over the interval.

The factor $V$ cancels even for the spatial sum. The coupling average allows narrow susceptibility peaks. Moreover after conditioning on the next slice the scalar action can mix with other loop observables, so (65e.11) alone cannot be iterated.

#### A bounded observable detecting slow decay

One can allow arbitrary changes of the observable between slices. On the torus in (60) let $\alpha_L$ be the supremum of the covariance of $F(U),F(V)$ over real gauge-invariant functions with $|F|\le1$, where $U,V$ are the opposite slices in (65a). Then
$$
 \frac{x_*}{1+x_*}
 \le (1+x(m;L,L,L))\sqrt{\alpha_L}\;.
 \tag{65e.12}
$$
To see this let $a_i,\phi_i$ be the positive eigenvalues and real orthonormal eigenfunctions of $H=T^m/\sqrt{Z_{2m}}$. The joint density is $H(u,v)^2$. With $p_i=a_i^2$ and $F_{ij}=\langle\phi_i,F\phi_j\rangle$, expansion gives
$$
 \operatorname{Cov}(F(U),F(V))=
 \sum_{i<j}\left[p_i p_j(F_{ii}-F_{jj})^2+2a_i a_j F_{ij}^2\right]\;.
$$
For each pair take in turn the signs of $\phi_i^2-\phi_j^2$ and $\phi_i\phi_j$. These are invariant since $H$ takes values in the gauge-invariant subspace. As $2a_i a_j\le1$,
$$
 \sqrt{\alpha_L}\ge a_i a_j\max\left(
   \int|\phi_i^2-\phi_j^2|,\,2\int|\phi_i\phi_j|\right)\ge a_i a_j\;.
$$
The two integrals with their indicated factors sum to at least two. Thus $1-\operatorname{Tr}H^4=\sum_{i\ne j}p_i p_j\le\sqrt{\alpha_L}(\sum_i a_i)^2$, since $\sum_i a_i=Z_m/\sqrt{Z_{2m}}$. At fixed physical size the multiplier in (65e.12) stays bounded on the sequence in (65.3a).

Partition the two slices into $q$ blocks each, in any fixed orders. At $(i,j)$ condition on the earlier blocks on both slices, with the history sampled from the Wilson law. Let $\alpha_{ij}$ be the expected supremum of the absolute conditional covariance of two functions bounded by one on the respective new blocks. A countable dense family of continuous test functions suffices by regularity. Then
$$
 \alpha_L\le\sum_{i,j}\alpha_{ij}\;.
 \tag{65e.13}
$$
Indeed let $F_i$ be the mean of $F(U)$ given its first $i$ blocks. Pairing $F_i-F_{i-1}$ with $F(V)$ gives the expected covariance of $F_i,F(V)$ conditional on the earlier $U$ blocks. In that law reveal the $V$ blocks in turn. Pairing their martingale increments with $F_i$ gives the expected covariance, conditional on both pasts, of $F_i$ and the mean of $F(V)$ through the new $V$ block. Summing these bounds gives (65e.13) since conditional means preserve the bound by one. One may average the functions over gauges fixing the past on their respective slices, since the two actions preserve the conditional law separately.

There is also a local version with no pressure factor. For $L$ divisible by eight, partition $V$ into $8^3$ cubes of side $L/8$, assigning links by their starting sites. For a cube $B$ let $N$ consist of the earlier cubes within one cube step in maximum norm. Let $D$ be the links in the layer of sites at maximum distance $\lfloor L/16\rfloor$ from $B$ in four dimensions, including all links incident to those sites. For sufficiently large $L$ we have
$$
 \frac{x_*}{1+x_*}
 \le4\sum_B\mathbb E\left\|\mu_{B\mid N,D}-\mu_{B\mid N}\right\|_{\rm TV}\;.
 \tag{65e.14}
$$
Indeed take as trial law the true $U$ marginal times the law generated on $V$ by the successive transitions $\mu_{B\mid N}$. Its square root is a product of unit vectors, so its affinity with the joint law is at most $\|H\|\le(\operatorname{Tr}H^4)^{1/4}$. Thus four times the total variation distance bounds the left side. Replace the transitions given $U$ and the full past by the trial transitions, starting with the last. The earlier variables still have their true law. As $D$ separates $B$ from $U$ and the more distant past, the original transition is a conditional average of $\mu_{B\mid N,D}$. Convexity gives (65e.14).

#### The susceptibility along a random sequence of observations

The previous bound uses complete blocks. The following one uses only single links and pairs as they are revealed. It can be iterated even when the response changes its dependence on the gauge field at every step. Take $L$ divisible by eight.

Put $\tau=\log 36$, $r=\lceil 10\log_2 L\rceil$ and take $t=2,2+r,\ldots$ with $t+r\le m/2$. Between $X=\Sigma_t$ and $Y=\Sigma_{t+r}$ take all links with midpoint at circular time distance strictly between $t$ and $t+r$. Join two of these links if they share a plaquette. Call an unrevealed component active if it meets plaquettes incident to $X$ and to $Y$. Give the links independent exponential clocks of rate one. When a clock rings, reveal its link only if its component is still active. Deletion cannot reactivate a component. Write $\mathcal H_s$ for the clocks up to $s$ and the revealed values. The clocks are independent of the Wilson field.

Write $\mathbb E_s,\operatorname{Var}_s$ for conditioning on $\mathcal H_s$. In the graph of revealed links on the sites, include isolated vertices. Retain an active link $g$ if its endpoints lie in the same component or if both their components contain cycles. For square-integrable real functions let $\kappa_s$ be the least constant in
$$
 \operatorname{Var}_s\left(\sum_g f_g(U_g)\right)
 \le\kappa_s\sum_g\operatorname{Var}_s f_g(U_g)\;.
 \tag{65e.15}
$$
Take zero for the empty list. Within one component we can close $g$ along a known path. Between two components with cycles the link can affect the relative orientation of the two sets of holonomies. Only conditional one- and two-link laws enter (65e.15). As before a countable family suffices.

For $1\le K\le(\log L)/(2\tau)$ put
$$
 D_K=\operatorname{avg}_{t}\int_0^\tau
            \mathbb E(\kappa_s-K)_+\,ds\;.
$$
Average uniformly over the indicated $t$. For sufficiently large $L$,
$$
 \alpha_L\le C
 \left[\exp\left(-\frac{c L e^{-\tau K}}{\log L}\right)+e^{\tau K}D_K\right]\;.
 \tag{65e.16}
$$

For a test function $F$ in (65e.12) write $f_t=\mathbb E[F(U)\mid\Sigma_t]-\mathbb E F(U)$ and $w_t=\mathbb E|f_t|^2$. Separation gives $\mathbb E[f_t\mid Y]=f_{t+r}$, while reflection and conditional independence give $w_{m/2}=\operatorname{Cov}(F(U),F(V))$. Put $f=f_t$, $g=f_{t+r}$ and $v(s)=\mathbb E\operatorname{Var}_s f$, so $v(0)=w_t$ and $\operatorname{Var}_s f\le1$. Revealing a link $i$ removes precisely the variance of the conditional mean given $U_i$. Since each active clock rings at rate one,
$$
 -v'(s)=\mathbb E\sum_{i\ \mathrm{active}}
    \operatorname{Var}_s\mathbb E_s[f\mid U_i]
 \le \mathbb E[\kappa_s\operatorname{Var}_s f]\;.
 \tag{65e.17}
$$
For a discarded active link, choose a tree component at one end. Choose a Haar gauge at this endpoint and extend it along the tree by conjugation with the revealed links so each stays fixed. This makes $U_i$ Haar even given $f$, since $f$ is invariant on $X$. A cycle would restrict the gauge to the centraliser of its holonomy. For the other links the sum of conditional variances is the squared norm of the adjoint of the summation map in (65e.15) applied to $f-\mathbb E_s f$, using centred one-link spaces. This proves (65e.17). Integrating $v'+Kv\ge-\mathbb E(\kappa_s-K)_+$ gives
$$
 v(\tau)\ge e^{-\tau K}\mathbb E|f|^2
             -\int_0^\tau\mathbb E(\kappa_s-K)_+\,ds\;.
$$

If no active component remains, the conditional law separates $X$ and $Y$. Indeed any path of free links from one to the other contains a crossing in one of the two regions, and the conditional Wilson factors split over the free components. On these clock outcomes $\operatorname{Var}_\tau f\le\mathbb E_\tau|f-g|^2$ by conditional independence. On the remaining clock outcomes use $\mathbb E_\tau |f|^2$. A remaining crossing contains a simple path of at least $r-1$ interior links whose clocks have not rung. There are at most $6L^3 18^{r-1}$ possible prefixes of this length, so the exceptional probability is at most $\epsilon=6L^3 2^{1-r}$. Consequently
$$
 v(\tau)\le\mathbb E|f-g|^2+\epsilon\mathbb E|f|^2\;.
$$

Let $D_{K,t}$ denote the integral defining $D_K$ before averaging. Combining the two bounds gives
$$
 w_{t+r}\le(1-e^{-\tau K}+\epsilon)w_t+D_{K,t}\;.
$$
At least half the regions have $D_{K,t}\le2D_K$. Use this estimate there and monotonicity elsewhere. Since $\epsilon\le e^{-\tau K}/2$ for large $L$, summing the geometric series proves (65e.16). In particular $\sup_L(1+x(m;L,L,L))<\infty$ and $\lim_{K\to\infty}e^{\tau K}\limsup_L D_K=0$ along a sequence suffice for (60) by (65e.12). The same calculation applies directly to $h_{e,t}$ starting at $t=2$ and continuing while $t+r\le m$, with $A_e$ included in the history. Then $|h_{e,t}|\le12\beta$ by (65e.1), so the recurrence holds for $W_t/(432\beta^2L^3)$ after averaging $D_{K,t}$ over $e$, yielding (65e.16) for $R/(432\beta^2L^3)$ with the corresponding $D_K$.

An averaged exponential moment gives a sharper bound. For $\lambda>0$ set $b=e^{\tau/\lambda}$, $\eta=1/(b-1)$ and
$$
 M_{\lambda,t}=\int_0^\tau
    \mathbb E e^{\lambda\kappa_s}
    \frac{e^{(\tau-s)/\lambda}}{\lambda(b-1)}\,ds,\qquad
 M_\lambda=\operatorname{avg}_t M_{\lambda,t}\;.
$$
Then
$$
 \alpha_L\le C_\lambda M_\lambda
           \left(\frac{\log L}{L}\right)^\eta\;.
 \tag{65e.18}
$$
Indeed $\operatorname{Var}_s f/v(s)$ is a probability density bounded by $1/v(s)$. Jensen under this density in (65e.17) gives
$$
 -(\log v)'\le\lambda^{-1}\left(\log\mathbb E e^{\lambda\kappa_s}-\log v\right)\;.
$$
For $w_t>0$ the event of no rings ensures $v>0$. Integration and Jensen with the displayed time weight give $v(\tau)\ge w_t^b M_{\lambda,t}^{1-b}$. For $t_j=2+jr$ and $u_j=(1+\epsilon)^{-j}w_{t_j}$ the upper bound on $v(\tau)$ now gives
$$
 u_{j+1}\le u_j-\tfrac{1}{2} u_j^b M_{\lambda,t_j}^{1-b}\;.
$$
Unless $u$ vanishes, $u^{1-b}$ increases by at least $(b-1)M_{\lambda,t_j}^{1-b}/2$. Sum and use convexity of $x^{1-b}$. There are order $L/\log L$ terms and the total factor from $1+\epsilon$ is bounded. This proves (65e.18).

Thus bounded $M_\lambda$ at any $\lambda>0$ suffices along a sequence with bounded multiplier in (65e.12). With the initial histories included as above, (65e.18) holds for $R/(432\beta^2 L^3)$ with the moments averaged also over $e$. At fixed $\beta$ a bounded moment for $\lambda>\tau/\log(4/3)$ then suffices for (60) without any pressure assumption by (65a) and (65e).

To see which pairs matter, let $I_s(i,j)$ denote the mutual information of two unrevealed links under the law given $\mathcal H_s$. For $K\ge 2$ and a sufficiently small numerical $c_0$,
$$
 D_K\le\frac{C_{\beta,G}}{K}
 \operatorname{avg}_t\int_0^\tau\mathbb E
 \sum_{\operatorname{dist}(i,j)>c_0 K^{1/4}} I_s(i,j)\,ds\;,
$$
where both links are retained in (65e.15) and distance is graph distance in the full link graph. Indeed in the Gram operator of the summation map the nearby blocks have norm at most one each and number at most $K/2$ per row. Each remaining block has squared Hilbert–Schmidt norm at most $C_{\beta,G}I_s(i,j)$, by integrating the squared difference of the joint density ratio from one against the product law. The ratio is bounded by $e^{24\beta}$ by the single-link bounds in (65c), so Taylor's formula gives the comparison. Use $(u-K/2)_+\le u^2/(2K)$ on the norm of the remaining operator.

For each fixed link $i$ there is an unconditional bound
$$
 \int_0^\tau\mathbb E\sum_{j\ne i} I_s(i,j)\,ds
 \le C_G\log(2+\beta)\;,
$$
with both indices retained as before. Follow the entropy relative to Haar of the conditional law of $U_i$, freezing it at its previous value when $i$ is revealed. Revealing $j$ increases its conditional expectation by $I_s(i,j)$ by the chain rule. Each active link has rate one and the entropy never exceeds $C_G\log(2+\beta)$ by the density estimate in (72i). Summing over $i$ still costs $O(L^3 r)$. The open estimate is to bound the large values of $\kappa_s$ caused by correlations between distant links.

#### Which fluctuations reach both sides?

A large susceptibility in (65e.15) can come from fluctuations seen on only one side. We can discard them. Given $\mathcal H_s$, use the direct sum of the centred one-link spaces in (65e.15). For $Z=X,Y$ let
$$
 T_Z a=\mathbb E_s\left[\sum_i a_i(U_i)\,\middle|\,[Z]\right],\qquad
 G_Z=T_Z^*T_Z\;,
$$
where $[Z]$ denotes the gauge orbit. In (65e.16) and (65e.18), with their constants allowed to change, we can replace $\kappa_s$ by
$$
 \widehat\kappa_s=\|T_XT_Y^*\|
   =\|G_X^{1/2}G_Y^{1/2}\|\le\kappa_s\;.
 \tag{65e.19}
$$
The equality and bound in (65e.19) follow from polar decomposition and conditional contraction. To make this replacement in the iteration, use the covariance version of (65e.17).

For the functions $f,g$ used in (65e.17), set $\delta=w_t-w_{t+r}$ and write
$$
 c(s)=\mathbb E\operatorname{Cov}_s(f,g),\quad
 v(s)=c(s)+\delta/2,\quad
 q_s=\tfrac{1}{2}(\operatorname{Var}_s f+\operatorname{Var}_s g)\;.
$$
Then $q_s\le1$ and $\mathbb E q_s\le v(s)\le1$, since $\mathbb E\operatorname{Var}_s(f-g)\le\delta$ and $\mathbb E q_s\le1-\delta/2$. At each reveal take the pairing of the two conditional increments. Since the centred functions of $X,Y$ here are gauge invariant, the adjoints take their conditional means on the individual links. Discarded links contribute zero as before, so
$$
 -v'(s)=\mathbb E\big\langle T_X^*(f-\mathbb E_s f),
                         T_Y^*(g-\mathbb E_s g)\big\rangle_s
 \le\mathbb E[\widehat\kappa_s q_s]\;.
$$
Here $v(0)=w_t-\delta/2$ and $v(\tau)\le\epsilon w_t+\delta/2$, since separation kills the conditional covariance and the exceptional clocks are independent of the fields. For $a=e^{-\tau K}$ the threshold estimate gives $(1+a)\delta/2\ge (a-\epsilon)w_t-D_{K,t}$, hence the recurrence before (65e.18) with $2D_{K,t}$ in place of $D_{K,t}$. For the moment bound enlarge $q_s$ towards one to give it mean $v(s)$ and apply the same Jensen argument. Thus $\epsilon w_t+\delta/2\ge(w_t/2)^b M_{\lambda,t}^{1-b}$. The iteration now uses $1+2\epsilon$ and $2^{1-b}$ in place of $1+\epsilon$ and $1/2$. This also works componentwise with the initial history fixed, after scaling $h_{e,t}$ to norm at most one and using the sum of component variances.

The quadratic form of $G_Z$ is the conditional covariance of the same link sum in two copies drawn independently given $\mathcal H_s,[Z]$, averaging over the shared orbit given $\mathcal H_s$. Fluctuations orthogonal to either end drop out before taking the norm.

There is a direct bound requiring only a first moment. Take one region from $t=2$ to $t+r=m/2$ for $L$ divisible by eight and sufficiently large. For each retained $i$ let $Z_i$ be the more distant of $X,Y$, breaking ties deterministically. Writing $I_s$ for mutual information under the law given $\mathcal H_s$, define
$$
 J_L=\int_0^\tau\mathbb E\sum_i I_s(U_i;[Z_i])\,ds\;.
$$
Then
$$
 \alpha_L\le 6L^3 2^{1-r}+2\sqrt{J_L}\;.
 \tag{65e.20}
$$
Indeed $c(0)=w_{m/2}$ and $c(\tau)\le6L^3 2^{1-r}$ by the same crossing count. In the derivative of $c$ pair the two increments link by link. The squared norm of the increment from the farther side is bounded by $2I_s(U_i;[Z_i])$ by Pinsker's inequality, since the original observable has modulus at most one and centring does not change the increment. The nearer increments have total integrated squared norm at most two by (65e.17) applied separately to $f$ and $g$. Cauchy–Schwarz over links, histories and time gives (65e.20).

A two-copy upper bound uses only the one-link Wilson densities. Given $\mathcal H_s$, sample the far slice $Z_i$ once and the remaining fields twice independently given that slice and the observations. Let $p(u)$ be the density of $U_i$ given $\mathcal H_s$ and $k_a(u)$ its density given all other links in copy $a$, proportional to the product of the six incident weights. Then
$$
 I_s(U_i;[Z_i])\le
 \mathbb E_s\int\frac{(k_1(u)-p(u))(k_2(u)-p(u))}{p(u)}\,du\;.
$$
Indeed conditional independence replaces both $k_a$ by the same conditional density given $Z_i,\mathcal H_s$. The resulting chi-squared divergence bounds the mutual information with the full slice by $\log x\le x-1$. Passing to its gauge orbit can only reduce the information.

There are $O(L^4)$ candidate links, each at distance at least $r/2$ from its farther side. Thus it suffices that the mean information per candidate, integrated in $s$ and counting skipped links as zero, be $o(L^{-4})$ along a sequence with bounded multiplier in (65e.12). The open estimate is screening under partial observation.

#### Overlap of the two boundary responses

We can compare the two responses before summing their sizes. The resulting bound for (60) requires only a first moment and has no pressure multiplier.

For $16\mid L$ put $a=m/4$ and let $M$ consist of all links in the two time intervals $[a,m-a]$, $[m+a,2m-a]$, including the spatial links on their ends. The two end fields $U,V$ are conditionally independent given $M$ by Wilson factorisation. We keep all site gauges free in the intervals.

Regard $M$ as a real vector with the sum of the normalised Hilbert–Schmidt products. Observe $Y_s=sM+\sqrt{s}\,\xi$ with an independent standard Gaussian $\xi$. At fixed $Y_s$, for $Z=U,V,(U,V)$ put
$$
 B_Z(s)=\operatorname{Cov}\big(\mathbb E[M\mid Y_s,Z]\mid Y_s\big)\;.
$$
This is the cross covariance of $M$ in two copies drawn independently given $Y_s,Z$, averaging over $Z$ given $Y_s$. A site gauge acts orthogonally on the observations and the field together and leaves the following traces invariant. For positive matrices set
$$
 \mathcal O(B,C)=\frac{\operatorname{Tr}B+\operatorname{Tr}C-\operatorname{Tr}|B-C|}{2}
 =\min_{P=P^*=P^2}\operatorname{Tr}\big((1-P)B+PC\big)\;.
$$
The minimum uses the positive spectral projection of $B-C$. Then
$$
 \log(1+x_*)\le 2I(U;V)
 \le\int_0^\infty\mathbb E\,\mathcal O(B_U(s),B_V(s))\,ds\;.
 \tag{65e.21}
$$

Indeed apply the Gaussian calculation after (65.1d) to the conditional law of $M$ given $Z$ and its marginal, then average over $Z$. It applies since $M$ has constant norm and the density ratios are bounded on each finite lattice. The same calculation with upper limit $b$ gives $2I(Z;Y_b)$, and in the limit
$$
 2I(Z;M)=\int_0^\infty\mathbb E\operatorname{Tr}B_Z(s)\,ds\;.
$$
Subtract the identity for the pair from the two separate identities. Conditional independence gives $2I(U;V)$ on the left. On the right $B_{(U,V)}$ dominates both $B_U$ and $B_V$ by conditional variance decomposition. Its trace is therefore at least $\operatorname{Tr}(PB_U+(1-P)B_V)$ for every projection, even one chosen from $Y_s$. This proves (65e.21) by (65a).

The total response has a bound uniform in the cutoff at fixed physical size. For $Z=U$ or $V$,
$$
 I(Z;M)\le 2\log(Z_a/\lambda_0^a)\le 2\log(1+x(a;L,L,L))\;.
 \tag{65e.22}
$$
Indeed only the two nearest slices $x,y$ of $M$ enter the conditional density of $Z=z$, which is $K_a(x,z)K_a(z,y)/K_{2a}(x,y)$. Compare with $K_a(z,z)/Z_a$ instead of the true marginal, increasing the mean relative entropy. By positivity the ratio is at most $Z_a\sqrt{K_a(x,x)K_a(y,y)}/K_{2a}(x,y)$. Its mean under the joint law is at most $Z_a^2\lambda_0^{2m-2a}/Z_{2m}$ by integrating against $K_{2a}(x,y)K_{2m-2a}(x,y)/Z_{2m}$ and using the operator norm. Apply Jensen and $Z_{2a}\le\lambda_0^a Z_a$.

By the pressure comparison in (65.2) with $m$ replaced by $a$, the last expression is bounded when $Lh_K$ lies in a fixed compact subinterval of $(0,\infty)$ along the sequence of (65.3a), using $N_{j+2}\le a$. The number of observed links is comparable to $L^4$. Hence the integrated mean square response per link is $O(L^{-4})$ there.

##### Screening at high observation strength

Let $P$ select the links of $M$ nearer $U$ than $V$, assigning ties arbitrarily. For $L$ sufficiently large, $\beta>0$ and $s_0=C_0\beta$ with $C_0$ sufficiently large,
$$
 \int_{s_0}^\infty\mathbb E\operatorname{Tr}
 \big((1-P)B_U(s)+P B_V(s)\big)\,ds
 \le C\beta e^{-cL}\;.
 \tag{65e.23}
$$
The constants depend only on the group and representation.

Given $Y_s=y$, draw two independent copies of the field. The additional factor $e^{\langle y,M\rangle}$ in each density cancels from the exchange probabilities in (72b), since $\|M\|^2$ is constant. Group $U$ with the two ends of the intervals nearest to it and likewise for $V$. All factors from outside the intervals then follow their group. Activate the plaquettes inside the intervals as in (72b). Write $\Delta_i=\|M_i^1-M_i^2\|$. The activation probability given the copies is at most
$$
 C\beta\sum_{i\in\partial p}\Delta_i^2
 \le \frac{C\beta}{s}\sum_{j=1}^2\sum_{i\in\partial p}\|\xi_i^j\|^2,\qquad
 \xi_i^j=\frac{Y_{s,i}-sM_i^j}{\sqrt s}\;.
$$
Indeed the change in the sum of the two traces is a rectangular difference in the exchanged and unexchanged links. Telescope in each set. Each term is bounded by $\Delta_i\Delta_k$ for a link from each set, by unitarity.

After averaging over $Y_s$, each array $\xi^j$ separately has independent standard Gaussian entries by the joint law of a draw and its observation. Thus $k$ specified distinct plaquettes are simultaneously active with probability at most $(C_1\beta/s)^k$. Multiply the conditional bounds and expand, choosing one link and copy per plaquette. Apply Cauchy–Schwarz between copies. Each link occurs at most six times, so Gaussian moments of order at most 24 suffice.

For $i$ in the far half set $g_i(U)=\mathbb E[M_i\mid y,U]$. The trace of the $i$th diagonal block of $B_U$ is
$$
 \tfrac{1}{2}\mathbb E\big[\langle M_i^1-M_i^2,g_i(U^1)-g_i(U^2)\rangle\mid y\big]\;.
$$
Exchanging the component of $U$ cancels this pairing unless it reaches $i$. Since $\|g_i\|\le1$, the trace is at most twice that connection probability. Reaching the far half requires at least $a$ distinct active plaquettes along a path from a near end, with at most $CL^3$ starting choices and at most 24 choices per further step. Summing over $O(L^4)$ links and interchanging the two ends gives an upper bound $CL^7(C_2\beta/s)^a$ on the expected trace in (65e.23). Integrate with $C_0>2C_2$ to conclude.

##### Cancellation at low observation strength

For $0<b\le b_0$ with $b_0$ a small group-dependent constant, at every Wilson coupling,
$$
 \int_0^b\mathbb E\,\mathcal O(B_U(s),B_V(s))\,ds
 \le C L^4 b^4\;.
 \tag{65e.24}
$$
Indeed the left side is bounded by $2I(U;Y_b)$ by the same Gaussian calculation stopped at $b$. Conditional on $U$, the law of $M$ is invariant under all site gauges in the two intervals. Use as reference for $Y_b/\sqrt b$ the product $Q$ obtained from independent Haar links instead of $M$. For one link $u$ the likelihood ratio with respect to its reference $Q_1$ is
$$
 k(y,u)=\frac{\exp(\sqrt b\langle y,u\rangle)}
                 {\int_G\exp(\sqrt b\langle y,v\rangle)\,dv}\;.
$$
The kernel $D(u,v)=\int(k(y,u)-1)(k(y,v)-1)\,dQ_1(y)$ is centred in each Haar variable and bounded by $Cb$, since $|k-1|\le 2\sqrt b\|y\|e^{2\sqrt b\|y\|}$ and $Q_1$ is a bounded shift mixture of Gaussians.

At fixed $U$ the second moment of the likelihood ratio under $Q$ is the conditional mean of $\prod_i(1+D(M_i^1,M_i^2))$ for two independent draws given $U$. Expand in sets of links. Any set with a vertex of degree one gives zero by Haar averaging at that vertex in the first copy. Each remaining connected component therefore has at least four links. There are at most $L^4 C^j$ connected sets of $j$ links by a traversal of a spanning tree of their link graph. Summing over unordered components bounds the second moment by $\exp(CL^4 b^4)$. The mean entropy relative to $Q$ bounds $I(U;Y_b)$ from above and is at most the log second moment, proving (65e.24).

Thus one may take $b=L^{-1-\epsilon}$ for any fixed $\epsilon>0$. The open estimate is to bring the integral in (65e.21) on $[b,C_0\beta]$, together with the two errors, below $\log(49/48)$ at one size. The separate trace bounds in (65e.22) allow a common mode of order one.

#### Conditional Langevin evolution

Time separation gives a bound at the diffusive scale. Given $A_e$, let $\mathcal L_e$ be minus the Wilson Langevin generator on all remaining links, with $V$ still free. Write $\|\cdot\|_{2,e}$ for the conditional norm and $F_e^\circ=F_e-\mathbb E[F_e\mid A_e]$. Take $H_e=F_e^\circ$, or average it over the free links at link graph distance at most $\lfloor L/16\rfloor$ from $e$, conditionally on all other links. For fixed $\beta>0$ put $t=L^2/\beta$. For any fixed integer $k\ge1$,
$$
 R\le C_k\sum_e\mathbb E\|(1+t\mathcal L_e)^{-k}H_e\|_{2,e}^2
       +O_{\beta,k}(e^{-cL})\;.
 \tag{65f}
$$
Indeed let $g$ be the difference in $R$ at $e$. Since $g$ depends only on $V$ at fixed $A_e$, both choices give $\langle H_e,g\rangle_e=\|g\|_{2,e}^2$. For the first revealed link at a vertex even the averaged $H_e$ vanishes, since the compensating gauge change uses only links in the ball. The gradient of $g$ is supported on $V$, with each block a conditional covariance of bounded forces as in (65b). The averaged $H_e$ depends on free links only along the exterior boundary of the ball. Differentiating there gives a conditional covariance of $F_e$ with a boundary force, since every free link read by $F_e$ lies inside the ball. Thus $\|dg\|_{2,e}+\|dH_e\|_{2,e}\le C_\beta L^{3/2}$ and the supports of the two gradients are at distance at least $r=\lfloor L/8\rfloor$ for large $L$.

Write $K=D+M$ for the nonnegative operator on one-forms used in the proof of (31), split into its link diagonal and the rest. Then $Kd=d\mathcal L_e$, $D\ge0$ by compression and $\|M\|\le18\beta$ by the mixed Hessian bound. Put $u(s)=\cos(s\sqrt K)dH_e$. In the wave equation
$$
 u(s)=\cos(s\sqrt D)dH_e-
 \int_0^s\frac{\sin((s-v)\sqrt D)}{\sqrt D}M u(v)\,dv
$$
only $M$ changes link support, by at most one step. Use the continuous value at zero. The sine quotient has norm at most $s-v$. Iterating $r$ times and using $\|u(v)\|_{2,e}\le\|dH_e\|_{2,e}$ gives
$$
 \|\mathbf1_V u(s)\|_{2,e}\le
 \frac{(18\beta s^2)^r}{(2r)!}\|dH_e\|_{2,e}\;.
$$
Since $(2r)!\ge(2r/\mathrm e)^{2r}$, this is $O_\beta(e^{-cL})$ for $0\le s\le a\sqrt t$ with $a$ a small absolute constant. The second derivative of $\langle\cos(s\sqrt{\mathcal L_e})H_e,g\rangle_e$ is $-\langle u(s),dg\rangle_e$. Thus the pairing differs from its value at zero by $O_\beta(e^{-c'L})$ throughout this interval. By evenness we may average over the sum of $2k$ independent uniform times on $[-a\sqrt t/(2k),a\sqrt t/(2k)]$. The multiplier at spectral value $\lambda$ is $\operatorname{sinc}^{2k}(a\sqrt{t\lambda}/(2k))$, bounded by $C_k(1+t\lambda)^{-k}$ since $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. If $B$ denotes the sum on the right of (65f), summing the averaged pairings gives $R\le C_k\sqrt{BR}+O_\beta(e^{-cL})$ by spectral calculus and Cauchy–Schwarz, decreasing the exponential rate to absorb polynomial factors. This proves (65f).

For either choice of $H_e$ set
$$
 B_L(\lambda)=\frac1{3L^3}\sum_e\mathbb E
 \|\mathbf1_{(0,\lambda]}(\mathcal L_e)H_e\|_{2,e}^2\;.
$$
For any fixed $0<\delta<1$ it suffices to prove
$$
 \sup_{L^{-2}\le\lambda\le L^{-2+\delta}}
 \lambda^{-3/2}B_L(\lambda)=o_\beta(1)\;.
 \tag{65g}
$$
Indeed the sum in (65f) is $3L^3\int(1+t\lambda)^{-2k}\,dB_L(\lambda)$ since $H_e$ is conditionally centred. Take $2k\delta>3$. Above the indicated range the contribution is $O_{\beta,k}(L^{3-2k\delta})$ by boundedness of $H_e$. The value of $B_L$ at $L^{-2}$ controls all smaller eigenvalues. On the remaining dyadic intervals starting at $2^jL^{-2}$, bound the contribution by $C_{\beta,k}2^{(3/2-2k)j}$ times the supremum in (65g), using the upper endpoint truncated at $L^{-2+\delta}$. Thus (65g) gives $R=o_\beta(1)$ and hence (60) by (65a) and (65e). The estimate (65g) remains open.

#### Propagating the brackets in (65b)

For slices at distance $m=L/4$ choose an integer $r\ge2$ with $2r+2<m$ and measure time from the respective slice. At the vertex $x$ of $e$ write $U_i$ for each revealed outgoing link there and $y_i$ for its other endpoint. Use the reversed link from $y_i$ to $x$ so that the two factors of the bracket travel on distinct time lines. The map $T_i=-\operatorname{Ad}_{U_i}$ takes the reversed force to the original frame.

Omit from each $F_i$ the contributions of spatial plaquettes at $x$ with both incident links revealed. By the ordering in (65b) these contributions are fixed and their sum over $i$ is zero by gauge invariance. Thus $G_e$ is unchanged. In $[F_e,G_e]$ the subtraction pairs to zero with any opposite insertion because $G_e$ has zero conditional mean even given the opposite neighbourhood. Indeed a simultaneous rotation of the unrevealed links at $x$ has score $-G_e$ and fixes that neighbourhood. Use the same omission at $f$.

The remaining force at $i$ is $T_i(M_{i,0}+E_i)$ where $M_{i,0}$ is the remaining spatial force on the reversed link and $E_i$ that of the two time plaquettes. All forces include $\beta$.

For $1\le |t|\le r$ write $M_{i,t}$ for the spatial force on the translated reversed link and $E_{i,t}$ for the force of the single time plaquette continuing away from zero. A hat transports a force to $y_i$ by the adjoint action along the straight time path from $y_i$ to its translate. Thus every transported force is based at $y_i$. Let $\mathcal D_i^a$ differentiate by simultaneous left multiplication of these translated reversed links with generators $X_a$ transported to their respective starting points. This derivative has zero Haar divergence since the transports use only time links. Put
$$
 Z_i=\sum_{1\le|t|\le r}\widehat M_{i,t}+
                   \widehat E_{i,r}+\widehat E_{i,-r},\qquad
 W_i=M_{i,0}+\frac{[Z_i,E_i]}{2\rho},\qquad
 C_{ij}^{ab}=\mathcal D_i^a\mathcal D_j^b(\beta S)\;.
$$
For $i\ne j$, $C_{ij}^{ab}$ sums only the mixed Hessians of shared spatial plaquettes at equal nonzero times, as no time plaquette contains two distinct spatial links of one slice. Sum over the other revealed links at $x$ to define
$$
 J_e^{(r)}=\sum_{j\ne e}\left(
 [T_e W_e,T_j W_j]
 +\frac1{4\rho^2}\sum_{a,b}C_{ej}^{ab}
       [T_e[X_a,E_e],T_j[X_b,E_j]]\right)
 \tag{65h}
$$
and likewise at $f$. Then
$$
 B_{ef}=\operatorname{Cov}_*(J_e^{(r)},J_f^{(r)})\;.
 \tag{65i}
$$

Indeed all varied links are free under the conditioning in (65b). Successive rotations cancel on the intervening time plaquettes, giving $\mathcal D_i^a(\beta S)=\langle X_a,Z_i-E_i\rangle$. Each of the two initial plaquette matrices $P$ based at $y_i$ varies by $P\exp(-sX_a)$. Thus
$$
 \mathcal D_i^a\langle E_i,X_b\rangle-
 \mathcal D_i^b\langle E_i,X_a\rangle
 =-\langle E_i,[X_a,X_b]\rangle\;.
$$
Contracting with $[X_a,X_b]$ and integrating by parts gives, for a smooth scalar $H$,
$$
 2\rho\,\mathbb E_*[E_i H]=
 \mathbb E_*\left([Z_i,E_i]H+
                \sum_a[X_a,E_i]\mathcal D_i^a H\right)\;.
$$
The term $[-E_i,E_i]$ vanishes. Apply this first to $e$ and then to $j$ in the bracket of the two remaining forces. Of the terms produced at $e$ only $Z_e$ is differentiated at $j$, with $\mathcal D_j^b Z_e=\sum_a C_{ej}^{ab}X_a$, giving precisely the second term of (65h). Neither differentiation acts on the opposite end. This proves (65i) for the product and the separate means.

In (65h) omit the two terminal forces from each $Z_i$, retaining $C_{ej}^{ab}$. On expanding the first bracket, the coefficient $Z_e^a Z_j^b+C_{ej}^{ab}$ with $Z_i^a=\langle X_a,Z_i\rangle$ now equals $e^{-B}\mathcal D_e^a\mathcal D_j^b e^B$ for $B$ the sum of $\beta s_p$ over spatial plaquettes at $1\le|t|\le r$. Let $j_e^{(r)}$ be the conditional mean of the resulting expression over steps $2,\ldots,r$ of the time paths at all $y_i$ in this star, given every other link. Define $j_f^{(r)}$ in the same way. For $d=\dim G$ and $\theta^2=6\beta d/(4\rho+6\beta d)$, uniformly in the revealed fields,
$$
 B_{ef}=\operatorname{Cov}_*(j_e^{(r)},j_f^{(r)})
               +O_G\big((1+\beta)^{11}\theta^{r-1}\big)\;.
 \tag{65j}
$$
The conditional density $w$ of any one time link satisfies $\int|\nabla\log w|^2w\,du\le6\beta d$ by integration by parts. For $Y(U)=\operatorname{Ad}_U X$ write $\bar Y=\int Yw\,du$. Since $-\Delta Y=4\rho Y$ and left multiplication differentiates $Y$ by brackets, integration by parts and subtraction of $\bar Y$ in the bracket give
$$
 (4\rho)^2|\bar Y|^2\le
 6\beta d\cdot 4\rho\int|Y-\bar Y|^2w\,du\;.
$$
This proves the bound $\theta$ on the averaged adjoint action, also for reversed links.

Denote the conditional integration defining $j_e^{(r)}$ by $P_e$. The selected time links are independent given the others. Distinct $y_i$ have spatial distance two and no plaquette contains two selected links on the same path. The first step is kept fixed because it enters $E_i$. In each term the subsequent steps up to depth $s$ enter only through adjoint actions on a force or Hessian at that depth. Thus a force at depth $s$ gains $\theta^{s-1}$ after integration, and a shared Hessian gains $\theta^{2(s-1)}$. On a common path the tensor square of the adjoint action would have an invariant vector.

Since $(1-\theta)^{-1}\le C_G(1+\beta)$ and each force and Hessian block costs $C_G\beta$, the geometric sums give
$$
 \|j_e^{(r)}\|_\infty\le C_G(1+\beta)^6,\qquad
 \|P_e J_e^{(r)}-j_e^{(r)}\|_\infty
 \le C_G(1+\beta)^5\theta^{r-1}\;.
$$
In the second bound at least one geometric sum is replaced by its terminal factor. The integrations $P_e,P_f$ use disjoint time intervals. Each leaves the other insertion unchanged, so (65i) gives (65j). Only plaquettes meeting the paths enter the conditional densities. The spatial support therefore stays within two steps of the respective vertex. For fixed $\beta$ and $r=\lceil C_\beta\log L\rceil$ with $C_\beta$ large, the sum of the squared errors over all pairs in (65d) is $o(1)$. Thus (65d) still applies with $\operatorname{Cov}_*(j_e^{(r)},j_f^{(r)})$ in place of $B_{ef}$, up to a change of constant and an $o(1)$ error. The bound on this covariance across the remaining time interval is open.

#### Cancellation between spatial layers in (65h)

For the pair of layers at $s$ and $-s$ with $1\le s\le r$, write $A_{i,s}=\widehat M_{i,s}+\widehat M_{i,-s}$, $B_{i,s}=\widehat E_{i,s}+\widehat E_{i,-s}$ and let $D_{i,s}^a$ be the part of $\mathcal D_i^a$ on these layers. Define the two commutators by
$$
 X_{i,s}=\frac{T_i[A_{i,s},E_i]}{2\rho},\qquad
 Y_{i,s}=\frac{T_i[B_{i,s},E_i]}{2\rho},\qquad
 Y_{i,0}=T_iE_i\;.
$$
Write $C_{ej,s}^{ab}=D_{e,s}^aD_{j,s}^b(\beta S)$. For positive $s,t$ keep the signed term
$$
 H_{st}=[X_{e,s},X_{j,t}]+
 \frac{\mathbf1_{s=t}}{4\rho^2}\sum_{a,b}C_{ej,s}^{ab}
 [T_e[X_a,E_e],T_j[X_b,E_j]]\;.
$$
Let $P$ condition on the spatial links at time zero and the links outside $[-r,r]$, using link midpoints. For $1\le p\le q\le r$ and $1\le u\le v\le r$ we have
$$
 P\sum_{s=p}^q\sum_{t=u}^v H_{st}
 =P[Y_{e,p-1}-Y_{e,q},Y_{j,u-1}-Y_{j,v}]\;.
$$
Indeed with $B_{i,0}=E_i$ the score of $D_{i,s}$ is $A_{i,s}+B_{i,s}-B_{i,s-1}$. For a smooth scalar test function $h$, integration by parts as in (65h) gives
$$
 P(X_{i,s}h)=P((Y_{i,s-1}-Y_{i,s})h)
 -\frac1{2\rho}\sum_a P\big(T_i[X_a,E_i]D_{i,s}^a h\big)\;.
$$
Only $s=1$ differentiates $E_i$, giving $Y_{i,0}$ by the adjoint Casimir. Apply this formula to the first bracket in $H_{st}$. The derivative on $X_{j,t}$ cancels exactly the displayed Hessian term. The other differentiation misses both $Y$ terms at $e$, giving the double difference.

Define $b_0=\beta$ and $b_s=\beta^2\theta^{s-1}$ for $s\ge1$. The conditional sum over this rectangle of depths is bounded in norm by
$$
 C_G(b_{p-1}+b_q)(b_{u-1}+b_v)\;.
$$
For each pair of endpoint terms integrate the two separate time paths as in (65j), keeping their first steps fixed. This estimate has no factors from summing geometric series. In particular for the spatial part $J_e^M$ of (65h), with terminal forces omitted but $M_{i,0}$ retained,
$$
 \big|P(J_e^M-[F_e,G_e])\big|
 \le C_G(\beta b_r+b_r^2)\;,
$$
where the fixed plaquettes are omitted from the forces throughout. To see this, the terms with a single $X$ telescope against the time-zero spatial force. Thus under $P$ one replaces $T_i W_i$ by $F_i-Y_{i,r}$ in each bracket and drops the Hessian. The first layer gives the full starting force, so the cancellation of the interior layers alone does not reduce its coefficient.

This sharpens (65j). For $\eta=\beta b_r+b_r^2$,
$$
 \big\|B_{ef}-\operatorname{Cov}_*(j_e^{(r)},j_f^{(r)})\big\|
 \le C_G(\beta\eta+\eta^2)\;.
$$
Since the path integrations at the two ends are disjoint, $j_e^{(r)},j_f^{(r)}$ have the same pairing as $J_e^M,J_f^M$. The error at $e$ after applying $P$ depends only on the initial spatial links and the adjacent exterior layers at the two ends of the interval, by locality. The opposite integration therefore leaves it fixed, and likewise with the ends interchanged. The product of the two errors costs $O_G(\eta^2)$. In a cross term the unmodified bracket at $f$ can be integrated first. Rotating the unrevealed links at that vertex as in (65b) replaces $[F_f,G_f]$ by $2\rho F_f$ with the fixed plaquettes omitted, at cost $O_G(\beta)$ in norm. The same estimates apply to the product of the means.

For a single bounded real test function $h(V)$ we can also sum over starting vertices. Use the ordered law $\omega$ of (65r), $r=\lfloor L/32\rfloor$ and the groups of at most six links revealed one vertex at a time as after (65j). Write $\mathcal J_i$ for the vector of spatial sums $J_e^M$ at the $i$th vertex and $X_i$ for the history through this vertex. For $k=\lceil A\log L/\log\log L\rceil$ with $A$ sufficiently large,
$$
 \sum_i\mathbb E_\omega
 \|\operatorname{Cov}_\omega(\mathcal J_i,h(V)\mid X_i)\|^2
 \le C_{\beta,G} k^2\operatorname{Var}_\omega(\mathbb E_\omega[h\mid U])
       +O_{\beta,G}(L^{-6})\|h\|_\infty^2\;.
$$
Use two parallel indicator lines separated by $L/2$, assigning each vertex to the more distant line. For all vertices assigned to one line use the same law $\nu$ with the first indicator on that line. By agreement the laws differ by $O(e^{-cL})$ in total variation. The change costs $O(e^{-c'L})\|h\|_\infty^2$ in the sum since the insertions have polynomial size. Indeed, changing a law by $\delta$ in total variation changes a conditional mean of a bounded variable by at most $4\delta$ times its bound in integrated absolute value, by testing the difference against its sign. Under $\nu$ put $m_i=\mathbb E_\nu[h\mid X_i]$. The preceding estimate and the single-end calculation in (65b) give, at assigned vertices,
$$
 \operatorname{Cov}_\nu(\mathcal J_i,h\mid X_i)
   =2\rho\,D_i m_i+O_{\beta,G}(e^{-cL})\|h\|_\infty\;.
$$
Indeed the fixed plaquette terms pair to zero by the unrevealed site rotation. The mixed plaquette Hessians at the vertex are fixed by $X_i$ and disappear from the covariance. Here $D_i$ differentiates the new group.

At fixed past let $w_i$ be the density of the new group. As in (65e), approximate $w_i(m_i-m_{i-1})$ in $C^1$ by a polynomial of degree $2k$ with error at most $(C_\beta^{k+1}/k!)\|h\|_\infty$, expanding the factors incident to the group. Both $w_i$ and $1/w_i$ have bounded $C^1$ norms there. The polynomial derivative estimate bounds $\mathbb E_\nu|D_i m_i|^2$ by $C_{\beta,G} k^2\mathbb E_\nu|m_i-m_{i-1}|^2+O_{\beta,G}(L^{-9})\|h\|_\infty^2$. The squared increments on any subset sum to at most $\operatorname{Var}_\nu(\mathbb E_\nu[h\mid U])$. Changing the two laws back proves the bound. For a test function depending also on $X_i$, the derivative of its conditional mean includes the conditional mean of its derivative. For the response difference of (65r) formed under $\nu$, the conditional mean given $X_i$ is identically zero. The derivative of the test function then cancels the covariance in the differentiation formula, leaving the sum in (65r) uncontrolled.

#### Hypercubic symmetry at a vertex

The local hypercubic symmetry of the plaquette action allows a variant of (65h) in which $M_{i,0}$ occurs only through commutators and with a mixed Hessian only at the first step. Interchanging time and space in the conditional measure would change both the periods and the revealed links.

Keep the vertex order in (65b) and reveal together all links from a vertex to lower vertices. For this argument $G_e$ sums the forces of this whole group of links and $*$ includes the whole group at each end. The proof of (65b) applies componentwise. The double chain rule now uses pairs of groups. Each group has at most six links, so the conditional densities are bounded at fixed $\beta$. Subtract the two Haar marginals of $\log h$ and add its Haar mean. Applying the product Haar Poincaré inequality in each group to this remainder in the upper bound $D(h\|q)\le J$ from (65c), using $w_0\le(h+q)/2$, gives (65d) with a constant $C_{\beta,G}$, summing the mixed blocks over all link pairs and integrating over the two groups.

After the omission before (65h), expand $[F_e,G_e]$ in pairs of plaquettes. Identify the two outgoing links $i=e$ and $j\ne i$ at $x$ with their signed directions. The respective transverse directions $a,b$ of the plaquettes point to higher vertices or are time directions. For the first plaquette, based at $x+i$ and starting with the reversed link, write
$$
 P_i=U_i(x)^{-1}U_a(x)U_i(x+a)R_i^{-1},\qquad R_i=U_a(x+i)\;.
$$
Write $E_i$ for the force of this plaquette on the reversed link and similarly at $j$ with $b$.

Choose a signed axis $c$ perpendicular to $i,j$ with $a\cdot c\ge0$ and $b\cdot c\le0$. Use time whenever possible. If $a=b$ is a time direction, take a remaining spatial axis, available in four dimensions. Start with $Q_i=U_i(x+a)^{-1}$ and $Q_j=U_j(x+b)^{-1}$. If $a=b$ and one side link $R_i$ or $R_j$ is free, replace the corresponding $Q$ by that side link reversed, making just one replacement. Translate $Q_i$ in direction $c$ and $Q_j$ in direction $-c$, taking $r$ links apiece including the first.

All the links to be varied are free. For a spatial $a$ the opposite link has upper endpoint $x+a$ still to come. A spatial continuation lies entirely one time step off the slice. In the other cases the time continuations go away from the slice. Rotate $Q_i$ on the left with generator $\operatorname{Ad}_{R_i^{-1}}X_p$, changing the sign for a replacement. Then $P_i$ varies by $P_i\exp(-sX_p)$ in either case. For a replacement the rotation is right multiplication on $R_i^{-1}$ and still preserves Haar. Carry the generator along the translates by the construction above, using $c$ in place of time. Denote this derivative by $\mathcal D_i^p$ and use $-c$ at $j$.

For this pair use the summand of (65h) with $C_{ij}^{pq}=\mathcal D_i^p\mathcal D_j^q(\beta S)$ and
$$
 Z_i^p=\mathcal D_i^p(\beta S)+\langle E_i,X_p\rangle,\qquad
 Z_i=\sum_p Z_i^p X_p,\qquad W_i=\frac{[Z_i,E_i]}{2\rho}\;.
$$
The other derivative does not act on $P_i$ or its transports. Indeed $a\cdot j,b\cdot i\le0$ since $i,j$ point down. For perpendicular $i,j$ the translated opposite link at $j$ runs between levels zero and one in direction $j$ relative to $x$, whereas $P_i$ stays at nonpositive levels. For $j=-i$ the two links point to opposite sides. A replacement lies along the common transverse direction at $x+j$ and misses $P_i$ as well. No varied link is parallel to $c$. Thus a mixed Hessian requires a common square, hence equality of the two $c$ coordinates at steps $s,t$, namely
$$
 a\cdot c+s-1,\qquad b\cdot c-t+1\;.
$$
Equality requires $s=t=1$ and both initial offsets perpendicular to $c$. The two opposite links can then share a square only if $a=b$ and $i,j$ are perpendicular. Replacing one by the reversed side link removes even this intersection since its endpoints miss the other link. Thus only a common spatial $a=b$ with both side links already revealed can give the correction. The integration by parts of (65h)–(65i) now applies to each pair, with the sum over $j$ extended to all choices of $a,b$.

In $Z_i$ successive rotations cancel on the joining squares, leaving four plaquette forces per step and one terminal force. Omit the terminal forces and average the links carrying the generators along $c,-c$ separately for each pair. Given the other links these are independent since they cross distinct cuts perpendicular to $c$. At the first step the unused backward square, if present, misses the other transport since its parallel links lie on different lines. All later nonterminal squares are transverse to $c$. Thus a force at step $s$ gains $\theta^{s-1}$ as in (65j). The first-step Hessian uses none of the averaged links. The two ends are disjoint, so these conditional integrations preserve each pairing. Sum the brackets before taking the covariance and its norm. This gives (65j) with the same error bound and support within $r+2$ steps of each vertex.

The exception can occur. For instance with $x=(1,1,1)$ in the slice, $i=-e_1,j=-e_2,a=b=e_3$, both $x+i+a$ and $x+j+a$ may precede $x$ at the same height. At identity the mixed Hessian of the shifted square is $\beta\delta_{pq}$. Its contraction in (65h) uses
$$
 \sum_p[[X_p,A],[X_p,B]]=2\rho[A,B]\;,
$$
by the adjoint Casimir. For example, keeping the initial and side links at identity and varying the two opposite links by $\exp(sA)$ and $\exp(sB)$ gives a Hessian term in (65h) with leading term $\beta^3s^2[A,B]/(2\rho)$. Exchanging the two legs reverses the bracket but preserves the squared norm. This symmetry gives no cancellation of that square.

#### Reflection of the nested commutators

Use the same vertex order on both slices, now at times $0,t$ on a time circle of length $2m$. Write $X_i,Y_j$ for the histories through the $i$th and $j$th vertex groups, $\pi_i,\pi_j$ for their marginal laws and $R_{ij}(t)$ for their joint density relative to $\pi_i\otimes\pi_j$. At each group take the vector $N_i$ of the nested brackets just constructed, including the first-step Hessian and the terminal terms on both legs. Average each insertion with its time reflection about its own slice. By (65i) both choices give the same pairing with an insertion at the other end. Write $B_{ij}(t)$ for the matrix of conditional covariances of these vectors given $X_i,Y_j$. For $2r+3\le t\le s\le m$,
$$
 0\le K_s\le K_t,\qquad
 K_t(i,u;j,v)=R_{ij}(t;u,v)^2 B_{ij}(t;u,v)\;.
 \tag{65k}
$$
The order in (65k) is positive semidefinite on the full matrix of histories. The same inequalities hold for the reflected averages of the truncated insertions in (65j).

Indeed take two independent copies. At the first end insert the difference $N_i^{(1)}-N_i^{(2)}$ multiplied by approximate delta functions at $u$ for both copies of $X_i$, normalised against $\pi_i$. Use the corresponding difference at the other end. Half the pairing tends to $K_t$ by conditioning. The kernels are continuous by the finite Wilson integrals. Set $w=r+1$. A real linear combination of components of the approximating insertions over $[-w,w]$ has a self-adjoint transfer $A$ by reflection, compressed at the ends to the gauge-invariant space by the empty steps. With $S=T\otimes T$ and eigenvalues $s_a$ of $S$, its quadratic form before taking the limit is
$$
 \frac{\operatorname{Tr}(A S^{t-2w} A S^{2m-t-2w})}{2Z_{2m}^2}
 =\frac{\sum_{a,b}|A_{ab}|^2s_a^{t-2w}s_b^{2m-t-2w}}{2Z_{2m}^2}\;.
$$
Pairing $(a,b)$ with $(b,a)$ proves (65k). The same proof applies to $[F_e,G_e]$ with $w=1$.

For fixed finite histories there is a precise limit in an infinite-volume state $\mu$ obtained from the periodic boxes. Decompose over the time-invariant events as $\mu=\int\mu_\xi\,d\alpha(\xi)$. Let $p_i^\xi$ be the Haar density of $X_i$ in $\mu_\xi$ and $b_i^\xi(u)=\mathbb E_{\mu_\xi}[N_i\mid X_i=u]$ for the exact brackets. Then uniformly in the values of the fixed histories,
$$
 \lim_{t\to\infty} B^\mu_{ij}(t;u,v)=
 \operatorname{Cov}_{\alpha_{u,v}}(b_i^\xi(u),b_j^\xi(v)),\qquad
 d\alpha_{u,v}(\xi)=
 \frac{p_i^\xi(u)p_j^\xi(v)\,d\alpha(\xi)}
 {\int p_i^\zeta(u)p_j^\zeta(v)\,d\alpha(\zeta)}\;.
$$
Indeed time-invariant events are measurable modulo null sets outside each finite region, by translating local approximations in time. Thus the conditional Wilson laws persist in almost every component. Densities of fixed lists are bounded above and away from zero with uniformly bounded first derivatives by conditioning on all other links. For a real time-reflection-even local test function, the autocorrelation beyond its support decreases by the transfer argument at (6), so it converges to its Cesàro limit. By polarisation and time reflection the mixed limit is the integral of the products of the component means. Apply this to the original brackets, with and without continuous functions of the histories, and to the history test functions alone. The finite-list bounds give uniform convergence of the corresponding density kernels by equicontinuity. Dividing gives the formula. We can always use the original brackets here by (65i), also in each component by conditional integration by parts.

In particular, along periodic boxes converging locally to a time-ergodic state, $B_{ij}(m)$ tends uniformly to zero for each fixed pair of finite histories. Use (65k) for the original brackets, first taking the volume limit at fixed $t$ on the upper bound, then sending $t$ to infinity. The formula gives zero on the diagonal of the limiting kernel, and kernel Cauchy–Schwarz controls the other entries. The lower density bound removes $R_{ij}^2$ for these fixed histories. By (65i) this holds for the exact nested brackets with growing $r$ satisfying $2r+2<m$, and by (65j) for the truncated ones if $r\to\infty$.

#### Summing the histories

The lower density bound just used deteriorates with the length of the history. There is nevertheless a bound independent of the number of groups. For $2r+3\le t\le m$, $r=\lceil C_\beta\log L\rceil$ sufficiently large and the kernel of the truncated nested brackets,
$$
 1-\frac{Z_{2l}}{Z_l^2}\le C_{\beta,G}\|K_m\|_{\rm HS}^2+o(1)
 \le C_{\beta,G}\|K_t\|_{\rm HS}^2+o(1)\;,
 \tag{65l}
$$
where $l=2m=L/2$ and the norm uses the direct sum of the history spaces with measures $\pi_i$. For the exact insertions there is no error. The second inequality uses monotonicity of the Hilbert–Schmidt norm on positive operators. Thus by (60) a bound strictly below $1/49$ on the right suffices.

Work under the product of the two slice marginals. Suppress $m$ in $R_{ij}$. This array is the conditional expectation of the full likelihood ratio $R_{nn}$ given $X_i,Y_j$, where $n$ counts the groups. We have $R_{0j}=R_{i0}=1$. Let $\Delta_1,\Delta_2$ be backward differences in the two indices. Put
$$
 D_{ij}=R_{ij}R_{i-1,j-1}-R_{i-1,j}R_{i,j-1},\qquad
 c_{ij}=\mathbb E[(\Delta_2 R_{ij})^2\mid X_i,Y_{j-1}]\;.
$$
Keep $(i,j)$ if $1/2\le R_{ab}\le2$ for $a<i,b<j$ and $\sum_{b\le j}c_{ab}\le1/64$ for every $a<i$, summing from $b=1$. The indicator $P_{ij}$ depends only on $X_{i-1},Y_{j-1}$. Set
$$
 M_{ij}=1+\sum_{1\le a\le i,1\le b\le j}P_{ab}\Delta_1\Delta_2 R_{ab},\qquad
 A=\mathbb E(M_{nn}-1)^2\;.
$$
The retained differences are orthogonal since each is centred in either new group given the other list and its own past. At a kept pair $M_{ab}=R_{ab}$ throughout $a\le i,b\le j$. Thus
$$
 R_{i-1,j-1}\Delta_1\Delta_2 R_{ij}
 =D_{ij}+\Delta_1 M_{i,j-1}\Delta_2 R_{i-1,j}\;.
$$
For fixed $i$ the sum of $P_{ij}c_{i-1,j}$ is at most $1/64$. Given $X_i,Y_{j-1}$ the conditional second moment of $\Delta_2R_{i-1,j}$ is $c_{i-1,j}$ by independence of the lists. Squaring, summing and applying Doob’s inequality in $j$ gives
$$
 A\le8\sum_{i,j}\mathbb E P_{ij} D_{ij}^2
    +\tfrac18\sum_i\mathbb E\max_j|\Delta_1 M_{ij}|^2
 \le8\sum_{i,j}\mathbb E P_{ij} D_{ij}^2+A/2\;.
$$

The probability of any omission is $O(A)$. At a first omitted pair, minimal in the product order, the failed condition also fails for $M$. Indeed the coefficients used in a conditional square at $(a,b)$ with $a<i,b\le j$ are one throughout the integration over the new $Y$ group by predictability. For the first condition apply Doob twice to the conditional expectations of $M_{nn}-1$ to get $\mathbb E\max_{i,j}|M_{ij}-1|^2\le16A$. For the second, the expectation of the maximum of the cumulative conditional squares is at most $\sum_j\mathbb E\max_i|\Delta_2M_{ij}|^2\le4A$, conditioning on the entire first list and the second past. Hence $1-\mathbb E\sqrt{R_{nn}}\le C A$. Indeed, on the event of no omission use $2(1-\sqrt M)=1-M+(1-\sqrt M)^2$ at $M=M_{nn}$, centring and Cauchy–Schwarz on the exceptional event.

Finally at fixed past, with $p,q$ the conditional densities of the two new groups under their respective separate marginals, we have
$$
 D_{ij}=R_{i-1,j-1}^2\frac{h-h_1h_2}{pq}\;,\qquad
 R_{ij}=R_{i-1,j-1}\frac h{pq}\;,
$$
where $h$ is the joint conditional density and $h_1,h_2$ its marginals. All these new-group densities are bounded above and below at fixed $\beta$. Thus $\int(h-h_1h_2)^2$ is bounded by a constant times $\int(h-h_1h_2)\log(h/(h_1h_2))$, hence by a constant times $\int\|B_{ij}\|_{\rm HS}^2$ by (65b) and the group Poincaré estimate. Consequently $\sum\mathbb E P_{ij}D_{ij}^2\le C_{\beta,G}\|K_m\|_{\rm HS}^2$ for the exact insertions. On kept pairs $R_{ij}$ is bounded uniformly in $L$, so (65j) costs $o(1)$ after summing over $O(L^6)$ pairs for the truncated insertions. As in (65a), $Z_{2l}/Z_l^2\ge(\mathbb E\sqrt{R_{nn}})^4$. This proves (65l) by (65k).

#### Dependence on the phase

The ergodicity condition matters even for the first plaquette. In the coexistence state $\mu$ at $b_*$ constructed after (72), the spatial trace $F$ has different means in $\mu_0,\mu_1$ and the autocovariance in either state is nonnegative by reflection positivity. Thus $\operatorname{Cov}_\mu(F,\tau_t F)\ge\operatorname{Var}_\mu(\mathbb E[F\mid\sigma])>0$ for all positive $t$.

Take $x=(1,1,0)$ first at height two. The earlier links form a tree in each slice. The new pair closes one square, whose holonomy has a law independent of those trees by separate site gauges. In particular $\mathbb E[F\mid\text{both trees}]=\mathbb E F$ and likewise at the other end. The conditional covariance averaged over the trees therefore equals the positive covariance above. By Cauchy–Schwarz against $h-h_1h_2$ and the last estimate in the proof of (65l), the squared integral norm of this single diagonal block of $K_t$ stays bounded below. The tree densities are one, and (65b) holds in the limiting Gibbs state by conditioning on the complement of the varied links. By (65k) some fixed history and component have a strictly positive limiting diagonal entry. This is a statement at fixed coupling in the mixed Gibbs state obtained along $b_R\to b_*$.

In contrast the disordered state $\mu_0$ satisfies, for arbitrary finite histories in the two slices and large $t$ with $r=\lfloor t/8\rfloor$,
$$
 \mathbb E_{\mu_0}\|B_{ij}(t)\|_{\rm HS}^2\le C e^{-ct}
 \tag{65m}
$$
also for the truncated brackets. Indeed apply the conditional exchange estimate in the proof of (72g) to their free supports with both histories shared. The starting support has $O((r+2)^4)$ links and the distance is at least $t-2r-4$. All revealed values are fixed in the exchange. Thus the averaged probability of reaching the opposite support is at most $C(r+2)^4e^{-c(t-2r-4)}$. The truncated brackets are bounded by (65j), and (65i) allows the original bounded brackets for the exact ones. This proves (65m) after absorbing the polynomial factor. No corresponding bound for the ordered phase or for the whole sum at arbitrarily weak coupling follows from fixed-history convergence.

#### Joining two halves on a cylinder

Keep the spatial torus fixed and take infinite time. At height two start with $(1,1,0)$, so the first square is completed there. Choose integers $r\ge2$ and $d>2r+2$. At times in $d\mathbb Z$ multiply the weight by a smooth function $0<\varepsilon\le w\le1$ of the trace of that square. The transfer between marked slices is
$$
 Q=\sqrt w\,T^d\sqrt w\;.
$$
For $w=1$ we may also take $d=1$, using separations greater than $2r+2$. Let $\lambda_0,h$ be the leading eigenvalue and positive unit eigenfunction of $Q$. The kernel of $Q$ is strictly positive. On $L^2(\pi)$ with $d\pi=h^2\,dU$ the operator $P g=Q(hg)/(\lambda_0h)$ is a positive self-adjoint Markov operator. The stationary chain with transition $P$ and Wilson bridges between marked slices is the limit of the periodic chains by simplicity and compactness. Write $P_\circ$ for the restriction of $P$ to centred functions.

Let $K(n)$ be the kernel of (65k) for this law at separation $nd$, using the exact nested brackets and the history marginals $\pi_i$ of $\pi$. For $nd,kd>2r+2$ and a constant independent of $d$ and the spatial periods we have
$$
 0\le K(n+k)\le \|P_\circ^k\|\, K(n),\qquad
 \|P_\circ^k\|\le C_{\beta,G,\varepsilon}\|K(k)\|\;.
 \tag{65n}
$$
Here the norms are operator norms. In particular $\|K(2n)\|_{\rm HS}\le C_{\beta,G,\varepsilon}\|K(n)\|\,\|K(n)\|_{\rm HS}$.

To see the midpoint pairing, condition on the marked slice between the two intervals. Given its field $z$, let $p_i(u\mid z)$ be the density of history $u$ at distance $nd$ relative to $\pi_i$, and $b_i(u\mid z)$ the conditional mean of $N_i$ given also that history. For two independent fields $z,z'$ with law $\pi$ put
$$
 a_i(u;z,z')=p_i(u\mid z)p_i(u\mid z')
                 \big(b_i(u\mid z)-b_i(u\mid z')\big)\;.
$$
Reflection and conditional independence give $K(2n)=\frac12\mathbb E[a\otimes a]$. Inserting $k$ intervening steps pairs the same differences at separation $(2n+k)d$ through $(P\otimes P)^k$ on antisymmetric functions. Its norm there is $\|P_\circ^k\|$. To bound this factor by the brackets we recover the matrix elements between the vacuum and every excited mode.

Let $\phi_a$ be a real orthonormal system of eigenfunctions of $P$ for its positive eigenvalues $q_a$ in decreasing order, taking $\phi_0=1$, $q_0=1$. Set $f_{a,i}=\mathbb E_\pi[\phi_a\mid X_i]$ and let $\nabla_i$ differentiate only the newest group. The relative history density is $R_{ij}=\sum_a q_a^n f_{a,i}\otimes f_{a,j}$. The mixed logarithmic derivative in (65b) is unchanged by the end weights. Indeed delete just those two weights before differentiating. They are functions of the respective histories once the first square is complete, so their logarithms have zero mixed derivative and they cancel from the conditional law. Before that square the newly revealed group is a single link with zero bracket, and the relative history density is one by independent gauge transformations on the tree. The intermediate weights miss all varied links. These calculations pass from periodic chains by the smooth finite-link integrals. Hence
$$
 \begin{aligned}
 K(n)/(4\rho^2)&=\sum_{a<b}(q_a q_b)^n W_{ab}\otimes W_{ab},\\
 W_{ab,i}&= f_{a,i}\nabla_i f_{b,i}-f_{b,i}\nabla_i f_{a,i}\;.
 \end{aligned}
 \tag{65o}
$$
Indeed (65b) gives $R_{ij}\nabla_i\nabla_j R_{ij}-\nabla_i R_{ij}\otimes\nabla_j R_{ij}$ for the corresponding block after division by $4\rho^2$. Expanding gives (65o), hence the first inequality of (65n) since $q_a q_b\le q_1$ for $a<b$. To justify differentiation, the kernel of $P^n$ is a Gram kernel of smooth vectors, by factoring off one $T$ at either end and taking the positive square root of the middle operator. Averaging these vectors given a history is smooth by positivity of the marginal densities. Expanding the vectors and their first derivatives in an orthonormal basis gives the differentiated series by Cauchy–Schwarz.

On each new group given its past invert the gradient on its range, taking the conditionally centred solution, and set the inverse to zero on the orthogonal complement. The conditional density relative to Haar lies between $\varepsilon e^{-72\beta}$ and $\varepsilon^{-1}e^{72\beta}$ by the six-link bound, first given all other links and then by averaging. The conditional Poincaré inequality therefore gives closed range and inverse norm bounded by $C_{\beta,G,\varepsilon}$. Measurability follows by projection onto increasing finite spans of gradients from a countable smooth dense family. Sum these inverses over the groups to obtain $D$ from the history space to centred $L^2(\pi)$. Their outputs are orthogonal martingale differences, so $\|D\|\le C_{\beta,G,\varepsilon}$. For each excited index $b$ this gives
$$
 DW_{0b}=\sum_i(f_{b,i}-f_{b,i-1})=\phi_b\;.
$$
Consequently for $\mathcal K(n)=DK(n)D^*/(4\rho^2)$,
$$
 0\le P_\circ^n\le\mathcal K(n),\qquad
 \mathcal K(n+k)\le\|\mathcal K(k)\|\mathcal K(n)\;.
 \tag{65p}
$$
This proves (65n). In fact for $q_1>0$, $q_1^{-n}\mathcal K(n)$ tends in operator norm to the projection onto the first excited eigenspace. The $a=0$ terms give $P_\circ^n$ and the rest decay at least as fast as $q_1^{2n}$ by comparison with the convergent series at any one admissible separation. Thus the quadratic power in (65p) is sharp at fixed volume.

#### The starting estimate

We can remove the terms with two excited indices in (65o) at separation $2n$ before taking a norm. Average $a_i(u;z,z')$ over $z'$ alone and denote the resulting kernel from the middle slice to the histories by $C_n$. Writing the average as a conditional mean gives
$$
 C_{n,i}(u;z)
 =p_i(u\mid z)\big(b_i(u\mid z)-\mathbb E[N_i\mid X_i=u]\big)
 =2\rho\,\nabla_i p_i(u\mid z)\;.
$$
For the last equality use the first end of (65b). In the derivative of the log history density, the mixed plaquette Hessians are fixed by $u$, as is the derivative of the end weight once the square is revealed. On the preceding tree both sides vanish by gauge invariance. These terms cancel on subtracting the same identity without conditioning on $z$. The integrations in (65i) leave $z$ untouched. Thus the formula retains the full signed brackets, including the first-step Hessian.

The conditional density $p_i$ is the conditional mean of the transition density $p^{(n)}(x,z)$ of $P^n$ relative to $\pi$, given $X_i=u$ under $\pi$. Consequently $\mathcal B_n=DC_n/(2\rho)$ has kernel $\sum_i(p_i-p_{i-1})=p^{(n)}-1$ with $p_0=1$ for the empty history. Thus $\mathcal B_n$ acts as $P_\circ^n$ on the centred space. In particular
$$
 \mathcal B_{n+k}=\mathcal B_n\mathcal B_k,\qquad
 \|\mathcal B_n\|_{\rm HS}^2=\sum_{a>0}q_a^{2n}
 \le\|\mathcal K(n)\|_{\rm HS}^2\;.
$$
For $w=1$, $d=1$, $n=L/4$, it suffices to have $\|\mathcal B_n\|_{\rm HS}^2\le1/100$, since then $x_*\le(1+1/100)^2-1<1/48$.

For the coexistence examples of (70) at $b_*$ take $d=L/4$ and $n=1$. To make the selection error vanish at fixed representation, take a segment of $s=\lceil A\log L\rceil$ parallel squares in directions $1,2$ at successive third coordinates. Take $w$ smooth in their mean trace, equal to one above $0.7$, equal to $L^{-2}$ below $0.3$ and between these values elsewhere. For large $A$, on $X=X_L$ and its time doubling,
$$
 \mathbb E|w-P_1|=O(L^{-2})\;.
$$
Indeed the line count before (72d) bounds the probability of component boxes and bad cubes covering an eighth of the segment by $Ce^{-cs}+Ce^{-cL}$. Outside them the trace differs from the majority mark by at most $0.01+o(1)$ for large representation parameter, and the line indicator agrees with that mark except with exponentially small probability. Since even an exceptional trace lies in $[-1,1]$, this suffices for the two plateaux.

Reveal the internal links of the $2\times2\times s$ rectangle of sites as the first group. Rank the rectangle intervals first in each coordinate, then order the remaining sites by the sum of the three ranks. At each such site reveal its links to earlier sites together. The rectangle is a lower set. Thus every pair at the current vertex that spans a square has that whole square revealed, also inside the first group. Orient each internal link once and include in its $G_e$ all the revealed incident forces in outgoing frames at its initial vertex. For the paths after (65h) any spatial step leaving the rectangle stays outside it at the other end of the link. Accordingly the bracket identities and (65o)–(65p) hold unchanged. The inverse gradient norm may now grow polynomially in $L$, since the first group has $O(\log L)$ links and its conditional density ratio is bounded by $L^2\exp(C\beta s)$. The factor in (65n) can now depend on $L$, while (65p) still has constant one.

Put $H=Q/\sqrt{Z_X}$ and $M=P_1T^dP_1/\sqrt{Z_X}$ as before (72k). The traces of $H^2,H^4$ differ from those of $M^2,M^4$ by $O(L^{-2})$. They insert products of two or four weights on the corresponding circles, with the extra factor $Z_{2l}/Z_l^2\le1$ for four, where $l=2d$. Since $\operatorname{Tr}H^2,\operatorname{Tr}M^2\le1$ and $K_1-M^2$ has exponentially small trace by agreement,
$$
 \mathcal R(K_1)\le 2\|\mathcal B_1\|_{\rm HS}^2+O(L^{-2})\;.
 \tag{65q}
$$
Indeed $\mathcal R(H^2)\le(\operatorname{Tr}H^2)^2[1-(1+\sum_{a>0}q_a^2)^{-2}]$. Hence $\|\mathcal B_1\|_{\rm HS}^2<\delta_0/4$ on one sufficiently large box implies (72c).

In both criteria we may use the truncated brackets in the formula for $C_n$, taking $r=\lceil A'\log L\rceil$ with $A'$ sufficiently large. Indeed put $S_n=\|\mathcal B_n\|_{\rm HS}^2$. Relative to $\pi\otimes\pi$, the two opposite marked slices on the circle of $2n$ steps of $Q$ have density $(p^{(n)})^2/(1+S_n)$, by joining the two halves. By conditional Jensen,
$$
 \int p_i(u\mid z)^2\,d\pi_i(u)\,d\pi(z)\le1+S_n\;.
$$
The one-end error in (65j) is uniform given the history with or without $z$. The path integrations do not touch a marked weight. Thus for the response $\widetilde{\mathcal B}_n$ formed with the truncated insertions,
$$
 \|\mathcal B_n-\widetilde{\mathcal B}_n\|_{\rm HS}
 \le C_{\beta,G}\|D\|L^{3/2}\theta^{r-1}\sqrt{1+S_n}\;.
$$
The coefficient of the square root is $o(1)$, so boundedness of the truncated norm gives $S_n=O(1)$ by absorption. It remains to bound the initial norm at the indicated aspect ratio.

#### Conditioning on the phase itself

For (72c) we can avoid the large first group altogether. On $X=X_L$ at $b_*$ use the original groups of at most six links. Let $\omega$ be the full Wilson law conditioned on the two opposite indicators $P_1$ being one, extending the notation before (72k) from the slice marginal. Let $N_i$ denote the exact nested brackets at the first slice with $r=\lfloor L/32\rfloor$. Then
$$
 \begin{aligned}
 \mathcal R(K_1)&\le 2I_\omega(U;V)+O(e^{-cL})\\
 &\le C_{\beta,G}\sum_i\mathbb E_\omega
 \left|\mathbb E_\omega[N_i\mid X_i,V]-\mathbb E_\omega[N_i\mid X_i]\right|^2
 +O(e^{-c'L})\;.
 \end{aligned}
 \tag{65r}
$$
The same bound holds with the truncated brackets. Indeed for $M=P_1T^{L/4}P_1/\sqrt{Z_X}$ and $t=\operatorname{Tr}M^2$, the joint density on the two slices is $M(u,v)^2/t$. Jensen as in (65a) gives $\operatorname{Tr}M^4/t^2\ge e^{-2I_\omega}$. Now $t\le1$ and $K_1-M^2$ has exponentially small trace.

For each $i$ move the first indicator to a parallel line at distance at least $L/4$ from its vertex, keeping the opposite indicator. By the upper bound on $p(X_L,b_*)$ proved before (72k) and the line agreement estimate, both conditioning events have probability bounded below and differ on a set of probability $O(e^{-cL})$. For this moved law the conditional densities of the new group given $X_{i-1}$ with and without $V$ are uniformly comparable to Haar. The indicator misses the group, incident links and varied links in (65h). Thus the difference of conditional means in (65r) equals $2\rho$ times the gradient of the log ratio of those densities by the identity for $C_n$ at one end. Conditional Poincaré as in (65e) bounds the corresponding term in the information chain rule.

Moving back costs exponentially little per group. The square in (65r) integrates to the difference of two squared projection norms. For each use $\mathbb E|\mathbb E[N\mid Y]|^2=\sup_g\mathbb E(2g(Y)\cdot N-|g(Y)|^2)$ with $|g|\le\|N\|_\infty$, which grows at most polynomially here. For either conditional entropy of the new group relative to Haar, conditioning the original law further on any event of probability $p>0$ puts the entropy between $\log p-C_{\beta,G}$ and zero. Indeed the relative entropy of the conditioned law with respect to the original is $-\log p$ and the original conditional log density is bounded. Split the two events into their intersection and their differences. The conditional entropy of a mixture differs from the weighted sum by at most the binary entropy of the mixing weights, by the chain rule. Since the common part has weight $1-O(e^{-cL})$ in both, the cost is $O(Le^{-cL})$. Summing over the groups and using (65j) in the moved law proves (65r). It remains to bound the sum in (65r) by $\delta_0/(2C_{\beta,G})$ on one sufficiently large box in the ordered phase.

#### Which components of the commutators contribute

Write $S_L$ for the sum in (65r), using the exact brackets. We can discard all one-link terms and all sufficiently high degrees, with an error summable over the whole slice. For each group use the moved law $\omega_i$ from (65r), moving both indicators to matching lines by the same agreement estimate. Fix the earlier history and the opposite slice $V$. For $a=1,0$ let $p_a(u)$ be the conditional density of the new group $u$ with and without the observation of $V$, respectively, and $b_a(u)$ the corresponding conditional mean of $N_i$ given also $u$. Keep the two conditional means of the whole signed insertion together in
$$
 C_i(u)=p_1(u)p_0(u)(b_1(u)-b_0(u))\;.
$$
All integrals in $u$ use product Haar. Let $\Pi_k$ project in Haar $L^2$ onto gradients of real polynomials of degree at most $k$ in the link entries, invariant under simultaneous left multiplication. For $k=\lceil A\log L/\log\log L\rceil$ and fixed sufficiently large $A$,
$$
 S_L\le C_{\beta,G}\sum_i\mathbb E_{\omega_i}
           \|\Pi_k C_i\|_2^2+O_{\beta,G}(L^{-6})\;.
 \tag{65s}
$$
The reverse bound with a change of constant holds as well. There is no contribution from one-link functions to the projection. Indeed integrating an invariant scalar over all but one link gives a constant. Differentiation on the retained link gives zero, and derivatives on any integrated link have zero integral by Haar invariance.

For the proof let $D$ differentiate the new group and $\Pi$ project onto the closure of the union of these gradient spaces. In the notation above the one-end identity gives
$$
 b_1-b_0=2\rho\,D\log(p_1/p_0),\qquad
 C_i=2\rho(p_0 Dp_1-p_1 Dp_0)\;.
$$
The first difference belongs to the range of $\Pi$ by gauge invariance and polynomial approximation in $C^1$ followed by group averaging. Since $p_0,p_1$ are bounded above and away from zero uniformly at fixed coupling, pairing $C_i$ with that difference gives
$$
 c_{\beta,G}\|b_1-b_0\|_2^2
 \le\langle\Pi C_i,b_1-b_0\rangle\;.
$$
Multiplication by $p_1$ in the integral of the squared difference changes only the bounds. This proves the comparison for $\Pi$ by the change of line in (65r).

To truncate, remove the Wilson factors meeting the new group from each conditional integral. Their product is $e^{B(u)}$ with $B$ a real polynomial of degree at most two, since a square meets at most two links incident to the vertex. Both $B$ and its first derivatives are bounded at fixed coupling. The two indicators are constant in the integration variable $u$. Truncating the exponential at order $j$ therefore approximates each density in $C^1$ by a polynomial of degree at most $2j$ with error at most $C_{\beta,G}^{j+1}/j!$. Use the exact normalisers, bounded relative to the integrals with the factors removed. The signed formula for $C_i$ gives the same error at degree $4j$. For a polynomial vector field of degree $k$ the projection $\Pi$ equals $\Pi_k$. Indeed take its Haar divergence, average under simultaneous left multiplication and invert the Laplacian on mean-zero functions. All these operations preserve the finite-dimensional polynomial space. Taking $j=\lfloor k/4\rfloor$ and summing the squared errors over at most $L^3$ groups proves (65s).

For comparison between orders, the same truncation gives
$$
 S_L\le C_{\beta,G} k^2 I_\omega(U;V)+O_{\beta,G}(L^{-6})\;.
 \tag{65t}
$$
Indeed write $p_0Dp_1-p_1Dp_0=p_0D(p_1-p_0)-(p_1-p_0)Dp_0$. By the polynomial derivative bound in (65e) the squared norm is bounded by $C_{\beta,G}k^2\|p_1-p_0\|_2^2$ plus the squared truncation error, increasing $A$ if needed. The density bounds give $\|p_1-p_0\|_2^2\le C_{\beta,G}D(p_1\|p_0)$ with $D$ here denoting relative entropy. Average, move the line back as in (65r) and apply the chain rule.

Order the vertices first by the number of nonzero coordinates, then by the original height. This preserves the orientation of every link and the earlier-square property of (65b), so (65r)–(65t) apply. In this order all three coordinate circles through the origin are completed first. Denote their links by $W$. Their contribution to $S_L$ is $O(e^{-cL})$. Indeed use matching lines at distance at least $L/8$ from the three circles in their respective slices. Given the opposite slice, (72i) gives the joint density on $W$ within $O(e^{-cL})$ of one, uniformly. For this use one product per circle, fixing the two links next to the common vertex when applying the convolution bound. The interior site gauges still leave both indicators fixed. Thus the densities with and without the opposite slice for each new group on the axes are within $O(e^{-cL})$ of one. With $j=L$ the polynomial derivative estimate in (65e) applied to each density minus one makes its Haar $L^2$ gradient exponentially small as well. The one-end identity and the change of line give the asserted bound.

At any remaining vertex $x$ at least two coordinate directions have lower neighbours. Choose one lower neighbour $y$ and write $u_y$ for the link from $x$ to $y$. Join each other lower neighbour $z$ to $y$ by a previously revealed path with transport $P_{zy}$. For perpendicular links use the two sides completing their plaquette. For opposite links use two such paths through a lower neighbour in another direction. Thus
$$
 H_z=u_y^{-1}u_zP_{zy}
$$
is a closed holonomy of length at most six. At fixed past set $u_y$ to one by simultaneous left multiplication. Each invariant polynomial of degree at most $k$ then becomes a polynomial of degree at most $k$ in the $H_z$. The matrix entries must be retained, since the past fixes frames at the other vertices.

For a Haar orthonormal basis $D\varphi$ of the gradient space in (65s), chosen independently of $V$, the coefficients are
$$
 \langle C_i,D\varphi\rangle=
 \mathbb E_{\omega_i}\left[
 p_0(u)\langle N_i-b_0(u),D\varphi(u)\rangle
 \,\middle|\, X_{i-1},V\right]\;.
 \tag{65u}
$$
Each is centred given $X_{i-1}$. The degree in (65s) grows with $L$, and the earlier history in (65u) can occupy a positive fraction of the slice.

The degree-two contribution in (65u) need not cancel. Choose a perpendicular pair at $x$ and let $\varphi$ be the real trace of the corresponding square, normalised by the Haar $L^2$ norm of its gradient at fixed past. With $\Delta=\operatorname{div}D$ on the group of new links, set
$$
 Y_i=-p_0\Delta\varphi-2\langle Dp_0,D\varphi\rangle\;.
$$
Integrating the signed expression for $C_i$ by parts gives $\langle C_i,D\varphi\rangle=2\rho\,\mathbb E_{\omega_i}[Y_i(U)\mid X_{i-1},V]$. Since $p_0Y_i=-\operatorname{div}(p_0^2D\varphi)$, $Y_i$ is conditionally centred and $\int p_0Y_i\varphi=\int p_0^2|D\varphi|^2>0$. The test function is gauge invariant by covariance of the conditional density. For $m=L/4$ and $P$ the moved line indicator as a multiplication operator,
$$
 \mathbb E_{\omega_i}\big[\langle C_i,D\varphi\rangle Y_i(V)\big]
 =2\rho\,\frac{\|T^{m/2}P Y_i T^{m/2}\|_{\rm HS}^2}
                    {\|T^{m/2}P T^{m/2}\|_{\rm HS}^2}>0\;.
$$
Indeed $T$ has dense range on invariant functions for $\beta>0$. The exponential series of the crossing kernel tests against all real coordinate monomials on the links, which are dense by Stone–Weierstrass. Gauge averaging preserves strict positivity of the quadratic form on invariant functions, as do the two invertible spatial half weights. Since $PY_i$ is nonzero, the numerator is positive. This identifies a surviving component but gives no uniform lower bound in $L$.

Smallness of the reordered sum at the threshold in (65r) on one sufficiently large dyadic box would give exponential decay of the original sum. Indeed it implies (72c), hence $\mathcal R(K_1)=O(e^{-cL})$ at every larger dyadic size by the induction after (72d). By (72k) and the lower bound for $t$ there, $\omega_{U,V}$ differs from the product of its marginals by $O(e^{-c'L})$ in total variation. The density ratio on their common support is at most $\exp(C_\beta L^3)$ by conditioning on the other links and counting plaquettes meeting the slices. Thus the mutual information is exponentially small by $x\log x\le(1+C_\beta L^3)(x-1)$ for $1\le x\le\exp(C_\beta L^3)$, and (65t) applies to the original order. The sum of squares in (65u) for the remaining groups is still open.

### A subtraction at uniform coupling

Let $L$ be divisible by $16$, $l=L/2$, $m=l/2$, $h=m/2$ and take spatial periods $L,L,L$. At uniform coupling $b$ write
$$
 z=\frac{Z_{2l}}{Z_l^2}=\frac1{1+x_*},\qquad
 w_L=g(x_*),\qquad g(x)=\sqrt{\frac{x}{1+x}}\;.
$$
Let $M_i$ sum the spatial plaquette traces on slice $i$, taking real parts as in $S_i$. For $j=l,2l$ put
$$
 Y=\sum_{i=h/2}^{3h/2-1}\big(S_i+(M_i+M_{i+1})/2\big),\qquad
 C_j=\operatorname{Cov}_j(Y,\tau_mY),\qquad
 \Delta=\mathbb E_l Y-\mathbb E_{2l}Y\;,
$$
where $\tau_m$ translates by $m$ steps on either torus. The two sums are separated by at least $h$ steps. On the shorter torus the two halves are conditionally independent reflections given the spatial links at $0,m$. Thus $C_l$ is the variance of the conditional mean of $Y$ given these links.

For $z<1$ we have
$$
 (w_L')^2=\frac{16z^2}{1-z}\Delta^2
 \le 8\mathcal D_L\le 8\mathcal C_L,\qquad
 \mathcal C_L=C_l-2z(C_{2l}+\Delta^2)\;.
 \tag{66}
$$
Here $\mathcal D_L$ retains only the diagonal terms specified below. Indeed $Z_j'/Z_j=(j/h)\mathbb E_jY$, so $z'=-8z\Delta$. With $T$ at coupling $b$ set
$$
 H=\frac{T^m}{\sqrt{Z_l}},\qquad
 A=\frac{T^{h/2}(T^h)'T^{h/2}}{\sqrt{Z_l}}-(\mathbb E_lY)H\;.
$$
The prime varies all Wilson weights in the indicated power. Both operators are self-adjoint. Inserting the centred sum in the traces gives
$$
 \begin{aligned}
 \operatorname{Tr} H^2&=1,& \operatorname{Tr} H^4&=z,& \operatorname{Tr} HA&=0,\\
 \operatorname{Tr} H^3A&=-z\Delta,& \operatorname{Tr} A^2&=C_l,& \operatorname{Tr} H^2A^2&=z(C_{2l}+\Delta^2)\;.
 \end{aligned}
$$
Choose a transfer eigenbasis diagonalising the compression of $A$ to each eigenspace. The basis can be chosen measurably in $b$ by applying Gram–Schmidt to projections of a countable dense set, first for $T$ and then for each compression of $A$. Write $a_i=\lambda_i^m/\sqrt{Z_l}$ and $d_i=A_{ii}$. Expanding and using $\sum_i a_i d_i=0$ gives
$$
 \begin{aligned}
 z\Delta&=\sum_{i<j}a_i a_j(a_i d_j+a_j d_i),\\
 \mathcal C_L&=\mathcal D_L+\sum_{i\ne j}(1-a_i^2-a_j^2)|A_{ij}|^2,\qquad
 \mathcal D_L=\sum_{i<j}(a_i d_j+a_j d_i)^2\;.
 \end{aligned}
$$
Since $\sum_i a_i^2=1$, the coefficients are nonnegative and $\sum_{i<j}a_i^2a_j^2=(1-z)/2$. Cauchy–Schwarz proves (66). In particular the coefficient of a transition from the vacuum to $j>0$ in $\mathcal C_L$ is just $\sum_{k\ne0,j}a_k^2$. Such transitions drop out of $\mathcal D_L$ altogether.

### What failure of (60) would require

Fix $0<B<\infty$ and put $L_j=16\cdot2^j$, $\delta=1/48$. If (60) fails at some $b_*\in[0,B]$ for every $L_j$, there are pairwise disjoint intervals $I_j\subset[0,b_*]$, $j\ge1$, on which $42\delta^2\le x_*(L_j)\le\delta$ and
$$
 \int_{I_j}\mathcal D_{L_j}(b)\,db
 \ge \frac{(g(\delta)-g(42\delta^2))^2}{8|I_j|}\;.
 \tag{67}
$$
Indeed let $b_j$ be the first coupling at which $x_*(L_j)=\delta$. At zero both partition functions equal one. For $j\ge1$, (63) applied at size $L_{j-1}$ gives $x_*(L_j)\le42\delta^2<\delta$ up to and including $b_{j-1}$. Take $I_j$ from the last time $x_*(L_j)=42\delta^2$ before $b_j$ to $b_j$. Integrate (66) by Cauchy–Schwarz.

In particular, summing (67) over $n\le j<2n$ and using $\sum_{j\ge n}|I_j|\to0$ gives
$$
 \frac1{n^2}\sum_{j=n}^{2n-1}\int_{I_j}\mathcal D_{L_j}(b)\,db
 \longrightarrow\infty\;.
$$
Thus an $O_B(\log L)$ bound on the integral of $\mathcal D_L$ or $\mathcal C_L$ over $b\in[0,B]$ with $42\delta^2\le x_*\le\delta$ would suffice for (60) throughout $[0,B]$.

The elementary bound still costs the volume. For the four consecutive translates of $Y$ by multiples of $h$, opposite pairs have covariance $C_l$ and adjacent pairs have covariance at least $C_l$. Indeed for $D=(T^h)'-(\mathbb E_lY)T^h$ the difference is $\|DT^h-T^hD\|_{\rm HS}^2/(2Z_l)$. The four translates sum to $S$ and each has variance at least $C_l$, so $16C_l\le\operatorname{Var}_l S$. Since $C_{2l}\ge0$ by the transfer trace, on $[0,B]$ this yields only
$$
 \int_0^B\mathcal C_L(b)\,db
 \le \frac{6lL^3}{16}\big(p_l(B)-p_l(0)\big)\;.
$$

### The Wilson action in the diagonal terms

For $0<b\le B$ expand only the crossing factor of $T$ in temporal gauge. For powers $n_e\ge0$ on the $3V$ spatial links put $|\mathbf n|=\sum_e n_e$. The term $T_{\mathbf n}$ includes $b^{|\mathbf n|}/\prod_e n_e!$, gauge averaging and both spatial half weights. Each operator is positive since $\operatorname{Re}\operatorname{tr}(UV^*)$ is a real inner product kernel and products, compression and congruence preserve positivity. For the unit eigenvectors $\psi_i$ used in (66) with $\lambda_i>0$ put
$$
 \pi_i=a_i^2,\qquad
 P_i(\mathbf n)=\frac{\langle\psi_i,T_{\mathbf n}\psi_i\rangle}{\lambda_i},\qquad
 r_i=\frac{\mathbb E_{P_i}|\mathbf n|}{b}
       -\langle\psi_i,(3V-M_0)\psi_i\rangle\;.
$$
Each $P_i$ is a probability law since $\sum_{\mathbf n}T_{\mathbf n}=T$. Zero eigenvalues give $a_i=d_i=0$ by the outer powers in $A$. The series and its derivative converge uniformly in the link variables. The derivatives of the two spatial weights contribute $(M_0T+TM_0)/2$, so $\langle\psi_i,T'\psi_i\rangle/\lambda_i=3V+r_i$. Differentiating $T^h$ gives $d_i=h a_i(r_i-\bar r)$ with $\bar r=\sum_i\pi_i r_i$. Thus
$$
 h^{-2}\mathcal D_L
 =\operatorname{Var}_\pi r-2\sum_i\pi_i^2(r_i-\bar r)^2\;.
 \tag{68}
$$
At $x_*\le1/48$ this lies between $(11/12)\operatorname{Var}_\pi r$ and $\operatorname{Var}_\pi r$. Indeed $1-\pi_0\le x_*$ by (58), and centring gives $\pi_0(r_0-\bar r)^2\le(1-\pi_0)\operatorname{Var}_\pi r$. For $i>0$ use $\pi_i\le1-\pi_0$.

High powers can be removed uniformly. Let $r^{(K)}$ replace $|\mathbf n|$ by $\sum_e n_e\mathbf1_{n_e<K}$ in the same basis and let $\mathcal D_L^{(K)}$ use this replacement in (68). For the falling factorial of order $K\ge2$ and the crossing plaquette $p(e)$, differentiating its weight alone gives
$$
 \sum_i\pi_i\mathbb E_{P_i}(n_e)_K
 =b^K\mathbb E_l s_{p(e)}^K\le b^K\;.
$$
Indeed summing against $\pi_i$ takes the trace against $T^{l-1}/Z_l$. Since $n^2\mathbf1_{n\ge K}\le K^2(n)_K/K!$, the triangle inequality for the sum of squares defining $\mathcal D_L$, (68) and Jensen's inequality give
$$
 \left|\sqrt{\mathcal D_L}-\sqrt{\mathcal D_L^{(K)}}\right|
 \le h\|r-r^{(K)}\|_{L^2(\pi)}
 \le 3hV K\sqrt{\frac{b^{K-2}}{K!}}\;.
$$
Taking $K=\lceil14\log L/\log\log L\rceil$ makes this $O_B(L^{-2})$ by $K!\ge(K/e)^K$. For $L=L_j$ we have $h=L_j/8$, so by (67)–(68) it would suffice to prove
$$
 \int_{I_j}\operatorname{Var}_\pi r^{(K)}\,db
 \le C_B L_j^{-2}\log L_j\;.
 \tag{69}
$$
Indeed this would give $\int_{I_j}\mathcal D_{L_j}\,db=O_B(\log L_j)$, contradicting the divergence after (67). The integrated bound before (68) gives only $O_B(L_j^2)$ on the left of (69).

#### Energy and entropy in the electric representation

Use the transfer of (57), shifting the action to plaquette weights $w(g)=e^{-\beta(1-s(g))}$. Write $T=D K D$ on invariant functions, with $D$ the spatial half weight and $K$ product convolution by $w$. Normalise by the largest eigenvalue $\lambda_0$ for these weights. Take spatial side $L$ dyadic and at least eight. In
$$
 w=\sum_\sigma d_\sigma k_\sigma\chi_\sigma,\qquad
 p_\sigma=d_\sigma^2 k_\sigma\;,
$$
the coefficients $k_\sigma$ are nonnegative by the tensor power expansion and $\sum p_\sigma=w(1)=1$. Here $d_\sigma,\chi_\sigma$ denote dimension and unnormalised character. The labels are irreducible. Each choice of electric representations on the links gives a positive operator, since the corresponding term in $K$ is a nonnegative multiple of a product of Haar projections. The series converges absolutely in operator norm at fixed volume by the bound $|\chi_\sigma|\le d_\sigma$. These projections commute with site gauges. At every vertex the incident labels must admit an invariant tensor. Call a sequence of these label assignments a history, retaining the full spatial weights between steps.

Consider $A=(T/\lambda_0)^{\otimes 2}$. Mark a link of a time step when its two electric labels $\sigma,\sigma'$ admit an irreducible representation $\gamma$ with
$$
 \sigma'\subset\sigma\otimes\gamma,\qquad C_\gamma\le R^2\;,
$$
where $C_\gamma$ is the quadratic Casimir and inclusion means occurrence. This includes equal labels and allows every background $\sigma$. Multiplication by a Wilson loop in representation $\gamma$ obeys this selection rule on a singly traversed link, using the dual for reverse orientation. The two labels at an intermediate step belong to independent copies. The selection rule there is a restriction, and we allow $\gamma$ to vary from link to link.

Write $A_F$ for the sum on a single step requiring all links of $F$ marked, with the others unrestricted. For $\beta\ge1$, $r=\operatorname{rank}G$ and sufficiently small $(1+R)/\sqrt\beta$,
$$
 \|A_F\|\le q^{|F|},\qquad
 q=\left[C_G\left(\frac{1+R}{\sqrt\beta}\right)^r\right]^{c}\;.
 \tag{68a}
$$

First, with $d=\dim G$, for each fixed integer $k\ge1$,
$$
 k_\sigma\le C_k\beta^{-d/2}(1+C_\sigma/\beta)^{-k},
 \qquad \max_\sigma p_\sigma\le C_G\beta^{-r/2}\;.
$$
Indeed $\|(1-\Delta/\beta)^k w\|_1\le C_k\beta^{-d/2}$ by the nondegenerate unique minimum of $1-s$ at one. In a derivative of order $2j$ the factors with just one derivative of $s$ gain $O(|g-1|)$, so integration costs at most $C_j\beta^{j-d/2}$. Integrate against $\overline{\chi_\sigma}/d_\sigma$ and take $k>d$ in the resulting bound, using the Weyl dimension estimate $d_\sigma^2\le C(1+C_\sigma)^{(d-r)/2}$. For a fixed $\sigma$ there are at most $C(1+R)^r$ possible $\sigma'$. Indeed the highest weight of $\sigma'$ is dominated by the sum of those of $\sigma,\gamma$, and the reverse bound uses $\gamma^*$. Pairing with the fundamental coweights bounds the difference by $C(1+R)$ in each coordinate by the Casimir formula. Thus the absolute value of the restricted two-copy link kernel is bounded by
$$
 \sum_{\sigma,\sigma'\ \mathrm{allowed}}p_\sigma p_{\sigma'}
 \le C_G((1+R)/\sqrt\beta)^r\;.
$$

We must pay for replacing a crossing weight by one. Denote the transfer with this replacement on $F$ by $T_F$. First take links inside distinct spatial cubes of side four in a fixed tiling, with at least one lattice step to the faces. Then
$$
 \|T_F\|\le C^{|F|}\lambda_0\;.
 \tag{68b}
$$
Indeed $\operatorname{Tr}T_F^n/Z_n$ is the expectation of the product of the inverse weights on the corresponding columns of temporal plaquettes. Apply the chessboard argument after (71) in the spatial directions to these positive functions, treating the whole time circle as part of each block. Each column costs at most the $1/(L/4)^3$ power of its fully reflected expectation.

Each deleted plaquette bounds a unit three-cube inside its column's block with five retained faces. Its defect $1-s$ is at most five times the sum of theirs, by expressing the holonomy as a product of the five transported holonomies and using the squared distance formula. Choose the transverse step strictly inside the block and use it throughout each column. Each retained face is used at most twice. The action left is at least $1/11$ of the full action. Thus the fully reflected expectation is bounded by $Z_n(\beta/11)/Z_n(\beta)$, with log at most $CnL^3+O(L^3\log\beta)$ by the two partition bounds before (72b.2), using $nL^3,(n-1)L^3$ there. Take $n$th roots and let $n\to\infty$ at fixed $L,\beta$ to prove (68b).

For general $F$ choose a translated tiling and a subset $F'$ as above of size at least $c|F|$, by averaging the shifts and keeping one link per block. Positivity gives $0\le A_F\le A_{F'}$. In the kernel of $A_{F'}$ bound only the restricted factors by the character estimate. This gives pointwise domination by the stated link factors times the nonnegative kernel of $(T_{F'}/\lambda_0)^{\otimes2}$. It bounds the operator norm by applying the latter to the absolute value of the input. This proves (68a), including the magnetic weights and the vacuum normalisation.

##### Summing the histories

Regard each spatial link at a step as a temporal plaquette. Join two such plaquettes when they have a common vertex in space-time. In $A^\ell$ the sum of the terms for which a specified plaquette belongs to a connected marked component of size at least $k$ has norm at most
$$
 \sum_{n\ge k} \exp[-n(\log(1/q)-\log C)]\;.
 \tag{68c}
$$
Indeed fix the exact component, requiring its external neighbours unmarked. These conditions factor by time step. Each restricted step is positive and bounded above by the operator requiring just the prescribed marks on that step. The product therefore has norm at most $q^n$. The number of connected sets is at most $C^n$ by bounded degree. This counts arbitrary motions, branchings and reconnections, without positivity of a product of steps. In particular the exponent is positive for $R=\epsilon\sqrt\beta$ with $\epsilon$ sufficiently small and $\beta$ sufficiently large. For a specified starting plaquette the same estimate with $k=\ell$ bounds the sum restricted to components reaching the last step, by the same count.

##### Why the restriction on the labels matters

On each step take a fixed spatial coordinate square of side $L$ cut open at the periods. Call a site good when both links in the positive planar directions are unmarked. Let $B$ be the sum of terms in $A$ with a nearest-neighbour crossing of good sites in each of the two directions. Then
$$
 0\le B\le A,\qquad \|A-B\|\le C e^{-cL},\qquad
 \|A^\ell-B^\ell\|\le C\ell e^{-cL}\;.
 \tag{68d}
$$
Indeed a failed crossing gives a transverse path of bad sites meeting at sides or corners, by following the boundary of the reachable set. For a simple path of $n\ge L$ sites choose one marked link at each. They are distinct. The positive operators for the union of events are bounded above by the sum, so (68a) gives the bound after summing $L^2 C^n$ choices and decreasing $\epsilon$. The last bound follows by telescoping. The crossings in one step meet each other and intersect those on the next step in spatial projection. Thus this family of connected histories carries almost the full norm even in the vacuum.

In fact absolute summation fails for a local Wilson loop when only the endpoints are antisymmetrised. At any fixed sufficiently large $\beta$ there is a real part $f$ of a normalised irreducible plaquette trace and a sequence of dyadic sides tending to infinity for which the following holds. In the vacuum covariance of $f$ on two temporal plaquettes with $\ell\ge2$ intervening empty steps, the absolute contributions of the individual ordered histories in $B^\ell$ sum to at least
$$
 c_\beta-C\ell e^{-cL}\;.
 \tag{68e}
$$

Write $Q=T/\lambda_0$ and $\psi$ for its positive unit vacuum. For a real class function $f$ invariant under inversion let $Q_f$ insert $f$ at the given link in the crossing weight of $Q$. This is self-adjoint and $\|Q_f\|\le\|f\|_\infty$ by kernel domination. The covariance equals $\langle v_f,A^\ell v_f\rangle$ with
$$
 v_f=(Q_f\psi\otimes\psi-\psi\otimes Q_f\psi)/\sqrt{2}
$$
by expansion. Let $J$ be $Q$ restricted to the trivial label on that link, so $J=Q_{f_0}$ with $f_0=k_{\mathbf1}/w$. By (68b), $\|J\|\le C k_{\mathbf1}\le C\beta^{-d/2}$.

For $J_+=Q-J$ and $b=\langle\psi,J_+\psi\rangle\ge1/2$ we have $\|(J_+-b)\psi\|\ge c_\beta>0$ uniformly in $L$. Indeed $D^{-1}J_+\psi$ has zero Haar mean in this link. Taking $g$ to be the Haar average of $D\psi$ in the link gives $J_+\psi\perp D^{-1}g$. The ratio of values of $D$ on the link is at most $e^{4\beta}$ and that of $\psi/D$ at most $e^{2\beta}$ by the convolution kernel. Thus $D^{-1}g$ lies between $e^{-10\beta}\psi$ and $e^{10\beta}\psi$. Pairing with $D^{-1}g$ proves the claim.

The linear functional $f\mapsto\langle\psi\otimes\psi,(J_+\otimes Q)v_f\rangle$ therefore has absolute value $\|(J_+-b)\psi\|^2/\sqrt{2}$ at $f_0$. Its norm is bounded uniformly. Approximate $f_0$ uniformly at fixed $\beta$ by a polynomial in $s$, hence a finite real combination of normalised real character parts by tensor products. At least one character part in the finite list has absolute pairing bounded below in each volume, hence a single one works on a subsequence. Its representation need not be the defining one.

Let $B'$ impose in $B$ also a nontrivial label on this link in the first copy. Positivity and (68d) give $\|B'-J_+\otimes Q\|\le Ce^{-cL}$. Thus
$$
 \langle v_f,B' B^{\ell-2} B'v_f\rangle
 \ge |\langle\psi\otimes\psi,B'v_f\rangle|^2-C\ell e^{-cL}
 \ge c_\beta-C'\ell e^{-cL}\;.
$$
For the first inequality replace the middle power by $A^{\ell-2}$ and keep the vacuum term. The left side sums a subset of the ordered histories, proving (68e). Distinguishing the two copies at the ends lets the vacuum propagate in the middle. In the full sum $B$ commutes with exchange, so that term cancels. The open problem is to bound the remaining signed contribution in the antisymmetric space.

##### Antisymmetry at every step

Write $Q=\sum_\alpha Q_\alpha$ for the one-step expansion, where $\alpha$ specifies all labels of a spatial slice. Group by the unordered pair $\eta=\{\alpha,\alpha'\}$ at each step, including the diagonal case. Write $O_\eta$ for its distinct orderings. If $\mathsf S$ interchanges the copies, put
$$
 C_\eta=\sum_{(i,j)\in O_\eta}
              Q_i\otimes Q_j,\qquad
 C_\eta^-=P_- C_\eta P_-,
 \qquad P_-=(1-\mathsf S)/2\;.
$$
We interchange the two whole lists. Each $C_\eta$ is positive and commutes with $\mathsf S$. Consequently
$$
 P_- A^\ell P_-=\sum_{\eta_1,\ldots,\eta_\ell}
                  C_{\eta_\ell}^-\cdots C_{\eta_1}^-\;.
 \tag{68f}
$$
All regroupings at fixed volume are absolutely convergent in trace norm since the one-step terms are positive with summable traces. In particular no intermediate vacuum from the symmetric space occurs in (68f).

Fix $R=\epsilon\sqrt\beta$ with $\epsilon>0$ small. For small $\delta>0$ and large $D_0$, call an unmarked pair typical if both labels satisfy
$$
 \delta\beta\le C_\sigma\le D_0\beta\;.
$$
All other pairs are atypical. Under the two independent weights $p_\sigma$ their mass is at most
$$
 u=C_G\left[(\epsilon+\beta^{-1/2})^r+
          (\delta+\beta^{-1})^{d/2}+D_0^{-1}\right]\;.
$$
Indeed for the lower tail sum the dimension bound before (68b) over $O((1+\sqrt{\delta\beta})^r)$ weights. For the upper tail use $\sum_\sigma C_\sigma p_\sigma=-\Delta w(1)=d\beta$. If $\sigma'\subset\sigma\otimes\gamma$, then $\gamma\subset\sigma^*\otimes\sigma'$, so $\sqrt{C_\gamma}\le\sqrt{C_\sigma}+\sqrt{C_{\sigma'}}$ by the triangle inequality for the infinitesimal generators. In particular $C_\gamma>4D_0\beta$ forces an upper-tail label.

For $\ell=L/2$ use the Schatten norm $\|\cdot\|_\ell$ and put $\mathcal Z=\operatorname{Tr}A^\ell$. For $L\ge C\log(2+\beta)$, if a step requires atypical pairs on $F$ and imposes any further restrictions on the ordered labels, its sum $E$ satisfies
$$
 \frac{\|E\|_\ell}{\|A\|_\ell}\le q^{|F|},\qquad q=(C_G u)^c\;.
 \tag{68g}
$$
Indeed drop the further restrictions by positivity and thin $F$ as in (68a). On the retained links the absolute kernel bound is $u$. In (68b) take the $\ell$th root at $n=\ell$ instead of the limit, so the cost per retained link is bounded for $L\ge C\log(2+\beta)$. Pointwise kernel domination bounds the trace of the $\ell$th power by integrating around the circle. This gives (68g), also for fractional weights between zero and one on the labels. The operator norm bound holds as before.

Choose the constants so $q$ is sufficiently small for all sufficiently large $\beta$. By Schatten Hölder the absolute trace of a product of restricted steps divided by $\mathcal Z$ costs at most $q^n$ for $n$ prescribed atypical pairs, also with $P_-$ inserted. Thus (68c) applies to connected atypical components in (68f) after summing all histories of each exact component.

##### An obstruction inside the typical band

In each of the $L$ parallel spatial planes perpendicular to direction three use the two crossings of (68d), now requiring both outgoing planar links at each good site to be typical. Let $\mathcal H$ require that in at least one plane the crossings occur at every step. This gives a connected set of typical pairs spanning the time circle. For each fixed sufficiently large $\beta$ and dyadic sides we have
$$
 \liminf_{L\to\infty}
 \frac{1}{\mathcal Z}\sum_{\boldsymbol\eta\in\mathcal H}
 \left|\operatorname{Tr}
        (C_{\eta_\ell}^-\cdots C_{\eta_1}^-)\right|
 \ge \frac{1}{98}\;.
 \tag{68h}
$$
If the signed trace decays exponentially, the lower bound improves to one.

First the signed sum on $\mathcal H^c$ costs at most $e^{-cL^2}$ after normalisation. Prescribe the first failed step in each plane, giving at most $\ell^L$ choices. At a step with $j$ failures use the bad paths of (68d) in these $j$ disjoint planes. By positivity and (68g) the Schatten norm relative to $\|A\|_\ell$ is bounded by
$$
 \left(L^2\sum_{n\ge L}(Cq)^n\right)^j\le e^{-cLj}\;.
$$
Multiply the bounds and absorb $\ell^L$. The same argument works with any additional stepwise weights in $[0,1]$ on the ordered labels, taking the trace with a single $P_-$.

Write $z=\operatorname{Tr}Q^{2\ell}/(\operatorname{Tr}Q^\ell)^2=1/(1+x_*)$. If (60) fails at every size, the full signed sum divided by $\mathcal Z$ is $(1-z)/2\ge1/98$, proving (68h). Suppose instead that (60) holds at some size. We show the lower bound $1-o(1)$ in this case by distinguishing the two terms of $P_-$ using only unordered pairs.

Let $I$ be the band $\delta\beta\le C_\sigma\le D_0\beta$, and $Q_I$ the restriction of $Q$ at a single link. The one-copy argument above gives $\|Q-Q_I\|\le1/2$ after adjusting the constants. Since $D^{-1}Q_I\psi$ has zero Haar mean on the link, the proof of (68e) gives
$$
 \|Q_I\psi\|^2-\langle\psi,Q_I\psi\rangle^2\ge c_\beta>0\;.
$$
Attach an independent bit to each sampled label $\sigma$ with probability $1/2+\nu\mathbf1_I(\sigma)$ of one. Choose $\nu=e^{-2\beta}/4$. Summing the label with the bit fixed gives one of the two weights
$$
 w/2\pm\nu\sum_{\sigma\in I}d_\sigma k_\sigma\chi_\sigma\;.
$$
The sum is real by closure under duals and has modulus at most one. Since $w\ge e^{-2\beta}$, each weight lies between $w/4$ and $3w/4$. Thus after summing labels the bits are ordinary conditionally independent observations of temporal plaquettes, with probabilities given by these weights divided by $w$. This holds both on two circles and on the joined circle. The transfer for bit one is $Q/2+\nu Q_I$, so the vacuum covariance of consecutive bits on the same spatial link is at least $\nu^2 c_\beta$.

Sample at $k=\lceil C_\beta\log L\rceil$ parallel links in direction one at consecutive positions along direction three. Let $d_{t,i}$ be the difference of the two bits at link $i$ and step $t$, pairing steps $t$ and $t+\ell$ on the joined circle. Define
$$
 F=\prod_{t=1}^\ell\operatorname{sgn}\left(\sum_{i=1}^k
                    d_{t,i}d_{t+1,i}\right),\qquad d_{\ell+1,i}=d_{1,i}\;,
$$
with sign zero at zero. Interchanging the lists at one step reverses two signs. Thus the mean of $F$ over the bits for any ordered history depends only on $\boldsymbol\eta$ and has modulus at most one.

For transfer in time or direction three on either geometry, the transverse periods lie in $[L/2,L]$. Choose $s\in[L/8,L/4]$ obtained by doubling a size satisfying (60). By (63) and the proof of (65.2), $s^4(P(s)-P_\infty)\le Ce^{-cs}$. For the transfer $Q^\prime$ normalised by its largest eigenvalue in that direction this gives
$$
 \log\operatorname{Tr}(Q')^s\le sL^3(P(s)-P_\infty)\le Ce^{-c'L}\;,
$$
by period monotonicity and the infinite-length limit at fixed transverse periods. In particular the second eigenvalue is uniformly below one and $z\to1$. Thus $\mathbb E[d_{t,i}d_{t+1,i}]\ge c_\beta>0$ except at $t=\ell$ on the joined circle, where it is at most $-c_\beta$. Indeed on separate circles one gets twice the adjacent covariance. On the joined circle subtract twice the covariance at distance $\ell-1$ and reverse the sign at the closing step. The long powers can be replaced by the vacuum projection in trace norm by the displayed estimate.

For a fixed comparison write $X_i=d_{t,i}d_{t+1,i}$, reversing the sign for the last comparison on the joined circle. Let $R_3$ denote the normalised transfer along direction three, using the tensor square on separate circles. The $X_i$ depend on single slices for this transfer. Average the bits there to obtain multiplication operators $g=\mathbb E[X_i\mid\mathrm{slice}]$ and $G_h=\mathbb E[e^{-hX_i}\mid\mathrm{slice}]$. For the unit vacuum $\Omega$ of $R_3$ the trace estimate gives $\langle\Omega,g\Omega\rangle\ge c_\beta>0$. With $\gamma>0$ the uniform gap below one for $R_3$, for $v=a\Omega+b$ a unit vector with $b\perp\Omega$,
$$
 \langle v,R_3^{1/2}G_h R_3^{1/2}v\rangle
 \le 1-\gamma\|b\|^2-h c_\beta|a|^2+
        h(2\|b\|+\|b\|^2)+O(h^2)\;.
$$
This uses $|X_i|\le1$. Absorbing the mixed term gives norm at most $1-hc_\beta/2$ for fixed sufficiently small $h>0$. Thus
$$
 \mathbb P\left(\sum_i X_i\le0\right)
 \le\frac{\operatorname{Tr}\big[(R_3^{1/2}G_hR_3^{1/2})^k R_3^{L-k}\big]}
          {\operatorname{Tr}R_3^L}
 \le 2(1-hc_\beta/2)^k\;.
$$

For large enough $C_\beta$ the sum over the $\ell$ comparisons tends to zero. Weight each grouped trace by the bit average of $F$. Since the weight is invariant at every step, keep just one $P_-$ in the trace. Expanding it gives, after normalisation,
$$
 \tfrac{1}{2}(\mathbb E_{\rm separate}F-z\mathbb E_{\rm joined}F)
 =1-o(1)\;.
$$
The part on $\mathcal H^c$ still vanishes. After taking out the single $P_-$, fixing the bits gives stepwise weights in $[0,1]$ on ordered labels, so its absolute cost after summation over bit patterns is at most $4^{k\ell}e^{-cL^2}=o(1)$. This proves (68h). The proof still applies if at each step we keep only the unordered pair of lists of band indicators on this row and the locations of the typical pairs throughout the slice. Both the bit average and the event $\mathcal H$ are then determined. The obstruction is the relative order of successive pairs, which can survive the loss of their individual orders. No vacuum term passes between the antisymmetric factors in (68f).

##### Interchange on each link separately

A coarser grouping records only the unordered pair at each link, summing over all assignments to the two copies before applying $P_-$. The step still commutes with $\mathsf S$. The statistic used above loses its signal under this grouping. Average $F$ over independent interchanges of the two bits at every sampled link and step to obtain $\bar F$. Its bit expectation now depends only on the unordered link pairs.

Indeed $\bar F=0$ unless some $i$ has $d_{t,i}\ne0$ at every step. Otherwise, at each $i$ the nonzero sites form paths on the time circle. On each path choose signs on the sites whose products across edges equal $-1$ at the closing step and $+1$ elsewhere. Multiplying the differences by these signs preserves the interchange average and reverses $F$. Given the fields the bit probabilities are in $[1/4,3/4]$, independently at distinct positions. Thus on either geometry
$$
 \mathbb E|\bar F|\le k(5/8)^\ell\;.
$$
The bound on $\mathcal H^c$ still applies, so the weighted trace on $\mathcal H$ for this statistic is exponentially small.

The distinction persists for arbitrary statistics of sparse noisy observations. To compare with the second case of (68h), suppose (60) holds and reduce $\nu>0$ there if necessary. Use $k=\lceil C_\beta\log L\rceil$ positions equally spaced up to rounding along direction three. The proof of (68h) still works with the order retained across positions, using the larger gaps in the exponential moment bound. With only the unordered bits at each link, every statistic bounded by one gives a normalised weighted trace tending to zero, also on $\mathcal H$.

Indeed for one position the operator for an unordered outcome $b$ on the antisymmetric space is positive and bounded above by $p_b(1+2\nu)^2 P_- A P_-$, where $p_b$ is its probability for two fair bits. Schatten Hölder and summation over outcomes bound the normalised absolute trace sum for these bit sequences by $(1+2\nu)^{2\ell}(1-z)/2$, exponentially small for sufficiently small fixed $\nu$. Thus the bit laws on the two geometries differ exponentially little in total variation.

The different positions can be made independent up to $O(ke^{-cL/k})$ in total variation. For transfer in direction three with kernel $R_3$, the joint slice density is proportional to the cyclic product of kernels of $R_3$ raised to the successive gap lengths. Replace each power by the vacuum projection. The Hilbert–Schmidt error for a gap $h$ is $O(e^{-ch})$ by the pressure argument in (68h) with a dyadic multiple of a size satisfying (60) $s\in[h/2,h]$, since $(L/s)^3 e^{-cs}$ is exponentially small in $h$. Integrating the absolute telescoping error uses the cyclic trace bound by the product of Hilbert–Schmidt norms of the absolute kernels. The other factors have norms $1+O(e^{-ch_{\min}})$. The vacuum product gives independent slices and the bit sampling is local to each slice. Comparing with the product of the actual marginals costs at most another factor $k$. The bound on $\mathcal H^c$ applies as before. This use of (60) checks the loss of the ordering signal and supplies no estimate for the sharp labels.

##### The cost of summing operator norms

For a list $\zeta$ of unordered pairs, one pair per spatial link, put
$$
 E_\zeta=\sum_{(\alpha,\alpha')\in O(\zeta)}
                Q_\alpha\otimes Q_{\alpha'},\qquad
 E_\zeta^-=P_-E_\zeta P_-\;.
$$
Here $O(\zeta)$ consists of the distinct orderings of the pairs at all links, with the site projections enforcing the invariant tensor conditions. Simultaneous exchange preserves this set, so (68f) holds with these operators.

Fix sufficiently large $\beta$ and the band of (68g). For all sufficiently large dyadic $L$ there is a family $\mathcal G$ of lists with the two typical crossings in one fixed plane and a positive fraction of all links typical. For every $\ell\ge1$ it satisfies
$$
 \sum_{\zeta_1,\ldots,\zeta_\ell\in\mathcal G}
 \left\|E_{\zeta_\ell}^-\cdots E_{\zeta_1}^-\right\|
 \ge \exp(c_\beta L^3-C_\beta\ell)\;.
 \tag{68i}
$$
Thus even after antisymmetrising at every step, the sum of operator norms grows exponentially in the spatial volume at $\ell=L/2$.

By the 19-colouring before (65e.8), choose a set $S$ of at least $3L^3/19$ spatial links, no two on a common plaquette. Require in addition to the crossings that at least half of $S$ be typical. For $B=\sum_{\zeta\in\mathcal G}E_\zeta$, (68g) in operator norm and the proof of (68d) give
$$
 0\le B\le A,\qquad \|A-B\|\le Ce^{-cL}+2^{|S|}q^{|S|/2}\;.
$$
Choose $q$ small enough that the second term decays exponentially.

For $J\subset S$ write $R_J$ for the Haar $L^2$ projection onto functions $h$ for which $D^{-1}h$ has zero Haar mean in each link in $J$ separately. Then
$$
 \|R_J\psi\|^2\le e^{-c_\beta|J|}\;.
 \tag{68j}
$$
Indeed, given the links off $J$, the spatial weight factors as a constant times $\prod_{i\in J}D_i$. In this fibre $R_J=\prod_{i\in J}(1-P_i)$ where $P_i$ projects onto $D_i^{-1}$ in that coordinate. By $\psi=Q\psi$ the restriction of $\psi$ to the fibre is a positive mixture of products with factors $h_i(u)=D_i(u)w(uv_i^{-1})$, using unprojected convolution on the invariant input $D\psi$. Uniformly in $u,v_i$ and the exterior,
$$
 c_\beta h_i\le P_i h_i\le C_\beta h_i
$$
since the ratios of values of $D_i$ and $w$ are bounded at fixed coupling. For small fixed $\eta_\beta>0$ each $1-\eta_\beta P_i$ therefore sends its factor into $[0,(1-c'_\beta)h_i]$ pointwise. Apply the product to the mixture and use $R_J\le\prod_{i\in J}(1-\eta_\beta P_i)$ in operator order. Pairing with $\psi$ gives (68j).

Let $J$ now be the typical links of $S$ in the last list of a product $H$ in (68i). Both labels on every such link are nontrivial, so the range of $H$ lies in $R_J\otimes R_J$. Write $v=(\phi\otimes\psi-\psi\otimes\phi)/\sqrt{2}$ for a unit $\phi\perp\psi$. By (68j),
$$
 |\langle v,Hv\rangle|\le\|R_J\psi\|\|H\|\le e^{-c_\beta L^3}\|H\|\;.
$$
Take $\phi$ proportional to $Q_I\psi-\langle\psi,Q_I\psi\rangle\psi$, whose norm before normalisation is bounded below in the proof of (68h). Since $0\le Q_I\le Q$, Cauchy–Schwarz gives
$$
 \langle v,Av\rangle=\langle\phi,Q\phi\rangle
 \ge |\langle\phi,Q_I\psi\rangle|^2\ge c_\beta\;.
$$
Thus $\langle v,Bv\rangle\ge c'_\beta>0$ for large $L$. The products sum to $P_- B^\ell P_-$, and $\langle v,B^\ell v\rangle\ge\langle v,Bv\rangle^\ell$ by positivity. Summing proves (68i). The proof uses only the locations of the typical pairs and therefore still applies if we record just the typical or atypical status at each link.

##### Energy and entropy for the exact labels

The trace taken before the absolute value admits a different estimate. Write $V=L^3$, $N=3V$, $\ell=L/2$ and $r=\operatorname{rank}G$. For any fixed $p>r$, let
$$
 b_\sigma=\beta^{-r/2}(1+C_\sigma/\beta)^{-p}\;.
$$
For $L\ge C\log(2+\beta)$ and $\beta\ge1$, the trace of each grouped history satisfies
$$
 \frac{\left|\operatorname{Tr}(E_{\zeta_\ell}^-\cdots E_{\zeta_1}^-)\right|}
      {\mathcal Z}
 \le C_p^{N\ell}\prod_{t,e} b_{\sigma_{t,e}} b_{\sigma'_{t,e}},
 \qquad \zeta_{t,e}=\{\sigma_{t,e},\sigma'_{t,e}\}\;.
 \tag{68k}
$$
In particular the cost per pair in the band is $r\log\beta-O(1)$ in the exponent. To obtain the full coefficient $r$ we integrate the site gauges before estimating the spatial weights.

Since $\sum_\sigma b_\sigma\le C_p$ by summing over highest weights, the bound costs at most $e^{C N\ell}$ even for unrestricted changes. For fixed $0<\eta<1$ and $0<\delta_1<1/2$, consider histories in which at least $\eta N\ell$ positions have one highest weight within $\beta^{1/2-\delta_1}$ of either highest weight at the same link one step earlier. We may also allow comparison with any fixed bounded number of neighbouring links at the preceding step. The sum of the left side of (68k) over these histories is at most
$$
 \exp\big[-N\ell(\eta r\delta_1\log\beta-C)\big]\;.
 \tag{68l}
$$
Indeed choose the positions and the comparisons at exponential cost. The weight sum on a restricted position given the preceding step is at most $C\beta^{-r\delta_1}$ by counting weights in the ball. Ignore the restrictions at the first step to open the circle, absorbing the loss $O(N\log\beta)$ into $O(N\ell)$ since $L\ge C\log(2+\beta)$. This proves exponential decay at sufficiently weak coupling on this family, allowing all positions outside it to vary freely.

We prove (68k) using the weak $L^3$ norm $\|f\|_{3,\infty}=\sup_{u>0} u\,\mathbb P_{\rm Haar}(|f|>u)^{1/3}$. For a single character we have
$$
 \|d_\sigma k_\sigma\chi_\sigma\|_{3,\infty}
 \le C_p\beta^{-d/6}b_\sigma,\qquad d=\dim G\;.
$$
Let $m=(d-r)/2$ be the number of positive roots and $\Delta$ the Weyl denominator. On the maximal torus the volume of $|\Delta|<t$ is at most $Ct^{r/m}$. To see this, normalise the positive roots to unit vectors. The sum of their orthogonal projections is $(m/r)I$ by Weyl invariance and simplicity. A proper subspace of dimension $h>0$ contains strictly fewer than $mh/r$ positive roots, since equality would put every remaining root in its orthogonal complement.

Locally the vanishing factors in $|\Delta|$ are comparable to absolute linear forms in the corresponding roots. For any proper nonempty subset of rank $h$ its product to power $-r/m$ is locally integrable. Indeed in polar coordinates on its span the radial integral converges by the strict count (for $h=r$ use that the subset is proper). On the unit sphere only lower rank subsets vanish, so the angular integral is finite by induction using tangent coordinates. For the full set the same angular bound holds. Integrating the sublevel set radially now gives $Ct^{r/m}$ times that angular integral. Compactness gives the claim.

The Weyl character and integration formulae therefore give
$$
 \mathbb P_{\rm Haar}(|\chi_\sigma|>u)\le C u^{-2-r/m}\;.
$$
Using $|\chi_\sigma|\le d_\sigma$ gives $\|\chi_\sigma\|_{3,\infty}\le C d_\sigma^{(1-r/m)/3}$. Combine this with $d_\sigma\le C(1+C_\sigma)^{m/2}$ and the bound on $k_\sigma$ before (68b), with $k$ sufficiently large. After division by $C_p\beta^{-d/6}b_\sigma$ the supremum norm is also at most $C\beta^{d/6}$.

Take $D_*\ge1$ and functions with $\|f_e\|_{3,\infty}\le1$ and $\sup|f_e|\le D_*$. Uniformly for $u_e,v_e\in G$, site integration gives
$$
 \int\prod_{e=xy}|f_e(g_x u_e g_y^{-1}v_e)|
                  \prod_x dg_x
 \le C^V D_*^3\;.
$$
Assign level $n_e=0$ to values at most one and level $n_e=j$ to values in $(2^{j-1},2^j]$. For fixed levels the arguments on any forest are independent Haar, by removing leaves. Use a spanning tree of maximum total level. For $F_j=\{e\, |\,n_e\ge j\}$, the tree contains a maximal forest of $F_j$, of size $r_j$, by the greedy construction. The contribution is at most
$$
 C^V 2^{-\sum_{j\ge1}(3r_j-|F_j|)}\;.
$$
A component with $v\ge2$ vertices and $b$ edges contributes $(6v-2b)/2-3$ to $3r_j-|F_j|$. For $v\le V/2$ the edge boundary has at least eight edges. Indeed without a full coordinate line, count two exits on each occupied line, with at least two lines in each of two directions. With a full line, at least $L/2$ of the planes perpendicular to it are mixed, each giving at least two exits. Thus the contribution is at least $(6v-2b)/8$, with a loss of at most three for the single possible larger component. The deficits $6v-2b$ count missing incidences and so control, up to a constant, the number of incident pairs of edges on opposite sides of the level. Hence
$$
 \sum_{j\ge1}(3r_j-|F_j|)
 \ge c\sum_{e\sim f}|n_e-n_f|-3\max_e n_e\;.
$$
Sum along a spanning tree of the graph of incident edges, fixing the level at an edge attaining the maximum. Each difference costs a convergent geometric series and the sum over maxima costs $O(D_*^3)$. This proves the site bound.

In the trace of $Q_\alpha$ insert the site gauge projection. The diagonal of the projected convolution is bounded in absolute value by the preceding integral with $v_e=u_e^{-1}$ and factors $d_{\alpha_e}k_{\alpha_e}\chi_{\alpha_e}$. Thus
$$
 \operatorname{Tr} Q_\alpha\le
 C_p^V\beta^{d/2-Nd/6}
 \frac{\int D^2}{\lambda_0}\prod_e b_{\alpha_e}\;.
$$
Keeping $2(L-1)L^2$ plaquettes in the spatial chain integration of (72b.1) gives $\int D^2\le(C\beta^{-d/2})^{2(L-1)L^2}$. The tree lower bound there with time length tending to infinity gives $\lambda_0\ge(c\beta^{-d/2})^{3V}$. The volume powers of $\beta$ cancel and $\beta^{O(L^2)}\le C^V$ in the stated range. Now bound the trace norm of $E_\zeta^-$ by the sum of products of these traces over at most $2^N$ assignments. Multiplication and $\mathcal Z\ge1$ give (68k).

For fixed $0<\eta<1$ we may also discard histories with at least $\eta N\ell$ atypical pairs at cost $e^{-cN\ell}$ in the normalised absolute trace sum. Indeed the mass of the atypical set under $b_\sigma b_{\sigma'}$ can be made arbitrarily small as in (68g), by choosing $\delta,\epsilon$ small and $D_0,\beta$ large. Sum (68k) after choosing the exceptional positions. The same bound holds for histories with
$$
 \sum_{t,e}\log\big[(1+C_{\sigma_{t,e}}/\beta)
                (1+C_{\sigma'_{t,e}}/\beta)\big]>K N\ell
$$
for $K$ sufficiently large, by reserving half the power $p$ in (68k).

Even after these deletions and (68l), the sum of absolute traces over $\mathcal H$ of (68h), now with the linkwise grouping, divided by $\mathcal Z$, is at least $e^{-C_\beta\ell}$ for large $L$. If (60) never holds, the signed sum before deletion is at least $1/98-o(1)$ by the first part of the proof of (68h), since $\mathcal H$ is determined by the unordered link pairs. Otherwise $\mathcal Z\to1$ by the trace estimate there. The histories in (68i) lie in $\mathcal H$ and their signed sum before deletion is
$$
 \operatorname{Tr}(P_- B^\ell)\ge\langle v,B^\ell v\rangle\ge(c'_\beta)^\ell\;.
$$
In either case the discarded cost is negligible.

Consequently the number of remaining histories with nonzero trace is between $(c\beta^r)^{N\ell}$ and $(C\beta^r)^{N\ell}$ for every sufficiently large fixed $\beta$ and all sufficiently large $L$ depending on $\beta$. The lower bound follows from the maximum in (68k) and the upper bound by summing $\prod b_\sigma b_{\sigma'}$ with the logarithmic cutoff above. Thus the leading entropy $r\log\beta$ per pair survives the vertex constraints and all the interchanges. The lower bound on the trace sum excludes decay on the scale $N\ell$. It remains open whether this absolute sum is $O_\beta(e^{-c_\beta\ell})$. The loss of the leading entropy margin alone does not exclude such decay.

##### Summing the higher representations

Fix $\delta>0$. At $M$ prescribed positions $(t,e)$ require $C_\sigma+C_{\sigma'}\ge\delta\beta$. At each step record the exact unordered pairs on a set $S_t$ of links in distinct cubes as in (68b), with $n=\sum_t|S_t|$. For each record $y$ allow any complex weights $a_{t,y}(\zeta_t)$ of modulus at most one. Uniformly for large $\beta$ and $L\ge C\log(2+\beta)$,
$$
 \frac1{\mathcal Z}\sum_y\left|
 \sum_{\boldsymbol\zeta\ {\rm giving}\ y}
 \operatorname{Tr}\prod_t a_{t,y}(\zeta_t)E_{\zeta_t}^-
 \right|\le \exp(-c_\delta M+Cn)\;.
 \tag{68m}
$$
The inner sum imposes the Casimir restrictions. In particular one can impose the band of (68g) everywhere and take absolute values separately for all histories on a fixed positive fraction of the links at every step. The fraction depends on $\delta$ and the group, uniformly in $\beta$. The same holds if we require just unmarked pairs everywhere. Indeed $\sigma^*\otimes\sigma'$ has a constituent with Casimir at most $2(C_\sigma+C_{\sigma'})$, so we can take $\delta=\epsilon^2/2$ in this case.

We first construct on $G$ a central function $u$ with scalar Fourier coefficients $u_\sigma$ such that
$$
 0\le u\le (1-c_\delta)w,\qquad
 u_\sigma\ge0,\qquad u_\sigma\ge k_\sigma
       \quad(C_\sigma\ge\delta\beta)\;.
 \tag{68n}
$$
Put $x=\beta(1-s(g))$ and use the Laplacian with eigenvalues $-C_\sigma$. For sufficiently small $0<a<\delta/2$, $k_\sigma\ge c\beta^{-d/2}$ on $C_\sigma\le a\beta$. Indeed
$1-\operatorname{Re}\chi_\sigma(g)/d_\sigma\le C_\sigma\operatorname{dist}(g,1)^2/2$
by integrating along a geodesic, and $\int w\operatorname{dist}(g,1)^2\le C\beta^{-1}\int w$.

For $f=(1-x/R^2)_+^4$ with $R$ large and fixed, we have $(a+\Delta/\beta)f\ge af/2$. Indeed $|\Delta x|\le C\beta$ and $|\nabla x|^2\ge c\beta x$ on the support for large $\beta$, so $z=1-x/R^2>0$ gives
$\Delta f/\beta\ge R^{-2}z^2[c(1-z)-Cz]\ge-C'R^{-2}f$.
For small fixed $\tau>0$ put $b_j=(1-4^j x/\tau^2)_+^4$, $j\ge0$, and form the convolution sum
$$
 h=\beta^{d/2}(a+\Delta/\beta)
 \left(f*f+\eta\sum_{j\ge0}2^{-3j}b_j*b_j\right).
$$
For small fixed $\eta>0$ we have $0\le h\le Cw$. Indeed the first term is nonnegative and bounded below by a positive constant on the supports of all the others, by integrating on a ball of radius comparable to $\beta^{-1/2}$. The series after differentiation is uniformly bounded since $\|\Delta b_j/\beta\|_\infty\le C4^j$ and $\int b_j\le C\beta^{-d/2}$. All terms vanish outside $x\le C_R$.

For $C_\sigma\ge\delta\beta$ choose the least $j\ge0$ with $4^j\beta\ge C_\sigma$. The geodesic bound gives $(b_j)_\sigma\ge c2^{-dj}\beta^{-d/2}$. Since the Fourier coefficients of the convolutions are squares, retaining this term gives
$$
 h_\sigma\le -c_\delta\beta^{-d/2}(1+C_\sigma/\beta)^{-d-3/2}
            \le -c'_\delta k_\sigma
$$
by the estimate before (68b). Also $h_\sigma\le0$ for $C_\sigma\ge a\beta$ and $|h_\sigma|\le C\beta^{-d/2}$ everywhere. Thus $u=w-\theta(h+c'_\delta w)$ satisfies (68n) for sufficiently small fixed $\theta>0$.

The construction applies on $G\times G$ with $w\otimes w$, $x(g)+x(g')$, dimension $2d$ and Casimir $C_\sigma+C_{\sigma'}$. The coefficient bound before (68b) follows there by multiplication.

For fixed $y$ let $B_t$ sum the admissible $E_{\zeta_t}^-$ at step $t$ without weights. The weighted sum has the form $B_t^{1/2}H_t B_t^{1/2}$ with $\|H_t\|\le1$, by Cauchy–Schwarz applied to the positive summands. Its Schatten $\ell$-norm is at most $\|B_t\|_\ell$. Drop the antisymmetric projection and use (68n) on the product group at every unrecorded restricted link. This increases the positive operator in quadratic form order, since the comparison holds on every electric label before multiplication by $D$.

If $m_t$ positions are restricted at step $t$, the resulting kernel is bounded in absolute value by the kernel of $(T_{S_t}/\lambda_0)^{\otimes2}$ times
$$
 (1-c_\delta)^{m_t-|S_t|}
 \prod_{e\in S_t}(2-\mathbf1_{\sigma_e=\sigma'_e})p_{\sigma_e}p_{\sigma'_e}\;.
$$
Here we used the character bound on the recorded links. Taking the trace of the $\ell$th power as in (68g) costs at most $C^{|S_t|}$ relative to $\|A\|_\ell$ after taking the root. Apply Schatten Hölder across steps and sum the displayed pair weights, which have total mass one at each link. This proves (68m).

The locations of a small fraction of exceptions can be left unspecified. Let $m$ count the prescribed positions satisfying the Casimir bound and put $p=1-c_\delta$ with the constant in (68n) on $G\times G$. For $p<q\le1$ impose only $m\ge qM$. The left side of (68m) is then at most
$$
 (M+1)e^{Cn-M[q\log(q/p)+(1-q)\log((1-q)/(1-p))]}\;,
$$
with $0\log0=0$. Indeed insert $z^m$ in the unrestricted sum. On $|z|=R\ge1$ the positive sum used in Cauchy–Schwarz has a factor $R$ on each qualifying pair. On unrecorded prescribed links it is therefore dominated in Fourier coefficients by $w\otimes w+(R-1)u$, pointwise at most $(1-p+pR)w\otimes w$. Recorded positions cost at most $R/(1-p+pR)\le1/p$ extra apiece. Cauchy's coefficient bound and minimisation of $(1-p+pR)^M R^{-qM}$ give the claim. A crossing in (68h) alone gives no such density on a prescribed plane.

One can also record whole slices at any chosen steps at cost $e^{CN}$ per such step. For these steps use $\|B_t\|_\ell\le\operatorname{Tr}B_t$ and sum the one-step trace bound in the proof of (68k), absorbing $e^{c_\delta N}$ in the cost. For a record of every pair at every step this cost exhausts the gain. Controlling the sign of the trace as a function of all the unrecorded pairs remains open.

##### Relative electric flux

Sum the vacuum amplitudes before resolving the electric representations. Put $\mu(dx)=\psi(x)^2\,dx$ on a spatial slice with product Haar measure $dx$, and $Pf=\psi^{-1}Q(\psi f)$ on invariant $L^2(\mu)$. A matrix coefficient of type $\gamma$ in $f$ multiplies every background coefficient of type $\sigma$ in $\psi$, giving the tensor product rule before (68a). It is the label in $f$ that we now follow. On the antisymmetric subspace of the two invariant copies write $K_-=(P\otimes P)|_-$ and $\pi=\mu\otimes\mu$. Here $\mathcal Z=(\operatorname{Tr}P^\ell)^2$. For instance $(f(x)-f(x'))/\sqrt2$ evolves by applying $P$ to $f$. The construction below uses the whole antisymmetric space.

Take two independent stationary chains with transition $P$. Write $X$ for the pair of present slices and $Y$ for the two pairs of neighbouring slices. With $Jf=\mathbb E[f(X)\mid Y]$ on the antisymmetric space, put
$$
 B=I-J^*J,\qquad
 \langle f,Bf\rangle=\mathbb E\operatorname{Var}(f(X)\mid Y),
 \qquad 0\le B\le I-K_-^2\;.
 \tag{68o}
$$
The last bound follows by keeping only the future neighbour in the conditioning. In each copy the conditional density at $x$ between $u,v$ is proportional to $T(u,x)T(x,v)$ with the site averages included. The vacuum factors cancel. This is a positive invariant density, so only constants have zero conditional variance and $B$ has trivial kernel on the antisymmetric space.

To resolve the variance, order the invariant spin networks on one slice by increasing total Casimir, starting with the constant and fixing an order within ties. Orthogonalise them in each conditional law. The density is bounded above and away from zero at fixed volume, so the resulting basis is complete. Take products for the two copies. The mean squared modulus of each coefficient of $f(X)$ after integration over $Y$ defines a positive form. Group the two orders of the networks, using the same rule in both copies. These forms commute with interchange before restriction. They sum to $I$, the constant pair gives $I-B$ and all other pairs sum to $B$. The labels refer to networks after subtraction of the preceding ones. The sum over nonconstant pairs is independent of this ordering.

Use $\ell=L/2=mr$ with $m,r$ positive integers. At each of $m$ cuts separated by $r$ steps insert $F_0+F_1=I$. Take either
$$
 (F_1,b)=(B,1)\qquad\text{or}\qquad
 (F_1,b)=(\mathbf1_{[b,1]}(B),b),\quad 0<b\le1\;.
$$
In both cases $bF_1\le B$. The first choice records a nonconstant pair, the second a subspace on which the conditional variance is at least $b$ times the squared norm. For $D\subset\{1,\ldots,m\}$ put
$$
 t_D=\frac1{\mathcal Z}\operatorname{Tr}\prod_{i=1}^m
 K_-^{r/2} F_{\mathbf1_{i\in D}} K_-^{r/2},
 \qquad \Xi=\frac{\operatorname{Tr}K_-^{\ell/2}}{\mathcal Z}\;.
$$
Thus $\sum_D t_D=(1-z)/2$ in the notation of (68h). Antisymmetry holds at every step. For $0\le k\le m$ we have
$$
 \left|\sum_{|D|=k}t_D\right|\le \Xi(1+b/4)^{-k},
 \qquad
 \sum_{|D|=k}|t_D|\le
 \Xi\binom mk\left(\frac{4}{br}\right)^k\;.
 \tag{68p}
$$
In the first bound one may weight the individual network pairs by arbitrary complex numbers of modulus at most one at each cut, fixed before summing over $D$. In the second they may also depend on $D$. This applies to the first choice of $F_1$.

Indeed for a positive decomposition with summands $E_j$, the sum $\sum a_j E_j$ factors as $H^{1/2} C H^{1/2}$ with $H=\sum |a_j|E_j$ and $\|C\|\le1$, by Cauchy–Schwarz. Its Schatten $m$-norm is at most $\|H\|_m$. Insert a variable $w$ at each occurrence of $F_1$. On $|w|=1+b/4$ the positive majorant of each factor is bounded by
$$
 K_-^{r/2}(I+B/4)K_-^{r/2}
 \le K_-^r(I+(I-K_-^2)/4)\le K_-^{r/2}\;.
$$
The last inequality follows from $1+(1-x^2)/4\le x^{-1/2}$ on $0<x\le1$. Schatten Hölder and Cauchy's coefficient bound give the first inequality. For prescribed $D$ use $F_0\le I$ off $D$ and $F_1\le (I-K_-^2)/b$ on $D$, with $\sup_{0\le x\le1}x^{r/2}(1-x^2)\le4/r$. This gives the second inequality.

For the normalisation,
$$
 \Xi\le\frac12\left(\frac{\operatorname{Tr}P^{\ell/2}}
                             {\operatorname{Tr}P^\ell}\right)^2
 \le\frac12(1+x(\ell/2;L,L,L))\;.
$$
Hence $\Xi$ stays bounded on the bare sequence of (65.3a) at fixed sufficiently large physical side, by the [pressure spread](INFINITE_VOLUME.tex#L2378) at time periods $L/4,L/2$. This gives exponential decay for a positive fraction of nonconstant cuts even at $r=1$ after summing their locations. For fixed large $r$ the second estimate gives decay after taking absolute values for each choice of locations, whenever $4em/(brk)<1$ uniformly away from one.

##### What remains after the sum

For $F_1=B$ the term with every pair constant satisfies
$$
 t_\varnothing\ge \frac{\operatorname{Tr}K_-^{\ell+2m}}{\mathcal Z}
 \ge\frac{[(1-z)/2]^5}{\Xi^4}\;.
 \tag{68q}
$$
Indeed $I-B\ge K_-^2$, so the first inequality follows by eigenvalue monotonicity. For the second use $\ell+2m\le3\ell$ and interpolate the trace at $\ell$ between $\ell/2$ and $3\ell$. Thus if (60) fails and $\Xi$ is bounded, the constant pairs alone give a contribution bounded below. Their coefficients still depend on the neighbouring slices.

To remove this dependence from the definition of the remaining space, take $E_b=\mathbf1_{[0,b)}(B)$. With the second choice in (68p),
$$
 0\le \frac{1-z}{2}-
 \frac{\operatorname{Tr}[(E_b K_-^r E_b)^m]}{\mathcal Z}
 \le \frac{4\Xi}{br}\;.
 \tag{68r}
$$
Compression gives the lower bound. For the upper bound let $K_- f_j=q_j f_j$ in an orthonormal eigenbasis. Take the trace of the $m$th power of $K_-^{r/2}E_b K_-^{r/2}$ in this basis. By Jensen it is at least $\sum_j q_j^\ell\langle f_j,E_b f_j\rangle^m$. Since $1-x^m\le m(1-x)$ on $[0,1]$ and $I-E_b\le B/b$, the loss before normalisation is at most
$$
 \frac{m}{b}\sum_j q_j^\ell(1-q_j^2)
 \le \frac{4}{br}\operatorname{Tr}K_-^{\ell/2}\;.
$$
For dyadic $\ell$, taking $r$ dyadic of order $\ell^{3/4}$ and $b=\ell^{-1/2}$ costs $O(\Xi\ell^{-1/4})$ while the number of cuts tends to infinity.

The small variance controls the electric derivatives of the entire sum of relative networks. Use the product metric on the two slices. For $f$ in the range of $E_b$ and smooth equivariant vector fields $v$ of the same exchange parity,
$$
 \left|\int\langle \nabla f,v\rangle\,d\pi\right|^2
 \le b\|f\|_{L^2(\pi)}^2
 \int\left(|\nabla v|^2+(\rho+24\beta)|v|^2\right)\,d\pi\;.
 \tag{68s}
$$
Interpret the derivative weakly. To see this, condition further on the temporal links to the neighbours, reinstating the site integrals in the two transfers. The conditional density $p$ is proportional to the exponential of the incident Wilson action. For the weighted divergence $d_p^*v=-p^{-1}\operatorname{div}(pv)$, integration by parts twice gives
$$
 \int|d_p^*v|^2 p\,dx
 \le\int\left(|\nabla v|^2+\rho|v|^2-
          \operatorname{Hess}\log p(v,\bar v)\right)p\,dx\;.
$$
Indeed the derivative term before the inequality is the contraction of $\nabla v$ with its transpose, and commuting the derivatives gives the Ricci term. The plaquette Hessian bound in (1) gives $\|\operatorname{Hess}\log p\|\le24\beta$. The conditional mean of $d_p^*v$ vanishes. Pair with $f$ minus its conditional mean, average and apply Cauchy–Schwarz. The mean conditional variance is at most $\langle f,Bf\rangle$, proving (68s) by density. Under site gauges the temporal links transform with their endpoints and $v$ by the differential of the slice action, so the contractions are invariant.

Fix $R\ge1$. Let $g$ be any antisymmetric sum of invariant networks on the pair of slices with link Casimirs at most $R^2$ and at most $n\ge1$ occupied links per term. For all antisymmetric $f\in L^2(\pi)$, uniformly in the supports, their number and the volume,
$$
 |\langle\nabla f,\nabla g\rangle_\pi|^2
 \le C(R^2+\beta R)n\,\langle f,Bf\rangle
                          \|\nabla g\|_{L^2(\pi)}^2\;.
 \tag{68t}
$$
Let $\Pi_{n,R}$ project onto the span of these gradients in $L^2(\pi)$. In particular the squared norm of $\Pi_{n,R}\nabla f$ for a unit vector in the range of $E_b$ is at most $C(R^2+\beta R)nb$.

Here is the one-link estimate needed for (68t). For the span of the indicated matrix coefficients and any conditional one-link Wilson density $p_i$,
$$
 \int|\nabla a|^2p_i\,dx_i
 \le C(R^2+\beta R)\int |a|^2p_i\,dx_i\;.
$$
Choose finitely many unit Lie algebra directions generating closed circles and spanning the Lie algebra. One may take the conjugates of a single circle generator since their span is an ideal. Along a circle the matrix coefficients are trigonometric polynomials of frequencies at most $k=\lceil C_G R\rceil$ in the angle, since the infinitesimal generator has norm at most $R$ in each representation. Write $p$ for the density along the circle, so $|(\log p)''|\le C_G\beta=\delta$.

On the polynomials of degree at most $k$ in $L^2(p)$ let $A$ be differentiation and $T=A^*$. For unrestricted differentiation $D$ we have $DD^*-D^*D=-(\log p)''$. Compression only decreases the squared norm of the adjoint, since differentiation preserves the polynomials. Consequently $T^*T-TT^*\le\delta I$.

To bound $s=\|T\|$ put $d_0=2k+1$ and suppose $s^2>4d_0\delta$. Start with a unit right singular vector for $s$ and iterate $T$, normalising after each step. The squared norm gained per step decreases by at most $\delta$, since $\|T^*Tu\|\ge\|Tu\|^2$ for unit $u$. Hence $\|T^{2d_0}\|\ge(s^2/2)^{d_0}$. In unitary triangular form the diagonal has norm $k$ and the strictly upper part has norm at most $2s$. Every word with at least $d_0$ strictly upper factors vanishes, so $\|T^{2d_0}\|\le 2^{2d_0}(2sk)^{d_0}$. Thus $s\le16k$ in this case. In both cases $s^2\le C(k^2+k\delta)$. Integrate over the circle cosets and sum over the spanning directions.

In a left invariant frame the components of $\nabla g$ still use at most $n$ occupied links. In the conditional law used in (68s) fix all links except one colour of the 19-colouring before (65e.8), in both copies. In the product law on this colour expand each component in one-link orthonormal bases of the indicated spans with constant first. The expansion of each term has at most $n$ nonconstant factors in each product. For each link subtract its conditional mean and use the one-link estimate. Summing the squared norms after subtraction counts each squared coefficient at most $n$ times. Summing over colours and passing to the covariant derivative gives
$$
 \|\nabla^2 g\|_{L^2(\pi)}^2
 \le C(R^2+\beta R)n\|\nabla g\|_{L^2(\pi)}^2\;.
$$
Indeed the connection acts only within each link, adding at most a constant times the original squared norm to the bound. Use $v=\nabla g$ in the proof of (68s) to obtain (68t).

Thus (68p) applies with $b=1$ and $\langle f,F_1 f\rangle=\|\Pi_{n,R}\nabla f\|^2/(C(R^2+\beta R)n)$, since $0\le F_1\le B$. Resolving the projection in an orthonormal basis of these gradients permits the same weights as in (68p). In particular for $\beta\ge1$, $R=\sqrt\beta$ and the eigenbasis above we obtain
$$
 \frac1{\mathcal Z}\sum_j q_j^\ell
          \|\Pi_{n,\sqrt\beta}\nabla f_j\|^2
 \le \frac{C\Xi\, n\beta^{3/2}}{\ell}\;,
 \tag{68u}
$$
by (68o) and $\sup_{0\le x\le1}x^{\ell/2}(1-x^2)\le4/\ell$. This includes all positions and shapes simultaneously.

For a bound over all times apply (68t) with $K_-^t f$ in place of $f$. By (68o) the right side after projection is bounded by $C(R^2+\beta R)n$ times $\|K_-^tf\|^2-\|K_-^{t+1}f\|^2$. Hence
$$
 \sum_{t\ge0}\|\Pi_{n,R}\nabla K_-^t f\|^2
 \le C(R^2+\beta R)n\|f\|_{L^2(\pi)}^2\;.
 \tag{68v}
$$

For a real one-copy sum $g$ with the same restrictions, let $\mathcal T(x,a,y)$ be the kernel $T(x,y)$ before integrating the intervening temporal links $a$. At slice $x$ use its past or future neighbour $y$ and the corresponding links to form
$$
 H_g^\pm=-\Delta g(x)-2\langle\nabla g(x),\nabla_x\log\mathcal T(x,a,y)\rangle\;,
$$
with $+$ for the future. The two gradients transform by the same isometry. The insertion is local for local $g$. Its mean given $x$ is $G=-\mu^{-1}\operatorname{div}(\mu\nabla g)$, writing $\mu$ also for its density. Indeed the conditional density of $(a,y)$ is $\mathcal T(x,a,y)\psi(y)/(\lambda_0\psi(x))$, so differentiation of the vacuum equation gives the mean force $\nabla\log\psi$. Thus $G$ is centred and
$$
 \sum_{t\ge0}\mathbb E[H_g^-(0)H_g^+(t)]
 =\sum_{t\ge0}\langle G,P^tG\rangle_\mu
 \le 2C(R^2+\beta R)n\|\nabla g\|_{L^2(\mu)}^2\;.
$$
The equality follows by conditional independence. For the bound apply (68t) to the normalised differences of the two copies of $g$ and of a centred function $h$. By (68o),
$|\langle h,G\rangle_\mu|^2\le C(R^2+\beta R)n\|\nabla g\|^2\langle h,(I-P^2)h\rangle_\mu$.
Take $h=(I-P)^{-1}G$ on the centred space at fixed volume and use $I-P^2\le2(I-P)$. Each summand is nonnegative.

For (60) the required upper bound on $(1-z)/2$ is $1/98$. It remains to bound the compressed trace in (68r) below this threshold by more than the error at one size. The sum above controls the response $G$. To control $g$ itself by this argument would require a bound on the inverse of the weighted Laplacian.

##### The signed Hessian after averaging the neighbouring slices

Use one copy and a real invariant $f$, with $v=\nabla f$ smooth and $\mathcal E=\int|v|^2\,d\mu$. The same identity applies on the pair by using both copies of each slice and summing the plaquettes. All operations then commute with interchange. Write the joint law of successive slices $x,y$ and their temporal links $a$ as
$$
 \lambda_0^{-1}\psi(x)D(x)W(x,a,y)D(y)\psi(y)\,dx\,da\,dy,\qquad
 W=\prod_{e=ij}w(U_e),\quad U_e=x_e a_j y_e^{-1}a_i^{-1}\;.
$$
Use the shifted weights of (68a) with one orientation per spatial link and write $v_e=V_e x_e$. Under a site gauge transformation $U_e$ and $V_e$ are conjugated at $i$. Define
$$
 \xi=\partial_v\log W,\quad
 A(v)=\mathbb E\operatorname{Var}(\xi\mid x,y),\qquad
 C(v)=\mathbb E\operatorname{Var}(\mathbb E[\xi\mid x,y]\mid x)\;.
$$
For a spatial plaquette use the transported variations $X_j$ of (4b) and write $U$ for its holonomy. Define
$$
 \begin{aligned}
 H_p(v)&=\operatorname{Re}\operatorname{tr}
   \left[\left(\left(\sum_j X_j\right)^2+
                \sum_{j<k}[X_j,X_k]\right)U\right],\\
 D_t(v)&=-\sum_e\mathbb E\operatorname{Re}\operatorname{tr}(V_e^2 U_e),\\
 F(v)&=\|\nabla v\|_2^2+\rho\mathcal E-
               \beta\sum_{p\ {\rm spatial}}\mathbb E H_p(v)+2\beta D_t(v)\;.
 \end{aligned}
$$
For $\mathcal L=d_\mu^*d$ we have
$$
 \|\mathcal L f\|_2^2=F(v)-2A(v)-2C(v)\;.
 \tag{68w}
$$
In fact $H_p$ is the second derivative of the plaquette trace by the ordered product in (4b). Apply the integrated Bochner identity to $\mu=\psi^2$ and differentiate the logarithm of the vacuum equation twice. Each time direction contributes the mean second derivative of $\log W$ and the variance of $\xi$ given $x$. Splitting this variance gives (68w). Equivalently the integrated squared divergence in (68s) is $F(v)$ with the temporal links fixed and $F(v)-2A(v)$ with them integrated out.

The subtraction from the temporal links alone satisfies
$$
 A(v)\mathcal E\ge
 c_G\rho\left(\frac{\beta}{1+\beta}\right)^2 D_t(v)^2\;.
 \tag{68x}
$$
For (68x) fix $x,y$ and differentiate the temporal links by left multiplication. For an orthonormal Lie algebra basis $T_l$, first vary $a_i$ by $T_l$ and then $a_j$ by $\operatorname{Ad}(a_j y_e^{-1}a_i^{-1})T_k$. The mixed derivative of $\xi$ receives only the term of $e$ and equals
$$
 -\beta\operatorname{Re}\operatorname{tr}(V_e U_e T_k T_l)\;.
$$
Contract with $\langle [T_k,T_l],V_e\rangle$ and sum. Antisymmetry replaces $T_k T_l$ by $[T_k,T_l]/2$ and the adjoint Casimir gives $-2\rho\beta\operatorname{Re}\operatorname{tr}(V_e^2 U_e)$. The contraction is independent of the frame.

Move the contracted derivatives onto the conditional density of $a$ by parts and divide by this density. The resulting $Z_e$ has mean zero even given the links outside $i,j$. It depends only on these two temporal links and their neighbours. Its conditional squared norm given $x,y$ is at most $C_G\rho(1+\beta)^2|V_e|^2$. Indeed derivatives of the adjoint coefficients are bounded and the log density has second derivatives bounded by $C_G\beta$. Each score component $s$ has fourth moment at most $3C_G\beta\,\mathbb E s^2$ by integrating the derivative of $s^3$ in its own direction, and $\mathbb E s^2\le C_G\beta$. The squared contraction coefficients sum to $4\rho|V_e|^2$. Only boundedly many other $Z_{e'}$ can have nonzero pairing with $Z_e$ by the conditional centring. Pair $\sum_e Z_e$ with $\xi-\mathbb E[\xi\mid x,y]$ and use Cauchy–Schwarz to get (68x).

##### Transverse variations

For every $\beta>0$ and $\varepsilon>0$, uniformly for sufficiently large spatial tori,
$$
 \mathcal E\le C_{\beta,\varepsilon} C(v)+\varepsilon F(v)\;.
 \tag{68y}
$$
Consequently for each finite $M$ the signed conditional form $F-2A$ is bounded below by $c_{\beta,M}\mathcal E$ on gradients with $F\le M\mathcal E$. Indeed use (68w) and take $\varepsilon M<1/2$. To prove (68y) we first establish a bound for all translates of finitely many real invariant spin networks $g$ of fixed finite support,
$$
 \sum_g\int |d g(v)|^2\,d\mu\le C_\beta C(v)\;.
 \tag{68z}
$$
The constant may depend on the list. Use the next slice $z$ after $y$ and the intervening temporal links $b$. For a supporting patch $I$ let $H_I$ be the product of factors in $D(y)^2 W(y,b,z)$ meeting $y_I$. It lies between $c_\beta>0$ and one. Under the product law on $y_I$ proportional to the factors of $W(x,a,y)$ there, $g(y)$ has mean $\kappa_g g(x)$. Indeed the temporal links give a site gauge transformation and convolution contributes the product of $k_\sigma/k_{\mathbf1}$ over the links. These coefficients are positive since the tensor powers of the faithful representation and its dual contain every irreducible, by density of their matrix coefficients.

Put $h_g=(g(y)-\kappa_g g(x))/H_I$. Given $x,a,z,b$ and $y$ off $I$, the density on $y_I$ is the preceding product density times $H_I$ up to normalisation. Thus $h_g$ has conditional mean zero and its conditional pairing with $\xi$ is $\kappa_g\,d g_x(v)$ divided by the product mean of $H_I$, by differentiating the product integral. We can replace $\xi$ by $\mathbb E[\xi\mid x,y]$ after conditioning back on $x$, since the future given $y$ is independent of $x,a$. Colour the patches with boundedly many colours so patches of one colour are disjoint and share no plaquette. Within each colour the $h_g$ are orthogonal given $x$ by their conditional centring and are uniformly bounded. Bessel's inequality applied to the centred conditional force proves (68z).

Write $(d_x u)_{ij}=u_i-\operatorname{Ad}(x_e)u_j$ in the starting frames. Gauge invariance gives $\langle v,d_x u\rangle=0$ for every site field $u$. At each vertex $i$ take a translated connected patch $P_i$ containing $m=4\dim G$ independent cycles. Let $\sigma_i$ be the least singular value of $d_x$ on this patch. When $\sigma_i\ge t$ take $u_i$ to be the value at $i$ of the least squares fit of $d_x u$ to $v$ on $P_i$, and take $u_i=0$ otherwise. These choices transform by the site adjoint actions.

Here and below the local density of $\mu$ given all other spatial links is bounded above and away from zero by constants depending on the patch and $\beta$, by conditioning first on the adjacent slices and temporal links. For each link component $w=v_e$ and small $t$,
$$
 \int_{\sigma_i<t}|w|^2\,d\mu
 \le C_\beta t^{3/2}\int (|w|^2+|\nabla_{P_i}w|^2)\,d\mu\;.
$$
Indeed use tree coordinates on $P_i$ with $m$ fundamental holonomies $U_j$, choosing the patch to have exactly $m$ edges outside the tree. A unit site field with residual below $t$ gives, by transport along the tree and normalisation at its root, a unit Lie algebra element $Z$ with $|\operatorname{Ad}(U_j)Z-Z|\le Ct$ for every $j$. Near every simultaneous zero, one scalar coordinate of each holonomy has derivative bounded away from zero in some component of this difference. Otherwise $Z$ would be central in the Lie algebra. Use finitely many product charts by compactness. Fix the other coordinates and cover the unit sphere by a $t$-net of size $O(t^{1-\dim G})$. In the $m$ chosen coordinates the exceptional volume is at most $Ct^{m+1-\dim G}$. Hölder and the Sobolev embedding into $L^{2m/(m-2)}$ on these coordinates give the bound since $2(m+1-\dim G)/m\ge3/2$. Here we may apply the scalar Sobolev bound to $|w|$ since $|\nabla|w||\le |\nabla w|$.

For $e=ij$ put $P_e=P_i\cup P_j\cup\{e\}$. When both singular values are at least $t$, the residual $v_e-(d_xu)_e$ is bounded by $C_t$ times the distance of $v|_{P_e}$ to the image of $d_x$ on $P_e$. This follows by subtracting the best fit on the union before making the two local fits. Outside a set of arbitrarily small Haar volume on $P_e$, the squared distance is bounded by a constant times a finite sum of $|d g(v)|^2$ as in (68z). Indeed almost every orbit has stabiliser the centre. Almost surely each of the first two fundamental holonomies generates a dense subgroup of a maximal torus, by the Weyl integration formula and the countably many character relations to exclude. A generic change between the two torus eigenbases in the complex adjoint representation has no zero entries. Each entry is analytic and not identically zero by irreducibility. A matrix diagonal in both bases is then scalar and a scalar adjoint action is the identity. At such a free orbit modulo the centre, differentials of invariant smooth functions span the conormal space by taking local coordinates on the quotient and a cutoff. The functions admit invariant spin network approximations in $C^1$ by smoothing with the product heat kernel, truncating its expansion and averaging over site gauges. A finite cover of a compact subset of arbitrarily large measure now suffices.

By transversality $|v|^2=\sum_e\langle v_e,v_e-(d_xu)_e\rangle$. On edges with either singular value below $t$ the absolute summand is at most $C t^{-1}|v|_{P_e}^2$, so their integrated cost is at most $C_\beta t^{1/2}(\mathcal E+\|\nabla v\|_2^2)$ by bounded overlap. For fixed $t$ the other exceptional sets cost an arbitrarily small multiple of the same quantity by Hölder and Sobolev on the fixed patches. Use (68z) and Young's inequality on the remaining edges. Since $\|\nabla v\|_2^2\le F(v)+24\beta\mathcal E$ by the plaquette bound, taking $t$ small and then the other exceptional volumes small proves (68y).

##### Cancellation on slow modes

Let $Ph=qh$ with $h$ real, centred and of unit norm, $0<q<1$. For any $v=\nabla f$ the derivative of the log transition density in direction $v$ is
$$
 R_v=\mathbb E[\xi\mid x,y]-\mathbb E[\xi\mid x]\;.
$$
Thus $\mathbb E[R_v g(y)]=\langle\nabla f,\nabla P g\rangle_\mu$ for smooth invariant $g$. Pairing with $h(y)-qh(x)$ gives
$$
 C(v)\ge\frac{q^2}{1-q^2}|\langle\nabla f,\nabla h\rangle_\mu|^2\;.
$$
In particular for $v=\nabla h$, (68w) implies $\|\nabla h\|_2^4\le(1-q^2)F(\nabla h)/(2q^2)$.

For the estimate of $\langle h,h\rangle_\mu$ by duality in (68s), take $f=\mathcal L^{-1}h$ and $v=\nabla f$. The inverse exists on the centred space by ellipticity and positivity of the smooth density on the connected compact slice. Then for some $R_0$ with zero conditional mean given either slice,
$$
 R_v=\frac{q}{1-q^2}(h(y)-q h(x))+R_0,\qquad
 F(v)-2A(v)=\frac{1+q^2}{1-q^2}+2\mathbb E R_0^2\;.
 \tag{68aa}
$$
Indeed $\langle\nabla f,\nabla P g\rangle_\mu=q\langle h,g\rangle_\mu$, so $\mathbb E[R_v\mid y]=qh(y)$ by invariance. Reversibility gives the same two conditional means for the displayed first term. Orthogonality and (68w) now give the formula.

Such modes occur on the bare sequence of (65.3a). Choose a fixed sufficiently large $j$ and a dyadic $L\in[N_j/2,N_j]$. Here $B$ denotes the blocking factor of (65.3). The [native pressure estimate](INFINITE_VOLUME.tex#L3475) gives $D(N_j,B^2 N_j)>240\log(49/48)$ for all sufficiently large $K$. Indeed divergence whenever $j,K-j\to\infty$ gives this bound for all sufficiently large $j$ and $K-j$. By period monotonicity and the proof of (65.2),
$$
 15\log(1+x_*)\ge D(L,B^2 N_j)\ge 2^{-4}D(N_j,B^2 N_j)\;.
$$
Thus (60) fails, while $\Xi$ is bounded by the trace bound after (68p) and (65.3a) at this fixed $j$. For the largest nonconstant eigenvalue $q$ of $P$ we get
$$
 1/98<(1-z)/2\le q^{\ell/2}\Xi
$$
by the spectrum of $K_-$. Hence $1-q=O_j(L^{-1})$ and on the gradients in (68aa)
$$
 \frac{\|\mathcal L f\|_2^2}{F(v)-2A(v)}
 \le \frac{1-q^2}{1+q^2}=O_j(L^{-1})\;.
$$
This compares two quadratic forms as the coupling varies. Coercivity of (68w) relative to $\mathcal E$ uniformly in volume at fixed weak coupling remains open.

##### Cancellation at fixed coupling

Here $\beta>0$ is fixed, $V=L^3$ and time is infinite. Let $g_x$ be a fixed real linear combination of the three spatial plaquette traces based at $x$, with coefficient vector of length one. For spatial momentum $p$ on the torus put
$$
 f_p=V^{-1/2}\sum_x e^{ip\cdot x}(g_x-\mu g_x),\quad
 h_p=\mathcal L f_p,\quad N(p)=\|h_p\|_2^2,\quad
 M(p)=\langle h_p,(P^{-1}-P)h_p\rangle_\mu\;.
$$
Use sesquilinear extensions of the forms in (68w). Write $\widehat p_i=2\sin(p_i/2)$ and similarly for temporal frequency $\omega$. Uniformly in the volume and the coefficients,
$$
 \begin{aligned}
 c_\beta M(p)^2&\le N(p)\le C_\beta\sqrt{M(p)},\\
 \frac{c_\beta}{M(0)+|\widehat p|^2+\widehat\omega^2}
 &\le \sum_{t\in\mathbb Z}e^{it\omega}
                  \langle f_p,P^{|t|}f_p\rangle_\mu
 \le\frac{C_\beta}{|\widehat p|^2+\widehat\omega^2}\;.
 \end{aligned}
 \tag{68ab}
$$
The last upper bound is for nonzero space-time momentum. The spatial Fourier coefficients of $M$ have support in a fixed neighbourhood of zero. In particular $M(p)\ge c_\beta|\widehat p|^2$ and $N(p)\ge c_\beta|\widehat p|$ as shown below. If the cancellation in (68w) becomes complete at zero momentum along a sequence of volumes, the correlation sum is then comparable to $(|\widehat p|^2+\widehat\omega^2)^{-1}$ wherever $|\widehat p|^2+\widehat\omega^2\ge M(0)$. A contribution constant in time cannot account for this.

We prove the locality used here. On a finite cross section put $S=DKD$ with $K$ the product of the unprojected Wilson convolutions. Work on invariant functions, where $S=T$. For multiplication $G$ by a real invariant spin network or the corresponding $J_G=[-\Delta,G]$, write $O$ for the operator and $O^*=\epsilon O$, $\epsilon=\pm1$. The conjugate
$$
 U_O=S^{-1}OS=D^{-1}K^{-1}(D^{-1}OD)KD
$$
and its adjoint are supported on a fixed enlargement of the original support. In fact the inner conjugation by $D$ adds only derivatives of the log spatial weight, which are polynomials. The convolution cancels off this enlarged support. The outer factors of $D$ cancel off plaquettes meeting it. All maps commute with the site gauges.

To justify the inverse, tensoring with any fixed representation changes the multiplier $k_\sigma$ by at most a polynomial factor in $1+\sqrt{C_\sigma}$ in either direction. Indeed write $R$ for the faithful representation plus its dual, $d_R$ for its dimension and $m_{n,\sigma}$ for multiplicity in $R^{\otimes n}$. Then
$$
 k_\sigma=e^{-\beta}\sum_{n\ge0}
 \frac{\beta^n m_{n,\sigma}}{n!\,d_R^n d_\sigma}\;.
$$
Every $\sigma$ occurs by degree $C(1+\sqrt{C_\sigma})$. To see this, choose a common multiple of the fundamental weights belonging to the group lattice. Subtract nonnegative multiples of these weights leaving a dominant weight in a fixed finite set. All the required generators occur by the density argument after (68z), and highest weights add in tensor products. Writing $n_0=1+\sqrt{C_\sigma}$, the resulting summand is at least $\exp[-C_\beta n_0\log(2n_0)]$ by the factorial bound. Since $m_{n,\sigma}d_\sigma\le d_R^n$, the Poisson tail beyond $C'_\beta n_0$ is smaller than half this for large enough $C'_\beta$. If $\tau$ occurs after tensoring $\sigma$ with a constituent of $R^{\otimes a}$, then $m_{n+a,\tau}\ge m_{n,\sigma}$ and $d_\tau\le d_R^a d_\sigma$. Compare these summands on the truncated range and use duality for the reverse comparison.

Thus $U_O$ and its adjoint act continuously on smooth functions and admit $L^2$ bounds by fixed local Sobolev norms. Indeed differentiation preserves the representations and multiplication has only boundedly many possible output labels per input and conversely, by the weight argument before (68b). On smooth functions $SU_O=OS$ and $U_O^*S=SO^*$. The squared norms of both operators in the state $\langle\cdot\rangle_l=\operatorname{Tr}(S^l\,\cdot)/\operatorname{Tr} S^l$ on invariant functions are bounded uniformly in the cross section and $l\ge4$, also in the vacuum. To bound the local Sobolev norms differentiate the two ends of the kernel of $S^l$ with the site projection included, then integrate on the diagonal. Each derivative of fixed order costs a constant by bounded incidence and positivity of the kernels. These trace calculations follow by the smooth kernel expansion at finite volume.

For a real sum $O$ of translates with coefficients $a_x$, or a fixed finite list of such sums of the same parity, locality gives
$$
 0\le \left\langle [U_O^*,U_O]\right\rangle_l
 \le C_\beta\sum_x |a_x|^2\;.
 \tag{68ac}
$$
Indeed all commutators with disjoint supports vanish and the remaining terms are bounded by Cauchy–Schwarz. In an eigenbasis of $S$ the contribution of the unordered pair of eigenvalues $s>t$ before normalisation is
$(s^l-t^l)(s^2/t^2-t^2/s^2)|O_{st}|^2$.
In the vacuum this gives
$$
 \langle O\psi,(Q^{-2}-Q^2)O\psi\rangle\le C_\beta\sum_x|a_x|^2\;.
$$
The first inverse moment with $Q^{-1}-Q$ in place of $Q^{-2}-Q^2$ equals $\langle[O^*,U_O]\rangle_\infty$, directly by $U_O\psi=Q^{-1}O\psi$. Here $\langle\cdot\rangle_\infty$ is the vacuum state. Since $J_G\psi=\psi\mathcal L G$, this proves the asserted finite range of $M$. Apply the real estimates to the sine and cosine coefficients. Translation invariance and symmetry give $M(p)\le M(0)+C_\beta|\widehat p|^2$ by the finite cosine expansion.

The electric energy of $f_p$ is bounded above and below by positive constants. For each differentiated link use the bounded density ratios on its fixed neighbourhood and Haar orthogonality of the distinct plaquette supports. Also $F(\nabla f_p)\le C_\beta$ by bounded incidence, retaining the ordered trace in (68w). By (68ac) and Cauchy–Schwarz, $M(p)^2\le C_\beta N(p)$. The score calculation before (68aa), now with $f=f_p$, gives
$$
 |\langle h_p,Pg\rangle|^2\le C(\nabla f_p)
                   \langle g,(I-P^2)g\rangle\;.
$$
Indeed subtract $Pg(x)$ before pairing the score with $g(y)$. Put $v=\nabla f_p$ and $\mathcal E=\|v\|_2^2$. Duality gives $\langle h_p,P^2(I-P^2)^{-1}h_p\rangle\le C(v)$. Since $2P\le I+P^2$, (68w) and (68x) give
$$
 2\langle h_p,P(I-P^2)^{-1}h_p\rangle
 \le F(v)-2A(v)
 \le F(v)-2c_G\rho\left(\frac{\beta}{1+\beta}\right)^2
                  \frac{D_t(v)^2}{\mathcal E}\;.
$$
For complex $v$ sum (68x) on the two real parts and apply Cauchy–Schwarz. In particular $2N(p)^2\le M(p)(F(v)-2A(v))$. The correlation sum is the quadratic form of $H_\omega=(I-P^2)/|I-e^{i\omega}P|^2$ on the centred space. Keeping the same subtraction gives
$$
 \langle h_p,H_\omega^{-1}h_p\rangle
 \le M(p)+\tfrac12\widehat\omega^2(F(v)-2A(v))\;.
$$
Indeed $(1-u)/(1+u)\le u^{-1}-u$ on $0<u\le1$. Pairing $h_p$ with $f_p$ proves the lower bound with $M(p)$ in place of $M(0)+C_\beta|\widehat p|^2$.

For the upper bound first use a periodic four-torus and normalise the Fourier sum of plaquettes by the square root of its volume. Transfer along an axis of largest absolute reduced frequency $k\ne0$ and period $l$. Separate the orientations and take real and imaginary parts of the transverse Fourier coefficients, each of squared norm at most one. For a sum $O$ of plaquettes lying in a slice, summing the geometric series over the separation gives per eigenvalue pair, before division by $\operatorname{Tr} S^l$,
$$
 \frac{(s^l-t^l)(s^2-t^2)}{|s-e^{ik}t|^2}|O_{st}|^2\;.
$$
Equal eigenvalues contribute zero. Since $|s-e^{ik}t|^2\ge st\widehat k^2$, (68ac) bounds the sum after normalisation by $C_\beta/\widehat k^2$.

For a crossing plaquette write $B_e$ for its transfer insertion on link $e$. Before site projection it replaces just $w$ by $w$ times the real normalised trace in the convolution. Thus $R_e=S^{-1}B_e$ is a one-link multiplier conjugated by $D$. Its multiplier is polynomially bounded by the same tensor product estimate. For $B=\sum a_e B_e$, $R=S^{-1}B$, the proof of (68ac) gives $\langle[R^*,R]\rangle_l\le C_\beta$, now with pair weight $(s^l-t^l)(t^{-2}-s^{-2})|B_{st}|^2$.

At separation zero replace the double insertion by $BS^{-1}B$. This is exact on distinct links since the multipliers act separately. On repeated links the total error is bounded by $C_\beta\sum a_e^2$, using boundedness of the plaquette and the bound on $\langle R_e^2\rangle_l$. At positive separation $j<l$ the trace is $\operatorname{Tr}(S^{l-j-1}BS^{j-1}B)$. Thus the same series gives the displayed pair weight for slice insertions with $|O_{st}|^2$ replaced by $|B_{st}|^2/(st)$. The ratio to the crossing commutator weight is at most $1/\widehat k^2$. This proves the upper bound on the torus. Taking the time period to infinity at fixed spatial volume gives (68ab) by the spectral expansion, taking temporal frequencies tending to $\omega$.

In particular at $\omega=0$ we have $M(p)\ge c_\beta|\widehat p|^2$. For the sharper bound on $N(p)$, the upper bound of (68ab) integrated over $\omega$ gives $\|f_p\|_2^2\le C_\beta/|\widehat p|$. Use $\langle h_p,f_p\rangle\ge c_\beta$.

For the equal-weight sum, (68ab) also controls the mean square change $D_t(p)$ of $f_p$ over $t\ge1$ time steps. Integrating against $2(1-\cos(t\omega))\,d\omega/(2\pi)$ gives $D_t(p)\le C_\beta t$ and $D_t(0)\ge c_\beta t$ if $t^2 M(0)\le1$. For the latter integrate just over $[1/t,2/t]$.

For general spatial plaquette coefficients $a_x\in\mathbb R^3$ write $\widehat a(p)$ for the unitary Fourier transform and $\mathbf M(p),\mathbf N(p)$ for the matrices of $M,N$ in the three orientations. For the corresponding sum $f$ we have
$$
 \|\mathcal L f\|_2^2\ge c_\beta
       \sum_p |\widehat p|\,|\widehat a(p)|^2\;.
 \tag{68af}
$$
Indeed the upper bound in (68ab) applies also to complex coefficients by separating orientations. Thus $\mathbf N(p)\ge c_\beta|\widehat p|I$. Also $|\mathbf M(p)a|^2\le C_\beta a^*\mathbf N(p)a$ by (68ac) and Cauchy–Schwarz against each unit vector, and $\|\mathbf M(p)-\mathbf M(0)\|\le C_\beta|\widehat p|$ by finite range. In particular a uniform positive lower bound on $\mathbf M(0)$ suffices to remove the factor $|\widehat p|$.

##### The spatial plaquette sums at weak coupling

For all real unit vectors of orientation coefficients in (68ab) there are common $c>0$ and $\beta_0<\infty$ depending only on the group and its realisation such that, uniformly in dyadic spatial sides $L\ge8$,
$$
 M(0)\ge c\qquad(\beta\ge\beta_0)\;.
 \tag{68ag}
$$
Consequently for every fixed $\beta\ge\beta_0$ and every plaquette sum in (68af),
$$
 F(\nabla f)-2A(\nabla f)-2C(\nabla f)
 \ge c_\beta\sum_x |a_x|^2\;.
 \tag{68ah}
$$
Indeed at zero momentum $\mathbf M(0)$ is real symmetric. Apply (68ag) and the continuity bound after (68af) for small momenta and (68af) elsewhere.

Write $s$ for the sum of all spatial plaquette traces on one slice and $s_a$ for the sum with weight $a_i$ on every plaquette perpendicular to axis $i$. A missing subscript stands for all weights one. Put $h=\beta^{-1/2}$, $J_a=[-\Delta,s_a]$, and transfer half the electric weight to the state by putting
$$
 R=K^{1/2}D/\sqrt{\lambda_0},\quad
 \varphi=R\psi,\quad B_a=D^{-1}J_a D,\quad U_a=K^{-1/2}B_aK^{1/2}\;.
$$
Thus $\|\varphi\|=1$ and $R^*R=Q$. Since $R^*U_a\varphi=J_a\psi$ and $U_a^*\varphi=-RJ_a\psi$, the polar decomposition of $R$ gives
$$
 V a^\top\mathbf M(0)a=\langle\varphi,[U_a^*,U_a]\varphi\rangle\;.
 \tag{68ai}
$$
Both $R$ and its adjoint are injective, and the inverse multipliers in $U$ are justified as in (68ac). Each summand of $U$ still acts on a fixed patch since $K$ is a product.

Use invariant derivatives $X_i$ in orthonormal frames, indexing both the link and the Lie algebra direction. Put $p_i=hX_i$ and $P_0=-\sum_i p_i^2$. In the state $\varphi$ the label $\sigma$ on any link satisfies
$$
 \mathbb P_\varphi(h\sqrt{C_\sigma}>u)
 \le C\exp[-c\min(u^2,u/h)]\;.
 \tag{68aj}
$$
Here probabilities are squared projection norms. For $|t|h\le1$,
$\langle\varphi,e^{\mathrm i t p_i}\varphi\rangle\le e^{Ct^2}$.
Indeed commuting the exponential through $K^{1/2}$ inserts an imaginary translation on one link in the kernel of $K$ between positive factors $D\psi$. The real part of the analytically continued plaquette trace changes by at most $C(th)^2$ since the linear term is imaginary. The tensor series for $w$ converges absolutely under this translation by the factorial denominator, so the kernel calculation also gives the spectral moment. By invariance under site gauges at that end the distribution of $\mathrm i p_i$ within a fixed label is its normalised spectral counting measure. Its second moment is $h^2 C_\sigma/\dim G$ by simplicity and its absolute value is at most $h\sqrt{C_\sigma}$. Thus a fixed fraction exceeds $c h\sqrt{C_\sigma}$ in modulus for nontrivial labels. Optimising in $t$ proves (68aj). In particular fixed products of the $p_i$ on a bounded patch have uniformly bounded norms on $\varphi$.

For a local operator $B_0$ which is a fixed noncommutative polynomial in matrix coefficients and the $p_i$, times $h^{-b}$ with $0\le b\le2$, we have in norm on $\varphi$
$$
 K^{\mp1/2} B_0 K^{\pm1/2}
 = B_0\pm\tfrac14[P_0,B_0]
       +\tfrac1{32}[P_0,[P_0,B_0]]+O(h^{3-b})\;.
 \tag{68ak}
$$
The same estimate holds on taking adjoints.

Write $\nu$ for the highest weight plus the half sum of positive roots and $d=\dim G$. For any fixed $A$, uniformly on $|h\nu|\le A\sqrt{\log(1/h)}$,
$$
 k_\sigma=c_0 h^d e^{-|h\nu|^2/2}
 \left(1+h^2 b_1(h\nu)+O_A(h^4(1+|h\nu|)^C)\right)
$$
with $c_0>0$ and $b_1$ a polynomial. Indeed by the Weyl formulae $d_\sigma k_\sigma$ is, up to a fixed factor, the Fourier integral at $\nu$ of $w$ times the Weyl denominator. By faithfulness the complement of a fixed neighbourhood of one contributes exponentially little. In torus coordinates $h z$, after removing $h^{r+m}$ for rank $r$ and $m$ positive roots, the integrand before Fourier transformation has an expansion in even powers of $h$ with coefficients the Gaussian $e^{-|z|^2/2}$ times alternating polynomials. The leading polynomial is a nonzero multiple of the product of the positive roots. The error through order $2j$ is $O_j(h^{2j+2})$ in $L^1$ by Taylor expansion on $|z|\le h^{-1/4}$ and Gaussian decay outside. Fourier transformation preserves the Gaussian times polynomial form and alternation. Each polynomial is therefore divisible by the root product, with constant nonzero quotient at leading order by degree. Cancel this product at $h\nu$ against $d_\sigma$ by the dimension formula. Since $d_\sigma\ge1$, taking $2j+2>m+A^2/2+4$ suffices for the stated relative error.

Between an input and output label of $B_0$ the change in $\nu$ is bounded. Hence on this range the factor for the upper signs of (68ak) is
$$
 \sqrt{k_{\rm in}/k_{\rm out}}=
 1+\tfrac14\delta+\tfrac1{32}\delta^2+
 O(h^3(1+|h\nu|)^C),\qquad
 \delta=h^2(C_{\rm out}-C_{\rm in})\;.
$$
For several links add the Casimir differences. The error from $b_1$ gains one power of $h$ by the bounded shift. Outside the range the ratios grow at most polynomially in $h^{-1}$ and the labels, by the proof before (68ac) with the Poisson sum truncated at $C(1+\beta+\sqrt{C_\sigma})^2$ instead. Indeed the first nonzero contribution there is at least $\exp[-\beta-Cn_0\log(2n_0)]$ for $\beta\ge1$. Thus (68aj) makes the discarded norm smaller than any prescribed power of $h$ on taking $A$ large. The bounded number of shifts and the moment bounds give (68ak).

For one spatial defect $b=1-s_p$,
$$
 \|b\psi\|_2+\|b\varphi\|_2\le C h^2\;.
 \tag{68al}
$$
For $\psi$ apply the chessboard bound after (71) on the torus of dyadic time period $l$ and then let $l$ tend to infinity. Repeating $b>u$ in every cube forces at least $lV/4$ such plaquettes. Keep half the action to integrate. The tree and chain estimates before (72b.2) give a ratio of partition functions at $\beta/2$ and $\beta$ of at most $C^{lV}h^{-d(3V+1)}$. This gives the tail $C e^{-\beta u/8}$ in the limit, hence the first bound.

For the second use $K^{1/2}b K^{-1/2}\varphi=Rb\psi$ and $\|R\|=1$. By (68ak), $[P_0,b]=-2h\sum_i(X_i b)p_i-h^2\Delta b$ and the second commutator costs $O(h^2)$ since $[P_0,p_i]=0$. Also $|X_i b|\le C\sqrt b$ by the squared distance formula. With $z=\|b\varphi\|_2$, integration by parts gives
$$
 \|\sqrt b\,p_i\varphi\|_2^2
 \le z\|p_i^2\varphi\|_2+
 h\|(X_i b)\varphi\|_2\|p_i\varphi\|_2
 \le C(z+h^2)\;.
$$
Thus $z\le C(h^2+h\sqrt{z+h^2})$, proving (68al).

Write
$$
 g_i=-h^{-1}X_i s,\qquad H_{ij}=-\tfrac12(X_iX_j+X_jX_i)s\;.
$$
Define $g_a,H_a$ likewise using $s_a$. All matrix products below have bounded range and boundedly many terms per entry. Since $|X_i s_p|\le C\sqrt{1-s_p}$, (68al) bounds the norms of $g_i\varphi$ and $g_i g_j\varphi$, also with weights inserted. Any fixed word in $p_i$ and at most two factors from $g,g_a$, with smooth local coefficients of bounded derivatives, has norm on $\varphi$ of order $O_\eta(h^{-\eta})$ for every $\eta>0$. Indeed a product of at most two such factors times $\varphi$ has scaled Sobolev norms of any fixed order bounded by $C h^{-2}$ by (68aj). Interpolate from order zero using $I+P_0$ on the patch and commute derivatives through the factors using $[p_i,g_j]=-X_iX_j s$. Splitting the word in two gives the same estimate for expectations with up to four factors.

The exact relations are
$$
 B_a=p^\top g_a+g_a^\top p-g_a^\top g,\quad
 [p_i,p_j]=h\sum_k c_{ij}^k p_k,\qquad
 [p_i,g_j]=H_{ij}+\tfrac h2\sum_k c_{ij}^k g_k
$$
with the structure constants of the chosen frame. The last identity also holds with subscript $a$. In (68ak) we have $[P_0,g]=-2Hp$ up to terms with an explicit $h$, and the next commutator has such a factor since $[P_0,p_i]=0$. Thus the product rule replaces $g,g_a$ by $g-Hp/2,g_a-H_ap/2$ respectively, symmetrising the last product in $B_a$ first. Put
$$
 b_a=H_ag+Hg_a,\quad z_a=g_a+b_a/4,\quad
 Y_a=H_a+(H_aH+HH_a)/8,\quad K_a=H_a+(H_aH+HH_a)/4\;.
$$
This gives
$$
 U_a=-p^\top Y_a p-g_a^\top g+p^\top z_a+z_a^\top p
$$
up to errors of norm $O_\eta(h^{1-\eta})$ on $\varphi$ per patch, also for adjoints. The first two terms are symmetric and the last two skew. Commuting $p$ with $z_a$ gives $K_a$ to leading order. Twice the commutator of the symmetric and skew parts gives, with brackets denoting expectation in $\varphi$,
$$
 V a^\top\mathbf M(0)a
 =4\left\langle-p^\top(Y_aK_a+K_aY_a)p+z_a^\top b_a\right\rangle+o(V)\;.
$$
Indeed the derivatives of $H,H_a$ by $p$ carry $h$. All omitted terms cost $o(V)$ by the word bound since only overlapping patches occur.

Let $D_c$ take a variation to the sum of its four transported variations around each plaquette as in (4b), and $A$ multiply plaquettes by the weights $a_i$. Put $L_0=D_c^*D_c$, $L_a=D_c^* A D_c$. In a fixed neighbourhood put $\epsilon=\max_p\sqrt{1-s_p}$. The exact formula (68w) gives $H=L_0+O(\epsilon)$ and $H_a=L_a+O(\epsilon)$ entrywise, using the vanishing trace of the bracket before estimating. We also have locally
$$
 [L_0,L_a]=O(\epsilon),\qquad L_a g-L_0 g_a=O(\epsilon^2/h)\;.
$$
Indeed work in a tree gauge on a fixed cube containing the products. Each link differs from one by $O(\epsilon)$ by filling bounded loops. With $d_j$ the ordinary lattice exterior derivative on $j$-forms, $D_c=d_1+O(\epsilon)$. Write $u_p$ for the Lie algebra projection of the plaquette holonomy divided by $h$. Then $g=D_c^*u$, $g_a=D_c^*Au$ and $d_2u=O(\epsilon^2/h)$ by expanding the ordered product of the six transported faces of a cube, which equals one. The ordinary Laplacian $d_1d_1^*+d_2^*d_2$ acts componentwise and commutes with $A$. Consequently $d_1^*d_1$ commutes with $d_1^*Ad_1$ and
$$
 d_1^*d_1d_1^*Au-d_1^*Ad_1d_1^*u=d_1^*Ad_2^*d_2u\;.
$$
These local estimates are gauge covariant. They apply on all sufficiently large sides, and one may lift the patch to the periodic cover for smaller sides.

By (68al), $\|\epsilon\varphi\|_2=O(h)$ and $\|\epsilon^2\varphi\|_2=O(h^2)$. Thus the preceding replacements cost $o(V)$ by Cauchy–Schwarz and the word bound, with the outer derivatives in the kinetic term acting on $\varphi$. With $Z=I+L_0/2$ this gives
$$
 V a^\top\mathbf M(0)a
 =8\left\langle
    -p^\top L_a(I+L_0/4)Z L_a p+g_a^\top L_0 Z g_a\right\rangle+o(V)\;.
 \tag{68am}
$$
In particular for all weights one, writing $Y=L_0+L_0^2/4$, the two matrices are $Y L_0 Z$ and $L_0 Z$.

Since $0\le L_0\le C I$, the two terms control $\|L_a p\varphi\|^2+\|L_0 g_a\varphi\|^2$ from below. Integration by parts gives
$$
 2\operatorname{Re}\langle L_a p\varphi,L_0 g_a\varphi\rangle
 =-\langle\operatorname{Tr}(L_0 L_a^2)\rangle+o(V)\;.
$$
Indeed commuting $p$ through $L_a L_0$ costs an explicit $h$ and $[p_i,(g_a)_j]$ gives $(H_a)_{ij}$ up to the bracket error above. We have $L_a^2\le C L_0$. Moreover $\operatorname{Tr}L_a^2\ge cV|a|^2$, since each perpendicular pair of adjacent links belongs to a unique plaquette and the corresponding block is its weight times an isometry up to sign. Thus $\operatorname{Tr}(L_0 L_a^2)\ge c\operatorname{Tr}L_a^4\ge c'V$ for unit $a$ by Cauchy–Schwarz on the $3dV$ eigenvalues. This proves (68ag).

##### Spectral weight away from one

To bound the possible contribution to a pole, take $E=\beta(s-3V)$ as a multiplication operator and put $a=E\psi$, $j=J\psi$, $W=Q^{-1}-Q$. Use the measure
$$
 \nu(I)=\frac1{3V}\langle a,W\mathbf1_I(Q)a\rangle\;.
$$
For some $c,C,\epsilon>0$ independent of volume and all sufficiently large $\beta$,
$$
 \nu((0,1])\le C,\qquad \nu((0,1-\epsilon])\ge c\;.
 \tag{68an}
$$
In fact put $U_E=K^{-1/2}EK^{1/2}$. As in (68ai),
$$
 \begin{aligned}
 3V\nu((0,1])&=\langle[U_E^*,U_E]\rangle,\\
 \langle j,(Q^{-1}+Q-2)a\rangle
 &=\langle[U^*,U_E]\rangle-2\langle\psi,g^\top g\psi\rangle\;.
 \end{aligned}
$$
The second identity uses $\langle j,a\rangle=\|\nabla s\|_{L^2(\mu)}^2\beta$. Since $[p_i,E]=-g_i$, (68ak) gives
$$
 U_E=E+\tfrac14(p^\top g+g^\top p)-\tfrac18p^\top H p
$$
up to the same errors as before. Each local term of $E$ has bounded norm on $\varphi$ by (68al). The commutators can therefore be evaluated with the same error bound. For the last expectation in the second identity conjugate $g^\top g$ by $K^{-1/2}$ as in (68ai), replacing $g$ by $g-Hp/2$. This gives $\langle\psi,g^\top g\psi\rangle=\langle g^\top g+\tfrac14 p^\top H^2p\rangle+o(V)$ since the skew terms have zero real expectation. We obtain
$$
 \begin{aligned}
 3V\nu((0,1])
 &=\left\langle g^\top g-\tfrac14 p^\top H^2p\right\rangle+o(V),\\
 \langle j,(Q^{-1}+Q-2)a\rangle
 &=2\left\langle g^\top Hg-p^\top H Y p\right\rangle+o(V)\;.
 \end{aligned}
$$
The first line is $O(V)$. Replacing $H$ by $L_0$ in the second line again gives a lower bound $cV$ by the integration by parts after (68am). Since $Q^{-1}+Q-2=W(I-Q)/(I+Q)$, Cauchy–Schwarz and $M(0)\le C$ from (68am) give
$$
 \int\left(\frac{1-q}{1+q}\right)^2\,d\nu(q)\ge c\;,
$$
proving (68an).

For the equal-weight $f_0$ the correlation sum in (68ab) at $\omega\ne0$, multiplied by $\beta^2\widehat\omega^2$, equals
$$
 \int \frac{q\widehat\omega^2}{(1-q)^2+q\widehat\omega^2}\,d\nu(q)\;.
$$
Thus a fixed positive fraction of the weight cannot contribute to a pole. Uniform vanishing of the last integral as $\omega\to0$ is equivalent to
$\lim_{\delta\downarrow0}\sup_L\nu((1-\delta,1])=0$ at fixed $\beta$. Indeed split the integral at $1-\delta$ for sufficiency and use $1-q\le|\widehat\omega|$ for necessity. This uniform estimate remains open.

##### Time evolution of the scalar plaquette sum

Use the joint law of (68w). Write $A$ for the transfer on link fields in the starting frames, transporting the component on $e=ij$ by $\operatorname{Ad}a_i$ from $y$ to $x$ before averaging given $x$. For fixed $\beta>0$ and every smooth real invariant $f$ we have, uniformly in volume,
$$
 0\le\langle df,A df\rangle
 \le\min\left(\theta_\beta\|df\|_2^2,C_\beta\langle f,(I-P)f\rangle\right),
 \qquad \theta_\beta=\sqrt{\frac{6\beta}{6\beta+4\rho}}\;.
 \tag{68an.1}
$$
Take $f_n=P^n f_0$ with $f_0=(s-\mu s)/\sqrt{3V}$. Since $0\le P\le I$, the sum of the left side over $f=f_n$, $n\ge0$, is at most $C_\beta\|f_0\|_2^2$. For the differences $f_n-f_{n+1}$ the sum is bounded uniformly in volume since $\|(I-P)f_0\|_2^2\le C_\beta$ by (68ac). There are real gauge-invariant insertions $H_e$ on one step such that, writing $\delta f=f(y)-f(x)$,
$$
 \begin{aligned}
 \langle\mathcal L f,Pf\rangle
   &=\langle df,A df\rangle-\tfrac12\mathbb E\left[(\delta f)^2\sum_e H_e\right],\\
 \mathbb E\left|\sum_{k,e}a_{k,e}H_e(k)\right|^2
   &\le C_\beta\sum_{k,e}|a_{k,e}|^2\;.
 \end{aligned}
 \tag{68an.2}
$$
Here $H_e(k)$ uses the step from $k$ to $k+1$ of the stationary chain and the coefficients have finite support.

For the contraction in (68an.1) fix the spatial slices and the temporal links except $a_i$. For $Z=\operatorname{Ad}a_i Y$ with $Y$ fixed write $m$ for its mean. The matrix of second moments of the logarithmic derivatives of the density is bounded by $6\beta I$ by integration by parts on the six incident plaquettes. Pairing these derivatives with $Z-m$ gives $-[T_j,m]$ for orthonormal generators $T_j$. Hence
$$
 4\rho|m|^2=\sum_j|[T_j,m]|^2\le6\beta\,\mathbb E|Z-m|^2\;.
$$
Averaging and summing over links proves the contraction. To see positivity, absorb the temporal links into $y$ by a gauge transformation. In these coordinates $A$ is the unprojected transfer on each component, positive by the Wilson convolution. All contractions below use these coordinates.

Put
$$
 b=d\log(D\psi),\qquad c=d\log(\psi/D),\qquad
 B=\nabla b,\qquad C=\nabla c,\qquad u=d_x\log W\;.
$$
The joint density $p$ is proportional to $(D\psi)(x)W(x,1,y)(D\psi)(y)$. Simultaneous left translations on corresponding links fix $W$, so $d_y\log W=-u$. Differentiation in $x$ and integration by parts in $y$ give
$$
 \mathbb E[u\mid x]=\mathbb E[b(y)\mid x]=c(x),\qquad
 \operatorname{Cov}(u\mid x)=C(x)-\mathbb E[\nabla_x u\mid x]\;.
$$
Thus $C\ge-\beta I$, its diagonal blocks are bounded, and $\|B-C\|\le C_\beta$ by bounded incidence.

We factor each crossing weight as
$$
 w(x_e y_e^{-1})=\int F_z(x_e)F_z(y_e)\,d\nu(z)
$$
with $F_z>0$ and uniformly bounded logarithmic Hessians at fixed $\beta$. Indeed realise the group matrices as unit vectors for the real trace inner product. After a constant rescaling of the measure, the Gaussian integral with $G_z(x)=\exp(\sqrt\beta\,z\cdot x)$ and standard normal $z$ gives this kernel. On $|z|\le1$ replace $G_z$ by $G_z-e^{-\sqrt\beta}/2$. By rotation invariance this removes a strictly positive constant from the kernel. Keep $G_z$ for $1<|z|\le R$. For $|z|>R$ replace $G_z$ by
$$
 2(1+\beta|z|^2)e^{\sqrt\beta|z|}\pm G_z
$$
with equal probabilities. The added constant tends to zero as $R$ increases. Take $R$ large and restore the difference by adding one constant factor at a separate atom. These factors have the asserted bounds since the first two derivatives of $G_z$ are bounded by $C(\sqrt\beta |z|+\beta|z|^2)e^{\sqrt\beta|z|}$.

Given the intermediate variables $z$ on all links, $x,y$ are independent with common density proportional to $D\psi\prod_e F_{z_e}$. Write $U$ for averaging a function of $x$ given $z$, so $P=U^*U$ on scalars and $A=U^*U$ on components. The logarithmic Hessian of this conditional density is bounded below by $-C_\beta I$ since $B\ge-C_\beta I$. Integration by parts bounds the second moment matrix of its logarithmic derivative by $C_\beta I$. Pairing this derivative with $f(x)-Uf(z)$ gives $-Udf(z)$, whence
$$
 \langle df,A df\rangle=\|Udf\|_2^2
 \le C_\beta\mathbb E|f(x)-Uf(z)|^2=C_\beta\langle f,(I-P)f\rangle\;.
$$

For (68an.2) put $r=b(y)-c(x)$ and let $H_e$ be $-p^{-1}\operatorname{div}_{x_e}(p r_e)$. In the original frames $b_e(y)$ is transported by $\operatorname{Ad}a_i$. Integration by parts in $y$ gives
$$
 dPf=A df+\mathbb E[r f(y)\mid x]\;.
$$
Each $H_e$ has zero mean given $y$ by integration by parts in $x$ and given $x$ since $\mathbb E[r\mid x]=0$. Pair the last display with $df$ and integrate by parts in $x$ to obtain the first identity of (68an.2). The two zero means give orthogonality at distinct times.

It remains to sum over the links at one time. Write $W_a$ for multiplication by the real link weights $a_e$ and $\bar B(x)=\mathbb E[B(y)\mid x]$. The mean logarithmic Hessian of the density of $y$ given $x$ is nonpositive by integration by parts, so $\bar B\le\beta I$. We have
$$
 \mathbb E[rr^\top\mid x]=C(x)-\bar B(x)\;.
$$
Indeed differentiating the mean of $b(y)$ in $x$ gives the mixed moment with $u-c$. Integration by parts in $y$ pairs $b(y)$ with $b(y)-u$ to give minus its mean derivative. Taking symmetric parts gives the formula.

Apply the squared divergence identity of (68s) to $W_a r$ in $x$. Its covariant derivative is $-W_a C$ plus a skew matrix on each link from the constant framed vector $a_e b_e(y)$. The mixed traces vanish since $W_a$ is scalar on each link and the diagonal blocks of $C$ are symmetric. The skew squares contribute $-\rho\mathbb E|W_a b(y)|^2$ by the adjoint Casimir. Adding the Ricci term gives
$$
 \begin{aligned}
 \mathbb E\left|\sum_e a_e H_e\right|^2
 &=\mathbb E\operatorname{Tr}\left[
 W_a C W_a C-W_a B W_a(C-\bar B)\right]\\
 &\quad-\rho\mathbb E|W_a c(x)|^2
 -\mathbb E\langle W_a r,(\nabla_x u)W_a r\rangle\;.
 \end{aligned}
$$
The last term costs at most $C_\beta\sum_e a_e^2$ since $\|\nabla_x u\|\le\beta$ and both $c_e$ and $b_e=c_e+\beta d_e s$ are bounded by the incident forces. The two terms quadratic in $C$ cancel. The remainder costs at most $C_\beta\sum_e a_e^2$ since $B-C,\bar B$ are bounded in operator norm and $W_a C W_a$ has trace norm at most $C_\beta\sum_e a_e^2$ by $C\ge-\beta I$ and the diagonal bound. This proves (68an.2).

For $f=f_n$ the resulting lower bound is
$$
 \|\mathcal L f\|_2\|(I-P)f\|_2
 \ge (1-\theta_\beta)\|df\|_2^2+
 \tfrac12\mathbb E\left[(\delta f)^2\sum_e H_e\right]\;.
 \tag{68an.3}
$$

Write $\mathcal J(f)$ for the negative of the last term in (68an.3), $v=df$, $\mathcal E=\|v\|_2^2$ and $\Delta(f)=\|f\|_2^2-\|Pf\|_2^2$. There is a $\kappa_\beta>0$ independent of the volume such that
$$
 \begin{aligned}
 |\mathcal J(f)|^2
 &\le \Delta(f)\left[\int v^\top(C-\bar B)v\,d\mu-\kappa_\beta\mathcal E\right],\\
 2\int v^\top C v\,d\mu
 &=\|\nabla v\|_2^2+\rho\mathcal E-\|\mathcal L f\|_2^2
   -\beta\sum_{p\ {\rm spatial}}\mathbb E H_p(v)\;.
 \end{aligned}
 \tag{68an.4}
$$
Here $H_p$ includes the ordered commutators in (68w). The second line is the integrated Bochner identity since $\nabla^2\log\mu=2C+\beta\nabla^2 s$.

For the first line restore the temporal links and put
$$
 Z=\sum_{e=ij}\langle v_e(x),\operatorname{Ad}a_i\,b_e(y)-c_e(x)\rangle\;.
$$
By (68an.2) and the derivative formula for $Pf$,
$$
 \mathcal J(f)=\mathbb E[Z(f(y)-Pf(x))],\qquad
 \mathbb E Z^2=\int v^\top(C-\bar B)v\,d\mu\;.
$$
The scalar factor is unchanged on averaging the temporal links. We claim
$$
 \mathbb E\operatorname{Var}(Z\mid x,y)\ge\kappa_\beta\mathcal E\;.
 \tag{68an.5}
$$
Cauchy–Schwarz after this averaging then proves (68an.4).

Colour the sites with at most seven colours so neighbours have different colours. Given the slices and the temporal links outside one colour, the remaining links are independent and their densities are bounded below relative to Haar measure. By the variational formula for variance we can therefore bound each variance below by a fixed multiple of its Haar value. The adjoint representation has no invariant vector and is absolutely irreducible since the complexified Lie algebra is simple. Thus by Schur orthogonality, averaging over the colours gives
$$
 \operatorname{Var}(Z\mid x,y)\ge c_\beta\sum_i
 \left|\sum_{e=ij} v_e(x)\otimes b_e(y)\right|^2\;.
$$

For the three positive links at $i$ and any real $\alpha_e$ we have
$$
 \mathbb E\left[\left|\sum_{e=ij}\alpha_e b_e(y)\right|^2\,\middle|\,x\right]
 \ge c_\beta\sum_{e=ij}\alpha_e^2\;.
$$
To see this, fix a unit generator $T$ and let $m=\max_{g\in G}|\operatorname{Re}\operatorname{tr}(Tg)|$. Differentiation at the identity gives $m>0$ and inversion gives both signs. We have $|\langle T,c_e\rangle|\le\beta m$ by the single crossing force formula. At $i$ set the incident links to one and make the three plaquettes between positive directions flat. Each positive link also meets two plaquettes with a negative transverse direction. Prescribe their holonomies starting along $e$ so that their derivatives in direction $T$ are both $m\operatorname{sgn}\alpha_e$ for each nonzero coefficient. Each such plaquette has a separate outer link. On a fixed neighbourhood for each sign choice,
$$
 \left\langle T,\sum_e\alpha_e b_e(y)\right\rangle
 \ge\tfrac12\beta m\sum_e|\alpha_e|
$$
by $b=c+\beta ds$. These neighbourhoods have probability bounded below given $x$ by bounded incidence, conditioning also on the next slice, the intervening temporal links and the exterior spatial links. Applying this estimate to each component of the $v_e(x)$ proves (68an.5).

Let $K(f)$ be the sum of $\|\nabla_j v_e\|_2^2$ over ordered pairs of spatial links with no common vertex. Then
$$
 |\mathcal J(f)|^2\le C_\beta \Delta(f)K(f)\;.
 \tag{68an.6}
$$
Indeed $\bar B$ and the spatial Hessian are bounded in operator norm. For $j\ne e$ meeting $e$, vary the gauge at the other end of $j$. This fixes $v_e$, so in the site frames the derivative in $j$ is minus the sum over the other five links there. None meets $e$ since the lattice has no triangles. At one endpoint of $e$ the sum over the other five links has symmetric part $-\nabla_e v_e$ and skew part of squared norm $\rho|v_e|^2$ as in (4a). Thus Cauchy–Schwarz and bounded multiplicity give $\|\nabla v\|_2^2+\rho\mathcal E\le C K(f)$.

For $R f=dPf-A df$ and $n\ge1$,
$$
 \left|\mathcal J(f_n)-\langle R f_{n-1},R f_n\rangle\right|
 \le C_\beta\sqrt{\Delta(f_{n-1})\Delta(f_n)}\;.
 \tag{68an.7}
$$
Indeed the difference is $\langle Udf_{n-1},U R f_n\rangle$. Use (68an.1), $U A=UU^*U$ and $\Delta(f_{n+1})\le \Delta(f_n)$. By (68ac) all $\Delta(f_n)$ are bounded uniformly in volume for the scalar plaquette sum. Since the two derivatives of a plaquette sum can meet only the same plaquette, $K(f_0)\le C$. At positive times the volume dependence of $K(f_n)$ remains open. In (68an.7) the pairing of consecutive force terms still needs a bound relative to the gradient energy. To deduce $\|\mathcal L f_n\|_2^2\ge c_\beta\|df_n\|_2^2$ from (68an.3) we would also need $\|(I-P)f_n\|_2\le C_\beta\|df_n\|_2$ uniformly in $n,L$.

##### Loss of stiffness under time blocking

Take the time period $l=4r=L/2$ of (60), with $r$ dyadic and $V=L^3$. On spatial link $e$ use the variation $v_e=\nabla_e s$ and put $J^{[e]}=[-\Delta_e,s]$. At time zero write $F_e^\pm$ for the two temporal forces, including $\beta$, from the future and the past. The scalar current
$$
 I_e=\langle v_e,F_e^--F_e^+\rangle
$$
is gauge invariant and odd under time reflection. For $1\le u\le r$ put $I_{e,u}=\mathbb E[I_e\mid\Sigma_u]$ with the two spatial slices $\Sigma_u$ of (65e.4). Its matrix of second moments is denoted by $K_u$. For any real coefficients $a$ put $I_{a,u}=\sum_e a_e I_{e,u}$. Separation gives
$$
 a^\top(K_u-K_{2u})a=\mathbb E\operatorname{Var}(I_{a,u}\mid\Sigma_{2u})
 \qquad(2u\le r)\;.
$$
For all sufficiently large fixed $\beta$ and $r$ sufficiently large depending on $\beta$ the initial and final bounds are
$$
 \begin{aligned}
 \operatorname{Tr}K_1&\ge c_\beta V,&
 \mathbf1^\top K_1\mathbf1&\ge c_\beta V,\\
 \operatorname{Tr}K_r&\le C_\beta V/r^3,&
 \mathbf1^\top K_r\mathbf1&\le C_\beta V/r,\qquad
 \|K_r\|_{\rm HS}^2\le C_\beta V/r^5\;.
 \end{aligned}
 \tag{68ao}
$$
Here $\mathbf1$ has all $3V$ link coefficients equal to one. The final bounds hold at every fixed $\beta>0$.

For $J_a'=\sum_e a_e J^{[e]}$ and $x,y$ the two boundary fields in time order around zero,
$$
 I_{a,u}(x,y)=\frac{(T^u J_a'T^u)(x,y)}{T^{2u}(x,y)}\;.
$$
Indeed $J^{[e]}=-2\partial_{v_e}-\operatorname{div}v_e$. Integrating by parts at the middle slice differentiates the left and right kernels with opposite signs. The spatial half weights cancel. At $u=r$ the joint density $p(x,y)$ is $T^{2r}(x,y)^2/Z_l$. Thus
$$
 K_r(e,f)=\frac{\operatorname{Tr}((J^{[e]})^*T^{2r}J^{[f]}T^{2r})}{Z_l}
 =\mathbb E[\partial_{v_e(x)}\partial_{v_f(y)}\log p(x,y)]\;.
 \tag{68ap}
$$
For the second equality write $H=T^{2r}$. In $H^2\partial_x\partial_y\log H$ replace the directional derivatives in $H\partial_x\partial_y H-(\partial_xH)(\partial_yH)$ by the skew derivatives $-J^{[e]}/2,-J^{[f]}/2$. The added divergences cancel. Integrate by parts in $x$ and use the factor two from $\log p$. Thus this is the mixed response of (65b) with both slices fully revealed, contracted and averaged before squaring.

For the initial bound we first show that the equal-weight sum $J$ in (68ai) satisfies
$$
 \langle[J^*,U_J]\rangle_l\ge c V,\qquad U_J=T^{-1}JT\;,
$$
when $l\ge C\log(2+\beta)$. The calculation of (68ai) holds with the left side here in place of $V a^\top\mathbf M(0)a$ for $a=(1,1,1)$ and with expectation in the state $RQ^{l-1}R^*/\operatorname{Tr} Q^l$ in place of $\varphi$. Indeed $R^*UR=JQ$ and $UR=R Q^{-1}JQ$. Hence tracing $U^*U-UU^*$ gives the two terms $\operatorname{Tr}(Q^{l+1}J^*Q^{-1}J)$ and $\operatorname{Tr}(Q^{l-1}JQJ^*)$ with opposite signs and the common normalisation.

The imaginary translation for (68aj) acts on a single crossing in the positive periodic integral, so the same proof applies. The extra factor $h^{-d(3V+1)/(lV)}$ in the plaquette tail is bounded in the stated range. For the second part of (68al) use
$$
 \operatorname{Tr}(Q^{l-1} b Q b)\le\operatorname{Tr}(Q^l b^2)
$$
by weighted arithmetic and geometric means in the eigenbasis. This replaces the contraction used there. All word bounds then hold in mean square in the indicated state by the same interpolation, and (68am) and the trace lower bound apply unchanged.

The first inverse moment is a finite cosine sum in spatial momentum after division by $V$, with uniformly bounded coefficients at fixed $\beta$ by (68ac). Its value for the sum of the three directions is therefore bounded below by a positive constant throughout a fixed neighbourhood of zero. For each normalised mode there, use a real eigenbasis of $T$ and split the mode into real and imaginary parts. At eigenvalues $s>t$ put $q=t/s$. The pair weights for the first and second inverse moments, apart from the squared matrix entry and $Z_l^{-1}$, are
$$
 s^l(1-q^l)(q^{-1}-q),\qquad
 s^l(1-q^l)(q^{-2}-q^2)\;.
$$
The second moment is bounded by (68ac), so the part $q<\epsilon_\beta$ of the first costs at most $C_\beta\epsilon_\beta$. On the remaining pairs the first weight is at most $C_{\epsilon_\beta}s^l q^2$. The weight $s^l q^2$ is bounded by the pair weight in $-\mathbb E[I_a(0)I_a(2)]$, where $I_a=\sum_e a_e I_e$. Indeed integration at the two distinct middle slices gives $\operatorname{Tr}((J_a')^*T^2J_a'T^{l-2})/Z_l$. Conditioning on all odd spatial slices separates the two insertions and gives their one-step conditional means. Hence the absolute correlation is bounded by $a^\top K_1a$ by Cauchy–Schwarz and translation invariance. This gives the initial lower bound at zero and on order $V$ orthonormal spatial modes, proving both claims.

To estimate $K_r$ use that the product convolution commutes with the individual link Casimirs $C_e=-\Delta_e$. Put $B_e=D C_e K D$, now the crossing insertion of the class function $b=C_e w/w$. This is a finite matrix polynomial since $\log w$ is one. We have
$$
 \beta T J^{[e]}T=B_eT-TB_e
 \tag{68aq}
$$
by $D^{-1}C_eD-DC_eD^{-1}=\beta J^{[e]}$. This time difference supplies two powers of the eigenvalue difference in (68ap).

For a single direction and a unit spatial Fourier mode $p$, write $B=\sum a_e B_e$, treating sine and cosine separately. At $s>t$ the pair contribution to (68ap), apart from $|B_{st}|^2/Z_l$, is
$$
 2\beta^{-2}s^{l-2}q^{2r-2}(1-q)^2\;.
$$
Equal eigenvalues contribute zero. The bound for the crossing commutator in (68ac) applies since $T^{-1}B_e=D^{-1}C_eD$. Its weight is $s^{l-2}(1-q^l)(q^{-2}-1)$, so the ratio is at most $C_\beta/r$. For $p\ne0$ the four-volume normalised variance of the crossing observable at frequency $(0,p)$ is at most $C_\beta/|\widehat p|^2$ by the proof of (68ab), which applies to every fixed real inversion-invariant finite character sum. Summing over time first gives, up to the bounded repeated-link error there, the positive pair weight
$$
 s^{l-2}(1-q^l)\frac{1+q}{q(1-q)}\;.
$$
Here the ratio is at most $C_\beta/r^3$, by bounding $q^{2r-1}(1-q)^3/(1-q^{4r})$. Thus each positive three-dimensional Fourier block of $K_r$ has trace at most
$$
 \frac{C_\beta}{r(1+r^2|\widehat p|^2)}\;.
$$
Summing this bound and its square gives (68ao), since $L=8r$ and the sums of $1/(1+|k|^2)$ and $1/(1+|k|^2)^2$ on the three-dimensional frequency grid of integer indices are respectively $O(L)$ and $O(1)$.

In particular the sum of the logarithmic decreases of $\operatorname{Tr}K_u$ over successive doublings is at least $3\log r-O_\beta(1)$. The Hilbert–Schmidt square in (68ao) is taken after averaging the mixed response in (68ap). In (65d) the conditional commutator covariance is squared before averaging, with a different history for each pair. In addition $I_e$ is odd under interchange of the two time directions, whereas the source of $W_t$ is even. Thus (68ao) gives a decrease under blocking for the action variations, leaving the estimate on $W_t$ open.

##### What the stiffness controls in (60)

Keep the spatial torus fixed. Let $G=K_r$ at time period $l=4r$, $G'=K_{2r}$ at time period $2l$ and $z=Z_{2l}/Z_l^2$. With the inverse zero on the kernel, the comparison between these two stiffness matrices gives
$$
 2\|G^{-1/2}G'G^{-1/2}\|_{\rm HS}^2
 \le x_*(1+x_*)\;.
$$
Indeed the skew operators $A_e=T^r J^{[e]}T^r/\sqrt{Z_l}$ have Gram matrix $G$. On real skew Hilbert–Schmidt operators put $\mathcal M A=T^{l/2} A T^{l/2}/Z_l$. In the identification with antisymmetric tensors its squared Hilbert–Schmidt norm is $(1-z)/2$ by the exchange trace in (57). Moreover $\langle A_e,\mathcal M A_f\rangle=zG'_{ef}$ by (68ap). Complete an orthonormal basis of the span of the $A_e$ to one of the whole skew space. If $E$ is the sum of squared matrix entries of $\mathcal M$ with at least one index outside that span, then
$$
 \frac{1-z}{2}=z^2\|G^{-1/2}G'G^{-1/2}\|_{\rm HS}^2+E\;.
$$
Dropping $E$ yields the lower bound.

For an upper bound use the original period $l$. In a real orthonormal transfer basis put
$$
 p_i=\lambda_i^l/Z_l,\qquad
 u_{ij}=(\langle\psi_i,J^{[e]}\psi_j\rangle)_e,\qquad
 d_{ij}=|u_{ij}|^2\;.
$$
For every $\eta>0$,
$$
 \frac{x_*}{1+x_*}
 \le\frac{\|K_r\|_{\rm HS}^2}{2\eta^2}
    +2\sum_{\substack{i<j\\d_{ij}<\eta}}p_i p_j\;.
 \tag{68at}
$$
Indeed the left side is $1-\sum_i p_i^2$. By skew symmetry (68ap) reads
$$
 K_r=2\sum_{i<j}\sqrt{p_i p_j}\,u_{ij}u_{ij}^{\top}\;.
$$
In the squared norm all cross terms are nonnegative. Keeping the diagonal gives the lower bound $4\sum_{i<j}p_ip_jd_{ij}^2$, proving (68at). With $\eta=L^{-1/2}$ the first term is $O_\beta(L^{-1})$. The threshold on the left for (60) is $1/49$.

The second term includes every pair with equal eigenvalues. Indeed (68aq) gives
$$
 \beta\lambda_i\lambda_j u_{ij}
 =(\lambda_j-\lambda_i)(\langle\psi_i,B_e\psi_j\rangle)_e\;.
$$
It also includes pairs in distinct sectors of any symmetry commuting with $T$ and all $J^{[e]}$, in a basis respecting the sectors. For instance multiplying the links crossing a fixed spatial coordinate plane by a central element leaves $s$ invariant and commutes with the link Laplacians and the convolution $K$. The sectors are the characters of these centre transformations after complexification, or their real isotypic components in a real basis.

The second term of (68at) with $\eta=L^{-1/2}$ can tend to one for a fixed realisation of the Wilson action as the bare coupling varies. For $\beta\ge1$ and $l\ge C\log(2+\beta)$ the bounds
$$
 \operatorname{Tr}K_1\ge c V,\qquad
 \operatorname{Tr}K_r\le CV/r^3,\qquad
 \|K_r\|_{\rm HS}^2\le CV/r^5
 \tag{68au}
$$
hold with constants independent of $\beta,L$. The same bounds hold for any fixed $\beta>0$ with coupling-dependent constants.

First, the thermal first inverse moment $\langle[O^*,U_O]\rangle_l$ is bounded for a single $O=J^{[e]}$ and for multiplication on one spatial plaquette by
$$
 b_\beta=\frac{-\Delta w}{\beta w}
 =-\Delta s_p-\beta|\nabla s_p|^2
$$
with derivatives in the plaquette group variable. To see this use the state $RQ^{l-1}R^*/\operatorname{Tr}Q^l$ as in the initial bound above. The moment is the expectation of $[\widetilde O^*,\widetilde O]$ with $\widetilde O=K^{-1/2}D^{-1}ODK^{1/2}$. Both $\widetilde O$ and its adjoint have bounded mean square. Indeed (68ak) is local and the terms after conjugation are bounded linear combinations, with smooth bounded coefficients, of words of degree at most two in $p_i$ and the scaled first derivatives of the incident plaquette traces, up to the errors estimated before (68am). Products of two derivatives of the traces are bounded in mean square by (68al), mixed products by the integration by parts there, and products of two $p_i$ by (68aj). The first moment is positive by its pair weights and has finite range by the commutator formula. Cauchy–Schwarz therefore extends the bound to sums with squared coefficient norm one.

For the crossing observable $b_\beta$ use $B_e/\beta$ in (68aq), so its commutator is $TJ^{[e]}T$. Both $D^{-1}C_e D/\beta$ and its adjoint have bounded mean square in the original thermal state. Expand the derivatives of $D$ as above. The required bounds for local scaled derivatives in this state follow by differentiating the two ends of $T^l$ on the diagonal as in (68ac). In each differentiated Wilson factor every scaled first derivative of its logarithm is bounded by $C\sqrt{\beta(1-s_p)}$, and higher scaled derivatives are bounded. All fixed moments are therefore bounded by the periodic plaquette tail in (68al), also on temporal faces. This controls the crossing commutator and the repeated-link error. For a spatial insertion in the Fourier upper bound of (68ab), the first inverse moment already suffices, since the ratio of the geometric-series weight to $(s^l-t^l)(s/t-t/s)$ is $st/|s-e^{ik}t|^2$. The same estimates apply with any axis as time since the shortest period is $l$. Substitution in the last two pair estimates of (68ao) proves the two final bounds in (68au).

For the initial trace let $s_e$ sum the four spatial plaquette traces incident to $e$. For $\beta\ge1$ the thermal mean of $|\nabla_e s_e|^2$ is at least $c/\beta$. Indeed the mean of $-\Delta_e s_e$ tends uniformly to $4\dim G$ at large $\beta$ by the plaquette tail. Integrate by parts against the Wilson density and use that the mean squared link score is at most $6\beta\dim G$. On bounded coupling intervals the same lower bound for $\beta\ge1$ follows by local Haar comparison. Now
$$
 [J^{[e]},s_e]=-2|\nabla_e s_e|^2,\qquad
 \langle(s_e-4)^2\rangle_l\le C/\beta^2\;.
$$
Cauchy–Schwarz gives $\langle(J^{[e]})^*J^{[e]}\rangle_l\ge c$. The part with eigenvalue ratio $q<\epsilon$ costs at most $C\epsilon$ by the first inverse moment, comparing $s^l(1+q^l)$ with $s^l(1-q^l)(q^{-1}-q)$ for $s>t$, $q=t/s$. On the remaining pairs the correlation at lag two used in (68ao) retains at least a fraction $\epsilon^2$. Thus $K_1(e,e)\ge c$ for each link. The same argument works at fixed $0<\beta<1$ by local Haar comparison and (68ac).

Take the [bare sequence](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L961) in (65.3), $j=\lfloor K/2\rfloor$, and $L$ dyadic in $[N_j/2,N_j]$. Then $\beta\asymp K$ while $L$ grows exponentially in $K$. By (65.2), period monotonicity and the [native pressure estimate](INFINITE_VOLUME.tex#L3475),
$$
 15\log(1+x_*)\ge D(L,B^2N_j)
 \ge 2^{-4}D(N_j,B^2N_j)\longrightarrow\infty\;.
 \tag{68av}
$$
Thus even with $\operatorname{Tr}K_r/\operatorname{Tr}K_1=O(L^{-3})$ and $\|K_r\|_{\rm HS}^2=O(L^{-2})$, the second term in (68at) tends to one. These boxes have vanishing physical side. At fixed coupling the coexistence example (72) gives the same two rates with $x_*>1/48$ at every allowed size. Hence at that coupling the second term is at least $1/49-O_{b_*}(L^{-1})$. The example uses a different realisation. Neither argument decides (60) for a fixed realisation at every sufficiently large fixed $\beta$.

##### An exchange current for nearly degenerate states

A bounded insertion odd under time reflection has an obstruction beyond (68aq). Let $B$ be such a real gauge-invariant insertion on $d$ time steps, with transfer $T_B$ and $\|B\|_\infty$ its supremum norm. For $q_i=\lambda_i/\lambda_0$,
$$
 \lambda_0^{-d}|\langle\psi_i,T_B\psi_j\rangle|
 \le\frac{\|B\|_\infty}{\sqrt2}
 \left(\sqrt{1-q_i^d}+\sqrt{1-q_j^d}\right)\;.
 \tag{68aw}
$$
Indeed in the stationary law of $P$ take $f_i=\psi_i/\psi_0$. The normalised matrix element is $\mathbb E[B f_i(X_0)f_j(X_d)]$. Antisymmetrise the endpoint product and subtract $f_i(X_0)f_j(X_0)$ in each order. Cauchy–Schwarz gives (68aw) since $\mathbb E|f_i(X_d)-f_i(X_0)|^2=2(1-q_i^d)$. Thus fixed time width and a uniform bound force this response to vanish when both eigenvalue ratios approach one.

Use the exchange of two copies on a single slice. Choose a real orthonormal basis $(F_a)$ of invariant spin networks for product Haar measure, taking real and imaginary parts and orthonormalising within conjugate pairs of label spaces. Include the constant and all winding sectors. On the pair of slices put
$$
 J_{ab}(x,x')=
 \frac{F_a(x)F_b(x')-F_b(x)F_a(x')}{\sqrt2},\qquad a<b\;.
$$
This is invariant under independent site gauges and odd under exchange. As skew kernels on one copy these currents satisfy
$$
 \sum_{a<b}|\langle\psi_i,J_{ab}\psi_j\rangle|^2=\tfrac12
 \qquad(i\ne j)
$$
by Parseval on the antisymmetric tensors. The identity holds in every real orthonormal basis of a degenerate eigenspace.

Use a cylinder of $m=l/2$ steps with the original spatial periods, free temporal ends and half the spatial action at each end. Its endpoint density is $T^m(x,y)/\int T^m$. With primes denoting an independent copy, take the ordinary moments
$$
 B_{ac}=\mathbb E[F_a(X)F_c(Y)],\qquad
 C_{ab,cd}=\mathbb E[J_{ab}(X,X')J_{cd}(Y,Y')]
          =B_{ac}B_{bd}-B_{ad}B_{bc}\;.
$$
Since $B/\|B\|_{\rm HS}$ represents $H=T^m/\sqrt{Z_l}$ and $C$ is the exterior square of $B$,
$$
 \frac{2\|C\|_{\rm HS}^2}{\|B\|_{\rm HS}^4}
 =\frac{x_*}{1+x_*}\;.
 \tag{68ax}
$$
Indeed in the transfer basis the left side is $2\sum_{i<j}p_i p_j$. Both copies evolve by the same transfer, so the antisymmetric space is preserved at every step.

For a finite family take $R$ as before (68ac). Keep on each link the representations occurring in $R^{\otimes j}$ for some $0\le j\le5k$. Write $P_k$ for the projection on these networks and $B_k,C_k$ for the corresponding submatrices. With $V=L^3$, put
$$
 \tau_k=\mathbb P\{\operatorname{Pois}(2\beta)>k\},\qquad
 \epsilon_k^2=150V\tau_k^2\;.
$$
For the moments of this finite family we have
$$
 \left|\frac{x_*}{1+x_*}-
        \frac{2\|C_k\|_{\rm HS}^2}{\|B_k\|_{\rm HS}^4}\right|
 \le 2\epsilon_k^2\;.
 \tag{68ay}
$$
For the proof take one link at one end. In the kernel of $H$ truncate only its four spatial factors of strength $b=\beta/2$ and its one temporal factor of strength $b=\beta$. Replace
$$
 e^{-b(1-s_p)}\quad\text{by}\quad
 e^{-2b}\sum_{j=0}^k\frac{b^j(1+s_p)^j}{j!}\;.
$$
Since $0\le b(1+s_p)\le2\beta$, the relative loss per factor is at most $\tau_k$. The resulting kernel has only retained labels on this link and differs pointwise from $H$ by at most $5\tau_k H$. The one-link projections commute with site gauges and each other. Bounding the complement of their product by the sum of their complements over both ends gives, for $H_k=P_k H P_k$,
$$
 \delta=1-\operatorname{Tr}H_k^2=\|H-H_k\|_{\rm HS}^2
 \le 6V(5\tau_k)^2=\epsilon_k^2\;.
$$
The moments themselves use the unmodified action. By eigenvalue monotonicity under compression,
$0\le\operatorname{Tr}H^4-\operatorname{Tr}H_k^4\le2\delta$.
Normalising $H_k$ increases its fourth trace by at most $1-(1-\delta)^2$, since the normalised fourth trace is at most one. This proves (68ay). In particular (60) follows if the measured ratio in (68ay) plus $2\epsilon_k^2$ is at most $1/49$. At fixed $\beta$, $k=\lceil A\log L/\log\log L\rceil$ with $A>3/2$ gives $\epsilon_k\le L^{3/2-A+o(1)}$.

For each $i\ne j$ we also have
$$
 2\sum_{a<b\ {\rm retained}}|\langle\psi_i,J_{ab}\psi_j\rangle|^2
 \ge 1-\tfrac12\epsilon_k^2(q_i^{-2}+q_j^{-2})\;.
$$
Indeed the left side is the Gram determinant of $P_k\psi_i,P_k\psi_j$. Its loss is at most the sum of the two squared projection errors. Apply the same one-link truncation to $T$ at the output end. By positivity of the kernel the operator norm of the error is at most $5\tau_k\lambda_0$. Apply to $\psi_i$, divide by $\lambda_i$ and sum the squared errors over $3V$ links.

The same measurements give one bounded current on the original periodic geometry. For two independent Wilson fields on the $l$-periodic box, denote the opposite slice pairs by $(x,x')$ and $(y,y')$. Set
$$
 u=H(x,y)H(x',y'),\qquad w=H(x,y')H(x',y),\qquad
 J=\frac{u-w}{u+w}\;.
$$
The numerator is the determinant comparing the two pairings. The joint density is $u^2$. Exchanging the copies at one end reverses $J$, so
$$
 \mathbb E J=\tfrac12\int (u^2-w^2)J
 =\tfrac12\int(u-w)^2=1-\operatorname{Tr}H^4=\frac{x_*}{1+x_*}\;,
 \tag{68az}
$$
with product Haar integration on the four slices. In particular the signal is nonzero also on the coexistence sequence of (72).

For a bounded approximation replace $H$ by the pointwise positive part of the kernel $\sum_{a,c\ {\rm retained}}(B_k)_{ac}F_a(x)F_c(y)$ and set the quotient to zero at a zero denominator. The resulting $J_k$ is bounded by one and satisfies
$$
 |\mathbb E J_k-\mathbb E J|\le8\epsilon_k\;.
$$
Indeed the common scale cancels so we can use the pointwise positive part of $H_k$. It has $L^2$ norm at most one and is within $\epsilon_k$ of $H$. The corresponding products $u_k,w_k$ are within $2\epsilon_k$ of $u,w$ in $L^2$. Use $(u+w)|J_k-J|\le2(|u-u_k|+|w-w_k|)$ and integrate against $u^2$ by Cauchy–Schwarz.

For a version using only adjacent slices, write $\mathbf x=(x,x')$, $\mathbf y=(y,y')$ and set
$$
 S_n^\pm(\mathbf x,\mathbf y)=
 \tfrac12\big(T^n(x,y)T^n(x',y')\pm T^n(x,y')T^n(x',y)\big),
 \qquad j_n=S_n^-/S_n^+\;.
$$
The independent site averages in $T$ make these functions invariant under separate site gauges on all four slices. The two kernels represent the two exchange sectors, so $S_n^\pm S_s^\pm=S_{n+s}^\pm$ by convolution. In particular $j_m=J$ in (68az). Each $j_n$ is bounded by one and odd under exchange at either end. Give the periodic sequence of slice pairs the positive density proportional to $\prod_{t=0}^{l-1}S_1^+(\mathbf x_t,\mathbf x_{t+1})$ against product Haar measure. Then
$$
 \mathbb E_+\prod_{t=0}^{l-1}j_1(\mathbf x_t,\mathbf x_{t+1})
 =\mathbb E_+ j_m(\mathbf x_0,\mathbf x_m)^2
 =\frac{\operatorname{Tr} S_l^-}{\operatorname{Tr} S_l^+}
 =\frac{x_*}{2+x_*}\;.
 \tag{68ba}
$$
Indeed multiplying by the currents replaces the symmetric kernels by the antisymmetric ones. The traces are $(Z_l^2\pm Z_{2l})/2$ by (57). The threshold for (60) is $1/97$. At each doubling one can integrate the intermediate pair before taking an absolute value, giving
$$
 j_{2n}(\mathbf x,\mathbf z)=
 \frac{\int S_n^+(\mathbf x,\mathbf y)S_n^+(\mathbf y,\mathbf z)
      j_n(\mathbf x,\mathbf y)j_n(\mathbf y,\mathbf z)\,d\mathbf y}
 {S_{2n}^+(\mathbf x,\mathbf z)}\;.
$$

Taking absolute values step by step loses the estimate at every fixed $\beta>0$. In fact for $L$ sufficiently large,
$$
 \mathbb E_+\prod_t|j_1(\mathbf x_t,\mathbf x_{t+1})|
 \ge 1-2l e^{-c_\beta L^3}\;.
 \tag{68bb}
$$
Expand each $S_1^+$ by a sign $\sigma_t$, positive for the direct pairing and negative for the crossed pairing, reinstating the temporal links of the chosen pairing. For any $|F|\le1$ that uses neither this sign nor its temporal links, integration at that interface gives $\mathbb E_+[\sigma_t F]=\mathbb E_+[j_1(\mathbf x_t,\mathbf x_{t+1})F]$.

Write $\mathbf x,\mathbf y$ for the pairs at this interface. Choose at least $cL^3$ spatial plaquette positions at mutual distance at least three. Let $g_p$ be the real part of the character of a nontrivial irreducible $\gamma$ on the plaquette holonomy, normalised to have unit Haar second moment. For each $p$ take
$$
 Y_p=\frac{(g_p(x)-g_p(x'))(g_p(y)-g_p(y'))}{H_p},
$$
where $H_p$ is the product of shifted Wilson factors meeting the four copies of the plaquette links except those crossing the chosen interface. It lies between $e^{-C\beta}$ and one. Fix all signs, temporal links and remaining spatial links. The $Y_p$ are independent and bounded by $C_\beta$. Removing $H_p$ leaves four independent link convolutions per copy, with temporal links acting by site gauges. In this product law each lower plaquette is Haar and its matched upper character has mean $(k_\gamma/k_{\mathbf1})^4$ times the lower one. The mean of the numerator is $2\sigma_t(k_\gamma/k_{\mathbf1})^4$. In the actual law the mean of $\sigma_tY_p$ is at least $2(k_\gamma/k_{\mathbf1})^4>0$, since the normalising product mean of $H_p$ is at most one. Hoeffding's inequality bounds the error probability of $F=\operatorname{sgn}\sum_pY_p$ by $e^{-c_\beta L^3}$, counting ties as errors. This $F$ uses only the allowed variables. Hence $\mathbb E_+(1-|j_1|)\le2e^{-c_\beta L^3}$, proving (68bb) by summation.

The family in (68ay) is fixed once the lattice, representation and cutoff are chosen. Even a fixed nontrivial cutoff allows exponentially many networks in the spatial volume. It remains to bound the signed product in (68ba) by $1/97$ on one box.

##### Separating winding flux from the vacuum sector

The [symmetry ratios of Della Morte and Giusti](https://arxiv.org/pdf/1012.2562#page=10) give a way of splitting the estimate in (68ba). Let $P$ average a finite group of symmetries of the spatial slice commuting with $T$, for instance spatial translations, centre twists and charge conjugation in $SU(3)$. Put $Z_P(n)=\operatorname{Tr}(PT^n)$ and $r_n=Z_P(n)/Z_n$. We take measure-preserving transformations of the link variables so the unique positive vacuum vector is invariant. With $l=L/2$ as in (60),
$$
 \log(1+x_*)=
 \log\frac{r_{2l}}{r_l^2}+\log\frac{Z_P(l)^2}{Z_P(2l)}\;.
 \tag{68bc}
$$
The second term is nonnegative by positivity. Both $r_n$ are averages of partition function ratios with a symmetry inserted at one time cut. For centre twists alone the average retains exactly zero electric flux, as in the [Fourier sum over twists](https://arxiv.org/pdf/hep-lat/0107018#page=2). Winding flux and its conjugate together can still contribute in this sector.

We can estimate the second term one link at a time, adapting the [replica interpolation of Rindlisbacher et al.](https://arxiv.org/pdf/2211.00425#page=6). Keep the crossing plaquettes at a time cut on the edges of a spatial spanning tree. Start all other crossing strengths at zero and restore them to $\beta$ in any order. During the step restoring $e$, let $T_e(u)$ denote the one-step transfer across this cut at strength $u$ on $e$ and put
$$
 H_e(u)=PT^{(l-1)/2}T_e(u)T^{(l-1)/2}P\;.
$$
For $j=1,2$ let $\langle s_e\rangle_{j,u}$ be the mean of the restored plaquette in $\operatorname{Tr}(H_e(u)^j)$. These are ordinary positive integrals. By cyclicity the symmetry average can be placed inside each interval of $l-1$ ordinary steps, independently each time. Then
$$
 \log\frac{Z_P(l)^2}{Z_P(2l)}
 =2\sum_{e\ {\rm off\ the\ tree}}\int_0^\beta
       (\langle s_e\rangle_{1,u}-\langle s_e\rangle_{2,u})\,du\;.
 \tag{68bd}
$$
Indeed at the start, integrating the temporal links from the leaves inwards gives a constant for each tree edge by Haar invariance. The transfer across the cut has rank one, so the initial log ratio vanishes. At each step differentiate $2\log\operatorname{Tr}H_e-\log\operatorname{Tr}(H_e^2)$ and use equality of the two insertions in the second trace. At the end $H_e(\beta)=PT^lP$. Since the tree has $L^3-1$ of the $3L^3$ links, there are $2L^3+1$ integrals, giving the entire log ratio when $P=I$.

In $SU(3)$ at Wilson coupling $5.7$, [Tables 1 and 2](https://arxiv.org/pdf/1012.2562#page=14) give $r_4=0.158(14)$ and $r_8=0.999(9)$ on $8^3$ for zero momentum, positive charge conjugation and zero electric flux. The central values give $r_8/r_4^2\simeq40.0$. Inserted in (68bc), this gives a lower estimate of $0.951$ for the signed mean in (68ba). These are Monte Carlo estimates on a smaller box than (60) allows.

##### A numerical check on the box size

Write $S=\sum_{i>0}e^{-lE_i}$ with $E_i=-\log q_i$ in lattice units. A sufficient and a necessary bound for (60) are respectively
$$
 S\le \sqrt{49/48}-1\simeq0.010363,\qquad
 S\le48-\sqrt{2303}\simeq0.010418\;.
$$
Indeed (58) gives sufficiency and shows that (60) requires $S\le1/48$. Since $\sum_{i>0}e^{-2lE_i}\le S^2$, we also need $2S/(1+S^2)\le x_*\le1/48$. For any partial sum $s\le1$ the signed mean in (68ba) is at least $s/(1+s+s^2)$, using $x_*\ge S$ if $S\ge1$.

The lightest fundamental winding flux tube of energy $E_f$ gives at least $d_f e^{-lE_f}$ in $S$, with $d_f=3$ for $SU(2)$ and $6$ for $SU(3)$. There are three spatial directions and the two orientations have distinct centre charges only in the latter case. The charge sectors are orthogonal and the energies agree by symmetry. Thus (60) requires $lE_f\ge5.66285$ in $SU(2)$ and $lE_f\ge6.35599$ in $SU(3)$.

The [numerical table](output/LATTICE_SPECTRUM.csv) uses the Wilson energies of Athenodorou and Teper, [Tables 1, 3 and 7–13](https://arxiv.org/pdf/2007.06422#page=34) and [Tables 12–13](https://arxiv.org/pdf/2106.00364#page=67). The couplings are the coefficients of the real normalised plaquette trace. The temporal extent of the spectroscopy calculation enters only in estimating the energies. We use $l=L/2$ for the trace. Blank masses are omitted. The two sensitivity columns shift all listed energies by one reported error in the same direction.

For $SU(3)$ at $5.80$ on $12^3$, the winding states and the lightest scalar at rest give $S_{\rm listed}=0.01187$. At $6.0625$ on $20^3$ they give $0.00698$. In the second case the six scalar momenta in the first shell would need energy at least $0.7464$ each to fit the remaining allowance. The continuum dispersion estimate $\sqrt{0.6365^2+(2\pi/20)^2}=0.7098$ would raise the partial sum to $0.01194$. The last estimate is a model calculation. The measured energies carry statistical and systematic errors, and small partial sums give no upper bound on the omitted states.

At fixed $SU(3)$ coupling $6.235$, the measured winding energies on $L=18,26,34$ give $6e^{-lE_f}=0.289,0.00512,0.0000208$, respectively. These three sizes illustrate the volume dependence at the same aspect ratio. They do not satisfy the divisibility requirement in (60).

##### Dependence on the revealed links

A weaker estimate allows arbitrary smooth equivariant vector fields $v$ on one spatial slice. In (68ap) replace the link variations by $v$ at both ends and denote the averaged mixed derivative by $\mathcal K_r(v,v)$. If the components $v_i$ are taken in the order of (65b) and each depends only on the history through $i$, then
$$
 0\le\mathcal K_r(v,v)
 \le\frac{3}{4r-3}\|\delta_x v\|_2^2
 \le\frac{C_{\beta,G}}{r}\sum_i
       \mathbb E\big(|v_i|^2+|\nabla_i v_i|^2\big)\;.
 \tag{68ar}
$$
Here $\delta_x$ is the divergence adjoint to the slice gradient in the full periodic law. The bounds through the middle expression hold without the order restriction.

Indeed use $I(v)=\sum_i\langle v_i,F_i^--F_i^+\rangle$ and $J_v=-2\partial_v-\operatorname{div}v$. Given the slice at zero and its opposite, the past and future force arrays are independent with the same conditional law. The conditional variance of $I(v)$ equals that of $\delta_x v$, and $I(v)$ has conditional mean zero. Thus $\mathbb E I(v)^2\le\|\delta_xv\|_2^2$. For $2\le j\le l-2$,
$$
 -\mathbb E[I(v)(0)I(v)(j)]
 =Z_l^{-1}\operatorname{Tr}(J_v^*T^j J_v T^{l-j})
 \ge \mathcal K_r(v,v)
$$
by pairing the two orders of the eigenvalues, with the minimum at $j=2r$. Expand the nonnegative variance of the sum of all time translates and use Cauchy–Schwarz at lags $\pm1$. This proves the first bound. In the divergence identity of (68s) the crossed derivative terms for distinct links vanish since $\nabla_jv_i=0$ for $j>i$. Bound the remaining diagonal derivatives by their squared norms and the Hessian by bounded incidence to get (68ar).

There is an extra term when the histories are fixed before differentiation. Let $p_{ij}$ be the density of histories $A_i,B_j$ in the two opposite slices with full joint density $p$, and put $S_i=\partial_{v_i(x)}\log p$, $S'_j=\partial_{v_j(y)}\log p$. Then
$$
 \sum_{i,j}\mathbb E\big[\partial_{v_i(x)}\partial_{v_j(y)}\log p_{ij}\big]
 =\mathcal K_r(v,v)+
 \sum_{i,j}\mathbb E\operatorname{Cov}(S_i,S'_j\mid A_i,B_j)\;.
$$
Indeed differentiate the marginal integral twice. The coefficients are fixed on each fibre and neither derivative acts on the opposite coefficient. The left side uses the mixed derivatives in (65b), since removing the densities of the two earlier histories adds no such derivative. The last sum is uncontrolled by (68ar). Even the averaged bound would still have to be strengthened to a second moment for (65d).

For the response in (65e.4) use the order of (65e.1) on $\Sigma_t$, $2\le t<m$. At each source $e$ include $A_e$ in $H_i^-,H_i$. Write $D_i$ for the centred inverse of the gradient in the newly revealed link, extended by zero on the orthogonal complement of its range. Split the response into the two arrays
$$
 (U_t)_{ei}=D_i\mathbb E[B_{e,t,i}\mid H_i],
 \qquad (V_t)_{ei}=D_i\operatorname{Cov}(h_{e,t},F_i\mid H_i)\;.
$$
Then, with squared norms summed over sources and revealed links,
$$
 \Delta h_t=U_t+V_t,\qquad
 \|U_t\|_2^2\le C_{\beta,G}(W_t-W_{t+1})\;.
 \tag{68as}
$$
Indeed differentiation of the conditional mean gives the sum of the mean derivative and the covariance with the score. Before applying $D_i$, the covariance term is exactly
$$
 \operatorname{Cov}(J_e,J_i\mid H_i)-
 \mathbb E[\operatorname{Cov}(J_e,J_i^{\rm full}\mid A_e,\Sigma_t)\mid H_i]
$$
by (65e.1) and (65e.4). The two commutators use different revealed sets.

To bound $U_t$, take square-integrable covariant coefficients $b_{ei}$ measurable given $H_i$, centred given $H_i^-$, and put $v_{ei}=D_i^* b_{ei}$. These are gradients in the new link satisfying the conditional weighted divergence equation with right hand side $b_{ei}$. The conditional Poincaré estimate in (65e.2) gives $\|v_{ei}\|_2\le C_{\beta,G}\|b_{ei}\|_2$. The one-link log density has Hessian bounded by $C_G(\beta+\beta^2)$ by differentiation under the integral, since only six plaquettes enter its score. The one-link Bochner identity therefore gives the same norm bound for $\nabla_i v_{ei}$. All operations respect site gauges by uniqueness of the centred solution. One may use smooth covariant coefficients first and pass by density.

As in (68ar), the crossed derivatives vanish in the squared norm of the full divergence $\delta_{\Sigma_t} v$. Thus
$$
 |\langle U_t,b\rangle|=|\langle h_t-h_{t+1},\delta_{\Sigma_t}v\rangle|
 \le C_{\beta,G}\sqrt{W_t-W_{t+1}}\,\|b\|_2\;.
$$
This proves (68as). Since $\|\Delta h_t\|_2^2=W_t$, failure of (60) implies
$$
 \sum_{t=2}^{m-1}\frac{\|\Delta h_t-V_t\|_2^2}{W_t}
 \le C_{\beta,G}\log L
$$
by summing $(W_t-W_{t+1})/W_t\le\log(W_t/W_{t+1})$ as in (65e.5). Hence the remaining conditional covariance must reproduce the response in mean square on most layers. To prove contraction by this bound it would suffice to exclude such reproduction by a fixed relative amount on a positive fraction of the layers.

### An obstruction to (69)

For the [unitary realisations allowed in the paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84), (69) is false in general, even with constants depending on the realisation. We give the four-dimensional argument, following the phase coexistence method of [van Enter and Shlosman, Theorem 2](https://arxiv.org/pdf/cond-mat/0306362#page=7).

Start with any faithful unitary representation $D$ of dimension $d$. For sufficiently large $n$ take the fixed representation with normalised trace
$$
 (D\oplus\overline D\oplus\mathbf1^{\oplus 2d})^{\otimes n},\qquad
 s_n(g)=\left(\frac{1+\operatorname{Re}\operatorname{tr}D(g)}2\right)^n\;.
$$
This representation is faithful because it contains $D$. With $A=(\dim G)\log n/2$, call a plaquette near if its holonomy lies within $n^{-1/2}\log n$ of one in a fixed bi-invariant metric, and far otherwise. The Haar volume of the near set is $\exp[-A+o(A)]$ and $|s_n|=o(1)$ off it, by the nondegenerate maximum of the base at one. In the ball of radius $n^{-1/2}/\log n$, of the same logarithmic volume, $s_n=1-o(1)$ even on products of four elements.

The same facts hold for the irreducible $n$-dimensional representation of $SU(2)$ with $n$ even. Here $s_n=\sin(n\theta)/(n\sin\theta)$ by summing the weights on $\operatorname{diag}(e^{i\theta},e^{-i\theta})$, $0\le\theta\le\pi$. The representation is faithful since the kernel is central and $-1$ acts by $-1$. Use $A=3\log n$, take both central balls of radius $(\log n)^2/n$ for the near set and the ball about one of radius $1/(n\log n)$ for the lower bound. These volume estimates follow from the dimension three and the trace estimates from the sine formula.

Work on a periodic cube of dyadic side $R$ with $N=R^4$ sites and $A/4\le b\le A$. Write $Z$ with weight $\exp(b\sum_p s_n(U(\partial p)))$. Jensen gives $Z\ge1$ since the Haar mean of $s_n$ is the proportion of invariant vectors. Fixing a spanning tree to one and putting the $3N+1$ remaining links in the smaller ball gives
$$
 N^{-1}\log Z\ge \max(0,6b-3A)-o(A)-O(A/N)\;.
 \tag{70}
$$
Repeat a pattern on the 24 square faces of a unit four-cube by reflections across the coordinate faces. Let $u$ be the fraction of near faces. Their density per site is $6u$ since each plaquette belongs to four cubes. We claim that for $0<u<1$ and sufficiently large $R$ the Haar probability of the repeated pattern is at most
$$
 \exp\big[-(3u+1/32)N(A-o(A))\big]\;.
 \tag{71}
$$
For $u=1$ use $3-3/R$ in place of $3u+1/32$.

Indeed the density of near plaquettes containing a given direction averages to $3u$ over the four directions. Each such density is the number of corresponding near faces of a cube divided by four. Choose a maximising direction as time and fix the time links to one except across one cut. Under product Haar the remaining links are independent Haar, since conditional on the time links this change only translates spatial Haar variables. Losing at most $3N/R$ plaquettes across the cut, the time constraints compare successive spatial links along disjoint chains. Each constraint costs the Haar volume of the near set by successive integration. This proves (71) if the maximum exceeds the average, since the excess is at least $1/8$.

If all four densities agree and the pattern is mixed, some near and far faces share an edge, by connectivity. Take as time the direction of the far face transverse to that edge. The near face is spatial. No selected time plaquette uses the shared edge, since the reflected pattern of a plaquette is constant along its two directions. Take the copies of this near face in the $N/16$ cubes with even base coordinates. They have disjoint links, and integrating their free edges costs another $N/16$ factors of the Haar volume. This proves (71).

Fix $\epsilon=1/100$. A cube is ordered if all faces are near with $s_n\ge1-\epsilon$, disordered if all are far, and bad otherwise. For a repeated mixed pattern the log weight per site is at most $6bu+o(A)$. Since $u(6b-3A)\le\max(0,6b-3A)$, (70)–(71) bound its probability by $e^{-cAN}$. For an all-near pattern with a specified face below $1-\epsilon$, at least $N/4$ plaquettes lose $b\epsilon$ each, giving the same bound. At $b=A/4$ it holds for the all-ordered pattern and at $b=A$ for the all-disordered pattern, directly by (70) and the all-near bound.

Consequently the probability of bad cubes at any $k$ prescribed positions is at most $\eta^k$, where $\eta\to0$ as $n\to\infty$, uniformly for large $R$. Indeed by the chessboard estimate a list of cube events costs at most the product of the $N$th roots of their repeated probabilities. To see this, label each cube in its reflected orientation and divide each indicator by the corresponding root, adding a positive constant to the indicators first and taking it to zero afterwards. Reflection Cauchy–Schwarz across opposite site planes follows by conditioning on the links in those planes. In a maximising list either half can therefore be reflected onto the other without decreasing the integral. Starting with one cube, double the rectangle of identical labels in each direction until the list is constant, when the integral is one. Summing over the finitely many bad patterns proves the bound. The same argument bounds a single ordered cube at $A/4$ and a single disordered cube at $A$ by $\eta$.

In a coordinate two-torus of cube centres mark the ordered cubes. Every edge between unlike marks has a bad endpoint since adjacent cubes share faces. The dual separating edges split into simple circuits. A specified circuit of length $k$ costs at most $2^k\eta^{k/4}$ by choosing the bad endpoints, each used at most four times. If two marks differ, a circuit winds around the torus or a contractible circuit surrounds one of the points. Thus the probability of different marks is at most
$$
 C\sum_{k\ge4} k^2(8\eta^{1/4})^k
 +CR^2\sum_{k\ge R}(8\eta^{1/4})^k\;,
$$
by counting starting edges and steps. This is uniformly small for large $n,R$.

Choose $b_R$ by continuity so that a cube is ordered with probability $1/2$. Let $F$ be the trace $s_n$ of a spatial plaquette of that cube. It differs from the mark by at most $\epsilon+o(1)$ outside a bad cube and by at most two everywhere. The two marks have covariance $1/4$ minus half their probability of disagreement. Replacing them by the traces costs at most $4(\epsilon+o(1)+2\eta)$ in covariance. Thus in a plane containing time, for large $n,R$,
$$
 \operatorname{Cov}_{b_R}(F,\tau_{R/2}F)\ge1/8\;.
 \tag{72}
$$
Fix $n$ and let $b_*$ be a limit point of $b_R$ as $R\to\infty$. If (60) held at $b_*$ at any allowed size, (63) would give a strict bound at twice that size, hence (60) there throughout a neighbourhood of $b_*$. Taking $r$ in (63) with $r\le R<2r$ would give $\sum_{i>0}q_i^R\to0$ uniformly there. By (57)–(58) with $2m=R$ this contradicts (72) along the subsequence with $b_R\to b_*$. Thus (67) applies and (69) fails for $B=A$.

The obstruction is to continuation through all intermediate couplings. It leaves open (60) at sufficiently large $b$ for each fixed realisation and (69) for the defining representation of $SU(2)$.

### A mass in the disordered phase at coexistence

For either family in (70), take $n$ sufficiently large and fix the coupling $b_*$ of (72). There are at least two distinct translation-invariant, reflection-positive Wilson states at $b_*$. In the disordered one, $\mu_0$, bounded local functions $F$ on a link set $S$ and $G$ supported at distance at least $r$ from $S$ satisfy
$$
 |\operatorname{Cov}_{\mu_0}(F,G)|
 \le C |S|\operatorname{osc}F\,\operatorname{osc}G\,e^{-cr}\;.
 \tag{72a}
$$
In particular this state has a simple vacuum and positive mass by the argument after (5). It is a limit with deterministic boundary fields.

#### Phase selection

Pass to a local limit $\mu$ of the tori along $b_R\to b_*$. The finite-region conditional Wilson integrals are continuous in the boundary fields and coupling for continuous test functions. Thus $\mu$ has the Wilson conditional laws at $b_*$. It inherits the lattice symmetries and the two reflection inequalities. The marks and bad-cube events have null discontinuity sets by local absolute continuity and the Haar-null thresholds. Hence the mark has mean $1/2$ and the simultaneous bad-cube bound $\eta^k$ persists.

On the graph of four-cube centres take the edges across which the mark changes. Join two such edges if they lie on a common elementary square. The probability of a change across all of $s$ specified edges is at most $2^s\eta^{s/8}$ since each requires a bad endpoint and at most eight use the same endpoint. There are at most $C^s$ connected edge sets of size $s$ through a fixed edge by traversing a spanning tree. Thus all components $\gamma$ are finite almost surely.

Each $\gamma$ by itself meets every elementary square in an even number of edges. Its indicator is therefore the gradient modulo two of a mark $m_\gamma$ vanishing outside its bounding box. Indeed count crossings along a path from outside the box, using square moves for path independence and connectivity of the exterior. The box has diameter at most $Cs$ for $s=|\gamma|$. At most $C^s$ possible boxes with their components contain a fixed point, since the first edge lies within $Cs$. The probability that any such box covers a given point tends to zero with $\eta$, and only finitely many cover it almost surely. Subtracting all $m_\gamma$ modulo two from the original mark gives a constant $\sigma$ on the lattice. Both values have probability at least $1/3$ for large $n$.

The event $\sigma=i$ is invariant under translations, coordinate reflections and gauge changes by uniqueness of the finitely supported $m_\gamma$. It is measurable up to null sets outside every finite region and in either half-space, by translating local approximations into that set. Thus $\mu_i=\mu(\,\cdot\mid\sigma=i)$ retains the Wilson conditional laws and reflection positivity. For the latter multiply the positive-half test function by the event indicator and approximate there in $L^2$. In $\mu_0$ every near plaquette belongs to a bad cube or a cube in a component box. Indeed any incident cube is bad or ordered, and a mark one requires some $m_\gamma=1$. In $\mu_1$ the probability of mark one tends to one with $n$, whereas in $\mu_0$ it tends to zero.

#### An exchange inequality

For any infinite-volume Wilson Gibbs state $\nu$ take two independent copies $U,V$. For a plaquette $p$ write
$$
 W_p(U,V)=\exp\big(b(s_p(U)+s_p(V))\big),\qquad
 m_p=\min_{J\subseteq\partial p} W_p(U^J,V^J)\;,
$$
where $J$ specifies the links exchanged between copies. Given the fields, activate plaquettes independently with probabilities $1-m_p/W_p$. Join the four links of each active plaquette. Let $\mathcal C(S)$ be the union of the resulting components meeting $S$. For $F$ supported on $S$ and $G$ on $D$,
$$
 |\operatorname{Cov}_\nu(F,G)|
 \le \tfrac12\operatorname{osc}F\,\operatorname{osc}G\,
 \mathbb P\big(\mathcal C(S)\cap D\ne\varnothing
                  \ \text{or}\ |\mathcal C(S)|=\infty\big)\;.
 \tag{72b}
$$
Indeed twice the covariance is the mean product of the two differences between copies. On each event $\mathcal C(S)=K$ with $K$ finite and disjoint from $D$, exchange the fields on $K$. Given the exterior fields, the joint density on $K$ and the incident activation variables has factors $m_p$ on inactive plaquettes, invariant under every exchange. Each active factor $W_p-m_p$ meeting $K$ has all its links exchanged. Product Haar and the event are preserved, while the product of differences changes sign.

#### Connectivity in the disordered phase

Enlarge the component boxes by two lattice steps and include a box of fixed size at every bad cube, in either copy. Assign size $s$ to the box of a component of $s$ edges and size one to a bad cube. These boxes cover every plaquette near in either copy. The joint probability of any specified list of distinct components and bad cubes of total size $k$ is at most $9(2\eta^{1/9})^k$. Indeed the components in each copy are edge-disjoint, and a bad vertex can account for at most eight edges and itself. Conditioning each copy on $\sigma=0$ costs at most three.

For each plaquette admitting a near mixed choice of links add the box of that plaquette with size one. For any specified $j$ distinct plaquettes the conditional probability of these events given the preceding components and bad cubes is at most $(14v)^{c_0j}$, where $v$ is the Haar volume of the near set. Choose at least $c_0j$ vertex-disjoint plaquettes by bounded incidence. Apply independent Haar site gauges to the first copy, which preserves all preceding events. Each of the 14 mixed choices has a vertex at which the copy changes. The site gauge there enters the product just once, giving Haar holonomy. These events for the chosen plaquettes use disjoint sets of independent gauges.

For all remaining active plaquettes add boxes of size one. When every choice is far the conditional activation probability is at most
$$
 1-\exp(-4b_*\sup_{\mathrm{far}}|s_n|)=o(1)\;.
$$
Indeed $b_*\le A$, and the supremum is at most $e^{-c\log^2 n}$ for the tensor powers and $C/\log^2 n$ for the irreducibles. Consequently a specified list of these boxes, including their types and defining components, has probability at most $9\alpha^k$ for total size $k$, with $\alpha\to0$ as $n\to\infty$.

An active connection from one link to distance $r$ gives a chain of distinct boxes of total size $k\ge c r$ with consecutive boxes intersecting. At most $C^s$ boxes of size $s$ with their defining data contain a given site. A box of size $s$ offers at most $C s^4$ sites for the next intersection. Multiplying these counts and summing over compositions of $k$ gives at most $C_1^k$ chains from the link. Summing $9(C_1\alpha)^k$ proves the exponential bound, also excluding infinite components. This gives (72a). Since $\eta,v\le n^{-c}$, the decay exponent can be taken at least $c\log n$ for the tensor powers and $c\log\log n$ for the irreducibles.

For real $F$ let $\gamma_\Lambda^\omega F$ be the Wilson expectation at $b_*$ inside a box with exterior $\omega$. By the conditional law and (72a) tested against the sign of $\gamma_\Lambda^\omega F-\mu_0F$,
$$
 \mathbb E_{\mu_0}|\gamma_\Lambda^\omega F-\mu_0F|
 \le C|S|\operatorname{osc}F\, e^{-c\,\operatorname{dist}(S,\Lambda^c)}\;.
$$
Only the exterior links in plaquettes meeting the box enter the sign. Summability along increasing concentric cubes and a countable dense family of continuous local test functions give convergence for almost every single exterior sampled from $\mu_0$.

#### The ordered phase

The same argument in $\mu_1$ covers the *inactive* plaquettes. Use the component boxes and bad cubes as before. Outside these boxes both original traces are at least $1-\epsilon$. If all mixed choices are far, exchanging one link gives $m_p/W_p\le e^{-b_*}$ for large $n$. Thus the chain estimate applies to inactive plaquettes even if we join them at a single vertex.

In a coordinate plane the probability that a fixed plaquette belongs to an infinite edge-connected active component tends to one with $n$. Indeed the plaquette itself is inactive with probability $o(1)$. A finite active component has a surrounding chain of inactive plaquettes meeting at vertices, obtained by following its exterior boundary. If the maximal distance of that chain from the starting plaquette is $r$, it has diameter at least $r$ and there are $O(r+1)$ choices for a farthest plaquette. The bound above summed over $r$ is $o(1)$. Hence (72b) cannot give decay in this phase.

The same limitation holds as $b\to\infty$ with a fixed faithful realisation in limits of periodic dyadic cubes. Use $1-s_p\le b^{-1/2}$ for the near set. A specified far face repeated by reflections costs at least $\sqrt b N/4$ in the exponent relative to the maximum. Putting every link within $b^{-1/2}$ of one costs only $O(N\log b)$ in the log partition function. Thus simultaneous far faces on $k$ distinct cubes have probability at most $e^{-c k\sqrt b}$ by the chessboard estimate. Cover them by single cubes. Mixed choices with $1-s_p\le4b^{-1/2}$ have vanishing Haar volume as before. Elsewhere the two original defects sum to at most $2b^{-1/2}$ and a single exchange gives $m_p/W_p\le e^{-2\sqrt b}$. This again gives percolation of the active plaquettes.

#### Exchange on gauge orbits

There is an exact version of (72b) on gauge orbits, even if the frames are chosen jointly to align the two fields. We give two constructions. Fix the faithful realisation of $G$ and take any local limit of periodic dyadic cubes at fixed $b=g_0^{-2}$. In both constructions there is almost surely an infinite cluster for all sufficiently large $b$.

Partition the sites into cubes of a fixed sufficiently large dyadic side. In each copy set a spanning tree in each cube to one. Given the tree links, fixing them to one translates the remaining Haar variables independently. Choose in each cube a tuple of remaining internal links, no two on the same plaquette, with common centraliser $Z=Z(G)$ almost surely. Indeed take separated squares with three links of each in the tree and use the fourth links. They are based loop holonomies in these coordinates, and the spanning argument before (72j) applies.

Choose the frames of each pair of tuples jointly. Take measurable representatives $A,B$ of their separate orbits under simultaneous conjugation, sorted by a fixed Borel order, and replace $B$ by $zBz^{-1}$ with $z$ minimising
$$
 \sum_j\|A_j-zB_jz^{-1}\|^2\;.
$$
Use the normalised Hilbert–Schmidt norm. The minimiser can be chosen measurably by nested closed covers as before (72l), comparing minima over the closed sets. Restore the original order, so exchanging the two classes exchanges the outputs. Equality of the classes is a null event. This fixes both frames modulo $Z$. Treat the pair of tuples as one exchange variable with its joint image law. This law is invariant under interchange. Conditional on the original tuples the frame changes only translate the other Haar variables, which therefore remain independent of the pairs.

Finally choose a tree of cubes with one crossing link per tree bond. In each copy put those links into a fixed section of $G/Z$ by successive central gauges constant on each cube. They have independent quotient Haar laws lifted by the section. Conditional on their previous values the other crossing links remain independent Haar. The residual common central gauge acts trivially. The resulting pair of representatives $X,Y$ is uniquely determined by the pair of orbits almost surely. Taking the orbits of these representatives inverts the construction. The reference measure $\lambda$ is a product over exchange variables and is symmetric in each pair. The construction also works with a single spanning tree and one pair of tuples.

Use the minimum in (72b) on $X,Y$, ignoring tree links set to one and exchanging a tuple as a unit. No plaquette uses two entries of a tuple, so every single-link choice on a plaquette is still available. Join the variables used by each active plaquette. For flags $\xi_p\in\{0,1\}$ the joint density relative to $\lambda$ and counting measure is
$$
 Z_{\rm box}^{-2}\prod_{\xi_p=0}m_p(X,Y)
                  \prod_{\xi_p=1}(W_p(X,Y)-m_p(X,Y))\;.
$$
Here $Z_{\rm box}$ uses the trace weights of (72b). Exchanging a component preserves the sections and the reference measure. It preserves $m_p$ by the minimum over all choices and $W_p$ on active plaquettes by exchanging either all their variable links or none. Summing the flags gives the original doubled orbit law, so the induced random exchange is reversible. An arbitrary partial swap without flags need not preserve this law. For gauge-invariant observables take their supports in the representative links, grouping the tuple entries together. The sign argument in (72b) then applies.

For the infinite lattice choose trees stabilising on each fixed finite path to the root, by extending finite subtrees on growing boxes. The representatives on a fixed finite set then use only finitely many original links. The finite-volume identities for exchanges of a given finite component pass to the limit even for measurable sections. Indeed finite link marginals have uniformly bounded densities at fixed $b$ by bounded incidence, so continuous functions approximate bounded measurable ones in the required integrals. Thus (72b) holds in the limit as well.

##### Two probability bounds

Use the normalised Hilbert–Schmidt distance, so $1-s_p=\|U(\partial p)-1\|^2/2$. Take the infinite-volume limit at fixed $b$ before sending $b$ to infinity. For $k$ distinct plaquettes and $b\delta^2$ large, the probability that all their distances from one exceed $\delta$ is at most
$$
 (C e^{-c b\delta^2})^k\;.
 \tag{72b.1}
$$
Indeed, for side $N$ let $Z^-(b)$ use the weights $e^{-b(1-s_p)}$. With $d=\dim G$,
$$
 Z^-(b)\ge(c b^{-d/2})^{3N^4+1},\qquad
 Z^-(b/2)\le(C b^{-d/2})^{3(N-1)N^3}\;.
$$
For the lower bound fix a spanning tree and restrict the other links to a ball of radius $b^{-1/2}$. For the upper bound keep the time plaquettes off one cut and integrate the chains as in (71). Thus $N^{-4}\log(Z^-(b/2)/Z^-(b))$ stays bounded as $N\to\infty$ at fixed $b\ge1$, with a bound independent of $b$. Reflecting a face event throughout the torus forces at least $N^4/4$ such defects. Use half the exponent for their cost and apply the chessboard estimate after (71), keeping at least a fixed fraction of the prescribed faces in distinct cubes.

If both original distances are at most $\delta$ and a link $e$ of $p$ has $\|X_e-Y_e\|>4\delta$, exchanging its variable produces a distance at least $3\delta$ by unitarity. Consequently
$$
 \mathbb P(\xi_p=0\mid X,Y)\le e^{-3b\delta^2}\;.
 \tag{72b.2}
$$

##### Local frames

The percolation argument uses only the relative frame $a_x$ modulo $Z$. Suppose this is a function of the two fields on links internal to the cube of radius $R$ about $x$ in the maximum norm, equivariant under site gauges $g,h$ on these cubes in the sense that
$$
 a_x(gU,hV)=g_x a_x(U,V)h_x^{-1}\quad\bmod Z\;.
$$
Thus the quotient distance between $X_{xy}$ and $Y_{xy}$ is that between $U_{xy}$ and $a_x V_{xy}a_y^{-1}$ modulo $Z$. In the cube construction take $a_x$ to be the inverse of the first frame times the second. The central gauges do not affect it modulo $Z$. We need (72b.2), conditional independence of the flags, and that adjacent active plaquettes sharing a variable link are joined. We allow any integer $1\le R\le b^{1/16}$.

In a coordinate plane open a dual bond across $e$ if both adjoining plaquettes are active and the two representatives on $e$ differ by more than $4\delta$ in the quotient distance $\operatorname{dist}_{G/Z}(u,v)=\min_{z\in Z}\|u-zv\|$. An open path therefore runs in one exchange cluster, since no link fixed to one can have this discrepancy. Take $\delta^2=A\log(b)/b$ with $A$ large. Call a primal bond closed when the dual bond is not open. Tile the plane by squares of side $R$ and call a square bad if a closed path runs from it to distance $4R$ from the square. We show that any $k$ specified squares are bad with probability at most $\eta_b^k$, where $\eta_b\to0$.

Enclose each square in a four-dimensional cube of radius $10R$. First take disjoint such cubes separated by at least three links. By (72b.1) the chance of a plaquette distance exceeding $\delta$ in either copy costs at most $CR^4 e^{-cb\delta^2}$ per prescribed cube. By (72b.2) an inactive plaquette with a link differing by more than $4\delta$ and both distances at most $\delta$ costs at most the same after summing over positions. Otherwise, erase loops from the path and stop at its first exit. All along this path of length at most $CR^2$ the link representatives agree modulo $Z$ to within $4\delta$.

For the estimate alone use auxiliary tree gauges in the enclosing cube, taking directions in a fixed order from a corner. Every internal link of either field is within $CR\delta$ of one. Indeed moving a step into its place in the coordinate path uses at most $CR$ elementary squares. In these gauges let $U_\gamma,V_\gamma$ be the products along the closed-bond path from $x$ to $y$. Both differ from one by at most $CR^3\delta$. Multiplying the single-link comparisons gives
$$
 \operatorname{dist}_{G/Z}(a_x,a_y)
 \le \operatorname{dist}_{G/Z}(U_\gamma,a_x V_\gamma a_y^{-1})+CR^3\delta
 \le C'R^3\delta\;.
$$

Conjugate the links of the first field internal to the radius-$R$ cube at $x$ by a common $z\in G$. This preserves the coordinate tree and multiplies $a_x$ by $z$ on the left while leaving $a_y$ unchanged. The change agrees with a constant site gauge on the first neighbourhood and does not meet the second. The Haar fraction of rotations satisfying the last inequality is at most $C(R^3\delta)^d$. On each orbit meeting the small-defect event, the Wilson weight at $z$ divided by its Haar average is at most $C(1+bR^5\delta^2)^{d/2}$. Indeed the unweighted Haar law is invariant under the conjugation, conditional on the original tree links. At most $CR^3$ plaquettes straddle the boundary. All their links stay within $CR\delta$ of one throughout the orbit. The first two derivatives of each conjugated link are $O(R\delta)$, so the squared-distance formula bounds the log-weight Hessian by $CbR^5\delta^2$. Integrate around a maximum as in (72i).

There are at most $CR^4$ pairs of endpoints in the plane. The resulting bound per cube is
$$
 CR^4(R^3\delta)^d(1+bR^5\delta^2)^{d/2}
 \le CR^4\left(\frac{R^{11/2}\log b}{\sqrt b}\right)^d=o(1)\;,
$$
since $R\le b^{1/16}$ and $d\ge3$. The rotation bounds multiply in separated cubes by independent Haar averaging, since the affected plaquettes are disjoint. Of any prescribed separated bad squares, at least a third have one common cause among the three just bounded. For general lists first retain a fixed fraction with separated enclosing cubes. Summing the choices costs at most a constant to the power $k$, proving the claim.

If all dual clusters were finite, the outer boundary of the union of the clusters meeting a large square would contain a surrounding closed primal circuit. A circuit of diameter much larger than $R$ meets a set of bad squares connected by sides or corners. There are at most $C k^2 C_1^k$ connected sets of $k$ squares capable of surrounding the origin, by traversing a spanning tree. The probability of arbitrarily large such sets is zero for large $b$. Thus the orbit exchange percolates almost surely.

##### A single tree

Now take all time lines in one tree, joining them by a spatial tree at time zero. Choose the pair of tuples there. On finite tori omit a distant time cut. This gauge sends every flat field on a simply connected box to the identity.

Consider a spatial plane at integer time $t>0$. Each spatial link there is a separate variable. Its representative is the original link multiplied at its ends by the time transports from zero and by frames determined at time zero. Given the other links the $t$ links of one time transport are independent, and the density $f$ of their product satisfies
$$
 \|f\|_\infty\le C(1+b/t)^{d/2}\;.
$$
Indeed for successive links $U_j$ put $P_j=U_1\cdots U_j$, $P_0=1$. To change $P_t$ to $e^{sX}P_t$ for $|X|=1$, send $U_j$ to $P_{j-1}^{-1}e^{sX/t}P_{j-1}U_j$ using the original prefixes. This triangular map preserves product Haar and has the stated effect by telescoping. The second derivative in $s$ of the log weight is at least $-6b/t$ by the one-link Hessian bound. Integrating on the product fibre preserves this lower bound on the log Hessian of $f$ since the extra term is a variance. Integration on a ball of radius $(1+b/t)^{-1/2}$ about a maximum proves the estimate.

Set $h=\min(t,b)$ and $\delta=h^{1/4}/\sqrt b$. For a given spatial link, fixing all but the time transport at its starting point in the first copy therefore bounds the probability of agreement within $4\delta$ by $C h^{-d/4}$. These bounds multiply for starting points at mutual distance at least three. For any list of $k$ plaquettes take the same oriented side of each and retain a fixed fraction with separated starting points. As above, by (72b.1)–(72b.2) and the agreement bound, the probability that all are inactive is at most $\eta_h^k$ with $\eta_h\to0$. Every active pair sharing a spatial link is joined. The planar circuit argument for the ordered phase gives percolation as soon as both $t$ and $b$ exceed a fixed constant. The probability that a specified plaquette in that plane belongs to an infinite component tends to one as $\min(t,b)\to\infty$.

#### Exchanging whole cubes

Partition the sites into cubes of dyadic side $R$. Plaquettes meeting one or four cubes will follow a single cube exactly. For those meeting two cubes we minimise the largest total squared change of the holonomies on each common face over the possible exchanges. In the same periodic limits the clusters percolate almost surely for all $R\ge R_0$ and $b\ge b_0$. In fact for any finite set $K$ of cubes, with $\partial K$ the bonds from $K$ to its complement,
$$
 \mathbb P(K\text{ is a union of clusters})
 \le \exp(-cR^3|\partial K|)\;.
 \tag{72b.3}
$$

Along each axis group consecutive sites straddling a cube boundary into pairs and leave the others single. The products of these pairs and singletons partition the lattice. In each product of dimension at least two assign all its edges to the cube containing its lower vertex. This keeps the four links of every plaquette meeting four cubes together. On each common face the crossing links so assigned are precisely those on the rim.

Reserve $cR^3$ tangential elementary squares on each face at mutual distance at least three and at least three steps from the rim, in matching positions on both sides. Omit their edges from the internal spanning trees. Each omitted edge has a three-edge detour one step into the cube. Join the trees by one crossing link on the rim per bond of a spanning tree of cubes. Set this tree to one and fix the remaining conjugation separately in each copy by a tuple near the centre of a fixed cube, as in the orbit construction.

Orient a face from the lower cube to the upper in the positive coordinate direction. For a tangential edge $e=xy$ write $u_e,v_e$ for the internal links below and above, and $w_x$ for the crossing link at $x$. The plaquette based below is
$$
 P_e=u_e D_e^{-1},\qquad D_e=w_xv_ew_y^{-1}\;.
$$
Group the $v_e$ and the rim $w_x$ by their owning cubes. Let $s$ choose one of the two tuples of links from each owner and $\bar s$ the complementary choice. Write $v_e(s),w_x(s)$ for the chosen entries. For every $s$ set $L_x(s)=w_x(s)$ on the rim. Choose the remaining $L_x(s)\in G$ jointly to minimise
$$
 \max_{s,t}\big(d(s,t)+d(\bar s,\bar t)\big),\qquad
 d(s,t)=\sum_{e=xy}\|B_e(s)-B_e(t)\|^2,\qquad
 B_e(s)=L_x(s)v_e(s)L_y(s)^{-1}\;.
 \tag{72b.4}
$$
Order the two tuples of each owner before making the measurable choice as above, identifying equal tuples. Thus the family depends only on the unordered pairs.

For each copy with choices $s$ store $r_x=w_xL_x(s)^{-1}$ off the rim in the lower cube and put $r_x=1$ on the rim. Given the interiors and rim links this translates independent Haar variables under the reference law. The change is invertible since $w_x=r_xL_x(s)$. Hence the reference law on the pair of orbits remains a product over cubes, symmetric under exchange in each cube.

Compare each plaquette with the copy supplying its lower cube. When the choices change from $s$ to $t$, the same $u_e,r_x,r_y$ occur on both sides and $D_e$ changes from $r_x B_e(s)r_y^{-1}$ to $r_x B_e(t)r_y^{-1}$. By unitarity the squared changes sum to $d(s,t)$ in that copy. Every pair $s,t$ occurs among assignments and exchanges of the cubes. With the rim allocation fixed, (72b.4) therefore minimises the worst total squared change in both copies over these choices of crossing links.

Group the doubled weights of the two-cube plaquettes on each face into one factor $W$. Take its minimum $m$ over exchanges of the two incident cubes and the rim owners. Independently given the fields, activate each face with probability $1-m/W$ and join all these cubes on activation. They form a nearest-neighbour connected set since the rim owners are the lower cube and its translates by sums of distinct negative tangential unit vectors. Simultaneous exchange of these cubes preserves $W$, and the one-cube and four-cube factors are invariant under every exchange. Thus the factors $m$ and $W-m$ give the reversible exchange of (72b) on the doubled orbit law. For (72b) include in each support all cubes needed to recover its representative links.

##### Proof of (72b.3)

Work first on a dyadic torus large enough for (72b.1) at the given $b$. Let $\mu$ be the doubled law in these coordinates and $\nu$ its image under exchange on $K$. The unnormalised field marginal on the event in (72b.3) is invariant under that exchange, hence dominated by both laws. Its mass is at most their Hellinger affinity $\int\sqrt{d\mu\,d\nu}$.

Take a fixed fraction of the faces of $\partial K$ with disjoint incident cubes by bounded incidence. They give $M\ge cR^3|\partial K|$ reserved squares on their upper sides.

For such a square $q$ put $h_i(q)=\|v^i(\partial q)-1\|$. For some fixed $a>0$, except on a set of $\mu$-probability at most $e^{-cM}$, at least $M/2$ squares satisfy
$$
 |h_1(q)-h_2(q)|>4a/\sqrt b\;.
 \tag{72b.5}
$$
Indeed (72b.1) bounds the probability that $h_1>L/\sqrt b$ on at least $M/4$ squares by $2^M(Ce^{-cL^2})^{M/4}$. For the other failures of (72b.5) work before gauge fixing. Condition on the second copy and all but one link per square in the first. These links are conditionally independent with densities at most $Cb^{d/2}$, by integrating within $b^{-1/2}$ of a maximum using the log Hessian bound $-6b$. Inside $h_1\le L/\sqrt b$ a radial interval of length $8a/\sqrt b$ has Haar volume at most $C_L a b^{-d/2}$ by exponential coordinates. Thus $M/4$ such failures cost at most $2^M(C_L a)^{M/4}$. Choose $L$ large, then $a$ small and $b_0$ large.

Let $s$ be the original choices in the first copy and $t$ the choices after exchange on $K$ in the copy receiving its lower cube. On a face of $\partial K$ the upper fields in $s,t$ come from opposite copies. The products of $B_e(s),B_e(t)$ around $q$ are conjugate to the respective upper holonomies. Thus (72b.5) and the triangle inequality give an edge with
$$
 \|D_e-D'_e\|=\|B_e(s)-B_e(t)\|>a/\sqrt b,\qquad
 D'_e=r_x B_e(t)r_y^{-1}\;,
$$
where $D_e,r_x,r_y$ refer to the first copy.

Select one such edge per square satisfying (72b.5) using only the upper fields and rim links. Condition on all coordinates except the corresponding $u_e$ in the first copy. None of these links enters any $L_x$ since it lies away from the rim on a lower face. Thus the selection is fixed by the conditioning. No two selected links occur in a common plaquette. Under each law their conditional densities therefore multiply. With the real Hilbert–Schmidt product the densities at one selected link $u$ are
$$
 f(u)\propto e^{b(A(u)+\langle u,D_e\rangle)},\qquad
 g(u)\propto e^{b(A(u)+\langle u,D'_e\rangle)}\;.
$$
The other five plaquettes are internal, giving the same $A$ even when the lower cube is the one exchanged, by relabelling the copies.

Put $Q=\{u\, | \,\max(\|u-D_e\|,\|u-D'_e\|)\le\delta\}$ for a small fixed $\delta$. For some $\epsilon>0$ independent of the conditioning,
$$
 \int (1+\epsilon\mathbf1_Q)\sqrt{fg}\,du\le1\;.
 \tag{72b.6}
$$
If $Q$ is nonempty take $X$ in the direction of $\log(D'_eD_e^{-1})$ with $\|X\|=1$. For $u\in Q$ and $|t|\le b^{-1/2}$,
$$
 \langle Xe^{tX}u,D'_e-D_e\rangle\ge\tfrac{1}{2}\|D'_e-D_e\|\;,
$$
since the normalised difference is within $C\delta$ of $XD_e$ by Taylor expansion and $b^{-1/2}\le\delta$. Choose $t=\pm b^{-1/2}$ with nonnegative initial directional derivative of $\log f$ towards $u'=e^{tX}u$. The Hessian bound gives $f(u')\ge e^{-3}f(u)$, while $\log(f/g)$ changes by at least $a/2$ in absolute value. Hence
$$
 \sqrt{fg}(u)\le C_a\big((\sqrt f-\sqrt g)^2(u)+(\sqrt f-\sqrt g)^2(u')\big)\;.
$$
Indeed if $|\log(f/g)(u)|\ge a/4$ the first term suffices. Otherwise $\sqrt{fg}(u)\le e^{a/8}f(u)$ and the second term suffices. The map $u\mapsto u'$ uses two Haar translations, so its image density is at most two. Integrate on $Q$ and use $\int(\sqrt f-\sqrt g)^2=2-2\int\sqrt{fg}$ to obtain (72b.6).

On configurations with at least $M/4$ selected links in their sets $Q$, multiplication of (72b.6) bounds the affinity by $(1+\epsilon)^{-M/4}$, since the exterior affinity is at most one. Otherwise either fewer than $M/2$ squares satisfy (72b.5), or at least $M/8$ crossing plaquettes have distance above $\delta$ under one of the two assignments. The latter events have probability at most $2^{4M}(Ce^{-cb\delta^2})^{M/8}$ under the corresponding law by (72b.1). Indeed the switched field under $\nu$ has law $\mu$, and we sum over all $4M$ candidate edges before selection. Cauchy–Schwarz bounds each contribution to the affinity by the square root of its probability. Taking the periodic limit as above gives (72b.3).

On a single face $F$ the same disjoint squares give a lower bound $cR^3/b$ on the minimum in (72b.4) except with probability $e^{-cR^3}$, by choosing $s,t$ with opposite upper fields. For fixed $F$ its expectation is at most $C_F/b$. Indeed take $L_x(s)=1$ off the rim. Each link in the tree gauge is conjugate to a holonomy around a fixed finite path closed along the tree. Filling that path by elementary squares and using (72b.1) gives mean squared distance at most $C_F/b$ by Cauchy–Schwarz. The bound follows by summing over the links of both copies. Here the tree paths stabilise before $b$ tends to infinity.

If the cluster of a given cube is finite, fill its finite complementary components to obtain a connected $K$ with connected complement. No cluster crosses its boundary since the cubes joined at each active face form a nearest-neighbour connected set. Such boundaries of size $n$ enclosing the cube number at most $C^n$. Indeed the bonds form a connected set under adjacency on elementary squares. Each component meets every square evenly, hence is a gradient modulo two by path integration. Its potential is constant on $K$ and on the complement so any nonempty component is the entire boundary. A coordinate ray from the cube first meets it within $n$ steps since each intervening slice contributes a boundary bond. From this bond a spanning tree traversal has length at most $2n$ and boundedly many choices at each step. Summing (72b.3) bounds the probability of a finite cluster by $Ce^{-cR^3}$. If all clusters were finite, filling the union of those meeting growing boxes would give such boundaries of unbounded size, almost surely excluded by the same sum.

The estimate (72b.3) requires of the flags only invariance under exchange on $K$ when $K$ is a union of clusters. It applies to any choice of the $L_x(s)$ from the same unordered pairs, independently of the minimisation in (72b.4).

#### Conditional resampling

[OpenAI, Lemma 2.2 and Proposition 2.1](https://github.com/openai/math/tree/main/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026) apply to the flags in (72b) on a finite graph given the fields. In their resampling argument the flags off an exposed cluster retain their product law. Here each inactive boundary plaquette weights the remaining fields by $m_p$, coupling the two sides. Even the sign in the first column of Lemma 2.2 can reverse after resampling a single link pair.

Take $b>0$ and $SU(2)$ in the defining representation on a finite torus and condition on the unordered pairs at all links except $x$. Denote the two fields there by $X,X'\in S^3$. Take the six parallel links opposite $x$ in its incident plaquettes, with the same orientation as $x$. At two of them, $y,z$, prescribe the pairs
$$
 c\pm a e_1,\qquad -c\pm a e_2,\qquad c=\sqrt{1-a^2}\;,
$$
where $e_1,e_2$ are orthogonal imaginary unit quaternions. At the other four take equal copies, two $+1$ and two $-1$, and set both copies elsewhere to one. Only the plaquettes $xy,xz$ can be active, since all others contain at most one unequal pair.

Write $D_i=\langle X-X',e_i\rangle$ and $\lambda=ba$. Since the normalised real trace of $XY^{-1}$ is the Euclidean inner product, the density relative to two Haar laws and uniform choices of the signs $\sigma,\tau$ at $y,z$ in the first copy is proportional to
$$
 \exp\big(\lambda(\sigma D_1+\tau D_2)\big)\;.
$$
Summing over the signs leaves the two flags independent given $X,X'$ with probabilities $\tanh(\lambda|D_i|)$, since the inactive weights use the smaller exponential. Under the conditional law just specified,
$$
 \lim_{a\downarrow0}
 \frac{\operatorname{Cov}(\xi_{xy},\xi_{xz})}{(ba)^2}
 =\frac{1}{\pi}-\left(\frac{256}{45\pi^2}\right)^2<0\;.
$$
Indeed the limit is the covariance of $|D_1|,|D_2|$ under product Haar by bounded convergence. There $X-X'=RN$ with $N$ uniform on $S^3$ independent of $R$. Integrating with angle density $2\sin^2 t/\pi$ and $R=2\sin(t/2)$ gives $\mathbb ER=64/(15\pi)$ and $\mathbb ER^2=2$. The first two coordinates of $N$ are uniform on the unit disc, so $\mathbb E|N_1|=4/(3\pi)$ and $\mathbb E|N_1N_2|=1/(2\pi)$.

Thus the events that $x$ connects to $y$ and to $z$ have negative covariance. For the list $x,y$ and increasing function $\mathbf1_{\{z\in C(x)\}}$ this covariance is the second entry of the column difference in (2.2). The joint connection comparison also fails with source $y$, intermediate set $\{x\}$ and target $\{z\}$, since $y$ reaches $z$ precisely when both flags are active. For every $b>0$ the strict inequalities persist on an open set of exterior pairs of positive probability, since the conditional integrals are continuous after summing over the assignments. This rules out a comparison uniform in the revealed pairs.

##### Resampling between separating sets

There is an upper bound in which the two assignments enter with opposite signs. Take two independent copies of a finite Wilson field, possibly after fixing a common history of links. Let $Z_0,\ldots,Z_n$ be fields on disjoint sets of free links, each intermediate set separating the earlier from the later ones in the plaquette graph of the free links. Integrating the remaining fields gives a Markov chain by the Wilson factorisation. At each set order the two values $z_i,z'_i$ measurably and put $\sigma_i=1$ if $z_i$ is in the first copy and $-1$ otherwise. For the transition density $k_i$ from $i-1$ to $i$ set
$$
 A_i=k_i(z_{i-1},z_i)k_i(z'_{i-1},z'_i),\qquad
 B_i=k_i(z_{i-1},z'_i)k_i(z'_{i-1},z_i),\qquad
 t_i=\frac{A_i-B_i}{A_i+B_i}\;.
$$
Given the unordered pairs, the products $\sigma_{i-1}\sigma_i$ are independent with means $t_i$. Indeed their weights are $A_i,B_i$ and the initial sign is uniform. With $\Delta F=F(z_0)-F(z'_0)$ and similarly at $n$, we obtain
$$
 2\operatorname{Cov}(F(Z_0),G(Z_n))
 =\mathbb E\left[\Delta F\,\Delta G\prod_i t_i\right]\;.
 \tag{72b.7}
$$
Let $\theta$ be the conditional mean of $\prod_i t_i$ given just the unordered endpoint pairs. For the joint endpoint density $h$, put
$$
 A=h(u,v)h(u',v'),\qquad B=h(u,v')h(u',v),\qquad
 \mathcal S(h)=\mathbb E\theta^2
 =\frac{1}{2}\int\frac{(A-B)^2}{A+B}\,du\,du'\,dv\,dv'\;.
$$
Indeed $\theta=\mathbb E[\sigma_0\sigma_n\mid\text{endpoint pairs}]=(A-B)/(A+B)$ in the chosen order. Thus $\mathcal S(h)$ is the expected product obtained by sampling the intermediate pairs twice independently given the endpoint pairs and evaluating $\prod_i t_i$ each time. By Cauchy–Schwarz,
$$
 4|\operatorname{Cov}(F,G)|^2
 \le \mathbb E|\Delta F\,\Delta G|^2\,\mathcal S(h),\qquad
 \mathcal S(h)\le\mathbb E\prod_i t_i^2\;.
 \tag{72b.8}
$$
The difference in the second inequality is the mean conditional variance of the product given the endpoint pairs.

For $U,V$ in (65a) let $h_{ef}$ be the joint density of the next two links given their two histories as in (65b). In (72b.7) we can take as intermediate sets the pairs of spatial slices at times $\pm j$ for $1\le j<L/4$. Averaging over the Wilson histories gives
$$
 \frac{x_*}{1+x_*}\le 64\sum_{e,f}\mathbb E \mathcal S(h_{ef})\;.
 \tag{72b.9}
$$
Here $2\operatorname{arctanh}\theta$ is the rectangular difference of $\log h_{ef}$, hence the double integral of (65b) along paths joining the two values at each end. The square $\theta^2$ therefore keeps the cancellations in that integral and is bounded by one.

To prove (72b.9), write $\delta(p,q)=\tfrac{1}{2}\int(p-q)^2/(p+q)$ for densities on a common space. Projection onto $u,v$ gives $\delta(h,h_1h_2)\le \mathcal S(h)$ by Cauchy–Schwarz, with $h_i$ the marginals. For any ordered list with positive densities $p,q$ and successive conditional densities $p_i,q_i$,
$$
 \delta(p,q)\le4\sum_i\mathbb E_p\delta(p_i,q_i)\;.
$$
Indeed under $p$ let $r$ be the likelihood ratio of $q$ to $p$ on the past and $s=q_i/p_i$. For $\phi(r)=(1-r)^2/(1+r)$,
$$
 \phi(rs)-\phi(r)-r(s-1)\phi'(r)
 =\frac{4r^2(s-1)^2}{(1+r)^2(1+rs)}
 \le4\phi(s)\;.
$$
The linear term has conditional mean zero, so the assertion follows by summation.

Apply the bound to the joint law $p$ of $U,V$ and the product $q$ of its marginals, revealing $V$ first, then the links of $U$. At $e$ the averaged term compares the joint law of $U_e,V$ given the first history with the product of its conditional marginals. Reveal $U_e$ first in this comparison, then the links of $V$. This gives $\delta(p,q)\le16\sum_{e,f}\mathbb E \mathcal S(h_{ef})$. Finally the transfer kernel in (65a) has pointwise square $p$, so $1/(1+x_*)\ge(\int\sqrt{pq})^4$. Use $1-\int\sqrt{pq}\le\delta(p,q)$ to conclude. A right side in (72b.9) at most $1/49$ suffices for (60).

It suffices to resample the middle fields given the history at one end. Write $m=L/4$, $r=\lfloor m/2\rfloor$ and let $M$ consist of the spatial links at times $r,m+r$. Given the links $H_e$ preceding $e$ at time zero, sample $M,M'$ independently from their conditional law. With $p_e(z)$ the density of $U_e$ given $H_e$ and $M=z$, put
$$
 d_e(z,z')=1-\left(\int\sqrt{p_e(z)p_e(z')}\,du\right)^4,\qquad
 w_e=\mathbb E\,d_e(M,M')^2\;.
$$
Gauge changes on either middle slice leave $p_e$ unchanged by a change of variables. A gauge change of the common history translates both densities in the same way, preserving $d_e$. In particular the first link at a new vertex has Haar law and contributes zero. With $w_f$ defined similarly at time $m$,
$$
 \mathbb E\mathcal S(h_{ef})\le16\sqrt{w_e w_f},\qquad
 \frac{x_*}{1+x_*}\le\min\left(16\sum_e\mathbb E d_e(M,M'),\,
 1024\left(\sum_e\sqrt{w_e}\right)^2\right)\;.
 \tag{72b.10}
$$

Indeed first sample $M,M'$ independently given both histories. Given the middle fields the two sides are independent and the law of $U_e$ uses only $H_e$ on its side. Apply (72b.8) with $M$ as the single intermediate set. The conditional second moment of the first factor $t_1$ given $M,M'$ and the histories is at most $d_e(M,M')$. In fact for $a=p_e(M)$, $a'=p_e(M')$, $P=a\otimes a'$ and $Q=a'\otimes a$ it is
$$
 \delta(P,Q)=1-\int\frac{2PQ}{P+Q}\le1-\left(\int\sqrt{PQ}\right)^2=d_e(M,M')\;.
$$
This uses Cauchy–Schwarz. The two squared factors are conditionally independent, giving the bound $\mathbb E[d_e d_f]$ with both histories used in the sampling.

Now $2d_e$ is the squared Hilbert distance between the unit vectors $(\sqrt{p_e})^{\otimes4}$. Insert a third middle field sampled independently given $H_e$ alone. The triangle inequality and $(a+b)^4\le8(a^4+b^4)$ bound the expectation of $d_e^2$ with both histories by $16w_e$, since each of the first two fields, paired with the third, has the required law after averaging the second history. Apply Cauchy–Schwarz to $\mathbb E[d_e d_f]$ and use the same argument at $f$. Translation by $m$ preserves the pair of middle slices and identifies the two sums in (72b.9). This gives the quadratic bound.

For the linear bound use the Markov chain $U,M,V$. Applying the conditional law of $V$ given $M$ to both the joint law of $U,M$ and the product of its marginals decreases $\delta$ by Cauchy–Schwarz. Hence we can bound $\delta(p,q)$ in the proof of (72b.9) by revealing $M$ first and then the links of $U$. At $e$ the conditional comparison is bounded by $\mathcal S(h_{e,M})$ for the density of $U_e,M$ given $H_e$. The calculation with $P,Q$ bounds this by $\mathbb E[d_e(M,M')\mid H_e]$. The chain bound costs four and the transfer estimate costs another four.

Consequently either $\sum_e\mathbb E d_e\le1/784$ or $\sum_e\sqrt{w_e}\le1/224$ at one size suffices for (60). Establishing either bound at arbitrarily weak coupling remains open.

#### A finite-box criterion for the ordered phase

On a dyadic torus $X$ of time length $l$ let $P_1$ indicate that a majority of translates of a fixed spatial plaquette along a coordinate line in slice zero are near, breaking ties in favour of zero. Put $P_0=1-P_1$, with both indicators acting by multiplication, and define
$$
 K_i=P_i T^l P_i/Z_X,\qquad
 \mathcal R(H)=(\operatorname{Tr}H)^2-\operatorname{Tr}H^2,\qquad
 d(X)=\mathcal R(K_0)+\mathcal R(K_1)\;.
$$
For the two families at coexistence there is an absolute $\delta_0>0$ such that a sufficient condition for a simple vacuum and positive mass in $\mu_1$ is
$$
 \mathcal R(K_1)<\delta_0
 \tag{72c}
$$
at $b_*$ on one box $(L/2;L,L,L)$ with $L$ dyadic and sufficiently large. The criterion allows the second transfer eigenvalue to approach the first.

First let the periods lie in $[r/2,2r]$ and $A/4\le b\le A$. Up to an event of probability $\epsilon_r=e^{-ar}$, all the line indicators, in every orientation and slice, agree with the majority mark of the four-cubes, with ties again assigned zero. Indeed (70)–(71) and the bad-cube estimate apply unchanged with the shortest side in the errors. The constant $a>0$ can be chosen independent of $b$ in this interval. The probability of a component of size at least $r/20$ is at most $Cr^4\sum_{s\ge r/20}(C\eta^{1/8})^s$. Each smaller component lifts into a box of diameter less than half the shortest side, so the construction of $m_\gamma$ applies by periodising its lift. After subtraction the mark is constant. On any line only the boxes of these components and bad cubes can spoil agreement with that constant. A box of size $s$ covers at most $Cs$ points of the line, including the incident plaquettes. At most $Cr C_1^s$ choices meet it. Thus the probability of covering a quarter of the line is at most
$$
 e^{-c r}\prod_{s\ge1}(1+(2e\eta^{1/9})^s)^{\lceil Cr C_1^s\rceil}
 \le e^{-c r/2}\;,
$$
for large $n$, by weighting each list by the exponential of its total size. Sum over the polynomially many lines, taking $a$ sufficiently small. This bounds both the mark and plaquette majorities since outside the listed boxes an ordered cube has only near faces and a disordered one only far faces. Along the subsequence of (72) the majority mark therefore converges jointly with local observables to $\sigma$. Indeed one recovers the constant from the mark at the origin and the boxes there, with a uniformly vanishing error on truncating their sizes. Conditioning on the same label on two opposite time faces thus selects $\mu_i$ for insertions deep in either half. At fixed face links the interior has exactly the Wilson conditional law.

Also $\mathcal R(K_0)\le\epsilon_r$, decreasing $a$ if necessary. In $(\operatorname{Tr}K_0)^2$ join the two time circles at zero, keeping the divisor $Z_X^2$. This gives $\operatorname{Tr}K_0^2$, with both slice indicators unchanged. In link coordinates only the final time plaquettes change, by exchanging the spatial links at zero in their weights. Expand each doubled weight as $m_p+(W_p-m_p)$ as in (72b), with the same $m_p$ for either joining. For each activation pattern in which no component from the spatial links at zero reaches the opposite slice, exchange the links of these components with midpoints strictly between times $l/2$ and $l$. In the joined integral each affected active plaquette now has either all or none of its links exchanged relative to the original one. The two contributions therefore agree since the inactive factors are invariant. The remaining contribution to the unjoined integral is at most $\epsilon_r$ by the chain bound at distance $l/2$, summed over starting links. Indeed on the agreement event both indicators force the disordered mark, and the same lists of boxes apply on the torus without conditioning. Positivity of the joined remainder gives the assertion.

Write $2_tX$ for time doubling. For boxes and doublings in the stated range put $Z_i(X)$ equal to the partition function restricted to majority mark $i$ of the four-cubes. By agreement on $X$ and $2_tX$,
$$
 Z_i(X)^2-Z_i(2_tX)=Z_X^2\big(\mathcal R(K_i)+O(\epsilon_r)\big),\qquad
 \frac{Z_{2_t X}}{Z_X^2}\ge\frac12-d(X)\;.
 \tag{72d}
$$
Indeed the two traces use one slice and two opposite slices respectively. For the inequality use $Z_{2_t X}/Z_X^2\ge\sum_i\operatorname{Tr}K_i^2$ and $\sum_i\operatorname{Tr}K_i=1$. The two diagonal blocks of $T^{2l}/Z_X^2$ are $K_i^2+E_i$ with $E_i\ge0$ and $\sum_i\operatorname{Tr}E_i\le\epsilon_r$ by disagreement on opposite slices. Since $\mathcal R(H^2)\le \mathcal R(H)^2/2$ for $H\ge0$ by the unordered-pair calculation following (61), for $d(X)\le1/4$ we get
$$
 d(2_tX)\le 8d(X)^2+32\epsilon_r\;.
$$
Here adding $E_i$ costs at most $2\operatorname{Tr}E_i$ before normalising, since the total trace is at most one.

For a transverse doubling use
$$
 X=(r/2;r,b_2,b_3),\quad Y=2_tX,\quad
 X'=(r/2;2r,b_2,b_3),\quad Y'=2_tX'\;.
$$
By (72d) in the transverse direction, $Z_i(X')\le Z_i(X)^2+O(\epsilon_r Z_X^2)$. Thus $Z_i(X')\le Z_i(Y)+O((d(X)+\epsilon_r)Z_X^2)$. On $Y$ the two directions are interchangeable, so $Z_i(Y')=Z_i(Y)^2+O((d(Y)+\epsilon_r)Z_Y^2)$. For small $d(X),\epsilon_r$ we have $Z_{X'}^2\ge Z_{Y'}\ge Z_X^4/64$ by (72d) and $Z_{X'},Z_Y\le Z_X^2$ by transfer positivity. Squaring the upper bounds for $Z_i(X')$, subtracting $Z_i(Y')$ and summing in (72d) gives $d(X')\le C(d(X)+\epsilon_r)$.

Apply the three transverse doublings before doubling time. For $d_r=d(r/2;r,r,r)$ this gives $d_{2r}\le C(d_r^2+e^{-ar})$ whenever $d_r$ is sufficiently small. Choose $\delta_0$ so $2\delta_0$ is in this range and $4C\delta_0<1$. Then (72c) gives $d_L\le2\delta_0$ by continuity uniformly near $b_*$ in $[A/4,A]$ for large $L$. Induction gives $d_r\le2\delta_0 e^{-c(r/L-1)}$ for $r=2^jL$, taking $c>0$ small and $L$ large. In particular this holds at $b_R$ up to $r=R$ along the chosen subsequence.

On the half-length box $X=(R/2;R,R,R)$ the two $\operatorname{Tr}K_i^2$ are bounded below since they equal the probabilities of their two slice indicators on the cube times $Z_{2_tX}/Z_X^2$, with both factors bounded below by agreement and (72d). Each $K_i$ therefore differs from its largest eigenvalue times a rank-one projection by $O(e^{-c'R})$ in trace norm, since $\mathcal R(K_i)$ bounds twice the product of that eigenvalue and the remaining trace. The off-diagonal blocks of $T^{R/2}/Z_X$ have squared Hilbert–Schmidt norms summing to at most $\epsilon_R$. Thus its first two eigenvalues are bounded below, the third is exponentially small and the first two eigenvectors span a space approaching the span of the nonnegative leading unit vectors $u_i$ of $K_i$. Indeed projecting a leading eigenvector orthogonally to that span costs at most the norm error divided by its eigenvalue.

Put $Q=T/\lambda_0$. Its second eigenvalue tends to one since its $R/2$ power is bounded below. The third is at most a fixed $q<1$ since its $R/2$ power is exponentially small. For fixed $w$, $Q^{R-w}$ differs in trace norm by $o(1)$ from the sum of the projections onto $u_i$ weighted by the squared leading eigenvalues of $K_i$ divided by their maximum square. This follows by squaring the half-length approximation and using $\sum_{j\ge2}q_j^{R-w}\le q^{R/2-w}\operatorname{Tr}Q^{R/2}=o(1)$. A bounded insertion $F$ over $w$ steps has normalised kernel bounded by $\|F\|_\infty Q^w$, so its matrix elements between different $u_i$ vanish in the limit since $Q^w u_i-u_i\to0$.

Condition on $P_1$ just before the first insertion, which selects $\mu_1$ by agreement. Replacing the complementary transfer as above leaves the expectation in $u_1$ after normalisation. For two insertions separated by $k$ empty steps at fixed $k$ the first two modes of $Q^k$ give the two projections onto $u_0,u_1$ up to $o(1)$. The $u_0$ term vanishes by the preceding matrix element bound and the $u_1$ term gives the product of expectations. The remaining spectral contribution is bounded by $\|F\|_\infty\|G\|_\infty q^k$. This proves the assertion by (6).

There is a sufficient criterion using only the probability $p(X,b)=Z_0(X)/Z_X$. For the half-length box $X=(L/2;L,L,L)$ at $b_*$ it suffices that
$$
 p(X,b_*)>\frac12-\frac{\delta_0}{4}\;.
 \tag{72e}
$$
Indeed for a doubling in any direction, (72d) and $\mathcal R(K_0)\le\epsilon_r$ give
$$
 p(2_t X,b)\ge f(p(X,b))-C\epsilon_r,\qquad
 f(p)=\frac{p^2}{p^2+(1-p)^2}\;.
$$
On every large dyadic cube $Y$ of side $r$ we must have $p(Y,b_*)\le1/2+O(\epsilon_r)$. Otherwise an excess larger than $4C\epsilon_r$ persists by continuity at $b_R$ along the subsequence, with at least half that excess. Double the periods one at a time, always starting with a shortest one. Up to $p=3/4$, $f(p)-1/2$ is at least $8/5$ times the positive excess. Thus the excess grows until $p\ge3/4$ and stays above that threshold for all remaining doublings. This contradicts $p((R;R,R,R),b_R)\le2/3$ for large $R$ by agreement and the limit law of $\sigma$. With $Y=2_t X$ we get $Z_1(Y)\ge Z_0(Y)-O(\epsilon_L Z_Y)$. By (72d),
$$
 \mathcal R(K_1)\le (1-p(X,b_*))^2-p(X,b_*)^2+O(\epsilon_L)\;,
$$
which proves the claim.

#### The disordered contribution at the coexistence coupling

Let $P$ be the infinite-volume pressure at $b_*$ and $N$ the number of sites of a dyadic torus $X$ with periods in $[L/2,2L]$, where $L$ is dyadic. Then
$$
 p(X,b_*)=\frac{e^{NP}}{Z_X}+O(e^{-cL})\;.
 \tag{72f}
$$
The error here is absolute. We prove $\log Z_0(X)\ge NP-O(e^{-cL})$ without a condition on $p=p(X,b_*)$. We prove the reverse bound when $p\ge e^{-\tau L}$ for a sufficiently small fixed $\tau>0$. Otherwise both sides of (72f) are exponentially small.

Partition links by their starting sites into cubes of side $m_0=L/1024$. Let $B$ be one block, $E$ any finite set of other links and $J$ a finite set disjoint from both at distance at least $m_0-2$ from $B$. Use $\nu=\mu_0$ on the lattice or the torus law conditioned on majority mark zero when $p\ge e^{-\tau L}$. Writing subscripts for restrictions and conditioning on the indicated links, we claim
$$
 \mathbb E_\nu\|\nu_{B\mid E,J}-\nu_{B\mid E}\|_{\rm TV}\le Ce^{-cL}\;.
 \tag{72g}
$$
On the torus we may replace the conditioning on the majority by conditioning on a disordered line indicator at distance at least $3m_0$ from $B$. The resulting law $\nu'$ and $\nu$ differ in total variation by $O(\epsilon_L/p)$ by agreement. This changes the left side by at most four times that distance, since it is the distance between $\nu_{B,E,J}$ and $\nu_{B\mid E}\nu_{E,J}$. For the product use the triangle inequality and $\mathbb E_\nu\|\nu_{B\mid E}-\nu'_{B\mid E}\|_{\rm TV}\le2\|\nu_{B,E}-\nu'_{B,E}\|_{\rm TV}$.

Draw the fields on $E$ once and two copies independently given these fields. Apply the exchange in (72b) on the remaining links, joining only the free links in an active plaquette. If the components from $B$ stay within distance $m_0-3$, the exchange preserves the conditioning and interchanges the two copies on $B$ while fixing $J$. Thus the conditional distance in (72g) is bounded by the probability of leaving this neighbourhood given $E$. Indeed the first copy on $B,J$ has the joint law and the second on $B$ paired with the first on $J$ has the product law.

For the averaged probability, each copy has marginal $\mu_0$ or $\nu'$ respectively. Cauchy–Schwarz gives the previous bound on any list of components and bad cubes with the exponent halved and a factor $C/p$ on the torus. There we discard the failure of agreement at cost $O(\epsilon_L/p)$. Enlarge the component and bad-cube boxes to cover also the plaquettes sharing a link with a near plaquette. To bound mixed choices outside these boxes, choose one free link per plaquette, ignoring plaquettes with none. In one copy, given the other links and the other copy, its density on the event that all six incident plaquettes are far is at most
$$
 \frac{\exp(12 b_*\sup_{\rm far}|s_n|)}{1-6v}\le 2
$$
relative to Haar. This follows by restricting the normalising integral to that event, of Haar probability at least $1-6v$. Stop the exploration at distance $m_0-2$ from $B$, so none of the links used lies on the distant line. Thus for any mixed choice, integrating the chosen link in the copy used costs at most $2v$ for a near product with all incident plaquettes far. On a fixed fraction of any prescribed list we can choose disjoint link neighbourhoods by bounded incidence, giving $(28v)^{c_0j}$ for $j$ prescribed plaquettes. Combine this bound and the component bound by taking their geometric mean. Conditional activation on the remaining plaquettes is unchanged. The chain count after (72b) now gives $C m_0^4 e^{-c m_0}/p$ on the torus and the same bound without $1/p$ on the lattice. Taking $\tau$ small proves (72g).

Give the blocks 16 colours by the parities of their four indices. In a fixed colour order sample the blocks of each colour independently given the preceding colours. For each block use the conditional density $k_B$ from the reference law given only earlier blocks at index distance at most one in the maximum norm. For the finite reference take this density under the distant line conditioning above. These kernels have $|\log k_B|\le C m_0^4$ by the Wilson density bound. Use the lattice reference to generate on $X$ and the finite reference to generate on arbitrarily large periodic multiples of $X$, repeating the kernels periodically.

In either direction the generated law on a block and its neighbours differs from the reference by $O(e^{-cL})$ in total variation. Indeed enlarge the target by one block in each direction per colour going backwards. It spans at most 35 blocks per axis and fits without identifications in both geometries. Going forwards, appending the same kernels contracts the previous error. Under the reference, append blocks of the next colour one at a time. All earlier neighbours are present, and all other previous blocks, including those of the same colour, are at distance at least $m_0-2$. Thus each replacement costs $O(e^{-cL})$ by (72g) and the line comparison. Only a bounded number of blocks is used.

For a density $f$ on links write $H=-\int f\log f$ relative to product Haar. The entropy of the generated law is the sum of its expectations of $-\log k_B$. The analogous sum of reference expectations bounds the reference entropy from above by nonnegativity of relative entropy. On the infinite lattice take large boxes of blocks, using Haar for boundary blocks with missing neighbours in the comparison density. The boundary error per site tends to zero. The lattice reference has limiting $(H+b_*\mathbb E S)/\mathrm{volume}$ equal to $P$, since dropping the boundary plaquettes changes the log density and log partition function by at most a constant times the boundary area. Existence of the pressure follows by the same estimate on tiling boxes. For the finite reference $H+b_*\mathbb E S=\log Z_0(X)$.

The log kernels and plaquette terms are local on the compared neighbourhoods. Thus the generated entropy plus mean log weight per site is at least the reference value up to $O(e^{-cL})$. On large multiples of $X$ the Gibbs variational inequality gives $\log Z_0(X)\le NP+O(e^{-c'L})$. In the reverse direction the probability of majority mark zero under the generated law is $1-O(e^{-cL})$. Indeed under $\mu_0$ a segment of $m_0$ cube centres has a majority of ordered marks with probability $O(e^{-c m_0})$ by the line count before (72d). Apply the local comparison and sum over segments partitioning the torus. Conditioning the generated density on the disordered event changes $H+b_*\mathbb E S$ by $O(N e^{-cL})$ since its log density and the action are $O(N)$. The variational inequality on that event gives the lower bound, proving (72f).

For $X_L=(L/2;L,L,L)$ there are consequently two alternatives for
$$
 u_L=\log Z_{X_L}-|X_L|P-\log 2\;.
$$
Either $u_L=O(e^{-cL})$ or $u_L\ge c_0>0$ for all sufficiently large dyadic $L$. In the first case (72e) holds. Indeed if (72c) never holds at large sizes, (72e) and (72f) give the second alternative. If (72c) holds, every doubling from a large cube to the next, increasing a shortest side first, satisfies
$$
 p(2_t X,b)=f(p(X,b))+O(e^{-cr})\;,
$$
uniformly near $b_*$ in the coupling interval of (70), where $r$ is the shorter side. This follows from (72d) since each intermediate box is the time doubling of a box in the transverse induction, choosing a shortest direction as time. Apply the amplification argument after (72e) also to $1-p$, using $1-f(p)=f(1-p)$ and the lower bound $1/3$ for the limiting disordered probability at $b_R$. Thus on the cube of side $L$ at $b_*$ the probability is $1/2+O(e^{-cL})$. The same holds on $X_L$ by the doubling formula there, since $|f(p)-1/2|\ge|p-1/2|$. Now (72f) gives the first alternative. It remains to rule out the strictly positive excess.

#### A bound using only the links on the faces

The entropy comparison gives an upper bound for the ordered contribution without a volume factor. On $X_L$ let $\Gamma$ be the links lying in the faces of the grid of side $m_0$. Let $H_1$ require a near majority on each length-$m_0$ segment of a spatial plaquette line in time slice zero, dividing the line at grid points. Translate plaquettes in directions $1,2$ along direction $3$, keeping coordinates $1,2$ in the interior of their grid intervals. Each segment then uses links with starting points in a single block. The line count before (72d), with $m_0$ in place of a full period, gives
$$
 \mathbb P(H_1)=1-p(X_L,b_*)+O(e^{-cL})\;.
$$
Let $\nu^+$ be the torus law given $H_1$. Generate any law $\rho$ on $\Gamma$ supported on $H_1$ by the 16 colours above, using only the links of $\Gamma$ in each block. Write $k_B$ for its sampling kernels, $A_B$ for all earlier face links in a total order refining the colour order and $N_B$ for the links in neighbouring blocks of strictly earlier colours. With $D$ denoting relative entropy,
$$
 \log Z_X(H_1)-NP\le D(\rho\|\nu^+_\Gamma)
 =\sum_B\mathbb E_\rho D\big(k_B(\,\cdot\mid N_B)\,\big\|\,
                    \nu^+_{B\cap\Gamma\mid A_B}\big)\;.
 \tag{72h}
$$
Here $X=X_L$ and $Z_X(H_1)$ is the restricted partition function. Indeed fill the open grid cells independently with their Wilson conditional laws given the faces. Every plaquette lies in a closed cell, so the relative entropy of the filled law with respect to $\nu^+$ is exactly the face relative entropy. Its entropy plus mean log weight is therefore $\log Z_X(H_1)-D(\rho\|\nu^+_\Gamma)$. Repeating the kernels on large periodic multiples leaves this quantity per site unchanged. Each log kernel, log conditional cell density and plaquette weight depends on a neighbourhood whose preceding sampling steps fit inside one period. Thus the variational inequality gives (72h), with the equality by the chain rule. It suffices to consider finite relative entropy since $\nu^+_\Gamma$ has bounded log density on its support at fixed $L$.

In the last colour all summands can be set to zero. The starting sites of links in a closed cell lie in blocks with indices differing by at most one in every coordinate. Distinct such blocks have distinct colours. Thus each cell involves at most one last-colour block, all the others there are its neighbours and the restrictions defining $H_1$ are separate by block. Use the exact conditional kernels there. By the lower bound for $Z_0$,
$$
 p(X_L,b_*)\ge\frac{1}{1+\exp D(\rho\|\nu^+_\Gamma)}-O(e^{-cL})\;.
$$
Thus a sum below $\delta_0/2$ suffices in (72e). Bounding the dependence on the earlier links outside $N_B$ in the other colours remains open.

#### Long Wilson loops on the faces

We can start the construction in (72h) with independent Haar links on a finer grid. Subdivide the grid at dyadic spacing $s\ge6$ dividing $m_0$ and let $W$ consist of its one-dimensional edges lying in $\Gamma$, including all their unit links. Place the line in $H_1$ with coordinates $1,2$ interior to the finer grid intervals so its plaquettes avoid $W$. For the law $\nu^+$ at $b_*$, with $d=\dim G$, put
$$
 \eta_s=C(1+b_*)^{d/2}\exp[-cs/(1+b_*)]\;.
$$
If $\eta_s<1/2$, the marginal density on $W$ relative to product Haar satisfies
$$
 \|\log f_W\|_\infty\le 2|W|\eta_s\;.
 \tag{72i}
$$
In particular (72i) bounds the error for the joint law of all winding Wilson loops on this grid.

Indeed, given all other links a single link of $W$ has density $w$ with log Hessian bounded by $6b_*$ and hence
$$
 \int_G|\nabla\log w|^2w\,du\le6b_* d,\qquad
 \|w\|_\infty\le C(1+b_*)^{d/2}\;.
$$
Integrate by parts for the first bound and integrate on a ball of radius $(1+b_*)^{-1/2}$ about a maximum for the second. For $P_w f(x)=\int f(xu)w(u)\,du$, the derivative along $x\exp(tX)$ at zero equals $-\int(f(xu)-P_w f(x))\partial_X w(u)\,du$, where $\partial_X$ differentiates along $\exp(tX)u$. By Cauchy–Schwarz and the Haar Poincaré inequality with gap $\lambda_G$, for mean-zero $f$,
$$
 \lambda_G\|P_w f\|_2^2\le\|\nabla P_w f\|_2^2
 \le 6b_*d(\|f\|_2^2-\|P_w f\|_2^2)\;.
$$
Condition on all links except the middle $s-2$ links of each grid edge. No plaquette meets two free links. The products along the edges are conditionally independent, each with density within $\eta_s$ of one. Indeed use the $L^2$ norms of the two end densities in the convolution and the mean-zero contractions between them. The constants absorb the end links. Thus the joint density lies between $(1-\eta_s)^k$ and $(1+\eta_s)^k$ for $k$ grid edges, also after removing the conditioning. Independent site gauges at internal vertices of the grid edges act transitively on the fibres of the product map and preserve $\nu^+$. Hence the density on the unit links is the density of the edge products, proving (72i).

Sample $W$ first by product Haar, then use the colours on the remaining links with the sampled links in the same and neighbouring blocks available at each step. The proof of (72h) applies with this extra initial step. By the chain rule the first term is at most $2|W|\eta_s$, hence $O(L^{-2})$ for fixed $b_*$ and $s\ge C_{b_*}\log L$. This controls the marginal on $W$, leaving the conditional laws on $\Gamma\setminus W$.

#### Local gauge invariants and centre twists

Write $Z=Z(G)$. On $\Gamma$ and on a full spatial slice define $J$ to record the gauge orbit on every graph ball of a fixed radius $r_G$. For sufficiently large $r_G$ this determines almost every field up to a gauge transformation and a flat $Z$-valued field. The latter multiplies links by central elements whose product around each square is one.

To see this, at each vertex choose a fixed number of based loops in a coordinate three-plane of the graph. Use plaquettes in two directions at successive points along the third direction, going out and returning along that axis. Under product Haar their holonomies are independent Haar by conditioning on the axis links. Take as many loops as the dimension of the linear span of the matrices of a faithful representation. Almost surely the holonomies span this space, since a nonzero analytic minor vanishes on a Haar-null set. Their common centraliser is therefore $Z$ under every law absolutely continuous with respect to product Haar.

Take $r_G$ large enough that the loops at all vertices of any square fit in the ball at each of its vertices. For two fields with the same $J$, use at each vertex the gauge there from its own ball. Comparing with the gauges from a common ball on each square, the values at each vertex differ only by central elements by the common centraliser property. Thus the link discrepancies are central and their product around every square is one. A flat central field on $\Gamma$ extends over each four-cell since its boundary is simply connected. On the torus it is determined modulo site gauges by its periods, by integrating on the universal cover. The same argument gives three periods on a spatial slice.

For locally gauge-covariant kernels in (72h), for example the conditionals of $\nu^+$ given the earlier neighbouring links, the trial law is invariant under these twists. On each kernel neighbourhood a flat twist is a site gauge. The target law is invariant by extending the twist through the cells. For finite relative entropy both laws thus have the same conditional Haar orbit measures given $J$, and
$$
 D(\rho\|\nu^+_\Gamma)=D(J_*\rho\|J_*\nu^+_\Gamma)\;.
 \tag{72j}
$$

On the two opposite slices of $X=X_L$ only simultaneous twists are automatic. The following decomposition measures the relative twist. Let $\omega$ be their joint law given $P_1=1$ on both slices, and $\pi$ either marginal. Put $M=P_1T^{l/2}P_1/\sqrt{Z_X}$, $t=\operatorname{Tr} M^2$ and $F=M/\sqrt t$. Then $\omega$ has density $F(u,v)^2$ relative to product Haar. By the opposite-slice agreement estimate,
$$
 \mathcal R(K_1)=t^2(1-\operatorname{Tr}F^4)+O(e^{-cL})\;.
$$
Here $K_1-M^2\ge0$ has trace at most the probability of disagreement. By (72d) and the bound on the cube after (72e), $p(X_L,b_*)\le1/2+O(e^{-cL})$, so $t\ge1/2-O(e^{-cL})$.

Write $\mathcal A$ for the affinity of $\omega$ and $\pi\otimes\pi$, the integral of the geometric mean of their densities. With $\tau=\operatorname{Tr}F^4$,
$$
 \tfrac14(1-\tau)\le1-\mathcal A\le\tfrac32(1-\tau)\;.
 \tag{72k}
$$
Indeed for $g=\sqrt{d\pi/du}$ and the leading eigenvalue $s$ of $F$, $\mathcal A=\langle g,Fg\rangle\le s$. For a nonnegative leading unit eigenfunction $\phi$, Cauchy–Schwarz gives $g\ge s\phi$. Thus $s^3\le\mathcal A\le s$, which proves (72k) since the eigenvalues are nonnegative with sum of squares one and $s^4\le\tau\le s^2$.

For the projected laws $\gamma=(J\times J)_*\omega$ and $\lambda=J_*\pi$ put $K=Z^3$. Take measurable representatives of $J$ on each slice. For example, recursively cover the compact link space by successively finer finite closed covers and take the first child meeting the fibre. This choice is measurable since $J$ maps compact sets to compact sets. The two period labels relative to these representatives have uniform marginals even conditional on both values of $J$, by simultaneous twist invariance. Write $a_z$ for the conditional probability of their difference $z\in K$ in additive notation. Disintegration gives
$$
 1-\mathcal A
 =1-\int\sqrt{d\gamma\,d\lambda^{\otimes2}}
 +\int\left(1-\frac1{\sqrt{|K|}}\sum_{z\in K}\sqrt{a_z}\right)
               \sqrt{d\gamma\,d\lambda^{\otimes2}}\;.
 \tag{72l}
$$
Indeed the period group acts freely modulo gauge by the same centraliser property. Conditional on the local data, each pair of labels of difference $z$ has probability $a_z/|K|$, compared with $1/|K|^2$ under the product. The conditional site gauge averages coincide and changing representatives merely permutes the differences. Both terms are nonnegative. For a centreless group only the first remains, involving the joint law of all the local data.

The centre contribution can be read from partition functions without conditioning on either phase. Let $R_z$ translate a spatial field by a flat central field of periods $z\in K$. On the gauge-invariant space this defines a representation commuting with $T,P_0,P_1$. Put
$$
 \Pi=|K|^{-1}\sum_z R_z,\qquad
 d_Z=1-\frac{\sum_z\operatorname{Tr}(R_zT^l)}{|K|Z_X},\qquad
 d_J=1-\int\sqrt{d\gamma\,d\lambda^{\otimes2}}\;.
$$
Each numerator trace joins the time ends with twist $z$. For $X=X_L$,
$$
 c(d_J+d_Z)-O(e^{-cL})\le\mathcal R(K_1)
 \le C(d_J+d_Z)+O(e^{-cL})\;.
 \tag{72m}
$$

Indeed $d_Z=\sum_i\operatorname{Tr}((1-\Pi)K_i)$. The leading eigenvector of $K_0$ can be chosen invariant by averaging a nonnegative leading vector. Thus $\operatorname{Tr}((1-\Pi)K_0)\le\operatorname{Tr}K_0-\|K_0\|\le\sqrt{\mathcal R(K_0)}$, using $\operatorname{Tr}K_0^2\le\|K_0\|\operatorname{Tr}K_0$. By the joining estimate before (72d) and the trace bound on $K_1-M^2$,
$$
 d_Z=t\|(1-\Pi)F\|_{\rm HS}^2+O(e^{-cL})\;.
$$
For $a=|K|^{-1/2}\sum_z\sqrt{a_z}$, averaging the first argument of $F$ over twists replaces the square roots of the conditional label probabilities by their mean. Writing $u=\|(1-\Pi)F\|_{\rm HS}^2$, we obtain $u=\int(1-a^2)\,d\gamma$ and hence $\mathcal A\le\sqrt{1-u}$ by Cauchy–Schwarz. The second term of (72l) is at most $u+\sqrt{2d_Ju}$ by subtracting $\sqrt{d\gamma}$ from $\sqrt{d\lambda^{\otimes2}}$ and using $(1-a)^2\le1-a^2$. Thus $1-\mathcal A$ lies between $\max(d_J,u/2)$ and $2(d_J+u)$. Now apply (72k) and $t\ge1/2-O(e^{-cL})$.

Projecting to $\Pi$ at the outset changes the transverse doubling in (72d). Of the three coordinate planes carrying time twists, two become purely spatial on interchanging time with a transverse axis. The time projection alone therefore does not give the same partition functions in that comparison.

#### Detecting the relative twist

Restrict the first slice to the spatial grid $W$ of spacing $s$ in (72i) and keep the entire opposite slice. The joint law differs from the product of the marginals in total variation by $O(|W|\eta_s+e^{-cL})$. Indeed we can omit the first slice indicator at cost $O(e^{-cL})$ by agreement and the lower bound on $t$. The proof of (72i) now applies conditionally on the entire opposite slice, since the internal vertex gauges leave that slice fixed.

For an arbitrary set $S$ of first-slice links one can still bound the effect of a twist $z$ in a spatial direction. Let $\omega^{z}$ be the law with the twist applied on the first slice alone and let $n_j$ count the links of $S$ crossing the $j$th cut in this direction. Retaining all links on the other slice, we have
$$
 \|\omega^{z}_{S,\mathrm{opp}}-\omega_{S,\mathrm{opp}}\|_{\rm TV}
 \le \exp\left[-\sum_{j=1}^L e^{-12b_* n_j}\right]+O(e^{-cL})\;.
 \tag{72n}
$$
Again omit the first indicator. Average a test function of the two restrictions over site gauges. For this test function we may move the twist to any parallel cut by a central gauge and need only change the observed links there. Gauge averaging suffices since both laws are invariant. Condition on the orbit under independent central multiplications of these sets of $n_j$ links. The conditional distribution on the multipliers factors over $j$ since no plaquette uses two different cuts in this direction. Each factor dominates $e^{-12b_* n_j}$ times uniform measure on $Z$, by the six incident plaquettes per link. On an empty cut use an independent uniform multiplier. In the product mixture a single uniform factor makes the mean of the test function invariant under the twist. The probability that none occurs gives (72n).

By Jensen the sum in the exponent is at least $L\exp(-12b_*|S|/L)$. Thus for $|S|\le L\log L/(24b_*)$ the error is $O(e^{-\sqrt L})$. For a whole slice $n_j=L^2$ and this estimate gives no decay. For (72c) it remains to bound $d_J$ and, when $Z$ is nontrivial, $d_Z$ for the full slices.

### Concentration of action and topological charge

The coupling derivative in (66) involves the sum of the temporal and spatial defects, as in the [lattice action sum rule, (9)–(10)](https://bib-pubdb1.desy.de/record/80608/files/hmeyer1.pdf#page=3). In fact $6hV-Y$ is this sum with half weights on the end slices. Instantons and anti-instantons both contribute positive action. The following bound uses the original Wilson field and allows the sign of the charge to vary from site to site.

For $F$ a real square-integrable gauge-invariant insertion on $[0,m]$, write $A_F$ for the transfer kernel of $F-\mathbb E_l F$ over these $m$ steps divided by $\sqrt{Z_l}$. In the basis of (66) set
$$
 v(F)=h^{-1}\left(\sum_i|\langle\psi_i,A_F\psi_i\rangle|^2\right)^{1/2}\;.
$$
This seminorm satisfies $v(6hV-Y)^2=\operatorname{Var}_\pi r$ by (68) and the formula for $d_i$. With $\mathcal E$ the spatial links at $0,m$,
$$
 h^2v(F)^2\le\|A_F\|_{\rm HS}^2
 =\operatorname{Var}_l\mathbb E_l[F\mid\mathcal E]\le\mathbb E_l F^2\;.
 \tag{73}
$$
Indeed the joint density of the two end fields relative to Haar is $H(U,U')^2$ and $A_F$ is $H$ times the centred conditional mean.

Use the clover density $q_x$ of (48). For any coordinate pair let $P_{++},P_{--}$ be the corresponding based plaquettes at $x$. In the normalised Hilbert–Schmidt norm,
$$
 \begin{aligned}
 a_x&=\frac14\sum_{p\ni x}(1-s_p),\qquad
 D_x=a_x-\frac{|q_x|}{16}\;,\\
 D_x&\ge\frac18\sum_{p\ni x}(1-s_p)^2\ge\frac{a_x^2}{12},\qquad
 D_x\ge\frac1{16}\|P_{++}-P_{--}\|^2\;.
 \end{aligned}
 \tag{74}
$$
Indeed write $X_{\sigma\tau}=\sigma\tau(P_{\sigma,\tau}-1)$ for each coordinate pair $i<j$. The projection of their average onto the Lie algebra is $C_{ij}/4$. Since $\|P-1\|^2=2(1-\operatorname{Re}\operatorname{tr}P)$ and $|q_x|/16\le\frac12\sum_{i<j}\|C_{ij}/4\|^2$,
$$
 D_x\ge\frac18\sum_{i<j}\sum_{\sigma,\tau}
           \|X_{\sigma\tau}-C_{ij}/4\|^2\;.
$$
Taking real normalised traces and applying Cauchy–Schwarz to the 24 defects gives the first bounds. Keeping the $++$ and $--$ terms gives the last.

Select any gauge-invariant random set $E$ of sites strictly between times $h/2$ and $3h/2$, using only the links of $[0,m]$. Put $F_E=\sum_{x\in E}a_x$, $D_E=\sum_{x\in E}D_x$ and let $k_E$ count its nearest-neighbour components. Then $F_E\le6hV-Y$. Uniformly for $b\ge0$,
$$
 h^2 v(F_E)^2\le C\mathbb E_l[(1+b)D_E^2+k_E D_E\log L]+O(L^{-2})\;.
 \tag{75}
$$
Outside an event of probability $O(L^{-10})$, every connected set $J$ in this interval satisfies
$$
 |J|\le C\big((1+b)D_J+\log L\big)\;.
$$
To prove this put $d=\dim G$. A single link given all others has density at most $C(1+b)^{d/2}$ relative to Haar. The Hessian of its log density has norm at most $6b$ by the one-link estimate before (1), so a ball of radius $(1+b)^{-1/2}$ about a maximum has density within a constant factor of that maximum. For fixed $J$ choose at least $c|J|$ sites whose pairs $P_{++},P_{--}$ in one orientation are link-disjoint, by bounded incidence. Keep only their last bounds in (74) and integrate successively over one link of each $P_{++}$. Holding the other links fixed sends Haar to Haar on $P_{++}P_{--}^*$. Hence for $t$ sufficiently large compared with $1+b$,
$$
 \mathbb E_l e^{-t D_J}
 \le\left(C(1+b)^{d/2}\int_G e^{-t\|U-1\|^2/16}\,dU\right)^{c|J|}
 \le\left(C'\left(\frac{1+b}{t}\right)^{d/2}\right)^{c|J|}\;,
$$
using local coordinates at one. There are at most $L^4 8^{2s}$ connected sets of size $s$ by traversing a spanning tree. Take $t=K(1+b)$ with $K$ large enough that after this count the probability of any $D_J\le s/t$ is at most $L^4e^{-s}$. Sum over $s\ge16\log L$. Summing the size bound over components and using $F_E^2\le12|E|D_E$ proves (75) by (73), since $F_E=O(L^4)$ on the exceptional set.

For bounded $k_E,D_E$ this gives $v(F_E)^2=O(L^{-2}\log L)$ even for $b=O(\log L)$. The number of regions may also grow if each component carries action at least $a>0$ and $D_E\le M$. Indeed on the good event $F_E^2\le C M((1+b)M+F_E\log L/a)$, so $hv(F_E)=O_{a,M,B}(\log L)$ on $[0,B]$. If the remainder $6hV-Y-F_E$ satisfied (69) with $v^2$ in place of the variance, then (66), (68) and the triangle inequality would give
$$
 0<g(\delta)-g(42\delta^2)
 \le C_{a,M,B}\left(\sqrt{|I_j|\log L_j}+|I_j|\log L_j\right)\;.
$$
This forces $|I_j|\ge c/\log L_j$, impossible since the intervals are disjoint in $[0,B]$ and $\sum_j1/\log L_j=\infty$. In particular the obstruction above persists after such concentrations are removed. These estimates do not bound the action of a fluctuating background around a bubble. The [energy identity for stationary Yang–Mills connections](https://arxiv.org/abs/1610.02898) assumes stationarity and a uniform energy bound, neither supplied by the Wilson law.

The [weak-coupling iteration](INFINITE_VOLUME.tex#L3250) controls the action up to a stop at large inverse coupling. The bounds (4) and (4d) concern fixed lattice spacing and give no continuum mass estimate.

The summation in [Faizal and Shabir, (10.54)–(10.59)](https://arxiv.org/pdf/2606.19362v1#page=122) does not provide the missing estimate. The displayed $O(j^{-1/2})$ bound on $g_j$ gives only $O(j^{-1})$ for the majorant $g_j^2+(g'_j)^2$ used after (10.59). Its summability needs an additional estimate.
