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
 0<\beta<\rho/18 & \text{any such } G,\\
 0<\beta\le N^2/29 & SU(N)\text{ in its defining representation},\\
 0<\beta\le 7/20 & SU(2)\text{ in its defining representation}.
\end{array}
$$
For comparison, [Shen, Zhu and Zhu, (1.2)–(1.3)](https://arxiv.org/pdf/2204.12737#page=4) use $N\beta_{\rm SZZ}\operatorname{Re}\operatorname{Tr}$, so their $SU(N)$ assumption in four dimensions is $\beta=N^2\beta_{\rm SZZ}<N^2/48$. Here the gain comes from retaining mixed derivatives in the integrated Bochner formula. The bound below concerns the physical time transfer operator at fixed lattice spacing.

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

Each plaquette meeting $A_i$ contains two of its links. If it contains $i$, the other two links at its endpoints belong to $A_i$. Otherwise the two links at the incident vertex do. Apply (1) with unit weights to the conditional generator on these fourteen links, now on arbitrary scalar functions. With constant weights the left side at time zero is the squared $L^2$ norm of the conditional generator applied to the test. Each link has only six mixed contributions, so $2ab\le a^2+b^2$ gives the gap $\ell-6\beta$ when positive. Apply this Poincaré inequality componentwise to $v_i$ in its fixed tangent space and sum over $i$ to obtain (2).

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
For $\gamma_\alpha>0$ and a second smooth invariant test $B$ supported at time distance at least $R$ from $A$, integrate $-\partial_t\int(e^{tL}F)B\,d\mu$ from zero to infinity. The finite product is connected and the density is positive, so the heat flow converges to the mean. We obtain
$$
 |\operatorname{Cov}_\mu(F,B)|\le
 \gamma_\alpha^{-1}e^{-\alpha R}\|\nabla F\|_2\|\nabla B\|_2 .
\tag{5}
$$
The real and imaginary parts give the same exponent for complex tests. The right side can be bounded using the supremum of each gradient, uniformly in the volume.

Take any local weak limit along periodic boxes. Reflection positivity at site and link cuts follows from the [half-action identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4325) and [positive Wilson convolution](INFINITE_VOLUME.tex#L7815). At a site cut the two halves are conjugate given the face links. At a cut between layers the crossing links can be set to identity by a gauge change on one half and each crossing plaquette then gives the positive convolution kernel. On a periodic box the second cut is of one of these two types. Both inequalities therefore pass to the limit. With $\Theta$ the site reflection and conjugation, complete the positive-time tests for $\langle[F],[B]\rangle=\mathbb E[(\Theta F)B]$ modulo its null space. The one-step time translation $\mathcal T$ is a positive contraction. Indeed link reflection gives positivity, and site reflection gives symmetry and log convexity of the norms of successive translates, which are bounded by the supremum of the test. This also gives descent through null vectors by Cauchy–Schwarz. For a centred positive-time test $F$ use (5) on its reflected conjugate and its $n$-step translate. Thus
$$
 0\le\langle[F],\mathcal T^n[F]\rangle\le C_{F,\alpha}e^{-\alpha n}.
$$
The spectral measure of $[F]$ is supported in $[0,e^{-\alpha}]$. Smooth invariant cylinder functions are dense in the gauge-invariant space by smooth approximation and gauge averaging. Their centred vectors span a dense subspace orthogonal to the vacuum. Write $\Omega=[1]$. Letting $\alpha$ increase to the endpoint gives the mass in lattice units
$$
 m_{\rm lat}=-\log\|\mathcal T|_{\Omega^\perp}\|\ge\operatorname{arcosh}(1+\gamma/(3\beta)).
\tag{6}
$$

## The defining representation of $SU(N)$

Here $\rho=N^2/2$. Conditionally on the other links a single link $U$ has density proportional to $\exp(\beta\operatorname{Re}\operatorname{tr}(A^*U))$ with $\|A\|_{\rm op}\le6$, by collecting its plaquettes. We use the following identity only inside the mixed Hessian contraction. The matrix Laplacian satisfies $\Delta U=-(N^2-1)U$ by the Casimir and the normalised metric. Integrating the conditional generator applied to $U$ gives
$$
 (N^2-1)\mathbb E U=\beta\mathbb E[U\Pi(U^*A)]
$$
with $\Pi$ the traceless skew-Hermitian projection. Its operator norm bound is $2(1-1/N)$, by subtracting the mean of the eigenvalues of the skew-Hermitian part. Thus for $k=1$ we may take $a=\min(1,12\beta/(N(N+1)))$ since the unused link occurs once in each mixed trace. All remaining group factors are unitary and the two differentiated factors are bounded by trace Cauchy–Schwarz.

Take $u=1/2$, $\ell=\rho-6\beta$ and $s\ge2\rho/7$. For $\beta\le N^2/29$ we have $D\ge17/4$, $a\le12/29$. Since $c$ decreases with $D$ and increases with $a$, (3) gives $c<29/50$ by substitution in $c^2+Dc=1+Da$. Hence
$$
 \gamma\ge N^2\left(\frac12-\frac6{29}+\frac1{14}-\frac{18}{50}\right)=\frac{23 N^2}{5075}>0 .
$$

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
for all frozen boundary fields and smooth tests invariant under site gauges fixing the exterior. For this definition take only gauges supported at sites all of whose incident links lie in the box. Restricting a global invariant test then gives an admissible test.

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

Write $\sigma_R$ for the ordinary Poincaré gap of the box of all incident links, uniform in the frozen fields, restricted to tests invariant at the vertices in $V$. A positive mass follows if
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

### Weighting by the gradient of the test

Write $B_z$ for the links incident to $z+V$ and $w_{zi}$ for the translated weights in (11). Set $B_R^{\rm cost}=12\beta(1-c_R)$. We only need to consider invariant tests with $\|Lf\|_2^2\le B_R^{\rm cost}\mathcal E$, since a global gap of this order would suffice. For such a test (1) at unit weights gives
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
The event $A_z$ involves only frozen links. Choose $R=\lceil e^{a\beta}\rceil$, first fixing $a>2Cr^3$ with $C$ from (16) and then $m$ with $c_\delta l^3>8a$. Use periods greater than $6R+12$. For fixed $M\ge1$ and the tests above, uniformly in the periods as $\beta\to\infty$,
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
Only smooth tests invariant at the sites of $z+V$ are needed. The restricted measure on the left is not renormalised. The energy on the right uses the full law. As in (14) one may instead integrate the left sides over the indicated exteriors and sum over $z$, using the same coefficient times $n_R\mathcal E$ on the right.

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

### Comparing two fields on the retained set

Write $E=\{T_z\le4M^2R^2/\beta\}$. For any $\zeta>0$ the choices above can be made so that on every exterior in $A_z$, for all sufficiently large $\beta$,
$$
 \inf_c\int_E|f-c|^2\,d\mu_z
 \le e^{\zeta\beta R^3}\int\sum_{i\in B_z}|\nabla_i f|^2\,d\mu_z.
\tag{19}
$$
Here $\delta$ may depend on $\zeta$ and must be chosen before $r,a,m$. We give the comparison since the direct bisection bound has a fixed coefficient in the exponent.

Translate $z+V$ to $\{1,\ldots,R\}^4$ and use the first direction as time. At time $s$ sum the defects of the plaquettes meeting $B_z$ whose lower corners have time $s$, including also the tangential plaquettes of the two outside end faces at $0,R+1$ over the spatial cube. Let $G_b$ denote the event that each such sum is at most $bR^3$. For any fixed small $b>0$, by taking $\delta$ small and then $\beta$ large,
$$
 E\subset G_b,\qquad \mu_z(G_b)\ge1/2.
$$
For the inclusion, sum the patch inequalities $D_P\le2\delta l^3+2(\sqrt{D_P}-\sqrt{\delta l^3})_+^2$ over patches in each time layer, taking the three spatial directions for the patch. Away from the spatial edges each plaquette is counted $l^3$ times. Those near the edges cost $O_l(R^2)$ per layer. Each layer thus costs at most $C\delta R^3+2T_z+O_l(R^2)$, using $A_z$ on the outside faces.

For the probability, take a fixed integer $h>12r+12$. At times from $h$ to $R+1-h$, patches based on the three spatial axes at spatial distance at least $12r+12$ inside the sides have the probability estimate in the proof of (16) under $\mu_z$, since all the cubes resampled there lie inside $V$. A union bound costs $C_l R^4 e^{-c_\delta\beta l^3}=o(1)$. Thus these layer sums are at most $C\delta R^3+O_l(R^2)$ except on this event. In each end region condition on its two tangential faces, one outside and the other at depth $h$. For the lower end the free links are those incident to layers $1,\ldots,h-1$, with the other links held fixed. At the upper end reverse time. The two face sums of spatial plaquette defects have the preceding small bound. On each face independently use coordinate trees on spatial cubes of side $t$ and set the intervening links to identity in the resulting frames. Undo the frame changes. As in the proof of (15), the total cost of plaquettes meeting the free links is at most
$$
 C R^3/t+C_t\delta R^3+O_{h,l,t}(R^2).
$$
The last term includes the spatial sides, where the exterior was arbitrary. Choose $t$ sufficiently large in terms of $b$, then $\delta$ sufficiently small, to make this at most $bR^3/4$. A product neighbourhood with Haar mass at least $e^{-C_{b,h}R^3}$ has cost at most $bR^3/2$, since there are only $O_h(R^3)$ free links. Comparison of the integrals bounds the probability of cost above $bR^3$ by $e^{C_{b,h}R^3-\beta bR^3/2}$. Apply this estimate with $b/2$ to allow also for the tangential plaquettes on the conditioning faces, whose contribution to each layer is below $bR^3/2$. The bound is conditional only on the links outside the end region. The probability that its inner face fails the required estimate was already bounded by the patch union bound. This proves the probability bound.

We next choose a single forest gauge for all fields in $G_b$. For any fixed $\xi>0$ we may choose $b$ so that in these frames the sum of squared chord distances to identity of the links starting in each time layer is at most $\xi R^3$. We count only the links in plaquettes incident to $B_z$. The following staggering avoids having a whole cut pass between two sets of trees.

Partition the spatial cube into boxes of side $q$, allowing shorter final intervals. Within each spatial box cut the time axis every $q$ steps with offset given by the first spatial box index modulo $q$. Keep the internal cuts between layers $1$ and $R$. For large $R$ the first and last pieces each touch just one outside end. On every interior piece fix a coordinate tree. On the outside faces fix spatial trees by one common change of the frozen frames. In each end piece fix the time links along the columns from those outside sites. This is a forest with at most one fixed site per tree. At any given time the spatial box boundaries and the cuts of the time columns involve at most $C R^3/q+O_q(R^2)$ links. For the time cuts this follows by counting one residue class of the spatial box index. The other links in an interior piece are bounded by the tree estimate of (15). In an end piece transport each spatial link to the outside face by the strip of at most $q$ temporal plaquettes in its column and use the tree estimate on the face. The spatial sides cost $O(R^2)$ per layer. Summing with bounded multiplicities at fixed $q$ gives
$$
 C R^3/q+C_q bR^3+O_q(R^2).
$$
Choose $q$ first and then $b$ to obtain the claimed bound. These changes of frame are used only in comparing gauge-invariant integrals. In particular the exterior gauge change is the same for both fields. Pull $f$ back under that common change. Fixing the forest leaves product Haar measure on the remaining links, by integrating the tree variables from the roots. Differentiation at a remaining link has the original gradient norm since the frames depend only on the tree links.

For two independent fields in $G_b$ replace their non-tree links one at a time in order of increasing time of the starting point. There are $n=O(R^4)$ replacements. At a given step keep also the complementary field, which receives precisely the links removed from the first. Plaquettes whose variable links are all on one side of the step cancel in the comparison of the two total actions. All mixed plaquettes are contained in a bounded number of time layers around the step. In either new field the defect of such a plaquette is at most twice the sum of the squared chord distances of its four links. Hence the two new actions together exceed the two initial actions by at most $C\xi R^3$.

More explicitly, at step $i$ omit the plaquettes containing $i$ from the two new densities, keeping their normalisers. Write each density with the sum of defects in the negative exponent. The product of the initial densities restricted to $G_b\times G_b$ is at most $e^{C\beta\xi R^3}$ times this product with omissions. Drop the restriction after this comparison. The exchange of all other coordinates preserves product Haar measure. Integrate the two values of link $i$ by the Haar Poincaré inequality, bounding the squared difference by $2/\lambda_G$ times the integral of $|\nabla_i f|^2$ at the intermediate field. Restoring the omitted plaquettes costs at most $e^{24\beta}$. The complementary density now integrates to one. Taking $c$ to be the mean over $G_b$, the integral over $E$ is at most the integral of squared differences over $G_b\times G_b$ since $2\mu_z(G_b)\ge1$. Cauchy–Schwarz for the $n$ differences therefore gives the coefficient
$$
 (2n/\lambda_G)\exp(C\beta\xi R^3+24\beta).
$$
Choose $\xi$ small in terms of $\zeta$ before the preceding choices. This proves (19). The required coefficient in (18) grows only as $R^2/\beta$. The comparison still pays for an entire separating surface and does not prove (18).

The [weak-coupling iteration](INFINITE_VOLUME.tex#L3373) controls the action up to a stop at large inverse coupling. It supplies neither (7) with a constant beating (8) nor entry of the remaining law into the range of (4). The mass bound proved here is at fixed lattice spacing. No continuum mass estimate follows.

The summation in [Faizal and Shabir, (10.54)–(10.59)](https://arxiv.org/pdf/2606.19362v1#page=122) does not provide the missing estimate. The displayed $O(j^{-1/2})$ bound on $g_j$ gives only $O(j^{-1})$ for the majorant $g_j^2+(g'_j)^2$ used after (10.59). Its summability needs an additional estimate.
