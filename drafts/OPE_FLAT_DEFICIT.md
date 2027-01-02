# A positive four-point deficit invisible to every power of the separation

The question here is which parts of the [fixed-separation argument](OPE_FIXED_SEPARATION.md) can force the projection onto single fields to be complete. We give a four-dimensional example with positive energy, reflection positivity, a mass gap, analytic separated functions, a filtered ring of Wick polynomials closed under differentiation, and an expansion to every fixed order into that ring. There are two labels $U,V$ of weight four for which the norm of the part of $[U(p)V(p+t e_0)]$ missed by all single fields satisfies
$$
 \sqrt{\Delta_*(U(p)V(p+t e_0))}
       \asymp t^{-4}\exp(-1/t)\qquad (t\downarrow0)\; .
 \tag{1}
$$
The comparison constants are strictly positive at each fixed reflection margin. Thus the logarithmic scale in [the time-axis lemma](OPE_PAIR_CRITERION.md#3-a-lower-bound-on-short-intervals) can occur for a reflected **four-point** function.

This is an example about the sufficiency of analytic and positivity arguments. The ring is specified below. Its defining parity restriction is not an internal symmetry of the full covariance. There is no assertion that these are the gauge-invariant labels of Yang–Mills theory or that a Yang–Mills deficit is positive.

## 1. A flat cross correlation with a positive matrix of spectral measures

Use mass units in which the mass threshold is one. For mass squared $s\geq 1$ write $E_s(\mathbf k)=\sqrt{|\mathbf k|^2+s}$. Use the scalar Euclidean covariance at Euclidean distance $r>0$ given by
$$
 D_s(r)=\int_{\mathbb R^3}e^{-r E_s(\mathbf k)}
              \frac{d^3\mathbf k}{(2\pi)^3\,2E_s(\mathbf k)}
       =\frac{1}{4\pi^2}\int_{\sqrt s}^{\infty}
               e^{-rE}\sqrt{E^2-s}\,dE\; .
 \tag{2}
$$
For a positive time difference $t$ and spatial difference $\mathbf x$ the first integral has the replacement $e^{-rE_s}\mapsto e^{-t E_s+i\mathbf k\cdot\mathbf x}$ with $r^2=t^2+|\mathbf x|^2$. This follows by Fourier inversion in the time coordinate of $(|k|^2+s)^{-1}$ in four dimensions and rotation invariance. Only separated values are used.

We construct a bounded real function $h$ of $s\geq 1$ such that
$$
 \int_1^\infty D_s(r)h(s)\,ds
       =\frac{1}{4\pi^2}r^{-4}e^{-r-1/r}\; .
 \tag{3}
$$

**Laplace inversion.** For $x\geq0$ put
$$
 j(x)=\frac{1}{2\pi}\int_0^{2\pi}\cos(2\sqrt{x}\cos\theta)\,d\theta
     =\sum_{n\geq0}\frac{(-x)^n}{(n!)^2}\;,\qquad
 g(x)=\frac{1}{2}\int_0^x(x-y)^2j(y)\,dy\; .
$$
The series follows by expanding the cosine and taking the constant Fourier coefficient of $\cos^{2n}\theta$. In particular $|j|\leq1$, $|g'(x)|\leq x^2/2$ and $|g''(x)|\leq x$. The Laplace transform of $j$ is $r^{-1}e^{-1/r}$, since the integrated absolute series sums to $r^{-1}e^{1/r}$. Three integrations from zero give
$$
 \int_1^\infty e^{-rE}g(E-1)\,dE=r^{-4}e^{-r-1/r}\; .
 \tag{4}
$$

**Inversion of the mass integral.** Set $G(v)=g(\sqrt v-1)$ for $v\geq1$ and define
$$
 h(s)=\frac{2}{\pi}\int_1^s\frac{G''(v)}{\sqrt{s-v}}\,dv\; .
$$
Here $G(1)=G'(1)=0$. The bounds on $g',g''$ give
$$
 |G''(v)|=\left|\frac{g''(\sqrt v-1)}{4v}
                -\frac{g'(\sqrt v-1)}{4v^{3/2}}\right|
           \leq\frac{3}{8\sqrt v}\; .
$$
Consequently $|h(s)|\leq 3/4$, since the integral of $1/\sqrt{v(s-v)}$ from zero to $s$ is $\pi$. For $b>1$ interchange the two integrals on the finite triangle and use
$$
 \int_v^b\frac{\sqrt{b-s}}{\sqrt{s-v}}\,ds=\frac{\pi}{2}(b-v)
$$
to obtain
$$
 \int_1^b\sqrt{b-s}\,h(s)\,ds
      =\int_1^b (b-v)G''(v)\,dv=G(b)\; .
$$
This proves (3) by putting $b=E^2$ in (2) and using (4). Boundedness of $h$ gives absolute convergence at every $r>0$.

Take two real generalised free fields $A,B$ with spectral matrix on $s\geq1$
$$
 M(s)\,ds=
 \begin{pmatrix}1&h(s)\\h(s)&1\end{pmatrix}ds\; .
 \tag{5}
$$
It satisfies $\frac{1}{4}I\leq M(s)\leq\frac{7}{4}I$ pointwise. The two diagonal covariances are the same function $D$ and the cross covariance is $F$, where
$$
 D(r)=\frac{1}{6\pi^2}\int_1^\infty e^{-rE}(E^2-1)^{3/2}\,dE\;,\qquad
 F(r)=\frac{1}{4\pi^2}r^{-4}e^{-r-1/r}\; .
 \tag{6}
$$
Scaling $E$ by $1/r$ gives $D(r)\sim 1/(\pi^2 r^4)$ at small distance. On $0<r\leq1$ the derivatives of order $k$ of the radial kernel $D(|x|)$ are bounded by $C_k r^{-4-k}$ by differentiation in (6). All derivatives of $F(|x|)$ tend to zero faster than any power. This last assertion holds for derivatives in all four coordinates, since each derivative produces only a finite additional power loss. In particular $F$ is strictly positive at every separated pair but extends smoothly with zero Taylor series at coincidence.

## 2. Reflection space and the labels

For clarity the example can be defined entirely by its separated Wick rule. A normal product has no internal contractions. To compute moments, pair legs on different normal products using (6), differentiating in the corresponding variables for derivative legs. Sum over pairings. The reflection-space construction below proves positivity of these moments across a cut without using a covariance at coincidence.

The one-particle space is the space of two-component functions of $(s,\mathbf k)$ square integrable with the matrix $M(s)$ in the inner product and measure
$$
 d\mu=\frac{d^3\mathbf k\,ds}{(2\pi)^3\,2E_s(\mathbf k)}\;,\qquad s\geq1\; .
$$
Let $e_A,e_B$ be the coordinate vectors. The wave at $x=(t,\mathbf x)$ with $t>0$ is
$$
 u_i(x)(s,\mathbf k)=e^{-t E_s(\mathbf k)+i\mathbf k\cdot\mathbf x}e_i\;,
   \qquad i\in\{A,B\}\; .
$$
Use symmetric Fock space and denote the product of creation operators on the vacuum by $u_1\odot\cdots\odot u_n$. The inner product of two such vectors of the same degree is the sum over all permutations of the products of one-particle inner products. Different degrees are orthogonal. The vector of a positive-time list is obtained by summing over partial contractions on that side, with uncontracted legs represented by the corresponding waves or their derivatives. By (2) and (5) the one-particle inner product pairs a reflected leg with a leg on the other side. Differentiation gives the time-reflection signs. The Fock inner product therefore supplies exactly the remaining Wick pairings across the plane. This proves reflection positivity. The Hilbert space of the chosen lists is their closed span inside this Fock space.

Time translations multiply each leg by $e^{-bE_s}$ for a forward shift $b$. They have nonnegative generator with a gap above the vacuum and spatial momenta in the forward energy cone. On compact subsets of positive time the waves extend holomorphically to a complex neighbourhood by the exponential margin. Together with (6) this gives joint real analyticity for separated list vectors.

Assign weight $2+|\alpha|$ to $\partial^\alpha A$ and to $\partial^\alpha B$. Take as single labels the identity and **all normally ordered monomials with an even number of each species**, with any distribution of derivatives. Equivalently take the Wick polynomial ring generated by all the same-species bilinears of jets. The weight is additive, the dimension at each finite truncation is finite and total differentiation raises weight by one. The first nonconstant weight is four. We write $\mathcal N$ for joint normal ordering and take
$$
 U=\mathcal N(A^2)\;,\qquad V=\mathcal N(B^2)\; .
$$
A single label creates only the sector with its full number of legs. One can use the full space of derivatives without a mass-shell relation at fixed mass. Indeed in the reference norm obtained by replacing $M$ by $I$, derivatives at a common point give polynomials of $(-E_s,i\mathbf k)$ times a common nonvanishing exponential. The variables $(E_s,\mathbf k)$ range over a set with interior. In each symmetric tensor power the same reasoning in independent variables gives independence of the symmetrised monomials after identifying permutations. The bounds in (5) give equivalence of these two norms in each fixed particle degree.

The independent sign changes of $A$ and $B$ preserve the formal ring, but changing the sign of just one of them would change $F$. Thus the restricted list of labels is a choice of observables. If one includes the mixed bilinears among the single labels, the missing component exhibited below is recovered by their derivatives. This distinction is essential in applying the example.

## 3. Expansion of arbitrary finite products at fixed order

Use the span $\mathcal V_D$ of single-label vectors at $p=(a,\mathbf 0)$, $a>0$, through weight $D$, including the vacuum. Denote the projection by $P_D$ and the closed span over all weights by $\mathcal V$, with projection $P$. Here and below a weight cut denoted by $D$ is distinguished from the scalar function $D(r)$ in (6) by its argument.

For a fixed finite list $X_\rho$ at $p+\rho z_i$ let $\sigma$ be the sum of its label weights. Keep the $z_i$ in a bounded set with positive lower bound on the mutual distances. For each integer $D\geq0$ and sufficiently small $\rho>0$ one has
$$
 \|(1-P_D)[X_\rho]\|\leq C_D\,\rho^{D+1-\sigma}\; .
 \tag{7}
$$
The same power bound holds for the error of this projected expansion in moments with any fixed separated spectators away from $p$.

**Proof.** In each partial contraction of the cluster let $w$ be the total weight of its uncontracted legs. The coefficient from the paired legs is bounded by $C\rho^{w-\sigma}$, since each contraction costs at most the sum of the weights of its two legs. A term with any $A,B$ cross contraction has in addition a gain $O_N(\rho^N)$ for every $N$, by (6). The uncontracted waves are bounded in norm at the fixed positive margin. Hence all such terms can be put in the error at any prescribed order.

In the other terms the uncontracted legs have even counts separately. For $w>D$ the crude estimate suffices. For $w\leq D$ Taylor expand the symmetric product of the uncontracted waves in $\rho$ through order $D-w$. Each coefficient of order $j$ is a linear combination of single-label vectors at $p$ of weight $w+j$. Its parity is unchanged. The holomorphic radius and norm bound on a smaller circle are uniform in the rescaled positions by the positive time margin. The Taylor remainder times the contraction coefficient is therefore $O_D(\rho^{D+1-\sigma})$. Summing gives an explicit approximant in $\mathcal V_D$. Optimality of orthogonal projection proves (7).

For spectators first perform the same internal contractions in the cluster and contract its remaining legs with the spectators in the scalar Wick expression. Each external contraction is analytic near $p$ with uniform bounds on compact separated windows. Its expansion gives the same approximating labels and coefficients as the wave expansion, with the same remainder power. The difference between the explicit approximant and the orthogonal projection has norm at most the error of the approximant. Its coordinates in any fixed basis through $D$ obey the corresponding bound by finite-dimensional nondegeneracy. This proves the assertion for the projection. For an individual orthonormal coefficient of weight $d$, perform the approximation through $d-1$ and use orthogonality to get $O_d(\rho^{d-\sigma})$. For the vacuum use the direct contraction bound. $\square$

## 4. The exact missing term

Let $q=p+t e_0$ and write $a_p=u_A(p)$ and $b_q=u_B(q)$. Wick's rule gives
$$
 [U(p)V(q)]
   = a_p\odot a_p\odot b_q\odot b_q
     +4F(t)\,a_p\odot b_q
     +2F(t)^2\Omega\; .
 \tag{8}
$$
There are four choices of a single cross contraction and two complete pairings. The vacuum and the four-particle vector belong to $\mathcal V$. For the latter, its Taylor coefficients at $t=0$ are allowed single labels. The wave product is analytic for $t>-a$, so projection onto $\mathcal V^\perp$ and analytic continuation give the assertion for every $t>0$.

By contrast, the two-particle part of every single label lies in the sum of the $AA$ and $BB$ tensor spaces. In the reference inner product with $M=I$ these are orthogonal to the $AB$ tensor space, and the squared norm of $a_p\odot b_q$ there is $D(2a)D(2a+2t)$. In the physical two-particle norm the lower and upper comparison factors for **norms** are $1/4$ and $7/4$ by (5). Taking the distance to the allowed space consequently gives
$$
 \frac{1}{4}\sqrt{D(2a)D(2a+2t)}
   \leq\|(1-P)(a_p\odot b_q)\|
   \leq\frac{7}{4}\sqrt{D(2a)D(2a+2t)}\; .
 \tag{9}
$$
For the lower bound simply project every approximating vector onto particle degree two before comparing the norms. No equivalence uniform in the particle number is required. Nor is $a_p\odot b_q$ itself assumed orthogonal to $\mathcal V$ in the physical norm.

In particular, with $X=U(p)V(q)$, the exact difference between the reflected four-point function and the sum of squared single-field coefficients is
$$
 \boxed{\displaystyle
 \Delta_*(X)=16F(t)^2\|(1-P)(a_p\odot b_q)\|^2>0\; .}
 \tag{10}
$$
Equations (6) and (9) prove (1). Although we used the ambient Fock space to compute the distance, the residual belongs to the closed span of the declared lists, since both $[X]$ and $P[X]$ do.

One can even compute the limiting rate in [the finite test (8)](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders). For $D\geq 8$ the Taylor polynomial of the first term in (8) through order $D-8$ belongs to $\mathcal V_D$. A Cauchy estimate on a fixed circle of radius less than $a$ bounds the norm of its remainder by $C(C_1 t)^{D-7}$ for sufficiently small $t>0$, uniformly in $D$. The vacuum term is exact. Using (10) for the lower bound, and omitting the two-particle term in the approximant for the upper bound, gives positive constants independent of $D$ with
$$
 c\,t^{-4}e^{-1/t}
   \leq E_D(t)\leq C\,t^{-4}e^{-1/t}+C(C_1t)^{D-7}\; .
$$
Here $\sigma=8$. Put $x=1/t$. On $D\leq x\leq 2D$ the first term after weighting as in the finite test is comparable to $x^{D-3-\eta}e^{-x}$, maximised at $x=D$. The weighted Taylor error is at most $C C_1^{D-7}D^{-\eta}$. Thus for each fixed $\eta>0$,
$$
 \lim_{D\to\infty}\frac{K_D(U,V)^{1/D}}{D}=e^{-1}\; .
 \tag{11}
$$
This is factorial growth up to factors subexponential in $D$. The obstruction occurs in the optimal Gram remainders themselves, even though the four-particle Taylor series converges locally.

The [four-species extension](OPE_FINITE_VISIBILITY_EXAMPLE.md) exhibits a positive deficit even though no nonzero finite tensor of the allowed local polynomials is invisible to all the single fields. In that extension one obtains an explicit upper bound on the least visible fraction in the increasing product spaces.

## 5. Dependence on the number of insertions

There is also a direct analogue of the separated full-moment bound used for complex time in [the pair criterion](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane). For every $\epsilon>0$, for distinct points $x_i$ let $d_i$ be the minimum of one and the distances to all the other points. For a singleton put $d_1=1$. With single labels $H_i$ of weights $w_i$ there are constants independent of the length of the list such that
$$
 \left|S\left(\prod_i H_i(x_i)\right)\right|
       \leq\prod_i C(H_i,\epsilon)d_i^{-w_i-\epsilon}\; .
 \tag{12}
$$

**Proof.** First take individual normal monomials. Omit identities. Write $n_i$ for the number of legs at $i$ and $\alpha_l$ for the derivative index of a leg $l$. Put $\gamma_i=\min(1,\epsilon/n_i)$. By (6), a contraction of legs $l,m$ at different points $i,j$ is bounded in absolute value, for $r=|x_i-x_j|$, by
$$
 c_l c_m e^{-r/2}r^{-4-|\alpha_l|-|\alpha_m|}\; .
$$
For $r\geq1$ use the exponential decay in (6), absorbing finitely many extra powers into the constants. Constants for a derivative pair can be factored by bounding them by a nondecreasing function of twice the larger order, at least one. Take a factor of that function evaluated at twice the individual order on each leg.

Divide the entry on each leg $l$ at $i$ by $c_l d_i^{-2-|\alpha_l|-\gamma_i}$. Since $d_i,d_j\leq r$, the resulting symmetric nonnegative matrix $B$ of absolute contractions, zero within each point, satisfies
$$
 B_{lm}\leq d_i^2d_j^2\,d_i^{\gamma_i}d_j^{\gamma_j}
                      e^{-r/2}r^{-4}\; .
$$
We show that its norm can be made at most one by additional factors depending only on the labels. To avoid any lower bound on $\gamma_i$ use the positive weights $p_l=d_i^2$ and further divide on leg $l$ by $b_i\geq n_i$. For the divided matrix $\widetilde B$,
$$
 \frac{1}{p_l}\sum_m\widetilde B_{lm}p_m
 \leq \frac{d_i^{\gamma_i}}{b_i}
       \sum_{j\ne i}d_j^4 e^{-|x_i-x_j|/2}|x_i-x_j|^{-4}
 \leq \frac{C d_i^{\gamma_i}(1+|\log d_i|)}{b_i}\; .
$$
Indeed the disjoint balls of radii $d_j/4$ for centres with $R\leq |x_i-x_j|<2R$ lie in a ball of radius $3R$. Thus the sum of $d_j^4$ in this annulus is at most $C R^4$. Sum over dyadic $R$ starting at $d_i$. The last bound is at most one for suitable $b_i$ depending only on $n_i,\epsilon$. Symmetry and the weighted row bound give $\|\widetilde B\|\leq1$.

If there are $N$ legs, take a centred real Gaussian vector $Z$ of covariance $I+\widetilde B$. Its spectrum of covariance lies in $[0,2]$. The sum of products of divided absolute contractions over all pairings is $\mathbb E\prod_{l=1}^N Z_l$, since each leg occurs exactly once and no diagonal entries occur in a pairing. It is bounded by $C^N$ using $|z|\leq C_0 e^{z^2/8}$ and $\mathbb E e^{|Z|^2/8}\leq 2^{N/2}$ by diagonalisation. Restoring the leg factors costs at point $i$ a constant times $d_i^{-w_i-n_i\gamma_i}$. This proves (12) since $n_i\gamma_i\leq\epsilon$. Expand finite linear combinations to conclude. $\square$

Thus the example retains a bound uniform in the number of insertions as well as the fixed-order expansion. The missing information concerns the chosen space of single fields and the growth with the **output weight**. The example makes no use of the Yang–Mills field equation, the marked RG recursion or Wilson loop insertions. It cannot decide whether those additional inputs force the [Yang–Mills four-point identity](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity).
