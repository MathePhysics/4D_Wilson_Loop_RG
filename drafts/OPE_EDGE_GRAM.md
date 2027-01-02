# How the finite Gram fractions behave near the reflection plane

We fix the gap **between** two insertions and move the first insertion towards the mirror. This is a different limit from [a shrinking product at fixed margin](OPE_MARGIN_TRANSFER.md). It tests whether the lower bounds in [the finite detection criterion](OPE_FINITE_SEPARATION.md#5-why-this-is-still-a-finite-family-statement) can be uniform in the geometry.

At fixed input and output weights, a centred later field becomes increasingly difficult to detect from the first point. We calculate the powers for the entire finite matrix. The upper estimates use only fixed-order fusion, single-field scaling and the interval bound of P and I. The lower estimates on the small singular values also require [the simultaneous probe argument](OPE_POLYNOMIAL_PROBES.md), in particular the proposed growing-period comparison there. No estimate uniform in the output weight is assumed.

## 1. Geometry and conventions

In one periodic infinite-volume representation, put the mirror at zero. Denote by $T(h)=e^{-hH}$ the positive Euclidean time translation. Fix $b>0$, write $r=L^{-q}$ and take $u=r/2$ for the distance of the first point from the mirror. The physical length unit is one throughout. Take the spatial position zero, and put $e=e_0$. Write $V_j(t)$ for the span of all single fields through weight $j$ at $te$, and $P_j(t)$ for the associated orthogonal projection. Include the vacuum and set $V_{-1}=0$. The closed single-field projection over all weights is denoted by $P$ and is independent of the position.

For a field $A$ put $B_A(u,b)=A_{u+b}(A(ue))$ in [I's interval notation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141), using [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417) for the point limit. The two time margins are $u$ and $b$. For every ordinary label $C$,
$$
 B_A(u,b)\Omega=[A(ue)]\;,\qquad
 B_A(u,b)^*[C(ue)]=[A^\sharp(be) C((b+r)e)]\; .
 \tag{1}
$$
Here $\sharp$ is the conjugate reflected label. In particular the short gap on the right is $2u=r$. For a later field $B$ inserted in the input vector at $be$, the actual two points on the positive side are at $u$ and $u+2b$. This choice of the two equal lengths $b$ is convenient and covers every fixed positive gap.

Take a basis $A_{i,q}$ of the physical space through weight $a$, orthonormal for the vectors at time $u$, and put $B_i=B_{A_{i,q}}(u,b)$. Let $I=\dim\mathscr P_a$. This basis and also its reflected conjugate have uniformly bounded changes to and from the full scaling columns of [the joint calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop) at this bound. Indeed the rescaled time $1/2$ lies strictly in the half, so the one-field Gram matrix has a positive definite limit. For the reflected labels use the Gram matrix of the original scaling rows on the **negative** half with its reflected copy in the positive half. The reflected-stencil calculation of [the joint point limit](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop) gives the free Gram matrix with the time normal reversed. It too is strictly positive by [P, lines 1919–1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1919). The two limiting matrices need not coincide when different time parities are mixed. The bounds above need only equivalence of the two finite norms. We make no uniformity assertion as $a$ increases.

For $\xi=(\xi_i)_{i=1}^I$ in the direct sum of $I$ copies of the reflection space define
$$
 \mathcal B_q \xi=\sum_{i=1}^I B_i\xi_i\; .
$$
We also write $P_j(b)$ for the componentwise projection on the direct sum when it acts on such a tuple.

## 2. The identity term controls the full input norm

At every fixed $a,b$ and for $0<\epsilon<1$ the fixed-order interval estimate gives
$$
 \boxed{\displaystyle
 \|B_i^*B_j-\delta_{ij}T(2b+2u)\|
           \leq C_{a,b,\epsilon} r^{4-\epsilon}\; .}
 \tag{2}
$$
For the conclusions requiring only $o(1)$ it suffices to use the unrefined fixed-order fusion argument with the contraction exponent of P.

**Proof.** By gluing the two intervals, the product on the left has two interior insertions at times $b,b+2u$, with exactly $b$ of free time on either side. They are $A_{i,q}^\sharp$ and $A_{j,q}$. Apply the fused estimate through weight three to the pair. The only possible output is the identity. In the units of the scaling columns both incoming one-point units at the joining grid are at most a fixed power of $q$. This is the [input estimate at the join](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index), with just two fixed input bounds and a fixed output order. In more detail, their unscaled costs at the fine comparison grid $p$ are at most $C R^a g^{-N_*}$ with $R\asymp(\log p)^4$, $p=q+O(\log\log q)$. There are $O(\log\log q)$ intervening ordinary steps to the bounded pattern and one uses the crude bound on those steps. The cost stays polynomial in $q$. Translation of the pair to the common centre before the calculation does not change these units.

After taking the continuum limits at the fixed geometry, the [interval form of the cell estimate](OPE_YM4.md#8-operator-interpretation-with-a-positive-time-margin) bounds the error of the scalar multiple of the empty interval by $C q^{C'}r^{4-\epsilon/2}$, using the near-integer rate of [the fusion proof](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). The pair may first be put in a smaller compatible cell strictly inside the fixed margins. Pad by empty intervals of norm at most one. With the unrefined rate the same proof gives $C q^{C'}r^{3+1/4}$. No point operator with a removed time margin is used.

The vacuum matrix element of $B_i^*B_j$ is exactly $\delta_{ij}$ and that of the empty interval is one. Consequently replacing the fitted scalar by $\delta_{ij}$ costs at most the error already obtained. Absorb the fixed logarithmic losses into the remaining exponent margin. This proves (2). $\square$

It follows for all $\xi$ that
$$
 \left|\|\mathcal B_q\xi\|^2
        -\sum_i\|T(b+u)\xi_i\|^2\right|
       \leq C r^{4-\epsilon}\|\xi\|^2\; .
 \tag{3}
$$
In particular on every fixed $V_d(b)^I$ there are uniform upper and strictly positive lower bounds on the norm ratio. The lower bound follows from injectivity of $T(b)$ on that finite-dimensional space, continuity and (3). Thus for large $q$ these products give a basis of their full span. This use of (2) does not assume the simultaneous probe theorem.

**A first projection formula.** Extend the orthonormal first-slot basis to one through any fixed $D\geq a$ at $u$, and apply (2) with that bound. Taking one vacuum vector at the left of each block gives
$$
 \left\|P_D(u)\mathcal B_q\xi
        -\sum_i [A_{i,q}(ue)]\langle\Omega,\xi_i\rangle\right\|
            \leq C_{D,a,b,\epsilon} r^{4-\epsilon}\|\xi\|\; .
 \tag{4}
$$
For every nonzero fixed tuple the fraction of squared norm captured thus tends to
$$
 \frac{\sum_i|\langle\Omega,\xi_i\rangle|^2}
      {\sum_i\|T(b)\xi_i\|^2}\; .
 \tag{5}
$$
For a single earlier field one may use any unit vector in the first-slot space, varying with $q$. The spectator may be a later Wilson list. If it has zero mean and nonzero vector, the fraction tends to zero. For an uncentred spectator the numerator sees precisely its vacuum part. This conclusion uses no assumption of a unique invariant vector for translations. The distinguished line here is the span of the empty list.

## 3. The upper estimate by weight of the spectator

Suppose $1\leq w\leq d$ is an occupied weight. For any fixed $D$ and every $\eta>0$,
$$
 \|P_D(u)\mathcal B_q(1-P_{w-1}(b))\|
               \leq C_{\eta,D,a,w,b}\,r^{w-\eta}\; .
 \tag{6}
$$
The projections on the two sides of this expression act in different spaces. The right projection is on tuples at the later margin. The assertion is an operator bound.

By (1) and adjunction it suffices to bound $1-P_{w-1}(b)$ applied to the vectors of the pairs $A_{i,q}^\sharp(be)C((b+r)e)$, where $[C(ue)]$ is a unit single through $D$. The coefficients in the scaling columns of both slots are bounded uniformly, as in Section 1. The same input at positions $r,2r$ has bounded norm by the separated joint scaling limit at a fixed window. Use [the estimate through weight $w$](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) for the pair translated from $r,2r$ to $t,t+r$ with $r\leq t\leq b$. If $v(t)$ is that translated pair, it gives
$$
 \|(1-P_w(t))v(t)\|
          \leq C q^{P_0}(r/t)^{w+1/4}\; .
$$
The bound extends down to $t=r$ at fixed weights by the initial bound and contractivity for the bounded range of ratios. Only a fixed $w$ is required here. Thus even an exponent $P_0$ depending on $w$ suffices in this step.

To remove exactly the weights below $w$, take a large fixed dilation $A=L^l$. With $0<\gamma<\min(\eta,1/2)$ use the second line of [the two heat estimates](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) on $V_w(t)\ominus V_{w-1}(t)$ with factor $A^{-w+\gamma}$. That argument uses just fixed-window two-point limits, choosing $A$ large first, and holds with any such $\gamma$. If $e(t)=\|(1-P_{w-1}(t))v(t)\|$, the exact mapping of each lower subspace by heat translation gives
$$
 e(At)\leq A^{-w+\gamma}e(t)+C q^{P_0}(r/t)^{w+1/4}\; .
$$
Iterating from $t=r$ up to a small fixed time gives $C q^{P_0}r^{w-\gamma}$ by a geometric sum. Use contractivity and the mapping of the lower subspace for the final bounded change up to $b$. Absorb the polynomial in $q$ by taking $\gamma<\eta$. This proves (6). In particular it does not require moving the output cutoff with $q$.

## 4. A lower estimate on each finite part

For each occupied weight $w$ including zero there is a fixed $c(a,w)$ such that for every $D\geq c(a,w)$ and every $\eta>0$,
$$
 \|P_D(u)\mathcal B_q\xi\|\geq
          c_{\eta,a,w,b}\, r^{w+\eta}\|\xi\|
         \qquad\big(\xi\in V_w(b)^I\big)
 \tag{7}
$$
for all sufficiently large $q$. Here the constant on the right is strictly positive. A sufficient choice is the maximum of $a$ and
$$
 \big(\lfloor a/2\rfloor+\lfloor w/2\rfloor\big)
       \big(8+2\max(0,a-2)+\max(0,w-2)\big)\; .
$$

**Proof.** The earlier fields in this argument are already normalised at the ultraviolet scale. Thus one may use [Section 5 of the probe proof](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) directly with $m=d=w$ in its notation. That section gives an exact low projection, not merely a limit of the low projection. Its proof allows every sufficiently small positive $\epsilon$ in the two heat estimates by increasing the fixed dilation. The input family $A_{i,q}^\sharp$ is obtained from the full scaling basis through $a$ by a uniformly bounded change with uniformly bounded inverse. The matrix transport in the probe proof therefore gives, for any desired tuple $y\in V_w(b)^I$, a field $C_q$ through the displayed bound with
$$
 \begin{aligned}
 \big(P_w(b)[A_{i,q}^\sharp(be)C_q((b+r)e)]\big)_i&=y\;,\\
 \|[C_q(ue)]\|&\leq C_\eta r^{-w-\eta}\|y\|\; .
 \end{aligned}
 \tag{8}
$$
In the second line use the first bound of (8) of the probe proof. Its factor is $s_*^w(b/(s_*r))^{w+\epsilon}$ with $s_*\geq1$, and the conversion from the scaling probe coefficients to the vector norm at $u=r/2$ is bounded. For $w=0$ one can also use (4). This step is the only use of the longer-period comparison in the singular value lower estimate.

Pair (8) with $\xi\in V_w(b)^I$ and take $y=\xi$. By (1) the result is $\langle[C_q(ue)],\mathcal B_q\xi\rangle=\|\xi\|^2$. The test belongs to $V_D(u)$. Cauchy–Schwarz gives (7). $\square$

There is also a useful version for an arbitrary fixed spectator vector. Suppose $\xi$ is a fixed tuple, $P_{w-1}(b)\xi=0$ and $P_w(b)\xi\ne0$. In (8) use $y=P_w(b)\xi$. The second line of (8) in the probe proof, with $m=d=w$, bounds the part complementary to $V_w(b)^I$ by $C s_*^{-1}(s_*r/b)^{1-2\epsilon}\|y\|=o(1)\|y\|$. The pairing therefore tends to $\|y\|^2$. Together with (6) this gives
$$
 \|P_D(u)\mathcal B_q\xi\|=r^{w+o(1)}
$$
for every fixed $D\geq c(a,w)$. For $w=0$ use (4). If every visible coordinate of $\xi$ is zero, (6) gives decay faster than any fixed power for each fixed $D$. These statements can use a fixed Wilson spectator, with $w$ determined by its first nonzero single-field pairing at $b$.

## 5. The spectrum of the finite Gram comparison

Let $W_{a,d}(u,b)=\mathcal B_q(V_d(b)^I)$. This is the span of all products with weights through $a,d$ at the two times $u,u+2b$. Equip this span with its actual Hilbert norm. For a fixed $D\geq \max_{w\leq d} c(a,w)$ let $\lambda_j(q)$ be the eigenvalues in decreasing order of the squared projection form relative to the full Gram form on this span,
$$
   v\longmapsto\|P_D(u)v\|^2\;,\qquad
   v\longmapsto\|v\|^2\; .
$$
Equivalently they are the squared singular values of the restriction of $P_D(u)$ to the input span. Put $s_w=\dim\mathscr P_w$ and $s_{-1}=0$. For each occupied weight $w\leq d$ one has
$$
 \boxed{\displaystyle
 \lambda_j(q)=r^{2w+o(1)}
            \qquad (I s_{w-1}<j\leq I s_w)\; .}
 \tag{9}
$$
The $I$ entries for $w=0$ are exactly one since $D\geq a$ and taking the vacuum at the later slot gives those single fields themselves.

Indeed (3) bounds the input Gram form above and below by the tuple norm squared with fixed constants on $V_d(b)^I$. On its subspace $V_w(b)^I$ of dimension $I s_w$ the lower estimate (7) applies. On the subspace orthogonal to $V_{w-1}(b)^I$ in tuple coordinates, of codimension $I s_{w-1}$, (6) applies. The two min–max bounds and arbitrary $\eta>0$ prove (9). The argument allows cancellations between different products and includes all derivative and colour coordinates of the given finite spaces.

For example at $a=d=4$ the first-slot space has dimension $I=22$ for the simple Lie algebra in P. There is the identity and there are 21 symmetric bilinears of the six curvature components. For $D\geq64$ the formula above gives 22 unit eigenvalues and $22\cdot21$ eigenvalues of order $r^{8+o(1)}$. This particular cutoff is only sufficient. The two placements have fixed gap $2b$. The scaling is in the **distance of the first point to the mirror**.

At every fixed positive margin the [detection argument](OPE_FINITE_SEPARATION.md) gives strictly positive recovery on finite systems for a suitable output weight. Equation (9) explains why one cannot simply take its constant uniform as the first point approaches the mirror. Even if the infinite series is exact for every $u>0$, a centred later field has zero limiting recovered fraction at **every fixed** $D$ by (4). The order of these two limits therefore matters. This is no contradiction with [joint ultraviolet saturation](OPE_UV_PROJECTION.md), where the gap between the insertions tends to zero together with the mirror distance.
