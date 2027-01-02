# Leading OPE coefficients with fixed physical witnesses

In [the joint ultraviolet projection](OPE_UV_PROJECTION.md) the distances both within the pattern and to the reflection plane tend to zero. Here we keep the **witness distance fixed**. The coefficients at each fixed weight have a limit after a finite change to the scaling coordinates of P. The limit uses the Taylor expansion of the uncontracted legs about the centre. The orthogonal expansion in ball coordinates in [the joint-limit calculation](OPE_UV_COEFFICIENTS.md) answers a different question.

This is a proposed consequence of the finite-grid comparison in [the margin argument, Sections 2 and 4](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval) and its [estimate (11)](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index). It uses the linear propagation behind [the simultaneous probe argument](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix). In particular the comparison over increasing periods and the output-independent exponent of the scale-index loss still need independent scrutiny. Fixed-window convergence alone does not give the result.

## 1. Which coefficients have a limit?

Work in units $u=1$, write $r=L^{-q}$ and choose a centre $x$. In the infinite-volume reflection space take $x=be_0$ with **fixed** $b>0$. Take a fixed finite labelled pattern $X_q(x)$ at $x+r z_i$ and on $x+r C_j$, with the compactness, separation and native hypotheses of [the joint moment calculation](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). Use the point rows $Z_q^{[d_i]}(A_i)$ defined there for fixed Maxwell polynomials $A_i$ in their input columns. Bounded varying coordinates are also allowed, comparing with the corresponding free expressions at that scale. On a contour use
$$
 X_q(C_j)=-\frac{2\nu q}{\kappa_{\pi_j}}
        (w_{\pi_j}(x+r C_j)-S_*(w_{\pi_j}(x+r C_j))1)\; .
$$
Use exactly the same numerical subtraction on every observation period when comparing calibrations. In a mixed pattern use retained point positions or the additional [moving-root estimates](OPE_UV_MOVING_POINTS.md). The proof includes any fixed number of each kind of input. All output truncations in the following are fixed before $q$ increases.

Let $\Pi_D^{\,b}X_q$ be the physical field through weight $D$ at the centre representing the orthogonal projection of the product in that state. Equivalently solve the finite moment equations with the reflected single labels at distance $2b$ from the centre. Use the full basis through $D$, writing
$$
 \Pi_D^{\,b}X_q=Z_q^{[D]}\big(c_{D,q}^{\,b}\big)\; .
 \tag{1}
$$
The row map in (1) is from Maxwell coordinate polynomials to the physical column. It is fixed by the construction at the scale $r$, even when it is evaluated at a macroscopic time. No inverse of a scalar running coupling has been substituted for this matrix.

Define $\mathcal F_{\leq D}(X)$ as a polynomial on the Maxwell solution jets at the centre by the following rule.

1. In the scaled pattern replace a point by its single Wick polynomial and a centred loop by the colour sum of two normally ordered circulations. Use the normalisations of [the joint limit, equations (1)–(3)](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule).
2. Perform every partial pairing **between distinct slots**, taking the actual separated Maxwell contractions, with their colour sums and multiplicities. No self-contraction of an individual input is taken.
3. In the remaining legs evaluate the same polynomial Maxwell background at the given positions, differentiating it for derivative legs and integrating its potential along the paths for circulations. In the coordinates of [P, Section 3.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L190) this means the free polynomial potential $\sum_{l<D}a_l$, without the nonlinear particular solutions. Keep the sum through weight $D$ about the chosen centre. The empty remainder gives the scalar one.

All intermediate legs are contracted in a single invariant tensor. The resulting expression lies in $\mathscr P_D$. Write $\mathcal F_w$ for its exact-weight component. We claim
$$
 \boxed{\displaystyle
    c_{D,q}^{\,b}=\mathcal F_{\leq D}(X)+o(1)\; .}
 \tag{2}
$$
For fixed projection measurements on the reference torus the conclusion holds in the same coordinates by Section 4 below. This use of fixed physical tests is essential in distinguishing (2) from a projection in the scaled half-space.

## 2. Matching at an intermediate distance

Let $v_q(t)$ be the pattern vector with centre $te_0$. It is defined for $t\geq c_X r$ with $c_X$ sufficiently large for the compact window. Let $U_q(t)$ be the column of vectors of $Z_q^{[D]}$ there, and $P_D(t)$ project onto its range. Both the pattern and each column translate by $T(t'-t)$ for $t'\geq t$. Use the same scaling matrices for all these times.

The comparison of [the margin argument, equation (9)](OPE_MARGIN_TRANSFER.md#4-a-fixed-number-of-output-fields-at-the-intermediate-scales) gives for some $\delta>0$, $s_*=\lfloor q^\delta\rfloor$ and $t_*=s_*r$, a vector $y_q$ such that
$$
 \begin{aligned}
 y_q&=\mathcal F_{\leq D}(X)+o(1)\;,\\
 \|v_q(t_*)-U_q(t_*)y_q\|&\leq C s_*^{-D-1}\;,\\
 \|U_q(t_*)z\|&\geq c s_*^{-D}|z|\; .
 \end{aligned}
 \tag{3}
$$
We spell out how the first line is obtained. Use the finite-grid Gaussian at $p=q+O(\log\log q)$, with $R=L^{p-q}\asymp(\log p)^4$. Perform the internal Wick contractions of the pattern on that grid. In every free leg insert the sampled potential $R^{-1}A(\,\cdot\,/R)$ in relative grid coordinates based at the centre. At each point endpoint a curvature of ordinary Taylor order $j$ in the spatial displacement carries a factor $R^{-2-j}$. The endpoints from contracted edges and the prescribed polynomial background enter the **same polarised Wick reading**. Thus (5) of [the joint calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop) selects the desired jet at the displaced point. Contributions from higher orders at a vertex are down by at least one inverse power of $R$. For contour legs the unpaired circulation tends to the line integral of $A$ and the local correction rows gain an inverse power of $R$ as in [the contour calculation](OPE_UV_MOMENTS.md#3-the-scalar-quadratic-term-of-a-contour). The remaining scalar coefficients in the loop conversion are kept during the finite comparison and have the limits in [its Section 6](OPE_UV_MOMENTS.md#6-returning-to-the-original-wilson-normalisation). The reading of the output columns on the same finite grid is the identity through $D$ up to negligible tails. This proves the first line for the matched vector, including the identity component.

For the second line one uses the exact finite-grid $y_q$, since convergence to the first line need not have a power rate. The matched squared error starts at order $s^{-2D-2}$ in the analytic expansion in $1/s$. The absolute comparison error is $O(p^{-\eta})$ for $s\leq p^{\delta_1}$, with $\eta,\delta_1>0$ at the finite list in use. For the third line multiply each output column by $s^{w}$ in its prescribed weight $w$. The Gram calculation of [the probe argument, equation (7)](OPE_POLYNOMIAL_PROBES.md#4-constructing-the-comparison-at-a-growing-margin) gives a positive limiting matrix at $s=s_*$. Choose $\delta<\delta_1$ with $\delta(D+1)<\eta/2$ for all these comparisons.

If the scaled pattern initially extends across $t=0$ when its centre is at $r$, use a larger fixed integer starting margin $c_Xr$. One may equivalently scale all positions by the pattern translated by $(c_X-1)e_0$ for the initial estimates. In the expansion in inverse margin this is a bounded offset. The Gaussian reading in (3) is always about the actual centre of the cluster. The lower limit on $s$ can be increased by any fixed constant.

## 3. Why the match survives translation to $b$

The following step is needed because $U_q(b)$ may have a very small least singular value. A simple contraction estimate on the error at $t_*$ followed by inversion at $b$ would not suffice.

Write $R(t)=(1-P_D(t))v_q(t)$. Take $0<\epsilon<1/4$. Use the input-dependent exponent $P_0$ of [the fixed-order remainder bound](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index). After the choice of $\delta$ in Section 2 choose an auxiliary weight $H_*>D+1$ such that
$$
 \delta(H_*+1/4-D-1)>P_0+1\; .
$$
The high remainder is bounded by $C q^{P_0}(r/t)^{H_*+1/4}$ on $t_*\leq t\leq b$. This step needs no comparison on a growing period at weight $H_*$. Use the fixed-window heat estimates [of the probe argument, equation (9)](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) with a large fixed dilation $A=L^l$. The inverse between the low spaces through $D$ costs at most $A^{D+\epsilon}$ per step. On the quotient between $D$ and $H_*$ the forward heat map followed by removal of the low space costs at most $A^{-D-1+\epsilon}$. For the variables $t_i=A^it_*$ this gives
$$
 \|R(t_{i+1})\|\leq A^{-D-1+\epsilon}\|R(t_i)\|
                  + C q^{P_0}(r/t_i)^{H_*+1/4}\; .
$$
Stop at a small fixed margin and use a final bounded change of time to $b$. From (3) and the geometric sum,
$$
 \|R(t_i)\|\leq C s_*^{-D-1} A^{-i(D+1-\epsilon)}\; .
 \tag{4}
$$
The last incomplete change costs only a fixed constant. In particular the norm of the remainder at $b$ is $O_{D,b,\epsilon}(r^{D+1-\epsilon})$.

Let $J(t',t)$ be heat translation restricted to the low single-field spaces, and write $l(t)=P_D(t)v_q(t)$. The identity $U_q(t')=J(t',t)U_q(t)$ and the projected evolution imply
$$
 \left\|J(b,t_*)^{-1}l(b)-l(t_*)\right\|
   \leq C s_*^{-D-1}
              \sum_{i\geq0}A^{(i+1)(D+\epsilon)-i(D+1-\epsilon)}
   \leq C' s_*^{-D-1}\; .
$$
Indeed at each step the only new low term is the low projection of the previous complementary vector translated to the next time. Pull each such term back only through the preceding steps. Equations (1) and (3) now give
$$
 \|U_q(t_*)(c_{D,q}^{\,b}-y_q)\|\leq C s_*^{-D-1}\;,\qquad
 |c_{D,q}^{\,b}-y_q|\leq C' s_*^{-1}\; .
 \tag{5}
$$
This proves (2), with no inversion at the fixed physical margin in the last inequality. The conclusion is uniform on compact sets of fixed strictly positive $b$. No bound on the growth of the constants with $D$ is being used.

## 4. Reference witnesses and the individual weight blocks

Take any fixed physical basis through $D$. The auxiliary RG match at the fixed end is independent of the observation period, with the same numerical input coefficients and original denominator. For the present scaling inputs its terminal units before the last power of the distance ratio cost at most a fixed power of $q$, as in [the margin proof, Section 5](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index). The unrefined fixed-order rate therefore gives $C q^C r^{D+1/4}$ for the error against each of the finitely many fixed witnesses on the reference torus and likewise in the infinite-volume state. The constants here may depend on $D$. This comparison uses [the cell estimate with the same matched combination](OPE_RG_CONSTRUCTION.md#11-matching-testing-and-the-order-of-limits), not merely the bound for the best projection in each state separately. Take common accumulation points at fixed scale if the auxiliary coefficients have no specified limit. Invert each fixed physical Gram matrix. The resulting two projected physical columns differ in fixed coordinates by $O(q^C r^{D+1/4})$.

The inverse change from fixed coordinates to $Z_q^{[D]}$ costs at most $C_\epsilon r^{-D-\epsilon}$ for every $\epsilon>0$ by [the input Gram comparison](OPE_POLYNOMIAL_PROBES.md#6-returning-to-the-original-fields). Thus for $\epsilon<1/4$ this difference is $o(1)$ in the scaling coordinates. This proves (2) for [the reference measurements](OPE_YM4.md#3-one-coefficient-system-for-every-truncation). More generally the same reasoning applies for fixed tests if their finite matrix is invertible and the same moment estimate holds for the chosen witnesses.

For a formula in terms of individual weight blocks, use at every weight $w\leq D$ the rows of exact weight $w$ from the full scaling basis $Z_q^{[w]}$. This gives a nested column denoted by $\widetilde Z_q$. Its change from $Z_q^{[D]}$ tends to the identity. Indeed the two choices for a homogeneous label have the same limiting free vector in the joint two-point calculation, also for their mixed Gram entry. Their difference at time $r$ has norm $o(1)$, and the full-column Gram lower bound at that time bounds the coordinate difference by $o(1)$. This comparison is made at a shrinking margin **before** using the resulting change of basis at fixed physical distance. No rate of convergence of this change is needed.

Let $\Phi_{w,j}$ be the fixed reference orthonormal fields of the main note, and let $R_{q,w}$ be the square matrix of the exact weight-$w$ coordinates of the weight-$w$ columns of $\widetilde Z_q$ in this basis, with columns indexed by the prescribed Maxwell basis. For the coefficient vector $C_X^w$ of [the main note, equation (6)](OPE_YM4.md#3-one-coefficient-system-for-every-truncation), the consequence is
$$
 \boxed{\displaystyle
       R_{q,w}^{-1} C_X^w(r)=\mathcal F_w(X)+o(1)\; .}
 \tag{6}
$$
Apply (2) with truncation **exactly $w$**. Lower columns have no component of weight $w$, and changing from the whole scaling basis to the nested one costs $o(1)$ at this fixed bound. The left side uses the actual measured coefficients, which are independent of any later truncation. The choice of truncation in this proof avoids dropping lower-weight coordinates of fields above $w$.

For each $\epsilon>0$ and fixed $w$ the bounds on the block are
$$
 c_{\epsilon,w}\,r^{w+\epsilon}|z|
       \leq |R_{q,w}z|\leq C_{\epsilon,w}\, r^{w-\epsilon}|z|\; .
 \tag{7}
$$
The inverse bound follows from the preceding full-column inverse estimate at weight $w$ by triangularity. For the upper bound the initial vector at time $r$ has bounded norm. Use the quotient heat estimate of [the probe argument](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) from weight $w$ modulo weights below $w$ with a fixed large dilation and exponent $w-\epsilon$. At each step remove the lower components, which remain in the lower space under subsequent heat translation. At a fixed margin the norm on the quotient is equivalent to the exact-weight coordinate norm. The constant column is immediate. The physical basis change from any one fixed positive margin to the reference torus on the same finite space has fixed norm. This proves (7). In particular, if $\mathcal F_w(X)\ne0$ for a fixed input, the Euclidean norm of the exact weight-$w$ block is $r^{w+o(1)}$. A zero free coefficient states only that (6) tends to zero. It does not exclude logarithmically smaller terms at the same weight.

## 5. Two explicit expansions

**One centred Wilson loop.** For an increasing pair $I=(\mu,\nu)$ put $s_I(C)=\oint_C z_\mu\,dz_\nu$. Write $J_l^\alpha(C)=\oint_C a_l^\alpha$ for the circulation of the homogeneous potential of degree $l$, of weight $l+1$. For the centred normalisation of Section 1 there are no internal pairs in a single slot. In the polynomial reading,
$$
 \mathcal F_w(X(C))=
   \sum_{\alpha}\ \sum_{\substack{l,k\geq1\\l+k+2=w}}
                            J_l^\alpha(C)J_k^\alpha(C)\; .
 \tag{8}
$$
In particular the scalar reading vanishes and the weight-four reading is $\sum_{\alpha}(\sum_I s_I(C) F_I^\alpha)^2$. At fixed witness distance the area in (8) is that of the original scaled polygon. The [area after mapping to the ball](OPE_UV_COEFFICIENTS.md#4-a-centred-wilson-loop-insertion-through-weight-four) belongs to the projection with a reflection distance of order $r$.

For W's uncentred character the positive-weight right hand side of (6) must be multiplied by $-\kappa_\pi/(2\nu q)$, including that multiplier on the error. For reference-mean division divide it further by the reference mean of $w_\pi$. These statements follow by linearity since changing the scalar subtraction only changes the identity coefficient. For several uncentred characters expand over subsets before using (6).

**Two curvature squares.** In scaling coordinates take the prescribed bilinears $B_{II}$ at $z$ and $B_{JJ}$ at zero, with $z\ne0$. Write $D_{IJ}(z)$ for the kernel of [P, line 1681](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1681) and $F_I^\alpha(z)$ for the curvature of the polynomial Maxwell background. In the corresponding scaling rows the full reading through $D$ is
$$
 \begin{aligned}
 R_{\leq D}\Bigg[
  2\dim\mathfrak g\,D_{IJ}(z)^2
   &+4D_{IJ}(z)\sum_\alpha F_I^\alpha(z)F_J^\alpha(0)\\
   &+\sum_{\alpha,\beta}F_I^\alpha(z)^2 F_J^\beta(0)^2
                  \Bigg]\; .
 \end{aligned}
 \tag{9}
$$
The factors two and four count the complete and single cross pairings. Expand each polynomial at $z$ in powers of $z\cdot\partial$ about zero with the Taylor factorials. Thus the second term starts at weight four and the third at weight eight. When a coordinate component is forbidden by the equations or the covariance, the corresponding coefficient can vanish.

Equations (8)–(9) describe leading terms in specified **running coordinates**. To use fixed physical polynomial inputs, first expand them in their finite scaling bases and restore the actual coordinates multilinearly. Uniform additive $o(1)$ errors on bounded columns cannot in general be multiplied by unbounded changes of basis without retaining their norms. These formulae do not identify the unscaled interacting three-point functions with free Wick contractions, or prove convergence of the series in $w$ at fixed $r$.
