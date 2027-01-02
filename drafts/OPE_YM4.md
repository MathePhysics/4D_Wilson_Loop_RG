# The asymptotic operator product expansion for YM₄

The aim is to replace a shrinking pattern of renormalised gauge-invariant polynomials and Wilson loops by finitely many local fields to **any prescribed power of its diameter**. The number of insertions and their polynomial degrees are arbitrary and finite. First fix the desired accuracy and the truncation. Remove the lattice cutoff at distinct positions, take the chosen periodic limit if required, and only then shrink the pattern. The coefficient functions retain their full scale dependence.

[Section 2](#2-statement-and-meaning-of-the-error) gives the remainder and the choice of truncation. [Section 3](#3-one-coefficient-system-for-every-truncation) measures all coefficients on one reference torus. We use the [four main manuscripts](OPE_RG_CONSTRUCTION.md#1-which-construction-is-being-used) and the [polynomial construction](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex) (P). The new analytic argument for products is in [the fixed-order RG proof](OPE_RG_FUSION.md), with details of [regrouping](OPE_REGROUPING.md) and [comparison across periods](OPE_PERIOD_COMPARISON.md). [Section 4](#4-deducing-the-ope-from-the-local-estimate) transfers the estimate to the measured coefficients.

The [coefficient calculations](OPE_COEFFICIENTS.md) include a small loop, a reflected pair and mixed products. The [connected expansion](OPE_CONNECTED.md) gives the subtractions for arbitrary lists. [Factorisation](OPE_FACTORISATION.md) and the [multiscale estimate](OPE_MULTISCALE.md) treat nested clusters and unequal point separations. The [Wilson output formula](OPE_WILSON_OUTPUT.md#3-replacing-a-cluster-by-a-sum-of-single-wilson-loops) realises a finite approximation by single contours and the identity.

## 1. The question

Let two points approach each other in the presence of other fields. We want coefficients measured once, without those other fields, such that
$$
 F_A(x+z) F_B(x)
   \sim \sum_{d,\lambda} C^{d,\lambda}_{AB}(z)\,\Phi_{d,\lambda}(x).
$$
For loops there are two related questions. One can shrink a loop to produce a series of fields at its centre. One can also shrink a pattern of several disjoint loops, possibly together with points. The second question includes contractions between loops. Even the coefficient of the identity need not be the product of the individual coefficients. We treat both questions. We keep the shapes fixed in units of the shrinking length. A loop of fixed diameter with two approaching strands is a different problem.

We use the gauge-invariant curvature jets modulo the field equation as in [P, Section 3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L186), retaining total derivatives. A curvature has weight two and a derivative adds one. Write $\mathscr P_D$ for the resulting real space through weight $D$, including $1$. Use the simultaneous physical column $F_K$ of [P, Sections 10 and 13.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1980), with its full lower-weight mixing. Complex coefficients are allowed by linearity. We take the continuum limit before the short-distance limit. The expectation on a torus of period $T_s=2uL^s$, $s\geq0$, is denoted by $S^{(s)}$, and the common periodic limits by $S$. We do not assume uniqueness of $S$.

The scale is $r=u\rho$, $0<\rho\ll1$. We give bounds in units $u=1$. Equivalently multiply each input and output field of weight $d$ by $u^d$, and divide all lengths by $u$. Consider one of the following products $X_\rho(x)$.

* Take any fixed finite list of point fields at $x+r z_i$, with the $z_i$ in a bounded set and mutual distances bounded below by a fixed positive number. The dilation parameter is continuous in this case.
* At $r=h_Q=uL^{-Q}$ include any fixed finite list of Wilson loop insertions on $x+r C_j$, where the $C_j$ are simple contractible coordinate polygons on the unit grid. Use fixed admissible shapes, representations and permitted levels of [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L100). The loops are mutually disjoint and any point insertions stay a positive distance from them in template units. Distances to loops mean distances to the curves. A filling is not needed. Use native placements, with $x$ the translated grid origin. We can take a finite menu of such patterns.

For a loop use its bare character divided by its mean on $T_0$ at the same cutoff, denoted $\mathcal L_{C,K}$. Thus in continuum correlations this is W's divided insertion $w_\pi(x+rC)$ divided by $m_C(Q)=S^{(0)}(w_\pi(rC))$. The divisor cancels in the ratio. Use the complex mean before taking components. It is nonzero for all sufficiently large $Q$ by [P, Sections 5.5 and 24.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). Results for W's original normalisation are obtained by multiplying both coefficients and errors by $\prod_j m_{C_j}(Q)$. The one-template comparison in [P, Appendix A](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3543) gives $m_C(Q)\to1$ for the fixed admissible contractible templates there. Fix the finite representation list, with conjugates, before choosing the common block as in [P, Theorem 19.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2523).

Put $\sigma=\sum_i d_i$ over the **point** slots. Reference-divided loops cost weight zero. Numerical prefactors on the whole product must be restored afterwards. In particular a difference of loops divided by $r^4$ has an additional cost $r^{-4}$.

## 2. Statement and meaning of the error

There is a single filtered basis $\Phi_{d,\lambda}$ with $\Phi_0=1$ and coefficients $C_X^{d,\lambda}(\rho)$ independent of the truncation, the observation volume and the spectator list. The scale and the dimensionless pattern, including its orientation, are arguments of the coefficients. For every fixed integer $D\geq0$ put
$$
 R_D(X;\rho,x)= X_\rho(x)-
      \sum_{d\leq D,\lambda} C_X^{d,\lambda}(\rho)\,\Phi_{d,\lambda}(x).
 \tag{1}
$$
A linear combination of alternatives is always evaluated by linearity, with the alternatives at this one slot never multiplied together.

**Asymptotic OPE at fixed order.** For each $\epsilon>0$ and each fixed $d$,
$$
 |C_X^{d,\lambda}(\rho)|\leq C_{X,d,\epsilon}\rho^{d-\sigma-\epsilon}.
 \tag{2}
$$
For every fixed finite list $Y$ of ordinary spectators at mutually separated points away from $x$, we have
$$
 \left|S^{(s)}\big(R_D(X;\rho,x)\,Y\big)\right|
       \leq C_{X,Y,D,\epsilon}\rho^{D+1-\sigma-\epsilon}.
 \tag{3}
$$
The empty spectator list is allowed. The same estimate holds in the common periodic limits. The constants are uniform on compact separated windows in the stated geometry, with a fixed bound on the rescaled cluster and lower bound on its internal separations. Fixed disjoint native Wilson spectators are treated in [the RG note, Section 7](OPE_RG_FUSION.md#7-fixed-wilson-spectators), with the placement and volume qualifications there.

There is a stronger version at an intermediate distance. For a cell of side $b$ as in [P, Section 9](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1292), put the cluster well inside the cell and use the reflected root $\mathfrak n_{K,T,b}$ of P. Use the cutoff representatives with the numerical continuum coefficients of (1). For $C_X' \rho\leq b\leq b_0$, with $C_X'$ sufficiently large for the fixed choices and $b_0$ fixed small, the cell estimate is
$$
 \limsup_{K\to\infty}\mathfrak n_{K,T,b}
          \big(R_{D,K}(X;\rho,x)\big)
 \leq C_{X,D,\epsilon}\rho^{-\sigma-\epsilon}
                       (\rho/b)^{D+1}.
 \tag{4}
$$
The upper limit is at each fixed geometry. A subcell of comparable compatible width is understood for a general interior centre. The factors in this bound can be taken uniformly in $T\geq T_0$ along the permitted periods. For any fixed number of copies in disjoint cells the mixed chessboard inequality gives the product of the corresponding bounds. At fixed positive Euclidean time buffers it also bounds the difference of the corresponding interval operators by the argument of [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417) and [I, Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1152). For the product use one enclosing interval and, at fixed $\rho$, first approximate its distinct point insertions by their separated loop lists. The Gram and cell comparisons apply to the whole finite list in that interval.

### Choosing the order

Write $d_+(D)$ for the least occupied weight strictly greater than $D$. In (3) and (4) one may replace $D+1$ by $d_+(D)$. Apply the same estimate through $d_+(D)-1$. The sum in (1) is unchanged since the intervening grades are empty.

For a desired absolute remainder $o(\rho^N)$ take any fixed $D$ with $d_+(D)>\sigma+N$ and choose $\epsilon$ smaller than this strict gap. For integer $N\ge0$ the choice $D=\sigma+N$ always suffices. In particular
$$
 \lim_{\rho\downarrow0}\rho^{-N}
 \left[S(X_\rho(x)Y)-
  \sum_{d\le \sigma+N,\lambda} C_X^{d,\lambda}(\rho)
                        S(\Phi_{d,\lambda}(x)Y)\right]=0\;.
$$
The limit is uniform on the stated compact windows and follows the allowed sequence for loops. The same statement holds at fixed period. A prefactor of order $\rho^{-k}$ increases the required accuracy by $k$.

There is also a [direct proof with P's original rates](OPE_RG_FUSION.md#arbitrary-accuracy-with-the-original-rates-of-p). For $m$ point inputs it gives $o(\rho^N)$ through $\sigma+N+\lceil m/6\rceil$. Thus achieving arbitrary accuracy already follows from the cluster estimates with the original rates. The sharper decay in (3) specifies the gain at each grade.

* For a pattern consisting only of loops the identity alone gives error $O_\epsilon(\rho^{4-\epsilon})$ since the nonconstant weights start at four. For a single reference-divided loop its coefficient is exactly one. For a pattern it is the reference moment of the whole pattern.
* For two weight-four fields, keeping weights through eight gives error $O_\epsilon(\rho^{1-\epsilon})$. This resolves the bounded terms as well as the singular ones. Shrinking reference-divided loops alongside them leaves the same weight count.

These are bounds on the exact coefficient functions and their remainders. There is no expansion in the coupling here. The constants may depend on every fixed order and list. The argument never takes $D\to\infty$ at a fixed separation.

## 3. One coefficient system for every truncation

The choice of the witnesses matters. Inverting a different square matrix at each weight need not leave the coefficients of the lower fields unchanged. A reflected pairing gives nested projections.

Choose a coordinate time normal $e$ and let $\Theta$ act by the corresponding reflection on a label and complex conjugation on coefficients. Work first over the reals. On $T_0$ use
$$
 (A,B)_* = S^{(0)}\big((\Theta A)(u e) B(0)\big).
 \tag{5}
$$
We use the customary notation in which a reflected label is placed at the indicated site. The two positions are half a period apart. The pairing includes the constant.

**Why the same displacement works in every grade.** For any nonzero real $A$ the reflected diagonal $g_A(t)$ at displacement $t e$ is nonnegative on $0<t<2u$. Reflection positivity and translation invariance give
$$
 |g_A((s+t)/2)|^2\leq g_A(s)g_A(t)
$$
by placing the two tests at distances $s/2,t/2$ from the mirror. If $g_A(t_0)=0$, the inequality gives zero throughout $(t_0/2,(t_0+2u)/2)$. Iterating fills $(0,2u)$. This contradicts [P, Proposition 13.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1788) at the separation for that finite filtration. For an inhomogeneous label use positivity of the connected pairing modulo constants and add the square of the mean. Nonzero constants have positive norm. Thus (5) is positive definite on every finite filtration. Symmetry follows from the same reflection. No uniform lower bound in the weight is needed.

Orthogonalise a fixed ordered basis by increasing weight, starting with $1$. The resulting fields $\Phi_{d,\lambda}$ are linear combinations of the given fields of weights at most $d$. Their highest-weight classes form a basis in the graded quotient. We fix their signs and the ordering once. A change of reference basis is a finite triangular transformation at each grade. The basis uses the chosen time direction, so a geometric symmetry moving that direction transports the prescription as well.

For the cluster centred at zero define
$$
 C_X^{d,\lambda}(\rho)=
 S^{(0)}\big((\Theta\Phi_{d,\lambda})(ue)\,X_\rho(0)\big).
 \tag{6}
$$
Use translation for other centres. The spectator in (6) stays outside every sufficiently small cluster, simultaneously for all grades. These numbers exist by P's point and mixed theorems. In the original physical column, for any basis $F_a$ through $D$, the same finite projection has coordinates
$$
 G_{ab}=S^{(0)}((\Theta F_a)(ue)F_b(0)),\qquad
 v_D=G^{-1}\big(S^{(0)}((\Theta F_a)(ue)X_\rho(0))\big)_a.
 \tag{7}
$$
In complex coordinates (5) is sesquilinear and the tests are conjugated on the left. The truncation independence refers to (6) in the orthogonal basis. Re-expanding successive truncations in the original basis can change lower coordinates. No quotient by vacuum means is taken. In particular $C^0_X=S^{(0)}(X_\rho)$.

## 4. Deducing the OPE from the local estimate

Write $\Pi_D X$ for the finite sum in (1). The [RG estimate](OPE_RG_FUSION.md#6-testing-the-difference-in-a-cell) gives a cutoff-dependent combination $F_K(v_{D,K})$ of weight at most $D$ with the bound (4) for the difference from the cluster. Its coefficient vector is common to all observation periods. At a fixed margin on $T_0$ test this difference against each witness in (6) using the mixed cell inequality. The matrix on the cutoff fields tends to the identity in the orthonormal basis. The readings on the cluster converge to (6) at each fixed $\rho$. Inverting the matrix at late cutoffs therefore gives
$$
 \limsup_K |v_{D,K}-C_X^{\leq D}|
       \leq C_{D,\epsilon}\rho^{D+1-\sigma-\epsilon}.
 \tag{8}
$$
This also bounds the coordinates at fixed $\rho$ without requiring convergence of $v_{D,K}$ itself. In a cell of width $b$ a unit field in this finite basis costs $C_{D,\eta} b^{-D-\eta}$ in cutoff upper limit by [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163). For $0<\eta<1$, multiplying (8) by this cost fits (4), since $b^{1-\eta}$ is bounded. This proves (4) for the actual continuum coefficients and hence (3) for fixed point spectators.

For $d>0$, $\Theta\Phi_{d,\lambda}$ at $ue$ annihilates $\Pi_{d-1}X$. Apply (3) at $D=d-1$ with this witness to get (2). For $d=0$ use the bound on the grouped insertion at its joining grid in the RG proof. Shorten a reflected array with a fixed number of copies about the whole cluster at side $B\rho$. The terminal counts at the joining grid are bounded, and the pressure costs at most a power of $1+|\log\rho|$. This gives $C_\epsilon\rho^{-\sigma-\epsilon}$. These arguments are noncircular since (8) uses only fixed-$\rho$ convergence of the response matrix.

One obtains coefficients from divided Wilson correlations alone for any choice of the polynomial basis realised as in [P, Sections 24.4–25.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3250). At fixed $\rho$ shrink those additional contours at the test and ordinary point positions first. Their limits compute both sides of (7). Take the OPE limit only afterwards. This use of a second resolution avoids multiplying intersecting approximants at the same point.

## 5. Successive expansions and their limits

Take a second length $R$ with $C\rho\leq R\leq R_0\ll1$. In addition to $X_\rho(x)$ take a finite cluster $Z_R$ of weight sum $\sigma_Z$ as in Section 1, staying at distance at least $cR$ from $x$. For loop factors in $Z_R$ use geometries for which the small cluster and the remaining list fit in disjoint cells of widths comparable with $R$, or use the point version without this qualification. A sufficient condition for the general geometry is that $Z_R$ is a union of finitely many such separated cells, each enclosing one fixed pattern at scale $R$. Use a further fixed spectator list of points $Y$ away from all of them. For $\eta>0$ the mixed cell estimate gives
$$
 \left| S\big(R_D(X;\rho,x) Z_R Y\big)\right|
 \leq C \rho^{-\sigma-\eta} R^{-\sigma_Z-\eta}
                           (\rho/R)^{D+1}.
 \tag{9}
$$
Indeed the bound for the inner cell is (4). For ordinary outer points use P's single-field bound with the loss divided among the points. For an enclosing cell of an outer pattern use the joining-grid bound at the end of Section 4. The fixed spectators can keep fixed cell sizes by the nested reflection argument of [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2167), or one may put them in one disjoint fixed cell with each of its stencils separated into fixed subcells. Choose the subdivision with margins at both scales. For points this is possible by a common translation of the nested grid, excluding a short fraction of each shift interval for each of the finitely many points. Empty cells cost one.

In particular on the reference torus take $Y$ equal to a dual test for a fixed output label $a$. Then
$$
 \left| C_{X_\rho Z_R}^a-
   \sum_{d\leq D,\lambda} C_X^{d,\lambda}(\rho)
                    C_{\Phi_{d,\lambda} Z_R}^a \right|
 \leq C_a \rho^{-\sigma-\eta} R^{-\sigma_Z-\eta}
                           (\rho/R)^{D+1}.
 \tag{10}
$$
Both expansions have the same centre $x$ here. On the left (6) is used as a finite measurement even for a configuration with a small internal distance. The proof never applies the one-scale estimate to that configuration with constants uniform down to $\rho/R=0$. For example at $\rho=R^\gamma$ with fixed $\gamma>1$, the error is smaller than any prescribed power of $R$ by taking $D$ sufficiently large. For outer points the same argument applies with more than one disjoint inner cluster by telescoping at their respective cells. For an already expanded cluster bound the truncated sum by the original product plus its own error at that width.

Equation (10) is asymptotic factorisation at separated scales. It does not give the optimal power of $R$ for a high output weight, since the proof used that witness only at its fixed distance.

### Keeping the output weight

Let $b$ be the output index and $d_b$ its weight. With the two-scale geometry of [the factorisation note](OPE_FACTORISATION.md#1-the-estimate), including disjoint Wilson curves at the larger scale, one can use the intermediate RG mark before projecting it onto weights through $d_b-1$. This gives the stronger estimate
$$
 \left|C_{X_\rho Z_R;y}^{b}
     -\sum_{d_i\le D} C_{X_\rho;x}^i C_{\Phi_i(x)Z_R;y}^{b}\right|
 \le C_\epsilon\,\rho^{-\sigma_X-\epsilon}
        R^{d_b-\sigma_Z-\epsilon}(\rho/R)^{D+1}.
 \tag{11}
$$
Here $C_{U;y}^b$ measures the fixed list $U$ by the witness at $y+ue$. We allow $|y-x|\le C R$, keeping the loop geometry native relative to $x$. The extra power follows by measuring the signed product on the second grid. For points there is also [a proof by two choices of truncation](OPE_FACTORISATION.md#5-a-second-derivation-for-points). The change of the final centre uses [Taylor expansion of the dual tests](OPE_FACTORISATION.md#7-translating-the-output-centre).

For [a chain of successively nested remainders](OPE_FACTORISATION.md#8-iterated-remainders-along-a-finite-chain) the gains multiply, one factor $(r_j/r_{j+1})^{D_j+1}$ at each intermediate truncation, up to arbitrarily small power losses. These results concern fixed truncations. No passage to an infinite sum at fixed radii is justified.

## 6. Which products are covered?

Equations (1)–(4) treat moments. For the cumulant of all the individual insertions apply the expansion to every nonempty sublist of the cluster. The [connected formula](OPE_CONNECTED.md#2-the-connected-expansion) sums over partitions of the cluster and distributes the spectators among their blocks. The cutoff is on the **sum** of the output weights. A cumulant in which the cluster is already a single variable requires a different, simpler substitution. The same note treats [several separated centres](OPE_CONNECTED.md#4-several-separated-centres).

A loop that crosses another loop, or a point on the contour, requires a collision prescription for the input. None is assumed here. For one equation insertion among ordinary polynomial fields, the [Dyson–Schwinger normalisation](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L369) prescribes the equation contacts. The [resulting asymptotic expansion](OPE_DYSON_SCHWINGER.md#one-equation-insertion-in-the-asymptotic-ope) counts derivatives of a fixed test in the output weight and also treats a test shrinking with the cluster. The off-diagonal OPE by itself cannot select these contacts.

An equation-of-motion label reduced to zero has zero coefficients in this separated test. At positive separations this is consistent with the Haar identity. A derivative of a delta function on a diagonal is invisible in (6). The four main manuscripts give neither an automatic choice of all such terms from distinct-point data nor a uniform estimate as the number of retained grades tends to infinity.

## 7. Differentiation and changing the reference measurements

For pure point inputs fix the expansion centre and differentiate an individual **physical** insertion position $y_i=x+\rho z_i$, off the diagonals. Write $D_\mu^{\rm phys}$ for the finite map of [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) taking a field of weight at most $d$ to weights at most $d+1$. Equations (5)–(6) and the derivative theorem there imply, at every fixed output index,
$$
 \partial_{y_i^\mu} C_X^a
      = C_{X[i\leftarrow D_\mu^{\rm phys} F_i]}^a .
$$
The witness is held fixed. The same identity holds for derivatives of the separated remainder against fixed ordinary spectators by differentiating the finite expression, then applying (3) to the new list. Thus $k$ such derivatives of the remainder cost at most $C \rho^{D+1-\sigma-k-\epsilon}$ on the compact rescaled windows of Section 1. One does not differentiate an inequality or a choice of lattice rounding. A derivative with respect to a rescaled $z_i$ gains back the corresponding factor $\rho$. This uses P's differentiation matrices, since a derivative of a renormalised field can involve lower weights. There is no assertion of differentiability with respect to the **shape** of a Wilson loop.

Suppose another list of separated tests has invertible moment matrix on the same polynomial space through $D$. In any common fixed field basis the two matched projections differ by $O(\rho^{D+1-\sigma-\epsilon})$ in coefficients by applying the second tests to the first remainder and inverting their fixed matrix. This applies also to another reference volume for the measurements whenever the same physical inputs, including the same scalar loop divisions, are kept. It does not identify the individual coefficients after changing the entire infinite basis. A lower-weight change of a high field contributes to the lower coordinates. The leading powers and the asymptotic class through each truncation are the invariant statements here.

### Uniqueness to all orders in a fixed basis

Suppose another family $\widetilde C_X^a$ in the same orthonormal basis is independent of the truncation and gives (3) at every order, including against the reference witnesses. Fix $a$ and use the witness $(\Theta\Phi_a)(ue)$ at any $D\ge d_a$. By (5)–(6) its reading on that alternative remainder is exactly $C_X^a-\widetilde C_X^a$. Hence for every $N$,
$$
 C_X^a(\rho)-\widetilde C_X^a(\rho)=o(\rho^N)\;.
$$
Indeed choose $D\ge d_a$ with $D+1>\sigma+N$, then a sufficiently small loss in (3). Conversely changes of this size at each fixed label preserve every finite-order estimate against separated spectators, by finiteness of each sum. Thus asymptotics determine the functions up to terms smaller than every power. Formula (6) fixes representatives even for those terms. For a displaced centre see the [finite Taylor formula for the coefficient functions](OPE_FACTORISATION.md#7-translating-the-output-centre).

## 8. Operator interpretation with a positive time margin

Here is the extra justification for the interval version mentioned after (4). Restrict to the periodic reflection representation of I including the detecting Wilson data in [P, Theorem 20.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2631). Take an enclosing interval of width $b$ as in (4), with the time of the expansion centre strictly inside. For a finite combination of loop lists the power estimate of [I, lines 1152–1167](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1152) bounds its interval operator by the ordered upper limit of the corresponding cell root. Indeed each occurrence of the middle interval has its normalised Schatten factor bounded by this root after the three spatial reflections. The end factors depend on the vector but disappear in the power limit. No new pressure factor arises when the original large-torus cell root is used.

At fixed internal separation first replace the ordinary points by finer native loop combinations as in [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3401). To justify replacement on a whole array with other loops present, shorten it at fixed $b$, if necessary to a larger fixed cube of side $2L^t b\ge T_0$ rather than to $2b$. Expand the finitely many reflected lists there, retaining the differences. They have strictly positive separations at this fixed geometry. P's mixed replacement in [lines 3405–3415](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3405) gives convergence of the cell roots of the differences to zero, including for native point approximations. If the target point positions are not native, first take native positions tending to them. On the fixed array the Gram expansion of differences of placements tends to zero by the mixed continuity theorem, since each copy uses just one placement and the other copies are disjoint. The limits thus define the bounded interval operator for the separated configuration. The same argument at each fixed geometry transfers (4) via the triangle inequality. Large constants in this approximation at fixed $b,\rho$ disappear before varying either parameter. Equal Euclidean times at distinct points do not require products of sharp Minkowski fields.

For example, centre the interval and write $E_\Lambda=\mathbf 1_{[0,\Lambda]}(H)$ in the reflection space. Undoing the two half-width heat factors on this spectral subspace costs at most $e^{b\Lambda}$. Thus for $0<\alpha<1$, $b\asymp \rho^\alpha$ and $\Lambda\leq c/b$ the compressed difference of the interval forms has norm at most
$$
 C_{\alpha,c,D,\epsilon}\rho^{(1-\alpha)(D+1)-\sigma-\epsilon}.
$$
This permits growing energies at a rate below the inverse diameter. The estimate gives no control at zero margin on the whole Hilbert space.

## 9. Relation to other OPE results

[Fröb and Holland](https://arxiv.org/abs/1603.08012) establish a gauge-invariant short-distance OPE for Euclidean Yang–Mills theory at arbitrary perturbative order. The present argument concerns the actual periodic Wilson measure under the manuscript estimates, with contact terms excluded. [Berenstein, Corrado, Fischler and Maldacena](https://arxiv.org/abs/hep-th/9809188) study small Wilson loops for four-dimensional supersymmetric theory in a large-$N$, strong-coupling regime. [Bali, Bauer and Pineda](https://arxiv.org/abs/1403.6477) treat the average plaquette in pure four-dimensional $SU(3)$. The identity coefficient of a single loop depends especially strongly on the normalisation. Here division by its own mean on a fixed torus sets it to one. The nonconstant coefficients in (6) are tested against independent fields and cannot be read off from that mean.

## Proof status and scope

The reflected projection and its nesting use positivity, P's rank result and finite-dimensional linear algebra. The new analytic assertion is the uniform **cluster** estimate, in particular (7)–(11) in [the RG note](OPE_RG_FUSION.md#3-the-product-at-the-joining-grid). The [fixed-order proof](OPE_RG_FUSION.md) uses P's marked construction with one further weight in the estimates. Only the fields through the prescribed weight occur in the expansion. For a single shrinking contour P (24.4) already gives an approximation with a weaker rate.

The steps particular to a cluster are [regrouping all selected slots](OPE_REGROUPING.md) and [comparing their joint coefficient across periods](OPE_PERIOD_COMPARISON.md#4-the-packing-operation-with-prescribed-factors). In particular the short-set weight in the first argument differs from the projective tensor norm. Equations (7)–(10) of the second argument treat scalar and path slots simultaneously. These extensions are research arguments in these notes, beyond the results assumed from the manuscripts. The [connected expansion](OPE_CONNECTED.md) is a finite algebraic consequence of the moment estimates.

The [companion notes on convergence](OPE_CONVERGENCE.md) continue the numbering for earlier references. They study a separate question about recovering the full correlation at a fixed positive diameter. No completeness statement, uniformity in the output weight, mass gap or identification of a stress tensor enters the asymptotic result.
