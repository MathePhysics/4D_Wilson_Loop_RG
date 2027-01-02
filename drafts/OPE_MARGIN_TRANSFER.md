# From the shrinking reflection margin to a fixed one

The absolute bound for the OPE remainder does not by itself compare that remainder with the norm of the product. In particular this comparison matters for a centred Wilson loop insertion, which has no vacuum component. We give a proposed argument for a **relative** estimate all the way out to a fixed reflection margin. The diameter of the input still tends to zero.

The two inputs are the marked estimates used in [the joint limit](OPE_UV_MOMENTS.md) and in [the fixed-order fusion argument](OPE_RG_FUSION.md). We need an extension of the last integral to a larger period, proved in Section 2 below, and a version of the fusion bound with a loss polynomial in the scale index whose exponent is independent of the output weight, proved in Section 5. Neither follows simply by changing the order of limits in the earlier results.

## 1. Statement

Take one common periodic infinite-volume limit in the half of positive time. Use $u=1$, $r=L^{-q}$ and the fixed pattern bounds of [the ultraviolet projection theorem](OPE_UV_PROJECTION.md#1-reflection-and-statement). Let $v_q(1)$ be the vector of one product in that theorem with its polynomial factors individually normalised at the initial margin. Use the centred Wilson factors of [the joint calculation, equation (1)](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule), or ordinary divided characters. All relative assertions are unchanged by scalar rescalings of the input. We first treat products. For arbitrary linear combinations in one separated finite tensor system use the [additional Gram lower bound](OPE_UV_FINITE_FAMILIES.md#3-the-full-product-gram-matrix). We do not assume a lower bound when different input patterns degenerate into one another. The axial base point in scaling units is $e_0$.

For $s\geq1$ move the entire configuration outwards by $(s-1)r$ in time. The expansion point in physical units is now $sr e_0$. Put
$$
 v_q(s)=e^{-(s-1)rH}v_q(1)\;,\qquad
 N_q(s)=\|v_q(s)\|\;,\qquad
 E_{D,q}(s)=\|(1-P_D(sr))v_q(s)\|\; ,
$$
where $P_D(t)$ projects onto the physical single fields through weight $D$ at $te_0$, including the identity. Use a fixed upper margin $b_0>0$. All the constants below may depend on this margin, the limiting theory, the fixed input labels or weight bounds, and the compact pattern restrictions.

The conclusions are as follows.

* There are a fixed integer $D_0$ and a constant $c>0$ such that for all sufficiently large $q$ and all $1\leq s\leq b_0/r$,
$$
 N_q(s)\geq c\,s^{-D_0-1/8}\; .
 \tag{1}
$$
* At any fixed $0<b\leq b_0$, for every fixed $D\geq D_0$,
$$
 \boxed{\displaystyle
 \frac{E_{D,q}(b/r)}{N_q(b/r)}
       \leq C_{b,D}\,r^{D-D_0+1/8}\; .}
 \tag{2}
$$
  In particular one fixed finite single-field space captures asymptotically the whole norm of the shrinking product, even after translation to the fixed margin. Weight bounds sufficient for a given input family are obtained by the argument, without an optimal value of $D_0$.
* For every choice of integers $D(q)\to\infty$,
$$
 \lim_{q\to\infty}\ \sup_{1\leq s\leq b_0/r}
       \frac{E_{D(q),q}(s)}{N_q(s)}=0\; .
 \tag{3}
$$
  These bounds are uniform in the same input families. The analogous bound for the scalar error against an opposite vector follows on multiplication by its norm. This controls an error relative to the product of vector norms. An individual correlation can vanish by symmetry.

The projections here use the actual state and the expansion point at the indicated margin. In particular the projections in (2) are those of one fixed reflection pairing, common to all $q$. The absolute estimate of [the main note](OPE_YM4.md#2-statement-and-meaning-of-the-error) concerns the separate issue of choosing the same finite coefficients in different observation volumes.

## 2. Comparing with the last Gaussian on a longer time interval

We will keep a finite-grid Gaussian expression longer than in [the ultraviolet proof](OPE_UV_MOMENTS.md). Let $p,h,R,g$ have the meanings in its equation (4), so $p=q+O(\log\log q)$, $h=\log p$ and $R\asymp h^4$. Use its scaling rows through each fixed input weight. Their coefficients for the individual unit inputs are bounded in these coordinates by their single-field Gram limits. Fix any further finite list of rows for testing. The following comparison may have constants depending on this further list.

**Comparison.** There exist $\delta_1,\eta>0$ such that the following prescription for the reflected moments of the translated lists has absolute error at most $C p^{-\eta}$, uniformly for integers $1\leq s\leq p^{\delta_1}$, in the successive limits. The lists on the two sides can be different. The additional test slots can in particular consist of a single field through a fixed weight at the translated base point.

1. Use the full **infinite-grid** zero-mean flat Gaussian on the tree coordinates at $p$. For each point retain the polynomial of its actual scaled jets in [the joint calculation, Section 5](OPE_UV_MOMENTS.md#5-the-last-integral-for-any-fixed-moment), keeping local lengths through $h^2$. Include the factors $R^w$ when using (5) there. For a displaced point use the actual moving polynomial, including its readings, as bounded in [the moving-root argument](OPE_UV_MOVING_POINTS.md#1-a-bound-in-terms-of-the-unknown-terminal-readings).
2. For a contour use the quadratic polynomial $Q_C$ of that calculation and its actual subtraction $\beta_{C,K}$. Keep the local corrections through length $h^2$ and the whole linear circulation. Use the common numerical factors converting the desired observable to this one, including the constant term. In particular one keeps the full finite-cutoff scalar factors and does **not** replace a multiplier tending to one by one at this step.
3. Apply Wick's formula with those coefficients, retaining the exact sampled covariances of [P, line 1909](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1909). Positions of the two sides relative to the translated base points are fixed as $s$ varies. A unit displacement of $s$ translates a whole side by $R$ sites on grid $p$. Every local coefficient, including a moving-root choice, can thus be taken independent of $s$.

To specify item 2 precisely, write the original divided character as $w=\ell V_C$, where $\ell$ is the ratio of its flat response divisor to the W divisor, and $V_C$ is the flat-divided character of [Section 3 of the joint calculation](OPE_UV_MOMENTS.md#3-the-scalar-quadratic-term-of-a-contour). For the centred slot the exact identity before the Gaussian replacement is
$$
 -\frac{2\nu q}{\kappa_\pi}(w-S_*(w)1)
 =\ell\frac{\nu q}{X_{K,p}}
        (T_{C,K}-\mathbb E T_{C,K}\,1)
     -\frac{2\nu q}{\kappa_\pi}(\mathbb E w-S_*(w))1\; .
 \tag{4}
$$
The expectation on the right is in the original finite system at the observation period. The last summand tends to zero at fixed $q$ in the prescribed limits. The other coefficients are bounded by [the square comparison](OPE_UV_MOMENTS.md#6-returning-to-the-original-wilson-normalisation). One keeps them even when no power rate for their convergence has been proved. The same applies to the point rows and to the moving readings. For each fixed $q$ we can take a common accumulation sequence for all the bounded finite data, including the truncated local tensors, along the sequence defining the rows. The set of integer $s$ in this assertion is then finite. This gives a single comparison expression for those values of $s$. The bounds can equivalently be used before extraction in the successive upper limits.

### Proof of the comparison

Use the array of [the joint moment note, Sections 4–5](OPE_UV_MOMENTS.md#4-joint-estimates-before-the-last-integration) with the following changed sizes. Let $\beta>0$ be sufficiently small, put $\delta_1=\beta/4$, take a cell side $B$ a power of $L$ comparable to $p^\beta$, and keep $m=(2L^l)^4\asymp h$ cells in the shortened period $N=m^{1/4}B$ in grid units. A translated pair of patterns now has diameter at most $C R(1+s)$. Use pitch and margin comparable to $C'R(1+s)$, with $C'$ large, so the number of translates in each cell satisfies
$$
 J\asymp\left(\frac{B}{R(1+s)}\right)^4
             \geq c\,p^{3\beta} h^{-16}\; .
 \tag{5}
$$
The separation of different objects stays at least $cR$. The number of slots per monomial is unchanged. The estimates before the terminal integral in [the extraction proof](OPE_UV_EXTRACTION.md) are therefore unchanged. The pressure exponent is bounded by $C h/m$ by summing [P, equation (4.3)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L281) from the index $p-O(\log p)$ to fixed size with the geometric volume weights. The original cutoff can always be taken late at fixed $p$.

Here are the size checks for the change of period in [P, lines 1946–1968](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1946). Denote the unscaled terminal energy by $\mathcal E$. Use the cut $X_{K,p}\mathcal E\leq p^{6\beta}$ and then the same minimum-energy cut $X_{K,p}\mathcal E_*\leq h^3$ at the returns.

* The first cut dominates $N^4(1+h)+O(mR\log(2+mR)+h^2)$, and $X_{K,p}$ dominates this cut if $6\beta<1$. Thus the discarded contributions and the mandatory failure cost have roots smaller than any inverse power of $p$. Inside the first cut the defect bound is $C g p^{3\beta}$. In (9) of the joint calculation the singleton variation can be bounded by $C g p^{3\beta}h^{C}$ using the local boxes of radius $h^{10}$. This still gives bounded filling cost. Hence on the discarded return set the remaining factor before the root is at most $\exp(C h+O(h^2)-h^3)$.
* On the first cut the estimates for the scalar lower lists, the coordinate tree, the comparison with commuting returns, the minimum in the pinned variables, Taylor expansion of the action and the Haar change involve fixed powers of $N$, the square root of the energy cut and $h$. More explicitly, the lower lists cost $C N^4(g p^{3\beta}h^C+e^{-c h^2})$ by summing the gauge estimate through radius $h^2$ and the remaining tails. Tree fillings and the estimate for the four almost commuting returns give displacement from the reference bounded by $g^{\alpha}$ times a fixed polynomial in $N,p^{3\beta},h$ for some $\alpha>0$. The inverse pinned Hessian and derivatives through order three cost polynomial powers of $N$, as in [P, line 1950](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1950). The displacement to the pinned minimum is bounded by $g$ times a fixed polynomial by the gradient bound and this inverse. For the cubic remainder the multiplier $X_{K,p}g^3$ is $g$. For the quadratic term at the changed reference one has $X_{K,p}g^2=1$ and the Hessian difference contains the positive displacement power. The analogous tree-log error after division by $g$ contains the same displacement power or $g$. None of these estimates incurs an exponential in $N$ in its **error exponent**.
* For the determinant, the extensive part cancels and the remaining exponent is $O(\log N)$ by [P, lines 1950–1958](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1950). The volume loss of the return ball in the lower bound costs $O(\log(1/g)+\log N)$. The lower Gaussian ball fits since $N^4=o(p^{6\beta})$. Thus the factor on the recombined absolute integral is at most $\exp(C h-X_{K,p}\mathcal E_*)$. This use of the determinant is necessary. A general polynomial-in-$N$ bound on the logarithm of the determinant error would not suffice.
* At fixed point Taylor cutoffs and fixed contour degrees the replacement of a mark in a cell involves finitely many of the preceding polynomial bounds. For a point the Taylor remainder $g^{N_*+1}$ pays the unscaled norm factor $g^{-N_*}$. For a contour the third-order remainder pays its $g^{-2}$, and the exponentially localised tails include the full $e^{-c h^2}$ gain. The polynomial factors from the other marks in that **one** translated product are fixed powers of $N,p^{3\beta},h$. Thus all required small errors are bounded by a finite sum of terms $C p^{-c_i} (1+N+p^{3\beta}+h)^{C_i}$ with $c_i>0$, and superpolynomially small errors, by (4) of the joint calculation. The indices and exponents are fixed before choosing $\beta$. Decrease $\beta$ so that each of these terms is at most $C p^{-c_i/2}$. In the minimum and Hessian comparisons make this choice also after multiplying by the required inverse Hessian powers. This verifies the small neighbourhood conditions in those comparisons. The density errors multiply the recombined test, and the pointwise substitution errors are estimated per cell before Hölder.

Finally the constants in the Gaussian average of (10)–(11) of the joint calculation cost powers of $h$ independent of the newly chosen cell size. Use **two local boxes** of radius $O(R)$ per translate if the two groups are far apart. No tree of length $sR$ is required for a local variable. In a common flat frame one may transport the two local frames to one another at the commuting reference. Each colour contraction is invariant under this choice. The finite-period covariance error is still $O(h^C N^{-4})$ since the whole group lies within $N/4$, by [P, line 1907](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1907). The mean and fluctuation errors are bounded by $C h^{C'}(N^{-4}+J^{-1/2})$. Subtract from the cell average the **exact full infinite-grid Gaussian expectation** specified above. There is then no Taylor error in $1/R$ in this estimate. By (5) the $L^m$ norm is at most $C p^{-\eta}$ for some $\eta>0$. Hölder on the array, the pressure bound and $m\asymp h$ preserve a power. This proves the comparison.

## 3. A lower bound at an intermediate margin

Let $G_q(z)$ be the comparison expression of Section 2 for $N_q(s)^2$, with $z=1/s$. Only the inter-half covariances vary with $s$. There is a fixed $r_*>0$ such that $G_q$ extends holomorphically to $|z|<2r_*$, with a common bound on $|z|\leq r_*$. On that closed disc it differs by $o(1)$ from the corresponding analytic free Maxwell expression evaluated with the current input coordinates. The latter coordinates can depend on $q$.

Here are details of this assertion. The two sets of local coordinates about the respective base points stay in a fixed bounded region in units of $r$. The sampled potential kernel between the sides is a linear combination of integrals of
$$
 \frac{z^2}{4\pi^2(2 e_0+z u)\cdot(2e_0+z u)}\; ,
$$
where $u$ is a bounded difference of offsets and the dot denotes the bilinear extension. Local grid lengths supply the usual powers of $R$ in changing units. The denominator stays away from zero for sufficiently small $|z|$, even with the independent cube averages. Derivatives on either side are bounded at every fixed order. The same-side pairings, including all Wick subtractions, are independent of $z$.

To obtain a bound independent of $q$, not just a polynomial in $h$, first perform the same-site Wick rewrite. Then repeat the endpoint expansion in [Sections 2 and 3 of the joint calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). The harmonic Maxwell identities hold also on this disc by analytic continuation. Each point endpoint of weight $w$ costs $R^{-w}$ after expansion in the internal displacement. The Wick readings through the designated input weight are bounded in the units $R^w$. Higher terms are absorbed by the first omitted power, using the scaled jet bound and summable length factors. For a moving point use [the calibrated readings (6)](OPE_UV_MOVING_POINTS.md#2-reading-the-coefficients-without-a-wilson-spectator). The same handling of the local correction rows on contour legs gives a bounded main circulation and an $O(R^{-1})$ error. Thus the earlier finite graph proof holds uniformly on the disc. This proves the assertion after shrinking $r_*$ if necessary. The $o(1)$ here need **not** be a power of $p$.

For the compact family of limiting free data, no such analytic function is identically zero. At a positive real $z$ in the disc its value is a translated squared norm, positive by [the nonvanishing argument](OPE_UV_PROJECTION.md#3-the-norm-of-a-product) and injectivity of positive time translation. The coefficient functions are continuous on the compact family. Hence some integer $l$ and $c_1>0$ give
$$
 \max_{0\leq j\leq l}|[z^j]G_q(z)|\geq c_1
 \tag{6}
$$
uniformly for large $q$. Indeed the open sets on which one of the free Taylor coefficients is nonzero cover the compact family. Take a finite subcover, minimise the resulting positive maximum and apply the uniform complex comparison and Cauchy's formula. This argument covers a sequence of inputs for which different individual coefficients approach zero.

For all sufficiently large integers $s$, sample at $z=1/(is)$ for $1\leq i\leq l+1$. The matrix of powers of the distinct numbers $1/i$ is invertible. The remainder after order $l$ at each sample is $O(s^{-l-1})$ by the common disc bound. Consequently (6) gives
$$
 \max_{1\leq i\leq l+1}|G_q(1/(is))|\geq c_2 s^{-l}\; .
 \tag{7}
$$
Whenever $(l+1)s\leq p^{\delta_1}$ we can compare all these values with the actual squared norms to accuracy $C p^{-\eta}$. The latter norms are nonincreasing in $s$ by the positive-time semigroup. For some sufficiently small $\delta>0$ and a fixed $B_0\geq l/2$, this gives
$$
 N_q(s)\geq c_3 s^{-B_0}\qquad (1\leq s\leq 2q^\delta)\; .
 \tag{8}
$$
Choose $\delta<\delta_1$ with $\delta(l+1)<\eta$ and use the next larger integer for noninteger $s$. Small $s$ are covered by monotonicity from a fixed sufficiently large integer. We may further decrease $\delta$ later. No monotonicity or positivity of an approximating analytic function away from its grid values has been assumed.

## 4. A fixed number of output fields at the intermediate scales

This section is used for (3). For (1) and (2) only the lower bound (8) is needed from the intermediate calculation.

Choose a fixed integer $d>B_0+1$. Repeat Section 2 also with the finite family of aligned output rows through $d$ at the base point, using [the whole scaling basis at this bound](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). If necessary decrease $\delta_1,\eta$ to the common positive values for the resulting finite set of Gram entries. We will decrease $\delta$ in (8) accordingly. There are bounded combinations $Y_q$ of these rows, independent of integer $s$, such that at all sufficiently large integers $s\leq p^{\delta_1}$,
$$
 \left\|v_q(s)-e^{-(s-1)rH}[Y_q]\right\|
         \leq C_d\big(s^{-d-1}+p^{-\eta/2}\big)\; .
 \tag{9}
$$
Here $Y_q$ is placed at $re_0$ before translation. The choice of $d$ is made after (8), using the lower-bound argument only for the input slots. The further decrease of $\delta$ does not change $B_0$.

**Construction in the comparison Gaussian.** Expand the input into Wick products by taking all possible internal contractions on its own side first. In the remaining legs insert the sampled Maxwell potential of a polynomial solution about $e_0$, in the scaled coordinates. In grid units this is the sampling of $R^{-1}A((\cdot-R e_0)/R)$, with the base point subtracted, as in [P, lines 3079–3085](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3079). Read the resulting scalar polynomial through weight $d$. This defines a vector $u_q$ in $\mathscr P_d$. It is gauge invariant since the Wick contractions use the invariant covariance and the remaining legs are evaluated on closed currents. All colour indices of the entire expression are contracted. We only change the arguments of unpaired legs.

The vector $u_q$ is bounded at fixed $d$. To see it expand the inserted polynomial at each point root by homogeneous degrees there. A local curvature coefficient of order $j$ has size $O_d(R^{-2-j})$ for a bounded set of polynomial directions. It is a Maxwell jet at that root. At each vertex combine these directions with the internal intersite edges **before** applying the Wick reading. This is the same polarisation as for the graph calculation of Section 3, with some endpoints prescribed rather than paired. The contour circulation on such a direction is bounded by its scaled area and the supremum of the curvature on a bounded box. The correction curl rows cost one extra inverse power of $R$. This proves the bound on each coefficient by finite-dimensional polarisation.

For the output rows the same reading through $d$ is the identity matrix up to superpolynomially small tails. Indeed an output with prescribed weight $w$ has exactly the reading $R^w P$ on grid-$p$ Maxwell coordinates, by (5) of the joint calculation. Replacing a homogeneous potential of weight $j$ by the sampled rescaling multiplies it by $R^{-j}$. Truncating the tree tails at $h^2$ costs less than any inverse power of $p$ at fixed $d$. Invert the actual finite matrix and choose $Y_q$ with reading exactly $u_q$ in the comparison expression. Use common accumulation points at fixed $q$ as in Section 2. Boundedness of these coefficients is essential for transferring the entrywise errors.

**Order of vanishing.** In the analytic comparison function for the squared norm of the difference, the two sides now have zero readings through $d$. To check the resulting zero at $z=0$, Taylor expand the cross kernel in the offsets about the two base points. Each contracted tree leg is a sum of curls by a finite filling, so an edge between curls has an initial $z^4$ and a term of displacement bidegree $(i,j)$ has power $z^{4+i+j}$. The coefficient in each argument is a homogeneous Maxwell curvature of the corresponding degree, by [P, lines 1913–1915](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1913). Integrating the coefficient over the tree fillings with the cube averages gives the sampled polynomial directions used above. The same statement applies to a long circulation by a filling in its own bounded half-pattern box. The two boxes are far apart in this Taylor calculation. Internal pairings remain unchanged.

It follows that the coefficient at total power $k$ is a finite sum of pairings of the two readings of weights $w,w'$ with $w+w'=k$. To see the dependence on the whole reading, fix the number of edges across the cut and polarise the Wick coefficient on each side in their free leg directions. The permutations in that polarisation are precisely the possible joins across the cut. This includes the constant for zero edges. If $k<2d+2$ at least one of the two readings vanishes. The comparison function is bounded uniformly on the smaller disc by the argument of Section 3 applied to the finitely many entries and the bounded output coefficients. Its value at $1/s$ therefore costs $C_d s^{-2d-2}$. The absolute comparison error $C p^{-\eta}$ in the squared norm proves (9).

For a noninteger $s$ translate the estimate from the preceding integer by contractivity. The translated combination is still in the single-field space through $d$ at the correct centre. Decrease $\delta$ so that $\delta(B_0+1)<\eta/2$ as well. Combining (8) and (9), uniformly on the part of $1\leq s\leq 2q^\delta$ with $s$ sufficiently large, gives
$$
 \frac{E_{d,q}(s)}{N_q(s)}
      \leq C\big(s^{B_0-d-1}+q^{-\eta/2+\delta B_0}\big)\; .
 \tag{10}
$$
For bounded $s$ we can use arbitrarily large output orders at a fixed tolerance by [the original ultraviolet estimate](OPE_UV_PROJECTION.md#1-reflection-and-statement) at $s=1$. Indeed positive translation sends the approximant there to the space of the same weight at $sr$, and (8) supplies a uniform lower bound on bounded intervals. Thus (3) holds through $s=2q^\delta$ by first taking a large fixed threshold in (10), then choosing the required order on the bounded part.

## 5. An output-independent power of the scale index

For every **fixed** $D$ we need the following estimate on $C_D'\leq s\leq b_0/r$,
$$
 E_{D,q}(s)\leq C_D q^{P_0}s^{-D-1/4}\; .
 \tag{11}
$$
Here $C_D,C_D'$ and the starting index may depend on $D$, but $P_0$ depends only on the input bounds and the scalar construction. It suffices to use the original contraction $M^{-D-1/4}$ of P in [the fusion argument](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). We give the details of the loss in (11), since an unspecified exponent depending on $D$ would not be enough below.

**Input units.** Use a joining grid $j_0=q+c_D$ with a bounded adjustment of the residue, where $c_D$ is fixed after choosing the rates and support margins in the fusion argument. For large $q$ this lies below the grid $p$ in (4) of the joint calculation. On grid $p$ each individual normalised point has unscaled cost at most
$$
 C R^{d_i}g^{-N_i}\; ,
$$
with earlier history bounded by a fixed geometric factor per step. Use the fixed *input* cutoff $N_i$ of its own section, or the cutoff of [the moving estimate (3)](OPE_UV_MOVING_POINTS.md#1-a-bound-in-terms-of-the-unknown-terminal-readings) when required. The coefficients in the corresponding finite scaling basis are bounded by the single-field Gram lower bound. For the $O(\log h)$ steps from $p$ to $j_0$ one may take the crude unscaled bound for a single update, keeping its centre aligned. The resulting loss is at most $C_D h^{C_D}$ and can be paid by one power of $q$ at a sufficiently late starting index. The earlier geometric allowance can be enlarged once. One can stop using the moving controls at $p$ and use the ordinary single estimates from there, since the marked controls are zero integrals and their supports still miss the other slots. This uses the same scalar block at all output weights.

Each divided native contour costs a bounded constant at closure by [P, lines 821–843](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L821) with the numerical comparison of [P, lines 3207–3214](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). Its centring and prefactor cost at most $C q$. Thus at the join one can take total input unit $U=C_D q^{P_1}$, where for example $P_1=2+k+\sum_i(N_i+1)$ suffices for $k$ contours, absorbing fixed logarithmic powers at late $q$. In particular no physical inverse through the **output** weight has been run over a positive fraction of the $q$ grids to obtain this bound.

**Propagation and testing.** Use the [regrouping](OPE_REGROUPING.md) and [period comparison](OPE_PERIOD_COMPARISON.md) of the fusion proof. Their estimates are homogeneous in these input units. The pattern has bounded size at $j_0$ for fixed $D$. Its single and its earlier errors therefore meet the hypotheses of [the signed-difference argument](OPE_RG_FUSION.md#6-testing-the-difference-in-a-cell) with this $U$. At the stop for a reflected cell of side $b$ comparable to $sr$, the terminal unit is at most $C_D U s^{-D-1/4}$. The comparison constants between $s$ and the integer block ratios are allowed to depend on $D$. When $sr$ exceeds the small fixed range of the cell calculation, take a smaller fixed cell and use $sr\leq b_0$ to change the constant.

The crude reciprocal mass bound in [the last integral of the fusion proof](OPE_RG_FUSION.md#6-testing-the-difference-in-a-cell) must be sharpened here. After shortening to side $2b$ the terminal number of sites $V_D$ is bounded for fixed $D$. On the completely passing part, the coefficient of the sixteen marks is a finite sum of partitions of marked log entries multiplying the **actual unmarked density**. Its absolute value after division by the terminal units is at most $C_D$ times that density, by the terminal norm bound. Its normalised integral thus costs at most $C_D$. On the complement use the mandatory price before division. With the extensive constant removed the lower mass from the passing ball and the failure estimate give at most
$$
 C_D\exp\big(C_D V_D(1+\log(1+X_j))-c_D X_j\big)
$$
in divided units at terminal strength $X_j$, bounded uniformly in $j$ for fixed $D$. This separation is the one used in [P, lines 1335–1343](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1335). It avoids raising $q$ to a power proportional to $V_D$.

There remains the pressure cost of shortening. If $b=L^{-j_b}$, the logarithm of that cost is at most $C+C_{\rm sc}\log(2+\max(j_b,0))$ by [P, lines 281–284](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L281) and (9.1) there. Indeed the one-ratio pressure differences carry the geometric weights $L^{-4i}/16$. The large-period remainder is bounded. These are estimates for the unmarked measure alone. Since $j_b\leq q+C_D$, they give a factor $C_D q^{P_{\rm sc}}$ with $P_{\rm sc}$ independent of $D$.

Place the two reflected copies of the difference in disjoint cells with interior margins and use the mixed chessboard bound. First take integer $s$ and compatible centres. At fixed geometry pass to the continuum using [the bounded matched coefficients of the fusion proof](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d), taking an accumulation point if needed. The physical projection is a best approximation, so it costs at most this error. For arbitrary $s$ translate from the preceding integer by the heat contraction. This changes the constant in (11) by at most a fixed factor for that $D$. The result is (11) with $P_0=P_1+P_{\rm sc}$, after increasing the lower threshold for $s$ if necessary.

## 6. Propagating a lower bound outwards

For each fixed $D$ there is a dilation factor $A=L^l>1$ such that, for every sufficiently small $t>0$ and every vector $v$ of a single field through $D$ at $te_0$,
$$
 \|e^{-(A-1)tH}v\|\geq A^{-D-1/8}\|v\|\; .
 \tag{12}
$$
The factor $A$ may depend on $D$. To prove it, write $t=a_j x$ with $1\leq x\leq L$ and use the **same** basis of scaling rows at times $x$ and $Ax$ in these units. The free Gram matrix at time $x$ is the matrix at one multiplied on both sides by the diagonal $x^{-w}$, by homogeneity of the unpaired normal-product states. Its least and largest eigenvalues at one are positive and finite. Thus the free norm ratio is at least $c_D A^{-D}$ uniformly on $1\leq x\leq L$, with $c_D$ independent of $A$. First choose $A$ with $c_D A^{1/8}>2$, then use uniform convergence of the two finite matrices for this fixed $A$ by [the pure point limit](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields). This proves (12). For a last step from a compact interval of strictly positive times to a larger fixed time at most $b_0$, the corresponding lower constant is positive by the finite Gram rank and continuity of [the fixed-separation construction](OPE_FIXED_SEPARATION.md#2-what-follows-just-from-orthogonality).

Take $s_*=q^\delta$ with the final choice of $\delta$ in Section 4. Now choose the **fixed** integer $D_0$ so large that
$$
 \delta(D_0+1/8-B_0)>P_0+1\; .
 \tag{13}
$$
There is no need for the extended-period comparison of Section 2 at this possibly very high output weight. Only (11) and the ordinary fixed-window two-point limit for (12) are used at $D_0$. This order of choices prevents a dependence of $\delta$ on $D_0$.

Put $s_i=A^i s_*$ and $\lambda=A^{-D_0-1/8}$ with $A$ from (12). Decompose $v_q(s_i)$ by the single-field projection through $D_0$. Apply (12) to the projected vector and contractivity to its remainder. Until the small-time threshold of (12) this gives
$$
 N_q(s_{i+1})\geq \lambda N_q(s_i)-(1+\lambda)E_{D_0,q}(s_i)\; .
$$
After division by $\lambda^{i+1}$ the sum of the error terms is bounded by
$$
 C_{D_0} q^{P_0}s_*^{-D_0-1/4}
       \sum_{i\geq0}A^{-i/8}
       =o(s_*^{-B_0})\; ,
$$
by (11) and (13). The initial norm is at least $c s_*^{-B_0}$ by (8). Thus at each such step the norm is at least $c'\lambda^i s_*^{-B_0}$. For intermediate times use monotonicity from the next step. For the last compact range apply the same decomposition with the fixed positive lower constant just described. Its error is negligible by (11) and (13). We obtain uniformly for $s_*\leq s\leq b_0/r$,
$$
 N_q(s)\geq c''\,s_*^{-B_0}(s/s_*)^{-D_0-1/8}\; .
 \tag{14}
$$
Together with (8) this proves (1). For $D\geq D_0$, (11) and (14) imply on the same range
$$
 \frac{E_{D,q}(s)}{N_q(s)}
 \leq C_D q^{P_0-\delta(D_0+1/8-B_0)}
                   s^{-(D-D_0+1/8)}\; .
 \tag{15}
$$
This proves (2). Taking $D=D_0$ and using monotonicity in the output weight proves (3) on the remaining range.

The [simultaneous probe construction](OPE_POLYNOMIAL_PROBES.md#5-transport-of-the-projected-matrix) uses the fixed-order estimates above to invert a finite family of nearby products at a fixed margin. It uses a gap between two consecutive output weights in addition to the lower bound (12).

## 7. Fixed-margin outputs with individual Wilson loops

There is a corresponding consequence for the [fixed-order single-loop reconstruction](OPE_WILSON_OUTPUT.md#2-a-contour-representation-of-a-field-to-higher-accuracy). Assume its detecting contours are included. At a fixed $b>0$ put $v=v_q(b/r)$ and let $M$ be any positive integer. Take $D=D_0+M$. In a fixed physical basis through $D$ at $be_0$, write
$$
 P_D(b)v=\sum_i c_{i,q}[\Phi_i(be_0)]\; .
$$
The coefficients have sum of moduli at most $C_{b,D}\|v\|$ by inversion of the fixed positive Gram matrix. This bound concerns the **projected vector**. It does not require estimating an inverse power of the norm of an individual correlation.

For each of the finitely many $\Phi_i$ use [the reconstruction estimate (4)](OPE_WILSON_OUTPUT.md#2-a-contour-representation-of-a-field-to-higher-accuracy) at output mesh comparable to $r$, matching through weight $D+M$ and using a loss less than $1/2$. The reflected norm of its error at margin $b$ is at most $C_{b,D,M}r^{M+1/2}$ by the two-cell estimate. One can take a comparable mesh on the common progression. Real time placement of the contour combination is obtained by common translation with empty padding as in Section 5. Multiplying by $c_{i,q}$, summing and using (2) gives a linear combination $L_q$ of constants and **individual** loop vectors with
$$
 \frac{\|v-L_q\|}{\|v\|}\leq C_{b,M} r^M\; .
 \tag{16}
$$
Only finitely many templates are needed at this prescribed order. They lie in an $O_{b,M}(r)$ neighbourhood of the expansion point. The coefficient bound from that reconstruction is at most $C_{b,M}\|v\|r^{-D-1/2}$ in the reference division. For an entirely Wilson input the best projection onto the same output menu can also be obtained by its Wilson Gram matrix, omitting null directions. Its error can only decrease. This does not give the same coefficient bound for an arbitrary choice of coordinates on an ill-conditioned menu.

This fixed-margin deduction uses the single-loop reconstruction estimates in addition to the hypotheses of Sections 1–6. For a shrinking reflection margin, [the alternating contour argument](OPE_UV_SINGLE_LOOPS.md) gives a different conclusion, including a bound on the number of varying corners in terms of the input.

**What is still missing.** At fixed $b>0$ put $P$ for the closed span of all single fields. Equation (2) gives a relative bound by every power of $r$ for $\|(1-P)v_q(b/r)\|/N_q(b/r)$, even if the product norm tends to zero. For a fixed nonzero diameter, however, sending $D$ to infinity in (2) is unjustified. The constant $C_{b,D}$ and the starting scale index still depend on $D$. The [fixed-geometry four-point identity](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) has not been deduced here.
