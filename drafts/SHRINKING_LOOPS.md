# Every Local Invariant Polynomial from Shrinking Wilson Loops

**Yes, in correlation functions at fixed physical separation.** For each finite dimension bound one can use a single contour layout and move short sections between two positions. All alternatives have exactly the same perimeter and the same counts of ordered corner types. A signed sum and a finite mixing matrix suffice. We use [the polynomial construction](POLYNOMIAL_ALL_INSERTIONS.md) and its [four manuscript inputs](RENORMALISED_POLYNOMIALS.md). This is a new proof draft relative to those estimates. It does not assume that ordinary trace words generate all simultaneous invariants.

There is a genuine difference between this result and a pointwise identity on smooth connections. For $SO(8)$ two smooth connections can have identical values of **every Wilson character** yet give opposite values of the invariant $\operatorname{Pf}(2X^3+X^2Y+YX^2)$ with $X=F_{12}$ and $Y=F_{13}$. The [explicit example and calculation](SHRINKING_LOOPS_CLASSICAL.md#the-classical-pointwise-obstruction-in-eight-dimensions-of-colour-space) explain why the integrated fluctuations are needed.

## 1. The Statement

Choose the nontrivial irreducible representation $\pi$ of [Lemma 1](SHRINKING_LOOPS_INVARIANTS.md#l1-a-representation-which-distinguishes-the-inner-group). Include $\pi$ and its conjugate among the fixed representations in the open iteration of I. One such choice suffices for **every** polynomial degree. A standard example is the defining representation for $SU(N)$. Indeed on the complex span of the identity and the traceless matrices the trace pair and the ordered triple trace determine matrix multiplication by nondegeneracy of the trace pairing. A trace stabiliser extended complex linearly and fixing the identity therefore preserves multiplication and the adjoint operation. The images of the diagonal matrix units are mutually orthogonal rank-one projections, and the off-diagonal units between them fix the basis phases. Conjugation by a unitary, with its determinant adjusted by a scalar, implements the stabiliser.

Use $h_q=uL^{-q}$, with $q$ tending to infinity through the common grids of ratio $M=L^n$. For a fixed integer-coordinate polygon $C$ and a base site $x_q$ write $C[q,x_q]=x_q+h_q C$. Use a common recorded level $q-c$, where the vertices of the templates are multiples of $L^c$ and $c$ is fixed. At a fixed level divide a character by its reference mean on the torus $T_0=2u$. In the notation of W this means using the insertion $w(C)$ with W's original divisor, divided by $W^{(0)}(C)$ at that same level. The reference mean after W division is nonzero for the small templates from some index on. Its use at every volume is essential. In formulae below $W_{q,\alpha}(x_q)$ denotes one of these reference-divided insertions, its real or imaginary part, or the constant one. Conjugation of the character is equivalent to reversing the contour.

**Shrinking-loop theorem.** Fix any finite bound $D$ on engineering dimension and the full space of labels $\mathscr P_D$ of [J1](POLYNOMIAL_JETS.md#j1-local-labels). There is a finite list of simple, contractible coordinate polygons and numerical linear maps $\lambda_q$ on the labels such that
$$
\mathcal L_q(P,x_q)=\sum_{\alpha}\lambda_{q,\alpha}(P) W_{q,\alpha}(x_q) \tag{1}
$$
represents the previously renormalised field $[P](x)$ as $q\to\infty$. The same list works for all labels of that weight bound. The more economical version uses the differences in Section 3 as its columns. The diameter is $O_D(h_q)$ and the number of alternatives is independent of $q$, of the other insertions, and of the volume. Each summand uses **one** Wilson loop insertion or a constant. The coefficients need not be positive or bounded. A prescribed single square would have only a rank-one classical quadratic symbol.

More precisely, for **every finite $m$**, choose distinct physical points $x_i$, labels $P_i$ and native sites $x_{i,q}$ of the recorded level tending to $x_i$. Then for $T_s=2uL^s$ with $s\geq0$,
$$
S^{T_s}(P_1,x_1;\ldots;P_m,x_m)
=\lim_{q\to\infty}\ \sum_{\alpha_1,\ldots,\alpha_m}
\left(\prod_i\lambda_{q,\alpha_i}(P_i)\right)
\mathcal W^{(s)}\left(\prod_i W_{q,\alpha_i}(x_{i,q})\right)\;. \tag{2}
$$
Here $\mathcal W^{(s)}$ means the multilinear extension of W's fixed-torus continuum functions with the indicated numerical factors. Only disjoint lists occur at sufficiently fine levels. The cutoff limit has already been taken inside the right side. The assertion holds locally uniformly off the diagonals with nearest-site rounding, and also for the connected functions, using cumulants on the right. Different slots can have different weight bounds and different rates of shrinking. A common measurement level suffices. Products with a fixed disjoint list of native Wilson loops are allowed as in Section 5.

In the native regime the convergence is uniform in the large periodic volumes on each fixed separated compact window in $\mathbb R^4$. Thus (2) holds in **every** common Wilson subsequential limit of I, without having to refine the sequence to identify the polynomial functions. There is no claim of uniqueness among the Wilson limits themselves.

The shape requirement can be met with any fixed chord–arc allowance $\Lambda_*>2$, by [L3](SHRINKING_LOOPS_INVARIANTS.md#l3-a-simple-contour-with-independently-movable-corners). For example $\Lambda_*=4$ suffices with room to spare. At the strict endpoint $\Lambda_*=2$, small simple native contours admitted by that bound alone are squares. Our construction still uses ordinary simple coordinate contours in the **same measure** with the reference division. [L11](SHRINKING_LOOPS_MATCHING.md#l11-returning-to-the-ordinary-units) gives their fixed-torus continuum limits directly from I's open estimates and the scalar limit, even if W was stated for a smaller class. In that case (2) uses this enlarged family. Recovery from square-only data or determination by a subsequence specified only on that smaller family does not follow from this proof.

Normal products at the same site are treated as **one polynomial label**. For instance $[E^2](x)$ has a weight-eight representation (1). For two separately renormalised insertions meeting under a test integral, see Section 6. The convention for equations of motion is the same as in the polynomial construction.

## 2. The Construction in Outline

One changing section of the contour looks as follows in its own coordinate plane. Both alternatives go from $A$ to $B$, with identical incoming and outgoing pieces outside the box.

```text
       route 0                    route 1
      o ───────► B               o         B
      ▲                                    ▲
      │                                    │
      A          o               A ───────► o
```

The difference of their line integrals is the flux through the square. Choose several such boxes on one contour. With two boxes the signed combination of the early flat-divided readings is $Y_{11}-Y_{10}-Y_{01}+Y_{00}$. With $r$ boxes use the sign $(-1)^{r-|\sigma|}$. The last physical change of basis (3) also incorporates lower-degree subtractions.

There are three reasons why a direct small-square Taylor expansion is insufficient. The colour indices may require contractions that are absent in a single classical trace. Lower-degree terms can grow faster than the desired term as the loop shrinks. Finally, the limit at separations comparable to the loop size and the limit in (2) are different.

1. [The colour and shape argument](SHRINKING_LOOPS_INVARIANTS.md) represents every invariant tensor as a linear combination of ordered traces with some pairs of indices contracted. Each probe has several separated places where the two possible routes around a small square have the same endpoints. The alternating sum over the $2^r$ choices at $r$ places measures the ordered first variations. No trace of an intersecting path is required.
2. [The calculation through the closure grid](SHRINKING_LOOPS_GAUSSIAN.md) identifies the missing contractions. After the early scalar division a term with fewer than $r$ field variables cannot see every route choice. A two-copy exchange proves its cancellation, including distant support errors. The later Gaussian integrations pair **different** first variations. The last Wick rewrite restores the full free covariance. The singularity of its kernel at two approaching test squares then isolates a chosen pair in the finite-dimensional span calculation.
3. [The interacting matching argument](SHRINKING_LOOPS_MATCHING.md) uses the exact zero integrals of G1 to keep those readings on the physical quotient. It proves that the shrinking probes span all the persistent directions. The remaining directions decay faster than the growth of the required coefficients. This is what allows a fixed physical separation after all the intervening integrations.

The only use of bringing any two switch locations together in the argument of L4 is in a rational identity for the **limiting span**. The actual finitely many template choices have strictly positive separations in template units.

## 3. How to Choose the Coefficients

**One layout.** [L4a](SHRINKING_LOOPS_INVARIANTS.md#l4a-a-single-layout-for-the-whole-list) puts all the switches on a single polygon. Choose one group of $r$ switches and change only those. Let $C_0$ be the all-zero polygon. For each group take the selected real or imaginary part of
$$
V_{q,j}(x_q)=
\frac{\sum_{\sigma\in\{0,1\}^r}(-1)^{r-|\sigma|}\, w(C_\sigma[q,x_q])}
     {W^{(0)}(C_0[q,0])}\;.
$$
Together with one these give $s_D=\dim\mathscr P_D$ columns. The common division is justified in [L9a](SHRINKING_LOOPS_GAUSSIAN.md#l9a-one-common-division-and-an-ordinary-finite-difference). In particular it is the mean of the **same reference loop** for every alternative. There is no division by a possibly vanishing alternating sum. Take as witnesses $Y_a$ the reflected translates of this column at one fixed fine level with a positive separating distance. With the notation below, using $V_{q,j}$ in place of $W_{q,\alpha}$, the answer is simply **$A_q^{-1}H v$**. [L16](SHRINKING_LOOPS_MATCHING.md#l16-a-square-matrix-with-one-row-per-physical-test) proves eventual invertibility.

**Allowing redundant shapes.**

Take the fixed witness list of [L13](SHRINKING_LOOPS_MATCHING.md#l13-choosing-the-coefficients-with-fixed-continuum-tests). It consists of $s_D=\dim\mathscr P_D$ fixed observations $Y_a$ in a small ball separated from the insertion centre on $T_0$. They can be taken to be individual Wilson alternatives at one fixed fine level, including a constant if needed. On a chosen basis $e_b$ of the polynomial labels put
$$
A_q(a,\alpha)=\mathcal W^{(0)}(Y_a W_{q,\alpha}(0))\;,\qquad
H(a,b)=\langle Y_a [e_b](0)\rangle_{T_0}\;.
$$
Use real components. $H$ is nonsingular. It fixes the names and finite normalisation of the fields. For a column $v$ of label coordinates use
$$
\boxed{\displaystyle
\lambda_q(v)=A_q^t(A_q A_q^t)^{-1}H v
}\;. \tag{3}
$$
This is the minimum Euclidean norm solution to $A_q\lambda=Hv$. L13 proves eventual invertibility by bounding the smallest singular value from below. To use a basis normalised by the loop responses themselves take the desired response vector in place of $Hv$. In this convention the matrices to be computed at each scale use only Wilson correlations. The fixed change of basis is needed to recover a different preassigned scheme. [L14](SHRINKING_LOOPS_MATCHING.md#l14-two-ways-of-avoiding-a-circular-definition) also gives coefficients using the original exterior conditions without any point-field input to the measurements. [L15](SHRINKING_LOOPS_MATCHING.md#l15-a-different-earlier-choice-of-auxiliary-block) compares with an earlier choice of auxiliary block. Values of $A_q$ are full moments including the identity direction, not connected moments with the identity removed.

## 4. Passage to Separated Correlations

For fixed $q$ all observables in (1) are ordinary finite choices. In comparing at a finite microscopic cutoff use the same numerical coefficients (3), with lattice characters divided by their finite reference means. Set $k=(q-f)/n$ for the fixed comparison end $f$ of L12. For a unit label the coefficient sum is at most $C q^{C_D} b_1^k$, with $b_1=M^{D+1/8}$. The error estimate (L12) costs $C a_1^k$ per unit coefficient, $a_1=M^{-D-1/4}$. Hence the separated error is bounded in the cutoff upper limit by
$$
C q^{C_D}(a_1 b_1)^k=C q^{C_D}M^{-k/8}\longrightarrow0\;. \tag{4}
$$
Here the constants for a cell may depend on its fixed physical size. They are uniform for sufficiently large volumes. The estimate concerns replacing an insertion at its own centre. Rounding the centre to a native point contributes a separate error going to zero by the modulus in the all-insertion proof.

For clarity about simultaneous products, place the centres in distinct cells with a common positive margin on a compact separated window. For each factor at finite cutoff write the loop combination as the sum of the desired polynomial, the difference with its matched polynomial, and the change of that polynomial's numerical parameter. Apply the mixed chessboard bound of M2, reducing to an aligned subcell independently at each site. By (L12) and (L13) the sum of the bounds of the last two terms is at most the right side of (4) times a fixed label norm in the cutoff upper limit. The first term has a uniform bound. Expand the finite product and telescope in the slots. The error is bounded by a constant depending on the finite list and the separation times the sum of the single-slot errors. No estimate of an absolute product of the divergent coefficients of the other slots is needed. This proves (2) for all finite orders. The estimates work also with a subset of the slots replaced, and with different levels. At fixed differing levels one can pass to a common finer native level with the true change of factors, as in [W1](POLYNOMIAL_WILSON_MIXED.md). In the reference division the factors cancel between numerator and denominator.

At each fixed common level only finitely many reference-divided Wilson lists occur for the chosen positions. Their reference means use $T_0$ and the same division at every volume. Let $s$ increase along a sequence on which all native Wilson lists have a limit. Since the error of (2) is uniform in the large volume, the Cauchy criterion first at fixed $q$, then as $q\to\infty$, proves the assertion on that sequence. Continuity on compact separated windows follows by the earlier uniform equicontinuity of the polynomial functions. If two Wilson limits agree on all these native lists, they give the same polynomial functions in this finite scheme. This implication is in one direction only. The moment–cumulant formula is a finite identity at each order, proving the connected version.

## 5. Spectators and the Reflection-Positive Space

A fixed disjoint native Wilson list can be retained in (2). Include its finitely many representation types in the original choice of open estimates. In the proof of (L12), keep those interval slots open at grid $q$ and use the common end fine enough for their geometry. Closure of the changing alternative is by selection of **its** whole cycle or none, leaving the spectator slots untouched. A term with a connection from the closing cycle to a spectator carries the positive distance between them in units of that grid. To see this, group the old entries by the cycle they meet and fill the missing slots of that cycle in the exponential, as in R6. Pure spectator terms factor out and the contraction of the bounded number of closing slots leaves their old projective run norm. Attaching the bounded path to the local origin costs a fixed constant at $q$. Retain the smaller exponential on the part reaching the spectator. The resulting mixed bound has an extra $e^{-c M^k}$ up to fixed powers of $M^k$ in the initial units. The number of possible spectator slots on a fixed period costs at most a further $C M^k$. After closure the argument of [W2–W3](POLYNOMIAL_WILSON_MIXED.md) propagates the changed scalar mark and the spectator open slots with the same estimate through the common end. On fixed native centres align at a fixed sufficiently fine end. There is no need for a time direction separating an entire Wilson polygon from the points.

For moving centres we give the extra estimate needed to enter [T3](POLYNOMIAL_MOVING_ROOTS.md) with a contour difference. At $q$ both $W_{q,K}(\lambda_q(v))$ and the microscopic target $F_K(v)$ have rooted norms bounded by $C q^{C_D} M^{(D+1/8)k}$ after the closed slots have been formed, by L13 and (3) of the all-insertion proof. The measurement sites are retained vertices up to that grid. Subsequently use the rounded centres of T3. Its permitted inverse rate per elementary step is $M^{D+1/6}$, so the starting bounds fit it, including the fixed change of end and word rounding. The component off the moving graph at the end tends to zero at a geometric rate. To estimate the unknown reading on the graph, test the difference by the fixed exterior system normal to one axis about its final rounded centre. On this reference cube the earlier aligned cell estimate of (L12)–(L14) applies to the **actual microscopic difference** at any one centre, since an aligned subcell can be chosen independently when estimating that single cell quantity. The transfer estimate with the opposite half-period then bounds the exterior response by the right hand side of (4) in successive upper limits, with constants for this fixed cube. The final centre displacement is at most a fixed number of terminal bonds. It is within the exterior margin. By (E4) the end reading is bounded by the sum of that error and the geometric off-graph error. The backward bounds of T3 now give the small terminal units required by W2. This proves the simultaneous replacement at arbitrary native approximations with any fixed positive distance to the spectator curves, even when the other centres require a different rounding history. The pure comparison without spectators uses only the simpler aligned cells of (L12).

For large volumes enclose the entire list with margin in one fixed cell, shorten its fully reflected array to a larger fixed cube and expand the finitely many reflected copies there. Apply the fixed-volume mixed estimate just proved on that cube, retaining the differences in the cells. Taking the fixed root preserves convergence to zero. The spectator factors have the symmetries and period independence of W. At each fixed measurement level the different recorded levels can be put on a common native grid by W1 of the mixed argument. Thus the additional volume assertion in Section 4 holds also with these native spectators.

For a polynomial inside an open positive-time interval the approximation can also be made in the reflected Hilbert space of [I, `prop:interval-insertions`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1143). For native centres strictly inside that interval consider the differences of the loop expressions (1) at any two sufficiently fine levels. By (L12)–(L14) and the bound on point motions in [the all-insertion proof](POLYNOMIAL_ALL_INSERTIONS.md), their reflected cell bounds tend to zero in the successive cutoff and volume upper limits. One can use the triangle inequality here directly by expanding the full array of a sum and applying the mixed chessboard inequality to each term. Its number of terms is accounted for by the binomial expansion before taking the root. At fixed levels the loop combination with finite reference means agrees in I's limit with the expression with continuum reference means and native divisors, by convergence of the numerical denominators. The reflected norm comparison for any product of the approximants follows also by expanding its Gram square in (2).

For a single insertion place a smaller time interval of width $b=uL^j$ around it with positive margins and a spatial cell of the same side around its spatial position. In the proof of I, lines 1152–1167, the normalised Schatten factor for this interval is bounded by the reflected cell bound of the enclosed test. The end-interval constants for a fixed vector are independent of the power. Taking the powers as in I, `eq:interval-powers`, shows that the two corresponding interval operators differ in norm by at most the same bound in the successive limits. Padding with the remaining empty transfer contractions gives norm convergence for the original interval. In particular the positive-time vectors lie in the completion of the Wilson lists. This gives no bound on removing both time margins and no assertion of bounded point operators at time zero.

## 6. Coincidences and an Example

The formula for a local quartic or higher normal product uses all its legs **inside** the one label in (1). If independent insertion points are to be smeared across a diagonal, first obtain the separated cumulant functions from (2). The [contact prescription](POLYNOMIAL_CONTACT_TERMS.md) then defines their extensions by the indicated Taylor subtractions. Equivalently cut away all pair distances below $\epsilon$, take the shrinking limit at that fixed positive margin on the subtracted test, then remove $\epsilon$ using (C1). This order makes the result unambiguous for that scheme. Wilson data restricted to distinct points cannot alone select finite distributions supported on a diagonal.

For example take the genuinely cubic tensor
$$
F_{01}\cdot[F_{02},F_{03}]\;.
$$
For the three-switch calculation the two orderings of the last two colour arguments give $T_3(X,Y,Z)-T_3(X,Z,Y)=T_2(X,[Y,Z])$. All one-pair terms have just one free invariant linear form, which is zero. The point and derivative selections in L4 isolate the three specified components. Thus the cubic bracket occurs in the spanning family even though it is odd in the colour variables and cannot be a polynomial in their pairwise scalar products. A prescribed interacting cubic field still uses the full finite calibration (3), since terms of other allowed dimensions are generated under integration. For more general colour tensors the paired terms cannot be discarded. They are what turns one trace into the full invariant algebra.

## 7. Three Explicit Selections of the Leading Terms

Here we calculate in the finite test (L1). Take the real metric on the skew Lie algebra, so $T_2(X,Y)=-\kappa_\pi X\cdot Y$ with $\kappa_\pi>0$. Denote a switch area in the template by $a_j=\delta_j^2$ and write $F_I=(da)_I(0)$ for the value of the linearised curvature in the polynomial test. These formulae determine which columns to select. The physical coefficients at fixed separation are obtained from Section 3.

**Weight four.** Choose two switches in planes $I,J$. At this weight the only retained parts of the point measurement are the two constant curvatures and the scalar contraction. Formula (L1) is
$$
-\kappa_\pi\big(a_1 a_2\,F_I\cdot F_J+d K_{12}\,1\big)\;.
$$
Thus the constant together with one real four-contour difference for each of the 21 unordered plane pairs is already a basis through weight four. These 21 groups can occupy a single layout with 42 switches. Only the prescribed two switches in a group are moved at once. There are at most $1+3\cdot21=64$ distinct nonconstant contours to evaluate, counting the common all-zero choice once. The six diagonal slots give the action-density direction. Three complementary slots with the orientation signs give the pseudoscalar direction.

**Weight six.** Take two three-switch groups with area products equal, ordering the planes as $01,02,03$ and $01,03,02$. All terms involving a contraction vanish by the trace of one generator. The first nonzero ordinary degree already has weight six, so no derivative of the curvature enters this particular column at that weight. Subtract the two alternating sums. The result of the test is
$$
-\kappa_\pi a_1a_2a_3\,F_{01}\cdot [F_{02},F_{03}]\;.
$$
A different choice for the defining representation of $SU(3)$ takes all three planes to be $12$ and uses the imaginary part. Its test is $a_1 a_2 a_3\operatorname{Im}\operatorname{tr}_\pi(F_{12}^3)$. These examples distinguish orientation information from a scalar square.

**Weight eight for $SU(2)$.** Use the defining representation with $t_j=-i\sigma_j$. The anticommutator gives
$$
T_4(X,Y,Z,W)+T_4(Y,X,Z,W)=2(X\cdot Y)(Z\cdot W)\;.
$$
Use two four-switch groups with the first two plane labels exchanged. In the four-leg part at weight eight this gives the indicated product times the four areas. The two-leg and zero-leg terms of (L1) are still present and must be removed by the lower rows, including derivatives of bilinears up to the chosen weight. Squaring the divided insertion on the identical path would supply no such subtraction and is not used.

The distinction between the integrated and pointwise assertions is proved in [the classical obstruction](SHRINKING_LOOPS_CLASSICAL.md).
