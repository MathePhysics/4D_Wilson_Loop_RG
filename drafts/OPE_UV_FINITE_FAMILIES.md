# Uniform projection of finite linear combinations in a scaling window

We give a separate finite-rank argument using [the joint limit on compact scaled configurations](OPE_UV_MOMENTS.md). It does not need the larger-period comparison or the fusion estimate of [the margin argument](OPE_MARGIN_TRANSFER.md). It permits arbitrary cancellations among the basis products of one fixed finite system. It also proves a generic version of [single-field detection](OPE_FINITE_SEPARATION.md) in the pure point case.

## 1. The finite systems

Use a common periodic infinite-volume limit, positive half and scale $r=L^{-q}$ in units $u=1$. In scaling coordinates take a fixed number of distinct points and, if desired, a fixed finite list of mutually disjoint simple native polygonal contours. Keep all point, contour and reflection separations positive, uniformly over a compact window of positions with the finite menu of shapes allowed in the joint calculation. For mixed inputs use retained-grid positions, or use [the moving-root proof](OPE_UV_MOVING_POINTS.md) for arbitrary separated point positions. Use the following columns.

* At a point take a basis of all single fields through a fixed weight $d_i$, including the identity. In the rank proof use $Z_q^{[d_i]}$ with a local coordinate polynomial basis homogeneous in ordinary degree and weight.
* On each contour take $1$ and **one** centred character with the nonzero leading quadratic current of [the joint calculation](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). The original divided character and the identity span the same space at every $q$.

Form all tensor products of these columns across the different positions. Denote their physical reflection vectors by the columns of $J_q$ and their Gram matrix by $H_q=J_q^*J_q$. Linear combinations may use coefficients depending on $q$. A point or contour omitted in one term uses the identity there. Multiplication of two alternatives at the same slot is excluded. In particular this argument does not combine two different representations on one contour which may have identical leading terms. Positions approaching one another in scaling units are outside this assertion. [The divided-difference argument](OPE_RG_MERGING_ALTERNATIVES.md) treats point positions on the time axis that may approach one another across different alternatives, under the stronger margin estimates.

## 2. Independence of the elementary Maxwell waves

In one colour take a basis of the independent linear curvature jets through each prescribed weight at each point, together with the circulation wave at each of the prescribed contours. The associated one-particle vectors in the positive half are linearly independent.

**Proof.** Pair a putative relation with arbitrary linear curvature probes in the negative half. The resulting two-form is a sum of differentiated covariance kernels at the points and of exterior curls of the closed-current potentials. All are real analytic off the finite union of points and curves, whose complement is connected. Thus the two-form vanishes throughout that complement.

At an interior point of a straight segment of one polygon, all other terms are regular. The segment has a nonzero inverse-square normal-tangential curl by [the segment calculation](OPE_UV_PROJECTION.md#3-the-norm-of-a-product). Its coefficient therefore vanishes. Repeat for every polygon. At a point, group the remaining singular terms by derivative order $j$. The corresponding kernels are homogeneous about the point of degrees $-4-j$. Multiply by the power of the distance corresponding to the largest $j$ and let the distance tend to zero along arbitrary rays. This highest homogeneous tensor vanishes on every ray. Its contraction with a reflected copy of the associated jet at any positive separation is consequently zero, by differentiation in the other argument. The free rank test in [P, lines 1919–1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1919) gives zero in the independent jet coordinates. Remove this order and descend through the others at each point. This proves independence. $\square$

Different colours are orthogonal before imposing invariance. Thus the span of these elementary vectors is an algebraic direct sum of the spaces belonging to the different slots, even though these spaces are generally not orthogonal in the one-particle inner product.

## 3. The full product Gram matrix

Let $H_{\rm f}$ be the limiting Gram matrix of the tensor products in Section 1. It is positive definite. To prove this, choose a nonzero combination and collect its terms of largest total particle number. Their highest-particle parts use no contractions between slots. The symmetric algebra of a finite direct sum is the tensor product of the symmetric algebras of its summands. The elementary independence in Section 2 therefore implies that the chosen local polynomial bases give independent products in this algebra. Restricting at a point to invariant polynomials preserves that independence. On a contour the two local elements are the constant and the nonzero colour square of its circulation. Thus the collected highest part is nonzero. Every cross contraction lowers the degree by two and cannot cancel it.

In particular the least eigenvalue of $H_{\rm f}$ has a positive lower bound on the stated compact sets. Apply the joint limit to the finitely many entries, with the alternatives strictly in the two opposite halves. For large $q$ there are positive constants independent of the coefficients and of the scaled configuration with
$$
 c\|z\|^2\leq\|J_qz\|^2\leq C\|z\|^2\; .
 \tag{1}
$$
This is a statement in the scaling coordinates on the finite input space. An arbitrary nonzero physical linear combination can be rescaled to have coefficient norm one in these coordinates, since the changes of basis on the slots are invertible. A bound on the relative approximation error thus holds for the entire physical span.

For a single output at $ry$, let $P_D(ry)$ be its projection through weight $D$. Use $y=e_0$ for the native mixed case. The proof of [the ultraviolet estimate](OPE_UV_PROJECTION.md#1-reflection-and-statement) now gives
$$
 \limsup_{q\to\infty}\ \sup_{z\ne0}
       \frac{\|(1-P_D(ry))J_q z\|}{\|J_q z\|}
       \leq C_\rho \rho^D\; ,
 \tag{2}
$$
where $\rho<1$ exceeds the maximum of $|x-y|/|x+y|$ over the scaled positions, with $y$ on the time axis. Indeed sum the finitely many free error bounds with coefficients of Euclidean norm one. Use (1) for the denominator and transfer the numerator by the finite Gram formula at fixed $D$. All constants may depend on the input bounds. In particular, for every $\epsilon>0$ one fixed weight $D$ suffices so that for all sufficiently large $q$
$$
 J_q^*P_D(ry)J_q\geq(1-\epsilon)H_q\; .
 \tag{3}
$$
No high-weight uniformity is asserted in the **input** filtration. In the estimate with the larger-period comparison, (1) likewise supplies the missing nonvanishing hypothesis in [the compact-family argument](OPE_MARGIN_TRANSFER.md#3-a-lower-bound-at-an-intermediate-margin). Each finite comparison there extends to a unit coefficient sphere by summing over the fixed finite Gram entries. Its later propagation is unchanged.

## 4. Generic detection at positive physical separation

Consider only polynomial inputs. Fix distinct points in the open half in scaling coordinates. Include the single output point $y$ in that half. Scale the positions and $y$ together by a real parameter $t>0$ and work in fixed physical label bases. The columns $J(t)$ are now the product columns in those physical bases. Let $U_D(t)$ denote the single fields through $D$ at $ty$. All entries of
$$
 B_D(t)=U_D(t)^*J(t)
$$
are real analytic on $0<t<\infty$, by [P, Section 14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2059). The two halves are always strictly separated. The proof of (2) works for any fixed interior $y$ by [analytic approximation of the unpaired waves](OPE_UV_PROJECTION.md#2-the-free-projection-and-its-rate) and a spatial translation of the half. For arbitrary $y$ the radius in that proof is $|x-y|/|x-\theta y|$, where $\theta$ is time reflection.

Choose a fixed $D$ giving (3) with $\epsilon=1/2$. At $t=L^{-q}$ for large $q$ the rectangular matrix has full column rank since the input Gram is strictly positive. This rank is unchanged by the invertible input and output basis changes used at the selected scale. At least one square minor is therefore a nonzero real analytic function of $t$. Its zero set in the positive interval is discrete. Off that set a finite family of single fields detects all the selected product columns. For a countable increase of the finite input bounds, the exceptional set for simultaneous detection is at most countable.

For two points on the time axis, joint translation of the pair to any other positive margin preserves injectivity of the full projection on their span, since $P$ commutes with the injective semigroup $T(s)$. Thus the statement is one about the gap even when the margin is then varied. It does not assert that the **same finite minor** remains nonzero under that variation.

The exceptional set in this proof is only a possible failure of the chosen minor. To remove it at every actual separation, [the simultaneous probe argument](OPE_POLYNOMIAL_PROBES.md) uses the stronger RG estimates. The analytic-minor argument makes no use of differentiability in the dilation of a Wilson contour and gives no such continuation for the loop positions.
