# The single-point OPE in the ultraviolet limit

Here the points, loops and distances from the reflection plane all shrink in the same units $a_q=uL^{-q}$. In this regime we obtain a geometric estimate for the limiting single-point error, including for arbitrarily many polynomial fields and Wilson loop insertions. This is a statement about the leading scaling limit in the physical reflection space. At a fixed physical separation the [four-point problem](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) remains.

The Yang–Mills input is the [proposed joint short-distance calculation](OPE_UV_MOMENTS.md). The point case uses its extension of the array argument of P, Section 13. The Wilson case also needs the estimates of its Sections 3–4 for a growing number of open slots. We give the projection argument separately to identify exactly which limits of moments it requires.

## 1. Reflection and statement

Use a common periodic infinite-volume limit, time reflection at zero and the half $t>0$. Take the output position $y_q=a_q y$ with $y=(a,\mathbf 0)$, $a>0$. Take $a=1$ for the native mixed calculation. Write $P_{D,q}$ for the orthogonal projection onto the span of **single** physical polynomial fields at $y_q$ through weight $D$, including the vacuum. This span contains every gauge-invariant polynomial in the filtration of [P, Section 3.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L190), with total derivatives retained. Its definition does not involve the choice of basis for the scaling argument. For every $q$,
$$
 P_{D,q}\longrightarrow P\quad\hbox{strongly as }D\to\infty\; ,
$$
where $P$ is the same projection for all $q$. Indeed the proof for [translated single fields](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) works from any interior base point.

Choose a fixed finite pattern in the positive half of scaling coordinates. Allow compact separated point windows and finitely many admissible shapes, with a common positive reflection margin. Use the placements of [the joint limit](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). Pure point positions are arbitrary. For mixed lists the grid calculation suffices when all the point positions are retained vertices in scaling units. For arbitrary separated point placements in mixed lists use the [additional moving-root estimate](OPE_UV_MOVING_POINTS.md) in every Gram test, including the reflected list. Use one of the following in each slot.

* At a point $a_q x_i$ take any continuum polynomial through a fixed weight $d_i$, possibly depending on $q$. Divide it by its own reflected vector norm. Omit zero vectors.
* At a contour $a_q C_j$ take the centred Wilson loop insertion $X_q(C_j)$ of [equation (1)](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule), or divide it by its own reflected norm. The real part, the complex character or its conjugate can be chosen individually.

Denote the product by $X(q)$. For $z=(t,\mathbf z)$ in the positive half put
$$
 \rho_y(z)=\left(\frac{(t-a)^2+|\mathbf z|^2}
                         {(t+a)^2+|\mathbf z|^2}\right)^{1/2}\; .
$$
Let $\rho_0<1$ be the supremum over the point and contour positions in these patterns. For any $\rho_0<\rho<1$ we claim that, uniformly over the allowed choices,
$$
 \boxed{\displaystyle
 \limsup_{q\to\infty}\ \sup_{X(q)}
 \frac{\|(1-P_{D,q})[X(q)]\|}{\|[X(q)]\|}
      \leq C_\rho\,\rho^D\; .}
 \tag{1}
$$
The constant depends on the pattern bounds and the input weight bounds, independently of $D$. We will show that the denominator stays bounded away from zero for these inputs. In particular one may also use unnormalised nonzero polynomial fields in the ratio. The estimates concern products of individual slots. For arbitrary linear combinations of the products of one fixed finite system, the [joint Gram bound](OPE_UV_FINITE_FAMILIES.md#3-the-full-product-gram-matrix) supplies the extra control of the denominator. That extension uses one centred character per contour and allows whole tensor product bases of polynomial fields at the points.

The projection error is decreasing in $D$ for each $q$. It follows from (1) that it tends to zero relatively along **every** sequence $D(q)\to\infty$. In fact the error is uniformly small on a whole quadrant $q\geq q_0,\ D\geq D_0$ for each desired tolerance. First choose $D_0$ in (1), then $q_0$ for this one order, and use monotonicity. This does not give a geometric bound along an arbitrary diagonal $D(q)$. Also
$$
 \lim_{q\to\infty}\ \sup_{X(q)}
 \frac{\Delta_*(X(q))}{S_*((\Theta X(q))X(q))}=0\; .
 \tag{2}
$$
The numerator uses the full fixed single-field space, since its projection is $P$.

## 2. The free projection and its rate

In scaling coordinates use the free Maxwell reflection space with the colours and Wick rule of the joint limit. Before restricting to invariant tensors take the two transverse polarisations in each colour with measure
$$
 \frac{d^3\mathbf k}{(2\pi)^3\,2|\mathbf k|}\; .
$$
A potential wave in a transverse spatial direction contains the multiplier $\exp(-t|\mathbf k|+i\mathbf k\cdot\mathbf z)$. Differentiate and antisymmetrise to form curvature waves and their jets. Temporal and longitudinal terms cancel on closed currents and curls by [P, lines 1919–1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1919). For a circulation use the integral of the potential wave, or integrate the curvature wave over a filling in the open half. Stokes' identity holds as a Hilbert-space identity by smoothness on the filling. This representation uses only the reflected separation for an individual current.

Let $v_{\rm f}(X)$ be the free vector of a pattern of normal polynomials and (2) of the joint moment note. It is the finite sum over partial Wick pairings within its own half, with the remaining waves in the symmetric tensor product. The inner product with another such vector supplies all the pairings across the cut. Internal contractions across distinct slots are kept at their actual positions. They are bounded on the compact separated windows. All remaining colour tensors are invariant under the single simultaneous adjoint action, since every contraction used an invariant colour pairing.

Let $P_D^{\rm f}$ project onto invariant single normal products through weight $D$ at $y$. For bounded input coefficients in any fixed finite jet bases,
$$
 \|(1-P_D^{\rm f})v_{\rm f}(X)\|\leq C_\rho\rho^D\; .
 \tag{3}
$$

**Proof.** Only at this stage replace any **unpaired** current by a surface integral of curvature waves. Cone each polygon to $y$ using triangles. The sublevel set $\rho_y(z)\leq \rho_0$ is a Euclidean closed ball contained in the positive half for $0<\rho_0<1$, as follows by completing the square. It contains $y$ and the entire set of triangles. In the degenerate case one may first increase $\rho_0$ slightly. No separation of these fillings from one another or from the other waves is needed. All same-side contractions have already been taken.

A curvature wave with any fixed derivatives is holomorphic for complex positions satisfying $\Re t>|\Im\mathbf z|$, by the exponential factor in its momentum integral. For a real point $z$ of this ball write
$$
 Z=tI-i\sum_{k=1}^3 z_k\sigma_k\;,\qquad
 W=(Z-aI)(Z+aI)^{-1}
$$
using the [two by two matrices of the translation argument](OPE_SEVERAL_POINTS.md#3-a-bound-uniform-as-the-output-positions-come-together). Since $(\sum_k z_k\sigma_k)^2=|\mathbf z|^2 I$ for real spatial coordinates,
$$
 W^*W=\rho_y(z)^2 I\; .
$$
Replace $W$ by $wW/\rho$ and apply the inverse transform $a(I+wW/\rho)(I-wW/\rho)^{-1}$. For $|w|\leq1$ the transformed positions stay in a fixed compact subset of the holomorphy domain, since $\rho_0/\rho<1$. At zero all positions are $y$, and at $w=\rho$ the real positions are recovered. Use the same variable $w$ for all remaining legs of a given term, leaving the already computed scalar contractions and surface integration weights unchanged.

If the initial total weight of the remaining elementary curvature jets is $s$, the coefficient of $w^j$ is a linear combination of invariant single normal products at $y$ through weight $s+j$. Indeed the chain rule differentiates the individual waves at most $j$ times in total. Each derivative adds one to the weight. These jets satisfy the free Maxwell equations. Invariance of the coefficient tensor is unchanged, so the result belongs to the full polynomial space of P in its free coordinates. The surface integrals of the coefficients lie in the same finite-dimensional space.

For $D\geq s$ the projected vector therefore vanishes through order $D-s$ after applying $1-P_D^{\rm f}$. The uniform bound on the unit disc and Schwarz's lemma on scalar pairings give $C\rho^{D-s+1}$ at the real positions. Here $s\leq\sum_i d_i+4\#\{\text{loops}\}$. Sum the finitely many terms and integrate over the bounded areas. Increasing the constant for the first finitely many weights proves (3). $\square$

## 3. The norm of a product

For a point at positive time the full free Gram matrix through each fixed weight is strictly positive by the free rank argument of P, including the vacuum. Its least eigenvalue is uniformly positive on a compact set in the half. A simple polygon also has a nonzero one-colour circulation wave. Here is a proof which does not require a nonzero signed area.

If the wave were zero, its pairing with every linear curvature on the other side would vanish. In terms of
$$
 A^C_\mu(z)=\oint_C G(z-x)\,dx^\mu
$$
this says $dA^C=0$ in the negative half, since the reflected polarisation formula computes exactly this pairing. The complement of a finite polygon in four dimensions is connected, and the kernel is real analytic there. Thus $dA^C$ would vanish throughout the complement. Choose a point inside a straight segment, a unit tangent $\tau$ and a unit normal $n$. At perpendicular distance $r$ from this point the contribution of a symmetric subsegment of length $2l$ to the tangential component is
$$
 \frac{1}{4\pi^2}\int_{-l}^{l}\frac{ds}{s^2+r^2}
     =\frac{1}{2\pi^2 r}\arctan(l/r)\; .
$$
The normal component from this subsegment is zero. The other segments are at positive distance. Consequently the normal-tangential curl has leading term $-1/(4\pi r^2)$, a contradiction. The sum of its normally ordered colour squares gives a nonzero vector in degree two, since the different colours have orthogonal two-particle spaces.

Now take a finite list in which every individual free vector is nonzero. For each slot choose its highest nonzero particle degree. For the point labels the nondegeneracy in each degree ensures that a formally higher degree with zero vector is zero in the Maxwell jet coordinates. The highest degree in the product comes from taking those highest parts and making no cross contractions. Its symmetric tensor is nonzero. Indeed all the finitely many waves appearing in these parts span a finite-dimensional space. Its complex symmetric algebra is a polynomial ring and has no zero divisors. Every term with a cross contraction has at least two fewer legs. This proves that the product vector is nonzero, including for inhomogeneous labels with vacuum components.

By continuity and compactness, if the point coefficients vary over a compact set with individual norms bounded away from zero, the product norms have a positive uniform lower bound. We use the finite menu of contours here. The same argument works if each loop is replaced by a bounded linear combination of the identity and its one prescribed centred insertion, provided the individual limiting norms stay away from zero. It does not apply to differences of two characters whose leading quadratic terms cancel.

## 4. Transfer to the Wilson measure

For fixed $D$ choose the output columns as follows. At each weight $d\leq D$ take the rows $Z_q^{[d]}(P)$ for a basis of the homogeneous part of **exact** weight $d$, at $y_q$. Include the constant only once. These rows form a basis of the filtered space through $D$ for large $q$. In fact the joint limit gives entrywise convergence of their Gram matrix $G_q$ to the free Gram matrix $G_{\rm f}$ at $y$. This latter matrix is strictly positive. The count through each weight agrees with the dimension of the actual filtered space and each new row lies in its own filtration. No triangular estimate uniform in $D$ is needed.

Write $u_{i,q}$ for these output vectors, $v_q=[X(q)]$ for an input, and $b_{q,i}=\langle u_{i,q},v_q\rangle$. With inner product linear in the second argument one has
$$
 \|(1-P_{D,q})v_q\|^2=\|v_q\|^2-b_q^*G_q^{-1}b_q\; .
 \tag{4}
$$
The limits needed are exactly those for the entries of $G_q$, the mixed column $b_q$ and the reflected product norm. Each is a separated moment in [the joint calculation](OPE_UV_MOMENTS.md), with no diagonal product on the reflection plane.

For each point input through $d_i$, expand in the **whole** basis $Z^{[d_i]}_q$ for that bound at the input position. Its single-field Gram matrix tends uniformly to the free matrix there. Thus the unit norm assumption bounds its coefficient vector above and away from zero. For a loop use the convergence of its reflected two-point function and Section 3. The moment convergence for all combinations with these bounded coefficients is uniform by the finite number of entries. In (4) we may therefore replace the input norm, column and matrix by their free counterparts with error $o_D(1)$, using precisely the same input coefficients for the corresponding free polynomial at each $q$. The coefficients themselves need not have limits.

This also transfers the positive lower bound of Section 3 to $\|v_q\|$. Now (3) and (4) give (1). In particular the same relative conclusion holds with an original uncentred $w_\pi$ in a slot, since it is its mean times the identity minus $\kappa_\pi X_q/(2\nu q)$ and the mean tends to one. The centred version in (1) tests the fluctuating part on its own scale.

For example, take a product of two arbitrary fixed nonzero physical polynomial fields at distinct positions in the scaling window. Their reflected four-point norm may grow as $q$ increases. Nevertheless, writing $X$ for their product and using any orthonormal basis of single fields at $y_q$ through $D(q)\to\infty$, we have
$$
 \frac{\displaystyle\sum_{d_i\leq D(q)}
             |S_*((\Theta\Phi_{i,q})X)|^2}
      {S_*((\Theta X)X)}
       \longrightarrow 1\; .
 \tag{5}
$$
The same conclusion holds for any patterns covered by (1). In particular this uses the entire polynomial filtration for the outputs, including all the derivatives and tensor components.

## 5. A limit of coefficient sequences

Use one ordering of the homogeneous labels. Orthogonalise the output rows of Section 4 by increasing weight. For each $q$ keep these rows successively as long as the construction is available and the Gram matrices are invertible. Complete all subsequent finite weights by the usual physical basis orthogonalised against the preceding ones. The first weight at which any such replacement is needed tends to infinity. Use the same ordering and positive diagonal normalisation for the free basis.

Suppose the input positions converge in scaling coordinates and the input coefficients in the indicated scaling bases converge. For centred loops use (1) of the joint limit. Let $C_q$ be the sequence of all single-field coefficients of this input in the chosen orthonormal basis at $y_q$, and $C_{\rm f}$ the free sequence. Then
$$
 \|C_q-C_{\rm f}\|_{\ell^2}\longrightarrow0\; .
 \tag{6}
$$
Each fixed block converges by continuity of the finite Gram orthogonalisation in Section 4. The squared tail above $D$ is at most $\|(1-P_{D,q})v_q\|^2$, and the corresponding free tail is bounded by (3). Use (1) at fixed $D$, then let $D$ increase. This proves (6). If the input coefficients vary in a bounded set without a limit, the same proof compares $C_q$ with the free sequence evaluated at those coefficients and positions.

A direct scalar consequence needs no convergence assumption on the spectators. For any admissible opposite vector $w_q$ of norm at most one, level truncation gives
$$
 \left|\langle w_q,v_q\rangle-
   \sum_{d_i\leq D}\langle\Phi_{i,q},v_q\rangle
                         \langle w_q,\Phi_{i,q}\rangle\right|
     \leq\|(1-P_{D,q})v_q\|\; .
$$
Here $\Phi_{i,q}$ also denotes its vector. Thus the ultraviolet error bound is uniform even over exterior states with no known scaling limit. If both sides have converging scaling data, their termwise products converge in $\ell^1$ by (6) and Cauchy–Schwarz. The limiting sum is the full free Wick correlation by (3).

The [coefficient calculation in ball coordinates](OPE_UV_COEFFICIENTS.md) gives the individual homogeneous pieces and an explicit generating function for every pairing of these limiting coefficients. It gives the geometric base $\rho_0$ with a polynomial prefactor when $\rho_0>0$ and computes the exact fraction of a centred Wilson loop insertion captured at weight four.

## 6. The order of limits

When the output witness is kept at a fixed physical distance use [the separate transport of the low coordinates](OPE_FIXED_WITNESS_LIMIT.md#3-why-the-match-survives-translation-to-b). A further different regime, in which the first point approaches the cut while the second stays a fixed distance away, is analysed in [the boundary Gram note](OPE_EDGE_GRAM.md).

For outputs consisting of single Wilson loops see [the density and approximation proof](OPE_UV_SINGLE_LOOPS.md). A separate [comparison over increasing time margins](OPE_MARGIN_TRANSFER.md) uses the finite-grid expression before the free limit and the fixed-order RG estimates to bound the relative error out to a fixed physical distance.

Equations (1)–(6) require no estimate uniform in the Taylor degree of a marked RG step. The geometric rate is a property of the limiting free projection, transferred at each fixed truncation. The two essential features of that projection are the availability of **every invariant tensor of the Maxwell jets** and the inclusion of products of derivatives on different legs at the output point. In the [example of a positive flat deficit](OPE_FLAT_DEFICIT.md) the analogous restricted ring omits a contraction channel of the full theory.

The moving output point and its changing basis are necessary qualifications for (1), (5) and (6). The full projection $P$ in (2) is independent of that choice. A component which is positive at a fixed physical scale but relatively negligible in the joint scaling limit remains possible. In particular (2) does not imply the fixed-geometry four-point identity, and neither (1) nor (6) gives the [growth estimate for the finite remainders](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders) when the reflection margin is kept fixed.
