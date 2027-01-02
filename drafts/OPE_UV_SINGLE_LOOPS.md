# Single Wilson loops as outputs in the joint ultraviolet limit

In the [joint scaling limit](OPE_UV_MOMENTS.md) a centred Wilson loop insertion has two curvature legs. Linear combinations of a fixed number of these leading quadratic terms cannot approximate an arbitrary polynomial product. There is more information in the **differences of contours** of [P, Sections 20–23](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2615). We calculate their full reflected vectors in scaling coordinates and prove a density statement. In particular the number of corners at which a route is varied can be bounded in terms of the number of input legs, independently of the number of derivatives in a desired approximation.

The result for Yang–Mills functions uses the growing reflected array calculation, including [the estimate for its coefficient extraction](OPE_UV_EXTRACTION.md). For inputs with point fields off the retained grid it also uses [the moving-root extension](OPE_UV_MOVING_POINTS.md). The free Hilbert-space assertion in Sections 3–5 is independent of these additional steps.

## 1. The two statements

Use the positive half of a periodic infinite-volume reflection space. Work at $a_q=uL^{-q}$ with the order of limits of [the joint calculation](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). Let $U$ be any nonempty open ball with closure strictly inside the positive half in **scaling coordinates**. The ball may be disjoint from all input objects. Choose the detecting irreducible representation $\pi$ of [P, line 2723](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2723), or the defining representation for $SU(N)$. Include it and its conjugate in the common construction. We use the layouts of [P, Section 22.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2795), so a chord–arc allowance strictly greater than two suffices. A square-only family is outside this assertion.

Let $\mathcal K_{\leq n}$ be the colour-invariant Maxwell Fock space through particle number $n$, including the vacuum. The one-particle space is the closed span of the curvature waves at positive times, with colour, in [the reflection construction](OPE_UV_PROJECTION.md#2-the-free-projection-and-its-rate). Write $\mathcal K$ for the closure over $n$. We use $n$ for particle count in this note, independently of the block length in P.

For an ordered trace tensor $T_m(X_1,\ldots,X_m)=\operatorname{tr}_\pi(d\pi(X_1)\cdots d\pi(X_m))$, denote contraction of the disjoint index pairs in $\mathcal P$ by $T_{m,\mathcal P}$. Choose $M_\pi(n)$ so that for every $j\leq n$ the real and imaginary parts of these tensors with $m\leq M_\pi(n)$ and $m-2|\mathcal P|=j$, with permutations, span the invariant $j$-tensors. Include the constant separately. Such a finite bound exists by [P, lines 2763–2790](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2763) and finite dimensionality. Take it nondecreasing. An explicit choice for $SU(N)$ and $n\geq 2$ is
$$
 M_\pi(n)=n+2\big(\lfloor n/2\rfloor-1\big)\leq 2n-2\; .
 \tag{1}
$$

**Free statement.** The closed span of the vacuum and the limiting contour differences supported in $U$ with at most $M_\pi(n)$ varied corners **contains** $\mathcal K_{\leq n}$. Individual differences may have higher particle number. Taking all finite numbers of corners gives exactly $\mathcal K$. There is an absolutely convergent scalar expansion in the orthonormalised limiting differences against any opposite vector.

**Yang–Mills statement.** Let $X(q)$ be an input from [the ultraviolet projection theorem](OPE_UV_PROJECTION.md#1-reflection-and-statement), using any fixed finite number of admissible loop insertions and polynomial fields. For a polynomial bound $d_i$ each monomial has at most $\lfloor d_i/2\rfloor$ elementary legs. For $k$ centred or uncentred loop insertions we may take
$$
 n=2k+\sum_i\lfloor d_i/2\rfloor\; .
$$
First divide each polynomial slot by its own reflected norm, and use the centred loop normalisation of [the joint limit, equation (1)](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule) or the original divided character. For every $\epsilon>0$ there is a finite menu of shapes in $U$, independent of $q$, for which
$$
 \limsup_{q\to\infty}\ \sup_{X(q)}
 \frac{\displaystyle\inf_{Y\in\mathcal W_q(U;\epsilon)}
                  \|[X(q)]-Y\|}
      {\|[X(q)]\|}\leq\epsilon\; .
 \tag{2}
$$
Here $\mathcal W_q(U;\epsilon)$ is the span of the vacuum and the vectors of the **individual** Wilson loops in that menu at scale $a_q$. The supremum permits the same compact windows and finite lists of shapes as in the projection theorem. Real and imaginary parts are implemented with conjugates. Every term in the approximant uses just one simple loop or the constant. There are no products of contours in an output term. One may keep the individual input fields unnormalised in (2) by homogeneity.

For the normalised inputs an approximant attaining the indicated tolerance has sum of absolute coefficients in the original W divisions bounded by $C_\epsilon q^{M_\pi(n)/2}$. We will also obtain a choice of menus with vanishing relative error, supported on $o(a_q)$ neighbourhoods of a prescribed interior point of scaling space. The rates in that last choice are qualitative.

## 2. The limit for a varying route on one contour

Choose $m$ disjoint route boxes of [P, lines 2797–2825](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2797). In box $i$ the two routes differ by a positively oriented coordinate square $S_i$. The $2^m$ simple contours $C_\sigma$ have the same directed lengths and ordered corner counts. Use coordinates in $\mathbb Z[1/L]$ in scaling units, with one common recorded native level for the alternatives. Clearing denominators amounts to a fixed offset of $q$. Write $S^{(0)}$ for the reference torus of P. Define
$$
 B_q=(\nu q)^{m/2}
       \sum_{\sigma\in\{0,1\}^m}(-1)^{m-|\sigma|}
        \frac{w_\pi(a_q C_\sigma)}
             {S^{(0)}(w_\pi(a_q C_0))}\; .
 \tag{3}
$$
The denominator is the **same number** on every route, including on the observation volume. Keep both real and imaginary components until after this division. Any fixed level offset in the prefactor gives the same limit. With several layouts at different recorded levels keep their original factors on changing to a common grid as in [P, line 172](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L172).

Let $J_i^\alpha$ be the linear Maxwell circulation around $\partial S_i$ of colour $\alpha$, with wave $u_i^\alpha$ in the reflection space. For $i\ne j$ write $K_{ij}=K(\partial S_i,\partial S_j)$ for the separated current covariance without the colour delta. The limiting vector of (3) is
$$
 v(S_1,\ldots,S_m)=
   \sum_{\mathcal P}
    \left(\prod_{\{i,j\}\in\mathcal P}K_{ij}\right)
       T_{m,\mathcal P}\left(\bigodot_{l\text{ free}}u_l\right)\; .
 \tag{4}
$$
The notation means to sum over all remaining colour indices in the original order of the trace and to take the symmetric product of the corresponding waves. The empty symmetric product is the vacuum. The sum includes all partial pairings, including the empty one. Different boxes on the **same** contour can be paired. Dropping these terms would discard precisely the contracted trace tensors needed below.

Here a limit of vectors means convergence of the finite Gram matrices and all the mixed columns against the other scaling inputs. Opposite sides of a Gram test have a positive time gap. Different alternatives on one side are never multiplied. The formula is also valid in joint moments with disjoint additional objects when all route alternatives stay separated from those objects. Use ordinary Wick pairings between slots in addition to the pairs already in (4).

### Proof of the transfer

Take the grid $p$ of [the joint calculation, equation (4)](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop), so $R=L^{p-q}\asymp(\log p)^4$. If necessary move a bounded number of elementary steps to allow the fixed subdivision of a template. There are $O(R)$ terminal bonds per alternative. The constants below may depend on the entire fixed layout.

1. At cutoff $K$ first use the separate auxiliary flat divisors $c_{C_\sigma,K}$ at $p$ and prefactor $g^{-m}$ where $g=X_{K,p}^{-1/2}$. From [P, lines 2950–2977](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2950), on a passing chart at log input $g v$ with $\|v\|_\infty$ bounded by a fixed polynomial in $h=\log p$, the closed alternating reading equals
$$
 \operatorname{tr}_\pi\big(\mathcal L_1(v)\cdots\mathcal L_m(v)\big)
                 +O(p^{-c} h^{C})\; .
 \tag{5}
$$
   The two-copy exchange of P cancels the degrees below $m$ up to exponentially small tails. In degree $m$ every varying place must be struck once. In the complete contraction the linear difference $\mathcal L_i$ consists of the represented circulation and correction curl rows local to the two routes. Its leading orientation is route one minus route zero. The Taylor remainder on the ball of radius $c/R$ costs $O(g h^{C})$ after the prefactor. These are estimates before any subsequent integration between grid $p$ and the grid at which one could close a bounded contour. We use no such later integration here.
2. On a common layout the early flat divisors have ratios $1+O(e^{-cR})$ by [P, lines 3092–3109](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3092). This uses the logarithm of the flat filling and the count of short oriented subwords, in addition to equality of the original W factors. One may use $c_{C_0,K}$ in every term. Indeed the error per cell in (5) is at most $C g^{-m} e^{-cR}$ times a bounded passing reading. The same comparison on the shortened quotient uses the period error of [P, line 2979](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2979).
3. In the reflected array, expand the finitely many alternatives per cell to remove the joining entries of the terminal logarithm. The cost per cell is now at most $\exp(C_m h)$, since $m$ is fixed. The [partial filling estimate](OPE_UV_EXTRACTION.md#3-divisions-and-the-summation-over-cells) still gives an error $\exp(C h^2-c'R)$ for the entire array. Recombine the alternatives **inside each cell** before the Gaussian replacement. A factor of $g^{-m}$ must not multiply an unspecified small error of the scalar density.
4. In the conditional Gaussian calculation [of the joint note](OPE_UV_MOMENTS.md#5-the-last-integral-for-any-fixed-moment) use the polynomial in (5) in place of the centred quadratic polynomial. It has fixed degree $m$ and the absolute coefficient sum in tree variables costs a fixed power of $h$, by the tree fillings and the weighted correction rows. The degree in the Gaussian moment estimate increases by a fixed amount. One chooses the cell exponent after this degree. In the full zero-mean Gaussian every pair now joins **different** linear places. The covariance of two leading circulations tends to (3) of the joint note. Each correction is smaller by at least one inverse power of $R$ by [P, lines 3066–3073](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3066) and [the point and current comparison](OPE_UV_MOMENTS.md#3-the-scalar-quadratic-term-of-a-contour). In particular there is no contraction of a circulation with itself. The conditional covariance and mean losses are controlled by the same disjoint translated boxes. This gives (4) for the flattened expression.
5. The common W divisor cancels exactly between numerator and denominator in (3). The new scalar multiplier on the **whole** auxiliary expression is
$$
 \left(\frac{\nu q}{X_{K,p}}\right)^{m/2}
 \frac{c_{C_0,K}}{\mathbb E_{K,T_0}\chi_\pi(U(a_q C_0))}\; .
$$
   The first factor tends to one by the [square calibration](OPE_UV_MOMENTS.md#6-returning-to-the-original-wilson-normalisation), and the second by [P, lines 3109–3113](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3109). Both real components are bounded in the limiting Gram tests by the previous step. The signed sum is therefore unchanged in the limit. Dividing each term by its own observation mean would require a different proof.

This proves the claimed moment transfer under the same marked estimates as the joint calculation. The higher degree does not require a uniform bound in $m$.

## 3. Density with a bounded number of varied corners

Let $\mathcal D_M(U)$ be the closed linear span of the vacuum and the real and imaginary components of (4) for up to $M$ switches, with the whole layout in $U$. Take $M=M_\pi(n)$. We shall show
$$
 \mathcal K_{\leq n}\subseteq\mathcal D_M(U)
                        \subseteq\mathcal K_{\leq M}\; .
 \tag{6}
$$
For the constant-only case use $M=0$. The second inclusion follows from (4). The first requires isolating an arbitrary partial pairing **in norm**. Rank after projection through a given weight would by itself say nothing about the higher-weight terms.

Take a vector $\xi$ orthogonal to $\mathcal D_M(U)$. For fixed $m\leq M$ and any prescribed order of coordinate planes $I_1,\ldots,I_m$, shrink and translate the layout of P into $U$, leaving strictly positive room for the independent boxes of its corners. This can be done on the dense native group of coordinates. Let the switching squares have sides $\delta_i$ at positions $x_i$ in the respective boxes. Divide (4) by $\prod_i\delta_i^2$ and send all the sides to zero. Each unpaired wave divided by its area converges in norm to the corresponding curvature wave $f_{I_i}(x_i)$ in the original half-space coordinates, with colour understood. This follows by integrating the norm-continuous wave over its square. Each contracted pair divided by its two areas converges by smoothness of the separated kernel. Thus $\xi$ annihilates both real components of
$$
 V_m(\mathbf x)=
  \sum_{\mathcal P}
      \left(\prod_{\{i,j\}\in\mathcal P}
              D_{I_i I_j}(x_i-x_j)\right)
      T_{m,\mathcal P}\left(\bigodot_{l\text{ free}} f_{I_l}(x_l)\right)\; .
 \tag{7}
$$
Real components here mean taking the real and imaginary parts of the colour coefficients in the real curvature basis. The native choices suffice by continuity. The wave is real analytic in position in the open half by its positive energy representation. Hence (7) is Hilbert analytic on the connected configuration space of distinct points there. Testing against $\xi$ and continuing from the product of open boxes gives the same vanishing at **all** distinct tuples. This continuation is applied only to (7). It presupposes no analytic deformation of a physical Wilson contour.

Fix a desired partial pairing $\mathcal P_0$. Assign an identical coordinate plane to the two places of each prescribed pair. Bring those points together at a positive time margin along a coordinate normal to that plane. First keep all other points a positive distance away. Multiply by the fourth power of the distance. The edge of this pair gives the nonzero constant $1/\pi^2$ by [P, line 1681](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1681). Every term omitting it tends to zero in norm, since the other scalar kernels and all the unpaired waves stay bounded. Repeat at distinct centres for each prescribed pair and remove the numerical factors. We have isolated the sum over pairings extending $\mathcal P_0$. In each extension with additional pairs the remaining unpaired word is strictly shorter. By induction on the number of free positions, subtract all these other terms. For zero or one free position none have to be subtracted. This proves that $\xi$ annihilates
$$
 T_{m,\mathcal P_0}\left(\bigodot_{l\text{ free}} f_{I_l}(x_l)\right)
 \tag{8}
$$
and both of its real components, with **no other particle degrees present**. The free labels and positions in (8) were arbitrary. Coincident free positions follow by norm continuity of the symmetric product. No singular same-side contraction remains in (8).

For $j\leq n$ all invariant colour tensors on $j$ positions are spanned by the tensors available in (8). The uncoloured one-particle waves span the one-particle space by definition. Their tensor products are total in each tensor power. Averaging over the compact colour group and symmetrising are continuous projections and commute. Therefore vectors (8) span a dense subspace in the invariant $j$-particle sector. This proves (6).

As a consequence the closed span over all finite $M$ is exactly $\mathcal K$. All the limiting vectors can be taken from countably many layouts, by using native parameters. Orthogonalise such an enumeration, keeping the vacuum and discarding null directions. For the resulting basis $v_i$ and any $v,w\in\mathcal K$,
$$
 \langle w,v\rangle=\sum_i\langle w,v_i\rangle\langle v_i,v\rangle\;,\qquad
 \sum_i|\langle w,v_i\rangle\langle v_i,v\rangle|
       \leq\|w\|\,\|v\|\; .
 \tag{9}
$$
For $v\in\mathcal K_{\leq n}$ one may use the basis obtained from just the restricted list with $M=M_\pi(n)$, by (6). This is a convergent series in the limiting differences. Absolute summability after separately expanding every basis vector into its raw lattice characters is not asserted.

## 4. The bound for the defining representation of $SU(N)$

Take $N\geq2$, $V=\mathbb C^N$ and complexify the colour space to $\mathfrak{sl}_N$. We give the bound (1) without a stable-range restriction on $N$.

Every invariant multilinear form on $j$ traceless matrices extends to one on $\operatorname{End}(V)^j$ by first removing each scalar part. Using the nondegenerate ordinary trace pairing, the extended form is given by an operator on $V^{\otimes j}$ commuting with the diagonal action of $SU(N)$. It therefore commutes with all $A^{\otimes j}$ for $A\in\operatorname{End}(V)$. Indeed the infinitesimal commutation extends complex linearly to $\mathfrak{sl}_N$ and the scalar action commutes automatically. Exponentiation and elementary matrix elimination give the invertible matrices, and continuity gives all matrices.

Here is the finite-dimensional commutant argument. The commutant of the permutation operators in $\operatorname{End}(V)^{\otimes j}$ is the subspace of symmetric tensors in the matrix factors, because conjugating permutes the factors. By polarisation it is spanned by $A^{\otimes j}$. The algebra spanned by permutations is unital and adjoint closed, so it equals its double commutant by the finite-dimensional bicommutant theorem. Hence the extended form is a linear combination of permutation traces. A cycle of a permutation gives a trace of the corresponding ordered matrix product by summing the repeated indices. On traceless inputs no permutation with a cycle of length one survives. Each surviving product thus has at most $\lfloor j/2\rfloor$ trace factors. Linear relations among permutation traces do not affect spanning.

To join two trace factors take the skew basis $t_a$ orthonormal for the manuscript metric. Write this metric as $-\lambda\operatorname{Tr}(XY)$ on the real skew traceless matrices, with $\operatorname{Tr}$ the ordinary trace and $\lambda>0$. Simplicity makes the two invariant metrics proportional. The trace pairing completeness relation gives
$$
 \sum_a t_a B t_a
      =-\lambda^{-1}\left(\operatorname{Tr}(B) I-\frac{1}{N}B\right)\; .
$$
Indeed the tensor with entries $\sum_a(t_a)_{ij}(t_a)_{kl}$ is $-\lambda^{-1}(\delta_{il}\delta_{jk}-\delta_{ij}\delta_{kl}/N)$ by removal of the scalar direction from the inverse trace pairing. Thus
$$
 \operatorname{Tr}(A)\operatorname{Tr}(B)=
          \frac{1}{N}\operatorname{Tr}(AB)
             -\lambda\sum_a\operatorname{Tr}(A t_a B t_a)\; .
 \tag{10}
$$
Each joining adds at most two contracted places and commutes with all previously specified contractions. Converting the final ordinary trace to the normalised one costs a scalar $N$. Hence at most $j+2(\lfloor j/2\rfloor-1)$ places suffice for $j\geq2$. There are no invariant one-leg forms. Taking real and imaginary parts gives (1) over the real colour space. This includes $SU(3)$ with its defining character.

In the special case of $k$ centred Wilson inputs only, the leading vector involves at most $2k$ legs. Thus $4k-2$ varying places per difference suffice. The bound concerns the number of switches on one layout. It does not bound the number of layouts required as the requested error decreases.

### Sharpness when the matrix size is at least the number of legs

For the defining representation and $2\leq n\leq N$, the first bound in (1) is the **least** possible maximum number of varied places for (6) with the limiting family (4).

To see this, the degree-$n$ part of (4) uses only the tensors with $m=n+2j$ and $j$ contracted pairs. One contraction within a trace can replace it by at most two traces, by (10). For a contraction between traces the same completeness relation gives
$$
 \sum_a\operatorname{Tr}(A t_a)\operatorname{Tr}(B t_a)
   =-\lambda^{-1}
       \left(\operatorname{Tr}(AB)
                 -\frac{1}{N}\operatorname{Tr}(A)\operatorname{Tr}(B)\right)\; .
$$
Thus after all contractions there are at most $1+j$ nonconstant trace factors. This bound survives permutations and taking real or imaginary components. Indeed complex conjugation of a trace on skew arguments reverses its order with the sign $(-1)^m$.

Choose a permutation $\omega$ of $n$ indices without fixed points, consisting of two-cycles and, for odd $n$, one three-cycle, so it has $\lfloor n/2\rfloor$ cycles. Evaluate the complex multilinear extensions of the trace tensors on the traceless matrix units
$$
 X_i=E_{i,\omega(i)}\;,\qquad 1\leq i\leq n\; .
$$
Every nonzero trace product using each $X_i$ once must have exactly the cyclic order of $\omega$ within its factors, since the successor of $X_i$ is forced by matrix multiplication. The corresponding product has value one. All products with fewer factors vanish on these inputs. This distinguishes the desired invariant tensor from the span of the tensors with $m<n+2(\lfloor n/2\rfloor-1)$.

The obstruction persists after symmetrising and taking Hilbert closure. Choose $n$ orthonormal uncoloured one-particle directions. There are arbitrarily many independent ones, for instance time translates of a curvature wave, since the distinct exponential factors are independent on a momentum ray where the wave does not vanish. Contract the $n$-particle projection against the ordered tensor of these directions on the spacetime factors only. This is a bounded map to the finite-dimensional colour tensor space. On a symmetric tensor it gives a sum of permutations of its colour tensor with scalar coefficients. Conversely, attaching the $n$ distinct orthonormal directions to the $n$ colour places of any invariant tensor and symmetrising recovers that tensor under this map up to a fixed nonzero factor. Hence the colour obstruction is an obstruction to (6).

For $n=2k\leq N$ this lower bound occurs for a product of $k$ disjoint centred contour insertions. Its highest sector uses the product of $k$ pair metrics with each circulation wave repeated twice. These $k$ waves are independent, since a vanishing linear combination would have zero exterior curl and the singularity at an interior segment of each disjoint polygon forces its own coefficient to vanish, as in [the current nonvanishing argument](OPE_UV_PROJECTION.md#3-the-norm-of-a-product). Test with their dual directions repeated twice. The surviving permutations within pairs and among identical metric factors leave the pair tensor unchanged. The two-cycle example therefore applies.

This lower bound concerns linear combinations of the **limiting vectors** (4). It does not exclude recovering another channel by magnifying subleading terms of the interacting contours with additional $q$-dependent cancellations.

## 5. Finite measurements in the Yang–Mills theory

The input scaling vectors used in (2) range over a compact subset of $\mathcal K_{\leq n}$ after taking closure. Indeed the point coefficient vectors in the finite scaling bases stay in a bounded set by the one-slot Gram bounds of [the projection argument](OPE_UV_PROJECTION.md#4-transfer-to-the-wilson-measure). The positions range over compact separated windows and the contour menu is finite. The free vectors depend continuously on these data. Their norms are uniformly bounded away from zero by [the product argument](OPE_UV_PROJECTION.md#3-the-norm-of-a-product). Denote one such lower bound by $c_0>0$.

By (6) and a finite net, choose finitely many limiting differences in $U$, together with the vacuum, whose span approximates this compact set with absolute error at most $\epsilon c_0/2$. Discard dependent columns in the limiting space. Write the remaining columns as $w_1,\ldots,w_s$ and their actual insertions, with (3) as written, as $W_{i,q}$. A real or imaginary component counts as one column. Define
$$
 (G_q)_{ij}=S_*((\Theta W_{i,q})W_{j,q})\;,\qquad
 (b_q)_i=S_*((\Theta W_{i,q})X(q))\; .
$$
For each fixed finite choice $G_q$ tends to the positive definite Gram matrix of the $w_i$. The input column and norm squared differ by $o(1)$ from their free values for the same input coefficients and positions, uniformly in the input family, by Section 2. In particular for sufficiently large $q$ the following coefficients give a bounded vector,
$$
 \alpha_q=G_q^{-1}b_q\; .
$$
By orthogonal projection the squared error is exactly
$$
 \left\|[X(q)]-\sum_{i=1}^s(\alpha_q)_i[W_{i,q}]\right\|^2
         =\|[X(q)]\|^2-b_q^*G_q^{-1}b_q\; .
 \tag{11}
$$
It differs uniformly from the corresponding squared free error by $o(1)$. The lower norm bound proves (2). This uses an actual Gram projection onto the selected differences. In particular the estimate remains valid after enlarging the space to all of their raw alternatives. A small singular value in that larger system need never be inverted.

The maximum number of alternatives in an individual column is $2^{M_\pi(n)}$ before taking components. The reference means in (3) are bounded away from zero for all these fixed shapes. Boundedness of $\alpha_q$ therefore proves the stated $C_\epsilon q^{M_\pi(n)/2}$ bound on the sum of absolute raw coefficients. When the input is made of Wilson loops only, (11) requires exclusively Wilson moments and the known constants. The two sides of each Gram entry are separated, irrespective of intersections among candidate contours on the same side. For an opposite list of reflected norm at most one the absolute scalar error is bounded by the vector error in (11).

### Output supports small even in scaling units

Fix an interior point $y$. Use balls about $y$ of radii tending to zero and tolerances $1/j$ at successive stages $j$. For each stage choose a finite menu as above. Take strictly increasing cutoffs in the **scale index** $q_j$ large enough for that whole stage to have relative error at most $2/j$, and so that its raw coefficient constant is at most $q^{1/j}$ for $q\geq q_j$. If desired also bound the total number of alternatives in that stage by $q^{1/j}$. Keep that menu until the next stage. For the resulting approximants $Y_q$,
$$
 \frac{\|[X(q)]-Y_q\|}{\|[X(q)]\|}\longrightarrow0\;,\qquad
 \sum_\alpha|\lambda_{\alpha,q}|
           \leq q^{M_\pi(n)/2+o(1)}\; ,
 \tag{12}
$$
where $\lambda_{\alpha,q}$ multiply individual W insertions or the vacuum. Every output contour lies in a ball of radius $o(a_q)$ about $a_q y$. The proof first fixes a menu and only then lets $q$ grow. It requires no uniform estimate on W's factors at arbitrary simultaneous changes of recorded levels. The sequence $q_j$ is not estimated by this argument.

For example a product of $k$ centred but **unrescaled** characters $w_\pi-S_*(w_\pi)1$ in the defining $SU(N)$ case has norm of order $q^{-k}$ in this geometry. Undo the input multipliers (1) of the joint note. The approximation then has absolute vector error $o(q^{-k})$ and raw coefficient sum at most $q^{k-1+o(1)}$ up to fixed input constants. A single centred insertion can thus be moved, in the sense of relative approximation by a sum of single contours, to an arbitrarily small region of the scaling half-space.

## 6. Scope of the conclusion

Projection of the dense span onto any finite weight space gives full rank there. The transport back to Yang–Mills uses each finite Gram matrix at a time. It does not claim that single Wilson loop insertions are total in the interacting reflection space at a fixed physical scale. In (12) the input product and its reflection margin shrink together. Products at fixed separation require a distinct estimate. For a fixed reflection margin and a shrinking product see [the relative comparison](OPE_MARGIN_TRANSFER.md#7-fixed-margin-outputs-with-individual-wilson-loops) and its [fixed-order reconstruction input](OPE_WILSON_OUTPUT.md).
