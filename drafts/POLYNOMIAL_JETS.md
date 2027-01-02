# All Invariant Tensors and the Linearised Step

This note uses the straight grids and fixed block $M$ of [the scalar comparison](POLYNOMIAL_SCALAR_LIMIT.md). We keep the identity, all total derivatives, and every invariant colour tensor. No assumption about generation of an invariant ring by characters occurs. The letter $D$ denotes a fixed upper bound on engineering dimension. All constructions in this note take place before choosing the final physical grid for the insertion.

## J1 Local Labels

In this note use the skew form of the Lie algebra, equivalently multiply the Hermitian potentials of C by $i$. In local coordinates put $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu]$ and $\nabla_\mu=\partial_\mu+[A_\mu,\cdot]$. A label is a real invariant polynomial of the finite arrays $\nabla_{\lambda_1}\cdots\nabla_{\lambda_r}F_{\mu\nu}(0)$, extended by complex linearity. Give each jet weight $r+2$. Use the following separated-point convention for the equations of motion. Normal insertions proportional to the equations and their covariant derivatives are set to zero modulo contact terms. Below we give the integration identity implementing this convention. It does not set total derivatives of other fields to zero.

Here is a coordinate description that retains nonlinear commutators in the reduction. On a formal neighbourhood impose $x^\mu A_\mu=0$ and write $A=\sum_{l\ge1} A_l$ in homogeneous polynomials. The gauge is obtained by solving the transport equation along rays with value one at zero, recursively on powers of the radial variable. The remaining frame at the origin acts by one simultaneous conjugation. Equivalently,

$$
A_\mu(x)=\int_0^1 t x^\nu F_{\nu\mu}(tx)\,dt
$$

in that gauge. This identity follows by differentiating $t A_\mu(tx)$. Along a ray $x\cdot\nabla=x\cdot\partial$. Thus $A_l$ can be recovered from the symmetrised covariant derivatives of order $l-1$ of $F$. Conversely substitute $A$ in the ordered derivatives to recover the original jets. $A_l$ has weight $l+1$. There is no need to commute ordered derivatives by discarding their brackets.

Write $\mathscr M_l$ for the space of homogeneous degree $l$ Maxwell potentials modulo homogeneous gradients, with colour in the given algebra. The Maxwell equation is $(\Delta\,1-\partial\operatorname{div})A_l=0$. Each class has a unique radial representative, by subtraction of $\partial(x\cdot A_l/(l+1))$. The space $\mathscr M_0$ is zero. Fix once and for all an orthogonal and colour equivariant choice of right inverse in the following recursion. In degree $l-2$ the full equation $\nabla^\mu F_{\mu\nu}=0$ prescribes

$$
(\Delta\,1-\partial\operatorname{div})A_l=R_{l-2}(A_1,\ldots,A_{l-1})\;.
$$

The right side is divergence-free when earlier equations hold, since $\nabla^\nu\nabla^\mu F_{\mu\nu}=0$ by antisymmetry and the bracket of each component with itself. For surjectivity first solve the componentwise Laplace equation on homogeneous polynomials. This is possible by the formula $\Delta(|x|^{2j}H_k)=4j(k+j+1)|x|^{2j-2}H_k$ in four dimensions for harmonic $H_k$, with the corresponding harmonic decomposition obtained by induction on degree. The divergence of this solution is harmonic. For a harmonic scalar $p$ of degree $r$, the vector with components $x_\mu p-|x|^2\partial_\mu p/(2r+2)$ is harmonic with divergence $(4+r-r/(r+1))p$. Subtract such a vector to impose zero divergence and finally take the radial representative. This gives the required equivariant right inverse. With that choice the general $A_l$ is the prescribed particular solution plus a free $a_l\in\mathscr M_l$. All particular terms are polynomial of weight $l+1$ and have at least two factors. This recursion describes the finite jets exactly, including identities among ordered derivatives.

Let $\mathscr P_D$ be the space of invariant scalar polynomials of weighted degree at most $D$ on $\bigoplus_{1\le l<D}\mathscr M_l$, with the weight of $\mathscr M_l$ equal to $l+1$. Include the identity. Denote the part of ordinary polynomial degree $r$ by $\mathscr P_{r,D}$. Each input label has an image in this space by the recursion, and all of $\mathscr P_D$ is obtained since $a_l$ is recovered from $A_l$ and lower terms. The substitution of the particular solutions is triangular and uses no division by the data. More explicitly any change from a raw radial jet to its reduced expression is a sum of multiples of equations and their derivatives. At each order project the equation onto divergence-free targets by a fixed linear projection, apply the right inverse and subtract. The projected difference is a linear combination of that equation and the earlier differences. Taylor's polynomial identity for a difference of products proves the assertion inductively. In radial coordinates ordinary derivatives of the equations can be replaced in this ideal by covariant derivatives plus earlier terms.

For clarity, a lattice version of a redundant insertion follows directly from the specified measure. Write $H$ for the Wilson action without bare strength, $\beta=g_0^{-2}$, and $L_{e,a}$ for differentiation by left multiplication on a positive bond in an orthonormal Lie algebra basis. For any polynomial vector $u_e$ transforming at the initial vertex, the scalar

$$
\sum_{e,a}\bigl(u_e^a L_{e,a}H-\beta^{-1}L_{e,a}u_e^a\bigr) \tag{J1}
$$

is invariant. Against an insertion independent of the differentiated links its expectation vanishes by integrating a Haar derivative. The second term includes derivatives of **all factors of the vector**, even those at the same point. The first term is the lattice equation multiplied by that vector. To see its symbol, the two plaquette occurrences for each transverse direction give the difference of the positive projected plaquette imaginary parts at that site and at its backward neighbour transported to the site, with the orientation sign of the bond. This follows by differentiating $\operatorname{Re}\operatorname{tr}U(\partial p)$ on the occurrence of the bond and on its inverse. Division by the third power of the spacing gives the covariant divergence of curvature up to the conventional overall sign. Taking transported differences and shifting the finite sum onto $u_e$ gives the corresponding equation derivatives. The other factors have the polynomial lattice representatives in [the main note](RENORMALISED_POLYNOMIALS.md). Formula (J1), with the chosen sign and spacing factors, realises the zero convention on the ideal in separated products. In particular it is the normal insertion which vanishes there. The unsubtracted product of lattice equations need not vanish. The identity is always represented by one.

## J2 A Space of Jets for a Rooted Function

Take the coordinate-order spanning tree of the infinite unit grid based at zero, with path length $|x|_1$ to $x$. A bond of negative orientation is read by inversion. For each positive nontree bond $e$ take the loop from zero along the tree, across $e$, and back by the tree. In a neighbourhood of the identity let $y_e$ be its log. These are independent coordinates in tree gauge with residual conjugation at zero. Equivalently one may use the projection on the skew algebra of $(U-U^{-1})/2$ around each such loop. Its derivative at identity is one. In particular finite Taylor polynomials in the log coordinates to any prescribed degree are represented by actual polynomials in the links by truncating that analytic change of coordinates. Transports to endpoints use products and inverses of unitary links. Invariance is exact if one takes the invariant contraction, or averages the polynomial over the single frame at zero.

For $r\geq1$ take symmetric, simultaneous-colour-invariant coefficient tensors on $r$ nontree bonds, with all colour indices, and the norm

$$
\|a\|_{E_r}=\sum_{e_1,\ldots,e_r} e^{\kappa\max_i |e_i|}\,|a(e_1,\ldots,e_r)|\;,
$$

where $|e|=1+|e_-|_1$ and the finite-dimensional tensor norm is Euclidean. Denote the resulting Banach space by $E_r$ and take $E_0$ to be the scalars. Work over the reals or complexify for spectral arguments. $\kappa>0$ is sufficiently small for the finite maximum jet degree being used. The degree-$r$ coefficient of a rooted ordinary family on passing data belongs to $E_r$. For a connected support of size $l$ through the root, product Cauchy on the active physical chart with auxiliary links fixed at one costs a fixed factor per derivative and $C_r(1+l)^r$ for possible arguments. Tree gauge means simply setting the other links to one. Thus $\kappa$ below a fixed fraction of the bottom exponent suffices. The total is independent of the fixed auxiliary choice by the weak identity. The mandatory part has zero jet. All coefficient conventions are Taylor coefficients, including the factorial. The full jet through any finite degree is bounded in this norm on the ladder of [R2](POLYNOMIAL_ROOTED_RG.md).

For a linear potential $v$ let $\mathsf P v$ be its tree coordinates, obtained by adding the tree path sums with the appropriate signs at the two ends. Let $\mathsf J y$ extend a tree array by zero on tree bonds. Then $\mathsf P\mathsf J=1$ and $\mathsf J\mathsf P v-v$ is a gradient. These linear operations act on each colour. We retain the tree paths in every support used for polynomial representatives.

## J3 Polynomial Solutions of the Flat Energy Equation

Write $K$ for the Hessian in unit link variables of the common limiting regular energy of I at identity, acting on all bonds. Use the same letter only in this discussion for that operator, with no cutoff index. It is a translation-invariant convolution with exponentially summable coefficients, annihilates gradients, and is elliptic on their orthogonal complement, by [I, lines 2310–2315](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2310) in straight coordinates. Its colour part is the identity. We need its polynomial solutions, including every derivative order. Leading-order ellipticity alone would not identify them.

Define $\mathcal S A$ by averaging the line integrals of a continuum potential along unit edges over translations in the centred unit cube, with Lebesgue volume one. In midpoint Fourier coordinates its multiplier is the diagonal $R(p)$ with entries

$$
r_\mu(p)=b(p)\operatorname{sinc}(p_\mu/2)\;,\qquad
b(p)=\prod_{\lambda=0}^3\operatorname{sinc}(p_\lambda/2)\;,
$$

where $\operatorname{sinc}(t)=\sin(t)/t$ with value one at zero. On polynomials a multiplier analytic at zero acts by its finite Taylor series in $-i\partial$. Sampling polynomial values at the edge midpoints is injective. Since $R(0)=1$, this prescription is invertible on polynomial arrays, preserving the degree filtration. Sampling gradients gives lattice gradients of averaged scalar values.

**Lemma J.** The polynomial null fields of $K$, modulo gradients, are precisely the sampled polynomial Maxwell solutions $\mathcal S A$ modulo gradients.

**Proof.** Remove the gradient of the endpoint average in the flat projection of I, [line 1724](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1724). Modulo gradients the projections concatenate. At finite depth with microscopic spacing $a$ in last-grid units, the first sharp step is integration along a straight link of length $La$, with no average of offsets. The following centred averages concatenate into the mean over the centred offset grid of spacing $La$ in the unit cube, with the integral along a unit segment on the microscopic grid. At each fixed momentum the multiplier therefore tends to $R$. On gradients the full map gives the gradient of the restricted site field, which is onto, so minimising the energy with the averaged constraint modulo gradients gives the same curvature as the exact constraint. The real form of the fine transverse energy in a Bloch fibre can be computed by allowing a free gradient and minimising the full componentwise Laplacian energy on a representative. The fine gradient chosen to minimise this latter norm is precisely the transverse representative. In each component the unconstrained covariance of the averaged value is the sum of its squared multiplier over aliases divided by the fine Laplacian symbol. This follows by minimising a positive diagonal quadratic with one linear constraint, or by the Schur complement. Minimising over the remaining coarse gradient gives, for real $p\ne0$,

$$
K(p)=D-\frac{Dvv^*D}{v^*Dv}\;,\qquad v_\mu=2i\sin(p_\mu/2)\;,
$$

where $D$ is diagonal and its $\mu$ entry is the reciprocal of that sum. This is the same elimination as in [I, lines 3529–3536](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3529), with the first sharp step included in the offset count. For the limiting sum use frequencies $p+2\pi k$ with $k\in\mathbb Z^4$, squared modulus $|r_\mu(p+2\pi k)|^2$ and denominator $|p+2\pi k|^2$. To justify taking the limit, the sum of squared offset multipliers over a complete period of the offset grid equals one by the finite Fourier isometry. There are at most $L^4$ such repetitions in the microscopic zone, and the parallel line mean has modulus at most one. The tail past radius $a_0$ therefore costs $C_L a_0^{-2}$ by the sine lower bound on that zone. The noncentral part of the limiting sum is analytic near zero by the locally uniform bound $C\prod_\lambda(1+|k_\lambda|)^{-2}$ after complexifying the squares by the product of opposite phase multipliers. Possible midpoint alias signs cancel in the squares. The finite-depth Hessians tend to the common Hessian by [I, `U:eq:regswitch`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2546) and the bounded analytic continuation there. One may first use finite periodic waves, then density and continuity.

Set $\lambda=p^t p$ for the polynomial symbol. Then $D=\lambda R^{-2}E$ with $E=1+\lambda C$ analytic diagonal near zero. Indeed the reciprocal sum before inversion is $r_\mu^2/\lambda$ plus an analytic function. Since $v=iRp/b$, direct multiplication gives

$$
R K R
=E\left(1-\frac{p p^t C}{1+p^t C p}\right)(\lambda\,1-p p^t)\;. \tag{J2}
$$

All the factors to the left of the Maxwell symbol on the right are analytic and invertible near zero. The identity at real momenta extends there as an analytic identity. Acting on polynomials proves the lemma, since the scalar sampling of gradients is also invertible on scalar polynomials. $\square$

Let $B$ be the linearisation at identity of the common ordinary deterministic substitution from output data to the stationary input field, including the inverse drift, in the rooted forest. Write $B_{\rm tr}=\mathsf P B\mathsf J$. Then for a homogeneous Maxwell solution of degree $l$,

$$
B_{\rm tr}\mathsf P\mathcal S A_l=M^{-l-1}\mathsf P\mathcal S A_l\;. \tag{J3}
$$

Here the grids on the two sides are expressed in their own units. To check this, first use the unperturbed drift. Its linearisation and its inverse fix the kernel of $K$ since the linearised flow and displacement are driven by the gradient, whose differential is $K$. For the projection $Q$ of ratio $M$ write $R_0$ for the regular lift without drift. Differentiating the constrained minimum at identity gives $Q R_0=1$ and $K R_0=Q^* K$ with the two Hessians in their respective grid units. Indeed the derivative of the energy at the minimum is the Lagrange multiplier paired with the constraint variation. There is no volume rescaling of the classical energy in four dimensions. These identities hold in the common limit by nesting and the convergence of the regular lifts on fixed weak periods in [I, lines 2558–2562](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2558). They apply to polynomials by exponential decay, lifting the kernel identities from larger periods. The linear drift perturbation of [S2](POLYNOMIAL_SCALAR_LIMIT.md) will be included in the small remainder of the integrated step.

Thus a sampled null field lifts to a null field of polynomial growth. Every polynomially bounded lattice solution of $K v=0$ is polynomial modulo a gradient. Indeed the Fourier series defines a distribution by pairing the sequence with rapidly decreasing Fourier coefficients of smooth tests. Away from zero the elliptic transverse symbol has a smooth inverse on the transverse subspace. Hence the curl has transform supported at zero. A distribution supported at a point has finite jet order. Take a finite differentiability bound from the polynomial growth, cut a test with zero jet of that order to a ball of radius $\epsilon$, and bound the derivatives of its product with the rescaled cutoff by Taylor's formula. They tend to zero. Thus its coefficients are polynomials. A closed polynomial curl has a polynomial primitive. For instance form tree paths in coordinate order. The resulting potential on each edge is the signed sum of the curl over the rectangles between that edge's two paths. Summing a polynomial to a variable integer endpoint is polynomial, including negative endpoints by signed summation, as follows in the binomial polynomial basis. Vanishing curl then identifies the two potentials modulo gradients on the full grid. This reasoning also works one leg at a time for tensor arrays. On polynomial classes $Q$ takes $M^{-1}\mathcal S[A(\cdot/M)]$ to $\mathcal S A$ modulo a gradient, by partitioning the unit cube into $M^4$ smaller cubes and concatenating the segments. It is invertible on those classes. This proves (J3).

## J4 The Compact Diagonal Operators

For $r\geq1$ define $L_r$ on $E_r$ by composing each leg with $B_{\rm tr}$. The coefficient action is the transpose in each leg, so the dual action on arrays uses $B_{\rm tr}$ in each leg. There are constants $C_M,\gamma_M>0$ with

$$
\sum_{e'} |(B_{\rm tr})_{e,e'}|e^{\xi|e'|}
\leq C_M (1+|e|)e^{\xi |e|/M}\qquad(0\leq\xi\leq\gamma_M)\;. \tag{J4}
$$

Indeed the regular old link in the forest has derivatives with a summed exponential tail about its owner in output units by [I, lines 2005–2033](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2005). The change of tree at the origin sums at most $C(1+|e|)$ such rows, all with owners within $|e|/M+C$ of the origin. At fixed $M$ the same argument through any fixed Taylor degree gives a polynomial in $1+|e|$ and the exponent $a\xi |e|/M$ for a derivative of order $a$ with the sum of its $a$ input distances. We specify below the weights used when orders differ. These estimates also hold before switching. On every bounded set of indices the coefficients converge to the common ones as the microscopic depth tends to infinity. Indeed approximate by periodic data on a large fixed grid with the prescribed arguments, use the exponential tail for the repeated arguments, and use the regular convergence of I, lines 2558–2562. Analytic derivative convergence follows by Cauchy on smaller charts and uniform bounds, or by finite differences with uniformly bounded next derivative. For the real weak stationary lift the gauge at the root is fixed. Thus (J4) gives norm convergence for the diagonal operators.

Take $\kappa<\gamma_M$ small enough for all the indicated support losses. For a row on a tuple of old links put $l=\max_i|e_i|$. The weighted sum of output columns is at most $C_{M,r}(1+l)^r e^{\kappa l/M}$ by paying the distance weight on an argument of maximal distance, and sum the other legs at zero exponent. Dividing by $e^{\kappa l}$ gives a ratio tending to zero. Thus $L_r$ is compact by truncating first the input and then the finitely many output sequences. In a nonlinear derivative block the same estimate holds with a fixed polynomial in $1+l$ by charging the maximal distance to its one incident argument in the derivative expansion. This uses the connected row estimates with one distance exponential, never a separate full distance exponential on every leg. Consequently the same $\kappa$ can be used across all grades $r\leq N$. It may be reduced at the outset to permit the finite Gaussian contractions in the [short-distance check](POLYNOMIAL_UV_RANK.md), which use only a fixed fraction of the unweighted support and matrix exponents.

Define the reading
$\pi_r:E_r\longrightarrow\mathscr P_{r,D}$
by substituting $\mathsf P\mathcal S\sum_l a_l$ for $y$, retaining terms of weight $\leq D$. Use the scalar constant for degree zero. The map is onto. The finite-dimensional space of sampled polynomial solutions is separated by nontree links by Lemma J and the tree identity. A finite set of link coordinates therefore has an injective restriction, with a linear left inverse. Pull back a prescribed polynomial and average it over the common colour frame. Averaging has the required action since the target is invariant. We may take the preimage homogeneous in the link coordinates. Denote such a fixed right inverse by $J_r$. On the physical readings $L_r$ acts by $M^{-w}$ in weight $w$, by (J3). The space $F_r=\ker\pi_r$ is invariant.

Let $\mathcal U_r$ be the linear span of the coefficient tensors of

$$
\langle u(y),\,K\mathsf J y\rangle\;, \tag{J5}
$$

where $u$ is an arbitrary finitely supported colour-equivariant link vector, homogeneous of degree $r-1$ in finitely many tree variables, expressed in the tree frame. The pairing is a sum over the indicated links, including tree links if desired. These tensors are in $F_r$ by Lemma J and the gradient identity. At the nonlinear level choose the transported polynomial representative in J2 for $u$, transporting back to the initial site of each link. Its left-vector action on that link is gauge covariant. The operation realising (J5) at the leading degree, including its exact integral identity, is given in [the rooted polynomial step](POLYNOMIAL_GENERAL_STEP.md).

## J5 Removing All Nonphysical Slow Modes

**Proposition J.** For each $r\geq1$ there are finitely many vectors of (J5) and bounded linear functionals on $F_r$ whose corresponding sum of rank-one maps $U_r$ makes the restriction $L_r|_{F_r}+U_r$ have spectral radius strictly less than $M^{-D-1/2}$. The feedback can be chosen real. It suffices to use a strict radius bound between $M^{-D-1}$ and $M^{-D}$ if the contour of that radius meets the spectrum.

**Proof.** Write $a=M^{-D-1/2}$. We show that for $|\lambda|\geq a$ no nonzero left eigenfunctional of the restriction annihilates $\mathcal U_r$. Extend a putative functional to $E_r$ using $1-J_r\pi_r$. By duality of the weighted sum it is represented by an array $Z$ with growth at most $C\exp(\kappa\max_i|e_i|)$, symmetric and colour invariant by averaging. The eigenrelation says

$$
(B_{\rm tr})^{\otimes r} Z=\lambda Z+P\;,
$$

where $P$ is a linear combination of the sampled solution tensors representing the finite readings. Those tensors are polynomial in the link coordinates of the lattice, by the signed tree sums, and are killed by $K$ in each extended leg. Annihilation of (J5) gives $K$ applied in each leg of $(\mathsf J)^{\otimes r}Z$ equal to zero. Indeed fix all indices except the one acted on, then the output link. Any testing colour tensor can be averaged over the colour group because $Z$ is invariant, and symmetrised in the other legs because $Z$ is symmetric. Such a tensor is exactly a coefficient of an allowed $u$. The symmetrisation over the distinguished leg in (J5) has the same pairing as any one of its copies.

We justify passage from exponential to polynomial growth. Put $s=\max_i |e_i|$. The rows of $(B_{\rm tr})^{\otimes r}$ are bounded in sum by $C(1+s)^r$. For a polynomial bound on iterates this crude tree factor would accumulate. Instead take the **curl on every leg** first. Denote that tensor by $Y=(d\mathsf J)^{\otimes r}Z$. It satisfies the corresponding eigenrelation with a polynomial inhomogeneous term and a uniformly local map $B_{\rm curl}$ in each leg. To construct a row of this map, take the derivative of the old plaquette at the flat output, about its owner $y$. In the derivative array on output links all exact gradients vanish by gauge covariance and the trivial plaquette value. Replace the output potential by its tree representative about **that owner**. A link at distance $l$ in that representative is a sum over at most $C(1+l)^2$ plaquettes at distance $\leq l+C$ by the same rectangle fillings. The original row has a summed exponential tail in $l$ by I, so the resulting row on curl variables has bounded absolute sum with a positive exponential moment relative to $y$. This construction works on the cover for any array of the stated small exponential growth, by absolute summation. It does not require a uniform bound on the length of the original tree to zero.

It follows that $B_{\rm curl}^{\otimes r}$ maps the bound $e^{\xi s}$ to $C_r e^{\xi s/M}$ for $0\leq\xi$ below a fixed positive constant, with $C_r$ independent of $\xi$. It maps $(1+s)^b$ to $C_{r,b}(1+s)^b$ for each fixed $b$. Choose the initial $\kappa$ small enough for this estimate. Iterating the eigenrelation with $k=\lceil\log_M(2+s)\rceil$ bounds $Y$ by

$$
(C_r/|\lambda|)^k C e^{\kappa s/M^k}
+C(1+s)^b\sum_{i=0}^{k-1} C_{r,b}^i|\lambda|^{-1-i}
$$

for a fixed $b$, hence by a polynomial. The original $Z$ is recovered by the tree fillings on every leg and has polynomial growth too.

Apply the Fourier argument of J3 in each leg. More explicitly the tensor of curls has Fourier support where every momentum is zero, since the $K$ equation in any leg annihilates its transverse part away from zero. The finite-jet argument at the joint origin and the tree reconstruction give a polynomial tensor. In a sufficiently large finite polynomial space the joint kernels of operators acting on distinct legs are the tensor product of their kernels, by taking complements in each factor. Lemma J therefore writes $Z$ as a sum of sampled polynomial Maxwell tensors. They decompose by total weight $w$, and by (J3) their eigenvalues are exactly $M^{-w}$. In the displayed eigenrelation $P$ has only weights $\leq D$. For $w>D$ one has $|M^{-w}|<a\leq|\lambda|$, so the corresponding part of $Z$ is zero. Hence $Z$ represents only a physical reading. Its restriction to $F_r$ is zero, a contradiction.

For completeness take the finite spectral part of $L_r|_{F_r}$ for $|\lambda|\geq a$, including all generalised eigenspaces, with projection $P_s$. The compact-operator assertion used here follows directly in this setting. Approximate in norm by a finite-rank operator leaving a remainder of norm $<a/4$ (compose the coefficient truncations with $1-J_r\pi_r$). Outside $|z|\leq a/2$ invert the remainder by the geometric series. The remaining inverse is a finite matrix inverse on the finite range, meromorphic with isolated poles, as its determinant tends to one at infinity. Thus there are finitely many poles on $|z|\geq a$, with finite-rank principal parts. Integrating the resolvent around them gives the commuting projection by the resolvent identity. The complementary powers are bounded by $C a_1^k$ on a circle $a_1<a$ enclosing the remaining spectrum, by the same geometric expansion at infinity and contour deformation.

On this finite part let $A_s$ be the induced matrix. The span of $A_s^j P_s\mathcal U_r$ for $j\geq0$ is its whole space. Otherwise its annihilator contains a left eigenvector and composition with $P_s$ contradicts the result just proved. Choose finitely many real controls spanning that reachable space, with joint range $B_s$ after projection. Define $N_0=0$ and $N_{i+1}=\{v\, |\, A_s v\in N_i+B_s\}$. These nested spaces exhaust the finite part since some finite sum of $A_s^j B_s$ is the whole space, so $A_s^m v$ can be cancelled in $m$ steps for every $v$ and large $m$. On a basis adapted to this flag choose a linear combination of the controls putting each image in the preceding space. Apply this prescription to $P_s v$, using the actual vectors of (J5) in the full space. This is real by conjugation-invariance of the spectral choice. The resulting map is block triangular, with nilpotent finite block and unchanged stable diagonal. This proves the proposition. $\square$

In particular we may equip each $F_r$ with an equivalent norm with operator bound $M^{-D-1/3}$, by taking the supremum over $k\geq0$ of the norm of the $k$th power divided by $(M^{-D-1/3})^k$. The number of controls need not be uniform in $D$. The block $M$ of the scalar law is unchanged.
