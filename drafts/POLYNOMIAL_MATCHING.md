# Physical Normalisation of the Quadratic Insertion

We prove the nondegeneracy and matching estimates needed for correlations at **every finite order**. We use [R1–R6](POLYNOMIAL_ROOTED_RG.md), the four sources [C, S, W and I](RENORMALISED_POLYNOMIALS.md), and the [centred-square calculation](POLYNOMIAL_SMALL_SQUARES.md). The calibration uses a single reference separation on the torus $T_0=2u$. Neither the number of eventual insertions nor their positions enter the prescription.

## M1 The Strength at a Fine Physical Grid

We need a quantitative version of the divergence of the straight strength in I. In this note $C$ may depend on the prescribed block and charts. For large reached $j$, in the notation of R1,

$$
(1+j)(\log(2+j))^{-C}\ \leq X_j\leq (1+j)(\log(2+j))^{C}\;. \tag{M1}
$$

**Proof.** We compare the same difference of **unnormalised** pressures in the two constructions. We first record a bound for the Haar volume of four returns $B_\mu$ with all group commutator defects at most $\epsilon$. With $d=\dim G$ this volume is at most

$$
C\epsilon^{2d}(1+|\log\epsilon|)^d\;. \tag{M2}
$$

To check it, cover the compact commuting locus by finitely many local charts at commuting tuples $W$. Let $\mathfrak h$ be the Lie algebra of the centraliser, of dimension $l$ and centre dimension $z$. Factor out conjugation in a local slice. In left coordinates the differential of the commutator array at $W$ is the exterior difference for the four commuting adjoints. In each simultaneous nontrivial complex component its kernel is the line in the direction of the difference vector, exactly the infinitesimal conjugations. Thus the remaining transverse variables have dimension $3(d-l)$. Parametrise with these variables $Y$ and four centraliser variables $B^0$ about $W$, using the inverse function theorem with the orbit variables. At $Y=0$ the commutators lie in the centraliser and their logarithms have zero component perpendicular to $\mathfrak h$. The differential in $Y$ of the perpendicular component is injective with a fixed lower bound on a sufficiently small chart, by comparison with the centre of that chart. Integrating the difference of this derivative from its value at the centre gives $|Y|\leq C\epsilon$. The remaining commutators at $Y=0$ are $O(\epsilon)$. The log commutator equals the Lie bracket plus terms bounded by $C|B^0|$ times its norm, from the convergent exponential commutator expansion on this small ball. Hence the Lie brackets are $O(\epsilon)$. The shell bound of [I, lines 2273–2286](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2273) gives the volume $O(\epsilon^{3(d-l)+2(l-z)}(1+|\log\epsilon|)^l)$. The centre of $\mathfrak h$ acts faithfully by commuting skew maps on its orthogonal complement since the ambient Lie algebra has zero centre. The decomposition into real rotation planes gives $2z\leq d-l$. This proves (M2), including commuting tuples outside a common group torus. The local coordinate Jacobians are bounded on the chosen charts.

Take $P=2L^{p_0}h_j$ with $p_0$ fixed sufficiently large and compare $P,LP$. In [I, `U:prop:pressure`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3477) use its original W prefix, $x=g_\ell^{-2}\asymp 1+j$, $h=\log x$, $t=x^{-1/2}$, terminal side $N=O(h^2)$, allowing the empty prefix. In the upper bound preceding line 3565 the retained returns satisfy the commutator bound $C N^2t h^5$ of [line 3523](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3523). Applying (M2) in place of the estimate one for their total mass gains $t^{2d}$ up to a power of $h$. The conditional Gaussian estimate is uniform on these returns. The lower bound already has this factor. Hence with the same $E_N,B_\ell$ as I,

$$
\log Z_K(P)+E_N-N^4 B_\ell(x)=\frac{d}{2}\log x+O(1+\log h)\;.
$$

The same proof on $LP$ uses the same prefix. The vacuum cancellation of [I, lines 3488–3493](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3488) and the removal of nonclassical terms there give

$$
\log Z_K(P)-L^{-4}\log Z_K(LP)
=\frac{d}{2}(1-L^{-4})\log(1+j)+O(1+\log\log(2+j))\;. \tag{M3}
$$

For $K-j$ bounded the conclusion (M1) follows directly from the bare window and bounded increments. Thus we may use the growing-depth version of I in the preceding calculation.

Now use the same two bare integrals in the straight construction of R1, stopped at $j$ on **fixed** terminal grids of side $2L^{p_0}$ and $2L^{p_0+1}$. Improve the upper estimate of [I, `M:eq:scp-free`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2251) as follows. Configurations with any failure are exponentially small in $X=X_j$. On a passing configuration the action bounds the sum of squared plaquette defects below by a positive multiple. In the tree words of I, line 2256, discard maximum plaquette defect larger than $X^{-1/2}\log X$, with cost $O_V(e^{-c_V\log^2 X})$. All contractible generators are within $C_V X^{-1/2}\log X$ of identity by finite fillings, and the four return commutators are within the same bound. Their independent Haar volume is bounded by (M2). The lower bound of I is unchanged. Thus after removal of the extensive constant $V b$ the log mass is $-(3dV-d)\log X/2+O_V(1+\log\log X)$. Here $V$ is the terminal site count. On subtracting, (M3) equals $d(1-L^{-4})\log X/2+O_V(1+\log\log X)$. The divergent-strength conclusion of I permits this comparison for large $j$. First absorb $O(\log\log X)$ into a small multiple of $\log X$ to bound it by $C\log(2+j)$, then substitute the resulting bound into the error. Exponentiation proves (M1). $\square$

## M2 A Bound after Shortening the Periods

Denote the coordinate reflection with conjugation of the actual lattice expression by $\vartheta$. For a cell of side $b=uL^l$ tiled on a torus of side $T=2uL^s$, $s\geq0$, put

$$
\mathfrak n_{K,T,b}(F)=
\left(\mathbb E_{K,T}\prod_{\text{cells }a}\vartheta_a F\right)^{(b/T)^4}\;.
$$

The expression is nonnegative by I, `lem:chessboard`. The original cell is part of the data. For any placement in its interior a common integer translation of the full grid of cells is understood. Shortening to a cube $P$ with $P/b$ even and $P\leq T$ gives

$$
\mathfrak n_{K,T,b}(F)\leq
\exp\bigl(b^4(p_K(P)-p_K(T))\bigr)\,\mathfrak n_{K,P,b}(F)\;. \tag{M4}
$$

This is just the shortening step in [I, lines 740–745](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740), before applying the one-cell inequality. For tests in distinct cells the expectation of the product in modulus is at most the product of their respective $\mathfrak n$'s, each transported to the basic cell by the inverse parity rule. Indeed apply the one-direction trace Hölder inequality successively along the four axes, with a different function in each occupied slab and $1$ in the others. On each repetition the whole slab with its different functions is reflected. After four axes the array assigned to an original cell consists of copies of its own function only. Empty factors are one. Hölder at each slab has exponent $T/b$, so that each occupied cell contributes exactly one root as above.

We use (M4) in two regimes.

**Fixed lengths.** For fixed $b$ take $P=2b$. The cost is bounded uniformly at late cutoffs and all $T\geq T_0$ with $T\geq2b$, by telescoping finitely many of the fixed-size pressure comparisons of I to a large fixed cube and using [I, `sec:pressure-losses`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2380). Choose the centre in the reference cell at an integer multiple of $b/L$ in each direction, within $b/(2L)$ of the midpoint. Its copies are separated by at least $(1-1/L)b$. Choose a sufficiently fine fixed terminal grid $j_*$ in the appropriate residue with centres at retained sites and with $b/h_{j_*}$ sufficiently large. If a mark satisfies R5 up to $j_*$ in units $s_0$ there, then

$$
\mathfrak n_{K,T,b}(F)\leq C_b s_0\;. \tag{M5}
$$

To see this use (R1) with sixteen marked sites on $2b$. The scalar vacuum factor cancels. The remaining scalar mass is bounded below by integrating a fixed passing neighbourhood at bounded $X_{j_*}$, and the absolute marked integral is bounded by the exponential series at the finitely many cells, with unit source parameters after division by $s_0$. The inequality also holds with $j_*$ any fixed number of grids finer than the comparison grid, using the last paragraph of R5. The constant may depend on that choice but is uniform in cutoff and larger periods.

**Lengths tending to zero.** Put $h=\log p$ with integer $p\to\infty$. Take $b=L^r h_p$ where $|r|\leq C(1+\log h)$ for a fixed constant, $j_*=p+O(1+\log h)$ reached in the straight construction, and suppose

$$
h^4\leq b/h_{j_*}\leq C_M h^4\;.
$$

Take $m=(2L^k)^4\asymp h$ cells on $P=m^{1/4}b$. The same choice of cell centres is allowed. The shortened pressure cost is bounded uniformly. Indeed sum (M3) at successive period ratios $L$ up to fixed size with weights $L^{-4i}/m$, and use the large-period spread afterwards. Only an upper bound $C(1+h)$ is needed for each small-period difference. If one of the prefixes here is empty, the upper estimate follows by the empty-prefix argument of I, lines 3486–3567, with the same bound. More explicitly the periods in this application contain at least $c h^4$ terminal bonds, hence for the original W stop, whose additional refinement is $O((\log p)^2)$ in bond count, the shortest comparison uses an available cutoff. This bound also covers $p$ within a bounded number of steps of $K$.

Assume (R4)–(R6) up to this terminal grid, with **zero constant reading** of each projected single at that grid. For the same type of mark in every cell, in terminal units $s_0$,

$$
\mathfrak n_{K,T,b}(F)\leq C s_0\,p^{-1}h^{C_0}\;. \tag{M6}
$$

Here $C_0$ can be fixed independently of the coefficient of $\log h$ in the offsets, provided $p$ is large enough for those fixed offsets. We give details because this factor will be used twice in a covariance.

The shortened grid has $N=m^{1/4}b/h_{j_*}$ sites per side and $V=N^4\leq h^{20}$ eventually. By (M1), $X\geq p h^{-C}$ and $\log X\leq 2h$ eventually. Remove the extensive scalar vacuum. Integrating a product of balls of radius $c X^{-1/2}$ about one gives a lower bound $\exp(-C V(1+\log X))$. This follows from the upper plaquette comparison on the passing branch, the bounded incident lower lists and the volume of Haar balls. In the numerator after division by $s_0^m$ all terms at any failure together cost at most $\exp(C V+C m-\lambda X)$ before this lower bound, since the nonnegative classical action and the mandatory norms in (R1) give one failure price. The completely passing terms with maximum plaquette defect larger than $\delta=X^{-1/2}h^{12}$ cost at most $\exp(C V+C m-c h^{24})$ by the lower plaquette comparison. The absolute sum bound here follows by evaluating the majorant exponential of (R1) at slot weights one and label weights $e^{\lambda X}$, then extracting the actual coefficients. Both discarded contributions are negligible even after division and the $m$th root.

On the remaining fields, an ordinary zero-constant rooted total of bounded norm is at most $C\delta^2+Ce^{-cN}$. Indeed for a support of size $l<N/10$ fix a coordinate tree in a containing box, so the links in its frame are products of at most $C(1+l)^2$ conjugated plaquettes. Apply the same gauge to both arguments and use the smoothed diagonal of R2 on the passing repetition. The first derivative vanishes and the second derivative costs at most a polynomial in $1+l$ on a fixed smaller chart. When the bound on the links is larger than the chart, bound the increment by twice the supremum, absorbing it into the same polynomial times $\delta^2$. Sum before subtracting the zero constant, keeping the long tail $Ce^{-cN}$. The zero-constant assertion is for the whole rooted sum, so it suffices that the preparation preserve this sum. This estimate uses no smallness of a return holonomy.

On this passing set (R1) is an ordinary exponential of marked terms times the actual positive scalar density. The product of projected singles costs $(C\delta^2+Ce^{-cN})^m$. A term with a discrepancy or any multiple mark costs at most $\exp(Cm\log(2+m)-c h^4)$ in total by R5 and the bound on the number of partitions. Thus after taking the $m$th root the latter error is smaller than any power of $1/p$, since $m\asymp h$. Equation (M6) follows with, for example, the lower-bound exponent of (M1) increased by $26$. If the single has constant $c_*$ instead of zero the same proof gives the bound $C s_0(|c_*|+p^{-1}h^{C_0})$ with $c_*$ in the scaled units.

In particular for a single template of R6 at level $q$ with closure $j=q+c$, choose $p=q$ and $b/h_j$ between $h^4$ and $Lh^4$ by adjusting $r$. Apply this calculation directly at closure to the character divided by its cover divisor minus one. The ordinary constant tends to zero by (R7) and the cross terms have the estimates at closure in R6. We obtain, for every fixed template and finite range of $c$,

$$
\frac{\mathbb E_{K,T_0}\chi_\pi(U(h_q C))}{D^{\rm cov}_{K,j}(h_q C)}=1+o(1)\;. \tag{M7}
$$

This holds uniformly as $q$ increases over reached closures. The same proof works for any $T\geq T_0$. When a comparison uses the grid aligned at a different place, choose the translated tiling for that single expectation, which is invariant under translation. In (M7) we use real characters, or use the character and its conjugate separately with the factors of I. For definiteness take the adjoint character below. The complex adjoint representation is irreducible here. Indeed its commuting real endomorphisms have symmetric part scalar by simplicity. A nonzero skew part would give, after rescaling, an orthogonal complex structure $J$ commuting with every adjoint action. Then $\operatorname{ad}_{JX}=J\operatorname{ad}_X$ would be both symmetric and skew, impossible in a simple algebra. A complex invariant projection would have real and imaginary parts in this real commutant. This proves the assertion.

## M3 A Finite Family of Probes

For all six planes the unit square is available at $\Lambda_*\geq2$. In that case we can work on the diagonal subspace $\mathcal V_0$ of $\mathcal V$ by averaging the stencil under the individual axis flips. Each isolated mark then has a diagonal quadratic reading because distinct two-form components have distinct sign characters. The straight symmetries of R6 preserve this condition at every retained origin. In particular this case includes the action density. The full construction below uses $\Lambda_*\geq4$ and W's corresponding choice of $L$ and small coupling, or simply admissibility of the indicated finite family.

For $C$ write $S_C=s(C)s(C)^{\rm T}$. The following twenty-one simple polygons have $S_C$ spanning $\mathcal V$.

* Take the six unit squares.
* For each pair of planes with one direction in common take the oriented outer boundary of two squares sharing just that common edge. The orientations are chosen to cancel the edge. Its area vector has the two desired coordinates of modulus one. Subtracting the diagonal entries gives the corresponding off-diagonal direction.
* For a complementary pair $(a,b),(c,d)$ use four distinct signed coordinate directions $a,b,c,d$, and follow the eight steps $b,a,-b,c,-a,d,-c,-d$. Its area vector has precisely the three nonzero entries in $(a,b),(a,c),(c,d)$ up to their signs. After removing the preceding entries only the complementary pairing is left.

The last path is the exposed boundary of the three indicated squares. Its eight vertices before return are $0,b,b+a,a,a+c,c,c+d,d$. The six-step path has the analogous list for the two faces. These are simple. On nonincident segments the maximum-norm distance is at least one by the integer unit grid. The shorter arc has length at most four. On incident segments the ratio is at most two. This checks admissibility and also supplies fixed fillings. A reversal changes the sign of the area vector and leaves $S_C$ unchanged.

Let $\lambda_C(A)$ be the linear coordinates with $\sum_C\lambda_C(A)S_C=A$, using the six or the twenty-one templates as appropriate. For the signed permutation group $\mathcal H$ put $g A=(\Lambda^2 g)A(\Lambda^2 g)^{\rm T}$. Write

$$
w_{q,K}(C)=\frac{\chi_\pi(U(h_q C))}{\mathbb E_{K,T_0}\chi_\pi(U(h_q C))}\;, \qquad
V_{q,K}(A)=-\frac{2}{\kappa_\pi|\mathcal H|}\sum_{g\in\mathcal H,C}\lambda_C(g^{-1} A)\big(w_{q,K}(gC)-1\big)\;. \tag{M8}
$$

Each displayed variable is based at the observation centre and the denominator is always computed at the reference volume. The sum is exactly equivariant under $\mathcal H$. On the diagonal subspace the formula is invariant under the axis flips. By (M7), (R7) and the signed area identity the reading at closure is $L^{4c}(A+o(1)\|A\|)$ with the error understood in operator norm. All rooted norms there are bounded. Thus these are transverse families with a fixed initial slope bound even at either of two adjacent allowed closures. The same is true of the signed permutation average of the elementary section at the cutoff by R6. The constants in this assertion depend on the finite templates and the closure counts. Choose the fold radius and minimum strength after fixing them as in R6. The slope threshold of R4 can then be imposed by increasing the minimum strength. The exponents $n,M$ and the top estimates of R3 have already been chosen. No choice here depends on the number of other insertions.

## M4 The Correlation Used for Calibration

Put $R=L^r\asymp(\log p)^\sigma$ for a positive fixed $\sigma$ to be chosen, and $t=R h_p$. Write $\Theta_\mu$ for the conjugate reflection through the coordinate plane normal to $e_\mu$ through the base point. For a torus of period $T\geq T_0$ define the bilinear form

$$
G_T(F,F')=\frac{1}{8}\sum_{\mu=0}^3\sum_{\epsilon=\pm1}
\operatorname{Cov}_{K,T}\big(F,\tau_{\epsilon t e_\mu}\Theta_\mu F'\big)\;.
$$

All variables used here are real. At the stated $p$ the displacement is integral in the lattice and the supports are disjoint. At fixed $p$ take $K\to\infty$ first in the next assertion. Uniformly in the allowed periods and in unit vectors $A,B$ of the chosen space,

$$
(\nu p)^2 R^8 G_T(V_{p,K}(A),V_{p,K}(B))
=\frac{2d}{\pi^4}\operatorname{Tr}(AB)+o(1)\qquad(p\to\infty)\;. \tag{M9}
$$

We give the details of the extension of [the square calculation](POLYNOMIAL_SMALL_SQUARES.md) used here.

1. In that note, Sections 3–5 and 7, take at most two templates in a pattern in place of the two squares. The length and area in unit cells are bounded by eight and three. Corner isolation is bounded below by a fixed positive constant. In [I, lines 937–956](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L937), the summation of W's step remainders therefore changes only the constant in $O(e^{-cA_{\rm stop}})$, where $A_{\rm stop}\asymp(\log p)^2$ is the number of stopping bonds along a unit side. The operation bound is unchanged up to the finite number of corners. In `eq:running-insertions` of I replace $4lA_{\rm stop}$ by the perimeter in stopping units, at most $8 A_{\rm stop}$. The conclusion is the same. The typical-action filling estimate uses at most three squares and bounded connecting paths. This proves the divided one-template estimate on a fixed large multiple of the side in **either** W construction. The bare numerator is identical, so the divisor ratio tends to one. For original W parameters it suffices here that the insertion bound is $p^{-1}$ times a fixed power of $\log p$. The improved auxiliary exponent is used in the reflected product. The centred variables and the test for the mean on the original large torus therefore have precisely the estimates of Sections 4 and 5 of that note. In particular the expectations divided by the W factors tend to one there, so the denominator of (M8) after division by W has a nonzero limit for all sufficiently large fixed $p$. The argument applies separately to every sufficiently large level $q$.
2. In the linearisation at a flat field the boundary log is the signed sum of the fluxes of the filling in a common parallel frame. This follows by cancelling the common edges, with all loop values identity there. [W, `lem:flat-fields`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5029) identifies the differential of the lifted field, and lattice Stokes gives the assertion for any of the three fillings. In the covariance comparison the diagonal term includes the cross terms between touching faces of a single filling. For the unrestricted projection the twist estimate of Lemma 2 of the square note uses only bounded diameter for the two arguments of the self pairing, so applies to these pairs as well. For the constrained self comparison only **distinct deck translates** occur. Their fillings are separated. This proves the same diagonal estimate with the one-template trace at trivial returns. The tree Taylor estimate for the logarithm uses length $O(A_{\rm stop})$. For the mean and operator bounds of I, `eq:flux-average`, choose a maximum over the bounded union of faces at each translate, with the corresponding orientation at that maximum. The disjoint balls argument is unchanged. For the linearised map the same estimate follows by differentiation. At the level of trace comparisons within one template all its colours use that same frame.
3. With $R$ as above take the power $b$ of the cell length in Section 7 of the square note large enough for $\sigma$, using a larger fixed power bound if necessary to cover the rounding of $R$. For the two fillings at distance $R$ the rescaled cross covariance tends in their common frame to $s(C)^{\rm T}D(e_\mu)s(C')$ times the colour identity. This is the sum of the signed face contributions to the quadrature calculation there. The reflected second area is $(\Lambda^2\theta_\mu)s(C')$, where $\theta_\mu$ is the linear coordinate reflection. Thus the reflected kernel reduces to $s(C)\cdot s(C')/\pi^2$ by the formula for $D$ in [the local product note](POLYNOMIAL_LOCAL_PRODUCTS.md). The two Wick contractions give $2d\,\operatorname{Tr}(S_C S_{C'})/\pi^4$ for the variables multiplied by $-2\nu p/\kappa_\pi$ and $R^4$. All centring constants cancel in the covariance. Dividing by the reference means instead of W changes the result by factors tending to one. Linear combination gives (M9).
4. The shortened-cube proof uses only the pressure spread beyond the fixed reference period. This spread is uniform for $T\geq T_0$ by the finite telescoping in M2. To make the order of bounds precise, the error in (M9) tends to zero in $\lim_{p\to\infty}\limsup_{K\to\infty}\sup_{T\geq T_0}$. There is no use of an infinite-volume uniqueness theorem.

## M5 Matching at One Physical Grid

Choose measurement levels $q=p+ln$, $l=0,1,\ldots$. For each cutoff take $c$ in a fixed range of $n$ consecutive positive integers with $q+c\equiv K-1\pmod n$, so that $q+c$ is a possible closure grid. Increase the whole range first to give the required terminal bond counts. Keep all $q$ with $q+c\leq K-1-n$. Use the elementary plaquette section at $K$ as a final member of the sequence. Its comparison with the last loop uses only a bounded number of initial blocks.

For fixed large $p$ and the separation $t$ of M4 choose the comparison grid $f\equiv K-1\pmod n$ by

$$
\Delta=t/h_f\in[h^4,M h^4)\;,\qquad h=\log p\;.
$$

Use $\sigma>4$, so that $f<p$ for large $p$. This grid, fixed within a residue, need not occur in the final prescription. Write $k_q=(q+c-f)/n$. In particular $k_p=\log_M(R/\Delta)+O_M(1)$.

For each family $V_q$ choose the unique physical linear combination $\Psi_q(A)$ with cover readings $(0,A)$ at $f$, by Lemma G, including the additive constant. Use the same prescription for the elementary family, written $\Psi_{\rm lat}$. Let $P_q$ denote the quadratic reading map at $f$ of the original family $V_q$. For the reference family, (R3), Lemma G and (M8) give

$$
\|P_p\|\leq C (h_p/h_f)^4 a_0^{k_p}\;,\qquad
\|P_p^{-1}\|\leq C(h_f/h_p)^4 a_0^{k_p}\;. \tag{M10}
$$

Modulo numerical constants $V_p(B)=\Psi_p(P_p B)$. For the difference $\Psi_{q+n}-\Psi_q$ close both at the finer of the two closure grids. The larger template has just $M$ times the previous side count, still in a fixed finite range. R6 gives the same matched physical insertions. The case of the last difference with the elementary family uses its bounded initial integration to that common starting grid. If the two kinds are present in different cells at this last comparison, the activated contours at $K$ have bounded microscopic size. Apply (A2) for scalar slots to these finitely supported polynomials and to the elementary marks together through that bounded number of steps. One can use the crude deterministic norm during them. The bounded initial templates have bounded cover factors and reciprocal products there since the number of initial intervals is bounded. The same locality proof as R5, through this fixed number of steps, gives the required initial exponential discrepancies. The exceptional first step uses its fixed enlargement only.

Write $\delta_q=\Psi_{q+n}-\Psi_q$ or $\Psi_{\rm lat}-\Psi_q$ in the last comparison. Apply (R4)–(R6) to arrays of this difference. The cell side is $b=t$. Translations and parity images of the whole stencil have the corresponding transformed readings by R6, with the same bounds. The cell centres used in M2 are retained sites since $\Delta$ is a sufficiently large power of $L$. By (M6), for unit parameter vectors,

$$
\mathfrak n_{K,T,t}(\Psi_p)\leq C p^{-1}h^{C_0}\;,\qquad
\mathfrak n_{K,T,t}(\delta_q)\leq C p^{-1}h^{C_0}\theta^{k_q}\;. \tag{M11}
$$

The two sites at separation $t$ can be put at the same relative position in neighbouring cells. Parity can move a centre to its complementary relative position, which satisfies the same separation and alignment conditions. A common translation on the torus puts the sites there. Applying the mixed chessboard inequality to a product and to both means bounds the covariance by twice the product of the bounds. By telescoping in the ordinary expectation and bilinearity, (M11) implies

$$
\left|G_T(\Psi_q(A),\Psi_{q'}(B))-G_T(\Psi_p(A),\Psi_p(B))\right|
\leq C p^{-2}h^{2C_0}\theta^{k_p}\|A\|\|B\|\;. \tag{M12}
$$

This includes $\Psi_{\rm lat}$ for either argument. The sum is geometric since $k_{q+n}=k_q+1$. For consecutive levels in one argument the right side has $\theta^{k_q}$ when the other argument is $\Psi_p$. No triangle inequality for the cell quantity is needed.

By (M9) and (M10) the reference Gram matrix of $\Psi_p$ has least eigenvalue at least

$$
c p^{-2}\Delta^{-8}a_0^{-2k_p}\;. \tag{M13}
$$

For the nondegeneracy argument fix $\sigma$ sufficiently large that

$$
h^{2C_0}\Delta^8 (a_0^2\theta)^{k_p}\longrightarrow0\;.
$$

Indeed $\Delta\leq M h^4$, $k_p=(\sigma-4)\log_M h+O_M(1)$, and $a_0^2\theta<1$. The power $C_0$ was fixed in M2 before $\sigma$. The auxiliary exponents used to prove (M9) can be increased after $\sigma$ is fixed, with the same original bare coupling. Choose one sufficiently large $p$ and then $K$ sufficiently large. It follows that the matrices $G_{T_0}(\Psi_q,\Psi_p)$ are invertible with inverses bounded by a constant depending only on the fixed choices. This holds uniformly for every family in the chain, including the bare elementary insertion. The relative errors in (M12) can be made arbitrarily small, including in the comparison of volumes.

## M6 Eliminating Every Auxiliary Choice from the Prescription

Keep this $p,R,t$ fixed. Use the physical witnesses $T_p(B)=\nu p h_p^{-4}V_{p,K}(B)$ and the functional

$$
\mathcal L_K(F)(B)=G_{T_0}(F,T_p(B))\;,\qquad
\gamma_t=\frac{2d}{\pi^4 t^8}\;.
$$

In the span of the chosen **original** family and the constant, impose

$$
\mathbb E_{K,T_0} \mathcal O_{q,K}(A)=0\;,\qquad
\mathcal L_K(\mathcal O_{q,K}(A))(B)=\gamma_t\operatorname{Tr}(AB)\qquad(B\in\mathcal V)\;. \tag{M14}
$$

Replace $\mathcal V$ by $\mathcal V_0$ in the diagonal case. For the elementary family write $\mathcal O_{K}$ without the $q$ index. These equations use only Wilson integrals, the physical witnesses, and the chosen lattice representatives. The contour factors, comparison grid, residue, auxiliary kernels, and direction of iteration of the proof are absent. For the elementary family the variables are polynomials in the projected plaquette imaginary parts with one overall power $h_K^{-4}$ if the variables of the main note are used. Equation (M14) determines an allowed matrix and identity subtraction in exactly that span.

To see uniqueness and bounds, the witness change from $\Psi_p$ is $\nu p h_p^{-4}P_p$ modulo constants. Both this matrix and its inverse have bounded norms at fixed $p$ by (M10). By (M12)–(M13) there is a unique matrix $B_q$ such that

$$
\mathcal O_{q,K}(A)=\Psi_q(B_q A)-\mathbb E_{K,T_0}\Psi_q(B_q A)\;,\qquad
\|B_q\|+\|B_q^{-1}\|\leq C_p\;.
$$

The inverse difference identity and (M11) give $\|B_{q+n}-B_q\|\leq C_p\theta^{k_q}$ with the same convention at the last comparison. The reference means of $\Psi_q$ are bounded by telescoping the one-cell bounds (M11), and their adjacent differences cost $C_p\theta^{k_q}$. Thus the physical increment is a sum of the matched difference with bounded parameters, an individual matched mark with parameters $O_p(\theta^{k_q})$, and a constant of that order. This is an identity of actual lattice functions. Because the prescription is unique and the test average uses both signs of each normal, it is equivariant under signed permutations. All conclusions are independent of the number of later insertions.

For later use we record also that the reference fields have a nondegenerate mutual covariance at distance $t$ on **every** $T\geq T_0$. Indeed (M12)–(M13) show that $G_T(\Psi_{\rm lat},\Psi_{\rm lat})$ is coercive with a lower bound uniform in $K,T$ at the chosen $p$. Conjugate by $B_{\rm lat}$ and use its inverse bound. Subtracting constants does not affect the covariance. The same argument works for the loop families. See [the continuum limit](POLYNOMIAL_CONTINUUM_LIMIT.md) for the passage to arbitrary products.
