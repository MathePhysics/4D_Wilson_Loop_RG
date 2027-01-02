# Centred Square Correlations at Short Distances

We use [the notation and four sources of the main note](RENORMALISED_POLYNOMIALS.md). The aim is to pass from the second difference of two squares in [I, `thm:nontrivial`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L890) to a product of any fixed number of centred squares. Two points require proof. A second difference cancels the one-square variance before integration over the returns. Centring by an expectation requires control of its variation. Also the powers in the averaging estimate of I were chosen for degree four. We choose them again for the degree under consideration.

## 1. Statement and Normalisation

Use dimensionless coordinates in which a square has side one. Let $S_i$ be $m$ closed coordinate unit squares, including their fillings, at integer translates, with mutual distances at least one in the maximum norm. Orient their planes $I_i$. For $z\ne0$ define

$$
G(z)=\frac{1}{4\pi^2|z|^2}\;,\qquad
D_{\mu\nu,\rho\sigma}(z)=
(-\delta_{\nu\sigma}\partial_\mu\partial_\rho
+\delta_{\nu\rho}\partial_\mu\partial_\sigma
+\delta_{\mu\sigma}\partial_\nu\partial_\rho
-\delta_{\mu\rho}\partial_\nu\partial_\sigma)G(z)\;.
$$

For $i\ne j$ put

$$
K_{ij}=\int_{S_i}\int_{S_j}D_{I_i I_j}(x-y)\,d^2y\,d^2x\;.
$$

Attach two legs of the same colour $\alpha_i$ to vertex $i$. Let $\mathcal P_2^\circ$ consist of all pairings of the labelled legs with no pair at the same vertex. Define

$$
M(S_1,\ldots,S_m)=\sum_{\alpha_1,\ldots,\alpha_m=1}^d
\sum_{\mathfrak p\in\mathcal P_2^\circ}
\prod_{(i,j)\in\mathfrak p}\delta_{\alpha_i\alpha_j}K_{ij}\;.
$$

The empty value is one. The notation for an edge records its end vertices with multiplicity. We never assign a finite continuum variance to the flux on a sharp surface.

**Proposition 1 (Scaling of the Square Correlations).** For fixed nontrivial characters and the centred $X_q$ of the main note, on every periodic limiting functional of I,

$$
\lim_{q\to\infty}\mathcal W\left(\prod_{i=1}^m X_q(\partial(a_q S_i))\right)=M(S_1,\ldots,S_m)\;.
$$

We first take $K\to\infty$, then the common subsequence of periods, and finally $q\to\infty$. The statement holds also with each real part replaced by the character or its conjugate and the corresponding centring. The result is independent of the characters after division by $\kappa_{\pi_i}$. At this stage the physical distances shrink. The conclusion uses no estimate uniform in the diameter of the pattern.

## 2. A Uniform Estimate for the Diagonal Covariance

Use the Gaussian at a commuting flat field of [I, lines 911–926](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L911). Write $A$ for the number of stopping bonds per square side, $D_0$ for the period in square units, and $N=AD_0$ for the stopping period. In this section all lengths in an exponential decay estimate are in stopping units. In the Gaussian the colour components can be diagonalised over $\mathbb C$ into scalar twists $\theta$. In a local parallel frame write $\Sigma_{ij}$ for the full linear flux covariance, before fixing returns.

**Lemma 2.** As $A,D_0$ and the number of fine bonds per square side tend to infinity, $\Sigma_{ij}=K_{ij}1_d+o(1)$ for $i\ne j$, uniformly in the flat returns in a common frame around the pattern. There are numbers $v_{I,K}$, the trace of the one-square covariance at trivial returns on this same auxiliary cube, with

$$
\left|\operatorname{Tr}\Sigma_{ii}-v_{I_i,K}\right|
\leq C\left(D_0^{-4}+A^4e^{-cN}\right)\;,\qquad
0\leq v_{I,K}\leq CA^4\;.
$$

Here $K$ on $v$ abbreviates all finite lattice parameters. Translation by whole stopping blocks preserves the trivial-return value.

**Proof.** By [W, `lem:flux-splitting`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5051), the covariance is the unrestricted curl projection less the projection of the curl on the space of zero block averages. Apply this as an identity of bilinear forms, before removing the fine mesh.

For the unrestricted part the multiplier at dimensionless fine mesh $\eta$ is exterior multiplication by $b_\mu=(e^{i\eta p_\mu}-1)/\eta$ composed with its adjoint and divided by $|b|^2$, with zero value at zero. The entry for two planes tends to the Fourier multiplier of $D$ by expansion of the four terms. Equivalently the inverse transform of $|p|^{-2}$ away from zero is $G$, by integrating $(4\pi t)^{-2}e^{-|z|^2/(4t)}$ over $t>0$. The estimates on derivatives through order six on a dyadic annulus of radius $R$ are $C_j R^{-j}$ by the sine bounds, also for unequal planes. Use periodic smooth cutoffs at the edge of the zone. For separated surfaces the summation by parts of I, line 926, now applies componentwise. At a pair of points use a coordinate with separation bounded below. The normalised high-frequency sum on one annulus is $O(R^{-2})$, low frequencies below $\delta$ cost $O((\delta+D_0^{-1})^4)$, and the remaining range converges by quadrature. This proves the unrestricted off-diagonal limit.

For two points of the **same** square compare the shifted and unshifted sums directly. The ball of radius $C/D_0$ costs $O(D_0^{-4})$ by counting. On each higher annulus expand the smooth multiplier with cutoff in a Fourier series on the fine momentum torus. In the two sampled sums only coefficients at displacements $z+D_0l$, $l\in\mathbb Z^4$, occur, where $z$ is the original point difference. Indeed summing the exponential over the finite momentum grid projects its displacement modulo the period. The coefficient $l=0$ cancels and the other phase differences are bounded by two. Six integrations by parts in a largest coordinate bound each coefficient, with the inverse-transform normalisation, by

$$
C R^4(1+R D_0|l|)^{-6}\;.
$$

The displacements are fine lattice vectors, so the boundary terms vanish. Summing first in $l\ne0$ and then in the dyadic $R\gtrsim D_0^{-1}$ costs $O(D_0^{-4})$. The two area sums have unit mass. This estimate is independent of either divergent unprojected self pairing.

For the constrained part, [W, proof of `lem:fluctuation-part`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5113) gives $CA^4 e^{-cr}$ between two filled squares at distance $r\geq10$. In detail, `eq:local-form-flux` bounds the response to a unit local two-form. Apply `eq:local-flux-bound` at the second surface, sum its area, use duality at the first surface, and apply the same interior bound there. All six components occur in that inequality. The argument uses only the distances of the two neighbourhoods, so it applies also to translates on a cover. This proves the asserted off-diagonal error for $r\gtrsim A$.

To compare constrained self pairings, take an untwisted $L^b$-fold cover in each direction. At fixed mesh the zero-average curl projection commutes with the deck translations. In the finite Fourier decomposition of these translations its fibres are precisely the constrained projections with twists $k/L^b$. Indeed both the curl and the linearised average commute with period translations at the trivial field. Restricting the kernel of the average and taking its curl therefore commute with this decomposition. Equivalently embed a source by repeating it with the character phase and amplitude $L^{-2b}$ on each sheet. Its pairing is the sum of pairings of the original square with each deck translate, weighted by that phase. The same-sheet term cancels in comparing two twists. Summing the preceding separated bound over nonzero translates, using shortest representatives modulo $L^b$, costs $CA^4e^{-c'N}$ for $D_0$ large.

For clarity about continuity in this argument, at fixed finite mesh $Q$ on one-forms is onto at each twist by [W, line 5145](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5145). In stopping units put the desired coarse value divided by the fine spacing on the fine bonds crossing the corresponding block face and zero elsewhere, extended with the twist. Each straight line integral entering that average crosses the face once. The scalar block average $Q'$ is onto by blockwise constants. On $\ker Q$ the curl kernel consists exactly of gradients of $\ker Q'$. Indeed the twisted closed forms are exact by the Fourier symbol except for the constant component at zero twist. At zero twist the average takes constant one-forms to the same constant physical one-forms, so the constant component of a closed form with zero average must vanish. For a gradient use $Q\partial=\bar\partial Q'$ and subtract a constant potential if necessary. The gradient is injective on $\ker Q'$. Thus the dimensions of $\ker Q$ and its curl image are constant, and the orthogonal projections are continuous by choosing a locally independent set of columns. This proves the comparison for every twist by density. The bound on $v$ follows from the individual derivative estimate of [I, line 1044](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1044). $\square$

## 3. Choice of Parameters for a Fixed Moment

We give the estimates with slack to show where the order of the moment enters. Since centring needs subproducts, use one construction for the pattern and every subset. Let $m\geq1$ be its size and set

$$
h=\log q\;,\quad b=100(m+1)\;,\quad H=4b+20\;,\quad
p_1=H\;,\quad p_0=2H\;,\quad q_0=q_1=20(m+1)H\;.
$$

Here $H$ is a numerical exponent, distinct from the minimum action $H_N$. We retain $r=2$, $L$, and the original averaging map. These auxiliary exponents meet [W, Appendix `app:constants`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5520), in particular $2p_1-28>H$ and $q_0>p_0+6$. The constants after the exponents are chosen afresh. The auxiliary tube can start at a sufficiently large fixed depth $J_0$ because its upper coupling tends to zero there.

Here is the dependence of [I, `lem:square-prefix`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L981) on this choice. In the comparison with the same six bare squares the large-field cost on a fixed multiple of $A\asymp h^2$ is $\exp(C h^9-c h^{2p_1-28})$. The operation sum in `eq:square-operations` is smaller than any inverse power of $h$. The insertion exponent $2+5p_0-q_0$ is negative. The integration by parts error on that fixed multiple tends to zero by taking $p_\lambda=31$ in I, lines 968–972. Thus the two limits of `eq:square-comparison` agree. Their common coefficient is nonzero since the fifth forward difference of $\log$ at one is the integral of its strictly positive fifth derivative over a translated unit five-cube, up to sign. The first-exit proof of I, lines 986–990, gives $x=g_\ell^{-2}\sim\nu j$ for $\ell=K-j$ with $j,\ell\to\infty$, at the original bare coupling. No change to the measure has been made.

Choose $A=L^{j-q}\asymp h^2$ sufficiently large for both stops, as in I, line 995. Thus $j=q+O(\log h)$ and $x\sim\nu q$. Write $t=x^{-1/2}$. In square units take a cell side $B$ a power of $L$ comparable to $h^b$ and $n=(2L^k)^4$ maximal below $\epsilon h$ with $\epsilon>0$ fixed and small. Let $D_0=n^{1/4}B$. Then $n\asymp h$, $N=AD_0\leq h^{b+3}$ eventually, and $N^4(1+h)=o(h^H)$. Choose $J\asymp B^4$ integer translates of the pattern in one cell on a grid with pitch exceeding twice its diameter plus ten, with the same margin to the boundary. Distinct filled squares in the cell and its reflections are separated by at least $A$ in stopping units.

## 4. Centring Before the Reflections

For each square let $r_i$ be the auxiliary divisor through $\ell$ divided by the original divisor through $K-j_q$. As in I, line 997, $r_i=1+o(1)$ by the identical bare numerator on a fixed large multiple of $A$ in stopping units. The estimate there follows from `eq:running-insertions`, the typical action bound and the quadratic character expansion for each choice of powers. Divisors are independent of position and period. Use conjugate coefficients on conjugate copies. Define the **numerical** subtraction and test variable for a character by

$$
c_i=r_i\left(1-\frac{\kappa_{\pi_i}}{2x}v_{I_i,K}\right)\;,\qquad
Y_i=-\frac{2\nu q}{\kappa_{\pi_i}}(w_{K,i}-c_i)\;.
$$

The subtraction need not converge separately in $K$. We shall eliminate it algebraically. The trivial-return variance is preserved by coordinate reflections of the averaging construction at a flat field. By [C, `eq:straight-average`](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1255) and W, line 5145, the linear map at identity averages straight line integrals starting at the sites of the centred block. A reflection permutes the starting sites, reversing the corresponding bond direction when necessary. The cell mirrors lie on stopping grid planes. Thus reflected tests use the corresponding reflected variance. A change of base point on a square at a flat connection only changes its frame.

For a nonempty subset $T$ of the pattern, use the cell test

$$
G_T=\frac{1}{J}\sum_z\prod_{i\in T}Y_i(z)-M((S_i)_{i\in T})\;.
$$

Apply [I, `eq:fixed-cube-cell`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740) with cell side $Ba_q$ and cube side $D_0a_q$. The pressure exponent is bounded in successive upper limits by $Ch/n$, precisely as in I, lines 1068–1072. Indeed $D_0a_q=2uL^{p-j'}$ with fixed large $p$ and $j'=q-O_m(\log h)$. The one-ratio pressure losses on larger cubes have weights $L^{-4i}$, followed by the bounded large-period tail. Hence it suffices that the $n$th root of the absolute reflected expectation tend to zero.

Expand the reflected product. Its absolute coefficient sum in auxiliary divided characters is at most $(C_m q^m)^n$ since $v_{I,K}\leq Ch^8$ and each average has total weight one. Every term has at most $mn$ loops. In the factorisation argument of [I, lines 1006–1012](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1006), the total traversal count is at most $4mnA$. The discarded networks in W, `eq:cross-total`, `eq:near-mass` and `eq:near-difference` reach distance at least $A/3$ or wrap. By W, `lem:ensemble-locality`, the retained terms agree with the single-loop brackets. The sum of errors per monomial is $O_m(nAe^{-cA})$ plus the operation and large-field errors bounded by $\exp(C_m N^4(1+h)-c h^{2p_1-28})$. Here the sum of individual insertion bounds is $O_m(n x^{-1}h^{2+5p_0-q_0})+O_m(ne^{-cA})$, so exponentiating it costs a bounded factor. Choosing $\epsilon$ sufficiently small absorbs $(C_mq^m)^n$ in the exponential errors. The resulting error is $O(e^{-c'h^2})$.

On the trivial label retain $xH_N\leq h^H$, with $H_N$ the action of the minimiser. The complement costs $\exp(C_mN^4(1+h)+O_m(nh)-h^H)$. By [S, `eq:action-lower-bound`](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L91) the terminal defects are $O(th^{H/2})$, smaller than the last threshold. The reduction of [I, lines 1016–1024](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1016) applies with $340$ replaced by $H$. To check the size dependence, the action subtractions cost $O((1+\log N)h^H/x)$, the second and uncollected sums cost $O(N^4x^{1-(\kappa_0-6)/2})$, and ages above $C_0\log N$ cost $O(N^4 L^{-\beta' C_0\log N})$. Take $C_0$ large. The younger grids have size polynomial in $h$, so the local Cauchy estimate of I, lines 3510–3514, costs $t$ times a fixed polynomial in $h$. Each error tends to zero. In particular this reduction concerns the density multiplying the recombined tests. We do not multiply an $o(1)$ density error by the absolute coefficient sum.

Fix the four returns, choose the commuting reference and minimise in the remaining tree variables as in I. All inverse Hessian and Taylor losses in that argument are polynomial in $N,h^{H/2}$ and hence absorbed by $t^\alpha$ for any fixed $\alpha>0$. The lower Gaussian ball fits since $N^4=o(h^H)$. The determinant cancellation in I, line 1023, bounds absolute integrals by the conditional Gaussian integral with factor $e^{C_m h-xH_N(Y_*,b_{\rm ret})}$ against Haar probability of the returns. Returns with $xH_N(Y_*,b_{\rm ret})>h^3$ cost $\exp(C_mh+O_m(nh)-h^3)$.

Write the linear fluxes at the remaining returns as $\mu_i+Z_i$ in the notation of I, `eq:square-polynomial`. After the individual bracket replacement the expression for $Y_i$ becomes

$$
\frac{\nu q}{x}r_i\left(|\mu_i+Z_i|^2-v_{I_i,K}\right)+e_i\;,\qquad
|e_i|\leq C_m h^{2+5p_0-q_0}+O_m(t^\alpha h^{C_m})+O_m(xe^{-cA})\;.
$$

Indeed the holonomy logarithm is bounded by $CtA^2h^{H/2}$ by filling and S. Its quadratic character term uses W, `eq:casimir-number`. Higher terms after multiplication by $x$ carry a factor $t$ times a polynomial. The bracket correction uses I, `eq:running-insertions`. Each main factor on the retained set is $O_m(h^{H+8})$. Since $2+5p_0-q_0+(m-1)(H+8)<-10$, replacing the cell polynomial costs $o(1)$ uniformly there. We retain the scalar factors $\nu q r_i/x$ until after averaging.

## 5. The Gaussian Average and Removal of the Numerical Subtraction

Let $F_T$ be the cell polynomial after setting $e_i=0$. The argument of [I, `eq:flux-average`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1034) for at most $mJ$ separated surfaces gives

$$
\max_i|\mu_i|\leq C_m h^6\;,\quad
\sum_i|\mu_i|^2\leq C_mh^{12}J^{4/5}\;,\quad
\|\Sigma\|\leq C_m h^8 J^{4/5}\;,\quad
0\leq\Sigma-\Sigma_Y\;,\quad
\operatorname{Tr}(\Sigma-\Sigma_Y)\leq4d\|\Sigma\|\;.
$$

Indices here include the translations. In the proof using [C, `thm:minimiser`](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L5612), the balls at the maxima are disjoint by the separation of the fillings. The sum of the tenth powers of their normalised maxima stays bounded and Hölder gives the exponent $4/5$. The individual variance costs $Ch^8$. Fixing the returns removes at most $4d$ directions independently of $m,J$.

With zero means and full covariance, expand the moments by Gaussian pairing. A vertex contracted to itself sums to $\operatorname{Tr}\Sigma_{ii}$ and cancels against $v_{I_i,K}$ up to the error of Lemma 2. Group the terms by their self-contracted vertices **before** bounding them. All other edges have bounded entries and converge to the stated cross kernels. A separate parallel frame may be used for each translated pattern since all colour contractions there are invariant. Thus the mean of $F_T$ is $o(1)$ uniformly, including under reflection. The scalar factors tend to one.

Changing the covariance to $\Sigma_Y$ and inserting the means costs at most $C_m h^{12m}J^{-1/5}$ in the cell mean. Indeed in a changed pairing choose a changed entry. Its absolute value is bounded by the sum of the two diagonal losses by positivity. Each other pair or subtraction costs $Ch^{12}$. In a term containing means there are at least two, whose product is bounded by the sum of squares. Summing the selected losses and dividing by $J$ gives the claim. The Gaussian mean-square gradient of the average is at most $C_m h^{24m}/J$, since the translated groups have separate variables and the derivatives have degree at most $2m-1$. The Gaussian Poincaré bound and the pairing argument of I, line 1059, give

$$
\operatorname{Var} F_T\leq C_m h^{24m+8}J^{-1/5}\;,\qquad
\|F_T-\mathbb EF_T\|_{L^n}\leq C_m n^m\sqrt{\operatorname{Var}F_T}=o(1)\;.
$$

Indeed in degree $r\leq2m$ at most $(rn)^{rn/2}$ pairings occur in the even moment of a Wick polynomial. Each contracts tensors from distinct copies, bounded by their Hilbert norms by successive Cauchy–Schwarz. The exponent after inserting $J\asymp h^{4b}$ and $n\asymp h$ is at most $13m+4-2b/5<0$.

Hölder on the $n$ cells in the same Gaussian therefore gives an absolute bound $e^{C_mh}o(1)^n+O(e^{-c'h^2})$. Its $n$th root tends to zero. Translation invariance of the original expectation removes the average over $z$. For every nonempty $T$ the original moment of the $Y_i$ thus differs from $M((S_i)_{i\in T})$ by a quantity tending to zero in the successive upper limits. In particular the singleton expectations tend to zero and all submoments are bounded. Replace each $Y_i$ by $Y_i-\mathbb E Y_i$ in this finite expansion. All changed terms vanish and the numbers $c_i$ cancel **exactly at finite cutoff**. The remaining expression has the successive limits of W and I for each fixed $q$. This proves Proposition 1.

## 6. Checks on the Result

The second and third connected moments are $2dK_{12}^2$ and $8dK_{12}K_{23}K_{31}$. For two parallel squares separated normally by $s$, $K_{12}=k(s)$ of I. Undoing the factor $-2\nu q/\kappa_\pi$ gives $d\kappa_\pi^2 k(s)^2/2$ for the rescaled covariance. Its second difference at $2,3,4$ is exactly I, `eq:square-constant`. This also checks the conjugate-character convention. The Gaussian variables enter through their **squares**. Their higher connected functions generally survive.

## 7. A Growing Separation in Square Units

**Corollary 1.1.** Fix $\sigma>0$ and let $R=R(q)$ tend to infinity with $R\leq(\log q)^\sigma$. Base the squares at $\lfloor R x_i\rfloor$ for distinct $x_i$ in a compact set with a fixed positive minimum separation. Then

$$
\lim_{q\to\infty}\mathcal W\left(\prod_i R^4 X_q(\partial(a_q S_i(R)))\right)
=\sum_{\alpha_1,\ldots,\alpha_m=1}^d
\sum_{\mathfrak p\in\mathcal P_2^\circ}\prod_{(i,j)\in\mathfrak p}
\delta_{\alpha_i\alpha_j}D_{I_i I_j}(x_i-x_j)\;.
$$

The convergence is uniform on such sets. This compares observations at distance of order $R a_q$ with a probe of side $a_q$ in a single limit after the cutoff and volume limits.

**Proof.** In Section 3 replace $b$ by $100(m+1)(1+\sigma)$ and compute $H,p_1,p_0,q_0,q_1$ from that $b$. Use pitch and boundary margin of order $R$ with sufficiently large constants, leaving $J\asymp (B/R)^4$ groups. In Section 4 replace $Y_i$ by $R^4 Y_i$ and subtract the point pairing of the corollary for each subset. The absolute coefficient cost increases by at most $\exp(4mn\sigma\log h)$, absorbed in the same $e^{-ch^2}$ error after decreasing $\epsilon$. The bracket error exponent is now at most $2+5p_0-q_0+(m-1)(H+8)+4m\sigma<-10$.

To take the full Gaussian mean, assign $R^2$ to each leg. The resulting cross covariance tends to $D_{I_i I_j}(x_i-x_j)1_d$. Indeed redo the unrestricted off-diagonal estimate of Lemma 2 in units of $R$ square sides. The mesh in these units is $\eta/R$, the period is $D_0/R\to\infty$, and the two filled surfaces now carry normalised area measures of mass one supported within $O(1/R)$ of the target points. The multiplier is unchanged under this simultaneous change of momentum and mesh, and the kernel density acquires precisely the factor $R^4$. The high-frequency tail bound uses only a positive minimum separation in the new units. The intermediate sum therefore converges to the point kernel by quadrature. The constrained error is at most $CR^4 A^4 e^{-c A}$, and the diagonal trace error after centring is at most $CR^4(D_0^{-4}+A^4e^{-cN})$. Both tend to zero uniformly. Thus only bounded rescaled pairings multiply the factors $\nu q r_i/x\to1$.

For the mean change and the centred $L^n$ bound in Section 5 the respective exponents of $h$ are now bounded by

$$
12m+4m\sigma-\frac{4}{5}(b-\sigma)\;,\qquad
13m+4+4m\sigma-\frac{2}{5}(b-\sigma)\;.
$$

Both are negative. The loss of disjoint translates has thereby been included. Hölder and the elimination of the numerical subtraction work for the rescaled variables verbatim. $\square$

Even this larger range does not reach $R\asymp L^q$. The [local product calculation](POLYNOMIAL_LOCAL_PRODUCTS.md) can use either the iterated limit of Proposition 1 or this simultaneous one.
