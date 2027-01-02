# What a Spatial Sum of Local Stencils Can Predict

We test the most direct microscopic substitution in [the Section 13 argument](POLYNOMIAL_FACTORIALITY_REPLACEMENT.md). At a fixed observing resolution, form finitely many spatial sums of bare local polynomial stencils on the microscopic time face, allowing cutoff-dependent coefficients and mixing. Then apply an arbitrary bounded decision rule. The result below shows a difficulty with this construction even if its coefficients are tuned before the last decision.

The input from [F](YM4_Factoriality/YM4_Factoriality.tex#L831) is the empty-annulus comparison with one or two arms. The argument is on the original Wilson probability. No approximation by a continuum Gaussian action is used.

## 1. Statement and normalisation

Fix a bounded part of the spatial row. Work first on a fixed physical comparison cube with room for that region, or in the ordered limits of F's selected probability with the preparation away from the region. Write $a=a_K$ in fixed physical units, $K\to\infty$. Fix a finite-dimensional real space of polynomial functions of one link, including constants and large enough for the stencils, and use a Haar orthonormal basis beginning with one. One may use matrix coefficients of a fixed finite list of representations and their products of bounded degree. Use real and imaginary components. The single-link functions are real analytic on the compact connected group.

Expand in the resulting product basis and combine equal terms **before** any normalisation. A nonconstant basis monomial $\psi_\alpha$ has support the links on which the factor is nonconstant. Require its support to have diameter at most $m$ lattice units for some fixed $m$. There are boundedly many monomials through each link. This includes a fixed finite-weight stencil family from [P, the microscopic column](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1379) when only spatial bonds occur. The proof also works for a strip of a fixed number of microscopic layers. The number of independent sums $d$ and $m$ can depend on the observing resolution but are fixed before $K\to\infty$.

Use a deterministic invertible affine transformation of the list and discard redundant coordinates. Write the resulting vector as
$$
      S=\sum_\alpha b_\alpha(\psi_\alpha-\mathbb E\psi_\alpha),
       \qquad \sum_\alpha b_\alpha b_\alpha^t=1_d .                  \tag{1}
$$
The expectation here and below is for the probability being tested. An affine change has no effect on the possible decisions. For the full decision result assume that for a fixed $\epsilon>0$
$$
                      \max_\alpha |b_\alpha|\le C a^\epsilon .       \tag{2}
$$
This is a condition on the actual coefficient subspace in Haar coordinates. It is basis independent after (1). It holds for ordinary spatial Riemann sums of fixed smooth profiles when the limiting coefficient Gram matrix after their natural rescalings is positive definite. For example, if each coefficient is $a^{3/2}$ times a sample from a fixed bounded finite family of profiles and the Gram limit is nonsingular, whitening costs a constant. Cutoff-dependent invertible mixtures of the same sums generate the same data. A near cancellation concentrating a linear combination on very few sites requires checking (2) again.

Let $W$ be the complete set of links at distance at least $\rho>0$ from the row region, for fixed $\rho$. Let $\Sigma_K$ be the true covariance of $S$. We obtain
$$
 \big\|\operatorname{law}(S,W)-
      \mathcal N(0,\Sigma_K)\otimes\operatorname{law}(W)\big\|_{\rm TV}
                                                     \longrightarrow0 .
                                                                    \tag{3}
$$
The covariance may depend on the cutoff. In particular every bounded measurable function of these sums becomes independent of the distant field, uniformly over the function. Thresholds, digitisation and the use of fresh independent randomness are included.

There is also a simpler assertion **without** (2). Every sequence of individual linear sums with uniformly bounded second moment has centred reflection column tending to zero after any fixed positive heat time. The estimates allow arbitrary coefficients in that assertion.

### Fixed smooth profiles, including cutoff-dependent cancellations

For the usual spatial smearing of finitely many translation covariant stencils, (2) follows even if the initial limiting Gram matrix is singular. Use fixed smooth compactly supported profiles at the chosen observing resolution. Keep the centres and radii fixed in physical units when sending $K$ to infinity. Sample the profiles on the spatial grid. All resulting vectors of Haar coefficients, with a component for each of the finitely many translated monomial types, belong to the sampled span of finitely many functions
$$
                    F_\nu(\,\cdot-a z_\nu),                       \tag{2a}
$$
with fixed $z_\nu$. Indeed relocating a term from its stencil centre to its monomial anchor only shifts the weight by a bounded fixed number of grid sites. Fixed difference operators, mesh factors and arbitrary linear mixing can be absorbed in the coefficients of that span. One may enlarge the span by using the profiles separately in each component.

Here is a uniform sampling bound for this span. Evaluate the continuous Fourier transforms at finitely many fixed frequencies and components. Each minor of the resulting matrix is analytic in $a$ since the only dependence is through phases. Take the largest order $r$ for which some minor is not identically zero and fix that minor. Discard the all-zero case. Its determinant is bounded below in modulus by $c a^s$ for some finite $s$ and all sufficiently small $a$. The $r$ chosen columns span the continuous family at such $a$, since every larger minor vanishes at every set of frequencies and the Fourier evaluations separate the functions. Use local Euclidean coordinates for compact support with spare margin, or periodic Fourier frequencies on a fixed torus.

For a combination $f$ of the chosen columns, invert the minor. Its coefficients are at most $C a^{-s}\|f\|_{L^2}$, since evaluation of the Fourier transform on a common compact support has that bound without the factor $a^{-s}$. Taylor expand the translations through order $s$ in $C^1$. The remainder after combination costs $O(a)\|f\|_{L^2}$. The Taylor part lies in a *fixed* finite-dimensional space of derivatives, so its $C^1$ norm is bounded by a constant times its $L^2$ norm. Consequently $\|f\|_{C^1}\le C\|f\|_{L^2}$ uniformly in the combination and $a$. Riemann summation gives
$$
 a^3\sum_x |f(ax)|^2=(1+O(a))\|f\|_{L^2}^2,\qquad
 \max_x |f(ax)|\le C a^{3/2}\Big(\sum_x|f(ax)|^2\Big)^{1/2}.
$$
Apply this to an orthonormal row basis of the actual coefficient subspace. This proves (2) with $\epsilon=3/2$ at fixed dimension. Only the phases were treated as analytic. The profiles themselves may be smooth with compact support.

## 2. The empty-annulus bounds at the bare mesh

Choose $3/2<\kappa<2$, $\lambda>0$ with $(1-\lambda)\kappa>3/2$, and let $D_*=a^{-1+\lambda}$ in lattice units. Constants denoted by $K^C$ can change from line to line. A site below denotes a lattice anchor for a monomial. The bounded support radius is absorbed into fixed changes of the cuts.

Start the annuli at physical radius $a K^L$ about a site, where $L$ is large enough for [F, the complete-face estimate including the empty case](YM4_Factoriality/YM4_Factoriality.tex#L742) and the index range of its count lemma. This leaves the required $O(\log K)$ levels before the bare grid. This is the bare-end convention of [F, lines 1390–1397](YM4_Factoriality/YM4_Factoriality.tex#L1390). With $r$ in lattice units between a sufficiently large power of $K$ and $D_*$ use one arm ending at radius $c r$. The possible fixed fractions and powers of $K$ fit the upper radius condition in [F, lines 831–839](YM4_Factoriality/YM4_Factoriality.tex#L831), decreasing the exponent there slightly if necessary. Thus for a centred monomial $X$ and a bounded complex $Z$ using only exterior links beyond distance $r$,
$$
 |\mathbb E X Z|\le C K^C r^{-\kappa}\mathbb E|X|\,\mathbb E|Z|
                   + C_M K^{C_M}r^{-M}\|X\|_\infty\|Z\|_\infty .
                                                                    \tag{4}
$$
This is integration against the tolerated density and the variation remainder. If the inner set is a box of radius $R\gg K^L$ use $r/R$ in place of $r$, provided the ratio is sufficiently large and the outer radius is in the allowed range. Below we use such enlarged inner boxes only with exponentially large ratios and a small fixed fraction of $K$ levels. In the selected law all cuts are in the central region and use [F's comparison with the exterior law](YM4_Factoriality/YM4_Factoriality.tex#L825). Equivalently for a bounded fixed preparation one can include its weight in the exterior argument. The estimates can be taken first at all fixed preparation parameters.

For two centred monomials at distance $r$ use two disjoint arms. Taking $M$ large in F and using boundedness at small separations gives
$$
        |\mathbb E X_x X_y|
        \le C K^C(1+\min\{r,D_*\})^{-2\kappa}.                    \tag{5}
$$
The absolute row sums of this matrix are at most $C K^C$. Indeed there are $O(r^3)$ anchors per dyadic shell, and the remote part costs at most $C a^{-3}D_*^{-2\kappa}$. This is the step using three spatial dimensions. By the Schur bound,
$$
      \mathbb E\big|\sum c_x X_x\big|^2\le C K^C\sum |c_x|^2        \tag{6}
$$
for any sublist and any coefficients. Here and subsequently $x$ may include a finite type index at a site.

## 3. A lower bound from individual links

We give the argument also for the smoothing used in Section 5. For a fixed finite block of row links condition on every other link. Its density with respect to product Haar is a normalised exponential $e^{-\beta V}$, where $\beta=O(K)$ and $V$ has bounded derivatives of each fixed order uniformly over the other links. This uses only the finitely many incident plaquettes. The preparation is external. For a fixed block the density is at least a positive constant on a ball of radius $c/K$ around a minimum of $V$, since after subtracting the minimum the normalising integral is at most one. The same ball bounds the supremum of the density and its first derivatives by $C K^C$.

Let $f$ be a real polynomial in the fixed block space, with nonconstant Haar coefficient norm one. Ignore its constant. Uniformly in $f$ and in the conditioning there are constants such that
$$
 \begin{aligned}
       \operatorname{Var}_{\rm cond} f&\ge c K^{-C},\\
  |\mathbb E_{\rm cond}e^{iu f}|&
       \le 1-c K^{-C}\min(u^2,1),\\
  |\mathbb E_{\rm cond}e^{iu f}|&
       \le C K^C |u|^{-\beta_0}\quad (|u|\ge1)
 \end{aligned}                                                     \tag{7}
$$
with some $\beta_0>0$.

Here are details to avoid a uniform ellipticity assumption on the whole group. Compactness of the coefficient sphere and the manifold gives a finite list of coordinate boxes and directions such that on each relevant box some pure directional derivative of order $1\le k\le k_*$ has modulus at least $c>0$. Indeed vanishing of every positive-order derivative at a point would imply constancy by real analyticity and connectedness. Polarisation supplies a pure direction. One may subdivide into finitely many coefficient neighbourhoods and use a fixed smooth partition in the spatial variables for each, with uniform bounds and smaller boxes covering the manifold.

Inside the minimum ball, a finite difference of the first derivative along such a direction with step comparable to $1/K$ gives a point with first derivative at least $c K^{1-k}$ in modulus. For $k=1$ this is immediate. Work on a smaller line segment inside the ball. Bounded second derivatives give a smaller product box of radius at least $c K^{-C}$ there with the same lower derivative bound up to a factor two, decreasing the radius to remain inside the ball. Shrink the transverse radii by a further power so the images of the longitudinal segments contain a common interval of length at least $cK^{-C}$. Change variables along these segments. The image law dominates a constant times $K^{-C}$ times uniform probability on that interval. Its variance and the modulus of its Fourier transform give the first two bounds of (7), using $1-|\sin v/v|\ge c\min(v^2,1)$.

For the last bound integrate along the same finite list of directions on the covering charts, now over the whole manifold. When $k\ge2$, the length of the set where $|f'|\le s$ on a segment is $O(s^{1/(k-1)})$. Indeed from a set of length $l$ one can choose $k$ points separated by $c_k l$ and compare the divided difference of $f'$ with its derivative of order $k-1$. Also $f'$ has only a bounded number of monotone portions by Rolle's theorem. On the remaining intervals integration by parts against $e^{iu f}$ costs $C K^C/(|u|s)$ using monotonicity. Choose $s=|u|^{-(k-1)/k}$. For $k=1$ integrate by parts using the bounded second derivative. Include the density, Haar Jacobian and partition in the amplitude. This proves (7).

Place disjoint blocks of fixed sufficiently large size on the row, leaving gaps wider than the stencil diameter and a plaquette. By averaging a finite set of offsets, a fixed fraction of $\sum |c_x|^2$ is carried by monomials wholly in block interiors at distance greater than the stencil diameter from the exterior. Use bounded extra end blocks if needed. Conditional on the rest, the blocks are independent. Every monomial hits at most one block, so the sum is a sum of individual block polynomials and an exterior constant. An interior coefficient is unchanged on conditioning. Indeed any monomial contributing to it has to use the same nonconstant factors there and cannot also reach the exterior. Hence, writing $w_B$ for the nonconstant Haar coefficient norm of the conditional polynomial on block $B$,
$$
        c\sum|c_x|^2\le\sum_B w_B^2\le C\sum|c_x|^2,\qquad
        \max_B w_B\le C\max_x |c_x| .                               \tag{8}
$$
The upper estimates use boundedness of the finite basis and bounded multiplicity. Apply the first line of (7) to each nonzero block polynomial after normalisation. The conditional variance formula gives
$$
         \operatorname{Var}\big(\sum c_x X_x\big)
                         \ge c K^{-C}\sum |c_x|^2.                 \tag{9}
$$

For a centred scalar sum of bounded second norm the squared coefficient sum therefore costs at most a power of $K$. Apply (5) across any fixed positive time gap and use $\sum |c_x|\le C a^{-3/2}(\sum |c_x|^2)^{1/2}$. The reflected squared norm is bounded by
$$
                         C K^C a^{2(1-\lambda)\kappa-3}=o(1).
                                                                    \tag{10}
$$
For different left and right means centre on the two respective rows. In the selected limit those means agree for translated bounded tests. For unbounded sums (10) is an estimate of the connected pairing, independent of the mean. A real linear sum with a nonzero limiting connected reflected pairing must consequently have variance at least $c K^{-C} a^{-(2(1-\lambda)\kappa-3)}$ on one of the two rows. This gives the linear assertion with no diffuseness assumption.

## 4. The characteristic function against an arbitrary exterior test

Fix a unit vector $v\in\mathbb R^d$ and write $S_v=v\cdot S=\sum_x c_x X_x$, with $\sum c_x^2=1$ and $\max|c_x|\le C a^\epsilon$. Put $\sigma_v^2=\mathbb E S_v^2$. For a complex function $G=G(W)$ of modulus at most one let
$$
                \phi(u)=\mathbb E[G e^{iu S_v}].
$$
We claim uniformly in $G,v$ that
$$
             |\phi'(u)+u\sigma_v^2\phi(u)|
                      \le C a^\gamma(1+|u|)^2                     \tag{11}
$$
for some $\gamma>0$. All constants are for fixed stencil spaces and geometry.

Choose $R=a^{-\alpha}$ and $H=a^{-5\alpha}$ in lattice units. Take $0<\alpha$ sufficiently small that $18\alpha<\epsilon$ and $5\alpha<1-\lambda$. Rounding radii only changes constants. Write $A_x(r)$ for the portion of $S_v$ at anchor distances below $r$ from $x$ and $S_x(r)=S_v-A_x(r)$. Use fixed slack at the boundaries. In particular
$$
 \|A_x(r)\|_\infty\le C a^\epsilon r^3,\qquad
 \sum_x|c_x|\mathbb E|A_x(r)|\le C K^C r^{3/2}.                    \tag{12}
$$
The second bound follows by Cauchy–Schwarz and (6), counting each coefficient at most $Cr^3$ times. It holds also for a shell in that ball.

**Distant part.** We bound the sum of $c_x\mathbb E[X_x G e^{iu S_x(R)}]$. Telescope the exponential by doubling $r$ from $R$ up to a fixed multiple of $D_*$, stopping just below the allowed outer radius. The final term costs $C K^C a^{-3/2}D_*^{-\kappa}$ plus the corresponding excess by (4), since $G$ is supported still farther out. On the shell from $r$ to $2r$ the difference of the two exponentials times $G$ is exterior, has supremum at most two, and has first norm at most $|u|\mathbb E|A_x(2r)-A_x(r)|$. Apply (4) with this **first norm** in the tolerated term and (12). The sum costs at most
$$
 C K^C\big(a^{-3/2}D_*^{-\kappa}+|u| R^{3/2-\kappa}\big)
                 + C_M K^{C_M}a^{-3/2}R^{-M}.                     \tag{13}
$$
This is small by a power of $a$ for $M$ sufficiently large. Using only the suprema in the shell terms would lose this conclusion.

**Near part.** Taylor expand the difference between $e^{iu S_v}$ and $e^{iu S_x(R)}$ to first order in $A_x(R)$. The sum of remainders in $\phi'$ costs at most $C K^C |u|^2 a^\epsilon R^3$ by (6), summing $\mathbb E|A_x(R)|^2$ and taking the maximum of $|c_x|$. The surviving part is
$$
           -u\sum_x c_x\mathbb E[X_x A_x(R) G e^{iu S_x(R)}].
$$
In this expression replace $S_x(R)$ by $S_x(H)$. The cost is at most $C K^C |u|^2 a^\epsilon H^3R^{3/2}$ by (12). Separate $X_x A_x(R)$ from $G e^{iu S_x(H)}$ by the enlarged-box version of (4). The error is at most
$$
 C K^C |u| R^{3/2}(R/H)^\kappa+
       C_M K^{C_M}|u|a^{-3/2}R^3(R/H)^M .
$$
The first term uses (12) and centring the inner variable at most doubles its first norm. The second uses a crude supremum. Restore $S_v$ in the exterior expectation with the same bound as for the previous change. The remaining coefficient of $-u\phi(u)$ is $\sum_x c_x\mathbb E X_x A_x(R)$. Its difference from $\sigma_v^2$ is bounded by $C K^C(R^{3-2\kappa}+a^{-3}D_*^{-2\kappa})$ by (5) and the Schur bound on the deleted shells.

All exponents have strict slack. Increasing $M$ after fixing $\alpha$ and absorbing the finite powers of $K$ proves (11). Integrate the differential equation from zero to $u\ge0$. The integrating kernel is $\exp(-\sigma_v^2(u^2-t^2)/2)$ for $0\le t\le u$, of modulus at most one. We obtain
$$
 \left|\mathbb E[G e^{iu S_v}]
              -\mathbb E G\,e^{-\sigma_v^2u^2/2}\right|
                  \le C a^\gamma (1+u)^3.                         \tag{14}
$$
This already gives independence for fixed smooth tests after whitening by the true covariance, since the whitening costs at most a power of $K$ by (9).

## 5. Allowing arbitrary decisions

We give the extra Fourier estimate because an input could be quantised after a large rescaling. Conditional on the remaining links use the blocks from (8) for this particular direction $v$. The exterior variable is fixed under this conditioning. For $u\ge0$ the conditional modulus of the characteristic function is at most
$$
 \exp\left(-c K^{-C}\sum_B\min(u^2w_B^2,1)\right)
          \le\exp\left(-c' K^{-C}\min(u^2,a^{-2\epsilon})\right).
                                                                    \tag{15}
$$
The last step uses (8) and (2). This bound also bounds the first norm, over $W$, of the characteristic function given $W$.

For the integral to infinity reserve a fixed number $n$ of blocks with $w_B\ge c_0 a^{3/2}$, with $n\beta_0>d$. Such blocks exist for every conditioning: the smaller ones together contribute at most $C c_0^2$ to the squared sum and each of the other ones contributes at most $C a^{2\epsilon}$. Take $c_0$ small. Removing the reserved blocks leaves at least half the lower bound in (8) for sufficiently small $a$. The choice can be made after conditioning. For $u\ge c_0^{-1}a^{-3/2}$ multiply the right side of (15), with a changed constant, by
$$
                  (C K^C)^n (c_0 a^{3/2}u)^{-n\beta_0}
$$
using the last estimate of (7). Since (2) and the count of terms imply $\epsilon\le3/2$ for a nonempty normalised list, the integral of this bound with weight $u^{d-1}$ is negligible. Between $K^B$ and $c_0^{-1}a^{-3/2}$, (15) alone gives an integral smaller than every power of $a$ if $B$ is a sufficiently large fixed constant. Indeed one can make the negative exponent at the lower endpoint larger in modulus than $K^2$, while the volume grows only exponentially in $K$. By (9) the analogous Gaussian tail has the same property.

In (14) choose the phase of $G(W)$ separately at each frequency to bound the first norm of the conditional characteristic function difference. Integrate over the ball of radius $K^B$, then use the tail bounds. Fourier inversion yields conditional densities $p_W$ with
$$
             \mathbb E\,\|p_W-p_{\Sigma_K}\|_\infty
                                      \le C a^{\gamma'}             \tag{16}
$$
for some $\gamma'>0$. Indeed the integral of the first norm of the conditional characteristic function is finite, so almost every conditional law has an integrable transform. The inversion bound uses Fubini and does not require a common distinguished direction of the conditional blocks. On the spatial ball in $\mathbb R^d$ of radius $a^{-\gamma'/(2d)}$ multiply (16) by its volume. Outside this ball use (6) and the same second moment for the Gaussian. This proves (3), even with a positive power rate after a further decrease of the exponent.

## 6. Consequences for the Section 13 comparison

Fix the observing resolution $i$ first. Let $Z_K$ be any bounded function of the vector of spatial sums covered by (1)–(2), with even an arbitrary cutoff-dependent rule. For every fixed $t>0$, the two copies $Z_K,\tau_t Z_K$ have vanishing connected correlation by (3). Consequently any limiting row representative that is continuous in probability second norm under time translations is constant. Indeed subtract the limiting mean and let $t\downarrow0$ in that covariance identity. Equivalently its centred column has zero norm after every positive heat, and heat is injective on the continuous row space. For a sequence of finite outcomes apply this to each indicator. The conclusion is unchanged by additional independent private noise integrated out at the end.

For an actual time-continuous target reading $Y$ at this fixed resolution, one has a stronger test. For any bounded Lipschitz function $f$ and arbitrary bounded decision $h_K(S)$, $|h_K|\le1$, the covariance of $h_K(S)$ with $f(Y)$ tends to zero. First translate $Y$ by a fixed positive $t$ and apply (3), then remove $t$ by the second-norm continuity of the reading. The two limits are in that order. For instance if $Y$ is a real nonconstant reading, and $Z_K$ is any real decoder from these sums, apply this to $h_K=f(Z_K)$, where $|f|\le1$ and $f$ has Lipschitz constant at most one. Then
$$
 \liminf_K\mathbb E|Y_K-Z_K|\ \ge\
                   \tfrac12\operatorname{Var}(f(Y)).                \tag{17}
$$
Use the covariance identity with $f(Y)-f(Z_K)$ and $|f(Y)-\mathbb E f(Y)|\le2$. This also bounds the truncated error up to fixed factors. In a selected law the limits stand for the prescribed ordered limits. At a fixed calibration cube the variance on the right is for that cube. Its size as $i$ changes is not prescribed by (17).

In particular, using only these bounded decisions as all the row observations in F would give scalar limiting outcome projections at every fixed resolution. They cannot give F's density of the whole Wilson space. This rules out a specific direct substitution. The polynomial graph algebra also allows real-time smearings, products in arbitrary spacetime regions and limits of increasing complexity. The proof does not rule out any of those operations, and gives no strict-inclusion theorem for the polynomial net. In particular (3) is **not** a claim that a renormalised polynomial has vanishing separated correlation. Its bare representative may have divergent second norm, as (10) requires for nonzero separated signal.

### A finite number of observation times

One can also apply (3) to all sums on a given row at once, if their joint coefficient subspace satisfies (2). For the fixed smooth profiles in (2a) this holds after deleting linear dependencies. At fixed $i$ take any finite number of distinct observation times at fixed physical separations. The minimum positive gap can depend on $i$. At the first time include all other rows and the exterior test among the exterior data. Replace the vector of sums at that time by an independent Gaussian using (3). Continue with the original marginal on the remaining rows. Total variation costs add and every cost tends to zero before $i$ increases. The entire bounded table, even with additional independent shared randomisation, therefore loses its correlation with a test at positive clearance.

This gives a direct contradiction to whole-table reconstruction by these sums. Choose a bounded positive-clearance packet $F_+$ with nonconstant reflection column, available by F's density and the nontriviality of the Wilson representation. A reconstructed table in the positive half with common positive clearance would have zero limiting connected pairing with $\Theta F_+$ at each sufficiently large fixed $i$. The joint-law conclusion of F's measurement proposition would make the same pairing tend as $i\to\infty$ to $\|[F_+]-\mathbb E F_+\,\Omega\|^2>0$. This argument is independent of the scalar error bound below. It requires the stated fixed physical time separation at each $i$. A family of times filling an interval as $K\to\infty$ is outside the argument.

## 7. A lower bound for replacing F's actual inputs

Here is a direct test of the accuracy required by [the coupling lemma](POLYNOMIAL_FACTORIALITY_REPLACEMENT.md#2-a-replacement-lemma-for-f). It does not assume that each replacement has a continuous time-zero limit. Fix the output level $i$ first. Use the ordinary calibration cube of [F, line 2081](YM4_Factoriality/YM4_Factoriality.tex#L2081), then take $K\to\infty$ and finally $i\to\infty$. At each fixed $i$ this is a fixed positive physical period. Apply Sections 1–5 with the constants for this period. No uniform lower bound on the separation as $i$ grows is used in (3).

Choose one of the off-diagonal Gram tests for a frame block as in [F, lines 1883–1915](YM4_Factoriality/YM4_Factoriality.tex#L1883). Take two nonzero smoothly averaged magnetic square currents in separated boxes with the same orientation. Write the centred test and its translate by a coarse time spacing as
$$
 U=\sum_{\alpha\in J_i} c_\alpha(Y_\alpha-\mathbb E Y_\alpha),
 \qquad U'=\tau_{a_j}U,\qquad
                  \sum_\alpha |c_\alpha|\le C j,\quad j=i+O(\log i).
                                                                    \tag{18}
$$
Here $Y_\alpha$ are the unscaled real readings. The coefficient bound follows from the factor $X_l$ in F, the four alternatives and the bounded absolute masses in the three averages. The microscopic supports of $U'$ are separated in time from **each** support in $U$ by at least $a_j/2$ eventually, since the offsets have width $O(\epsilon_j a_j)$ with $\epsilon_j\to0$. Only the two-square calculation and the graph lemma of F are needed below.

There is a constant $c_*>0$ such that
$$
                   \operatorname{Cov}(U,U')\ge c_*                 \tag{19}
$$
in the successive lower limits. By F's equation labelled `eq:dot`, replace both entries in second norm by the centred products of the two respective currents on the same reached history. Use the two translated trees in a common frame. Tree changes have the small chart error of F, line 1913. The fourth moments of the linear currents are bounded, so the covariance error tends to zero. In the graph comparison let $d_{ab}$ be the one-colour cross covariance of current $a$ with the translate of $b$. By [F, lines 1915–1925](YM4_Factoriality/YM4_Factoriality.tex#L1915) the two diagonal entries are bounded below by positive constants. Polarisation of the smooth-current formula gives a real symmetric cross matrix up to $o(1)$, since the Fourier multiplier is $e^{-|p|}/(2|p|)$ times a positive constant. By Wick pairing the covariance is
$$
             \dim\mathfrak g\,(d_{11}d_{22}+d_{12}d_{21})+o(1).
$$
This proves (19), including on the small calibration cube by F's choice of its size. Moreover the squares of $U'$ are uniformly integrable in the successive limits. For the comparison products use bounded fourth moments of those products from the fixed Gaussian moment calculation, and for the remainder use its vanishing second norm. Thus one can fix a constant $L_0$ and take $G=\operatorname{clip}_{L_0}(U')$ so that $\operatorname{Cov}(U,G)\ge c_*/2$. Here $\operatorname{clip}_L$ denotes symmetric clipping to $[-L,L]$.

Now give each $Y_\alpha$ an arbitrary real replacement $Z_\alpha$, computed from finitely many sums obeying (1)–(2) at its own row. Independent private seeds are allowed. Its dimension and stencil size may depend arbitrarily on $i$. Each replacement can use a different list of sums, since we will test the scalar readings separately. The sums must stay within the time support on that row, up to a fixed number of microscopic layers. Let $\zeta_\alpha$ be the independent smooth perturbation of F supported in $[-1,1]$ and define the actual mismatch cost
$$
   \delta_\alpha=\mathbb E_{\rm cal}\left[
       \tfrac12\int|k_\alpha(x-Y_\alpha)-k_\alpha(x-Z_\alpha)|\,dx
                                    \right].
$$
For any fixed $L$ at fixed $i$, (3) implies
$$
          \operatorname{Cov}(\operatorname{clip}_L(Z_\alpha+
                                  \zeta_\alpha),G)\longrightarrow0.
$$
This is uniform over all decision rules for the given sums, even if they change with $K$. The exterior test $G$ can itself vary with $K$. On the other hand the covariance of $Y_\alpha+\zeta_\alpha$ with $G$ equals that of $Y_\alpha$. Clipping the former costs at most $C L_0 L^{-3}$ in this covariance, by the bounded fourth moment of the unscaled readings from [F, lines 1724–1730](YM4_Factoriality/YM4_Factoriality.tex#L1724). Indeed the starting length count is $O(j^{69/100})$. A bounded coarser division and the perturbation do not change this estimate. Changing the clipped shifted law to the new one costs at most $4 L_0 L\delta_\alpha$ by variation. This last comparison is valid even if $Y_\alpha$ and the exterior $G$ are dependent. Condition on the entire field and all the private variables defining the two inputs before applying the shifted kernels.

Sum with the coefficients in (18), then let $K$ tend to infinity with $i$ fixed. We get for all large $i$,
$$
     c_*/2\le C j L_0\big(L^{-3}+
                    L\liminf_{K\to\infty}\max_{\alpha\in J_i}
                                                  \delta_\alpha\big),
$$
decreasing $c_*$ once to leave slack. Take $L=C_0 j^{1/3}$ with a sufficiently large fixed $C_0$. This gives
$$
      \boxed{\displaystyle
         \liminf_{K\to\infty}\max_{\alpha\in J_i}\delta_\alpha
                                         \ge c i^{-4/3}.}          \tag{20}
$$
This is a lower bound even for the best coupling of the shifted readings, and hence also for $d_\alpha$ in (2) of the replacement lemma. Thus the high inverse-power accuracy required there cannot be reached by these scalar replacements for a link computation using the Gram test. For the stronger untruncated first-norm comparison, clip the replacement alone at a large level, use (3), and then let the level tend to infinity at fixed $i$. Equivalently use
$$
 |Y-\operatorname{clip}_L Z|\le |Y-Z|+|Y-\operatorname{clip}_L Y|.
$$
The same sum gives $\liminf_K\max_{\alpha\in J_i}\mathbb E|Y_\alpha-Z_\alpha|\ge c/i$.

This lower bound concerns the stated scalar-by-scalar substitution. It does not imply a lower bound on the probability that a later decoded adjoint link is wrong, since a decoder can ignore some scalar differences. It also does not apply to a growing microscopic stencil family at fixed $i$, to polynomials smeared over a fixed interval of real time, or to the algebra of their closed graphs.

## 8. Adding data beyond a growing multiple of the template size

The obstruction persists with side information. For the Gram test in Section 7 fix any $p>0$ small enough for $s=a_j j^p$ to fit in the calibration cube with room. It suffices to take $0<p<1$. Let $W$ now be all microscopic links outside the spacetime ball of radius $s$ about the test, using a box for the max norm. In addition to the sums on its own row, allow each replacement to use **all** of $W$ in an arbitrary measurable way. The coefficients and profiles of the sums on the row are still deterministic, their supports are inside the central region of radius $C a_j$, and their degree and dimension are fixed at each $i$. The result also permits using $W$ alone. In particular that includes any prediction obtained from a later full time face beyond this box in the calibration probability.

Use $G$ of Section 7 and write $\bar G=G-\mathbb E G$. We first claim
$$
                 \|\mathbb E[\bar G\mid W]\|_1=o(1)
$$
and need the stronger estimate against a possibly large exterior variable $H$. Use the one-arm excess of [F, lines 831–839](YM4_Factoriality/YM4_Factoriality.tex#L831) with inner radius $C a_j$, ratio comparable with $j^p$ and no intermediate observations. Choose the lower power of the ratio strictly below $p$. For admissibility on the calibration cube, an inner term of F's measuring patch lies at least a fixed multiple of $a_i$ from its boundary, and the cube has side comparable with $i^{400}a_i$. The annuli and the polynomial enlargements of the short-list estimate fit, with the same chart allowance as in [F, line 2081](YM4_Factoriality/YM4_Factoriality.tex#L2081). The ratio is polynomial, so the bounded-list proof suffices. It gives
$$
 |\mathbb E[\bar G H]|
   \le C L_0 j^{-p\kappa}\mathbb E |H|
                    +C_D L_0 j^{-D}\|H\|_\infty                     \tag{21}
$$
for arbitrary fixed $D$. The first-norm claim follows by testing against the sign.

For clarity use the clipped noisy readings from Section 7, and put
$$
 D_Y=\sum_\alpha c_\alpha\,\operatorname{clip}_L(Y_\alpha+\zeta_\alpha),
 \quad
 D_Z=\sum_\alpha c_\alpha\,\operatorname{clip}_L(Z_\alpha+\zeta'_\alpha),
 \quad
 H=\mathbb E[D_Z\mid W]-\mathbb E D_Y .
$$
The noise variables have the indicated marginals. Couple the old and new noise by the shifted common part, so the two clipped inputs differ in first norm by at most $2L\delta_\alpha$. All bounds below concern only their marginal pairings with the raw field. We may therefore choose the couplings separately for this comparison. With $\Delta=\max_{\alpha\in J_i}\delta_\alpha$ one has
$$
      \mathbb E|H|\le C(1+jL^{-3}+jL\Delta),\qquad
      \|H\|_\infty\le C j L .
$$
Indeed the **whole centred sum** of old readings is bounded in second norm by F's quadratic estimate. The independent bounded jitters need not have a bounded sum in second norm. They disappear after conditioning on $W$ and subtracting the mean, prior to the clipping error. The latter costs $C j L^{-3}$. Use conditional contraction on the coupled difference. Estimating the individual centred terms in first norm and summing instead would introduce a factor $j$ in the first term.

At fixed $i$ the pair $(G,W)$ is separated in time or space from the supports of each row list for $Z_\alpha$, with a positive distance depending on $i$. Apply (3) to that joint exterior, then to $W$ alone. It follows that
$$
                  \mathbb E[\bar G D_Z]-\mathbb E[\bar G H]\to0
                                      \qquad (K\to\infty).
$$
Indeed the difference is the expectation of $D_Z$ times $\bar G-\mathbb E[\bar G\mid W]$. With independent Gaussian data replacing each list of sums, integration of the respective scalar leaves a function of $W$, whose pairing with this residual is zero. The total error is bounded by a fixed multiple of $jL$ times the maximal variation error at this fixed $i$.

Combine with (19), (21) and the clipping bound. The lower bound is
$$
 c_*/2\le C\big(jL^{-3}+jL\Delta\big)
          +C j^{-p\kappa}\big(1+jL^{-3}+jL\Delta\big)
          +C_D j^{1-D} L+o_K(1).
$$
Taking $L=C_0j^{1/3}$ and then $C_0$ large proves (20) again. No common rate in $i$ for the microscopic Gaussian convergence is needed. This shows exactly why a distant conditional prediction, even supplemented with these spatial sums, cannot serve as a raw replacement at the accuracy of the last-noise coupling. It leaves open a calculation using observations inside the time gap that depend on a spacetime family of fields.

The corresponding positive statement with a heat margin is in [the signed estimate](POLYNOMIAL_BUFFERED_READINGS.md).
