# Poincaré symmetry of the Wilson loop Hilbert space

The manuscript now gives the reconstruction in [Section 9](INFINITE_VOLUME.tex#L1102), the planar criterion in [Theorem 9.4](INFINITE_VOLUME.tex#L1218) and the divergence estimate in [Corollary 9.5](INFINITE_VOLUME.tex#L1259).

Fix an extension $\mathcal W$ from [Theorem 7.1](INFINITE_VOLUME.tex#L560). The argument uses continuity on disjoint placements, Euclidean invariance, reflection positivity and the bound on two separated copies below. It applies to each of the simultaneous subsequential limits in the theorem.

**Proposition.** The Hilbert space obtained by reflection in $x_0=0$ carries a strongly continuous unitary representation of the proper orthochronous Poincaré group. The empty list gives an invariant unit vector. The joint translation spectrum lies in the closed forward light cone.

## The Hilbert space and the energy

Write $\theta$ for the reflection, $\Theta X=\theta\bar X$ for reflection with conjugated characters and $\tau_t$ for translation by $t e_0$. On the complex span of finite disjoint lists strictly in $x_0>0$, including the empty list, set

$$
    \langle X,Y\rangle=\mathcal W(\Theta X\cup Y)\;.
$$

Extend $\Theta$ antilinearly. For any two lists the union in this formula is disjoint, even if the two lists coincide. Reflection positivity gives a positive semidefinite form. Mixed labels are allowed since any finite family is tested in one lattice measure before taking the two limits. Divide by the null space and complete to obtain $\mathcal H$. Write $\Omega=[\varnothing]$. The kernel is continuous, so the vectors are norm continuous in their placements. Countably many label lists and separability of each placement space give separability of $\mathcal H$.

For a finite linear combination $F$ put $f(t)=\langle\tau_t F,\tau_t F\rangle$ for $t\geq0$. Translation invariance and Cauchy–Schwarz give

$$
    f((s+t)/2)^2\leq f(s)f(t)\;.
$$

To control growth, choose $b=uL^a$ so large that all terms of $F$ fit strictly inside the first cell after a common spatial translation. In the [one-row bound](INFINITE_VOLUME.tex#L343) use the cells $2n$ and $-2n-1$ in the time direction on a sufficiently large cube. Their product is the translate by $2nb$ and its reflected conjugate. Use the finite-cutoff insertions of [the representation of $\mathcal W$](INFINITE_VOLUME.tex#L888), with exact reflected choices. The bound is the square of the root of the fully reflected expectation. Shorten this root to a fixed cube as in [Section 7.2](INFINITE_VOLUME.tex#L765). The pressure cost is bounded and the fixed array is a finite sum of disjoint products. Take the cutoff and volume limits for each $n$. The resulting bound $\sup_n f(2nb)<\infty$ is independent of the separation.

By midpoint convexity and continuity, $f$ is bounded between these points as well. If $f(0)=0$, the midpoint inequality gives $f(t)=0$ for every $t$. Otherwise iterate $f(t)^2\leq f(0)f(2t)$ to obtain $f(t)\leq f(0)$. Thus $T(t)[F]=[\tau_t F]$ defines a strongly continuous symmetric contraction semigroup $e^{-tH}$ with $H\geq0$. Spatial translations and rotations act unitarily by moving the lists.

## Boosts

Use [Mérigon, Neeb and Ólafsson, Theorems 7.5 and 7.9 and Lemma 7.7](https://arxiv.org/pdf/1406.2681#page=29) for positive definite distribution kernels. The following choice of manifold avoids any regularity assumption at intersecting loops.

Let $G=\mathbb R^4\rtimes SO(4)$, $\sigma(g)=\theta g\theta$, and $H_0=\mathbb R^3\rtimes SO(3)$ the connected subgroup fixing the time coordinate. Choose a countable family $X_j$ dense in the positive-time lists, including the empty list. Take the disjoint union of the open sets

$$
    M_j=\{g\in G\,|\,g^{-1}X_j\subset\{x_0>0\}\}\;.
$$

Here containment refers to the support. Right multiplication by $H_0$ acts globally. The right action of $G$ gives locally defined flows $g\mapsto g\exp(tZ)$, hence a smooth infinitesimal action. Use right Haar measure on each component. The continuous positive kernel

$$
    K((j,g),(k,h))=\langle g^{-1}X_j,h^{-1}X_k\rangle
$$

defines a positive definite distribution on the product. Its Hilbert space identifies with $\mathcal H$ by sending a test function $\phi$ to $\sum_j\int_{M_j}\phi_j(g)[g^{-1}X_j]\,\mathrm dg$. The map preserves the form by construction, and approximate identities at the identity of $G$ recover the dense vectors $[X_j]$.

Whenever both transformed points belong to their open sets, Euclidean invariance gives

$$
    K((j,ga),(k,h\sigma(a)))=K((j,g),(k,h))\;.
$$

Indeed both lists in the reflected union move by $\sigma(a)^{-1}$. Differentiating against compactly supported test functions using right Haar measure gives $\mathcal L_Z^{(1)}K=-\mathcal L_{\mathrm d\sigma(Z)}^{(2)}K$, the compatibility in Definition 7.6. This uses no pointwise derivatives of $\mathcal W$.

Let $\mathfrak h,\mathfrak q$ be the $+1,-1$ eigenspaces of $\mathrm d\sigma$. Then $\mathfrak q$ consists of time translations and rotations mixing time and space. Theorem 7.9 integrates $\mathfrak h+i\mathfrak q$ to a unitary representation of the simply connected group with this Lie algebra, the cover of the connected Poincaré group. Lemma 7.7 identifies its spatial action with the original one. A spatial $2\pi$ rotation thus acts trivially, so the representation descends to the group itself.

For the Euclidean time generator $P_0$, Theorem 7.5 identifies $e^{-t\mathcal L_{P_0}}$ with $T(t)$ on smeared vectors. Indeed the test function changes to $\phi(g\exp(tP_0))$, translating the list forward by $t$. The flow required for this sign stays in $M_j$ for all $t\geq0$. The generators agree by essential self-adjointness on the test vectors. Thus the continued time group is $e^{itH}$ in this convention. The joint spectrum of translations is Lorentz invariant and has nonnegative energy, so it lies in the closed forward cone. The empty-list component is constant under every local flow, hence $\Omega$ is invariant. This proves the proposition.

Spatial parity also acts unitarily, by the Euclidean symmetry on the lists. Time reversal is antiunitary in the positive-energy convention. Indeed the antilinear map $[X]\mapsto[\bar X]$ is isometric by conjugation of the correlations. It commutes with the real Euclidean motions wherever defined. Thus it fixes the spatial action and reverses the continued time translations and boosts by conjugating $i$ to $-i$. The same compatibility for parity follows by conjugating the local flows by the spatial reflection. A unitary time reversal would send $H$ to $-H$ and is impossible for $H\geq0$ unless $H=0$.

## What the loop insertions give

Let $\mathcal D$ be the span of the positive-time list vectors. For a list $B$ supported in $0<x_0<s$ put

$$
    A_s(B)[X]=[B\cup\tau_s X]\;.
$$

Reflection and translation give $\langle Y,A_s(B)X\rangle=\langle A_s(\tau_s\Theta B)Y,X\rangle$ already on formal lists. Thus $A_s(B)$ descends to $\mathcal D$ with adjoint defined there. For successive Euclidean time intervals we have

$$
    A_s(B)A_t(C)=A_{s+t}(B\cup\tau_s C)\;.
$$

**Boundedness for positive time intervals.** First take $s=uL^k$ and put $D=A_s(\tau_s\Theta B)A_s(B)$ on $\mathcal D$. For $F\in\mathcal D$ choose a fixed width $b=uL^l\geq s$ containing $F$ strictly between times $0$ and $b$. For each positive integer $n$, the matrix element $\langle F,D^nF\rangle$ is a correlation with two end intervals of width $b$ and $2n$ alternating copies of $B$ in intervals of width $s$.

On a cube of period $T$ large enough for this product, use the lattice insertions of [equation (7.14)](INFINITE_VOLUME.tex#L888). Fill the rest of the time circle with empty intervals of width $s$. For an interval of width $w$ carrying $P$, write $G_w(P)$ for its transfer kernel. Trace Hölder with exponents $T/w$ bounds the absolute normalised correlation by the product of

$$
    R_{T,w}(P)=Z_K(T)^{-w/T}\|G_w(P)\|_{T/w}\;.
$$

Indeed the reciprocal exponents sum to one. Each exponent is even, so this factor is the $(T/w)$th root of the expectation of alternating copies of $P$ and its reflected conjugate. Empty intervals contribute one.

For each $P$ separately, choose spatial widths $d=uL^j$ containing it with a margin after a spatial translation. Replication in the three spatial directions bounds $R_{T,w}(P)$ by the root of the fully reflected expectation with cell volume $wd^3$. Decrease the four even counts to those of a fixed large cube of side $T_0$ divisible by $2w$ and $2d$. By [the argument of (7.7)](INFINITE_VOLUME.tex#L764) the cost is at most $\exp(wd^3(p_K(T_0)-p_K(T)))$. The pressure spread is bounded in the cutoff limit uniformly in $T$ by [Section M.4.8](INFINITE_VOLUME.tex#L3486). The fixed array consists of disjoint copies and has bounded expectation by Section 7.1. The choices for $B$ are independent of $F$ and $n$.

Taking the two limits at each fixed $n$ gives

$$
    0\leq\langle F,D^nF\rangle\leq C_F^2 C_B^{2n}\;.
$$

For $n$ a power of two, repeated Cauchy–Schwarz gives $\|A_s(B)F\|^2\leq\|F\|^{2-2/n}\langle F,D^nF\rangle^{1/n}$. Letting $n$ tend to infinity proves $\|A_s(B)\|\leq C_B$.

For arbitrary $s$, choose $a=uL^k/(2m)$ strictly between the last time of $B$ and $s$. Such numbers are dense by taking $k$ large and varying the integer $m$. Then $D_a^m$ for $D_a=A_a(\tau_a\Theta B)A_a(B)$ is a single insertion on an interval of width $uL^k$, hence bounded. The sequence $\|D_a^jF\|$ is logarithmically convex by symmetry and Cauchy–Schwarz. Therefore $\|D_a F\|\leq\|F\|^{1-1/m}\|D_a^m F\|^{1/m}$, so $A_a(B)$ is bounded. The identity $A_s(B)=A_a(B)T(s-a)$ finishes the proof.

## Real time

For a spatial loop $C$ at time zero put $B_\epsilon=A_{2\epsilon}(\tau_\epsilon C)$. For $b>\epsilon>0$, composition gives $B_b=T(b-\epsilon)B_\epsilon T(b-\epsilon)$. Thus

$$
    b_C(T(\epsilon)\psi,T(\epsilon)\phi)=\langle\psi,B_\epsilon\phi\rangle
$$

defines a consistent sesquilinear form on the dense domain $\mathcal D_{\rm an}=\bigcup_{\epsilon>0}\operatorname{ran}e^{-\epsilon H}$. Injectivity of $T(\epsilon)$ gives uniqueness at each $\epsilon$. Every positive-time list can be shifted back a little, so $\mathcal D\subset\mathcal D_{\rm an}$ and $b_C(F,G)=\mathcal W(\Theta F\cup C\cup G)$ there. The forward cone implies that a fixed Lorentz transformation increases the energy by at most a fixed factor on the joint spectrum. Hence $\mathcal D_{\rm an}$ is Poincaré invariant. In particular $b_C(U(-t)\psi,U(-t)\phi)$ is the real-time translate of the form, with $U(t)=e^{itH}$. Spatial covariance makes transport to other spacelike hyperplanes well defined as a form on the labelled hyperplane.

For spatial lists $C_1,\ldots,C_n$ at successive times with intervening gaps $t_j>2a$, put $B_a(C_j)=A_{2a}(\tau_a C_j)$. Composition and vacuum invariance give their correlation as

$$
    \left\langle\Omega,
    B_a(C_1)e^{-(t_1-2a)H}B_a(C_2)\cdots
    e^{-(t_{n-1}-2a)H}B_a(C_n)\Omega\right\rangle\;.
$$

This continues holomorphically to $\operatorname{Re}t_j>2a$. The formulae agree for different $a$ on the overlaps, giving continuation to every $\operatorname{Re}t_j>0$. This still leaves the boundary values at real Minkowski times to control.

**A criterion for an operator at time zero.** For a fixed positive-time list $G$, put $v_\epsilon=[\tau_\epsilon(C\cup G)]$. The form $F\mapsto b_C(F,G)$ is represented by a Hilbert space vector exactly when

$$
    \sup_{0<\epsilon<1}
    \mathcal W\big(\tau_{-\epsilon}(\bar C\cup\Theta G)
                       \cup\tau_{\epsilon}(C\cup G)\big)<\infty\;.
$$

The displayed correlation is $\|v_\epsilon\|^2$. If the form is represented by $v$, then $\langle F,v_\epsilon\rangle=b_C(T(\epsilon)F,G)=\langle F,T(\epsilon)v\rangle$, so $\|v_\epsilon\|\leq\|v\|$. Conversely, $v_{\epsilon+t}=T(t)v_\epsilon$, so the squared norms have a limit as $\epsilon\downarrow0$, finite under the displayed bound. Since $\langle v_\epsilon,v_\delta\rangle=\|v_{(\epsilon+\delta)/2}\|^2$, the vectors are Cauchy. Their limit represents the form by continuity on disjoint lists. The same argument works on $\mathcal D_{\rm an}$ in the first argument since $T(\epsilon)F\to F$ in each fixed range norm $\|e^{aH}\cdot\|$ containing $F$.

It suffices to check this for each list separately, by linearity. If the criterion holds for $C$ and $\bar C$ on all lists, the corresponding operators on $\mathcal D$ are contained in one another’s adjoints and hence closable. For a bounded operator one would need the stronger estimate $\sup_{\epsilon>0}\|B_\epsilon\|<\infty$. The positive-interval bounds alone give no uniform estimate as the two copies of $C$ coincide.

A Minkowski net of local observables reproducing the loops remains to be constructed. [Schlingemann, Sections 2–3](https://arxiv.org/pdf/hep-th/9802035#page=13) uses a Euclidean net with a nontrivial time-zero algebra. The usual route to Wightman fields uses distributional Schwinger functions and additional regularity, for example the [Osterwalder–Schrader linear growth condition](https://arxiv.org/pdf/2104.02090#page=79). The disjoint-list theorem supplies neither construction.

For a positive-time list $F$, the limit of $\langle [F],e^{-tH}[F]\rangle$ at infinity is $\|P_{\ker H}[F]\|^2$. The forward cone identifies $\ker H$ with the translation-invariant subspace. Factorisation for all such pairs is equivalent to $\ker H=\mathbb C\Omega$, which is [open in the draft](INFINITE_VOLUME.tex#L912).

## A sharp test for planar loops

Let $C$ be a spatial loop in an affine two-plane. Choose a unit spatial normal $e_z$, write $S_z$ for translation through $z e_z$, and put

$$
    f(t)=\mathcal W(\bar C\cup\tau_t C),\qquad t>0.
$$

**Proposition.** For this loop the following are equivalent.

1. The time-zero form applied to the vacuum is represented by a vector.
2. $f(t_1)=f(t_2)$ for some $0<t_1<t_2$.
3. $f$ is constant.
4. The time-zero form is represented by a bounded operator on $\mathcal H$.

If these conditions fail, $f(t)\geq c\log(t_*/t)$ for all sufficiently small $t$, with $c,t_*>0$. Thus even the vacuum estimate fails for a planar loop with nonconstant two-point function.

### The lower bound

Put $v_a=[\tau_a C]$. The joint spectral measure of $H$ and the generator $P_z$ of $S_z$ in $v_a$, multiplied by $e^{2aE}$, is a positive measure $\rho$ independent of $a>0$, since $v_{a+b}=e^{-bH}v_a$. It is finite on compact sets and $E\ge0$. In the convention $S_z=e^{izP_z}$, rotation in the two normal directions gives

$$
    \int e^{-tE+izp}\,\mathrm d\rho(E,p)
    =\mathcal W(\bar C\cup S_z\tau_t C)
    =f\big(\sqrt{t^2+z^2}\big).
$$

Indeed one can take $a=t/2$ in the spectral integral. The rotation fixes $C$ pointwise.

For this measure the cone bound follows directly. At $z=0$ the Laplace representation makes $f$ holomorphic in the right half-plane. Hence $f(\sqrt{t^2+z^2})$ is holomorphic for $|z|<t$. Every even $p$-moment with weight $e^{-tE}$ is finite. To see this for order $2l$, integrate $((2-2\cos(up))/u^2)^l$ against this weight. The result is a centred difference of order $2l$ divided by $u^{2l}$, up to sign, and stays bounded as $u\to0$. Fatou's lemma gives finiteness, so differentiation at zero gives the moments. Summing the even Taylor terms by monotone convergence yields, for $0<s<1$,

$$
    \int e^{-tE}\cosh(stp)\,\mathrm d\rho
      =f(t\sqrt{1-s^2})\;.
$$

The right side is bounded as $t\to\infty$ since $f$ is decreasing. Positive mass where $E<s|p|$ would force divergence. Letting $s\uparrow1$ gives $E\ge|p|$ almost everywhere. Differentiating twice in $z$ at zero now gives

$$
     -\frac{f'(t)}{t}=\int p^2 e^{-tE}\,\mathrm d\rho
          \le\int E^2 e^{-tE}\,\mathrm d\rho=f''(t)\;.
$$

Thus $tf'(t)$ is increasing. For $0<t<s$ this gives

$$
     f(t)\ge f(s)+s(-f'(s))\log(s/t)\;.
$$

Unless $\rho$ is supported at the origin, $f'(s)<0$ for every $s>0$. Otherwise $f$ is constant. Since $f(2a)=\|v_a\|^2$, this proves the equivalence of 1–3 and the logarithmic bound. Clearly 4 implies 1.

### From the vacuum to arbitrary states

Suppose $f$ is constant. Reflect instead in a plane of constant $z$. In the resulting Hilbert space all translates of $C$ along $e_z$ strictly on the positive side represent the same vector. Indeed the squared norm of the difference at distances $r,s$ is $f(2r)+f(2s)-2f(r+s)=0$. The same holds for $\bar C$.

Consider a correlation with one copy of $C$ at a time strictly between the times of two groups of insertions. As a function of the spatial displacement $z$ of this copy it is constant for all sufficiently large $z$, by the preceding vector identity with a fixed separating plane. It is real analytic for every real $z$. In fact, shift its time to zero and write the correlation as $b_{S_z C}(F,G)$ with the two groups represented on the positive side. Choose $\delta>0$ smaller than their time margins, so that $F=T(\delta)F_0$ and $G=T(\delta)G_0$. Then the correlation is

$$
    \langle T(\delta/2) S_{-z}F_0,\,
              B_{\delta/2}(C)T(\delta/2) S_{-z}G_0\rangle .
$$

Both vector functions are real analytic by $|P_z|\leq H$ and the middle operator is bounded. The identity theorem gives constancy for all $z$. An empty group is allowed.

For fixed $F\in\mathcal D$ and $n$ a power of two, expand

$$
    \langle F,(B_\epsilon(C)^*B_\epsilon(C))^n F\rangle .
$$

Between $\Theta F$ and $\tau_{4n\epsilon}F$ there are $2n$ alternating copies of $\bar C,C$ at times $(2j-1)\epsilon$. Move these copies one at a time to spatial coordinates $z_0+(2j-1)a$, $j=1,\ldots,2n$, with fixed $a>0$ and $z_0$ beyond the support of $F$. All time gaps remain positive. At fixed $n$ take $\epsilon\downarrow0$. The resulting list is disjoint, so continuity gives its correlation. In the Hilbert space with $z$ as time, each term of the exterior product $\Theta F\cup F$ is now on one side of $z_0$. On the other side there are $2n$ consecutive intervals of width $2a$ with one loop in the middle of each. By the positive-interval bound the modulus is at most $K_F M_a^{2n}$, where $K_F$ is independent of $n$ and $M_a$ is the norm of the insertion for $C$ in that direction. Its adjoint has the same norm.

Apply the power inequality from the preceding section before taking $\epsilon\downarrow0$. This yields

$$
    \limsup_{\epsilon\downarrow0}\|B_\epsilon(C)F\|^2
    \leq \|F\|^{2-2/n}K_F^{1/n}M_a^2.
$$

Now let $n\to\infty$. On $\mathcal D$ the matrix elements of $B_\epsilon(C)$ converge to $b_C$ by disjoint continuity. The bound gives 4, with operator norm at most $M_a$. The extension also represents the form on $\mathcal D_{\rm an}$ since $T(a)\mathcal D$ is dense in $\operatorname{ran}T(a)$ for the range norm.

## Small squares

The nontriviality estimate is [Theorem 1.4](INFINITE_VOLUME.tex#L148), proved in [Section 8](INFINITE_VOLUME.tex#L914). Here $f_q$ takes the physical separation as its argument, so $f_q(sa)$ below is $f_q(s)$ in the manuscript.

**Proposition.** On the hypotheses of Theorem 7.1 the time-zero bound fails already for the vacuum and a sufficiently small elementary square.

Write $a=uL^{-q}$, let $C_q$ be the boundary of a spatial square of side $a$ at level $q$ and fix a nontrivial irreducible character. Write $f_q$ for the corresponding function above, $d=\dim G$, $\nu=2c\log L$ with the Paper's one-loop coefficient $c$, and $\kappa=C_2(\pi)/d$. We shall prove that the following quantity has a strictly positive limit

$$
   (\nu q)^2\big(f_q(2a)-2f_q(3a)+f_q(4a)\big)\;.
$$

The proof first compares two expansions of the same bare expectation on a short torus. It then estimates an average of translated pairs of squares in each cell of a reflected array. The number of cells is chosen to absorb the pressure difference. All scales are fixed before taking the cutoff limit.

The references are to the [Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex), [Core](../Continuum%20Limit%20Drafts/BALABAN_CORE.tex) and [the infinite-volume draft](INFINITE_VOLUME.tex), in particular the proof of the pressure comparison in Section U.7. The order of limits is cutoff, volume, then $q$. The small tori below are used only in inequalities at finite cutoff.

### The free fluxes

Use the side of the square as unit. Let $Q$ be its filled unit square, $\widehat{\mathbf 1_Q}$ the two-dimensional Fourier transform with phase $-ip\cdot x$, and $p_\parallel$ the projection of $p\in\mathbb R^3$ onto its plane. Put

$$
    k(s)=\int_{\mathbb R^3}
      |\widehat{\mathbf 1_Q}(p_\parallel)|^2
      \frac{|p_\parallel|^2}{2|p|}e^{-s|p|}
      \,\frac{\mathrm dp}{(2\pi)^3}\;,\qquad s>0\;.
$$

Here and below the flat Hessian is that of the minimum action, with the inner product of the Paper. At any commuting reference use the Gaussian of its inverse on the complement of the gauge and zero modes. In a frame with seams away from the squares the covariance of the linearised fluxes of two squares at normal separation $s$ tends to $k(s)I_d$ as the side in terminal bonds and the period in square units tend to infinity. The convergence is uniform in twists. The same assertion for two coplanar squares at positive distance uses the full four-dimensional multiplier $|p_\parallel|^2/|p|^2$ paired against their area measures.

Indeed [flux splitting](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5103) gives the free projection minus the constrained projection. The [estimate of the latter](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5140) applies to each separated pair. Its two local neighbourhoods can be chosen at a fixed fraction of their separation, and the two areas cost only a polynomial in the side. The difference of two translates there is estimated by the triangle inequality. For the free projection the lattice multiplier in [the flux kernel](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4715) has derivatives of order $l$ bounded by $C_l|p|^{-l}$ on the centred zone away from zero, uniformly in the mesh. On a smooth dyadic annulus of radius $R\ge1$, six summations by parts in a coordinate separating the two points by at least a fixed positive distance bound the kernel by $CR^{4-6}$. In detail the mesh in momentum is $2\pi/D$ for period $D$, the sixth differences cost $C(RD)^{-6}$, the phase divisor costs $O(D^6)$ and the normalised count is $O(R^4)$. Use a periodic cutoff for the outermost part of the zone. The contribution of $|p|\le r$ is $O((r+D^{-1})^4)$, including any convention of modulus at most one at zero. On a fixed intermediate annulus the sums converge by ordinary quadrature, including the two area sums. This proves the asserted limit, also in the successive limits of vanishing mesh and then increasing $D$. Integrating the time momentum gives the displayed formula.

For centred jointly Gaussian colour vectors $Z_i$ with cross covariance $k(|i-j|)I_d$ at the four times $i=-2,-1,1,2$, and identical marginal laws, put $Y_i=-\kappa|Z_i|^2/2$. Wick's formula gives

$$
    \mathbb E\left[(Y_{-1}-Y_{-2})(Y_1-Y_2)\right]
    =\frac{d\kappa^2}{2}\big(k(2)^2-2k(3)^2+k(4)^2\big)=:m>0\;.
$$

Indeed $k^2$ is the Laplace transform of a positive measure with mass at positive energies, so the second difference integrates $e^{-2E}(1-e^{-E})^2$. Only cross covariances at distinct times enter. The same calculation applies with a common, possibly growing, marginal covariance and errors $o(1)$ in the cross covariances.

### Keeping the bare coupling fixed

The auxiliary calculation uses larger logarithmic exponents. To check its running coupling we compare an observable in which every divisor cancels. Write $j=K-\ell$, $x=g_\ell^{-2}$ and $h=\log j$. At a reached order with $j,\ell\to\infty$ and $x\asymp j$ choose a power $A$ of $L$ comparable to $h^2$ and at least $L^3M_{\rm W} R_{\ell-1}$ for both constructions. Take period $DA$ in terminal units, $D=2L^p$ fixed and sufficiently large. All the following squares have integral side in units of $A$.

The prefix argument of [U.7](INFINITE_VOLUME.tex#L6980) applies here also if the stop is earlier than the prescribed one. On grid $i\le\ell$ the side unit is $L^{\ell-i}A\ge L^3M_{\rm W}R_i$ and the period is $D$ times this number. All grid sides then divide their periods and the quarter-period inequality and lifting margins in [U.7](INFINITE_VOLUME.tex#L7078) hold on this torus and every larger cover. The change in the stop leaves all earlier depths, coefficients and grid choices of each construction unchanged. The [translation period](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4957) divides $A$. The estimates of the step sums use this lower bound and $A=O(h^2)$. For the couplings one uses $g_i^{-2}\asymp j+\ell-i$ and $\log\hat g_\ell^{-2}=h+O(1)$. Thus in the proofs for small coupling the upper bound for the couplings through the stop is $Cj^{-1/2}$, the terminal coupling is comparable to it, $N=DA=O_D(h^2)$ and the action cutoff $T_{\rm ng}=O_D(h^9)$. In particular the [large-field error](INFINITE_VOLUME.tex#L7198) is smaller than every power of $j^{-1}$. Here one keeps the exponent $\iota_\ell$ in [the sum over patterns](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3761), before the final weakening to the target coupling. The same convention will apply to growing periods.

For the scalar exponent use the [bounds before summation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3438) in both constructions. The [operation amplitude](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L2992) is $\bar{\mathfrak e}(g_i)=\exp(-c_\star(\log g_i^{-2})^{p_\star}/16)$. For $b=\ell-i$ we have $g_i^{-2}\asymp j+b$ and $R_i\le C\log^2(j+b)$. Hence

$$
    \sum_{i\le\ell}(M_{\rm W}R_i)^2\bar{\mathfrak e}(g_i)
    \le C e^{-c_1 h^{p_\star}}\sum_{b\ge0}(j+b)^{-2}
    \le C e^{-c_1 h^{p_\star}}\;.
$$

Half the exponent absorbs $(j+b)^2\log^4(j+b)$ since $p_\star>9$. At step $i$ the length per square is $O(A L^b)$ and its corner isolation is at least $A L^b/2$. The [one-loop remainder](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3440) costs at most $C(M_{\rm W}R_i)^2\bar{\mathfrak e}(g_i)$ by $s e^{-cs}\le C$. The same bound per square holds for [the cross remainder](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3442) when different squares are separated by at least $A L^b$. The constant exponent is additive over steps, so these estimates apply directly to its successive increments.

Write $B_l$ for the **bare** expectation of a square of side $lA$ with the same character, and $c_l=(-1)^{l-1}\binom{5}{l-1}$ for $l=1,\ldots,6$. For either prefix we have

$$
    x\sum_{l=1}^6 c_l\log|B_l|=b+o_D(1)+o_{j,\ell\to\infty;D}(1)
$$

with the same $b\ne0$, where $o_D(1)$ tends to zero as $D\to\infty$.

The [normalisations](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L133) drop out since the perimeter and corner counts cancel. The divided expectations are $1+O(j^{-1}h^C)$ by [the stopping estimates](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4830), so expanding the logarithm loses $o(x^{-1})$. The proof of [cancellation of insertions](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4977) applies with the same corner neighbourhood for all six squares. Each side length is a multiple of the translation period and the local sum is affine in the side by [the counting formula](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5003). The error is $O(j^{-3/2}h^C)$.

Tile the square by $l^2$ unit squares, taking $A$ as unit. In the [second order expansion](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5033) the linear sum is now the sum of the logarithms of their holonomies transported to one corner. Indeed one may add the squares row by row, cancelling the common boundary at each addition. Changing connecting paths within this grid conjugates a logarithm of size $O(j^{-1/2}h^C)$ by a product of a bounded number of holonomies this close to one, so changes the quadratic term by $o(x^{-1})$. By translation invariance the coefficient of the ordered pair at displacement $v\in\mathbb Z^2$ is

$$
    w_v=\sum_{l=1}^6 c_l(l-|v_1|)_+(l-|v_2|)_+\;.
$$

It vanishes for $\|v\|_\infty\le1$ since the count is then a polynomial of degree at most two even at $l=1$. Also $\sum_v w_v=\sum_l c_l l^4=0$. Write $X_v$ for the transported logarithm at $v$, $X_0$ for the one at the origin and $\mathcal V$ for the small-action event of the Paper. With $\Xi=\sum_v w_vX_v$ the sum of logarithms is

$$
    -\frac{\kappa}{2}\langle\mathbf 1_{\mathcal V} X_0\cdot\Xi\rangle
          +o(x^{-1})\;.
$$

Apply the [integration by parts for the fluxes](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5503). Write $\Xi$ as a fixed sum of differences $X_v-X_{v'}$. All connecting paths have length $O(A)$ and all seams can be kept outside their box. On the constant subspace $\mathcal Z$ of [the near-flat decomposition](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5432), translation in either coordinate identifies the untransported logarithms. Thus [the formula on $\mathcal Z$](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5454) holds with the difference of the two adjoint transports along these paths. It has the same third order zero, since the untransported logarithm and its first derivative vanish at zero on $\mathcal Z$. In the [regularisation estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5238) the translation multiplier is bounded by

$$
     |e^{iA p\cdot v}-e^{iA p\cdot v'}|
        \le C A\sum_{i=1}^2|1-e^{ip_i}|\;.
$$

For the real part use also $|\cos(Ap\cdot v)-\cos(Ap\cdot v')|\le C A^2\sum_{i=1}^2|1-e^{ip_i}|^2$, by subtracting one from each cosine. Thus [the coercivity argument](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5244) bounds the real regularisation error by $C\lambda A^2(A+2)^2$ and the norm against a unit field by $C\sqrt\lambda A(A+2)$. In the latter estimate use $P_\lambda^2\le P_\lambda$ on the translated difference. The remaining path derivative bounds use only the length. Thus the two logarithmic errors after multiplication by $x$ are $O_D(h^{7r+1-p_\lambda/2}+h^{11r+1/2+p_\lambda-q_0})=o(1)$ with [the Paper's choice](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5257), $r=2$. The other errors contain a positive power of $j^{-1}$. By [the flat decomposition](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5232), the leading term in $x\langle\mathbf 1_{\mathcal V}X_0\cdot\Xi\rangle$ is the colour trace of the sum of the separated free covariances with weights $w_v$, up to $o(1)$. This uses the two-sided error estimates preceding the final lower bound in that proof. For each fixed $D$ the leading term can depend on the commuting reference. Uniformity as $D\to\infty$ follows from the free kernel estimate above, so averaging over these references does not affect $b$.

To evaluate this sum translate the second surface a normal distance $\delta$ before regrouping into squares, then send $\delta$ to zero. Only separated pairs have nonzero weight, so the limit is unchanged. By Stokes' formula the free pairing for a square of side $l$ with its translate is the pairing of the two oriented boundaries with kernel $1/(4\pi^2|x|^2)$. Perpendicular sides give zero. The four matching sides give

$$
   \frac{4}{4\pi^2}\left(
       \frac{2l}{\delta}\arctan\frac{l}{\delta}
       -\log(1+l^2/\delta^2)\right)\;.
$$

The opposite sides have a limit independent of $l$ by scaling. Consequently $b=(\kappa d/\pi^2)\sum_l c_l\log l\ne0$, since the fifth derivative of $\log l$ is strictly positive. This proves the claim.

Set $x_i=g_i^{-2}$. The original trajectory satisfies $x_{K-j}=\nu j+o(j)$ uniformly in $K\ge j$ as $j\to\infty$. Indeed, before replacing the couplings by their common upper bound, [the coefficient estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1091) bounds the error in decrement $i+1$ by $C(\hat g_i p_0(\hat g_i)+\hat g_{i+1}^{\kappa_0-4})$. Sum over the last $j$ steps and use the bounded error of the one-loop window.

For the auxiliary expansion take $r=2$, $p_1=220$, $p_0=240$, $q_0=q_1=2400$, allowed by [the parameter conditions](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5578). Keep $L$, the averaging map and the bare Wilson measure. Use a [tube](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L524) of length $K-J_0$, centre parameter $\nu J_0$, slopes $0.9\nu,1.1\nu$ and the one-loop window constant. Choose the fixed $J_0$ sufficiently large for the auxiliary smallness conditions. Use $uL^{-J_0}$ as the unit for this expansion, so its microscopic spacing is exactly $uL^{-K}$. Start from the original $x_0$, following the actual decrements as long as the history is in this tube. The interval bounds on decrements hold up to and including the first possible exit by [the coefficient estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1079) with error below $0.05\nu$ and the one-loop window. The starting point is in the tube for large $K$.

If exits occurred with $j=K-\ell\to\infty$ at the last reached order $\ell$, then $\ell\to\infty$ since the initial margins grow linearly in $K$ and the decrements are bounded. At that order the two inverse couplings are comparable to $j$. Use the same six bare expectations for both prefixes, first at fixed $D$, then let $D\to\infty$. Since $b\ne0$, the ratio of the inverse couplings tends to one. Hence the auxiliary value is $\nu j+o(j)$, a distance of order $j$ from either endpoint. The next bounded decrement cannot give an exit. This proves that all sufficiently fine physical stops are reached. The same comparison at any such stop gives $x=\nu j+o(j)$ as $j,\ell\to\infty$.

For a unit square at level $q$, take a common order $\ell=K-j$ with $A=L^{j-q}\asymp(\log q)^2$ large enough for both prefixes. On the short torus of side $DA$ both expectations divided by their respective factors through this order tend to one. The same argument at the original stopping order applies to that very torus, taking $D$ large and $j$ at least the original stopping index. The ratio between the auxiliary divisor and the original level-$q$ divisor therefore tends to one. This is a ratio of numbers independent of the torus and position. The comparison holds for every signed permutation and conjugate character separately, by applying the same short-torus estimate to the corresponding square.

### The reflected product

From now on use the auxiliary prefix, $h=\log q$, $t=x^{-1/2}$ and $A$ as above. Let $B$ be a power of $L$ comparable to $h^{80}$ and take $n=(2L^k)^4$ maximal below $\epsilon_0 h$ with $\epsilon_0>0$ a sufficiently small fixed number. The reflected cube of period $P=n^{1/4}Ba$ has $n$ cells of side $Ba$ and $N=n^{1/4}BA\le h^{83}$ terminal sites per side for large $q$. In each cell choose $J\asymp B^4$ translates, on the level-$q$ grid, of the four squares at relative times $-2,-1,1,2$ in units of $a$. For example use centres of the time pattern and lower spatial corners on a grid of step $12a$, at least $6a$ from the boundary. Thus the filled squares have mutually disjoint unit neighbourhoods in terminal units.

Write $W_i$ for the Wilson loop insertion at relative time $i$ divided by its auxiliary divisor. In one cell take

$$
   G=1-\frac{x^2}{mJ}\sum_{\text{translates}}
          (\overline{W_{-1}}-\overline{W_{-2}})(W_1-W_2)\;.
$$

The bar conjugates the character and the divisor. Each monomial in the fully reflected product uses at most two loops per cell. When expressing a reflected cell in terms of the auxiliary divisors of its own loops, a single scalar $d_{\rm cell}$ multiplies its quadratic expression. Indeed all four positions have identical counts and corners. By the comparison just proved and [the symmetries of the original divisors](INFINITE_VOLUME.tex#L249), $d_{\rm cell}=1+o(1)$ uniformly over the finitely many orientations. The sum of absolute coefficients in terms of divided insertions is therefore at most $(1+8x^2/m)^n\le\exp(3\epsilon_0 h^2)$.

In this product we can replace every $W_i$ by its single-loop stopping bracket $S_i$ on the trivial label, with total error $O(e^{-c_1h^2})$ in expectation. Here are the uniform bounds justifying the replacement.

* The [large-field estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3767) costs $\exp(CN^4(1+h)-c_2h^{412})$ times the exponential of the remainder and insertion totals. For each square the [ordinary terms](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3487) cost at most $C\sum_{b\ge0} A L^b e^{-c_3 A L^b}\le C e^{-c_4 A}$. The operation terms cost $O(e^{-c_1 h^{412}})$ per square by the preceding sum. Thus the scalar remainder for any monomial is $O(n e^{-c_5h^2})$.
* By [the insertion total](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3775), with the supremum taken through order $\ell$, the single-loop bound is
  $$
      I_*(C)\le C A x^{-1}h^{4p_0+p_0-q_0}
                   +O(e^{-c_4h^2})\le x^{-1}h^{-1100}\;.
  $$
  This is where the auxiliary choice of $q_0$ matters. The cross total for a monomial is $O(n A e^{-c_5 A})$.
* In [the proof for a pair](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4880) retain the groups and clusters carried by one loop within distance $A/3$ of it. These families factor for any number of loops by [locality between ensembles](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4851). The omitted mass is bounded by the cross total, the wrapping total and $C e^{-c_6 A}$ times the total length and insertion bound, by the same network estimate rooted at a traversal. Applying [the absolute difference bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4894) to the monomial and to each single loop gives the stated error. All lengths together are $O(nA)$. The exponential rates are uniform for $n\le h$. Choose $3\epsilon_0$ below half the smallest rate in these bounds before summing the coefficients.

Denote the minimum action on the trivial label by $H_N$, reserving $H$ for the Hamiltonian. We may restrict to $xH_N\le h^{340}$. Indeed [the stopping argument](INFINITE_VOLUME.tex#L7200) discards at most $\exp(CN^4(1+h)-h^{340})$ in relative mass. The brackets are uniformly bounded there and outside this event on the label. Inside it the maximal terminal plaquette defect is $O(t h^{170})$ by [the action comparison](INFINITE_VOLUME.tex#L7189), so the last tests pass. On this set the nonconstant part of the remaining exponent is $o(1)$ uniformly. In [the proof in U.7](INFINITE_VOLUME.tex#L7217) replace $th^5$ by $th^{170}$. The second family and uncollected terms cost $O(N^4\sum_{b\ge0}(x+b'b)^{-(\kappa_0-6)/2})=o(1)$. Ages exceeding $C_0\log N$ in the first family cost $O(N^4 L^{-\beta' C_0\log N})=o(1)$ for large fixed $C_0$. For younger ages every grid size is polynomial in $h$, so the local Cauchy bound still costs $t$ times a polynomial in $h$, the subtractions cost $O((1+\log N)h^{340}/x)$ and the winding errors are exponentially small in $N$. We need only a bounded density ratio on this event.

### The four returns and the conditional Gaussian

Use [the tree coordinates of U.7](INFINITE_VOLUME.tex#L7262), with returns $B_\mu$ on the four axes and remaining coordinates $Y$. For any returns meeting the retained set choose a commuting reference $B^0$ as there. Then $|B-B^0|\le t^\alpha h^C$ for some fixed $\alpha>0$, and $\|Y\|\le t h^C$. The constants in polynomial bounds below may change. Let $K_Y$ be the Hessian on the $Y$ coordinates at the commuting reference. Its inverse is polynomially bounded in $N$ by the differentiated tree fillings. By [the analytic action bound](INFINITE_VOLUME.tex#L7354) the Hessian throughout any fixed polynomial enlargement of this ball differs from $K_Y$ in relative form by $O(t^\alpha h^C)$, decreasing $\alpha$ if needed.

At fixed returns there is an interior minimum $Y_*$ on such an enlarged ball. Indeed start at a retained point. The gradient there is $O(th^C)$ by nonnegativity and the second derivative bound, using Taylor's formula along the negative gradient. Strong convexity with inverse curvature at most polynomial in $h$ puts the minimum inside a ball of radius $th^{C'}$ for sufficiently large $C'$. Every fixed polynomial enlargement stays on the weak branch. Uniformly on the retained set, writing $y=t^{-1}(Y-Y_*)$, we obtain

$$
    x H_N(Y,B)=x H_N(Y_*,B)+\tfrac12 y^t K_Y y+o(1)\;.
$$

Indeed the relative Hessian error multiplies at most a polynomial in $h$. The Haar density has the same uniform comparison with its value at zero. Thus for absolute integrals we can use the centred Gaussian of covariance $K_Y^{-1}$ and extend its integral to all $y$. Relative to the unmarked mass, the prefactor including the return integral is bounded by $e^{Ch}$, retaining also the factor $e^{-xH_N(Y_*,B)}$ inside that integral. To check this, [the determinant estimate](INFINITE_VOLUME.tex#L7344) is uniform in the twists and costs $O(\log N)$ beyond its volume term. For the denominator [the lower bound](INFINITE_VOLUME.tex#L7377) uses returns within $t^{1/2}N^{-C'}$ of identity and the ball of squared Gaussian radius $6dN^4<h^{340}$. It loses only $t^{2d}N^{-4C'd}$ against the same volume term. Hence returns with $xH_N(Y_*,B)>h^3$ contribute at most $\exp(Ch-h^3+O(nh))$ to the product.

For any one square $i$ let $X_i$ be the Hermitian logarithm of the holonomy of the minimiser at its terminal base point, with $\exp(iX_i)$ that holonomy. For the other returns write

$$
    t^{-1}X_i(Y,B)=\mu_i+Z_i(y)+O(t^\alpha h^C),\qquad
    \mu_i=t^{-1}X_i(Y_*,B),\qquad
    Z_i(y)=\partial_Y X_i(0,B^0)y\;.
$$

This follows from [the moved minimiser](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5273). In a ball of radius $c/A$ about the flat field the products along $O(A)$ units of length stay near identity, since each fine bond moves by at most a constant times the fine mesh times the perturbation and only the endpoint gauge survives. Cauchy estimates give polynomial first and second derivatives, also in the returns. The filling bound gives $|X_i|\le Ct A^2 h^{170}$ on the retained set. Since the trace of the linear term vanishes, the single-loop estimate above gives there

$$
    x(S_i-1)=-\tfrac{\kappa}{2}|\mu_i+Z_i|^2+O(h^{-1000})\;.
$$

Conjugation gives the same real quadratic term. The error in replacing $G$ with the corresponding polynomial in a cell is $O(h^{-600})$, since $x|S_i-1|\le C h^{348}$.

### Averaging in one cell

For the $4J$ squares in a cell let $\Sigma$ be the covariance of the linear fluxes in the full flat Gaussian used above, and $\Sigma_Y$ their covariance at fixed returns. We need the following three bounds, in which $i$ runs over these squares.

$$
   \max_i|\mu_i|\le Ch^6,\qquad
   \sum_i|\mu_i|^2\le Ch^{12}J^{4/5},\qquad
   \|\Sigma\|\le Ch^8 J^{4/5}\;.
$$

Here is a local consequence of [Core, The Minimal Orbit, parts (iii) and (iv)](../Continuum%20Limit%20Drafts/BALABAN_CORE.tex#L5626). For a minimiser of action at most $\lambda^2$ with $\lambda$ small, let $\eta$ be the fine mesh in terminal units. The function

$$
     M(p)=\frac{|U(\partial p)-1|}{\lambda\eta^2}
$$

is bounded and locally Hölder continuous with exponent $1/2$ and a uniform constant on parallel plaquettes. Indeed the terminal defect is at most $C\lambda$ by the action comparison. Use this regularity constant on fixed cubes slightly larger than the minimal size in Core. There is only one layer and both size conditions hold for small $\lambda$. In the local gauge the potential and its first differences are $O(\lambda)$, the latter with the same Hölder bound. In the plaquette product the linear part divided by $\eta^2$ is the discrete curl. The remainder is a sum of products of two potential values times bounded smooth functions of the four scaled edge values, by Taylor's formula. This proves the assertion for the norm in any gauge. Also $\eta^4\sum_p M(p)^2\le C$ by the Wilson action.

Let $b_i$ be the maximum of $M$ on the filled square. On a ball of radius $c b_i^2$ about a maximiser the same component is at least $b_i/2$. The weighted volume of the grid ball is at least $c' b_i^8$, even when it contains only the centre. These balls are disjoint. Thus $\sum_i b_i^{10}\le C$ and $\sum_i b_i^2\le CJ^{4/5}$. Filling the boundary with its plaquettes gives $|X_i|\le C\lambda A^2 b_i$. Take $\lambda=t h^{3/2}$ at the conditional minimum. This gives the first two bounds.

For the third bound perturb the flat terminal field along any vector of unit Hessian norm, on the quotient by the kernel. At real parameter $s$ the action is $s^2/2+o(s^2)$. Apply the same bound with $\lambda=|s|$ and pass to the derivative at zero. The squared norm of the map from the Hessian space to the list of fluxes is at most $C A^4 J^{4/5}$. Its product with its adjoint is $\Sigma$, and the diagonal blocks have norm at most $C A^4$.

In the Hessian space the $Y$ directions form a subspace of codimension at most $4d$. Indeed tree gauge removes $d(N^4-1)$ independent pinned gauge directions in the kernel, and the $3d(N^4-1)$ remaining $Y$ directions are independent modulo the kernel by the tree fillings. The flux derivatives vanish on the kernel by [the flat formula](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5098). Restricting the Gaussian inserts the orthogonal projection onto this subspace between the flux map and its adjoint. Consequently

$$
     0\le\Sigma-\Sigma_Y,\qquad
     \operatorname{Tr}(\Sigma-\Sigma_Y)\le4d\|\Sigma\|\;.
$$

Let $\mathcal P$ be the cell polynomial obtained by replacing $x(S_i-1)$ by $-\kappa|\mu_i+Z_i|^2/2$ in the reflected test, including $d_{\rm cell}$. In the full centred Gaussian its expectation with $\mu=0$ is $o(1)$ by the calculation of $m$ and $d_{\rm cell}=1+o(1)$. Flat translations preserve the marginal trace of the covariance, including across a seam by conjugation. Each four-square pattern lies in a box on which the flat frame can be chosen without seams. By the Gaussian fourth moment formula, changing to $\Sigma_Y$ at zero mean changes the expectation by at most $Ch^8\operatorname{Tr}(\Sigma-\Sigma_Y)/J$. Indeed each changed entry is bounded by the sum of the corresponding two diagonal losses, and each remaining covariance by $Ch^8$. Introducing the means costs at most $Ch^{12}\sum_i|\mu_i|^2/J$, since odd centred moments vanish. The two errors are $O(h^{24}J^{-1/5})$ altogether.

For the variance, the expected squared norm of the gradient in the flux variables is at most $Ch^{36}/J$. Each entry is a cubic divided by $J$, with sixth moments bounded by $Ch^{36}$ for the individual fluxes. The Gaussian Poincaré inequality gives

$$
     \operatorname{Var}\mathcal P\le Ch^{44}J^{-1/5}\le Ch^{-20}\;.
$$

The degree is at most four, so $\|\mathcal P-\mathbb E\mathcal P\|_{L^n}\le C n^2\sqrt{\operatorname{Var}\mathcal P}$. For instance expand in Wick polynomials of degrees one to four in standard normal variables. In the even moment each pairing contracts tensors from distinct factors, costing at most the product of their Hilbert norms by repeated Cauchy–Schwarz. There are at most $(4n)^{2n}$ pairings and each coefficient tensor has norm at most the $L^2$ norm by orthogonality. This proves the bound after summing the four degrees.

### Passage to infinite volume

Thus $\|\mathcal P\|_{L^n}=o(1)$ uniformly over the retained returns and all cells. Apply Hölder with exponent $n$ to the $n$ factors in the same conditional Gaussian, using $|\mathcal P|+Ch^{-600}$ on the retained set. By the preceding estimates the modulus of the fully reflected expectation is bounded by

$$
     e^{Ch}\,o(1)^n+O(e^{-c_1h^2})\;.
$$

The $n$th root tends to zero since $h/n$ is bounded.

For the pressure cost in [equation (7.7)](INFINITE_VOLUME.tex#L765), the proof of [U.7](INFINITE_VOLUME.tex#L7393) with ratio $L$ gives for $S=2uL^{p-j'}$ with fixed large $p$ and $j'\ge0$

$$
    \limsup_{K\to\infty} S^4\big(p_K(S)-p_K(LS)\big)
       \le C(1+\log(2+j'))\;.
$$

Indeed the extensive terms cancel and the remaining logarithm is $O(1+\log(2+j'))$ by the coupling window. For $S=P$ we have $j'=q-O(\log h)$. Telescope up to $2uL^p$, weighting successive bounds by $L^{-4i}$, and use [the bounded pressure spread](INFINITE_VOLUME.tex#L3486) thereafter. This gives $P^4(p_K(P)-p_K(T_s))\le Ch$ in the cutoff limit uniformly for large $s$. The exponent for one cell is at most $Ch/n$.

Writing $s_k$ for the volume subsequence, (7.7) now gives

$$
    \lim_{q\to\infty}\limsup_{k\to\infty}\limsup_{K\to\infty}
        |\mathbb E^{(s_k)}_K G|=0\;.
$$

At finite cutoff each summand has the same expectation by translation invariance. In fact, let $r_K$ be the original divisor divided by the auxiliary one and let $f_{q,K,s}$ be the pair expectation with the original divisors on the cube of side $T_s$. Then

$$
    1-\mathbb E^{(s)}_K G
    =\frac{x^2|r_K|^2}{m}
     \big(f_{q,K,s}(2a)-2f_{q,K,s}(3a)+f_{q,K,s}(4a)\big)\;.
$$

Both $r_K$ and $x/(\nu q)$ tend to one in the successive limits, giving

$$
    \lim_{q\to\infty}(\nu q)^2
      \big(f_q(2a)-2f_q(3a)+f_q(4a)\big)
      =m>0\;.
$$

No limit of the auxiliary running coupling at fixed $q$ is required. Indeed the bounds hold for all sufficiently large cutoffs at each $q$ with errors tending to zero with $q$, and it is the original normalised correlation that has the prescribed iterated limit.

For each sufficiently large $q$, fix this square once and for all. Convexity and monotonicity give

$$
    -2a f_q'(2a)\ge2\big(f_q(2a)-f_q(3a)\big)
                  \ge \frac{m}{(\nu q)^2}\;.
$$

Thus for $0<\epsilon<a$ the planar bound gives

$$
     \|[\tau_\epsilon C_q]\|^2=f_q(2\epsilon)
       \ge f_q(2a)+\frac{m}{(\nu q)^2}\log(a/\epsilon)\;.
$$

The time-zero estimate therefore fails on the vacuum for every sufficiently fine elementary square with this character. The Hamiltonian acts nontrivially, since a positive second difference requires positive spectral mass away from zero energy. The conclusion concerns sharp insertions. The positive-interval operators and the forms above still exist.
