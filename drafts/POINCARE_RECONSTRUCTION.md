# Poincaré symmetry of the Wilson loop Hilbert space

[Section 9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1108) of the manuscript gives the reconstruction, the [planar criterion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1224) and the [divergence estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1265). The [Haag–Kastler theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L168) is [proved at the end of Section 9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1503). The proof of [locality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1343) runs from [time smearing](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1290) through the [two reflections](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1355) and [continuation in rapidity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1395) to [commutation for double cones](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1466).

The new arguments below give two conclusions for the limits of the manuscript.

* [Lower bounds from rectangles](#lower-bounds-from-rectangles) rule out general distributional boundary values. For a fixed square the logarithm of its reflected expectation grows at least as $c/(t\log(1/t))$ along a sequence of separations $t\downarrow0$.
* [Time smearing](#time-smearing-and-locality) with compactly supported Gevrey test functions and the [two-cut argument](#commutation-of-the-bounded-observables) give a nontrivial Poincaré covariant local net of von Neumann algebras on the same space. Its generators are the graph entries of the closed smeared loop operators.

Fix an extension $\mathcal W$ from [Theorem 7.1](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L566). The argument uses continuity on disjoint placements, Euclidean invariance, reflection positivity and the bound on two separated copies below. It applies to each of the simultaneous subsequential limits in the theorem.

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

To control growth, choose $b=uL^a$ so large that all terms of $F$ fit strictly inside the first cell after a common spatial translation. In the [one-row bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L349) use the cells $2n$ and $-2n-1$ in the time direction on a sufficiently large cube. Their product is the translate by $2nb$ and its reflected conjugate. Use the finite-cutoff insertions of [the representation of $\mathcal W$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L894), with exact reflected choices. The bound is the square of the root of the fully reflected expectation. Shorten this root to a fixed cube as in [Section 7.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L771). The pressure cost is bounded and the fixed array is a finite sum of disjoint products. Take the cutoff and volume limits for each $n$. The resulting bound $\sup_n f(2nb)<\infty$ is independent of the separation.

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

For the Euclidean time generator $P_0$, Theorem 7.5 identifies $e^{-t\mathcal L_{P_0}}$ with $T(t)$ on smeared vectors. Indeed the test function changes to $\phi(g\exp(tP_0))$, translating the list forward by $t$. The flow required for this sign stays in $M_j$ for all $t\geq0$. The generators agree by essential self-adjointness on the vectors obtained from test functions. Thus the continued time group is $e^{itH}$ in this convention. The joint spectrum of translations is Lorentz invariant and has nonnegative energy, so it lies in the closed forward cone. The empty-list component is constant under every local flow, hence $\Omega$ is invariant. This proves the proposition.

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

On a cube of period $T$ large enough for this product, use the lattice insertions of [equation (7.14)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L894). Fill the rest of the time circle with empty intervals of width $s$. For an interval of width $w$ carrying $P$, write $G_w(P)$ for its transfer kernel. Trace Hölder with exponents $T/w$ bounds the absolute normalised correlation by the product of

$$
    R_{T,w}(P)=Z_K(T)^{-w/T}\|G_w(P)\|_{T/w}\;.
$$

Indeed the reciprocal exponents sum to one. Each exponent is even, so this factor is the $(T/w)$th root of the expectation of alternating copies of $P$ and its reflected conjugate. Empty intervals contribute one.

For each $P$ separately, choose spatial widths $d=uL^j$ containing it with a margin after a spatial translation. Replication in the three spatial directions bounds $R_{T,w}(P)$ by the root of the fully reflected expectation with cell volume $wd^3$. Decrease the four even counts to those of a fixed large cube of side $T_0$ divisible by $2w$ and $2d$. By [the argument of (7.7)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L770) the cost is at most $\exp(wd^3(p_K(T_0)-p_K(T)))$. The pressure spread is bounded in the cutoff limit uniformly in $T$ by [Section M.4.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3709). The fixed array consists of disjoint copies and has bounded expectation by Section 7.1. The choices for $B$ are independent of $F$ and $n$.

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

The time-zero algebra used by [Schlingemann, Sections 2–3](https://arxiv.org/pdf/hep-th/9802035#page=13) and the [Osterwalder–Schrader linear growth condition](https://arxiv.org/pdf/2104.02090#page=79) are not assumptions here. The final argument uses bounded operators on half of the lattice boundary before passage to the limit.

For a positive-time list $F$, the limit of $\langle [F],e^{-tH}[F]\rangle$ at infinity is $\|P_{\ker H}[F]\|^2$. The forward cone identifies $\ker H$ with the translation-invariant subspace. Factorisation for all such pairs is equivalent to $\ker H=\mathbb C\Omega$, which is [open in the draft](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L918).

## A criterion for planar loops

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

The nontriviality estimate is [Theorem 1.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L148), proved in [Section 8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L920). Here $f_q$ takes the physical separation as its argument, so $f_q(sa)$ below is $f_q(s)$ in the manuscript.

**Proposition.** On the hypotheses of Theorem 7.1 the time-zero bound fails already for the vacuum and a sufficiently small elementary square.

Write $a=uL^{-q}$, let $C_q$ be the boundary of a spatial square of side $a$ at level $q$ and fix a nontrivial irreducible character. Write $f_q$ for the corresponding function above, $d=\dim G$, $\nu=2c\log L$ with the Paper's one-loop coefficient $c$, and $\kappa=C_2(\pi)/d$. We shall prove that the following quantity has a strictly positive limit

$$
   (\nu q)^2\big(f_q(2a)-2f_q(3a)+f_q(4a)\big)\;.
$$

The proof first compares two expansions of the same bare expectation on a short torus. It then estimates an average of translated pairs of squares in each cell of a reflected array. The number of cells is chosen to absorb the pressure difference. All scales are fixed before taking the cutoff limit.

The references are to the [Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex), [Core](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex) and [the infinite-volume draft](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex), in particular the proof of the pressure comparison in Section U.7. The order of limits is cutoff, volume, then $q$. The small tori below are used only in inequalities at finite cutoff.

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

The prefix argument of [U.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7203) applies here also if the stop is earlier than the prescribed one. On grid $i\le\ell$ the side unit is $L^{\ell-i}A\ge L^3M_{\rm W}R_i$ and the period is $D$ times this number. All grid sides then divide their periods and the quarter-period inequality and lifting margins in [U.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7301) hold on this torus and every larger cover. The change in the stop leaves all earlier depths, coefficients and grid choices of each construction unchanged. The [translation period](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4957) divides $A$. The estimates of the step sums use this lower bound and $A=O(h^2)$. For the couplings one uses $g_i^{-2}\asymp j+\ell-i$ and $\log\hat g_\ell^{-2}=h+O(1)$. Thus in the proofs for small coupling the upper bound for the couplings through the stop is $Cj^{-1/2}$, the terminal coupling is comparable to it, $N=DA=O_D(h^2)$ and the action cutoff $T_{\rm ng}=O_D(h^9)$. In particular the [large-field error](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7421) is smaller than every power of $j^{-1}$. Here one keeps the exponent $\iota_\ell$ in [the sum over patterns](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3761), before the final weakening to the target coupling. The same convention will apply to growing periods.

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

The bar conjugates the character and the divisor. Each monomial in the fully reflected product uses at most two loops per cell. When expressing a reflected cell in terms of the auxiliary divisors of its own loops, a single scalar $d_{\rm cell}$ multiplies its quadratic expression. Indeed all four positions have identical counts and corners. By the comparison just proved and [the symmetries of the original divisors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L255), $d_{\rm cell}=1+o(1)$ uniformly over the finitely many orientations. The sum of absolute coefficients in terms of divided insertions is therefore at most $(1+8x^2/m)^n\le\exp(3\epsilon_0 h^2)$.

In this product we can replace every $W_i$ by its single-loop stopping bracket $S_i$ on the trivial label, with total error $O(e^{-c_1h^2})$ in expectation. Here are the uniform bounds justifying the replacement.

* The [large-field estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3767) costs $\exp(CN^4(1+h)-c_2h^{412})$ times the exponential of the remainder and insertion totals. For each square the [ordinary terms](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3487) cost at most $C\sum_{b\ge0} A L^b e^{-c_3 A L^b}\le C e^{-c_4 A}$. The operation terms cost $O(e^{-c_1 h^{412}})$ per square by the preceding sum. Thus the scalar remainder for any monomial is $O(n e^{-c_5h^2})$.
* By [the insertion total](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3775), with the supremum taken through order $\ell$, the single-loop bound is
  $$
      I_*(C)\le C A x^{-1}h^{4p_0+p_0-q_0}
                   +O(e^{-c_4h^2})\le x^{-1}h^{-1100}\;.
  $$
  This is where the auxiliary choice of $q_0$ matters. The cross total for a monomial is $O(n A e^{-c_5 A})$.
* In [the proof for a pair](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4880) retain the groups and clusters carried by one loop within distance $A/3$ of it. These families factor for any number of loops by [locality between ensembles](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4851). The omitted mass is bounded by the cross total, the wrapping total and $C e^{-c_6 A}$ times the total length and insertion bound, by the same network estimate rooted at a traversal. Applying [the absolute difference bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4894) to the monomial and to each single loop gives the stated error. All lengths together are $O(nA)$. The exponential rates are uniform for $n\le h$. Choose $3\epsilon_0$ below half the smallest rate in these bounds before summing the coefficients.

Denote the minimum action on the trivial label by $H_N$, reserving $H$ for the Hamiltonian. We may restrict to $xH_N\le h^{340}$. Indeed [the stopping argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7423) discards at most $\exp(CN^4(1+h)-h^{340})$ in relative mass. The brackets are uniformly bounded there and outside this event on the label. Inside it the maximal terminal plaquette defect is $O(t h^{170})$ by [the action comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7412), so the last tests pass. On this set the nonconstant part of the remaining exponent is $o(1)$ uniformly. In [the proof in U.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7440) replace $th^5$ by $th^{170}$. The second family and uncollected terms cost $O(N^4\sum_{b\ge0}(x+b'b)^{-(\kappa_0-6)/2})=o(1)$. Ages exceeding $C_0\log N$ in the first family cost $O(N^4 L^{-\beta' C_0\log N})=o(1)$ for large fixed $C_0$. For younger ages every grid size is polynomial in $h$, so the local Cauchy bound still costs $t$ times a polynomial in $h$, the subtractions cost $O((1+\log N)h^{340}/x)$ and the winding errors are exponentially small in $N$. We need only a bounded density ratio on this event.

### The four returns and the conditional Gaussian

Use [the tree coordinates of U.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7485), with returns $B_\mu$ on the four axes and remaining coordinates $Y$. For any returns meeting the retained set choose a commuting reference $B^0$ as there. Then $|B-B^0|\le t^\alpha h^C$ for some fixed $\alpha>0$, and $\|Y\|\le t h^C$. The constants in polynomial bounds below may change. Let $K_Y$ be the Hessian on the $Y$ coordinates at the commuting reference. Its inverse is polynomially bounded in $N$ by the differentiated tree fillings. By [the analytic action bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7577) the Hessian throughout any fixed polynomial enlargement of this ball differs from $K_Y$ in relative form by $O(t^\alpha h^C)$, decreasing $\alpha$ if needed.

At fixed returns there is an interior minimum $Y_*$ on such an enlarged ball. Indeed start at a retained point. The gradient there is $O(th^C)$ by nonnegativity and the second derivative bound, using Taylor's formula along the negative gradient. Strong convexity with inverse curvature at most polynomial in $h$ puts the minimum inside a ball of radius $th^{C'}$ for sufficiently large $C'$. Every fixed polynomial enlargement stays on the weak branch. Uniformly on the retained set, writing $y=t^{-1}(Y-Y_*)$, we obtain

$$
    x H_N(Y,B)=x H_N(Y_*,B)+\tfrac12 y^t K_Y y+o(1)\;.
$$

Indeed the relative Hessian error multiplies at most a polynomial in $h$. The Haar density has the same uniform comparison with its value at zero. Thus for absolute integrals we can use the centred Gaussian of covariance $K_Y^{-1}$ and extend its integral to all $y$. Relative to the unmarked mass, the prefactor including the return integral is bounded by $e^{Ch}$, retaining also the factor $e^{-xH_N(Y_*,B)}$ inside that integral. To check this, [the determinant estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7567) is uniform in the twists and costs $O(\log N)$ beyond its volume term. For the denominator [the lower bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7600) uses returns within $t^{1/2}N^{-C'}$ of identity and the ball of squared Gaussian radius $6dN^4<h^{340}$. It loses only $t^{2d}N^{-4C'd}$ against the same volume term. Hence returns with $xH_N(Y_*,B)>h^3$ contribute at most $\exp(Ch-h^3+O(nh))$ to the product.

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

Here is a local consequence of [Core, The Minimal Orbit, parts (iii) and (iv)](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L5626). For a minimiser of action at most $\lambda^2$ with $\lambda$ small, let $\eta$ be the fine mesh in terminal units. The function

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

Let $\mathcal P$ be the cell polynomial obtained by replacing $x(S_i-1)$ by $-\kappa|\mu_i+Z_i|^2/2$ in the reflected test function, including $d_{\rm cell}$. In the full centred Gaussian its expectation with $\mu=0$ is $o(1)$ by the calculation of $m$ and $d_{\rm cell}=1+o(1)$. Flat translations preserve the marginal trace of the covariance, including across a seam by conjugation. Each four-square pattern lies in a box on which the flat frame can be chosen without seams. By the Gaussian fourth moment formula, changing to $\Sigma_Y$ at zero mean changes the expectation by at most $Ch^8\operatorname{Tr}(\Sigma-\Sigma_Y)/J$. Indeed each changed entry is bounded by the sum of the corresponding two diagonal losses, and each remaining covariance by $Ch^8$. Introducing the means costs at most $Ch^{12}\sum_i|\mu_i|^2/J$, since odd centred moments vanish. The two errors are $O(h^{24}J^{-1/5})$ altogether.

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

For the pressure cost in [equation (7.7)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L771), the proof of [U.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7616) with ratio $L$ gives for $S=2uL^{p-j'}$ with fixed large $p$ and $j'\ge0$

$$
    \limsup_{K\to\infty} S^4\big(p_K(S)-p_K(LS)\big)
       \le C(1+\log(2+j'))\;.
$$

Indeed the extensive terms cancel and the remaining logarithm is $O(1+\log(2+j'))$ by the coupling window. For $S=P$ we have $j'=q-O(\log h)$. Telescope up to $2uL^p$, weighting successive bounds by $L^{-4i}$, and use [the bounded pressure spread](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3709) thereafter. This gives $P^4(p_K(P)-p_K(T_s))\le Ch$ in the cutoff limit uniformly for large $s$. The exponent for one cell is at most $Ch/n$.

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

## Time smearing and locality

Write $T(a)=e^{-aH}$ and $B_a(C)=A_{2a}(\tau_a C)$ as in [Section 9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1108). Measure lengths in units of $u$. In this section $C$ is a fixed spatial loop in any orientation. The estimates are uniform on its compact sets of placements.

### The dependence on the time width

For $0<a<1/2$ one has

$$
   \log(1+\|B_a(C)\|)\leq C_0 a^{-3}(1+|\log a|)\;.
$$

It suffices to treat $2a=L^{-j}$, since a larger width adds contractions at both ends. In [Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1155) take the spatial cell side $d$ and the final cube side $T_0$ fixed, both sufficiently large and compatible. The bound for the operator is the root of the fully reflected expectation on this cube, with exponent $1/N$, $N=T_0^4/(2ad^3)$, times a bounded pressure factor. In this argument each fixed width is taken through the cutoff and volume limits before changing $j$.

On that cube stop the straight auxiliary construction at $f=j+O(1)$ in the compatible residue, with mesh $h_f$ smaller than $a$ by a sufficiently large fixed factor. There are $V=O(a^{-4})$ sites and $m=O(N/a)$ interval slots. The reflected copies are separated by at least $2a$ in time or by a fixed spatial margin, so [the packing hypotheses](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3804) are uniform. The terminal strength satisfies $X\leq C(1+j)$ by [the increment bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3302) from a fixed compatible stop, where the strength is bounded. Use the same blocking ratio, projections and kernel choices up to both stops. The cover construction is independent of the number of repeated copies, by [Section M.5](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3806) and [Section U.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7763).

After removal of the common vacuum factor from [the terminal density](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3233) the absolute marked integral divided by the auxiliary divisors costs at most $\exp(C(V+m))$. Indeed the unmarked logarithm costs $CV$ by [the incidence estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3718) and the classical action is nonnegative. Drop the positive weights in [(A1)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2867), reproduced at the stop by [the marked induction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7763), and sum over slots. The sum of norms of all nonempty marked coefficients is at most $Cm$. Exponentiation costs at most $e^{Cm}$ in the sum norm since disjoint multiplication is contractive. Extracting the prescribed failures and slots only decreases this bound. In the unmarked integral restrict every link to a ball of radius $c(1+X)^{-1/2}$ about identity. Every plaquette satisfies the small-field bound and the action comparison gives cost $O(V)$ in the exponent. The Haar volume gives the reduced lower bound $\exp(-CV(1+\log(1+X)))$.

Finally [the short polygon comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L689) and (7.5) bound the ratio of the auxiliary divisor at a fixed sufficiently fine stop to the divisor in (7.14), separately for each copy. Only an upper bound is used. The factors are individual, so this comparison uses each loop alone. Each omitted level between that stop and $f$ costs a bounded logarithm per interval and adjacent pair by [the division estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3829). Summing their geometric counts gives $O(a^{-1})$ per loop. The logarithm of the resulting bound divided by $N$ is $O(a^{-3}(1+\log(1+j))+a^{-1})$, as required.

### Operators and boundary values

Fix $3/4<\alpha<\beta<1$ and use the common dense domain

$$
    \mathscr E_\alpha=\bigcap_{r>0}\operatorname{Dom} e^{r(1+H)^\alpha}\;.
$$

Use the norms for integer $r$. Finite energy vectors are dense in this topology by spectral truncation, and $U$ preserves it continuously by the forward cone. Write $P_j=\mathbf1_{[j,j+1)}(H)$, $j\geq0$. The form $b_C$ has bounded blocks

$$
    C_{jk}=P_j e^{aH}B_a(C)e^{aH}P_k\;,\qquad
    \|C_{jk}\|\leq C_1\exp(C_2(1+j+k)^\alpha)\;.
$$

The expression is independent of $a>0$ by (9.2). Choose $a=(2+j+k)^{-1/4}/4$ in the width estimate. This also extends $b_C$ continuously as a form on $\mathscr E_\alpha$.

For compactly supported $f$ with $\sup |f^{(l)}|\leq A R^l(l!)^{1/\beta}$ define $\Phi_C(f)$ by the blocks

$$
    \int f(t)e^{itH} C_{jk}e^{-itH}\,\mathrm dt\;.
$$

Their norms satisfy

$$
    \|\Phi_C(f)_{jk}\|\leq C A
       \exp\big(C(1+j+k)^\alpha-c|j-k|^\beta\big)\;,
$$

with constants for fixed support and $R$. Factor out $e^{it(j-k)}$ and differentiate the remaining integrand $l$ times. The two residual generators have norm at most one, giving the same derivative estimate with $R+2$ and the block norm as an extra factor. Integrate by parts and take $l$ the integer part of $(|j-k|/(2R+4))^\beta$. For each $r$, multiplying by $e^{r(2+j)^\alpha-s(1+k)^\alpha}$ gives an absolutely summable matrix for sufficiently large $s$, by subadditivity and $\beta>\alpha$. Thus these operators act continuously on $\mathscr E_\alpha$, with adjoint there $\Phi_{\bar C}(\bar f)$, and are closable in $\mathcal H$.

These spaces of test functions contain approximate identities of arbitrarily small support. For instance convolve the normalised indicators of centred intervals of lengths $c j^{-1/\beta}$, $j\geq1$. The widths sum to a finite number. Differentiating the first $l$ factors costs $\prod_{j\leq l}(2j^{1/\beta}/c)$ in variation, and the next factor costs $(l+1)^{1/\beta}/c$ in supremum norm. The remaining convolution gives continuity. Dilation gives the claim.

For $n$ fixed loop insertions the holomorphic correlation of Section 9.3 has boundary values on compactly supported Gevrey test functions of order $1/\beta$ in **all** successive time gaps. Indeed put $w_i=\delta_i+i s_i$ and insert the projections between successive factors. The resulting terms are contractions of blocks $C^i_{j_{i-1}j_i}$ with $j_0=j_n=0$, separated by $e^{-w_i H}P_{j_i}$. For positive $\delta_i$ this converges absolutely and agrees with Section 9.3 by taking $2a<\min_i\delta_i$. After integration against a test function with bounds $A R^{|\ell|}(\ell!)^{1/\beta}$, the preceding integration by parts in $s_i$ gives the majorant

$$
   C A\exp\left(C\sum_i(1+j_i)^\alpha-c\sum_i j_i^\beta\right)
$$

uniformly down to $\delta_i=0$. The sum converges and gives the boundary for arbitrary relative rates of approach. In absolute times with $s_i=t_i-t_{i+1}$, products of test functions give precisely $\langle\Omega,\Phi_{C^1}(f_1)\cdots\Phi_{C^n}(f_n)\Omega\rangle$ by cancellation of the adjacent time translations. Spatial translations can be included by integration since they preserve the bounds. These are ultradistributions on Gevrey test functions. The proof supplies no finite order on arbitrary smooth test functions.

### Complex boosts of a single insertion

Write $H_b=\operatorname{ran}T(b)$ with norm $\|e^{bH}\cdot\|$. For a Euclidean list $P$ strictly in $|x_0|<b$ let

$$
   b_P(T(b)F,T(b)G)=
     \langle F,A_{2b}(\tau_bP)G\rangle\;.
$$

Composition gives consistency for different $b$. The norm on $H_b\times H_b$ is locally bounded as $P$ varies, since the proof of Proposition 9.2 uses a fixed finite separated array for a compact family with positive margins. The form is weakly continuous there by disjoint continuity on $T(b)\mathcal D$ and density in $H_b$.

Fix a boost group $U(\Lambda(s))=e^{isK}$, with Euclidean rotations $R_\theta$ of the sign corresponding to rapidity $i\theta$. Thus $e^{-\theta K}$ moves smooth compactly supported integrals of lists in the orbit charts of Theorem 9.1 by $R_\theta$ as long as their supports stay in the half-space. This is the local flow formula of [Merigon, Neeb and Ólafsson, Theorem 7.5](https://arxiv.org/pdf/1406.2681#page=30). These vectors form a core for $K$.

For a spatial loop $C$ in a ball of radius $r$ about the origin define

$$
   b_{C(s+i\theta)}(F,G)=
      b_{R_\theta C}(e^{-isK}F,e^{-isK}G)\;.
$$

Sandwiched by $T(a)$ this is a bounded operator holomorphic in $s+i\theta$ wherever $a>e^{|s|}r|\sin\theta|$, locally about the real axis. Indeed the cone gives continuous inclusion $e^{-isK}H_a\subset H_b$ for $b<a e^{-|s|}$. Here are the domain details for holomorphy.

If $b>r|\sin\theta|$ and $F,G$ are smooth integrals of lists with time margin greater than $b$, simultaneous Euclidean rotation gives

$$
   b_{R_{\theta+h} C}(F,G)
       =b_{R_\theta C}(e^{-hK}F,e^{hK}G)
$$

for small real $h$, since time reflection reverses the rotation. The derivatives at zero hold in the $H_b$ norm on both arguments. Indeed after translating the lists back by $b$ the change of variables in each compactly supported smooth integral is differentiable in the ordinary Hilbert norm. Hence
$$
    \partial_\theta b_{R_\theta C}(F,G)
      =-b_{R_\theta C}(KF,G)+b_{R_\theta C}(F,KG)\;.
$$

This identity holds for $F,G\in T(c)\operatorname{Dom}K$ with $c>b$. Approximate before applying $T(c)$ in the graph norm of $K$ by the core above. The cone and the translation transformation law give
$\|e^{bH}K T(c)\xi\|\le C_{b,c}(\|K\xi\|+\|\xi\|)$, by differentiating $e^{ihK}T(c)e^{-ihK}=\exp(-c(H\cosh h\pm P\ \sinh h))$, where $P$ is momentum in the boost direction. Both sides of the differentiated identity therefore converge uniformly on a small angle interval. Likewise, for $\xi\in\operatorname{Dom}K$ and $b<c<a e^{-|s|}$, $e^{-isK}T(a)\xi$ belongs to $T(c)\operatorname{Dom}K$ and depends differentiably on $s$ in $H_b$. In fact $e^{cH}e^{-isK}T(a)e^{isK}$ is a spectral multiplier with exponential decay, also after one boost derivative. The displayed derivative is now exactly the Cauchy–Riemann equation in $s+i\theta$ since the first argument is antilinear. Density and the local norm bound give operator holomorphy.

### Locality under relative boosts

Write $O_r=\{(t,x)\,|\,|t|+|x|<r\}$. Assign to $\Phi_C(f)$ the compact region $\bigcup_{s\in\operatorname{supp}f}((s,0)+\overline O_{2r})$ for $C$ contained in the spatial ball of radius $r$ at the origin. For each double cone $O$ take the unital $*$-algebra on $\mathscr E_\alpha$ generated by $U(g)\Phi_C(f)U(g)^{-1}$ whose assigned regions, transformed by $g$, lie in $O$. The radius $2r$ is a sufficient localisation bound.

**Claim.** This gives an isotone, Poincaré covariant net of mutually commuting algebras at spacelike separation, with commutation understood on the common invariant domain.

Consider one generator from each of two spacelike separated double cones. Write $u_i$ for the transformed future unit normals of the rest planes, $r_i$ for the two radii before enlargement. Work in the rest frame of $r_1u_1+r_2u_2$. In this frame the spatial parts of the two normals are collinear. Absorbing spatial rotations into the loops, the boosts therefore belong to a single group, with signed rapidities $\eta_1,\eta_2$. For centres $x_i$ corresponding to times in the supports of the two test functions write $x_2-x_1=(t,d)$. Opposite tips give

$$
    |d|>|t|+2\sum_i r_i\cosh\eta_i\;.
$$

We prove equality of the two ordered boundary values locally uniformly for these centre pairs. For now take $x_1=0$ and fix $d$. Let $A_i(\lambda)$ denote the form of the preceding section with complex rapidity $\eta_i\lambda$, and let $V(z,d)$ be translation by $(z,d)$ with time factor $e^{izH}$. For exterior vectors $F,G$ with a sufficiently large fixed heat margin consider

$$
\begin{aligned}
   F_+(z,\lambda)&=\langle F,A_1(\lambda)V(z,d)A_2(\lambda)V(-z,-d)G\rangle\;,\\
   F_-(z,\lambda)&=\langle F,V(z,d)A_2(\lambda)V(-z,-d)A_1(\lambda)G\rangle\;.
\end{aligned}
$$

For $\lambda=s+i\theta$ put $c(s)=\sum_i r_i|\eta_i|\exp(|s\eta_i|)$. In a sufficiently thin complex neighbourhood of the real parameters these are holomorphic in the respective regions
$\pm\operatorname{Im}z>c(s)|\theta|$.
Indeed one can insert heat factors $T(a_i)$ on both sides of each form with $a_i>r_i e^{|s\eta_i|}|\sin(\eta_i\theta)|$ and $a_1+a_2<|\operatorname{Im}z|$. The intervening translation absorbs the inner inverse heat factors, and the exterior vectors absorb the others. In the bra one uses $V(-\bar z,-d)F$ when moving the translation to it. The resulting local expressions agree by consistency. For later use with $x_1\ne0$, replace $F,G$ by $V(-x_1)F,V(-x_1)G$.

**Initial agreement.** First take $F,G$ to be lists far inside positive Euclidean time, translated far apart spatially, $F$ to the left and $G$ to the right along $d$. For each $|t|<|d|-r_1-r_2$ the two functions have a common analytic continuation near $(t,0)$.

For purely imaginary $\lambda=i\theta$ near zero the two loops are Euclidean rotations. At purely imaginary $z$ with the required strict ordering, the expressions are their Euclidean correlation between $\Theta F$ and $G$. Reflect now in a spatial plane normal to $d$, leaving positive distance from the first ball and distance greater than $|t|$ from the second. The two groups for this reflection consist of the first loop with $\Theta F$ and the second with $G$. In the second group the original Euclidean time displacement $v=-iz$ is tangential. In the new Hilbert space this vector is
$$
    T_x(b) S_v A_l(B) S_{-v} T_x(b)\xi\;,
$$
where $x$ denotes the new time direction, $b>|t|$ fits both gaps about the second loop, $B$ is that loop in the intervening interval of width $l$, and $\xi$ is the remaining shifted list. This is the composition identity of Section 9.2 for real $v$. The cone in this frame gives analyticity for $|\operatorname{Im}v|<b$. The scalar correlation thus continues both orderings through $t$, by uniqueness from imaginary $z$. The bound is uniform for $\theta$ close to zero by the fixed margins. In particular both orderings extend to a common disc about $t$ of some radius $R>0$.

Here is the passage from imaginary to complex $\lambda$. Choose $0<\epsilon<R/8$ small enough for the exterior heat margins. The Taylor coefficients of $F_+$ at $z=t+i\epsilon$ are holomorphic in $\lambda$ in a small disc about zero. On a smaller closed disc the coefficients of degree $k$ are bounded by $C(2/\epsilon)^k$ by the ordered tube, and on its imaginary diameter by $C(4\epsilon)^{-k}$ by the spatial reflection. The two constants theorem on the two half discs improves the bound to $C(2\epsilon)^{-k}$ near zero, since the harmonic measure of the diameter tends to one there. The series thus crosses the real axis. The same holds from below. The two continuations agree by uniqueness from imaginary $\lambda$.

This initial agreement also holds for arbitrary lists of sufficiently large heat margin, with arbitrary common real translations of both insertions. To justify the change in exterior vectors, allow a common complex time $z_1$ in place of the first centre time, moving $V(-\bar z_1,0)$ to the bra and $V(-z_1,0)$ to the ket. Also translate the exterior lists by $-R_1,+R_1$ along $d/|d|$. For complex $R_1$ take its conjugate on the bra. The ordered functions are holomorphic in strips about the real axes of both parameters, by the exterior heat factors and the cone. For imaginary $z_1$ near zero and real $R_1$ in a fixed interval sufficiently far out, we have exactly the separated Euclidean lists just used. The preceding argument is uniform there. Common real spatial translations are absorbed into the original lists.

Propagate the Taylor bounds first in $z_1$ and then in $R_1$ to any compact set of real values. In each variable take a bounded rectangle inside its strip containing the initial segment and the target, slit along the initial segment. Its harmonic measure there has positive infimum on the target. For any $\gamma>0$ we have the ordered bound $C_\gamma((1-\gamma)\epsilon)^{-k}$ on both rectangles by shrinking the $\lambda$ disc. On the initial segments we have a radius strictly greater than $\epsilon$. By the two constants theorem successively, the logarithmic gain is multiplied by the two positive harmonic measures, with loss at most $-\log(1-\gamma)$. Taking $\gamma$ small leaves a radius strictly greater than $\epsilon$, so the branches continue and agree by uniqueness in both variables. This is uniform for the real spatial parameters in small compact neighbourhoods with the same margins.

**Propagation in rapidity.** Suppose the orderings agree analytically near the real segment $[t-A,t+A]$ at $\lambda=s$, $0\leq s\leq1$. We propagate to $\lambda=s+b$, $b>0$ small. Consider the discs

$$
    z=t+A\frac{(1-k)\xi}{1-k\xi^2}\;,\qquad
    \lambda=s+B\frac{1-\xi^2}{1-k\xi^2}\;,\qquad |\xi|\leq1\;,
$$

with $0<k<1$ and $0\leq B\leq b$. On the circle, except at $\xi=\pm1$, one has
$$
   \frac{|\operatorname{Im}\lambda|}{|\operatorname{Im}z|}
       =\frac{2B|\operatorname{Re}\xi|}{A(1+k)}\;.
$$
Indeed the imaginary numerators after multiplication by the conjugate denominator are $A(1-k^2)\operatorname{Im}\xi$ and $-2B(1-k)\operatorname{Re}\xi\operatorname{Im}\xi$. Also $|\lambda-s|\leq 2b/(1+k)$ and $|z-t|\leq A$. Thus if $A>2b\sup_{|v-s|\leq2b}c(v)/(1+k)$, the two semicircles lie in the respective tubes and their endpoints in the common neighbourhood.

The Cauchy integral on the circle with kernel $\mathrm d\xi/(2\pi i\xi)$ is holomorphic in $t,B$ in a neighbourhood of the real centre and $[0,b]$, by compactness of the boundary family. At $B=0$ the entire disc lies in the joined domain, as also for sufficiently small $B$. The integral thus agrees with the function at the centre there. For small fixed positive or negative imaginary displacement of $t$ it agrees with the respective branch all the way to $B=b$ by analytic continuation in $B$, since the centres then stay in that branch for real $B$. This proves common continuation at the new centre.

Subdivide $[0,1]$ with small steps $b$, losing radius $A$ at each step. The sum of the losses can be made arbitrarily close from above to
$$
    \int_0^1 c(s)\,\mathrm ds
      =\sum_i r_i(e^{|\eta_i|}-1)
$$
by choosing $k$ close to one and taking upper sums. All discs can be made to lie within the given imaginary margins. At each stage take closed subintervals inside the common real interval, spending arbitrarily small extra margins. The initial radius $|d|-r_1-r_2$ therefore yields agreement near $\lambda=1$ for $|t|<|d|-\sum_i r_i e^{|\eta_i|}$. This includes the required pairs, since $e^{|\eta|}\leq2\cosh\eta$. The bounds are locally uniform for the real centres by the same finite construction and hence uniform on their compact set.

**Taking the boundary.** For each pair of centre times take $z=t+i\delta$ in the first order and $z=t-i\delta$ in the second, at $\lambda=1$. Integrate with the original two test functions in the two rest times. The common continuation gives the same limit. In the first order the intervening translation has the factor $T(\delta)$ and the inverse translation on the right contributes $e^{\delta H}$ on $G$. Thus the integral is
$$
   \langle F,\Phi_1 T(\delta)\Phi_2 e^{\delta H}G\rangle\;,
$$
where $\Phi_i$ are the transformed smeared insertions. In the second order it is $\langle e^{\delta H}F,\Phi_2 T(\delta)\Phi_1G\rangle$. Indeed real translations commute with the heat factors and at fixed $\delta$ the block calculation of the single insertion applies between positive heat margins, also after a fixed boost. The inverse heat factors act only on exterior vectors and converge there in $\mathscr E_\alpha$. Letting $\delta\downarrow0$ proves equality of the two products against such lists. These span a dense subspace of $\mathscr E_\alpha$ since for any fixed large $a$, $T(a)\mathcal D$ consists of such linear combinations, $T(a)$ maps $\mathcal H$ continuously into $\mathscr E_\alpha$ and its range contains the finite energy vectors. This proves locality on the common invariant domain. Isotony and covariance follow from the definition.

Every double cone contains the assigned region of a sufficiently small square with a test function supported in a sufficiently short time interval. Its vacuum spectral measure has mass at positive energies by Theorem 1.4. One may modulate a compactly supported Gevrey test function of nonzero integral so that the Fourier transform is nonzero at a positive energy in that support. The squared norm off $\ker H$ is the integral of the squared modulus of this transform against the positive-energy part of the measure. Thus the algebra is nontrivial.

These are algebras of closable operators on a common invariant domain. Commutation there does not by itself imply strong commutation of self-adjoint extensions, or locality of the von Neumann algebras generated by bounded transforms.

### What ordinary distributional boundary values require

Let $W$ denote any one ordered holomorphic vacuum correlation as a function of its $k$ successive gaps, in the open right half-planes. Ordinary distributional convergence of $W(\delta+is)$ as all $\delta_i\downarrow0$ is equivalent to the following local polynomial estimate. On each compact set of $s$ there must be $C,N$ such that for sufficiently small positive $\delta_i$,

$$
    |W(\delta+is)|\le C(\min_i\delta_i)^{-N}\;.
$$

Indeed convergence gives uniform finite order on a slightly larger compact set by uniform boundedness. For the unrestricted approach to the corner one can apply this to any sequence violating every polynomial estimate. Mean value on the polydisc of radius $\min_i\delta_i/2$ with a fixed rescaled smooth radial weight gives the asserted power, by applying the finite order bound on each horizontal slice and integrating the other coordinates. More explicitly, if no uniform order holds on any small cube, choose $\max\delta_i<1/j$ violating the bound with order and constant $j$. This contradicts uniform boundedness on that sequence. Conversely expand $W(\delta+is)$ backwards from $\delta+\tau\mathbf1+is$ to order $N$, with $\tau>0$ fixed sufficiently small. The integral remainder involves
$$
    \int_0^\tau r^N(\mathbf1\cdot\partial_\delta)^{N+1}
            W(\delta+r\mathbf1+is)\,\mathrm dr
$$
up to a numerical factor. By the Cauchy–Riemann equations all derivatives transfer to the test function. The resulting integrand is uniformly bounded and converges for $r>0$. This proves the claim.

For the entire hierarchy it suffices to estimate positive norms. For an ordered string form the vector
$$
   T(z_m) C_m T(z_{m-1})\cdots T(z_1) C_1\Omega,\qquad
   \operatorname{Re}z_i>0\;,
$$
where $T(z)=e^{-zH}$ and the product uses the convergent energy blocks. Its squared norm is a reflected correlation with the two conjugate strings joined by gap $2\operatorname{Re}z_m$. Thus the hierarchy has ordinary boundary values exactly when these vector norms have polynomial bounds on compact imaginary gaps, with powers allowed to depend on the string. Sufficiency follows by splitting a scalar product at the middle gap and applying Cauchy–Schwarz.

For one conjugate pair with energy measure $\rho_C$ in $f_C(t)=\int e^{-tE}\,\mathrm d\rho_C(E)$ the criterion is exact already on the positive real axis, since $|f_C(t+is)|\le f_C(t)$. Even existence of the distribution locally at $s=0$ forces $f_C(t)=O(t^{-N})$. Equivalently $\rho_C([0,R])=O((1+R)^N)$, by taking $t=1/R$ in one direction and summing over intervals of length $1/t$ in the other. This would give a tempered two-point boundary. The logarithmic lower bound (9.5) and the upper bound above allow both polynomial and faster growth.

### Bounded operators on the same Hilbert space

Let $M(O)$ be the von Neumann algebra generated by the four entries of the orthogonal projection onto the graph of $\overline A$ for each single generator $A$ assigned inside $O$. This is the smallest von Neumann algebra to which all these closures are affiliated. Indeed $B\oplus B$ commutes with the graph projection precisely when $B$ and $B^*$ preserve the graph. For unitaries in a commutant this is the affiliation condition. These algebras are isotone and covariant and are nontrivial in every double cone since a closed densely defined operator affiliated to the scalars is scalar.

Their commutants can be expressed without closures. For $B$ bounded we have $B\in M(O)'$ exactly when for all the single generators in $O$ and all $\xi,\eta\in\mathscr E_\alpha$,

$$
    \langle A^\dagger\xi,B\eta\rangle
        =\langle\xi,BA\eta\rangle\;,
$$

where $\dagger$ is the adjoint restricted to the common domain. Necessity follows from graph invariance. For sufficiency the same identities hold for $B^*$ by using the adjoint generators. Fix $A$. Its assigned compact set has positive distance from the boundary of $O$. Average $U(s)B U(-s)$ against a Gevrey approximate identity in time with support so small that all inverse translates of $A$ stay in $O$. The average and its adjoint preserve $\mathscr E_\alpha$ by the block estimate with $\|B_{jk}\|\le\|B\|$, and the displayed identity still holds for $A$. Hence both commute with $A$ on $\mathscr E_\alpha$. They preserve the graph of its closure by approximation in the graph norm. Passing to their strong limits proves the assertion.

In particular, locality for $M$ is equivalent to the displayed weak identities for each of the four bounded graph entries of each spacelike separated generator. This also gives a local bounded subnet
$$
   M_{\rm loc}(O)= M(O)\cap
      \bigcap_{O_1\ {\rm spacelike\ to}\ O} M(O_1)'\;.
$$
It is isotone since the family of exterior regions decreases as $O$ grows. The two-cut argument below gives $M_{\rm loc}(O)=M(O)$.

## Lower bounds from rectangles

Take $u=1$, a nontrivial irreducible representation $\pi$ and a fixed sufficiently large level $Q$. For any coordinate polygon at cutoff $K$ divide its bare character by
$$
   N(P)=\exp(\mu_K\,\mathrm{length}(P)+\xi_K\,\#\mathrm{corners}(P))\;.
$$
Here $\mu_K,\xi_K$ are the averages of the real parts of the line coefficients per physical length and corner coefficients through $K-j_Q$ over signed coordinate permutations. Thus $N$ is the geometric mean of the moduli of those factors. On a square of level $Q$ this is the modulus of its original divisor by Section 2. Use the dual for a reversed character. At finite cutoff all the expressions below, including the comparisons at mirror cuts, refer to the same Wilson measure. No admissibility at $Q$ is needed to define this numerical division. Limits are taken first in $K$, then along the given sequence of periods. Use further common subsequences for auxiliary numbers whenever necessary.

### A positive increment

Write $t_p=2L^{-p}$, $b_p$ for the limiting logarithm of the modulus of the divided square expectation of side $t_p$, and $S(a,b)$ for the divided expectation of a rectangle. The limits of the logarithms for fixed $p$ exist along a further subsequence since the change from level $p$ to $Q$ has bounded logarithm for fixed $p$ by (6.12), and the level-$p$ expectations tend to one by the proof of Theorem 1.4 with side twice the mesh. In particular all $b_p$ exist and are finite for large $p$.

Put $P(z)=\prod_{i=0}^4(z-L^i)=\sum_{i=0}^5 c_i z^i$ and $(Eb)_p=b_{p-1}$. With $\nu,\kappa_\pi,d$ as in Section 8,
$$
   \nu p\,P(E)b_p
      \ \longrightarrow\
   \frac{d\kappa_\pi}{\pi^2}P'(1)\log L\;.
$$

Here are the details of the infinite-volume comparison. Take the auxiliary stop and cells of Section 8.3 with $q=p$ and use square sizes $l_i=2L^i$ in units of $L^{-p}$. Write $Y_i$ for the single insertion divided by its auxiliary divisor. All lengths in these units are fixed. On the retained region of Section 8.4 the individual brackets differ from one by at most $C h^{348}/x$, where $h=\log p$ and $x\sim\nu p$. Apply (7.7) to $xh^{-400}(Y_i-1)$ as for $G_1$. Each monomial uses at most one square per cell and the absolute coefficients of the product cost at most $\exp(2\epsilon h^2)$, so the discarded terms and pressure bound are unchanged. This gives $\mathbb E Y_i=1+O(h^{400}/x)$ in the successive upper limits.

For the linear combination subtract the claimed constant from $xJ^{-1}\sum_z\sum_i c_iY_i(z)$. At each reflected orientation express the monomial in its own auxiliary divisors. The ratio $r_i$ of the two divisors for side $l_i$ is $1+O(h^C/x)$ by applying the short torus estimate of Section 8.2 to the two congruent bare squares, whose numerators agree after the corresponding conjugation. By (7.37) of the Paper the exponents are affine in the side. Hence $\prod_i r_i^{c_i}=1$, using the integer coefficients and $P(1)=P(L)=0$. The sum of the principal logs with coefficients $c_i$ tends to zero and belongs to $2\pi i\mathbb Z$, so it vanishes. Thus $\sum_i c_i(r_i-1)=O(h^{2C}/x^2)$. Since each bracket differs from one by $O(h^{348}/x)$, these ratios cost $O(h^{C'}/x)$ in the centred expression.

Choose the centres on a grid with fixed spacing larger than $4l_5$ in square units and with corresponding boundary margins. There are still $J\asymp h^{320}$ centres. In the full flat Gaussian, tile each square as in (8.2). At the linear level the fluxes add exactly in a common flat frame. For $v\in\mathbb Z^2$ the counts $\sum_i c_i(l_i-|v_1|)_+(l_i-|v_2|)_+$ vanish for touching pairs because $P(1)=P(L)=P(L^2)=0$. The remaining pairings converge uniformly in the twists by Section 8.1. The displaced boundary integral following (8.3) gives the stated constant, since $\sum_i c_i\log l_i=P'(1)\log L$. For each size separately (8.6) applies. Changing the covariance and inserting the means costs $O(h^{12}J^{-1/5})$ in expectation by the trace loss and the mean-square bound. The gradient of the average is linear with expected squared norm $O(h^{12}/J)$, hence its variance is $O(h^{20}J^{-1/5})$ by (8.6). The degree-two moment bound of Section 8.5 gives convergence to zero in $L^n$ after centring, for $n\asymp h$. Hölder and (7.7) therefore give the asserted constant for $x\sum_i c_i\mathbb E Y_i$. Replacing the expectations by their log moduli costs $O(h^{800}/x)$. All divisors cancel in this logarithmic sum, since each is affine in the side after taking logarithms. This proves the recurrence.

For $\lambda>1$, if $p(E-\lambda)v_p\to A$, then $p v_p\to A/(1-\lambda)$ by iteration of $v_p=\lambda^{-1}(v_{p-1}-((E-\lambda)v)_p)$ and the geometric tail. Applying this four times gives
$$
    p(b_{p-1}-b_p)\ \longrightarrow\
      \frac{d\kappa_\pi\log L}{\pi^2\nu}>0\;,\qquad
    b_p=O(1+\log p)\;.
$$
Thus the unknown common perimeter coefficient need never be estimated to relative precision.

Fix $R=4L^{-Q}$, and put $\delta=t/2$ where $t=t_p$ or $t_{p-1}$. All statements involving additional contours can first be read as inequalities on the finite lattice with the common numerical division $N$, and then in successive limits as justified below. Rectangles of even side lengths in fine bonds have nonnegative expectation by reflection at the midpoint. At fixed width the expectation is logarithmically convex along the even lengths: reflect two three-sided halves of different depths, contracting their two free indices. The common numerical division is exponential affine in length, so it preserves the inequality. No statement about the value of an individual open transport is used.

Increase first one and then the other side from $t_p$ to $t_{p-1}$. At finite cutoff the intermediate expectation is positive once the larger square expectation is positive, since a zero on the even mesh propagates by log convexity to every longer interior length. The two log increments sum in the limit to $b_{p-1}-b_p$. Thus one is at least $c/p$ for large $p$ and late volumes and cutoffs. Select the same alternative by extraction. Its larger endpoint has log at least $\min(b_{p-1},b_p)-1$ at late stages. Extrapolate along the even mesh from this endpoint to length $R/2+t$, with $t$ the unchanged side. The log slope is at least $c/(p(t_{p-1}-t_p))$. Hence
$$
      S(R/2+t,t)\ge \exp(c_0R/(pt))\;.
$$
Here and below the positive constants can decrease from line to line.

### Comparison of coordinate divisors

Work on a fixed sufficiently large ordinary cube, in a compatible cutoff residue for the straight construction of Section M.5. Use a compatible working index $f$ and $h_f=L^{-f}$. For every simple coordinate contour with vertices on that grid and enough unit intervals, divided through $f$, write $D_f$ for the divisor on this cube. Then
$$
    \log D_f(P)= m_f\,\mathrm{length}(P)+z_f\,\#\mathrm{corners}(P)
$$
exactly. In fact the single-interval and consecutive-pair formula in Section 7.1 is a product of the conditional coefficients at identity. At retained sites the connectors are trivial. In the straight chart translations by terminal sites and signed coordinate permutations preserve the actual kernels, including the initial projection, the forest average and the drift (Section M.1). Restrictions to whole bins retain exactly their internal divisions. Thus on unit intervals there is one singleton value and there are two adjacent-pair values, for a straight join and a turn. They are positive and the same for the dual by Lemma M.1. In particular this formula requires no uniform bound on the chord–arc constant of a long thin rectangle.

For some fixed exponent $B$ we have, for large $f$ and sufficiently late cutoffs at each $f$,
$$
    h_f|m_f-\mu_K|+|z_f-\xi_K|\le C(1+\log f)^B\;.
$$
Compare two squares of distinct fixed integer sides in units of $h_f$, each of at least eight intervals, on a cube of side $2L^b h_f$ with $b$ fixed sufficiently large. The bare expectations divided by the straight divisors tend to one by Proposition M.5(iii). Divided by the Paper's factors through $K-j_f$ they also tend to one by the short-period estimates of Section 8.2 with the original history. Changing the straight divisor back to the fixed cube costs a bounded logarithm by Proposition M.5(ii), summing $CM^i e^{-cL^bM^i}$ at age $i$. Subtracting the two affine equations gives bounded errors in the line coefficient times $h_f$ and the corner coefficient relative to the level-$f$ values. To change from level $f$ to $Q$, the line cost in these units is bounded by $C L^{j_f-f}=O((1+\log f)^2)$ by (6.12). For the corner use Proposition 7.17 of the Paper. At age $l=K-i$, its summand is bounded by $C(1+\log(2+l))^{6p_0}/(1+l)$ by the coupling window, the definition of $\mathfrak a_i$ and the operation amplitude. Summation up to $j_f$ proves the assertion.

For fixed disjoint coordinate contours with lengths in $\mathbb Z[1/L]$ the same comparison gives finite bounds uniform in the cutoff for the expectations divided by $N$. Take $f$ fixed sufficiently fine for the separated geometry, and use (A1) as in the width estimate above. Equation (7.7) then gives bounds uniform also in the volume. This argument applies to products of finitely many separated reflected or translated copies. For translations finer than the terminal grid apply the short polygon identity of Section 7.1 to the unit intervals of each fixed contour, with the same reference patterns translated together. Their bare expectations are exactly unchanged under a fine lattice translation. The errors in comparing their linear combination of log expectations to the log divisor are bounded by the period estimate and the divided short-polygon bound. Only the auxiliary geometry of Section M.5 is needed for these patterns. Thus the bounds do not require each shifted corner to be a terminal site.

### The diagonal mirror for contours meeting the plane

We need the following version at $x=y$. Let $U_i$ be finitely many matrix transports in the same representation, each joining the same two sites on this plane, otherwise strictly in $x>y$. Let $\sigma$ interchange $x,y$. Suppose all words obtained by joining $U_i$ to the reversed $\sigma U_j$ are simple coordinate polygons and their numerical divisions factor as $d_i d_j$ with $d_i>0$. Then in any common limit the real matrix
$$
    W_{ij}=\lim\mathbb E\,\operatorname{Re}\operatorname{tr}
                (U_i(\sigma U_j)^*)/(d_i d_j)
$$
is positive semidefinite. The trace is normalised. Only the closed polygons need estimates. The following argument handles the translation at the opposite face on the ordinary periodic lattice.

Use the proof of [Lemmas T.3 and T.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L8107) with the following changes. For real coefficients form the single real observable $A$ equal to the negative of the corresponding quadratic expression. Use coordinates $n=x-y,m=x+y,z,w$. On the cube of side $T$ cutting in $n$ has period $T$ and a tangential shift by $T$ in $m$. Removing this shift gives the quotient $J$ with periods $T,2T,T,T$ in the indicated coordinates and the same volume. By the positive two-layer transfer in [Section T.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7919),
$$
    Z(T)\le Z(J)\le Z(T/2,2T,T,T)\;.
$$
The second inequality removes the shift in the axial $x$ cut of $J$. Hence the log cost is $O(T^3)$ in the cutoff upper limit by Section M.4.8. Both diagonal reflections through the origin on $J$ have ordinary reflection positivity, including the boundary indices, by the site-layer decomposition there. Each crossing plaquette supplies a positive Gram kernel. For either cut the other diagonal axis is tangential and there is no shift.

Choose a width $b=L^l$ and tile $J$ by cells of width $b$ in all four of these coordinates. The numbers of cells in each direction are even. The cell volume is $b^4/2$. Use the alternating root $N_I$ of Section T.1. Mixed Hölder holds also on the original shifted cube, with exponent the number of cells and the factor $(Z(J)/Z(T))^{1/\#\mathrm{cells}}$ per cell: cut first in $n$, keeping the unitary shift only in the trace. The resulting even powers remove it. Then cut in $m,z,w$. Parallel pairs of diagonal reflections preserve the grid, and at each cut the two boundary spaces agree after alternation, even for odd widths. More explicitly the transfer from one face to the next may be rectangular, but its reflection is its adjoint and a pair is square.

Fix a large grid vector $v=(a,0,a,a)$ in the original axes, with $a$ a power of $L$ much larger than the support. For a finite real sum $U=\sum_j c_j\tau_{r_jv} A$, take $r_j$ in a small window about one on $\mathbb Z[1/L]$. Choose $b$ much larger than $a$. Apply the ordinary chessboard bound to $1+\epsilon U$ in axial cells of width $B$ at offsets $B/L$ as in Lemma T.4, with $B/L$ a power of $L$ much larger than $b$. After replication every origin has coordinates in $2b\mathbb Z$ also in the two diagonal directions. All four components of the signed images of $v$ in these coordinates have magnitude $a$. Thus each occupied copy lies strictly in one small cell adjacent to its origin, distinct for different copies. Pulling it back to $I$ uses an axial sign change followed by signs in the diagonal coordinates. Their product $g$ is a signed permutation in the original axes, taking the original mirror to one of the two diagonal mirrors. Mixed Hölder and the mass estimate give
$$
    1+\epsilon\sum_j c_j W(A)
        \le \limsup_T\limsup_K \max_g N_I(1+\epsilon gU)\;.
$$
Indeed the log mass cost divided by the number $(T/B)^4$ of occupied cells tends to zero.

Here are the bounds needed to apply the differentiation and analytic continuation in Lemma T.4. Shortening the even counts to two in the four directions is the same Schatten norm inequality as (7.7). Use the common bulk subtraction of Section T.2. The denominator is bounded below by the ordinary mass with that subtraction, since $Z(J)\ge Z(T)$. For $N_I(gU)$ the sixteen centres on the shortened quotient near $r=1$ are separated about distinct points on a common axial grid: their diagonal coordinates are $\pm a,\pm a$ and their last two coordinates $\pm a,\pm a$. Take the window small enough for the real bound of Section T.2 on a grid much finer than $a$ but larger than the support. For the enlarged cell $S$ of width $Lb$ centred at $I$, the same shortening gives centres about the independent signs of $(L-1)b/2$ in diagonal cell coordinates, modulo the doubled widths. In the original axes the differences of these points and all periods are multiples of $b$, and distinct centres have an axial projection separated by at least $b$ modulo the periods after fixing the other projections. Thus the initial four axial cuts of [the proof of Proposition T.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7971) isolate each moving copy. Use its intermediate widths much larger than $a$ and much smaller than $b$. Each time a complementary part is cut away its reflected norm is bounded by the real estimate there. The chosen part after the four cuts has exactly the independent offsets $(W/5,W/5,2W/5,2W/5)$ and periods $2W$ of that proof. All further cuts and the final interpolation are unchanged. The only input on contours in these estimates is boundedness of fixed disjoint arrays and their translates, proved above. Thus $N_S$ has the same factorial bounds on differences for the entire translation window from zero to one.

For clarity, take a maximising $g$, $h=1+\epsilon gU$ and $N=N_I(h)=1+O_U(\epsilon)$. By convexity the difference quotient of $N$ is at most its derivative at $\epsilon$. As in Lemma T.4 remove the sixteen factors nearest the origin from the differentiated product, at cost $O_U(\epsilon)$ by mixed Hölder. The resulting function of $r$ is the expectation on $J$ of $g(\tau_{rv}A)$ times the remaining alternating factors, divided by $N^{\#\mathrm{cells}}$. Its limit at $r=0$ is nonpositive: the hole and remaining array are symmetric across both diagonal walls, so for the relevant wall the remaining factor is a product of a half and its reflection. The two matrix indices of each transport are paired at that wall. The enlarged-cell bound gives analytic limits along the window, uniformly after $\epsilon\downarrow0$, as in Lemma T.3. The displayed support inequality for arbitrary $c_j$ puts the constant $W(A)$ in the closed convex hull of these functions on each finite subset near one. Take convex combinations and extract on the countable mesh as in the last paragraph of Lemma T.4. Their limit is analytic, constant near one and nonpositive at zero. Thus $W(A)\leq0$, as claimed.

### Three cuts with matching corners

In the following formulas use $S$ for the real divided rectangle expectation. Put $X=R/2+\delta$, where $\delta=t/2$. For a planar path $P$ let its ribbon be the single contour following $P$, crossing by $t$ in the orthogonal time direction, returning along the translate of $P$ and closing at the first endpoint. Write $L(X,Y)$ for the divided ribbon expectation of two perpendicular arms of lengths $X,Y$ from a vertex, and $G_X(R)$ for that of the three sides
$$
    (X,0)\to(0,0)\to(0,R)\to(X,R)\;.
$$
Write $F(R,t)$ for the expectation of the two parallel squares of side $R$ at separation $t$ with conjugate characters, divided by $N$ of each. Use $F(t,R)$ with the roles interchanged.

Cut $F(R,t)$ in $x$ at $R/2$. On the cut there are four vertices, indexed by $y=0,R$ and time $0,t$. Give the two diagonally opposite vertices outgoing paths and the others incoming paths. In one vector join the vertices in the $y$ direction by the two halves of the squares, in the other in the time direction by the two halves of rectangles of depth $\delta$. Use the tensor of the two transport matrices divided by $d_\pi=\dim\pi$. For incoming indices $j,l$ and outgoing indices $i,k$, the two pairings use tensors $U_{ij}V_{kl}/d_\pi$ and $W_{il}Z_{kj}/d_\pi$. The mixed contraction is $\operatorname{Tr}(UZ^*VW^*)/d_\pi^2$, giving $G_X(R)/d_\pi$ after taking the real expectation and dividing. Each self pairing has two normalised traces. Cutting $G_X(R)$ at $y=R/2$ and using the other half of a rectangle of depth $\delta$ gives
$$
    |G_X(R)|^2\le d_\pi^2 F(R,t)F(t,R)\;,\qquad
    |L(X,X)|^2\le G_X(R)S(t,t)\;.
$$
The divisions cancel since length is additive and each join in these cuts is straight. The complex mixed expectations may be replaced by their real parts.

Use the diagonal mirror on $L(X,X)$ at $x=y$. One half follows the positive $x$-axis out to $X$, crosses by $t$ and returns. For the second half choose a fine spacing $\eta=L^{-f}$, $0<\eta<\delta/4$, and follow
$$
     (0,0)\to(\eta,0)\to(\eta,-\eta)\to(0,-\eta)\to(0,-\delta)
$$
before crossing by $t$ and returning. Both halves lie strictly in $x>y$ except at the endpoints. Call the mixed ribbon $J_\eta$ and the second self pairing $Q_\eta$, using the same symbols for their real divided expectations. All four joins at the two levels are right angles, so the divisions again factor. There are respectively $6,12,18$ corners in the first self, mixed and second self contours. Their lengths are $4X+2t$, $2(X+\delta)+2t+4\eta$, $4\delta+2t+8\eta$. Hence
$$
    |J_\eta|^2\le L(X,X)Q_\eta\;.
$$
After replacing the first three edges on each modified arm by their chord the mixed contour is the rectangle of sides $X+\delta=R/2+t,t$, the second self contour the ribbon of two arms $\delta,\delta$. The erasure is only used after proving the cut inequality.

### Removing the detour

Take a compatible $i=p+O(1)$ so that $\delta/h_i$ is a sufficiently large power of $L$. Use $f=i+nr$ with $M=L^n$ fixed as in Section M.5, $r$ chosen so that $f\asymp t^{-6}$. The cutoff goes to infinity first for each $p$. Consider either of the two changes just described, writing $C'$ for the contour with the detour, $C$ for the one without. In the construction for $C'$ use ordinary unit intervals down to the grid of spacing $\eta=h_f$. In the next step group the first $M$ edges along each modified ray of $C$ with the two extra edges of $C'$. This is a path of $M+2$ child edges between the same parent endpoints. All subsequent bins of the two contours are identical. Denote the resulting product of divisions through the stop $i$ by $D'_i(C')$.

Here are the checks for this single change in [Section U.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6491).

* Before the change all intervals are along coordinate bonds with ordinary endpoints. The short segments have integral length at every such level. Distinct nonincident portions stay at least one input spacing apart, and the multiplicity at a site is bounded. The old marked coefficients thus satisfy the same (A1). Integration before packing does not use the choice of new bins. For the changed bin, every child endpoint is at most one input spacing from the corresponding straight interval, and the ends of the whole bin are retained sites. All internal connectors cancel. The intermediate sites on the three-edge detour about the first edge have the same parent as the original vertex. This also holds with traversal reversed.
* The proof of (U.6.1) still gives $|D|\le C l$ and $|\pi D|\le C(1+l/M)$. Indeed each changed bin is inside the one-site neighbourhood of the corresponding ordinary bin. Two nonincident output bins are separated by at least $M-2$ in input units. Thus a set projecting outside a singleton or adjacent pair still has $l\ge cM$. The local substitution estimates (U.6.2) and (U.6.3) concern the old support and are unchanged.
* In the filling estimate of [Section U.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6770), omitting $a$ positions leaves at most $1+a$ runs of total length at most $M+2$. In the smooth frame the log bound per edge is $Ct_j/M$, with the original notation there. The total is bounded by $2Ct_j$, and on a missing patch the intermediate paths still telescope. A complete filling is one at the identity. With singleton corrections the power $M$ in the bound for the filling becomes $M+2$, so the top bound is still $C_2+C_3B_s/M$. In the derivative estimate at [the end of the division](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6904) there are at most $M+2$ choices at a root. The resulting bounds are $O(M^{-1})$ on short images and $O(Me^{-cM})$ on the others. The two changes of representatives use only these estimates and bounded multiplicity. Thus the constants can be chosen at the start for both geometries, enlarging $M$ first and then the strength floor. The exceptional output belongs to the same invariant ball.

Consequently at $i$ the distance in the coefficient norm of the two divided insertions is at most $C\theta^{r-1}$, $0<\theta<1$, by the contraction at the remaining identical steps. This also holds if any fixed number of disjoint copies is kept unchanged in both products. For the numerical factors the same estimate at intermediate depths is summable **without** a factor for the length of the contour. Indeed by restriction to whole bins a factor not involving a changed child run has exactly the same scalar integral on the two sides, including the earlier divisions. At each later order at most a fixed number of bins and adjacent pairs meet the changed runs. The first ratios are bounded and the later log differences are bounded by the successive distances times a fixed constant. Thus on a common working cube
$$
    \left|\log\frac{D'_i(C')}{D_i(C)}-
                 \log\frac{D_f(C')}{D_f(C)}\right|\le C\;.
$$
All endpoint cuts between bins are at retained sites. The individual factors on reflected copies are therefore exact translates or reflections of the same conditional coefficients, also at the exceptional step. So the preceding comparison of coordinate divisors gives
$$
    \left|\log\frac{D'_i(C')/N(C')}{D_i(C)/N(C)}\right|
        \le C(1+\log f)^B\;,
$$
using the $O(h_f)$ change in total length and bounded change in corner count.

To transfer this estimate to the limiting correlations, fix a large axial cell containing the two shapes strictly inside and a fixed larger ordinary cube $T_0$ tiled by an even number of cells per direction. Use the divisors of $T_0$. Apply (7.7) to the difference of the two bare characters divided respectively by $D'_i(C')$ and $D_i(C)$. On the right expand the reflected product except in the first cell. Pair its two terms at each fixed choice in the other cells. These are precisely differences on the common final list just estimated. All placements may be taken on the $h_i$ grid apart from the recorded detours. The number of terminal sites is $V=O(t^{-4})$, the number of intervals is $O(t^{-1})$, and the strength is $O(p+1)$ by (M.4.4). The insertion sum estimate used for the time width above, with one occurrence distinguished when differentiating the exponential, gives a Lipschitz constant at most $\exp(Ct^{-4}(1+\log p))$. Indeed the derivative costs at most the number of slots plus $O(V)$ times the coefficient distance by the incidence norm, the absolute exponential costs $\exp(C(V+m))$, and the mass below costs $\exp(CV(1+\log p))$ in the quotient. This proves a bound $e^{-c t^{-6}}$ on the difference in successive upper limits, also after taking the fixed root and including the pressure cost.

For the straight mixed comparison shape, $|\log(D_i(C)/N(C))|\le Ct^{-1}(1+\log p)^B$. Even after restoring this factor and the detour ratio, the additive error remains $O(e^{-c' t^{-6}})$. It follows that
$$
   |J_\eta|\ge \exp\big(c_0 R/(pt)-C(1+\log f)^B\big)-O(e^{-c't^{-6}})\;.
$$

For each shape of diameter $O(t)$ needed in the denominators without the detour the divided expectation is bounded above by $\exp(C(1+\log p)^B)$. Indeed take a cell of side a sufficiently large fixed power of $L$ times $t/2$ and a cube of twice that side. At stop $i$ all terminal counts are bounded, so the comparison to $N$ and the mass estimate give the bound there. The log pressure cost is $O(1+\log p)$ by the telescoping argument at the end of Section 8. The same detour comparison on $T_0$ gives $Q_\eta\le\exp(C(1+\log f)^B)$, by first restoring the factors in the difference and then using the bound on the unchanged contour. Also $F(t,R)\le F(t,t)$ by monotonicity of the reflected norm in the separation (with the same numerical division at each separation), or by the positive transfer on the torus up to half its period.

Substituting the last cut into the second and then the first gives
$$
     |J_\eta|^8\le d_\pi^2 F(R,t) F(t,R)\, S(t,t)^2 Q_\eta^4\;.
$$
The left side is strictly positive at small $t$ by the comparison just proved. Since $\log f=O(p)$ whereas $R/(pt)$ grows exponentially in $p$, we obtain along a sequence of $t\downarrow0$ with $t=t_p$ or $t_{p-1}$
$$
    \log F(R,t)\ge c R/(pt)-C(1+\log f)^B\ge c'R/(pt)\;.
$$
In particular this is a single fixed physical square of side $4L^{-Q}$ with its original label and normalisation. The values at finer grid separations agree with the extension of Theorem 7.1 by the native approximation with the original labels in (7.14). Since $p\asymp\log(1/t)$, this violates every polynomial bound. By the positive measure criterion above the ordered two-point function of this fixed loop admits no ordinary distributional boundary even locally at time zero.

Nor can one recover a distribution by including relative spatial translations as variables. Write $\rho$ for the joint vacuum measure of energy and the three momenta, obtained as in Theorem 9.4. It is carried by $|p|\le E$. Choose a compactly supported smooth function of four variables of integral one, convolve with its reflected conjugate and call the result $\phi$. At relative displacement zero use the test function $N^4\phi(N\,\cdot\,)$. The pairing at Euclidean damping $a>0$ is
$$
     \int e^{-aE}\widehat\phi(E/N,p/N)\,\mathrm d\rho(E,p)
$$
up to the choice of Fourier signs. The integrand is nonnegative and the multiplier is bounded below by a positive constant for $E\le cN$ by the cone. An ordinary distributional limit near the origin would bound this pairing in the limit $a\downarrow0$ by a fixed power of $N$, by its finite order there. This contradicts the time bound by the positive measure criterion. Subtracting a constant disconnected part makes no difference.

## Commutation of the bounded observables

Use the same Hilbert space, Gevrey test functions and localisation regions as above. For a wedge as for a double cone let $M(O)$ be generated by the graph entries of the single fields assigned inside $O$. We first prove commutation under a condition on the centres in a fixed Lorentz frame. We then change frame separately for pairs of small pieces of the time test functions. The passage back to the original operators uses the weak commutant argument.

### Two simultaneous cuts

Write $n=(k,j)$ for the period and cutoff indices in [equation (7.14)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L894). For free ultrafilters $\omega_T,\omega_K$ on $\mathbb N$ use
$$
   A\in\omega\quad\Longleftrightarrow\quad
   \{k\,|\,\{j\,|\,(k,j)\in A\}\in\omega_K\}\in\omega_T\;.
$$
Enumerating the pairs gives a free ultrafilter on $\mathbb N$. This reproduces the iterated limits, with the cutoff taken first. A family bounded on a set of $\omega$ may be set to zero elsewhere without affecting its class. A finite family needs only a finite intersection of such sets.

Cut in Euclidean time and one spatial coordinate $x$, in each case at zero and at half the period. Use one independent orientation per link. On the two time faces write $b$ for the links lying also in the two $x$ faces, $l,r$ for the remaining links on the left and right. A link with just one endpoint on the other cut belongs to its own side. With product Haar probability the time boundary space is
$$
    \mathcal K_n=\int^\oplus
              (\mathcal L_n\otimes\mathcal R_n)\,\mathrm db\;,
$$
where the factors are the complex $L^2$ spaces of $l,r$. We keep the full space before gauge projection. Let $L_n$ consist of essentially bounded weakly measurable fields $B(b)\otimes1$ and $R_n$ of $1\otimes D(b)$. Both contain the same multiplication algebra in $b$.

For a positive-time list $F$ integrate its normalised lattice insertion over the positive time half at fixed boundary with half the action on the faces, and divide by $\sqrt{Z_n}$, obtaining $J_n F$. The [site reflection identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4325) gives the reflected inner product. Thus $J[F]=(J_n F)_\omega$ extends to an isometry of $\mathcal H$ into $\mathcal K=(\mathcal K_n)_\omega$. The same construction for the $x$ cut gives $J^x$. Both use the same lattice insertions. In fact [Section 7.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L872) gives $l_\sigma=0$ for signed coordinate reflections, hence $c(\sigma C)=c(C)$, and conjugation preserves $c$. Take the actual reflected representatives, transporting the reference polygons with them. By [Section 7.1](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L709) the squared difference of any two such choices tends to zero in the relevant boundary space, on expanding into four disjoint reflected expectations. This norm comparison is made before applying any bounded operator.

For arbitrary contractions $B_n\in L_n$ put $B=J^*(B_n)_\omega J$. To determine which fields commute weakly with $B$, first bound the result of using $B_n$ on the left of the $x$ cut.

Take $F,G$ strictly in the upper left quadrant. Let $u,v$ denote the remaining links of the $x$ boundary in negative and positive time, identifying the two spaces by time reflection. For the upper left quadrant let $K_F(b,v;l)$ be its integral with insertion $F$, without a partition function. Use the whole action of each plaquette in the interior, one half for one cut and one quarter for both. This allocation is exact: in each cut coordinate the plaquette occupies one or two neighbouring site layers, so a plaquette in neither face belongs to a unique quadrant.

For $P$ strictly on the right, pair the right half integral $J_n^xP$ by ordinary integration with
$$
   L_n^B(b,u,v)=Z_n^{-1/2}
    \langle K_F(b,u;\cdot), B_n(b)K_G(b,v;\cdot)\rangle_{\mathcal L_n}\;.
$$
If $P$ lies strictly above or strictly below the time plane, respectively, Fubini gives
$$
 \int L_n^B J_n^xP\,\mathrm db\,\mathrm du\,\mathrm dv
    =
    \begin{cases}
       \langle J_n F,B_n J_n(P\cup G)\rangle,& P\text{ above},\\
       \langle J_n(\Theta P\cup F),B_n J_nG\rangle,& P\text{ below}.
    \end{cases}
$$
The two halves share $b$ and $r$ and the two normalisations multiply to $Z_n^{-1}$. The same $L_n^B$ works on both sides. Even for a general contraction no kernel of $B_n(b)$ is needed: at fixed $b,r$ one integrates the two $\mathcal L_n$-valued functions over $u,v$ in the scalar product.

Identify the right links with the left links by the reflection $\sigma$ in $x$. Then
$$
  J_n(F\cup\sigma\bar F)(b,l,r)
    =Z_n^{-1/2}\int K_F(b,u;l)\overline{K_F(b,u;r)}\,\mathrm du\;.
$$
This is the integral of a tensor of a vector with its conjugate. Applying the analogous identity for $G$ gives
$$
 \begin{aligned}
    \|L_n^B\|_2^2
     &=\left\langle J_n(F\cup\sigma\bar F),
         \left(\int^\oplus B_n(b)\otimes\overline{B_n(b)}\,\mathrm db\right)
                         J_n(G\cup\sigma\bar G)\right\rangle\\
     &\le \|J_n(F\cup\sigma\bar F)\|\,\|J_n(G\cup\sigma\bar G)\|\;.
 \end{aligned}
$$
Indeed the two tensor factors give a scalar product and its complex conjugate at the same $b,u,v$. All quadrant functions are bounded at fixed cutoff. The two norms are bounded along $\omega$ by (7.14) applied to the disjoint four-quadrant arrays. Consequently
$$
    \ell([P]_x)=\langle(\overline{L_n^B})_\omega,J^x[P]_x\rangle
$$
is a single bounded linear functional on the $x$-reflection space. This defines it also for lists crossing the time plane. Only the two displayed identifications with time matrix elements require a strict ordering.

### What a fixed cut gives

Choose the spatial coordinate $x$ of the cut. Write each insertion as a rotation of a loop in its rest ball of radius $r$, followed by a boost of rapidity $\eta$ and translations to the centres $(t,d)$ traced out over the support of its test function. Let $N_+$ and $N_-$ be the von Neumann algebras generated by the graph entries of the closures of the fields satisfying the respective inequalities at every such centre
$$
      d_x>|t|+r e^{|\eta|}\;,\qquad
      -d_x>|t|+r e^{|\eta|}\;.
$$
For comparison, if $u$ is the boosted future unit vector, the two tips of a translated radius-$2r$ double cone lie in $x>|t|$ precisely when $d_x>2r u^0+|t-2r u^x|$. This need not imply the first inequality. For example, take $r=1$, $(u^0,u^x)=(5/4,3/4)$, $t=3/2$ and $d_x=3$. Both tips are strictly inside, but $d_x<|t|+e^{|\eta|}=7/2$.

For the first family use $A(\lambda)=b_{C(\eta\lambda)}$ and $V(z,d)$ as above. With $F,G$ from the upper left quadrant consider
$$
\begin{aligned}
   F_+(z,\lambda)&=\langle B^*F,V(z,d)A(\lambda)V(-z,-d)G\rangle\;,\\
   F_-(z,\lambda)&=\langle F,V(z,d)A(\lambda)V(-z,-d)BG\rangle\;.
\end{aligned}
$$
Here $F,G$ have a fixed positive time margin $h$. For $\lambda=s+i\theta$ put $c(s)=r|\eta|e^{|s\eta|}$. The expressions are holomorphic for
$$
    c(s)|\theta|<\pm\operatorname{Im}z<h/2
$$
near $0\le s\le 1$. Indeed they mean the form evaluated at the arguments $V(-\bar z,-d)B^*F,V(-z,-d)G$ or $V(-\bar z,-d)F,V(-z,-d)BG$, respectively. The two available heat margins are $|\operatorname{Im}z|$ and $h-|\operatorname{Im}z|$, in the appropriate order. Locally choose a fixed $a$ strictly between $c(s)|\theta|$ and the smaller margin. The argument in heat range $H_a$ is antiholomorphic on the bra and holomorphic on the ket. The complex boost estimate therefore applies without energy regularity of $B$.

Take $\lambda=i\theta$ near zero and $z=iy$ in the respective tube. Write $P=(y,d)+R_{\eta\theta}C$. For $y>0$ the loop is strictly above the time plane and below $G$, and for every $\xi\in\mathcal H$,
$$
     b_{R_{\eta\theta}C}\big(V(iy,-d)\xi,V(-iy,-d)G\big)
          =\langle \xi,[P\cup G]\rangle\;.
$$
Indeed for a list $\xi$ this is simultaneous translation of the reflected union. It extends by density since the first translation maps $\mathcal H$ continuously into $H_a$ for $a<y$. Take $\xi=B^*F$. For $y<0$ the adjoint identity similarly gives $\langle[\Theta P\cup F],BG\rangle$. Thus both branches equal $\ell([P]_x)$ by the two-cut identities, even though $B^*F$ and $BG$ need not be list vectors.

Euclidean time translation in that space is tangential. The vector of the rotated loop at $y=0$ has $x$-heat margin any $a<d_x-r$, uniformly on compact sets with this strict inequality. Consequently $\ell([P]_x)$ continues in $z$ from $y=-iz$ to $|\operatorname{Re}z|<d_x-r$ by the cone bound in this frame. This gives one continuation of both orders for purely imaginary $\lambda$. The Taylor coefficient argument on the two half discs above thus gives common continuation at $\lambda=0$ along $|t|<d_x-r$. There is no translation of the exterior vectors here. The same rational discs, now with this $c(s)$, give it at $\lambda=1$ on
$$
        |t|<d_x-r-\int_0^1 c(s)\,\mathrm ds=d_x-r e^{|\eta|}\;.
$$
All estimates are uniform on compact subsets of this region, since one may keep fixed smaller margins in the two cuts and the finite disc construction.

Let $(t(v),d(v))=x_*+vu$ be the centres in the given frame. At $\lambda=1$ integrate over the rest time $v$ against the original test function, using $z=t(v)\pm i\delta$ and $d=d(v)$. If $\Phi$ is the resulting transformed field, the first integral is
$\langle T(\delta)B^*F,\Phi e^{\delta H}G\rangle$ and the second
$\langle\Phi^\dagger e^{\delta H}F,T(\delta)BG\rangle$.
This follows by factoring the imaginary translation outside the real translates, applying the block expansion at positive margins and using the fixed boost. More precisely, a fixed boost maps each positive heat margin to one smaller by at most $e^{|\eta|}$. At fixed $\delta>0$ the two damped block sums are therefore absolutely convergent uniformly in $v$, so integration gives the stated operators. The two limits agree. Since the factors with inverse heat converge in $\mathscr E_\alpha$, and those on $B^*F,BG$ converge in Hilbert norm,
$$
      \langle F,B\Phi G\rangle
        =\langle\Phi^\dagger F,BG\rangle\;.
$$
Upper left lists with any prescribed positive time margin span a dense subspace of $\mathscr E_\alpha$. Indeed fixed further time translation maps $\mathcal H$ continuously into this domain with dense range. For any translated list its whole spatial translation orbit is real analytic in the domain topology by the remaining heat margin and the cone. A continuous linear functional vanishing for lists on the left therefore vanishes on the entire orbit, by translating sufficiently far to the left first. This proves density and extends the identity to the common domain. For each field defining $N_+$ the strict inequality on its compact set of centres persists under all sufficiently small time translations and is unchanged for its adjoint on the common domain. Thus the weak commutant calculation above gives
$$
       J^*(B_n)_\omega J\in N_+'\qquad(B_n\in L_n,\ \|B_n\|\le1)\;.
$$
The same assertion with left and right exchanged holds for the very same isometry.

### The reducing subalgebras

On $\mathcal K=(\mathcal K_n)_\omega$ let $\mathcal L_0,\mathcal R_0$ be the images of uniformly bounded families in $L_n,R_n$ and $\mathcal L,\mathcal R$ their von Neumann closures. Put $P=JJ^*$. The preceding result and weak continuity of compression give

$$
    J^*\mathcal L J\subset N_+'\;,\qquad
    J^*\mathcal R J\subset N_-'\;.
$$

We verify the representation hypothesis of [Ando and Haagerup, Definitions 3.5 and 3.17 and Theorems 3.18 and 3.22](https://arxiv.org/pdf/1212.5457#page=16). A bounded operator commuting with $L_n$ commutes with the multipliers in $b$, hence is decomposable. Commuting also with a countable system of constant matrix units on $\mathcal L_n$ puts its fibres in $1\otimes\mathcal B(\mathcal R_n)$ off a common null set. Thus $L_n'=R_n$.

Reflection identifies the two link spaces, and complex conjugation then identifies $\mathcal R_n$ linearly with $\overline{\mathcal L_n}$. The full boundary space becomes $L^2(\mathrm db;S_2(\mathcal L_n))$, where $S_2$ denotes the Hilbert–Schmidt class. The algebras act by left and right multiplication. Put $\mathfrak j_n X=X^*$ fibrewise and take the cone of positive fields. This cone is closed and self-dual: pairing against rank-one positive operators from a countable dense set of vectors, restricted to measurable subsets of the base, detects positivity almost everywhere. The antiunitary involution $\mathfrak j_n$ fixes the cone pointwise, interchanges the algebras and sends a central multiplier to its adjoint. For left multiplication by $a$, the operator $a\mathfrak j_n a\mathfrak j_n$ acts by $X\mapsto aXa^*$, preserving the cone. These are all the standard-form conditions, also with the sides exchanged.

Consequently the two strong closures on the **full** Hilbert space ultraproduct are the Groh–Raynaud ultraproducts of $L_n$ and $L_n'$. [Theorem 3.22](https://arxiv.org/pdf/1212.5457#page=18) gives $\mathcal L'=\mathcal R$. No standard-form property of the compressed algebras or of the vacuum is required.

For the right boundary we claim

$$
   J^*(\mathcal R\cap\{P\}')J=(J^*\mathcal L J)'\;.
$$

The inclusion from left to right follows by commuting with $P$ and $\mathcal L$. For a projection $e$ in the right side let $Q_e$ project onto $\overline{\mathcal L J e\mathcal H}$. This space reduces $\mathcal L$, so $Q_e\in\mathcal R$. It contains $Je\mathcal H$ and is orthogonal to $J(1-e)\mathcal H$ since $eJ^*XJ(1-e)=0$ for every $X\in\mathcal L$. Thus $Q_eJ=Je$ and $Q_e$ commutes with $P$. Compression on the reducing subalgebra is a $*$-homomorphism with closed range, and finite linear combinations of projections are norm dense in the right side. This proves the claim. In particular

$$
    N_+\subset J^*(\mathcal R\cap\{P\}')J\subset N_-'\;.
$$

The same equality holds with $\mathcal R_0$ in place of $\mathcal R$. Indeed choose a countable orthonormal basis of $J\mathcal H$ adapted to $e$, using separability from Theorem 9.1. By Kaplansky density approximate $Q_e$ on the first $m$ basis vectors within $1/m$ by a positive contraction in $\mathcal R_0$, lifting it to positive contractions in $R_n$ by truncation. Cut each at $1/2$ by spectral calculus. The error on a vector with target eigenvalue zero or one at most doubles. For fixed bounded representatives of the basis vectors the first $m$ errors are thus at most $3/m$ on a set in $\omega$. Take these sets decreasing with empty intersection by finite intersections and deletion of the first $m$ indices. At each index use the projection for the largest applicable $m$, or zero if none. The resulting family acts on $J\mathcal H$ exactly as $e$ in the ultraproduct. It therefore commutes with $P$ there. Closedness of the image again proves the equality.

### From the fixed cut to double cones

Consider two generators assigned to spacelike separated double cones. Work in the rest frame of $r_1u_1+r_2u_2$, where $u_i$ are their future unit normals. Write $x_i=(t_i,d_i)$ for one choice of centres and $\eta_i$ for the rapidities in this frame. The differences of opposite tips are $(t_2-t_1\pm2\sum_i r_i\cosh\eta_i,d_2-d_1)$. Consequently
$$
    |d_2-d_1|>|t_2-t_1|+2\sum_i r_i\cosh\eta_i
                  \ge |t_2-t_1|+\sum_i r_i e^{|\eta_i|}\;.
$$
Take $x$ along $d_2-d_1$, set the time origin to $t_1$ and place the spatial origin on the line between the two centres at a distance from $d_1$ strictly between $r_1e^{|\eta_1|}$ and $|d_2-d_1|-|t_2-t_1|-r_2e^{|\eta_2|}$. Thus the first centre satisfies the condition for $N_-$ and the second that for $N_+$. Rotations and translations of the frame do not change these rapidities. Both inequalities persist on a product neighbourhood of the two rest times, also after sufficiently small independent time translations in the original frame.

By compactness subdivide both test functions into finite sums so that every pair of pieces lies in one such product neighbourhood. Indeed convolve the indicators of a sufficiently fine partition of the real line into equal intervals with a Gevrey approximate identity of smaller support, then multiply by the original test function. The resulting partition preserves the Gevrey order by Leibniz' rule, and a Lebesgue number for the product cover suffices. A single positive bound on both extra translations works for the finitely many pairs. For each pair conjugate by the common frame just chosen. The graph entries of the translated pieces commute by the result for $N_-,N_+$. This conclusion holds back in the original frame since the domain is invariant.

For each side let $D_i$ be the von Neumann algebra generated by the graph entries of the pieces and their time translates in that small interval. Thus $D_1\subset D_2'$. To recover the original field $A_i$, take $B\in D_i'$. Both $B$ and $B^*$ preserve the graphs of the closures of each translated piece. In particular the weak identities on $\mathscr E_\alpha$ add to those of the translated sum. Averaging the translates of $B$ in time as above gives bounded operators preserving $\mathscr E_\alpha$, as do their adjoints, and both commute there with $A_i$. Passing first to its closed graph and then to the strong limits shows that $B$ commutes with its graph entries. Hence those entries belong to $D_i$. This argument uses the sum only on the original domain.

This proves locality for the stated double cones. It also gives locality for opposite wedges. Each compact subset of $x>|t|$ lies in a double cone inside that wedge. For example take centre $(0,R e_x)$ and radius $R-\epsilon$ with $\epsilon$ below the minimum of $x-|t|$ on the compact set and $R$ sufficiently large. The same holds on the left. This last conclusion uses no assertion that one fixed cut lifts the entire wedge algebra.

### Vacuum sector

The net is nontrivial in every double cone by the small-square argument above. If a cyclic vacuum for the global algebra is required, let $\mathcal H_0$ be the closed span of $M(O)\Omega$ over all double cones. The family is directed, so the orthogonal projection onto this subspace commutes with every local algebra. It also commutes with $U$ by covariance. It therefore reduces each affiliated closure and preserves the common domain by spectral calculus. All smeared vacuum products stay in this sector and their values are unchanged. In particular the positive-energy component produced by a sufficiently small square persists. At positive Euclidean time gaps the original spatial loop correlations are recovered by inserting the heat factors between the smeared operators and letting the time test functions approach delta functions. The positive gaps give absolutely summable block bounds independently of their widths for nonnegative approximate identities of integral one. This gives the prescribed correlations without defining products of sharp fields at a collision.
