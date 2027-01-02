# The one-step Wilson current with a projected vacuum on the time face

This calculation concerns the interacting Wilson measure with the compact connected simple group of the [lattice construction](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84). It computes the two terms that survive Haar integration by parts in the scalar response. It does not differentiate a central projection or require an energy bound for one.

## The boundary pairing

Use the [time reflection isometry](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352) with the [four vacuum selectors](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). For lattice and selector index $n$, let $\psi_n$ be the upper half integral with the two upper selectors and let $\phi_n(s)$ have in addition a fixed positive-time list $F$ moved forward by $s$. Use the actual divided words including the placement coefficients. Times on the grid are sufficient. Write $j$ for the limiting isometry and let $a_n,b_n$ represent $jp\Omega,j(1-p)\Omega$, with $a_n+b_n=\psi_n$. They may be chosen gauge invariant by averaging, since the range of the isometry is gauge invariant. There is no assertion that $p$ is a multiplication operator. Write $z=(p-\omega(p))\Omega$.

Form the two-copy scalar, with inner products linear on the right,
$$
 C_n(s)=\langle a_n\otimes b_n,\phi_n(s)\otimes\psi_n-\psi_n\otimes\phi_n(s)\rangle.
$$
Equivalently $C_n(s)=\langle h_n,\phi_n(s)\rangle$ where
$$
 h_n=\langle\psi_n,b_n\rangle a_n-\langle\psi_n,a_n\rangle b_n .
$$
Thus $h_n$ represents $jz$. In the ordered limit $C_n(s)$ tends to $\langle z,T(s)[F]\rangle$. For the spatial square at strictly positive distance from time zero one may use $\phi_n(s)$ with the square itself at height $s$ and write $v(s)=[\tau_s C]$. No value at zero height is used.

## The exact derivative on a link

Take two adjacent time rows, before any change of scale. In temporal gauge on this interval call their spatial links $U,V$. Equivalently transport the upper links to the lower row by the temporal links, changing variables by Haar invariance. The temporal plaquettes have density, up to a scalar,
$$
 k(U,V)=\prod_e k_0(V_eU_e^{-1}),\qquad
 k_0(g)=\frac{\exp(g_0^{-2}\operatorname{Re}\operatorname{tr}g)}
                   {\int\exp(g_0^{-2}\operatorname{Re}\operatorname{tr}h)\,dh}.
$$
Here $\operatorname{tr}$ is the normalised trace in the fixed lattice realisation. $k$ is symmetric and is a probability kernel in either variable. The remaining density is denoted by $L(U)R(V)$, allowing sums of such terms and integration over spectator variables. In particular the two upper time boundaries can be kept fixed when factoring the remaining weight. All spatial plaquette weights of the two rows must be included. Temporal gauge need only be used on the interval containing the moving words, away from the time faces. Keep the holonomy of the time circle outside that interval.

Let $W$ be a normalised character on a simple spatial loop, of $N$ links carrying $\pi$. Keep its numerical inverse divisor in the overall prefactor. Set
$$
 c_\pi=\int k_0(g)\frac{\operatorname{Tr}\pi(g)}{\dim\pi}\,dg,
 \qquad \lambda=c_\pi^N .
$$
Conjugation invariance and inversion give $\int k_0(g)\pi(g)\,dg=c_\pi 1$, real. For nontrivial $\pi$, $|c_\pi|<1$ by strict positivity of $k_0$ on the group. The conditional average of $W(V)$ at fixed $U$ is $\lambda W(U)$, with the reverse identity as well. Consequently
$$
 W(U)-W(V)
 =\frac{[W(U)-\lambda W(V)]-[W(V)-\lambda W(U)]}{1+\lambda}.       \tag{1}
$$
This is an identity at a single time step, including at strong coupling.

Here is an explicit localisation of the two brackets in link variables. For the second bracket expose $V_1,\ldots,V_N$ successively with $U$ fixed. Let $W_j$ use the first $j$ upper links and the remaining lower links, with all indices in the common time frame. Then
$$
 W(V)-\lambda W(U)=\sum_{j=1}^N c_\pi^{N-j}(W_j-c_\pi W_{j-1}).
$$
Each summand $d_j$ has integral zero in $V_j$ against $k_j=k_0(V_jU_j^{-1})$. With any bi-invariant metric on the group take the mean-zero solution
$$
 -\operatorname{div}_{V_j}(k_j\nabla_{V_j}u_j)=k_jd_j .
$$
Existence and smoothness follow from ellipticity on the compact connected group, or by solving the ordinary Haar Laplacian on $k_jd_j$ and dividing the resulting gradient by $k_j$. In the latter construction the resulting vector field need not be a gradient. Denote the field in either construction by $J_j(U,V)$, so $-\operatorname{div}_{V_j}(k_jJ_j)=k_jd_j$. Equivariance follows from left and right invariance of the metric and the common site gauges. The mixed words are parallel transported around closed paths. No loose colour index is averaged as an observable.

For the difference with the earlier row first, Haar integration gives exactly
$$
 \begin{aligned}
 &\int k(U,V)L(U)R(V)[W(U)-W(V)]\,dU\,dV\\
 &\quad=\frac{1}{1+\lambda}\sum_j\int k(U,V)
 \left[R(V)J_j(V,U)\cdot\nabla_{U_j}L(U)
       -L(U)J_j(U,V)\cdot\nabla_{V_j}R(V)\right]\,dU\,dV.          \tag{2}
 \end{aligned}
$$
Complex weights are handled by linearity. The sign is fixed by the minus sign in the divergence equation. Differentiation of $L,R$ is under finite compact-group integrals. The rough boundary vector $h_n$ is a spectator in those integrals, since the rows are strictly away from the face. Integrability at each cutoff follows by Cauchy–Schwarz on the boundary and smoothness on the finite lattice. The boundary vector is present on one side, so reflection does not equate the two derivatives.

The number $c_\pi$ here is a one-link convolution eigenvalue and is unrelated to the product of perimeter and corner factors. In particular replacing a translated divided loop by $\lambda$ times its previous value would omit both derivatives in (2).

## Passage through the limiting sequence

For a list of rounded words in the upper half, moving it by one lattice spacing $\epsilon$ can be done in descending time order of the occupied rows. In temporal gauge the temporal pieces are identities. At each move the destination row contains no other moving mark. For general words on one row use the finite matrix-coefficient expansion in the row links. Each component is an eigenfunction of the product kernel, with eigenvalue the product of the corresponding one-link eigenvalues. Resolve repeated traversals by tensor product decomposition on that link. The all-trivial component has zero difference. Formulae (1)–(2) apply component by component, using conditional expectations in the successive links. Isotypical projections commute with the action of the residual site gauges. Undoing temporal gauge restores the connectors.

Only the initial and final words are physical insertions. Retain the same numerical factors in every term by the [translation rule for the rounded words](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L857). Sum all the row moves at the finite cutoff. With $\mathcal J_n(u)$ the resulting right side of (2), including every prefactor and spectator integration, one has
$$
           \sum_{u=s}^{t-\epsilon}\mathcal J_n(u)=C_n(s)-C_n(t)   \tag{3}
$$
in lattice steps. Hold both selectors fixed here. For fixed grid times $s<t$ the right side tends to $\langle z,(T(s)-T(t))[F]\rangle$. Use the divided correlation limits first, then separation and concentration of the selectors. Only after those limits may one send $t$ to infinity, which removes the second term by centring and the unique vacuum. Thus (3) is an integrated microscopic formula with no separate limiting assumption on the intermediate deformations or their gradients.

For completeness the total one-step current, divided by $\epsilon$, also has a pointwise limit at strictly positive time clearance. Here is one justification when moving the whole list in an empty time interval between it and the selectors. In a neighbourhood of a fixed translation form the Gram kernel of the translated upper columns at two independently variable translations. In the reflected integral put the list and its reflected partner in two intervals of fixed grid widths, with empty time margins. Do the same for the distant selector groups at fixed selector index and separation. Translation of a whole interval changes just its adjacent empty transfer powers. Continue each such power by spectral calculus, with physical exponent divided by $\epsilon$. There is a fixed complex neighbourhood on which all those real widths remain positive. The imaginary powers are contractions. The [trace Hölder estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154) with reciprocal exponents equal to real widths divided by the period bounds the kernel there. Empty widths contribute one after partition function normalisation. The fixed marked intervals can have widths $uL^k$ independently, and the shortening estimate bounds their factors in the successive limits. In particular no ordinary squared moment of a bare word is used.

At fixed selector index and separation, normal families and uniqueness on dense real grid translates give convergence of the mixed derivatives of the Gram kernel in the cutoff and period limits. In the reconstructed periodic-limit theory one can then put the two far upper selectors into one spectator vector, retaining fixed empty time margins around the moving list. The norm squared of the spectator vector is the four-selector correlation, tending to one under separation for each fixed concentration index, by the [selector argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). A fixed finite time displacement of the reflecting plane does not affect that limit. The bounded interval insertion between heat factors therefore gives local normal bounds for the same two remaining limits. Mixed derivatives again pass. To pass to the vector differences, compare the lattice forward difference with a forward difference of fixed grid duration $b$. Its squared difference norm is a mixed difference of the Gram kernel. After the four limits this is the squared difference between the limiting derivative and the duration-$b$ difference. It goes to zero with $b$ by differentiability at positive heat. Pairing with $h_n$ is thus legitimate without differentiating it. With the earlier-minus-later convention the result is $\langle z,H T(s)[F]\rangle$.

## A surviving term

The identities for $\langle h_n,\phi_n\rangle$ hold with any fixed centred reflection-space vector in place of $z$ by using its boundary representative. In particular take $v(a)-\langle\Omega,v(a)\rangle\Omega$ for the [elementary square of side $a$](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L898). Moving the other copy forward from $a$ to $2a$, the real sum in (3) is, in the ordered limit,
$$
 f(2)-f(3)\ \geq\ f(2)-2 f(3)+f(4)>0,
$$
where $f(k)$ is the divided reflected square correlation at separation $ka$ in that ergodic vacuum. Monotonicity is the heat representation. The last strict inequality holds for all sufficiently small fixed squares by the square difference theorem. Hence the difference of the two currents in (2) survives division and integration in this example. The displayed strict assertion is for the sum of their signed difference, with no claim of individual limits for the link terms.

## What the two memberships give

For a Hermitian rest-time insertion whose assigned diamond and small time translates lie strictly inside the ball, $p\in M_R'$ gives real scalar boundary values. For the same insertion strictly in the spacelike exterior it is $p\in M_R$ that gives them. For a real, even compact Gevrey time smearing and either placement, write $v$ for its vacuum vector. Then $F(t)=\langle z,U(t)v\rangle$ is real on an interval about zero by graph commutation. Reflection across that interval gives
$$
             \operatorname{Re}\langle z,H T(s)v\rangle
                   =s F''(0)+O(s^3).
$$
The smearing can be taken after the ordered positive-heat limits by the [energy block construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). This is a vanishing contact value. It does not set the integral of the current to zero. The surviving microscopic term is the difference of the two conditional derivatives in (2), including the derivative of the amplitude propagated from the projected face. Its cancellation for central $p$ at positive heat has not been obtained.

## An interior projection for which the integrated response survives

This distinguishes commutation throughout the ball from commutation in the region of a given insertion. It also gives a comparison involving the original integrated scalar, independently of any termwise limit in (2).

Choose two small upright cones $D,E$ at time zero with strictly spacelike closures inside $O_R$. Use an elementary square of sufficiently small side so that its assigned sets after short time smearing fit in a strictly smaller cone in $D$ and can be rigidly translated into $E$. Use one Hermitian component with an excited vacuum column. Such a component exists by the square difference above and the [energy block construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). One can use a real even Gevrey time function given by the sum of two autocorrelations of bumps of nonzero integral, using a ratio of scales avoiding the countably many possible common nonzero Fourier zeros. Both Hermitian components with this smearing are invariant under the antiunitary time reflection $J$.

Let $X$ denote this symmetric insertion on the common domain and $y=(X-\omega(X))\Omega\ne0$. It belongs to the real local space of the smaller cone. Indeed one can use the bounded polar truncations of the closed insertion and their adjoints and take the relevant Hermitian part on the vacuum. In particular the function
$$
                   a\longmapsto \langle y,U(a)y\rangle
$$
is real on the open set of translations placing the smaller cone inside $E$. This is the real-space form of locality. The function cannot vanish throughout that set. It is the boundary value of the positive-energy Fourier transform of a finite measure, and vanishing on an open set implies vanishing at zero by continuing successively in four independent timelike directions. Hence the normal real functional $B\mapsto\operatorname{Re}\langle B\Omega,y\rangle$ is nonzero on $M(E)_{\rm sa}$. Some spectral projection $P\in M(E)$ has a nonzero pairing. Since $Jy=y$ and $E$ is time-reflection invariant one can first take the even part of a self-adjoint witness, then take a spectral projection, obtaining $JPJ=P$.

Thus $P\in M_R$ commutes with $M(D)$ and every exterior observable. With $z_P=(P-\omega(P))\Omega$,
$$
 \int_0^\infty \operatorname{Re}\langle z_P,H T(s)X\Omega\rangle\,ds
                =\operatorname{Re}\langle P\Omega,y\rangle\ne0 .
$$
This follows directly from the finite complex spectral measure and vacuum uniqueness. The real-time-smoothed insertion uses the boundary values after the positive-time limits. There is no change of a singular microscopic contour into a time-zero operator.

The same $P$ detects a bounded graph observable. The real functional $A\mapsto\operatorname{Re}\langle z_P,A\Omega\rangle$ is nonzero on the smaller cone by the preceding pairing and real local membership of $X\Omega$. The self-adjoint polynomials in the generating bounded graph entries are ultraweakly dense there. Use an even part and an even smooth time smearing with sufficiently short support to keep a nonzero pairing in $D$. For this bounded probe the integrated scalar is exactly (98), with the two separately heated projected vectors.

Finally $P$ is not central. The one-sided translation proof of [Proposition 34](../../../FACTORIALITY_4D.md#L1975) would force a central element belonging to that proper cone to be scalar. The comparison applies to any proof that uses membership in $M_R$ but only invokes commutation for the specified insertion and its neighbourhood. It does not preclude a simultaneous identity involving all interior insertions.

## Simultaneous commutation above any fixed size

Let $N_\rho\subset M_R$ be generated by all the graph entries in the original assignment with declaring spatial radius $r\geq\rho$, including every placement and boost allowed by $O_R$. Here $0<\rho<R/8$. This includes in particular every loop of minimal enclosing radius at least $\rho$ with any admissible assignment. The distinction between declared and minimal radius matters for smaller loops.

Put $d=\rho^2/(16R)$ and let $E$ be the upright cone of radius $d$ centred at $(0,(R-2d)n)$ for a fixed spatial unit vector $n$. Then
$$
                         M(E)\subset M_R\cap N_\rho' .             \tag{4}
$$
This follows directly from the [strict-margin estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1379) and the [commutation of the two algebras in that estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1456). Take spatial coordinate $x$ along $n$ measured from $Rn$. For each generator of $N_\rho$, boost about that origin along $n$ by $\beta$ making the normal component of its future time direction zero. Let $\eta'$ denote its rapidity in the new frame. Its original time component is $\cosh\beta\cosh\eta'<R/(2r)$ by the two assigned tips. Because those tips were in $x<-|t|$, every transformed centre satisfies
$$
  -x'-|t'|>2r\cosh\eta'=re^{\eta'}+re^{-\eta'},\qquad
  re^{-\eta'-|\beta|}>r^2/(2R)\geq 8d .
$$
Use the shifted plane $x'=-4d e^{|\beta|}$. The first generator meets the strict left-hand margin. Every centre in $E$ has $x'-|t'|>-3d e^{|\beta|}$. If a generator in $E$ has declared radius $b$ and original rapidity $\gamma$, its two tips give $2b e^\gamma<d$ by taking the null coordinate along its spatial velocity. Its transformed margin cost is at most $b e^{\gamma+|\beta|}<d e^{|\beta|}/2$. Hence it meets the right-hand margin. The same boost and plane work for the entire second algebra for each fixed first generator. This proves (4).

One can keep a single bounded, time-smooth $X$ fixed while sending the size floor to zero. Fix $\rho_0<R/8$, put $\rho_j=2^{-j}\rho_0$ and use the corresponding $E_j$. For each $j$ take the preceding square argument with a tiny unboosted square at the origin and a time support so short that its small assignment fits in a translate of $E_j$ with clearance. It also admits the larger declaration $\rho_0$ centred at zero. The four graph entries are unchanged by this larger declaration. Thus the construction gives a projection $P_j\in M(E_j)$ and a bounded even self-adjoint smooth $A_j\in N_{\rho_0}$ strictly inside $O_{R/2}$ such that
$$
              \omega(P_j A_j)-\omega(P_j)\omega(A_j)\ne0 .
$$
Here one first takes the bounded observable in the algebra of the tiny smeared square and its conjugate, by the same polar truncation argument, and then uses a sufficiently short even time smearing. Rescale $A_j$ by a positive constant making the norms of its time derivatives of orders zero through $j$ at most one. For $|w|<1$ put $X(w)=\sum_{j\ge 0} w^j A_j$. This is norm analytic and smooth under time translation. For each $j$ the covariance with $P_j$ is not identically zero, by its coefficient of degree $j$. Choose one real $w\in(0,1)$ off the countable union of the zero sets.

Consequently for this fixed $X=X(w)$ and every $0<\rho\le\rho_0$ there exists $P\in M_R\cap N_\rho'$ with nonzero integrated scalar in (98). Take $j$ with $\rho_j\le\rho$, since $N_\rho\subset N_{\rho_j}$. No uniform lower bound on this response is asserted. These projections are not central in $M_R$. In particular a proof of an exact zero at every fixed positive size floor followed by passage to zero size is impossible, even with the full set of permitted placements at that floor. The argument does not put any single $P_j$ in the commutant for all sizes.
