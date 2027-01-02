# A Local Comparison in Infinite Volume from Spatial Loops

This is a further argument for the [infinite-volume algebra question](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md). We keep the notation of that note, [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317) and [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2602). In particular the representation is the full periodic reflection representation of I before its restriction to the Wilson vacuum sector. Take a nontrivial real character, for instance the normalised adjoint character, in the original choice of representations. Use $\Lambda_*>2$.

## 1. Statement

**Claim relative to P and I.** There is a six-dimensional real subspace of the nonconstant weight-four labels, using fixed finite parts, whose time-smeared fields are affiliated with the Wilson local algebra in any double cone containing the time support at the specified spatial point. We take compact Gevrey smearings as in I. The statement also holds on the Wilson vacuum sector. The subspace can depend on the limiting choice of bases. We make the comparison before any further finite change of tensor convention. All statements about rank are modulo the identity, and a fixed invertible change preserving the filtration transports the resulting subspace. We do not identify it with six particular classical components.

The ingredients are the projection estimate of P with a moving end, proved in [Sections 5–6 of the other note](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#6-a-growing-energy-window), and a version of the width estimate of I uniform for a finite set of shrinking spatial templates. Both are needed. Convergence with fixed Euclidean margins by itself does not give affiliation of the Minkowski fields.

## 2. Six Spatial Contours

Let $s(C)$ be the signed area vector in the six coordinate planes. At weight four the nonconstant readings form the full space of symmetric matrices on these six coordinates. The only colour pairing is the metric. By [P, Section 5.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L808) a reference-divided real character, closed a fixed number of levels after its measurement scale, has bounded rooted norm and quadratic reading tending to
$$
-\frac{\kappa_\pi}{2}L^{4c}s(C)s(C)^t .
$$
The reference division differs from the cover division by a factor tending to one. At this weight the reading by substituting linear Maxwell solutions is precisely the affine curvature reading, up to a fixed identification. The only positive grade used is the homogeneous linear potential modulo gradients. Its sampled potential has the same constant curvature, and the change to tree gauge adds a gradient.

Use three spatial squares for the three diagonal entries in the symmetric square of the spatial two-forms. For any two different spatial coordinate planes, choose the common direction $i$ and denote the others by $j,k$. Start with a square of side one in the $ij$ plane and choose an interior subinterval of its outgoing $i$ side of width $w$ in $[1/4,1/2]$, with endpoints in $\mathbb Z[1/L]$ and distance at least $1/5$ to both corners. Replace this subinterval by a parallel segment at height $\delta>0$ in direction $k$ and the two connecting segments. Choose $\delta$ in the same group, small enough below. The area vector has just the two entries of moduli $1,w\delta$. Subtracting the diagonal terms isolates the required mixed entry. There are three such mixed entries.

To check the chord–arc bound, on the modified side an arc meeting only one vertical segment has at most two monotone coordinates. An arc meeting both has longitudinal displacement at least $w$ and length at most that displacement plus $2\delta$. For an adjacent side, use the route through the shared corner. Its length without the detour is at most twice the maximum-norm displacement. If the detour contributes extra length, the longitudinal displacement is at least $1/5$. For the opposite side use the half perimeter $2+\delta$ and distance at least one. All other pairs obey the original square bound using the unmodified sides or the half perimeter. Hence taking $\delta$ sufficiently small gives the required allowance. Clear all denominators by one common dilation.

Complete these six dyads to a basis with fifteen further coordinate contours, which need not be spatial. For completeness, the dyads of admissible contours span the full symmetric square. In the two-switch layout of [P, Section 22.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2782) the four area vectors are $s,s+v,s+w,s+v+w$ with $v,w$ nonzero multiples of the two prescribed coordinate two-forms. The alternating sum of their dyads is $vw^t+wv^t$. Together with squares this proves spanning at every allowance greater than two. Extend the independent six by ordinary basis selection. These extra contours are used only in proving the lower bound on the coefficient map.

## 3. A Lower Bound Modulo the Identity

Use one fixed progression $q=f+nk$ of closure grids and absorb the common $c$ into the templates. Put $a_1=M^{-4-1/4}$ and $b_1=M^{4+1/8}$. The column of the twenty-one marks and one is initially a graph over all the weight-four readings with bounded slope, uniformly for large $q$ and sufficiently late microscopic cutoff at each $q$. Indeed the nonconstant block has an invertible limit by Section 2, the constants are bounded and the remaining rooted norms are bounded.

Here is the order of the choices in using [P, Section 7.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1056). At weight four the only physical coordinates are the constant and the quadratic form on constant curvatures. The constant column maps to itself. On quotienting by constants no higher physical grade remains. Take the stable multiplier and the multiplier of the full level norm small for these finitely many initial sections. At this fixed choice the error from the integrated step tends to zero uniformly as the minimum grid index increases. The deterministic affine reading is exact, and the leading controls vanish on the sampled solutions. To be explicit, write $S$ for the section normalised by its full reading, including the constant column. At the initial grid the inverse reading matrix has a fixed bound because the limiting area dyads form a basis. The remainder of $S$ has only stable coordinates and the full level norm, so their common multipliers can first be taken small. Make the slope at most a fixed $B$ for both starting families. The diagonal inverse on the physical coordinates costs $M^4$, and the stable bound $a$ satisfies $a b_1<1$. Hence we can choose the perturbation size $\varepsilon$ with $M^4\varepsilon(1+B)<1-M^4/b_1$ and $(aB+\varepsilon)b_1\leq B$. The first inequality gives the physical inverse bound and the second returns the slope bound. Increasing $f$ and then taking sufficiently late cutoffs at every fixed $q$ realises this choice. The microscopic column at $q$ uses the finite-depth argument of P, Section 7.5. This uses the same scalar history and the same linear controls. For a previously fixed physical prescription, changing the comparison end or the controls is allowed by [P, Section 24.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3205).

Let $I_q$ be the initial reading matrix of the twenty-one loops and the constant, $D_i$ the successive maps of those readings on the propagated loop section, and $P_{K,f}$ the reading matrix of the calibrated polynomial column at $f$. With bars denoting passage to the quotient by constants, the twenty-one column matching map is exactly
$$
\overline P_{K,f}^{-1}\,\overline D_{k-1}\cdots\overline D_0\,\overline I_q .
$$
All the matrices are at the same cutoff and on the same scalar history. At every step the physical inverse has norm at most $b_1$. Since the constant line is mapped onto itself, the inverse on the quotient has the same upper bound in the quotient norm. The physical reading map at $f$ on the calibrated polynomial column and its inverse have fixed bounds. It follows that the map $V_{q,K}$ taking loop coefficients to the nonconstant coordinates of the matched polynomial satisfies
$$
\|V_{q,K} z\|\geq c b_1^{-k}\|z\|.
\tag{1}
$$
This holds first for twenty-one coordinates, then on restriction to the six spatial columns. We may use the reference-divided insertions since the change from the cover divisors and its inverse are uniformly bounded. The full matched coefficients grow at most exponentially in $k$, by the fixed bound per step.

At each fixed $q$ take the same cutoff cluster values as in the other note, for the entire finite matrix. Write $V_q$ for the resulting $21$ by $6$ matrix and $c_q$ for the row of constant coordinates. Choose
$$
R_q=(V_q^t V_q)^{-1/2},\qquad
U_q=V_q R_q .
$$
Then $\|R_q\|\leq C b_1^k$ and $U_q^t U_q=1_6$. Pass to a subsequence of the closure indices with $U_q\to U_*$. Its columns are still orthonormal. For each unit coordinate $e_i$ in $\mathbb R^6$ form the spatial insertion
$$
X_{q,i}=\sum_{\alpha=1}^6 (R_qe_i)_\alpha W_q(C_\alpha)
               -(c_q R_q e_i)1 .
\tag{2}
$$
The coefficient of the identity in (2) is only a numerical subtraction. The target field is the weight-four column applied to $U_q e_i$, with no identity coordinate. All claims about insertions use finite linear combinations, so there is no multiplication of coincident loops.

By (6) of the other note in its quantitative form before taking the distance, for each fixed $a>0$ one has
$$
\|B_a(X_{q,i})-B_a([U_qe_i])\|
 \leq C_a(a_1 b_1)^k .
\tag{3}
$$
The notation $[v]$ means the full calibrated polynomial column applied to $v$. In the time direction used here the six spatial templates are fixed by time reflection and the chosen real character is self-conjugate. Adjointing (3) gives the corresponding limit for the reflected polynomial. The weight-four rank estimate in [P, Section 13.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1979) gives nondegeneracy modulo constants. In particular the six limiting forms are independent modulo constants as tested on the vacuum with positive time margins.

## 4. A Uniform Width Estimate for (2)

Set $u=1$ in the estimates. We prove
$$
\log\big(1+\|B_a(X_{q,i})\|\big)\leq C a^{-3}(1+|\log a|),
\qquad 0<a<1/2,
\tag{4}
$$
with a constant independent of $q,i$ along the chosen subsequence.

**Margins larger than the contour scale.** Take $a$ sufficiently small and $a\ge C_0 h_q$, where $C_0$ is a sufficiently large fixed constant. Choose $j$ on the common grids with $B h_j\leq a<MB h_j$ as in (7) of the other note. We can arrange $j\geq f$ and $q-j$ larger than the required fixed number of steps. Pad by the remaining free times. Applied to (2), the estimate for the difference before taking distance costs at most
$$
C(1+j)^\epsilon b_1^k a_1^{(q-j)/n}
\le C(1+j)^\epsilon b_1^{(j-f)/n}.
$$
This grows at most polynomially in $1/a$. The field $[U_qe_i]$ has the same type of bound by (10) of the other note and the fixed finite-dimensional norm. For $a$ bounded away from zero use (3) at a fixed smaller margin and contractivity.

**Margins comparable to or smaller than the contour scale.** Now $a<C_0 h_q$. We check the uniformity which does not follow by applying [I, the width bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1274) separately to infinitely many contours. All coefficients in (2) cost at most $\exp(C(1+q))$ and $q\le C(1+|\log a|)$. It remains to treat a single reference-divided template. Reduce the time interval to a native width comparable to $a$ by padding. Use a spatial cell of fixed size containing all the translated templates with a common margin and the same fixed large final cube as in the proof in I. The number $N$ of reflected copies in that cube is comparable to $1/a$.

Take the working mesh $h_e$ a sufficiently small fixed multiple of $a$ up to rounding to the common grids, with $e\ge q$. This is possible uniformly for $a<C_0 h_q$. All nonincident separations and corners within one template have positive fixed clearances in template units, and the different copies have time or spatial separation at least a constant times $a$. Thus the packing constants in [I, lines 2412–2427](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2412) are uniform. The number of terminal sites is $O(a^{-4})$ and the number of slots at most $C N(1+h_q/a)$. These are bounded by the counts used in [I, lines 1285–1291](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285).

For the comparison of divisors, use the cover divisor at $q$ divided by the reference mean on $T_0$. This is bounded by [P, equation (9.4)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1333). Moving the cover stop from $q$ to $e$ costs at most $C(1+h_q/h_e)$ in the logarithm per contour by summing the numbers of slots geometrically, with the fixed bound on each log factor. The passage from cover to fixed final cube at $e$ costs at most this order by the period estimate of I. This comparison uses only the individual contour. The reflected copies are first integrated as a joint list at $e$, where they are separated. There is no use of the coarser stop $q$ for their joint expansion.

The terminal upper and lower bounds in I now cost at most $C a^{-4}(1+|\log a|)$ in the logarithm before taking the $N$th root. The pressure multiplier is bounded. This proves (4), including the sum and constant in (2). All bounds are in the order of cutoff removal before volume, at fixed $q,a$.

## 5. Affiliation in a Double Cone

For $3/4<\alpha<\beta<1$ use the common domain $\mathscr E_\alpha$ and compactly supported Gevrey tests of order $1/\beta$ of [I, lines 1294–1315](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1294). At each fixed pair of energy bands the blocks of the forms in (2) converge in operator norm by (3) and $U_q\to U_*$. The same holds for their adjoints. Taking $a=(2+j+k)^{-1/4}/4$ in (4) and applying the integration by parts of I gives the common bound
$$
\|P_j\Phi_{X_{q,i}}(f)P_k\|
\le C_f\exp\big(C_f(1+j+k)^\alpha-c_f|j-k|^\beta\big).
$$
Here $\Phi_{X_{q,i}}(f)$ denotes the linear combination on the common domain, with the identity term multiplied by $\int f$. The bound uses (4) for the combination itself. For any two vectors in $\mathscr E_\alpha$ it is summable after multiplication by their band norms. Thus their matrix elements converge to those of $\Phi_{U_*e_i}(f)$. For a fixed vector in this domain one also has norm convergence of the images. Indeed $(1+j+k)^\alpha\leq C(1+k)^\alpha+C|j-k|^\alpha$, so the second exponential is summable in $j-k$ and the remaining growth in $k$ is absorbed by the defining bounds on the vector.

Let $O$ be a double cone containing the compact time support at the chosen spatial point. For sufficiently large $q$ the assigned cones of all six spatial loops, including a common small interval of real time translates, lie in $O$ by [I, equation (9.7)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1322). If $D$ is in the commutant of the Wilson algebra of $O$, its weak graph identities for each of the six fields add on $\mathscr E_\alpha$. Pass to the limit in those identities, using norm convergence on $\mathscr E_\alpha$ for both fields and adjoints. There is no need for $D$ to preserve that domain in this passage. The identities hold also for $D^*$ and every sufficiently small translate of the time test. The approximate-identity argument in [I, lines 1334–1339](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1334) proves commutation with the graph entries of the limiting closure. Finite-energy vectors are a core for the polynomial operator, so this is the closure of Section 7 of the other note. This proves affiliation.

The Wilson vacuum subspace reduces the Wilson local algebras by [I, line 1480](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1480), hence also the graphs just obtained. The independent vacuum tests in Section 3 survive the restriction. More explicitly, if a linear combination of these fields acted as a scalar for every time test, all its finite energy blocks on the vacuum after subtraction of that scalar would vanish by approximation of the time delta function on each fixed band. Reinserting the heat factors would contradict the strictly positive connected reflected pairing. Thus the result gives nonconstant observables of polynomial origin on the Wilson vacuum sector.

## 6. A More General Sufficient Condition

The argument from (2) onwards also applies to any fixed finite family of spatial templates and any degree bound $D$ if the loop coefficient vectors $z_q$ satisfy both conditions below.

* Their norms are $O(M^{(D+1/8)k})$ with $k=(q-f)/n$.
* Their matched physical coordinates through weight $D$ converge, allowing the scalar part to be subtracted separately with cost at most exponential in $q$.

Indeed the moving-end estimate has $a_1=M^{-D-1/4}$, so $a_1 b_1<1$ still holds. The width proof and the argument with the graph commutant are unchanged. This gives a concrete finite-dimensional question at each weight. Which label directions can be reached with these bounds using spatial templates only? For the real squares and the squares with one displaced segment above, (1) supplies the required bounded right inverse on a six-dimensional image.

## 7. Where This Stops

The construction is in one spatial rest frame. It yields six independent directions in a space of dimension twenty-one and their linear combinations. It does not identify an individual limiting direction with the classically corresponding magnetic polynomial. In particular it does not convert every four-dimensional template of P into a spatial graph generator of I. For example the area dyad of a simple two-form annihilates the alternating four-index contraction. A conclusion for every local label requires more than the single-plane argument. No strict inclusion or equality of the full double-cone algebras is asserted.
