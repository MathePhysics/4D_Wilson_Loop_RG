# Polynomial Approximation of the Two-Square Measurements

This is a new argument for the quadratic measurements in [F, the two changes of path](YM4_Factoriality/YM4_Factoriality.tex#L1883). The inputs beyond F and the four main manuscripts are the polynomial construction [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1885) and the calculations in [the joint ultraviolet limit](OPE_UV_MOMENTS.md) and [the extraction estimate](OPE_UV_EXTRACTION.md). Those calculations and the extension to varying contours below are working proofs. We only need two separated slots in the reflected comparison, including one point against one contour. We never multiply two paths along a common connector.

## 1. Which vectors are being recovered?

Work in the selected space of [the factoriality note](POLYNOMIAL_FACTORIALITY.md). Set $a=a_j=uL^{-j}$, use units $u=1$, and fix two disjoint translated square families as in F. Take smooth real probability weights on the two small spatial translation boxes, independently. Both the squares and the whole connector pattern have bounded size in units of $a$. Take the four routes with the mixed signs and common connectors. Use the path averages, offsets, common translation and the normalisation $-2X_l/c_\pi$ of [F, lines 1843–1897](YM4_Factoriality/YM4_Factoriality.tex#L1843), multiplying the mixed difference by $1/2$. Use a nontrivial character and real parts. Finally subtract the expectation. Denote this real Euclidean random variable by $G_j$. In particular, centring constants of the individual alternative paths do not matter. The strength may first be taken along a cutoff extraction at fixed $j$. Section 3 identifies its asymptotic multiplier.

In F's notation $a_l=a/B$, $B\asymp j^\kappa$ with sufficiently small fixed $\kappa>0$, $B_*\asymp j^{69/100}$, $\gamma=B^{-1/20}$ and $\epsilon=\gamma^{1/200}$. The individual observations need not be at the same time. Translate the whole table by a common positive time $b_j=O(\epsilon a)$ large enough that every time is strictly positive. Use compatible displacements. Its physical column is
$$
 v_j=[\tau_{b_j}G_j]
     =\sum_\alpha c_{\alpha j} T_{b_j+t_{\alpha j}}
                (Y_{\alpha j}-\langle Y_{\alpha j}\rangle)\Omega .
 \tag{1}
$$
Here $Y_{\alpha j}$ denotes a time-zero real reading, the sum includes the choices of route, and $\sum_\alpha |c_{\alpha j}|=O(j)$ with the strength normalisation. One can initially retain the factor $X_l$ instead of $O(j)$. The bounds below only require polynomial growth until the strength comparison. We use exact readings, before the optional finite rounding of F.

For the polynomial graph algebra $N(O)$ let $K_N(O)$ be the real closure of its bounded self-adjoint vacuum columns. Write $O_r$ for the double cone of radius $r$ about the reference point of this pattern. The conclusion is
$$
 \boxed{\displaystyle
 \operatorname{dist}_{\mathbb R}\big(v_j,K_N(O_{a_j j^{1+\eta}})\big)
          \ \longrightarrow\ 0\qquad(\eta>0).}                     \tag{2}
$$
The squared norms of $v_j$ converge to the free variance of the centred inner product of the two smoothed magnetic currents. In particular this is a relative approximation when both spatial currents are nonzero. Any fixed finite list of the two-square tests works simultaneously. The proof uses a bounded polynomial weight for each fixed error tolerance, then takes the ultraviolet limit. It gives no fixed rate as the tolerance decreases.

There are three issues. The comparison at a positive **scaled** time distance must hold for the actual spread paths, the time displacement must be removable at the small scales of F, and complex Hilbert-space approximation must be converted into approximation by self-adjoint local operators.

## 2. Removing a small time displacement

For fixed small $t>0$ take $s_j$ an integer multiple of $a_l$ with $s_j/a\to t$. We first prove
$$
       \limsup_{j\to\infty}\|(1-T_{s_j})v_j\|^2
                              \le C t(1+|\log t|).                 \tag{3}
$$
Use the ordinary comparison cube first. By F's second-norm estimate at its equation labelled `eq:dot`, up to centring $G_j$ differs from $(l_1 A)\cdot(l_2 A)$ by $O(j^{-\alpha})$ in second norm. Here $A$ is the common reached field in scaled tree coordinates and $l_i$ the smooth spatial averages. Use the same joint history at times zero and $s_j$. The translation by a retained grid vector preserves all the subdivisions through $l$. The single-time estimates are estimates in this coupling, so the triangle inequality applies. Tree changes in the union of these two patches cost $O(P_jB^C/\sqrt j)$ in fixed moments by the small logarithm estimate used in [F, lines 1867 and 1911–1915](YM4_Factoriality/YM4_Factoriality.tex#L1867). For the leading terms only closed currents occur, so linear changes of gauge cancel. Choose $\kappa$ small after these fixed losses, as in F.

In the Gaussian reference calculation the difference of a contraction upon shifting one row by $s_j$ costs at most $C t(1+|\log t|)+o(1)$. Indeed the currents have coefficients $O(B^{-2})$ on $O(B^3)$ spatial links. The change of the kernel is bounded by
$$
 C\min\{(1+|x|)^{-2},(s_j/a_l)(1+|x|)^{-3}\}.
$$
The sum in one link variable to distance $CB$ is $O(B t(1+|\log t|))+o(B)$ by splitting at $s_j/a_l$. Sum the other link and include the two coefficients. The original contractions are bounded. Expanding the square of the difference of the two products, all unchanged terms cancel. The joint fourth-moment comparison of [F, the graph calculation](YM4_Factoriality/YM4_Factoriality.tex#L1867) leaves an $o(1)$ error. This gives (3) in ordinary probability norm for the difference of the raw tables.

### Passage to the selected probability

Here the ordinary second-norm estimate alone would not justify a change of law. We give the moment check. On the comparison cube every unscaled $Y_{\alpha j}$ has bounded fourth moment by [F, lines 1724–1740](YM4_Factoriality/YM4_Factoriality.tex#L1724), since $N=O(B_*)$. The same bound applies to the reflected root of $|Y_{\alpha j}|^4$ in one fixed large cell. To see the latter, expand four independent graph choices in each reflected cell. For fixed choices cut in the three spatial directions as in F. There are at most four arms together in each through piece of a copy, and the six pairs in that copy give exactly the same stopping rule. Place the copies by a tiling with fixed margins and the starting grid aligned. Only empty boxes join the different copies. The end and through estimates are unchanged since their reflected arrays are formed separately on each piece. For each copy the resulting exponential of the occupation sums and turn costs thus has the same bound as in F. Integrate separately in the path parameters of each copy. Equivalently use the same parameters for corresponding paths and the fixed multiple of the logarithmic weights allowed by the occupation estimate. The fixed number of reflected cells changes only the constants. Coarser numerical divisions cost $O(B_*P_j/j)$ in the log. The cell inequality now bounds the selected fourth moment too.

Consequently both fourth moments of the translated difference of raw tables grow at most polynomially. All supports fit in a box of radius $Ca_j$ for $t<1$. Apply [the shrinking-box comparison](POLYNOMIAL_SELECTED_MEASUREMENTS.md#1-comparison-on-a-shrinking-box) to the square of that difference, first clipped and then using the fourth moment. It costs $o(1)$. At each fixed $j$ the raw path functions have the representatives of [F, lines 1790–1794](YM4_Factoriality/YM4_Factoriality.tex#L1790). Taking reflection columns is contractive from probability second norm by Cauchy–Schwarz and reflection invariance. This proves (3) in the selected Hilbert space. This part is where the averaging of the square translations is essential. The proof does not give (3) for a sharp polygon.

## 3. The Gram comparison at a fixed scaled margin

We describe the details of the extension of the [joint limit](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). Fix $t>0$ first. The time displacements inside $T_{s_j}v_j$ are now $a(t+o(1))$. Let $z_j(P)$ be the vacuum column of the real Euclidean polynomial in the scaling basis of [Section 2 of that calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop) at time $a$ and spatial position zero. We claim that for any fixed finite weight bound the Gram matrix of
$$
                T_{s_j}v_j,\qquad z_j(P)
 \tag{4}
$$
converges to that of the corresponding free columns. For the first column the free vector is
$$
 u(t)=\sum_{a'=1}^{\dim\mathfrak g}
               h_1^{a'}(t)\odot h_2^{a'}(t),                        \tag{5}
$$
where $h_i$ is the transverse one-particle wave of the averaged oriented square current at time $t$, and $\odot$ denotes the creation product with Wick inner product. The colours are orthogonal copies. Subtracting the vacuum expectation removes the internal pairing.

### Geometry and individual divisions

Take the same intermediate grid as in the joint limit, $R=a_j/a_p\asymp(\log j)^4$ and $g=X_{K,p}^{-1/2}$. In a mixed Gram entry there is one loop and one point, in a loop Gram entry there are two loops in opposite halves. They have positive scaled separation. Within one term of an integral there is just one path per loop. Each has boundedly many underlying arms of bounded length and positive minimum length and nonincident clearance in scaling units. The graph perturbations of size $O(a_j/B_*)$ are $o(a_p)$. The offsets and the translation parameters may move the corners by more than $a_p$. Round the moved corners themselves. No rate relative to $a_p$ is required of the common translations.

Choose bins as in [F, lines 1561 and 1748](YM4_Factoriality/YM4_Factoriality.tex#L1748). There are $O(R)$ slots at $p$ with bounded lengths in grid units. The linear current of the endpoint transports equals the rounded polygon current plus $O(R)$ exponentially local curl rows. Here is a verification which also covers rounding ties. In each bin subtract the current of a bounded coordinate path between its actual two rounded endpoints. The difference annihilates gradients by endpoint covariance. It is an exponentially local sum of elementary curls by tree filling. The short paths may be chosen to go first to the corresponding point on a common rounded straight arm, then along it, then to the next actual endpoint. The auxiliary connectors cancel in the complete sum. At a turn use the same rounded corner for both arms. The longitudinal projection bounds the multiplicity, independently of the phases of the roundings. This is the same replacement as in [F, lines 1861–1867](YM4_Factoriality/YM4_Factoriality.tex#L1861).

Use the auxiliary cover divisor through $p$ and the flat closed response of [the scalar calculation](OPE_UV_MOMENTS.md#3-the-scalar-quadratic-term-of-a-contour). The latter is $1+O(RP_j/j)$ by the singleton and nonsingleton bounds of F. The logarithm of the remaining ratio to the division in the measurement is $O(RP_j/j)$ by summing slot counts down to the template stop. Period changes from F's calibration cube have an exponentially small tail by I, Proposition M.6(ii), since the cube has a polynomially large number of template spacings. The correction is path dependent. Centre each integrand **before** dropping a ratio tending to one. Explicitly for a real scalar multiple $b_f$ of a variable $V_f$ use $b_f(V_f-\mathbb E V_f)$. For a complex scalar apply the same identity before taking real parts. The $L^2$ norm at fixed scaled **reflection margin** of each normalised centred term is bounded by the Gram calculation with the auxiliary division below. No small error is multiplied by an uncentred divergent constant.

The common scale factor $X_l/X_{K,p}$ tends to one since $|l-p|=O(\log j)$, the strength increments are bounded and $X_{K,p}\ge j(\log j)^{-C}$. The choice $c_\pi$ in F is $\kappa_\pi$ of the joint limit in the same colour metric. If one uses a different fixed reference for the strength, keep its known scalar in (5). All statements about distance are unchanged by a bounded common scalar.

### The two-slot calculation

For clarity, these are the uniformities needed in using the joint calculation, with $h=\log p$.

1. On the passing set, the incidence norms of all nonsingletons through any one slot are $O(P_j/j)$ with a spare exponential by [F, lines 1563–1569](YM4_Factoriality/YM4_Factoriality.tex#L1563). Singletons equal one at identity. Their derivatives are local with uniform exponential tails. In a flat frame the trace has no invariant linear term. Its quadratic coefficient is the square of the sum of singleton derivatives plus the local log determinant terms, with the trace and factor of [equation (6) of the joint limit](OPE_UV_MOMENTS.md#3-the-scalar-quadratic-term-of-a-contour). The log determinant Hessian kills gradients in each argument by endpoint covariance and simplicity. Thus the two-curl estimate there applies also to the present rounded bins. On the field ball with scaled logs at most $h^C$ the Taylor remainder after scaling by $g^{-2}$ is $O(g h^{C'})$. Indeed the expansion on a link-log ball of radius $c/R$ costs at most $\exp(CR(c/R+P_j/j))$ by the slot sums. Cauchy on that ball gives the estimate. Subtract the infinite-grid self-contraction of the **whole** quadratic term before estimating the cross pairings.
2. The cross-covariances are between objects at least $c_t R$ apart. Replacing a polygon current by the curl correction costs $O_t(1/R)$ after the sums, by one extra derivative of the sampled Newton kernel. The closed currents of the moved polygons converge in these cross pairings uniformly. The supporting segments have bounded lengths, their endpoint errors in scaling units are $O(1/R)$ and the kernel and the needed derivatives are smooth off the diagonal. The point slot is on the retained grid and has exactly the Wick reading of [the scaling basis](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). There is no need for a mixed off-grid point estimate.
3. For the terminal integral use the translation average on a compatible cell of side $B_0 a_p$, $B_0\asymp h^b$ with $b$ sufficiently large. Translate whole patterns by grid-$p$ vectors. Use $m\asymp h$ reflected copies after shortening. Each term has $O(mR)$ slots. In the weighted disjoint-set sum the slots untouched by connecting entries cost at most $\exp(CmR(P_j/j+g h^C+e^{-c h^{10}}))=1+o(1)$, by [the extraction estimate](OPE_UV_EXTRACTION.md#1-the-estimate-at-a-fixed-terminal-field). A cross entry costs $e^{-c_tR}$ before extraction of all normalising factors of cost at most $e^{O(h^2)}$. The geometric bounds in items 1–2 are uniform over the sampled paths, so the [terminal Gaussian estimate](OPE_UV_MOMENTS.md#5-the-last-integral-for-any-fixed-moment) gives a reflected root tending to zero for the translation average minus the free answer. One uses its estimate for each fixed pattern before integrating the paths. The tree supports of the approximating polynomials and of the plane-wave tests still fit in boxes of side $C R$ up to the summable tails. Neither the number of available offsets nor the cardinality of the family of polygons enters the root.

### Why the same comparison holds in the selected state

The inputs above may be unbounded in the microscopic limit. We spell out the distinction from the total variation argument of Section 2. At a fixed $j$ the raw normalised forms are bounded functions at each finite cutoff. Their reflected roots are bounded in the cutoff limit at fixed positive clearances, using [I, Proposition M.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2416), the fixed-$j$ polynomial cell bounds and separate subcells in time for the two slots. To translate the whole pattern at fixed $j$, change variables so the displacement lands on F's preparation instead. The difference of the two exterior weights is bounded by $C_{m_0,r_0,\delta}D/W$ at fixed preparation parameters in [F, line 144](YM4_Factoriality/YM4_Factoriality.tex#L144). Here $m_0,r_0$ are the preparation indices, $D$ bounds the displacement and $W$ is the averaging width of the preparation. The normalising mass is bounded below at fixed $\delta$. Use trace Hölder on a central interval containing the pattern. The kernel of the exterior difference is dominated in absolute value by this supremum times the empty exterior kernel. To use this domination for the conjugate Schatten exponent near one, keep the preparation in its distant **separate** time intervals as follows.

Expand the fixed product of averages with one translated difference by telescoping. Translating a uniform box of mesh displacements changes its weights by total variation $O(D/W)$, with an additional bounded factor for rounding. Anchor the translations on the corresponding whole packets, as in F. If one displacement is shared within a product, use the translated integration variable for the entire group. Each summand after expansion has a bounded number of bounded local factors at distant times with total absolute coefficient $O_{m_0,r_0,\delta}(D/W)$. Overlapping factors may be grouped in one interval. Each such interval has normalised Schatten factor bounded by the product of its suprema by the even-power reflection formula. Empty intervals cost one. Thus the error tends to zero with the exterior average at fixed $j$. This argument does not require a bound on the first absolute moment of the divided central words.

Apply [F's cell estimate](YM4_Factoriality/YM4_Factoriality.tex#L148) first in a fixed large cell to the resulting average minus the desired scalar. Place its small compatible cell as a subcell. In the large reflected array use the small-cell chessboard inequality with empty cells everywhere else. There is one occupied subcell per large cell. Taking the large-cell root leaves **one** small-cell root, with no dilution of its exponent. Shortening the latter gives exactly the estimate in item 3, including the bounded pressure multiplier. The fixed-cell constant in F is independent of $j$. Thus the selected expectation of the centred test tends to zero. This applies to the two-slot test and the singletons. It identifies the limit after subtracting the true selected means.

At fixed $j$ the point probes in this calculation represent the calibrated columns in the selected space. Indeed compare their microscopic columns with the loop representatives in [P's interval approximation](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417) inside a fixed positive margin. The reflected cell error controls the selected norm by F's cell bound with the two halves separated, placing a smaller subcell about each point. The approximants have the stated selected limits by [I, lines 1627–1632](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1627). A mixed pairing with a path average follows by Cauchy–Schwarz at fixed $j$ using its finite reflected norm. No choice of the ultraviolet basis coefficients depending on the selected character is required.

We now have uniform convergence for the two placements in each Gram entry at fixed $t$. Integrate and take the sums of the alternatives **after** the one-slot normalisations. Their remaining weights have bounded total absolute mass. Offsets tend to zero and the smooth translation sums converge. In the free symmetric tensor product,
$$
 \tfrac12\big((u+b+c)^{\odot2}-(u+b)^{\odot2}
              -(u+c)^{\odot2}+u^{\odot2}\big)=b\odot c .
$$
Thus the long connecting paths cancel. The two independent translations factor in this expression, giving exactly (5). This proves the Gram comparison for (4). In particular the limit does not require identifying the microscopic frames as operators on the physical Hilbert space.

## 4. Real local polynomial approximants

For each fixed $t>0$, (5) is approximable with arbitrary accuracy by **real Euclidean** point columns of magnetic curvature jets at $(1,0)$ in scaling units. To verify this, take the spatial Fourier transform in transverse polarisation. A magnetic curvature component contributes a transverse cross product with $i\mathbf k$, and a derivative contributes $i k_i$ or $-|\mathbf k|$. The square circulation is the surface integral of that curvature, with the factor $e^{-t|\mathbf k|}$. The spatial averaging weights are real. In one-particle norm the translates of the curvature wave are real analytic in the four real coordinates for strictly positive time, by the exponential factor and the measure $d^3\mathbf k/(2|\mathbf k|)$. A continuous real linear functional vanishing on all derivatives at $(1,0)$ thus vanishes on all positive-time translates and their surface integrals. This proves real density for these waves. Approximate both legs and contract their colours with the invariant metric. This gives Wick quadratic polynomials of finite weight in P's quotient. The *same* approximation applies in each colour. The argument does not need operators with free colour indices in the interacting theory.

By the finite Gram convergence in Section 3, for every $\delta>0$ there is a fixed finite real combination $z_j$ of the point columns such that
$$
          \limsup_j\|T_{s_j}v_j-z_j\|\le\delta .                     \tag{6}
$$
The remaining step is localisation. A positive Euclidean time displacement is not a real time test in the double cone.

### Parity and energy estimates

One may split each real label at finite $j$ into even and odd parts under reflection of Euclidean time about its insertion. This splitting preserves the full finite filtration. It is uniformly bounded in the scaling basis at each fixed weight bound. Here is a way to check this without assuming an exact symmetry of the numerical calibration in that basis. At separation $2a_j$ take the unreflected matrix $G_j^{\rm pt}$ of two point columns and the reflected matrix $H_j^{\rm pt}$, including the identity. If $R_j$ is the matrix on label columns of reflecting a real stencil, then
$$
       H_j^{\rm pt}=R_j^t G_j^{\rm pt}.
$$
The same two-slot calculation gives the unreflected free matrix and the free reflected matrix. In applying it to reflected probes one can use the reflected tree coordinates at that site, as in [P, lines 1911–1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1911). The free reflected matrix is positive definite, and the free unreflected one differs from it by the invertible free reflection. Thus $R_j$ converges to the free reflection. The constant may be removed separately throughout. On the nonconstant centred columns use the quotient by constants, since the expectation is invariant under time reflection. For a reflected component this gives the usual dagger sign on the common domain, by the reflection construction of I and P.

Let $w_j$ be the time-zero vacuum column of one such centred parity component, understood band by band. Then $T_a w_j$ is its point column at time $a=a_j$. We need two bounds.
$$
 \begin{split}
   &\|P_l w_j\|\le C(2+l)^m,\qquad P_l=\mathbf1_{[l,l+1)}(H),\\
   &\lim_{\zeta\downarrow0}\limsup_{j\to\infty}
           \|\mathbf1_{[0,\zeta/a]}(H) w_j\|=0 .                    \tag{7}
 \end{split}
$$
For the first use the **periodic** reflection norm of $T_a w_j$ before selection. It is bounded by the polynomial two-point calculation. Heat to a fixed physical height $a_0>a$ where the full fixed calibrated Gram matrix is strictly positive by [P, Section 13.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1992), including the identity by the connected bound on the quotient. Thus the coefficients of these scaled labels in that fixed physical basis are uniformly bounded. Subtracting the selected mean preserves the bound, by the selected norm at $a$ and vacuum invariance. The [point-field energy bound](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#7-real-time-and-global-cyclicity) transfers to each state and gives the first estimate. This argument does not require lower bounds on the fixed-scale Gram matrices in every vacuum.

For the second estimate, fix an arbitrarily large integer $A$ and bound the norm by $e^{A\zeta}\|T_{Aa}w_j\|$. The latter heat norm tends to its free value by the selected point calculation at fixed scaled height $A$. This value tends to zero as $A$ increases, since the centred free vectors have no vacuum part and all their remaining weights are positive. Take the limits in the order $j$, $\zeta$, $A$.

### Replacing heat by real time tests

For each fixed $\zeta>0$ use real smooth spectral multipliers $m_\pm(u)$ which equal $e^{-u}$ for $u\ge2\zeta$, vanish on $|u|\le\zeta$, and are respectively even and odd. Construct the positive branch with a compact transition of Gevrey order $1/\beta$ where
$$
       \max\{3/4,\ (1+\eta)^{-1},\ \alpha_{\rm dom}\}<\beta<1
$$
and $\alpha_{\rm dom}$ is the exponent of the common field domain. Use an allowed test order, taking $\beta$ larger if necessary. Choose inverse transforms $f_\pm$ with $\int f_\pm(s)e^{isu}\,ds=m_\pm(u)$. The even test is real and the odd test is purely imaginary, precisely the coefficients needed to smear symmetric and skew-symmetric fields to symmetric ones. The positive-frequency error of $m_\pm(aH)$ on $w_j$ is at most twice the second norm in (7) with $2\zeta$.

For each fixed derivative order $k$, $|f_\pm^{(k)}(s)|\le C_{\zeta,k}e^{-c_{\zeta,k}|s|^\beta}$. Indeed the $n$th derivative of $u^k m_\pm(u)$ has first norm bounded by $C_k R_k^n(n!)^{1/\beta}$ by the fixed transition and exponential tail. Integrate by parts optimally. The inverse transforms themselves are analytic on a strip about the real axis by the exponential spectral tail. In real time replace $a^{-1}f_\pm(s/a)$ by
$$
      a^{-1}f_\pm(s/a)\,\chi\big(s/(a j^{1+\eta})\big)
$$
with $\chi$ real Gevrey, supported strictly inside $(-1,1)$ and one on $[-1/2,1/2]$. For any fixed integer $k$ the error in the Fourier multiplier is bounded by
$$
 C_{\zeta,k}(1+a|E|)^{-k}
             \exp\big(-c_{\zeta,k} j^{(1+\eta)\beta}\big).
$$
Use the previous estimate for the first $k$ derivatives outside $|s/a|\le j^{1+\eta}/2$. By the first part of (7) with $k>m+2$, the resulting vacuum norm loss is at most this stretched exponential times a fixed power of $1/a$. It tends to zero since $(1+\eta)\beta>1$. All constants here may depend on $\zeta$, which is held fixed until after the limit in $j$.

The resulting symmetric smeared fields are affiliated with $N(O_{a j^{1+\eta}})$. Their vacuum columns lie in its closed real subspace. For a closed symmetric affiliated operator $A$ with $\Omega\in\operatorname{Dom} A$, use $B_n=1_{[0,n]}(|A|)$ and $B_n A B_n$. These bounded self-adjoint operators belong to the algebra and converge on the vacuum in graph approximation, since $A B_n\Omega\to A\Omega$ and $B_n\to1$ strongly. Apply this to the parity components separately. The identity part is automatic.

Consequently the distance of $z_j$ to the real space in (2) tends to zero. Combine (3) and (6), first making $t$ small, then choosing the desired free approximation and then taking $j$ large. This proves (2). Smooth spatial translation averaging makes the magnetic currents smooth compactly supported spatial tests, so $u(t)\to u(0)$ in two-particle norm by dominated convergence. Equations (3)–(5) give the norm limit in Section 1. In Wick normalisation the limit squared is
$$
   \dim\mathfrak g\,
       \big(\|h_1(0)\|^2\|h_2(0)\|^2+
                     |\langle h_1(0),h_2(0)\rangle|^2\big)
$$
with one-colour norms. The real spatial weights give real inner products.

## 5. What this recovers

The conclusion is for F's **linear** quadratic measurements, including those across neighbouring sites after translating the two square families. It gives (2) on a scale much smaller than $j^{20000}a_j$. It also gives approximation in the global polynomial sector with vanishing relative error for nonzero limiting columns. The limit being approximated here is a two-leg vector of positive norm. This goes beyond removing a fixed energy window from a shrinking measurement.

The Gram matrix inversions, polar factors, decisions between outer automorphisms and outcomes of the final probability kernel in F are nonlinear operations. Equation (2) cannot simply be applied through those operations. The approximants need not be commuting row multipliers. In addition (2) lets the measurement vary with $j$, while [the exact recovery test](POLYNOMIAL_FACTORIALITY.md#3-a-single-projection-test-and-a-strictness-alternative) asks for zero distance at fixed resolutions. For the progress on nonlinear operations see [the fixed-table calculation](POLYNOMIAL_MEASUREMENT_FUNCTIONS.md), which also recovers actual Wilson projections for fixed decisions. The growing reconstruction table and exact membership at fixed resolution remain open.
