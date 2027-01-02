# Exact expansions at several nearby points

There is a useful alternative when the [four-point identity](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) is undecided. Keep $m$ **distinct** output positions for an input of $m$ polynomial fields. The output positions can be chosen in any prescribed small open ball. The expansion at these positions is exact with a geometric tail. In infinite volume the positions can even approach one another as the truncation grows. The resulting estimate still involves products at distinct points. Passing to one field at coincidence would require a further argument.

Use the reflection Hilbert space of [the fixed-separation note](OPE_FIXED_SEPARATION.md#1-the-space-in-which-the-coefficients-are-measured), in the state used for every coefficient test. We include the identity among the polynomial labels. The opposite vector can be any admissible Wilson or mixed list.

## 1. Fixed output positions

Choose distinct points $p_1,\ldots,p_m$ in the open half. Define
$$
 \mathcal V_{m,D}(\mathbf p)=
    \operatorname{span}\left\{
      \left[\prod_{j=1}^m F_{A_j}(p_j)\right]
          \,\middle|\,\sum_j d_{A_j}\leq D\right\}\;,\qquad
 P_{m,D}(\mathbf p)=\operatorname{proj}_{\mathcal V_{m,D}(\mathbf p)}\; .
$$
Write $\mathcal H_m$ for the closed span of lists of at most $m$ ordinary point fields at arbitrary distinct positions in the half, and $\Pi_m$ for its projection. In particular $\mathcal H_1=\mathcal V$. We have $\mathcal H_m\subseteq\mathcal H_{m+1}$ and the closed union is $\mathcal H_{\rm poly}$. For $m=0$ take just the vacuum line.

**Proposition.** The closure over $D$ of $\mathcal V_{m,D}(\mathbf p)$ is $\mathcal H_m$, independently of the positions. For a fixed input label list and a compact set $K$ of distinct configurations in the open half, there are $C,c>0$ such that
$$
 \sup_{\mathbf x\in K}
 \left\|(1-P_{m,D}(\mathbf p))\left[\prod_{j=1}^m F_{A_j}(x_j)\right]\right\|
     \leq C e^{-cD}\; .
 \tag{1}
$$
The constants here may depend on the chosen output positions. This holds on the reference torus as well as in a common infinite-volume limit.

**Proof.** The list vector $v(\mathbf x)$ is Hilbert analytic by its reflected polynomial kernel. Differentiating the individual slots uses [P, Sections 14.3–14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042). The argument is the one for [two labels](OPE_PAIR_CRITERION.md#1-a-single-pair-of-positions-suffices), testing the derivatives against separated polynomial lists. Thus if $\sigma=\sum_j d_{A_j}$, then
$$
 \partial^\alpha v(\mathbf p)\in\mathcal V_{m,\sigma+|\alpha|}(\mathbf p)\; .
 \tag{2}
$$
For $D\geq\sigma$ the projected error therefore vanishes through order $D-\sigma$ at $\mathbf p$. On a small complex ball of a fixed radius its norm is bounded independently of $D$ by the norm of the holomorphic extension of $v$. On the concentric ball of a quarter of the radius the error is at most that bound times $4^{-D+\sigma-1}$ by restriction to complex lines.

For use below we spell out the continuation of this estimate. The real configuration space is connected. Join the initial point to a finite cover of $K$ by compact paths in the configuration space. On the paths and a neighbourhood of $K$ one can take a common complex radius $4h>0$ and bound $M$ for $v$ by compactness, shrinking $h$ to fit the initial ball. Along any chain of real centres at distance at most $h$, a bound $M q$ on the $h$ ball gives $M q^{1/2}$ on the $2h$ ball by three circles on complex lines and scalarisation. The latter contains the next $h$ ball. One needs just finitely many steps to cover $K$, by taking small neighbourhoods of the endpoints and a finite subcover. Thus an initial bound $M q$ gives $M q^\theta$ with fixed $\theta>0$ on $K$. This proves (1). Include identity slots to obtain the assertion for shorter lists and hence density. $\square$

Orthogonalise the products in increasing total weight, omitting null directions. Let $v_i=[\Psi_i(\mathbf p)]$ be this orthonormal basis of $\mathcal H_m$ and let $d_i$ denote its filtration. For $X$ a polynomial list of length at most $m$ and $Y$ an arbitrary admissible list in the opposite half,
$$
 S_*(XY)=\sum_i S_*((\Theta\Psi_i(\mathbf p))X)
                      S_*(\Psi_i(\mathbf p)Y)\; .
 \tag{3}
$$
The absolute tail above $D$ is at most $C e^{-cD}\|[\Theta Y]\|$ by (1) and Bessel. In particular a fixed Wilson list on the opposite side requires no polynomial completeness assumption. For a general mixed $X$, the same series evaluates $\langle[\Theta Y],\Pi_m[X]\rangle$.

## 2. Resolving the single-field deficit

The two-position result yields a convergent series for the entire missing term of a polynomial pair. Fix $p_1\ne p_2$ and project the products at these points by $1-P$. Orthogonalise the resulting vectors by total weight, discarding zero directions. Write the basis vectors as $w_i$ and their weights as $e_i$. Their closed span is $\mathcal H_2\ominus\mathcal V$ by Section 1. For every polynomial pair $X$,
$$
 \Delta_*(X)=\sum_i|\langle w_i,[X]\rangle|^2\;,\qquad
 \sum_{e_i>D}|\langle w_i,[X]\rangle|^2\leq C^2e^{-2cD}\; .
 \tag{4}
$$
Indeed applying $1-P$ to the approximant in (1) does not increase the error. The projection $1-P$ here is the **full** single-field subtraction. Computing its matrix entries requires the convergent projected series of [the fixed-separation note](OPE_FIXED_SEPARATION.md#2-what-follows-just-from-orthogonality). The geometric bound in (4) concerns the second expansion after that subtraction.

More generally each successive orthogonal difference $\mathcal H_j\ominus\mathcal H_{j-1}$ is spanned densely by applying $1-\Pi_{j-1}$ to products at any $j$ fixed distinct points. In infinite volume, equality $\mathcal H_{j+1}=\mathcal H_j$ at any one level implies $\mathcal H_j=\mathcal H_{\rm poly}$. Indeed a bounded single-field interval sends every generating list of length at most $j$ into $\mathcal H_{j+1}$ by gluing. Equality gives invariance, and successive interval composition and continuity then give every polynomial product. This includes the case $j=1$ of the four-point criterion.

## 3. A bound uniform as the output positions come together

Now use the periodic infinite-volume representation with $t>0$ and $u=1$. For $a>0$ and $1\leq j\leq m$ choose the output positions
$$
 p_j(b)=(a+(j-1)b,\mathbf 0)\; .
$$
Write $P_{m,D}(b)$ for the projection at this tuple. For fixed input labels of total weight $\sigma$ and compact separated $K$ as in Section 1, there are $C,c,b_0>0$ such that for $0<b<b_0$ and $D\geq\sigma$,
$$
 \boxed{\displaystyle
 \sup_{\mathbf x\in K}
   \|(1-P_{m,D}(b))v(\mathbf x)\|
 \leq C b^{-\sigma-m}\exp\big(-c(D-\sigma+1)b\big)\; .}
 \tag{5}
$$
For $b=D^{-\alpha}$ with $0<\alpha<1$ this gives a stretched exponential rate. For any prescribed power $N>0$, taking $b=A\log(D)/D$ with $A$ sufficiently large depending on $N$ gives $O(D^{-N})$. The number and type of opposite spectators enter only through their reflected norm when taking a scalar product.

**Proof.** Use spacetime increments $\ell_j=(t_j,\mathbf y_j)$, the first from the origin and subsequent ones from the preceding point. Thus $x_j=\sum_{i\leq j}\ell_i$. We first obtain a bound on a fixed complex neighbourhood of a configuration with positive ordered times. For this step it is useful to keep both the time and the three spatial variables of each increment.

**The translation domain.** Take $b_0<\min(a,1/4)$ and $r=b/32$. Let $B_r(A_j)$ denote the single-field operator in the interval of width $2r$ with insertion at $(r,\mathbf0)$. Work on $\mathcal H_{\rm poly}$. The [alternating power proof](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane) applies with both margins $r$, giving
$$
 \|B_r(A_j)\|\leq C_j r^{-d_{A_j}-1}\; .
$$
Let $\mathbf P$ be the spatial momentum, choosing signs so that $e^{i\mathbf y\cdot\mathbf P}$ translates a real list by $\mathbf y$. The joint spectral calculus defines
$$
 T(\tau,\mathbf y)=e^{-\tau H+i\mathbf y\cdot\mathbf P}\; .
$$
It is a holomorphic contraction on $\Re\tau>|\Im\mathbf y|$ by [the forward cone bound of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1134). Indeed the integrand in the spectral calculus has modulus at most $\exp(-(\Re\tau-|\Im\mathbf y|)E)$ at energy $E$, absorbing all fixed derivatives on smaller neighbourhoods. The polynomial space reduces the real translation operators by covariance of the point lists and hence reduces the joint spectral calculus. Spatial translation of point lists follows first for native translations by the detecting loops of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417) and then by continuity.

Set $r_1=r$ and $r_j=2r$ for $j>1$. On the product domain $\Re(t_j-r_j)>|\Im\mathbf y_j|$ the vector has the holomorphic continuation
$$
 \left(\prod_{j=1}^m T(t_j-r_j,\mathbf y_j) B_r(A_j)\right)\Omega\; .
 \tag{6}
$$
The product is in increasing index order from left to right. For real data the first insertion is at time $t_1$ and each subsequent time gap is $t_j$. The spatial translations act on all remaining slots. Thus (6) agrees with the real list by interval composition. Its norm on the entire product domain is bounded by $C b^{-\sigma-m}$.

**A disc in the translation domain.** Write $\tau=t_j-r_j$ for the moment. Use the complex linear isomorphism from the four increment variables $(\tau,\mathbf y)$ to complex two by two matrices
$$
 Z=\tau I-i\sum_{k=1}^3 y_k\sigma_k\;,\qquad
 \sigma_1=\begin{pmatrix}0&1\\1&0\end{pmatrix}\;,\quad
 \sigma_2=\begin{pmatrix}0&-i\\i&0\end{pmatrix}\;,\quad
 \sigma_3=\begin{pmatrix}1&0\\0&-1\end{pmatrix}\; .
$$
The four matrices are a basis. The eigenvalues of $\operatorname{Re} Z=(Z+Z^*)/2$ are $\Re\tau\pm|\Im\mathbf y|$ by the characteristic polynomial. Thus the condition on this increment is precisely $\operatorname{Re}Z>0$. The output positions give matrices $q_j I$ with $q_1=a-r$ and $q_j=b-2r$ for $j>1$.

For any $q>0$ the change of variables
$$
 W=(Z-q I)(Z+q I)^{-1}\;,\qquad
 Z=q(I+W)(I-W)^{-1}
$$
takes this matrix half-plane biholomorphically onto the open operator-norm ball. Indeed $Z+qI$ is invertible there, $I-W$ is invertible in the ball, and
$$
 I-W^*W=4q\,((Z+qI)^{-1})^*
                   (\operatorname{Re} Z)(Z+qI)^{-1}\; .
 \tag{7}
$$
This identity gives both implications by congruence.

Take target increments in a fixed small complex polydisc about $\ell_j=e_0$ for every $j$. In this neighbourhood the matrices $Z_j$ at the target have Hermitian parts bounded below by a fixed positive multiple of $I$ and $\|Z_j+q_j I\|$ bounded above independently of $b$. Since $q_j\geq b/2$, equation (7) gives a common constant $\kappa>0$ such that
$$
 \|W_j\|\leq 1-\kappa b=\rho_b\; .
$$
Take $\kappa$ smaller if necessary to keep $\rho_b>0$. For $|w|<1$ replace each $W_j$ by $wW_j/\rho_b$ and use the inverse transform with its own $q_j$. This gives simultaneous holomorphic increments throughout the disc. At $w=0$ they give the output tuple $\mathbf p(b)$, and at $w=\rho_b$ they give the target.

**Vanishing at the centre.** Apply $1-P_{m,D}(b)$ to (6) on this disc. The result vanishes to order at least $n=D-\sigma+1$ at zero, because every derivative of total order below $n$ at the output is killed by (2). The ordinary chain rule preserves this vanishing on the disc. The derivatives of the increments need not be bounded uniformly in $b$. Schwarz's lemma to order $n$ on scalar pairings with unit vectors gives at the target
$$
 C b^{-\sigma-m}\rho_b^n\leq C b^{-\sigma-m}e^{-\kappa n b}\; .
 \tag{8}
$$
The target polydisc contains a fixed complex ball in position coordinates since the increment change is invertible. On a smaller such ball the continuation (6) agrees with the extension from Section 1 by uniqueness on the real open set. Use the finite continuation argument of Section 1 from this ball to $K$. The uniform bound on the compact paths is independent of $b,D$ since the projection is contractive. If (8) exceeds that bound use the latter. Otherwise the finite power loss changes $\kappa$ to a smaller positive constant and costs at most the same polynomial prefactor. This proves (5). $\square$

## 4. Interpretation for the two observable families

With $b=D^{-\alpha}$, equation (3) truncated through $D$ at $\mathbf p(b)$ is a finite expression for each $D$, and its error tends to zero even for an arbitrary opposite Wilson list. The orthonormalisation now changes with $D$. This is convergence of finite approximations. Only for fixed distinct output positions have we asserted an absolutely convergent series in a single basis.

For each fixed truncation with native output positions, [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3401) also allows the polynomial factors in the output to be replaced in reflection norm by detecting Wilson loop combinations. One can take $a$ native and round $b$ to a comparable native scale in (5). At that fixed geometry choose disjoint neighbourhoods of radii below $b/4$ around the output positions, and take the detecting scales sufficiently fine that all the contours fit. The replacement converges for each basis product by the positive time gaps and interval norm convergence. For a fixed $D$ only finitely many coefficients occur, bounded on the compact input window by the input norm for an orthonormal basis. Thus one can make the total vector error at most the right side of (5) by choosing sufficiently fine replacements after fixing $D,b$. This gives approximants supported in a shrinking neighbourhood of $(a,\mathbf0)$ using products of Wilson loop insertions. It gives no uniform relation between the detecting scale and $D$.

Coincidence of the output positions is excluded in this construction. The [single-point construction](OPE_FILTERED_SPATIAL.md) treats coincidence by introducing fields defined with an entire function of relative derivatives. At $b=0$ the interval margins in (6) disappear and no lower bound on the rate survives in (5). In particular (5) does not replace these products by single labels. The [positive-deficit example](OPE_FLAT_DEFICIT.md) explains why that distinction matters.

## 5. A mixed expansion with Wilson loops on both sides

Fix an admissible native Wilson list $L$ in $0<t<s$ as in [the interval note](OPE_WILSON_INTERVALS.md). Keep the entire list as part of the output. For the $m$ output points in Section 3 let $\widehat P_{m,D}(b)$ be the orthogonal projection onto
$$
 \widehat{\mathcal V}_{m,D}(b)=A_s(L)\mathcal V_{m,D}(\mathbf p(b))\; .
$$
This is a finite-dimensional space spanned by the vectors of $L$ together with the polynomial products translated forward by $s$. All numerical divisions of $L$ remain unchanged. For an input $X=L\,\tau_{s e_0}Y$ with $Y$ an $m$-point list as in (5), one has
$$
 \|(1-\widehat P_{m,D}(b))[X]\|
 \leq \|A_s(L)\|\,\|(1-P_{m,D}(b))[Y]\|\; .
 \tag{9}
$$
Indeed $A_s(L)P_{m,D}(b)[Y]$ is a competitor for the best approximation. No lower bound on the singular values of $A_s(L)$ is needed. In particular the bound (5) holds up to the indicated factor. At fixed $b$, orthogonalising the mixed products by total polynomial weight now gives (3) with the mixed basis, with a geometric absolute tail against any opposite list, which itself may contain Wilson loops.

There is an extension through part of the time range of the contours. Take a spatial plane $x_1=c_1$ strictly beyond $L$ and let all moving points lie in $t>0,\ x_1>c_1$. They may have any distinct positions there. On compact subsets of this region the bound in (5) for the projected mixed error still holds with changed positive constants $C,c$.

To see this, consider the analytic vector of $L$ and the moving points from [the spatial reflection argument](OPE_WILSON_INTERVALS.md#2-moving-the-points-past-a-wilson-list). Start in the part where all times exceed $s$. There it agrees with $A_s(L)$ applied to the pure polynomial vector translated back by $s$. The estimate obtained in Section 3 is valid on small complex balls about separated real configurations, since its final continuation uses such balls. Choose one such ball with all points strictly on the far side of the spatial plane and later than $s$. The same competitor as in (9) gives the small bound on this ball by analytic continuation of the vector identity. Propagate it on the connected real configuration space on the far side, using Section 1 with $1-\widehat P_{m,D}(b)$. The finite loss in the exponent only decreases $c$. The same proof at fixed distinct output positions gives the geometric tail there as well.

These mixed statements expand the point dependence while retaining $L$. They require no assumption that $[L]$ belongs to the polynomial sector. They do not remove a Wilson loop of fixed size from the output or cover arbitrary point placements surrounded by the contours.
