# The interacting step in changing fluctuation units at every fixed weight

We address a passage between the [displacement calculation](OPE_RG_DISPLACEMENT.md) and [the linear Gaussian quotient](OPE_RG_SIGNED_GAUSSIAN.md). On an isolated cover row it is possible to retain the Wick reading during an arbitrarily long sequence of ordinary steps at any **fixed** finite weight. We use the equation controls of P. The constants in this calculation depend on the chosen weight and the auxiliary Taylor order. We give the dependence on the number of steps separately.

## 1. Statement and choice of norms

Use a common retained root, the common regular reference after the switch, and the straight scalar history of P. For a finite maximum physical weight $D$ choose the compactness cutoff $N\geq D+1$ and the fixed ladder of [P, lines 1018–1075](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1018), with the coefficient of the whole-norm remainder sufficiently small as specified below. The Taylor expansion at the identity of the total ordinary passing row $F$ in tree coordinates has coefficients $a_r$. Use P's $E_r$ norms at a fixed sufficiently small positive spatial exponent $\kappa$, with maximum endpoint distance. At incoming strength $x$ and next strength $x'$ put
$$
 g=x^{-1/2}\;,\qquad g'=(x')^{-1/2}\;,\qquad
 Z_g F(v)=\sum_{r=0}^N g^r a_r[v^{\otimes r}]\;,\qquad
 B_g(F)=\|Z_g F\|+g^N\|F\|_{\rm lev}\; .
$$
Here the polynomial norm is the sum of the $E_r$ norms. The whole norm includes all levels and mandatory rows. The constant belongs to degree zero. The scalar, unmarked strength increment is bounded, so $g'/g=1+O_M(g^2)$. The notation $Z_g$ here denotes a Taylor polynomial and is unrelated to the signed displacement vector $Z_{n,T}$.

Let $\mathcal A$ act on the finite list of jet degrees by the conditional Gaussian substitution and the **leading** equation controls of [P, lines 1860–1866](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1860). The coefficient spaces themselves may be infinite-dimensional. Denote the actual adjusted isolated update by $T_i$. Our one-step estimate is
$$
 \boxed{\displaystyle
       \|Z_{g'}T_iF-\mathcal A Z_g F\|
                  \leq C_{M,D,N}g B_g(F)\; .}
 \tag{1}
$$
The input is any admissible rooted family of P, including a difference on the same scalar history, with each ordinary level having an invariant, auxiliary-independent total on completely passing data. We do not apply (1) to an arbitrary unprepared quotient error. We work on the cover and use the actual stored price for mandatory rows. The grid threshold is fixed after the finite choices. No finite-dimensional input bound has been imposed on the length of the preceding history.

For the physical reading use $\mathcal Q=\pi\mathcal W_\Sigma$ of [P, lines 3137–3146](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3137), with $\Sigma$ the full flat covariance on tree currents, and $\pi$ the finite Maxwell reading through $D$. We prove from (1) that on a transverse propagated family the successive matrices $P_i$ of this reading satisfy
$$
 \|P_i-\mathcal D\|\leq C_{M,D,N}g_i\;,\qquad
             \mathcal D|_{\mathscr P_w}=M^{-w}1\; .
 \tag{2}
$$
Here $\mathscr P_w$ in the diagonal formula denotes the homogeneous component of weight $w$. In particular over $k$ steps at indices from $q$ down to $f$, each performed after the switch, the physical product and its inverse have bounds
$$
 \|P_{k-1}\cdots P_0\|\leq \exp\Big(C_{M,D,N}\sum_{i<k}g_i\Big)\;,\qquad
 \|(P_{k-1}\cdots P_0)^{-1}\|
              \leq M^{Dk}\exp\Big(C_{M,D,N}\sum_{i<k}g_i\Big)\; .
 \tag{3}
$$
The error transverse to that family contracts geometrically in a changing norm. The point of (3) is the dependence on the length of the trajectory. It does not give a uniform estimate for $D$ comparable with the inverse physical gap.

## 2. Counting the degrees actually lost by one displacement integration

We first omit the equation controls. Work at a passing output in a neighbourhood of the identity in order to take its jets. The raw integrated single coefficient is an ordinary deterministic substitution plus a connected sum with exactly one marked occurrence. At zero displacement the term containing the marked value factors out before the logarithm. At positive order there is one marked difference. Use the same choices of central readings, clips, true precision, marginal sets and contact extensions as in [the one-step proof, Sections 2–4](OPE_RG_DISPLACEMENT.md#2-what-is-left-after-separating-declarations).

We need more orders than the four used in that proof. The following finite-order version follows by choosing $L=4(N+1)$ in [its bound (6)](OPE_RG_DISPLACEMENT.md#3-counting-orders-before-gaussian-integration).

* Terms with a declaration and the exceptional tails of the optional Haar factors have norm at most $C e^{-c xh^2}\|F\|_{\rm lev}$. Since $xh^2\geq (1+j)^{1/6}$ at the output index $j$, this is $O_N(g^{N+1})\|F\|_{\rm lev}$. The same bound holds for their jets through $N$ on a smaller exponent by [P, lines 679–687](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L679).
* The absolute remainder from total order at least $L$ is $O_{M,N}(g^{N+1})\|F\|_{\rm lev}$. For the orders below $L$ there are at most $L$ positive-order occurrences and at most $3L$ displacement factors. Unclip them using the same Gaussian allowance on the distinguished sites. Factoring out the actual $g^b$ at order $b$ leaves fixed Gaussian moments and charged matrix sums, bounded independently of the period and depth. Thus orders $N<b<L$ can be included in the same remainder.
* For the retained orders $0\leq b\leq N$, the order-zero term is the saddle substitution. At positive order let $d$ be the displacement degree of the unique marked vertex. Then $1\leq d\leq b$. All other positive-order vertices use at least one of the remaining $b-d$ orders. The discount of two for a classical vertex of degree at least three was taken on that **unmarked** vertex. It cannot increase $d$.

These assertions hold on a slightly enlarged chart before taking output derivatives. The spare support exponent absorbs the polynomial costs of those derivatives. One must also relate the small terms to the jet of the **total** incoming row. Here is that step.

At fixed passing data near identity the central term at the marked occurrence is a function of the common old field, with the real auxiliary arguments fixed. The centre and the displacement enter the old physical arguments in (S2) of I. The near-identity tests have strict regular margins. Use the same tree gauge on the ordinary total before differentiating. Write $\Psi(v,z)$ for the map to old tree coordinates when the output tree coordinate is $v$ and the forest displacement is $z$, both in original units in this paragraph. It has
$$
 \Psi(0,0)=0\;,\qquad
        d\Psi(0,0)[v,z]=B_{\rm tr}v+I_{\rm tr}z\; ,
 \tag{4}
$$
where $B_{\rm tr}$ includes the stationary lift with inverse drift and $I_{\rm tr}$ is forest inclusion followed by the linear tree map. The factor $X^0$ cancels from the centre at taper one. The endpoint gauge changes cancel in the invariant total. There is no change of an old real decision under this differentiation. In particular the order-$d$ marked term is obtained by taking the degree-$d$ displacement coefficient of $F(\Psi(v,z))$. This identity uses the entire central sum for that occurrence. It would fail if different auxiliary arguments were chosen separately on different copies of the same link.

For justification of this use of the total, first form the Gaussian coefficient at a fixed finite list of free vertices. The vacuum marginalisation and the recombination of the walks restore one common Gaussian with the original $H(v)$, even if two choices of vertex consult different sets of links. Equivalently, at a fixed order the logarithmic coefficient of the free gas is the Gaussian cumulant with those vertex polynomials. Disconnected products cancel by the partition identity in [the connected calculation](OPE_RG_DISPLACEMENT.md#7-more-than-two-independently-supplied-marked-occurrences). In a pairing contributing to the cumulant every scalar vertex is attached to the mark by a path of covariances. Consequently the contraction is linear in the full central marked derivative. The cutoffs on displacements have already been removed at this finite order, with their error in the whole-norm remainder. Identities of the ordinary marked total may now be applied on passing fields. One can first sum over a finite region and pass to the cover by absolute summability at the marked root. No separate gauge identity is imposed on an individual record.

Take output degree $r$ and displacement order $b$. The largest degree $l$ of the marked Taylor coefficient that can occur is $r+d\leq r+b$. Indeed any output derivative used on the precision, on a scalar factor or on a nonlinear part of $\Psi$ leaves fewer first derivatives on the marked function. At equality $l=r+b$, the entire order $b$ belongs to the mark, every argument of $\Psi$ is linear, no output derivatives land elsewhere and the covariance is at identity. This includes $b=0$. Thus the term at equality is exactly the degree-$r$ part arising from $a_{r+b}$ in
$$
         \mathbb E_{\rm G} Z_g F(B_{\rm tr}v+I_{\rm tr}z)\; ,
                       \qquad z\sim\mathcal N(0,H(0)^{-1})\; .
 \tag{5}
$$
The exponent $g^{r+b}$ comes from $b$ displacements and $r$ scaled output variables. The replacement of $(g')^r$ by $g^r$ has relative cost $O_N(g^2)$. In particular an output of degree zero from the second derivative of the mark is of leading order in these units. Treating the entire $O(g^2)$ error on the unscaled row as negligible would miss this term.

For every strict inequality $l<r+b$ with $l\leq N$, the scalar factor left after normalising the coefficient $g^l a_l$ is at most $C_N g^{r+b-l}\leq C_N g$. For $N<l\leq r+b\leq 2N$ use the jet bound at that fixed order on the whole incoming norm. This costs at most $C_N g^{N+1}\|F\|_{\rm lev}$. The only remaining question in this count is whether the contractions and the derivatives multiplying these powers are bounded into the **same** coefficient norm.

## 3. The spatial exponent and the equation correction

Fix the input tuple of a coefficient $a_l$ and let $R$ be its maximum endpoint distance. For $l=0$ the constant passes unchanged. For positive $l$ all tree paths used to read that tuple have length $O(1+R)$ and stay within that distance plus a fixed additive constant. At a fixed differentiation order at most $2N$, differentiating the ordered products and the log at identity costs a polynomial in $1+R$. Each old link in these paths has an output owner at distance at most $R/M+C_M$. The regular derivatives at that link have absolutely summable records incident there, including the paths to their arguments, by [I, lines 2499–2525](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2499). This gives the single-leg estimate [P, lines 921–933](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L921).

For terms where derivatives hit the covariance use
$$
           \partial C=-C(\partial H)C\;,\qquad C=H^{-1}\; .
$$
Further derivatives are sums of ordered products of the same kind. There are finitely many factors at fixed $N$. Each matrix factor has summable rows and columns with an exponential on the determining support at an exponent depending on $M$. This follows for $H$ by active Cauchy and for $C$ from [I, lines 2150–2162](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2150). Each unmarked differentiated vertex has the corresponding incidence estimate from [the central coefficient bound](OPE_RG_DISPLACEMENT.md#3-counting-orders-before-gaussian-integration), with the indicated factors of $x$ already paid by the displacement order.

To sum an output row, expand the finitely many connected pairings as in Section 2. Start with the tree paths of the input tuple. Attach the derivative records of the old link readings at the links they vary. Attach each covariance and unmarked vertex along a spanning tree from those readings. The first endpoint of an attached matrix is then fixed and its second endpoint is summed by the row bound. For an unmarked vertex the incidence site is fixed. Remaining edges between already specified vertices cost at most the same bounds. For the output variable at maximum distance use a path from an old link owner to that variable. Its distance is at most $R/M+C_M$ plus the sum of the determining sizes on the path. Charge the exponential to these sizes once. With $\kappa$ inside the fixed reserve this gives an upper bound for the sum of the absolute output coefficients, including their weight, of
$$
                        C_{M,N}(1+R)^{C_N}e^{\kappa R/M}
 \tag{6}
$$
per unit incoming coefficient. The finitely many choices for a maximising endpoint and for the path are included in the constant. Division by $e^{\kappa R}$ absorbs the polynomial. This proves the required bound from $E_l$ at $\kappa$ to $E_r$ at $\kappa$. One may take the incoming exponent smaller by a fixed factor strictly below $M$ when an initial comparison requires it. In particular (6) is a bound before summing the infinite array $a_l$. A finite number of derivatives on the full-norm remainder was already handled at the larger ladder rates.

Next take a degree-$l$ feedback from [P, lines 941–950](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L941). The coefficient of each chosen finite controlling vector is a linear functional of $v_l=(1-J_l\pi_l)a_l$ in $E_l$. After multiplication by $g^l$ it costs at most $C_{M,N}B_g(F)$. For the vector of leading degree $l-1$ transport back to the initial site of each differentiated link as in P. The actual correction is
$$
       \mathcal N_u=
          \sum_e \frac{1}{\tau}
          \langle u_e(V),\Pi(V_e\widetilde Y_{\tau,e}^{-1})\rangle
                      -g^2\operatorname{div}u(V)\; ,
 \tag{7}
$$
where $\tau$ is the chord time. The sign follows from left differentiation of the chord density and the negative divergence in [P, lines 990–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990). The vector is selected numerically from the incoming row before the output noise is sampled. Holding that coefficient fixed is essential.

The projected chord vanishes at identity and its first variation is linear in the output and forest variables. At zero displacement, the exact drift equation gives $\nabla H_{\rm cl}(V)$ for the unmodified stationary chord divided by $\tau$. Its linearisation on output links is $K_0\mathsf Jv$ in tree variables, with $K_0$ the flat regular Hessian. The change of chord costs $O_{M,N}(\exp(-cR_j))$ before the fixed power loss $g^{-N}$ and is smaller than every fixed power of the inverse index. The other first variation is linear in the Gaussian noise and has mean zero. The product with $u$ begins at joint degree $l$. Each additional displacement vertex has positive order. The direct divergence has leading degree $l-2$, with the explicit $g^2$ restoring order $l$. For $l=1$ the constant leading vector has zero divergence. Differentiation of a positive-order transport in the divergence costs at least one further power of $g$. The same charged support calculation applies to (7), with the fixed exterior stencil included.

Thus in the scaled polynomial the leading correction for each selected vector is precisely
$$
          \langle u_{l-1}(v),K_0\mathsf Jv\rangle
                      -\operatorname{div}u_{l-1}(v)
 \tag{8}
$$
times its scaled coefficient. All other terms are bounded by $C_{M,N}g B_g(F)$, including the change $g'/g$. The unscaled coefficient bound and the new mandatory price absorb $g^{-N}$ on the exceptional terms. The ordinary matching of representatives in the ladder leaves all Taylor coefficients of the total unchanged on passing data. Combining (5)–(8) gives (1).

## 4. Wick readings without a repeated decrease of exponent

For the propagation use the coordinates
$$
       p=\mathcal Q Z_gF\;,\qquad
       y_r=(1-J_r\pi_r)g^r a_r\quad(0\leq r\leq N)\; .
$$
Keep the norm of $y_r$ at the **original** exponent $\kappa$. Full Wick contraction need only be evaluated on the finite physical targets in $\mathcal Q$. For a contracted pair of input tree legs the covariance costs a polynomial in their lengths. The uncontracted legs are tested on the finitely many polynomial Maxwell solutions. The product of all these costs at fixed $N,D$ is bounded by a polynomial in the maximum tuple distance. It is absorbed by $e^{\kappa R}$. Hence the map to $p$ is bounded even though full contraction between two entire coefficient spaces need not preserve $\kappa$.

The change from the scaled jets to $(p,y)$ is invertible with fixed bounds. In decreasing order of degrees, subtract from the degree-$r$ physical component of $p$ the contributions of the already recovered higher coefficients. The result is $\pi_r g^r a_r$. Apply $J_r$ and add $y_r$. Only finite physical targets have been contracted. This is the triangular elimination of [P, lines 3144–3146](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3144).

For the free substitution (5), the covariance identity of [P, lines 2994–3007](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2994) gives precisely the full incoming covariance after the Wick reading. The unpaired legs are then lifted Maxwell solutions with the indicated weight factors. In (8) the $K_0$ leg on a sampled solution vanishes. Contracting it with the Gaussian in the controlling vector gives the divergence, since the complementary gradient part of the transverse projection is killed by the derivative of the linear tree coordinates. The negative divergence in (8) cancels it. Thus
$$
                         \mathcal Q\mathcal A=\mathcal D\mathcal Q\; .
 \tag{9}
$$
This is an identity on all finite jets. In particular no small physical error is inferred from the size of a single control.

The reference ordinary-degree blocks in the $y$ coordinates are upper triangular. A contraction strictly lowers ordinary degree. At fixed degree the diagonal on $y_r$ for $p=0$ is the adjusted block $L_r|_{F_r}+U_r$ of P. The choice of norms in [P, lines 950–982](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L950) bounds each diagonal by $M^{-D-1/3}$. Choose $a$ strictly between this and $M^{-D}$. Use degree weights so the strictly upper entries have norm below the remaining gap, by making the weight on each lower degree sufficiently small relative to the higher ones. This is possible because the number of grades is finite. Denote the resulting norm by $|y|$. Then the reference has
$$
                 |y'|\leq a_0|y|+C|p|\;,\qquad a_0<a\; .
$$
The finite-dimensional physical norm has orthogonal weights. In particular $\|\mathcal D^{-1}\|\leq M^D$.

## 5. Restoring the full row and propagating a section

Use [P, lines 1022–1029](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022) with a small coefficient fixed before choosing $N$, for instance below $M^{-D-1}/8$. If necessary choose $a$ above both this scaled allowance and the diagonal bound. Since $(g'/g)^N=1+O_{M,N}(g^2)$, the whole-norm estimate gives
$$
 (g')^N\|T_i F\|_{\rm lev}
       \leq \epsilon_0 g^N\|F\|_{\rm lev}
                         +C_{M,D,N}(|p|+|y|)\;,\qquad \epsilon_0<a\; .
$$
Indeed $(g')^N\|a_r\|\leq C_N g^{N-r}\|g^r a_r\|$ for $r\leq N$. The estimate includes the finite feedback on the original unscaled coefficients. Put
$$
           w_i(F)=\lambda |y|+\lambda' g_i^N\|F\|_{\rm lev}\; .
$$
Choose $\lambda$ small to bound the physical-to-stable entry and then $\lambda'/\lambda$ small to absorb the whole-norm entry from $y$. Allow slack in $a$. Using (1) and finally raising the minimum strength gives, for any preassigned small $\delta>0$,
$$
 \begin{aligned}
 |p_{i+1}-\mathcal D p_i|&\leq C_* g_i (|p_i|+w_i(F))\;,\\
 w_{i+1}(T_i F)&\leq a\, w_i(F)+\delta |p_i|\; .
 \end{aligned}
 \tag{10}
$$
All constants in (10) are fixed over the segment. The index on $w_i$ changes the fluctuation unit. The spatial exponent has not changed.

Take a section $S_i$ with $p_i(S_i v)=v$ and $w_i(S_i v)\leq B|v|$. A choice of bounded starting sections at a sufficiently fine common grid is supplied by [P, lines 1887–1899](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1887), including the unscaled comparison with the microscopic span. Use the same finite choice of controls and a common smaller exponent in making that initial comparison. Equivalently start the estimate at any prescribed section with the stated bound. The fixed input basis change to Wick readings is invertible by the elimination there. Choose the small multipliers also for this starting family, so one may take $B=1$ if desired.

Set $P_i=p_{i+1}T_i S_i$ in map notation. Equation (10) gives $\|P_i-\mathcal D\|\leq C_* (1+B) g_i$. Hence
$$
      \|P_i^{-1}\|\leq
           \frac{M^D}{1-M^D C_* (1+B)g_i}\; .
$$
Choose $\delta$ sufficiently small, then all grids sufficiently fine that $(aB+\delta)\|P_i^{-1}\|\leq B$ and $a+B C_*g_i\leq a_1<M^{-D}$. The new section $S_{i+1}=T_i S_i P_i^{-1}$ has the same bound. Multiplying the physical bounds gives (2)–(3). For $e_i=F_i-S_i p_i(F_i)$, subtraction yields
$$
 e_{i+1}=(1-S_{i+1}p_{i+1})T_i e_i\;,\qquad
              w_{i+1}(e_{i+1})\leq(a+B C_*g_i)w_i(e_i)\; .
 \tag{11}
$$
The factor on the right uses $p_i(e_i)=0$. The stronger estimate (10) on the physical leakage of this error is also retained. $\square$

By [P's strength bound](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256), the exponent in (3) is $O_{M,D,N}(\sqrt{1+q}\,(\log(2+q))^C)$. At a joining mesh of order $1/n$, this is $o(\log n)$ for every fixed choice of the filtration. The relative product bound over $k$ steps is therefore $n^{o(1)}$. This improves a fixed loss in the exponent of the inverse in this aligned calculation. For the separate [weight-four proof](OPE_RG_QUADRATIC_FLOW.md) one can use $g_i^2$ in the unscaled physical row. Our estimate with $g_i$ allows general degree mixing.

## 6. What this controls in the signed problem

Equation (1) compares the integrated row with its Gaussian step in changing units for arbitrary admissible inputs, with an error proportional to the **incoming** norm. Equations (10)–(11) use the actual nonlinear dynamics. They propagate a bounded signed input in that norm. They do not show that the signed combination of translated alternatives enters the section with that bound. Fixed $D$ allows $g_i^{-N}$ to be absorbed by the exceptional price. The same comparison cannot be made for unbounded $N$ at a given mesh by taking a supremum over this proof.

The [exterior test](OPE_RG_EXTERIOR_TEST.md) gives a different result for the full interacting row. It retains the cancellation uniformly in the displacement sum and recovers the limiting physical norm, including all the mixed coefficients, but only after testing and extraction. Estimating the Taylor readings in (10) by that exterior seminorm would require an inverse estimate on the relevant directions. No such estimate on the full space of records follows from (1).
