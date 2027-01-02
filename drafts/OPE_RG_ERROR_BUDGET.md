# What must be estimated on the actual RG trajectory?

The [construction note](OPE_RG_CONSTRUCTION.md) separates the scalar law, the marked evolution and the projection onto physical polynomials. We record two reductions specific to the convergence question. First, an exact decomposition at the level of the physical probability locates the terms that need bounds. Second, increasing the reflection margin permits a factorial loss **when it comes with the appropriate distance dependence**.

We use a common periodic infinite-volume limit for the analytic criterion. All algebra in Sections 1–3 starts at finite cutoff and volume.

## 1. A Gram minimisation before the limit

Fix a pair of point labels $A,B$, an output position $b e_0$ and a gap $t>0$. Work in units $u=1$. Write $X=F_A(b e_0)F_B((b+t)e_0)$. Choose any independent basis $\Phi_i$ through weight $D$ in P's simultaneous physical scheme, evaluated at $b e_0$. Include the identity. Write $X_K,\Phi_{i,K}$ for the microscopic representatives with the same positions approached on the mesh. Reflect the actual stencils, all their coefficients and numerical loop divisions when present. The same construction works for a mixed $X$ in the admitted class.

For $c$ a complex column let $B^+_0(c)=X_K-\sum_i c_i\Phi_{i,K}$, $B^-_0(c)=\Theta B^+_0(c)$ and
$$
 E_{K,T,D}^2=\inf_c\mathbb E_{K,T}\big[B^-_0(c)B^+_0(c)\big]\; .
 \tag{1}
$$
Use one geometry inside the open halves with positive margins. The scalar being minimised is real and nonnegative by reflection positivity. If $G_{K,T}$ is the Gram matrix of the fields, $b_{K,T}$ their column against $X_K$ and $d_{K,T}$ the reflected norm squared of $X_K$, its minimum at full rank is $d_{K,T}-b_{K,T}^*G_{K,T}^{-1}b_{K,T}$. Null columns can be omitted at a finite cutoff. At fixed $D,t,b$ the matrix entries have the separated limits of P. The continuum Gram matrix is positive definite by [the rank and midpoint argument](OPE_FIXED_SEPARATION.md#2-what-follows-just-from-orthogonality). Thus in the required successive limits the finite minimisation converges to
$$
 E_D(b,t)^2=\|(1-P_D(b))[X]\|^2\; ,
$$
where $P_D(b)$ projects onto the single fields through $D$ at $b e_0$.

At each cutoff one may equivalently minimise over the span of the uncalibrated, dimensionless microscopic columns. This uses the nested microscopic basis and the invertible changes of [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996). Pass to the limit using the **calibrated** matrices to justify rank and convergence. In particular an upper estimate on (1) for some cutoff-dependent trial $c$ entails no loss from a uniform bound on the inverse exterior calibration matrix. The same trial must be used in both reflected copies. The calibration still defines the prescribed input labels.

For a specific sequence of inputs use [the universal derivative column](OPE_UNIVERSAL_MARK.md#1-the-prescribed-input) in place of $B$ at $t=1/n$. With $D=n$ the vanishing of the limiting minima as $n\to\infty$ for every basis pair is [necessary and sufficient](OPE_UNIVERSAL_MARK.md#3-exact-reduction-to-the-ordinary-gram-minimisation) for ordinary polynomial completeness. The derivative order of that input can exceed $D$. At fixed $n$ both spaces are finite and the order of cutoff, volume and $n$ limits matters.

## 2. Exactly where a connection across the mirror is created

Let $\mathscr F_i$ be the history through the $i$th retained field $V_i$, with $V_0$ the original links. Use the independent local seeds and normalised kernels of [the exact step](OPE_RG_CONSTRUCTION.md#2-the-probability-observables-and-one-exact-step), enlarging the current state by any data needed to make it Markov. For a full selected alternative in each half let $B_i^\pm$ be its adjusted random variable through this step, linearised over alternatives. In particular if several points have separate corrections one keeps the **product with all selections** before fusing it. Put
$$
 d_i^\pm=B_{i+1}^\pm-B_i^\pm\;,\qquad
 f_i^\pm=\mathbb E(B_i^\pm\mid V_i)\;,\qquad
 L_i^\pm=f_i^\pm+d_i^\pm\; .
$$
Without adjustments every $d_i^\pm$ is zero. If corrections are used, each term of an increment has at least one noise divergence at this step. Require the disjoint differentiated-link condition of [the construction, equation (10)](OPE_RG_CONSTRUCTION.md#7-which-terms-can-be-removed-by-an-equation-of-motion) in the joint configuration. All coefficients selected from the cover history are numerical before this noise is sampled.

Conditional on the old history and the fresh deterministic seeds, each increment and the product of the two increments have zero mean. For the product expand first and integrate one current divergence over its differentiated links, which no other current factor reads. Older factors are fixed. Consequently
$$
 \mathbb E(L_i^- L_i^+)=\mathbb E(f_i^-f_i^+)\; .
$$
Also $\mathbb E(L_i^\pm\mid V_{i+1})=f_{i+1}^\pm$ by the Markov property applied to $B_i^\pm$. Thus, with the bilinear conditional covariance
$$
 C_i=\mathbb E(L_i^-L_i^+\mid V_{i+1})
               -f_{i+1}^- f_{i+1}^+\; ,
$$
one has at any finite stop $k$
$$
 \boxed{\displaystyle
 \mathbb E(B_0^-B_0^+)
       =\mathbb E(f_k^- f_k^+)+\sum_{i=0}^{k-1}\mathbb E C_i\; .}
 \tag{2}
$$
The equality follows by telescoping. The individual expectations $\mathbb E C_i$ have no positivity guarantee in this argument. In a realisation with auxiliary data on a quotient one can always take these conditional expectations in the joint probability of links and seeds.

There are two different conditional operations here. Conditioning the increment on the old histories makes it integrate to zero. Conditioning on the **new** field can give a nonzero function, as needed for the correction of the physical coordinates. Replacing $L_i^\pm$ in the covariance by just $f_i^\pm$ in the adjusted calculation would generally give a wrong identity. Conversely, multiplying the two conditional means and omitting the sum altogether is already wrong without adjustments.

The quantity $C_i$ need not be a single record of the marked logarithm. It also need not have a bound valid on a failure set obtained by dividing one labelled coefficient by another. The expansions for estimating the terms in (2) have to be made on their integrated numerators with the original scalar mass. Thus (2) localises the analytic question and does not by itself prove exponential decay of each $\mathbb E C_i$.

For an alternative with nonnegative losses, [retain the two site-reflection boundaries](OPE_MIRROR_QUOTIENT.md) in the state of the unadjusted calculation. Its last conditional expectation gives the physical Gram form. The intermediate projections in the two calculations are different.

For the alternative using displaced pairs of fixed labels, [the actual two-source calculation](OPE_RG_SIGNED_PAIR.md#4-following-the-joint-logarithm-down-to-the-last-integral) works directly with the indexed logarithm on the finite quotient. Its equation (12) bounds the contribution of the joint row already present at fusion. This is a different decomposition from (2) above. It gives no separate estimate for any one conditional covariance $C_i$.

## 3. The complementary map of a physical section

Here is a second way to separate the local part of the problem. At a step after fusion write $T_i$ for the **actual linear single-mark update** at fixed scalar data, with the prescribed linear adjustment. Let $S_i$ parametrise the propagated microscopic space through the chosen weight, and let $R_i$ be a left inverse on that space, so $R_i S_i=I$. These symbols concern cover singles. They are distinct from the conditional expectations in (2). Suppose $T_i S_i=S_{i+1}D_i$ with $D_i$ invertible. Set
$$
 A_i=(1-S_{i+1}R_{i+1})T_i\big|_{\ker R_i}\;,\qquad
 B_i=R_{i+1}T_i\big|_{\ker R_i}\; .
$$
For $H_i=S_i p_i+e_i$, $R_i e_i=0$, direct substitution yields
$$
 e_k=A_{k-1}\cdots A_0 e_0\;,\qquad
 p_{i+1}=D_i p_i+B_i e_i\; .
 \tag{3}
$$
A match at $k$ costs just the forward product on the right of the first identity in the **end residual**. There is no extra inverse there. The required earlier physical difference at $i$ is
$$
 -\sum_{s=i}^{k-1}D_i^{-1}\cdots D_s^{-1}B_s A_{s-1}\cdots A_i e_i\; .
 \tag{4}
$$
The convention for $s=i$ is the identity empty forward product. These terms matter for errors made before the match, including the connections in (2). The bound using the separate suprema $\|D_i^{-1}\|$ and $\|A_i\|$ is just one sufficient estimate of (4).

For example take raw blocks $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ for $T_i$ in two fixed splittings and let the incoming section be the graph of $Z$. Use the first coordinates as readings on both sides. Provided $a+bZ$ is invertible, the exact formulas are
$$
 D_i=a+bZ\;,\qquad Z'=(c+dZ)(a+bZ)^{-1}\;,\qquad
 A_i=d-Z'b\;,\qquad B_i=b\; .
 \tag{5}
$$
Here $A_i$ acts on the complementary coordinate. For example a perturbation of the form $a=(1+E)\mathcal D$, $b=0$ needs a bound on $\|(1+E)^{-1}\|$ rather than on $\|\mathcal D^{-1}\|\|E\mathcal D\|$. A small absolute error in an arbitrary row is much less informative. Equation (5) makes precise which products require relative estimates in a replacement for [the sufficient smallness condition](OPE_RG_CONSTRUCTION.md#8-tracking-the-physical-subspace-at-fixed-order). P does not establish the example factorisation at growing weight.

## 4. A uniform obstruction when the output point moves outwards

Fix one common periodic infinite-volume representation. Put $P$ for the projection onto the closed span of all single fields at one point. This projection is independent of the positive-time base point, including when the base point is moved arbitrarily far from the mirror. It commutes with $T(h)=e^{-hH}$ and its spectral calculus by [the translation argument](OPE_RESIDUAL_ENERGY.md#1-translating-the-inputs-and-the-approximation-space). For $b\geq a>0$ use the vectors
$$
 f_b(t)=(1-P)[F_A(be_0)F_B((b+t)e_0)]\; .
$$
For $t>0$ one has $f_b(t)=T(b-a)f_a(t)$, and $\|f_b(t)\|\leq E_D(b,t)$ for every $D$. All finite projections on the right use the translated output point at the same margin as the pair.

Choose any fixed real power $\sigma$ and define the window cost for $D\geq1$ by
$$
 K_D(b)=\sup_{1/(2D)\leq t\leq1/D} t^{-D+\sigma} E_D(b,t)\; .
$$

**Proposition.** If $f_a$ is not identically zero then there are constants $c>0$, $\Lambda<\infty$ and $D_1$ independent of $b$ such that for $D\geq D_1$ and $b\geq a$,
$$
 \boxed{\displaystyle
 K_D(b)\geq D^{D-\sigma}
                  \exp\big(-cD-\Lambda(b-a)\big)\; .}
 \tag{6}
$$
In particular a sufficient condition for the pair to have zero deficit is
$$
 \inf_{b\geq a}\ \liminf_{D\to\infty}\frac{K_D(b)^{1/D}}{D}=0\; .
 \tag{7}
$$
It is enough to use any unbounded sequence of permitted fixed margins in (7). Another sufficient condition is a subsequence of pairs $(D,b_D)$ with $D\to\infty$, $b_D\geq a$, $b_D=O(D)$ and $K_D(b_D)^{1/D}/D\to0$.

**Proof.** If $f_a(t_0)\ne0$, some finite energy projection of it is nonzero. Choose a unit vector $\xi$ proportional to that projection and supported in $[0,\Lambda]$ for the generator $H$. The scalar function $g(z)=\langle\xi,f_a(z)\rangle$ is holomorphic on the right half-plane and has polynomial growth in the reciprocal real part by [the gap estimate](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane). The [short-interval lemma](OPE_PAIR_CRITERION.md#3-a-lower-bound-on-short-intervals) gives $\sup|g(t)|\geq e^{-cD}$ on the stated window for every sufficiently large $D$. For every $b\geq a$ use the **same** function $g$. By spectral calculus,
$$
 g(t)=\langle e^{(b-a)H}\xi,f_b(t)\rangle\;,\qquad
 |g(t)|\leq e^{\Lambda(b-a)}E_D(b,t)\; .
$$
Only the finite-energy test vector is acted on by the inverse heat factor. This proves (6) for $D>\sigma$. At any fixed $b$, taking the $D$th root and dividing by $D$ leaves a lower limit at least $e^{-c}$, independent of $b$. The variant with $b_D=O(D)$ follows as well. $\square$

The use of a fixed scalar witness is essential here. Applying the short-interval lemma separately at each margin would allow its constant to diverge with $b$. On a fixed torus there is no unbounded family of margins. The argument uses time translations of the whole configuration in a **single** infinite-volume state.

## 5. Which factorial loss is admissible?

An estimate arising from a connection across the mirror can have the critical factorial growth at every fixed margin and still suffice. We state the required dependence explicitly. Assume for each sufficiently large fixed $b$ and all sufficiently large $D$ on the window in (6) that
$$
 t^\sigma E_D(b,t)\leq
     L_D(b)\,t^D+
       C_b C_0^D\sum_{\ell\in\mathcal S}
                   (t/\ell)^D e^{-c_0 b/\ell}\; .
 \tag{8}
$$
Here the lengths form a subset of a geometric progression with fixed ratio $M>1$ and satisfy $0<\ell\leq C_* b$. The positive $C_0,c_0,C_*$ are independent of $D,b$. The constants $C_b$ may be arbitrarily large at each fixed $b$. For the first term assume
$$
 \liminf_{D\to\infty} L_D(b)^{1/D}/D=0\; .
$$
The same argument works if (8) is available only along the subsequence realising this condition. It is essential that its range include the indicated window. The first term could for example be a fixed-range local bound $C_b^{D+1}(D!)^\gamma$ with $\gamma<1$.

Set $v=b/\ell$. The geometric sum of $e^{-c_0 v/2}$ is bounded by $C(M,C_*,c_0)$ since $v\geq1/C_*$. The remaining factor $v^D e^{-c_0 v/2}$ is at most $(2D/(ec_0))^D$ by maximisation. Consequently
$$
 K_D(b)\leq L_D(b)+ C_b C(M,C_*,c_0)
                          \left(\frac{2C_0D}{e c_0 b}\right)^D\; .
 \tag{9}
$$
Take the lower limit in $D$ along the indicated subsequence, then let $b\to\infty$. Formula (7) proves exact saturation. If this argument applies to every pair of physical labels, the [four-point criterion](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) gives exact identification on the polynomial sector for any finite number of insertions. It does not by itself prove the vacuum test for individual Wilson contours.

There is a useful precise interpretation in (2). For a trial combination with a bound on the terminal product, one may use the sum of $\sqrt{|\mathbb E C_i|}$ to bound the other contribution to the norm, by the triangle inequality and $\sqrt{\sum_i a_i}\leq\sum_i\sqrt{a_i}$ for $a_i\geq0$. Thus a cross estimate at the squared-norm level with factors $(t/\ell)^{2D}e^{-2c_0 b/\ell}$ has exactly the structure in (8) after taking square roots. Signs in (2) may permit a better bound. We have not replaced a conditional covariance by a particular diagram or assumed that its absolute expectation obeys this estimate.

### Why (8) does not follow from the present induction

The existing [finite-period estimates](OPE_PERIOD_COMPARISON.md#6-adding-other-cells-and-a-long-spectator) give exponentials in separation for the marked **logarithm in its own units**. At fixed order the subsequent propagation can be bounded by choosing a sufficiently fine endpoint, sufficiently large supporting boxes and a sufficiently large minimum distance between marks in grid units. This procedure leaves several losses when $D$ grows.

* A cross term at grid spacing $\ell$ has to be transported through all the later integrations with its signed alternatives and the actual denominator. The coefficient in (2) also contains the other, already integrated terms needed for the physical conditional covariance.
* Shortening every test to the same small subcell independent of $b$ replaces $b$ in the exponential by that fixed length. Then taking large $b$ has no effect on the right side of (9). A rate decreasing with $D$ or a factor larger than $C_0^D$ paid on the entire summand likewise needs an additional argument.
* The estimate of the local trajectory must cover $t\asymp1/D$. The full mark estimate at fixed $D$ may only become applicable at much smaller $t$. The [Taylor cutoff obstruction](OPE_RG_JET_OBSTRUCTION.md) applies to the attempt to make every input in the record ball small by testing its first jets. The [finite-dimensional extension](OPE_RG_RANK_OBSTRUCTION.md) includes subtractions in the deterministic supremum and ordinary retained norms. Neither argument shows a failure of (8) on the actual trajectory.

Thus a uniform subfactorial bound on every individual constant in the construction is unnecessary. The open issue is a sufficiently small **actual signed residual**, with (8) one possible sufficient estimate. This is a statement about the order and distance dependence required of the RG calculation.
