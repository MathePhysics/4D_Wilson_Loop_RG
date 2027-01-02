# Maximal correlation for spatial arrays in Core

Work at finite cutoff in the positive Core expansion under the hypotheses of [the ordinary inner calculation](YM4_Core_Inner_Conditioning.md) and [the operation calculation](YM4_Core_Seed_Correlation.md), with sufficiently small upper coupling. These use the real terms and the coupling identity of [The Densities of All Orders](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617). The statements below are for the disintegrations in those calculations. They are uniform in the number of spatial sites in the two arrays.

## From a coupling to maximal correlation

At fixed retained data let $A,B$ denote two random arrays. Give each a weighted Hamming distance with positive minimum nonzero distance and finite diameter on the given finite grid. Suppose the kernel from $A$ to $B$ contracts expected distances by at most $u$, and the reverse one by $v$. It suffices to have couplings with these costs up to arbitrarily small error. Then for all square-integrable functions of the separate arrays,
$$
 |\operatorname{Cov}(f(A),g(B))|
       \le \sqrt{uv}\operatorname{sd}(f(A))\operatorname{sd}(g(B)).       \tag{1}
$$
Indeed let $J$ map a function of $A$ to its conditional mean on $B$. On centred functions of $A$, $J^*J$ is positive self-adjoint. The Lipschitz seminorm of $(J^*J)^k f$ is at most $(uv)^k$ times that of $f$ by the two one-step comparisons. Every bounded function has finite seminorm. Centring bounds its iterated second norm by the oscillation, giving $\|(J^*J)^k f\|_2\le C_{f,\text{grid}}(uv)^k$. The spectral measure of $f$ is therefore supported in $[0,uv]$ if $uv<1$. Density proves (1). The power limit is taken at fixed finite grid, so neither diameter occurs in (1). Borel versions on feasible states suffice, and one can use the oscillation argument without any topology from the Hamming metric.

## Ordinary fluctuation arrays

Fix the label, outgoing data, outer variables and the other arguments of the ordinary inner integration. Additional common coordinate pins are allowed. Take $A$ and $B$ arbitrary disjoint subarrays of the remaining inner coordinates, distance $d$ between their sites in input units. With $m_n$ from [the weighted update estimate](YM4_Core_Inner_Conditioning.md#summing-the-influence-uniformly-in-the-pinned-values), the maximal correlation is at most
$$
                              e^{-d/m_n}.                           \tag{2}
$$
Here take periods larger than $4m_n$ as in that update proof. Otherwise use the bound one, or a constant prefactor on a cube. In particular no count of the pins or of the bonds in a time row multiplies the right side.

In fact use two values of $B$ differing at a set $I$. In the weighted update proof take the weights $\exp(\operatorname{dist}(x,I)/m_n)$ and keep the identical pins fixed. When $I$ is empty use the identical coupling. At each update the source in the recursion is now $|I|v_m/(2V)$ since only the pins in $I$ differ. Thus the expected **number** of mismatches on $A$ is at most $|I|e^{-d/m_n}$ in the upper limit. Do not replace this by the probability of at least one mismatch. Interchanging the two arrays gives the same bound. Apply (1) with unweighted Hamming distances. This uses the bounds on the real interaction including earlier scales, boundary and relic terms, through (2)–(3) of the ordinary calculation.

## Operation with the long components retained

Fix the output term and retained variables of the first-class sum including the pending fields. Use the positive augmentation by optional connected sets in [the operation calculation](YM4_Core_Seed_Correlation.md#an-estimate-for-the-summed-first-class-components). For an object $o$ let $s_o$ be its size and $w_o$ its majorant there. Write $b_*=\sup_z\sum_{o\ni z} w_o e^{3s_o}$. By [the Core seed bounds](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22409) and the small parameters in [the application](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23568), this can be taken sufficiently small. The connected families $J$ of these objects have positive integrated activities $z_J\le\prod_{o\in J}w_o$, support $S_J$ and size $s_J=\sum_{o\in J}s_o$. There can be overlap inside a family. By the admissibility and factorisation clauses, the law of the whole augmented configuration is a hard-core gas of these components with incompatibility at intersection or face contact. Given the components, their internal marks have independent normalised component laws. This is a finite set of possible component indices. The continuous internal variables are part of a mark. The rooted calculation of the operation proof, reserving $e^{s_o}$ on every object, gives
$$
                  \sup_x\sum_{J:S_J\ni x} z_J e^{s_J}\le b_* .     \tag{3}
$$
In particular this sum includes components consisting entirely of optional objects.

Let $A_0,B_0$ be two sets of cubes of distance $d\ge 8$. Retain as extra data the complete states, including absence, of all component indices of size at least $d/4$ whose support meets either set. This disclosure is made for a deterministic list at the fixed base. Occupied retained components delete incompatible indices, and no other factor changes. Let $A$ consist of the states of the remaining indices touching $A_0$ and $B$ those touching $B_0$. These are disjoint lists. With the retained data the original respective seed records can be read from these arrays. In this conditional law
$$
                  \rho_{\max}(A,B)\le C b_* e^{-d/4}.             \tag{4}
$$
Here and below a list with no random variation has correlation zero.

To prove this, give a change of a component state weight $s_J$. When changing pinned states on the $B$ list let $I$ index the disagreements and $S=\bigcup_{J\in I}S_J$. For identical pins couple identically. The conditional update of a component index $J$ is empty when blocked, and otherwise occupied with probability $z_J/(1+z_J)$ with its own mark. Use identical proposals in the two chains, accepting only when unblocked. If a differing neighbour $I'$ affects this update, its contribution to the expected new discrepancy is at most $z_J W_J$, using weights
$$
                   W_J=s_J\exp\!\left(\tfrac12
                           \max_{x\in S_J}\operatorname{dist}(x,S)\right).
$$
Then $W_{I'}=s_{I'}$ for changed pins, and for neighbours
$W_J\le (s_J/s_{I'})e^{s_J/2} W_{I'}$. Indeed the farthest point of the updated component can reach the neighbouring component in at most $s_J$ steps. By (3)
$$
           \sum_{J\sim I'} z_J W_J
                     \le 9 b_*\sup_{s\ge1}(s e^{-s/2})\,W_{I'}
                     =:\lambda W_{I'} .
$$
Take $\lambda<1/2$. Summing the random single-index update inequality over the $N_f$ free indices gives the recurrence for the expected free discrepancy
$$
 D_{k+1}\le(1-(1-\lambda)/N_f)D_k+
                             \lambda N_f^{-1}\sum_{I'\in I}s_{I'}.
$$
Start the two chains in their respective stationary laws and iterate. For an index touching $A_0$ its maximum distance from $S$ is at least $3d/4$ because every changed pin touches $B_0$ and has size less than $d/4$. Removing the exponential weights gives contraction in the component Hamming metric by at most $\lambda e^{-3d/8}/(1-\lambda)$. The argument in the opposite direction has the same constant. This proves (4) by (1), including arbitrary simultaneous changes of feasible pins. The empty free list requires no updates.

Before disclosure, the probability that the retained list contains an occupied component is bounded by $b_*(|A_0|+|B_0|)e^{-d/4}$ by deletion and (3). For records of *seeds* one may restrict both lists and the retained list to components with a seed meeting the respective set. Use the same update proof leaving all other indices free. Rooting (3) at such a seed then replaces $b_*$ in this last probability by $\tau e^{2N}$ in the notation of the operation calculation. The size factor in the exceptional probability has not disappeared. A shared rare indicator, when present in both records, can have maximal correlation one.

## Observation records and summation over all orders

Write $\mathcal C$ for the fixed arguments of the relevant integration, including the disclosed component list when using (4). For $X$ measurable on $(\mathcal C,A)$, and **any** increasing sequence of outcome fields $\mathcal C=\mathcal B_0\subset\cdots\subset\mathcal B_p\subset\sigma(\mathcal C,B)$,
$$
 \sum_{j=1}^p\|(P_{\mathcal B_j}-P_{\mathcal B_{j-1}})X\|^2
                 \le \rho^2\|(1-P_{\mathcal C})X\|^2 .            \tag{5}
$$
Here $\rho$ is the bound in (2) or (4). Use orthogonality on the left and apply (1) in each conditional law. This includes all previous outcomes on that side. It is an integrated inequality and does not confer the same contraction pointwise after an arbitrary reweighting. It allows $X$ to depend arbitrarily on the common data.

There is a multiscale use without an accumulated count of levels. At fixed cutoff on the unselected Wilson law take the [positive labelled Core history](YM4_Core_Labelled_Reverse.md), starting at its stop and sampling in reverse order. Expose the fixed arguments before the random array of each integration. For the operation augment by the optional objects, revealing the long list first. After each draw keep its whole outcome in the filtration. The auxiliary objects need no dependence on subsequent draws given the original state. For two square-integrable marks $X,Z$ of the entire experiment let $x_n,z_n$ be their martingale differences at these array draws, indexing the two kinds of draws separately. Other stages, including disclosures, have their own differences. In the centred conditional second-norm space of the draw use the projections $P_{A,n},P_{B,n}$ onto functions of the separate arrays with the common past. For a set of stages $I$ one has
$$
 \sum_{n\in I}\big|\langle P_{A,n} x_n,P_{B,n} z_n\rangle\big|
 \le \sup_{n\in I}\rho_n\,\operatorname{sd}(X)\operatorname{sd}(Z).
                                                                    \tag{6}
$$
Condition on the past, apply (1), then Cauchy–Schwarz in the past and the stage index. Orthogonality bounds each square sum by the original variance. In particular the bound holds for $Z$ equal to the globally optimal predictor given the entire far observed array. This is an estimate of the indicated projected terms of the true martingales. There is no premise that either martingale depends locally on a draw.

Here is the size at the temporal distances of [the delayed calculation](../../Working/YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid). Treat the noisy reached arrays as observations of the original field with private forward uniforms, never as Core states. For stages with physical cell width $s_n\le a_i i^{239}$, the two regions of observation (target windows versus the two far endpoint windows) are separated by at least $c\ell$, $\ell\asymp a_i i^{242}$, including the deciding margins for the truncated forward maps. Use the arrays over these two regions at each stage, allowing a fixed number of additional cells. In the physical coupling window [the ordinary radius bound](YM4_Core_Inner_Conditioning.md#summing-the-ordinary-steps-and-the-operations) applies. With $s_n\asymp a_j$ the ratio $\ell/s_n$ grows geometrically as $j$ increases from the first qualifying grid $j_0=i-O(\log i)$, where it is at least $c i^3$. The bound on $m_n$ grows at most as $C(1+\log(2+\log(2+j)))^2$. Hence in (6) the supremum is at most $C e^{-c i^2}$ on all those stages, uniformly in the finer cutoff.

In the same unselected history the total contribution of the long-list disclosure differences to the covariance of two marks bounded by $M$ is at most $C M^2 e^{-c i^3}$. Indeed the array counts at $j$ are at most $e^{Ci+Cj}$ for the growing spatial enclosure at issue. The probability estimates after (4) sum to at most $C e^{-c i^3}$ by geometric growth of the distances. At one disclosure the conditional prediction of a bounded mark is constant on the empty outcome given the previous data. Its conditional variance is at most $4M^2$ times the conditional probability of a nonempty outcome, using the empty value as a competitor. Sum the bounds and use Cauchy–Schwarz. This argument does not require independence of different operations. The estimates concern the unselected joint probability. An exterior selector can be included in the marks with its supremum cost, without claiming uniformity after division by a vanishing selection probability.

## Which terms are still present

For arbitrary marks the other two terms at such a draw are exactly
$$
  \langle (1-P_{A,n})x_n,P_{B,n}z_n\rangle
            +\langle x_n,(1-P_{B,n})z_n\rangle .
$$
There are also changes in the conditional means when the common background, outer arguments and coarser levels are exposed. In particular (6) is not a bound on the variance left after conditioning only on the far reached links. Even in the case of perfectly independent draws in every integration, a mark depending only on the retained background can have positive variance given those links. The estimates on the regular sums in [the Core induction theorem, part (iii)](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23622) bound contributions to the action. They do not identify the conditional law of that background after observing the noisy reached links. The labelled state and the observed reached field have different transition laws.

## A bound on the spatial array for the delayed Wilson increment itself

One can bound projected **squared norms** for the marks of [the delayed experiment, (7)](../../Working/YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid) without assuming localisation of either martingale. Use several different placements of the target, with identical far observations. This applies to the residual after the optimal far prediction.

Use the freedom in the powers of the time lengths in that calculation. Keep $a=a_i$, $h\asymp i^{-6}$, $w=C i^{240}a$, $a_r\asymp i^{179}a$, $\rho=C r^{62}a_r=O(i^{241}a)$. Take
$$
            \ell\asymp i^{253}a,\qquad b\asymp i^{261}a,
                  \qquad J=\lceil i^8\rceil .
$$
The earlier bounds use $\rho=o(\ell)$ and $(w+\rho+\ell+b^2)/b=o(h)$, both still true. Round compatibly as there. Choose $J$ lags in $[\ell,2\ell]$ separated by at least $c i^{245}a$. Every pair of target regions, including the two enlarged supports of each target and its reversal, is separated from the other pairs by at least $c'i^{245}a$. Each region can use the whole growing spatial enclosure. The two endpoint regions carrying the same $F$ are kept fixed. Use private forward uniforms for the different regions, with all their measurements on the same microscopic path.

Let $Y_j$ be the difference of the two reached predictors at lag $j$ in this list. By (6) and its proof there, on the selected probability $\nu$,
$$
       \|Y_j-(v_b-v_0)\|_2^2\le C_v(\ell+w+\rho),\qquad
       \|Y_j\|_2^2\le C_v b.                                      \tag{7}
$$
For the first estimate use the appropriate translated tables, each within $C_v\sqrt w$ of the row at its own time, followed by the Gram estimate over at most $2\ell$. The estimate for $Z-C$ uses the same two endpoint predictors at every lag. Constants are uniform by translation and the common lower distance to the two endpoints. The list is finite at fixed $i$, preceding the ordered limits. In particular (7) bounds **pairwise differences** on the common sequence even though the row need only exist in its limit.

Use the true $\nu$-conditional means $B_j(F)=\mathbb E_\nu[Y_j\mid F]$ at cutoff. On the unselected Core probability $\mu$ with the private uniforms, define
$$
              X_j=\sqrt{d\nu/d\mu}\,(Y_j-B_j(F)).
$$
Here use the original positive selector density at each finite outer stage, normalised to mass one, and augment conditionally on the microscopic links by the same Core law under both measures. The private uniforms can be fixed initially in the reverse filtration. This change of vectors, rather than a bound by the maximum of a selector, gives
$$
         \|X_j\|_{2,\mu}^2\le C_v b,\qquad
         \|X_j-X_1\|_{2,\mu}^2\le C_v\ell                          \tag{8}
$$
in ordered upper limit. Indeed the norms are exactly the selected norms, and $1-P_F$ is a contraction on that common selected law. No pointwise bound on a selected posterior is required. The same proof includes the unsubtracted $Y_j$.

For all stages with cell width at most $i^{241}a$ use the $J$ arrays of inner variables or component records over the $J$ target regions. Include a fixed number of extra cells at each stage. Distances are at least $c i^4$ in cell units at the coarsest such stage and grow geometrically thereafter. At each operation include in the common past the **union** of the long lists for all regions, using a quarter of the minimum separation at that stage. The same conditional proof of (4) works after these extra pins. No estimate of the probability of that list is used in (9) below. Denote by $P_{j,n}$ the centred conditional projections as in (6), with this common past. Write $\delta_n$ for the martingale difference at the array draw. Then in ordered upper limit
$$
 \boxed{\displaystyle
 \frac1J\sum_{j=1}^J\sum_n
          \|P_{j,n}\delta_n X_j\|_{2,\mu}^2
         \le C_v(b/J+\ell)=O_v(b i^{-8})=o(bh).}                 \tag{9}
$$
To see this, at any one draw the norm of the sum of the $J$ projections is at most $1+(J-1)\epsilon_i$, $\epsilon_i=C e^{-c i^2}$. Indeed for arbitrary vectors in the respective ranges, the squared norm of their sum is bounded by this constant times the sum of squared norms, by (1)–(4) on each pair and conditional Cauchy–Schwarz. Take the adjoint of this sum map. Apply the resulting bound to $\delta_n X_1$ and sum over $n$ by martingale orthogonality. For the difference from $\delta_n X_j$, contract each projection and sum over $n$ first, at cost at most $\|X_j-X_1\|^2$. This proves (9) by (8). All these arguments use a single common filtration for every placement. The same bound holds with any smaller array observations and the complete preceding history in that filtration.

This is a bound averaged over allowed placements, so in particular one may choose a placement at fixed $i$ on a common limiting extraction. It does not depend on a choice of a regular branch, or on a uniform conditional estimate in the observed values. It does not assert that all the martingale energy is in the displayed projections. For instance, $P_{j,n}\delta_n X_j$ is the change in prediction on seeing the indicated spatial array with the past held. It does not include changes accessible only on seeing this array **jointly** with the other free coordinates at the same stage. Also the already retained data, including coarse fields, have their own contributions to the risk in (7) of the delayed calculation. Equation (9) cannot be subtracted from the full risk as if those were absent.

### Holding the rest of the current integration fixed

In (9) one can first expose about each target a larger time interval, in the following precise sense. Enlarge the $J$ pairs of regions by up to one tenth the minimum separation, even taking their full spatial sections inside the chosen enclosure. In the ordinary integral reveal **every** coordinate outside their union before computing the new $\delta_n$. At an operation first reveal the long list for the enlarged regions and every component index that touches none of them, including absence. Use the centred projections on the remaining respective arrays with all these outcomes in the common past. Thus each projection can use arbitrary interactions with the entire revealed complement of the $J$ arrays. The same (9) holds. Indeed the modified filtration is still common to the $J$ marks. Conditional on the extra pins (2) still holds, and (4) holds on the remaining compatible indices. The other projections and all their pairwise estimates are then in the same conditional space. The adjoint argument and the martingale square sum are unchanged. For a fixed placement and finite grid the enlargement can wrap around the spatial torus as long as the time separation is preserved.

For a given mark, the other free arrays and their joint interactions are still uncontrolled. The projection on the closed sum of the separate array spaces has squared norm at most $(1-(J-1)\epsilon_i)^{-1}$ times the sum of the separate projected squared norms, by the lower bound for the same Gram matrix. The bound (9) concerns one matched array per mark. It gives no small bound on that sum for a single mark. The earlier disclosures at the same stage also need to be included when computing a full martingale norm.
