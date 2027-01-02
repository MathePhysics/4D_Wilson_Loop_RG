# Short column products with both adjacent Wilson fields fixed

The independent incoming noise in [the single-grid estimate](YM4_Short_Column_Noise.md) does not by itself give the conditional law when coarser outputs are measured. The following comparison uses both transitions. It concerns nonlinear functions of the actual products. We specify the extra indicators in the observation because they can be correlated with the packet.

Use one physical period and the positive selectors as in [the joint RG calculation](YM4_Rotation_RG.md). Choose any nonconsecutive set of reached outputs $i\ge r$, with a final noise step. Use $I=1+i$, $m=\lceil(\log I)^2\rceil$. At each selected level take disjoint deterministic ordered paths with one private segment of $m$ links apiece, as for the [near-width columns](YM4_Relative_Orientation.md). The remaining path pieces may be kept. Choose segments at pairwise distance at least $10i^{30}$ in lattice units within that level. For a fixed chart, selecting a separated subgrid still gives $N_i\asymp a_i^{-2}i^{-60}$ positions, counting area in physical units. Arbitrary subsets are allowed. The exponent here only accommodates the uniform truncation of the drift.

The base observation can contain the microscopic sides, other retained grids, and all nonprivate links within selected grids. It may be any subobservation of this data. Do not include auxiliary seed readings that use the private final draws or depend on the private values through another route. The target $f$ can be any bounded microscopic variable. All conclusions have constants uniform in the upper cutoff. Here the column lengths can be tied to their own grid at every level. For one prescribed physical width take the level or levels satisfying the near-width comparison for that width.

## A conditional experiment on product coordinates

Retain the microscopic input, the unselected grids and the independent decision uniforms for the transitions. On transitions **out of** selected levels, use the radius $i^{24}$ truncated centre computation from [the intermediate-grid proof](YM4_Rotation_RG.md#a-variation-on-the-intermediate-grid), with the same discrete choices. Do not truncate the incoming kernel. This changes the joint path law by a density ratio with absolute log at most $C\sum_{i\ge r} e^{-c i^{24}}$, including all decisions realised from uniforms, with the final noise integrated by its density. The original law is used again below. Conditional on the indicated data, the selected grids are independent since no transition contains two of them. On one grid the conditional density of $v$ is proportional to
$$
                             k(v)\,l_*(y\mid v)
$$
in the notation of the intermediate-grid calculation. The incoming factor is the product of final chords. The outgoing factor is the product of final chord densities evaluated at the fixed next coarser array $y$. Omit it if there is no outgoing step. This is a disintegration of the forward history, with no independent assumption about the inverse transitions.

Keep the links off the chosen segments. Use on each segment the product $u$ and the following shape. In order along the segment write $P_j$ for prefixes with $P_0=1,P_m=u$. Choose a measurable bounded Lie logarithm $L(u)$ of $u$, with $L(1)=0$. Such a choice follows from compactness, connectedness and minimising geodesics in the bi-invariant metric, with measurable tie breaking. Set
$$
                    R_j=\exp(-jL(u)/m)P_j,\quad 0<j<m.
$$
With $R_0=R_m=1$ the links at product $u$ are
$$
              v_j(u)=R_{j-1}^{-1}\exp(L(u)/m) R_j .
$$
The change from links to prefixes preserves product Haar, and at fixed last prefix so does the change to $R$. No derivatives across a choice of logarithm are needed. Varying $u$ changes each link by at most $C/m$ from its reference value at identity and costs a sum of distances at most $C$ on the segment. Fixed endpoint factors just translate the product coordinate.

Let $\mathcal C$ also contain the shapes. No truncated output position can see two chosen segments because of their separation, including the fixed block ratio and decision stencils. Consequently in the comparison law **all the product coordinates are conditionally independent given $\mathcal C$**, even with the two neighbouring fields specified. The shapes need not be observed in the prediction experiment.

## Uniform conditional spread on the regular segments

There is a $\mathcal C$-measurable indicator $g_x$ for each position such that, for every fixed $D$,
$$
     \sup_{x\text{ at }i}\mathbb P(g_x=0)\le C_D I^{-D},\qquad
     e^{-CI/m}\le q_x(u\mid\mathcal C)\le e^{CI/m}
                         \quad(g_x=1) .                             \tag{1}
$$
Here $q_x$ is the conditional Haar density of the product in the comparison law. The exception bound is per position. One must not multiply it by the total number of positions.

Use the reference links at $u=1$ for this segment. Require all their plaquettes and the other plaquettes in the $2 i^{30}$ neighbourhood to have defect below a sufficiently small fixed threshold. Require also that the absolute log gradients in the argument of each incoming chord on the segment, and of each possibly affected outgoing chord at the given $y$, be at most $C_0 I/m$ at these reference data. These conditions do not use any unretained product. In the outgoing requirement the gradient norm in the argument equals the gradient norm in the centre by bi-invariance.

For the probability bound, first check a stricter plaquette condition at the realised links and a gradient bound of $I/m$ at the realised centres and arguments. The former fails with superpolynomially small probability by [the fixed defect estimate](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect) and the polynomial neighbourhood size. For the latter the single-chord moment bound in [the two-noise argument](YM4_Short_Column_Noise.md#two-independent-groups-of-final-noises) gives at most $C e^{-c I/m^2}$ per chord under the forward law, before conditioning on its output. Use the incoming and outgoing draws at their respective steps. The previous changes of density are harmless. These checks are used only to bound the probability of failure of the reference conditions.

Throughout the passage to the reference and from it to any product use the paths $\exp(t L(u)/m)$ in the link formula. For late $i$ the $C/m$ deviations preserve the local regular branch with slack. All affected choices are fixed or irrelevant there. The [weighted derivative bounds for the drift](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) give bounded row and column sums of the differential in link coordinates, uniformly in the truncation. In detail the projection uses fixed paths and boundedly many occurrences per link. For the subsequent flow, the weighted contraction at a root gives an exponentially decaying bound on the effect of a specified input variation. Sum in either variable using the fixed change of lattice spacing. Thus each affected output centre moves by at most $C/m$, and the sum of its path lengths over the outputs is at most $C$. The chord log Hessian bound $CI$ transports the gradient requirements with a fixed increase in $C_0$. These facts prove the claimed exception probability and bound the change of the log of the product of both kernels by $CI/m$ at every product value. Normalising the one-product density proves (1), after adjusting $C$.

## Prediction with the neighbouring fields available

Let $\mathcal D$ consist of any allowed base observation, all the $g_x$, and the product array. At level $i$ pick $k_i$ out of the $N_i$ positions uniformly, independently between levels and of the fields. In these sets erase products for which $g_x=1$, retaining the others. Let $\mathcal D_-$ include the choices and all remaining observations. In the original law,
$$
 \|P_{\mathcal D} f\|_2^2-\|P_{\mathcal D_-} f\|_2^2
     \le C M^2\left[
         \left(\exp\left\{\sum_i(e^{CI/m}-1)k_i^2/N_i\right\}-1
                              \right)^{1/2}+e^{-c r^{24}}\right].    \tag{2}
$$
Indeed in the comparison law use the full predictor after independently filling the erased products with Haar. Conditional on $\mathcal C$, its average density ratio is the mixture over the choices of the product of $q_x^{-1}$ on erased positions. The second moment calculation in [the single-grid estimate (3)](YM4_Short_Column_Noise.md#removing-columns-while-keeping-all-other-data) applies jointly, since the positions are independent on this base. Intersections can only decrease on restricting to regular positions. Cauchy–Schwarz and the bound on $f$ prove the result there. Transfer both optimal payoffs by the uniform density comparison using the bounded variational formula. Neither prediction observes the shapes unless explicitly included in the base.

For sufficiently large $D_0$, one can take
$$
              k_i=\left\lfloor\sqrt{N_i}\exp(-D_0 I/m)\right\rfloor
$$
at all the selected levels at once. The sum of the error bounds tends to zero with $r$ since $\sum_{i\ge r} e^{-c I/m}\to0$. The expected fraction of skipped positions in each nonempty sample is superpolynomially small by (1). The prediction loss in (2) concerns an arbitrary single function of all the measured data, with no decomposition into a sum of responses.

## A larger removal with additional information

There is an exact splitting in the comparison law. At every regular position independently given $\mathcal C$ toss a coin of probability $\delta_i=e^{-CI/m}$. On success draw Haar, and otherwise draw the residual density $(q_x-\delta_i)/(1-\delta_i)$. Do not toss a coin on a failed position, and retain its original draw. The marginal is unchanged. Equivalently one may mark a realised regular product with probability $\delta_i/q_x(u\mid\mathcal C)$ using an independent uniform. Given the marks and the unmarked products, the marked values are independent Haar and are independent of the microscopic input and base observations. This follows by conditioning first on $\mathcal C$ and then averaging since the marked law is constant.

Thus the prediction based on the base and the full array is bounded in squared norm by the prediction using the base, marks and the unmarked array, up to $C M^2 e^{-c r^{24}}$ in the original law with the same marking kernel. For the separated chart grids, $\delta_i N_i=N_i^{1-o(1)}$ positions are marked in expectation up to a factor tending to one. With high probability at least half this number are marked by the per-position failure bound, Markov's inequality for the failed fraction and the conditional binomial bound. These marks are **additional information**. Their distribution given the observed array depends on the hidden preparations. This last comparison cannot be used as an independent erasure estimate.

The long-column independence conclusion does not follow here. Even in (2) the regularity indicators are present on both sides, and the number of independently erased products is sublinear. For an initial observation without the indicators, monotonicity gives an upper bound using the right experiment with indicators. A small loss upon independent erasure without the indicators does not follow by subtracting two such upper bounds.

## Removing the indicators on the row-transfer diagonal

There is a stronger result on the terminal range of [the fixed defect estimate](../../Working/YM4_RG_Fixed_Defects.md). It includes the prescribed short width $w/a_i\asymp(\log i)^2$ on the slow row-transfer diagonal. Use a straight private portion of length at least $m$ in each column. One can use **every column** of one coordinate chart and consecutive reached grids, with no indicators in the observations. For a full square array of $n_i\asymp a_i^{-2}$ columns, erase a uniform subset of
$$
                  k_i=\left\lfloor\sqrt{n_i}\,
                             e^{-D_0 I/\sqrt m}\right\rfloor         \tag{3}
$$
positions independently between levels. Allow observations of the other link data off the private portions as above. Let $\mathcal D$ now be the original observation without regularity indicators, $\mathcal D_-$ the data after erasure with the choices recorded. For large fixed $D_0$ and all late $r$,
$$
       0\le\|P_{\mathcal D} f\|_2^2-\|P_{\mathcal D_-} f\|_2^2
                     \le C M^2 \sum_{i\ge r} e^{-c I/\sqrt m}.       \tag{4}
$$
The estimate allows a nonlinear joint table of all the retained products, even a different optimal table for every set of erased positions. It uses the base observation specified at the start of this note. In particular a coarser **field** can be included. An auxiliary record of the private proposal seeds is not part of this comparison.

### Choosing a free subsegment without disclosing the choice

First work at a single grid and on a separated class as before, retaining the other grids, and truncate just its outgoing calculation. Let $B$ be the fixed bound of the defect estimate on boxes containing one column, using a fixed small threshold below the slack needed for the regular rule. Split the private portion into $B+1$ candidate subsegments of lengths $s\asymp m$ separated by fixed buffers. Around each subsegment take a fixed-radius neighbourhood containing all the input links of any path, choice or mask that can change upon varying the subsegment. These neighbourhoods can be made disjoint, by the fixed block ratio, fixed decision stencils and bounded projection paths. The radius here is for the decisions, not for the tail of the drift.

Compute the shape on each candidate separately. Call it passing if the field obtained by resetting its own product to identity in that shape has defects below a second small threshold in its decision neighbourhood. Choose this threshold with slack above the first and below the threshold for regularity. Resetting changes each link by at most $C/s$, so a neighbourhood free of the first defects passes, and a passing neighbourhood stays regular for every value of its product. Except with probability $C e^{-c I}$, every column has a passing candidate by (1) of the fixed defect estimate. Take the first passing candidate. Keep every other link on the column, including all links if no candidate passes, and retain the chosen shape. The choice is invariant under changing this product, since the earlier checks are disjoint and the chosen check uses only the shape and its surroundings. Thus in the Haar change of variables the selection puts **no further condition** on the chosen product. This choice is internal to the integration.

On such a fibre every affected decision remains fixed or irrelevant. A distant failed gate need not be regular. At fixed masks the [weighted drift bound of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) gives, for an outgoing centre at $z$, a length bound $C b_z/s$ along the reset path or its reverse, where
$$
        b_z=\sum_{e\ {\rm on\ candidate}} e^{-c\,{\rm dist}(z,e)},
       \qquad \sup_z b_z\le C,\qquad \sum_z b_z\le C s.
$$
Here distances use the input grid and fixed blocking ratio. Indeed a changed deterministic projection link has bounded range and length $O(1/s)$. In the drift the weighted estimate for a specified input at a root has an exponential tail. Sum over the changed projection links. This argument uses [the fixed-mask row estimates](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555), including deleted rows, and does not require a defect-free neighbourhood of the truncation radius.

### A bound simultaneous on all columns

For each candidate, at the realised data denote by $S_e$ the norm of the incoming chord score and $S'_z$ the norm of the outgoing chord score at its realised output. Except at cost $C e^{-c I}$ simultaneously on the entire period,
$$
             \sum_{e\ {\rm on\ candidate}} S_e+
                         \sum_z b_z S'_z \le C_* \sqrt{I s I}.      \tag{5}
$$
To prove this, condition separately at each step before the chord draws. The incoming scores are independent there, as are the outgoing scores at their step. A score norm has exponential moment at $t\ge0$ bounded by $C_G e^{C I t^2}$ by resolving into a finite set of signed coordinate directions. For the weights in $[0,1]$ use convexity of the log moment to multiply its bound by the weight, first rescaling weights by their fixed maximum. The log moment of either sum is at most $C s(1+I t^2)$. Exponential Markov at $t$ a suitable constant times $C_*/\sqrt s$ gives $e^{C s-c C_*^2 I}$. Here $s=O(\log^2 I)$. Choose $C_*$ large enough for the exponential count of all columns. Use both estimates unconditionally by the union bound. This also proves (5) in the law with the outgoing truncation, as it is a normalised forward step.

For a passing candidate move from the realised product to identity and on to any other product. The incoming log weights change by at most
$$
                   (C/s)\sum_e S_e+C I/s
$$
by the chord Hessian bound. For the outgoing factors use the lengths $C b_z/s$, the equality of centre and argument gradient norms and $\sum b_z^2\le C s$. Their cost is at most $(C/s)\sum_z b_z S'_z+C I/s$. Thus, simultaneously for all the active products, the log oscillation on their fibres is bounded by $C I/\sqrt m$ on (5). This is an oscillation of the entire conditional density and therefore a property of the hidden base alone. No conditioning on (5) is needed. On a separated class the products factor given that base as before, with full-column products obtained by fixed translations. The failure of either existence or the oscillation bound on any of these fibres costs $C e^{-c I}$ in total.

### Erasure on a dense array

Given the hidden base on a successful fibre, replace the selected products by independent Haar values. The density comparison for the random mixture is the same as in (2) with exponent $C I/\sqrt m$. On failed fibres compare bounded payoffs by $C M^2$ directly. Both the original and Haar-filled experiment keep the same hidden base law for this calculation. The predictor in the filled experiment requires **only** the remaining observations and independent Haar draws. The product positions to omit are chosen independently of every hidden variable. This proves the independent deletion bound for a separated class with an additive $C M^2 e^{-c I}$ error, restoring the original transition by its uniform density ratio. No passing indicators have been included in either prediction.

In a coordinate chart partition the columns into $P_i\le C I^{C_1}$ separated classes of comparable sizes $N\asymp n_i/P_i$ by parameter residues, increasing the separation constant if necessary for the transverse slopes. Condition on the counts in each class of a uniform sample of size $k_i$. Within the classes the samples are independent uniform subsets. Perform the comparison one class at a time, retaining the earlier deletion choices and their remaining data. Even using the worst count $k_i$ in each class gives
$$
                (e^{CI/\sqrt m}-1) k_i^2/N
                        \le C P_i e^{-(2D_0-C)I/\sqrt m}.
$$
Sum over classes. Perform the same telescoping of **optimal prediction norms** over the levels, using the one-grid estimate in the original law each time with any observations retained at the other levels. Thus consecutive grids are allowed and no simultaneous truncation of adjacent transitions is used. This proves (4).

The loss in (4) tends to zero while $k_i=n_i^{1/2-o(1)}$. A complete deletion has $k_i=n_i$ and lies outside the estimate. The proof controls dependence that is destroyed by these random omissions. A prediction recoverable from the remaining products could still contribute.
