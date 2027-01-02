# Arbitrarily small powers in the sparse Wilson estimate

Use the unselected positive periodic law, the microscopic surfaces and the hypotheses of [the sparse conditional estimate](YM4_Sparse_Conditional_Decay.md), with the two estimates on microscopic annuli used there. Allow additional independent random variables at specified positions. Include them in the field when taking cuts. They can also simply be ignored at the conclusion.

The following version is useful when the earlier information consists of outcomes depending on the field itself. Fix $0<\alpha<1$ and any $\gamma>0$. Let $\ell=h_K^{1-o(1)}$ be a physical radius with $\ell/h_K\ge K^{C_*}$ for a sufficiently large fixed $C_*$. This last allowance is just for the starting reverse and annulus margins. At each position $x_i$ read an arbitrary function $C_i$ of the microscopic field and the additional random variables within radius $\ell$. Assume
$$
 \#\{i:x_i\in B_s(x)\}\le C K^{\gamma/100}(s/\ell)^3
                \quad(s\ge\ell).
$$
With $\lambda_i$ a fixed reference probability for each output, suppose either that $C_i$ takes a designated default value except on an event of probability $\le K^{-\gamma}$, or, for a local conditional probability kernel with its own private random draw,
$$
             \mathbb E\|\mathcal L(C_i\mid U,\xi)-\lambda_i\|_{\rm TV}
                                                  \le K^{-\gamma}.     \tag{1}
$$
Here $U,\xi$ contain the entire common field including any shared auxiliary variables, before the private draws. The default formulation gives (1) up to factor two by taking a point mass. It permits arbitrary disclosure on the exceptional event, including its detection by the observer. The private draws are independent, but overlapping local readings can be arbitrarily dependent through the common field. There is no independence assumption about the exceptional events.

Let $\beta(A,B\mid C)$ denote integrated variation distance from the conditional product at the complete list of observations. For the inner ball $U_\ell$ and the entire exterior $U^R$ with common centre, we prove
$$
          \beta(U_\ell,U^R\mid C)
                 \le C K^{A_1}(\ell/R)^{7/2},
                        \qquad \ell\le R\le\ell^\alpha .            \tag{2}
$$
The power $A_1$ can be taken arbitrarily small positive by reducing parameters. The estimate is uniform over deterministic sublists. In particular there is no large required exponent on an independent probability of observing a local patch. The allowance in the counting hypothesis has been chosen for simplicity.

## Using two different spacings in the annulus argument

We give details about the exceptional exponents. Use $b=K^\delta$, with $\delta>0$ as small as necessary, on a chain of concentric annuli of radii $s,b s$. The local estimates required from [the Wilson shell argument](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#two-local-comparisons) are these.

* For two whole regions separated by a ratio $b^\theta$ with fixed $\theta>0$, the joint law has ratio $1+O(b^{-\theta(4-\rho)})$ to the product apart from an additive variation error $O_q(K^{-q})$ for every $q$. Only finitely many $\theta$ are used. The ratio allows fixed factors in the radii.
* Events on individual annuli, each of probability at most $K^{-q_0}$, have joint probability at most $K^{-q m}$ on $m$ prescribed positions if $q_0$ is sufficiently large after $q$. This is the weighted comparison (3) and the nested charge estimate used in the sparse proof. For a list already separated by $C_2\log K$ in the mesh indices, with $C_2$ sufficiently large for all the enlargements and nested charges, one can use $q_0=2q+2$, with **no loss depending on $\delta$**. Indeed directly iterate (3) on the separated list, choosing the power in its remainder sufficiently large. Each factor either costs $2K^{-q_0}+O(K^{-q_0})$ or inserts a disjoint charge at price $e^{C_{q_0}\log^2 K}$. At the leaves use the $\exp(-c m'\log^5 K)$ bound for the $m'$ inserted charges. The additive errors $e^{-cK^{3/2}}$ absorb all choices and the fixed-exponent costs on a chain of length $O(K/\log K)$. One may take the logarithmic charge power strictly larger than three as in [the nested estimate](../04-Wilson-RG/YM4_Nested_IV_Defects.md). The necessary spacing constant is fixed independently of $q_0$. The two local inputs also hold with independent seeds in the respective regions by integration.

For a *small* exponent $u>0$ a direct thinning to the widely spaced annuli in the second assertion can lose too much. Instead, for any local annulus events $E_i$ of probabilities at most $K^{-u}$,
$$
       \mathbb P\{\text{at least }\eta n\text{ of the }E_i\}
                 \le C K^{-c\eta u n}                             \tag{3}
$$
with a numerical $c>0$, for fixed $0<\eta<1$ and sufficiently late $K$. We will only need fixed $\eta$ or a fixed multiple of $\delta/u$. An equivalent bound with a numerical exponent loss holds for simultaneous events on an arbitrary prescribed sublist. Here is the proof of the latter version, so no initial power depending on the large spacing is lost.

From a prescribed list of $m$ positions keep every third one. The event of a kept annulus may use a fixed small enlargement of that annulus, including its end surfaces. It remains separated from the next by at least a fixed power of $b$. Divide the retained list into blocks of a fixed number $L$ of events, with $L$ large enough that consecutive block starts are separated by $C_2\log K$ in mesh indices, and $u L$ large. For any block of $l\le L$ events the first local input, applied to one event and the earlier ones together, gives a probability at most $K^{-u l/2}$. Indeed $L$ is fixed, so take the absolute error exponent larger than $2u L+10$. If the entire list is shorter than $L$, use this bound alone. Otherwise use just the full blocks, which retain at least half the positions of the thinned list.

For each full block take a microscopic separating surface just before its first event and condition the block event on the field up to that surface. The conditional probability $r$ is a function of the surface alone by the original Markov property. If needed use a slightly thickened surface to include the seeds and the one-step margins. The event $\{r>K^{-u L/4}\}$ has probability at most $K^{-u L/4}$. These events at the starts of blocks are widely separated *single-surface* events. The second input bounds their simultaneous probability on any $k$ prescribed blocks by $K^{-u Lk/16}$ for $uL$ sufficiently large. If instead $r\le K^{-uL/4}$ is required together with the block event on $k$ prescribed blocks, the tower property in the increasing order of the surfaces gives $K^{-uLk/4}$. At least half of the full blocks must have one of these two types. Sum over the choices of blocks, absorbing the fixed exponential counts for late $K$. This proves the assertion with a numerical exponent loss independent of the large spacing. In choosing the preceding surfaces one can use an inward shift by a fixed fraction of the radius, and at the beginning start a fixed factor farther from the microscopic grid. A further union bound gives (3). This argument needs no weighted estimate on the entire wide block.

## Conditioning on arbitrary local reports

First take finite outcome partitions at each cutoff. Use as states $X_i$ the whole microscopic shells of width $10\ell$ at successive radii $s_i$, starting at $s_0$ comparable with $K^{2\delta}\ell$ and ending before $R/2$. Rounding by fixed factors leaves gaps much larger than the shell widths. Keep the common seed variables in these shells as well. Assign each report to an interval of the chain containing its entire dependence when both end shells are included. For instance assign by its centre. Reports before and after the chain belong to their end regions. This use of thick states is necessary for functions reading across a cut. Conditional on the states the interiors and private draws in different intervals are independent.

For each interval let $c$ denote all the reports assigned to it. Use the true forward kernel $P_i(x,dc\,dy)$ and the replacement kernel
$$
              Q_i(x,dc\,dy)=\mathcal L(dc\mid x)\mathcal L(dy\mid c)
$$
as in [the conditional two-path identity](YM4_Sparse_Conditional_Decay.md#an-identity-for-two-paths-with-common-observations). Use a star to include the original incoming marginal. The ratio $w_i=dP_i^*/dQ_i^*$ exists for finite report alphabets. Indeed the two distinct state shells before conditioning have joint density relative to their product by the strictly positive lattice probability and the independent seed law. This remains absolute continuity relative to the product of their own conditional marginals on each positive-mass report, by the marginal densities of the restricted joint law. Strict positivity of $w_i$ is unnecessary. Conditional ties or zero alternative weights in the interchange proof are treated on the original pair of paths.

Suppose $|w_i-1|>\epsilon_b=b^{-3.7}$ has probability at most $K^{-u}$ under each of the two starred laws. Then the probability of a bad ratio in at least one of the four pairings of two conditional paths, simultaneously at $m$ specified positions, is at most $K^{-c' u m}$ with a numerical $c'>0$. In fact for bad ratios in the original two paths use (3) in its sublist version. For the event that the conditional bad probability at the incoming state under $Q_i$ exceeds $K^{-u/2}$ use that version with $u/2$. The remaining possibility is a bad crossed pair with good original ratios and both conditional bad probabilities at most $K^{-u/2}$. Equations (4) and the segment exchange in the cited proof cost at most $2^k K^{-uk/8}$ on any $k$ such positions. To recall why, replacing the $k$ transitions by $Q_i$ gives density $\prod w_i$ of the original single chain. With two copies conditional on the reports the numerator at those positions is at most both the square of the conditional normaliser and $4^k$ times the alternative probability. Their geometric mean cancels the denominator. Exchange the disjoint segments at every other specified position and use the incoming conditional bounds on one chain. This calculation requires exactly the factorisation of $Q_i$ at a fixed report; the observation itself need not be raw link data. At least a fixed fraction of the positions have one designated type and orientation. This gives the asserted numerical loss.

In the two-path interchange the factors for equal and opposite sign choices are $w_i(x,c,y)w_i(x',c,y')$ and $w_i(x,c,y')w_i(x',c,y)$, respectively. Hence good transitions cost $C\epsilon_b$ and all others at most one in the product (5) of the cited proof. Expanding with the bad indicators gives a variation bound
$$
                  2(C b^{-3.7}+K^{-c'u})^n                      \tag{4}
$$
over $n$ transitions. For $\delta$ small enough compared with $u$ this is at most $2 b^{-7n/2}$. The loss at the initial and final radii costs at most $C K^{14\delta}$ in (2) including fixed rounding factors. If there are no complete transitions this follows from the trivial bound two.

## Closing the induction with a small prescribed power

Take $u=\gamma/100$, then choose $\delta$ sufficiently small for (4), the local comparisons and the estimates below. One can take $A_1=20\delta$. Induct on the outer distance in microscopic units as in the sparse proof. To establish the ratio hypothesis in an interval of radii $s,b s$ first retain the reports with centres inside $b^\kappa s$ or beyond $b^{1-\kappa}s$ within that interval. Use $\kappa,\rho$ small enough that $(1-2\kappa)(4-\rho)>3.8$. Including the terminal shells with the respective groups still permits the first local comparison at ratio comparable to $b^{1-2\kappa}$. Conditioning on the two separate lists of reports gives relative error $O(b^{-3.8})$ and arbitrarily small polynomial remainder for the joint versus its conditional product over these reports. To justify this, clip the initial ratio to the allowed band at the variation cost, integrate that ratio in either variable and divide the four factors at fixed reports. Restore the original law by contraction and the integrated variation inequality for conditional laws. This proof allows arbitrary functions of each of the two groups.

Add the other reports in deterministic order. For one of them, $C_k$, write $T$ for the previous reports in this interval and $Y$ for the two state shells. The integrated variation change of the conditional joint law of $Y$ is $\beta(C_k,Y\mid T)$. By the induction hypothesis at radius $s/3$ about its centre the change is at most $C K^{A_1}(\ell/s)^{7/2}$. The sublist of prior reports retains all the original marginal bounds. There is another bound $C K^{-\gamma}$, since replacing just this report by its independent reference in (1) costs $K^{-\gamma}$ even retaining $Y,T$. Its private draw is independent of the others. This also treats an exceptional report that reveals its own location and surrounding field, including the information in the event of **no** report.

Use the geometric interpolation of these two bounds with weight $1/10$ on the latter. The sum of the changes over all additions is at most
$$
   C K^{\gamma/100+3\delta+9A_1/10-\gamma/10}
                        (\ell/s)^{\,63/20-3} \le C K^{-\gamma/20}
$$
for sufficiently small $\delta$. The positive final exponent of $\ell/s$ is why a fractional power can be paid here. Restoring the two conditional marginals costs at most twice this bound. Lift the initial comparison on the two groups to all the reports by adjoining the added reports in their conditional marginal given the initial reports, independently of $Y$ there. The relative error is unchanged in this lift. The variation changes just bounded therefore imply the desired estimate on $P_i^*,Q_i^*$ with relative error at most $\epsilon_b/2$ and absolute remainder $O(K^{-\gamma/20})$. On either exceptional ratio set divide the error by $\epsilon_b/2$ and use (1) of this comparison again for the other marginal. This gives $K^{-u}$ in both laws for late $K$. Equation (4) closes the induction.

For general observations increase their finite measurable partitions at fixed cutoff. For any finite partition of the endpoint fields the conditional cell probabilities and products converge in first norm by martingale convergence. Increasing finite partitions of the endpoint fields then gives the full integrated variation by monotone approximation of variation on a generating algebra. All spaces here are finite-dimensional standard Borel spaces or countable products thereof. This proves (2).

## A thick set of candidates and a second, exceptional range

Here is a variant for a band that has polynomially many rows. Let $H=K^{A_*}\ell$ for a fixed $A_*>0$, and suppose the list satisfies
$$
          N(B_s)\le C \min\{K^\nu(s/\ell)^4,\ K^A(s/\ell)^3\},
                      \qquad s\ge\ell ,                           \tag{5}
$$
where $A$ is fixed and $0\le\nu<\gamma/8$. Allow these two kinds of reports.

* At short range use an independent Bernoulli variable of parameter $\le K^{-\gamma}$ per candidate, revealing any local data within $\ell$ if active. Give the observer the Bernoulli decisions too.
* At range $H$ use any report with a default, the probability of leaving the default being $O_q(K^{-q})$ for every fixed $q$. These can be functions of the microscopic data and common independent seeds. Include the decisions about leaving the default in the results. The number of reports of either kind obeys (5) with a fixed factor, or just its second bound for the latter kind.

One may give the observer all the common independent seeds. Short-range candidates when active may simply reveal the full raw array of their ball. The activation variables of this kind must be independent of the seeds and the long-range reports, including reports not yet used. All decisions are before choosing a prediction function. Then
$$
        \beta(U_H,U^R\mid C,\text{seeds})
                      \le C K^{A_1}(\ell/R)^{7/2},                 \tag{6}
$$
for $H\le R\le\ell^\alpha$, with $A_1$ fixed. Use $\ell/h_K$ sufficiently large as above. Here $C$ includes the observed reports and decisions. This estimate is averaged over the seed and decision variables.

To clarify the use of known seeds in the proof, condition on them at the start of the path calculation. The unobserved Wilson law is unchanged. Use the original state shells without the additional seeds. The kernels $P_i,Q_i$ now depend also on the fixed seeds and pattern. All events concerning their one-step ratios and the functions $u_i$ in the two-path proof use only the seeds or activations incident on that interval. Thus their small-probability estimates averaged over the seeds can be used in (3) on the joint one-path law, with the independent variables included in the corresponding enlarged annuli. In the block proof of (3) a kept block may have events reaching the initial shell: take the preceding surface slightly farther inwards, with the seeds of all those events still ahead. Distinct retained annuli have disjoint determining regions for the seeds. The segment interchange is at fixed seeds, so none of its losses depend on the fixed values. All inductive estimates below concern expected conditional variation and require only marginal bounds on the rare reports.

First consider the short reports alone. For any fixed $D$ and any sufficiently small $\varepsilon>0$, on
$\ell\le R\le K^D\ell$ one has
$$
       \beta(U_\ell,U^R\mid C_{\rm short},\text{seeds})
                       \le C K^\varepsilon(\ell/R)^{4-\varepsilon}
                                                                  \tag{7}
$$
provided $(D+1)\varepsilon<\gamma/8$. For detail, repeat the induction for (2) with target exponent $4-\varepsilon$, the threshold $b^{-4+\varepsilon/2}$ and $\kappa,\rho$ small enough that the first comparison on the two end groups costs $o(b^{-4+\varepsilon/2})$. In adding a middle report use its **independent activation** before applying the induction with the earlier sublist. Its expected cost has the full extra factor $K^{-\gamma}$, without taking a fractional power of the distance estimate. The sum of all the middle costs is bounded by
$$
              C K^{-\gamma+\nu+4\delta+\varepsilon}
                              (s/\ell)^\varepsilon
                        \le C K^{-\gamma/2}.
$$
Take $\delta$ sufficiently small for the earlier argument with $u=\gamma/100$ and the new target, also so that $20\delta<\varepsilon$. Thus (4) with the new threshold gives (7). All constants in this finite-power range may depend on $D$. The one-step comparisons on the enlarged regions have the required margins by taking $C_*$ sufficiently large.

The same (7) holds for the two kinds together in this range, for a central ball of radius $\ell$. To check this for the comparison at $R$, first disregard long reports with centres within $3(R+H)$ of the centre. Their total nondefault probability is smaller than any power by (5) and the prescribed range $R\le K^D\ell$. Observing this portion instead of constant defaults changes the joint probability, including the already retained short reports, by this variation error. All remaining long reports are functions of the exterior beyond $R$ and the known seeds. Appending these to the conditioning increases the integrated conditional-product error by at most a fixed factor by disintegration, since that exterior is one of the two endpoint variables. This proves (7) with a changed constant. No event conditioned on earlier outcomes was assigned its marginal probability.

Now take $A_1=10(A_*+2)$ and choose $D$ so large that $D/2>A+A_1+20$. Use (7) through $K^{D+1}\ell$, making its $\varepsilon$ small enough there. For (6) use the chain starting at $K^{2\delta} H$, with shell widths $10H$ and the original target $7/2$. Induct on the outer distance for (6), including arbitrary earlier sublists. With the short reports, for $s\le K^D\ell$ apply (7) at $s/3$ in adding one report. For $s>K^D\ell$ apply the induction bound (6) there since the short report fits inside the larger central ball as well. The sum of short-report costs in the first case has the same $K^{-\gamma/2}$ estimate as above. In the second it is at most
$$
                 C K^{-\gamma+A+3\delta+A_1}(\ell/s)^{1/2}.
$$
For a long report interpolate the induction bound (6) at $s/3$ with its arbitrarily small nondefault probability using the same $9/10$ exponent as before. The total is at most
$$
       C_q K^{A+3\delta+9A_1/10-q/10}(\ell/s)^{\,63/20-3}.
$$
Take $q$ large. This proves the ratio condition with a fixed small $u>0$ and all sufficiently small $\delta$, and hence (6). The initial and final rounding now cost at most $K^{A_1}$ by the choice of that exponent. If necessary use a smaller fixed $\alpha$ for these comparisons. This proof allows full four-dimensional density in a band of any fixed polynomial thickness.

For use at a fixed positive spatial gap one can keep the same conclusions with arbitrary observations contained in the exterior group, using disintegration as in the proof of (7). For positive bounded selectors at the permitted distances first tilt the two measures by the exterior density and then restore the conditional marginals. The errors increase at most by a constant at fixed selector bounds. These statements are for the original Wilson probability, without an independence hypothesis on different regions of a reached field.

## A fixed heat time for the entire reached band

We apply (6) to the [Wilson heat observation](YM4_Sparse_Conditional_Decay.md#application-to-a-weak-heat-observation-of-the-whole-reached-band). In its notation take $j=K-o(K)$ with $K-j$ larger than a sufficient fixed multiple of $\log K$, $a=a_j$, $w=a(1+j)^{65}$. Write $Z$ for the entire reached field in $|t|\le w/2$, with $Z_s$ its independent link heat observations. Take the bounded compact positive-clearance packet $F$, its row prediction $f$, the raw banks $\mathcal B(d)$ and the same $T_*=\mathcal B(d_K)$ there, choosing $a^{1/12}\le d_K\le a^{1/24}$ by the small gain on enlarging to $\mathcal B(d_K/2)$. Then there is a **fixed** finite $s_0$ depending only on the group and the metric such that
$$
 \|P_{T_*,Z_{s_0}} f-P_{T_*}f\|_2^2=o(1)\|F\|_\infty^2,\qquad
 \|P_{Z_{s_0}}f-\mathbb E f\|_2^2=o(1)\|F\|_\infty^2.            \tag{8}
$$
The mesh limit is at fixed period and selector bounds here, with the same transfer of the upper input as in the cited application. The argument permits the auxiliary random gauges of the version with no sides. In the first assertion we can keep the ordinary heat observations themselves. The previous upper endpoint there grew as $\log j$.

### A local representation of the heat readings

Choose $p_0>0$ small enough that the count of connected sets of $m$ lattice edges containing a designated edge times $p_0^m$ is bounded by $C e^{-c m}$ in four dimensions. This follows by counting walks of length $2m$ on the bounded-degree graph. Choose $s_0$ with $\|k_{s_0}-1\|_\infty\le p_0/2$ for the heat density at identity. Give every edge of $Z$ an independent coin of probability $p_0$. Inactive readings are Haar. On active edges use the translated density
$$
                      k'=1+(k_{s_0}-1)/p_0 .
$$
This is smooth, bounded below by $1/2$ and has bounded log derivative. First all these choices are independent of the field.

In the first assertion we may act on $V_j$ by independent Haar gauges at vertices of radial distance less than $9d_K/10$ from the sphere, leaving the rest unchanged. The true joint law with $T_*,F$ is unchanged. Indeed lift the changes to the embedded sites at the finer levels and use gauge invariance and covariance of the normalised steps. No such site is incident on an edge of $T_*$, or on a packet or selector argument at the specified distances. In the second assertion rotate at every vertex of the band. The rotations are private in generating the readings. They will be integrated, never disclosed. The introduction of these rotations is before the truncated computation below.

Take $\gamma=1/16$ and $\eta>0$ sufficiently small, say $4\eta<\gamma/10$. Put $\ell=a K^\eta$ up to a fixed constant, and $H=K^4\ell$. Use the following common independent seeds: the active graph, the forward choice variables and independent lists of proposals at every centre for the chord draws. Use the shared acceptance prescription of [the local forward construction](../../Working/YM4_History_RG.md#an-overlapping-cover-without-a-spatial-separation-hypothesis). It selects exactly the desired conditional density and has disagreement probability at most twice the variation distance for two centres in a common list. All these inputs can be assigned their original physical positions.

First truncate the true forward drifts to radii $k^2$ at their respective output levels $k\ge j$. This costs $O(e^{-c j^2})$ in joint variation by the normalised chord bound. Use the resulting links for the complete computation, with the private site rotations as just specified. Their dependence is within $C K^2 a$ in physical distance. Also compute a second path with radii $\lfloor K^{\eta/2}\rfloor$ throughout, using the same seeds. Its dependencies are within $C K^{\eta/2}a$. In a given box of radius $K^{\eta/2}a$, the probability of any mismatch of the two outputs is smaller than every power. Indeed in the shorter backward dependencies, when the preceding inputs agree on the stencils, the log density discrepancy is at most $C K e^{-c K^{\eta/2}}$. If the number of earlier levels is larger than $O(\log K)$ the count at the finer end of a full backward cone need not be polynomial. In this case use instead for the second path the radii
$$
        \min\{\lceil k^2\rceil,\,
               \lceil K^{\eta/2}(a/a_k)^{1/2}\rceil\}.
$$
The physical sum is still $O(K^{\eta/2}a)$, the changed levels number only $O(\log K)$ and a first disagreement at one of those levels pays the same bound or a smaller one. This proves the claim for arbitrary depths in the indicated range by using this latter convention throughout.

For a component with $\le K^{\eta/2}$ active links the vertices fit in a box of radius $K^{\eta/2}a$ about any one of its sites. Use a deterministic owner. In the complete computation require agreement with the shorter path there and on the fixed enlargement needed for the following fillings. Also require all the reached plaquette distances in that enlargement to be $\le K^{-1/4}$. Its failure probability at any specified position is smaller than every inverse power by the [small-plaquette estimate (4)](YM4_Heat_Response.md#a-convex-restriction-allowing-larger-link-errors-than-plaquette-errors) and its proof, because $X_j\asymp K$ and $\log^5 K/\sqrt K=o(K^{-1/4})$. This argument uses the single-position probability before the global count. The estimate applies after restoring the true path in variation.

For such a component inside the rotated set and passing these conditions, put its links in a coordinate tree gauge in its box. Each link has distance at most $C K^{\eta-1/4}$ from identity, by plaquette fillings of the tree returns. No frame of the tree is supplied to the observer. Let $q_V$ be the product of the $k'$ densities on this component averaged over its vertex Haar gauges. Comparing in the chosen tree frames and then integrating the frames gives
$$
     |\log(q_V/q_1)|\le C K^{3\eta/2-1/4},\qquad
                      q_V\ge(1-K^{-\gamma})q_1 ,
$$
where $q_1$ uses the field with identity links. The bound is pointwise on the measured array. The component always uses its **actual** group factors, with arbitrary cycles allowed. It has bounded size in this comparison only on the indicated event. Because the active components have disjoint vertex sets, their averaged kernels multiply.

Use one additional independent coin of probability $K^{-\gamma}$ at every prospective owner. If active report all raw links within $\ell$. On a passing short component generate $q_1$ for a negative coin and $(q_V-(1-K^{-\gamma})q_1)/K^{-\gamma}$ for a positive coin. The positive report suffices to compute $V$ by the shorter path in this case. Integrating the coin gives exactly $q_V$. If the agreement or plaquette requirement fails, use a second-kind report revealing all raw links within $H$ of the owner. For long components report the raw neighbourhood of radius $H$ at **each** participating edge. Whether the component exceeds the length threshold can be discovered by looking only for a connected subgraph of the threshold size. Thus each long or failed report is local within $H$ and has superpolynomially small nondefault probability at a specified position, without using its additional short-range coin. The raw data and common seeds suffice for the complete truncated computation on all its indicated links. One may use reports at all prospective sites with default otherwise. The actual vertex gauges and the final residual draws remain private. All these rules define a simulation after averaging over the extra coins. They never replace knowledge of a failure by a conditioning on its typical value.

### Retaining the exterior without linking the components

For the first assertion, classify short components by their owner and long ones edge by edge. At radial distance at least $3d_K/4$ use the raw information in $\mathcal B(d_K/2)$ directly for the complete computation. All the dependencies fit there since $H\ll d_K$, $H\ll w$ and the measured band uses only $|t|\le w/2$. Short components with closer owners are entirely in the freely rotated set. For a long component crossing a threshold, all its required values can be assembled first by the complete rule at its individual edges and then the required vertex rotations are made in common. For the second assertion no outer region is needed. At every step the algorithms with no input use only the independent seeds, except for the fresh private draws.

The list of prospective reports satisfies (5), since in a ball of radius $r\ge\ell$ it has count at most both $C K^{4\eta}(r/\ell)^4$ and $C K^{65+3\eta}(r/\ell)^3$. To estimate the gain with sides, keep $T_*$ first and give the auxiliary seeds. The outer reports and all the outer raw arguments needed by the algorithm can be kept as **local reports**, one per edge or owner at distance at least $3d_K/4$, inside $\mathcal B(d_K/2)$. They have total gain at most the gain of $\mathcal B(d_K/2)$ over $T_*$. For the next argument keep those outer reports that are needed without a small activation probability only at positions outside a fixed larger threshold, as detailed below.

In applying (6), there must be a gap between the current position and any earlier dense group. This can be arranged by retaining the additional *rare* reports on an overlap instead of a sharp switch of the two algorithms. Use the two kinds of reports just constructed for every owner or edge at distance below $7d_K/8$. Use the dense rule only at or beyond $7d_K/8$. The short components below this threshold are still freely rotated. Start with the dense observations and the reports in $[3d_K/4,7d_K/8)$, all of which are inside $\mathcal B(d_K/2)$ up to independent seeds. In the rare list it is harmless to keep potential reports even if the dense rule could have supplied their outputs. The initial gain still has the same bound by the deterministic enlarged banks. Disclose the remaining reports at distance less than $3d_K/4$ in any deterministic order. At each step all the earlier rare reports, including the overlap, are admissible for (6), while $T_*$ and all the dense readings lie in the exterior at radius $d_K/16$. The classification by owner uses no information from the independent short-range retention coins. One can take the initial dense observations to be the full part of the raw band at distances at least $4d_K/5$, so the dense set is deterministic. At a potential short report use the known coins in the conditioning. No data of the Wilson field are supplied by those coins in the absence of an active report.

For $F$ the prediction gains squared over these disclosures are bounded by $C\|F\|_\infty^2$ times (6) per position. Indeed first compare the whole new neighbourhood and the exterior conditional on earlier rare reports and the seeds. Project onto the needed observations, tilt by the exterior selector weight at fixed bounds and include the dense observations in the conditioning. Restoring both conditional marginals costs at most a fixed factor by disintegration as above. The changed conditional expectation has absolute bound $2\|F\|_\infty$ and first norm controlled by the variation times $\|F\|_\infty$. For the second assertion use the same argument without the initial dense group and with outer radius $a^{1/12}/16$. The total of the bounds in both cases is at most
$$
           C\|F\|_\infty^2 K^{C'} a^{-3} (\ell/a^{1/12})^{7/2}
                                    =o(1)\|F\|_\infty^2
$$
since $(1-1/12)7/2>3$. At the two ends of the ordered sum use the [row prediction comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) to replace $F$ by $f$. This is permitted since every report, including the complete forward dependencies, uses only $|t|\le w$ and independent seeds, apart from unused seeds which can be discarded. The simulation and its density comparisons can also be applied first with $F$ at the two ends before that replacement. The global truncation error is negligible for the squared prediction by bounded variation duality. This proves (8).

By the heat identity in [the earlier heat calculation (3)](YM4_Heat_Response.md#exact-dissipation) the upper limit of integration in (8)–(9) of the sparse calculation can therefore be taken to be $s_0$. For example, without the banks,
$$
    2\int_{j^{-1/2}(1+\log j)^{-6}}^{s_0}
           \sum_{e\in Z}\mathbb E
              |\operatorname{Cov}(f,J_e\mid Z_v)|^2\,dv
                  =\operatorname{Var}(f)+o(1)\|F\|_\infty^2 .     \tag{9}
$$
With $T_*$ the same integral including $T_*$ in the conditioning gives the squared residual after those banks up to the same sort of error. The proof gives no estimate for all the smaller heat times by replacing the heat kernel by a mixture with a subcritical constant activation: this last argument used the explicit bound on $k_{s_0}$.
