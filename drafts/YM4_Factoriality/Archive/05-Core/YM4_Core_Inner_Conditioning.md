# Conditional mixing in the ordinary Core integration

This concerns the full real inner integral of [Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13821), including the terms of earlier scales, of the boundary and of the relic regions. It complements the comparison for [the first-class components of the operation](YM4_Core_Seed_Correlation.md). Throughout, keep the label, the new data, the outer variables and the other arguments of the inner integral fixed at admissible real values of the positive construction. We use the original fluctuation coordinates **before** translating by the mean. Write $t=\vartheta_n/g_n$ and $l_n=\log\hat g_n^{-2}$. Distances below are lattice distances between first ends in units $a_n$, with a bounded multiplicity of bonds at each point.

For the normalised conditional inner law, pin any subset of the fluctuation coordinates to values in the allowed balls. For sets $A,B$ of the remaining coordinates at distance $d$, the diameter in total variation of the marginal on $A$ as the values on $B$ are fixed arbitrarily is at most
$$
  \min\left\{2,\ C |B|e^{-c d/m_n}\right\},\qquad
              m_n=\left\lceil(1+\log(2+t))^2\right\rceil .         \tag{1}
$$
The cost can equally be bounded with a polynomial in $m_n$ times $|A|$ and a reduced exponent. Constants use the construction with sufficiently small upper coupling, fixed before taking limits. No derivative of a pinned observation is used. Conditional probabilities at null events in continuous coordinates mean the kernels given by the displayed densities in Core.

### The interaction bound

Write $x=A^{\rm in}$, with one Lie algebra block per bond. By [the actual cutoff identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14006), the domain is the product of the balls $\|x_b\|<t$. By [the real weight identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15079) and positivity, the density on this domain is proportional to
$$
 \exp\left\{-\tfrac12(x+a,\Gamma(x+a))+\sum_Y V_Y(x)\right\}.
$$
Use the real parts of the local exponents, taking the modulus of the positive whole integrand. Here $\Gamma$ means the compression to the inner coordinates and the mean $a$ is fixed. The [unit-lattice bounds](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7895) give $\Gamma\ge\gamma_0 I$ and exponential entry decay uniformly, also for every principal submatrix. Fixed changes of norm on one Lie algebra are absorbed in constants. For some $\epsilon_n\le C l_n^{-\delta}$ with $\delta>0$ and $\lambda>0$ fixed, the supports $S_Y$ in inner bond coordinates satisfy
$$
       \sup_b\sum_{Y:\,b\in S_Y}
          e^{\lambda\operatorname{diam}(S_Y)}\|V_Y\|_\infty
                                      \le\epsilon_n.               \tag{2}
$$
These are bounds on the original nonlinear density. Here are the scale factors in using them.

* In [the proof of the inner exponent bound](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14732) only the first family and the fluctuation action require the quadratic part of [the potential estimate](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L11892). Its kernel prefactor is $C_{10}\varepsilon^{\rm f}M^q$ as in [the restriction to inner bonds](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14076). Even the larger first summand in the inner-exponent constant is $O(\hat g_n l_n^{3p_0})$. The two powers of $t$ and the squared domain size from summing the quadratic kernel are therefore affordable. The second family is bounded by [its own potential formula](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L21833).
* The other potentials enter the bounded part without a further factor $t^2$. In [the inner-exponent constant](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L14721), the radius ratios $\bar\eta_0/t_*$, $1/r_{\mathbf R}$ and $1/r_{\mathbf B}$ can be taken of order $l_n^{p_0-q_0}$ as in [the choice of parameters](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15153). The totals of the operation bounds, including the collection-depth factors in that formula, are bounded there. The weighted action contribution carries $\bar\eta_0=O(\hat g_n l_n^{p_0})$. In particular the negative powers with the two additional logarithms allowed in the construction still decay since $q_0>p_0+2$. We use here the real background bounds, before any localisation of the shift of mean.
* The domains are on the fixed block grid of side $M$ in these units. Their bond counts and diameters grow at most linearly in $1+d_n(Y)$ with fixed constants. The domain sum of [Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L610) absorbs these polynomials and a small exponential in the diameter. This proves (2). Pinning blocks only reduces supports. In particular $m_n^4\epsilon_n\to0$ by the [threshold formula](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12702).

### Comparing blocks with a single changed exterior bond

Let $Q$ be any set of free blocks in a cube of radius $m=m_n$ about a lattice site. Fix everything outside $Q$. Compare the two conditional laws in $Q$ when just one exterior block $x_b$ changes. If $d(b,Q)\ge q$, direct comparison gives a total variation cost at most $C(1+t)^2 e^{-c q}$ whenever this bound is small. Indeed the terms of the quadratic energy that depend on both $x_b$ and the free values have total oscillation bounded by $C t^2 \sum_{z\in Q}|\Gamma_{bz}|$. The interaction terms are bounded by (2) at $b$. An additive constant in the energy cancels on normalisation.

For a possibly adjacent change, on the subcollection $J=\{z\in Q:d(z,b)\ge q\}$ the cost is at most
$$
                  C m^4\epsilon_n + C(1+t)^2e^{-c q}.             \tag{3}
$$
First removing the local potentials which touch $Q$ costs $C m^4\epsilon_n$ by (2), at either exterior value. For the remaining quadratic weight on the product of balls, integrate $Q\setminus J$ and call the log of the resulting unnormalised density $H(x_b,x_J)$, dropping all terms independent of one argument. Its mixed derivative between $b$ and $z\in J$ is
$$
  -\Gamma_{bz}
      +\Gamma_{b,Q\setminus J}\operatorname{Cov}(x_{Q\setminus J}
                       \mid x_b,x_J,\text{other fixed data})
                                      \Gamma_{Q\setminus J,z}.
$$
This covariance has exponentially decaying block entries uniformly in the linear term and in the choice of the fixed sites. To see this solve the weighted Poisson equation for a centred linear functional of a single block with Neumann conditions on the product. Differentiate and pair with the gradient multiplied by the squared weight $e^{2\lambda' d(\cdot,z_0)}$ about its source block. The conjugated positive matrix differs from the original by at most $C\lambda'$ in operator norm by the exponential row and column sums. The differentiated scalar diffusion gives a nonnegative term, including the convex boundary term since the weight is scalar on each ball. Equivalently approximate the constraints by smooth convex penalties on each separate block. Their Hessians commute with the weights and the bound passes by finite-dimensional convergence. With $C\lambda'<\gamma_0/2$ the weighted squared gradient integral is uniformly bounded for a unit source. Pairing with the gradient of another linear functional gives the asserted decay, as in [the weighted covariance argument](../../Working/YM4_Local_RG.md#a-regular-separating-region). Convolution with the two rows of $\Gamma$ preserves exponential decay at a reduced rate.

Integrate the mixed derivative along changes of $x_b$ and $x_J$ inside the convex domain, summing over $z\in J$. This bounds the log cross ratio by $C t^2 e^{-c q}$. A normalised log density ratio is bounded by its oscillation. This proves (3). It is essential to remove the potentials only inside the update block. Removing them throughout the lattice would give an error proportional to the whole volume.

### Summing the influence, uniformly in the pinned values

Take $q=\lceil K\log(2+t)\rceil$ with $K$ large and fixed, so that $q/m\to0$. Update one cube of radius $m$ about a uniformly chosen lattice site by its true conditional law, resampling all its free coordinates. Use the periodic sup metric on sites, and write $V$ for the number of possible centres. Assume first that the shortest period is greater than $4m$. A free block is updated at $v_m=(2m+1)^4$ centres. Distinct orientations at a site count as separate blocks. Use the weighted sum of mismatch indicators with weights
$$
                          w_z=e^{d(z,B)/m}.
$$
We give details of the one-update estimate to include arbitrary pinned subsets. If two exterior configurations differ only at $b$ outside the update cube, with $b$ free or pinned, count the expected new weighted mismatches in the cube. For centres within $m+q$ of $b$, the weights in the cube are at most $e^3 w_b$ at late scales. Couple the far subvectors by their common density and complete the nearer coordinates conditionally. By (3) the cost for each such centre is bounded by
$$
       C w_b\{(1+q)^4 + m^4[m^4\epsilon_n+(1+t)^2 e^{-cq}]\}.
$$
There are at most $C m^4$ such centres; the estimate applies only when $b$ is not updated. For centres at distance $m+r$ with $r>q$, use the whole-block bound and weights at most $e^{2+r/m}w_b$. Summing the costs here is bounded by
$$
       C w_b m^4(1+t)^2\sum_{r>q}(m+r)^3 e^{2+r/m-cr}.
$$
Dividing the total by $w_b v_m$ leaves a number tending to zero. Indeed the near contribution costs $C[(1+q)^4+m^8\epsilon_n+m^4(1+t)^2e^{-cq}]$, and the tail tends to zero for $K$ large. Thus the sum is at most $w_b v_m/2$ after reducing the fixed upper coupling threshold. This argument works also for a changed pinned bond **inside** the geometric cube, which remains outside the set being updated.

For several exterior changes use a finite sequence of one-block changes and glue the couplings on the updated variables, retaining their two endpoint laws. All intermediate boundary choices are allowed because the support is a product. The constructions are measurable by using common densities and disintegrating on the near coordinates. If the pins in $B$ change and other pins agree, couple the two stationary marginals by repeated common-centre updates. For the expected weighted mismatch count $D_j$ on the free sites,
$$
         D_{j+1}\le(1-v_m/(2V))D_j+(v_m/(2V))|B| .
$$
Indeed each old free mismatch disappears when its site is updated and the creation bound just proved is summed over the exterior mismatches. The marginals remain stationary. At fixed volume let the number of updates grow. The chance of a mismatch anywhere on $A$ is bounded in upper limit by $e^{-d/m}|B|$, proving (1). Small periods on the isotropic cube give a trivial bound after increasing $C$, since $d/m$ is bounded there. For the version using $|A|$, change one pin at a time, apply the result for one pin, and sum over $B$ using the lattice count about each site of $A$. This costs at most $C m^4 |A|e^{-d/(2m)}$.

### A bounded observation through an ordinary integration

Keep the same base variables. Let $F$ be any bounded function of the inner coordinates in $A$ and $D$ an arbitrary Borel observation of all coordinates in $B$. The conditional prediction of $F$ given $D$ differs from its original mean by at most $\|F\|_\infty$ times (1), almost surely. This follows by averaging the pinned kernels. More generally let $F_-$ be another bounded function of the $B$ coordinates and write $F_+=F$. Then
$$
 \left|\operatorname{Cov}(F_+,F_-\mid D,\text{base})\right|
   \le 2 C \|F_+\|_\infty\|F_-\|_\infty m^4 |A|e^{-d/(2m)}.        \tag{4}
$$
Condition on the entire $B$ array in the covariance, then subtract the original $A$ mean. There is no factor involving the probability of a specified value of $D$.

For a bounded invariant reading of the **incoming grid** this applies to the actual step coordinates. At fixed base the field in [the step identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13201) is $V_n=\exp(i[g_n C A-h\tilde D(g_n C A)])V^{(n)}$ inside the region being integrated. The linear constraint map uses the central bond and the bounded blocks of its coarse bond, and [the nonlinear correction](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7680) uses the same blocks. Outside, the field is retained. Thus a reading of incoming links uses the local inner coordinates in a fixed enlargement in lattice units and possibly the retained arguments. In particular at the first step the upper and lower bounded microscopic packets and the side reading have the required supports after this enlargement. For gauge-variant frame data, one must use the gauge-invariant observable of the readings or include the appropriate gauge averaging. For invariant packets and the full orbit of side data the optimal predictor can be gauge averaged by invariance.

The estimate for the full inner coordinate arrays also gives a variation comparison of joint and product kernels, by conditioning on the entire second array. At successive scales one can therefore make the same reverse-kernel replacement as for [the operation](YM4_Core_Seed_Correlation.md#a-multiscale-replacement-including-subsequent-conditioning). Given the output of the step, sample its term and remaining base, then the inner coordinates with their actual conditional density, then complete any original variables by disintegration of the positive step identity. Gauge averaging to recover the incoming law is legitimate because the block average is invariant under the gauge transformations inserted at that step. Equivalently, for the joint law with an arbitrary incoming factor, average that factor over those transformations before inserting it in [the identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13190). The product replacement is made on the two inner arrays given the base. It does not require any claim that an earlier mark, once integrated, reads only those coordinates.

### Summing the ordinary steps and the operations

In the [physical coupling window](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L961) write $i=K-n$ and $h_i=uL^{-i}$ for the physical input mesh of the ordinary step. Fix the target coupling, period and physical separation $d_0>0$. The coupling bounds and admissibility give
$$
   l_n\le C+\log(2+i),\qquad
   m_n\le C\big(1+\log(2+\log(2+i))\big)^2 .
$$
For two regions with that separation, use all inner variables in each region, allowing bounded enlargements in grid units, and the seed records of each region in the operation. Their counts are bounded by $C_P h_i^{-4}$, with $L,M$ fixed. Use the two reverse comparisons in the original order of the reverse kernels, the operation before the preceding ordinary integration. The base for the inner law includes the outer variables **of that step**; the base for the seeds includes the variables retained **after that operation**. Telescoping probability kernels, as in the [seed estimate](YM4_Core_Seed_Correlation.md#a-multiscale-replacement-including-subsequent-conditioning), gives total variation change bounded by
$$
 C_P\sum_{i\ge r} h_i^{-4}
        \left(e^{-c d_0/(h_i m_n)}+e^{-c d_0/(M L h_i)}\right)
             \le C_{P,d_0}e^{-c_{P,d_0}L^{r/2}} .                 \tag{5}
$$
Here one includes only steps which exist at that cutoff. The last inequality uses $m_n\le C L^{i/2}$ and geometric summation, and can be sharpened by keeping the actual $m_n$. The inner replacement uses independent conditional marginals on the two regions and the old conditional law on the remaining coordinates. The product domain and positive density make this valid on the original support. For the operation use the completion convention of the seed estimate. The upper bound is uniform in the finer cutoff. It applies for sufficiently late $r$ before the outer limits, without a sum over microscopic outcome alphabets. For a bounded packet the integrated squared prediction risk changes by at most four times its squared bound times (5). The same comparison with fixed positive selector bounds holds after normalised reweighting. Products in the modified sampling law are asserted at fixed reverse arguments before tilting or adding the side observation.

### Distinct effects on a carried insertion

For an incoming bounded invariant $D$ the value after the ordinary integration, at fixed base $c$, is exactly
$$
             D'(c)=\int D(V_n(x,c))\,\mu_c(dx),
$$
where $\mu_c$ is the normalised inner law just treated. A side likelihood is obtained by taking indicators or probability kernels and disintegrating. At this step the variation in (1) controls the effect of fixing distant $x$'s on this integral. The next use of (4) with $D'$ in place of $D$ would require locality in the new arguments of $D'$. Even when $D$ is a function of a single link, $V^{(n)}=M^n(U_{n+1})$ in the step formula depends on the full new background, and $\mu_c$ depends on the same data. For arbitrary Borel $D$ a bound on the change of $V^{(n)}$ by itself does not bound the change of $D'$. Thus (5) removes dependence within the separated parts of the draws at each fixed base. It does not make the full trajectories independent or replace the law of the intervening fields. In particular the prediction risk in the modified experiment has not been proved to vanish.
