# Currents on a retained Wilson grid

Use the actual positive straight blocking history at fixed physical period and fixed positive selector bounds. The inputs here are [the local scalar density comparison and local reverse sampling](../../Working/YM4_Local_RG.md), the [last chord kernel of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966), and [the time displacement bound and recovery estimate (9), (11)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law). Write $a_i=uL^{-i}$ for a reached mesh in the power-of-$L$ indices and $w_i=a_i(1+i)^{65}$. Require a last noise step producing $V_i$. The estimates hold in the late part of the history where the cited bounds hold. Use $\mu$ before selection and $\nu$ after selection.

For $|F|\le M$ at fixed time clearance let $f=\mathbb E_\nu[F\mid X_0]$. Define the **row prediction carried to the retained field** by
$$
       m_i(v)=\mathbb E_\nu[f\mid V_i=v],\qquad
       m_{i,B}(v_B)=\mathbb E_\nu[f\mid V_i|_B=v_B].
$$
Here $B$ contains every spatial position within time $C_0 a_i(1+i)^{60}$ of zero, with the constant large enough for the reverse sampler. It may for example be the window of half-width $w_i/2$. All derivatives are in link angles. There is a polynomial $P$ independent of the microscopic cutoff such that
$$
 \boxed{\displaystyle
  \mathbb E_\nu\|\nabla m_i(V_i)\|^2+
  \mathbb E_\nu\|\nabla m_{i,B}(V_i|_B)\|^2
                       \le C M^2 P(i)a_i .}                       \tag{1}
$$
The norms sum over *all* link coordinates in the indicated observations. In particular the second includes the end layers. Also $\|m_{i,B}-f\|_2^2\le C M^2 w_i$ by (11) there. The same results hold if both conditional means are calculated in $\mu$ with the same input $f$. The error estimate then follows by bounded density comparison. Replacing $f$ by $F$ inside the conditional expectation is not used.

## The covariance of the last blocking force

Let $p$ be the density of $V_i$ under $\mu$. Conditional on the finer field and preparations, let $k$ be the product of the final chord densities, with strength at most $C(1+i)$. Set $s=\nabla\log k$ in the **output** argument. At each fixed cutoff the following is an exact equality:
$$
        \operatorname{Cov}_\mu(s\mid V_i)
          =\nabla^2\log p-\mathbb E_\mu[\nabla^2\log k\mid V_i].    \tag{2}
$$
The last Hessian is link diagonal of operator norm at most $C(1+i)$. For $p$, the first three derivatives of its logarithm in any specified invariant link directions, allowing repeats, are bounded in modulus by $C_l(1+i)^l$ at order $l$. Indeed differentiate the product kernel at fixed inputs and use its derivative bounds times $k$ itself before division by its strictly positive mixture. This does not differentiate any mask in the input. The same argument applies to derivatives of bounded posterior means, with the additional factor $M$.

We need the upper bound on $\nabla^2\log p$ in operator norm; the separate entry bound alone would lose the number of links. Use the [local log formula following (3)](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison). On the simultaneous sparsity event the log density differs by at most $C e^{-c i^{24}}$ from a sum of functions of radius at most $i^{30}$ in retained lattice units, plus a constant. The same approximation holds with the same local rules at the four corners of a difference in two individual links: allow a fixed enlargement of the bad count since only the plaquettes touching those links can become newly bad. The short coefficients, component search and range cutoffs can all be taken with that common enlarged allowance. Local terms can be defined with default values if an exploration fails away from the permitted data. For two links at distance greater than $4i^{30}$ the mixed difference of the local sum is exactly zero.

Use steps $\delta=\exp(-i^2)$ in the two directions. Divide the four-corner bound by $\delta^2$ and use the third derivative bound on the **exact** log density to estimate the finite difference error. This proves
$$
       |\nabla_e\nabla_{e'}\log p|\le
       C\delta^{-2}e^{-c i^{24}}+C(1+i)^3\delta
                         \le C e^{-c' i^2}
              \qquad (\operatorname{dist}(e,e')>4i^{30}).         \tag{3}
$$
This step uses no smoothness of the local approximant. The remaining entries have size $O((1+i)^2)$ and number $O((1+i)^{120})$ per row. The far entries, even after the $O_P(e^{Ci})$ count, cost $o(1)$. A row-sum bound and (2) now give
$$
       \|\operatorname{Cov}_\mu(s\mid V_i)\|_{\rm op}
                                \le C(1+i)^{122}.                \tag{4}
$$
The exceptional probability is at most $C e^{-c i^2}$. Here we use the count in [simultaneous sparsity](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube): $b_i\asymp i^{1/64}$, at least $l=c i^3/b_i^4$ specified distinct cells at cost $e^{-c b_i l}$, with entropy $O(i+l\log i)$ in the exponent. This is stronger than the weaker stated exponential bound. On the exception the crude $C(1+i)^2 e^{Ci}$ bound for the squared score suffices.

The selected conditional covariance obeys (4) up to a fixed factor: given the output the density change from the selectors is bounded above by a fixed constant. Compare the variances of each real scalar projection of $s$ using the old mean as a competitor. This does not assume locality of the selector density on the retained field.

## The current and the end layers

The quotient rule gives $\nabla m_i=\operatorname{Cov}_\nu(f,s\mid V_i)$. By conditional Cauchy–Schwarz in the direction of this vector,
$$
 \|\nabla m_i\|^2\le
      \|\operatorname{Cov}_\nu(s\mid V_i)\|_{\rm op}
                         \operatorname{Var}_\nu(f\mid V_i).
$$
Use (4) and the exceptional estimate, and apply the time-displaced recovery of the row to the last variance. This proves the first bound of (1), with $P(i)=(1+i)^{187}$ sufficient up to constants. The powers are only volume and range allowances.

For the observation $B$ use the reverse sample from $V_i$. In the simulated unselected law its conditional prediction of $f(X_0)$ uses only $B$. Weighting by the selectors preserves this statement because their microscopic readings and the zero row use disjoint draws at fixed $V_i$ and late $i$. The averaged variation comparison of joint laws costs $C e^{-c i^{3/2}}$ after selection. By disintegration and boundedness, the exact $m_i$ therefore differs in first norm by at most $CM e^{-c i^{3/2}}$ from a function of $B$ alone. Contract back onto $B$ to get
$$
                \mathbb E_\nu |m_i-m_{i,B}|
                             \le CM e^{-c i^{3/2}}.                \tag{5}
$$
For $g=m_i-m_{i,B}$, the first two derivatives in any one link direction are bounded by $C M(1+i)^l$ at order $l$ by the last chord mixture for the respective subset. Extend $m_{i,B}$ constantly off $B$. Invariant integration by parts against the true selected marginal $p_\nu$ gives
$$
    \mathbb E_\nu|\partial_e g|^2
       =-\operatorname{Re}\mathbb E_\nu
             [\bar g(\partial_e^2 g+\partial_e g\,\partial_e\log p_\nu)] .
$$
The right side is $O(M^2(1+i)^2 e^{-c i^{3/2}})$ and can be summed over the full period. This proves (1) also for $m_{i,B}$ without any Hessian assumption on a marginal at the time ends. The same calculation works for $\mu$.

## Passing to the aperture and keeping the actual sides

Let $S$ be the microscopic quotient observations, and $I$ a set of retained links at distance greater than $C_0 a_i(1+i)^{60}$ from the observed fine links. The [likelihood estimate (4)](../04-Wilson-RG/YM4_Conditioned_Scale_Iteration.md#locating-the-changes-in-the-coarse-action) controls the squared Hilbert–Schmidt norm of the Hessian of $\log (p_\nu(v\mid S)/p_\nu(v))$ on this set in expectation by $C e^{-c i^{3/2}}$. Apply (2) to the selected conditional and unconditional laws and subtract. The difference of the conditional means of $\nabla^2\log k$ has operator norm at most $C(1+i)$ since both means are link diagonal. Thus on $I$ the new score covariance is bounded by the old one plus $C(1+i)$ and a matrix with exponentially small expected operator norm. Boundedness of $f$ suffices for this latter term. The original exception for (4) is charged under the marginal of $V_i$, which is unchanged on averaging the side data. Finally conditioning on $S$ can only decrease the expected residual variance of $f$. It follows that
$$
 \mathbb E_\nu\|\nabla_I\mathbb E_\nu[f\mid S,V_i]\|^2
                \le C M^2(1+i)^{187}a_i.                           \tag{6}
$$
If $B$ contains the reverse neighbourhoods of **both** $X_0$ and $S$, (6) holds for $\mathbb E_\nu[f\mid S,V_i|_B]$ on $I\cap B$. Indeed in the reverse sampling experiment the pair $(X_0,S)$ uses only these neighbourhoods and the distant selector draws are disjoint. Its conditional law given $S,V_i$ therefore uses only $S,V_i|_B$. Disintegrate the true and simulated joint laws with $S$ included in the base, then use (5) and the same derivative argument at fixed side values.

For the width $w_j$ of the side comparison, this applies to the central region within radial distance $w_j$ of the sphere at levels $i\ge j$ and a time window of half-width $3w_j$. It does not apply on that region when $w_j/a_i$ is only of order $(\log i)^2$. In that case the general reverse neighbourhood can overlap the observed sides. The unconditional (1) continues to apply with a sufficiently wide window.

## Exterior curvature in the interior

Let $p_B$ be the marginal of $p$ on $B$ before selection. On any link set $I\subset B$ more than $5i^{30}$ lattice steps from its complement one has
$$
 \mathbb E_\mu\operatorname{Tr}
   \left(\mathbb E_\mu[\nabla_I^2(-\log p)\mid V_i|_B]
                 -\nabla_I^2(-\log p_B)\right)\le C e^{-c i^2}.      \tag{7}
$$
The matrix in parentheses is the conditional covariance of $\nabla_I\log p$ by two differentiations. For an interior coordinate approximate the derivative by a first difference of the local log formula at step $\exp(-i^2)$. The difference depends only on $B$ as all unchanged terms cancel. With the same sparseness allowance as in (3), the error is at most $C\exp(-c i^2)$ by the exact second derivative bound. Clip the resulting function at the global bound $C(1+i)$ on the exact first derivative. Summing its squared error, including the exceptional event, proves (7) by optimal prediction. This use of a local difference does not differentiate an approximate density.

The same proof with the fixed positive selector weight works on links farther than the reverse range from the selectors, with error $C e^{-c i^{3/2}}$: the selected and unselected scores differ there by a term exponentially small in second norm. For this assertion, apply the proof of the likelihood estimate to the unselected conditional expectation of the selector weight given $V_i$. It differs in first norm from a function of the reverse neighbourhood of its support by the reverse comparison. Its first two coordinate derivatives have polynomial bounds by the chord representation. Integration by parts away from that neighbourhood, subtracting the local approximation as in the likelihood estimate, gives the squared derivative bound. Divide by the fixed positive lower bound on the conditional selector weight. One can also keep $S$ in (7) on links outside its reverse neighbourhood by the score part of the same likelihood estimate. These are averaged curvature losses. No lower bound for the Hessian of the density of the end layers themselves follows.

## A single-link version for approximating physical columns

There is a cost-free way in the limit to pass from (1) to the spatial density of the current. Use the estimator $u_i=\mathbb E_\mu[f\mid V_i|_B]$ in the unselected law for a time window $B$ containing the reverse range, retaining the **selected** $f$. Average $u_i$ over spatial translations of size at most $b_i^{\rm tr}=1/(1+i)$ in fixed physical units, by whole steps of $a_i$. Write $\bar u_i$ for the average. On the straight aligned grids,
$$
 \|\bar u_i-f\|_{L^2(\nu)}=o(1),\qquad
 \sup_{e\in B}\mathbb E_\nu|\nabla_e\bar u_i|^2
            \le C M^2 (1+i)^{190} a_i^4 .                          \tag{8}
$$
Indeed the unselected joint law is invariant under these translations. For a specified link Jensen's inequality averages the squared derivatives at distinct translated positions. Bound their sum by (1) and divide by at least $c(b_i^{\rm tr}/a_i)^3$ positions. Apply the fixed selector density bound afterwards.

To check the approximation, the translated errors from $u_i$ to the corresponding translates of $f$ are uniformly small in the unselected law. For translations of $f$ itself write $f=P_{X_0}^{\mu}(WF)/P_{X_0}^{\mu}W$, with $W$ the positive selector density. The [short-interval translation estimate (2)](../07-Grids-and-energy/YM4_Grid_Translation.md#a-uniform-translation-estimate-with-the-distant-selectors) in the unselected integral against arbitrary bounded spatial row functions gives first-norm continuity of both numerator and denominator uniformly over those offsets. Use the fixed positive lower bound for the denominator and boundedness to obtain second-norm continuity. This takes the period large enough at each fixed selector stage to contain the compact readings in the required arcs, as in that estimate. Restore the selected measure by bounded comparison. The averaging uses no rate of translation continuity.

For a spatial layer of width $w\ge a_i$ on a specified time row, (8) bounds
$$
      \frac{w}{a_i X_i}\sum_{e\ {\rm in\ layer}}
                  \mathbb E_\nu|\nabla_e\bar u_i|^2
          \le C M^2 (1+i)^{190}\, w^2/X_i .
$$
The estimate covers the numerical current size in the aperture calculation for $w/a_i$ growing at most polynomially. The average $\bar u_i$ uses a time window. It need not be a function of this one row, and its row components alone need not have vanishing spatial covariant divergence. No derivative of a growing divided word occurs. Use fixed bounded restarts first, then the reflected approximation and contraction for fixed physical columns. Only approximation in second norm passes in this order, without a universal derivative constant for the full Hilbert space.
