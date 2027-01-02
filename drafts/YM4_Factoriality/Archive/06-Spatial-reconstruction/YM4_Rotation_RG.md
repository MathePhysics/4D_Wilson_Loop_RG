# Rotation responses along the same Wilson history

Use the straight history and the local inputs of [the rotation estimate](YM4_Collective_Rotation.md) at fixed period and fixed positive selector parameters. Take the [microscopic sides](../03-Conditional-prediction/YM4_Missing_Link_Response.md) $S=S_j$ at width $w_j$, where $w_i=a_i(1+i)^{65}$. Keep these **same** sides at every reached output $i\ge j$ with a final chord draw. Use the retained window at its own width $w_i$, with links $O_i,Y_i$ and $T_i=(S,O_i)$. The interior used below is within distance $w_i$ of the sphere and $|t|\le w_i/4$. In particular the distance from $S_j$ is at least $w_j$ for large $j$. This is the clearance used for the [interior score comparison](../08-Currents-and-forces/YM4_Retained_Current.md#exterior-curvature-in-the-interior). The full-window recovery bound $\|f-P_{T_i,Y_i} f\|_2^2\le CM^2 w_i$ still holds since the estimator without $S$ already has this accuracy. Here $f$ is the prediction on the microscopic row of a bounded packet of size $M$ at fixed time clearance.

At level $i$ put $I=1+i$. Take at most $I^B$ deterministic orthonormal profiles on the normal links, as in (7) of the rotation estimate, with common site rotations allowed to depend on that level's sides, its other normal links and the preceding normal links in the specified order. Let $Z_i$ be the vector of corresponding logarithmic derivatives of the negative log density of $Y_i$ given $T_i$. In particular each entry uses only $S,V_i$. Write $\mathcal L_{\ge j}$ for the closed span of
$$
                       \sum_{i\ge j} b_i(S)^{\rm t} Z_i
$$
with arbitrary bounded measurable weights. The profiles and site rotation rules are fixed before optimising the weights. Then for every fixed $b>0$,
$$
 \boxed{\displaystyle
    \|\Pi_{\mathcal L_{\ge j}}(f-P_Sf)\|_2^2
       \le C M^2\sum_{i\ge j} (1+i)^2 w_i + C_b M^2(1+j)^{-b}.}     \tag{1}
$$
In particular the optimised joint prediction gain vanishes, uniformly in the number of reached outputs. Individual projection bounds would not imply this for correlated observations. The main point is a lower bound on the variance that remains at one grid when both neighbouring grids are specified.

## A variation on the intermediate grid

Let $\mathcal R_i$ contain $S$ and every field in the history except $V_i$, including the microscopic input. Write $Z=D_\eta J_{T_i}$ for one direction satisfying the deterministic envelope and mean squared normalisation of (7) there. We claim
$$
       \mathbb E\,\operatorname{Var}(Z\mid\mathcal R_i)\ge c/I .    \tag{2}
$$
Use the auxiliary variables of the actual probability transitions. Given the finer field and preparations let $k(v)$ be the product of incoming final chord densities at $v=V_i$. Keep the independent uniforms for the outgoing choices. The next coarser field $y$ has final chord density $l(y\mid v)$ at those uniforms. If there is no further step, omit this factor. Integrating the intermediate variable in the full path at fixed other fields and these auxiliary variables therefore uses $k(v)l(y\mid v)$ times a factor independent of $v$. Auxiliary variables here are seeds for the local decisions, not the final chord draws themselves.

Use the [local outgoing computation in the proof of (6)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md) with equations truncated outside radius $i^{24}$ to define $l_*(y\mid v)$. As there,
$$
           |\log(l_*/l)|\le C\exp(-c i^{24})
$$
uniformly on the whole output, using the same choices. For each varied normal link $x$ take a smooth cutoff $\chi_x(v)$ that equals one when all plaquette defects within $i^{30}$ steps are below a sufficiently small fixed threshold and vanishes if one exceeds twice that threshold. Use a product of smooth functions of squared chord distances. Its own link derivative is bounded since only boundedly many plaquettes contain that link. By [the fixed-defect bound](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect),
$$
    \sup_x\mathbb P(\chi_x\ne1\ \text{or}\ \nabla_x\chi_x\ne0)
                            \le C_D I^{-D}
$$
for every fixed $D$. This is a per-link estimate.

On the support of $\chi_x$ all outgoing local calculations affected by $x$ are on the regular branch with slack. This uses the fixed path lengths and small plaquette comparisons of [the local computation](../../Working/YM4_Local_RG.md#a-regular-separating-region), with the truncation buffer included. For fixed uniforms the decisions affected by $x$ are constant or irrelevant there. Outside this neighbourhood no output of the truncated calculation depends on $x$. In the original group coordinates the differential of the outgoing centres restricted to these active columns has bounded counting operator norm. Indeed the bounded projection paths give bounded rows and columns in the local frames, and the differentiated implicit map and flow have exponentially summable rows and columns by [the weighted contraction of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701). Passing between fixed frames is isometric. These estimates need no derivative of a failed decision.

Write $d_x$ for differentiation of link $x$ along $\eta_x$, holding its direction fixed. Define
$$
     A=-\sum_x k^{-1}d_x(k\chi_x),\qquad
     B_i=\frac{l_*}{l}\left(A-\sum_x\chi_x d_x\log l_*\right).
$$
Each direction is independent of its own link. For each summand the product against $kl$ is $-d_x(k\chi_x l_*)$. Its integral in $x$ vanishes by Haar invariance, with the cutoff keeping this differentiation inside the regular formulas. Thus
$$
       \mathbb E[B_i\mid\mathcal R_i]=0,\qquad
       \mathbb E[Z B_i]=\mathbb E[Z A].                            \tag{3}
$$
For the second equality integrate the coarser part of the trajectory in forward order. All its kernels have mass one, including $l_*$, whose derivative integrates to zero. This restores the true incoming marginal. The ratio in $B_i$ is important for the first equality.

## Bounds independent of the area

Put $A_0=-\sum_x d_x\log k$. Its conditional expectation given $S,O_i,Y_i$ is $Z$ by the exact product mixture. Given the preparations and the links outside the varied set, its terms are orthogonal by centring in the later link. The log Hessian of an incoming chord is bounded by $CI$, hence $\|A_0\|_2^2\le CI$ by one integration by parts per link. Also
$$
                         \|A-A_0\|_2\le C_D I^{-D}                \tag{4}
$$
for every fixed $D$. Indeed each difference term has second norm at most $C_D h_x I^{-D}$ with $h_x$ the deterministic envelope, by the cutoff estimate and the deterministic polynomial score bound. In its product with another term at distance greater than $3i^{30}$ integrate over the later link first. The earlier direction does not use that link, nor does the earlier cutoff. The later term has zero integral by its divergence formula. The remaining pairs have only polynomial multiplicity, and $\sum h_x^2$ grows at most polynomially. This proves (4) without a count of the entire surface.

For the outgoing score sum in $B_i$, use $(l_*/l)^2 l\le 2l_*$ and integrate over $y$. At fixed input and uniforms its second moment under $l_*$ is bounded by $CI\sum|\eta_x|^2$ by the differential estimate on the active columns and the independent output chord score bound. The ratio on $A$ is bounded as well. Thus $\|B_i\|_2^2\le CI$. By (3), (4) and the [uniform collective rotation estimate (7)](YM4_Collective_Rotation.md#allowing-the-rotation-to-spread-along-entire-columns),
$$
      \mathbb E[Z B_i]=\|Z\|_2^2+o(1)\ge c_0>0 .
$$
Cauchy–Schwarz after subtracting the conditional mean of $Z$ given $\mathcal R_i$ proves (2). In fact one can include the non-varied links at $i$ in $\mathcal R_i$ throughout (2), since they are held fixed in the integration producing (3). Keeping the squared norm in the numerator gives the relative estimate
$$
  \mathbb E\operatorname{Var}(Z\mid\mathcal R_i)
         \ge \frac{c}{I}\|Z\|_2^4\ge\frac{c'}{I}\|Z\|_2^2 .
$$
Consequently for any coarser reached level $k<i$,
$$
       \|P_{S,V_k}Z\|_2^2\le (1-c'/I)\|Z\|_2^2 .
$$
The same loss holds for prediction from both neighbouring fields together. This bound applies to an input response of the specified form. Iterating it by multiplication would require control of the propagated response after the first projection.

## No cancellation by combining levels

Define the positive matrix
$$
       G_i(S)=\mathbb E[\operatorname{Cov}(Z_i\mid\mathcal R_i)\mid S].
$$
Outside an $S$-event of probability $O_D(I^{-D})$ its least eigenvalue is at least $c/(2I)$, for every fixed $D$. If the failure probability were $p\ge I^{-D}$ on a subsequence, choose a measurable unit minimiser on failure, scaled by $1/\sqrt p$, and zero elsewhere. The resulting direction has mean squared norm one, and its envelope squared sum is at most $I^{B+D}$ by the deterministic orthonormal profiles and common site rotations. The limiting constant in (2) is independent of this fixed exponent. This contradicts (2). A union bound gives a common $S$-event of success at every reached $i\ge j$ with complement of probability $O_b((1+j)^{-b})$.

Order the grids by successive transitions, with parity taken in that order. Given $S$, the microscopic input and the fields of one parity, all the other fields are conditionally independent by the actual path density. The conditional variance of the sum over the latter levels is therefore the sum of their individual conditional variances. Use the variance decomposition in both parities and average. For $Q=\sum b_i(S)^{\rm t} Z_i$ this gives on the common success event
$$
        \mathbb E[|Q|^2\mid S]\ge
        \tfrac12\sum_i b_i(S)^*G_i(S)b_i(S)
                    \ge c'\sum_i I^{-1}|b_i(S)|^2 .                \tag{5}
$$
Endpoint levels use the corresponding one-neighbour kernel. The statement also holds on a subset of levels by setting the remaining weights to zero.

## The packet

Put $u_i=P_{S,O_i,Y_i}f$. For any unit vector of profile weights chosen using $S$, let $Z$ be the corresponding response and $A_0$ its incoming representative. The conditional estimate $\mathbb E[|A_0|^2\mid S]\le CI$ holds by pointwise orthonormality. Also $\mathbb E[f A_0\mid S]=0$ by centring in each final draw with the microscopic input fixed. Therefore
$$
     \mathbb E[f Z\mid S]=\mathbb E[(u_i-f)A_0\mid S],\qquad
     |\mathbb E[f Z_i\mid S]|^2\le CI\,\mathbb E[|u_i-f|^2\mid S].
$$
The second bound follows by taking the unit vector along the conditional correlation, with the usual complex conjugations. All the scores have conditional mean zero given $S$. By weighted Cauchy–Schwarz and (5), the conditional squared projection on the success event is bounded by $C\sum_i I^2\mathbb E[|u_i-f|^2\mid S]$. On failure use conditional contraction and boundedness. The space is closed under multiplication by bounded functions of $S$, so these event restrictions pass to the closed span. Integration and the recovery estimate prove (1). The sum is at most $C (1+j)^{67} a_j$ by geometric mesh decay. Taking the cutoff first at fixed outer parameters uses only these uniform bounds.

The result controls the entire additive family across grids, including arbitrary common-side optimisation. Multipliers that depend on the other missing fields, or nonlinear functions of all the responses, do not belong to this argument. In particular (5) is a bound for a joint prediction problem and gives no lower bound on the projection of a particular fine rotation onto a specified coarse field.
