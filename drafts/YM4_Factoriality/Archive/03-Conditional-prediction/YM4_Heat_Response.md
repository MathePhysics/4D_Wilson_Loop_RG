# Weak coupling and the heat integral on the missing links

Use the fixed periodic Wilson law and positive bounded selectors of [the missing-link calculation](YM4_Missing_Link_Response.md). Write $a=a_j$, $w=a(1+j)^{65}$, $j=K-o(K)$ with a last ordinary chord draw. Thus $X_j\asymp j$ by the bare window and bounded increments. In $|t|\le w/2$ split the links of $V=V_j$ into $Y$ at radial distance at most $6w$ from the prescribed sphere and the remaining links $O$, including the joins in $Y$. Put $T=(S,O)$ for the prescribed microscopic quotient sides $S$, and $n=|Y|$. Keep the same function $f=P_{X_0}F$ of the raw spatial row throughout, with $|F|\le M$ at fixed positive clearance.

Let $J_e$ be the derivative in the output link of the log of its final chord density, **including** the strength. Use an invariant orthonormal basis for a bi-invariant metric and heat convolution with generator $\Delta$. Write $Y_s$ for the missing links with independent heat noise of time $s$. Put
$$
 {\cal C}(s)=\sum_{e\in Y}
       \mathbb E_\nu|\operatorname{Cov}_\nu(f,J_e\mid T,Y_s)|^2,
 \qquad R(s)=\mathbb E_\nu|f-P_{T,Y_s}f|^2 .
$$
The forces are evaluated before the extra noise. For $L_j=1+\log(2+j)$ let $s_-=j^{-1/2}L_j^{-6}$. Then
$$
 \boxed{\displaystyle
       2\int_0^{s_-}{\cal C}(s)\,ds\le R(s_-)
               \le C M^2 a(1+j)^{61}.}                            \tag{1}
$$
There is no factor counting the missing links here. At the other end, for the first positive group eigenvalue $\lambda_1$ of $-\Delta$ and $s\ge1$ with $ne^{-2\lambda_1 s}\le1$,
$$
                2\int_s^\infty{\cal C}(v)\,dv
                                 \le C M^2 n e^{-2\lambda_1 s}.   \tag{2}
$$
These assertions are at fixed outer parameters, before removal of a bounded approximation.

## Exact dissipation

At fixed $T$ let $p_s$ be the density of $Y_s$ relative to product Haar and $q_s$ its density weighted by $f$. Both solve the heat equation. Conditional on the finer data and preparations the final chords in $Y$ are independent of $O$, and $f,S$ are already determined. Differentiate the product chords at zero heat time and commute the derivative through heat convolution to get
$$
                  \partial_e(q_s/p_s)
                          =\operatorname{Cov}(f,J_e\mid T,Y_s).
$$
There is no differentiation of RG decisions. At fixed cutoff the chord mixture has positive lower and finite upper bounds uniform in the data at that cutoff. Differentiating $\int |q_s|^2/p_s$ and integrating by parts gives $-2\int p_s|\nabla(q_s/p_s)|^2$. Thus
$$
        R(v)-R(u)=2\int_u^v{\cal C}(s)\,ds,\qquad
                 R(\infty)=\mathbb E_\nu|f-P_T f|^2.               \tag{3}
$$
Compactness and connectedness give convergence to Haar. The limit in the integral is monotone.

## Recovering the row with all reached links blurred

For (1) add independent heat noise of time $s_-$ on **every** link of $V$, obtaining $W$. Work first under the unselected law. We prove that $V$ given $W$ can be sampled using $W$ and independent spatially located seeds with dependence radius $C j^{60}$ in reached units and variation error at most $C\exp(-c j^{3/2})$ in joint law. This radius concerns all four coordinates.

The input to the extra step is [the full scalar density of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206). Use the [sparse-field log comparison](../../Working/YM4_Local_RG.md#the-relative-error-for-the-mandatory-coefficient) at its original radius. On fields obeying the sparse count the log differs by $O(e^{-c j^{24}})$ from a sum of terms of range at most $j^{30}$. Compulsory components do not meet a region separated from the fixed-threshold defects by $10j^{30}$. There the ordinary lower order terms can be used in the frozen regular charts of [the proof of (7)](../../Working/YM4_Local_RG.md#a-regular-separating-region), up to the same log allowance. Their Hessians and first derivatives have bounded exponentially weighted rows. The log errors will be used for comparison of integrals only.

In the joint density multiply the input density by the product of the link heat kernels. Write
$$
         V_e=\exp(z_e)W_e,\qquad
         r=j^{-1/4}L_j^{-1},\qquad t_0=j^{-1/2}L_j^5 .
$$
Use products of balls $|z_e|\le r$ in the comparison regions. On a fixed sufficiently small ball the heat term in the negative log including the coordinate volume is
$$
                |z_e|^2/(4s_-)+c(s_-)+B_{s_-}(z_e),
               \qquad \|B_{s_-}\|_{C^2}\le C .
$$
This is the off-cut-locus expansion with two derivatives in [Ludewig, Theorem 1.1](https://arxiv.org/pdf/1607.05152#page=2), with positive leading Jacobian. The probability of exceeding $r$ is at most $C e^{-c r^2/s_-}=C e^{-c L_j^4}$. For this last claim stop the diffusion on leaving the ball; the coordinate drift is bounded and each martingale component has quadratic variation at most $C s_-$, so use the exponential martingale inequality. The heat errors are independent given $V$.

Except with probability $O(e^{-c j^2})$, in every box of the fixed polynomial sizes used below there are at most $C j^3$ locations with
$$
                f_p(V)=\|1-V(\partial p)\|>t_0/4
               \quad\text{or}\quad d(V_e,W_e)>r .                 \tag{4}
$$
For plaquettes take cells of compatible side $b\asymp L_j^2$ in reached units. The [short-cube proof](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect) charges $cX_jt_0^2\ge c'L_j^{10}$ on a passing cube or $cX_j$ on a failed one, against a volume allowance $C b^4 L_j=O(L_j^9)$. The [relative comparison of local cylinders](../../Working/YM4_RG_Fixed_Defects.md#local-cylinders) has log cost at most $C j b^4 e^{-c b}$ per cell. Shortening costs $O(L_j)$ per cell. The sixteenth root still gives a negative exponent of order $L_j^{10}$. In a box with $j^3$ violations one can choose at least $c j^3/b^4$ distinct cells with violations at interior positions after a grid shift. The polynomial location count costs $O(L_j)$ per chosen cell and the period costs $O(j)$ in the log. This proves the claim, also with any fixed smaller fraction of the count. Use the independent noise tails for the second event. Only the original marginal estimates are needed for pairs sampled conditionally.

## A convex restriction allowing larger link errors than plaquette errors

Require the $W$ plaquettes in a region and its buffers to have defect at most $C_*r$, and the input links in it to lie in their individual balls about $W$. These conditions hold in the absence of (4), for fixed sufficiently large $C_*$. All points of the product of balls have defects $O(r)$, but $j r$ would exceed the precision of the heat term. We use the smaller scale $t_0$ in the negative part of the Hessian.

For the smooth ordinary input action $I$ on the varying links the estimate needed is
$$
   I''(v,v)\ \ge\
    -C\sum_e |v_e|^2
       \left(1+X_j\sum_p e^{-c\,{\rm dist}(p,e)}f_p(V)\right).     \tag{5}
$$
For precision, [IV's coefficients of the discarded layers](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1955) compare each classical energy Hessian with its positive flat Hessian. In the shell argument at an owner $y$, a shell of radius $m$ costs a polynomial in $m$ times the maximum of the defects in its box, times the exponential weight in the greatest of $m$ and the distances to the two differentiated slots. At the chart stopping radius the same estimate pays the tail since $C(1+m)^2\max f$ is then bounded below. Replace that maximum by the sum of defects on the box **before** summing in $m$. A reduction in the exponent absorbs the polynomial and gives exponential weights in the distances to the defect and both slots. Sum the owners and the other slot using $2|v_e v_f|\le |v_e|^2+|v_f|^2$. This gives (5) in geodesic variables. In log coordinates at $W$ the derivative of the coordinate change is bounded and its second derivative contributes the same estimate by the first derivative bound of IV. The lower order terms cost the first constant. Tails beyond a buffer of size $j^{30}$ cost $C X_j e^{-c j^{30}}$ per row and fit in the first constant. All smooth Hessians have exponentially weighted absolute row sums $C(1+X_j)$.

In the middle and adjacent buffers write
$$
       u_p(z)=\|W(\partial p)-1+D_z V(\partial p)|_{z=0}\,z\| .
$$
The derivative acts just on the four incident links, including their fixed values of $z$ when they are held. This is the norm of an affine map. On the product of balls
$$
                          |f_p(V)-u_p(z)|\le C r^2=o(t_0).
$$
Use the following nonnegative addition to the negative log in the middle integral:
$$
     P(z)=A X_j\sum_{e,p} e^{-c {\rm dist}(p,e)}
           \frac{(u_p(z)-t_0)_+^2}{t_0}
                                (B r^2+|z_e|^2).                  \tag{6}
$$
Take $e$ among the integrated links and $\operatorname{dist}(p,e)\le j^{20}$, with all participating plaquettes in the buffer. Take $c$ no larger than in (5). This factor in the integral is a success probability $e^{-P}$, equal to one in the absence of (4). The affine plaquette avoids a second derivative of a norm of group products.

Indeed set $a_*=(u_p-t_0)_+$ and $b_*=B r^2+|z_e|^2$. Where $a_*>0$ the Hessian of $a_*^2 b_*$ in direction $v$ is bounded below by
$$
                2b_* (\partial_v u_p)^2
         - 8a_* r |\partial_v u_p|\,|v_e| +2a_*^2 |v_e|^2
                               \ \ge\ a_*^2|v_e|^2
$$
for $B\ge 16$, by convexity of $u_p$ and completing the square. The first derivative is continuous at $a_*=0$ so the bound holds weakly on the whole product. The Hessian rows of (6) have exponentially weighted absolute sum at most $C X_j r^2/t_0$, since the second derivative of the affine norm where used costs at most $C/u_p$. By $u\le 2t_0+(u-t_0)_+^2/t_0$, a sufficiently large fixed $A$ absorbs the negative part of (5) up to $C(1+X_jt_0)$ times the squared norm. The tail after $j^{20}$ is negligible. Thus the potential on the middle product including (6), the heat term and the coordinate volume has
$$
       {\rm Hess}\ge (c/s_-)\,1,\qquad
       \sup_e\sum_f e^{c' {\rm dist}(e,f)}
                     \|{\rm Hess}_{ef}\|\le Cj .                  \tag{7}
$$
Here $X_j t_0 s_-=O(1/L_j)$ and $1/s_-=o(j)$. Smooth versions of the penalty are obtained by averaging the same formula over thresholds between $t_0$ and $1.1t_0$ with a smooth probability density. All estimates persist with a change of constants, including for every principal restriction.

## Exchange and row recovery

For a reached box $A_0$ of side at most $4j^{60}$ write $A_0^+$ for its $j^{60}/2$ enlargement. For every set $E$ of other reached links we prove
$$
 \mathbb E\left\|\mathcal L(V_{A_0}\mid W,V_E)
          -\mathcal L(V_{A_0}\mid W_{A_0^+},V_{E\cap A_0^+})\right\|_{\rm TV}
                        \le C e^{-c j^{3/2}}.                     \tag{8}
$$
Take two independent pairs given the smaller conditioning and average with its true marginal. Inside $A_0^+\setminus A_0$ use disjoint shells of width $10j^{45}$ and comparable gaps. Apply a combined fixed-threshold count to the two inputs for the sparse log approximation, as in [the two-interior exchange](../../Working/YM4_Local_RG.md#exchange-of-the-two-interiors). The allowance is chosen to hold except with probability $C e^{-c j^2}$. In each shell require the $W$ and ball conditions of the preceding section with buffers on both sides. The conditional probability of success is zero if they fail and otherwise $e^{-P_1-P_2}$ for the two penalties on that shell, using its middle third for integration. Take first success from the inside using independent uniforms, equivalently sum success weights times the earlier failure weights. There are at least $c j^{15}$ shells. In the absence of (4) on a shell with buffers, its success probability is one. Thus (4) for the two marginals bounds the probability of no success by $C e^{-c j^2}$. No probability at exceptional fixed $W$ is required.

On a chosen shell integrate the unfixed middle variables. The remaining constraints on them are their own balls and the success weights. Every input plaquette meeting them stays below the fixed threshold of the sparse log comparison on this product, so the combined count is unchanged. Compare the four combinations of inner and outer data from the two copies. The mixed difference of the potential is zero before integration up to the log approximation error, since its range is much smaller than the middle width. The two single changes have gradients supported near the respective ends with polynomial norms. The heat contributions on the free variables are identical throughout. Bilinear interpolation of the corner potentials preserves (7) by convexity of the inequalities. The weighted Neumann covariance argument of [the reverse calculation (8)–(9)](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) applies with weight $\exp(j^{-2}\operatorname{dist})$: conjugation costs at most $C j^{-1}$ in operator norm by (7), well within the lower bound. Thus the log ratio comparing the two products of middle integrals is bounded by $j^C e^{-c j^{43}}+C e^{-c j^{24}}$. Here the second term is the uniform log approximation error on the sparse fields. Fixed links in $E$ are common throughout the shell, and (7) holds upon deleting their coordinates.

Interchange all the unfixed inner variables, leaving the outer data fixed. The product reference volume and the conditional normalisers agree. The earlier failure weights are preserved because each uses the two inner arrays symmetrically and is disjoint from the current integration. The combined fixed-threshold counts are preserved, including across the joins by the ball conditions. All factors outside the middle comparison cancel. This interchanges the reading in $A_0$ in an arbitrary bounded table including the larger conditioning. Summing over the disjoint first successes proves (8).

Use the finite colouring and ordered sampling of [the reverse construction (10)–(11)](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) on (8). The error sum over at most $e^{C j}$ boxes still has order $C e^{-c' j^{3/2}}$. Compose with the earlier reverse draws down to the microscopic lattice. The joint variation comparison costs the sum of the two errors by contraction of the intervening probability kernels. The resulting microscopic links are functions of $W$ and independent auxiliary seeds at distance at most $C a(1+j)^{60}$.

Use $t$ the first microscopic time at least $a(1+j)^{61}$. For late $j$ the reverse neighbourhoods of the zero row and the row at $t$ are disjoint, and the first fits inside $|t'|\le w/2$. Denote by $d(W)$ the conditional mean of the bounded zero-row function on this reverse sample. In the sampling experiment, conditional Jensen and independence of the two rows given $W$ give
$$
            \mathbb E|d(W)-f(X_t)|^2
                        \le \mathbb E|f(X_0)-f(X_t)|^2 .
$$
Transfer both sides to the original joint probability before selection with error $C M^2 e^{-c j^{3/2}}$. Use [the time displacement estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law) and the two bounded density comparisons to obtain
$$
            \mathbb E_\nu |d(W)-f(X_0)|^2
                    \le C M^2(a(1+j)^{61}+ e^{-c j^{3/2}}).
$$
This estimator uses only the blurred band. Given $T,Y_{s_-}$, supply independent heat draws on $O$ to complete its arguments. Averaging the independent seeds can only lower the squared loss. This proves (1) by (3). The use of the extra whole-grid experiment avoids having to bound a marginal Hessian at a free time face. Heat noise commutes with site rotations; one may average the final estimator over the corresponding frame changes without increasing its error.

## Large heat time

Write $k_s$ for the group heat density at identity. For $s\ge1$,
$\|k_s-1\|_2^2\le C e^{-2\lambda_1 s}$ by the group heat semigroup applied to $k_1-1$. Thus conditional on any $Y$ the relative entropy of the blurred product to Haar is bounded by $C n e^{-2\lambda_1 s}$, using the bound by squared density difference on each link and additivity. Average given $T$ and subtract the relative entropy of the mixture to Haar. This bounds $I(Y;Y_s\mid T)$ by the same quantity. By conditional data processing this bounds $I(f;Y_s\mid T)$ as well. Pinsker's inequality and $|f|\le M$ give (2) via (3), even without the smallness restriction on $ne^{-2\lambda_1s}$. In particular times beyond $s_+=(\log n+\log j)/(2\lambda_1)$ contribute $O(M^2/j)$.

The missing-link estimate (1) in the earlier calculation and (3) here identify the full remaining variance, up to $o(1)$, with $2\int_{s_-}^{s_+}{\cal C}(s)\,ds$. This intermediate integral still needs a bound.

## A shorter large-time cutoff with the same limiting loss

There is a useful choice of observation if one is estimating the risk, as opposed to keeping its heat integrand unchanged. At each reached vertex incident to $O$ keep the frame. At every other reached vertex use an independent Haar frame, acting on $Y$ only, once before adding the heat noise. Do not give these frames to the observer. Denote the measurements by $\widehat Y_s$ and the corresponding quantities by $\widehat R,\widehat{\cal C}$. In the score definition rotate the final chord centres with the same frames, or equivalently rotate the left scores by the frames at their initial vertices. These frames are independent of the original history. The proof of (3) holds verbatim conditional on the preparations including the additional frames and then marginalising them.

The bound for $\widehat R(s_-)$ remains the same. The estimator in (1) ignores $S$ and is a function of the blurred band alone. Average it over site changes on that band before using it. The joint law of the target and the blurred band, without $S$ as an argument, is invariant under those changes by gauge covariance and the invariant metric. Such changes lift to the microscopic gauge group at the embedded vertices. Jensen preserves the estimate. The heat on $O$ supplied privately to complete the band and the heat on $Y$ transform covariantly. Thus the averaged estimator has the same risk in the new experiment.

For $s$ above a fixed group constant we have
$$
            2\int_s^\infty\widehat{\cal C}(v)\,dv
                   \le C M^2 n e^{-8\lambda_1 s}+o_K(1) M^2 .     \tag{9}
$$
To see this, separate $Y$ into a central part $Y^c$ within $5w$ of the sphere and an outer part $Y^o$, assigning the bounded rounding margins so the outer part still has a fixed fraction of $w$ in clearance from the microscopic aperture. All edges of $Y^c$ are at least four steps from a fixed vertex. Given the original configuration and history, the likelihood of a measured array $d$ is
$$
 Z(d)=\int \prod_{e=xy\in Y}
           \left(1+u_e(g_x^{-1}d_e g_y)\right)\,dg,
 \qquad
 u_e(d)=k_s(V_e^{-1}d)-1 .
$$
Here $k_s$ is central, the integrations are over the free frames and the other $g_x$ are one. We have $\epsilon=\sup_e\|u_e\|_\infty\le C e^{-\lambda_1 s}$ by the heat semigroup applied on either side of an $L^2$ spectral estimate with fixed positive margins.

The same expression on any edge subset is its marginal by Haar integration. For such a subset containing a central edge $e$, the density of $d_e$ given all its other measured entries differs from one uniformly by at most $C\epsilon^4$. Here is a direct ratio proof. Expand the product in subsets of the nonconstant terms and distinguish the connected component $D$ containing $e$ in the terms using it. Its weight has modulus at most $\epsilon^{|D|}$, and vanishes if a free vertex of degree one occurs. Each component containing $e$ of size below four is a tree of free vertices and has such a leaf. The remaining sum is the partition function on the edges not meeting the vertices of $D$. Dividing by the marginal with $e$ deleted costs at most $(1-\epsilon)^{-8|V(D)|}$ for that remaining sum: in the positive integral for the denominator simply lower bound the extra incident factors by $1-\epsilon$. The number of connected sets of size $l$ containing $e$ is at most $C^l$ by a walk around the doubled edges. Summing from $l=4$ proves the assertion even with any earlier subset of observed outputs. This argument concerns the free frame integrals only, with no assumption of independence of $V$ links.

Condition first on the full original history and the noisy outer outcomes. The relative entropy to product Haar for the noisy central outcomes is at most $C n \epsilon^8$ by the chain rule and the one-edge squared density bound. Averaging and subtracting the entropy of the mixture as in (2) bounds the squared prediction gain on adjoining the central part to $(T,\widehat Y_s^o)$ by $C M^2 n\epsilon^8$.

Finally the gain of $\widehat Y_s^o$ over $T$ is at most that of $Y^o$ by independent randomisation. The list $(O,Y^o)$ is simulable from the microscopic sides after the two-component lift exchange of [the missing-link estimate (1)–(2)](YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides). Indeed use the full microscopic side lists at distance at least $4w$ and time distance at most $w$ for this simulation. Their filling and edge margins fit the quotient observation, and the clearance from the simulated links is a fixed fraction of $w$. The disjoint-inner-banks and exterior-period argument and the short-time prediction comparison apply with these margins. This gives $\|P_{T,Y^o}f-P_T f\|_2=o_K(1)M$ independently of $s$. Orthogonality proves (9).

In particular for $\widehat s_+=(\log n+\log j)/(8\lambda_1)$,
$$
      \mathbb E_\nu |f-P_S f|^2
             =2\int_{s_-}^{\widehat s_+}\widehat{\cal C}(v)\,dv
                                                       +o_K(1)M^2 .
$$
Both noise parameters here are for auxiliary measurements on the same reached field. No change of the Wilson coupling or the physical division is involved. The small-time proof uses (7), which does not stay positive by that argument throughout this last interval.
