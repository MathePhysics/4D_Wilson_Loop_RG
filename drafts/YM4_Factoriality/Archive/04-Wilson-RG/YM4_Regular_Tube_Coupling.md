# Joint conditional redraw in a tube about the sphere

This uses the [actual selected Wilson row](YM4_Quotient_Collar.md), the [reverse comparison and local density estimates](../../Working/YM4_Local_RG.md), and the ordinary straight steps of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206). All Wilson limits are in their original order. The argument does not require comparing the likelihoods of two independently drawn arrays of drift centres.

Write $S=\mathcal S_K$ for the two quotient observations in (5) of the quotient collar calculation. Use the **whole** forward fields $V_i$ with selected microscopic input. Take successive reached indices $i=j^+$ and $j$ with $r\le j<i<K$ and ordinary steps, for instance $j=r$ with $r\to\infty,\ K-r\to\infty$. Fix an integer $L\ge2$ independently of the cutoff. On the grid of spacing $a_i$, retain as interior sites
$$
       \left|\,|x|-R\,\right|\le L a_i,\qquad |t|<L a_i .
$$
The links eligible for change are all links with an interior endpoint. Take one of the bounded row inputs $f=f_K$ in (2) of the quotient collar calculation, of bound $M_f$. Define on the whole true forward chain
$$
 m_i=\mathbb E[f\mid V_i],\quad
 \Delta_j=\mathbb E|m_i-m_j|^2,\qquad
 e_j=\mathbb E|f-m_j|^2 .
$$
In particular $\Delta_j\le e_j$ and $e_j\to0$ by [whole-row recovery (4)](YM4_Quotient_Collar.md#a-common-coarse-observation-of-the-whole-row). We use the actual law of the unobserved variables conditional on the two sides and the pins $\mathcal P_i$ defined below.

**Result.** There is a choice of pins consisting of the exterior coarse links, local regularity flags and the exceptional coordinates specified below, with
$$
       \mathbb E\,\operatorname{Var}(m_i\mid S,\mathcal P_i)
                     \le C_L\Delta_j+o(1)M_f^2 .                 \tag{1}
$$
The error for fixed $L$ vanishes already at the cutoff stage at fixed period and selector parameters. Except for gauge coordinates, the expected fraction of exceptional coordinates inside the tube tends to zero. All other coordinates can be drawn afresh **jointly**, with the true conditional law. No constant in front of $\Delta_j$ counts the links along the sphere.

In particular draw the two full configurations with their histories independently given $S,\mathcal P_i$. For their row values one has
$$
    \tfrac12\mathbb E|f-f'|^2
       \le 2 e_i+2 C_L\Delta_j+o(1)M_f^2
       \longrightarrow0 .                                      \tag{2}
$$
This is a finite change, not the assertion that a formal interpolating line remains inside a region of typical density. For any fixed physical vector the vanishing in (2) passes by second-norm closure since both marginals are the original ones. The extra conditioning in (2) is essential to the argument.

## Pins and a uniform curl estimate

Use lattice units temporarily. Let $A$ denote the spatial set in the displayed tube. Work in temporal tree gauge from the lower time face $-L$ at every site of $A$, using only gauges at the interior sites. Keep the exterior links fixed. On each such column set the vertical links to identity except the last one entering time $L$, denoted by $b_x$. This leaves as possible variables the $b_x$ and spatial links at interior times with at least one endpoint in $A$. The gauge disintegration is triangular with product Haar Jacobian. Site gauges at the interior vertices do not affect any of the quantities $m_i$ in their invariant versions. The conditional law given $S$ retains this symmetry: a coarse site gauge there lifts to a gauge at the corresponding fine sites outside the observed sides. The same calculation can be made in the approximating law below without using this conditional symmetry.

Choose references from the exterior links alone. For an interior spatial link use the path down the two columns to the fixed bottom edge and back, with the gauged vertical steps on the inside. For $b_x$ use the bottom and top spatial paths to a site outside $A$ and the exterior vertical path there, with the appropriate orientations. Each $x$ has such a spatial path of length at most $C_L$. For example increase in absolute value a largest coordinate of $x$ until the radius is above $R+L a_i$. The radial speed per step is bounded below by a numerical constant in mesh units once $a_i\ll R/L$. The choices can be made deterministic. In a patch with sufficiently small plaquette defects the actual variables are uniformly close to the references by filling these bounded rectangular paths. In a tree frame the references in a fixed weak box are close to flat data. The log coordinates are left discrepancies relative to the references and transform orthogonally at their starting sites.

Here is the coercivity at flat data that replaces a conditioning on a further coarse output. For a linear variation $u$ in these coordinates extend it by zero on the fixed links. Denote its remaining vertical components by $b_x^{(1)}$, extended by zero outside $A$. The temporal plaquettes below the last interval give the successive differences of the spatial components, with zero initial value. Summation and Cauchy–Schwarz bound their total squared norm by $C_L\|du\|^2$. The last temporal plaquettes give the spatial differences of $b^{(1)}$ up to the already controlled spatial components, since the upper spatial links are fixed. Sum those differences along the paths to the exterior. A link belongs to at most $C_L$ paths since every path has bounded length in the three-dimensional lattice. Thus
$$
                         \|u\|^2\le C_L\|du\|^2 .                \tag{3}
$$
The estimate also holds upon fixing any additional subset of the variables. In particular no mode of a temporal holonomy has been left uncontrolled by setting a temporal gauge.

Construct a reference configuration by inserting all the reference links. Record flags for reference plaquettes exceeding a sufficiently small threshold $\zeta$ and for variable links outside a ball of radius $\rho$ about their reference. Thresholds may depend on $L$, and are fixed before $i$ grows. Pin the coordinates within $100 i^{35}$ lattice steps of these flags, in addition to the exterior data. Use the periodic metric, and count only the original bad locations before enlarging. The flag set and all pinned coordinate values constitute $\mathcal P_i$. Conditional on it the remaining domain is a product of radius-$\rho$ balls. Indeed the reference depends only on the exterior and the link flags are individual constraints. No further condition is imposed on how the free values are related.

For any fixed thresholds, a bad location requires a true plaquette defect above a fixed positive threshold within $C_L$ lattice steps, by the path fillings just used. The [one-position bound in the simultaneous sparsity proof](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) beats all powers of $i$. Union over a polynomial-size neighbourhood shows that the expected fraction pinned in the interior tends to zero, also after applying the fixed selector bounds at the cutoff stage. The use of an expected fraction does not discard these sites in (1).

## Conditional law in the tube

Let $\mu_i$ be the **unselected** true marginal at mesh $i$. We first explain why it is enough to bound the variance on its conditional fibres given $\mathcal P_i$. Retain the exact unselected coarse field and use the [sampled reverse law (10)–(11)](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) for the microscopic data. It approximates the joint distribution of these two fields in variation. The marginal kernel of $S$ and all selector readings in this simulation depends on $V_i$ only within $C a_i(1+i)^{60}$ of those observations, by the bounded number of colours at each step and the summed neighbourhood sizes. At $i\ge r$ this is $o(w_r)$ and the observations have distance at least $3w_r-O_L(a_i)$ from the active tube, with the selectors distant. Thus it uses only the pinned exterior. Multiply the simulated law by the original selector density on those readings and renormalise. At fixed selector parameters this changes the total variation error by at most a fixed factor once the normaliser is close to one. Under this new law the conditional distribution of $V_i$ given $S$ and $\mathcal P_i$ is exactly the conditional distribution under $\mu_i$ given $\mathcal P_i$. The joint laws of $V_i,S$ differ from the actual selected ones by at most $C_{\rm period,selectors} e^{-c i^{3/2}}$.

For bounded functions the expected conditional variance is the infimum of squared prediction errors over functions bounded by the original supremum. Consequently this change of law costs at most a constant times that total variation error times the squared bound. The same applies to integrals of bounded nonnegative functions of the coarse field. These arguments use no estimate on a prescribed exceptional conditioning.

On the unselected marginal, restrict to fibres containing a configuration obeying the [sparsity counts used in (3)](../../Working/YM4_Local_RG.md#the-relative-error-for-the-mandatory-coefficient) there. By using the counts for the actual failure threshold, the failure set is unchanged throughout each such fibre. Every plaquette meeting a free link and all plaquettes in its $10 i^{30}$ neighbourhood pass with slack for all simultaneous free values. Indeed the reference defects are small and each varied link is within $\rho$ of its reference there. Choose $\zeta,\rho$ sufficiently small also for the regular projection and drift steps. The stronger sparsity event can be taken at a fixed smaller threshold, still larger than these free-patch defects. The discarded fibres have probability tending to zero. On retained fibres the relative error of the local log formula is uniform. The marked failures in the formula for the unmarked probability density are too far away for their truncated coefficients to depend on any free variable.

In the free chart, up to uniform log error $O(e^{-c i^{24}})$, the conditional potential including the log-coordinate Haar Jacobians satisfies
$$
                          D^2 S_{\rm loc}\ge c_L X_i I,           \tag{4}
$$
where $X_i$ is the strength on the input grid. We give the comparison since the precision in [the reverse step (7)](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) there includes an extra positive quadratic term which is absent here. On the completely flat field, the second variation of [the plaquette bound in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1948), summed over plaquettes, bounds the Hessian of the classical term below by $c\|du\|^2$. Each local energy is counted a bounded number of times and the flat value and first variation vanish. Apply (3). The ordinary lower order terms and Haar corrections have bounded Hessian rows independently of $i$, by the same frozen-anchor comparison used before (7) of the reverse step. The leading Hessian divided by $X_i$ has uniformly exponentially summable rows and the regular third derivative estimates of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1957). Localise the variation by a quadratic partition of unity of fixed large radius $l_0$ as in [the precision argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2821). The localisation error is at most $C X_i/l_0^2$ times the squared norm. The localised vectors still obey the zero coordinates in (3). In each such box use a local tree frame, extending it a fixed distance so that the tails of the Hessian sums are sufficiently small. Log discrepancies from the reference transform by site conjugation. The finite patch is close to the flat one, including the reference paths, by first fixing $l_0$ and the tail length, then reducing $\zeta,\rho$. The first derivative terms from the coordinate chart change are small by the flat first variation and the same local derivative bounds. This preserves a fixed fraction of the lower bound in (3). Absorb the bounded lower order rows using $X_i\to\infty$. The compensated local representatives are used as in the regular patch proof of (7); there is no differentiation of a failed decision.

The Neumann estimate on the product of convex balls, or the weighted covariance argument of [the reverse calculation (8)](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) without a spatial weight, now gives
$$
       \operatorname{Var}(H_*\mid\mathcal P_i)
               \le C_L X_i^{-1}\mathbb E[
                         \|\nabla_{\rm free} H_*\|^2\mid\mathcal P_i] .    \tag{5}
$$
This holds on the retained fibres for $\mu_i$. Uniform log errors transfer by comparing the squared error from each constant and taking the infimum, so no bound on derivatives of the omitted log error is needed.

## Using the next forward step without pinning its output

All scalar posteriors in the following calculation are those of the **true selected chain**, irrespective of which law is used in estimating an integral. With $P_j(v,dw)$ its forward transition on whole fields, put
$$
    H(v)=\int m_j(w)\,P_j(v,dw),\qquad
    b(v)=\int|m_j(w)-m_i(v)|^2P_j(v,dw).
$$
Then $\mathbb E b(V_i)=\Delta_j$ and $\mathbb E|H(V_i)-m_i(V_i)|^2\le\Delta_j$ by Jensen. Both functions use a full step and make no restriction on the new field $w$.

Use the [local computations for the drift](../../Working/YM4_Local_RG.md#a-regular-separating-region) with the equations truncated outside radius $i^{24}$ as there. Include the bounded projection neighbourhoods and the fixed block ratio in the buffer. Denote the modified transition, mean and second error by $P_j^*,H_*,b_*$. The chord density ratio on the whole output costs $\exp(O(e^{-c i^{24}}))$ by the same weighted drift comparison, absorbing volume and strength. Consequently $\|H-H_*\|_\infty\le C M_f e^{-c i^{24}}$ and $|b-b_*|\le C M_f^2 e^{-c i^{24}}$ on the retained fibres. Globally the truncated rule can use the gated equations, always keeping the original supremum bounds.

Every output whose local computation can see a free variable is in a regular neighbourhood, where the discrete choice is fixed or irrelevant and the analytic rule applies throughout the balls. Other output choices have distributions independent of the free coordinates. Conditional on the uniforms for these choices, the final centres $Y$ have derivative of operator norm at most a fixed $C_L$ from free log coordinates to the product tangent norm: the fixed-size block projection has bounded rows and columns and the differentiated local flow has exponentially summable rows and columns by the weighted contraction. In particular the bound has no factor for the number of free links.

Differentiate just the output density in $H_*$. In the score pairing subtract the scalar $m_i(v)$ **after** differentiating, using the zero integral of the score. The last chord covariance bound of [the quotient collar calculation (6)](YM4_Quotient_Collar.md#a-gradient-bound-before-the-last-noise) is $C X_i$ in operator norm. For each fixed choice of uniforms apply Cauchy–Schwarz in the resultant gradient direction and then average the uniforms by Jensen. This gives pointwise
$$
                \|\nabla_{\rm free}H_*(v)\|^2
                           \le C_L X_i\, b_*(v).                 \tag{6}
$$
The supremum of $m_j$ is at most $M_f$, so differentiation at fixed cutoff is legitimate. Gauge fixing for the local calculation is harmless: $H$ is invariant by equivariance and the true posterior. One may use the gauge-fixed input for the truncated comparison defining $H_*$ on the fibres.

Combining (5) and (6) cancels the strength. Integrate under the simulated law, restore the exceptional fibres at their bounded cost, and return to the actual selected law by the joint variation bound. The resulting expected conditional variance of $H_*$ is at most $C_L\Delta_j+o(1)M_f^2$. Approximate $m_i$ by $H_*$ as above to get (1). The triangle inequality for orthogonal projection errors gives (2).

The conclusion holds also for a **fixed finite collection** of successive reached scales without making the pins at the other scales part of the conditioning. More precisely for bounded inputs the bounds in (1) can be summed over all reached $j\ge r$ with $j^+<K$ and the same fixed $L$: the $\Delta_j$ telescope to at most $e_r$. The comparison errors above are summable in $j$ at each fixed period and fixed selector bounds by the reverse and sparsity estimates, with the probability of an exceptional fibre bounded by that of the exceptional event. Thus the sum of the left sides of (1) tends to zero. Each summand still uses its own pins and the original two sides.

The full conditional variance given the sides decomposes exactly into the left side of (2) and the variance given $S$ of the conditional mean on $S,\mathcal P_i$, averaged over $S$. Thus (2) removes the regular coordinates in the fixed-width tube from this conditional variance. It leaves the information in the pins, which include the surrounding scales and rare irregular patches. There is no independence assertion for the two full configurations given $S$ alone.

## One sweep through all reached levels

There is an exact coupling using (1) at a growing number of scales. Work on the joint law of the original selected field and its forward history, with $S$ unchanged throughout. Write
$$
     a_i=\mathbb E[f\mid S,V_i],\qquad
     P_i=\mathbb E[\,\cdot\mid S,\mathcal P_i],\qquad
     d_i^2=\|(1-P_i)a_i\|_2^2 .
$$
In this section only, use $a_i$ for a posterior rather than the mesh length. The pins in $P_i$ refer to level $i$ alone. The following summable estimate is needed, since summing (2) itself would charge the entire reconstruction error repeatedly:
$$
         \sum_{i=j^+<K,\ j\ge r} d_i^2
                 \le C_L\|f-a_r\|_2^2+o(1)M_f^2.                \tag{7}
$$
To check it, take the same proof as (1) with the posteriors $a_i,a_j$ in place of $m_i,m_j$. Keep the observed $S$ as an additional argument of $H,H_*,b,b_*$. Given $V_i,S$ the next forward law is exactly $P_j(v,dw)$ of the preceding calculation, since $S$ is a function of the microscopic input. Thus the integrated second error is $\|a_i-a_j\|_2^2$. In the differentiation $S$ is fixed. The temporal tree gauges at the free sites lift to microscopic gauge transformations away from $S$, so the same gauge choice is legitimate even for these posteriors. Alternatively, retain the tree gauges among the conditioning variables; their conditional Haar law does not depend on the free coordinates. In the simulated joint law the conditional density on a fibre given the exterior and $S$ is still the unselected one. The estimates transferring the squared prediction errors apply unchanged to functions depending on $S$, since the joint approximation retains that field. The errors in (1) are summable as above. Finally $a_i$ is a martingale when one discloses $S,V_r,V_{r^+},\ldots,V_i$ in that order. This proves (7), and $\|f-a_r\|_2^2\le e_r$.

Start at stationarity. First redraw the whole history conditional on $S,V_r$. Then, in order of increasing index $i=r^+,\ldots$ through the last reached level below the microscopic field, redraw the whole history conditional on the current $S,\mathcal P_i$. Equivalently, use the reverse order, which exchanges the two endpoints in this statement. Every redraw uses the true conditional probability, including the exceptional coordinates in the pins. The endpoints have the same law conditional on $S$. For their values $f_{\rm start}, f_{\rm end}$,
$$
        \mathbb E|f_{\rm end}-f_{\rm start}|^2
              \le 4\left(\|f-a_r\|_2^2+\sum_i d_i^2\right)
                           \longrightarrow0.                    \tag{8}
$$

Indeed put $x_0=a_r$ and $x_k=P_{i_k}x_{k-1}$ for the ordered list $i_k$. The correlation of the endpoints is $\langle x_n,f\rangle$ by self-adjointness of each conditional projection. For $i=i_k$ the preceding $x_{k-1}$ uses only $S$ and the coarser state. Thus
$$
 \langle f,x_{k-1}-x_k\rangle
       =\langle a_i-P_i a_i,x_{k-1}-x_k\rangle .
$$
The first replacement uses the forward Markov property with $S$ retained, and the second uses orthogonality of the dropped part to the new pins. The sum of the squared norms of all drops, including $f-x_0$, is $\|f\|^2-\|x_n\|^2$. Write $B=\|f\|^2-\operatorname{Re}\langle f,x_n\rangle$. Cauchy–Schwarz gives
$$
     B^2\le \left(\|f-a_r\|^2+\sum_i d_i^2\right)
               (\|f\|^2-\|x_n\|^2)
          \le 2B\left(\|f-a_r\|^2+\sum_i d_i^2\right),
$$
which proves (8). No commutation of consecutive pin projections is needed. The endpoint result extends to arbitrary fixed physical vectors by approximating the two marginals in second norm. For a central projection it applies in particular to representatives of $(p-\omega(p))C\Omega=C(p-\omega(p))\Omega$ for every bounded $C$ in the join of the two sides.

The endpoint correlation still contains a product of conditional projections. A single sweep gives no equality of that product with conditioning on $S$ alone. In particular the argument controls the variance lost in this sweep, not the total conditional variance in the independent pair of [the quotient collar comparison (5)](YM4_Quotient_Collar.md#exact-remaining-variance).

## A cutoff bound for the whole prediction law

There is a way to quantify the error in (8) without estimating the regularity of a central projection. Work at fixed period $P$, with fixed selector parameters, and a fixed positive distance of both the observed packet $F$ and all selector supports from the zero row. Let $\ell>0$ be a compatible length strictly below these distances, with $4\ell<P$. Use $T(t)$ for the lattice transfer normalised by its largest eigenvalue in physical time, with $0\le T(t)\le1$ and nonnegative kernels. All displacements of rows in this argument are at lattice times. Its trace at $\ell$ has a bounded cutoff upper limit by [the fixed-period pressure calculation (20)](../../../FACTORIALITY_4D.md#L385), decreasing $\ell$ to a compatible scale if necessary. Write $\mu$ for the unselected law and $W$ for the positive selection weight, $0<d\le W\le D$. Constants in this section may depend on these bounds and the period. Let $\lambda_x$ be the selected conditional law of the **entire packet** given the row $x$ at time zero. Use the same kernel $\lambda$ at both arguments below. Then
$$
          \mathbb E_\nu\|\lambda_{X_0}-\lambda_{X_t}\|_{\rm TV}^2
                              \le C_{\ell,P,d,D}\,t,
                       \qquad 0<t\le\ell .                      \tag{9}
$$
In particular the inequality is uniform in the number of links, observation labels and time steps of the packet.

Use Haar space for the spatial row. Define
$$
 h(x)=\|T(\ell)(x,\cdot)\|_2,\qquad
 u_x=T(\ell)(x,\cdot)/h(x),\qquad
 B=T(P-2\ell),\qquad q_x=\langle u_x,Bu_x\rangle.
$$
The denominators are strictly positive at finite cutoff. Inserting the weight $W$ times a reading $G$ of the packet in the intervening arc gives a kernel $B_G$ with $|B_G|\le D B$ pointwise for $|G|\le1$ and $B_1\ge d B$. Thus $\lambda_x(G)=\langle u_x,B_Gu_x\rangle/\langle u_x,B_1u_x\rangle$. Since $u_x$ is nonnegative and $B^2\le B$,
$$
 |\langle u_x,B_Gu_x\rangle-\langle u_y,B_Gu_y\rangle|
       \le D\|u_x-u_y\|_2(\sqrt{q_x}+\sqrt{q_y}).
$$
Indeed move the operator or its adjoint onto the nonnegative argument in each term. Subtract the two ratios using the denominator at the larger $q$ and the bound $|\lambda(G)|\le1$. Taking the supremum over $G$ yields
$$
           \max(q_x,q_y)\|\lambda_x-\lambda_y\|_{\rm TV}^2
                      \le C_{d,D}\|u_x-u_y\|_2^2.                \tag{10}
$$
This avoids any uniform pointwise lower bound on the density of a row.

Under $\mu$ the joint density of $x,y$ is $T(t)(x,y)T(P-t)(y,x)/\operatorname{Tr}T(P)$. Spectral calculus gives $\|T(P-t-2\ell)-B\|\le Ct$ by the fixed positive margin. The Cauchy inequality for the corresponding positive form then gives
$$
            T(P-t)(y,x)
                \le h(x)h(y)\{\max(q_x,q_y)+Ct\}.
$$
Multiply by the squared variation distance. For the $Ct$ term use the trivial variation bound and $\langle h,T(t)h\rangle\le\|h\|^2=\operatorname{Tr} T(2\ell)$. For the first term use (10) and the exact identity
$$
 \begin{aligned}
 \int T(t)(x,y)h(x)h(y)\|u_x-u_y\|^2\,dx\,dy
 &=2\langle h,T(t)h\rangle-2\operatorname{Tr}T(2\ell+t)\\
 &\le 2\operatorname{Tr}(T(2\ell)-T(2\ell+t))
 \le C_\ell t\operatorname{Tr}T(\ell).
 \end{aligned}
$$
Use $\operatorname{Tr}T(P)\ge1$ and $d\nu/d\mu\le D/d$ to finish (9). In particular it is unnecessary to assume translation invariance of the selected measure at this stage.

## Repeated sweeps

Return to the reached meshes, writing $a_r^{\rm mesh}=uL_{\rm RG}^{-r}$ for the length to distinguish it from the posterior. In the proof of [the whole-row reconstruction (4)](YM4_Quotient_Collar.md#a-common-coarse-observation-of-the-whole-row), take $t$ to be the first lattice time at least $w_r$. This is beyond twice the range of the reverse draws for late $r$. The input is $f_K(x)=\lambda_x(F)$. Its translated version uses this same function of the moved row, precisely as in (9). Conditional Jensen in the sampled reverse law and the variation error in the two comparisons now give
$$
              e_r\le C_{\ell,P,\mathrm{selectors}} M_f^2
                     (w_r+e^{-c r^{3/2}}).                      \tag{11}
$$
This estimate is only for bounded packets at fixed clearance. All constants attached to that approximation are kept fixed until the cutoff limit.

Let $Q$ be the conditional-expectation operator for the sweep, in the order of composition on observables, and follow the sweep by its reverse. The pair is a stationary Markov update with operator $A=Q Q^*$ or $Q^*Q$ depending on the choice of starting end. Both are positive contractions. For either order,
$$
    \langle f,(1-A)f\rangle
       \le 2(\|f\|^2-\operatorname{Re}\langle f,Q f\rangle).
$$
This follows by subtracting the squared norm of $f-Q f$ or $f-Q^* f$. By $1-A^n\le n(1-A)$ and (7)–(11), after $n$ such forward and reverse pairs the mean squared endpoint change is at most
$$
         C_{L,\ell,P,\mathrm{selectors}} M_f^2\, n
                 \{w_r+e^{-c r^{3/2}}\}.                        \tag{12}
$$
Here the errors in (7) have the stated exponential allowance by the simultaneous sparsity estimate with its $e^{-c i^2}$ exceptional probability, the local density bound and the reverse sampling comparison. The small **fraction** of pinned links is not used as an error in this estimate.

Thus one may take, for example, $n=\lfloor L_{\rm RG}^{r/2}\rfloor$ at each cutoff. The endpoint difference still tends to zero for every fixed physical vector by the same two-marginal approximation after the bounded-packet calculation. No rate on that approximation is needed. This controls the response of the vector to many local redraws. It supplies no mixing rate for $A$ on the orthogonal complement of the functions of $S$.
