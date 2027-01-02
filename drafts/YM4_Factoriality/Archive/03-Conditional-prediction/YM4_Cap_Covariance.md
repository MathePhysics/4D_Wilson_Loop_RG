# Where the covariance goes in a conditional redraw

Work with the [two side observations of the quotient collar](../04-Wilson-RG/YM4_Quotient_Collar.md) and the original periodic selected law. Denote the mesh by $h=h_K$, the period by $P$ and the side information by $S$. Write $a_i$ for the reached meshes and $w_i=a_i(1+i)^{65}$. The two sides use the quotient data in $|t|\le 2w_r$, at spatial distance at least $3w_r$ from the sphere, with a margin for the link endpoints. Keep the order of limits of the [centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md). We use the [positive time clearance estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law).

First take a bounded compact upper packet at fixed time clearance with conditional prediction $f(X_0)=\mathbb E_\nu[F\mid X_0]$, $|F|\le M$, in the notation of that estimate. Use gauge-invariant packets. At fixed period and selector parameters all bounds below can depend on them and on the clearance. The parameter $r=r(K)$ is any sequence of reached levels tending to infinity below the fine cutoff with $K-r\to\infty$.

## Redrawing without the exceptional coordinates

For each $i\ge r$ with $i<K$, take $t_i$ a lattice time nearest $w_i$. In the whole forward history let $\mathcal T_i$ consist of the field $V_i$ only within time distance $w_i/4$ of $t_i$. One may equally use $-t_i$. There is no restriction on the spatial links in those layers. For late $r$,
$$
          \| f-\mathbb E[f\mid S,\mathcal T_i]\|_2^2
                       \le C M^2(w_i+e^{-c i^{3/2}}).              \tag{1}
$$
Indeed the mean of $f(X_{t_i})$ under [the sampled reverse law](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) given $V_i$ uses only $\mathcal T_i$, since the reverse range is $O(a_i(1+i)^{60})$. In that sampling law the draws used for $X_{t_i}$ are independent, conditional on $V_i$, of all draws for $X_0$ and the distant selectors. By conditional Jensen with the latter data retained, the squared error of this estimator for $f(X_0)$ is at most the squared time difference of $f$, averaged against the selector density. Transfer this comparison in both directions using the total variation estimate for the whole cube at fixed period. The variation error costs at most $C M^2 e^{-c i^{3/2}}$. Apply the cutoff estimate (9) to the time difference. The same calculation works with the negative displacement by reversibility of the unselected law and the fixed density bound. Conditional expectation with the additional $S$ can only improve the estimate.

A single update can therefore draw the entire microscopic configuration and forward history independently given $S,\mathcal T_i$. This leaves no regularity flags, exceptional link values or other exterior coarse data among its pins. In particular at level $i$ the whole region $|t|\le w_i/2$ is outside $\mathcal T_i$, including all the irregular patches. The observations $S$ are still fixed. This strengthens the fixed-number-of-layers statement for endpoint errors, at the cost of explicitly retaining a different time window.

Carry out these updates successively, once per reached level, in **any order**, using the current observation at every step. If $P_i$ is the corresponding conditional projection and $x_k=P_{i_k}x_{k-1}$, $x_0=f$, then
$$
   \langle f,x_{k-1}-x_k\rangle
             =\langle (1-P_{i_k})f,x_{k-1}-x_k\rangle .
$$
Sum and use Cauchy–Schwarz and $\sum_k\|x_{k-1}-x_k\|^2=\|f\|^2-\|x_n\|^2$. This bounds the mean squared change across the sweep by $4\sum_i\|(1-P_i)f\|^2$. Reversing the order gives the same real correlation. The geometric sum of the widths in (1) is $O(w_r)$. Thus even with $n$ repeated sweeps, in either direction and with changing signs of the times, the squared endpoint difference is $O(M^2 n w_r)$ at late cutoffs. The estimate also follows by using the concatenated list in the same projection calculation. No mixing assumption is used.

## Keeping only the missing part of two time sections

There is a stronger result on the original microscopic field. Take $t$ anywhere with $|t|\le 3w_r/2$. Use the quotient links in the band $[t-bh,t+bh]$ of [the centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff), with $b$ fixed sufficiently large. Retain **only the links in that band not already in $S$** and call this observation $Z_t$. Its spatial extent lies within $3w_r+O(h)$ of the sphere. With $P_t f=\mathbb E[f\mid S,Z_t]$,
$$
             \| f-P_t f\|_2^2\le C M^2(|t|+h).                    \tag{2}
$$
In particular the extra temporal part of the observation may have only a fixed number of lattice layers.

To check the rate first take the whole quotient band at $t$, denoting conditioning on it by $Q_t$. Write $Y=f(X_t)$ and $Y'=f(X_{t+(b+2)h})$. These evaluate the same bounded function of the row, invariant under flat central changes by the [twist argument](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#applying-the-exchange-to-the-physical-prediction). Equation (3) there, with the second row outside the exchanged links, gives
$$
             |\mathbb E[\overline{Y-Q_tY}\,Y']|\le C M^2 h^2 .
$$
Choose the sparseness count in (M2) once for this power, then $b$ for the corresponding fixed radius. The probability estimate was for the entire spatial period and does not depend on the location of this narrow band as long as it avoids the selectors. Under the unselected law the two-row marginal depends only on the lag. The proof of (9) in the regular tube calculation first estimates that marginal, and the selected density is bounded at the present stage. Thus $\|Y-Y'\|_2^2\le C M^2 h$. Pairing $Y-Q_tY$ with $Y-Y'$ and with $Y'$ gives
$$
             \|Y-Q_tY\|_2^2\le C M\sqrt h\,\|Y-Q_tY\|_2+C M^2 h^2.
$$
This is $O(M^2h)$. The entire band is included in $S\vee Z_t$, and the squared difference from $f(X_0)$ to $Y$ is $O(M^2|t|)$ by the same time estimate. This proves (2).

Take $t_\pm=\pm t$ with $t$ nearest $w_r$. Then $Z_{t_-}$ and $Z_{t_+}$ are disjoint. Let $D_\pm=P_{t_\pm}f$. With complex covariance conjugate-linear in the first entry,
$$
 \boxed{\displaystyle
     \big\|\operatorname{Var}(f\mid S)
                -\operatorname{Cov}(D_-,D_+\mid S)\big\|_1
                         \le C M^2 w_r .}                         \tag{3}
$$
Indeed $e_\pm=f-D_\pm$ have zero conditional means given $S$. Conditional orthogonality gives
$$
   \operatorname{Cov}(D_-,D_+\mid S)
       =\operatorname{Var}(f\mid S)
          -\mathbb E[|e_-|^2+|e_+|^2-\bar e_- e_+\mid S] .
$$
Use (2). This also shows that the mean squared difference of the two additional predictions is $O(M^2 w_r)$.

For an arbitrary fixed physical vector first use a bounded restart approximation, then the selected limits, and only then remove the approximation. Conditional projections are contractions and products of two second-norm convergent sequences converge in first norm. Thus (3) tends to zero for every such vector, including $p\Omega$, with no rate claimed for that vector. Likewise the endpoint assertions of (1) and (2) extend for any number of redraws with $n w_r\to0$, since the endpoint marginals remain the original ones.

## What the spatial Markov property leaves

The observations in (3) are both reduced to the missing region. Their conditional covariance can be calculated with an actual Wilson integration. At fixed lifts of the two sides, the variable links in $|t|\le2w_r$ are those in the middle spatial region and the links joining the two types of data. The plaquette product gives the kernel between the two sections by integrating these variables with the fixed side values. More explicitly, cut at the two times $t_\pm$. At fixed full end rows the two arcs have independent interiors, with the original time-face half weights, and the two selector pieces lie on the longer arc. Conditioning on the raw sides restricts the internal links on each arc separately once the endpoints are fixed. The law of the end rows is proportional to the **product** of the two resulting transfer kernels in opposite orders. For a reading on windows about the sections keep their thin intervals as additional consecutive factors, integrating all intervening arcs. If only the quotient sides are observed, average this expression over the true conditional distribution of the side lifts. The normalisation must be retained in that average. These statements are just disintegration of the finite Wilson measure and remain valid with arbitrary endpoint observables before any limits.

In particular the conditional Markov factorisation does not set (3) to zero. It leaves a transfer between the two sections and a second connection through the rest of the period. Even the updates keeping just $S$ and **one** of these sections already change every fixed physical vector by a vanishing amount. Thus invariance under those updates cannot distinguish a central projection from a general vector. The estimates here isolate the covariance retained by the extra section. They do not bound the variance given $S$ alone.

## Removing the return and the hidden lifts for an entire path

In fact one can remove the second connection with a single error for the entire path. One can then remove the dependence on unobserved central lifts at all successive time cuts. The result concerns the joint distribution, including the actual side data. Fix $q>0$. There is a fixed integer $b=b(q)$ and a law of a chain of quotient links on the short interval $[-a,a]$, $a$ a lattice time just above $2w_r$, whose distance in total variation from the selected quotient path law is at most
$$
                        C a+C_q h^q.                              \tag{4}
$$
The chain predicts the next temporal links and next spatial row from just the last $2b+1$ spatial layers and their intervening temporal links. The transitions can depend on time. After observing $S$, the conditional path on the missing links still has the same memory bound, with kernels depending on the observed sides. The error in (4) for conditional laws is averaged over the true side law, with at most a factor two. This includes all microscopic times together even when $w_r/h$ grows rapidly.

### Cutting the periodic connection

Use the reflected [positive preparation](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state). Let $A(x,z)$ be the half integral from time $a$ to the opposite face $P/2$, including the upper selector, using the normalised transfer and half weights at its ends. The complementary arc of the short interval has kernel $K=AA^*$ with real nonnegative entries. Write $v(x)=\|A(x,\cdot)\|_2$. Replace $K(x,y)$ by $v(x)v(y)$ and normalise, giving a law $\rho$ on the short path. This keeps all internal plaquette weights. The extra unnormalised mass is nonnegative pointwise and its integral is bounded by
$$
\begin{aligned}
 0\le \langle v,T(2a)v\rangle-\operatorname{Tr}(A^*T(2a)A)
 &\le \operatorname{Tr}(A^*(1-T(2a))A)\le C a .                 \tag{5}
\end{aligned}
$$
Indeed $A=T(\ell)C_0$ for a fixed positive clearance $\ell$ at all late cutoffs. The kernel $C_0$ is bounded by the selector bound times the empty transfer for the remaining time. Its squared Hilbert–Schmidt norm is bounded by a constant times the heat trace at twice that remaining time. Use the [fixed-period heat trace bound](../../../FACTORIALITY_4D.md) and $\|(1-T(2a))T(2\ell)\|\le C_\ell a$. Also $\|v\|^2=\|A\|_{\rm HS}^2\le C$. The old normaliser is at least $d\,\operatorname{Tr}T(P)\ge d$ with the fixed positive lower selector bound. Thus the full raw short path changes in variation by $O(a)$. The endpoint weight $v$ is flat-twist invariant by extending the twist through the half integral and changing variables at the opposite face. The new law has independent past and future given a spatial row.

### A bound on restricted transfers

It would cost too much to use (5) separately at each microscopic cut. The following bound applies directly under $\rho$. For a specified set of $k$ distinct plaquettes in a time interval of positive lattice length $d_0$, let $U_E$ be the normalised transfer across the interval with the indicator that all are marked. Then
$$
                        \|U_E\|\le \exp(-c\beta k),                \tag{6}
$$
with $\beta=g_0(K)^{-2}$. For the proof take $\operatorname{Tr}((U_E U_E^*)^m)$. Dividing by $\operatorname{Tr}T(2md_0)$ gives the periodic probability for the repeated and reflected restrictions. At least $mk$ distinct plaquettes are required, allowing double counting on the time faces. The [counting argument for (M1)](../../../FIXED_VOLUME_FLUX.md#2-uniform-sparsity-at-the-microscopic-scale) works on this rectangular torus with the same constant. Indeed choose $m$ through multiples making the temporal cell count even. In each direction the mixed reflection bound uses that direction's own cell count. In the partition lower bound and the fully reflected event the two counts of sites are both replaced by the product of the four side lengths in lattice units. Thus the ratio is at most $\exp(-c_1\beta mk)$. At each fixed lattice the $2m$-th root of the empty trace tends to one by the transfer normalisation and finite heat trace. The corresponding root of the restricted trace tends to $\|U_E\|$. This proves (6) before any cutoff limit.

Inserting $U_E$ between the two propagated copies of $v$ now gives $\rho(E)\le C\exp(-c\beta k)$ by (5). In particular the union of crowded boxes in the whole interval has probability at most $C_q h^{q+1}$ by the bare coupling window, taking $k$ sufficiently large and then the fixed box size and $b$ as in the centre exchange. The constants may depend on the fixed period and selector parameters.

### Successive quotient transitions

At time $t$ with the full band inside the interval, let $Q$ be its quotient data from $t-bh$ to $t+bh$, $L$ all earlier quotient data and $J$ all later quotient data. Include the joining temporal links on their respective sides. Under $\rho$, conditional on $Q,X_t$, the two sides are independent. The conditional law $D(X_t,Q)$ of $J$ is invariant under flat spatial central changes of $X_t$. This follows by extending the change to the future, using invariance of $v$ and the fact that all the specified future data are quotient links.

Draw two copies conditionally independently given $Q$. Apply the [exchange (2)](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff) at $t$. It preserves the pair law since the changed links are strictly inside the band. It leaves the first $L$ fixed and exchanges the two probability kernels $D$ except on an event of probability at most $C_q h^{q+1}$ by (6). Consequently
$$
\mathbb E_\rho\|\mathcal L_\rho(J\mid L,Q)
                       -\mathcal L_\rho(J\mid Q)\|_{\rm TV}
                             \le C_q h^{q+1}.                     \tag{7}
$$
Indeed integrate any bounded table of $L,Q,J$ first against $D$ of the first copy, then replace this by $D$ of the second copy. Conditional independence of the copies gives the second law. This proof allows arbitrary outcome spaces of the links and pays no partition count.

Start with the true initial $2b+1$ layers under $\rho$. Use its one-step conditional probabilities given just the moving band $Q$ thereafter. In comparing full path laws, change the transitions starting at the last step and proceeding backwards. At each replacement the prefix still has its true law and later transitions contract variation. Thus (7) costs at most $C_q h^q$ in total. Together with (5) this proves (4).

Finally the finite-cutoff densities are strictly positive relative to product quotient Haar measure. Fixing the observed coordinates in the chain density leaves a product of factors of the same temporal ranges. Integrating the later factors gives a future likelihood depending only on the current retained window and the given sides, proving the conditional memory assertion. For two joint laws at distance $\epsilon$, replacing the second side marginal by the first while retaining the second conditional kernels costs at most $\epsilon$ by marginal contraction. Disintegration then gives the claimed $2\epsilon$ bound. In particular the two-copy experiment given the sides can use the new conditional paths at a total cost $O(a+h^q)$ in variation. All steps take place at fixed period and selector bounds before their ordered limits.

## Simultaneous recovery and coupling at a random time

Let $\lambda_x$ be the [selected packet law in (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law) for a fixed compact packet at positive clearance. It is invariant as a measure under flat twists of $x$, by extending the twist to the whole period and undoing it by site gauges on the packet box. Take $q\ge2$ above. There exist kernels $D_t$ on a single quotient window $Q_t$ such that, under the original selected law,
$$
  \mathbb E_\nu\max_{|t|\le w_r}
     \|\lambda_{X_0}-D_t(Q_t)\|_{\rm TV}^2 \le C w_r .             \tag{8}
$$
One can also use kernels on $(S,Z_t)$ constructed with the extra conditioning on $S$. The maximum is over all lattice times in the indicated range. A sum of (2) over those times would lose a factor of order $w_r/h$.

Here are the kernels and proof. Use the open law $\rho$ in (5), writing $Y=\lambda_{X_a}$. Work with either no extra conditioning or $S$ throughout, denoting the choice by $B$. Define
$$
   D_t=\mathbb E_\rho[Y\mid B,Q_t],\qquad
   M_t=\mathbb E_\rho[Y\mid B,Q_t,L_t],
$$
where $L_t$ is the earlier quotient data as in (7). The second conditioning fields increase with $t$. Conditional expectations of probability measures here are barycentres of kernels. At finite cutoff one can use densities relative to packet Haar measure, or the countable determining algebra for variation on the finite product space.

The exchange proof of (7) gives $\mathbb E_\rho\|M_t-D_t\|_{\rm TV}\le C_q h^{q+1}$. Indeed condition the two copies also on $B$. This adds only unchanged quotient data. At fixed $X_t$ the extra observations still separate into the two time halves. The future kernel for $Y$ is flat invariant even though $X_a$ itself is a raw row. Hence the squared maximum of these differences costs at most $C_q h^q$, using boundedness and summation.

At the first time $t_0$ of the maximum, draw two independent copies given $B,Q_{t_0}$. Put $U_i=\lambda_{X_{t_0}^{(i)}}$ and $Y_i=\lambda_{X_a^{(i)}}$. The time estimate (9) and (5) give $\mathbb E_\rho\|Y_i-U_i\|_{\rm TV}^2\le C a$. The exchange switches $U_1,U_2$ while keeping $Y_1$ fixed except for the small event of (6). Thus $\mathbb E\|Y_1-U_2\|_{\rm TV}^2\le C a$ as well. The triangle inequality and conditional Jensen give $\mathbb E_\rho\|Y-D_{t_0}\|_{\rm TV}^2\le C a$. For all subsequent times, $\|M_t-D_{t_0}\|_{\rm TV}$ is bounded by the scalar conditional expectation of $\|Y-D_{t_0}\|_{\rm TV}$ on the increasing fields. Doob's second-norm inequality controls its squared maximum by $4C a$. This proves the simultaneous bound with $Y$ under $\rho$. Use (5) just once for that bounded maximum and use (9) for the two original rows $X_a,X_0$ to obtain (8).

In particular take **any** coupling of two paths with the true conditional marginals given the same $S$. For $f=\lambda_{X_0}(F)$ and its counterpart $f'$ in the other path,
$$
 \mathbb E\!\left[|f-f'|^2\,{\bf1}_{\{\exists t:\ |t|\le w_r,\ Z_t=Z'_t\}}\right]
                         \le C M^2 w_r.                           \tag{9}
$$
At a meeting the two kernels agree. Apply (8) separately to each marginal. Neither a stopping-time restriction nor a count of possible meetings is needed. The same vanishing conclusion holds for any fixed physical vector by bounded restart approximation in the two marginals, without a rate. Equation (9) controls the contribution of meetings. Conditioning the initial states of two paths to be independent and preserving their subsequent marginals given those states is essential if one wants to use a meeting argument to estimate the original independent-pair variance. A coupling identical from the start gives no such estimate.
