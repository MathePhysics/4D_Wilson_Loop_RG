# Removing the cutoff subsequence from the finite-volume spectrum

23 December 2026 · [Proof plan](FIXED_VOLUME_GAP_PLAN.md) · [Fixed-volume gap](FIXED_VOLUME_GAP.md) · [Rectangular comparison](FIXED_VOLUME_RECTANGLES.md)

## Statement

Fix a compact connected simple group $G$, the coupling history of the [Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L80), and $R=2uL^{m_T}$. Let $h_K=uL^{-K}$ and use the positive gauge-invariant Wilson transfer $T_K$ on the spatial torus of side $R$. Order its nonzero eigenvalues with multiplicity. Use infinity for missing energies. Write

$$
 B_K=\frac{T_K^{R/(2h_K)}}{\sqrt{Z_K(R,R,R,R)}},\qquad
 b_{i,K}=s_i(B_K),\qquad
 E_{i,K}=-\frac{2}{R}\log\frac{b_{i,K}}{b_{0,K}}\quad(i=0,1,\ldots).
$$

**Claim.** With the estimates of the Paper, Core and Supplement and the rectangular extension proved in the [companion note](FIXED_VOLUME_RECTANGLES.md), the ordered sequences $(b_{i,K})_i$ converge in $\ell^1$ along the full cutoff sequence. The $E_{i,K}$ converge in $[0,\infty]$ for every fixed $i$. All transfer limits have the same spectrum with multiplicities and hence the same positive gap above the ground space.

This is independence of the spectrum in vacuum units. It does not specify a basis in a degenerate eigenspace, prove a simple vacuum, or identify every possible limit of the marked operators. The new input to check against the manuscripts is the transfer of the **unmarked** two-run argument to a fixed rectangle. The Paper states its convergence theorem for cubes.

## 1. A countable set of short periods

For $b=1,2,\ldots$ put $D=R/L^b$, $p=1-2/L^b$, and set

$$
 C=(R,R,R,R),\qquad Y=(pR,R,R,R),\qquad C_D=(D,D,D,D).
$$

All periods are physical. Both $C$ and $Y$ cover $C_D$ by odd integral repeats in every coordinate. Their degrees are $d_C=L^{4b}$ and $d_Y=(L^b-2)L^{3b}=p d_C$. No claim of uniformity in $b$ is needed. At late cutoffs $pR/h_K$ is integral. Functional calculus gives

$$
 A_K(p)=\operatorname{Tr}(B_K^*B_K)^p
       =\frac{Z_K(Y)}{Z_K(C)^p}.
 \tag{1}
$$

The task is to prove that the logarithm of this ratio is Cauchy. Giving each shape an arbitrary normalisation would destroy (1).

## 2. Stop at an auxiliary level

Fix $b$ first. Use the [stopping rule](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L909) with a sufficiently large auxiliary integer $q$, $N=K-j_q$ and $a_i=uL^{i-K}$. The last mesh is $a_N=uL^{-j_q}$. Take precisely the same tuned history on each shape. The level $q$ introduces no change in the unmarked Wilson integral. It selects where to stop an exact integration. In particular it can be changed **after** a limit superior in $K$.

Denote by $-E_{K,q}(X)$ the constant in the exponent of the trivial term at the stop on shape $X$. Define

$$
 \widehat Z_{K,q}(X)=e^{E_{K,q}(X)} Z_K(X).
$$

Two estimates have different quantifiers.

1. For each fixed $b,q$ as above and $X=C,Y$ the sequence $\log\widehat Z_{K,q}(X)$ is Cauchy in $K$.
2. With $b$ fixed,
   $$
     \lim_{q\to\infty}\ \limsup_{K\to\infty}
       |E_{K,q}(Y)-p E_{K,q}(C)|=0 .
     \tag{2}
   $$

For the first estimate use the [unmarked mass comparison](FIXED_VOLUME_RECTANGLES.md#the-two-cutoff-comparison). For all sufficiently late $K$ it gives

$$
 \left|\widehat Z_{K+1,q}(X)-\widehat Z_{K,q}(X)\right|
 \le c_{K,q,X}\left(\widehat Z_{K+1,q}(X)+\widehat Z_{K,q}(X)\right),
 \qquad \sum_K c_{K,q,X}<\infty .
$$

The logarithmic difference is at most $2\operatorname{artanh}c_{K,q,X}\le4c_{K,q,X}$ once $c_{K,q,X}\le1/2$. Constants may grow arbitrarily with $q$. We next prove (2).

## 3. Restoring the trivial-label constants

Use [Core's local-density convention](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12847). Write $\widetilde E=E+S$, where $S$ is the sum at the identity of the two regular families and of the uncollected $\mathbf R$ terms. The trivial history has full domains. The [constant of a step](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22558) adds to $\widetilde E$ a sum of local counts with common coefficients. The [operation on the trivial history](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22907) has no second-class contribution. With product Haar probability and initial constant zero,

$$
 \widetilde E_{K,q}(X)=d_X\widetilde E_{K,q}(C_D)
 \quad(X=C,Y).
 \tag{3}
$$

This is the counting argument of [the vacuum-constant calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3488). That calculation bounds the whole uncollected part by its total size. Here the stopped volume is of order $a_N^{-4}$ and that bound does not tend to zero. We need cancellation for this family too.

Put $n_i=D/a_i$, and let $M$ be the block parameter of the Paper. Call a domain short if it has a lift inside a cube of side less than $D/64$. All other domains have Core size $d_i\ge c n_i/M$. Indeed a connected tree of adjacent cubes with $k$ vertices can be lifted starting from a chosen root, with extent at most $2k M a_i$. If $k M a_i<D/256$, even the remaining adjacencies agree since no walk going out and back along the tree and one more edge can wind. Apply [the bound on the number of cubes](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L610). The [additional determining radius](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3202) fits the margin for large $q$ since $M R_i/n_i$ is uniformly $O(L^{b-m_T-q})$ up to a constant depending on $L$. Include the three extra grid layers when required. The smallness is uniform over $K$ and $i\le N$.

For the first and collected regular families the short summands, including their base points, occur exactly $d_X$ times on $X$ for each summand on $C_D$. This uses [agreement on the lifted data](FIXED_VOLUME_RECTANGLES.md#local-terms-and-coverings). For the uncollected terms there is an additional test. By [the definition of collection](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12778), on a full history a term born at $i$ remains uncollected at $N$ precisely when

$$
                         i+D_i>N .
$$

If collection is due, the contracted domain is in the full interior. If collection is not due, one reads the original term on its domain with width zero or three. The depth $D_i$ depends only on the shared parameters. In particular the test does not compare the diameters of the two tori. The short operation terms therefore cancel with exactly the same multiplicity, including the unrooted terms. For the latter one can split each value equally among the grid cubes in its domain before counting lifts. This avoids choosing a distinguished origin on a periodic domain.

For all three families the absolute value at identity per domain and base point is at most $C e^{-\kappa d_i}$ by [the regular and operation bounds](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L745). Polynomial root counts are absorbed by the reserved exponential in [Core's counting lemma](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L610). A short domain projects injectively onto the base and has one lift through each lift of a chosen point. Thus

$$
\begin{aligned}
 |S_{K,q}(X)-d_X S_{K,q}(C_D)|
 &\le C d_X\sum_{i=1}^N n_i^4 e^{-c n_i/M}\\
 &\le C' d_X n_N^4 e^{-c' n_N/M}.
\end{aligned}
\tag{4}
$$

In the last step $n_i=L^{N-i}n_N$ and $n_N=2L^{m_T-b+j_q}$. The constants in the exponential bounds are fixed by the construction. The right side tends to zero as $q\to\infty$ for fixed $b$, uniformly in late $K$. Subtract (3) on the two shapes and use $d_Y=p d_C$ to obtain (2).

## 4. Order of limits

Put $r_K=\log A_K(p)$ and $r_{K,q}=\log\widehat Z_{K,q}(Y)-p\log\widehat Z_{K,q}(C)$. For any fixed sufficiently large $q$,

$$
 \limsup_{K,K'\to\infty}|r_K-r_{K'}|
 \le 2\limsup_{K\to\infty}|E_{K,q}(Y)-pE_{K,q}(C)|.
$$

The term $|r_{K,q}-r_{K',q}|$ has disappeared by the first estimate. Now send $q\to\infty$. This proves full-sequence convergence of (1) for every chosen $p$. There is no diagonal choice of stopping level in the successive-cutoff bound.

## 5. Ordered spectrum and gap

The [fixed-volume trace bounds](FIXED_VOLUME_GAP.md#1-only-a-pressure-difference-is-needed) imply, for any $\eta>0$ and all sufficiently late $K$,

$$
 \sum_i b_{i,K}^{\eta}
      =\frac{F_K(\eta R/2)}{F_K(R)^{\eta/2}}\le C_R(\eta R/2).
$$

Only $0<\eta\le1$ is needed. Taking $\eta=1/2$ bounds $b_{i,K}$ by $C/(1+i)^2$. Hence the ordered lists are relatively compact in $\ell^1$, with $\sum b_i^2=1$ in each limit. For any two limits $(b_i)_i,(b'_i)_i$ the functions

$$
                 \sum_i b_i^{2z},\qquad \sum_i (b'_i)^{2z}
$$

omit zero entries and are holomorphic on $\Re z>1/2$ by local normal convergence. By (1) they agree at $1-2/L^b$ for every positive integer $b$. The accumulation point $1$ is **inside** the domain. The identity theorem gives equality on the whole half-plane. At $z=1+it$ these are the Fourier transforms of the probability measures

$$
                \sum_{i:b_i>0} b_i^2\,\delta_{-\log b_i^2}.
$$

Fourier uniqueness gives equality of the measures. The mass at $x$ multiplied by $e^x$ is the multiplicity of $e^{-x/2}$. Thus the ordered lists agree. Relative compactness with one cluster point proves convergence along the full sequence.

The first limiting singular value is positive. Ratios give convergence of each energy, including divergence to infinity when the corresponding singular value tends to zero. Write $g=\#\{i:b_i=b_0\}$. By [the square excitation estimate](FIXED_VOLUME_GAP.md#5-excitations-created-by-spatial-wilson-squares), $b_g>0$. Consequently

$$
 E_{g-1,K}\longrightarrow0,\qquad
 E_{g,K}\longrightarrow m_R=\frac2R\log\frac{b_0}{b_g}>0 .
$$

In particular the bound $E_{g,K}\ge m_R/2$ holds for all sufficiently late cutoffs. If $g>1$, this is a statement about the first level above the collapsing cluster. It does not bound $E_{1,K}$ away from zero. No estimate uniform in $R$ is asserted.
