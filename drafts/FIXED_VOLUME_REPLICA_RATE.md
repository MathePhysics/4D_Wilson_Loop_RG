# A power-law test for collapse of the first gap

[Short-period estimate](FIXED_VOLUME_GAP_STABILITY.md) · [Rectangular argument](FIXED_VOLUME_RECTANGLES.md)

This is a separate route. The transfer and spatial section are fixed. Its unmarked moments are powers of the half-period density matrix. Their path-integral realisation **does** use repeated time periods. The short-period test (S6) does not require a comparison of repeated-period integrals.

## 1. What to prove uniformly

Let $A_K(z)=\operatorname{Tr}\rho_K^z$ as in the stability note. For integer $l$ this is the ratio of the unmarked mass on $(lR,R,R,R)$ to the $l$-th power of the mass on the original cube. Use odd $l$ to stay on odd covers. At the baseline $\kappa_0=13$ the estimate to check is

$$
 |\log A_{K+1}(l)-\log A_K(l)|
          \le C_R l K^{-19/8},\qquad
          1\le l\le c_R K^{19/20}.
 \tag{P1}
$$

It is stronger than summability at fixed shape. Section 3 below examines the additional uniformity. First assume (P1). Then

$$
       |\log A_J(l)-\log A_K(l)|\le C'_R l K^{-11/8},
                 \qquad J\ge K
 \tag{P2}
$$

in the same range. The summation keeps $l$ fixed at the value selected using the first cutoff.

## 2. Consequences for the first level

For positive odd $r$ with $3r\le c_R K^{19/20}$ use

$$
 V_{r,K}=\left(\frac{A_K(r)^3}{A_K(3r)}\right)^{1/2}.
$$

With $y_i=e^{-rRE_{i,K}}$ the unknown normalisation cancels. Writing $W_{r,K}$ for the two-power test of the stability note,

$$
       \sum_i y_i\le V_{r,K}\le W_{r,K}.
$$

Indeed $\sum y_i^3\le\sum y_i$ and $(\sum y_i^2)^2\le\sum y_i\,\sum y_i^3$. By (P2),

$$
   |\log V_{r,J}-\log V_{r,K}|\le 3 C'_R r K^{-11/8}.
$$

In particular $V_{r,K}\exp(3C'_R r K^{-11/8})<2$ implies the bound (S6) with that expression in place of $U_{r,K}$.

Suppose some limiting vacuum is multiple. By fixed odd moments all limits then have the same spectrum. Indeed the odd moments are the ordinary moments of the probability measure $\sum_i p_i\delta_{p_i^2}$ on $[0,1]$, which they determine by polynomial approximation. Its mass at $x>0$ divided by $\sqrt x$ is the multiplicity. The uniform trace tail ensures no weight disappears. Let $g\ge2$ be the limiting ground multiplicity and fix $m>0$ with $E_{g,K}\ge m$ eventually. Now $V_{r,\infty}\ge g$, so

$$
 g e^{-3C'_R r K^{-11/8}}
 \le W_{r,K}
 \le g-\frac{g-1}{g}(1-e^{-rR\Delta_K})^2
          + C_M e^{-(r-1)Rm}
$$

by the cluster calculation preceding (S10). Choose the largest admissible odd $r$, of order $K^{19/20}$. The right-side loss $rK^{-11/8}$ tends to zero, so $rR\Delta_K=o(1)$ and $1-e^{-rR\Delta_K}\ge rR\Delta_K/2$ eventually. Thus

$$
  g\ge2 \quad\Longrightarrow\quad
          R\Delta_K=O(K^{-93/80}),
         \qquad \frac{93}{80}=\frac12\left(\frac{11}{8}+\frac{19}{20}\right).
 \tag{P3}
$$

Under (P1) it would suffice to prove $\limsup_K K^{93/80}R\Delta_K=\infty$. Even a lower bound $R\Delta_K\ge c/K$ along a subsequence would suffice. The elementary bound (S9) does not meet this threshold. Here $K$ is the number of refinement levels, so $1/K$ is of order $1/\log(R/h_K)$.

## 3. Tracking the volume in the comparison

The following derivation of (P1) uses the [rectangular extension](FIXED_VOLUME_RECTANGLES.md) with its local and per-position constants uniform in the long direction. The fixed-shape conclusion with an unspecified $C_{X,q}$ is insufficient. In particular the constants in bounds **after** history summation need not be uniform. Keep $q$ fixed with base cube $D=R$. The following accounts for where the distinction matters.

**Shape constants.** In units of each common scale the shortest period and all radii are those of the base cube. The number of terminal sites is $V=lV_1$, with $V_1$ fixed. The local sums by incidence, balls on the cover and geometric-series bounds have no factor $l$. In the covering comparison of the polarisation, the count of lifted roots cancels the covering degree and the sum of the moment tails is bounded by the sum on the infinite cover. Thus the proposed uniform inputs are the local recursion and [the stopped density](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5535) with $C(V+P)$ and a common $C$, and the per-position shell bounds before summing over histories. The flat-constant estimate of Section 2 of the stability note is linear in $l$ by counting roots, with $n_i=R/a_i$ independent of $l$.

**Moment of the history volume.** In one run let $\nu$ be the actual distribution on the terminal labels after division by the reduced mass. Put $P=0$ on the trivial term and use the [large-field bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3714) with component weights $\exp(b P(X))$ at a small fixed allowed $b>0$. It gives

$$
  \mathbb E_\nu e^{bP}
       \le 1+e^{2C_K}(e^{s_{\rm LF}}-1)
       \le e^{C V},
     \qquad \mathbb E_\nu P\le CV/b.
$$

The first inequality uses positivity and $Z_{\ell_0}\le\widehat Z$. Both $C_K$ and $s_{\rm LF}$ are at most $C V$ at the fixed stop. The last step is Jensen's inequality. Hence integrating the [common part](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4199) costs at most

$$
 C V \left(e^{-cH}+H^{2-a_*}+(1+H)w_K\right)
$$

relative to the sum of the two masses. For old and unmatched labels the probability bound $e^{C V-cH}$ suffices since one component then has $P(X)\ge c'H$ by [the birth count](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4131).

**Excess of tests.** Multiplying the final excess estimate by $e^{CV}$ would lose the power of $K$ in front of $w_K$. Separate the change of gauge densities *before* the volume estimate in [the Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4964). On side A the excess of one untreated factor $F_A=1-P_A$ is bounded pointwise by

$$
                    C D F_A+E_0,\qquad
       D=C\sum_j m_j\varepsilon_j^2|\delta_j|.
$$

Here $E_0$ denotes the nonnegative geometric remainder of that paragraph. For $D$ bounded below the first term alone suffices after increasing $C$. For small $D$ the inequality follows by using the zero integral of the difference of the normalised gauge densities against the constant one. Its positive contribution is bounded against the complementary failure probability, giving $C D F_A$. The same holds on side B.

For nonnegative test factors use

$$
    (\prod_i F_{A,i}-\prod_i F_{B,i})_+
     \le\sum_i(F_{A,i}-F_{B,i})_+\prod_{j\ne i} F_{A,j}.
$$

This follows by first replacing each B factor by its minimum with A. The $D$ contribution thus retains the entire A test product, including when some factor is zero. In the retained range the [coupling estimate](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5565) gives $\varepsilon_j^2|\delta_j|\le C w_K$. The [number of vertices per treatment](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5471) is bounded by a fixed power of $1+\log(K+2)$, and the number of surviving treatment positions is bounded by $C(1+N_{\max})(V+P)$ as in [the young-pair count](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4210). This costs at most $C V(1+\log K)^C w_K$ by the preceding first moment. Only factors in the actual test product use this estimate. Changes already incorporated in the action exponent enter the stopped-density comparison.

The remaining $E_0$ is precisely the factor for which [the shell estimate](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4977) has a positive power of the geometric error. Use the [propagation through the surviving measures](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5465) with this term only. Young geometric errors are exponentially small in $K$ up to subexponential factors. Even the loss $\exp(-cK/\log^2(K+2)+O(H\log K\log\log K))$ from [the comparison at a step](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5334) is $O(e^{-c'H})$ here. The terminal soft shell has a geometric factor $L^{-\kappa_{\rm h}N}$. For these terms one can afford the absolute history sum with a marked position and bound the result by $e^{CV-cH}$.

Taking $c_R$ sufficiently small makes $CV\le cH/2$ in the required range. The remaining polynomial terms in the relative comparison are bounded by $C_R l K^{-19/8}$, which tends uniformly to zero. Convert to log differences, restore the constants and subtract $l$ times the original cube comparison. This gives (P1) **under the uniform local hypotheses above**.

The main point needing verification to promote this to an estimate for the manuscript is uniformity of the rectangular two-run bounds, including the per-treatment comparisons with the original positive test product retained. No conclusion about a growing number of copies follows merely by inserting $l=l(K)$ into the fixed-shape theorem. Even under (P1) a lower bound contradicting (P3) remains to be proved.
