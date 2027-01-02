# The actual signed displacements on the limiting Gaussian RG map

We calculate the [short-gap alternatives](OPE_SIGNED_PERIODS.md) in Wick coordinates on the flat equation quotient of P. For this part of the RG one can keep the cancellations in the displacement index through **every subsequent grid**. The result includes all contractions joining the two labels. It gives a bound with the distance dependence needed in [the interacting estimate (14)](OPE_RG_SIGNED_PAIR.md#5-the-remaining-estimate-on-the-interacting-trajectory). Section 5 specifies which comparison with that estimate is missing.

## 1. Statement

Take two fixed normal-ordered polynomial labels in the continuum Maxwell curvatures and their derivatives. Keep the colour tensors and all ordinary total derivatives. Use the leading quadratic reference and the quotient of [the flat dilation calculation](OPE_FLAT_DILATION.md#1-objects-and-conclusion). We measure each homogeneous term of ordinary degree $r$ in the ordered curl coefficient quotient $X_{r,\kappa}$, with $X_{0,\kappa}$ the scalars. Add these norms over the finitely many degrees present. Gauge invariant contractions and symmetrisation are performed after the ordered calculation.

Use $\varphi,l,n,h,\Delta,P_n,p_{n,j}$ of [the period note, equation (1)](OPE_SIGNED_PERIODS.md#1-a-vertical-strip-estimate-from-the-original-transfer-kernels). Thus $h=1/(ln^2)$, $\Delta=2\sqrt h$, $t_j=2/n+jh$, and $P_n(u)=\sum_j p_{n,j}u^j$. Write $s$ for the physical mesh, measured in units of $u=1$. At mesh $s$ read the two labels at $0,t_j e_0$ in the linear RG as follows. Take their cross contractions in the full Gaussian covariance, leave the remaining legs in Wick coordinates and evaluate those legs on the Maxwell interpolant of a dual array in mesh units. Denote the resulting signed sum of readings by $H^{\rm G}_{n,s}$. We justify this prescription from the quadratic step below.

Let $P_{\leq D}$ be the homogeneous **weight** projection of [the flat quotient](OPE_FLAT_DILATION.md#5-the-weight-projections) including the constant. For each fixed lower mesh ratio $b>0$ there are constants $C_b,C,p_0$ such that for $b/n\leq s\leq1$,
$$
 \begin{aligned}
 \|H^{\rm G}_{n,s}\|&\leq C_b s^{-p_0}\exp(C/\sqrt s)\;,\\
 \|(1-P_{\leq D})H^{\rm G}_{n,s}\|
         &\leq C_b\,2^{-D} s^{-p_0}\exp(C/\sqrt s)\; .
 \end{aligned}
 \tag{1}
$$
The same bounds hold for the sum of the norms of the individual retained or omitted homogeneous terms with the indicated choice of tail. One finite linear combination of ordinary Wick labels realises the truncation on **all** the meshes, in physical units. Its coefficients depend on $n$ but have limits for each fixed $D$.

Consequently for any fixed $\sigma>0$, $p\geq0$ and geometric progression of ratio $M>1$ in this mesh interval,
$$
 \sum_s s^{-p}e^{-\sigma/s}
       \|(1-P_{\leq D})H^{\rm G}_{n,s}\|^2
                  \leq C_{b,p,\sigma}4^{-D}\; .
 \tag{2}
$$
Indeed absorb $2C/\sqrt s$ into $\sigma/(2s)$ plus a constant. The remaining series is uniformly summable, even if the first mesh is arbitrarily small. At a fixed last mesh the same geometric tail holds without a distance factor.

## 2. Deriving the reading from a blocking step

It is important to do the convolution with the full covariance on the **product**. In the flat joint quadratic of [P, lines 2985–3007](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2985), let $K$ be the common Hessian, $Q$ the linear projection, $R_0$ the constrained stationary lift and $\tau_0$ the noise time. On transverse variables $S=(1-\tau_0 K)^{1/2}$. Eliminating the fine field at fixed $w=Q u$ leaves $\langle w,K w\rangle/2$. The remaining two terms satisfy
$$
 \frac12\langle w,K w\rangle+
       \frac{1}{2\tau_0}|v-Sw|^2
 =\frac12\langle v,K v\rangle+
       \frac{1}{2\tau_0}|w-Sv|^2\; .
$$
This follows by expanding both squares and using $S^2+\tau_0 K=1$. The conditional input is therefore $Bv+Z$, $B=R_0 S$, with centred conditional noise $Z$. Integrating the normalised noise first gives the original marginal, hence $\operatorname{Cov}Z+B\Sigma B^*=\Sigma$ on closed currents, with $\Sigma$ in the units of each grid. This calculation can be made on each nonzero Bloch fibre. Closed currents eliminate the gauge representatives. The zero frequency is a null set in the cover covariance.

For a polynomial $P$ let $\mathcal W_\Sigma P(v)=\mathbb E P(v+\xi)$ for $\xi$ of covariance $\Sigma$. With $\mathcal L_{\rm G}P(v)=\mathbb E P(Bv+Z)$, adding an independent $\xi$ at the output now gives
$$
                \mathcal W_\Sigma\mathcal L_{\rm G}P(v)
                             =(\mathcal W_\Sigma P)(Bv)\; .
 \tag{3}
$$
For two normally ordered factors $\mathcal W_\Sigma$ removes their individual Wick subtractions and leaves the cross contractions. Equivalently one may compute the mixed derivative of the logarithm with both labels present, then add the product of the two singles as in [the joining identity](OPE_RG_SIGNED_PAIR.md#3-joining-on-the-actual-quotient). Both procedures retain the conditional covariance between the two marks. Applying $\mathcal W_\Sigma$ to the two singles separately and multiplying would lose a term.

For unsmeared continuum labels first average each curvature derivative on a smooth small test about its own position. The covariance with a sampled lattice current is the one obtained by sampling the continuum potential, as can be checked by splitting momentum space into translates of the Brillouin zone in [P, lines 875–895](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L875). Equivalently start with the sampled finite-grid Gaussian and use finite differences on successively finer grids. Its full covariance is the average of the continuum kernel on the sampled loops by [P, line 1909](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1909). In the Wick calculation there are no same-label contractions left. Every remaining contraction thus has a smooth kernel at the limiting pair for fixed $n,j$. One can pass to the point derivatives there. No limit at coincident input positions is taken.

For the uncontracted legs recall how the stationary lift acts on the dual. If $K v=0$ then $Sv=v$ and $K R_0 v=Q^* K v=0$. The centred cube averages of translated faces concatenate, since the faces fill the coarse square and the offset cubes partition the coarse cube. Sampling uniqueness in [the dilation proof](OPE_FLAT_DILATION.md#3-the-lift-is-exactly-a-dilation) therefore gives the fine interpolant $M^{-2r}F(\mathbf x/M)$ from the coarse interpolant $F$ on $r$ curvature legs. Iterating this identity gives the continuum factor $s^{-2}$ per curvature and $s^{-1}$ per derivative when the physical insertion is read on a mesh $s$. The approximation by finer sampled legs just used converges in the functional norm here, since the interpolants and each fixed number of derivatives are uniformly bounded on compact subsets of their complex arguments for dual norm at most one. The choice of rounded digit disappears on composing these exact dilations and translations. This last conclusion is restricted to the equation quotient.

In particular a cross pairing pattern has a numerical coefficient times $t^{-m}$, where $m$ is the sum of the weights of all paired legs. For one covariance this follows by differentiating [P's curvature kernel](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1679)
$$
 D_{IJ}(te_0)=\frac{1}{\pi^2 t^4}(\Lambda^2 R_{e_0})_{IJ}\; .
$$
For spatial derivatives first differentiate $D_{IJ}(x)$ and only then put $x=te_0$. Signs and vanishing components are retained in the numerical coefficient. With no pairing take $m=0$. Let $w$ be the total weight of the unpaired legs before translating the second set. A fixed pattern therefore has the form
$$
       s^{-w} t^{-m}\, e^{t\mathsf D/s} U\; .
 \tag{4}
$$
Here $U$ evaluates the fixed unpaired derivatives at zero in mesh coordinates, with their tensor contraction, and $\mathsf D$ is the generator of translation of just the unpaired legs of the second field along $e_0$. This sign convention moves those arguments towards positive time. If there is no such leg take $\mathsf D=0$. The numerical coefficient of the pairing may be included in $U$.

For precision, in [the single-leg shift calculus](OPE_FLAT_DILATION.md#logarithms-of-the-individual-shifts) the generator on the dual in one argument is $\log T_0$ where $T_0$ translates that argument by one mesh unit. Its spectrum is localised near one before taking the logarithm by the curl equation and the exponential weight. Approximation by Laurent polynomials gives a bounded preadjoint. The slice argument holds the remaining coordinates fixed and uses the maximum distance in the weight. Thus $\mathsf D$ is bounded for these fixed finitely many legs, say $\|\mathsf D\|\leq C_0$. The vector $\mathsf D^k U$ reads derivatives of exactly weight $w+k$, since the interpolant of a homogeneous polynomial sample is the original homogeneous solution. It belongs to the corresponding homogeneous projection by [the preadjoint construction](OPE_FLAT_DILATION.md#5-the-weight-projections). This explains why an estimate for the actual function of $\mathsf D$ below gives an estimate in weight.

## 3. A scalar estimate that includes singular contractions

For an integer $m\geq0$ use the entire functions
$$
 f_n(z)=e^{-2z/n}P_n(e^{-hz})\;,\qquad
 K_{m,n}(z)=\sum_j p_{n,j}t_j^{-m}e^{t_j z}\; .
$$
For $m=0$ we have $K_{0,n}(z)=f_n(-z)$. For $m>0$ the elementary Laplace integral for $t_j^{-m}$ gives
$$
       K_{m,n}(z)=\frac{1}{(m-1)!}
                           \int_0^\infty E^{m-1} f_n(E-z)\,dE\; .
 \tag{5}
$$
This equality uses a finite signed sum. No interchange involving estimates on an infinite number of Wick contractions occurs.

For $W\geq1$ we claim, with constants independent of $W,n$,
$$
 \sup_{|z|\leq W}|K_{m,n}(z)|
       \leq C_m(1+W)^m\exp(C\sqrt W+C W/n)\; .
 \tag{6}
$$
We give the complex estimate because a bound only for the scalar heat multiplier on the positive axis does not justify applying it to $\mathsf D$.

First take $0\leq E\leq A W$ with a fixed sufficiently large $A$. Write $\xi=E-z$. If $h|\xi|$ is below a fixed small constant use
$$
 \theta(\xi)=2\arcsin\sqrt{1-e^{-h\xi}}\;,\qquad
       \mathsf T_{|k|}(2e^{-h\xi}-1)=\cos(k\theta(\xi))\; .
$$
Then $|\theta(\xi)|\leq C\sqrt{h|\xi|}$ and $|k|\Delta\leq R$. Thus each term costs at most $\exp(C\sqrt W)$ apart from $e^{2W/n}$. If $h|\xi|$ is larger, the Chebyshev recursion gives $\exp(C n(1+hW))$. Here $n\leq C\sqrt W$ and $nhW=W/(ln)$, so (6)'s exponential still suffices. The factor $\Delta\sum_k|\varphi(k\Delta)|$ is bounded uniformly. This proves (6) for $m=0$ and covers the integral up to $AW$ for positive $m$.

For $E>AW$ continue the phase from the positive real point $E$. Along the straight segment to $E-z$ use $\theta'(\xi)=h e^{-h\xi/2}/\sqrt{1-e^{-h\xi}}$. For $hE\leq1$ its modulus is bounded by $C\sqrt{h/E}$, since $|1-e^{-h\xi}|\geq1-e^{-h\operatorname{Re}\xi}$. For $hE\geq1$ use $Ch e^{-hE/4}$. It follows that
$$
 \frac{|\theta(E-z)-\theta(E)|}{\Delta}
                              \leq C W/\sqrt E\leq C\sqrt W\; .
$$
For $hE\leq1$ the error relative to the real phase is $O(W/E)$. For $hE\geq1$ the unscaled error is at most $C(W/E)hE e^{-hE/4}$. Thus by fixing $A$ sufficiently large the real part of the phase remains a distance at least $c\min(\sqrt{hE},1)$ from $2\pi\mathbb Z$, and the translates by $2\pi k$, $k\ne0$, are a distance at least $c |k|$ from zero.

Use $\widehat\varphi(\omega)=\int e^{i\omega t}\varphi(t)\,dt$. The Fourier periodisation identity reads
$$
 P_n(e^{-h\xi})=\sum_{k\in\mathbb Z}
                   \widehat\varphi\big((\theta(\xi)+2\pi k)/\Delta\big)\; .
$$
For real phases it follows by Fourier inversion and evenness. Normal convergence on compact complex strips follows by any fixed number of integrations by parts. In fact $|\widehat\varphi(\omega)|\leq C_N e^{R|\operatorname{Im}\omega|}(1+|\omega|)^{-N}$. Hence for $E>AW$ and any $N>1$,
$$
       |f_n(E-z)|\leq C_N e^{C\sqrt W}
                  e^{-E/n}(1+\min(\sqrt E,n))^{-N}\; .
 \tag{7}
$$
The integral against $E^{m-1}$ is uniformly bounded after removing the first exponential. Below $n^2$ choose $N>2m+2$. Above $n^2$ use $e^{-E/n}$ and the change of variables $E=nu$. This proves (6). The argument uses oscillation in $k$ on the high positive energy tail. The individual coefficients $p_{n,j}$ never enter the majorant.

At fixed $W$, $f_n(\xi)\to h_\varphi(\xi)=\int\cos(t\sqrt\xi)\varphi(t)\,dt$ locally uniformly by the Riemann sums. The tail in (7) has a common integrable majorant after multiplication by any fixed power of $E$, increasing $N$ as needed. For example on $E>n^2$ use $e^{-E/n}\leq e^{-\sqrt E}$. Thus $K_{m,n}$ has an entire limit $K_m$, given by (5) with $h_\varphi$ or by $h_\varphi(-z)$ for $m=0$. All its fixed coefficients are limits of the corresponding coefficients of $K_{m,n}$.

## 4. Summation in weight

The signed sum of (4) is exactly $s^{-w} K_{m,n}(\mathsf D/s)U$. Take $W=2(1+C_0)/s$ in (6). If $k_{m,n,r}=[z^r]K_{m,n}(z)$, then for $s\geq b/n$
$$
 \left\|s^{-w-r}k_{m,n,r}\mathsf D^r U\right\|
       \leq C_b \|U\|\,s^{-w-m}e^{C/\sqrt s} 2^{-r}\; .
 \tag{8}
$$
The factor $e^{C W/n}$ is bounded by a constant depending on $b$. Summing over $w+r>D$ costs at most a fixed multiple of $2^w2^{-D}$. The number of pairing patterns, $w$ and $m$ are fixed by the input labels. In particular one may take $p_0$ to be their total weight for homogeneous inputs. This gives (1) and (2). The physical coefficient of the descendant obtained by differentiating the second set of unpaired legs $r$ times is $k_{m,n,r}$ times the fixed pairing tensor. The factor $s^{-w-r}$ is precisely the change to mesh units. Thus the same finite choice of physical coefficients works at each step. The derivatives include the multinomial terms when several unpaired legs move together. $\square$

As a check, use the two Wick squares of the same curvature component $I$. With $d_G$ colours and $D_{II}(te_0)=c_I t^{-4}$, there are three sectors. Up to the unpaired tensors and mesh units they use the following coefficients.

| Number of cross pairs | Coefficient function | Unpaired weight before translation |
|---|---|---|
| Zero | $K_{0,n}(z)$ | $8$ |
| One | $4c_I K_{4,n}(z)$ | $4$ |
| Two | $2d_G c_I^2 K_{8,n}(0)$ | $0$ |

The first two sectors translate two and one remaining legs of the second square, respectively. The scalar has no translation generator. The single and double contraction terms would both be absent if one propagated the two already Wick-rewritten singles by multiplication alone.

## 5. Why this estimate does not yet pass through the nonlinear step

[The comparison at fixed weight](OPE_RG_CHANGING_UNITS.md) controls the step error relative to the incoming scaled jets and the full ladder norm. [Exterior testing](OPE_RG_EXTERIOR_TEST.md) measures the signed sum in a different norm. Below we explain the distinction.

There are two separate facts behind (8). Equation (3) combines **all** internal contractions before taking the quotient. The sampled equation then identifies every displaced unpaired leg with the exponential of the same bounded generator. Thus the signed sum stays intact both for the scalar contractions and for the external legs.

The [nonlinear step at the true background](OPE_RG_DISPLACEMENT.md#5-the-leading-operators-and-their-signs) instead has $C=H(V)^{-1}$ and a drift involving the third derivative of the action. Even the change of a covariance now has a term $-C(\partial H)C$. There is no use of (3) for this field-dependent covariance. Further, the ordinary deterministic reading evaluates the actual input at the nonlinear saddle, including support and gate choices from every displaced history. Translation of an on-shell curl is only its flat linear diagonal. The quotient norm in (1) does not bound the norm of the remaining analytic records.

More concretely, at a step where a choice of representatives has been made, let $F^{\rm G}$ be any lift of the computed Gaussian column and $F$ the actual incoming column. The new linear error decomposes as
$$
 \mathcal T F-F_{\rm next}^{\rm G}
    =\mathcal T(F-F^{\rm G})
       +\big(\mathcal D F^{\rm G}-F_{\rm next}^{\rm G}\big)
       +g^2\mathcal L F^{\rm G}+\mathcal E F^{\rm G}\; .
$$
This is an identity in common representatives. The second term can include the change of Wick coordinates and equation representatives. There is no bound for it from agreement of the flat readings alone. Also the $O(g^4)$ estimate on the last term uses the norm of the lift. If that cost or the discrepancy in the first term were estimated with $\sum_j|p_{n,j}|$, (2) would no longer follow. The open problem is to obtain the signed estimate for the actual columns, or exploit cancellations in the final paired expression, with the terminal denominator retained. The argument above settles the signed displacement sum for the limiting Gaussian quotient only.
