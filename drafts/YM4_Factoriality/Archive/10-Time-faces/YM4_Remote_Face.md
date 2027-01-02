# One time face for the periodic Wilson predictions

The observation on the remote face can be discarded entirely in the [two-face construction](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1978). For each bounded reading in a fixed positive-time window,
$$
 \big\|\mathbb E(F\mid X_0,X_m)-\mathbb E(F\mid X_0)\big\|_2
                             \longrightarrow 0.                  \tag{1}
$$
This holds even for cutoff-dependent readings with a common support and supremum bound. It passes to the actual divided Wilson columns through the restart estimates. In particular in [(BT)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L2053) one has
$$
              C_a=C=1,\qquad B_t^1=0,\qquad A^1_{t,a}=1-T(2t)     \tag{2}
$$
for all fixed $a,t\ge0$. The superscript $1$ uses the entire periodic face before the limits. The proof allows conditioning on the near face. The estimate for an independent operator on the remote face in (U) alone would not allow that.

The argument uses the positive Wilson transfer and diagonal reflections of [the volume construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3665) for its compact connected simple matrix groups. All entropy comparisons are at the cutoff.

Two uses of the one-face representation are the [identification of the averaged adjoint square on the row](../../Working/YM4_Sharp_Row.md) and the [spatial estimate for finite-energy joint readings](../07-Grids-and-energy/YM4_Euclidean_Planes.md#products-and-arbitrary-linear-combinations-around-a-sphere).

## Two independent histories from a single time face

First work without selectors. Write $S=Nh$ for the common physical period, with $N=2m$ and mesh $h$. Divide the one-step transfer $K$ by its largest eigenvalue and write $Z_i=\operatorname{Tr}K^i$ with this normalisation. This leaves all probabilities unchanged. Write $\mu$ for the periodic Wilson law. The density of one time face relative to product Haar is $p(x)=K^N(x,x)/Z_N$.

Choose $n$ steps with $nh$ a fixed physical length large enough for the windows used below. Sample $x$ with law $p$. Conditional on $X_0=x$, draw **two independent copies of the first $n$ steps of the periodic process**, and reflect one to negative time. Call the resulting probability on $[-nh,nh]$ $Q$. Each half has the ordinary periodic marginal. In particular for a bounded positive-time reading,
$$
              \mathbb E_Q[(\Theta F)F]
                =\|\mathbb E_\mu(F\mid X_0)\|_2^2 .               \tag{3}
$$
We prove that $Q$ and $\mu$ approach each other in total variation on every fixed bounded space-time window strictly inside this interval with sufficient room for a translation into the positive half. One may enlarge the interval freely by consistency. Limits are cutoff first and period second.

### A reference measure with two free ends

Use the ordinary transfer product on the $2n$ steps, with boundary amplitudes $\sqrt{p(y)}$ and $\sqrt{p(z)}$ at the two outer ends $y,z$. Write $P$ for this finite positive measure. Its mass is $\langle\sqrt p,K^{2n}\sqrt p\rangle\le1$. The density ratio is
$$
     \frac{dQ}{dP}
       =\frac{K^{N-n}(x,y)K^{N-n}(x,z)}
              {Z_N^2 p(x)\sqrt{p(y)p(z)}} .
$$
Indeed each independent history carries a closing kernel divided by $K^N(x,x)$. This calculation uses the exact periodic Wilson kernel, including the usual half plaquette weights at both ends. The two histories share just the spatial links $x$.

Put $b=\int p\log p$ and $\ell(i)=\mathbb E_\mu\log K^i(X_0,X_i)$. All three end and middle slices have density $p$. By spectral Cauchy for the positive transfer and Jensen for the probability density $K^i(x,x)/Z_i$,
$$
                  \ell(i)\le\int p(x)\log K^i(x,x)\,dx
                              \le b+\log Z_i .
$$
Thus the entropy satisfies
$$
 0\le\mathcal H(Q\mid P)
    =2\big(\ell(N-n)-b-\log Z_N\big)
    \le 2(\log Z_{N-n}-\log Z_N)
    \le C(n/N) S^3 .                                             \tag{4}
$$
The last bound holds for $n\le N/4$ by convexity of $\log Z_i$ and the [pressure bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2386) $0\le\log Z_i\le C S^3$ for $i\ge N/2$. Use the secant from $N/2$ to $N-n$. There is no ground-energy term or entropy of an individual slice left in the bound. Relative entropy here means the integral of $\log(dQ/dP)$ against $Q$. The usual variational estimate holds also for this subprobability by normalising it.

### Spatial arrays

Take any real bounded reading $D$ in a fixed space-time cell of side $b_0$ with clearance. It can depend on cutoff and period with one bound $L_0$ on its absolute value. Choose the compatible cell so $p_0=S/b_0$ is an even integer, and take $nh$ large enough for the entire time cell. Write $\mathcal N(D)$ for the $p_0^4$-th root of the ordinary reflected chessboard integral on the **original** cube with one copy per cell, using this placement. In particular $\mathcal N(1)=1$. Let $D_i$ be the $M=(p_0/2)^3$ translates on the even spatial subgrid in that same time interval. For $\lambda>0$,
$$
     \int \exp(\lambda\textstyle\sum_i D_i)\,dP
            \le Z_N^{1/p_0}\mathcal N(e^{\lambda D})^M.           \tag{5}
$$
In fact write $J$ for the interval kernel with this exponential insertion over the single time cell, using the same transfer normalisation. The two boundary vectors have norm one and the empty powers are contractions. The left side is bounded by $\|J\|\le\|J\|_{p_0}$ in Schatten norms. The $p_0$-th power of the last norm is the integral on the original cube with $p_0$ alternating time copies. The chessboard inequality in the remaining directions bounds it by $Z_N\mathcal N(e^{\lambda D})^{Mp_0}$. This proves (5).

The mixed chessboard inequality gives the triangle inequality for the root by expansion in all cells. In particular
$$
   \mathcal N(e^{\lambda D})\le
      1+\lambda\mathcal N(D)+\tfrac12\lambda^2 L_0^2 e^{\lambda L_0}.
$$
Use (5) in the variational entropy inequality and use spatial translation invariance of $Q$. Dividing by $\lambda M$ and using both signs of $D$ gives
$$
 |\mathbb E_Q D|\le \mathcal N(D)
      +\tfrac12\lambda L_0^2 e^{\lambda L_0}
      +\frac{\mathcal H(Q\mid P)+p_0^{-1}\log Z_N}{\lambda M}.    \tag{6}
$$
With the cell and $nh$ fixed, the numerator of the last fraction is $O(S^2)$ by (4) and the pressure bound. The denominator has order $S^3$ for fixed $\lambda$. First take the two ordered limits and then send $\lambda$ to zero. For $\mu$ the direct chessboard inequality gives $|\mathbb E_\mu D|\le\mathcal N(D)$.

### Continuation through the near face

For completeness we specify the regularity needed when $D$ is made from a bounded, cutoff-dependent reading $B$. Use the original dense mesh of displacements and translate the **same** reading. On any fixed bounded time window choose $b_0=Lb$ as in the [array estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3730), with $L$ the lattice ratio. Translate the cell origin to give the prescribed placement near the corner of its central subcell. For each fixed order $r$ the estimate is
$$
  \limsup_{\rm period}\limsup_{\rm cutoff}
       \mathcal N(\Delta_v^r\tau_t B)\le C r!(C|v|)^r              \tag{7}
$$
locally for $t,t+v,\ldots,t+rv$ in the window. Here $\Delta_v=\tau_v-1$. The constants can be chosen independently of $r$ and of the readings with the same support and supremum bounds.

The extension to these readings follows directly from the [proof for the sixteen reflected packets](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3665). In detail, shorten the root to the fixed cube of side $2Lb$, with bounded pressure cost. On each fixed auxiliary quotient in that proof the real integrals for undifferenced packets are bounded by the product of their supremum bounds times the rescaled empty mass. The bound for the latter is the empty case of the same cuts. No Markov property of the reading is needed. The moving packet is strictly within one region of each cut used to move it. The axial and diagonal empty transfer powers, with the same parity choices, give the four one-variable interpolations of the last Hilbert–Schmidt Gram kernel. Their bounds use just the two real endpoint norms. The four directions there form a unimodular basis, so subsequential limits on the mesh have the uniform local analytic bounds by the same Chebyshev argument. This applies even if the function of the links changes at every cutoff. Extract on the countable mesh before taking any difference order. The repeated cuts keep weighted multiplicity one for each difference. Hence the fixed array has uniform joint bounds on a smaller complex neighbourhood in its sixteen independent translations. Taking $r$ differences in each variable costs at most $[C r!(C|v|)^r]^{16}$ by Cauchy, giving (7) after the root. All these arguments take place on ordinary or auxiliary Wilson quotients, never on $Q$.

Now let $f(t)$ be any common subsequential limit on the dense mesh of $\mathbb E_Q\tau_t B-\mathbb E_\mu\tau_t B$. Use (6) with $D=\Delta_v^r\tau_tB$ for each fixed difference, so that the possible $2^r$ in $L_0$ is harmless. Equations (6) and (7) give $|\Delta_v^r f(t)|\le 2C r!(C|v|)^r$. The first bound gives a continuous extension and all the bounds pass to real displacements. Convolution on smaller intervals, the resulting derivative bounds and Taylor's formula give real analyticity, just as in the array argument. But the function is zero on an open interval placing the window strictly in the positive half. Choose the original displacement window to include this interval and zero. Uniqueness gives $f(0)=0$.

Choosing readings of modulus at most one witnessing any failure of convergence proves the asserted local total variation convergence. For iterated upper limits one can first extract on the mesh at each fixed period along a cutoff subsequence witnessing the upper limit at zero and then do the same along the chosen periods. No interchange of the two limits is needed.

## Return to the original predictions

For any bounded reading $F$ in a fixed positive window, periodic reflection gives the exact formula
$$
  \mathbb E_\mu\big|\mathbb E_\mu(F\mid X_0,X_m)
                       -\mathbb E_\mu(F\mid X_0)\big|^2
       =\mathbb E_\mu[(\Theta F)F]-\mathbb E_Q[(\Theta F)F]
       \longrightarrow0 .                                      \tag{8}
$$
This is Pythagoras for conditional expectations followed by (3) and local total variation. An intermediate remote face $X_j$ with $m\le j<N$ also gives (1) in place of $X_m$. Indeed $\mathbb E_\mu(F\mid X_0,X_j)$ is obtained by conditioning the two-face prediction again on $X_0,X_j$ by the Markov property. The same argument applies to the near face moved a fixed distance by translation.

Use next the [positive selectors](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1873). At each fixed selector stage $0<\delta\le g\le M_g$ and the upper supports are in a fixed window before the cutoff and period limits. For the selected measure $\nu=(g\Theta g)\mu/\mathbb E_\mu(g\Theta g)$, write $W(F)=\mathbb E_\mu(F\mid X_0,X_m)$ and $U(F)=\mathbb E_\mu(F\mid X_0)$. The selected two-face prediction is $W(gF)/W(g)$ because the lower selector lies in the opposite arc. By (8) applied to $gF$ and $g$ it differs from $U(gF)/U(g)$ by a quantity tending to zero in $L^2(\nu)$. Here the bound uses the lower bound on the denominators and the bounded change of measure. The latter ratio is a function of $X_0$ alone. The actual conditional mean under $\nu$ given $X_0$ has at most this approximation error, by the tower property and least squares. This last argument avoids treating the lower selector as independent given a single time face. Every factor depending on $M_g/\delta$ is fixed while its error vanishes. Finite time averages of the selectors over a bounded physical interval are covered by the same argument.

For a divided list one cannot substitute its microscopic supremum in (8). Instead, the map from the initial prediction to the difference in (8) is an orthogonal residual in $L^2(\nu)$, with norm at most one. In the initial norm use the [reflected restart bound](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#L37) for lists placed in the middle of a sufficiently large positive cell. At fixed depth the reading is bounded and depends only on that cell, with auxiliary randomness integrated out. The error in the initial prediction norm is bounded in the ordered upper limit by $C\eta^r$, $\eta<1$, as the restart depth $r$ increases. This is the norm estimate on $J_n(g(I_K-H_{r,K}))/\|J_n(g)\|$ in that argument. It passes to the time averages of selectors by the distant-interval estimate used in [(M)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1960). First apply (8) at fixed depth with the indicated selector order, then increase depth. These translated lists span densely on the entire reflection space. Indeed every fixed list admits all sufficiently large positive translates, and orthogonality on that half-line implies orthogonality down to time zero by heat analyticity and continuity. Contraction now proves the one-face approximation of (1) in the selected construction on the whole reflection space.

The starting form is the identity, so (8) proves $C_a=1$ for each $a$. The strong decreasing limit $C$ is the identity too. Formula (BT) gives the last equality of (2). In (O) use $t$ for the near move length. The difference of the two total forms is $1-T(2t)$, so the full remote form vanishes. By positivity all its restrictions to link subsets vanish too. These conclusions concern the selected periodic construction. No passage to a different vacuum preparation is involved.

## A stationary one-face transfer for the whole limiting sequence

The entropy argument allows a split at **every microscopic time step** in a fixed physical interval. One may even choose the reversible transition so that, on the Haar space, the only changes in the Wilson step are positive multipliers at its two ends. We give the details since agreement of two-time expectations alone would not establish this.

For a segment of $r$ steps let $L_r$ be the unnormalised Wilson history measure with both ends integrated against Haar, using $K$ in the same units as before. Write
$$
       P_r(dx,d\text{history},dy)
               =\sqrt{p(x)}\,L_r(dx,d\text{history},dy)\sqrt{p(y)} .
$$
Use any spatially translation invariant probability $q_r$ on that segment with both end laws $p$ and
$$
          \mathcal H(q_r\mid P_r)\le\log Z_{N-r}-\log Z_N .       \tag{11}
$$
The original periodic marginal on the segment qualifies by the single segment calculation of (4). Concatenate segments by sampling independently conditional on each successive joining slice. The entropy relative to $P_{\sum r}$ is exactly the sum of their entropies, since the two adjacent factors $\sqrt p$ multiply to $p$, the density removed in joining the two laws. For a fixed total physical length $T$ this sum is at most $C(T/S)S^3$ regardless of the number of joins.

Thus the spatial array bound (6) and analyticity through the joins apply to the concatenated law. Attach one additional **ordinary periodic marginal** of fixed physical length large enough to accommodate the translated window. This adds only the corresponding cost in (11) and leaves the original concatenation unchanged. The difference from the periodic expectation is zero on translations fitting inside the added segment. Analytic continuation again gives convergence in local total variation. In particular there is no mesh factor multiplying an unspecified convergence error.

### Choice of a transition

At a fixed cutoff let $u>0$ solve
$$
                         u(x)(Ku)(x)=p(x).                         \tag{12}
$$
For clarity, the kernel is continuous and bounded between positive constants $c,C$ at this cutoff. On continuous logarithms modulo constants the map $v\mapsto\log p-\log K(e^v)$ contracts the oscillation norm by at most $1-c/C$. Indeed the derivative of the second term averages its argument against $K(x,y)e^{v(y)}dy/(Ke^v)(x)$, which dominates $c/C$ times a common probability measure. Integrate this derivative on a line segment. The fixed class has a unique additive shift giving (12). Uniqueness preserves all spatial translation and gauge symmetries. No uniform lower bound on $c/C$ is needed.

Take $q_1=u(x)L_1 u(y)$. It has both marginals $p$ by (12). Its log density relative to $P_1$ is the sum of two functions of the individual ends. Hence its expectation is the same under every competitor with these marginals. Subtracting the two entropies leaves the nonnegative entropy of the competitor relative to $q_1$. Comparison to the ordinary one-step marginal proves (11).

The resulting stationary chain has transition and Haar representative
$$
     \mathsf P f=\frac{u}{p}K(uf),\qquad
     \sqrt p\,\mathsf P\,(\sqrt p)^{-1}
          =M_{u/\sqrt p}\,K\,M_{u/\sqrt p}.                       \tag{13}
$$
In the second expression the square roots act by multiplication. This is a positive self-adjoint contraction with invariant unit vector $\sqrt p$ on Haar space. The intermediate links are sampled with their original conditional law at fixed end slices. In particular the temporal plaquette kernel is unchanged. The multiplier $u/\sqrt p$ may depend on the entire spatial slice.

### Passage to the selected heat semigroup

On the stationary chain put $v_g(x)=\mathbb E_{\rm chain}(g\mid X_0=x)$ and send a bounded upper reading $F$ to
$$
          j_g F=\frac{\mathbb E_{\rm chain}(gF\mid X_0)}
                            {\|v_g\|_{L^2(p)}} .
$$
By ordinary Markov conditioning its Gram entries are the reflected expectations in the chain with the two selectors. They have the same limits as for the original periodic measure by the local total variation just proved, at fixed supports, restart depths and selector parameters. In particular the numerator is linear in $F$. For an empty time margin $b$ before the selector, $v_g=\mathsf P^{\lfloor b/h\rfloor}v$ with $\|v\|\le M_g$. Thus
$$
 \frac{\langle v_g,(1-\mathsf P)v_g\rangle}{h\|v_g\|^2}
        \le \frac{C M_g^2}{b\delta^2}
$$
for small $h$, tending to zero at the separation stage before concentration.

For fixed $t>0$ the power $\mathsf P^{\lfloor t/h\rfloor}$ on $j_g F$ shifts the upper reading and its selector together. The time-averaged selectors of [(M)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1960) allow one to remove the selector shift in norm at fixed bounded reading before increasing any reading bound. Indeed the shift costs at most $2M_g(t+h)/D$ in supremum norm for an averaging length $D$. For the restart approximation take this limit at fixed depth. Use the reflected bound in the original measure on **differences of two bounded restarts**, then transfer their Gram entries to the chain. It follows that their images are Cauchy as depth increases, with limiting Gram entries those of the divided lists. This construction never inserts an unbounded divided word in the total variation comparison. Include all sufficiently positive translates of the lists and use the density argument after (8).

We obtain an isometry $j$ of the selected reflection space into the Hilbert ultraproduct of the $L^2(p)$ spaces, with
$$
               (\mathsf P^{\lfloor t/h\rfloor})_\omega j
                            =j T(t) \qquad (t>0).                 \tag{14}
$$
Indeed the shift comparison proves this first on the just constructed columns including the translations. Equivalently the Gram limit for the translated column gives the projection, and that for twice the time gives the squared norm. Rounding by one step does not affect a fixed positive time, by spectral calculus on $[0,1]$. Use contraction to extend. The isometry can then be restricted to the cyclic sector. The operators in (14) are self-adjoint, so its image reduces them.

In particular, once the continuum vectors have been constructed, their heat drops use only the normalised single-face chain. This is a different statement from equality of bare Wilson integrals in the two laws. The time-zero density $p$, the end multiplier in (13) and the microscopic row functions used by the isometry all depend on the cutoff and period.

### The same functions of the row

The replacement can also be made on the original single slice, with convergence of the actual prediction functions in $L^2(p)$. For a bounded upper reading $F$ write $U(F)$ as above and $V(F)=\mathbb E_{\rm chain}(F\mid X_0)$. Glue the original periodic segment below to the chain above. This is one of the concatenations in (11), using reversibility. The reflected product expectation there is $\langle U(F),V(F)\rangle_{L^2(p)}$. With two original segments and two chain segments one gets the two squared norms. All three converge to the same value in the sense of vanishing differences, hence
$$
                         \|U(F)-V(F)\|_{L^2(p)}\longrightarrow0.      \tag{15}
$$
This applies at fixed selector stage to $gF$ and to $g$ itself. In particular the positive row density for the selected chain is $|v_g|^2 p/\|v_g\|^2$. Its difference in first norm from the selected periodic row density tends to zero by (8) and (15), since the latter density is $p\,\mathbb E_\mu[|W(g)|^2\mid X_0]/\|W(g)\|^2$. The same statements with the restart and Gram limits give a common row representation of the selected columns.

## An exact link formula for the continuum energy

Here is a form consequence of (13)–(15). For a fixed lattice and a gauge invariant function $g$ on the spatial links take the joint law of one step of (13). Gauge fix the temporal links in that step by transporting the upper spatial links, retaining the original gauge invariant end weights. The law of the two rows $x,y$ then has the form
$$
            \mathrm{const.}\ \alpha(x)
             \prod_e p_\tau(x_e,y_e)\,\alpha(y)\,dx\,dy .
$$
Here $p_\tau$ is the heat kernel in the ambient real matrix space with variance parameter $\tau$ from the Wilson chord factor, with the trace metric used in that factor. Both half-actions and the corresponding $u$ enter the end weights. Insert the intermediate $z$ by splitting each chord kernel at $0<b<\tau$. Write $\pi_b$ for the law of $z$, and
$$
        r_b(g)(z)=\mathbb E[g(x)\mid z],\qquad
        \mathfrak d_h(g)_e=(2h)^{-1/2}\nabla_{z_e} r_b(g).
$$
Then, with Lebesgue measure in $b$ and $\pi_b$ in $z$,
$$
    \sum_e\|\mathfrak d_h(g)_e\|^2
        =\left\langle g,\frac{1-\mathsf P^2}{2h}g\right\rangle_p . \tag{16}
$$
Indeed if $A_b$ and $A_b^g$ are the heat convolutions of $\alpha$ and $\alpha g$, the density of $z$ is proportional to $A_b A_{\tau-b}$ and $r_b=A_b^g/A_b$. Differentiating $\int |r_b|^2d\pi_b$ gives $-\sum_e\int|\nabla_{z_e} r_b|^2d\pi_b$ by the heat equation on the two factors and integration by parts. For bounded $g$ the endpoint conditional means tend in second norm to $g(x)$ and $\mathsf P g(y)$. At the first endpoint approximate by continuous functions and use concentration of the bridge about $x$. At the other endpoint the ratio of the smooth convolutions is evaluated at $y$. Density gives (16) on $L^2(p)$ in the invariant sector. No spatial derivative of the end weight was used.

Define $\mathfrak d$ first on $T(a)v$ for $a>0$ by applying $\mathfrak d_h$ to $\mathsf P^{\lfloor a/h\rfloor}g_h$, where $(g_h)_\omega=jv$ in (14), and taking the Hilbert ultraproduct. The subscript $h$ here includes all the indices of the ordered construction. For two such arguments, (16) and polarisation give
$$
             \langle\mathfrak d w,\mathfrak d v\rangle
                  =\langle H^{1/2}w,H^{1/2}v\rangle .               \tag{17}
$$
To justify the passage, for $x=e^{-hE}$ the multiplier $x^{\lfloor a/h\rfloor+\lfloor a'/h\rfloor}(1-x^2)/(2h)$ converges uniformly on $0\le E\le\infty$ to $E e^{-(a+a')E}$ for $a,a'>0$. The tails are bounded by $E e^{-(a+a')E/2}$ for small $h$. Continuous functions of $e^{-E}$ pass by (14) and polynomial approximation, including the point at infinity with value zero. The same multiplier bound with $a'=a$ makes the definition independent of the representative. Equation (17) proves independence of finite heat presentations by taking differences. Extend to $\operatorname{Dom}H^{1/2}$ by heat approximation in form norm.

For a bounded spatial weight $0\le f\le1$ let $\mathfrak d_f$ multiply these components by $\sqrt{f(x_e)}$ at the link midpoints. The link construction is spatially covariant for fixed mesh-compatible displacements in the dense translation group. In the row isometry this follows by translating the readings together with their selectors and then removing the bounded selector displacement by the shifted Gram argument of (V). For a bounded restart the selector displacement in its prediction norm is not needed separately. Pass first to the common row representation (15) with the upper selector displaced on one copy. In taking the depth limit the same distant-interval estimate applies to that copy. The norm of the difference for the divided lists is then obtained from the three Gram entries with the two choices of selector location as in (V). Alternatively one can use selectors averaged over spatial translations in a fixed box, sending the box size to infinity after separation, as for the bounded time averages. Covariance for continuous compactly supported $f$ then follows by spatial continuity on form vectors and uniform continuity of the weights.

Consequently if $f$ is supported within distance $d$ of the prescribed sphere, the spatial convolution argument yields
$$
     \|\mathfrak d_f Q_\lambda v\|^2
        \le C\min(1,d\lambda)\|H^{1/2} Q_\lambda v\|^2 .            \tag{18}
$$
Indeed apply the reproducing spatial convolution on the energy band to the input of $\mathfrak d_f$. Its translates have the weighted norms with translated weights. The convolution of the absolute kernel with the weights has supremum at most $C\min(1,d\lambda)$ by the volume bound for spherical layers. This uses the entire sum in (17), with no assumption that the sum outside expanding compact sets goes to zero. In particular on summing dyadic bands with the exponential multiplier,
$$
       \|\mathfrak d_f T(s/2)v\|^2
                 \le C(d/s)\|\mathfrak d v\|^2
          \qquad (v\in\operatorname{Dom}H^{1/2},\ s\ge d).         \tag{19}
$$
For (19) use (18) on the intervals $(\lambda/2,\lambda]$ and Cauchy–Schwarz with $\sum_{\lambda=2^k/s,\ k\in\mathbb Z}d\lambda e^{-s\lambda/2}\le C d/s$. This formula concerns the heat applied to the input. There is no assertion that $T$ acts on the gradient components.

## Consequence at the prescribed sphere

For $0\le f\le1$ supported within distance $d$ of that sphere, $Q_\lambda=1_{[0,\lambda]}(H)$ and all offsets $a\ge0$, one obtains
$$
        \|(A^f_{t,a})^{1/2}Q_\lambda\|^2
              \le C\min(1,d\lambda)\min(1,t\lambda).              \tag{9}
$$
Indeed the total form (2) gives the second factor. For the first use the [spatial convolution argument](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L2110) with this same form before any additional limit in the offset. The translated fixed weights have spatial covariance by the selector comparison there. The volume of the layer inside a ball of radius $b\ge d$ is at most $Cdb^2$. This gives (9) even at $a=0$. In particular the [three bounds in (BW)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L2110) apply directly to $A^f_{d/2,0}$ for the original symmetric transfer. The bound for the whole source in the last one is
$$
    A^f_{d/2,0}\big(T(s/2)w,T(s/2)w\big)
          \le C(d/s)\langle w,(1-T(d))w\rangle\qquad (s\ge d).    \tag{10}
$$
For the dyadic sum below $1/d$ use (9) with $\lambda=2^{-j}/d$ and square the Cauchy–Schwarz bound with $\sum_j d\lambda e^{-s\lambda/2}\le C d/s$. Above $1/d$ use contraction and exponential decay.

The complementary term at this very same displacement is now the **positive** form $A^{1-f}_{d/2,0}$ on the near face. This includes any part escaping compact spatial windows in the limit. Equation (10) bounds the part marked near the sphere for arbitrary columns. It does not bound that complement on the admissible columns of [the Euclidean inequality](../09-Boundary-inequalities/AL_Euclidean.md). In particular fixing the remote observation has not identified the retained near links with the real prediction space.

## The three prediction errors on the Wilson links

The link formula gives the requested rate for the part of **each** scalar dual error in [the prediction problem](../09-Boundary-inequalities/AL_Euclidean.md) within the spherical layer. Here the input $F$ itself is unrestricted. Use the same $J,J_n,b_d,W_s,V$ as there. In the following real pairings take $z\in\mathcal P_{R,d}^{\perp_{\mathbb R}}$, so the imaginary unit in real duality is already included. Let $f$ be one within distance $d$ of the sphere, zero outside distance $2d$ and between zero and one everywhere. We may take it continuous.

For an input $B$ equal to $W_s(F)$ or to the centred fixed list $F^\circ$, put
$$
       L_f(z,B)=\int_0^\infty
         \operatorname{Re}\langle\mathfrak d_f z,
                         \mathfrak d_f T(t)B\rangle\,dt ,
                      \qquad z\in\operatorname{Dom}H^{1/2}.
$$
Use the spectral calculus on the entire difference in the first case. Then
$$
 \begin{aligned}
        (z,B)_{\mathbb R}&=L_f(z,B)+L_{1-f}(z,B),\\
 |L_f(z,W_s(F))| &\le C\sqrt d\,\|J^{-1/2}z\|\|F\|_0,\\
 |L_f(z,F^\circ)| &\le C_{F,R}\sqrt d\,\|J^{-1/2}z\| .           \tag{20}
 \end{aligned}
$$
In the first case $L_f$ can be integrated just from $s$ to $2s$ on the original $F$ by cancellation of translates. In the second case the relevant projection off zero energy is the one on the cyclic sector, since $z$ is there and the total form (17) pairs it only with that sector. One can also compress the input to that sector throughout.

For the bounds, the spatial convolution in (18) has a further bound $C R^2 d\lambda^3$ on the weight by the **total volume** of the layer. Summation on the dyadic intervals as in (19) now gives
$$
        \|\mathfrak d_f T(t)G\|
                \le C\sqrt d\,\min(t^{-1},R t^{-2})\,\|G\|_0
                       \qquad(t>0).
$$
Indeed the bandwise bounds before the exponential are $C\sqrt d\,\lambda$ and $C\sqrt d\, R\lambda^2$. Use $\|\mathfrak d_f z\|\le\|J^{-1/2}z\|$. For the first case integrate the first bound on $[s,2s]$. For the second use $F^\circ=T(a)G$ with $a>0$ fixed and integrate the minimum from $a$ to infinity. This gives at most $C\sqrt d(1+\log^+(R/a))\|G\|_0$. For the full form the integral converges absolutely by the complex spectral measure and $\int_0^\infty E e^{-tE}\,dt=1$ off zero. Subtracting the absolutely integrable layer term proves convergence for the complement. These integrals are taken after the ordered limits.

For (E), $z$ need not have form energy. Let $q=\widehat k(dH)z$ with the real even smooth probability density of the proof of (8) in the prediction note. The two inclusions place $q$ in the annihilator at width $2d$, and
$$
      \|H^{1/2}q\|\le C d^{-1/2}\|b_d z\|
                       \le C d^{-1/2}\|J_n^{-1/2}z\|.
$$
We have
$$
 \begin{aligned}
     (z,V)_{\mathbb R}&=(z-q,V)_{\mathbb R}
                              +L_f(q,V)+L_{1-f}(q,V),\\
     |(z-q,V)_{\mathbb R}|+|L_f(q,V)|
             &\le C\sqrt{d/s}\,\|J_n^{-1/2}z\|\|b_d F\| .        \tag{21}
 \end{aligned}
$$
In fact $V=b_d^2 T(s/2)F$, so for the first term move one $b_d$ to each side and bound $(1-\widehat k(dE))e^{-sE/2}$ by $C d/s$. For the second, $H^{-1}V$ is a bounded multiplier on $F$ with its value at zero taken to be zero. Its gradient equals the integral of $\mathfrak d T(t)V$ by (17) and spectral truncation. On $\lambda/2<E\le\lambda$ the norm of $\mathfrak d_f H^{-1}V$ costs at most
$$
             C\sqrt d\,\sqrt{d\lambda}\,e^{-s\lambda/4}
                                      \|1_{(\lambda/2,\lambda]} b_d F\| .
$$
This follows from (18) and $1-e^{-dE}\le dE$. The squared coefficients sum to at most $C d^2/s$. This proves (21). A fixed enlargement of the layer to cover the $2d$ margin changes only the constants.

In (20) and (21) the complementary terms are still present. The unrestricted bounds for the indicated terms use no assumption about the angular structure or the number of insertions in an admissible kernel. A proof for the full errors must also use the two membership conditions to control the complementary terms.
