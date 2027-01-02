# The recovered insertion and the single-plaquette obstruction

Use [the two target predictors and the far observation in (7)](YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid). In this note $Z$ denotes all reached links used in the two targets, $Y=y(Z)$, and $\nu$ is the selected sequence before any extra regularity conditioning. Write $a=a_i$, $w=O(i^{240}a)$, $a_r\asymp i^{179}a$, $\rho=O(i^{241}a)$ and $\ell\asymp i^{242}a$. The original schedule $b\asymp i^{249}a$, $h\asymp i^{-6}$ gives $\ell=o(bh)$. Use compatible rounding. The same proof works with $b\asymp a^{1/2}$ and the above $\ell$, since all the target and endpoint separations remain valid.

## A second reading of the same increment

Let $B$ be the upper-end earlier table minus the lower-end later table, in the two windows of width $w$. The two readings in $Y$ use private forward choices. Those in $B$ are external to the determining regions of the targets, and can use their own auxiliary randomness. For the real positive-clearance packet column $v$,
$$
 \|Y-(V_bv-V_0v)\|_2^2\le C_v\ell,\qquad
                         \|Y-B\|_2^2\le C_v\ell .                 \tag{1}
$$
Use [the comparison with the external predictor](YM4_Delayed_RG.md#size-of-the-transmitted-part) for each sign, the recovery error $O_v(w)$ at an endpoint, and the time translation cost $2\langle v,(1-T_\ell)v\rangle\le 2\ell\|H^{1/2}v\|^2$. These are estimates in the ordered upper limit. At fixed index one may use bounded representatives of $B$ at the cutoff with an arbitrarily small additional error. In particular
$$
              \lim_i b^{-1}\mathbb E_\nu Y^2
                           =2\|H^{1/2}v\|^2 .
$$
The forecast in (1) uses observations in the omitted spatial band as well as outside it.

For any subset of target links expose all preparations up to the final chord noises, keep the other links, and include the entire external record. In fact one can use a larger redraw: keep the exterior of the determining regions of the two targets in the original Wilson history and redraw their interiors from the exact conditional law. In either case let $\mathcal H$ denote what is held. Whenever $B$ is retained, the optimal squared error on $\mathcal H$ is at most $C_v\ell$. The squared change under two independent draws given $\mathcal H$ is at most $2C_v\ell$. This is simultaneous in the number of coordinates within a single redraw. For the normalised law $\nu_S$ on any passing restriction of probability at least $c_0>0$, the same proof uses $B$ as competitor in the new law and costs at most $c_0^{-1}$ times these bounds. It requires no independence after imposing the regularity decisions.

## Direct control of the variation used for the plaquette lower bound

Let $D=(D_e)$ be any Lie algebra directions on the target links satisfying $\sum_e\|D_e\|^2\le1$. They may be chosen measurably using the microscopic field, the earlier preparations, $F$ and the external data, before the final target noises. Write $T_t Z=(\exp(tD_e)Z_e)_e$. For $s=r^{-1/2}$ one has
$$
 \mathbb E_\nu\min_{\pm}
  |y(T_{\pm 2s} Z)-2y(T_{\pm s} Z)+y(Z)|^2\le C_v\ell .           \tag{2}
$$
The same assertion under $\nu_S$ on the event that both signs stay in the chamber has the additional factor $1/\nu(S)$. In particular for the normalised local restrictions in [the regular window estimate](YM4_Normalised_Regular_Windows.md) this is $o(bh)$.

Condition on the preparations just specified. Write $k$ for the product of the last chords and $L(t)=\log k(T_tZ)$. Then $|L''(t)|\le C r\sum_e\|D_e\|^2$ by the compact chord formula, uniformly in the preparation and the number of links. Choose the sign of $L'(0)$, with a fixed convention for equality. For that sign the density at each shifted argument is at least $e^{-2C}$ times the original. Subtract the same $B$ at all three points. On the two sign sets change variables separately by the fixed translations, bounding the overlap multiplicity by two. This bounds the left hand side of (2) by $C\mathbb E_\nu|Y-B|^2$. With the chamber indicator restrict to points where the translated images remain inside, then use $\mathbb E_{\nu_S}|Y-B|^2$. For a change of frame transport the directions by the adjoint action at their initial vertices or average the comparison over the site frames. This argument differentiates only the last noise. The minimum in (2) is exactly the quantity that appears in [the scalar lower bound (3)](../Archive/01-Conditional-variance/YM4_Scalar_Identity.md#a-bound-in-the-other-direction-from-the-reached-action).

A stronger two-sided bound is available when $\ell\asymp i^{242}a$ and $b\asymp a^{1/2}$. Conditionally on the same preparations, let $R_t=k(T_t Z)/k(Z)$. The second derivative bound implies
$$
 2L(t)-L(0)-L(2t)\le Cr t^2,\qquad
 \mathbb E_k R_t^2\le e^{Cr t^2}
$$
by Haar translation in the last integral. This works also for negative $t$. Changing variables, Cauchy–Schwarz and boundedness of $Y,B$ now give
$$
 \mathbb E_\nu|y(T_tZ)-B|^2\le C_v e^{Cr t^2/2}\sqrt{\ell}.
$$
For $b\asymp a^{1/2}$ the square root alone would lose a power of $i$. Instead use
$3L(t)-2L(0)-L(3t)\le C'r t^2$ and $\mathbb E_k R_t^3\le e^{C'r t^2}$. Hölder with conjugate exponent $3/2$ gives
$$
       \sup_{|t|\le 2/\sqrt r}\mathbb E_\nu|y(T_tZ)-B|^2
                            \le C_v\ell^{2/3}=o(bh).             \tag{3}
$$
This also bounds the sum over the two signs in (2) by $o(bh)$ on that schedule. With the passing restriction the bound on the slack event can again be divided by $\nu(S)$, hence remains valid with fixed positive normalising mass. No volume factor occurs in the translation bound.

The scaled plaquette example has a second difference of squared size at least $cb/r^2$ on the regular input neighbourhood, whatever sign is used. Thus the recovered predictor excludes precisely this one-link mechanism in the laws where (1) holds. The order $o(bh)$ here is for the response to changes of target coordinates at fixed external data. It does not estimate the variance of their common prediction given only $F$.

## Replacing the self term by a mixed term throughout the overlapping RG steps

There is a more direct use of recovery for the identity coefficient. It retains the **same** far record $F$ throughout. Choose the wider schedule $b\asymp a^{1/2}$ with the above $\ell\asymp i^{242}a$. Use a second pair of target regions at lag $2\ell$ instead of $\ell$, and call the resulting predictor $Y'$. Both lags leave room for the target radius $\rho$ and the width $w$. The input regions are disjoint with separation at least $\ell/2$ at large $i$, since $\rho/\ell\to0$. Use independent forward uniforms over the same microscopic path, preserving the joint law of $Y,F$. By comparison with the same $V_bv-V_0v$,
$$
 \|Y-Y'\|_2^2\le C_v\ell,\qquad
                 \|Y\|_2^2+\|Y'\|_2^2\le C_v b.                 \tag{4}
$$
For any $\mathscr D$, including the joint earlier observations, put $R=1-P_{\mathscr D}$. Then
$$
 \mathbb E\big|\operatorname{Var}(Y\mid\mathscr D)
                    -\operatorname{Cov}(Y,Y'\mid\mathscr D)\big|
 \le\|RY\|_2\,\|R(Y-Y')\|_2\le C_v\sqrt{b\ell}=o(bh).             \tag{5}
$$
In this formula an arbitrary positive lower bound on the normalisation of a passing restriction suffices as well, with all projections and moments then taken in its normalised law. This follows by applying (4) to the two nonnegative losses before projection. For a passing restriction on the original variables one can leave the new auxiliary pair unrestricted.

In fact the replacement costs this amount in **sum of absolute values over every scale**. Draw the common auxiliary Wilson history as in [the overlap integration](YM4_Marked_Overlap.md). For each step let $\delta_l$ be the difference of predictions on the nested data consisting of $F$, that grid and the remaining coarser outputs. Use the same history and same projections for both marks. Then
$$
 \begin{split}
 \sum_l\mathbb E\left|
   \mathbb E[(\delta_lY)^2-\delta_lY\,\delta_lY'\mid F]\right|
 &\le \left(\sum_l\|\delta_lY\|_2^2\right)^{1/2}
       \left(\sum_l\|\delta_l(Y-Y')\|_2^2\right)^{1/2}\\
 &\le C_v\sqrt{b\ell}=o(bh).
 \end{split}                                                       \tag{6}
$$
Include the initial residual and terminal prediction relative to $F$ as further orthogonal differences if desired. This argument does not depend on whether the RG stencils have met. It also works with the different blocks' outgoing fields included in the conditioning in each term. There is no summability loss when $j_b-j_G$ grows.

Consequently the same-support obstruction from the plaquette example can be removed in these laws, at the precision of the variance. The mixed derivative used here is that of the log of the **conditional** exponential moment of $sY+tY'$ at $(0,0)$, averaged after differentiation. In contrast the mixed coefficient without conditioning satisfies
$$
             \operatorname{Cov}_\nu(Y,Y')
                  =2b\|H^{1/2}v\|^2+o(b)
$$
by (1), (4) and stationarity. Thus physical separation of the two fine records in mesh units does not by itself suppress the mixed coefficient. The missing term is the portion of this shared signal not predicted by $F$. The wall estimate for weak link sources does not apply to these joint recovery tables. Also (4) is an estimate under the selected law. For a restriction of vanishing normalising mass it does not supply the same estimate under the renormalised probability.
