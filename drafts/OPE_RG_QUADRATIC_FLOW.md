# Propagating the displacement estimate in the quadratic row

This note checks the [one-step calculation](OPE_RG_DISPLACEMENT.md) against the **prepared** one-root recursion of [P, lines 716–783](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L716). The mixed logarithm on a finite period and the ordinary isolated cover family serve different purposes. Here we follow the latter, with the level changes of P. The calculation also applies to an isolated signed sum after its constituents have been joined at a common retained root. It does not assert that this sum has small initial norm.

## 1. The deterministic triangular matrix

Write a rooted family as $c\,1+J A+v$, where $A$ is the symmetric tensor of the six curvature components, $J$ is P's plaquette section, and $v$ has zero constant and quadratic readings on each ordinary level. Include its mandatory part at level zero. Write $\pi_4$ for the quadratic reading. All norms on this fixed ladder include its chosen weights. We exclude the exceptional initial step and use one aligned root on the ordinary grids. Write $X_i$ for the incoming strength at step $i$ and $\epsilon_i=X_i^{-1}$.

Two points in the deterministic proof are needed before estimating errors.

* Reproduce the constant commuting flux of [I, lines 2051–2074](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2051) on side $N$. Opposite offsets sweep opposite signed strips against the straight chord, so their projected variations cancel. Neighbouring plaquettes cancel in the first variation of the action at each microscopic link. Thus the constrained sample has zero multiplier. The comparison of the two regular stationary solutions identifies it with the lift, and the drift leaves it fixed. A fixed rooted support within $C\log N$ has an affine gauge there. The omitted tail can be made $o(N^{-4})$. Subtracting the value at identity, multiplying by $N^4$ and polarising the integral fluxes gives the input and output readings of [P, lines 701–706](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L701). They are $A$ and $M^{-4}A$. The constant is unchanged. Thus the top row of the deterministic map after scaling the nonconstant part by $M^4$ is exactly $(1,0)$.
* For the bottom row one needs the **size of a zero-reading function**, not just the previous identity. Recall the top-level correction of [I, lines 3129–3135](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3129). Smooth the auxiliary links with the product of the translated bump kernels. Taylor expand their simultaneous change to the physical links through order five. The first five joint jets agree with the diagonal jets. The sixth-order error on old log arrays of size $O(M^{-1})$ costs $C(1+l)^p b_l M^{-6}$ for a support of size $l$ and chart bound $b_l$. This follows by differentiating the product kernels a fixed number of times and using Cauchy on the free blocks. All positive auxiliary variations of the passing total cancel in the common direction of each link. The corrected individual jets may then be estimated in a tree gauge.

Here is the power count for that last step. For $l\leq M^{1/2}$ the tree paths in a box can be filled using $O((1+l)^2)$ plaquettes. The lifted logs in this gauge and the affine logs are $O((1+l)^2 M^{-2})$. Their difference is $O((1+l)^p M^{-2-\alpha})$ by the first variation of the plaquettes in the smooth frame, with $0<\alpha\leq1$. The gauge change on a scaled log array is a product of $O(1+l)$ exponentials and is holomorphic for $|\zeta|\leq cM/(1+l)$. This pays the sixth-order Cauchy remainder with a polynomial loss in $l$. The linear jet vanishes by colour invariance. Subtract each corrected quadratic on the same six affine plaquettes at the root. The sum of the subtractions vanishes for $v$. The remaining quadratic costs the product $M^{-2}M^{-2-\alpha}$ times a polynomial in $1+l$, and the higher powers on the affine test cost $O((1+l)^p M^{-6})$. For $l>M^{1/2}$ the spare factor $e^{-k_*l/4}$ pays these fixed powers. There is just one root. This gives the $C M^{-4-\alpha}$ top bound in [P, lines 728–741](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L728).

At the lower levels choose $\omega_{j+1}\max(1,M^4 A_j)\leq\omega_j/16$ for the crude shift constants $A_j$, with $\omega_0=1$. After the weights are fixed, the ordinary return tail costs $C_M e^{-c_M R}$ before the fixed weight ratios. This follows by keeping the old and reflected paths of every support reaching the boundary of the fold box. On a passing fold the whole zero sum cancels. Thus the return tail has zero readings, even though it consumes part of the contraction budget. Choose its scaled norm below $1/16$. Increase $M$ at the earlier top-level choice so that the top charge was also below $1/16$. Together these choices give the deterministic scaled matrix
$$
        \mathcal P_i^0=\begin{pmatrix}1&0\\ B_i^0&D_i^0\end{pmatrix}
             \;,\qquad
        \|B_i^0\|\leq C_M\;,\quad \|D_i^0\|\leq d_0<1/4\; .
 \tag{1}
$$
Here the deterministic matrix acts on the ordinary data, keeps its ordinary matching tails, discards new mandatory compensation and sends old mandatory data to zero. The deterministic shift of $J A$ is only required to be bounded after the fixed scaling.

## 2. Restoring the integrations and the failure coefficients

Use the same permanent scalar history on both sides. On the real failure set $B$ let a positive-log ordinary change of a mark be $\sum_{p\in B}z\,d_p$ with $z^2=0$. In the row with failure set $I$ multiply the scalar coefficient by $1-z\sum_{p\in I}d_p$. Each partition of $B$ contains each $p$ once. This cancels the ordinary change after extraction, including when the unmarked extracted coefficient is zero. With a negative-log change the compensating sign reverses. This is the computation of [P, lines 743–751](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L743).

The assignments have bounded incident sums for the fixed folds. A distinguished marked assignment attaches to the scalar mandatory row at the failed test. Its norm therefore costs $C_M e^{-c_M X_i}$ at the stored price. Conversely scalar assignments on a marked mandatory term cost the two incident sums of [I, lines 3190–3201](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3190). An old mandatory term has no deterministic image, and needs a declaration in the new integral. These terms are covered by [the declaration estimate](OPE_RG_DISPLACEMENT.md#2-what-is-left-after-separating-declarations). Thus returning the tails and compensating the failures have introduced no new term of order $X_i^{-1/2}$ in the difference from (1).

The raw ordinary remainder after deterministic subtraction is $O_M(\epsilon_i)$ by [the parity calculation](OPE_RG_DISPLACEMENT.md#4-removing-the-clip-at-the-orders-actually-retained). Store it at level zero and split off its two readings. Both are bounded linear operations at the fixed rates. At the affine test two derivatives on a record of size $l$ cost a polynomial in $l$ on an interior chart by [P, lines 679–687](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L679). If applying the reading to an individual Taylor contribution, use the same fixed affine representative and preparation throughout to define the derivative functional. Only the total is asserted to have an invariant physical reading. The constant passes exactly as a constant.

Writing $p_i=(A_i,v_i)$, the resulting ordinary recursion is
$$
 \begin{aligned}
 M^4 p_{i+1}
   &=\begin{pmatrix}1+e_i&f_i\\B_i&D_i\end{pmatrix}p_i\;,\\
 c_{i+1}&=c_i+\ell_i p_i\;,\\
 \|e_i\|+\|f_i\|+\|B_i-B_i^0\|+\|D_i-D_i^0\|+\|\ell_i\|
     &\leq C_M\epsilon_i\; .
 \end{aligned}
 \tag{2}
$$
More precisely the top row has
$$
          (e_i,f_i)p
             =\epsilon_i M^4\pi_4\mathcal L_i(JA+v)
                      +O_M(\epsilon_i^2)\|p\|\; ,
 \tag{3}
$$
where $\mathcal L_i$ is [equation (7)](OPE_RG_DISPLACEMENT.md#5-the-leading-operators-and-their-signs) of the displacement calculation. Fixed powers of $M$ and the inverse of the smallest ladder weight are included in the constants. The ordinary return tail was included in $\mathcal P_i^0$, not estimated as an integration error.

## 3. Products on successive grids

Let $k$ count ordinary steps and $S_k=\sum_{i<k}\epsilon_i$. Put $L_0$ sufficiently large that $(C_M+d_0 L_0)<L_0$ for the lower-left bound in (1). Use $\|(A,v)\|_*=\max(|A|,\|v\|/L_0)$. Then (1) has norm at most one. Equation (2) gives
$$
 \begin{aligned}
 \|p_k\|_*&\leq C M^{-4k}\exp(C_M S_k)\|p_0\|_*\;,\\
 |c_k-c_0|&\leq C_M\sum_{i<k}
             \epsilon_i M^{-4i}\exp(C_M S_i)\|p_0\|_*\; .
 \end{aligned}
 \tag{4}
$$
This avoids iterating a fixed loss greater than one in the scaled neutral directions. The estimate does not require a common eigenbasis.

For a transverse starting family $v=Z_0 A$ propagate the slope by
$$
 Z_{i+1}=(B_i+D_i Z_i)P_i^{-1}\;,\qquad
                          P_i=1+e_i+f_i Z_i\; .
$$
Choose the slope ball large enough for the starting data and with a strict margin in (1). Increase the minimum strength so (2) preserves it, using $\|P_i^{-1}\|\leq(1-C_M\epsilon_i)^{-1}$. Both $\|P_i\|$ and $\|P_i^{-1}\|$ are bounded by $\exp(C'_M\epsilon_i)$. Thus for the scaled product both directions cost at most $\exp(C'_M S_k)$. For equal histories the difference of two slopes is multiplied on the left by $D_i-Z'_{i+1} f_i$ and on the right by $P_i^{-1}$, where $Z'$ is the second slope. Their norm product is at most a fixed $\theta<1$ by (2).

There is a sharper description of the first correction. Let $Z_0^0=Z_0$ and update $Z^0$ with (1) alone. Subtraction yields
$$
 \|Z_i-Z_i^0\|\leq C_M\sum_{a<i}\theta^{i-1-a}\epsilon_a\; .
$$
The strengths have bounded one-step increments. For earlier indices $a$ with $i-a\leq X_i/(2C_{\rm inc})$ this implies $\epsilon_a\leq 2\epsilon_i$ if $C_{\rm inc}$ bounds the increments. Bound the remaining geometric tail by $C e^{-cX_i}$. Hence $\|Z_i-Z_i^0\|\leq C_M\epsilon_i$. By (3) we have
$$
 \boxed{\displaystyle
 P_i=1+\epsilon_i\Gamma_i+O_M(\epsilon_i^2)\;,\qquad
 \Gamma_i A=M^4\pi_4\mathcal L_i(JA+Z_i^0 A)\; .}
 \tag{5}
$$
The map $\Gamma_i$ still uses the actual scalar lower lists and the actual classical background of the step. Equation (5) does not make it a constant matrix.

By [P's strength bounds](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L256), for a segment from fine index $q$ to $f$ the sum $S_k$ is at most $C_M(1+\log(2+q))^{C+1}$, whereas $\sum_{i<k}\epsilon_i^2$ is bounded uniformly and its tail beyond grid index $f$ tends to zero as $f\to\infty$. The [straight determinant comparison](OPE_RG_STRAIGHT_STRENGTH.md#3-a-summable-reciprocal-error) improves $S_k$ on the common segment to $(m_0\nu)^{-1}\log(q/f)+O_M(f^{-31/256})$ with $M=L^{m_0}$. Thus the accumulated multiplicative cost there is polynomial in $q/f$. In particular the error in each individual normalised matrix in (5) is summable in norm. To compare the ordered product with the product of $1+\epsilon_i\Gamma_i$, telescope with the true earlier and later factors. Its error is bounded by
$$
                    C_M e^{C_M S_k}\sum_{i<k}\epsilon_i^2\; .
$$
No absolute convergence of the normalised product follows from summability of the individual errors. The factors need not commute.

## 4. Consequence for the signed pair

For the joining mesh $h_q\asymp1/n$ with fixed terminal grid, $q=\log_L n+O(1)$. In (4) the scaled cost is $\exp(O((1+\log\log n)^{C+1}))=n^{o(1)}$. The nonconstant **isolated cover** norm of a prepared column is therefore transported with a bound $n^{-4+o(1)}$ times its initial norm. The constant produced by the second line of (4) must still be subtracted or retained in the physical evaluation. On the quotient the joint rows and period discrepancies of [the signed pair calculation](OPE_RG_SIGNED_PAIR.md) are still present. The crude weak-norm map used there and the prepared map here have different representatives.

This improvement on the actual quadratic row cannot absorb a factor $e^{\kappa n}$ in the initial norm. Also, the derivation used the exact commuting flux family and the two readings of P. Replacing four by a general weight in (1) would require a new deterministic argument. For arbitrary fixed weight [the changing-unit estimate](OPE_RG_CHANGING_UNITS.md) gives a separate propagation bound allowing degree mixing. For the full family, [the signed Gaussian calculation](OPE_RG_SIGNED_GAUSSIAN.md) proves the stronger cancellation in the translation index on the limiting equation quotient. Its extension to the interacting marked column remains open.
