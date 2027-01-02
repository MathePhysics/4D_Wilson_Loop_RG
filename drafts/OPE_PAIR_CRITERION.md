# A time-axis criterion for the polynomial OPE

Work in the periodic infinite-volume limit of [the fixed-separation note, Section 6](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity). Use units $u=1$, the half $t>0$, and the orthonormalisation point $p=(a,\mathbf 0)$ with $a=1/2$. Write $P_D$ for the projection onto single fields at $p$ through weight $D$, $P$ for the projection onto their closed span $\mathcal V$ over all weights and $Q=1-P$. All these projections are computed in the same state as the correlations. Fix two ordinary polynomial labels $A,B$. For $t>0$ put
$$
 X_{AB}(t)=F_A(p) F_B(p+t e_0)\;,\qquad
 f_{AB}(t)=Q[X_{AB}(t)]\;,\qquad
 \delta_{AB}(t)=\|f_{AB}(t)\|=\sqrt{\Delta_*(X_{AB}(t))}\; .
 \tag{1}
$$

We prove two reductions. Exact saturation for all labels can be tested at just one nonzero time separation. For estimates near collision there is also a threshold on the scale $1/t$ in the logarithm of the deficit. The latter gives a sufficient condition involving only **finite** Gram matrices at each order.

## 1. A single pair of positions suffices

Fix any $t_*>0$ and a countable filtered basis of the ordinary polynomial labels, retaining total derivatives. The four-point identity for all polynomial pairs in the open half is equivalent to the following condition for every pair of basis labels.
$$
 \delta_{AB}(t_*)=0\; .
 \tag{2}
$$

Indeed $(x,y)\mapsto Q[F_A(x)F_B(y)]$ is Hilbert analytic on the connected configuration space of two distinct positive-time points. All its partial derivatives are obtained by applying the corresponding physical differentiation matrices to the two labels. To see this, first take derivatives in the reflected norm using the four-point kernel. Test the resulting derivatives against arbitrary separated polynomial lists. [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) identifies them before applying $Q$, since both proposed vectors lie in $\mathcal H_{\rm poly}$. Then apply the bounded projection $Q$. The new labels are finite linear combinations in the filtered basis for each fixed derivative. Thus (2) sets **every** coefficient of the Hilbert Taylor expansion at $(p,p+t_*e_0)$ to zero. Analytic uniqueness gives the assertion. Conversely the four-point identity includes this pair of positions.

The same derivative argument works on the reference torus for the two-point list test at any one interior pair of distinct positions. The reduction from pairs to arbitrary products in [the fixed-separation note](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) uses the infinite-volume interval action.

## 2. Holomorphy in the whole right half-plane

Let $d_A,d_B$ bound the weights of $A,B$. For every $\epsilon>0$ the vector in (1) extends holomorphically to $\Re z>0$ with
$$
 \|f_{AB}(z)\|\leq C_{A,B,\epsilon}
 \big(1+(\Re z)^{-d_A-d_B-2\epsilon}\big)\; .
 \tag{3}
$$
It matters that the estimate is uniform in $\Im z$. Real analyticity at positive separations alone would give no such conclusion.

**Proof.** We only need the interval bound on $\mathcal H_{\rm poly}$. For $0<r<\min(a/2,1/4)$ let $U_r$ be the operator for $F_A(p)$ in the interval of width $a+r$. Its right margin is $r$. For $\psi_B(r)=[F_B(r,\mathbf 0)]$ we claim
$$
 \left\|U_r\big|_{\mathcal H_{\rm poly}}\right\|
    \leq C_{A,\epsilon}\, r^{-d_A-\epsilon}\;,\qquad
 \|\psi_B(r)\|\leq C_{B,\epsilon}\,r^{-d_B-\epsilon}\; .
 \tag{4}
$$
Use [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152), which bounds a separated full moment by a product of one constant per insertion times powers of $1/\min(1,\text{nearest-neighbour distance})$. The second assertion follows from the reflected two-point function. For the first, take $v$ a finite linear combination of separated polynomial lists and expand $\langle v,(U_r^* U_r)^n v\rangle$ by the interval rule. There are $2n$ middle fields, alternately reflected, with successive distances $2r$ and $2a$ in some order. Each is at distance at least $r$ from either end list. The end lists have fixed internal separations and do not approach each other as $n$ increases. Thus for every integer $n\geq 1$,
$$
 0\leq\langle v,(U_r^*U_r)^n v\rangle
 \leq C_{v,r}\big(C_{A,\epsilon}\,r^{-d_A-\epsilon}\big)^{2n}\; .
$$
The constant for the end lists can depend on $r$ and is independent of $n$. The adjoint and multiplication formulae are those of [I, Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141), passed to points by [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417). For arbitrary positive time margins choose a smaller interval with native positive margins strictly below the two required ones. Pad it on both sides by the remaining heat operators. On polynomial lists the desired action follows first with native padding and then with real padding by strong continuity of the semigroup and continuity of the separated polynomial Gram kernels. The same procedure for the reflected slot gives the adjoint. In particular the power estimate at the stated margins does not require $a$ or $r$ to be a native time. The power argument of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1162), or the spectral theorem applied to $U_r^* U_r$ on a unit vector, gives the first bound of (4) on this dense span. There is no constant growing with $n$ beyond the displayed power.

For $\Re z>2r$ define
$$
 f_{AB}(z)=Q U_r\,e^{-(z-2r)H}\psi_B(r)\; .
 \tag{5}
$$
For real $z>2r$ the second field lands at time $(a+r)+(z-2r)+r=a+z$. The [self-adjoint positive-energy semigroup](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1102) therefore gives compatible holomorphic functions on overlapping half-planes by uniqueness. The polynomial space reduces the semigroup since positive translations preserve it. The middle factor in (5) has norm at most one there. Choose $r=\min(a/4,1/8,\Re z/4)$ in (4) to obtain (3). This argument does not use an operator at zero time margin. $\square$

## 3. A lower bound on short intervals

The [support calculation](OPE_GAP_SUPPORT.md) identifies the exact upper exponential rate and gives an equivalent test with a single prescribed derivative combination at each gap $1/n$. The elementary bound below applies on every short interval and does not need the intermediate spectral decomposition.

**Lemma.** Let $f$ be a Hilbert-valued holomorphic function on $\Re z>0$ bounded by $C(1+(\Re z)^{-p})$, with $p\geq 0$. If $f$ is not identically zero, there are finite $K,R_0>0$ such that for every real $R\geq R_0$,
$$
 \sup_{1/(2R)\leq t\leq 1/R}\|f(t)\|\geq e^{-KR}\; .
 \tag{6}
$$

**Proof.** Choose a unit vector $\xi$ and a real $w_0>1$ with $\langle\xi,f(1/w_0)\rangle\ne 0$. Such a choice exists by analytic uniqueness. For an integer $N>2p$ set
$$
 g(w)=\frac{\langle\xi,f(1/w)\rangle}{C_0(1+w)^N}\; .
$$
Since $\Re(1/w)=(\Re w)/|w|^2$, we can take $C_0\geq 1$ so $|g|\leq 1$ throughout $\Re w\geq 1$ and $|g(w_0)|<1$. For $R>2w_0$ put $m_R=\sup_{R\leq x\leq 2R}|g(x)|$. This is positive. On the half-plane $\Re w>1$ slit along $[R,2R]$ consider
$$
 u_R(w)=\frac{1}{R}\int_R^{2R}
              \log\left|\frac{w+x-2}{w-x}\right|\,dx\; .
$$
This is positive and harmonic, zero on $\Re w=1$, and tends to zero at infinity for fixed $R$. It is continuous up to both banks and ends of the slit by local integrability of the logarithm, uniformly under small displacements of its pole. On the slit, setting $w=Ry$, it is bounded above by the absolute constant
$$
 M=\log 4+\sup_{1\leq y\leq 2}\int_1^2-\log |y-v|\,dv<\infty\; .
$$
At $w_0$ the logarithm in the integral is at least $2(w_0-1)/(x-1)$ by the power series of $\log((1+h)/(1-h))$ with $h=(w_0-1)/(x-1)$. Thus $u_R(w_0)\geq (w_0-1)/R$.

On the boundary of the slit domain $\log|g|$ is at most $(\log m_R)u_R/M$, since $\log m_R\leq0$. This also holds in the upper-limit sense for their difference at infinity. The subharmonic maximum principle gives
$$
 \log|g(w_0)|\leq
 \frac{u_R(w_0)}{M}\log m_R\;,\qquad
 \log m_R\geq-\frac{M\big|\log |g(w_0)|\big|}{w_0-1}\,R\; .
$$
The denominator used to define $g$ has modulus at least one on the interval. This proves (6). $\square$

In particular the supremum cannot be replaced by the value at an isolated scale in this proof. The slit supplies a positive harmonic function whose value at the fixed point has order $1/R$. A single point would supply no such bound.

## 4. A criterion using the finite Gram remainders

The [variable-margin criterion](OPE_RG_ERROR_BUDGET.md#4-a-uniform-obstruction-when-the-output-point-moves-outwards) weakens the growth requirement below when a factorial term decays with the distance to the mirror. It uses the same short-interval lemma.

For the costs in the [linear](OPE_WEIGHT_BOUNDS.md) and [Gaussian](OPE_GAUSSIAN_WEIGHTS.md) steps see the [summary of weight dependence](OPE_CONVERGENCE.md#13-increasing-the-output-weight-at-fixed-separation). There is also a [test at two fixed margins](OPE_RESIDUAL_ENERGY.md) which uses no limit of the input gap.

The four-point identity in infinite volume is equivalent to the following condition for every pair in the basis. With $\log(1/0)=+\infty$ require
$$
 \limsup_{D\to\infty}
 \frac{1}{D}\log\frac{1}{
     \displaystyle\sup_{1/(2D)\leq t\leq1/D}\delta_{AB}(t)}
 =+\infty\; .
 \tag{7}
$$
Indeed (3) and (6) imply that this condition forces $f_{AB}$ to vanish identically. Apply Section 1. The converse is immediate. The subsequence in (7) may depend on the labels.

Here is a sufficient test that does not use the infinite sum in $\delta_{AB}$. Define the finite remainder by
$$
 E_D(t)=\left(
 S_*((\Theta X_{AB}(t))X_{AB}(t))-
 \sum_{d_i\leq D}|C^i_{X_{AB}(t)}|^2
 \right)^{1/2}=\|(1-P_D)[X_{AB}(t)]\|\; .
$$
Fix $\eta>0$, put $\sigma=d_A+d_B$ and for positive integers $D$ define
$$
 K_D(A,B)=\sup_{1/(2D)\leq t\leq 1/D}
      t^{-D-1+\sigma+\eta} E_D(t)\; .
 \tag{8}
$$
These numbers are finite by continuity at positive separations. If for every basis pair
$$
 \boxed{\displaystyle
 \liminf_{D\to\infty}\frac{K_D(A,B)^{1/D}}{D}=0\; ,}
 \tag{9}
$$
then the four-point identity holds. Consequently, for any finite polynomial product opposite any admissible mixed list, the fixed-separation OPE in this state gives the exact correlation.

Indeed $\delta_{AB}(t)\leq E_D(t)$. For $D+1>\sigma+\eta$ the supremum in (7) is at most $K_D(A,B)D^{-D-1+\sigma+\eta}$. Taking logarithms along the subsequence from (9) proves (7). Equivalently, if $f_{AB}$ is nonzero, then for all sufficiently large $D$,
$$
 K_D(A,B)\geq D^{D+1-\sigma-\eta}e^{-K D}\; .
 \tag{10}
$$
This is a lower bound on how large even the best constants must be in that case. The finite test (9) is only sufficient. The discarded high-weight part of $\mathcal V$ still contributes to $E_D$ when $\delta_{AB}=0$.

For example, a bound $C^{D+1}(D!)^\gamma$ with $\gamma<1$ for (8) would suffice. An estimate $C^{D+1}D!$ with fixed $C>0$ does not give (9). A fixed-order remainder bound valid only for $0<t<t_D$ also needs control of the applicable range before one can insert the interval in (8). The [proposed marked estimates](OPE_YM4.md#2-statement-and-meaning-of-the-error) allow constants depending on the order and do not give (9). The one-constant-per-insertion estimate from P controlled repeated copies of the **same** label in (4). It gives no such estimate in the output weight.

The scale in (6) is sharp for the holomorphic bound, since $e^{-1/z}$ is bounded on the right half-plane and has supremum $e^{-R}$ on the indicated interval. An example with positive reflected correlations and a genuine Gram deficit is given in [the flat-deficit calculation](OPE_FLAT_DEFICIT.md). The argument above concerns a continuously variable gap between two point fields. Native dilations of a Wilson loop insertion supply neither this complex-time variable nor the intervals required by (6).
