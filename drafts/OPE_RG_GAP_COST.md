# The cost of compressing the gaps in the scalar multiplier

This note checks the scale $1/j$ in [the retained time-plane construction](OPE_RG_PATCH_SPACES.md). There is an obstruction below this scale for a fixed universal multiplier. It concerns scalar approximation on the whole energy axis. It does not give a lower bound on a Gram error in a particular state.

## 1. A lower bound for arbitrary positive gaps

Take finite sums $F_j(E)=\sum_k c_{j,k}e^{-t_{j,k}E}$ with $0<t_{j,k}\leq\rho_j$ and $\rho_j\downarrow0$. Write $A_j=\sum_k |c_{j,k}|$. Assume $F_j(\omega^2)$ converges as a tempered distribution in $\omega$ to $F(\omega)$, for example by convergence in the positive band norm of [equation (4)](OPE_RG_PATCH_SPACES.md#4-the-upper-bound-for-the-time-class). With Fourier convention $\widehat\varphi(\omega)=\int e^{i\omega v}\varphi(v)\,dv$, let $R$ be the supremum of $|v|$ on the support of the inverse Fourier transform of $F$, taking $R=0$ for the zero distribution. Then
$$
           \liminf_j \rho_j\log(1+A_j)\ \geq\ R^2/4\; .
 \tag{1}
$$

Indeed, take any $d>0$ such that a test supported outside $[-d,d]$ has nonzero pairing with that inverse transform. The inverse transform of $e^{-t\omega^2}$ is $(4\pi t)^{-1/2}e^{-v^2/(4t)}$. For $0<t\leq\rho_j<d^2/2$ its absolute value there is at most $(4\pi\rho_j)^{-1/2}e^{-d^2/(4\rho_j)}$, by monotonicity. Consequently for every such fixed test the pairing at index $j$ has modulus at most $C A_j\rho_j^{-1/2}e^{-d^2/(4\rho_j)}$. Take logarithms and then the supremum over $d<R$. This proves (1), including the case $R=\infty$.

For $A_j\leq C L^{pj}$ and $\rho_j=o(1/j)$ the limiting inverse transform must therefore be supported at zero. For an even smooth compactly supported test $\varphi$ the target $h_\varphi(\omega^2)$ is precisely $\widehat\varphi(\omega)$. No nonzero such test can then be recovered. For a heat target $e^{-\tau\omega^2}$ with $\tau>0$ the support is unbounded, so even $\rho_j=O(1/j)$ is insufficient at one fixed power for convergence all the way to that target. This explains why [the time-plane approximation](OPE_RG_PATCH_SPACES.md#4-the-upper-bound-for-the-time-class) first chooses a compact test for a prescribed tolerance, and lets the power vary with that tolerance.

## 2. Exact exponential rate at the shortest polynomial degree in the Chebyshev construction

There is a sharper result for the particular equally spaced heat steps used in the gap test. Let $\varphi$ be nonzero, even, smooth and compactly supported, possibly signed, and now take $R=\max\{|v|\,|\,v\in\operatorname{supp}\varphi\}$. Let $h_j\downarrow0$, let $m_j$ be positive integers with $2m_j\sqrt{h_j}\to R$, and let $P_j(x)=\sum_{k=0}^{m_j}c_{j,k}x^k$. Suppose
$$
 \sup_j\sup_{0\leq x\leq1}|P_j(x)|<\infty\;,\qquad
 P_j(e^{-h_j\omega^2})\longrightarrow\widehat\varphi(\omega)
                \quad(\omega\in\mathbb R)\; .
$$
Then
$$
 \boxed{\displaystyle
  \lim_j\frac{1}{m_j}\log\sum_k|c_{j,k}|=\log(3+\sqrt8)\; .}
 \tag{2}
$$
The hypothesis bounds the **unshifted** polynomial. A positive outer heat factor tending to one at fixed energy may be attached to it in the final application. A bound on just the damped product is not used as a bound on $P_j$.

For the upper bound expand $P_j((1+\cos\theta)/2)$ in cosines through $m_j$. The coefficients are bounded by twice the common supremum. The absolute coefficient sum of $\mathsf T_k(2x-1)$ is $\mathsf T_k(3)\leq(3+\sqrt8)^k$ by the alternating signs, as in [the heat reconstruction](OPE_SHORT_GAPS.md#4-cost-of-expansion-into-ordinary-products). A geometric sum gives the upper rate.

For the lower bound put $m=m_j$ and
$$
       Q_j(z)=P_j((1+\cos z)/2)\;,\qquad
       B_j(w)=w^m P_j((2+w+w^{-1})/4)\; .
$$
The latter extends to a polynomial at zero. Its modulus on the closed unit disc is bounded by the common supremum $C$, since on the unit circle $B_j(e^{iz})=e^{imz}Q_j(z)$ for real $z$. Hence
$$
              |Q_j(z)|\leq C e^{m|\operatorname{Im}z|}\; .
$$
Use evenness for the lower half-plane. In particular $Q_j(2\sqrt{h_j}\,\zeta)$ is locally normally bounded. For fixed real $\omega$ the phase $2\arccos(e^{-h_j\omega^2/2})$ differs from $2\sqrt{h_j}|\omega|$ by $O_\omega(h_j^{3/2})$. Cauchy on circles of radius $1/m$ bounds $|Q_j'|$ on the real axis by $Ce m$. Thus the rescaled entire functions tend locally uniformly to $\widehat\varphi(\zeta)$, by convergence on the real axis and uniqueness.

Suppose along a subsequence the coefficient sum is at most $e^{b m}$ with $b<\log(3+\sqrt8)$. Choose $\max(0,b)<y<\log(3+\sqrt8)$ and put $w_0=-e^{-y}$. At $w_0$ the argument $(2+w+w^{-1})/4$ has modulus $(\cosh y-1)/2<1$. On a fixed small disc about $w_0$ its modulus stays below one and $|w|<e^{-b-c}$ for some $c>0$. Therefore $|B_j(w)|\leq e^{-c m}$ there.

Map $w_0$ to zero by $\phi(w)=(w-w_0)/(1-\bar w_0w)$. The image of the small disc contains a disc of some fixed radius $0<r<1$. Apply three circles to $B_j\circ\phi^{-1}$ between $r$ and one. For $r\leq|\phi(w)|<1$ this yields
$$
   |B_j(w)|\leq \max(1,C)
       \exp\left(-c m\frac{\log(1/|\phi(w)|)}{\log(1/r)}\right)\; .
$$
Since $1-|\phi(w)|^2=(1-|w_0|^2)(1-|w|^2)/|1-\bar w_0 w|^2$, the exponent is at most $-c' m(1-|w|)$ for some fixed $0<c'<1$. The same weaker bound holds inside radius $r$ after reducing $c'$.

Take $w=e^{2i\sqrt{h_j}\,\zeta}$ for $\operatorname{Im}\zeta>0$ and pass to the limit. The factors $|w|^{-m}$ and $e^{-c'm(1-|w|)}$ give, using evenness again,
$$
          |\widehat\varphi(\zeta)|\leq \max(1,C)
                     \exp\big((1-c')R|\operatorname{Im}\zeta|\big)\; .
$$
This is impossible for the prescribed support. To see it without any sign assumption, pair the inverse transform with a smooth test supported in $v>d>(1-c')R$. In the Fourier integral shift the contour to imaginary part $-Y$. The transform of the test with negative Fourier sign costs $C_N e^{-dY}(1+|\operatorname{Re}\zeta|)^{-N}$ for $Y\geq1$ by integration by parts. The vertical ends vanish at each fixed $Y$. Let $Y\to\infty$ to obtain zero. Reflect to treat the other side. This contradicts the definition of $R$ and proves (2). The same normal-family argument before the strict improvement shows that $2m_j\sqrt{h_j}$ cannot have a lower limit strictly below $R$ under the two polynomial hypotheses.

## 3. Application and limitation

For $h_j=1/(l_0 N_j^2)$ the Chebyshev polynomial of [the gap test](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions) has a common uniform bound on $[0,1]$ by $\Delta\sum_k|\varphi(k\Delta)|$ and converges at every fixed energy before the outer damping. Take $m_j=\lfloor R/(2\sqrt{h_j})\rfloor$. Thus its power coefficient sum actually has logarithm
$$
          \frac{R\sqrt{l_0}}{2}\log(3+\sqrt8)\,N_j+o(N_j)\; .
$$
This is the exponent paid in [the two-patch calculation](OPE_RG_LOG_DISTANCE.md#1-a-retained-approximation-with-a-fixed-power-cost) when $R$ denotes the actual support radius. The argument does not restrict choices with additional degrees, different filters, or state-specific cancellations. In particular neither lower bound asserts a nonzero Yang–Mills deficit.
