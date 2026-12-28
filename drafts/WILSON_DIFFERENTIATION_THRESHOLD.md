# The critical loss under time differentiation

The estimate in [the crossing note](WILSON_PIN_ESTIMATE.md) has a subpower loss. We check exactly what can be inferred from this type of estimate and the commutation interval alone. There is a sharp logarithmic threshold even with bounded self-adjoint approximants, a cyclic and separating vacuum and finite heat trace. The example below is a time-covariant family of oscillator algebras. It has no proposed identification with the Yang–Mills net and does not test the additional spacetime or microscopic hypotheses.

## The positive estimate

Let $H\geq0$, let $b_j=b_0 M^{-j}$ for fixed $M>1$, and let $\xi,v$ be two vectors. Suppose there are $v_j$ such that
$$
        \operatorname{Im}\langle\xi,e^{itH}v_j\rangle=0
                        \quad (|t|<b_j),\qquad
        \|v-v_j\|\le b_j L_j .
$$
If $\sum_j(1+L_j^2)^{-1}=\infty$, then the derivative at zero of
$\operatorname{Im}\langle\xi,e^{itH}v\rangle$, **if it exists**, is zero. In particular this holds for $v\in\operatorname{Dom}H$ and $L_j=O(\sqrt{1+j})$.

Indeed take a smooth even probability density $\psi$ supported in $(-1,1)$ and let $D_j$ be the derivative at zero after convolution of the scalar function with $\psi_{b_j}(t)=b_j^{-1}\psi(t/b_j)$. The convolution with the approximant has zero derivative. Hence
$$
        |D_j|\le L_j\,\|b_j H\widehat\psi(b_jH)\xi\|,\qquad
        \sum_j\frac{|D_j|^2}{1+L_j^2}
                        \le C_{\psi,M}\|\xi\|^2.                 \tag{1}
$$
For the sum use the uniform bound on $\sum_j |b_j E\widehat\psi(b_j E)|^2$ by geometric summation and rapid Fourier decay. Differentiability at the origin gives convergence of $D_j$ to the derivative by subtracting the constant and linear terms before integration against the rescaled $\psi'$. This proves the assertion. Without differentiability the same inequality gives a subsequence tending to zero.

The same conclusion holds from the weaker norm estimate
$$
            \|(1+H)^{-1/2}(v-v_j)\|\le b_j^{3/2} L_j .
$$
Indeed move $b_j^{3/2}(1+H)^{1/2}H\widehat\psi(b_j H)$ to $\xi$ in the derivative pairing. Its squared multiplier is bounded by $((b_jE)^3+b_0(b_jE)^2)|\widehat\psi(b_j E)|^2$, again summable uniformly in the energy. In particular either norm estimate at the stated logarithmic threshold suffices.

## Sharpness within the logarithmic powers

For every fixed $p>1/2$ we construct the following data.

* A positive Hamiltonian with simple vacuum $\Omega$ and finite heat trace at every positive time.
* An increasing, inner-continuous family $M_s$, $1/2<s<2$, with cyclic and separating $\Omega$. For $s+|t|<2$ it satisfies $\alpha_t(M_s)\subset M_{s+|t|}$.
* A nontrivial central projection $P$ at $s=1$, and self-adjoint contractions $A\in M_1$, $A_d\in M_{1-d}$ with $A\Omega\in\operatorname{Dom} H$. For small $d>0$ put $L(d)=\log(e/d)$. Then
$$
  \begin{aligned}
      \|(A-A_d)\Omega\|&\le C d\,L(d)^p,\\
      \|(1+H)^{-1/2}(A-A_d)\Omega\|&\le C d^{3/2}L(d)^p,\\
      \operatorname{Im}\langle P\Omega,e^{itH}A_d\Omega\rangle
                              &=0\qquad (|t|<d),\\
      \left.\frac{d}{dt}\operatorname{Im}
                 \langle P\Omega,e^{itH}A\Omega\rangle\right|_{t=0}
                              &\ne0 .
  \end{aligned}                                                   \tag{2}
$$
In this example even the operators $\alpha_t(A_d)$ commute with $P$ throughout the interval. We give the construction explicitly.

### The one-particle space and a distinguished vector

On $\mathcal H_1=\ell^2(\mathbb N)$ use $h e_n=n e_n$, $n\ge1$. We take the scalar product linear in its second argument. All scalar functions below are $2\pi$-periodic. Choose a nonnegative smooth real even bump of nonzero integral supported in $(-1/32,1/32)$. Let $b$ be its circular autocorrelation. Then $b$ is supported in $(-1/16,1/16)$ on the circle and has nonnegative rapidly decreasing Fourier coefficients, with a positive coefficient at zero. Form
$$
       K(t)= b(t)\sum_{n\ge1}
           \frac{\cos(nt)}{n^2 [\log(e+n)]^{2p}}
           =k_0+\sum_{n\ge1}k_n\cos(nt).
$$
The coefficients $k_n$ are strictly positive and comparable to $n^{-2}[\log(e+n)]^{-2p}$. In the convolution the term with frequency zero of $b$ gives the lower bound. For the upper bound split its frequency at $n/2$, using rapid decay beyond. The differentiated series converges absolutely because $2p>1$.

Put $a_n=n k_n$ and $\zeta_n=\sqrt{a_n}$. This defines a nonzero vector $\zeta$. For $w\in\mathcal H_1$ write
$$
             f_w(t)=\operatorname{Im}\langle\zeta,e^{ith}w\rangle.
$$
The series is uniformly absolutely convergent. In particular $f_\zeta=-K'$ is odd, continuous, supported in $[-1/16,1/16]$ and vanishes at zero. For a smooth real function $f$ of mean zero write $w(f)$ for the vector with $f_{w(f)}=f$. Explicitly, if $f(t)=\sum_{n\ge1}(b_n\sin nt+c_n\cos nt)$, then
$$
               w(f)_n=(b_n+i c_n)/\sqrt{a_n}.
$$
This is a real linear parametrisation. It is continuous from the smooth topology into every power domain of $h$. A translation of the scalar function by $t$ in its argument corresponds to $e^{ith}$ on the vector.

### Deleting the origin

For a real smooth odd $f$ supported in $(-1/2,1/2)$ let $\chi$ be an even smooth compact cutoff equal to one for $|t|\le2$ and zero for $|t|\ge3$. Define
$$
         w=w(f),\qquad
         w_d=w\big(f(t)(1-\chi(t/d))\big),\qquad
         z_d=w-w_d .
$$
Both scalar functions have zero mean. If $b_n(d)$ are the sine coefficients of $f(t)\chi(t/d)$, then
$$
               |b_n(d)|\le C_N d^2 (1+nd)^{-N},
                  \qquad |b_n(d)|\le C n d^3.                   \tag{3}
$$
The first follows by rescaling $t=ds$ and using bounded derivatives of $f(ds)/d$ on the fixed support. For the second use $|\sin(nt)|\le n|t|$. Since $a_n^{-1}\asymp n [\log(e+n)]^{2p}$, summation below $1/d$ and then on dyadic blocks above it gives
$$
    \|z_d\|^2\le C d^2 L(d)^{2p},\qquad
    \|(1+h)^{-1/2}z_d\|^2\le C d^3 L(d)^{2p}.
                                                                    \tag{4}
$$
Also $|\langle w,z_d\rangle|\le C d^3$ by the second estimate of (3) and rapid decay of the fixed coefficients of $f$.

### A nested family

For $1/2<s<2$ use the open sets on the time circle
$$
         I_s=\begin{cases}
               \{t\,|\,1-s<|t|<s\},&s\le1,\\
               (-s,s),&s>1 .
              \end{cases}
$$
Let $L_s$ be the closed real span of $w(f)$ for real smooth functions of integral zero compactly supported in $I_s$. They are increasing and inner continuous because of compact supports. The translation rule gives $e^{ith}L_s\subset L_{s+|t|}$ within the given range.

We have $\zeta\in L_1$. Indeed smooth $f_\zeta$ by convolution with real even approximate identities supported close enough to zero. This is strong approximation on the vector space by bounded spectral multipliers tending to one. Each smoothed function is odd and supported in $(-1/2,1/2)$. Now delete its origin by (3)–(4) with the smoothing held fixed and send $d$ down to zero. On the other hand $\operatorname{Im}\langle\zeta,L_1\rangle=0$ by evaluation at zero. Thus $\zeta$ is also in the symplectic complement, which we denote by $L_1'$.

Both $L_s$ and $L_s'$ have dense complex span. For the first assertion, if $u$ is complex orthogonal to all $w(f)$, use the Fourier formula above. The continuous linear functional of $f$ is a distribution with only one sign of frequency, with coefficients proportional to $\bar u_n/\sqrt{a_n}$. Its pairing vanishes against complex tests of integral zero in any open subinterval of $I_s$. Hence its distributional derivative vanishes on that interval. A polynomially growing one-sided Fourier series vanishing on an open interval vanishes identically. Indeed take enough periodic primitives to get an absolutely convergent series, with zero constant term. On the interval this boundary function is a polynomial in the angle. Subtract that polynomial in a local logarithm coordinate, reflect across the zero boundary interval and differentiate back. Holomorphic uniqueness then proves the assertion. This forces $u=0$. For the complement take all $e^{ith}\zeta$ with $-t$ in an open interval outside $\overline I_s$. Their symplectic pairings vanish by the same evaluation formula. Their complex span is dense by one-sided Fourier uniqueness and $\zeta_n\ne0$ for every $n$.

### Bounded operators and the nonzero derivative

Pass to symmetric Fock space, write $H=\mathrm d\Gamma(h)$, and use $\Phi(w)=a^*(w)+a(w)$, $W(w)=e^{i\Phi(w)}$. Put
$$
                     M_s=\{W(w)\mid w\in L_s\}'' .
$$
The Fock vacuum is the unique zero-energy vector up to multiples, and $\operatorname{Tr}e^{-\beta H}=\prod_{n\ge1}(1-e^{-\beta n})^{-1}<\infty$ for every $\beta>0$. The stated propagation and inner continuity follow by second quantisation and strong continuity of the Weyl operators. Complex totality of the real generating space gives cyclicity by differentiating coherent vectors in finitely many real parameters. Applying this also to the symplectic complement gives separation by the Weyl commutation law. Thus
$$
                         P={\bf1}_{[0,\infty)}(\Phi(\zeta))
$$
belongs to $Z(M_1)$. Its vacuum probability is $1/2$ by the centred Gaussian law, so it is nontrivial. Its one-particle column is $\zeta/(\sqrt{2\pi}\|\zeta\|)$, by splitting off the oscillator in the unit direction of $\zeta$ and using the positive half of the standard normal first moment.

Choose $f$ as in (3) with $f'(0)=1$. Set $A=\sin(\lambda\Phi(w))$ and $A_d=\sin(\lambda\Phi(w_d))$ for a small fixed positive $\lambda$. Equation (4) puts $w$ in $L_1$ by approximation, and $w_d\in L_{1-d}$ by its support. The spectral calculus therefore gives self-adjoint contractions of the required algebras. The translated $A_d$ commute with $P$ throughout the interval by propagation.

For the two error estimates use
$$
           W(\lambda w)\Omega=e^{-\lambda^2\|w\|^2/2}
                          \bigoplus_{k\ge0}
                       \frac{(i\lambda)^k w^{\otimes k}}{\sqrt{k!}} .
$$
The scalar change at $w_d$ costs $O_\lambda(d^2 L(d)^{2p})$ by (3)–(4). In the tensor difference telescope one factor $z_d$ at a time. On such a simple tensor the inverse square root of $1+H$ costs at most the inverse square root on the distinguished factor, leaving the ordinary norms on the others. Symmetrisation is contractive and commutes with $H$. The resulting sums converge by the factorials. The scalar change is also $O_\lambda(d^{3/2}L(d)^p)$, so (4) proves both estimates in (2).

Finally $A\Omega=\lambda w+O(\lambda^3)$ in the graph norm of $H$ by the coherent expansion and $w\in\operatorname{Dom}h$. We obtain
$$
     \left.\frac{d}{dt}\operatorname{Im}
          \langle P\Omega,e^{itH}A\Omega\rangle\right|_{t=0}
            =\frac{\lambda f'(0)}{\sqrt{2\pi}\|\zeta\|}
                                          +O(\lambda^3) .
$$
This is nonzero for sufficiently small fixed $\lambda$. It proves (2). $\square$

## Consequence for the proposed proof

For $b_j$ geometric, a bound $C b_j\sqrt{1+j}$ makes (1) decisive at a differentiable test. The example gives the contrary behaviour with $C_p b_j(1+j)^p$ for **every** $p>1/2$, and it obeys the corresponding improved negative-norm bound too. Both errors are smaller than the allowances of the [current crossing estimate](WILSON_PIN_ESTIMATE.md#L5). Thus a deduction from those allowances, the commutation interval and the structural hypotheses checked above would be invalid. This does not rule out an estimate using the actual Yang–Mills dynamics or other spacetime properties. Even a vanishing derivative on the selected probes would still need a totality argument to imply factoriality.
