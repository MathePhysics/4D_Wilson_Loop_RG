# A resampling estimate for the trivial magnetic sector

[Flux construction](FIXED_VOLUME_FLUX.md) · [Energy order](FIXED_VOLUME_FLUX_ENERGIES.md) · [Earlier face criterion](FIXED_VOLUME_VACUUM.md)

The energy comparison proves that the trivial sector carries at least one global vacuum. Here we try to rule out two. The following obstruction is quantitative in the time step $h=h_K$ and applies also when $\pi_1(G)=0$.

## 1. Two low states yield a bounded distinguishing observable

Use $S=T_K/\|T_K\|$ for a **single microscopic step**, with positive integral kernel on the face variables and Haar reference measure. Let $\psi_1,\psi_2$ be orthogonal real unit vectors. Suppose

$$
 \sum_{i=1}^2\langle\psi_i,(1-S)\psi_i\rangle\le d_K,\qquad
 \sum_{i=1}^2\|1_{\{m\ne0\}}\psi_i\|^2=o(1).
 \tag{T1}
$$

If $g_0\ge2$ we can take $d_K=o(h)$. Indeed use the cluster of the first $g$ eigenvectors, where $g$ is the entire limiting ground multiplicity. By (M5) the trivial-label projection compressed to this cluster has at least two eigenvalues tending to one. Choose their orthonormal eigenvectors. Every unit vector in the cluster has loss at most $1-e^{-h E_{g-1,K}}\le h E_{g-1,K}=o(h)$.

Set $r=(\psi_1^2+\psi_2^2)^{1/2}$ and $f_i=\psi_i/r$ where $r>0$, assigning zero elsewhere. The $f_i$ are gauge invariant if the original vectors are. Under $d\pi=r^2\,dU/2$,

$$
   |f_i|\le1,\qquad \mathbb E_\pi f_i f_j=\delta_{ij}/2.
$$

Rotate the pair by a real orthogonal matrix so that $f=f_1$ has mean zero. This keeps $r$ and both bounds (T1) unchanged. Then $\operatorname{Var}_\pi f=1/2$.

## 2. Exact middle-slice heat bath

On three successive faces put

$$
 d\mathbb P(U,X,V)=
 \frac{r(U)S(U,X)S(X,V)r(V)}
      {\|Sr\|_2^2}\,dU\,dX\,dV .
$$

Conditionally on $U,V$, the law of $X$ is exactly the Wilson bridge between those two faces. All endpoint factors cancel. The two spatial half weights at $X$ combine to the full spatial weight. The temporal links are integrated as in the ordinary transfer. Let $X'$ be an independent redraw given the endpoints.

Pointwise vector Cauchy–Schwarz with the nonnegative kernel gives $Sr\ge |(S\psi_1,S\psi_2)|$. Consequently

$$
 \begin{aligned}
 0\le\langle r,(1-S)r\rangle&\le d_K,\\
 \|Sr-r\|_2^2&\le d_K,\qquad
 2\ge\|Sr\|_2^2\ge 2-2d_K .
 \end{aligned}
$$

The last two estimates use $0\le S\le1$ spectrally. In particular the middle marginal $(Sr)^2dX/\|Sr\|_2^2$ differs from $\pi$ by $O(\sqrt{d_K})$ in total variation.

Write $f_\bullet=(f_1,f_2)$ and $\Psi=(\psi_1,\psi_2)$. The conditional mean of $f_\bullet(U)$ given $X$ is $S\Psi(X)/Sr(X)$. Its mean conditional variance, summed over the two entries, is

$$
 1-\frac{\sum_i\|S\psi_i\|_2^2}{\|Sr\|_2^2}
 \le \frac{2d_K}{\|Sr\|_2^2}.
$$

Also

$$
 \|(Sr)f_\bullet-S\Psi\|_2^2
 \le 2\|Sr-r\|_2^2+2\sum_i\|\psi_i-S\psi_i\|_2^2\le4d_K.
$$

Adding gives $\mathbb E\|f_\bullet(X)-f_\bullet(U)\|^2\le 6d_K/\|Sr\|_2^2$. As $f(U)$ is a predictor from the endpoints,

$$
 \mathbb E |f(X')-f(X)|^2
 =2\mathbb E\operatorname{Var}(f(X)\mid U,V)
 \le \frac{12d_K}{2-2d_K}=o(h).
 \tag{T2}
$$

Meanwhile the middle-face variance tends to $1/2$ and the probability of trivial flux tends to one. These facts concern the displayed endpoint-weighted law. They do not assume that the unweighted periodic face already has this variance.

## 3. Restricting the resampling to trivial flux

There is no need to pay the probability of a flux change divided by $h$. Condition the three-face law on $m(X)=0$. At each endpoint pair, redraw from the Wilson bridge restricted to that event. Write $p(U,V)$ for its original conditional probability. The new endpoint law is biased by $p/\mathbb E p$. By total variance at fixed endpoints,

$$
 p(U,V)\operatorname{Var}(f(X)\mid U,V,m(X)=0)
       \le \operatorname{Var}(f(X)\mid U,V).
$$

Thus (T2) holds under the restricted experiment with the additional factor $1/\mathbb E p=1+o(1)$. The restricted variance is still $1/2+o(1)$. A sufficient missing estimate is a lower bound $c_R h$ on this resampling cost for bounded $|f|\le1$ of variance at least $1/4$ in these restricted laws, for the endpoint weights from (T1).

**Attempt by comparison with Haar.** Let $M=R/h$. The action of one bridge involves $O(M^3)$ plaquettes. At every choice of endpoints its conditional density on $X$, after integrating temporal links and restricting to zero flux, lies between $e^{-C\beta M^3}$ and $e^{C\beta M^3}$ relative to Haar conditioned on zero flux. Here $\beta=g_0(K)^{-2}$. The reference event has positive Haar measure because it contains a neighbourhood of the identity. The same bounds hold for the mixture of these conditionals. By the variational formula for variance this yields only

$$
 \mathbb E|f(X')-f(X)|^2\ge 2e^{-2C\beta M^3}\operatorname{Var}(f(X)).
$$

Even a comparison on one time step therefore falls short of the required scale. This is where the resampling argument stops. It does not prove that $g_0=1$.

## 4. Removing the choice of trial vectors

By [the all-slice restriction estimate](FIXED_VOLUME_FLUX.md#5-restriction-before-removing-the-cutoff) one may instead work on the trivial-flux region at every step. Take $S=D_{0,K}/\lambda_{0,0,K}$ on this region. If $g_0\ge2$ use its first two orthonormal eigenfunctions in Sections 1 and 2. They have $d_K=1-\lambda_{0,1,K}/\lambda_{0,0,K}=o(h_K)$ and no mass outside the region. Thus the restricted-bridge obstruction follows directly, without changing the endpoint law afterwards.

There is a second exact formulation using only the positive first eigenfunction $\phi$. Take the three-slice law of Section 2 with $r=\phi$ and let $P_{\rm gs}f=\phi^{-1}S(\phi f)$. This is a positive self-adjoint Markov operator on $\phi^2 dU$. For $f=\psi_2/\phi$ of mean zero and variance one,

$$
 \mathbb E\operatorname{Var}(f(X)\mid U,V)
 \le\mathbb E\operatorname{Var}(f(X)\mid U)
 =1-(\lambda_{0,1,K}/\lambda_{0,0,K})^2.
$$

This observable may be unbounded. A Poincaré lower bound $c_R h_K$ on the left for all centred unit vectors would give simplicity. The bounded version in Section 2 uses a different endpoint weight to avoid an assumption on the tails of $\psi_2/\phi$.

## 5. A two-sided test on a single half-period

Here is an alternative that avoids ground vectors in the measurement, a modified endpoint law and any limit in the time period. Compress the **original** half-kernel to the trivial flux at its two faces and divide by the norm of that compression. Write

$$
 C_K=\frac{P_{0,K} B_K P_{0,K}}{\|P_{0,K} B_K P_{0,K}\|},
 \qquad 1=\lambda_0>\lambda_1\ge0
$$

for the resulting operator and its first two eigenvalues on the trivial-flux space. This $\lambda_1$ is a half-period ratio, different from the one-step eigenvalues of Section 4. At the cutoff strict positivity holds on the region. By (M5)–(M6) and (E1) the denominator tends to $b_0>0$ and the limiting first ratio is one exactly when $g_0\ge2$.

For a gauge-invariant event $A$ on this face let $M_A$ be its indicator multiplier. Take $0<t\le1$ fixed. Define

$$
 \begin{aligned}
  W_A&=(1-t)I+2t M_A,\\
  L_K(A,t)&=\|W_A^{1/2} C_K W_A^{1/2}\|,\\
  d_K(t)&=2(1+t)-\sup_A\{L_K(A,t)+L_K(A^c,t)\}.
 \end{aligned}
$$

Complements are relative to the trivial-flux region. At every cutoff,

$$
           2t(1-\lambda_1)\ \le\ d_K(t)\
                  \le 2(1+t)(1-\lambda_1).
 \tag{T3}
$$

For the lower bound write the norm as $\|C_K^{1/2}W_A C_K^{1/2}\|$. Subadditivity bounds it by $1-t+2t\|M_A C_K M_A\|$. Maximising unit vectors for the two disjoint compressions are orthogonal, so their two Rayleigh quotients sum to at most $1+\lambda_1$. A null event gives the same inequality by omitting its term.

For the upper bound suppose $\lambda_1>0$ and take a real second eigenvector $v=v_+-v_-$. Both parts are nonzero by orthogonality to the positive first vector. The kernel is nonnegative, so

$$
 \langle v_\pm,C_K v_\pm\rangle
      =\lambda_1\|v_\pm\|^2+\langle v_+,C_K v_-\rangle
      \ge\lambda_1\|v_\pm\|^2 .
$$

For $A=\{v>0\}$ the two parts are test vectors of weights $1+t$ on their respective sides. Their Rayleigh quotients give the second inequality. The event is gauge invariant since $v$ is in the nonzero range. For $\lambda_1=0$ the bound is immediate.

One may use bounded real sources $|f|\le1$ and $I\pm tf$ in the supremum with the same answer. Indeed $f$ is the average of $2\,1_{\{f>s\}}-1$ over uniform $s$ in $[-1,1]$, and the norm in the equivalent expression with the square roots on $C_K$ is convex in the multiplier.

Thus **any strictly positive uniform deficit at one fixed $t$ suffices**, without proving a quadratic response at zero. For example $d_K(t)\ge\eta>0$ implies a trivial-sector physical gap of at least $-(2/R)\log(1-\eta/[2(1+t)])$ in the limit. Conversely, two trivial-sector vacua require simultaneous saturation for opposite biases for every fixed $t$. The replacement of the pure transfer by a trace to upper-bound each norm loses the contribution of all excited levels and does not establish a positive deficit.
