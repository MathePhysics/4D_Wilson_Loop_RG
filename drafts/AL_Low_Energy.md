# What (AL) says about the bottom of the spectrum

The [correlation inequality (AL)](YM4_Factoriality/Archive/09-Boundary-inequalities/YM4_Boundary_Correlation.md#L27) is compatible with a spectrum extending down to zero even if the same constant works for every radius. The counterexample below concerns the full relative commutant. It uses conformal covariance only in the comparison theory. No conformal symmetry of the Wilson vacuum is assumed.

Write $T(s)=e^{-sH}$, $U(t)=e^{itH}$, with $H\ge0$. Set $M_r=M(O_r)$ and $\mathcal C_{R,d}=M_{R+d}\cap M_{R-d}'$ for $0<d<R/10$. For $A=A^*\in\mathcal C_{R,d}$ let
$$
 w=(A-\omega(A))\Omega,\qquad
 G_A(s)=\langle w,T(s)w\rangle,\qquad D_A(s,d)=G_A(s)-G_A(s+d).
$$
The general symmetrised expression adds the contributions of the self-adjoint real and imaginary parts.

## Consequence in the Wilson vacuum if (AL) holds

In the [ergodic reconstruction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L171), the forward cone and uniqueness of the invariant vacuum give $\ker H=\mathbb C\Omega$. Suppose (AL) holds at $R$ and put $\delta=D_A(0,d)$. Then, with constants depending only on the constant in (AL) and numerical choices,
$$
 \|1_{(0,\lambda]}(H)A\Omega\|^2\le C_R(R\lambda)^2\delta
                                  \qquad(0<\lambda\le1/R),
$$
$$
 G_A(s)\le C_R(R/s)^2\delta,\qquad
 D_A(s,d)\le C_R(d/s)(R/s)^2\delta
                                  \qquad(s\ge R).                 \tag{1}
$$
In particular this extends the comparison to large Euclidean times with polynomial decay.

Here is the spectral argument. Let $\mu$ be the energy measure of $w$ and $d\nu(E)=(1-e^{-dE})\,d\mu(E)$. For $1/R\le\lambda\le1/d$, (AL) at $1/\lambda$ bounds $\nu([0,\lambda])$ by $e C_R d\lambda\delta$. For larger $\lambda$ use $\nu([0,\infty))=\delta$. In particular $\mu([\lambda,2\lambda])\le C_R'\delta$ for $\lambda\ge1/R$.

Choose a real even smooth probability density $k$ supported in $[-1/32,1/32]$. Then $g=H^{1/2}\widehat k(RH)w$ satisfies $\|g\|^2\le C_R'\delta/R$ by the preceding bounds, using the linear lower bound on $1-e^{-dE}$ below $1/R$ and rapid decay above it. The real spatial autocorrelation of $g$ is supported in $|\mathbf x|\le 3R$. Indeed at separations $|\mathbf x|>3R$ the two time-averaged self-adjoint observables commute even after small relative time shifts. Differentiating the imaginary part of their vacuum pairing gives the asserted vanishing. Fourier inversion bounds the density of the symmetrised spatial momentum measure by $C R^3\|g\|^2$. The forward cone gives
$$
 \|1_{[0,\lambda]}(H)g\|^2\le C(R\lambda)^3\|g\|^2 .
$$
Since $|\widehat k|$ is bounded below on $[-1,1]$, this yields $\nu([0,\lambda])\le C_R' d R^2\lambda^3\delta$ for $\lambda\le1/R$. Dividing by the weight on dyadic intervals tending to zero gives the claimed bound on $\mu$. The two polynomial bounds for the distribution functions remain true, with enlarged constants, above $1/R$ by the earlier estimates. Integration against $s e^{-s\lambda}\,d\lambda$ proves (1).

## Full (AL) in conformal vacuum nets

Consider a nontrivial four-dimensional conformal vacuum net with the geometric modular action of the two time cones. The geometric input is [Brunetti, Guido and Longo, §1 and Theorem 2.3(ii)](https://arxiv.org/pdf/funct-an/9302008#page=15), including their [identification of the cone flow](https://arxiv.org/pdf/funct-an/9302008#page=9). For a concrete four-dimensional example see [Longo, Morinelli, Preta and Rehren, §4, on the Maxwell net](https://arxiv.org/pdf/1806.04967#page=16). We give the estimate directly for bounded operators in the net.

Write $V(t)$ for the vacuum-preserving dilation by $e^t$. Then
$$
       V(t) H V(-t)=e^t H,\qquad V(t) M_r V(-t)=M_{e^t r}.
$$
As soon as $H$ has a positive spectral value, all its positive multiples also belong to the spectrum. Thus the Hamiltonian has no positive gap above the vacuum.

### Orthogonality under dilations

Take any $A=A^*\in\mathcal C_{R,d}$. For $0<b\le d$ smear $A-\omega(A)$ in real time with $b^{-1}k(\cdot/b)$ to obtain $B$. Put
$$
            q=B\Omega=\widehat k(bH)w,\qquad z=H^{1/2}q .
$$
By time covariance $B\in M_{R+2d}\cap M_{R-2d}'$. For $t<-5d/R$ the dilated outer cone lies strictly inside $O_{R-2d}$, since $\log((R+2d)/(R-2d))<5d/R$. Thus $\langle q,U(u)V(t)q\rangle$ is real for $u$ in a neighbourhood of zero. Differentiate at zero, use $H^{1/2}V(t)=e^{-t/2}V(t)H^{1/2}$, and use evenness of the real autocorrelation to obtain
$$
             \operatorname{Re}\langle z,V(t)z\rangle=0
                         \quad (|t|>5d/R).
$$
Consequently
$$
       \left\|L^{-1}\int_0^L V(t)z\,dt\right\|^2
                      \le \frac{10d}{RL}\|z\|^2 .                 \tag{2}
$$
This follows by integrating the real autocorrelation over the square of side $L$.

### The variation of a heated vector under a small dilation

Let
$$
 F(s)=\|T(s/2)z\|^2,\qquad M=\sup_{0<s\le R}s F(s)<\infty .
$$
We will show, for $0<s\le R$ and $|t|\le c s/R$,
$$
     \|T(s/2)(V(t)-1)z\|\le C (R/s)|t|\sqrt{M/s}.                  \tag{3}
$$
The normalisation by $M$ permits absorption at the end.

The cone containing $B$ lies in the future cone with tip $-2R$ on the time axis and in the past cone with tip $2R$. For $a=-2R,2R$ write $V_a(t)=U(a(1-e^t))V(t)$. These are the dilations fixing the respective tips. The modular groups are $V_a(\mp 2\pi t)$, with opposite signs for the two cones. The signs and the action of the modular conjugations $J_a$ on translations follow from [Borchers' relations, Theorem 2.2 here](https://arxiv.org/pdf/1807.04707#page=6), using positive time translations on the future cone and negative ones on the past cone. In particular $J_a H J_a=H$ by antiunitarity.

Since $B$ is self-adjoint, Tomita's identity gives $\Delta_a^{1/2}q=J_a q$. The vector $V_a(\zeta)q$ therefore has a bounded analytic continuation in a strip of width $\pi$, above or below the real axis respectively, with other boundary $V_a(t)J_a q$. On either edge the squared norm of
$$
          Y_a(\zeta)= e^{\zeta/2}H^{1/2}T(s/4)V_a(\zeta)q
$$
is $F((s/2)e^{-t})$, $t=\operatorname{Re}\zeta$. This is bounded by $2e^{|t|}M/s$ using monotonicity when the argument exceeds $R$. Apply the strip maximum principle to $e^{-\zeta^2}Y_a(\zeta)$. The heat multiplier is bounded and the extra scalar controls growth at both ends. Hence $\|Y_a(\zeta)\|\le C\sqrt{M/s}$ on the half-disc $|\zeta|<1/2$ on the corresponding side.

On $|\zeta|<c_0 s/R$ the operator $T(s/4)U(-a(1-e^\zeta))$ is bounded by one for sufficiently small numerical $c_0$, since the imaginary displacement has magnitude less than $s/4$. Multiplying $Y_a$ by this operator gives $T(s/2)V(t)z$ on the real diameter. The two continuations glue across it by continuity and Morera's theorem. Cauchy's estimate on the smaller disc gives (3), with $c=c_0/2$.

### The comparison

Choose $L=\epsilon s/R$ with $\epsilon<c$. Average (3) on $[0,L]$ and use (2) and contractivity of $T(s/2)$ to get
$$
              \sqrt{s F(s)}
                \le \sqrt{10d/\epsilon}\,\|z\|+C\epsilon\sqrt M .
$$
Fix $\epsilon$ so $C\epsilon<1/2$ and take the supremum. This proves $F(s)\le C'(d/s)\|z\|^2$, uniformly in $b,R,d,A$. Integrating in $b$ from zero to $d$ by positivity gives the same comparison with spectral weight
$$
             \int_0^d E|\widehat k(bE)|^2\,db
               =\int_0^{dE}|\widehat k(v)|^2\,dv
               \asymp 1-e^{-dE}.
$$
The constants are numerical for fixed $k$. This is (AL) on the entire relative commutant, with a constant independent even of $R$. Taking the real and imaginary parts gives the symmetrised version for arbitrary bounded $A$.

### Even a single local correlation can detect arbitrarily small energies

In the conformal example let $A$ be any nonscalar bounded self-adjoint local observable. Its centred vector $w$ is nonzero by separation and has no vacuum component. Write $Q_\lambda=1_{[0,\lambda]}(H)$. If $Q_\lambda w=0$ for some $\lambda>0$, choose a future cone containing the localisation of $A$, with tip $a$ on the time axis. Then
$$
        Q_{\lambda/2}V_a(t)w=V_a(t)Q_{e^t\lambda/2}w=0
                         \qquad (|t|<\log 2).
$$
The one-sided strip analyticity used above applies directly to $w$. By reflection of each scalar matrix element across the zero interval and analytic uniqueness, the equality holds for every real $t$. Taking $t\to+\infty$ in the norm of the right hand side gives $w=0$, a contradiction. Thus for each $m>0$,
$$
              G_A(s)\ge e^{-ms/2}\|Q_{m/2}w\|^2 ,
                  \qquad \|Q_{m/2}w\|^2>0 .
$$
This excludes an $O(e^{-ms})$ upper bound even with an observable-dependent constant. It applies in particular to nontrivial observables in small double cones in the layer at a fixed $R,d$.

The dilation symmetry was used to exhibit a class of gapless nets satisfying (AL). This excludes an inference of a mass gap from (AL) and the general vacuum net properties alone. A proof specific to Yang–Mills would need further dynamical information.
