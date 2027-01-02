# Which energy weights work for a separated joint insertion

There is a sharp threshold for [(9) of the joint energy transfer](../10-Time-faces/YM4_Joint_Energy_Transfer.md#undifferentiated-input-and-simultaneous-shifts-of-the-insertions). Let $\Phi\colon[0,\infty)\to[0,\infty)$ be finite and nondecreasing. Use $0<a,s\le\rho$, $w=B1$ for a Hermitian kernel in $O_\rho$, and finitely many kernels $Y_j$ there with
$$
    \sum Y_j^*Y_j\le1,\qquad \sum Y_jY_j^*\le1,\qquad
               Y_j B(t)=B(t)Y_j\quad (|t|\le a).
$$
In each selected Wilson vacuum, the estimate
$$
  \boxed{\displaystyle
      \sum_j K_s(Y_j w,Y_j w)\le
                C_\Phi\langle w,e^{-2\Phi((as/\rho)H)} w\rangle}   \tag{1}
$$
holds uniformly in these data **if and only if**
$$
                        \int_1^\infty\frac{\Phi(u)}{u^2}\,du<\infty .        \tag{2}
$$
In the failure direction even fixed lengths, one insertion and centred inputs from the original two-sided spherical problem suffice for a counterexample. In particular the rate $u/\log(e+u)$ fails, while $u/\log^{1+\epsilon}(e+u)$ works for every $\epsilon>0$ after any monotone adjustment on a compact interval. The threshold is for suppression of the **incoming high energies**. The low-energy comparison in (AL) is a different assertion.

## The positive result

By monotonicity (2) implies $\Phi(u)=o(u)$ and $\sum_{j\ge0} 2^{-j}\Phi(2^j)<\infty$, using the integrals on successive dyadic intervals. We give the weight construction for any fixed $0<\beta<1$, allowing $\beta$ as close to one as needed. Form an infinite convolution of normalised centred interval densities of half-length $2^{-j}$, using
$$
           m_j=\left\lceil C_1(\Phi(2^{j+6})+2^{j\beta}+1)\right\rceil
$$
copies at index $j$. Take all $j\ge j_0$ with $j_0$ large enough that $\sum_{j\ge j_0} m_j 2^{-j}<1/16$. The sum of the corresponding independent bounded variables converges absolutely. Its law has Fourier transform the product of the sine ratios. On $2^j\le |u|\le 2^{j+1}$ the factors at that index are bounded by $\sup_{1\le v\le2}|\sin(v)/v|<1$. Thus the normalised squared modulus $k$ of the transform is a probability density with inverse transform supported in $[-1/8,1/8]$ and
$$
              k(u)\le C\exp[-8\Phi(16|u|)-c|u|^\beta].
$$
Choose $C_1$ large first. Bounded arguments are absorbed into the constant, and integrability and continuity at zero justify the normalisation. This construction can make the support arbitrarily small and the two constants inside $\Phi$ and in front of it arbitrarily large.

Use the [sine-ratio filters](YM4_Wilson_Transfer.md#a-real-time-filter-and-its-two-different-vacuum-sizes) with this $k$ and support parameter one, in the variable $u=aH$. For $u\ge0$ the negative-frequency tail in (4) of that calculation now has the additional factor $e^{-4\Phi(4u)}$. For $u>8L$ the positive-frequency tail also has this factor. Both statements follow by integrating the displayed bound on $k$ beyond at least $u/2$ and keeping the sine-ratio gain when applicable. Let $W=\|e^{-\Phi((as/\rho)H)}w\|$. In the proof of (9) of the joint energy transfer, the two estimates become
$$
     \|\xi_L\|\le C e^{\Phi(8sL/\rho)} W,\qquad
     \|\eta_L\|\le C e^{-c L} W .
$$
The adjoint estimate still uses the common real commutation interval. Since $\Phi(u)=o(u)$, the interpolation estimate on $Q_{c_1 L/\rho}\xi_L$ gives $C e^{-c_2L}W$ for $c_1$ small enough. Combine all filters up to $\rho/s$ first as before. On the higher dyadic levels the cost from the remaining energy range after heat $s/2$ is bounded by
$$
                  C e^{-c_1sL/(2\rho)+\Phi(8sL/\rho)} W .
$$
It sums uniformly. This proves (1).

For the [singular Wilson word result](YM4_Wilson_Transfer.md) at fixed geometry one may likewise use $W=\|e^{-\Phi(H)}w\|$ when (2) holds. Take $\beta>\alpha$ in the construction with support parameter chosen for the time margin. In (6) there the growing exponent in $L$ is now $C L^\alpha+\Phi(8L)$ and the negative exponent is still $-c L$. These bounds follow by using the supremum of the weight on $u\le8L$ and the pointwise tail on $u>8L$ before taking norms on energy intervals. One may increase the argument constants in the construction to accommodate the external block endpoints. Thus (7) there still holds, and (1) there has exponent $C(1+j)^\alpha+\Phi(C'(1+j))$. This is sublinear, so the heat and analytic continuation conclusions survive unchanged.

## Failure when the integral diverges

Fix a small double cone strictly in the open layer of width $d$ at the prescribed radius $R$. Choose a centred nonzero Hermitian column $b_0$ from a bounded kernel there, allowing small real time shifts. Its existence follows from [nontriviality and vacuum separation in the Wilson reconstruction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1473). We can take a fixed Hermitian contraction $Y$ in a strictly separated exterior cone such that
$$
                             \langle Y1,b_0\rangle\ne0.           \tag{3}
$$
Indeed if all sufficiently distant translates of the original kernel gave zero, including a small open time margin, the corresponding vacuum two-point function would vanish there. Positive-energy uniqueness first in time, then spatial analyticity at positive heat, would give zero at zero spatial displacement and positive heat. This contradicts $b_0\ne0$. Rescale the chosen translate. Enclose all these fixed assignments in some $O_\rho$, fix $s>0$ within the stated range, and choose $a>0$ small enough for the separation. The inputs from the small cone, including a smaller open interval of time displacements of $b_0$, satisfy both original spherical conditions by the two spacelike margins.

Suppose (1) held even on this family and its real linear span. The vacuum component on the left gives
$$
      |\langle Y1,w\rangle|\le C\|e^{-\Phi(cH)}w\|,\qquad c=as/\rho>0 .
$$
On the real span the pairing is real. Real Hilbert duality therefore gives a single vector $z$ with
$$
       \langle Y1,U(t)b_0\rangle
              =\operatorname{Re}\langle z,e^{-\Phi(cH)}U(t)b_0\rangle
$$
on a real interval around zero. Both functions are Fourier transforms of finite complex measures. The first has support in the nonnegative frequencies without a zero atom. The second has conjugate reflection symmetry and its variation above $u>0$ and below $-u$ is bounded by $C e^{-\Phi(cu)}$ by spectral Cauchy–Schwarz. Thus the difference measure has the latter bound on its **negative** tail and its Fourier transform vanishes on an interval.

Apply the one-sided Levinson gap theorem to the reflected difference measure, as stated and proved in [Poltoratski, Theorem 7, §4.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v178-n3-p04-p.pdf#page=14). Divergence in (2) is unchanged by the fixed rescaling $c$ and makes the logarithm of the tail nonintegrable with Poisson weight. The difference measure must vanish. But a conjugate-symmetric measure supported on the positive half-line without a zero atom is zero. This contradicts (3) and proves necessity. In particular one cannot put even a single fixed positive heat time in the input norm of (1).

## Necessity for the actual sharp insertion

The threshold also holds with $Y$ replaced by a single fixed, sufficiently small **divided Wilson square** outside the sphere, in a nonzero Hermitian combination, and the left side interpreted as in [(2) of the Wilson word estimate](YM4_Wilson_Transfer.md#the-estimate). Fix the positive heat on the output. The estimate under (2) was proved above. For necessity it suffices to use the vacuum component after that heat.

Choose the square small enough that a translated copy with a short Gevrey time smearing fits in a cone strictly in the layer. Write $c$ for the collection of energy blocks of the Hermitian combination, with nonzero part off the vacuum. Such a combination exists by the [small-square second difference](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L889). Choose a real even compact Gevrey time function $f$ whose transform is nonnegative and positive on a bounded interval where the centred square has nonzero weight. One can use the autocorrelation of a sufficiently short real approximate identity. Write $b(x)$ for the centred column of the smeared square translated from the exterior position by spatial displacement $x$.

For all $x$ in an open set putting the copy strictly in the layer and all sufficiently small $t$, the vacuum value is the real scalar
$$
                  F_x(t)=\sum_{j\ge0}\langle P_j c,U(t)P_j b(x)\rangle .
$$
Here an optional conjugation of the initial vacuum pairing has been taken to put the frequencies on the positive side. The series is absolutely convergent as a sum of Fourier measures by the block growth and strictly faster Gevrey decay. The equality for the unbounded smeared copy follows first for a regulator on the exterior square by ordinary vacuum pairing and commutation. Use bounded Hermitian spectral truncations of the smeared copy, subtracting the means, to apply the assumed bound. One may take the self-adjoint parts of bounded polar truncations of the closed smeared field, since its adjoint agrees with it on the vacuum. The truncations are assigned in the same cone by the graph prescription. They converge on the vacuum. The uniform estimate already proved under (2), used just with a fixed weight such as $\Phi(u)=u^{1/2}$ on the **differences** of truncations, gives uniform Cauchy convergence of the regulated output scalars as the exterior time width shrinks. Thus the proposed stronger bound passes to $b(x)$ as well. The argument applies also to finite real combinations of its small time translates.

At least one of these real-interval scalars is nonzero. If all vanished, positive-energy uniqueness in time and spatial analyticity at positive heat would imply vanishing at $x=0$ and positive imaginary time. There the scalar is strictly positive by the choice of $f$ and centring. Recentring the time function slightly if needed gives a fixed copy with nonzero pairing. Now the same Riesz argument and one-sided gap theorem apply to $F_x$ with its finite positive-frequency measure. They contradict any divergent integral in (2). All spatial displacements used in the actual sharp products retain the separation. Evaluation at $x=0$ uses just the heated spectral sum to establish nonvanishing.
