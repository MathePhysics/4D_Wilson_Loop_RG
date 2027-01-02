# A scalar cancellation at small Wilson loop scales in four dimensions

This estimate is for a prescribed radius in an ergodic Wilson vacuum. It uses the two membership conditions on the central projection at different spatial positions. It gives a cancellation for shrinking probes. The last section spells out why the estimate does not yet prove factoriality.

## Statement

Use the notation of [Proposition 37](../../../FACTORIALITY_4D.md#L2066). Let $p\in M_R\cap M_R'$ be a projection, $z=(p-\omega(p))\Omega$, and $T(s)=\exp(-sH)$. For a vector $v$ write
$$
 D_s(v)=\operatorname{Re}\langle z,H T(s)v\rangle .
$$
For a self-adjoint smooth observable $X$ and $v=X\Omega$ this is precisely $\operatorname{Im}\langle T(s)p\Omega,i[H,X]T(s)(1-p)\Omega\rangle$. Indeed the diagonal term is real and $i[H,X]\Omega=iH v$.

Let $B$ be a bounded spatial window, $r_j=r_0 M^{-j}$ for $j\geq0$, $M\geq 2$, and $h$ a real even smooth probability density supported in $(-1,1)$. For each $r=r_j$ and $x\in B$ choose a measurable family of vectors
$$
 v_{r,x}\in K(M((0,x)+O_r)),\qquad \|v_{r,x}\|\leq 1,
 \qquad K(N)=\overline{N_{\rm sa}\Omega}^{\,\mathbb R}.
$$
For a single translated probe one takes $v_{r,x}=U(0,x)v_r$. The estimate allows the observable to depend on position. Write
$$
 w_{r,x}=(1-\cos(rH))\widehat h(rH)v_{r,x}.
$$
This is a real time smearing of the value at the centre minus the mean of the values one time step to either side. Then
$$
 \boxed{\displaystyle
 \sum_{j\geq0}\left[
   \frac{1}{r_j^2}\int_B\int_0^\infty
           |D_s(w_{r_j,x})|\,ds\,d^3x
 \right]^2\le C_{R,B,r_0,h}\|z\|^2 .}                              \tag{1}
$$
There is no energy moment of $p\Omega$ in the bound. In particular,
$$
 \lim_{j\to\infty}\frac{1}{r_j^2}
     \int_B |\operatorname{Re}\langle z,w_{r_j,x}\rangle|\,d^3x=0 .
$$
This follows by integration of the spectral multiplier and uniqueness of the vacuum. There is also a bound with the same form of right hand side and the same scale weights for $\widehat h(rH)v_{r,x}$ without the second difference if the heat integral is restricted to $0<s<r$.

## The local energy form

Let $k$ be the autocorrelation of $e^{-t}1_{(0,1)}(t)$, so that it is real, even and supported in $[-1,1]$, with
$$
 m(u)=\widehat k(u)=\frac{1+e^{-2}-2e^{-1}\cos u}{1+u^2}
             \asymp(1+|u|)^{-2}.
$$
For $\rho\ge r$ put $u_x=H^{1/2}m(\rho H)v_{r,x}$. The real Gram kernel $\operatorname{Re}\langle u_x,u_y\rangle$ vanishes for $|x-y|>2(r+\rho)$. Indeed the imaginary pairing of $v_{r,x}$ with the time translates of $v_{r,y}$ vanishes for $|t|\leq2\rho$ at this separation by locality. Integrating it against the derivative of the rescaled convolution $k*k$ gives the assertion. This uses only the definition of the real local spaces and an integrable derivative. It is the vector form of [equation (53)](../../../FACTORIALITY_4D.md#L1087).

For all $\rho\ge r$ the diagonal bound is
$$
                         \|u_x\|^2\le C r^2\rho^{-3}.             \tag{2}
$$
Fix $x$ and denote the joint energy and momentum measure of $v_{r,x}$ by $\mu$. Take $\rho=r$ first and translate this one vector spatially by $a$. The real Gram function has support in $|a|\leq4r$ and absolute value at most $C/r$. Its Fourier measure, the spatial symmetrisation of the momentum marginal of $E m(rE)^2\,d\mu$, therefore has density bounded by $Cr^2$. For $0<L\leq 1/r$, $m(rE)$ is bounded below on $[0,L]$. The forward cone condition gives
$$
 \mu(0<E\le L)
 \le Cr^2 \int_{|\mathbf k|\le L}|\mathbf k|^{-1}\,d^3\mathbf k
 \le C' r^2 L^2 .
$$
The weighted momentum measure has no atom at $\mathbf k=0$, and the vacuum component is killed by $H^{1/2}$. For $L>1/r$ the last bound follows by increasing the constant. Integrate $E m(\rho E)^2$ up to $1/\rho$, then on the intervals $[2^n/\rho,2^{n+1}/\rho]$, $n\ge0$. Their contributions are at most $Cr^2\rho^{-3}2^{-n}$, proving (2).

## Where both memberships enter

Let $g$ be a real even smooth kernel supported in $[-C_0\rho,C_0\rho]$ with
$$
 \sup_{0\le l\le 4}\rho^{l+1}\|g^{(l)}\|_\infty\le b .
$$
For $v=v_{r,x}$ set $F_g(x)=\operatorname{Re}\langle z,H\widehat g(H)v\rangle$. This equals the pairing of $-g'$ with $\operatorname{Im}\langle z,U(t)v\rangle$. If $|x|<R-r-C_0\rho$ the translated observable is inside $O_R$, so $p\in M_R'$ gives zero. If $|x|>R+r+C_0\rho$, it is spacelike to $O_R$ and $p\in M_R$ gives zero. Thus $F_g$ is confined to a set $S$ in $B$ of volume at most $C_{R,B,C_0}\rho$. This conclusion would fail for the exterior projection of (102).

Write
$$
 a_\rho=\|(\rho H)^{1/2}(1+\rho H)^{-2}z\|,\qquad
 z_g=H^{1/2}\frac{\widehat g(H)}{m(\rho H)}z .
$$
Four integrations by parts give $\|z_g\|\le C b\rho^{-1/2}a_\rho$. Since $F_g(x)=\operatorname{Re}\langle z_g,u_x\rangle$, choose $\epsilon(x)$ to be its real sign on $S$. The support of the real Gram kernel and (2) give
$$
 \left\|\int_S\epsilon(x)u_x\,d^3x\right\|^2
   \le C |S|\rho^3 r^2\rho^{-3}\le C\rho r^2.
$$
It follows that
$$
                   \int_B |F_g(x)|\,d^3x\le C b r a_\rho.         \tag{3}
$$
On the full dyadic sequence $\rho=2^n r$ the squared $a_\rho$ sum to at most $C\|z\|^2$ by spectral integration. We will also use this bound on the geometric sequence $\rho=2^n r_j$ at fixed $n$, uniformly in $n$, since $M\ge2$.

## The whole heat integral

Write $P_s(t)=s/(\pi(s^2+t^2))$, $h_r(t)=r^{-1}h(t/r)$, and $\Delta_r f(t)=f(t)-(f(t-r)+f(t+r))/2$. The time kernel for $D_s(w_{r,x})$ is
$$
                            g_{s,r}=\Delta_r(P_s*h_r).
$$
Use an even smooth partition of unity in time with a central piece on $|t|\leq 8r$ and the other pieces on $|t|\asymp\rho=2^n r$, $n\ge1$, supported where $|t|\ge4r$. For example start with an even cutoff equal to one on $[-4,4]$ and zero outside $[-8,8]$ and take successive differences of its dilates. Derivatives of order $l$ of the partition cost $C_l\rho^{-l}$. Let $b_{s,r,\rho}$ be the maximum of the scaled derivative norms used in (3) for the corresponding piece. Then
$$
                   \int_0^\infty b_{s,r,\rho}\,ds\le C r^2/\rho . \tag{4}
$$
On the central piece with $s\le r$ use derivatives of $h_r$ and $\|P_s\|_1=1$. With $s>r$ use the second difference as two derivatives times $O(r^2)$. On the other pieces the same two derivatives are available at every $s$. More explicitly the unpartitioned derivative of order $l$ there is at most $C_l r^2 s/(s+\rho)^{4+l}$ because all the shifts are at most $2r$. Multiplication by the partition and integration in $s$ give (4). For the version without the second difference, on the outer pieces use $C_l s/(s+\rho)^{2+l}$ and integrate only to $r$.

For fixed $r,s$ the partition converges in the norm of integrable functions with one integrable derivative, hence in the bounded spectral multiplier $H\widehat g(H)$. By (3)–(4) the absolute integral divided by $r^2$ is bounded by
$$
                         C\sum_{n\ge0}2^{-n}a_{2^n r}.
$$
Minkowski's inequality for the sequence in $j$ proves (1).

## Removing the additional time smearing

The little-oh conclusion holds for the actual bounded graph observables and for the original Gevrey columns without the further convolution by $h_r$. In fact for any $r\downarrow0$,
$$
 \begin{aligned}
  \int_B\int_0^r |D_s(v_{r,x})|\,ds\,d^3x&=o(r^2),\\
  \int_B\int_0^\infty |D_s((1-\cos(rH))v_{r,x})|\,ds\,d^3x&=o(r^2).
 \end{aligned}                                                       \tag{5}
$$
The first bound holds also for input localisation radius $2r$ and any fixed vacuum norm bound. This handles the second integral up to heat $r$ by isotony. Above $r$ the proof of (4) works directly with $\Delta_r P_s$. After division by $r^2$ the bound is $C\sum_{n\ge0}2^{-n}a_{2^nr}$, which tends to zero by dominated convergence.

For the first bound divide $0<s\le r$ into intervals $\rho/2<s\le\rho$ with $\rho=2^{-k}r$, $k\ge0$. Partition the Poisson kernel in real time starting at width $\rho$ instead of $r$. At width $\ell=2^n\rho$ the scaled derivative bound is $b\le C\rho/\ell$, by differentiating $P_s$. For a given $\ell$ the integrated cost after summing over $\rho\le\min(\ell,r)$ is therefore at most $C\min(\ell,r)^2/\ell$. For $\ell\ge r$ this again gives the preceding convergent sum by (3), allowing a fixed enlargement in (2).

For $\ell<r$ the spatial support of the pairing is in a common set $S_r$ of volume at most $Cr$. Define
$$
 b_{\ell,x}=\|(\ell H)^{1/2}m(\ell H)v_{r,x}\|,
 \qquad
 \sum_{\ell<r} b_{\ell,x}^2\le C
$$
on this dyadic sequence. Here the real Gram kernel vanishes at distances above $C r$, with diagonal $b_{\ell,x}^2/\ell$. By Cauchy–Schwarz for its entries and $2uv\le u^2+v^2$, the squared norm of the signed integral in the proof of (3) is at most
$$
                   C r^3\ell^{-1}\int_{S_r} b_{\ell,x}^2\,d^3x .
$$
The other vector has norm bounded by $C b\ell^{-1/2}a_\ell$. Use the integrated cost $C\ell$ and Cauchy–Schwarz in $\ell$. All the widths below $r$ together contribute at most
$$
 C r^{3/2}\left(\sum_{\ell<r}a_\ell^2\right)^{1/2}
             \left(\int_{S_r}\sum_{\ell<r} b_{\ell,x}^2\,d^3x\right)^{1/2}
 \le C' r^2\left(\sum_{\ell<r}a_\ell^2\right)^{1/2}.
$$
The final sum tends to zero since its spectral integrand is bounded by $C\min(1,rE)$. This proves (5). The argument never removes the original Gevrey smearing needed to define a Wilson loop insertion.

## Application to the divided insertions

Take a nontrivial character admitted by the reconstruction and the native elementary squares of side $a_j=uL^{-j}$ at sufficiently late levels. Work with the divided correlations with their [level-dependent normalisation](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L131), taking the cutoff and period limits and then the [ergodic state selection](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). In particular the [square difference](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L898) is strictly positive at late levels in each ergodic vacuum. Thus the vacuum spectral measure of the insertion has nonzero weight at positive energies. No vector at sharp time zero is required.

Smear in rest time with a real compact Gevrey function supported in $(-a_j,a_j)$ with nonvanishing transform on the real line. One can add the autocorrelations of two real bumps obtained by rescaling the same bump of nonzero integral. Choose their scale ratio outside the countable set of ratios of nonzero real Fourier zeros and keep the supports sufficiently small. At least one Hermitian part of the smeared insertion has nonzero centred vacuum column. By the [assignment](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1320), $r_j=4a_j$ suffices after centring the square. Divide this column by its own vacuum norm. Affiliation and bounded polar truncation place it in the indicated real local space. Equivalently one can use a nonconstant bounded Hermitian graph observable of the same region. All constants in (1) are independent of the character and level once the columns have norm at most one. The additional smooth time smearing in (1) may be taken Gevrey of the same order. For the unbounded insertions the diagonal pairing is real on the positive-heat domain by the [energy block bounds](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). This takes the real-time boundary values at fixed level before summing over levels.

The estimate does not apply to a fixed macroscopic $X$ at all shrinking radii. The second difference vanishes quadratically at low energy. Without that difference the long-time pieces for $\rho\gg r$ would cost order $\rho$ in (4) if integrated over all $s$. The proof therefore leaves the low-energy contribution for an undifferenced fixed interior observable unresolved.
