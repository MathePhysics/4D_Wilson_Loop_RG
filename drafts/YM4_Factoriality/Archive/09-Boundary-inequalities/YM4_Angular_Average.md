# Averaging the correlations for tangent directions

All generators below are transforms of the selected divided Wilson correlations. Use [the kernel prescription](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) and the [two-reflection identity (82)](../../../FACTORIALITY_4D.md#L1656). The argument uses the signs of both boost frequencies. The directions are averaged with probability area measure on $S^2$.

## The inequality

Take a Hermitian column $w$ assigned in $O_\rho$ or in its real closed column space. Let $K_n$ be the boost along $n$ in the convention $B_n(t)(H\pm P_n)B_n(-t)=e^{\pm t}(H\pm P_n)$, and put
$$
                G_n=\rho H-K_n .
$$
Thus $e^{itG_n}$ is the boost of rapidity $-t$ based at $\rho n$. For $0<\theta\le1$ allow **any** columns $y$ with $\|y\|\le1$ obeying
$$
             \operatorname{Im}\langle w,e^{itG_n}y\rangle=0
                               \qquad (|t|\le\theta).             \tag{1}
$$
Then
$$
 \boxed{\displaystyle
       \int_{S^2} \sup_y |\langle w,y\rangle|^2\,d\sigma(n)
              \le C\langle w,(1+\theta\rho H)^{-1}w\rangle .}    \tag{2}
$$
The proof gives a measurable majorant if a restricted family in the supremum is used. With the full family the supremum is the squared real distance from $w$ to the real span of $i e^{-itG_n} w$ with rational $t$ in the interval, hence measurable.

Here is an application to the [two-sided columns (3)](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) at $(R,d)$. Take $d\le b\le a/8$ and $a\le R/4$. For each direction allow all joint Hermitian probes in
$$
       (0,a n)+O_{R-a-4b},\qquad
       \text{the commuting family for }(0,-a n)+O_{R+a+4b}.
$$
Specifically take their bounded generated kernels and the real closure of the Hermitian columns, allowing both sides in one probe. Denote the unit ball of this space by $\mathcal Y_n$. Write $v=a_{\rm in}1-\omega(a_{\rm in})1$ for the centred input and let $k$ be a fixed real even smooth function supported in $(-1/4,1/4)$. Then
$$
 \boxed{\displaystyle
   \int_{S^2}\sup_{y\in\mathcal Y_n}
     |\langle ibH\widehat k(bH)v,y\rangle|^2\,d\sigma(n)
       \le C_k\frac b a \,[K_0(v,v)-K_b(v,v)] .}                 \tag{3}
$$
There is no bound on probe kernel norms, number of factors, or size of the exterior region. In particular the interior radius can tend to $R$ with $b/a\to0$. Formula (3) is a bound on the whole joint projection in each direction.

Indeed $w=ibH\widehat k(bH)v$ is a real differentiated average of width $b/4$ with the two conditions at width $2b$. Take $\rho=R+2b$ and $\theta=a/(16R)$. For the boosted interior cone, both tips still have positive spatial coordinate along $n$, with times of their original signs. At the two tips the spatial coordinate plus absolute time is
$$
                         \rho-6b e^{\pm t}<R-2b.
$$
For the exterior check the inverse boost of $O_\rho$. Its two tips have normal coordinate $\rho(1-e^{\pm t})$ and absolute time $\rho e^{\pm t}$. Their spatial coordinates remain above $-a$ so the sum measured from $-a n$ is $\rho+a<R+a+4b$. Thus the original crossing applies to every boosted probe including joint products. This gives (1). Use (2) and
$$
    \frac{(bE)^2|\widehat k(bE)|^2}{1+\theta\rho E}
                      \le C_k\frac b a(1-e^{-bE})
$$
to get (3). In the notation of the [largest signal scale](YM4_Rescaled_Boosts.md) the same left side is at most $C_k(b/a)D(v)^2$, with $D(v)=\sup_l\|\mathbf1_{[l,2l)}(H)v\|$, by summing the multiplier over dyadic bands before the last inequality.

## A signed frequency weight

First we prove for $T\ge1$
$$
   \int_{S^2}\|\mathbf1_{[-T,T]}(G_n)w\|^2\,d\sigma(n)
       \le C\langle w,(1+\rho H/T)^{-1}w\rangle .                \tag{4}
$$
Equation (82) in the wedge on the inner side of the tangent plane gives $e^{-\pi G_n}w=J_n w$ with $J_n G_n J_n=-G_n$. Thus for the spectral measure $\nu_n$ on $w$,
$$
                  d\nu_n(-r)=e^{-2\pi r}\,d\nu_n(r),\qquad r>0.   \tag{5}
$$
Both the exponential domain and equality pass to the real closure by closedness.

Fix an arbitrarily small numerical $t_0>0$ to be specified in the local group calculation. Use a real even smooth function $\phi$ of integral one supported sufficiently close to zero, and set
$$
       c=\frac{\int|\widehat\phi|^2}{\int x^2|\widehat\phi(x)|^2\,dx},
       \qquad m(x)=(1-cx^2+2cx^3)|\widehat\phi(x)|^2 .
$$
By rescaling we have $0<c\le1/4$, $|\widehat\phi|\ge1/2$ on $[-1,1]$ and $m(x)=\int \alpha(t)e^{itx}\,dt$ with $\alpha$ smooth supported in $(-t_0,t_0)$. The integral of $m$ vanishes, so $\alpha(0)=0$. But for $x\ge0$,
$$
 \frac{m(x)+e^{-2\pi Tx}m(-x)}{1+e^{-2\pi Tx}}
        =(1-cx^2+2cx^3\tanh(\pi Tx))|\widehat\phi(x)|^2
        \ge c_1\mathbf1_{[0,1]}(x).
$$
For $x\ge1$ use $\tanh(\pi Tx)>1/2$. By (5) it therefore suffices to bound the quadratic form on $w$ of
$$
  \mathcal T_T=\int T\alpha(Tt)
                      \int_{S^2}e^{itG_n}\,d\sigma(n)\,dt .       \tag{6}
$$
The vanishing at $t=0$ will remove the logarithm in its angular integration.

## The local group calculation

Measure translations in units $\rho$, so the time generator is $E=\rho H$. Work in a fixed small real coordinate neighbourhood of the identity of the Poincare group. In coordinates $x$ use first four translations followed in the group product by three coordinate boosts and three coordinate rotations. Write $X_n$ for the Lie algebra element inducing $G_n$ and $x(t,n)$ for the point $x\exp(tX_n)$. Thus uniformly with derivatives
$$
 x(t,n)=x+t(V_0(x)-\textstyle\sum_{j=1}^3 n_j V_j(x))+O(t^2).
$$
Here $V_0$ is right multiplication to first order by time translation, and the $V_j$ correspond to the boosts. Fix bounds $c_2>0$, $C_2<\infty$ on frequency ratios. On inputs in Euclidean coordinate frequencies
$$
                     \xi_0\ge c_2 N,\qquad |\xi|\le C_2 N ,
$$
the operation
$$
        F\longmapsto \int T\alpha(Tt)\int_{S^2}F(x(t,n))\,d\sigma(n)\,dt
$$
has second-norm bound $C\min(1,T/N)$ on a smaller coordinate ball for $N\ge1$. We may take a smooth frequency cutoff equal to one on this range with slightly larger support satisfying the same conditions with changed constants. The coordinate ball and $t_0$ can be made sufficiently small depending only on the two frequency ratios. An ordinary uniform bound on arbitrary inputs follows by change of variables at fixed $t,n$.

Here are details of the frequency gain. Put $\xi=N\zeta$, so $\zeta$ ranges in a fixed compact set. Insert the coordinate Fourier integral. At $t=0$ the derivative of the phase $x(t,n)\cdot\zeta$ is
$$
                  h(x,\zeta)-q(x,\zeta)\cdot n,\qquad h\ge c_3>0
$$
by the frequency condition and smallness of the coordinate ball. Partition with smooth cutoffs into $|q|<2c_3/3$ and $|q|>c_3/3$. In the former region the time derivative stays bounded below. Integrate by parts once in $t$ using this derivative. The first norms of $T\alpha(Tt)$ and its derivative are $O(1)$ and $O(T)$, and the fixed-time oscillatory operators remaining after the factor $1/N$ have bounded norm as justified below.

In the latter region
$$
         (x(t,n)-x)\cdot\zeta/t=h-q\cdot n+O(t)
$$
is smooth down to zero. As a function on the two-dimensional sphere it has two nondegenerate critical points depending smoothly on the parameters, with Hessian eigenvalues bounded away from zero. On $N|t|\ge1$ the spherical integral is a sum with phases $N(x\cdot\zeta+t\psi_\pm(x,t,\zeta))$ at these two points, amplitudes bounded with any fixed number of parameter derivatives in $x,\zeta$ by $C/(N|t|)$, and a remainder with phase $Nx\cdot\zeta$ obeying the same bounds. Indeed on finitely many parameter patches use smooth Morse coordinates about each critical point. After removing the critical value the phase is a signed definite quadratic form in two variables independent of $x,\zeta$. Polar coordinates and integration by parts in the squared radius give the stated bound also for derivatives of the smooth amplitudes. Off the critical points integrate by parts sufficiently many times in the angular variables, allowing for the specified number of derivatives. For $N|t|\le1$ use the ordinary bound.

For each phase $N S(x,\zeta)$ here, $S=x\cdot\zeta+O(t)$ with uniform derivatives. This also holds for the phases in the time integration by parts. After extracting the indicated scalar bounds the fixed-parameter operators have norm $O(1)$. Indeed the kernel of the operator times its adjoint, with the frequency Jacobian, is bounded by
$$
                       C_k N^{10}(1+N|x-x'|)^{-k}
$$
using integration by parts in $\zeta$. The phase gradient difference has norm at least $|x-x'|/2$ and its derivatives are $O(|x-x'|)$, by taking $t_0$ small and restricting to small convex coordinate patches. Smoothly extend the critical values times a parameter cutoff within each patch if necessary. Integration with $k>10$ proves the bound. This proof applies to Hilbert-valued inputs by expansion in an orthonormal family. Finally
$$
       \int T|\alpha(Tt)|\min(1,(N|t|)^{-1})\,dt
                  \le \frac T N\int\frac{|\alpha(u)|}{|u|}\,du
                  \le C T/N
$$
by $\alpha(0)=0$. This proves the local group estimate.

## Applying the estimate to a Wilson column

We give the frequency justification since the central boosts and the time generator do not commute. Write $W=\|(1+E)^{-1/2}w\|$. Use a real smooth Gevrey partition of order two with $\chi_N(E)=\chi(E/N)$ supported on $N/2\le E\le 2N$ for dyadic $N\ge2$, and a low cutoff. Such a partition follows by differences of a smooth step obtained by integrating a compact bump of order two. Put $w_N=\chi_N(E)w$.

Let $\beta$ be a compact smooth coordinate cutoff of order two equal to one on a smaller ball. In the coordinate chart with the group action $U$ consider
$$
                         F_N(x)=\beta(x)U(x)w_N.
$$
Its norm in the coordinate probability integral with Lebesgue measure is bounded by $C\|w_N\|$. Its Fourier transform outside $\xi_0\ge c_2N$, $|\xi|\le C_2N$ has second norm $\le C N^{-4}W$ for some fixed ratios. Here and below sufficiently large numerical $N$ suffice. The time frequency assertion follows directly since translations occur on the left. After the bounded real boosts the time spectrum of $w_N$ lies in $[cN,CN]$ by the spectral cone, and multiplication by the chart cutoff costs a rapidly decreasing Fourier tail. This uses $\|w_N\|\le C\sqrt N W$. For instance take a product cutoff and apply one-dimensional Plancherel in time first, using the spectral resolution of $E$.

For the upper cutoff the following derivative bounds suffice, for each coordinate $j$ and $k=\lceil 10\log N\rceil$,
$$
                 \|\partial_j^k F_N\|_2\le C_\beta (C N)^k\sqrt N W.       \tag{7}
$$
We detail the constants. First for $z=w$ or a bounded Lorentz transform thereof the projected boost orbit in any direction has
$$
 \|\mathbf1_{[0,C_4 N]}(E) B_e(\zeta)z\|
       \le C\sqrt N W\,\exp(C N|\operatorname{Im}\zeta|),
                                  \qquad |\zeta|\le c_4 .         \tag{8}
$$
Use the two translated wedge strips as in [the estimate (AY)](YM4_Boundary_Correlation.md#high-total-angular-momenta-of-the-full-observable). The bounded initial transforms of $w$ fit in a ball of radius $C\rho$, and $(1+E)^{-1/2}$ on them costs at most $C W$. On the real and reflected edges with real rapidity $t$ the cutoff costs at most $C\sqrt N e^{|t|/2} W$, since only input energies up to $C_4 N e^{|t|}$ enter. Wedge reflections preserve the energy, including for translated origins. Multiply by $e^{-\zeta^2}$ to apply the strip principle and undo the translation on the cutoff. Its imaginary part costs $\exp(CN|\operatorname{Im}\zeta|)$ on the small disc, giving (8) by gluing the two sides.

In a boost coordinate, the group factors to its right transform the starting vector to $z$ and the cutoff to $\chi(E'/N)$, with $E'$ a transformed energy. At the variable real boost move the cutoff to the left of that boost. It is now a function of a boundedly transformed energy and is supported below $C_4 N$ in $E$, choosing $C_4$ fixed sufficiently large. Its derivatives of orders $j\le k$ cost $(C k^2)^j$ by the Gevrey bound and the analytic hyperbolic coefficients on this cutoff. The projected boost in (8) has derivatives through $k$ bounded by $C\sqrt N W(CN)^j$ by taking circles of radius proportional to $j/N$ at real points. The product rule gives (7) in boost coordinates. Translation coordinates use just the band and the cone.

For rotation coordinates we include the angular estimate used here. With $P_l$ the projection onto rotation type $l$, one has
$$
        \|P_l w_N\|\le C\sqrt{N(2l+1)}\exp(CN-c l) W.           \tag{9}
$$
For this estimate majorise $\chi_N$ by a cutoff equal to one on its support, vanishing above $4N$, with derivatives of the rescaled function through order $m$ bounded by $(Cm)^j$ at order $j$. Convolving a step successively with $m$ probability intervals of length $c/m$ and then a small smooth bump gives these bounds. Apply (8) on circles of fixed radius, moving the rescaled cutoff left as above. The vector $z_m$ after this new cutoff has pure boost derivatives through $m$ bounded by $C\sqrt N W e^{C N}(Cm)^j$, uniformly in direction. To use the highest weight argument of (AW), project onto type $l$ and magnetic weight $l$ after a real rotation chosen to retain at least $(2l+1)^{-1/2}\|P_l z_m\|$. The type projection is the character integral of rotations with prefactor $2l+1$ and the magnetic projection is a circle Fourier coefficient. Thus at worst an extra polynomial factor in $2l+1$ occurs in the derivative bound after projection. Extract the top angular Fourier coefficient of the $m$th power of a horizontal boost to bound the raising derivative $K_+^m$ by $2^m$ times that bound. The rotation and boost brackets give
$$
       \|K_+^m\eta\|^2\ge m!(2l)(2l+1)\cdots(2l+m-1)\|\eta\|^2
$$
on the selected weight vector $\eta$, by the [raising calculation in (AW)](YM4_Boundary_Correlation.md#high-total-angular-momenta-of-the-full-observable). All derivatives exist for the smooth cutoff, with the uniform estimates only through the orders used. Taking $m=\lfloor c'l\rfloor$ with $c'$ sufficiently small and absorbing polynomial factors in a reduced exponential proves (9). This argument uses the Hilbert norm of the column with the indicated energy weight, with no law for individual marks at time zero.

On $l\le C_5 N$, rotation derivatives now cost at most $(C_5 N)^k$ times the norm, and on the remaining types (9) is exponentially summable with the factors $l^k$ for $C_5$ sufficiently large. Only rotations occur to the right of each rotation coordinate. This proves (7) also for these coordinates. The coordinate cutoff derivatives of order $j$ cost at most $(C_\beta' k^2)^j$. Hence for large enough $N$ they are absorbed with a constant $C$ in (7) independent of the final cutoff width. By Plancherel and a sufficiently large fixed $C_2$ equation (7) proves the upper frequency assertion. Concretely first take uniform derivative constants on a preliminary chart, then choose the frequency ratios, then shrink the chart and $t_0$ in the local group estimate. The final choice of cutoff may change the lower threshold on $N$.

On a fixed still smaller ball $x(t,n)$ remains where $\beta=1$ throughout the integration in (6), taking $t_0$ small. The local group operation on $F_N$ is exactly $U(x)\mathcal T_T w_N$ there. Its norm at each such $x$ equals $\|\mathcal T_T w_N\|$. Using the ordinary bound on the frequency remainder gives
$$
 \|\mathcal T_T w_N\|\le C\min(1,T/N)\|w_N\|+ C N^{-4} W .      \tag{10}
$$
The output has $E$ in $[cN,CN]$ because only bounded real boosts and translations appear. Pair with $w$ and sum in $N$. For the main terms use finite overlap and Cauchy–Schwarz on each band, and for the remainders use $\|\mathbf1_{[cN,CN]}(E) w\|\le C\sqrt N W$. The low cutoff costs $C W^2$ by the same bounded energy change. Consequently
$$
   |\langle w,\mathcal T_T w\rangle|
           \le C\langle w,(1+E/T)^{-1}w\rangle .
$$
This proves (4) by the signed weight construction.

## Using the interval of real correlations

Take $T=1/\theta$. For an even smooth cutoff $\gamma$ supported in $(-1,1)$ and equal to one near zero use
$$
              q(x)=\frac2\pi\int_0^1\gamma(t)\frac{\sin(tx)}{t}\,dt .
$$
This is bounded and odd and $q(x)=1+O_k(x^{-k})$ as $x\to+\infty$. Indeed $q'$ is rapidly decreasing and its integral over the line is two by Fourier inversion. Formula (1) gives $\operatorname{Re}\langle q(G_n/T) w,y\rangle=0$. To see this truncate the integral at a positive lower endpoint. The difference of the positive and negative time pairings is real and the sine contributes a factor $1/i$. The truncated multipliers are uniformly bounded by the sine integral bound and converge by spectral calculus. At zero the pairing in (1) is real, so
$$
       |\langle w,y\rangle|^2
                       \le\|(1-q(G_n/T))w\|^2.
$$
By (5) the last quantity is at most $C\sum_{k\ge0} 2^{-3k}\nu_n([-2^kT,2^kT])$. Integrate and use (4) at these widths and $(1+E/(2^kT))^{-1}\le 2^k(1+E/T)^{-1}$. This proves (2).

The order of the Wilson limits is unchanged. At each fixed geometry the two reflection formulas and the scalar translation and boost transforms are used on their completed Gram space. The Fourier operations, bounds and sums above are after those limits. Equation (3) allows joint observations at the cost of an angular average. It does not replace their directional projections by the identity.
