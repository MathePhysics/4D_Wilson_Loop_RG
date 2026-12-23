# Bubble insertion in the continuum

Work in an ergodic state $\mathcal W_\xi$ of [the infinite-volume manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L117). Write $\Omega$ for its vacuum, $T(t)=e^{-tH}$, $S_y$ for spatial translation and
$$
 \mathcal L_s(v)=\|v\|^2-\|T(s)v\|^2,\qquad s>0 .
$$
A mass $m>0$ requires $\mathcal L_s(v)\ge(1-e^{-2ms})\|v\|^2$ for every $v\perp\Omega$, at one fixed physical time $s$. This follows in both directions by the spectral theorem. The fixed-scale estimates are uniform in $\xi$. Limits involving the spectral measure are taken in the stated selected state.

## A charge-one filling and its magnetic response

Use the connection in the bubble note, p. 2, with radius $\rho$ and $T_a=-i\sigma_a$,
$$
 A_\mu(x)=\frac{\eta_{a\mu\nu}x_\nu T_a}{\rho^2+|x|^2}.
$$
On $M\rho<|x|<2M\rho$ cut off its difference from the pure gauge at infinity. The difference is $O(\rho^2/|x|^3)$ with derivative $O(\rho^2/|x|^4)$, so the action changes by $O(M^{-4})$. The transition on the outer sphere has degree one with the chosen orientation. This changes the relative bundle class. Two smooth fillings in the same trivialisation agreeing near the boundary have equal integrated Chern form by transgression.

For a square $C$ of side $r=2b$ centred at zero in the $12$-plane the connection along the sides takes values in $\mathbb R T_3$. Integrating the four sides gives normalised fundamental trace
$$
 \cos\left(\frac{8b}{\sqrt{\rho^2+b^2}}
                  \arctan\frac b{\sqrt{\rho^2+b^2}}\right).
$$
The angle exceeds $\pi$ at $\rho=b$ and tends to zero as $\rho$ increases. Fix $\rho>b$ giving trace $-1$. On the same square at time $r$, the integral of the norm along the sides is at most $8\sqrt5\,b^2/(\rho^2+5b^2)<4\sqrt5/3<\pi$. Both squares lie inside the unchanged core for $M>3$. Thus their trace difference changes by at least $1+\cos(4\sqrt5/3)>0$ in absolute value between the flat and charge-one fillings. This is a classical calculation. It gives no probability for either filling under $\mathcal W_\xi$.

## Why a local change of the list cannot give the transfer bound

Suppose a family of linear differences $\Delta_\omega$ of positive-time loop tests satisfies
$$
        \int |\Delta_\omega F|^2\,d\mu(\omega)
             \le C\mathcal L_s([F]).                                  \tag{1}
$$
Allow random fields, choices of gauge, centres, radii and weights in $\omega$. Suppose the difference vanishes whenever the list misses a bounded spatial region depending on $\omega$. Then the left side of (1) vanishes for every $F$. The same conclusion holds if (1) is given only for centred tests and the differences kill the empty list.

Indeed subtracting the mean does not change either side. The bound gives a bounded map $D:[F]\mapsto\Delta_\cdot F$ into $L^2(\mu)$ since $\mathcal L_s(v)\le\|v\|^2$. Restrict the output to changes supported spatially in the ball of radius $N$ about zero, giving $D_N$. Each list has a positive time margin, so $[F]=T(t)v$ for some $t>0$. By the [spectrum condition](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1107), $y\mapsto D_N S_y T(t)v$ is analytic for $|\operatorname{Im} y|<t$. It vanishes for all sufficiently large real translations, hence everywhere. Exhaustion by the balls proves the assertion. This argument also applies at any prescribed positive time margin and on the span of the spatial translates of just one test.

In particular a literal switch of the fields inside a ball, evaluated on the translated Euclidean lists themselves, cannot supply a nonzero lower bound of the form (1). A switch acting on a conditional expectation of the list given a boundary field can affect arbitrarily distant lists. The support argument does not apply to that response.

## What the magnetic insertion does to low energies

Use a sufficiently small physical square $C=C_q$ of side $r$ in the [nontriviality theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L891). A sharp time-zero square does not act on the vacuum by [the planar loop result](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1249). Use the bounded [interval insertions](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1144)
$$
 B=A_{2r}(\tau_r C),\qquad
 J=A_{3r}(\tau_r C-\tau_{2r}C)=B T(r)-T(r)B .
$$
Here and below a difference of lists is interpreted linearly. Put $c_q=m_\pi/(\nu q)^2$ and $Q_\lambda=\mathbf 1_{[0,\lambda]}(H)$. Then
$$
 \|Q_\lambda(J^*J-c_q I)Q_\lambda\|
             \le c_q\varepsilon_q+C_q\lambda,\qquad
                         \varepsilon_q\longrightarrow0 .           \tag{2}
$$

To see this take the [reflected square test $G_2$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L999) in its cell of physical side $d$, translated to $0<t<d$. Write $z=(z_0,\mathbf z)$ for its centres and $N$ for their number. By interval composition the operator of this test is
$$
 T(d)-\frac1{c_q N}\sum_z
       T(z_0-3r) S_{\mathbf z}J^*J S_{-\mathbf z}T(d-z_0-3r).
$$
The operator $A_d(G_2)$ has norm at most $\varepsilon_q=o(1)$. We use the [reflected product estimate including its pressure factor](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061). In the [interval norm proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151), take a fixed end test $F$ and bound $\langle F,(A_d(G_2)^*A_d(G_2))^nF\rangle$. Each of the $2n$ middle factors costs at most the reflected root for $G_2$ times the pressure factor. The two end factors cost a constant independent of $n$. The cell width is an allowed power multiple of the reference length. The power inequality there gives the operator bound in the periodic limit and the [compression argument for the ergodic states](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625) preserves it. On $Q_\lambda$, replacing the outer translations by the identity costs at most $\lambda(t+|y|)$ for $T(t)S_y$ by the cone bound. This proves (2).

This also tests a proposed lower bound on the reflected form by a smooth filling. Place the cell in positive time so it and its reflection lie inside a fixed ball. Then $\mathcal W_\xi(\Theta G_2\cup G_2)\le\varepsilon_q^2$ by the operator bound. On smooth fillings with uniformly bounded curvature there, ordinary normalised traces of the squares are $1+O(r^4)$ uniformly. Indeed radial gauge on a square bounds the holonomy distance by $O(r^2)$, and the trace has zero first derivative at the identity. Thus $G_2=1+O(q^2r^8)$ on each half. A lower bound on the reflected form by a fixed positive multiple of the averaged classical reflected product on such fillings is impossible as $q\to\infty$. This excludes that particular comparison, leaving open changes between rough quantum fillings.

Fix $q$ large and then $\lambda>0$ small. For unit $v\in Q_\lambda\mathcal H$,
$$
 \|Jv\|\ge \tfrac12\sqrt{c_q},\qquad
 \|Q_\lambda Jv\|\le 2r\lambda\|B\|,\qquad
                \mathcal L_r(Bv)\ge c_q/16 .                        \tag{3}
$$
The middle bound follows by subtracting the identity from $T(r)$ in the commutator. For the last use $Jv=(1-T(r))Bv-B(1-T(r))v$ and $(1-T(r))^2\le 1-T(2r)$. The input may have undergone any positive time evolution, followed by normalisation, in this energy interval.

The lower bound in (3) holds for the vacuum itself. One can compute the vacuum contribution for an arbitrary input $v$ by moving the insertion far away. Set $B_y=S_y B S_{-y}$. For $s>0$,
$$
 \lim_{|y|\to\infty}\mathcal L_s(B_y v)=
 \mathcal L_s(B\Omega)\|T(2r)v\|^2+
          \|T(s)B\Omega\|^2\mathcal L_s(T(2r)v).                  \tag{4}
$$
Indeed for $t=0,2s$ the weak limit of $B_y^*T(t)B_y$ is
$\langle B\Omega,T(t)B\Omega\rangle T(4r+t)$. For list vectors this is [clustering](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L143) with the two shifted squares in one group, and the operator bound gives the general case. Subtract the two identities. After removing the first term in (4) the remaining loss is precisely a multiple of the unknown loss of the propagated input.

## A bound independent of the number of balls

Put $v=J\Omega$ and $V_h=\sum_i h_i S_{y_i}v$ for any finite set of spatial centres with mutual distances at least $R$. For $R$ sufficiently large, with constants depending only on the chosen physical probe,
$$
 \begin{aligned}
 c\sum_i|h_i|^2&\le \mathcal L_r(V_h)\le\|V_h\|^2\le C\sum_i|h_i|^2,\\
 \|T(t)V_h\|^2&\le C(1+t/r)^{-1}\sum_i|h_i|^2,\qquad t\ge0 .
 \end{aligned}                                                     \tag{5}
$$
In particular the first line allows all coefficients equal.

Indeed $v=(1-T(r))B\Omega$, so spectral Cauchy–Schwarz gives
$\mathcal L_r(v)\ge\|v\|^4/\|B\Omega\|^2$, bounded below by (3). For large $|y|$, take the direction of $y$ as Euclidean time. The connected correlation $g_y(w)$ of the two squares at relative displacement $(w,y)$ then has the form
$$
       \langle F,T(|y|-2d)e^{iwP'}G\rangle
$$
in that frame. Here $d$ exceeds the radius of the square, the two vectors represent the reflected and translated lists with centres at distance $d$ from the reflection plane and with the vacuum removed, and $P'$ generates translations in the original time direction. The [continuum clustering estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1522) gives $\|T(t)F\|+\|T(t)G\|\le C/(1+t)$, uniformly over the compact set of orientations. Since $|P'|\le H$, splitting the time into thirds gives
$\sup_{w\in\mathbb R}|g_y''(w)|\le C|y|^{-4}$. The matrix element $\langle v,S_y T(t)v\rangle$ is a second difference of $g_y$ at $t+2r,t+3r,t+4r$, and is therefore $O_r(|y|^{-4})$ uniformly for $t\ge0$.

The same matrix element is $O_r((1+t)^{-4})$ uniformly in $y$. Indeed $\|T(t/2)v\|\le C_r(1+t)^{-2}$ by applying clustering to the centred $B\Omega$ and using $\|(1-T(r))T(t/4)\|\le C r/t$. The absolute row sums off the diagonal for the norm and loss forms are at most $C_r R^{-4}$ by packing in three dimensions. Taking this below half the diagonal loss proves the first line. Summing the bound $C_r(1+t+|y|)^{-4}$ over a row proves the second.

## The remaining estimate

For a nonzero centred vector $w$, let $m_w$ be the infimum of the support of its energy measure. Then
$$
   \inf_{t\ge0}\frac{\mathcal L_r(T(t)w)}{\|T(t)w\|^2}
      =1-e^{-2r m_w}.                                               \tag{6}
$$
The quotient averages $1-e^{-2rE}$ with weights proportional to $e^{-2tE}$. The weights concentrate at the infimum by comparing the mass above $m_w+\delta$ to that below $m_w+\delta/2$. In particular $v$ and the centred $B\Omega$ have exactly the same positive-energy support. Taking a difference improves the power of decay in (5) but cannot move the lower edge of that support.

A uniform positive lower bound in (6) for a total family of centred vectors would give the mass gap. Equation (5) supplies a bound at $t=0$ on the indicated span. The missing step is to control the response of the propagated input itself. Equation (1) rules out obtaining that control by a bounded difference supported only on lists that meet the ball.

## How far a response after propagation must extend

Fix one spatial direction and write $S_x=e^{ixP_1}$ in this direction. Allow the change of a conditional expectation to have unbounded range. Write $M(I)$ for its integrated squared response over bubble centres whose coordinate in this direction lies in $I$. We only require a positive operator measure with
$$
      M(\mathbb R)\le 1-T(2s),\qquad S_x M(I)S_{-x}=M(I+x).
$$
A constant in the first bound can be absorbed by rescaling. The argument applies equally to a sum of several types of response. For the magnetic vector $v$ of (5), any $R>0$ and $m_v$ as in (6),
$$
 \limsup_{t\to\infty}\ \sup_{|I|\le 2R\sqrt t}
 \frac{\langle T(t)v,M(I)T(t)v\rangle}
      {\mathcal L_s(T(t)v)}
                 \le R\sqrt{2m_v}.                                 \tag{7}
$$
Here $I$ ranges over intervals. In particular every fixed width captures at most $O_v(t^{-1/2})$ of the loss. We prove this for a total family.

For a list $X$ inside a ball about zero of radius less than $d$, take the centred vectors
$$
 w_n=(1-P)\int_0^{2\pi}e^{-in\theta}B_d(R_\theta X)\Omega\,
                    \frac{d\theta}{2\pi},\qquad n\in\mathbb Z ,
$$
where $P$ projects onto the vacuum and $R_\theta$ rotates time and the chosen direction. These vectors as $X,d,n$ vary span a dense subspace of $\Omega^\perp$. Indeed Fourier summation recovers the continuous orbit at angle zero, and every positive-time list fits in a ball centred at $(d,0)$ of radius below $d$ for $d$ large enough. Also $(1-T(r))w_n$ form a total family there by injectivity of $1-T(r)$ on this subspace. For the square and a normal direction $v$ is of this latter form with $n=0$.

Let $w$ be either $w_n$ or $(1-T(r))w_n$, assumed nonzero. For the joint spectral measure of $w_n$ in $(H,P_1)$ remove the factor $e^{-2dE}$ and call the result $\rho$. The [analytic boost calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1496) gives
$$
 \int \left(p\partial_E+E\partial_p\right)g\,d\rho
                            =-2n\int g\,d\rho .                 \tag{8}
$$
Indeed on every bounded energy projection the $n$th angular coefficient of the analytic function there at rapidity $b$ equals its value at zero times $e^{nb}$ by the Cauchy–Riemann equations. Use the [boost convention of the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1406), $e^{ibK}He^{-ibK}=H\cosh b+P_1\sinh b$. In the pairing with a compactly supported smooth function of the two generators the action of $e^{-ibK}$ on the two formal vectors $e^{dH}w_n$ gives the factor $e^{-2nb}$. Differentiate at zero. The cone bound keeps all required energies bounded locally in $b$. Exponential damping permits the following substitution by smooth truncation.

Set $\tau=2(t+d)$, and let $\langle\cdot\rangle_t$ be the probability average against $e^{-\tau E}h(E)\,d\rho$, where $h(E)=1-e^{-2sE}$ with the additional factor $(1-e^{-rE})^2$ for the second choice of $w$. Its normaliser is $\mathcal L_s(T(t)w)$. With $g=p e^{-\tau E}h(E)$, (8) gives
$$
 \tau\langle p^2\rangle_t=\langle E\rangle_t+
             \langle p^2 h'/h\rangle_t+2n\langle p\rangle_t .
$$
Since $0\le h'/h\le 3/E$ and $|p|\le E$, we have $\langle p^2\rangle_t=O_w(t^{-1})$. Here $\langle E\rangle_t\to m_w$ by the same concentration as in (6) and exponential integrability at any smaller positive time. Thus $\langle p\rangle_t\to0$. If $m_w>0$ bound the middle term by $3\langle p^2\rangle_t/m_w$ and otherwise by $3\langle E\rangle_t$. Hence
$$
            \lim_{t\to\infty}t\,\langle p^2\rangle_t=m_w/2 .       \tag{9}
$$

Put $\psi=T(t)w$. For $g(x)=M(I)^{1/2} S_x\psi$, covariance and integration over $x$ give
$$
       \|g\|_{L^2}^2\le |I|\mathcal L_s(\psi),\qquad
       \|g'\|_{L^2}^2\le |I|\mathcal L_s(P_1\psi).
$$
Integrate the derivative of $\|g(x)\|^2$ from both ends of the line to get $\|g(0)\|^2\le\|g\|_{L^2}\|g'\|_{L^2}$. The ratio of the two losses is $\langle p^2\rangle_t$. This proves (7).

Consequently if the fraction on the left of (7) reaches $c>0$ for each nonzero member of a total family above, with the same $R,c$ in all states, the mass is at least $c^2/(2R^2)$ by the spectral theorem. The continuum estimates supply the upper bound (7). They do not give the required lower fraction for a change of the propagated observable.

## Loss on the propagated contrast

There is a bound for every $t\ge0$ on the input itself. For $w=(1-T(r))w_n$ and $s>0$,
$$
 \mathcal L_s(T(t)w)\ \ge\
    \left[1-\left(\frac{t+d+r}{t+d+r+s}\right)^{k_n}\right]
                         \|T(t)w\|^2,\qquad k_n=\max(1,2|n|).        \tag{10}
$$
For the magnetic contrast take $d=r$, $n=0$. The same constant holds for arbitrary finite superpositions of its translates parallel to the square, since these translations commute with the normal boost and the normal rotation fixes the plane pointwise. There is no separation requirement for these translates.

Indeed let $G_j(u)=\int E^j e^{-uE}\,d\rho$ for $u>2d$. In (8) use $e^{-uE}$ and $p e^{-uE}$ successively. Elimination of the first moment of $p$ gives
$$
 uG_2(u)\ \ge\ u\int p^2 e^{-uE}\,d\rho
       =G_1(u)+4n^2 G_0(u)/u,\qquad
 uG_1(u)\ge 2|n|G_0(u).
$$
Hence $uG_2\ge k_n G_1$. By Cauchy–Schwarz $G_3 G_1\ge G_2^2$, so $u^{k_n}G_2(u)$ decreases. Integrate the resulting ratio bound at $u$ and $u+2s$ over $u=2(t+d)+x+y$, $0<x,y<r$. The integral of $G_2(u)$ is exactly $\|T(t)w\|^2$, proving (10), also at $t=0$ by continuity.

The order $1/t$ at fixed $s$ cannot be improved to a constant from the boost identity and the cone bound alone. For the positive massless measure $d^3\mathbf p/(2|\mathbf p|)$ with $E=|\mathbf p|$, projected to $(E,p_1)$, (8) holds with $n=0$ by integration by parts and $G_0(u)=2\pi/u^2$. The same double integral then gives fractional loss asymptotic to $4s/t$. This checks the strength of the estimate without attributing that spectral measure to Yang–Mills theory.

## A response constructed from the continuum correlations

There is a nonlocal comparison that uses only the two magnetic probes above. Put $w=(1-P)B\Omega$, $v=(1-T(r))w$ and
$$
            D_y\psi=\langle S_y v,\psi\rangle,\qquad y\in\mathbb R^3 .
$$
For list vectors this is the difference of the correlations with the reflected square at two times. It does not require a probability distribution on smooth connections. For all $\psi$,
$$
          \int_{\mathbb R^3}|D_y\psi|^2\,dy
                          \le C_r\mathcal L_{r/2}(\psi).             \tag{11}
$$
Indeed put $u=(1-T(r))^{1/2}w$. Its spatial Gram kernel is $g_y(2r)-g_y(3r)$ in the notation of (5). For large $|y|$ the function $g_y$ is even by time reflection, so $g_y'(0)=0$. The bound on $g_y''$ gives an integrable $O_r(|y|^{-4})$ tail. The kernel is bounded everywhere by $\|u\|^2$. Thus $\psi\mapsto\langle S_yu,\psi\rangle$ is bounded into $L^2(dy)$ by convolution with the Gram kernel and duality. Apply this to $(1-T(r))^{1/2}\psi$. Integrating over centres with one prescribed coordinate in $I$ and dividing by $C_r$ gives an actual measure $M$ as in (7).

For the separated sums in (5), the left side of (11) is at least $c_r\sum_i|h_i|^2$ after increasing the separation. Indeed sample at $y_i+z$ with a common small displacement $z$. The diagonal entry stays above half the uniform lower bound on $\|v\|^2$ in modulus, since $|P_{\rm spatial}|\le H$ and $v$ has a positive time margin with uniformly bounded norm at half that margin. The off-diagonal row and column sums are $O_r(R^{-4})$. Apply the reverse triangle inequality and integrate $z$ over a small ball, using disjointness.

For the propagated input $T(t)v$, put $G(t)=\langle v,T(t)v\rangle$ and $b(t)=-G'(t)/G(t)$. One obtains
$$
 c\,G(t)^2 b(t)^{-3}\le
       \int_{\mathbb R^3}|D_y T(t)v|^2\,dy
       \le C_r\big(G(2t)-G(2t+r)\big).                             \tag{12}
$$
In fact $|D_y T(t)v-G(t)|\le |y|(-G'(t))$ by the cone bound. Integrate on the ball of radius $1/(2b(t))$. As $b$ decreases by log convexity, (12) gives $G(t)\le C_r b(t)^4$. This gives power decay on integration, and allows $b(t)\downarrow0$.

## A spatial estimate at one fixed time that would suffice

For each angular vector $w_n$ use (11) in just the chosen direction with $v_n=(1-T(r))w_n$. Write $D_x^{(n)}\psi=\langle S_x v_n,\psi\rangle$. Define $F(u,x)=\int e^{-uE+ixp}d\rho$ for $u>2d$. Equation (8) applied to the exponential gives
$$
       |F(u,x)|=G_0(\sqrt{u^2+x^2}).
$$
Indeed along a circle parametrised by $(u,x)=(b\cos\theta,b\sin\theta)$ the angular derivative is $2in F$. Only the arc from $(b,0)$ to $(u,x)$ is used. Continuity extends the identity to $u=2d$. Clustering gives $G_0(b)=O(b^{-2})$ by averaging over rotations, hence the one-dimensional Gram kernel is integrable.

The response on the original input has the following exact rate.
$$
   \lim_{|x|\to\infty}-|x|^{-1}\log |D_x^{(n)} w_n|=m_{w_n}
                    \qquad (w_n\ne0).                              \tag{13}
$$
Indeed put $b_1=\sqrt{4d^2+x^2}$ and $b_2=\sqrt{(2d+r)^2+x^2}$. The modulus lies between $G_0(b_1)-G_0(b_2)$ and $2G_0(b_1)$. The lower bound dominates $(b_2-b_1)G_1(b_2)$, with $b_2-b_1$ of order $1/|x|$. The Laplace transforms $G_0,G_1$ have the same lower spectral edge by centring. This proves (13).

An exponential spatial upper bound for these responses, with a common positive rate and prefactors allowed to depend on the list, mode and state, would therefore give a volume-independent mass gap. For the square the estimate obtained above is $O_r(|x|^{-4})$. The charge jump of the smooth filling does not estimate this tail.

## Pairs in a fixed ball

It suffices in (13) to treat **one angular average with no oscillating weight** applied to a pair. The separation of the two members can range over a fixed bounded open interval for each list. The exponential rate must still be uniform.

Take the rotation plane $(0,1)$ and let $\Theta_2$ reflect the second spatial coordinate and conjugate the characters. Let $X$ lie in a ball of radius $b$, take $d>4b$, and use $X^\circ=X-\mathcal W_\xi(X)\emptyset$. Put
$$
 \begin{aligned}
 F_\theta&=[\tau_d R_\theta X^\circ],\\
 Y_z&=\int (R_\theta X^\circ)\cup
                (\Theta_2R_\theta X^\circ+ze_2)\,\frac{d\theta}{2\pi},
       \qquad z>4b,\\
 a_z&=\mathcal W_\xi(Y_z),\qquad b_z=[\tau_dY_z]-a_z\Omega .
 \end{aligned}
$$
Products are extended bilinearly. The orbit of $Y_z$ under this rotation is constant. Hence (13) applies with $n=0$. One may increase $d$ to enclose the whole pair, since this only applies an injective $T$ to $b_z$ and leaves its lower spectral edge unchanged.

For $t\ge0$,
$$
 \begin{aligned}
 \langle b_z,T(t)b_z\rangle+|a_z|^2
 &\ge \int\!\!\int |\langle F_\theta,T(t)F_\phi\rangle|^2
                       \frac{d\theta\,d\phi}{(2\pi)^2}\\
 &\ge\sum_n\langle w_n,T(t)w_n\rangle^2.                         \tag{14}
 \end{aligned}
$$
Indeed in the first line before the angular integrals, the two lists at times $-d,d+t$ near spatial coordinate zero are reflected together in the plane $x_2=z/2$. The two reflections commute, including conjugation. Apply the centred reflection inequality in that plane. The second line keeps the diagonal of the squared Fourier coefficients. Moreover $a_z=O_X(z^{-2})$ by clustering and the first inequality becomes equality in the limit $z\to\infty$ at fixed $t$, by clustering the two groups.

For completeness $z\mapsto b_z$ is real analytic in Hilbert norm on $(4b,\infty)$. In $\langle b_y,b_z\rangle$ the four centres have time coordinates $\pm d$ and spatial coordinates $0,y$ on the lower side and $0,z$ on the upper side. For $y,z$ near any one $z_0>4b$, the upper centre at $z$ is separated from all the others by a plane normal to $(e_0+e_2)/\sqrt2$. Indeed the projected gaps are $z/\sqrt2$, $2d/\sqrt2$ and $(2d+z-y)/\sqrt2$, all strictly above $2b$ locally. Using this direction as time, a small complex change in $z$ is allowed by the cone bound on the translation through the gap. The two vector norms are bounded locally uniformly in $y$ and the angles by continuity on disjoint placements. The subtracted expectations have the same property using direction $e_2$. Thus the Gram kernel has a bounded analytic extension in $z$ with $y$ real in the same small interval. For $z=z_0+\eta\cos\alpha$ in that interval, the squared norms of the Fourier coefficients of $b_z$ decay exponentially, by shifting the $\alpha$ contour in the Gram kernel while keeping the other variable real. The vector Fourier series is therefore analytic near $\alpha=\pi/2$, as required.

Suppose the responses in (13) of $b_z$ have rate at least $\mu>0$ for $z$ in an open interval, with zero vectors allowed. Then $\mathbf1_{(0,\mu)}(H)b_z=0$ throughout that interval, hence for every $z>4b$ by analyticity. Send $z$ to infinity in (14), using $\langle b_z,T(t)b_z\rangle\le e^{-\mu t}\|b_z\|^2$ and the bounded limit at $t=0$. This gives $m_{w_n}\ge\mu/2$ for every nonzero $w_n$. Taking all lists gives a mass of at least $\mu/2$. The same conclusion follows from a set of separations with an interior accumulation point for each list. This comparison gives a lower bound on the paired correlation. The required exponential upper bound for the pairs remains open.

## The contribution through higher energies

There is an exponential bound uniform in the incoming vectors, even for arbitrarily long propagation of those vectors. It requires a smooth energy cutoff between the two insertions. Let $B_x=S_x B S_{-x}$, $J_x=S_x J S_{-x}$ for spatial vectors $x$. Take $0\le\lambda\le1$, $0<\mu\le1$, $R=|x-y|\ge R_0(C)$, $\mu R\ge1$, and put
$$
       h=2\lambda+\mu,\qquad \sigma^2=\mu/R,\qquad
       p(E)=\int_h^\infty
             \frac{\exp(-(E-v)^2/(2\sigma^2))}{\sqrt{2\pi}\sigma}\,dv.
$$
For $D,F\in\{B,J\}$,
$$
        \|Q_\lambda D_x^* p(H) F_y Q_\lambda\|
                    \le C_r e^{-c\mu R}.                            \tag{15}
$$
In particular, with $Q=Q_{2\lambda+2\mu}$,
$$
   \|Q_\lambda J_x^*J_y Q_\lambda\|
       \le \|QJ_xQ_\lambda\|\|QJ_yQ_\lambda\|+C_r e^{-c\mu R}
       \le C_r\left((\lambda+\mu)^2+e^{-c\mu R}\right).             \tag{16}
$$
Indeed $1-p(E)\le e^{-\mu R/2}$ above $2\lambda+2\mu$. Use the commutator formula in (3) on the remaining interval. The cutoff in (15) is part of the statement. The proof does not estimate the sharp high-energy projection by the same exponential.

**Proof of (15).** In energy blocks write the square as the form $C_x$ of [the time-smearing construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1300). The insertions are sums with signs of $T(a)C_xT(b)$, $a,b\in\{r,2r\}$. After taking out the outer contractions we need to bound
$$
 Q_\lambda C_x^* g(H) C_y Q_\lambda,\qquad
 g(E)=e^{-lE}p(E),\qquad 2r\le l\le4r .
$$
Use a real nonnegative Gevrey approximate identity of integral one supported in $[-\epsilon,\epsilon]$, $\epsilon<1$, in both insertions, writing the resulting operators as $A$ at $x$ and $B'$ at $y$. Their blocks and adjoint blocks between $Q_\lambda$ and $P_j=\mathbf1_{[j,j+1)}(H)$ have norm at most $C e^{C(j+1)^\alpha}$ uniformly in $\epsilon$, by the unsmeared block bound. Here $3/4<\alpha<\beta<1$ are the exponents of the manuscript. On fixed blocks the convergence is in norm since the generators are bounded there. This suffices to pass to the limit with $g(H)$ between the insertions by summability.

On the real line use $g(E)=\int k(t)e^{itE}dt$ where
$$
       k(t)=\frac{\exp[-h(l+it)+\sigma^2(l+it)^2/2]}{2\pi(l+it)} .
$$
This follows by integrating the Gaussian first. With $B'(t)=e^{itH}B'e^{-itH}$ the matrix inside the integral is
$$
       Q_\lambda A^* B'(t)e^{itH}Q_\lambda .
$$
For $|t|<R/2$ interchange $A^*$ and $B'(t)$ by [locality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1327), increasing $R_0$ to account for the radii of the assigned cones. The products are defined on the common invariant domain, and the two closures are affiliated to commuting algebras. Take increasing bounded spectral truncations of their absolute values to get the interchange first as a pairing of vectors in the common domain.

For the reversed product over the whole line shift the contour to $t-iR/2$. Indeed the product is
$$
       Q_\lambda e^{itH}B'e^{-itH}A^*e^{itH}Q_\lambda .
$$
On the shifted contour the two outer factors cost at most $e^{\lambda R}$ together. The intervening sum costs at most $\sum_{j\ge0} C e^{C(j+1)^\alpha-jR/2}$, bounded uniformly. The kernel has no pole below the real axis. Its absolute integral on the shifted line is bounded by
$$
 \frac{C}{R\sigma}
    \exp[-h(l+R/2)+\sigma^2(l+R/2)^2/2] .
$$
Multiplying gives $C_r e^{-c\mu R}$. The shift follows first on finite sums of blocks. At fixed $\epsilon$ the smeared block decay permits passage to the whole real-line integral, and the preceding bound is uniform on the shifted line.

It remains to integrate the difference of the two orders away from the commutation interval. Multiply $k$ by a Gevrey function of $t/R$ which vanishes on $[-1/4,1/4]$ and equals one outside $[-1/2,1/2]$. The resulting function has $m$th derivative of $L^1$ norm at most
$$
                C_r^{m+1}(m!)^{1/\beta}e^{-c\mu R}.
$$
Indeed on $|t|\ge R/4$ apply Cauchy's estimate to $k$ in a fixed small disc, with bound $C_r e^{-c\sigma^2t^2}/|t|$, then use the product rule. In each order take out the scalar phase $e^{\pm ijt}$ of the intervening block. The remaining $m$th derivatives cost at most $C3^m e^{C(j+1)^\alpha}$ since the three residual generators have norms at most one. Integrating by parts with $m=\lfloor c_r j^\beta\rfloor$ for small $c_r$ gives the summable majorant $C_r e^{C(j+1)^\alpha-c'_r j^\beta}e^{-c\mu R}$. This proves (15) after removal of the test functions.

**Retaining the differences.** In fact, with $J^{(1)}=J$ and $J^{(m+1)}=J^{(m)}T(r)-T(r)J^{(m)}$, for each fixed $m\ge1$ we have the unfiltered estimate
$$
 \|Q_\lambda (J_x^{(m)})^* T(s) J_y^{(m)} Q_\lambda\|
           \le C_{m,r}(\lambda+R^{-1})^{2m},\qquad s=0,2r .        \tag{17}
$$
Take $D=\min(R,1/\lambda)$ with $1/0=\infty$. Bounded $D$ is covered by the norm bound. In the proof of (15) use $D$ in place of $R$ and $\mu=1/D$. In the term with the cutoff, expand both commutators. The kernel for indices $i,j=0,\ldots,m$ is $k(t)$ at $l=2r+s+r(i+j)$, with exterior factors $T((m+1-i)r)$ and $T((m+1-j)r)$ and coefficient $(-1)^{i+j}\binom mi\binom mj$.

On the shifted line and on the real tail $|t|\ge D/4$ each $l$ derivative gains $C_{m,r}/D$ through order $2m$. Indeed $hD\le3$, $\sigma D=1$, and the kernel is $D^{-1}$ times a Gaussian exponential divided by the scaled argument $(l+it)/D$, bounded away from zero on both pieces. The $L^1$ bounds for the derivatives follow by scaling, also on the fixed small discs used for time derivatives on the tail. Each exterior time derivative on $Q_\lambda$ costs at most $\lambda\le1/D$. Apply the fundamental theorem of calculus to the two binomial sums, taking $m$ derivatives in each index. The shifted-line and tail arguments then cost $C_{m,r}D^{-2m}$, since the exterior factors on the shifted line grow together by at most $e^{\lambda D}$. On the tail the integration by parts still applies after these derivatives, as the exterior factors commute with the exterior time evolutions.

For the complementary multiplier use
$$
       \|(1-p(H))^{1/2}J_x^{(m)}Q_\lambda\|\le C_{m,r}D^{-m}.
$$
Expand the commutator using $T(r)-1$ on both sides of $B_x$. Each of its powers of order $j$ on the input costs $(r/D)^j$. On the output use $\sup_{E\ge0}(1-p(E))^{1/2}(1-e^{-rE})^j\le C_{j,r}D^{-j}$ by the Gaussian tail. This proves (17).

## Simultaneous insertions on propagated inputs

Let $x_i$ be $N$ centres at mutual distances at least $R_0$. For any $\psi_i\in Q_\lambda\mathcal H$ put $U=\sum_i J_{x_i}^{(2)}\psi_i$. For $R_0$ sufficiently large and $N\lambda^4$ sufficiently small,
$$
 c_r\sum_i\|\psi_i\|^2\le\mathcal L_r(U)\le\|U\|^2
                              \le C_r\sum_i\|\psi_i\|^2.           \tag{18}
$$
Indeed on unit inputs $J_x^{(m)}\psi$ differs from $(1-T(r))^m B_x\psi$ by $O_{m,r}(\lambda)$ by the binomial formula. By (3), $\|(1-T(r))B_x\psi\|$ is bounded below for small $\lambda$. Spectral Jensen gives the same for the third power, using $\|B_x\psi\|\le\|B\|$. Since $1-T(2r)\ge(1-T(r))^2$, this bounds the diagonal loss below. By (17) the off-diagonal operator norms in either form have row sum at most $C_r(R_0^{-4}+N\lambda^4)$ by packing. This proves (18). For example a region of diameter $L$ accommodates $O_r(L^3)$ such centres and permits $\lambda=1/L$ for all large $L$. All times of propagation of the incoming vectors are allowed.

For the lower bound alone $N$ can be arbitrary at fixed sufficiently small $\lambda>0$. Choose $\lambda$ so small that the diagonal lower bound survives the removal of $[0,4\lambda]$, by $\|Q_{4\lambda}J_x^{(2)}Q_\lambda\|\le C_r\lambda^2$. In the loss insert a smooth multiplier between zero and one vanishing below $3\lambda$ and equal to one above $4\lambda$. The off-diagonal bound for this modified form is $C_{r,\lambda,k} R^{-k}$ for any fixed $k$. To verify this, repeat (15) with $g(E)=e^{-lE}$ times the multiplier, including the two terms of the loss separately. The reversed full integral vanishes since its frequency is the sum of two exterior energies minus a nonnegative interior energy, at most $2\lambda$. This follows by spectral step approximations on each bounded energy block and the integrable Fourier kernel, first for the smeared operators. The Fourier kernel on the real tail now has derivatives of order $m$ bounded by $C_{k,r,\lambda}^{m+1}m!(1+|t|)^{-k-1}$ by integration by parts in $E$ and Cauchy's estimate in a fixed strip. The time integrations by parts in (15) give the asserted decay. Use $k>3$ and increase $R_0$. The modified loss is bounded above by the original one.

Thus for arbitrary incoming $\phi_i$ and $t\ge0$,
$$
 \mathcal L_r\left(\sum_i J_{x_i}^{(2)} T(t)\phi_i\right)
 \ge c_r'\sum_i\|T(t)\phi_i\|^2-
              C_r' N e^{-2\lambda t}\sum_i\|\phi_i\|^2 .            \tag{19}
$$
Use the lower bound on $Q_\lambda T(t)\phi_i$, Cauchy–Schwarz on the discarded terms and $\|(1-Q_\lambda)T(t)\|\le e^{-\lambda t}$.

These are bounds on the states **after** insertion. In (18) the diagonal contribution is present for $\psi_i=\Omega$ too. In (15) the unresolved part of the response at zero incoming energy is the contribution through arbitrarily small positive intermediate energies.

## Subtracting the response of the vacuum

Write $r=r_q$ for the side of the square and $d=d_q$ for the physical cell width in (2), so $d/r\asymp(\log q)^{80}$. Restore $q$ on $B,J$. For $\lambda d$ sufficiently small, uniformly in $\xi$,
$$
 \begin{aligned}
 \|Q_\lambda(c_q^{-1}J_q^*J_q-1)Q_\lambda\|
                  &\le C(\varepsilon_q+\lambda d),\\
 \|(B_q-T(2r))Q_\lambda\|&=o(1)\qquad(q\to\infty).
 \end{aligned}                                                      \tag{20}
$$
In the second line $\lambda d$ need only stay below a sufficiently small constant.

Indeed set $M=Q_\lambda J_q^*J_q Q_\lambda/c_q$. In the compression of the displayed operator following (2), every outer translation preserves $Q_\lambda\mathcal H$. Replacing all of them by the identity therefore gives
$$
             \|1-M\|\le\varepsilon_q+C\lambda d(1+\|M\|).
$$
Absorb the last term using $\|M\|\le 1+\|1-M\|$. In particular $\|J_qQ_\lambda\|\le C/q$.

Use now the other [cell test $G_1$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L999). By the same reflected product and interval norm argument its operator has norm $o(1)$. Up to spatial translation this operator is $T(b)(T(2r)-B_q)T(b')$ with $b,b'\ge0$ and $b+b'=d-2r$. Therefore $\|Q_{1/d}(B_q-T(2r))Q_\lambda\|=o(1)$ by undoing the outer contractions on the indicated intervals. For $Y=(1-Q_{1/d})B_qQ_\lambda$,
$$
        (1-e^{-r/d})\|Y\|
           \le \|J_qQ_\lambda\|+(1-e^{-r\lambda})\|Y\| .
$$
This is the commutator identity on the complementary output. Thus $\|Y\|\le C d/(rq)=o(1)$, proving (20).

For any $s>0$ we obtain
$$
 \begin{aligned}
 \|T(s)J_qQ_\lambda\| &\le C r(s^{-1}+\lambda),\\
 \|Q_\lambda(c_q^{-1}J_q^*(1-T(2s))J_q-1)Q_\lambda\|
        &\le C\big(\varepsilon_q+\lambda d+
                           q^2r^2(s^{-1}+\lambda)^2\big).           \tag{21}
 \end{aligned}
$$
Use $J_q=(1-T(r))B_q-B_q(1-T(r))$ and (20). Likewise the norm of $Q_M J_q Q_\lambda/\sqrt{c_q}$ is at most $Cqr(M+\lambda)$. In particular at fixed incoming energy bound almost the entire squared response lies above any energy $M=o(1/(qr))$. For fixed $s,\lambda$ the normalized loss of the inserted state in (21) tends to the same value on every unit vector in $Q_\lambda\mathcal H$, including $\Omega$. Subtracting the vacuum loss times the input norm squared thus leaves $o(1)$ uniformly. A positive constant for the original input cannot be obtained by retaining this leading small-square term.

## A packing of bubbles at all small radii

We allow the original difference in (11) and the symmetric second difference. Both detect the classical filling. With the square at times $-r,0,r$ and coefficients $1,-2,1$, both outer traces have the lower bound from the charge-one calculation. The contrast changes by at least $2(1+\cos(4\sqrt5/3))$. In the reflection space put, for $m=1,2$,
$$
       v_q=J_q^{(m)}\Omega=(1-T(r))^mB_q\Omega,\qquad
       u_q=v_q/\|v_q\|.
$$
By (20) and Cauchy–Schwarz, $\|v_q\|\ge\|J_q\Omega\|^m/\|B_q\Omega\|^{m-1}\ge c/q^m$.

For each sufficiently large $q\ge q_0$ take any set $Y_q$ of spatial centres with mutual distances at least $r_q$ within that set. For $s\ge 100\sup_{q\ge q_0}d_q$,
$$
   \sum_{q\ge q_0}\sum_{y\in Y_q}|\langle S_yu_q,T(s)\psi\rangle|^2
           \le C\,\frac{q_0^4 r_{q_0}}s\,\mathcal L_s(\psi).        \tag{22}
$$
There is no restriction on the total volume or the relative positions at different radii.

**Proof.** Let $f(t,y)$ denote the correlation of the square with its conjugate at displacement $(t,y)$, and put
$$
           g(t,y)=\langle v_q,S_yT(t)v_q\rangle
                    =\Delta_r^{2m} f(t+2r,y),
$$
where $\Delta_r$ is the forward time difference. We first check uniformity in the orientation. For a square centred at time $d$, with time normal perpendicular to its plane or parallel to one of its sides, the vector norm is bounded by a constant. Indeed apply $G_1$ as in (20) with the corresponding coordinate permutation of the whole reflected array, act on the vacuum and translate the centre up to $d$ by contraction.

Let $M$ be the supremum of the vector norm over all orientations with centre at time $10d$. It is finite for fixed $q$ by continuity. In the reflected norm the centres are $20d$ apart. Take a new time normal along one of the two edge directions of the first square or along the projection of the displacement onto its normal plane. One choice gives a projected separation at least $20d/\sqrt3>11d$. Place the separating plane at distance $10d$ from the second centre. The first is in a controlled orientation at distance at least $d$. Reflection Cauchy–Schwarz gives $M^2\le CM$, as required.

Consequently the centred square vectors at margin $10d$ satisfy $\|T(t)v\|\le Cd/t$ for $t\ge d$. Here are the constants in the [small energy argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1496). For $\lambda d$ small take the two Laurent circles of radii $\lambda d$ and $(\lambda d)^{-1}$. The uniform vector norm just proved gives growth at most $C\exp(10d\lambda e^{|b|})$ at rapidity $b$, so rotation changes the vector projected below $\lambda$ by at most $C\lambda d$. For the rotation average the radial correlation $F$ is bounded at $20d$ and $t^3(-F'(t))$ decreases. By convexity $-F'(21d)\le C/d$, hence $F(t)\le C d^2/t^2$ for $t\ge21d$ by centring. This gives projected norm at most $C\lambda d$ for the average and then for every orientation. Spectral integration proves the claim.

Write $K_m=r^{2m}d^{4-2m}$. For $|t|+|y|\ge 100d$,
$$
   |\partial_t^j f(t,y)|\le C_j d^{4-2m} (|t|+|y|)^{2m-4-j}
                   \qquad (1\le j\le 2m+1).
$$
Choose the largest coordinate as time and split the gap between the margins into thirds. In the middle use the cone bound on derivatives. On the other two parts use the decay just proved for $m=1$ and boundedness for $m=2$. Thus $|g(t,y)|\le CK_m/t^4$ for $t\ge2s$.

We claim
$$
          \left|\sum_{k\ge1}g(2ks,y)\right|
                         \le \frac{CK_m}{(s+|y|)^4}.               \tag{23}
$$
For $|y|<10s$ sum the first time bound. Otherwise the difference between the sum and $(2s)^{-1}\int_0^\infty g(t,y)\,dt$ costs at most $\int_0^\infty|\partial_t g(t,y)|\,dt\le CK_m/|y|^4$. The integral of $g$ itself is
$$
            -\int_{[0,r]^{2m}}\partial_t^{2m-1} f(2r+\textstyle\sum_i h_i,y)\,d^{2m}h .
$$
The odd derivative vanishes at zero by time reflection. Hence the integral costs at most $CrK_m/|y|^4$ by the next derivative bound. This cancellation gives the summable power in (23).

The kernel on the left before absolute values is the spatial Gram kernel of $T(s)(1-T(2s))^{-1/2}v_q$, by the spectral theorem on the vacuum complement. The vector exists because $v_q$ has at least one difference. Packing in three dimensions gives absolute row sums at most $CK_m/(r^3s)$. After division by $\|v_q\|^2$ this is at most $Cq^4 r/s$ for both choices since $d/r=O((\log q)^{80})$. Apply the Gram bound by duality to $(1-T(2s))^{1/2}\psi$ and sum over the geometrically decreasing radii. This proves (22).

In particular for any fixed $\Lambda>0$, putting $s=1/\Lambda$ and replacing $\psi$ by $e^{sH}Q_\Lambda\psi$ gives
$$
   \sum_{q\ge q_0}\sum_{y\in Y_q}
                   |\langle S_yu_q,Q_\Lambda\psi\rangle|^2
       \le C q_0^4 r_{q_0}\Lambda\,\|Q_\Lambda\psi\|^2              \tag{24}
$$
as soon as $100\Lambda\sup_{q\ge q_0}d_q\le1$. Thus for a fixed starting radius in this range the response of the whole packing on the bottom band tends to zero relative to the input norm as $\Lambda\downarrow0$. Increasing the number of separated centres does not compensate.

## Weighting by the instanton profile

There is a direct way to include the position, radius and orientation of the smooth instanton in a linear measurement of the quantum response. Let $\kappa$ be the ratio $\rho/r$ giving trace $-1$ above. For $(\kappa/L)r_q<\rho\le\kappa r_q$ use the square of side $r_q$, where $r_{q+1}=r_q/L$. Let $b_\rho(t,x)$ be its classical trace difference of order $m=1$ or $2$ at displacement $(t,x)$ from the centre, using the times $0,r$ or $-r,0,r$. For $z=(z_0,\mathbf z)$ define
$$
 {\cal R}_{\rho,z}(\psi)=r^{-3}\int_{\mathbb R^3}
             b_\rho(-z_0,y-\mathbf z)\langle S_yu_q,\psi\rangle\,dy .
$$
For the uncapped BPST connection, and uniformly also for the caps above with a fixed rescaled smooth cutoff, (24) implies
$$
  \int_0^{\kappa r_{q_0}}\int_{\mathbb R^4}
      |{\cal R}_{\rho,z}(Q_\Lambda\psi)|^2\,
                       \frac{d^4z\,d\rho}{\rho^5}
       \le C q_0^4 r_{q_0}\Lambda\|Q_\Lambda\psi\|^2 .              \tag{25}
$$
The weight is the translation and dilation invariant measure of balls. It is not an assertion about the distribution of instantons in the quantum state.

Indeed $|b_\rho(t,x)|\le C(1+(|t|+|x|)/r)^{-8}$. At distances $D\gg r$ the curvature is $O(r^2/D^4)$ including on the cap. The integral over the square bounds the holonomy distance by $Cr^4/D^4$ by radial gauge, and the trace deficit is quadratic. Near the centre use boundedness. Thus the spatial convolution kernel has $L^1$ norm at most $C(1+|z_0|/r)^{-5}$. Young's inequality, integration in $z_0$ and the radius integral on this interval give a bound of
$$
       C r^{-3}\int |\langle S_yu_q,Q_\Lambda\psi\rangle|^2\,dy .
$$
Average the packing estimate over spatial shifts of the centres $r\mathbb Z^3$ in a fundamental cube and sum in $q$. This proves (25). Global colour conjugation leaves the trace unchanged, and spatial rotations have the same bound by covariance. The estimate therefore persists under a probability average over these orientations.

The classical change is nonzero near the calibrated centre and radius. Nevertheless, even the integral over all smaller radii with this weight cannot bound the norm of hypothetical arbitrarily low positive-energy inputs from below. A change in the law of the quantum fluctuations surrounding the instanton is not included in this linear response. Its effect on the slow states remains open.

## The interaction with background curvature

There is a gain in the classical action even after averaging the colour orientation, provided the field around the bubble is allowed to adjust. We give the calculation for a smooth $SU(2)$ connection $A$ on a ball about zero. Use $S(A)=\tfrac12\int |F_A|^2$, with the two-form norm summing over $\mu<\nu$, and put $F=F_A(0)$. Write $F^\pm=(F\pm *F)/2$. For small $\rho$ there are smooth fillings $A_{\rho,U}$ of relative charge one, equal to $A$ outside a ball of radius tending to zero, such that for Haar colour rotation $U$,
$$
 \mathbb E_U S(A_{\rho,U})-S(A)-2\pi^2
 =-\frac{16\pi^2}{3}\rho^4\log(R/\rho)|F^-|^2
                      +o(\rho^4\log(R/\rho)).                     \tag{26}
$$
Here $R=R_0(\log(R_0/\rho))^{-1/8}$ with $R_0$ fixed inside the ball. Reversing orientation exchanges $F^-$ and $F^+$. Thus either sign can be prescribed and averaging also over the two signs gives a strictly negative leading term wherever $F\ne0$.

**Construction.** Write $r=|x|$, $n=x/r$ in this section. In radial gauge $A_\nu=a_\nu+O_A(r^2)$ with $a_\nu=x_\mu F_{\mu\nu}/2$. Put $J_i=\bar\eta_i$, the matrices obtained from $\eta_i$ by reversing the sign of the entries involving the fourth direction. They are anti-self-dual. In the outer trivialisation the rotated instanton is
$$
 I_\nu=\frac{\rho^2}{r^2(r^2+\rho^2)}\sum_i (J_i x)_\nu U_i,
 \qquad b_\nu=r^{-3}\sum_i (J_i n)_\nu U_i,\qquad U_i=U T_i U^{-1}.
$$
Indeed change frame by $(x_4+\sum_i x_i T_i)/r$ in the regular formula. Cut $I$ to zero between $R$ and $2R$, giving $I_c$. Cut $A$ to zero for $r\le\rho$, keeping it unchanged for $r\ge2\rho$, giving $A_c$. Use smooth rescaled cutoffs. Set
$$
     A_{\rho,U}=A_c+I_c+\rho^2\zeta V,
$$
where $\zeta$ is one on $4\rho\le r\le R/2$ and zero outside $2\rho<r<R$. The one-form $V$ is homogeneous of degree $-1$ and linear in the $U_i$. It is specified below. Near zero use the regular frame. The transition function gives the charge jump, since the exterior connection is unchanged.

**The logarithmic term.** Write $[a,b]_{\mu\nu}=[a_\mu,b_\nu]-[a_\nu,b_\mu]$ and $G=[a,b]$. Use $\langle\cdot\rangle$ for the average on the unit sphere and over $U$, evaluating homogeneous expressions at $r=1$. Before choosing $V$, the averaged action difference on the left of (26) has logarithmic term $2\pi^2\rho^4\log(R/\rho)$ times
$$
      \mathcal J(V)=
        \left\langle |(G+dV)^-|^2+
                          2 F^-\cdot[b,V]\right\rangle .           \tag{27}
$$
In fact the relative action minus $2\pi^2$ is exactly the difference of the squared $L^2$ norms of the anti-self-dual curvatures by the Chern identity. Cutting off $A$ costs $O_A(\rho^4)$. The squared norm of $F_{I_c}^-$ costs $O(\rho^4/R^4)=o(\rho^4\log(R/\rho))$. Its pairing with $F_{A_c}^-$ vanishes on averaging, as does its pairing with $[A_c,I_c]$ since $\mathbb E[U_i,U_j]=0$. On the support of the correction $F_{I_c}^-=0$.

On the main annulus the terms linear in the $U_i$ beyond $F_A^-$ are $\rho^2(G+dV)^-$ up to $O_A(\rho^2/r+\rho^4/r^4)$. Their pairing with $F_A^-$ averages to zero. The quadratic terms are $\rho^4[b,V]^-$ up to $O_A(\rho^4/r^2+\rho^6/r^6)$. This gives (27) by integration against $2\pi^2 r^3\,dr$. Indeed the leading linear and quadratic terms are $O_A(\rho^2/r^2)$ and $O_A(\rho^4/r^4)$ respectively. All error products and the replacement of $F_A^-$ by $F^-$ in the quadratic pairing cost $O_A(\rho^4)$. The two transition regions have bounded logarithmic width and contribute the same error apart from the cap cost already counted.

**Choice of the correction.** First $\mathcal J(0)=|F|^2/3$. Indeed both $a,b$ are tangential, so the anti-self-dual projection halves the squared norm of $G$. On the sphere the three $J_i n$ form an orthonormal tangent frame. From $[T_i,T_j]=2\epsilon_{ijk}T_k$ we have
$$
 \mathbb E_U [f,U_i]\cdot[g,U_j]=\tfrac83\delta_{ij} f\cdot g .
$$
Thus $\mathbb E_U|G|^2=16|a|^2/3$ and the spherical mean of $|a|^2$ is $|F|^2/8$.

Integration by parts gives
$$
 \mathcal J(V)=\mathcal J(0)+
          \langle 2L\cdot V+\tfrac12 V\cdot d^*dV\rangle,\qquad
 2L_\nu=-\partial_\mu G_{\mu\nu}
                   -[a_\mu,(db)_{\mu\nu}]-[b_\mu,F_{\mu\nu}].     \tag{28}
$$
Here $d^*$ is the ordinary Euclidean adjoint. The two boundary terms on any concentric annulus cancel by homogeneity. For the quadratic term use $d^*(*dV)=0$. For the linear term take the coefficient of $st$ in $2d_C^*F_C^-=d_C^*F_C$ for $C=sa+tb$, using $da=F$ and $(db)^-=0$ away from zero.

By bilinearity compute $L$ for $F=fD$ and one summand $r^{-3}Jn\,U_i$ of $b$, with $f$ a colour vector, $D=\eta_j$ or $J_j$, and $J=J_i$. Substitution in (28) gives
$$
          L=r^{-3}[f,U_i]\left\{\tfrac34(JD-DJ)n+
                                           n(Dn\cdot Jn)\right\}.
$$
Indeed $\partial_\mu b_\nu=r^{-4}(J_{\nu\mu}-4n_\mu(Jn)_\nu)U_i$ and both divergences vanish. For $D=\eta_j$ the matrices commute and $Dn\cdot Jn$ is a traceless quadratic on the sphere. For $D=J_j$ the scalar is $\delta_{ij}$. Write $L_+$ for the sum from $F^+$ and $L_-$ for just the tangential terms from $F^-$. The remaining term is $r^{-3}n$ times a constant colour vector. Choose
$$
                 V=-r^2(L_+/4+L_-/2).
$$
The discarded radial term pairs to zero with this choice. For $V_+=r^{-1}nY(n)$ with $Y$ a traceless quadratic, $d^*dV_+=8r^{-2}V_+$, since $V_+=Y\,d\log r$ and $-\Delta_{S^3}Y=8Y$. For $V_-=r^{-1}Mn$ with $M$ skew, $d^*dV_-=4r^{-2}V_-$ by zero divergence and the degree-one eigenvalue three. Thus the decrease from $\mathcal J(0)$ is
$$
              \tfrac14\langle |L_+|^2\rangle
                       +\tfrac12\langle |L_-|^2\rangle .
$$
These two squared norms are $4|F^+|^2/3$ and $6|F^-|^2$ respectively. For the first use $\sum_i(\eta_j n\cdot J_i n)(\eta_k n\cdot J_i n)=\delta_{jk}$. For the second use $\sum_i([J_i,J_j]n)\cdot([J_i,J_k]n)=8\delta_{jk}$. Apply the colour average above and note that the two-form bases have squared length two. Hence $\mathcal J(V)=-8|F^-|^2/3$, giving (26).

The term before averaging is at most of order $\rho^2$. More precisely,
$$
 S(A_{\rho,U})-S(A)-2\pi^2
       =2\pi^2\rho^2\sum_i (F^-\cdot J_i)\cdot U_i+o_A(\rho^2)
$$
uniformly in $U$, where the first dot contracts two-form indices. Indeed for cap cutoff $\chi(r)$ the leading term is $2\int F^-\cdot(d\chi\wedge I)$. The average of $n_\mu n_\nu$ is $\delta_{\mu\nu}/4$ and $\int \chi'(r)r^2/(r^2+\rho^2)\,dr=-1+O(\rho^2/R^2)$. The quadratic cap correction in $F_{I_c}^-$ costs $O(\rho^4/R^2)$ in this pairing. The variation of $F_A$ costs $O_A(\rho^2 R)$ and the other linear pairings cost $O_A(\rho^2 R^2)$. Thus for fixed $g>0$ the remainder after the linear term in the exponential of the action difference after removing $2\pi^2$ is $O_{A,g}(\rho^4)$. By (26),
$$
  \mathbb E_U e^{-[S(A_{\rho,U})-S(A)]/g^2}
  = e^{-2\pi^2/g^2}\exp\left[
       \frac{16\pi^2}{3g^2}\rho^4\log(R/\rho)|F^-|^2+
                    o_{A,g}(\rho^4\log(R/\rho))\right].            \tag{29}
$$
The choice of $V$ minimises (27) among the indicated corrections with $\int_{S^3}n\cdot V(n)\,d\Omega=0$ for each colour rotation. Indeed (28) gives $2L+d^*dV$ purely radial with constant radial coefficient on the sphere. The first variation in this class is zero and the quadratic remainder is nonnegative. The constraint matters because a multiple of $d\log r$ with constant colour has zero exterior derivative but can pair with the residual radial term.

This is an integral over colour orientation for a prescribed smooth background. The gain has the form of a curvature-squared term. It supplies neither a comparison of the quantum measures under this change of field nor a mass term for the connection.

## An oriented Wilson probe

An individual planar trace on the BPST field is insensitive to the sign of the charge, even off centre. Indeed the affine plane and the centre lie in a proper affine subspace. A reflection fixing it pointwise exchanges the two dualities and proper rotations about the centre act by colour conjugation. This also applies to products of such classical traces.

Take instead the simple polygon with successive directions
$$
       1,2,3,4,-1,-2,-3,-4
$$
and side $\ell$, with the centre of its enclosing cube at the origin. For the quantum statements take an admitted class of this shape. Its chord–arc constant is four by the opposite vertices, the separation of nonadjacent edges and the bound two on adjacent edges, so this uses $\Lambda_*\ge4$ in the [admissibility condition](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L152). Write $D(O)$ for one minus the normalised fundamental trace on the rotated polygon. Define real probes with Haar probability on $O(4)$ by
$$
        S_\ell=\int D(O)\,dO,\qquad
        P_\ell=\int \det(O)D(O)\,dO,\qquad
        N_\pm=S_\ell\mp3P_\ell .
$$
In the quantum correlation functional the one denotes the empty list and the trace is the prescribed loop insertion. We take products only at disjoint placements.

**Classical calibration.** At the centre of a smooth field,
$$
 S_\ell=\tfrac12\ell^4|F|^2+O_A(\ell^5),\qquad
 P_\ell=\tfrac16\ell^4(|F^+|^2-|F^-|^2)+O_A(\ell^5),\qquad
 N_\pm=\ell^4|F^\mp|^2+O_A(\ell^5).                               \tag{30}
$$
Indeed the area two-form $D$ of the unit polygon has entries $\oint x_i\,dx_j=1$ for $i<j$. Thus $|D|^2=6$, $D\cdot *D=2$. In radial gauge the log holonomy is $\pm\ell^2 F\cdot OD+O_A(\ell^3)$, with the sign depending only on the transport convention. The trace deficit is half its squared norm to leading order. Under proper rotations the two three-dimensional spaces of two-forms rotate independently, so the mean of $|F\cdot OD|^2$ is $(4|F^+|^2+2|F^-|^2)/3$. Improper rotations interchange the weights. This proves (30). In particular $N_+$ measures the curvature in (26) on smooth fields. We do not use (30) as an expansion of the quantum operators.

**Quantum signs.** For a displacement $z$ longer than twice the support radius, put $C_{st}(z)=\mathcal W_\xi(N_s;N_t+z)$, where the semicolon denotes the connected two-point function and $s,t\in\{1,-1\}$. Then
$$
 \begin{aligned}
 C_{st}(z)&=A(|z|)-9st\,B(|z|),\\
 A(|z|)&=\mathcal W_\xi(S_\ell;S_\ell+z)\ge0,\qquad
 B(|z|)=-\mathcal W_\xi(P_\ell;P_\ell+z)\ge0,\\
               C_{+-}(z)&\ge |C_{++}(z)| .                         \tag{31}
 \end{aligned}
$$
A reflection fixing the two centres makes the mixed terms vanish. Reflection in the midplane gives both signs by [centred reflection positivity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L127). More precisely with $z$ along time and $d$ above the support radius, $A(2d+t)$ and $B(2d+t)$ are the transfer correlations of the centred vectors of the respective probes at time $d$. Thus each is a Laplace transform of a positive measure. Equation (31) requires no stochastic interpretation of the individual traces. It gives no strict positivity of $B$ without a separate nonvanishing argument.

**Cancellation required of a single-instanton contribution.** For an uncapped BPST field of either sign and radius $\rho$, let $p_\rho(x)$ be the classical $P_\ell$ at displacement $x$ from its centre. Uniformly for $\ell/\rho$ sufficiently small,
$$
 p_\rho(x)=\pm4\ell^4\frac{\rho^4}{(\rho^2+|x|^2)^4}
                         (1+O(\ell/\rho)).
$$
Indeed $|F(x)|^2=24\rho^4/(\rho^2+|x|^2)^4$. In a ball of radius $2\ell$ around $x$, $|\nabla_A F|\le C |F(x)|/\rho$ by the explicit formula, giving the stated relative error in radial gauge. For $|z|\ge4\rho$ this yields
$$
 c\,\ell^8\rho^4 |z|^{-8}
 \le \int_{\mathbb R^4} p_\rho(x)p_\rho(x+z)\,dx
 \le C\,\ell^8\rho^4 |z|^{-8}.                                    \tag{32}
$$
For the lower bound use $|x|\le\rho$. For the upper bound at least one distance is at least $|z|/2$ and the integral of $|p_\rho|$ is $O(\ell^4)$. In particular the two signs add here.

If a description of the quantum covariance assigns a positive single-instanton term of this form with radii in a fixed interval, the remaining terms must cancel at least its whole size by (31). This holds regardless of the mass gap. The charge-even correlation in (31) has no such sign cancellation. The coefficient in (29) identifies the relevant classical observable but does not bound that quantum correlation at large separation.

## Interaction of two full bubbles

For two centres at distance $D$ let $u=\rho/D$, $v=\sigma/D$, where $\rho,\sigma$ are the two radii. There are explicit families of smooth connections with relative orientations averaged by Haar measure for which, as $u,v\to0$,
$$
\begin{aligned}
 \log\mathbb E e^{-(S_{+-}-4\pi^2)/g^2}
   &=\frac{128\pi^2}{g^2}u^4v^4
        \left(\frac{\log(1/u)}{(1+v^2)^4}
              +\frac{\log(1/v)}{(1+u^2)^4}\right)+O_g(u^4v^4),\\
 -C_g u^4v^4\ \le
 \log\mathbb E e^{-(S_{++}-4\pi^2)/g^2}&\le0 .                     \tag{33}
\end{aligned}
$$
The signs indicate the two charges and $g>0$ is fixed. These are action weights for the specified fillings. The leading interaction of opposite signs is attractive and has algebraic range. We keep the complete tails since the action error of capping either bubble at distance comparable to $D$ is of order $u^4$ or $v^4$.

**Construction.** Dilate to $D=1$ and start with the two singular-gauge potentials, independently conjugated. Near centre one put the second potential in radial gauge about that centre on the ball of radius $1/8$, extending the change of gauge by the identity outside radius $1/4$. This is possible using a cutoff on the logarithm of radial parallel transport. The second potential and its first two derivatives in this region are $O(v^2)$ before the change by the explicit formula, and the transport differs from the identity by $O(v^2)$ with the same derivative bounds. Use the same construction with the roles exchanged. Each change commutes with conjugating its own field. Suppress the other potential inside each core as for $A_c$ in (26), and take the sum. Add the correction of (28) in each ball of radius $1/8$, reflecting coordinates at a negative core. This gives the regular instanton near each centre in the corresponding inner frame. The two transitions have total degree equal to the sum of the signs. The potential at infinity in the exterior frame is $O(|x|^{-3})$.

For opposite signs the Haar average has a geometric description. Compare the two curvature frames at the centres by parallel transport along the segment joining them. The two original potentials annihilate its tangent. Each radial gauge transformation is the identity on the segment, including in the interpolation. At either centre the other curvature has the opposite duality, so only the tangential correction $L_-$ in the corresponding frame occurs. Thus transport in the common exterior frame is trivial along the segment. Passing to regular frames at its ends adds fixed rotations from the two radial directions. The relative rotation of the transported curvature frames therefore has Haar law.

**Mean action.** Before adding the two corrections, cutting off the background potentials at the opposite cores changes the sum of the individual actions by $O(u^4v^4)$ since the radial potential is $O(v^2r)$ near the first centre and conversely. For their sum all cross terms except half the squared norm of the mixed bracket vanish in the orientation mean. Indeed each field and its curvature have mean zero, and the contraction of one curvature with the mixed bracket is linear in the other independent colour frame. Outside both balls the remaining integral costs $O(u^4v^4)$ by the tail bounds.

In the first ball the leading bracket is tangential, so half its squared norm equals the squared norm of its anti-self-dual part for a positive first core. For the change on adding the correction use the anti-self-dual form of the action, since the correction is supported strictly inside the annulus and leaves the charge fixed. This gives exactly (27), with no cap term. Here $|F|=O(v^2)$, the radial error in the potential is $O(v^2 r^2)$, and the curvature differs from its central value by $O(v^2 r)$. Thus the error terms in the linear and quadratic expansions preceding (28) are bounded respectively by
$$
 C v^2(u^2/r+u^4/r^4),\qquad C v^2(u^4/r^2+u^6/r^6).
$$
The quadratic error pairs with curvature of size $O(v^2)$, giving total integrated error $O(u^4v^4)$ as for the linear terms. The reflected calculation applies at a negative core. For opposite signs the full central squared curvature $24v^4/(1+v^2)^4$ enters (26), and for equal signs the opposite projection is zero. Adding the two balls gives the claimed logarithmic coefficients in the mean action.

For opposite signs the absolute interaction before averaging is $O(u^2v^2)$. The two unchanged curvatures are pointwise orthogonal by duality. In the first ball the mixed bracket and curvature change from the correction are bounded by $Cu^2v^2/(r^2+u^2)$, while the core curvature is bounded by $Cu^2/(r^2+u^2)^2$. Their product integrates to $O(u^2v^2)$, as do the pairings with the background, including its cutoff region. The same holds in the second ball and the exterior estimate is immediate. Taylor expansion of the exponential now costs $O_g(u^4v^4)$. For equal signs $S_{++}\ge4\pi^2$ by the charge and the lower bound follows by Jensen. This proves (33).

## What screening would have to change

There is a constraint even if the instanton centres are correlated. We state it conditionally, since the continuum construction gives no decomposition into a point process of instantons. Fix a compact range of radii $I\subset(0,\infty)$ and use the exact uncapped classical response $p_\rho$ in (32) for the positive sign. The negative sign gives $-p_\rho$ by reflection. Let
$$
 C(x)=\mathcal W_\xi(P_\ell;P_\ell+x).
$$
Suppose that for all sufficiently large $|x|$ one has
$$
 C(x)=
   \int (p_\rho*p_\sigma)(x-y)\,K(dy,d\rho,d\sigma)
      +\int p_\rho(x-y)\,L(dy,d\rho)+R(x),                        \tag{34}
$$
where the kernel measures have finite total variation and finite absolute eighth moments in $y$, and $R$ has finite absolute moments through order eight. In a sum of profiles plus a fluctuating field, $K$ would be the covariance measure of the signed centres per unit four-volume, $L$ the sum of the two cross terms, and $R$ the remaining covariance. All orders of dependence of the centres are allowed.

If
$$
                   \int \rho^4\sigma^4 K(dy,d\rho,d\sigma)>0,        \tag{35}
$$
then for every sufficiently large $D_0$,
$$
                \int_{|x|>D_0} |x|^6 |C(x)|\,d^4x=\infty .         \tag{36}
$$
In particular (34)–(35) would exclude a mass gap. For a stationary process (35) is the limiting variance per unit volume of the sum of the signed fourth powers of the radii in expanding cubes. Indeed divide the volume of intersection of a cube and its translate by the cube volume and apply dominated convergence. For instance (35) follows by addition of conditional variances if, after exposing the other variables, the sum is additive in independent fair choices in a positive density of disjoint regions, each with change bounded below in modulus.

**Proof.** Use the Fourier transform with kernel $e^{-ikx_1}$ and $k>0$. At infinity $p_\rho$ has a uniform expansion in inverse even powers of $|x|$ starting with $4\ell^4\rho^4 |x|^{-8}$. Indeed on translating the fixed polygon by $t e_1$ the regular potential on its sides is analytic in $1/t$ near zero, uniformly in the orientation and $\rho\in I$. The ordered integral series for the holonomy converges there uniformly by the factorial bound on the ordered volumes. The orientation integral is even in $t$ by proper rotations. The leading coefficient follows from (30), since the relative variation of the curvature across the polygon at this distance in radial gauge is $O(\ell/|t|)$.

Keep the three powers through $|x|^{-12}$ outside a fixed ball. The remainder has a finite eighth moment. For the retained powers the radial integral is a multiple of
$$
 k^j\int_{kD_0}^\infty t^{-1-j}
        \int_{S^3}\cos(t n_1)\,d\Omega(n)\,dt,\qquad j=4,6,8 .
$$
Taylor expansion below $t=1$ gives a polynomial through order eight and a single logarithm at order $j$. Thus uniformly on $I$,
$$
 \widehat p_\rho(k)=A_\rho(k)
    +(b_\rho k^4+c_\rho k^6+d_\rho k^8)\log(1/k)+o(k^8),\qquad
 b_\rho=\frac{\pi^2\ell^4}{24}\rho^4 .
$$
Here $A_\rho$ is a polynomial and $\int_{S^3} n_1^4\,d\Omega=\pi^2/4$.

Extend $C$ by zero inside $D_0$. The correction to (34) has compact support and is integrable. Substituting the expansions and using the moment bounds, the coefficient of $k^8\log^2(1/k)$ in the real part of $\widehat C$ is exactly $\int b_\rho b_\sigma\,dK$, strictly positive by (35). The terms with just one profile cannot contribute to this coefficient.

If the integral in (36) were finite, the single logarithms through order six would vanish by differentiability. The remainder after the sixth Taylor polynomial would then be positive for small positive $k$. But $C\le0$ by (31), and
$$
       \cos z-1+z^2/2-z^4/24+z^6/720\ge0
$$
by integrating $1-\cos z\ge0$ six times. Hence the remainder is nonpositive. This proves (36). A gap would give exponential decay by the positive transfer representation in (31).

**Effect of the tail in (33).** The signed pair contribution suggested by (33) has longer range than the kernels just considered. Suppose one adds to $K$ in (34) a density in $y$ of the form
$$
       -|y|^{-8}\log|y|\,K_1(d\rho,d\sigma)+O(|y|^{-8})
$$
at large distance, with $K_1$ nonzero and positive, error in total variation on the radii and a bounded extension at short distance. This is the sign for the covariance of signed centres since opposite signs contribute negatively. Its contribution to $C(x)$ is
$$
 -|x|^{-8}\log|x| \int m_\rho m_\sigma\,dK_1+O(|x|^{-8}),
             \qquad m_\rho=\int p_\rho(x)\,d^4x .                   \tag{37}
$$
In fact $p_\rho*p_\sigma$ has bounded first absolute moment and tail $O(|x|^{-8})$ uniformly by (32). On displacements of this convolution below $|x|/2$ use the first derivative of the leading tail. Above $|x|/2$ use the pointwise bound on the convolution and integrability of the added kernel. This proves (37). For $\ell$ small compared with $\min I$, $m_\rho>0$ by (32). The other kernel terms in (34) are $O(|x|^{-8})$ by splitting at the same distance and using the eighth moment. Thus with an exponentially decaying $R$, retaining that pair tail changes the sign in the required direction but still precludes a gap.

These are restrictions on a proposed decomposition. Neither (34) nor (35) follows from the continuum Wilson correlations. The missing estimate concerns the change in the quantum field around a bubble, including the cancellation of the algebraic tails if a gap holds.

## Screening by neutral pairs

The condition (35) can be dropped for a local change that preserves total charge, even if it also preserves several moments. Assume (34) for a stationary locally finite signed process $Z(dx,d\rho)$ of centres with finite local second moments and covariance measure $K$ per unit volume. Fix an integer $j\ge0$ and assume $K,L,R$ have finite absolute moments through order $m=12+2j$. If the Wilson state has a gap, then for every bounded ball $B$ and every harmonic polynomial $h$ on $\mathbb R^4$ of degree at most $j$,
$$
        \int_{B\times I}h(x)\rho^4\, Z(dx,d\rho)
             \quad\text{is determined by the centres outside }B.   \tag{38}
$$
Here determination is up to null sets. In particular $m=14$ excludes a local switch creating a pair of opposite charges of the same radius at distinct points. Its change in the vector of first moments is $\rho^4(x_+-x_-)$. There is no independence assumption on the switches in different balls.

To prove this, write $k\in\mathbb R^4$ and use the same Fourier convention as in (36). The expansion there extends to
$$
 \widehat p_\rho(k)=A_\rho(|k|^2)
       +|k|^4\log(1/|k|)\,B_\rho(|k|^2)+o(|k|^m),\qquad
 B_\rho(0)=\pi^2\ell^4\rho^4/24
$$
with polynomials depending on $m$. Indeed keep all powers through $|x|^{-4-m}$, leaving a remainder of finite absolute $m$th moment uniformly in the radius. A gap gives a finite $m$th moment of $C$ off the fixed ball by (31). The same argument applies if just this moment is finite.

Put
$$
   S(k)=\int B_\rho(|k|^2)B_\sigma(|k|^2)
                e^{-ik\cdot y} K(dy,d\rho,d\sigma).
$$
In (34) the whole coefficient of $\log^2(1/|k|)$ through order $m$ is $|k|^8$ times the Taylor polynomial of $S$ through order $m-8$. All other terms have at most one logarithm, including the cross terms and the change inside the fixed ball. Along each ray a Taylor expansion of $\widehat C$ through order $m$ forces every double-logarithm coefficient to vanish. Consequently
$$
                         S(k)=o(|k|^{4+2j}).                       \tag{39}
$$
This estimate is uniform in direction by the moment assumption. Also $S$ is nonnegative by the covariance identity below.

Take $\chi$ smooth, compactly supported and equal to one near zero. For homogeneous harmonic $h$ of degree $d\le j$ set $f_T(x)=h(x)\chi(x/T)$. The centred statistic with test function $B_\rho(-\Delta)f_T(x)$ has variance
$$
 (2\pi)^{-4}\int |\widehat f_T(k)|^2 S(k)\,d^4k
     =(2\pi)^{-4} T^{4+2d}
                   \int |\widehat f_1(p)|^2 S(p/T)\,d^4p=o(1).
$$
The identity follows by inserting the covariance measure and Fourier inversion. Use (39) near zero and rapid decay against the polynomial growth of $S$ elsewhere. On $B$ the test function equals $B_\rho(0)h$ for large $T$ by harmonicity. Thus the mean of the whole statistic minus its observed exterior part converges in mean square to the interior contribution. This proves (38) by linearity.

With all moments finite the exterior determines the entire measure of signed fourth powers inside. Indeed two possible finite configurations giving the same harmonic moments have a difference $\sum_i a_i\delta_{x_i}$ on distinct points. Choose orthonormal $e,f$ so $(e+if)\cdot x_i$ are distinct. Each $((e+if)\cdot x)^l$ is harmonic. The Vandermonde matrix therefore gives $a_i=0$ for all $i$.

This conclusion uses the unmodified tails of the classical profiles in (34). The proof gives no determination property for a general quantum state without that representation.

## All characters of a square

There is a further restriction using only squares, valid also when the eight-segment polygon is unavailable. For each $n\ge1$ choose an admitted square of side $\ell_n$ small enough to use every representation through highest weight $n$. Expand
$$
              (1-\tfrac12\operatorname{Tr}U)^n
                       =\sum_{a=0}^n c_{na}\frac{\chi_a(U)}{a+1}.
$$
Such coefficients exist by the character recurrence $\chi_{a+1}=\chi_1\chi_a-\chi_{a-1}$. Use the corresponding **linear combination** of the continuum loop insertions, averaged over orientations. No coincident products or multiplicative identities for renormalised loops are used. Take its centred correlation at separated placements.

Suppose the analogue of (34) holds for these correlations with a common covariance measure $K$ for the centres counted without signs, and with the respective classical square profiles. Allow separate cross terms and remainders for every $n$, all of finite absolute moments of every order. If $K$ also has all these moments, a gap implies that $\widehat K(k)$ vanishes to every order at zero as a measure on $I^2$. In particular, if $K$ has an exponential moment in the centre displacement, then $K=0$.

Indeed for a square the leading classical deficit at infinity is $2\ell_n^4\rho^4|x|^{-8}$ by the area formula in (30) with a simple unit bivector. It is independent of duality. The averaged $n$th power therefore has leading tail $2^n\ell_n^{4n}\rho^{4n}|x|^{-8n}$. The same radial integration gives a first logarithm at order $8n-4$ with coefficient $b_n\rho^{4n}$, $b_n\ne0$, followed by higher even powers times a single logarithm.

Fix a unit direction $e$. If $\widehat K(te)$ has a first nonzero Taylor coefficient $K_d$ at order $d$, this coefficient is a positive semidefinite kernel and $d$ is even. Indeed for each continuous complex function on $I$ the corresponding quadratic form of $\widehat K(te)$ is nonnegative for both signs of $t$ by stationarity and Fourier inversion, and polarisation detects every nonzero kernel. At order $16n-8+d$ the double logarithm of the measured covariance has coefficient
$$
                b_n^2\int \rho^{4n}\sigma^{4n}
                                   K_d(d\rho,d\sigma).
$$
A gap forces this coefficient to vanish for every $n$ by the transfer argument of (31) for the real rotation averages. Positivity now annihilates the span of all the $\rho^{4n}$. It is dense in $C(I)$ because $I$ is bounded away from zero. This contradicts $K_d\ne0$. Varying $e$ proves the assertion, and an exponential moment gives analytic continuation and Fourier uniqueness. Zero covariance would make the centre measure deterministic, which for a stationary locally finite point process leaves only the empty process.

In particular, an exponentially clustering population of unmodified BPST profiles with short-range cross terms and remainder of this kind cannot establish a gap for the Wilson family. This argument imposes no constraints on profile changes for which (34) fails.

## The quantum response close to the light cone

We now drop (34) entirely. For the probe $N_+$ of (30)–(31), let $w$ be the centred vector with time margin $d$ measured from its centre. Thus its norm and transfer correlation use $N_-$ on the reflected side. Allow $k=1$ or $3$ spatial directions. Average each centred list over proper rotations of time and those directions, as in (14) for $k=1$, with linear combinations at a common margin. Let $w_i$ be any finite or countable family of such vectors with possibly different margins $d_i>0$. Write
$$
 \mathcal A(\psi)=\sum_i\int_{\mathbb R^k}
                    |\langle S_x w_i,\psi\rangle|^2\,d^kx,\qquad
             M=\Big(H^2-\sum_{j=1}^kP_j^2\Big)^{1/2}.
$$
The sum can include arbitrary weights by scaling the vectors. Take $l(E)=1$ or $l(E)=1-e^{-2sE}$, $s>0$. If $\mathcal A(\psi)\le C\langle\psi,l(H)\psi\rangle$ then
$$
     \mathcal A(\psi)
           \le 9C\left\langle\psi,\frac M H l(M)\psi\right\rangle, \tag{40}
$$
with zero on the vacuum. For $k=1$ the bound with $l=1$ applies to every finite family. Indeed the spatial Gram kernel of each vector is integrable by the radial identity preceding (13) and clustering, so use the convolution argument in (11). For $N_+$ it is explicitly $C_{+-}(\sqrt{4d^2+x^2})$ in radial notation.

**Proof.** First take a finite family. By the zero angular coefficient of (8), including polarisation after translating to a common margin, the joint spectral measures of $w_i,w_j$ have the form
$$
         e^{-(d_i+d_j)E}\frac{d^kp}{2E}\,\nu_{ij}(dm),
             \qquad E=\sqrt{m^2+|p|^2},\qquad m\ge0,                   \tag{41}
$$
with $p$ the corresponding spatial momentum and $\nu$ a positive matrix measure. Indeed remove the exponential and use the boost argument of (8) in each direction, keeping the transverse momenta fixed, with a smooth function of $E^2-|p|^2$ times a smooth function of $p$, both compactly supported. In the coordinates $(m^2,p)$ all momentum derivatives of the resulting measure multiplied by $E$ vanish distributionally. Thus it factors with Lebesgue measure in $p$. Centring removes the origin.

Take a scalar dominating measure $d\mu$ and vectors $v_i(m)$ with Gram matrix $d\nu/d\mu$. On the joint spectral subspace generated by the $w_i$ use $d^kp\,d\mu$ and representatives $e^{-d_i E}v_i(m)/\sqrt{2E}$. The orthogonal complement contributes zero. By Plancherel the assumed bound says that for almost every $p$ the map
$$
   (a_i)\longmapsto(2\pi)^{k/2}
          \sum_i a_i\frac{e^{-d_i E}v_i(m)}{\sqrt{2E l(E)}}
                    \quad\text{into }L^2(d\mu)
$$
has norm at most $\sqrt C$. This is the adjoint of the analysis map after dividing the input by the square root of the weight, initially away from zero energy. Take $p\to0$ along a common sequence for a countable dense set of coefficients. Fatou gives the same bound with $E=m$ and excludes an atom at $m=0$, since $E l(E)\to0$ there.

At $0<m\le |p|/2$ put $b=|p|+m-E\in[0,|p|/2]$. In the last map with denominator $\sqrt{2m l(m)}$, replace the numerator exponentials at zero momentum by
$$
      e^{-d_i E}=e^{-d_i m}
           \sum_{j=0}^{\infty} e^{-d_i|p|}
                        \frac{(d_i|p|)^j}{j!}\,(b/|p|)^j .
$$
The multiplier of the coefficients has norm at most one at every order, and the multiplier on the output has norm at most $2^{-j}$. Thus the new map costs at most $2\sqrt C$. By duality this is the desired estimate with input weight $m l(m)/E$ on this part. On $m>|p|/2$ we have $E/m\le\sqrt5$ and $l(E)/l(m)\le E/m$, so the original estimate costs at most $\sqrt{5C}$ in the new norm. Combine the two orthogonal input pieces by Cauchy–Schwarz, giving (40). Increasing finite subsums proves the general case.

In particular at fixed $s$ and $H\le E_0$ a family satisfying the transfer-loss comparison obeys
$$
 \mathcal A(\psi)\le C_{s,E_0} C\,\epsilon^2\mathcal L_s(\psi)
        \qquad\text{on } M\le\epsilon H,\quad 0<H\le E_0.         \tag{42}
$$
Here one factor $\epsilon$ comes from the measure on the boost orbit and the other from the loss. If arbitrarily small positive energies occur, the spectrum meets these regions even with $E_0/2<H<E_0$, for every $\epsilon>0$. Indeed boost a point of sufficiently small positive energy along direction one to energy $3E_0/4$, preserving $M$. Thus a lower comparison with the loss on this one fixed energy interval would suffice. The upper comparison does not give it.

For $k=3$ the time difference in (11) has a different behaviour. For one such $w$ write $\nu$ for its measure in (41), $v=(1-T(r))w$ and $F(R)=\langle w,T(R-2d)w\rangle$. Then
$$
 \lim_{\lambda\downarrow0}
 \sup_{0\ne\psi\in\mathbf1_{(0,\lambda]}(H)\mathcal H}
 \frac{\int_{\mathbb R^3}|\langle S_yv,\psi\rangle|^2\,dy}
      {\mathcal L_s(\psi)}
 =\frac{(2\pi)^3r^2}{4s}\nu(\{0\}),\qquad
 \lim_{R\to\infty} R^2 F(R)=2\pi\nu(\{0\}).                         \tag{43}
$$
An empty supremum is zero. Indeed the first supremum is the essential supremum in $p$ of
$$
    (2\pi)^3\int_{E\le\lambda}
          \frac{(1-e^{-rE})^2 e^{-2dE}}{2E(1-e^{-2sE})}\,d\nu(m)
$$
by the same Plancherel computation. The measure is finite on compact mass intervals by integrating (41) over $1<|p|<2$. The integrand tends uniformly to $r^2/(4s)$ as $\lambda\downarrow0$ and the atom contributes throughout $0<|p|<\lambda$. For the second limit scale $p$ by $1/R$ in (41) on $m\le1$. The majorant $e^{-|p|}/(2|p|)$ has integral $2\pi$ and only $m=0$ survives. The part $m>1$ costs at most $R^2e^{2d-R}\|w\|^2$.

For $w$ itself the bound by $C\mathcal L_s$ holds exactly when $\int_{[0,1]} m^{-2}d\nu(m)<\infty$, equivalently $\int_{2d}^\infty R^3F(R)\,dR<\infty$. Indeed omit the difference factor and energy cutoff in the last integral in $m$. Its supremum occurs as $|p|\downarrow0$ by monotonicity, and the part $m>1$ is finite by (41) on the same momentum annulus. Integrating $R^3e^{-RE}$ in $R$ and then in $d^3p/(2E)$ gives order $m^{-2}$ for $0<m\le1$ by rescaling $p=mz$, with divergence at zero. Above mass one use exponential decay from $2d$. For $N_+$ this is precisely integrability at infinity of $A+9B$ in four dimensions by (31).

## The response of separated pairs

Let $\Delta=\inf(\operatorname{spec}H\setminus\{0\})$. If $\Lambda>2\Delta$, there are orthonormal vectors $\psi_j$ in the band $\Lambda/2<H<\Lambda$ such that, for the *entire* integral $\mathcal B$ on the left of (25),
$$
 \sum_{j\ge1}\mathcal B(\psi_j)
                 \le C_{\Delta/\Lambda}\,q_0^4r_{q_0}\Lambda .      \tag{44}
$$
We use the size condition of (24). One can include both orders of difference and average the orientations. Thus the response can be arbitrarily small even relative to the loss, which is at least $1-e^{-s\Lambda}$ on these unit vectors. The constant stays bounded for $\Delta/\Lambda\le1/4$.

**Proof.** The joint energy-momentum spectrum $\Sigma$ is closed under addition. Indeed for two positive-time test functions $F,G$ take $u_y=[F\cup(G+y)]$ with $y$ spatial. For each $t\ge0,z\in\mathbb R^3$,
$$
 \lim_{|y|\to\infty}\langle u_y,T(t)S_z u_y\rangle
 =\langle [F],T(t)S_z[F]\rangle\langle [G],T(t)S_z[G]\rangle
$$
by [clustering](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132) between the two groups. Take finite linear combinations of lists, so disjointness holds eventually. The measures have bounded masses by the case $t=0,z=0$. The functions $e^{-tE+iz\cdot p}$ with $t>0$ span a self-adjoint algebra dense in $C_0$ of the forward cone by Stone–Weierstrass. Hence the convolution of the two spectral measures is supported on $\Sigma$. Density supplies vectors with positive measure in any given neighbourhoods of two spectral points, proving addition.

Every $(m,0)$ with $m>2\Delta$ belongs to $\Sigma$. Boost a point of positive energy below $m/2$ to energy $m/2$ and add its spatial rotation with opposite momentum. Choose a bounded open interval $J$ with closure in $(\max(2\Delta,\Lambda/2),\Lambda)$ and a momentum ball $D$ about zero with $\sqrt{m^2+|p|^2}<\Lambda$ on $J\times D$. Choose $|D|\ge c_{\Delta/\Lambda}\Lambda^3$ by scaling, using $J=(5\Lambda/8,3\Lambda/4)$ when $\Delta\le\Lambda/4$. Take disjoint open subintervals $J_j\subset J$ and let $Q_j$ project onto invariant mass in $J_j$.

On each nonzero $Q_j\mathcal H$ spatial momentum has Lebesgue spectral type. Indeed average the scalar spectral measure of any unit vector there after three successive coordinate boosts against a strictly positive probability density in the rapidities. From each timelike point the resulting momentum is a diffeomorphic function of the rapidities onto $\mathbb R^3$. Each step changes only its own momentum coordinate to $p_i\cosh b_i+E_{\rm in}\sinh b_i$, with derivative the positive outgoing energy. The averaged measure is therefore equivalent to Lebesgue measure. On a null set its mass is zero for every boost by strong continuity. Conversely any set of positive Lebesgue measure has nonzero projection.

Thus in each subspace choose $\psi_j$ with momentum law $\mathbf1_D\,d^3p/|D|$. For example take a single unit vector and a countable dense set of its boosts as above. Their momentum densities are jointly positive almost everywhere in the sense that at least one is positive, by continuity on projections and the averaged measure. Partition $D$ according to the first such density $f$. On each piece restrict the corresponding vector and multiply by $(|D|f)^{-1/2}$ using spectral calculus. The pieces sum orthogonally.

For any $u$, Plancherel gives
$$
 \sum_j\int|\langle S_y u,\psi_j\rangle|^2\,d^3y
 \le \frac{(2\pi)^3}{|D|}\sum_j\|Q_j Q_\Lambda u\|^2
 \le \frac{(2\pi)^3}{|D|}\|Q_\Lambda u\|^2 .                      \tag{45}
$$
Indeed the spatial translates of $\psi_j$ span a copy of $L^2(D,d^3p/|D|)$ with $\psi_j$ represented by one. Project $u$ onto this copy before taking the Fourier transform.

By the convolution estimate after (25) it remains to sum $r_q^{-3}\|Q_\Lambda u_q\|^2$. In (24) average the centres $r_q\mathbb Z^3$ over a fundamental cube, using just the term at $q$ with starting index $q$. Apply the resulting bound to $v=Q_\Lambda u_q$. The overlap $|\langle S_yv,v\rangle|$ is at least $\|v\|^2/2$ on $|y|\le1/(2\Lambda)$ by the cone bound. Hence
$$
 c\Lambda^{-3}r_q^{-3}\|v\|^4\le Cq^4r_q\Lambda\|v\|^2 .
$$
Sum after division, omitting zeros, to get (44).

By (45) the same sequence has vanishing integrated response to *any* additional measurable family of vectors $u_\alpha$ with $\int\|Q_\Lambda u_\alpha\|^2\,d\alpha<\infty$, including fixed chiral probes and products on compact sets of disjoint placements with finite weights. This concerns squared matrix elements against vectors created from the vacuum. We next allow all outgoing states of lower energy.

## Energy transferred by the magnetic contrast

There is a response acting on the incoming state which kills the vacuum and permits every downward transition. We use the Euclidean BPST profile as a test function for real-time translations, without continuing the connection to a real-time solution. For $r=r_q$ and $\kappa r/L<\rho\le\kappa r$ put
$$
 h_\rho(t,x)=1-\tfrac12\operatorname{Tr}U_{C_q+(t,x)}(A_\rho),
 \qquad \nabla_r^2 f(t)=f(t+r)-2f(t)+f(t-r).
$$
Here $A_\rho$ is the smooth charge-one connection, so $0\le h_\rho\le2$, $\|h_\rho\|_1\le Cr^4$ by the curvature estimate after (25). Let $A$ be any contraction in the [local algebra](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1327) of a double cone of radius $3r$ about zero, allowed to depend on $q$, and set
$$
 A(t,y)=e^{itH} S_y A S_{-y}e^{-itH},\qquad
 D_{\rho,z}=\left[r^{-4}\int
      \nabla_r^2 h_\rho(t,y-z)\,\nabla_r^2 A(t,y)\,dt\,d^3y\right]_{-},
 \qquad z\in\mathbb R^3 .
$$
The subscript retains transfers $\omega=E_{\rm out}-E_{\rm in}<0$ in the time translation of $A$, defined below. Also use the original first difference $f(t+r)-f(t)$ on both factors, weighting each downward amplitude by $\sqrt{1-e^{-2r|\omega|}}$. The squared weight is the transfer loss over time $r$ at the energy removed. Moving the first difference in the pairing onto the second factor gives the following two multipliers, indexed by their order at zero,
$$
 m_{5/2}(\omega)=4\sin^2(r\omega/2)\sqrt{1-e^{-2r|\omega|}},
 \qquad m_4(\omega)=16\sin^4(r\omega/2).
$$
Use $D^{(\alpha)}$ for the response with multiplier $m_\alpha$ on negative transfers. On the matching classical deficit at $z=0$ both signals are positive. Indeed each is the integral of $r^{-4}m_\alpha|\widehat h_\rho|^2$ over negative frequencies with Plancherel measure. This is half the full integral by reality, strictly positive since the multiplier vanishes only on a null set and the deficit is nonzero near $\rho=\kappa r$. Continuity and dilation give a uniform lower bound there.

For $\psi\in Q_\Lambda\mathcal H$ and $r_{q_0}\Lambda\le1$,
$$
 \int_0^{\kappa r_{q_0}}\int_{\mathbb R^4}
       \|D^{(\alpha)}_{\rho,z}T(|u|)\psi\|^2\,du\,d^3z\,\frac{d\rho}{\rho^5}
   \le C\langle\psi,(r_{q_0}H)^{2\alpha-4}\psi\rangle .              \tag{46}
$$
Here $(u,z)$ is the Euclidean centre. Its time coordinate gives the propagation from the initial time to the measurement. The real variable $t$ in the test function is relative to the measurement. The weight is the full measure of balls in (25). At $\alpha=5/2$ the right side is bounded by $C\mathcal L_{r_{q_0}}(\psi)$ on this band. At $\alpha=4$ there is an additional factor $(r_{q_0}\Lambda)^3$.

**Proof.** Split the negative half-line by a smooth partition $\chi(\omega/\delta)$ with dyadic $\delta>0$ and $\operatorname{supp}\chi\subset[-2,-1/2]$. Write $B_\delta(y)$ for $A(t,y)$ integrated against the inverse kernel of $m_\alpha(\omega)\chi(\omega/\delta)$, with the convention that the kernel pairs with $e^{it\omega}$. It lowers energy by at least $\delta/2$ by spectral approximation on bounded intervals. More explicitly use
$$
 D^{(\alpha)}_{\rho,z}=r^{-4}\sum_\delta\int h_\rho(t,y-z)
             e^{itH}B_\delta(y)e^{-itH}\,dt\,d^3y
$$
on bounded input energies. Only $\delta\le2\Lambda$ acts on the input. For these scales the kernel is bounded by
$$
             C_N (r\delta)^\alpha\delta(1+\delta|t|)^{-N}
$$
by rescaling and integration by parts. This gives norm convergence on bounded input energies. By locality
$$
  K_\delta=\int\|[B_\delta(y),B_\delta(0)^*]\|\,d^3y
                 \le C(r\delta)^{2\alpha}\delta^{-3}.
$$
Indeed at times $t,t'$ the commutator vanishes for $|y|>6r+|t-t'|$. Integrate the volume of the remaining ball against the two kernel bounds.

For a bounded spatial region let $a_E$ be the squared norm on $Q_E\mathcal H$ of $\psi\mapsto(B_\delta(y)\psi)_y$ in spatial $L^2$. Then $a_E=0$ below $\delta/2$ and
$$
                       a_E\le K_\delta+a_{E-\delta/2}
                   \quad (E\ge\delta/2).
$$
Indeed the outputs lie below or at $E-\delta/2$. On this output space compose the map with its adjoint, dropping the input projection in the upper bound. The kernel $B_\delta(y)B_\delta(x)^*$ has commutator part bounded by $K_\delta$ by the row and column sums. The reversed part pairs $B_\delta(x)f(y)$ with $B_\delta(y)f(x)$, costing at most $a_{E-\delta/2}\|f\|^2$ by Cauchy–Schwarz. Iterate and exhaust space. Thus at $E=\Lambda$,
$$
 \int\|B_\delta(y)\psi\|^2\,d^3y
 \le C r^{2\alpha}\delta^{2\alpha-4}\Lambda\|\psi\|^2 .
$$
The same bound holds after translation in time. Convolution against $r^{-4}h_\rho$ costs a bounded factor by the triangle inequality. The square roots sum geometrically over $\delta\le2\Lambda$ since $\alpha>2$.

Decompose $\psi$ in bands $\psi_a$ with $a/2<H\le a$, $a=\Lambda 2^{-j}$, $j\ge0$. The vacuum gives zero. Taking $a$ in place of $\Lambda$ gives
$$
 \|D^{(\alpha)}_{\rho,\cdot}T(|u|)\psi_a\|_{L^2(d^3z)}
              \le C r^\alpha\sqrt a\,e^{-|u|a/2}\|H^{\alpha-2}\psi_a\|.
$$
Squaring the sum and integrating over $u$ costs the matrix $4\sqrt{ab}/(a+b)$, with bounded row sums on the geometric sequence. Integrate over the radius interval at cost $Cr^{-4}$ and sum the geometric series in $r$. This proves (46).

**The Wilson square.** Fix an energy bound $E_*>0$. For an even nonnegative Gevrey test function $f$ as in [the time-smearing construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1295), of integral one and support in $|t|\le\eta r$, $\eta<1$, set
$$
        X=1-\Phi_{C_q}(f),\qquad M_q=\max(1,\|XQ_{E_*}\|).
$$
Use the fundamental square. The [block estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1305) gives $M_q<\infty$, and $X$ is symmetric on the common domain. Equation (46) holds with $A=X/M_q$ for $\Lambda\le E_*$. Indeed only the commutator compressed to $Q_\Lambda$ occurs in the proof. On this subspace the two factors in either pairing are bounded by one and the commutator still vanishes at spacelike separation. To drop the input projection take the squared norm of the integrated adjoints on outputs in $Q_{E-\delta/2}$, where each adjoint acts by the conjugate time kernel. Equivalently one works with pairings of vectors in the common domain throughout. This proves the same recursion. One may replace $h_\rho$ in the definition by $f*_t h_\rho$ to match the classical reading of $X$. This preserves the bounds and the strictly positive classical calibration before division by $M_q$ for sufficiently small fixed $\eta$, by continuity after dilation. No uniform bound on $M_q$ is used.

Let $P_I=\mathbf1_{[\Lambda/2,\Lambda]}(H)$ and $v=P_I A\Omega$. When $r\Lambda$ is sufficiently small and $v\ne0$ we have
$$
 \int_{\kappa r/L}^{\kappa r}\int_{\mathbb R^4}
       \|D^{(\alpha)}_{\rho,z}T(|u|)(v/\|v\|)\|^2\,du\,d^3z\,\frac{d\rho}{\rho^5}
       \ \ge\ c(r\Lambda)^{2\alpha-4}\|v\|^2.                               \tag{47}
$$
Indeed retain just the vacuum component on the output. For input $v$ it is the integral against the joint spectral measure of $v$ of
$$
 m_\alpha(-E)\,e^{-|u|E}\,r^{-4}\widehat h_\rho(E,p)\,e^{-ip\cdot z}
$$
with Fourier kernel $e^{-i(Et+p\cdot x)}$, using the chosen profile. The negative transfer restriction retains the entire matrix element. For $\rho/r$ close to $\kappa$, $r^{-4}\widehat h_\rho(0,0)\ge c$ since the deficit is nonnegative and large near the centre. Its change at $(E,p)$ is $O(r\Lambda)$ by the first moment and the cone bound. Thus on $|z|+|u|\le c'/\Lambda$ the real part of the multiplier is at least $c(r\Lambda)^\alpha$. Integration proves (47). The vector $v$ is nonzero precisely when $P_I B_q\Omega\ne0$, since on this band
$v=-M_q^{-1}\widehat f(H)e^{rH}P_I B_q\Omega$
and $\widehat f$ is positive there.

**Transfers to the vacuum.** In fact the entire vacuum contribution is small, even for the unnormalised $X$. For $100\Lambda\sup_{q\ge q_0}d_q\le1$, the left side of (46) with $P D^{(\alpha)}$ in place of $D^{(\alpha)}$ and $A=X$ is bounded by
$$
        C d_{q_0}^2\,\langle\psi,
              H^2(r_{q_0}H)^{2\alpha-4}\psi\rangle .                \tag{48}
$$
Indeed put $v_1=(1-T(r))B_q\Omega$. By (23) at $s=1/a$ the spatial Gram kernel of $T(s)(1-T(2s))^{-1/2}v_1$ has $L^1$ norm at most $C r^2d_q^2 a$. Undo the spectral multipliers on $a/2<H\le a$ and apply the formula after (47). Since $(1-e^{-rH})^{-1}$ there costs at most $C/(ra)$, convolution and duality give
$$
      \int |\langle S_y X\Omega,\psi_a\rangle|^2\,d^3y
                  \le C(d_q^2/a)\|\psi_a\|^2 .
$$
In the vacuum amplitude the remaining multiplier $m_\alpha(-H)$ costs at most $C(ra)^\alpha$. After convolution with the profile the estimate on each band in the proof of (46) thus gains a factor $d_q a$ in norm. The same integration and summation prove (48) since $d_q/r_q\asymp(\log q)^{80}$.

On the incoming band $\Lambda/2<H\le\Lambda$ retain in (46) only the scales $\delta\le\epsilon\Lambda$, $0<\epsilon<1$. The geometric sum in its proof gives the additional factor $\epsilon^{2\alpha-4}$ in the squared bound. Thus for the first difference only transitions to *positive* energies removing a fixed fraction of the input energy could supply a uniform fraction of the loss. For the second difference even the full response is of smaller order. The estimates give no lower bound on the response of the surrounding quantum field to a change of topological sector.

## What the magnetic contrast detects

For each BPST field there is a smooth finite-action connection with $\operatorname{tr}(F\wedge F)=0$ pointwise giving the **same square holonomy at every time through the spatial centre**, in a common choice of frame. These holonomies alone can be matched at arbitrarily small action. With finite action one can in addition match $\int h_\rho$ exactly. For the latter connection write $h_\rho^0$ for the translated square deficit and $D^{(\alpha),0}$ for the response of (46) with this profile. Then
$$
 \int_0^{\kappa r_{q_0}}\int_{\mathbb R^4}
 \|(D^{(\alpha)}_{\rho,z}-D^{(\alpha),0}_{\rho,z})T(|u|)\psi\|^2
              \,du\,d^3z\,\frac{d\rho}{\rho^5}
 \le C\langle\psi,(r_{q_0}H)^{2\alpha}\psi\rangle .                 \tag{49}
$$
For the first difference this is at most $C(r_{q_0}\Lambda)^4\mathcal L_{r_{q_0}}(\psi)$. The quantum state and operator $A$ are the same on both sides of this comparison.

**Construction.** Dilate to $r=1$, with the square centred in the $12$-plane. At each time $t$ put the instanton in spatial radial gauge about zero. The change of gauge is the identity at the spatial origin. The connection remains invariant under $(t,x)\mapsto(-t,-x)$ since the regular potential and the radial paths have this symmetry. Parametrise the half perimeter from the bottom midpoint to the top midpoint via the right edge by $-1/2\le s\le1/2$, stopping to infinite order at the turns and endpoints. Write its pulled-back connection as $a(t,s)\,ds$, extending $a$ by zero. On the other half, parametrised by the negative of the same path, it is $a(-t,s)\,ds$.

Uniformly in the rescaled radius, $|a|+|\partial_t a|\le C(1+|t|)^{-4}$. Indeed the spatial radial potential is the integral along the radius of the transported curvature contracted with the radial vector, with weight the path parameter. On the fixed square the curvature and its time derivative obey this bound by the explicit formula. The derivative of radial transport is bounded by the integral of the time derivative of the original spatial potential along the radius.

Take an even smooth cutoff $\chi$ in two dimensions, equal to one near zero and supported in a disc of radius $1/8$. Put
$$
 A^0=\big[\chi(x_1-1/2,x_3)a(t,x_2)
            -\chi(x_1+1/2,x_3)a(-t,-x_2)\big]\,dx_2 .
$$
Along the right edge upwards and the left edge downwards the two half transports occur in their original order. The horizontal edges contribute identity. Thus the full transports agree after the base frames are identified. Every curvature component contains $dx_2$, so $F^0\wedge F^0=0$ and the action is at most $C(\|\nabla\chi\|_2^2+\|\chi\|_2^2)$. Taking $\chi(w)=\eta(\log(1/(8|w|))/n)$ with a smooth step $\eta$ from zero to one on $[0,1]$ makes the gradient integral $O(1/n)$ by polar integration and the other integral tends to zero.

The deficit of $A^0$ is even under inversion. Its integral tends to zero uniformly as $n\to\infty$. Indeed it is bounded by a constant times the sum of the squared line integrals of $|A^0|$ along the two vertical edges. Integrate over translations and use Cauchy–Schwarz to obtain $C\|\chi\|_2^2$. The second absolute moment is bounded as well by the time decay and bounded spatial support of the readings. In contrast $\int h_\rho$ is bounded below on the compact interval of rescaled radii by continuity and the strictly positive leading deficit at infinity from the square calculation after (39).

Fix $n$ making the integral smaller than the target throughout. Add pairs of inversion-related translates of a smooth compactly supported form $b\,dx_2$ in a fixed colour direction with nonzero circulation on some unit square. Place their supports far enough apart spatially that no translated square meets two supports or both an added support and the original field. The deficits add exactly. For small positive amplitudes the added integral increases strictly and continuously from zero since the trace on each square is the cosine of the amplitude times its circulation. A fixed finite number of pairs suffices to cover the bounded range of missing integrals. Choose the common amplitude by continuity. This preserves inversion symmetry, the central holonomies and vanishing Chern density. Scaling back,
$$
 \int (h_\rho-h_\rho^0)=0,\qquad \int x(h_\rho-h_\rho^0)(x)\,d^4x=0,
 \qquad r^{-4}\int |x|^2|h_\rho-h_\rho^0|(x)\,d^4x\le Cr^2 .
$$

**Quantum estimate.** In the proof of (46) before convolution, on input band $a/2<H\le a$ the output energies are at most $a$. Translating the operator by $(t,y)$ conjugates it by $e^{itH}S_y$. Each of two derivatives in the displacement therefore costs at most $2a$ per coordinate in the same spatial $L^2$ bound, by the cone bound on both sides. Taylor subtraction in the convolution against the profile difference gains $C(ra)^2$ in norm by the three moment estimates. The same summation proves (49), also after common smearing by $f$. Thus the leading low-energy response of this measurement can be reproduced with zero topological charge. The comparison concerns the profile in the measurement and gives no change of measure for the quantum fields.

**All parallel planes.** Write a point as $(y,z)$, where $y$ is in the plane of the square and $z$ in its orthogonal complement. Let $b=\epsilon r$ and let $g_b$ be the convolution of $|s|$ on the line with an even smooth probability density supported in $(-b,b)$. Put
$$
           \Phi_b(y,z)=(y,g_b(|z|),0),\qquad A_b=\Phi_b^*A_\rho .
$$
This is smooth by evenness. It has zero Chern density since the map has rank at most three. For $|z|\ge b$ **every** loop in the affine plane at $z$ has its original Wilson trace. Indeed on that plane $\Phi_b$ agrees with a proper rotation of the transverse coordinates. A proper rotation acts on the three self-dual matrices in the regular potential by an $\mathrm{SO}(3)$ matrix, hence by constant colour conjugation.

The action of $A_b$ is at most $\pi^2$, half the BPST action, and tends to $\pi^2$ as $b\downarrow0$. In the two plane directions and the radial and angular transverse directions the singular values are $1,1,|g_b'|,0$. In any orthonormal frame each BPST curvature component has squared norm $4\rho^4/(\rho^2+|x|^2)^4$. Thus
$$
       |F_b|^2=(1+2|g_b'|^2)\frac{4\rho^4}
                     {(\rho^2+|y|^2+g_b(|z|)^2)^4}
                  \le \tfrac12 |F_{A_\rho}|^2
$$
by $g_b(s)\ge|s|$ and $|g_b'|\le1$. Use dominated convergence.

In particular one can approximate the entire profile in (46) with this action bound. Its error in $r^{-4}L^1$ is $O(\epsilon^2)$ since the difference is supported in $|z|<b$ and each deficit is bounded by $C(1+|y|/r)^{-8}$ there by the curvature estimate. Thus the squared response difference is bounded by $C\epsilon^4$ times the right side of (46) by its convolution proof. This construction uses one fixed plane orientation for all the loops.

**Several orientations.** Twenty fixed orientations of infinitesimal squares suffice to detect a smooth BPST field's duality up to an overall sign, with a quantitative estimate. Identify curvature at a point with $F:\Lambda^2\mathbb R^4\to\mathbb R^3$ in the colour norm above. Put $c(x)=4\rho^4/(\rho^2+|x|^2)^4$. For the BPST field $|FD|^2=c$ on all unit simple bivectors $D$. This is the limit of twice the trace deficit divided by the fourth power of the side on smooth fields.

The unit simple bivectors are $(u+v)/\sqrt2$ for unit $u,v$ of opposite dualities, by $D\wedge D=0$. A symmetric quadratic form vanishing on these bivectors has zero mixed block by changing the sign of $v$, and its diagonal blocks are opposite scalar matrices by varying $u,v$ independently. Thus the sole ambiguity is a multiple of $*$. Choose twenty such $D_j$ whose evaluations span the dual of the quotient by this line in the space of symmetric $6$ by $6$ matrices.

Suppose on a connected region that
$$
             \max_j\big||FD_j|^2-c\big|\le\epsilon c .
$$
By finite dimensional norm equivalence $F^*F=cI+\gamma *+O(\epsilon c)$ with continuous $\gamma=\operatorname{Tr}(*F^*F)/6$. Since the rank is at most three, applying this formula to a unit vector in the kernel gives $||\gamma|-c|\le C\epsilon c$. For small enough $\epsilon$ the sign is constant. In that duality the block $F_s$ has least singular value at least $\sqrt c$, and $\|F_s^*F_{-s}\|\le C\epsilon c$. Hence
$$
      |F_{-s}|\le C\epsilon\sqrt c,\qquad
      |F_s|^2-|F_{-s}|^2=(6+O(\epsilon))c .                       \tag{50}
$$
Here the final norms are Hilbert–Schmidt. In particular on a ball of radius $M\rho$ about the centre, $M\ge1$, the absolute value of the charge integral in units of a BPST charge is at least $1-C(\epsilon+M^{-4})$ by integrating and bounding the omitted tail. This uses the small-square limit on *smooth fields*. We next replace pointwise control by an integrated estimate.

**A bound at one physical side length.** Let $A$ be a smooth finite-action connection on $\mathbb R^4$ with $d_A^*F\in L^2$ and $Q(A)=(4\pi^2)^{-1}\int(|F^+|^2-|F^-|^2)$. Choose a finite family of planes including the twenty above, with positive weights satisfying $\sum_j w_jD_j\otimes D_j=I$ on two-forms. For instance complete each chosen plane to the six coordinate planes in an adapted frame and give each occurrence weight $1/20$. At any side length $\ell>0$ let $U_j(x)$ be the holonomy of the centred square at $x$ in that plane. Set
$$
 g=\sqrt c,\quad
 W_j(x)=\ell^{-2}\sqrt{2(1-\tfrac12\operatorname{Tr}U_j(x))},
 \qquad
 \mathcal E_\ell=2S(A)-4\pi^2+
               2\sum_j w_j\int g(g-W_j)\,d^4x .
$$
Then $\mathcal E_\ell\ge0$ and for some $c_0>0$ depending only on the fixed family,
$$
 |Q(A)|\le\tfrac12\quad\Longrightarrow\quad
       \mathcal E_\ell\big(1+\rho^2\|d_A^*F\|_2^2\big)\ge c_0 .      \tag{51}
$$
Thus at small Yang–Mills force, matching the integrated square readings and the action of one bubble costs a definite error in the neutral sector.

**Proof.** Write $a_j=|FD_j|$ and $K_j$ for averaging over the centred planar square. The chord length from identity in the unit quaternions is at most the length of the path of holonomies obtained by sweeping the square. The variation formula bounds the latter by the curvature integral, so $W_j\le K_ja_j$. Equivalently take axial gauge with the first component zero and the second zero on the starting edge, and integrate its derivative along the first coordinate. Since $\sum_jw_j=6$, $6\int g^2=4\pi^2$ and $K_j$ is self-adjoint,
$$
 \mathcal E_\ell\ge
 \sum_j w_j\big(\|a_j-K_jg\|_2^2+\|g\|_2^2-\|K_jg\|_2^2\big)
 \ge c_1 e,\qquad e=\sum_j w_j\|a_j-g\|_2^2 .
$$
Indeed the Fourier multiplier of $K_j$ is a product of two sinc functions in $[-1/\pi,1]$, so $(1-t)^2\le C(1-t^2)$ on its range.

Dilate to $\rho=1$ and take $e$ small, since otherwise the conclusion follows. Put $\gamma=\operatorname{Tr}(*F^*F)/6$, and $Y=\|d_A^*F\|_2$. The matrix argument of (50), which bounds $||\gamma|-c|$ by $C\max_j|a_j^2-c|$ without a smallness assumption, gives
$$
       \big\||\gamma|-c\big\|_1\le C\sqrt e,\qquad
       \int_{\{|F|>C_2\}}|F|^2\le C e
$$
by Cauchy–Schwarz and $|F|^2=\sum w_j a_j^2$, taking $C_2$ large. In particular $\|F\|_2$ is bounded. Choose a fixed ball $B$ about zero carrying at least $99/100$ of $\int c$.

We claim $\|\nabla_A F\|_{L^2(B)}\le C(1+Y)$. For a smooth cutoff $\chi$ supported in $2B$ and equal to one on $B$, integration by parts in the covariant derivatives gives
$$
 \|\nabla_A(\chi F)\|_2^2
       \le C(1+Y^2)+C\int |F||\chi F|^2 .
$$
Indeed expanding $\|d_A(\chi F)\|_2^2+\|d_A^*(\chi F)\|_2^2$ leaves the gradient square and commutators $[\nabla_i,\nabla_j]=[F_{ij},\,\cdot\,]$ after exchanging the two derivatives in the cross terms. Use $d_AF=0$ and the product rule. The last integral below $C_2$ is bounded. Above $C_2$ it costs $C\sqrt e\|\chi F\|_4^2\le C'\sqrt e\|\nabla_A(\chi F)\|_2^2$ by the scalar Sobolev inequality applied to $|\chi F|$ and $\big|\nabla|\chi F|\big|\le|\nabla_A(\chi F)|$. Absorb this term.

On $B$ truncate $2\gamma/c$ to $[-1,1]$, obtaining $u$. Its gradient is supported up to null sets on $D=\{|\gamma|\le c/2\}\cap B$. There $\max_j|a_j-g|\ge c_B>0$ by (50), hence $|D|+\int_D|F|^2\le C_B e$. Differentiating the invariant quadratic form gives
$$
 \|\nabla u\|_{L^1(B)}
       \le C_B\int_D(|F||\nabla_AF|+|F|^2)
       \le C_B\sqrt e(1+Y).
$$
The $L^1$ Poincaré inequality and $|u|=1$ off $D$ give a sign $s$ with $\|u-s\|_{L^1(B)}\le C_B\sqrt e(1+Y)$. Indeed the absolute value of the mean differs from one by at most the mean oscillation plus $|D|/|B|$. Since $|\gamma-cu|\le ||\gamma|-c|$ on $B$, integration there and the bound on $\int_{B^c}|\gamma|$ give
$$
              |Q(A)|\ge 0.98-C_B\sqrt e(1+Y).
$$
This proves (51) after rescaling.

**Sharpness.** Pull the charge-one field of radius one back by $(x,t)\mapsto(x,g_b(t))$, now smoothing the absolute value in just one coordinate with a fixed rescaled density. The Chern density is odd, hence the charge is zero. Off $|t|<b$ the field is an instanton or its reflection and every $a_j$ equals $g$. In the strip $|F|\le C(1+|x|^2)^{-2}$ and $|d_A^*F|\le C b^{-1}(1+|x|^2)^{-2}$ for $0<b\le1$ by the chain rule and $|g_b''|\le C/b$. Thus $e=O(b)$ and $Y^2=O(b^{-1})$. For each $b$, $\mathcal E_\ell\to e$ as $\ell\downarrow0$ by the smooth square limit and $W_j\le K_ja_j$ with uniform $L^2$ bound, first pairing on compact sets and then controlling the tail of $g$. Choosing $\ell$ small enough gives $\mathcal E_\ell=O(b)$. The power in (51) is therefore sharp.

This force bound is classical. The continuum Wilson functional gives correlations of individually normalised insertions. It supplies neither a samplewise chord length $W_j$ nor a bound on the force of the fields producing those correlations.

## Separation at fixed positive loop size

The force in (51) can be eliminated. There is a fixed finite choice of the square orientations and weights above, and constants $c_*,C,h_0>0$, such that for $h=\ell/\rho\le h_0$,
$$
 \begin{aligned}
 |Q(A)|\le\tfrac12 &\quad\Longrightarrow\quad
                        \mathcal E_\ell(A)\ge c_*h,\\
 &\mathcal E_\ell(A_\rho)\le Ch^2 .
 \end{aligned}                                                       \tag{52}
$$
The first bound holds for all smooth finite-action connections. Its order is sharp. The same square statistic is used on every field.

**Orientations and local variance.** Work at $\rho=1$. In addition to the twenty planes take the coordinate squares and squares with sides parallel to
$$
              e_i+\theta e_k,\quad e_j\qquad(i,j,k\text{ distinct}),
$$
with axes normalised and with one small fixed $\theta>0$ to be chosen. Complete to orthonormal frames and weight as before, dividing by the number of frames. The minimum weight is bounded below independently of $\theta$. Put
$$
 R_j=K_ja_j^2+g^2-2g W_j,\qquad
 R=\sum_j w_j\big(R_j+(a_j-g)^2\big)+h^2|F|^2 .
$$
Each $R_j\ge0$ by the square bound. We may assume $\mathcal E_\ell\le1$, so $\|F\|_2\le C$ by the bound on $e$ in (51). Thus
$$
                  \int R\le C(\mathcal E_\ell+h^2).
$$

Take concentric cubes $U,V$ of sides $12h,4h$. There is a gauge on $U$ with $\int_U |A|^2\le Ch^2\int_U|F|^2$. Indeed in radial gauge from $z\in U$,
$$
      |A(x)|^2\le Ch^2\int_0^1|F(z+t(x-z))|^2\,dt .
$$
Average in $z$ and integrate in $x$, changing $z$ below $t=1/2$ and $x$ above. In this one gauge, for every selected plane and every translation $w$ in the plane of length at most $h/4$,
$$
            \int_V |F(y+w)D_j-F(y)D_j|^2\,dy\le C\int_U R .          \tag{53}
$$
To prove this let $x$ range over the concentric cube of side $8h$ and denote its square by $C_x$ with interior $S_x$. Expanding parallel transport to first order with the unitary remainder, then applying Stokes to the linear term, gives
$$
 W_j(x)\le |K_j(FD_j)(x)|
       +C h^{-2}\left[(\int_{C_x}|A|)^2+\int_{S_x}|A|^2\right].
$$
Indeed the second ordered integral with the remaining transport has norm at most half the squared line integral. The area error is the bracket in $F$. Integrating the error in $x$ costs at most $C\int_U|A|^2$ by Cauchy–Schwarz on each edge and translation. The minimum, over colour vectors $b$ of length $g(x)$, of
$$
             h^{-2}\int_{S_x}|F(y)D_j-b|^2\,d^2y
$$
is $K_ja_j^2+g^2-2g|K_j(FD_j)|$. Its integral in $x$ is therefore bounded by $C\int_U R$. Compare $y$ and $y+w$ with the same minimiser and integrate. For each $y\in V$ the planar set of square centres containing both points has area at least $h^2/2$. Fubini in the plane and its orthogonal complement proves (53).

**Transverse variation.** Fix a large cube $B$ carrying at least $99/100$ of $\int c$, and partition it into cubes $P$ of side $d$ between $\theta h/100$ and $\theta h/50$. Let $U,V$ above be centred at $P$, and write $P^*$ for the concentric cube of side $3d$. In the gauge for $U$ the mean $\bar F$ over $P^*$ satisfies
$$
          \int_{P^*}|F-\bar F|^2
                      \le C\int_U R+C\theta^2 d^4 .                 \tag{54}
$$
Indeed (53) controls translations of $F_{ij}$ along $e_i,e_j$. For $|t|\le3d$ put $s=t/\theta$. Translate first by $s(e_i+\theta e_k)$ and then by $-se_i$. On the first segment (53) controls $F_{ij}+\theta F_{kj}$, on the second it controls $F_{ij}$. The extra term costs at most $C\theta^2(d^4+\int_U R)$ in squared norm since every translate of $P^*$ inside $U$ has this bound without $\theta^2$ on its curvature integral, by $|F|^2=\sum w_j a_j^2$ and boundedness of $g$. All intermediate starting cubes lie in $V$. Compose the four coordinate translations for a displacement in $P^*-P^*$ and average over pairs of points in $P^*$. This proves (54).

**Change of duality.** Call $P$ good if $\int_U R\le\eta d^4$. Fix $\theta,\eta$ sufficiently small and then take $h$ small. On every good cube there is a sign $s_P$ with
$$
             \int_{P^*}|\gamma-s_P c|\le\tau d^4,\qquad
             \tau<\tfrac1{100}\min_{2B} c .                         \tag{55}
$$
Indeed (54) and Cauchy–Schwarz give mean error $C(\sqrt\eta+\theta)$ on replacing $\gamma$ by $\operatorname{Tr}(*\bar F^*\bar F)/6$. For each of the original twenty directions $|\bar F D_j|$ differs from $g$ at the centre by at most $C(\sqrt\eta+\theta+d)$ by (54) and the terms $(a_j-g)^2$. Apply the matrix bound of (50) to $\bar F$ and use the bounded derivative of $c$. These estimates are independent of $\theta$ apart from the displayed errors. Adjacent good cubes have the same sign by integrating (55) over their common region of volume at least $d^4$.

Give all other cubes sign zero and let $s$ be the resulting function on $B$. Its total variation satisfies
$$
    |Ds|(B)\le C d^3\#\{P\text{ bad}\}
                         \le C_{\theta,\eta}(\mathcal E_\ell+h^2)/h .
$$
Indeed only faces next to bad cubes contribute. The $U$ have overlap at most $C(h/d)^4$. Also $\int_{\rm bad}|\gamma|\le C_{\theta,\eta}(\mathcal E_\ell+h^2)$ by $|\gamma|\le |F|^2/6$ and the same curvature bound as in (54). The $L^1$ Poincaré inequality on $B$ gives a constant sign $s_0$ with
$\|s-s_0\|_{L^1(B)}\le C_B|Ds|(B)+2|\{\text{bad}\}|$,
by the mean argument of (51). For this step function one can equally integrate along the four coordinate segments between two uniform points of $B$, charging each face its area times a constant depending on $B$. Using (55) and the tail estimate of (51) gives
$$
       |Q(A)|\ge 0.95-C\big(\sqrt{\mathcal E_\ell}
                                    +(\mathcal E_\ell+h^2)/h\big).
$$
Thus $|Q(A)|\le1/2$ forces $\mathcal E_\ell\ge c_* h$ for sufficiently small $h$.

**The two upper bounds.** On the unit instanton $W_j=g+O(h^2(1+|x|)^{-4})$ uniformly in the frame. Indeed in radial gauge at the centre of a square the potential is $O(h(1+|x|)^{-4})$ there. The curvature and its first two covariant derivatives are $O((1+|x|)^{-4})$ by the explicit formula. Expand the radially transported curvature along each radius to first order. The linear term integrates to zero on the centred square and the bracket and ordered transport errors above are $O(h^2(1+|x|)^{-8})$ after division by area. This proves the second line of (52). In the reflected example of (51) take $b=h$. Outside $|t|\le3h$ each square sees the instanton or its reflection, with the same estimate. Inside this region $W_j\le K_ja_j\le C(1+|x_{\rm spatial}|)^{-4}$. The action changes by $O(h)$, so $\mathcal E_\ell=O(h)$ at charge zero.

**A linear combination of Wilson insertions.** Fix $h$ small. In the term $\int g W_j$ restrict to a ball about the bubble and replace the chord length by
$$
     p_N(t)=2\sum_{k=0}^N\sqrt{k/N}\binom Nk t^k(1-t)^{N-k},
                   \qquad t=(1-\tfrac12\operatorname{Tr}U_j)/2 .
$$
By Jensen and the binomial variance, $0\le p_N(t)\le2\sqrt t$ and $2\sqrt t-p_N(t)\le 2/\sqrt N$ (divide the absolute error in $k/N$ by $\sqrt t$ for $t>0$). These changes increase $\mathcal E_\ell$, so the lower bound in (52) persists. On the instanton first take the ball large and then $N$ large so the total increase is at most $h^2$, using $gW_j\in L^1$. Both choices in rescaled coordinates depend only on $h$. One may use a smooth cutoff between zero and one in place of the ball.

Expand $p_N$ in normalised characters as after (39). The resulting functional is twice the action plus a constant minus a finite linear combination of spatially and temporally averaged square traces. For fixed $h$ choose the physical side small enough that all these characters are admitted, taking $\rho=\ell/h$. The Wilson part then defines a linear statistic of the continuum correlations. The pointwise comparison (52) uses smooth connections and their action. It gives no estimate on quantum weights in the two charge sectors.

**The same source in the continuum state.** Denote by $L_q$ the sum of the modified terms $\sum_jw_j\int g W_j$, with the compact cutoff supported in $|x|\le R\rho$, $\ell=r_q$ and $\rho=\ell/h$. Use the separately normalised Wilson insertions in the character expansion, with the trivial character represented by the empty list. For fixed $h,R,N$,
$$
            \sup_\xi \big\|[\tau_{R\rho+10d_q} L_q]\big\|
                    \longrightarrow0\qquad(q\to\infty).            \tag{56}
$$
Indeed $p_N(0)=0$, so the sum is a finite linear combination of differences of individual characters from one. At time margin $d_q$ the vector of each such difference is $o(1)$ in the coordinate orientations by the $G_1$ estimate of (20), including coordinate permutations of the cell. The orientation argument of (22) applied to the difference gives $o(1)$ at margin $10d_q$ uniformly over rotations. In its notation the supremum $M$ now satisfies $M^2\le o(1)M$. Spatial translations and additional positive time preserve the bound. The integral of the absolute weights is $O_{h,R,N}(1)$ since $\ell^{-2}\int_{|x|\le R\rho}g(x)\,d^4x=O_R(h^{-2})$. This proves (56).

On the classical instanton the same sum with ordinary traces equals $4\pi^2+O(h^2)$ by (52). Thus the reflected norm cannot dominate a fixed positive multiple of its squared classical value at arbitrarily small radii. Equation (52) separates classical actions with a Wilson source. Passing to a bound on the relative weights of rough quantum fillings at a fixed physical radius remains open.

## Energy transfer between excited states

There is a power gain in (46) for *all* downward transitions. We prove it by resolving the momentum transfer as well as the energy transfer.

**A light ray.** First take a contraction $A$ in the local algebra of a double cone of radius $3r$. Write $N=H-P_1\ge0$, $P_\perp=(P_2,P_3)$. Take Schwartz functions $f,g$ on $\mathbb R,\mathbb R^2$ respectively, with $\int f(s)e^{isv}\,ds$ supported in $v\le-1$. For $\delta r\le 1$ put
$$
 B=\int f(s)g(y)U(s,y) A U(s,y)^*\,ds\,d^2y,\qquad
 U(s,y)=\exp\big(i(sN+y\cdot P_\perp)/\delta\big).
$$
Then
$$
             \|[B,B^*]\|\le C r\delta,\qquad
             \|B Q_E\|^2\le C r E .                               \tag{57}
$$
Here $C$ depends only on the test functions. In the commutator, locality makes the integrand zero unless
$$
             |y-y'|^2\le 36(r\delta)^2+12r\delta |s-s'| .
$$
Indeed the longitudinal separation has the same magnitude as the time separation. Integrate the area of this disc against the absolute kernels, bounding one transverse density by its supremum. This proves the first estimate. With $R_u=\mathbf1_{[0,u]}(N)$, the range of $BR_u$ lies in $R_{u-\delta}$ by spectral approximation on bounded sets followed by exhaustion. Thus
$$
  \|BR_u\|^2=\|R_{u-\delta}BR_u\|^2
       \le \|B^*R_{u-\delta}\|^2
       \le \|BR_{u-\delta}\|^2+C r\delta .
$$
Starting below $\delta$ the norm is zero. Iterate from $u=2E$ and use $Q_E\le R_{2E}$. Crucially there is no cutoff on the ordinary energy during this iteration.

**A shell of transfers.** Let $k=(k_0,\mathbf k)$ be the outgoing energy and momentum minus the incoming ones. A smooth multiplier $\chi(k/\sigma)$ on translations acts on an operator by averaging its translates against the rescaled inverse Fourier kernel. It costs at most the kernel's $L^1$ norm on every energy compression. Products of multipliers correspond to composition by convolution. These assertions also apply between bounded energy projections for forms bounded there.

Take $\chi$ supported on $1/2\le |k|\le2$, and $0<\sigma\le 8E$, $rE\le1/32$. Denote the resulting operator by $A_\sigma$. Then
$$
                \|Q_E A_\sigma Q_E\|\le C_\chi (rE)^{1/2}.          \tag{58}
$$
Indeed split the shell by a smooth partition into regions where one of $\pm(k_0\pm k_i)$ is above a fixed positive constant in rescaled coordinates. Take adjoints and permute or reverse axes to have $k_0-k_1\le-c\sigma$ on the actual transfers. In (57) take $\delta=c\sigma/2$ and choose the two Fourier multipliers equal to one over the respective transfer ranges of $N/\delta$ and $P_\perp/\delta$. The first can still be supported below $-1$. Applying the piece of the shell multiplier to this $B$ gives exactly that piece of $A_\sigma$, proving (58).

If $A$ is instead closed and affiliated to this algebra with $\|A Q_E\|,\|A^*Q_E\|\le1$, the exponent in (58) can be taken to be $1/4$. Indeed write $A=V|A|$ and $A_D=V\min(|A|,D)$. By affiliation $A_D$ is local, and
$$
         \|Q_E(A-A_D)Q_E\|\le D^{-1}
$$
by Cauchy–Schwarz applied to $|A|V^*Q_E$ and $|A|Q_E$. Apply (58) to $A_D/D$ and take $D=(rE)^{-1/4}$. This covers the normalised smeared squares in (46) by [affiliation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1325).

Write $\gamma=1/2$ or $1/4$ respectively. Between intervals $I,J\subset[0,E]$ separated by $\lambda>0$,
$$
 \|\mathbf1_I(H)A\mathbf1_J(H)\|
       \le C(rE)^\gamma(1+\log(E/\lambda)).                       \tag{59}
$$
Only shells from $\lambda/2$ to $8E$ enter a smooth dyadic partition, by the cone bound. The argument works equally for separated regions of joint energy and momentum, even at equal energies.

**Summing over centres.** The estimate (46) improves to
$$
 C\langle\psi,(r_{q_0}H)^{2\alpha-4+\eta}\psi\rangle
         \qquad (r_{q_0}\Lambda\le 1/160),                         \tag{60}
$$
where one may take $\eta=\gamma$. Indeed in the proof of (46) on the band $a/2<H\le a$ both $B_\delta$ and its adjoint on $Q_a$ have output in $Q_{5a}$. On $Q_{5a}$ the transfer of $B_\delta$ has magnitude between $\delta/2$ and $20a$. Apply (58) and then the time multiplier defining $B_\delta$. This gives
$$
 \|Q_{5a}B_\delta Q_{5a}\|
         \le C (r\delta)^\alpha (ra)^\gamma(1+\log(2a/\delta)).
$$
Here the bounds on $A,A^*$ are needed on $Q_{5\Lambda}$, so take $5\Lambda\le E_*$ for the normalised square. The commutator in the recursion of (46) need only be compressed to $Q_a$. Its pointwise norm is at most twice the square of the last bound. It is also bounded by $C_m(r\delta)^{2\alpha}(1+\delta|y|)^{-m}$ by locality and the two kernel tails. Take their geometric mean for $m>6$ and integrate in $y$. This gains a factor $(ra)^\gamma(1+\log(2a/\delta))$ in the squared bound on each scale. The square roots still sum geometrically up to the logarithm because $\alpha>2$. The same band and radius summations prove (60). In particular the first difference gives a vanishing fraction of the loss as $\Lambda\downarrow0$ even with every outgoing state retained.

For translations by any spacetime vector $z$ we also have
$$
       \|Q_E(A(z)-A)Q_E\|\le C(rE)^\gamma\log(1+E|z|).             \tag{61}
$$
On a shell the extra multiplier $e^{ik\cdot z}-1$ costs $C\min(1,\sigma|z|)$ by translation of a smooth kernel equal to one in Fourier space on that shell. Sum over all shells below $8E$. The residual smooth cutoff to $|k|\le\sigma$ costs $C\sigma|z|$ on the original compression and tends to zero.

## The Wilson source on arbitrary incoming states

Use the planes of (52), choosing at least one spatial edge in every square. Every two-plane contains a spatial direction. For the completions choose one spatial axis also in its orthogonal complement. In the tilted squares of (53) one edge is already spatial and the two prescribed axes are unchanged. The proof of (52) therefore applies with this choice.

Write $X=C_q-\emptyset$ for the difference with one in any fixed character used in (56), and $b_X$ for the form obtained by removing both exterior heat factors from $B_d(X)$ as in [the boost calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1390). Take $d=d_q$, large enough for all the finitely many characters, and let $\epsilon_q=o(1)$ bound $\|B_d(X)\|$ for the coordinate squares. This follows from the $G_1$ bound of (20) by adding the outer intervals up to margin $d$. Then for the squares just specified and $dE\le1/2$,
$$
 \|B_{3d}(X)\|\le\epsilon_q,\qquad
 \|Q_E(b_X-b_{X_0})Q_E\|\le C\epsilon_q(dE)^2,                    \tag{62}
$$
where $X_0$ is any centred spatial square of the same class, and all squares are centred at zero.

**Rotation.** Fix one spatial edge direction, and rotate the other edge between time and a perpendicular spatial direction. At the two endpoints of this quarter turn the bounds at margin $d$ follow by spatial rotations. For $z=s+i\theta$ the form
$$
         F(z)=e^{isK}b_{R_\theta X}e^{-isK}
$$
is holomorphic between bounded energy projections by [the complex boost identity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1395), using the full rotation orbit as in [the small-energy estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1496). Here the starting square has a time edge. In the strip $0\le\theta\le\pi/2$ insert $e^{-w(z)H}$ on both sides, $w(z)=3d\cosh(z-i\pi/4)$. The resulting operator is bounded in the strip since
$$
 \operatorname{Re} w(z)\ge d e^{|s|},\qquad
 \|e^{dH}e^{-isK}e^{-w(z)H}\|\le1
$$
by the cone bound, and the interval norms at margin $d$ are bounded on the compact orbit for fixed $q$. The same estimate applies to $\overline{w(z)}$ on the first vector. The boundary norms are at most $\epsilon_q$. Apply the three-lines theorem on bounded energy projections, then density. At $s=0$ add the remaining heat factors up to $3d$. This proves the first bound on the whole orbit by spatial rotations and periodicity.

The half turn reverses the square orientation and moves its base point, leaving the $SU(2)$ character unchanged. Thus $Q_E F(z)Q_E$ has period $\pi i$ and norm at most $\epsilon_q\exp(6dE e^{|s|})$. Its Laurent series in $e^z$ contains only even powers. The circles of radii $dE,(dE)^{-1}$ bound the nonconstant coefficients of order $n$ by $e^6\epsilon_q(dE)^{|n|}$. Summing proves the second estimate for changes along the orbit. Two spatial squares with a common edge direction can both be compared with the square having this edge and a time edge. Arbitrary spatial frames can be joined by a bounded number of such changes. For example replace the first axis by a unit vector perpendicular to the old and new second axes, change the second axis, then set the first to its target. This proves (62).

**Energy transfer.** For the compact Wilson source $L_q$ of (56) let $a_q=R\rho+3d_q$, and choose the spatial and temporal cutoff radially. We have
$$
     \|B_{a_q}(L_q)\|\le C_{h,R,N}\epsilon_q .
$$
This follows from (62), interval composition and the bound on the integrated weights in (56). There is also a power bound at each fixed $q$. Let $I,J\subset[0,E]$ be intervals separated by $\lambda>0$. For $a_qE\le1/2$ and $E\le E_0/32$, with fixed $0<E_0\le1/r_q$,
$$
 \|\mathbf1_I(H)\, b_{L_q}\,\mathbf1_J(H)\|
       \le C_{h,R,N}\min\big(\epsilon_q,\,
          \epsilon_q(a_qE)^2+C_q(r_qE)^{1/4}(1+\log(E/\lambda))\big).
                                                                        \tag{63}
$$
The first bound follows by removing the exterior contractions. For the second use (62) and replace the placements of the resulting spatial square by the origin. Indeed translations act on the form by conjugation by spatial translations and, for a time shift $u$, by opposite factors $e^{-uH},e^{uH}$. The linear terms integrate to zero and the error on $Q_E$ costs $C_{h,R,N}\epsilon_q(a_qE)^2$ by Taylor's formula. Replace the spatial square form by the [smeared field](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1300) with an even test function of integral one supported in $[-r_q/2,r_q/2]$. The same error bound follows by evenness. Apply (59) to the resulting smeared fields. The constant $C_q$ includes the norms of the smeared fields and their adjoints on $Q_{E_0}$. No bound uniform in $q$ on these norms is needed. For fixed $\lambda/E>0$, (63) tends to zero uniformly over the small sizes $q\ge q_0$ by first using $\epsilon_q$ on the tail and then the second bound on the finite remainder.

Equation (63) controls transitions between distinct energy intervals. It does not control the part of the source acting within intervals of arbitrarily small relative width.

**The contribution within an energy interval.** Take a fixed centred bounded self-adjoint local observable $A$, or a centred real linear combination of the time-smeared squares above, with real test functions. Write $\psi_t=T(t)A\Omega$ and take $A\Omega\ne0$. Use fixed physical units of time and the reciprocal unit of energy. For $t$ sufficiently large and $0<E\le E_1$ with $E_1$ sufficiently small, we have
$$
 \frac{\|Q_E A\psi_t\|}{\|\psi_t\|}
 \le C_A\left((E+t^{-2})^\gamma\log t
                  +\frac{\|(1-Q_E)\psi_t\|}{\|\psi_t\|}\right).     \tag{64}
$$
Here $Q_E A$ denotes the bounded extension by adjunction, and $\gamma$ is as in (59). The estimate retains transitions of arbitrarily small energy difference, including zero. In particular take $A$ to be the centred spatial combination in the proof of (63) at fixed $q$. On replacing $Q_E A\psi_t$ by $Q_E(b_{L_q}-\mathcal W_\xi(L_q))Q_E\psi_t$, add $C_q(a_qE)^2$ on the right, by the same comparison and the tail term already present.

To prove (64), let $k$ have Fourier multiplier $e^{-v}$ for $v\ge0$, smoothly cut off to zero for $v\le-1$ with a Gevrey cutoff of order two. Thus $\int k=1$ and $|k(s)|\le C e^{-c\sqrt{|s|}}$ by integrating by parts using the $L^1$ derivative bounds $C^{n+1}(n!)^2$. Put
$$
 Z_b(y)=\int k(s) A(bs,y)\,ds .
$$
Here $A(v,y)$ is the real spacetime translate and $Z_b(y)\Omega=S_y\psi_b$. For the unbounded fields use pairings on bounded energy vectors, so that $Q_E Z_b(y)$ is bounded uniformly in $b,y$. By (61),
$$
 \|Q_E(Z_b(y)-A)Q_E\|\le C_A E^\gamma\log(1+E(b+|y|)).
$$
Take $b=t^4$, $|y|=t^{10}$. Locality gives
$$
        \|Q_E\big(Z_b(y)\psi_t-Z_t(0)S_y\psi_b\big)\|
                            \le C_A e^{-ct^3}.                     \tag{65}
$$
Indeed expand the pairing against a unit vector in $Q_E$. The two orders coincide when both integration variables have magnitude at most $t^6/4$, since the two localisation regions are spacelike separated. The complement costs the two kernel tails times $2\|AQ_{E_1}\|\,\|A\Omega\|$. For the smeared fields the interchange holds on the common domain before integration.

Write $D(t,E)=\|Q_E A\psi_t\|$. In (65) the first term can be replaced by $Q_E A\psi_t$ at cost $C_A E^\gamma\log t\,\|\psi_t\|+C_A\|(1-Q_E)\psi_t\|$. On the second term remove the translation from the output by unitarity and restrict the input $\psi_b$ to energies at most $u=t^{-2}$, losing $C_A e^{-t^2}$. On this input replace the translated $Z_t$ by $A$ using (61) at $\max(E,2u)$, costing $C_A(E+u)^\gamma\log t\,\|\psi_b\|$. The output above $2u$ and below $E$, when present, costs another such term by (59) since the gap to the input interval is at least $u$. Restoring the discarded input for the remaining term gives
$$
 D(t,E)\le D(t^4,2t^{-2})+
 C_A\big((E+t^{-2})^\gamma\log t\,\|\psi_t\|
              +\|(1-Q_E)\psi_t\|+e^{-ct^2}\big).
$$
Iterate without normalising. Subsequent norms decrease, and the energy tails at the next step cost at most $\|A\Omega\|e^{-2t^2}$. The remaining $D$ tends to zero by centring and vacuum uniqueness. The errors sum to the first displayed order. Finally $\|\psi_t\|\ge c_A e^{-C_A t}$ by its nonzero mass on a bounded energy interval, so division absorbs the exponential errors. This proves (64).

## Separated centred Wilson insertions

Let $X_i$ be centred planar Wilson loop insertions of fixed classes. Allow finite linear combinations and integration over compact sets of placements against finite measures, as in (56). Write $C_n(x_1,\ldots,x_n)$ for the expectation of their union after translations by $x_i$. For fixed $n\ge2$ put $d_i=\min_{j\ne i}|x_i-x_j|$. For $\min d_i$ sufficiently large,
$$
               |C_n(x_1,\ldots,x_n)|\le C_{n,X}\prod_i d_i^{-1}.    \tag{66}
$$
The constant is uniform over rotations and the ergodic states. The connected correlation satisfies the same bound by expansion in partitions. We also identify the leading term below.

**The normal boost.** On the shells of (58) a fixed planar loop satisfies both bounds
$$
        \|Q_E (b_X)_\sigma Q_E\|
            \le C_{\gamma,X,\chi}\min(E^\gamma,E\sqrt{E/\sigma})
             \qquad(0<\gamma<1,\quad 0<\sigma\le8E).              \tag{67}
$$
For small $E$ take one piece of the shell in the proof of (58), so that $k_0-k_1\le-c\sigma$. Rotate the loop into the spatial $23$-plane. This costs $O(E)$ also after the shell multiplier. Indeed the Laurent argument of (62) on the fixed compact orbit, now with all powers allowed, bounds the change by $O(E)$ for a time-space rotation using the circles $E,E^{-1}$. A bounded number of these rotations suffices. We put the loop centre in its plane. A bounded change of centre also costs $O(E)$ by the translation conjugations on $Q_E$. More generally truncating to orders $|j|<l$ costs $O_l(E^l)$ on any fixed annulus. Interpolation at $2l-1$ distinct fixed real rapidities expresses the truncated polynomial on the unit circle as a bounded linear combination of its values there on the positive real axis. In this plane the form is invariant under boosts in direction one. Indeed the Euclidean rotation fixes every point of the loop, so the holomorphic form in (62) is constant on the imaginary axis and hence everywhere on bounded energy projections.

Fix a small energy $e_*>0$ and boost the two external subspaces by the factor $b=e_*/E$ in the direction increasing $N$ by $b$. Their energies are now at most $e_*$. The transformed shell multiplier has the same kernel $L^1$ norm by linear change of variables. Its $N$ transfer is below $-bc\sigma$ and of order $b\sigma$, whereas its transverse momentum transfer is still $O(\sigma)$. On $Q_{e_*}$ one can recover the form from a real Gevrey smearing in time supported in a fixed small interval with integral one. Choose $e_*$ small enough that its Fourier multiplier has no zeros on $[-2e_*,2e_*]$ and apply a smooth compactly supported reciprocal there. This costs a fixed kernel norm.

For a local contraction in this frame repeat (57) with $sN/(b\delta)$ and $y\cdot P_\perp/\delta$, $\delta=c\sigma/2$. Take the two multipliers equal to one on the respective transfer ranges. The exceptional disc now has squared radius at most
$$
              36(r\delta)^2+12r\delta |s-s'|/b .
$$
Here $r$ bounds the fixed localisation radius and $rb\delta\le1$ by the choice of $e_*$. The commutator costs $Cr\delta/b$ and the iteration has at most $2e_* /(b\delta)$ steps. The resulting norm bound is $C\sqrt{re_*}/b=O(E)$ even as $\sigma/E\downarrow0$.

For the smeared field truncate its polar decomposition at $B=E^{-1/(2m)}$ as after (58). Every product of a fixed number of this field and its adjoint is bounded on $Q_{e_*}$ by the common domain estimates. Thus $\||A|^{2m}Q_{e_*}\|\le C_m$ for its closure and truncation costs $C_m B^{1-2m}$. Apply the contraction estimate to the truncated field divided by $B$, then the reciprocal and shell multipliers. The error plus $CBE$ is $O_m(E^{1-1/(2m)})$. This proves the first bound.

For the second bound work directly with the smeared field in the boosted frame. Include also a smooth cutoff in the transfer of $H$ equal to one on the transformed shell and supported in $[-C b\delta,C b\delta]$. Its averaging kernel in time is a fixed Schwartz function at width $1/(b\delta)$. The two averaging variables $v,v'$ in these units enlarge the exceptional disc to
$$
   |y-y'|^2\le b^{-2}
        \left[(6rb\delta+|v-v'|)^2+
                       2(6rb\delta+|v-v'|)|s-s'|\right].
$$
This uses the longitudinal separation $|s-s'|/(b\delta)$ as in (57). Thus on any fixed bounded energy projection the commutator pairing costs $C/b^2$, using the field and adjoint bounds there. In the iteration of (57) intersect $R_u$ with an energy cutoff starting at $e_*$. Each application lowers $u$ by $b\delta$ and increases the energy cutoff by at most $C b\delta$. In fact the output lies in this next intersection, so adjunction and the commutator bound on that intersection give exactly the same recursion. Starting at $u=2e_*$ all ordinary energies remain below $(1+2C)e_*$. Thus the squared norm costs at most $C b^{-2}e_* /(b\delta)$, proving (67) after applying the reciprocal and shell multipliers.

**Position derivatives.** Let $\partial b_X$ be any unit translation derivative in Euclidean space. On bounded energy projections these derivatives are commutators with $H$ or $iP_j$, up to signs. A derivative on a shell costs $C\sigma$ by Fourier inversion, inserting a smooth cutoff equal to one on the shell. The second bound of (67) gives
$$
        \|Q_E(\partial b_X)Q_E\|\le C_X\sum_{\sigma\le8E}
                         \sigma E\sqrt{E/\sigma}\le C'_X E^2        \tag{68}
$$
over a dyadic partition. The derivative of the remaining low-frequency part costs $O(\sigma)$ times the original compressed norm as its width $\sigma$ tends to zero. Consequently $\|T(t)(\partial b_X)T(t)\|\le C_X t^{-2}$ for large $t$. Indeed group the two energies according to the dyadic interval containing their maximum, using differences of the nested compressions at $E$ and $E/2$ so at least one heat factor gives $e^{-tE/2}$. Above a fixed energy use the interval bound with fixed margins. The estimate persists for complex translations of size $c t$ with $c$ small by the cone bound.

Choose a time direction in which each projected pair distance is at least $c_n$ times its length, by excluding a narrow equatorial band for each pair. In the ordered product allocate a heat margin $c_n d_i/3$ on both sides of each insertion, using the vacuum at the two ends. Differentiating once at every insertion and applying (68) gives
$$
        |\partial_1\cdots\partial_n C_n|\le C_{n,X}\prod_i d_i^{-2}.
$$
This bound holds in complex neighbourhoods of radii $c'_n d_i$ about the positions. Each factor can be moved independently by conjugating its form between the heat margins.

Choose unit vectors $v_i$ so that for $s_i,s_j\ge0$,
$$
 |x_i-x_j+s_i v_i-s_j v_j|\ge c''_n(|x_i-x_j|+s_i+s_j).
$$
Indeed for generic directions $v_i,v_j$ and the unit displacement are linearly independent for every pair. The best common lower bound on the least singular values is positive uniformly by compactness of all tuples of unit displacements. Integrate the mixed derivative along these rays. Boundary terms vanish by successive limits with the other points fixed, by centring and clustering. The absolute majorant $C\prod_i(d_i+s_i)^{-2}$ is integrable and proves (66).

**Leading term.** In a fixed ergodic state and at distinct points,
$$
 \lim_{R\to\infty} R^n C_n(Rx_1,\ldots,Rx_n)=
      \sum_{\mathcal P}\prod_{\{i,j\}\in\mathcal P}
                         \frac{c_{ij}}{|x_i-x_j|^2},               \tag{68a}
$$
with the sum over pairings, zero for odd $n$. Here $c_{ij}$ is $2\pi$ times the massless atom of the cross measure in (41) for the proper rotation averages, using real insertions and extending by linearity. The convergence is locally uniform away from coincidences.

First, with $a$ larger than the support radius of the list, $u_X=e^{aH}(1-P)[\tau_a X]$ differs from its proper rotation average by $o(E)$ on $Q_E$. In the Laurent series of the vacuum orbit, orders of absolute value at least two cost $O(E^2)$. For order $j=\pm1$ use (8). On writing $p=m\sinh s$, energy $m\cosh s$, the undamped measure on $m>0$ is $e^{2js}\,ds\,d\nu_j(m)$ since the generator in (8) is $\partial_s$. Neither null ray carries mass. A nonzero projection there off the origin would give uncountably many orthogonal nonzero projections by spatial rotations, contradicting separability. On $1\le |p|\le2$ with the sign of $j$, local finiteness gives $\int_{(0,1]}m^{-2}\,d\nu_j<\infty$. Thus the mass up to energy $E$ is at most $C E^2\int_{(0,E]}m^{-2}\,d\nu_j=o(E^2)$. This proves the assertion for one rotation. Use a bounded number of rotations for each group element, then average by dominated convergence with the uniform $O(E)$ bound. The same estimate applies after reflection. An improper rotation fixing a planar loop pointwise makes its proper average reflection even. Hence (43) and polarisation give (68a) at $n=2$. A bar on a loop, if required by the reflection pairing, leaves a real character unchanged.

For $M^2=H^2-|\mathbf P|^2$ we have
$$
                 \|T(t) M^2 u_X\|=o(t^{-3}) .
$$
For the difference just estimated, integrate its squared spectral bound and use $M^2\le H^2$. For the average, (41) gives this by scaling $p$ by $1/t$ and dominated convergence, since the factor $(tm)^4$ kills the atom and the exponential suppresses every $m>0$. More explicitly on $m\le1$ use $C e^{-|p|}/|p|$ after rescaling, and above one use the norm at a fixed margin.

Take any subsequential limit of the scaled mixed derivatives. Here one differentiates $R^n C_n(Rx_1,\ldots,Rx_n)$ once in each variable. These derivatives form a normal family locally by the complex bounds after (68). Each limit is harmonic in every position. Indeed when point $i$ is first in a fixed time direction with all projections distinct, the additional Laplacian there inserts $M^2$ on the end vector. The existing first derivative costs another $O(R^{-1})$ after splitting the available heat factor. Thus the end costs $o(R^{-4})$ and the other derivatives each cost $O(R^{-2})$, giving zero after rescaling. This holds on a nonempty open set for each $i$ and hence everywhere by analyticity on the connected configuration space. The ray integral for (66) recovers a subsequential limit of the scaled functions themselves. Its integrable majorant persists locally with the same rays. Thus this limit is harmonic separately as well, hence jointly real analytic by the Laplacian in all variables.

Proceed by induction on $n$. For fixed other positions the limit has at most an inverse-square singularity as $x_i$ tends to $x_j$, by (66). The harmonic expansion in a punctured ball leaves only a multiple of $|x_i-x_j|^{-2}$ and a removable part. Its coefficient is real analytic in the other positions, by taking a spherical mean of the normal derivative on a small fixed-radius sphere about $x_j$.

To compute the coefficient it suffices that the approaching pair lie on one side of a plane with the rest a fixed distance away on the other side. Put $\delta=|x_i-x_j|$ and $d=\delta R$. At time margin $4d$ from the pair centre its vector has norm at most $C d^{-2}$ uniformly over rotations by applying (66) to the four reflected insertions. Its positive-energy part after further propagation for $t\ge d$ has norm at most $C d^{-2}d/t$. Indeed apply the small-energy proof of (22) with this orbit bound. At $dE$ small the Laurent circles $(dE)^{\pm1}$ give rotation error $C d^{-2}dE$. For the rotation average the centred radial function $F$ has $F(8d)\le C d^{-4}$ and $t^3(-F'(t))$ decreasing, giving $F(t)\le C d^{-4}d^2/t^2$ for $t\ge9d$ by convexity and centring. This gives the same projected norm bound, then the propagation estimate.

Reflect the remaining group in the separating plane. Its vector costs $C R^{-(n-2)}$ by (66). Hence replacing the transfer between the two groups by the vacuum projection costs at most $C R^{-n}\delta^{-1}$ for small fixed $\delta$ and large $R$. This identifies the inverse-square coefficient as $c_{ij}$ times the limit for the remaining group. Analyticity extends the identification to all distinct remaining positions. Subtract the sum in (68a). In $x_i$ the remainder is entire harmonic and tends to zero at infinity by (66), so it vanishes. This proves the induction and uniqueness of the limit.

**Application to a fixed physical radius.** Fix $q$ and allow $A$ in (46) to be the actual smeared spatial square $X$, without division by $M_q$, or a fixed real linear combination as in the proof of (63). For $0<\varepsilon<1$ and $\Lambda$ sufficiently small,
$$
 \int_{\kappa r/L}^{\kappa r}\int_{\mathbb R^4}
      \|D^{(\alpha)}_{\rho,z}T(|u|)\psi\|^2\,du\,d^3z\,
                                    \frac{d\rho}{\rho^5}
 \le C_{q,\varepsilon}
          \langle\psi,(r H)^{2\alpha-2-\varepsilon}\psi\rangle ,
 \qquad \psi\in Q_\Lambda\mathcal H .                              \tag{69}
$$
Indeed (67) applies to the time-smoothed fields by integration. In the proof of (60) take $\gamma<1$ close to one and interpolate the two pointwise commutator bounds with weights $1-\zeta,\zeta$, $m\zeta>3$. This gives a gain $(ra)^{2\gamma(1-\zeta)}$ times at most the square of the logarithm there. Choose $\zeta>0$ small and $m$ large so the gain has exponent at least $2-\varepsilon$. The sum in $\delta$ is still geometric up to the logarithm. Thus even on retaining all excited outputs the first difference has a squared response at most $C_{q,\varepsilon}(r\Lambda)^{2-\varepsilon}\mathcal L_r(\psi)$, by the spectral theorem on the incoming band. No uniformity in $q$ is needed here. For the simultaneous normalised sum over all small radii use (60).

These estimates concern the Wilson measurements defined above. They do not give a lower bound on the response to a change of the quantum field in a different charge sector. In (66) the two-point exponent is still two. A common positive exponential rate for the connected two-point functions required in (13)–(14) remains open.

## The reflection-odd two-point function

For the pseudoscalar probe of (30) there is a gain over inverse-square decay and there is no massless pole. For some $\alpha>0$, uniformly in the ergodic state, the function $B$ in (31) satisfies
$$
            0\le B(R)\le\frac{C}{R^2(1+\log(R/b))^{2\alpha}}
                    \qquad (R\ge 4b).                               \tag{70}
$$
Here $b$ is a sufficiently large fixed physical cell width. In particular the measure in (41) for this probe in three spatial directions has $\nu(\{0\})=0$ by (43). The sign of the reflection is essential.

First take a real finite combination $F$ of lists in a ball of radius below $b/6$ about zero transforming by the determinant under all signed coordinate permutations. We use [the bounded local averages of the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1526). Two issues arise. Their ordinary variances need not be uniformly bounded as the approximation improves. Also their correlations need not have continuous rotation symmetry. We treat the second issue first.

**A quarter turn.** In the reflection space of a periodic limit, a mixture of its selected states or an individual selected state let $a=b/2$ and $v$ be a vector such that for each coordinate $x_i$, with $S_y=e^{iyP_i}$ and $R(t,x_i)=(x_i,-t)$,
$$
       \langle v,S_a[Y]\rangle=\langle v,S_{-a}[RY]\rangle           \tag{71}
$$
for lists strictly in $t,x_i>0$. Then
$$
        \|\mathbf1_{(0,\lambda]}(H)v\|\le C a\lambda\|v\| .          \tag{72}
$$
The vector representing a local insertion at the origin paired with $Y$ translated by $a$ in time has (71) when the mixed correlations respect the quarter turn. Indeed the displacement $(a,a)$ becomes $(a,-a)$.

Write $U(s)=e^{isK}$ for the boost with $U(s)HU(-s)=H\cosh s+P_i\sinh s$. We claim
$$
                  e^{-\pi K/2}S_a v=S_{-a}v .                       \tag{73}
$$
For a list strictly in the quadrant, rotation through $0\le\theta\le\pi/2$ and a little beyond each end stays in positive time. By [the local flow construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1115), $e^{-\theta K}[Y]=[R_\theta Y]$ there. One may apply the flow first on smooth integrals in that neighbourhood, subdividing the arc, then take approximate identities and use closedness. The same construction applies to arbitrary placements by continuity. The quadrant vectors are total. Indeed for a positive-time list the scalar product with its spatial translate is analytic in the translation parameter against any fixed vector, by the positive time margin and the cone bound. Large translations put the list in the quadrant.

Apply (71) also to $R_\theta Y$ for $\theta$ in a neighbourhood of zero. Analytic continuation in $\theta$ therefore gives
$$
 \langle S_{-a}v,U(s)[Y]\rangle
     =\langle S_av,e^{-\pi K/2} U(s)[Y]\rangle
                         \qquad(s\in\mathbb R).
$$
Indeed the two vectors depending on $\theta$ in the second arguments are analytic on a strip about the imaginary axis by the extra margins. Integrate against inverse Fourier kernels of smooth compactly supported functions of $K$. Density then gives the identity on bounded spectral intervals of $K$, proving (73) by exhaustion.

Put $u=e^{aH}v$ on bounded energy projections. For any $\lambda>0$, $Q_\lambda U(s)u$ has a holomorphic continuation of period $i\pi/2$. On $0\le\operatorname{Im} z\le\pi/2$ use
$$
 \begin{aligned}
 H(z)&=H\cosh z+P_i\sinh z,\qquad P_i(z)=P_i\cosh z+H\sinh z,\\
 G(z)&=Q_\lambda e^{aH(z)-iaP_i(z)}e^{izK}S_a v .
 \end{aligned}
$$
The lower boundary is the given orbit. On the upper boundary use (73) and $H(s+i\pi/2)=iP_i(s)$, $P_i(s+i\pi/2)=iH(s)$ to obtain the same values. The strips thus join, and
$\|G(z)\|\le \|v\|\exp(2a\lambda e^{|\operatorname{Re}z|})$
by the spectral theorem for $K$ between the two boundaries. Only powers divisible by four occur in the Laurent expansion in $e^z$. On the circles $a\lambda,(a\lambda)^{-1}$ for $a\lambda\le1/2$ this gives
$$
                 \|G'(0)\|\le C(a\lambda)^4\|v\| .
$$
Denote these consistent derivatives for direction $i$ by $w_i$ on bounded energy projections.

Let $\mu$ be the joint spectral measure of $u$, locally finite, and $G_j(t)=\int E^j e^{-tE}\,d\mu$. For $t\ge 8a$ we have $\|T(t/2)w_i\|\le C(a/t)^4\|v\|$ by integrating the projected bounds, using the Cauchy bound $C e^{3a\lambda}\|v\|$ at high energies. Differentiate the pairing of the two boosted vectors against $p_i e^{-tE}$ as in (8). This gives
$$
 \left|G_1(t)-t\int p_i^2 e^{-tE}\,d\mu\right|
      \le 2\|T(t/2)w_i\|\,\|P_iT(t/2)u\|
      \le C a^4 t^{-5}\|v\|^2 .
$$
One may first cut off smoothly at bounded energy, then remove the cutoff by exponential damping. Sum over the three directions and use the cone bound to get
$(t^3 G_1(t))'\le C a^4 t^{-3}\|v\|^2$.
Integrating from $8a$ gives $G_1(t)\le C a^2 t^{-3}\|v\|^2$. Integration to infinity gives $G_0(t)-\mu(\{0\})\le C a^2t^{-2}\|v\|^2$. Take $t=1/\lambda$ for $a\lambda\le1/8$ and use the trivial bound otherwise. This proves (72).

**Bounded approximations in the reflection space.** We give the details for passage to an individual state below. Work first with the periodic limiting functional $\mathcal W$. Put the origin at the centre of a cell of side $b$. Denote the bounded real local averages for $F$ by $H_j$, with depth $j$. Use the simultaneous limiting construction in [Local Averages](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1526), taking further sublimits for mixed pairings when necessary. For the cell of $F$ write $I(F)$ for its representative. We have
$$
 |H_j|\le M_j=C\exp(C M^j),\qquad
        \text{reflected root of } I(F)-H_j\ \le C\eta^j ,
           \qquad M>1,\quad 0<\eta<1 .                             \tag{74}
$$
Here and below bounds on roots are in the ordered limits, with the bounded pressure cost included. The first bound is the [divisor bound for the local averages](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546). Average the representatives and their approximations over signed permutations about the centre with the determinant. This preserves (74) by the triangle inequality and gives the exact symmetries. The transported representatives give the same Wilson limits by [signed permutation invariance](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L748) and [the choice of factors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L858). Changes of ties in an exterior Wilson list cost zero in its limiting reflection norm, by expanding the reflected square and using the independence of ties on disjoint placements.

Define $v_j$ by the mixed pairings
$$
       \langle v_j,[Y]\rangle=\lim\mathbb E\,[H_j\, I(Y+a e_0)] ,
$$
where $Y$ is strictly in positive time. Reflection positivity across the upper face gives a bounded functional, of norm at most $M_j$ by ordinary Cauchy–Schwarz on the two bounded copies. A common subnet of the bounded pairings suffices. By (74),
$$
            \|v_F-v_j\|\le C\eta^j,\qquad
                         v_F=-[\tau_a F].                           \tag{75}
$$
Indeed $v_F$ is the pairing with $I(F)$ in place of $H_j$ by oddness. The squared reflection norm of the difference is bounded by two factors of the reflected root in distinct cells. Both vectors satisfy (71) by simultaneous rotation about the cell centre, since both arguments use lists wholly beyond the upper face.

We next claim
$$
                \|Q_\lambda v_j\|\le C M_j (b\lambda)^2
                             \qquad (0<b\lambda\le1).             \tag{76}
$$
This follows from a bound summed over all propagation times. Group $2^4$ adjacent translates into one sum, with centres $(-b e_0,b\mathbf e)$ for $e=(e_0,\mathbf e)\in\{0,1\}^4$. Denote the sum by $Z$, its translates at displacements $(-2bn,2b x)$ by $Z_{n,x}$, and its representing vector by
$$
       z=(1+T(b))\prod_{i=1}^3(1+S_{b\mathbf e_i})v_j .
$$
Here $\mathbf e_i$ are the spatial coordinate vectors. For any finite family of coefficients $h_x$, $x\in\mathbb Z^3$,
$$
 \sum_{n\ge0}\left\|T(2bn)\sum_x h_x S_{2b x}z\right\|^2
                         \le C M_j^2\sum_x|h_x|^2 .                \tag{76a}
$$

In any coordinate direction, take two different layers of groups and give them the same transverse coefficients. Reflection midway between the layer centres is a cell boundary and takes one sum to the negative of the other, with conjugate coefficients. Thus the covariance matrices $C_k$ between layers $k$ steps apart are negative semidefinite for $k\ge1$, with ordinary second moment matrix $C_0$. Positivity of the ordinary square of a sum of $m$ consecutive layers gives
$$
         2\sum_{k\ge1}(-C_k)\le C_0
$$
on division by $m$ and passage to the limit with weights $(1-k/m)_+$. For arbitrary layer coefficients $h_n$ the ordinary second moment consequently costs at most $2\sum_n\langle h_n,C_0 h_n\rangle$. Indeed bound each off-diagonal pairing by half the two diagonal forms of $-C_k$. Iterating in the three spatial directions bounds the time-layer form $C_0$ by $8(16M_j)^2$ times the identity.

Reflection across the upper face of the original cell bounds the $n$th squared norm in (76a) by $\langle h,-C_{2n+1}h\rangle$ for the time layers. Indeed the projected vector is determined by pairing against Wilson lists on the other side. Translation of these lists gives the indicated heat and spatial translations, and the two reflected layers are $2n+1$ steps apart. This proves (76a). Taking coefficients one in a spatial cube of $m^3$ indices starting at zero and $0\le n<m$, the real part of the spectral multiplier is at least $c m^3$ on $Q_\lambda$ if $m b\lambda$ is sufficiently small. Taking $m$ of order $(b\lambda)^{-1}$ gives (76), with the elementary norm bound for larger $\lambda$.

Combining (72) on the difference in (75) with (76) gives
$$
 \|\mathbf1_{(0,\lambda]}(H)v_F\|
          \le C\big(b\lambda\eta^j+M_j (b\lambda)^2\big)
          \le C b\lambda(1+\log(1/(b\lambda)))^{-\alpha},           \tag{77}
$$
where for small $\lambda$ we take $M^j$ comparable to a sufficiently small multiple of $\log(1/(b\lambda))$ and $\alpha=\log(1/\eta)/\log M$. There is no zero-energy component by (76) and (75).

**Selection of the state.** We justify (75)–(77) with the same constants in each $\mathcal W_\xi$. In particular (76a) uses ordinary positivity as well as reflection positivity. Start with a real test $G$ and $g(\xi)=\mathcal W_\xi(G)$, normalised by $\int g^{32}\,d\rho=1$ with the mixture measure of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L136). We first prove the bounds in the mixture weighted by $g^{32}$. We can average $G$ over signed permutations without changing $g$.

Take a cell for $G$ of side length $L^p b$ with $p$ a sufficiently large integer, and a bounded local average of $G$ of depth $l$, symmetrised without the determinant. The centres of the two cells agree and their faces are compatible since $L$ is odd. For each of the sixteen sign vectors $\epsilon$ take copies at $d_i\epsilon$, $1\le i\le m$, with $d_i=iD$ and $D$ an increasing multiple of the larger cell width. Let $Z_\epsilon$ be the square of their arithmetic mean. Weight the expectations by the nonnegative product $W=\prod_\epsilon Z_\epsilon$. Denote the products on opposite sides of a fixed coordinate cut by $W^+,W^-$. After the original limits take $D\to\infty$, $m\to\infty$, then $l\to\infty$. The following moment rule applies to products of these half weights, including fixed translations by cell widths and reflections across fixed cell boundaries. With a fixed additional Wilson list $Y$ near the origin, a product of $k$ half weights has limiting pairing
$$
                        \int g^{16k}\,\mathcal W_\xi(Y)\,d\rho .
$$
Indeed in the expansion terms with repeated index $i$ have total cost $O_{l,k,Y}(1/m)$. Use the ordinary uniform bound for the remote variables in their time intervals and the fixed reflected root for the central list. For distinct indices all remote cells occupy separate time intervals, even after the fixed shifts. Replace each by its Wilson test at total cost $C_{G,k,Y}\eta_G^l$ by the time Hölder bound in the [interval proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151) and (74) for $G$. This bound allows the separate time intervals to have different spatial origins. Empty gaps cost one. The resulting Wilson expectation factors within each $\mathcal W_\xi$ as $D\to\infty$ by the transfer limit, giving the rule. For ordinary moments with no $Y$ the same proof applies. It follows in particular that two such half weights differ by $o(1)$ in ordinary $L^2$, and also in reflection norm on a common side after multiplication by a fixed exterior Wilson list strictly there. In the latter case expand the reflected square and use the rule with that list and its reflection.

We use this rule as follows.

* On bounded products of the $H_j$ the weighted limit is translation invariant under cell shifts and reflection positive at each cell boundary. For translations replace shifted half weights by the originals in ordinary $L^2$. For reflection positivity replace $W^-$ by the reflection of $W^+$ in the same way. Thus the second moment inequalities persist. To bound the projected norm in (76a), split the two half weights across the upper face. The squared reflection norm on the side with the bounded layer sum uses $W^-$ times its reflection, interchangeable with $W$ on bounded products. The other side has precisely the tilted Wilson reflection norm in the limit. To translate a mixed pairing by a cell shift, replace the shifted half weights on the side with bounded variables in ordinary $L^2$ and on the Wilson side in reflection norm, using reflection Cauchy–Schwarz across the separating cut. This proves (76a) and (76) in the tilted state.
* For (75) the central interval of width $b$ carries $I(F)-H_j$. Its limiting operator norm between the exterior reflection spaces is at most $C\eta^j$. Indeed repeat the [interval power inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1163). For fixed remote positions and depth, the exterior vectors contain a fixed Wilson list and bounded remote factors in separate intervals from that list. Their end costs are finite by time Hölder and do not depend on the power. Each middle copy costs the root in (74). Taking roots removes the end costs before the remote limits. Equivalently this bounds the pairing by $C\eta^j$ times the two exterior reflection norms across the faces of the interval. By the moment rule the side with only a half weight has limiting norm one and the other has the tilted norm of $[Y]$. The argument uses only finite products with the exterior factors outside the middle intervals. In particular no inverse probability enters (75).
* The product $W$ is invariant under simultaneous quarter turns about the centre. Thus the mixed vector still satisfies (71). All mixed sublimits can be taken together by compactness of bounded scalar pairings. The bounds and identities pass to each such limit.

Finally $g^{32}\,d\rho$ of this form approximate a point mass at any $\xi$ by [density of the compressed insertions and full support](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1627), approximating real continuous functions supported near $\xi$ after taking the indicated root. Pass first from (77) to the bound on $\langle v_F,T(t)v_F\rangle$ by spectral integration, then to the point mass at fixed $t$ by continuity. The resulting heat bound implies (77) in the individual state by taking $t=1/\lambda$.

**Passing to the probe.** Apply (77) to the determinant average $F$ of the polygon deficit over signed permutations. Its average over $\mathrm{SO}(4)$ is $P_\ell$. On bounded energy projections write $u_X=e^{aH}[\tau_a X]$. For a single time-space rotation the Laurent interpolation in the proof of (66), retaining orders $-1,0,1$, expresses $Q_\lambda u_{R_\theta X}$ as a bounded combination of $Q_\lambda U(s)u_X$ at three fixed real rapidities with error $O_X(\lambda^2)$. Indeed the circles $\lambda,\lambda^{-1}$ give this remainder uniformly by the compact orbit bound. Only the projection of $u_X$ below $e^{|s|}\lambda$ enters each term. Thus (77) persists under a bounded number of these rotations and spatial rotations with the same logarithmic exponent. Averaging gives (77) for $P_\ell$, with zero component on the vacuum by oddness. Integrating its squared spectral bound against $t e^{-t\lambda}\,d\lambda$ gives (70) by (31). In this integration split at $b\lambda=\sqrt{b/t}$ for large $t$. Above this point the exponential dominates, and below it the logarithm is bounded below by half $\log(t/b)$.

Thus $C_{+-}(R)-C_{++}(R)=18B(R)$ obeys (70) up to a constant. More precisely the odd measure in (41) satisfies
$$
       \nu([0,\lambda])\le C (1+\log(1/(b\lambda)))^{-2\alpha}
                  \qquad(0<b\lambda\le1/4).
$$
Indeed in $B(1/\lambda)$ restrict to $m,|p|\le\lambda$. The momentum integral is bounded below by $c\lambda^2$. The result holds for the determinant average of any real finite Wilson test function, with constants depending on the test function. It permits continuous spectral weight arbitrarily close to zero. A term of order $R^{-2}$ common to both correlations could still come from the even insertion $S_\ell$.

## A scalar pole would force a singular response at fixed resolution

Take a real finite combination $F$ invariant under signed coordinate permutations, for instance the unsigned permutation average of the polygon deficit in (30). Put $\bar F=\int_{\mathrm{SO}(4)} OF\,dO$. Work in a fixed state $\mathcal W_\xi$. Suppose the centred vector of $\bar F$ in (41) has $\nu(\{0\})>0$. There is then a **single fixed depth** $j$ such that the bounded cell variable $H_j$ of (74), now symmetrised without signs, has the following property in the selected law. For $S_n$ the sum of its translates over a cube of $n^4$ cells,
$$
   \operatorname{Var} S_n\ge c n^6\qquad(n\ge n_0).
                                                                    \tag{78}
$$
The pressure $p(h)=\lim_{k\to\infty}2^{-4k}\log\mathbb E e^{hS_{2^k}}$ exists and
$$
                 p(h)+p(-h)\ge c' |h|^{4/3}                        \tag{79}
$$
for all sufficiently small real $h$. In particular it cannot have finite second derivative at zero.

**Proof.** Use the selection in (75) with the positive sign for $v_F$ and without the determinant in $H_j$. Take a further joint limit of the ordinary bounded cell variables and their pairings with Wilson lists as the weights tend to the point mass. This is possible by compactness of the bounded moments and the reflection bounds on the pairings. Ordinary positivity, translation invariance and reflection positivity through cell boundaries persist. The mixed pairings give vectors in the target reflection space by the bounds against each fixed test function, since its tilted norm converges. In particular (71), (75) and the spatial and time translation identities pass to the limit. No estimate of type (76) is used here.

By (41) the massless term alone gives $\|\mathbf1_{(0,\lambda]}(H)[\tau_a\bar F]\|\ge c\lambda$ for small $\lambda$, integrating $d^3p/(2|p|)$ up to $\lambda$. The interpolation after (77) bounds this norm by
$C\|\mathbf1_{(0,C\lambda]}(H)v_F\|+C\lambda^2$,
since boosts preserve the zero-energy space. Hence $\|\mathbf1_{(0,\lambda]}(H)v_F\|\ge c_1\lambda$ for all sufficiently small $\lambda$. By (72) and (75), once $C b\eta^j<c_1/2$, the vector $v_j$ retains at least half this lower bound, simultaneously at all these energies.

Arrange the cube below its upper time face. Ordinary variance dominates the squared norm of the reflected projection of its centred sum by Cauchy–Schwarz. Its positive-energy part is obtained by summing the translates $T(bk_0)S_{b\mathbf k}v_j$ for $0\le k_i<n$. At energies up to $c_2/(bn)$ the real part of the multiplier is at least $n^4/2$ for $c_2$ small. This proves (78).

Reflect a rectangle of cells in a face. Since $H_j$ is even, reflection positivity with the constant gives the expectation of the exponential on the doubled rectangle at least the square of the original expectation. Double each direction in turn. This proves monotonicity of the normalised logarithm on dyadic cubes, and boundedness follows from $|H_j|\le M_j$. With an independent copy $S_n'$,
$$
   \mathbb E e^{hS_n}\,\mathbb E e^{-hS_n}
     =\mathbb E\cosh(h(S_n-S_n'))\ge 1+h^2\operatorname{Var}S_n .
$$
Take $n$ dyadic of order $|h|^{-1/3}$ and use monotonicity to get (79).

The [pressure comparison of the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L738) controls changes of period for the unperturbed integral. It does not bound the symmetric difference (79) for the bounded cell source. Excluding this response for the even insertions, and controlling continuous spectral weight down to zero in both channels, remain open.

## A stronger pressure obstruction for planar loops

Suppose $F$ in (78) is a real linear combination of single planar loops, including their images under the coordinate group. Centre it. Under the same massless pole assumption, for every sufficiently large fixed depth $j$,
$$
             \lim_{h\to0}\frac{p(h)+p(-h)}{|h|^{4/3}}=\infty .
                                                                    \tag{80}
$$
We use the cell width as length unit in this proof. The argument needs just one insertion of the bounded variable between two groups of Wilson loops.

**Mixed correlations.** Write $H=H_j-\mathbb E H_j$ for the centred cell variable in this proof. We use the common sublimit from (78), retaining all joint moments of the bounded variables at finitely many cells. The law of the cell variables is translation invariant on the array, invariant under signed coordinate permutations and reflection positive across the faces. Wilson insertions of $F$ at distinct cell centres can be used in this law by limits of the bounded averages, one per cell. More precisely in any fixed product on distinct cells the cost of a factor $H_l-I(F)$ is at most $C\eta^l$, that of an ordinary bounded factor is at most its supremum norm, and the costs multiply. A Wilson factor itself has bounded cost.

To check the assertion in the selected law, enclose the central product in a time interval of whole cells. Repeat the interval power argument of (75). In every middle copy take time Hölder one layer at a time and apply the three spatial reflections to that layer, as in [the mixed chessboard estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532). This gives the product of the separate reflected roots. Bounded factors in one cell may first be multiplied together. The two exterior costs disappear on taking roots as in (75). The half weights have limiting norm one. Thus telescoping on distinct cells gives the asserted mixed limits. In particular a product of Wilson insertions strictly on one side of a face is a vector in the reflection space of the bounded variables, by applying the bound to the reflected square of the difference. Its norm is the Wilson reflection norm. This argument never takes an ordinary square of a Wilson insertion.

Suppose instead that along a sequence $h\downarrow0$ the symmetric difference is at most $C h^{4/3}$. The pressure of the centred source is convex, nonnegative and vanishes at zero, so this bounds it on $[-h,h]$. Fix $T\ge1$. Along this sequence take $R$ a power of two with $T\le R^3 h<8T$. For a box $D$ with sides parallel to the axes, dyadic endpoints and side lengths powers of two, put
$$
                  L_R(D)=R^{-3}\sum_{x\in RD} H(x).
$$
Take unit cells with faces at integers. Denote by $U_D(z)$ the interval operator between two opposite faces with insertion $\exp(zL_R(D))$. Uniformly for $|z|\le T$,
$$
 \|U_D(z)\|\le \exp(C'|D| T^{4/3}),\qquad
 \|U_D'(0)\|\le T^{-1}\exp(C'|D| T^{4/3}).                           \tag{81}
$$
Indeed doubling the sides separately bounds the logarithm of the real exponential moment by the pressure times the number of cells. For the interval power inequality on $U_D(z)^*U_D(z)$ the absolute integrand between bounded exterior functions costs their supremum norms times the real exponential with parameter $\operatorname{Re}z$ on the repeated rectangle, by evenness of $H$. At dyadic powers all repeated side lengths are powers of two. The exterior costs disappear on taking roots. The reflection power inequality applies on bounded exterior functions first, by successive Cauchy–Schwarz across the faces, as in (75). This proves the first bound by density since $|D|R^4 h^{4/3}\le |D|(8T)^{4/3}$. Use Cauchy's inequality for the second.

Write $Y_R(x)=R F$ at the cell centre nearest $Rx$, using the same convention for reflected points up to a bounded displacement. By (68a) products at distinct points have limiting moments $W_n$ given by pairings with covariance $c/|x-y|^2$, $c>0$. Write $W_0=1$. Take a common subsequence of the mixed moments
$$
          G(D;x_1,\ldots,x_n)
               =\lim_R \mathbb E\left[L_R(D)\prod_iY_R(x_i)\right]
$$
where for at least one coordinate all the $x_i$ project strictly outside the projection interval of $D$, on either side. Then $G(D;\varnothing)=0$. These are ordinary mixed expectations in the sense of the preceding limits.

Here are details on these limits. Use the respective coordinate as time and put the two groups of points on the two exterior faces as reflection vectors. The mixed moment is the pairing through $U_D'(0)$. Their Gram matrices converge by (68a), including for two different configurations on the same side. Thus limits on a countable dense set of configurations give a bounded form of norm at most $T^{-1}\exp(C'|D|T^{4/3})$ between the two limiting reflection spaces. Convergence extends to moving positions tending to any such configuration, by expanding the squared norms of differences. Limits for all such boxes are taken together, including the translates with dyadic endpoints. In particular the limits agree wherever two cuts work.

In these reflection spaces the vector for a group is given by Wick expansion. Contract any selection of disjoint pairs within the group with $c/|x-y|^2$ and keep the unpaired points in their symmetric tensor product, with inner product the sum over bijections of products of the reflected covariance. This follows by taking the Gram matrix. Reflection of a point in the face acts on the centred $F$ without a sign. The single-point vector is harmonic in its position by the mean value property of every scalar product and local boundedness of its norm. Thus $G$ is harmonic in each point off collisions. When two points on the same side coalesce, subtracting their contraction times the vector with the pair deleted leaves a locally bounded vector. All these properties hold on the stated open regions only.

**Subtracting the pair contractions.** Let $K_n(D;x)$ be the mixed moment with all pair contractions of the Wilson points subtracted by Wick ordering. Thus
$$
 K_n(D;x)=\sum_{\mathcal P}(-1)^{|\mathcal P|}
       \left(\prod_{\{i,j\}\in\mathcal P}
                          \frac{c}{|x_i-x_j|^2}\right)G(D;x_{\rm unpaired}),
$$
where the sum includes the empty and all partial pairings. Choose a separating coordinate and write $d_i$ for the distance of the projected point to the interval of $D$. Then $K_n$ extends harmonically in each point through all coincidences in this region, and
$$
                  |K_n(D;x)|\le C_{n,T}\prod_i d_i^{-1}
                           \qquad(|D|\le1).                         \tag{82}
$$
Indeed first subtract all contractions on each side. Each group then represents a single symmetric tensor, bounded by a factorial constant times the product of the single-point norms $\sqrt c/(2d_i)$. The remaining subtractions between opposite sides have factors bounded by $c/(d_i+d_j)^2\le c/(4d_i d_j)$. Each point occurs only once in each term, so harmonicity follows as well. The extensions agree on overlaps. The functions are additive in $D$ when the cuts apply to the union and are covariant under joint dyadic translations.

We claim
$$
                       K_n(D;x)=0 \qquad(n>4).                    \tag{83}
$$
Here it matters that (81) holds also on small boxes, even though $T$ is fixed. For a cube $B_l$ of side $l$ centred at zero consider $F_l(x)=K_n(B_l;x)$. On the region where one coordinate, say the first, satisfies $|x_{i,1}|\ge d$ for all $i$, $0<d\le1$, the limit
$$
   k_n(x)=\lim_{l\downarrow0} l^{-4}F_l(x),\qquad
   |k_n(x)|\le C_{n,T}d^{-4}\prod_i |x_{i,1}|^{-1}                 \tag{84}
$$
exists along dyadic sizes, locally uniformly. It is separately harmonic.

Here are details of the density estimate. For $l\le d/8$ start with (82) in a neighbourhood of $x$ of radius $d/4$ in each variable. Divide the bound by $C_{n,T}\prod|x_{i,1}|^{-1}$ for this argument. Subdivision gives $F_l$ as the sum of the sixteen joint translates of $F_{l/2}$ by the corner displacements with coordinates $\pm l/4$. If the bound after this normalisation is $O((l/d)^q)$ on one neighbourhood, the interior second derivative bound for harmonic functions on a slightly smaller neighbourhood and cancellation of the first derivatives give
$$
                 F_l=16 F_{l/2}+O((l/d)^{q+2}).
$$
One may start at $l$ a sufficiently small fixed multiple of $d$ to accommodate the finitely many shrinkages. Iteration from $q=0$ gives the bound with $q=2$, and then $O((l/d)^4(1+\log(d/l)))$, hence the bound with $q=3$. The last recursion has summable errors after division by $l^4$ and gives (84). Subdividing any $D$ in the stated region into dyadic cubes now gives
$$
              K_n(D;x)=\int_D k_n(x_1-y,\ldots,x_n-y)\,d^4y .
$$
Here each $x_i$ projects outside the interval of $D$ in the chosen coordinate. The formula follows by Riemann sums with a uniform positive distance to that interval.

Fix the points other than $x_i$ with every coordinate nonzero. As a function of $x_i$, $k_n$ is harmonic on $\mathbb R^4\setminus\{0\}$ by taking any coordinate nonzero there. At the origin it is $O(|x_i|^{-5})$, and at infinity it tends to zero, by using a largest coordinate in (84). Thus its spherical harmonic expansion contains only the singular terms of degrees $l=0,1,2,3$, homogeneous of orders $-2-l$. The same finite-dimensional space works in every variable. On tuples with no zero coordinate, $k_n$ is therefore a finite sum of products of these functions. Indeed choose an invertible evaluation matrix of a basis at generic points and interpolate successively in each variable. Under simultaneous dilation by $s\downarrow0$ each product grows at least as $s^{-2n}$ in homogeneity, whereas (84) allows only $O(s^{-n-4})$. For $n>4$ the distinct powers force all homogeneous sums to vanish. Continuity and integration prove (83).

**Contradiction.** For dyadic $0<s\le1$ take $D=[-s/2,s/2]\times[-1/2,1/2]^3$ and $x_\pm=(\pm(1+s/2),0)$. For sufficiently large fixed $j$,
$$
          G(D;x_+)=G(D;x_-)\ge c_1 s                               \tag{85}
$$
with $c_1>0$ independent of $s,T$. Indeed each cell paired with the exterior $F$ has time separation between $R+O(1)$ and $2R+O(1)$ and spatial separation at most $2R$. Replacing its centred $H$ by $F$ costs at most $C\eta^j R^{-2}$ by (72), (75) on the difference and the small-energy bound on the other vector, splitting the heat gap in half. The pure pairing is bounded below by $c_2 R^{-2}$ uniformly on this compact range after scaling, by (68a). The factors $R^{-3}$ and $R$ and the $sR^4$ cells give (85).

For a unit vector at a face, the diagonal matrix element $f(z)$ of $U_D(z)$ obeys
$$
            |f'(0)|\le\frac2T\left(e^{C's T^{4/3}}
                                           -\operatorname{Re}f(0)\right).
$$
Indeed take the first Fourier coefficient of the nonnegative function $e^{C's T^{4/3}}-\operatorname{Re}f(Te^{i\theta})$. The inequality passes to the limiting forms at zero and their first derivatives on any unit vector in the limiting reflection space by (81).

Use the normalised exponential vector at time one above the face with real parameter $\tau$. Take finite sums of Wick powers with coefficients $\tau^k/k!$, first passing to the limit at distinct points, then letting the points of each power coalesce after subtracting the internal contractions. This gives the symmetric tensors described above. The sums converge in norm since the squared norm of the unnormalised sum tends to $\exp(\tau^2 c/4)$. Put $v_s=c/(2+s)^2$. The limiting matrix elements are
$$
 \begin{aligned}
 f(0)&=e^{\tau^2(v_s-v_0)},\qquad f'(0)=f(0)\,P_s(\tau),\\
 P_s(\tau)&=\sum_{k+l\le4}\frac{\tau^{k+l}}{k!\,l!}
                 K_{k+l}(D;x_-^{[k]},x_+^{[l]}) ,
 \end{aligned}
$$
where brackets denote repeated positions in the continuous extension of (82). Indeed after Wick ordering on the individual sides the remaining contractions across the two faces sum to $\exp(\tau^2 v_s)$. The unpaired positions contribute $K_{k+l}$ by inclusion and exclusion, and (83) terminates the sum.

Choose $s$ dyadic between $T^{-4/3}/2$ and $T^{-4/3}$. For $|\tau|\le T^{2/3}$ we have $f(0)\ge c_3>0$, hence $|P_s(\tau)|\le C/T$. Interpolation at five fixed points of the rescaled interval gives $|P_s'(0)|\le C T^{-5/3}$. But (85) gives $P_s'(0)\ge 2c_1 s\ge c_1 T^{-4/3}$. Taking $T$ arbitrarily large proves (80).

The [period estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2378) bounds changes in the pressure of the unperturbed integral. It gives no upper bound of order $|h|^{4/3}$ in (80). Such an upper bound even along a sequence tending to zero would exclude the scalar pole. A gap would still require control of spectral weight accumulating at zero without a pole.

**Direct Wilson source.** There is a related statement without the bounded approximations. In the same cells let $\mathcal A_m(w)$ be the time interval operator of width $m$ carrying the product of $\emptyset+wF$ in an $m^4$ cube, with one insertion per cell centre. Put
$$
 Z_m(z)=\langle\Omega,\mathcal A_m(z/m^3)\Omega\rangle,\qquad
 V=c\int_{[0,1]^4}\int_{[0,1]^4}\frac{dx\,dy}{|x-y|^2}.
$$
For every fixed integer $k\ge0$,
$$
             \lim_{m\to\infty}[z^k]Z_m(z)=[z^k]\exp(V z^2/2).      \tag{86}
$$
Here $c$ is the coefficient in (68a), possibly zero. Only products on distinct cells occur.

To see this, (66) extends with a constant depending on $k$ to distinct cell centres at minimum distance one. Choose a large fixed factor $A$ depending on $k$. Among $\binom{k}{2}+1$ successive intervals $(u,Au]$ starting at a sufficiently large fixed length one contains no pair distance. Group the points joined by steps of length at most $u$. Each group has diameter at most $ku$ and different groups are farther apart than $Au$. Move only the singleton groups in the ray proof of (66), choosing the rays also separated from the fixed displacements to all other group centres. The projection direction at each step separates the groups with room for the heat margins if $A$ is large. Each nonsingleton group costs a bounded interval norm by compactness of its internal placements, since $u$ is bounded in terms of $k$ and the cell supports have fixed clearance. The proof thus gives every singleton factor $d_i^{-1}$. The missing factors have $d_i\le u$ and cost a fixed constant to restore. If there are no singletons just use the group interval bounds.

Consequently the scaled moments $m^k C_k$ in the Riemann sums are uniformly integrable. Indeed the product of inverse nearest distances in the unit cube is bounded by a sum over maps $i\mapsto j(i)\ne i$ of products of inverse edge lengths. Even raising each such product to the power $3/2$ gives bounded discrete averages off coincidences. In each component remove a cycle edge by bounding the product of two cycle factors by half the sum of their squares. The remaining tree has exponents at most three and can be summed from its leaves by the four-dimensional volume bound. Thus (68a) gives (86) on dividing the ordered sums by $k!$ and integrating each pairing.

In particular if $c>0$,
$$
 \lim_{h\downarrow0}h^{-4/3}
      \sup_{m\ge1}m^{-4}\log\sup_{|w|\le h}\|\mathcal A_m(w)\|
      =\infty .                                                     \tag{87}
$$
For fixed $T>0$ take $m=\lfloor(T/h)^{1/3}\rfloor$. The lower limit of the maximum of $|Z_m|$ on any closed disc of radius $T'<T$ is at least $\exp(V(T')^2/2)$. Otherwise a bounded subsequence on that disc would converge locally inside to the exponential by (86), contradicting the smaller maximum. Use $T'=T/2$ and then let $T\to\infty$. This proves (87) for complex sources. The real pressure assertion (80) uses positivity of the bounded cell law.

The mixed reflected-root bound only gives $\|\mathcal A_m(w)\|\le(1+C_F|w|)^{m^4}$ by expansion and the interval power argument. Its logarithm per cell is $O(|w|)$, which permits (87).

## Summing arbitrary numbers of insertions

Keep the cell as unit and use a reflection-even centred $F$ as in (80), with its support strictly inside the cell. For $d=1,L,L^2,\ldots$ denote by $q_d$ the large-volume upper limit of the reflected root in [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1584) for $F$ at the centre of a cell of side $d$. The centring constant stays fixed. Thus $q_d$ measures one insertion per cell in a fully reflected periodic array. These are the original large-volume roots, without shortening the period. They may include other vacuum components.

For $1\le a<2$, $r\ge1$ set $B_a(r)=\max_{d\le r}d^a q_d$. The operators of (87) satisfy
$$
 \sup_{m\ge1}m^{-4}\log\sup_{|w|\le h}\|\mathcal A_m(w)\|
 \le C_a\left(h B_a(r)r^{-a}+(h B_a(r))^{4/(4-a)}\right).          \tag{88}
$$
The same proof applies without the massless pole assumption. In particular the estimate $q_d=O(1/d)$ would give the required upper bound in (87). With $a=3/2$ and $h=r^{-3}$ it suffices even to have $B_{3/2}(r)=O(\sqrt r)$ on an unbounded sequence.

**Reflection at different sizes.** For a configuration of $k$ occupied unit cells let $d_i$ be the distance from centre $i$ to its nearest neighbour in the maximum norm, taking infinity for a singleton. The absolute expectation in the selected state is at most
$$
           (C_a B_a(r))^k\prod_i\min(d_i,r)^{-a}.                  \tag{89}
$$
We give the argument also for use in the interval norm. Work with the reflected roots before their ordered limits. A product in a cell of side $d$ costs at most the product of the roots of its restrictions to the $L^4$ children. Indeed reflect the parent throughout the period and apply the mixed chessboard bound at the child size. Reflections of the children do not change their roots and each child occurs once per parent. This can be iterated down any finite subdivision.

If a cell of side $d>1$ contains one occupied unit cell with centre at least $d/(2L)$ from its faces, its root costs at most the centred root at $d/L$. In each direction the reflected centres form layers at distances at least $d/L$ apart. Apply [time Hölder](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151) in that direction to intervals of width $d/L$ centred on those layers and the intervening empty intervals. The occupied exponent is the ratio of the period to $d/L$, an even integer. Each resulting root repeats the layer at spacing $d/L$ in that direction. Empty intervals cost one. Repeat on the other axes, since the positions form a Cartesian product and $F$ is even. This also shows $q_d\le q_{d/L}$ for the centred insertion. All cuts here are at unit cell faces since $L$ is odd.

Choose a uniformly shifted nested grid of $L$-adic cubes up to the largest scale used. For point $i$ start with the largest power of $L$ at most $\min(d_i,r)$, at which the cell contains no other occupied point. Descend until the centre lies in the middle child in all four coordinates or the unit cell is reached. The successive digits of the shift for this point are independent and uniform, so the expected number of descents is at most $L^4$. No independence across points is required. There is one shift with at most $k L^4$ descents in total. The resulting cells are disjoint by nesting. Apply the preceding estimates and the single-cell bound in the selected state to obtain (89), absorbing the factor $L^{a(2+L^4)k}$ into the constant. One can enclose the grid in a larger compatible cube with an arbitrary unit translation of its origin.

**Counting.** Put $V=m^4$ and $s=\min(r,(V/k)^{1/4})$. Over ordered distinct points of the cube,
$$
  \sum_{x_1,\ldots,x_k}\prod_i\min(d_i,r)^{-a}
                        \le (C_a V s^{-a})^k .                     \tag{90}
$$
Expose the points in a uniform random order and let $l_i$ be the distance to previously exposed points truncated at $s$, with $l_i=s$ for the first point. A chosen nearest neighbour comes earlier with probability $1/2$. Thus
$\mathbb E\log(s/l_i)\ge\frac12\log(s/\min(d_i,s))$.
By Jensen the product is at most $s^{-ak}\mathbb E\prod_i(s/l_i)^{2a}$. At each exposure the sum over the new position costs at most
$V+C k s^{2a}\sum_{1\le j\le s}j^{3-2a}\le C_a V$.
This proves (90).

Expand the product in (87) and divide the ordered sums by $k!$. With $u=C_a h B_a(r)$ the term of order $k$ costs at most
$$
              \frac{(u V)^k}{k!}\left(r^{-ak}+(k/V)^{ak/4}\right).
$$
For the second series set $\beta=1-a/4$. By $k!\ge(k/e)^k$ its terms are at most $(x^k/k!)^\beta$ with $x=C_a V u^{1/\beta}$. The sum is bounded by $C_\beta e^{C_\beta x}$ by Hölder with a geometric weight. Thus the sum including the empty term costs at most $C\exp(C_a V(u r^{-a}+u^{1/\beta}))$.

For the operator norm apply this argument to the $2p$ successive copies in [the interval power inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1163), with $V=2p m^4$. The counting bound holds for any rectangle. To justify (89) with the two fixed exterior tests, first take time Hölder on the full time intervals of the largest chosen grid width $d_0\le r$, then the three spatial reflections in each such interval. This gives the separate roots of its $d_0$-cubes. There are fewer than $2d_0$ remaining unit layers at the ends. Take time Hölder there on unit intervals and charge each occupied cell $q_1$ by the spatial reflections. In (89) this loses at most $r^{2ad_0m^3}$ since $q_1\le B_a(r)$. The end tests have fixed costs as in the interval proof. Take the ordered limits at fixed $p$ before taking $2p$-th roots. All the extra factors disappear as $p\to\infty$. The [compression to the selected state](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1627) preserves the bound. This proves (88).

**Size of the required estimate.** If $c>0$ in (86), even a subsequence on which $d q_d$ is bounded is impossible. Indeed put $k=n^4$ for even $n$ and place $F$ on the array $d\{1,\ldots,n\}^4$. Its absolute expectation costs at most $q_d^k$ by reflection in the cells of side $d$. Multiply by $d^k$ and take $d\to\infty$ at fixed $n$. Every pair in (68a) contributes at least $c/(4n^2)$ in the limit, so
$$
              \liminf_{d\to\infty} d q_d
          \ge ((k-1)!!)^{1/k}\frac{\sqrt c}{2n}\ge c' n .
$$
The same example forces the constant in (66) to grow at least as $(c' k^{1/4})^k$ on these orders. Thus the all-orders issue already occurs on regular arrays. The monotonicity of $q_d$ only gives $q_d\le q_1$.

**An estimate within the selected state.** There is a version of (88) for the real pressure of (80) that uses only the joint bounded cell law of (78). Write $H=H_j-\mathbb E H_j$. For a cube of $d^4$ cells take $H$ at its centre, $d=L^l$. In a rectangle of $n_1\cdots n_4=N$ such cubes put a copy in each. Define
$$
 q_d^\xi=\limsup_{\min n_i\to\infty}
      \sup_G\left|\mathbb E\left[G\prod_{x} H(x)\right]\right|^{1/N},
                                                                    \tag{91}
$$
where $x$ runs over the centres and $G$ runs over finite products of functions of individual cells outside the rectangle, each bounded by one in modulus. For $B_a^\xi(r)=\max_{d\le r} d^a q_d^\xi$ one has
$$
 p(h)+p(-h)\le C_a\left(|h| B_a^\xi(r)r^{-a}
                        +(|h|B_a^\xi(r))^{4/(4-a)}+h^2\right)
                     \qquad(|h|\le1).                              \tag{92}
$$
The constant may depend on the bound on $H$. There is no supremum over other selected states.

Here is the reflection argument for (91). For any rectangular block function $f$ replace $H$ in (91) by $f$ and use alternating reflected copies with conjugation. For a subset $J$ of the four directions repeat the block only in $J$. In the supremum allow exterior factors only at cells outside the repeated intervals in at least one direction of $J$, with arbitrary coordinates in the other directions. Denote the resulting quantity by $N_J(f)$, with $N_\varnothing(f)=|\mathbb E f|$. If $i\notin J$ and $f$ factors as a product of functions $f_l$ on consecutive intervals in direction $i$, then
$$
                  N_J(f)\le\prod_l N_{J\cup\{i\}}(f_l).            \tag{93}
$$

Indeed fix the counts and the exterior factors in $J$. Bound the expectation in the reflection space for direction $i$ by the product of the interval norms. Auxiliary factors outside the intervals cost at most one. In this space multiplication by a block in an intervening interval means insertion of the block and translation by the width of the interval, as in [the interval proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1144). The reflected adjoint identity and the power argument bound its norm by its supremum norm on the ordinary probability space.

For any such interval operator $A$ its norm is the supremum, over bounded product end functions $U$ with nonzero reflection norm, of
$$
              \lim_{m\to\infty}
           \langle U,(A^*A)^m U\rangle^{1/(2m)} .
$$
By the spectral theorem the limit is the square root of the upper spectral edge seen by $U$. The product functions span a dense subspace, so some product sees any nonzero upper spectral projection. Scale the individual factors to have supremum norm at most one without changing the limit. On expansion the interval is repeated $2m$ times. The earlier exterior factors stay outside in a direction of $J$ and the two end functions lie outside in direction $i$. These are exactly admissible factors for the new supremum. Taking the new limit first and then the previous upper limit costs at most the joint upper limit in (93). This holds also for empty intervals carrying only auxiliary factors.

Applying (93) in succession gives the mixed reflection bound at a common size. For nested sizes first repeat the parent with its exterior factors and apply the mixed bound to the children. For a finite exterior product extend the child grid to a finite rectangle containing it, filling any unoccupied sites by one. Products on the exterior cells cost at most one. For a displaced point with clearance at least $d/(2L)$, take intervals of width $d/L$ about each occupied layer of the reflected parent array, treating all gaps as separate intervals. This is possible in each axis since those layers are a Cartesian grid. Choose the intervals within the parent rectangle, treating exterior cells as single layers beyond it. Thus the same subdivision and displacement bounds used in (89) hold with $q_d^\xi$. Apply (89)–(90) to $\mathbb E\prod_x(1+hH(x))$. For $|h|\|H\|_\infty\le1/2$, $e^{hH(x)}\le(1+hH(x))e^{C h^2}$ pointwise. Passing to the dyadic pressure gives (92), increasing the constant away from zero.

**An area bound on the change of the mean.** A different upper estimate for the same real pressure uses only first moments with a weak source outside a box. No sign condition on correlations is required. For a real finitely supported $f$ on the cells write
$$
        \mathbb E_f X=
          \frac{\mathbb E[X\exp(\sum_x f(x)H(x))]}
               {\mathbb E\exp(\sum_x f(x)H(x))}.
$$
For a cell cube $D$ of side $n$ write $S_D=\sum_{x\in D}H(x)$. Suppose for some $A<\infty$ and $u>0$, for dyadic $n$, $f=0$ on $D$ and $\|f\|_\infty\le u n^{-3}$,
$$
                          |\mathbb E_f S_D|\le A n^3 .              \tag{94}
$$
Then $p(h)+p(-h)\le C|h|^{4/3}$. In particular a massless pole as in (80) would force changes exceeding every constant times the area even for $\|f\|_\infty=o(n^{-3})$ along a sequence of boxes. The latter conclusion follows by taking $u\downarrow0$ and $A\to\infty$, since $H$ is bounded.

To prove the bound, fix $\epsilon>0$ small and $0<v\le u$ sufficiently small depending on $\epsilon,A,\|H\|_\infty$. Uniformly over the same exterior fields we claim
$$
            \mathbb E_f\exp(\pm v S_D/n^3)\le 1+\epsilon .          \tag{95}
$$
This holds at $n=1$. Split a larger cube into sixteen children and turn on the field $\pm v/n^3$ on them successively. The expectation in (95) is the product of the sixteen ratios of normalising integrals. Before each step the field vanishes on the next child $D'$ and is bounded by $u n^{-3}$ elsewhere. Write $X=v S_{D'}/(n/2)^3$. Under the current law $|\mathbb E X|\le v A$ by (94) and $\mathbb E\cosh X\le1+\epsilon$ by induction. Since
$$
        e^{\pm X/8}-1\mp X/8\le 2(\cosh(X/8)-1)
                            \le (\cosh X-1)/32 ,
$$
each ratio is at most $1+v A/8+\epsilon/32$. Its sixteenth power is at most $1+\epsilon$ for the indicated choices. This proves (95).

Take $n$ dyadic with $|h|\le v/n^3<8|h|$. Tile a larger dyadic cube by these cubes and turn on $h$ in them successively. At each step (95) and convexity bound the ratio by $1+\epsilon$. Hence the log moment per cell is at most $n^{-4}\log(1+\epsilon)$, proving the claim. The estimate of the manuscript for the unperturbed pressure is an area estimate on a log partition function. It gives no bound of the form (94) on the change of the first moment.

**One face.** Here is the direct estimate towards (94). Work in the joint law used in (81), and let the source $f$ be supported beyond one face of $D$. With $Z=\exp(\sum fH)/\mathbb E\exp(\sum fH)$ and reflection $\Theta$ in that face set
$$
             K_f^2=\mathbb E[(\Theta Z) Z]-1 .
$$
For the centred Wilson sum $S_D^F$ and the corresponding centred bounded sum $S_D$ at depth $j$,
$$
 \left|\mathbb E_f S_D^F\right|\le C n^3 K_f,\qquad
 \left|\mathbb E_f S_D\right|\le (C n^3+C n^4\eta^j) K_f .          \tag{95a}
$$
The first expectation denotes a mixed pairing with a single Wilson insertion in each summand. Indeed the squared reflection norm of $S_D^F$ is at most $C n^6$ by summing the inverse-square bound across the face. For each centre on one side the sum over the other is bounded by $C\sum_{l\le C n}(1+l)^3/(1+l^2)\le C'n^2$. The reflection norm of the change at one cell is at most $C\eta^j$ by (74) and the mixed bound on the two distinct cells, also after centring. Pair with $Z-1$ in the reflection space. This proves (95a).

Ordinary Cauchy–Schwarz gives $K_f^2\le\mathbb E Z^2-1\le \exp(2\|H\|_\infty\sum|f|)-1$ by centring and Jensen. Thus the prefactor in the Wilson bound is uniform for a bounded total exterior weight. In (94) only the individual weights are bounded, the support can reach arbitrarily far, and the bounded sum must be controlled at fixed depth. The estimates above leave these issues open.

## The transfer operator with a real Wilson source

For the source of (86) we can remove the maximum over complex couplings in (87). More precisely put $D=[0,1]^3$. In one time interval of width one place the product of $\emptyset+z F/n^3$ at the $n^3$ cell centres of $nD$ at the middle time. Write $A_n(z)$ for its interval operator. It is self-adjoint for real $z$. In each fixed selected state, for every real $z$,
$$
 \liminf_{n\to\infty} n\big(\|A_n(z)\|-1\big)
       \ge z^2\,\mathcal C_D,\qquad
 \mathcal C_D=\frac{\pi c}{2}
             \int_D\int_D\frac{dx\,dy}{|x-y|}.                     \tag{96}
$$
The same bound holds for $z_n\to z$. The constant on the right is the exact supremum obtained by taking the limit of the Rayleigh quotients on the vectors constructed below, then optimising. For spatial insertions (126) bounds the full operator norm within a factor three in the leading coefficient.

**Summing the layer.** Reflect in the spatial plane $x_1=2n$. On its left let $u_{k,n}$ be the reflection vector of the coefficient of $z^k$ in the layer, including $n^{-3k}$. In this reflection space
$$
  \|u_{k,n}\|\le C^k/(k!\,n),\qquad
  \|u_{k,n}\|\le C_k n^{-k}\qquad(k\ge1).                          \tag{97}
$$
Expand its squared norm. There are $k$ points on each side, distinct within each half. For fixed $k$, use (66) at unit separation as in (86). After division of positions by $n$, distances across the two halves are bounded below. The nearest-distance sum within each half is bounded exactly as in (86), since the powers one and two on the trees are both below three. This proves the second bound.

For the first bound take $k\ge2$. In each spatial coordinate $i$ let $l_i,r_i$ be the gaps from the two extreme points to their respective neighbours in the ordered projections of all $2k$ points, with ties allowed. The absolute correlation is bounded in each of the three directions by
$$
                      \frac{C^{2k}}{(1+l_i)(1+r_i)} .
$$
Indeed choose this coordinate as time. A positive gap isolates the centred end insertion and the adjacent free propagation gives a vector of norm at most $C/(1+\text{gap})$ by inverse-square clustering in its reflected norm. The middle interval operator costs at most $C^{2k}$ by time Hölder and the mixed bound on unit cells as in (88), with one fixed factor per occupied cell. An end with a tie is kept in this middle group. For positive gaps the heat time available after reserving the end cells is the gap minus one, which suffices.

Take the geometric mean over the three directions. Sum the positive bound using ordered points in each half and dividing by $(k!)^2$. Dropping distinctness in this numerical sum leaves independent uniform coordinate choices. In each direction the probability of an end gap equal to $j$ is at most $C k^2/n$ by a union bound over point pairs. Hence the mean of $(1+l_i)^{-2/3}$ is at most $C k^2 n^{-2/3}$ and likewise at the other end. Cauchy–Schwarz within each axis and independence between axes give a bound $C k^6/n^2$ for the mean of the three reciprocal gap factors to power $1/3$. Absorb the polynomial in the exponential constant. For $k=1$ use separation across the mirror. This proves (97), and consequently
$$
           \lim_{n\to\infty}n\sum_{k\ge2} T^k\|u_{k,n}\|=0
                    \qquad(T<\infty).                              \tag{98}
$$

**Matrix elements.** The case $c=0$ in (96) follows by testing on the vacuum, by (98) and centring. Suppose $c>0$. Take a fixed finite linear combination of products of the $Y_n$ used in (81), with distinct points in each product at positive times and with first spatial coordinates above three. Write $\psi_n$ for its vector and $\psi$ for the limiting vector in (68a). For the matrix element of $A_n(z)-T(1)$, the two exterior groups lie beyond the spatial mirror. Their joint reflection vector in that direction has bounded norm by (66) since all reflected distances are of order at least $n$ at fixed positions. Therefore (98) removes every order above one with error $o(1/n)$ uniformly on compact $z$ sets.

Use the symmetric Fock representation in (82) with one-particle space and vectors
$$
   L^2\left(\frac{c\,d^3p}{4\pi|p|}\right),\qquad
   g_{t,x}(p)=e^{-t|p|+ip\cdot x},\qquad
   g(p)=\int_D e^{ip\cdot x}\,d^3x .
$$
The normalisation follows by integration in polar coordinates. Let $\omega=|p|$, $H_0$ the sum of the one-particle energies on each tensor power, and $\Phi(g)=a^*(g)+a(g)$ the sum of creation and annihilation. Then
$$
 \lim_{n\to\infty} n\langle\psi_n,(A_n(z)-1)\psi_n\rangle
              =\langle\psi,(z\Phi(g)-H_0)\psi\rangle .              \tag{99}
$$
For the linear term the sum is a Riemann sum of (68a) with one extra point in $D$ at time zero, giving precisely the two contractions with the groups on either side. For $T(1)-1$ take the first difference of the exterior correlation at scaled time separation increment $1/n$. The convergence in (68a) holds with derivatives on compact separated sets. Indeed the complex bounds for the mixed derivatives and the ray integrals in (66) give locally bounded holomorphic extensions on a fixed smaller neighbourhood, using the same rays throughout. Hence Cauchy's formula applies. Alternatively integrate the ray formula for the other variables and split off an extra time derivative on one heat margin. The limiting time shift multiplies each cross contraction by $e^{-t\omega}$ in the momentum integral and leaves internal contractions unchanged. This gives $-H_0$.

On unit vectors the right side of (99) is at most $z^2\|\omega^{-1/2}g\|^2$ by Cauchy–Schwarz on each annihilation integral and summation over the particle number. Moreover
$$
 \|\omega^{-1/2}g\|^2
         =c\int_D\int_D\int_0^\infty
                  \frac{dt\,dx\,dy}{t^2+|x-y|^2}=\mathcal C_D .
$$
On normalised exponential vectors with parameter $v$ the value is
$2z\operatorname{Re}\langle g,v\rangle-\|\omega^{1/2}v\|^2$.
Take $v=z g/\omega$ restricted to $\epsilon<|p|<1/\epsilon$ and send $\epsilon\downarrow0$. Each such vector is approximable in the form norm by the stated trial vectors. Indeed even at a fixed $t>0$ the $g_{t,x}$ for $x_1>3$ span a dense space in the one-particle norm weighted by $1+\omega$. Orthogonality gives an analytic Fourier transform vanishing on this open set, hence the vector is zero. Use finite Wick sums as in (85), with coalescence only in the limiting space. This also gives form convergence since the positive time margin permits energy factors. Thus (99) and norm convergence of the trial vectors prove (96).

Finally take $n=\lfloor(T/|h|)^{1/3}\rfloor$ for fixed $T>0$. By interval composition $\mathcal A_n(h)=A_n(n^3h)^n$. Therefore
$$
 \liminf_{h\to0} |h|^{-4/3}
      \sup_{m\ge1}m^{-4}\log\|\mathcal A_m(h)\|
                          \ge \mathcal C_D T^{2/3} .
$$
This proves divergence for either sign of the real source if $c>0$. The argument bounds the response on a fixed number of exterior insertions before taking the supremum. The pressure upper estimate also requires control as $n^3|h|$ grows.

**Spectral weight without an atom.** Take $F$ to be the centred rotation average of a real planar test function, also allowing the even source of (56) averaged over the rotations. Use the cell width as unit and take the supports inside the ball of radius $1/6$. The arguments for (97) apply by integration, using the uniform bound on the unit cell roots over compact sets of placements. For its measure $\nu$ in (41) put
$$
        J(n)=\int_{[0,1]}\min(n^2,m^{-2})\,d\nu(m)
$$
with value $n^2$ in the integrand at zero. For small positive $h$,
$$
 \sup_{l\ge1}l^{-4}\log\max_\pm\|\mathcal A_l(\pm h)\|
                  \ge c_F h^2 J(h^{-2/7}) .                         \tag{100}
$$
In particular a bounded quadratic response on any sequence forces integrability of $m^{-2}$ at zero, even if the spectral measure has no atom there.

Write $A_n(n^3h)=T(1)+hB+\cdots$ and put $w=B\Omega$, $\mu=1/n$, $G=(1+\mu-T(1))^{-1}$ and $v=Gw$. The vacuum component of $w$ is zero. For $t=n^3 h\le1$ take even and odd parts in $h$, denoting them by $A_{\rm e},A_{\rm o}$. Then
$$
 \begin{aligned}
 \|A_{\rm e}-T(1)\|&\le C t^2,\qquad \|w\|\le C n^2,\\
 \|(A_{\rm o}-hB)\Omega\|&\le C t^3/n,\qquad
 \langle\Omega,(A_{\rm e}-T(1))\Omega\rangle\ge -C t^4/n^2 .
 \end{aligned}
$$
The operator bound follows by expansion in distinct cells. For the two vector bounds use (97) with the mirror at the time face instead. The extreme gaps in each spatial coordinate still have the same probability bound and the direct pair estimate for $k=1$ follows by summing $C/(1+|x|^2)$ in three dimensions. For the vacuum expectation the quadratic term is nonnegative by radiality and reflection positivity. For every higher even coefficient the two extreme gaps on the single layer give a bound $C^k/(k!\,n^2)$ by the same averaging as in (97).

Test the two signs on $\Omega\pm h v$, respectively, and average the unnormalised forms after subtracting the identity. With $S=\langle w,Gw\rangle$, the result is bounded below by
$$
      h^2(S+\mu\|v\|^2)
       -C\left(t^4/n^2+h\|v\|t^3/n+h^2 t^2\|v\|^2\right).
$$
Indeed the opposite signs cancel the linear term between excited states. If $h^2 n^7\le\epsilon$ with $\epsilon$ small, absorb the last term and use Cauchy–Schwarz on the middle one. The remaining error costs $C(t^4/n^2+t^6/n)\le C\epsilon h^2 n^3$.

Write $C_F(R)$ for the radial covariance. The positive geometric series for $G$ gives
$$
 S=\sum_{j\ge1}(1+\mu)^{-j}\sum_{x,y\in D_n}
             C_F\big(\sqrt{j^2+|x-y|^2}\big)
             \ge c n^3 J(n)
$$
where $D_n$ is the set of layer sites. Indeed retain $1\le j\le n/4$ and $|x-y|\le j$. There are at least $c n^3 j^3$ pairs for each $j$. On the mass interval $m\le1/j$ the integral in (41) over $|p|\le1/j$ contributes at least $c/j^2$ per unit mass measure. Summing $j$ up to $\min(n/4,1/m)$ gives the claim for $n\ge4$. If $\nu([0,1])>0$, take $\epsilon$ small enough to absorb the error against this lower bound. The two vectors have squared norm $1+h^2\|v\|^2\le1+C t^2$ and $h^2 S\le C h^2 n^5$. Take $n=\lfloor(\epsilon/h^2)^{1/7}\rfloor$ and use interval composition as in (96). This proves (100), since $J(c n)\ge c^2 J(n)$ for $0<c\le1$. When the mass interval has zero measure the right side vanishes and the supremum is nonnegative by the fixed small-source vacuum pairing at $l=1$.

## Algebraic decay and the exterior response

Use the centred, reflection-even planar test function $F$ of (80) in the joint cell law, and write $H=H_j-\mathbb EH_j$. In the cell units of (94) take $D$ to be a cube of side $n$ and $S_D^F=\sum_{x\in D}F(x)$. A mixed expectation with $F$ is understood as in (81). The inverse-square estimate gives, for $f$ supported outside $D$ but within distance $R\ge n$ of it,
$$
 \left|\left.\frac{d}{dt}\right|_{t=0}\mathbb E_{tf} S_D^F\right|
        \le C n^4 R^2\|f\|_\infty .                                \tag{101}
$$
Indeed the derivative is $\sum_{x\in D,y} f(y)\mathbb E[F(x)H(y)]$. Replacing $H(y)$ by $F(y)$ costs $C\eta^j(1+|x-y|)^{-2}$ by the proof of (85), choosing a largest coordinate as time. This bound and inverse-square decay give (101) by summing shells. If $c>0$ in (86), $j$ is sufficiently large and $f$ is a positive constant on an exterior cube of side $R$ at distance $R$ and zero elsewhere, the reverse bound holds up to a constant for large $R$ by (68a). Thus at strength $n^{-3}$ the area estimate follows at first order for $R=O(n)$, but cannot follow uniformly in $R$ from the linear term alone.

For direct Wilson products one can sum positions at every fixed order. Let $D_0$ be the unit cube at the origin, $D=nD_0$ and $g$ continuous of compact support outside $D_0$. In the quotient of polynomials
$$
  \frac{\mathcal W_\xi\left[n^{-3} S_D^F\prod_{y\notin D}
                   (1+z n^{-3}g(y/n) F(y))\right]}
       {\mathcal W_\xi\left[\prod_{y\notin D}
                   (1+z n^{-3}g(y/n) F(y))\right]}
          \ \longrightarrow\
           z c\int_{D_0}\int \frac{g(y)}{|x-y|^2}\,d^4y\,d^4x       \tag{102}
$$
the limit is coefficient by coefficient at zero. Indeed use (66), (68a) and the uniform integrability in (86). The distinguished point pairs with one exterior point. The remaining pairings produce precisely the limiting denominator, which has constant term one. For spatial loops (136) gives the limit of the full quotient.

**The full weight at a corner.** In (94) it suffices to use sources supported outside the positive orthant from the lower corner of $D$. Indeed order both the large tiling and the children at each subdivision lexicographically in the proof of (95). Every previous cube is beyond at least one lower face, including at later subdivisions of the new cube.

Let $W_0=\exp(\sum fH)$ with this support. At step $i=1,\ldots,4$ split $W_{i-1}=W_{i,-}W_{i,+}$ across the $i$th lower face, with $D$ on the positive side. Write $\Theta_i$ for reflection with conjugation and put
$$
 W_i=W_{i,+}\Theta_i W_{i,+},\qquad
 \Delta_i=\log\frac{\big(\mathbb E[W_{i,-}\Theta_i W_{i,-}]
                                   \mathbb E W_i\big)^{1/2}}
                              {\mathbb E W_{i-1}},\qquad
 \Delta=\sum_{i=1}^4 2^{1-i}\Delta_i .
$$
Each $\Delta_i$ is nonnegative. Writing $p$ for the pressure of the centred bounded variable, we have
$$
 \begin{aligned}
  |\mathbb E_f S_D^F|&\le C n^3 e^\Delta ,\\
  |\mathbb E_f S_D|&\le C(n^3+n^4\eta^j)e^\Delta ,\\
  \Delta&\le \sum_x p(f(x))-\log\mathbb E W_0 .
 \end{aligned}                                                       \tag{103}
$$

For the first bound start with $Y_0=S_D^F$ and put $Y_i=Y_{i-1}\Theta_iY_{i-1}$. At each step the previous copies remain in the positive half for the new cut. Reflection Cauchy–Schwarz gives
$$
 \frac{|\mathbb E(W_{i-1}Y_{i-1})|}{\mathbb E W_{i-1}}
       \le e^{\Delta_i}
             \left(\frac{\mathbb E(W_i Y_i)}{\mathbb E W_i}\right)^{1/2}.
$$
Now $W_4=1$. In $Y_4$ the sixteen sums occupy distinct reflected cubes. By (66) and (90) at $a=1$ with the fixed-order extension in (86), $\mathbb E Y_4\le C n^{48}$. Taking the sixteenth root gives $C n^3$. Apply the same four reflections to the change from $F$ to $H$. The sixteenfold product of differences costs at most $(C n^4\eta^j)^{16}$ by the mixed bound in (81), also after centring. This proves the second line. For the last line telescope the four logarithms and apply (93) to the reflected negative halves. For one cell with insertion $\exp(tH)$ the full root in (91) is at most $e^{p(t)}$ since exterior factors cost at most one in absolute value. For arbitrary rectangular counts, fix the cross section and write the moment at length $l$ as the vacuum matrix element of the $l$th power of the self-adjoint one-layer operator. Its $l$th root is bounded by the root at any larger even length by Hölder on its spectral measure. Enlarge each side successively to the same dyadic length. Each original exterior factor occurs with total multiplicity one after the weights $2^{-i}$ for the negative halves.

**How far the exterior must extend.** The following consequence of (80) uses just a uniform source with a hole. Use the pressure of the centred $H$ and put $P(u)=\max(p(u),p(-u))$. If $P(u)/u^{4/3}$ is unbounded at zero, take $u\downarrow0$ with
$$
 A=P(u)/u^{4/3}\longrightarrow\infty,\qquad
             P(v)\le A v^{4/3}\quad(v\ge u).
$$
These points exist by maximising the ratio on intervals $[u_0,\infty)$, since $H$ is bounded. Pass to one sign and change $H$ to $-H$ if necessary so $p(u)=P(u)$. Abbreviate $P=P(u)$, $m=P/u$. Take dyadic sides $n\asymp A^{1/4}/m$, $r\asymp A^{1/2}/m$. For a cube $D$ of side $n$ place it centrally in a cube $B$ of side $r$, up to rounding. Then
$$
 \begin{aligned}
   &u n^3\asymp A^{-9/4},\qquad r/n\asymp A^{1/4},\\
   &\sup_{\|f\|_\infty\le u,\ |\operatorname{supp} f|\le r^4}
               |\mathbb E_f S_D|\le C n^3,\\
   &\sup_{\Lambda\supset B}
       \mathbb E_{u\mathbf1_{\Lambda\setminus B}} S_D
                         \ge c A^{1/4}n^3 .                         \tag{104}
 \end{aligned}
$$
The last supremum is over arbitrarily large finite cubes. In particular if a scalar pole is present, (94) must fail for sources separated from the test cube by distances much larger than its side.

**Removing shells with the normalisation included.** We prove (104) for finite exterior sources and also control the distribution of the change within the hole. Start with the uniform tilt $u$ on a dyadic cube $\Lambda$ tending to the whole space. For a fixed finite set $B$, all but a vanishing fraction of its translates in $\Lambda$ obey the following bound up to an arbitrarily small additive error, uniformly on compact sets of real weights $a$.
$$
 \mathbb E_{u\mathbf1_\Lambda}
        \exp\left(\sum_{x\in B}a_x H(x)\right)
    \le \exp\left(\sum_{x\in B}(p(u+a_x)-P)\right).                 \tag{105}
$$
The translate is understood on the left. First fix $a$, and denote the right side by $M$. If a positive fraction exceed $M+\epsilon$, choose a disjoint subfamily $B_i$ of positive density by a greedy selection. Write $X_i$ for the corresponding exponential. Under the full tilt multiply by $\prod_i(1+tX_i)$, $t>0$. Expansion and the pressure bound used in (103) give
$$
 \sum_i\mathbb E_{u\mathbf1_\Lambda}\log(1+t X_i)
   \le \log\mathbb E_{u\mathbf1_\Lambda}\prod_i(1+t X_i)
   \le |\Lambda|P-\log\mathbb E e^{uS_\Lambda}
                          +\#\{i\}\log(1+t M).
$$
The pressure deficit is negligible per chosen translate as $\Lambda$ grows. But for small fixed $t$ each term on the left exceeds $\log(1+tM)$ by a fixed amount, by boundedness at fixed $B,a$. A finite net proves uniformity. Thus all the estimates below may be proved in a limit on $B$ satisfying (105), then transferred with arbitrarily small error to individual finite placements. All volume limits here are at fixed $u,B$.

Write $\mu$ for such a limit or for the original law. In the tilted limit each mean $\mu H(x)$ lies between $m$ and $4m/3$, by taking $a_x=-u$ and then $a_x\downarrow0$ at one site in (105) and using the record property. For either law, if $V=|B|$, $\Delta=PV\le1$ and $Y(\phi)=u\sum_{x\in B}\phi_x H(x)$, then
$$
         \log\mu(e^{Y(\phi)})\le C P\sum_{x\in B}
                                       (|\phi_x|+|\phi_x|^{4/3}).
$$
For the original law use (93), convexity below $u$ and the record bound above $u$. For the tilted limit use (105) and $(1+|\phi_x|)^{4/3}-1$.

Consequently $Y(\phi)/(P^{3/4}\|\phi\|_{4/3})$ has uniformly bounded exponential moments at both signs of one, by Hölder. If $f,g$ on $B$ have magnitude at most $u$ and differ on $v$ sites, the two normalised weights $Z_f=e^{Y(f/u)}/\mu(e^{Y(f/u)})$ and $Z_g$ satisfy
$$
        \|Z_f-Z_g\|_{L^2(\mu)}\le C(Pv)^{3/4}.
$$
Indeed the difference of the exponents has this bound in $L^4$, the exponentials have bounded fourth moments by the preceding log estimate, and their means are bounded below by Jensen. Use $|e^x-e^y|\le |x-y|(e^x+e^y)$ before comparing denominators.

Put $\mu_f(X)=\mu(Z_f X)$. Pairing the weight difference with $Y(\phi)$ and taking the dual norm gives
$$
 \left(\frac1V\sum_{x\in B}
             |\mu_f H(x)-\mu_g H(x)|^4\right)^{1/4}
        \le C m\,\Delta^{1/2}(v/V)^{3/4}.                          \tag{105a}
$$
Thus removal of shells of geometrically increasing volume costs at most a constant times the bound for the full box. Taking $g=0$ in the original law and pairing directly with $\mathbf1_D$ gives
$u|\mathbb E_f S_D|\le C(n^4P)^{3/4}(r^4P)^{3/4}\le C u n^3$
for (104), using $B=D\cup\operatorname{supp} f$. Here $n^4P\asymp A^{-2}$ and $r^4P\asymp A^{-1}$.

In the tilted limit set $f=-u\mathbf1_B$ and $g=0$. At most a fraction $C\Delta^2$ of the sites now have mean below $m/2$. More generally for any subcube $D\subset B$,
$$
       \mu_f S_D\ge m|D|-C m\,\Delta^{1/2}V^{1/4}|D|^{3/4}.
$$
With $B$ of side $r$ from (104) the relative error is $O(A^{-1/4})$. Approximation at fixed $u$ proves the last line of (104). The fraction estimate also holds with threshold $m/3$ for finite placements when the side of $B$ is a sufficiently small fixed multiple of $P^{-1/4}$. In particular a response confined to a boundary layer cannot account for this bias.

**Summation at the pressure scale.** For direct Wilson insertions write $W(w)=\prod_{x\in S}(1+w_x F(x))$ at distinct cells, and define
$$
      p_*(u)=\sup_{0<|S|<\infty,\ |w_x|\le u}
          \frac{\log|\mathcal W_\xi(W(w))|}{|S|}.
$$
The sources can be complex. We have $0\le p_*(u)\le\log(1+C u)$ by expansion. If $c>0$ in (86), then $p_*(u)/u^{4/3}\to\infty$ by the proof of (87), which used only vacuum matrix elements for the lower bound.

Take record values as before, with $P=p_*(u)$, $P/u^{4/3}\to\infty$ and $p_*(v)\le P(v/u)^{4/3}$ for $v\ge u$. If necessary use records within a factor two, which suffices in every estimate. For every fixed $C_0$, uniformly over $|S|\le C_0/P$ and $|w_x|\le u$,
$$
                    \mathcal W_\xi(W(w))=1+o(1).                    \tag{106}
$$
If $D$ is a cube of side $n$ with $n^4\le C_0/P$ and $S$ lies outside its positive orthant as in (103), then also
$$
      \left|\frac{\mathcal W_\xi[S_D^F W(w)]}
                         {\mathcal W_\xi[W(w)]}\right|=o(n^3).      \tag{107}
$$
In particular the orders in (102) can be summed in this range even for irregular exterior supports.

Indeed replace $w$ by $zw$. On $|z|\le T$, $T\ge1$, the denominator costs at most $\exp(2C_0T^{4/3})$. The numerator costs at most $Cn^3\exp(2C_0T^{4/3})$. For the latter repeat the four reflection inequalities of (103) without division. Each reflected exterior product costs at most the exponential of its count times $p_*(Tu)$, and each original cell is counted once after the roots. The Wilson sum costs $Cn^3$ by the sixteen-point estimate.

Put $V=|S|\ge1$. At every fixed order $k\ge1$ the coefficient of the denominator costs $C_k(u V^{3/4})^k$ by (66) and (90). For the numerator the corresponding bound is
$$
                        C_k n^4 u^k V^{(3k-1)/4}.
$$
To see this, keep the distinguished point fixed in the nearest-distance estimate of (86). Expand the inverse distances by maps to neighbours and break one edge in each cycle as there. Root its component at the distinguished point and the other components arbitrarily. Summing a leaf with exponent $j=1,2$ over $V$ sites costs at most $C V^{1-j/4}$ by taking the nearest possible sites. The exponents sum to $k+1$ and there are $k$ free sites. This proves the bound. Dividing by $n^3$ gives at most $C_{k,C_0}(uP^{-3/4})^k=o(1)$. The constant term is zero. Cauchy's inequality on $|z|=2$ controls the two tails uniformly. This proves (106)–(107).

In fact $\mathcal W_\xi(W(w))-1=o(P|S|)$ uniformly for $0<|S|\le C_0/P$. On $|z|=2$ the real part of $\mathcal W_\xi(W(zw))-1$ is bounded above by $e^{2C_0 2^{4/3}}\,2^{7/3} P|S|$. Its mean is zero, so each coefficient divided by $P|S|$ costs at most $C_{C_0}2^{-k}$ by taking Fourier coefficients of the real part. The linear term vanishes and for fixed $k\ge2$ the previous bound after division is at most $C_{k,C_0}(uP^{-3/4})^k$. Thus the tail is again summable. Any sequence reaching a fixed positive fraction of $p_*(u)$ per occupied cell must therefore have $P|S|\to\infty$. No control of the normalising integral for such supports follows from (106).

**Growing orders.** In (106)–(107) we can let the upper bound on $P|S|$ grow. The estimate needed for this is as follows. For $k\ge2$ distinct cell centres and $i=0$ or $1$ fix $i$ of the points and sum the rest over any set of at most $V$ cells. There are constants $C,c_0>0$ independent of the positions and $k$ such that
$$
 \sum |C_k(x_1,\ldots,x_k)|
        \le (Ck)^{Ck} V^{3k/4-i}
       \qquad\text{if } k\log(2k)\le c_0\log V .                   \tag{108}
$$
We give the dependence on $k$ since repeated use of fixed-configuration bounds need not give (108).

First consider a group of $l$ fixed occupied cells within distance $d\ge1$ of one of them. Its interval norm with margin $C d$ from that centre is at most $C^l$ uniformly over rotations. For coordinate placements and their signed permutations this follows by the unit cell mixed bound as in (97), adding empty intervals. To pass to a rotation use the strip argument of (62) on the entire group, multiplying the margin by three for each coordinate rotation. Indeed for a word of rotations both endpoints for the last factor have bounds from words one factor shorter. Commute the endpoint signed permutation through the earlier rotations, conjugating them to coordinate rotations. Spatial rotations preserve the interval norm. At most six coordinate rotations and a signed permutation suffice. The auxiliary compact orbit bound used inside each strip need only be finite for that fixed group.

Take $B=C k^{10}$ with $C$ sufficiently large. Among the $k$ successive scales $s=1,B,\ldots,B^{k-1}$ one has the same components when joining at distances at most $s$ and at most $Bs$, since at most $k-1$ mergers are possible. The groups have diameters at most $ks$ and mutual distances above $Bs$. Keeping the nonsingleton groups fixed, we claim
$$
                 |C_k|\le (Ck)^{Ck}\prod_{i\ {\rm singleton}}d_i^{-1},
$$
with the original nearest distances. In the ray proof of (66) the projection fraction can be $c/k^2$ and the separation fraction on the rays $c/k^4$. For the latter take independent uniform directions. For each pair require the first direction to be at distance at least $c/k^2$ from the line of the displacement and the second to be at least that far from their span. The two exceptional probabilities are $O((c/k^2)^3)$ and $O((c/k^2)^2)$ by angular measure. A union bound and the product of the two distances give the singular value bound. This works too when the displacement is to the fixed representative of a group. The projected gaps thus allow the margins $Cks$ on the fixed groups, and at least $c k^{-6}(d_i+t_i)$ on each moving singleton at ray parameter $t_i$. Apply (68) with these margins and integrate. The fixed groups cost at most $C^k$ in total by the preceding paragraph. When there are no singletons the same conclusion follows without integrations.

Suppose $h$ points are in $l$ nonsingleton groups. Choose their offsets from the representatives at cost at most $(Cks)^{4(h-l)}$. Expand the inverse distances of the singletons by maps to neighbours. Collapse each fixed group to its representative, retaining its offsets in the distances. Each component of this new graph either ends at a group or contains one directed cycle. Break cycles by the square bound of (86). Root at the prescribed point in its component if present, using its offset to fix the representative if needed. Each other component has at most $V$ choices of root. The leaf bound used in (107) holds with arbitrary fixed offsets. Thus summing the remaining positions costs at most
$$
               C^k V^{k-h+l-i-(k-h)/4}.
$$
The choices of scales, partitions and neighbours cost at most $(Ck)^{Ck}$. For sufficiently small $c_0$ the size restriction gives $(Cks)^4\le V^{1/2}$. Since $l\le h/2$, the resulting exponent of $V$ is at most $3k/4-i$, proving (108).

In particular put $A=P/u^{4/3}$ and
$$
 K=\left\lfloor c_1\min\left(A^\theta,
                       \frac{\log(1/P)}{\log\log(1/P)}\right)\right\rfloor
$$
for sufficiently small fixed $\theta,c_1>0$. Then for some $c_2>0$,
$$
   |S|\le c_2 K/P,\quad n^4\le c_2 K/P                            \tag{109}
$$
suffice in (106)–(107), including the $o(P|S|)$ error in (106). Indeed use (108) up to order $K+1$ with $V=\lceil c_2 K/P\rceil$, padding by zero weights if needed. After division by $n^3$ for the numerator, both sums through order $K$ apart from the constant are bounded by
$$
          \sum_{k=1}^K\big[(C K)^C (K/A)^{3/4}\big]^k=o(1)
$$
for $\theta$ small enough. The tail costs $C 2^{-K}\exp(C c_2 K)$ on using the circle of radius two. Choose $c_2$ small. The relative error follows from the original argument for $P|S|\le1$ and the absolute estimate for the rest.

**The nonlinear remainder for a bounded source.** At the record values $u,P$ of (104) take any exterior source as in (103), with $\|f\|_\infty\le u$, $V=|\operatorname{supp} f|$ and $VP$ sufficiently small. Then
$$
  \left|\mathbb E_f S_D^F-\sum_{x\in D,y} f(y)\mathbb E[F(x)H(y)]\right|
                         \le C n^3(VP)^{3/2},\qquad
  |\mathbb E_f S_D^F|\le C\big(n^4 u\sqrt V+n^3(VP)^{3/2}\big).       \tag{110}
$$
Indeed for the linear term sum the inverse-square bound in (101) over the $V$ nearest possible sites to each $x$. For the error put $X=\sum f H$ and compare $\mathbb E[S_D^F e^{zX}]$ and $\mathbb E e^{zX}$ on the complex circle $|z|=(VP)^{-3/4}$. The second has modulus at most $e$ by the pressure bound used in (104). The first has modulus at most $C n^3$ by the four reflections without division in (103), taking absolute values only on the reflected exterior factors. Each such factor costs the real exponential bound with source $\operatorname{Re}(z) f$ and the reflected counts again sum with their root weights to $V$. Cauchy estimates give the displayed remainder for the numerator. The denominator is $1+O((VP)^{3/2})$ by centring and is at least one at $z=1$. This proves (110).

For the sides $n,r$ in (104) and $V\le r^4$, (110) gives $|\mathbb E_f S_D^F|\le C n^3 A^{-3/2}$. For arbitrarily large exterior supports (103) still incurs the joining costs $\Delta_i$. Neither (110) nor (107) bounds those costs uniformly.

## Removing a real Wilson source

There is a two-sided bound for removal of a direct Wilson source which does not use an ordinary square of the insertion. Here we work with the original periodic roots of (88), so the exterior may favour a different vacuum component. Take the reflection-even $F$ of (80) and a sufficiently large fixed cell, and let $q(z)$ be the large-volume upper limit of the unit-cell root of $1+zF$, using alternating conjugation. Put $\pi(z)=\log q(z)$. The mixed bound gives $q(z)\le1+C|z|$, and $q(z)\ge1$ by the single-cell inequality in the selected state where $F$ is centred. The triangle inequality gives continuity. For real $u$,
$$
               \sup_l l^{-4}\log\|\mathcal A_l(u)\|\le\pi(u) .
$$
Indeed take the interval powers exactly as in (88), with no expansion, charging each cell its root. If $c>0$, (96) therefore gives $\pi(u)/|u|^{4/3}\to\infty$ on both sides.

Under this pole assumption take record values $u\downarrow0$ for $P=\max(\pi(u),\pi(-u))$ as in (104). Pass to one sign, changing $F$ to $-F$ if necessary so that $P=\pi(u)$. Then $\max(\pi(v),\pi(-v))\le P(v/u)^{4/3}$ for $v\ge u$. Take limits realising this root and divide each full periodic product expectation by that of the array with $1+uF$ everywhere. Write $J_x$ in this normalised functional $L$ for the substitution of $F$ at cell $x$. Thus $1$ denotes leaving the cell as it is and $1-uJ_x$ removes its source. These expressions are multilinear, with at most one substitution in each cell. Joint limits on finite sets exist after extraction, by the mixed reflected bound. For distinct cells
$$
 \left|L\prod_x(1+(s_x-u)J_x)\right|
       \le \exp\left(\sum_x[\pi(s_x)-P]\right) .                   \tag{111}
$$
A substitution of $J_x$ itself costs $q_1 e^{-P}$ in the notation of (88). The functional is real on real substitutions, translation invariant on the cells and reflection positive across their faces. Indeed the remaining uniform real factors occur in reflected pairs and the denominator is a positive reflected product. This construction asserts no pointwise positivity of the individual source factors.

Write $b_*=L(J_x)$. Putting $s_x=0$ and then $s_x\downarrow u$ from above in the single-site bound gives
$$
                  1-e^{-P}\le ub_*\le 4P/3 .
$$
For a box $B$ with dyadic side lengths put $G_B(s)=L\prod_{x\in B}(1+(s-u)J_x)$, $V=|B|$. Then
$$
               (1-ub_*)^V\le G_B(0)\le e^{-VP}.                       \tag{112}
$$
The upper bound is (111). For the lower bound successively double a rectangle across its faces. The new value dominates the square of the old one by reflection positivity with the empty substitution. Thus the normalisation remains bounded away from zero for $VP$ bounded. Also $G_B'(0)/G_B(0)$ is the sum of the Wilson means in the resulting hole.

For a point $x$ in the hole the numerator differs from $b_*$ by at most $C u V$. Indeed remove the other factors one by one, charging each difference $u q_1^2 e^{-2P}$ since already emptied sites cost at most one. Thus all the point means are at least $cP/u$ when $V\le c_0 P/u^2$ with sufficiently small $c_0$. This permits a growing box under the pole assumption. This estimate alone only reaches side of order $(P/u^2)^{1/4}$.

In fact we can reach $V\asymp 1/P$. For sufficiently large fixed cells we prove below
$$
              \sup_{|z|\le v}\pi(z)\le C P(v/u)^{4/3}
                              \qquad(v\ge u).                       \tag{113}
$$
Indeed set $\delta=VP$ small. On $|s-u|=u\delta^{-3/4}$ the modulus of $G_B(s)$ is bounded by a constant by (111). Cauchy estimates give
$$
                uG_B'(0)=uV b_*+O(\delta^{3/2})
$$
since $G_B'(u)=Vb_*$. Hence the mean sum after removal is at least $c VP/u$. At fixed small $\delta$ this exceeds $V^{3/4}$ by a factor of order $(P/u^{4/3})^{3/4}$ under the pole assumption. To deduce (113) from (113a), use the record property and convexity of $q$ on the real line, treating arguments in $[-u,u]$ by the endpoint bounds. The error is absorbed since $P/u^{4/3}\to\infty$. For $v$ bounded away from zero the elementary linear bound on $q$ suffices.

**Comparison with the real source.** Choose the physical cell width $b$ sufficiently large once for $F$, still using it as the unit in the sums. For small complex $z$,
$$
             \pi(z)\le \tfrac12\pi(2\operatorname{Re}z)
                                   + C |z|^{3/2}.                  \tag{113a}
$$
The imaginary part cancels across a face after interpolation. The proof keeps a positive separation between every pair of actual loop insertions.

Temporarily measure time in physical units. Write $F_t$ for a time translate. Fix $a$ larger than four times the support radius. Take $l\ge2$ equally spaced nodes in $[a,2a]$, and let $G_+$ be the interpolation of $F_t$ at zero from these nodes, $G_-$ its time reflection. The sum of the absolute Lagrange weights is at most $D^l$ with an absolute $D>1$ by the factorials in the denominators. In the following reflected-root estimates a centred interval containing a packet has both its end margins large compared with $a$. For any prescribed small $\epsilon>0$ we may choose these margins, and then $b$, large enough that
$$
        \|F_0-G_\pm\|_{\rm root}\le C\epsilon^l,\qquad
        \|G_+G_-\|_{\rm root}\le C D^{2l}.                         \tag{113b}
$$
Here the roots are for the indicated time interval and a transverse cube of side $b$, in the ordered upper limits. The interpolation order is fixed in these limits. The first estimate is used for both time widths $b$ and $b/L$, with the origin at the centre. The second needs only width $b$.

For clarity, the first estimate uses [the translation estimate for a packet](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3691) and [its reflected version](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3730). In a fixed smaller compatible cube put the origin at the specified corner of the central subcell. The sixteen-copy integral after shortening is holomorphic in the sixteen independent time displacements in discs of any prescribed fixed radius $R$ if the smaller cube is chosen sufficiently large. Indeed in the cited proof choose its auxiliary length $q$ large compared with $R$ first. In units of $q$ the four free margins in the last Gram integral are bounded below, giving a fixed complex radius by the strip and Chebyshev estimates. Only the bound there depends on $q$. Then take the subcell side large compared with $250q$. Apply the interpolation error in every variable. The contour formula on $|t|=R$ costs at most $(2a/(R-2a))^l$ per variable. Taking the sixteenth root gives the first estimate. For the second use the separated pair bound on the fixed compact set of placements and sum the absolute weights. To use these bounds in a larger rectangular cell, take intervals of the smaller width in each axis about the repeated packets at the prescribed corner offsets. Leave the intervening intervals empty, as in (89). Choose $b/L$ large compared with this smaller width. All widths are compatible powers of the blocking ratio. The cuts and displacements can first be taken on the dense translation set and then passed to their limits at fixed periods by [continuity on disjoint placements](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L668), before taking the large-period upper limit.

Let $Q_+(z)$ be the upper root for $1+zG_+$ in a cell whose lower time face is at zero. Its reflection array pairs $G_+$ and $G_-$ about every second time face. Regroup each pair in a cell of width $b$ centred on that face with an empty cell between consecutive pairs. The paired insertion is
$$
 1+2\operatorname{Re}(z) F_0+
         z(G_+-F_0)+\bar z(G_--F_0)+|z|^2G_+G_- .
$$
The mixed bound and (113b) give
$$
       Q_+(z)^2\le q(2\operatorname{Re}z)
                         +C(|z|\epsilon^l+|z|^2 D^{2l}) .
$$

It remains to compare the original centred array with the array using the shifted time cuts. In a period with $N$ time cells first group the factors in one time column. Its root under the three transverse reflections is a seminorm by mixed Hölder. On each of the $N$ layers expand
$$
                  1+wF_0=(1+wG_+)+w(F_0-G_+)
$$
relative to the original centre, where $w$ is $z$ or $\bar z$. Use the triangle inequality for the column before time Hölder. For a term with $k$ errors take time intervals of width $b/L$ centred on the error sites. They cost $C|z|\epsilon^l$ each. The immediately preceding good sites, at most $k$ of them, can also be placed in centred intervals of width $b/L$, at cost at most $1+C|z|D^l$. Every remaining good site uses the interval of width $b$ starting at its centre, at cost the root for $1+wG_+$. These intervals are disjoint and the gaps are empty. Reflection in a spatial face conjugates the coefficients without changing the time displacements. Thus each time Hölder factor has exactly the requisite transverse pattern. These estimates hold first with the finite-period roots, with the constants in (113b) enlarged on sufficiently late periods at each fixed $l$.

For $|z| D^l$ sufficiently small the good root is bounded below by $1/2$ by the triangle inequality and the separate bounds at the nodes. Hence the $k$-error term costs at most the good root to power $N$ times $(C|z|\epsilon^l)^k$. Summing, taking the $N$th root and passing to the limits gives
$q(z)\le Q_+(z)+C|z|\epsilon^l$.
Take $l=\lfloor\log(1/|z|)/(4\log D)\rfloor$ and $\epsilon<D^{-2}$. This proves (113a).

**The response throughout the box.** Under (111) and (113) the lower bound holds at all but a small fraction of sites. Put $m=P/u$, $\delta=VP$ and let
$$
       G(t)=L\prod_{x\in B}(1+u t_x J_x).
$$
For complex $t$, $|G(t)|\le\exp(CP\sum_x(1+|t_x|^{4/3}))$. Thus $G$ is bounded on the ball of radius $P^{-3/4}$ in $\ell^{4/3}(B)$ when $\delta$ is small. At $t=-\mathbf1$ we have $G(t)=1+O(\delta^{3/4})$. Cauchy estimates on lines and polarisation give gradient and Hessian norms at most $CP^{3/4}$ and $CP^{3/2}$ on the half ball, with the Hessian measured as a bilinear form. Hence for the real responses $b_x=u^{-1}\partial_x\log G(-\mathbf1)$ inside the hole,
$$
        \left(V^{-1}\sum_{x\in B}|b_x-L(J_x)|^4\right)^{1/4}
                                  \le C m\sqrt\delta .             \tag{114}
$$
Indeed $G$ stays within $O(\delta^{3/4})$ of one along that segment by the first derivative bound. The gradient difference of its logarithm between zero and $-\mathbf1$ costs $CP^{3/2} V^{3/4}$ in the dual norm. Only the bounds (111), (113) and $L(1)=1$ were used, so this works also without translation invariance. The single-site argument gives $uL(J_x)\ge1-e^{-P}$. Thus at most $C\delta^2$ of the sites as a fraction can have $b_x<m/2$.

**The selected-state norm.** There is a version of (114) intrinsic to the selected state. We specify the functional it concerns. Use the simultaneous bounded law of (91) with cell width $b_0$ large compared with the supports. Include the countably many placements below, their reflections, and all depths of their bounded approximations in the common limits. The proof of (75) applies with finitely many such cell variables at a time. Take a larger cube of side $b=2L^p b_0$ for large fixed $p$. Use the even insertion
$$
             F'=\frac1{16}\sum_{\epsilon\in\{-1,1\}^4}
                                  \tau_{\epsilon b_0/2}F
$$
relative to its centre, with $\tau$ here denoting four-dimensional translation. Each term is centred in a small cell. The bounded displacements do not remove a massless pole by (68a).

Use the root $N=N_{\{1,2,3,4\}}$ of (93) for each rectangular block of small cells. The triangle inequality follows by expanding the repeated array and applying (93) in all directions to the individual terms, padding the exterior with unit cells. It extends to the Wilson insertions by (74). More explicitly, a fixed block product containing at most one insertion per small cell costs at most the product of their reflected bounds, by the mixed estimate before (81) applied also to the exterior. Thus the bounded approximations are Cauchy in the root by telescoping, and the mixed inequalities persist.

We describe two details needed for (113a) with $q(z)=N(1+zF')$ on the larger cube.

* In the interpolation take nodes in the time window $[3b_0/2-b_0/12,3b_0/2+b_0/12]$, evaluating the interpolant at both $\pm b_0/2$ and averaging. Keep the spatial offsets. The positive and negative windows use different small cells. Take the smaller cube in (113b) sufficiently large compared with these displacements. The weights still cost $D^l$ for an absolute $D$. For the error at the centre and the paired product use the fixed smaller compatible cube in (113b), of width $s=L^a b_0$ dividing $b/2$. Its origin offset is chosen so the packet lies near the specified central corner. This cube fits about every centre for sufficiently large $p$. To control the selected root by the periodic one, use a common $s$-grid on the repeated rectangle with that offset. Group all exterior factors in the other grid cells, where they cost at most one. The small cubes can be placed at this common offset since the centres differ by multiples of $s$. Take the mixed periodic bound with these cells in the interval power argument before (81). For terms involving a bounded approximation in a small cell, first telescope back to the Wilson term by (74) on the $b_0$-grid, at fixed rectangle size. Equivalently the fixed-product comparison is uniform in the exterior factors and one can apply it before taking the root. For the shorter error intervals one may use width $b/L$ in time, still a multiple of $2s$.
* For the column expansion apply (93) first in the three transverse directions, then take the time partition separately within each column. Thus the shorter error intervals need agree only within one column. The same argument on the paired array gives the shifted-root estimate. The first and last sites of a finite column may be left unpaired or charged in their original small cells at bounded cost. Their fraction tends to zero in (91). This proves (113a) with the selected root.

The selected root raised to the number of cells dominates the absolute vacuum product by (93). The lower bound in (87) used only these vacuum products, but over complex arguments. Thus a scalar pole implies $\sup_{|z|\le u}\pi(z)/u^{4/3}\to\infty$. By (113a) and convexity of the real root the same divergence holds for $\max(\pi(2u),\pi(-2u))/u^{4/3}$. Choose the real record values as before. The single-cell bound $q(z)\ge1$ follows from (93) and centring.

For a rectangle $D$ of large cells write $N_D$ for this root. Write $g=1+uF'$ and $q=q(u)$. For every $D$,
$$
                 N_D(g^{\otimes D})=q^{|D|}.
$$
Indeed (93) gives the upper bound. For the reverse tile arrays approaching the single-cell root by copies of $D$, leaving a vanishing fraction of individual cells. The external factors cost at most one, and the real product in $D$ is invariant under the alternating reflections. Apply (93) to the tiling. The same proof works for any real single-cell factor invariant under the coordinate reflections.

## Reflection positivity of the selected-state functional

There is a translation-invariant functional $L$ on finite replacements of the background $g$ such that
$$
 L(g^{\otimes D})=1,\qquad |L(X_D)|\le q^{-|D|}N_D(X_D),\qquad
                L((\Theta U) U)\ge0 .                              \tag{115}
$$
Here $X_D$ replaces the factors in $D$ and unchanged sites carry $g$. The last assertion holds across every large-cell face with $U$ on one side. We use finite linear combinations of products, with a single factor per large cell. In the notation of (111), the replacement $J_x$ puts $F'$ in cell $x$, so the bound gives (111) and hence (114), now with $L(J_x)$ independent of $x$. For small $u$ in a dyadic box with at least two cells in each direction, replacing $g$ by $1$ and dividing by the resulting value preserves reflection positivity across the central cuts. This follows by putting the replacement in both reflected halves, using (112) for positivity of the denominator. These assertions do not assign ordinary probabilities to signed Wilson weights.

**Proof.** First take bounded cell factors. We will choose the functional attaining the norm simultaneously for any finite set of reflection inequalities. It suffices to work on a rectangle $D$ containing their supports and an extra cell on each side.

Allow independent auxiliary variables on the faces shared by adjacent large cells. The two incident cells use the same variable. Reflection in a cell boundary fixes the variables on that cut, and pairs the rest, possibly with measure-preserving changes on the paired variables. Reflection positivity follows by fixing the variables on the cut and integrating the independent halves. Use the proof of (93) on large cells with exterior factors that are products of bounded small-cell functions and bounded functions of the incident auxiliary variables, all of modulus at most one. These products still span a dense space of end vectors. On functions independent of the auxiliary variables the root is unchanged. Indeed fix all the exterior variables of this kind in (91), then take the supremum over the original factors. The reverse bound uses the constant one.

We need the following consequence of (93). For a real reflection-invariant single-cell factor $G$ in this enlarged system let $Q$ be its root. In a rectangular array of $G$ insert a contraction $C$ on the $L^2$ space of the auxiliary variables on an internal cut bisecting the array. More explicitly, expand the two halves in a real orthonormal basis in the shared variables and replace the identity pairing of their coefficients by the matrix $C$. The root of the resulting block is at most $Q$ to the number of its cells. Here only the auxiliary variables on internal faces are integrated in forming the block, since a function with zero integral in those variables has zero block root.

To prove the bound repeat the block as in (91) and take the normal direction as time. In one time interval of the block width the repeated transverse copies insert the tensor product of the contractions, up to reflections and conjugations. For fixed exterior factors in that interval, the matrix element between two end vectors is a pairing at the central cut. Its two vectors belong to the reflection space tensored with the $L^2$ space of the indicated variables. This follows by expanding in the basis, since no exterior cell meets those internal faces. Cauchy–Schwarz bounds the matrix element by the product of the two norms. Each squared norm uses an unmodified layer obtained by reflecting one half, including its exterior factors. Its interval operator norm is at most $Q$ to the number of large cells in the layer, excluding the exterior. Indeed apply the power formula of (93) with product end functions and the mixed bound for the individual cells. Multiplication through the time intervals and taking roots prove the claim.

**Encoding a half of a box.** Choose a finite basis of real single-cell functions containing the factors needed in the inequalities in its span, invariant as a space under the coordinate reflections $r_i$. Take a simultaneous eigenbasis, with signs $\sigma_i(a)$ on a basis member $a$. On each face normal to direction $i$ use independent symmetric signs $\phi_w$ indexed by nonempty words in this basis up to the maximum required depth. Put $\phi_\varnothing=1$. A transverse reflection $r_j$ acts on $\phi_w$ by multiplication by the product of the $\sigma_j$ along $w$. Reflection normal to the face transports the signs unchanged. These commuting changes preserve the product law.

For the two faces normal to $i$ write $\phi_w^\pm$ for their values. With $aw$ denoting a word with first letter $a$, use the real reflection-invariant factor
$$
 G_\epsilon=g+\epsilon\sum_{i,aw}
          \big(a\,\phi_{aw}^-\phi_w^+
                 +(r_i a)\,\phi_w^-\phi_{aw}^+\big).
$$
The transverse signs cancel those of the letter. Write $Q_\epsilon$ for its root. On the enlarged block $D$ take a real norm-one linear functional $\ell_\epsilon$ attaining $Q_\epsilon^{|D|}$ on the product of $G_\epsilon$, after quotienting by the kernel of the seminorm. Its complex linear extension has the same norm by conjugation symmetry.

Use any of the desired cuts and a subrectangle with $d+1$ layers on each side, where $d$ suffices for the given half $U$. Fill missing cells of its first $d$ layers with $g$. Keep $G_\epsilon$ on the rest of $D$. As a function of the inserted matrix $C$, application of $\ell_\epsilon$ followed by division by $Q_\epsilon^{|D|}$ has norm at most one by the contraction bound and (93), and equals one at the identity. Thus it is positive on positive matrices. For instance on a projection $P$ use the unitaries $1-P+e^{it}P$ to see that its value on $P$ belongs to $[0,1]$.

For one product in $U$, prescribe on the cut in each column its word of length $d$ read outwards. For a linear combination take the corresponding linear combination of the tensor products of signs, and insert the rank-one positive matrix of this vector. If a half has $m$ columns, the first nonzero coefficient on that half is $\epsilon^{md}$ times $U$ with the extra layer filled by $g$. Indeed orthogonality on each successive face forces an incoming nonempty word to continue along the same column. It can lose its first letter or gain one. To terminate in $d$ steps it must lose one each time, giving precisely the prescribed letters. A word not terminated by then pays at least one extra factor of $\epsilon$ because of the extra layer. On the opposite side the letters are reflected and the coefficients conjugated. Consequently after division by $\epsilon^{2md}$ the block equals $(\Theta U)U$ with unused cells filled by $g$, up to $O(\epsilon)$ in root norm. This expansion is finite for fixed $D$.

Restrict the functionals to the original finite-dimensional space and let $\epsilon\downarrow0$ along a convergent subsequence. Since $Q_\epsilon\to q$ and the original norms are unchanged, the limit attains the original norm and has all the prescribed positive pairings. For a subrectangle $B\subset D$ the bound after filling its complement with $g$ is $q^{|D|-|B|} N_B(X_B)$ by (93), cutting first along the faces of $B$. Thus division by $q^{|D|}$ gives the bounds in (115) independently of $D$.

Now approximate $g$ and the letters by the simultaneous bounded cell approximations, respecting reflections. Root convergence, the mixed inequality and compactness of bounded scalar pairings give (115) on the Wilson products. The same compactness argument over increasing rectangles and finite families gives one functional on all finite replacements. Finally take limits of its averages over translates in growing cubes. The constraints are translation covariant and convex, and the boundary fraction tends to zero. This proves (115).

For bounded variables in a dyadic hole $B$, write $\lambda_B(X)=L(X_B)/G_B(0)$, with the whole box replaced. Its restriction to continuous functions of the bounded cell variables is a signed measure of mass one. Indeed polynomials are dense on their compact range and $N_B(X)\le\|X\|_\infty$. By (112) and (115), at the record values,
$$
          \|\lambda_B\|_{\rm TV}\le
          \left(\frac{e^{-P}}{1-ub_*}\right)^V
          \le \exp\big((1/3+O(P))VP\big).
$$
Its negative mass is at most half the excess of this bound over one. The estimate concerns bounded functions only.

**The initial response to removal.** If the pressure ratio is unbounded, the records can be chosen so that $q$ has a second order expansion at $u$ and
$$
     b_*=\frac{q'(u)}{q(u)},\qquad
     0\le\chi=\frac{q''(u)}{q(u)}
                  \le (1/3+o(1))\frac{b_*}{u}.                    \tag{116}
$$
To see this, put $M(t)=\max(q(t),q(-t))-1$ for $t>0$. It is convex with $M(0)=0$, positive by the unbounded ratio, and at most $Ct$. Write
$$
 f(s)=\log M(e^s)-4s/3,\qquad
 E=\{s\, |\, f(s)=\sup_{r\ge s}f(r)\}.
$$
The function $f$ is locally semiconvex, since $M(e^s)$ is positive, convex and locally Lipschitz. Its derivative is at least $-1/3$. The running supremum is locally Lipschitz, constant off $E$ on each complementary interval and tends to infinity at $-\infty$. Thus $E$ has infinite length towards $-\infty$. At contacts the right derivative is at most zero. On a bounded complementary interval $(a,b)$ the endpoint values agree and $f'_-(b)\ge0\ge f'_+(a)$. Hence the second derivative measure has nonnegative mass there. Its singular part is nonnegative everywhere. Between any two contacts the mass on the open interval is at most $1/3$, by the endpoint derivative bounds. Therefore the integral of the ordinary second derivative over the contacts between them is at most $1/3$.

Choose contacts $s\to-\infty$ with $f''(s)\le o(1)$ at which both real roots and $f$ have second order expansions. This is possible by the preceding integral bound and almost everywhere twice differentiability of convex functions. For $u=e^s$ the number $h=uM'(u)/M(u)$ lies in $[1,4/3]$, and
$$
                \frac{uM''(u)}{M'(u)}=h-1+\frac{f''(s)}{h}.
$$
Choose the attaining sign, passing to a subsequence. Its derivative agrees with $M'$ and its second derivative is at most $M''$. Concavity of $\log(1+x)$ makes these records also records for the pressure. The first identity in (116) follows from the single-cell bound in (111) on both sides of $u$.

Set $C_{xy}=L(J_xJ_y)-b_*^2$ for $x\ne y$ and put $C_{xx}=0$ by convention. Differentiating the logarithm in (111) twice at $s_x=u+t a_x$, $t=0$, for any real finitely supported $a$ gives
$$
                         C\le\chi I .                               \tag{117}
$$
Indeed the diagonal on the left is $-b_*^2$ and that on the right is $\chi-b_*^2$. For any dyadic rectangle $B$, $\sum_{x,y\in B}C_{xy}\ge0$. Bisect it successively and use (115) on the centred sum in a half for the cross term. The single-cell terms vanish. Thus for $R_B(t)=G'_B(u(1-t))/(V G_B(u(1-t)))$ one has
$$
       -ub_*^2\le -R'_B(0)
        =u\left(V^{-1}\sum_{x,y\in B} C_{xy}-b_*^2\right)
        \le(1/3+o(1)) b_* .                                        \tag{118}
$$
This estimate is uniform in the size of the box.

There is also a summable bound for correlations between layers. Group the cells into cubes of side two and sum $C_{xy}$ over each pair of groups. Let $K_k$ be the matrix between two such layers $k$ steps apart, acting on the three transverse group coordinates. For finitely supported $a$,
$$
             0\le \sum_{k\ge1}\langle a,K_k a\rangle
                       \le 64\chi\sum_x |a_x|^2 .                  \tag{119}
$$
Indeed apply the grouping to the positive form $\chi I-C$. Its diagonal is at most $16\chi$ by dyadic bisection. In every direction its matrices between distinct layers are $-K_k\le0$ by (115), since the midpoint is a cell face. As in (76a), summing over consecutive layers and dividing by their number bounds twice the sum of the $K_k$ by the same-layer form of $\chi I-C$ after grouping. Cauchy–Schwarz for each $K_k$ bounds the full form by twice its layer diagonal as a block matrix. Applying this last bound in the three transverse directions to the same-layer form proves (119).

At side $n\asymp P^{-1/4}$ the bound $\sqrt{\chi}/n^2$ for the scale of the centred average from (117) is at most of order $P/u$, the size of the bias itself. Equations (118)–(119) concern the uniform source. During removal reflection positivity in the box is available at its central cuts, which do not permit the repeated bisection used in (118).

## Subtracting the background from the bubble measurement

One can retain the classical separation in (52) with Wilson measurements having summable connected two-point functions. For each plane there is also a bound at all orders. We give the estimates separately since the planes need not lie in a common three-dimensional subspace.

Use the compact polynomial measurement before (56), including the weights. The index $j$ here labels the planes. For each summand choose a unit normal $v_j$ to its plane. In the integral over centres keep the three transverse integrations and use a finite quadrature only along $v_j$. Denote the result by $L_j$ and set
$$
    D_j=L_j-\tfrac12(\tau_{T v_j}L_j+\tau_{-T v_j}L_j),
            \qquad D=\sum_j D_j .
$$
Here $T$ is a fixed physical distance. For sufficiently small $h=\ell/\rho$, with the choices below,
$$
 \begin{aligned}
 |Q(A)|\le1/2&\ \Longrightarrow\
          2S(A)+4\pi^2-2D(A)\ge c h,\\
          2S(A_\rho)+4\pi^2-2D(A_\rho)&\le C h^2 .                 \tag{120}
 \end{aligned}
$$

Indeed the original expression is $2S+4\pi^2$ minus twice the sum of the integrals. In intervals of length at most $\epsilon$ replace the normal coordinate of the loop centre by the midpoint, integrating the weight exactly. For the normalised trace $W$ as a function of the centre, holonomy variation gives
$\|\partial_{v_j} W\|_2\le4\ell\|F_A\|_2$
by integrating along the four edges and using translation invariance. The same bound up to a constant holds for the polynomial by the chain rule. Integrating the squared difference from the midpoint in each interval costs at most $\epsilon^2$ times the integral of the squared derivative. Cauchy–Schwarz against the compact weight bounds the total error by $C_{h,R,N,\rho}\epsilon\|F_A\|_2$. Choose $\epsilon$ so the error is at most $h^2$ on any fixed bounded action range. A sufficiently large such range suffices since the polynomial is bounded and the total weight is fixed independently of the quadrature. Both translated readings are nonnegative on smooth fields. On the instanton their sum can be made at most $h^2$ by increasing $T/\rho$ since the curvature tends to zero. This proves (120) by (52).

In the selected continuum state use the separate Wilson normalisations as in (56). The constant terms cancel and all the $D_j$ are centred. At sufficiently large separation,
$$
                |\mathcal W_\xi(D_j\,;\tau_x D_k)|
                              \le C(1+|x|)^{-6} .                  \tag{121}
$$
Indeed the two differences give four derivatives on the connected correlation. Take the direction of $x$ as time and divide the heat interval into three parts. The two centred end vectors after propagation cost $O(|x|^{-1})$ each by algebraic clustering. Each derivative on the middle part costs $O(|x|^{-1})$ by the cone bound, uniformly over the bounded offsets. Integrate the second differences using their triangular kernels. Thus the sum over separated cells converges absolutely in all four directions, also for the full $D$.

**A bound for arbitrary numbers of parallel squares.** For $D_j$ take $v_j$ as time and the cell centres on an orthogonal grid with this time axis. Fix the cell side large compared with the support, choosing a compatible width as in (74). Use cell units below. For any finite set $S$ of cells and complex $|w_x|\le u\le1$,
$$
    \left|\mathcal W_\xi\prod_{x\in S}(1+w_x\tau_x D_j)\right|
                          \le \exp(C |S|u^{4/3}) .                 \tag{122}
$$
The constants here and below may depend on the fixed measurement. We prove a more general estimate. Replace the three time translates by a finite linear combination with coefficients $c_\nu$ and time displacements $s_\nu$ satisfying
$\sum_\nu c_\nu s_\nu^p=0$ for $0\le p<m$, $m\ge1$. Enlarge the cell to contain all the translates. The exponent of $u$ in (122) can then be taken to be $2-4/(m+4)$.

For a term with $k$ occupied cells call a cell isolated if all other occupied centres are at distance greater than $r$, where $r$ exceeds a fixed constant. If there are $l$ isolated cells, we claim the bound
$$
                              C^k r^{-ml} .                        \tag{123}
$$
Drop the constant character by cancellation, expand the others and fix the placements in the transverse integrals. The weights cost at most a constant per cell. At the isolated sites replace $s_\nu$ by $z s_\nu$ simultaneously. The resulting correlation is holomorphic on $|z|<c r$ and bounded there by $C^k$, reducing $c$ if necessary. We prove both assertions below. The joint Taylor expansion in the individual moving times at zero shows that summation with the coefficients kills the powers below $ml$. The maximum principle after dividing by $z^{ml}$ proves (123) at $z=1$.

To sum (123), join occupied centres within $r$. Each singleton costs $C u r^{-m}$. A connected set of size $b\ge2$ containing a given point has at most $(C r^4)^{b-1}$ choices by a rooted ordered spanning tree, since there are at most $4^{b-1}$ tree shapes. Its weight is bounded by $(Cu)^b$. Dropping the disjointness restrictions and summing unordered collections of components gives the exponential bound with exponent
$$
                      C|S|(u r^{-m}+u^2 r^4)
$$
when $C u r^4\le1/2$. Take $r=u^{-1/(m+4)}$ for small $u$. The remaining compact range follows from the mixed bound on fixed cells.

**Continuation in the time variables.** We give the details since the number of insertions in a time plane is unrestricted. For spatial loops in balls of radius $a$ write $t_i$ for their complex times and $y_i$ for their spatial centres. The ordered vacuum functions join holomorphically wherever, for each pair with equal real parts,
$$
              |y_i-y_j|>4a+|\operatorname{Im}(t_i-t_j)| .          \tag{124}
$$
On the real slice the joined value is the disjoint Euclidean correlation. For the times above, equal real parts involving a moving site require spatial separation at least $r/2$ for small enough $c$, whereas the imaginary differences are at most $r/4$. The other equalities occur between spatially separated fixed sites.

First convolve in the imaginary times separately with compactly supported Gevrey approximate identities as in [the time smearing argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1295). Work locally with supports small enough to preserve all strict separations at possible crossings. In each ordering the convolved functions extend continuously to equal real parts by the energy block estimates there. In detail, a smeared factor between unit energy intervals $p,q$ costs $C\exp(C(1+p+q)^\alpha-c|p-q|^\beta)$ with $\alpha<\beta$, and the intervening nonnegative real gaps cost at most one. For a fixed number of factors starting and ending at energy zero the negative terms in the exponent dominate since every index is at most the sum of the successive absolute differences. At a tie the smeared fields commute on the common domain by [locality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1311) and (124). Thus the boundary values agree for every ordering. Morera's theorem in one variable at a time gives holomorphy.

We use an elementary local bound twice. If the nonnegative subharmonic function $v$ on a disc of fixed radius satisfies $v(w)\le C(1+\operatorname{dist}(\operatorname{Re}w,E)^{-4})$ off at most $M$ vertical lines with real coordinates in $E$, then it is bounded at the centre in terms of $C,M$ and the radius. Indeed if $v(w)=A$ is large, the region where $v>A/2$ lies in strips of total width $O(A^{-1/4})$. In a disc about $w$ of radius $C' A^{-1/4}$ the strips occupy less than a quarter of the area for large $C'$. The submean inequality then gives a point of value above $2A$. Iteration from a sufficiently large central value stays in a compact subdisc by the geometric sum of radii, a contradiction.

For fixed $k$ restrict the convolved functions to lines $t_j\mapsto t_j+jw$, $1\le j\le k$. Off the finitely many crossings $\log^+|f|$ is bounded by $C_k(1+d^{-4})$ where $d$ is distance in real part to a crossing. Indeed use [the ordered product](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1184) with margins a small multiple of $\min(d,1)$ and [the width bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1277). Imaginary translations cost one and the convolution kernels have mass one. The local bound gives normality independently of the smoothing. Removing the smoothing gives the original functions on the strict orderings and hence one joint holomorphic extension. Continuity of the disjoint correlations identifies its real values.

**Uniformity in the number of loops.** On the one-parameter line used in (123) the times are integers plus offsets from finitely many affine functions of $z$ with real coefficients. Merge identical time functions into one spatial list. In every disc of radius one the possible crossings of nonidentical real parts lie on at most a fixed number of vertical lines, since the integer differences must lie in intervals of bounded length. Away from these lines the minimum gap is at least $c_1\min(1,d)$, including the parallel pairs by finiteness of the offsets. One may include crossings in the disc of twice the radius in defining $d$.

A merged layer of $b$ loops with margin $s\le1/2$ costs at most $\exp(C b s^{-4})$ in interval norm. Indeed its loops have distinct transverse cells, since offsets of fixed sites stay inside their cells and a moving site cannot meet another site in its own column in the indicated disc. In the [interval power proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151) take a compatible time width comparable to $s$ within the margins and apply the three transverse reflections separately to the occupied cells. Each costs the single-cell reflected bound in the proof of [the width estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285), with fixed spatial width and with the loop in a compact interior set. The extra heat factors are contractions. The estimate passes to the selected state by compression. For the merged lists the ordered formula agrees with the continuation, first for real ordered layer times by the real-slice identity and then for complex layer times by holomorphy, varying the distinct layer times independently.

Thus $k^{-1}\log^+|f(z)|\le C(1+d^{-4})$ for the unsummed correlation. The local bound on unit discs now costs a constant independent of $k$. This proves the asserted $C^k$ bound on a smaller disc, completing (123) and (122).

**Transfer norm and spectral support.** The right side of (122) bounds the norm of the interval operator carrying the product, with time faces at cell boundaries. To see this, use the power $(A^*A)^p$ of that interval operator. The times in its $2p$ copies still have finitely many offsets, now including their reflections. In (123) keep fixed all sites within $r$ of either outer end. The proof works in matrix elements between unit vectors of bounded energy. The end gaps stay positive, the energy sums for smearing have bounded endpoint indices, and the ordered norm estimates cost no end factors. At real ties continuity of the interval matrix elements holds first on list vectors, then on all vectors by the interval bound on compact disjoint placements at fixed $k$. Density therefore gives the operator estimate for each term. In the counting, a singleton in the two end regions costs $Cu$ in place of $Cur^{-m}$. Their total number of possible positions is bounded independently of $p$ at fixed $r,S$. Taking $2p$-th roots removes this contribution.

For the vacuum bound (122) all the planes can use the same array, still taking one $D_j$ at a time. Choose the frames in (52) rational. The spanning condition is open and rational orthogonal frames are dense by the Cayley transform of rational skew matrices and a coordinate reflection. In the tilted planes take $\theta=2t/(1-t^2)$ with small rational $t>0$. Take $v_j$ from the corresponding frame. For a common denominator $q$ the array of side $q b$, in each of these frames, is contained in the array of side $b$. Apply (122) to the corresponding subset with $b$ fixed sufficiently large.

For the second difference take $v_j$ as time, write $U(t)=e^{-tH}$, and put $\psi_j=(1-P)[\tau_{a v_j}L_j]$ with $P$ the vacuum projection and $a$ larger than the support radius of $L_j$. Then
$$
           [\tau_{(a+T)v_j} D_j]
                       =-\tfrac12(1-U(T))^2\psi_j .                 \tag{125}
$$
This follows by translating the three terms separately. Their combination preserves the entire positive energy support of $\psi_j$. The multiplier vanishes quadratically at zero, so (122) does not give the bound in (87) for the original scalar measurement.

## The scalar layer without subtraction

For real centred finite linear combinations $F$ of spatial planar Wilson loop insertions in the middle time plane, take the cell side sufficiently large and use it as unit. All operators act on the full reflection space of a selected state. With the notation of (96), for real $z_n\to z$,
$$
 z^2\mathcal C_D\le\liminf_n n(\|A_n(z_n)\|-1)
       \le\limsup_n n(\|A_n(z_n)\|-1)\le 3 z^2\mathcal C_D .       \tag{126}
$$
In particular the limit is zero if there is no massless atom, including for a continuous mass distribution reaching zero. The lower bound is (96). Its proof needs only the spatial time slice, reality and (68a), since the mirror used in (97) may reflect the loops as well as the centres. The upper bound uses positivity of the three pairs $H\pm P_i$ and locality. The time axis here is fixed. The statement covers a single square in any chosen spatial plane.

**An energy inequality.** Write $F_x$ for the translate of $F$ to $x\in\mathbb Z^3$, $b$ for the time-zero form and $B_s=T(s)bT(s)$. For finitely supported real weights $a$ let
$$
 B_s(a)=\sum_x a_x B_s(F_x),\qquad
 \|a\|_{-1}^2=\int_{[-\pi,\pi]^3}
 \frac{|\sum_x a_x e^{ip\cdot x}|^2}{4\sum_i\sin^2(p_i/2)}
                                  \frac{d^3p}{(2\pi)^3}.
$$
For $0<s\le1$ and $v$ arbitrary we have
$$
 \begin{aligned}
 |\langle v,B_s(a)v\rangle|&\le C_s\|a\|_{-1}\|v\|\|H^{1/2}T(s/2)v\|,\\
 \|[H,B_s(a)]\|&\le C_s\|a\|_2,\qquad
             \log C_s\le C s^{-b_0}                                \tag{127}
 \end{aligned}
$$
for a fixed finite $b_0$. We give details of the unbounded field estimate behind these bounds.

Let $X$ be a real time smearing of $F$ as in [the common domain construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1295), followed by a further real smooth compactly supported time convolution. Use its translates $X_x$. For a unit vector $v$ of energy at most $E$ write $e=\langle v,Hv\rangle$. Then
$$
 \begin{aligned}
 \sum_x|\langle v,i[H,X_x]v\rangle|^2
   +\sum_{x,i}|\langle v,(X_{x+e_i}-X_x)v\rangle|^2
                              &\le C_E e .                         \tag{128}
 \end{aligned}
$$
Here $e_i$ are the coordinate vectors. The same proof allows a spatial step of any length at most one in any direction. For bounded self-adjoint local $X$ with bounded time derivative, $C_E$ can be taken to be $C(\|X\|+\|[H,X]\|)^2$ independently of $E$, with $C$ depending on the localisation radius.

First consider a bounded local self-adjoint generator $Y$. Use $K=H$ or $H\pm P_i$, requiring $[K,Y]$ bounded. Separate the translates into finitely many classes so that in each class their localisation regions remain mutually spacelike under small translations. For real finitely supported $t$ in one class conjugate $K$ by $\exp(i\sum_x t_x Y_x)$. The change is the sum of the separate changes, since $[K,Y_x]$ commutes with every other $Y_y$ by locality. The first variation is $\sum_x t_x i[K,Y_x]$, and the remainder in expectation is at most
$$
     \sum_x t_x^2\sup_{|r|\le |t_x|}
                   \|Y_x v\|\,\|[K,Y_x]e^{irY_x}v\| .
$$
This follows by integrating the double commutator. The commutators may first be taken as forms on $\operatorname{Dom} H$, a core for $K$ by energy truncation. Boundedness extends the form identity to $\operatorname{Dom}K$ and implies that $Y$ preserves that domain by adjunction. The exponential series then converges in the graph norm. For a spatial difference use $Y_x=\int_0^1 X_{x+u e_i}\,du$, so $i[P_i,Y_x]=X_{x+e_i}-X_x$. The commutator identity follows by translation of the integral and holds as a bounded form. Subtract the two first variations by using opposite signs of $t$ for the two generators.

For the unbounded field truncate each loop separately and recombine with the original coefficients. Let $A=V|A|$ be the closure of one field before the last convolution. Replace it by the self-adjoint part of $V\min(|A|,D)$, which is local by [affiliation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1321). The two operators $A,A^*$ agree on the common domain. The truncated operator and its time translates on $Q_E$ have norm at most $C_E$, and the error there is at most $C_{E,m}D^{-m}$ for every fixed integer $m\ge1$. Indeed the spectral tail estimate uses $|A|^{m+1}Q_E$ and $|A^*|^{m+1}Q_E$, bounded by the product bounds on the common domain, using even powers if necessary. Convolve as above to get $X_D$. Time differentiation falls on the final kernel. Consequently $Y_D$ and $[K,Y_D]$ have norms $O(D)$, norms on $Q_E$ at most $C_E$, and errors on $Q_E$ at most $C_{E,m}D^{-m}$, for both choices of $Y$.

Take $D=|t_x|^{-1}$ separately at each nonzero coefficient. For $|r|\le |t_x|$,
$$
 \|[K,Y_D]e^{irY_D}v\|
        \le C_E+C D |r|\|Y_Dv\|\le C'_E .
$$
The first variation error costs $C_{E,1}\sum_x t_x^2$. Positivity of $K$ therefore gives, for either collection $Z_x$ in (128),
$$
          \left|\sum_x t_x\langle v,Z_xv\rangle\right|
                       \le 2e+C_E\sum_x t_x^2 .
$$
Optimise the multiples of $t$ and sum the finitely many classes. This proves (128). For bounded $X$ omit truncation and use the operator norms in the remainder.

To remove the time smearing, use the unit energy intervals of [the smeared block estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). For an integer $M\ge1$ and integer frequency $|l|\le M+2$, modulate each of two fixed real even Gevrey kernels of integral one by $e^{-ilt}$. Use real and imaginary parts separately. Their product of Fourier transforms after modulation is bounded away from zero on $[l-2,l+2]$ if the original supports are sufficiently small. The constants in (128) on $Q_M$ are at most $\exp(C(1+M)^\alpha)$ with $3/4<\alpha<\beta<1$. Indeed only a fixed number of field factors is used for $m=1$. The estimate for the first kernel between unit intervals $j,k$ is
$$
       C\exp(C(1+j+k)^\alpha-c|j-k-l|^\beta)
$$
by the same integration by parts, with both signs of $l$ for real parts and imaginary parts. In a product starting below $M$ each index is bounded by $C(1+M)$ plus the sum of the absolute shifted differences. Thus their powers $\beta$ absorb the excess after summation. Derivatives of the final kernel cost at most $C(1+M)$.

By polarisation, a bound $C\|v\|\|H^{1/2}v\|$ on a quadratic form gives the bilinear bound
$C'(\|v\|\|H^{1/2}w\|+\|w\|\|H^{1/2}v\|)$
by first normalising the two arguments. Apply this to the pairings in (128) against arbitrary unit coefficient vectors. Between intervals $j,k$ take $l=j-k$ and multiply in transfer frequency by the smooth compactly supported reciprocal on that band, cutting off outside $[l-2,l+2]$. The inverse Fourier kernel has uniformly bounded integral in absolute value, and real time translations preserve both norms in the bilinear estimate. This recovers the unsmeared differences and time commutator. Inserting $T(s)$ on both sides and summing $j,k$ now costs at most
$$
      C\sum_{j,k\ge0}\exp(C(1+j+k)^\alpha-s(j+k)/2)
                              \le \exp(C' s^{-b_0})
$$
for some finite $b_0$. This proves the commutator bound of (127) and the bound on the discrete gradient of $m_x=\langle v,B_s(F_x)v\rangle$ in $\ell^2$ by $C_s\|v\|\|H^{1/2}T(s/2)v\|$.

Finally $m_x\to0$ by clustering on list vectors and the uniform interval bound. A function with square summable discrete gradient agrees up to a constant with the inverse Fourier transform obtained by dividing the transformed gradient by the difference multiplier. Indeed contract with its conjugate and divide by its squared length. The result is integrable by Cauchy–Schwarz in dimension three, and has the given differences by commutation of the differences. Its inverse transform tends to zero. Pairing with $a$ proves (127). This argument also bounds the oscillation of any such function by a constant times its gradient norm.

**Higher orders of the layer.** Let $A_{k,n}$ be the coefficient of $z^k$ in $A_n(z)$, so $A_{0,n}=T(1)$. Put $a_x=n^{-3}\mathbf1_{D_n}(x)$ on the $n^3$ sites. For $|a'_x|\le a_x$,
$$
       \|a'\|_2\le n^{-3/2},\quad \|a'\|_{-1}\le C n^{-1/2},
       \qquad
       n\|a\|_{-1}^2\longrightarrow
                     \int_D\int_D\frac{dx\,dy}{4\pi|x-y|}.         \tag{129}
$$
For the bound split the Fourier integral at $|p|=1/n$ and use Plancherel outside. For the limit rescale $p$ by $1/n$, use the Riemann sum on bounded sets and the same tail estimate beyond $R/n$, costing $C/R^2$ after multiplication by $n$. The inverse Fourier transform of $|p|^{-2}$ is the Newton kernel.

For $\lambda=n^{-1/3}$,
$$
 \|A_{2,n}\|\le C/n,\qquad
 \|Q_\lambda A_{2,n}Q_\lambda\|=o(1/n),\qquad
 \|A_{k,n}\|\le\frac{C^k n^{-3/2}}{(k-3)!}\quad(k\ge3).          \tag{130}
$$
Indeed (127) gives $\|B_s(a')\|\le C_s n^{-1/2}$, enlarging $C_s$ by a power of $s^{-1}$. Also
$$
       \|B_s(a') Q_\lambda\|
                \le C_s(\sqrt{\lambda/n}+n^{-3/2}/\lambda).
$$
Use (127) on $Q_{2\lambda}$ for the low output. For higher output invert the commutator by integrating $e^{-tH}[H,B_s(a')]e^{tH}$ between the two projections over $t>0$, at cost $1/\lambda$.

Give the sites independent uniform labels in $\{1,\ldots,l+1\}$, with $l=\min(3,k)$. Keep products with one site of each of the first $l$ labels and all other sites of the last label. Averaging and multiplying by $(l+1)^k(k-l)!/k!$ recovers the coefficient. For fixed labels translate singleton $j$ in Euclidean time by $jw$, keeping the last group at the middle. On a fixed disc about zero the matrix elements between unit vectors of bounded energy are holomorphic by (124), since the groups use disjoint sites. At $\operatorname{Re}w\ne0$ take heat margins $s=c|\operatorname{Re}w|$ about the separate layers. The singleton sums then cost $C_s n^{-1/2}$ each by (127)–(129), and the last layer costs $\exp(C k s^{-4})/(k-l)!$ by the layer estimate following (124) and the count of subsets. Imaginary displacements act by unitaries. For $k=2$ between $Q_\lambda$ vectors both singleton sums admit the improved bound.

Apply the subharmonic estimate following (124) to $k^{-1}\log^+$ of the absolute matrix element multiplied by $(k-l)!\,n^{l/2}$, using instead the reciprocal of the two improved factors for the compressed pair. The proof there works for any fixed finite exponent in the distance to the line. This gives the stated bounds at zero by density and averaging.

Write $A=A_n(z_n)$. For bounded real $z_n$ we now have $\|A\|\le1+C/n$. Indeed $A=T(1)+O(n^{-1/2})$, so its negative part has norm $O(n^{-1/2})$. On unit vectors put $d_v=\langle v,(1-T(1))v\rangle$. The first order costs $C\sqrt{d_v/n}$ by (127), and the higher orders cost $C/n$. The vacuum gives at least $1-C/n$. Thus any unit vectors attaining the upper edge within $n^{-2}$ have $d_v=O(1/n)$.

For these vectors set $w=Q_\lambda v$. Then $\|v-w\|=O(n^{-1/3})$, so the quadratic term is $o(1/n)$ by (130). The linear term may also be restricted to $w$ with error $o(1/n)$. Indeed the term between $Q_{\lambda/2}$ and $1-Q_\lambda$ costs $C n^{-3/2}/\lambda$ by the commutator estimate. All remaining discarded terms cost $C n^{-1/2}\|(1-Q_{\lambda/2})v\|^2$. Finally $\|(1-T(1/2))w\|\le C\sqrt{\lambda d_v}$ and $\langle w,Hw\rangle\le(1+O(\lambda))d_v$. On $Q_\lambda$ the inverse heat factors are bounded, so (127) gives $\|Q_\lambda b(a)Q_\lambda\|\le C\sqrt{\lambda/n}$ for $b(a)=\sum_x a_x b_{F_x}$. Removing the two heat factors on $w$ therefore costs $o(1/n)$. We obtain
$$
 \|A\|-1\le -\langle w,Hw\rangle
                +z_n\sum_x a_x\langle w,b_{F_x}w\rangle+o(1/n).    \tag{131}
$$

**The coefficient of the energy bound.** Take real even Gevrey test functions $g,f$ of compact support and integral one. Use $g$ for the first time smearing and $f_L(t)=L^{-1} f(t/L)$ for the second. Write $X$ for the resulting field, $X_D$ for its approximation as in (128), using $D$ in this subscript for the truncation level only. Fix $L$ until the last limit and take $D=n^{1/8}$. In (131) we may replace $b_{F_x}$ by
$$
             Y_x=\int_{[0,1]^3} X_{D,x+y}\,d^3 y
$$
at total cost $o_L(1/n)$ in the weighted mean. Indeed for time translation use the commutator estimate in (127) before inserting the heat factors on $Q_1$, then integrate against $g*f_L$. The error is $O_L(\|a\|_2)$. For spatial displacement use the bounded-step estimate of (128) on $X$ along the three coordinates in succession, again costing $O_L(\|a\|_2)$. Truncation costs $C_{L,m}D^{-m}$ with $m>8$.

Choose the real square summable solution of least norm of
$$
         \sum_i (h_i(x-e_i)-h_i(x))=a_x.
$$
By Fourier transformation $\sum_i\|h_i\|_2^2=\|a\|_{-1}^2$ and $\sum_i\|\nabla h_i\|_2^2=\|a\|_2^2$ for the forward differences. In particular $\|h_i\|_\infty\le C n^{-3/2}$ by the Fourier estimate after (128). Put
$$
         Z_{i,x}=\int_0^1 Y_{x+u e_i}\,du,\qquad
         G_i=\sum_x h_i(x) Z_{i,x} .
$$
Use finite truncations of these sums first. Conjugate $H\pm P_i$ by $\exp(\mp 3i z_n G_i)$, taking the expectation on $w$, and average the six inequalities. Since $i[P_i,Z_{i,x}]=Y_{x+e_i}-Y_x$, this gives
$$
 z_n\sum_x a_x\langle w,Y_xw\rangle-\langle w,Hw\rangle
    \le \frac{3z_n^2}{2}\sum_{i,x,r} h_i(x)h_i(x+r)
              \langle w,C_{i,r,x}^{D}w\rangle+o_L(1/n),             \tag{132}
$$
where $C_{i,r,x}^{D}=[Z_{i,x},[H,Z_{i,x+r}]]$. We justify the limit in the linear term below. In the quadratic term only $|r|\le C_L$ occurs by locality. The third commutator is bounded in norm by $C_L D^3\sum_i\|h_i\|_\infty\|h_i\|_2^2=o_L(1/n)$. Indeed the inner two sites must be within bounded distance and the third must be near one of them. Each commutator with $H$ or the corresponding $P_i$ on one factor costs $C_L D$. Unitary conjugation in the integral remainder preserves the bound.

For fixed $L,i,r$ we claim, uniformly in $x$,
$$
        \langle w,C_{i,r,x}^{D}w\rangle
                    =\langle\Omega,C_{i,r,0}^{\infty}\Omega\rangle
                         +o_L(1),                                  \tag{133}
$$
where $\infty$ denotes the untruncated expression on the common domain. Its bounded version and time derivative have norm at most $C_L D^2$, since both derivatives can fall on the final convolution. By (128) and the oscillation estimate its mean on $w$ has oscillation at most $C_L D^2 n^{-1/2}=o_L(1)$. On $Q_1$ the two versions differ in form by $O_L(D^{-1})$, by pairing single factors on the two vectors and using the truncation estimate. It remains to identify the mean of the untruncated expression at spatial infinity.

For a single smeared field or a product of two of them, including time derivatives and the bounded spatial averages above, the translated mean on each bounded energy vector tends to its squared norm times the vacuum mean. To check this, first insert heat factors of fixed positive width on the two exterior sides and, for two fields, of width $\epsilon>0$ between them. Against list vectors the assertion at real Euclidean times follows by clustering of the two groups. It extends to imaginary displacements of the times with the same positive real gaps by the ordered formula, normality from the interval bounds and uniqueness of analytic continuation. The exterior heat factors allow passage to arbitrary vectors by density. Integrate against the compact time kernels and remove the interior gap. Convergence is uniform in the common spatial translation by the summable unit energy block estimates for smeared products. The exterior factors can be undone on bounded energy vectors. This proves the assertion and (133) since $\|w\|\to1$.

For the linear term in (132), the mean of the untruncated spatial average tends to zero at infinity by the same argument. Its discrete gradient is square summable by (128). Hence its pairing against $a$ equals the sum of its differences paired with $h_i$, by the Fourier inversion after (128). For the truncation error the gradient is square summable too. Its pairing against the differences of $h_i$ therefore recovers the error up to a constant of magnitude $O_L(D^{-m})$, since the error itself is bounded by this quantity on $Q_1$. As $\sum a_x=1$, this proves (132) after passage to the limit.

For fixed $r$ we have $\sum_x h_i(x)h_i(x+r)=\|h_i\|_2^2+O_r(n^{-3})$ by the difference bound. Moreover
$$
 \sum_r\langle\Omega,C_{i,r,0}^{\infty}\Omega\rangle
        =2\int_{\mathbb R^3}\operatorname{Re}
                    \langle X\Omega,H S_y X\Omega\rangle\,d^3y
        \longrightarrow 4\pi^2 c                                  \tag{134}
$$
as $L\to\infty$, independently of $i$. Indeed the vacuum double commutator expands into twice this real part for the corresponding averaged factors. The spatial cube averages tile space on summing $r$, and the other averages have mass one. The integrand vanishes outside $|y|\le C(1+L)$ by locality.

For the limit let $v$ be the vector of the first smearing on the vacuum. Its spectral measure in $(H,\mathbf P)$, scaled by sending $(E,p)$ to $(LE,Lp)$ and multiplying the measure by $L^2$, converges on compact sets to
$$
                 \frac{c\,d^3p}{4\pi |p|},\qquad E=|p|.
$$
This is the two-point calculation of (68a). More explicitly the removed-heat vector differs from its proper rotation average by $o(\lambda)$ in norm below energy $\lambda$. The multiplier $\widehat g(E)$ tends to one there. For the average use (41), scale the momenta and retain only the atom, of weight $c/(2\pi)$. The measures of energy balls of radius $R$ after scaling are bounded by $C R^2$ by the same estimate at low energies and the fixed norm of $v$ elsewhere. Thus the convergence also holds against $E|\widehat f(E)|^2 e^{ip\cdot y}$. In (134) change the space variable to $Ly$. The rescaled integrands have common compact support for $L\ge1$ and a uniform bound by the energy ball estimate. Fourier inversion at zero now gives $2(2\pi)^3 c/(4\pi)=4\pi^2 c$.

Combine (129) and (131)–(134), first taking $n\to\infty$ and then $L\to\infty$. The resulting upper bound is
$$
         \frac{3z^2}{2}\,4\pi^2 c
                  \int_D\int_D\frac{dx\,dy}{4\pi|x-y|}
                      =3 z^2\mathcal C_D ,
$$
proving (126). The estimate is for bounded $z=n^3 h$. It does not bound the supremum over all layer sizes at a fixed source $h$ in (87).

**Finite sources in the original scalar channel.** In a time layer let the complex weights be supported on $M$ sites and have modulus at most $u$. Put $J(M)=(\log(2+M))^{4/3}/(\log\log(10+M))^{1/3}$. If $uM\le c_0 J(M)$ for sufficiently small $c_0>0$, the interval operator $A$ of width one satisfies
$$
                         \|A\|\le\exp(Cu^2 M^{5/3}).                \tag{135}
$$
This holds with no shape restriction. Put $n=M^{1/3}$ and $t=Mu$. For $t>0$ divide the weights by $t$ and let $A_k$ be the coefficient of order $k$ for these new weights. Both bounds in (129) used for (130) require only the number of sites. For $1\le l\le k$ we have
$$
          \|A_k\|\le
     \frac{\exp(C k+C l^4\log(2+l))}{(k-l)!}\,n^{-l/2}.             \tag{135a}
$$
First one can take $\log C_s\le C s^{-3}\log(2/s)$ in (127). Indeed in [the energy block proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304) choose the heat margin a small constant times $(\log(2+N)/N)^{1/4}$ for $N=2+j+k$. The width bound replaces $N^\alpha$ by $N^{3/4}(\log(2+N))^{1/4}$ in the exponential. In the fixed products used in (128) the shifted differences to power $\beta>3/4$ still absorb this growth. Summing with the heat factors gives the stated bound by maximising the exponent against $-sN/4$.

Use the labelling in (130), giving each of the first $l$ labels probability $1/k$ and the last label the remaining probability. The probability of retaining a given set of $k$ sites is at least $e^{-k}$, by $k!\ge(k/e)^k$ and $(k-l)!\le(k-l)^{k-l}$, with the evident convention at $l=k$. Displace singleton $j$ by $(1+j/l)w$. At $d=|\operatorname{Re}w|>0$ the singleton margins can be $c d/l$ while the last layer retains margin $c d$. Hence on a fixed small disc the log bound after multiplication by $(k-l)!\,n^{l/2}$ is at most
$$
            C k d^{-4}+C l^4 d^{-3}\log(2l/d).
$$
Divide by $k+l^4\log(2+l)$ before applying the subharmonic estimate of (124). This gives (135a).

For large $n$ take $L=\lfloor\epsilon(\log n/\log\log n)^{1/3}\rfloor$ with $\epsilon$ small, so $L\ge4$ and $\exp(C l^4\log(2+l))\le n^{l/12}$ for $l\le L$. For $3\le k<L$ use $l=k$ and sum the geometric bound $(C t n^{-5/12})^k$. For $k\ge L$ use $l=L$, giving total cost $(C t n^{-5/12})^L e^{Ct}$. Both are $o(t^2/n)$ uniformly since $t\le c_0 J(M)$ with $c_0$ sufficiently small compared with $\epsilon$. The quadratic term costs $Ct^2/n$ by (130). For bounded $n$ the finite expansion suffices.
The linear term $B$ costs $Ct/\sqrt n$ in norm. For a unit vector $v$ put $d=1-\|T(1)v\|^2$. By (127) and polarisation $|\langle T(1)v,Bv\rangle|\le C t\sqrt{d/n}$ since both damped energy norms are $O(\sqrt d)$. Thus $\|Av\|^2\le1-d+C t\sqrt{d/n}+C t^2/n$, proving (135).

For any compactly supported bounded Riemann integrable $g$ on $\mathbb R^4$, the original spatial Wilson products satisfy
$$
 \mathcal W_\xi\prod_x(1+z n^{-3}g(x/n)F_x)
   \longrightarrow
        \exp\left(\frac{z^2 c}{2}\int\!\!\int
                   \frac{g(x)g(y)}{|x-y|^2}\,d^4x\,d^4y\right)       \tag{136}
$$
locally uniformly for complex $z$. Here $x$ in the product runs over the four-dimensional cell centres, with $F_x$ translated also in time. Indeed there are $O_g(n)$ layers of at most $C_g n^3$ sites. By composition (135) bounds the product expectation by $\exp(C_g |z|^2)$ even for $|z|\le c_g J(n^3)$ for large $n$. Each Taylor coefficient converges by the proof of (86), and the local bound sums the series by Cauchy's formula. The same proof works jointly for any fixed finite number of such sources.

In particular (102) holds for the full quotient locally uniformly, by adding a source on $D_0$, differentiating once in its parameter and using the nonvanishing limit of the denominator. If $c>0$, a real source $z/n^3$ on a cube of side $Rn$ at distance $Rn$ from the unit scaled cube gives a limiting normalised response of order $z R^2$ for $R\ge2$. Here $R$ is fixed before taking $n\to\infty$. Equation (148) below removes the size restriction in (135) and gives the same Gaussian upper bound in (136) for all complex $z$.

## Arbitrary volumes and variation of the scalar source in time

Keep the spatial insertions of (126), using fixed sufficiently large cells. Write $Z(w)=\mathcal W_\xi\prod_x(1+w_x F_x)$ with $x$ in four dimensions. For complex finitely supported $a,b$ put $w_x=a_x+b_{x-e_0}-b_x$, $u=\|b\|_\infty$ and $V=|\operatorname{supp}b|$. Then
$$
                    |Z(w)|\le\exp(C\|a\|_1+C V u^{4/3}).          \tag{137}
$$
In particular there is no volume restriction at the exponent in (87) for sources whose partial sums along time columns are bounded by the source strength up to a fixed factor and return to zero. Here $V$ counts the support of the partial sums, including intervening gaps.

To keep all coincidences out of the product, define $W(x_1,\ldots,x_k)$ to be the joint moment at distinct sites and zero on repeated sites. In the exponential series with terms divided by $k!$ this convention gives exactly $Z(w)$. Summation by parts moves every difference onto its own argument of $W$. Write $\Delta_i$ for a forward time difference in argument $i$ and put $d_i=\max(1,\min_{j\ne i}|x_i-x_j|)$ with the usual infinite value for a singleton. For $R\ge1$, $1<\gamma<2$ and any subset $I$ of the arguments we claim
$$
      \left|\left(\prod_{i\in I}\Delta_i\right) W\right|
      \le C_\gamma^k\prod_{i\in I}
                      R^{-1}\left(\frac R{\min(R,d_i)}\right)^\gamma .
                                                                    \tag{138}
$$

**High differences in one group.** Suppose some of the arguments have $d_i\ge r$, where $r$ is large. Allow preliminary integer time displacements of each argument of size at most $d_i/20$ for $d_i\ge20$, and at most one otherwise. In any $l$ of the indicated arguments take the $m$th forward difference, $m\ge2$. For $r\ge C m^{10}$ the result costs at most
$$
                           C^k(C m^{10}/r)^{ml}.                    \tag{139}
$$
If the fixed arguments collide the expression is zero. Otherwise in the expansion of these differences replace each displacement $j=0,\ldots,m$ by $jz$. Before taking the signed sum each correlation is holomorphic on $|z|\le c r/m$ by (124). At a crossing involving a moving point its spatial distance from every point it crosses exceeds $r/2$ for small $c$, by the original separations. All unmoved points are still at distinct cell positions. Expand the fixed linear combinations in $F$ here and below, costing a constant per site.

The possible crossing lines in a unit disc have real coordinates of the form $p/q$ with $p$ integral and $1\le q\le m$, hence number at most $C m^2$. Identical layers are merged as in (124). Off the lines, $k^{-1}\log^+$ of the modulus costs $C(1+d^{-4})$ for distance $d$ to the lines, including nearby lines in the doubled disc. The subharmonic argument there gives a bound $C m^8$ on a disc of half the original radius $c r/m$. Indeed for a value $A$ the total exceptional width is $O(m^2 A^{-1/4})$, and the iteration stays in a unit disc for $A>C m^8$.

On the real diameter the bound on this normalised logarithm is constant. The transverse cells are unchanged and successive loops in any one column have a fixed time clearance. In [the bound by the reflected root](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1584) enclose the product with ample margins in a compatible cube. Apply the three transverse reflections first to its repeated array, so each column can use its own partition in time. Take disjoint intervals of a fixed smaller compatible width about the loops, with empty gaps as in (113b). Each occupied factor costs a uniform constant by shortening, including the bounded transverse offsets. As there, cuts may be approximated on the dense translation set before passing to the limits. This proves the bound also for nonintegral real displacements.

In either half disc the harmonic measure of the arc is at most $C|\operatorname{Im}z|/(c r/m)$ on the concentric half-sized disc, by the Poisson formula with odd reflection in the diameter. Thus on $|z|\le c' r/m^9$ each correlation costs $C^k$. The signed sum vanishes to order $ml$ by joint analyticity at zero. The binomial coefficients cost $2^{ml}$. Dividing by $z^{ml}$ and evaluating at one proves (139).

**Interpolation at the different distances.** Put argument $i\in I$ in group $j\ge1$ if
$$
        (j-1)^4\le\log(R/\min(R,d_i))<j^4 .
$$
Write $r_j=R e^{-j^4}$ and $m_j=8(j+1)^2$. Within a group use $m=m_j$. When $r_j<C_0m^{12}$ keep the first differences as they are. Otherwise let $S_j$ be the largest power of two at most $r_j/(C_0 m^{12})$, for a large absolute $C_0$.

For a dyadic $1\le s\le S_j$ let $A_s$ compute a first difference at zero by polynomial interpolation on $0,s,\ldots,(m-1)s$, evaluating at one and subtracting the value at zero. Its coefficients have absolute sum at most $(Cm)^{Cm}/s$, by differentiating the Lagrange polynomials on $[0,1]$ in units of $s$. Use
$$
                 \Delta=A_1=A_{S_j}+\sum_{s<S_j}(A_s-A_{2s})
$$
over these dyadic scales. The term at $s<S_j$ annihilates polynomials of degree below $m$, hence is a sum of translates of $\Delta^m$ with coefficient cost at most $(Cm)^{Cm}s^{m-1}$. Indeed its translation polynomial is divisible by $(1-z)^m$. Up to degree $2ms$ the absolute sum of the coefficients of $(1-z)^{-m}$ is $\binom{2ms+m}{m}$. All shifts in either expansion are at most $2ms\le d_i/20$.

Fix one choice of terms in the telescoping sums. The elementary bound is $C^k$ times the product of the costs $(Cm)^{Cm}/s$ for the chosen scales, using $s=1$ for groups kept unchanged. For any one group $j$ use instead the expansion through $\Delta^m$ on its terms with $s<S_j$, leaving all other terms expanded as ordinary translates. By (139) this gives the same bound with an extra factor $(C m^{10}s/r_j)^m$ for each of these terms, enlarging the common $(Cm)^{Cm}$ if needed. Take the geometric mean of these bounds with respective weights $2/m_j$, using the elementary bound for the remaining weight. The weights sum to less than one. Now each site can be summed separately since
$$
        S_j^{-1}+\sum_{s<S_j}s^{-1}(C m^{10}s/r_j)^2
                           \le (Cm)^{C}/r_j .
$$
For an unchanged group the cost one is also at most $(Cm)^C/r_j$. Finally
$$
        (C m_j)^{C m_j}/r_j\le C_\gamma R^{-1} e^{\gamma(j-1)^4}
$$
since $\gamma>1$. This proves (138).

**Summation.** For $l$ fixed arguments weighted by $a$ and $k$ differenced arguments weighted by $b$, take $R=(V/(k+l))^{1/4}$ if $0<k+l\le V$. Summing the product of the ratio factors in (138) over the $k$ moving positions costs at most $(C_\gamma V)^k$. Indeed expose them in random order after the fixed arguments. A nearest neighbour is earlier with probability at least half. Jensen's inequality as in (90) replaces $\gamma$ by $2\gamma$ for the distance to earlier points only. Each new sum costs at most $V+C_\gamma(k+l)R^4$, also for repeats because of the lower cutoff one. For $k+l>V$ take $R=1$. Hence the total at order $N=k+l>0$ is bounded by
$$
             \frac{(C\|a\|_1+C u V^{3/4}N^{1/4})^N}{N!}.
$$
Using $(x+y)^N\le 2^{N-1}(x^N+y^N)$ and $N!\ge(N/e)^N$ bounds the sum including the constant by $C\exp(C\|a\|_1+C V u^{4/3})$, as in (90). To remove the prefactor take arbitrarily many widely separated spatial translates of the two sources. Clustering gives the corresponding power of $Z(w)$ at fixed count as the separations tend to infinity. Taking roots proves (137).

For a constant source on $n$ consecutive layers, its partial sum changes by $n$ times the source strength. Thus (137) controls rapidly varying sources even in very large volumes and leaves the time average unresolved.

## A quadratic estimate for layers

For the spatial $F$ of (126) write $A(w)$ for the operator of one layer, with complex coefficients $w_x$ on a finite set of spatial sites. In particular $A(0)=T(1)$ and $A(w)^*=A(\bar w)$. For any $q\ge1$ and $w_1,\ldots,w_q$,
$$
 \log\|A(w_1)\cdots A(w_q)\|
 \le C\sum_x\left|\sum_{j=1}^q\operatorname{Re}w_{j,x}\right|
          +C q^3 \sum_x\left(\sum_{j=1}^q |w_{j,x}|\right)^2 .       \tag{140}
$$
In particular a purely imaginary source costs $C\sum_x|w_x|^2$ in log norm for one layer, in any spatial volume. For a real source the quadratic bound alone applies when its sum in each time column vanishes.

**Local cancellation.** Use the convention of (138) on repeated sites. At points $x_i$ take sums of time translates with coefficients of absolute sum at most one, supported in $[-3L,3L]$ in integer time, $L\ge1$. In arguments $i\in I$ suppose the coefficients annihilate polynomials of degrees zero, one and two. For $2<\sigma<3$ the joint sum of moments costs at most
$$
                  C_\sigma^k \prod_{i\in I}(1+d_i/L)^{-\sigma}.     \tag{141}
$$
The same bound holds between unit end vectors in a time interval if $d_i$ is decreased to the distance to either end when smaller, provided all original translates fit with at least half a cell of clearance.

Here are the changes in (138)–(139). For interval matrix elements, restrict shifts and the holomorphic discs in (139) to a sufficiently small multiple of the distance to the ends. The proof of (124) for interval operators then applies. For the real diameter estimate at compatible width use the [interval power proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151), applying the three spatial reflections to the occupied columns and then cutting time separately within each repeated column as in (139). For width $s$ in general take $a<s$ arbitrarily close with $2ma$ compatible. The alternating product of $2m$ copies of the interval of width $a$ still has fixed clearance between successive loops in each column. Thus its operator norm is at most $C^{2mk}$. Taking $2m$-th roots and appending the missing heat interval gives $C^k$ as in [the general width argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1169). All interior shifts of size at most $d_i/20$ retain clearance on the groups used below. Fixed sites may have shifted by $3L$ instead of one, since (139) is used only at $r\ge C L$ and all collisions among fixed sites give zero.

Group the arguments in $I$ by
$$
           (j-1)^4\le\log\max(1,d_i/L)<j^4,\qquad
           r_j=L e^{(j-1)^4},\qquad m_j=16(j+1)^2 .
$$
For $r_j<C_0 L m_j^{12}$ use only the original translates. Otherwise start interpolation at the dyadic scale immediately above $L$ and stop at $S_j$ as before. Use the given signed sum on the interpolating polynomial instead of the first difference. Its coefficient cost is $(Cm)^{Cm}(L/s)^3$ by Taylor subtraction to degree two, with $m=m_j$. Include the difference between the original sum and the initial interpolant. Like the subsequent differences it annihilates all powers below $m$ and has the same bound at that first scale. Dividing the translation polynomial by $(1-z)^m$ after a shift, as in (138), costs a further $(C m s)^m$. All preliminary displacements fit within $d_i/20$ for the groups being interpolated. Use the geometric mean with weights $4/m_j$. Thus summing the scales at an active site costs at most
$$
 (Cm)^{Cm}\left((L/S_j)^3+
        \sum_{L\le s\le S_j}(L/s)^3(Cm^{10}s/r_j)^4\right)
                       \le (Cm)^{C m}(L/r_j)^3
$$
with the sum over dyadic scales. This last bound also covers inactive sites after increasing $C$. Since $3(j-1)^4-\sigma j^4$ dominates $m_j\log m_j$ for large $j$, this proves (141).

**Summing the layers.** Take the $p$th power of the product with its adjoint. The source repeats with period $L=2q$ and coefficients $v_{j,x}$ in a period. In each spatial column subtract the period sum $s_x$ at the beginning of every period. For the remaining coefficients $v'_{j,x}$ define the packet of translates
$$
      \sum_{j=0}^{L-1}v'_{j,x}
          \left(\tau_j-\sum_{l=0}^2 p_l(j/L)\tau_{lL}\right),
$$
where $p_l$ are the Lagrange polynomials at $0,1,2$ and $\tau_t$ denotes time translation by $t$. This packet annihilates powers through degree two, has coefficient cost $B_x=C\sum_j|w_{j,x}|$, and its repetitions reproduce $v'$ because $\sum_l p_l=1$ and $\sum_j v'_{j,x}=0$. Use only packets fitting in the interval. The missing boundary terms have total absolute cost $O(\sum_x B_x)$ independent of $p$. Treat them and the subtracted sums as ordinary insertions of total weight $A\le p\sum_x|s_x|+O(\sum_x B_x)$.

Expand on ordered arguments as in (138), before imposing the zero convention on their actual translates. For $N$ arguments expose ordinary sites first and the packet anchors in random order. The end distances are present from the start. Jensen's inequality again replaces $\sigma$ by $2\sigma$ for earlier neighbours. On the set of possible anchors $\mathbb Z^3\times L\mathbb Z$, the sum of $(1+|x-y|/L)^{-2\sigma}$ over $x$ is at most $C_\sigma L^3$ uniformly in $y$. Hence each packet sum costs at most
$$
    C\sum_x B_x+C_\sigma \sqrt{N L^3 p}\,\|B\|_2 .
$$
Indeed the end distances alone cost the first term by summation along each column. For the earlier neighbours use Cauchy–Schwarz and bound the squared maximum by the sum of the squares. Summing in reverse order of exposure justifies the product of these bounds. Thus the series costs at most
$$
 \sum_{N\ge0}\frac{(C A+C\|B\|_1+C\sqrt{N L^3 p}\,\|B\|_2)^N}{N!}
          \le C\exp(C A+C\|B\|_1+C L^3p\|B\|_2^2),
$$
by $N!\ge(N/e)^N$ and Cauchy–Schwarz with a geometric weight. Take $2p$-th roots, using $s_x=2\sum_j\operatorname{Re}w_{j,x}$. This gives (140).

**The real source.** Take $M$ sites, weights $|w_x|\le u$ and put
$$
 X(s)=A(sw),\quad T=T(1),\quad B=X'(0),\quad
 Q=\max_{0\le s\le1}\|X(s)\|,\quad
 \eta=uM^{5/6},\quad \delta=u\sqrt M .
$$
Then for $\delta\le1$ and $0\le s\le1$,
$$
 \begin{aligned}
     \|[T^2,X(s)]\|&\le C\delta Q,\\
     \|T^9(X(s)-T-sB)\|&\le C\eta^2 Q .                            \tag{142}
 \end{aligned}
$$
In particular the estimate controls the nonlinear terms after a fixed extra propagation even when $uM$ grows as a power of $M$.

To prove this put $R(s)=X(s)X(-s)-T^2$ and for $j=1,4$ set
$$
       D_j(s)=\left.\partial_h
              \big(X(-s)X(-h)T^{j-1}X(s+h)\big)\right|_{h=0}.
$$
The sums of the coefficients in each column vanish for all complex $s,h$. Thus (140) on discs of radius $1/\delta$ about $|s|\le1$ and $h=0$ and Cauchy's formula give
$$
   \|R(s)\|+\|R'(s)\|+\|D_j(s)\|\le C\delta,\qquad
                           \|D'_j(s)\|\le C\delta^2 .
$$
Use $R(0)=0$ for the first term and omit the trivial case $\delta=0$. Associativity gives $[T^2,X(s)]=X(s)R(-s)-R(s)X(s)$. Differentiating the three factors and multiplying on the left by $X(s)$ gives, at argument $s$,
$$
       T^{j+2}X'=X D_j+(T^2+R)BT^{j-1}X-R T^j X' .                \tag{143}
$$
By (127)–(129), $\|B\|\le C\eta$. Integrate (143) with $j=1$, integrating the last term by parts. This gives $\|T^3(X-T)\|\le C\eta Q$. For $j=4$ subtract the identity at zero and multiply on the left by $T^3$. The first difference uses the bound just obtained on $T^3(X-T)$ and the estimate for $D'_4$. The second uses $BT^3(X-T)$ and $RBT^3 X$. In the last term integrate $R T^4(X-T)'$ by parts. Each integral costs at most $C\eta^2 Q$, proving (142).

For real weights let $s$ attain $Q>1$, and take unit vectors $v_l$ with $(X(s)-\lambda)v_l\to0$ for $\lambda=Q$ or $-Q$ in the spectrum. Then
$$
             \frac{Q-1}{Q}\limsup_l\|T^6 v_l\|^2
                                    \le C\eta^2 .                  \tag{144}
$$
Indeed for $uM\le1$ this follows from (135), enlarging the constant for bounded $M$. Otherwise $\delta\le\eta^2$. Commute $T^6$ past $X(s)$ at cost $C\delta Q$ and test on $T^6v_l$. The remainder after the linear term costs $C\eta^2 Q$ since $T^6(X-T-sB)T^6$ has this bound by (142) and the three-lines theorem applied to $T^{9z}(X-T-sB)T^{9(1-z)}$, using self-adjointness at the other boundary and adding the extra heat factors. On $y=T^6v_l$, (127) bounds the linear term by $C\eta\langle y,(1-T)y\rangle^{1/2}$, absorbed at cost $C\eta^2$. This proves (144) for both signs.

Consequently if $\eta\to0$ and $(Q-1)/(Q\eta^2)\to\infty$, the squared norm at energies at most $E$ on such vectors is at most $C e^{12E} Q\eta^2/(Q-1)$ in the upper limit in $l$. This forces the excess into energies tending to infinity. Equation (148) below rules out this excess.

There is a direct comparison of widths. Keep the spatial sites fixed. Let $Q_b$ be the same maximum over $s$ with interval width $b$ and the layer centred, so $Q_1=Q$. For a fixed integer $p$ with $b=L^{-p}\le1/10$, where $L$ is the blocking ratio, choose the physical unit sufficiently large for (140) at width $b$. Then for complex weights and $\eta\le1$,
$$
                  Q_1-1\le C_b u^2 M^{5/3} Q_b .                  \tag{145}
$$
Indeed (140)–(143) apply at width $b$ with $T(b)$ in place of $T$. The spatial array is a subset of the finer array and the time margins are fixed. Interpolating (142) as above, now using adjunction with the conjugate weights, bounds the nonlinear remainder with heat of length $9b/2$ on either side by $C_b\eta^2 Q_b$. The extra heat from width $b$ to width one suffices. The constant and linear terms together cost at most $1+C\eta^2$ by the calculation with $d$ in (135). This proves (145). Thus an excess unbounded relative to $u^2 M^{5/3}$ requires divergence of the norm at the shorter width, even if the excess itself tends to zero.

## Moments in separated spatial cells

We need products of several real-time fields in the same cell. We prove a bound exponential in the number of cells, allowing a fixed number of factors in each. The time smearing is essential within a cell.

Use the spatial loops of (126), separating the sites by a sufficiently large fixed cell side. In a small interval about the middle time take test functions
$$
                  e^{i\lambda t} f(t),\qquad
             \|f^{(l)}\|_\infty\le C^{l+1}(l!)^{1/\beta},
                     \quad 4/5<\beta<1 .
$$
Write $\Phi$ for the real-time field of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). In a cell use an ordered product of at most $r$ such smeared fields, with $r$ fixed. The bound per occupied cell, with $N$ the largest absolute frequency there, is
$$
                  C_r\exp(C_r N^{4/5}).                             \tag{146}
$$
More precisely, the norm of the product over distinct spatial cells between two fixed positive heat factors is bounded by the product of these bounds. We take the heat lengths at least a fixed fraction of the cell side, and allow finitely many loop types, including the empty list. The supports and the cells can be chosen once for any fixed $r$.

For a field $U=\Phi(e^{i\lambda t} f)$ with $\lambda\ge0$, the cost for $(U^*U)^j$ with $2j\le r$ improves to
$$
                         C_r e^{-c_r\lambda^\beta}.                 \tag{147}
$$
The same holds for products of successive pairs with the indicated signs and the same frequency magnitude, allowing different envelopes. Adjoints in these products act on the common domain. The sign is fixed by the convention that the Euclidean position $-it$ gives the real-time translate $e^{itH}b e^{-itH}$.

**A boundary estimate.** We give the analytic details for the fixed reflected integral used below. Suppose $G(z)$ is holomorphic with the real parts in a specified time ordering. If the adjacent gaps are at least $a$ assume $|G|\le C\exp(Ca^{-4})$ locally, for the imaginary displacements in question. For a real vector $d$ pointing strictly into this ordering at a face, write
$$
      I_f(s)=\int G(x+sd-it)e^{i\lambda\cdot t} f(t)\,dt,
               \qquad \Lambda=d\cdot\lambda ,
$$
with compactly supported Gevrey $f$ as above in a fixed number of variables. Here $x$ is in the closure of the ordering and the gaps along the segment are at least $c s$. The integral extends continuously to $s=0$, uniformly locally in $x$ for fixed $\lambda$. Its boundary value is bounded by $C\exp(C|\Lambda|^{4/5})$, and by $C\exp(-c\Lambda^\beta)$ for $\Lambda\ge0$.

Indeed $I'_f=\Lambda I_f-iI_{\partial_d f}$. Approximate the boundary value by
$$
       e^{-s\Lambda}\sum_{j=0}^{m-1}\frac{(is)^j}{j!}
                         I_{\partial_d^j f}(s),\qquad
       m=\lfloor\epsilon s^{-\beta/(1-\beta)}\rfloor .
$$
The sum of the absolute coefficient bounds including the derivatives of $f$, before the factors $C\exp(Cs^{-4}-s\Lambda)$, is bounded by a geometric series for small $\epsilon$. Between jumps differentiation leaves only the last term, costing at most $C s^{-1}\exp(Cs^{-4}-s\Lambda-c m)$. The added term at a jump has the same bound without $s^{-1}$. Since $\beta/(1-\beta)>4$, summing and integrating down to zero gives error at most $C\exp(-c' s^{-\beta/(1-\beta)}+s\max(0,-\Lambda))$ for small $s$. The limit is the original smoothed integral at interior points by the geometric bound on the tail and the vanishing of each fixed positive order. Uniform convergence thus gives continuity to the face. Take $s$ a small constant times $(1+|\Lambda|)^{-1/5}$ for the first bound and times $(1+\Lambda)^{\beta-1}$ for the second.

**Crossings on the fixed cube.** Use the sixteen reflected copies of a cell in [the shortening bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740), with an ordinary period twice the cell side. We explain why their times can be complexified independently up to a fixed imaginary distance when each copy retains its own strict internal ordering. The bound on the resulting integral is $C_r\exp(C_r a^{-4})$ for internal gaps at least $a$.

First order all the times strictly, using a free interval at the seam of the time circle. The same bound holds with $a$ now the smallest gap in this total ordering. Indeed in the [periodic transfer argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151) take a compatible width comparable to $a$ about each insertion, leaving free gaps. The imaginary powers on these gaps are contractions. Trace Hölder charges each occupied interval its repeated root on the fixed period, bounded by $\exp(C a^{-4})$ by [the width estimate before taking the root limit](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285). Empty intervals cost one. For the complex extension one can take these occupied intervals fixed in a neighbourhood of the real placements, interpolating the free powers as in [the translation proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3710). Normality and agreement on the dense real placements give the assertion on the fixed continuum cube. There are at most $16r$ factors.

Consider one adjacent crossing of loops in different spatial columns. Initially take all other times real, strictly ordered and away from the crossing by a sufficiently large fixed margin. There is a common holomorphic continuation in the time of the first loop across the second. Indeed tile the fixed period by smaller compatible cubes, choosing their origin to put the moving loop in the window of [the reflected difference bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3730). The two loops lie in distinct transverse cells. All other loops can be placed in the prescribed order inside distant time intervals, avoiding every cell face. Apply mixed reflected Hölder on this tiling. The moving difference of order $n$ with step $h$ costs $C n!(C|h|)^n$ by the same shortening to sixteen copies as in that bound. Each of the remaining cells costs a constant by the disjoint fixed-period bounds. This gives holomorphy by convolution and Taylor expansion as in the cited proof. The radius comes from the moving cell alone. The tiling and these open sets of other times exist by first fixing the smaller width large compared with the loops and then choosing the original cell large. A common translation of any set of spatial sites is harmless.

For clarity, the crossing identity extends to the other placements as follows. Integrate just the imaginary displacement of the first loop against a Gevrey test function in the crossing window, with its complex time written as the second time plus $\pm s-it$. At $s=0$ both boundary values are holomorphic in the second time and in the remaining times with strict intervening real gaps, by the uniform boundary estimate. They agree on the real open set just constructed, hence throughout the connected ordering region by continuation. This works also for small imaginary translations of the test function's time origin, by shifting its real integration variable. Integrate the remaining imaginary variables as well. The resulting functions agree at all simple crossings, and by continuity at multiple ties by successive adjacent interchanges. Thus they join holomorphically by Morera's theorem in each variable. Only crossings of different spatial columns are needed, since the two reflected groups in a single column stay separated in time.

Remove the Gevrey approximate identities by the local subharmonic estimate of (124). In a disc along $z_j\mapsto z_j+jw$ of radius $c_r a$, no internal ordering changes. Off the crossing lines the total-order bound holds with the distance to those lines truncated at $c_r a$ in place of the minimum gap. Applying the estimate on the rescaled disc to $a^4\log^+$ of the modulus gives the stated bound independently of the smoothing. Normality and agreement on the strict orderings finish the continuation.

**From the cube to arbitrary products.** Use for a cell the sixteenth root of its reflected product on this fixed cube, with conjugation, denoted by $\mathcal N$. This is a seminorm by mixed reflected Hölder. The product bound for different cells, with a constant per occupied cell for the pressure cost, follows for the interval operator by the power proof used in (141), and passes to the selected state by compression. Take the time width of these cells within the two available heat margins, adding empty intervals. One may use a smaller compatible width in all directions and a subset of the corresponding spatial grid. Place the loops at a common interior offset by translating the grid.

In the completion for $\mathcal N$ the cell product is holomorphic in its individual complex times on the domain just proved. Here is a justification. Near a real strictly ordered tuple take finite differences in the times. Applying them in the sixteen independent tuples in the reflected integral gives the Cauchy bounds for every derivative after taking sixteenth roots. The difference quotients converge in the seminorm, since the reflected product of any difference of two such quotients tends to zero by the scalar derivative formula in each tuple. The resulting Taylor series agrees with the real product by the same estimate on remainders. The bounded sixteen-linear pairing, conjugate linear in the reflected arguments of odd parity, now identifies its norm by the continued integral. In a reflected argument conjugate the time parameters when conjugating the coefficients, in addition to the geometric reflection. The same Cauchy argument at each continued tuple on smaller polydiscs gives continuation along any compact path, by a finite subdivision. The domain with the internal real orderings and small imaginary parts is convex. Thus the norm at gaps at least $a$ costs at most $C_r\exp(C_r a^{-4})$.

Integrate the resulting vectors in the imaginary times with the stated test functions. In each copy choose strictly increasing $d_j$ spaced by one and centred about zero within the copy. The boundary estimate works in the completed seminorm by the identical proof, since the intervening crossings with other copies have been removed. For (146) use $|\Lambda|\le C_r N$. For (147) the ordered frequencies of each pair are $-\lambda,\lambda$, so $\Lambda=j\lambda$. Equivalently, in a time reflection both the order and the frequency signs reverse, and in a transverse reflection the conjugation of the coefficients and the reversal of the imaginary time cancel. This accounts for the sign in every reflected copy.

Finally these integrated products give the asserted interval matrix elements. Start with strictly increasing real times in the whole layer, tending to zero in the required internal orders. At positive gaps the continued matrix elements agree with the ordered formula by uniqueness. The boundary values on bounded energy end vectors are the common-domain products by [the smeared block estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). Different sites commute on this domain. The mixed bound passes to these limits, and density gives (146)–(147).

## A bound for arbitrary spatial size

For the original scalar layer of (126) we obtain, with $M$ the number of occupied sites and complex $|w_x|\le u$,
$$
                    \|A(w)\|\le \exp(C u^2 M^{5/3}).               \tag{148}
$$
Here and below the physical unit is fixed sufficiently large for the estimates on separated cells. There is no smallness requirement on $uM$. The power of $M$ still matters for the pressure.

Put $\theta=uM^{2/3}$ and $\eta=uM^{5/6}$, so $\eta^2=Mu\theta$. For $uM\le1$ use (135) and for $\theta$ bounded below use the elementary bound $(1+Cu)^M$. It suffices to treat
$$
                     M^{-1/3}\le\theta\le\theta_0
$$
for a small fixed $\theta_0$. The following choices keep the errors per site of order $u\theta$. Choose a real even Gevrey cutoff $\chi$ equal to one near zero, supported so close to zero that all the fields used at distinct sites are spacelike separated, also after small translations. Take the exponent $\beta$ of (146) and put
$$
 g_N(t)=\chi(t)\frac{\sin Nt}{\pi t},\qquad
 N=(C_0\log(1/\theta))^{1/\beta},\qquad D=\theta^{-1/16}.
$$
Thus $g_N$ is the integral of $\chi(t)e^{i\lambda t}$ over $|\lambda|\le N$ with measure $d\lambda/(2\pi)$. In particular $\widehat g_N$ is bounded independently of $N$ by the integrability of $\widehat\chi$. Write $U=\Phi(g_N)$ for the centred field, and $U_D$ for its bounded self-adjoint truncation as in (128), truncating each loop separately. Use $f*U$ to denote the average of real-time translates with kernel $f$. Take another fixed real even Gevrey test function $f$ of integral one and sufficiently small support. Define
$$
            Y=g_N*U_D,\qquad Y_0=f*U_D,\qquad
            Y^\infty=g_N*U .
$$
Norms of $Y,Y_0$ and their first two time derivatives are bounded by $R=C(1+N)^C D\le C'\theta^{-1/10}$. Constants may depend on $C_0$, which is fixed sufficiently large. For every fixed $C$ one has $(1+N)^C\exp(CN^{4/5})=\theta^{-o(1)}$.

**The energy cost of the bounded part.** For every fixed $K$ and real coefficients $|a_x|\le Ku$ on these sites, put $Z=\sum_x a_xY_x$. For each $\epsilon>0$,
$$
             \pm Z\le\epsilon H+C_{\epsilon,K}\eta^2              \tag{149}
$$
as forms. It suffices to check unit vectors $v$ of bounded energy, with $e=\langle v,Hv\rangle$ and constants independent of the energy cutoff. The kernel $g_N-(\int g_N) f$ is the derivative of a compactly supported kernel of polynomially bounded $L^1$ norm in $N$. Hence $Y-(\int g_N)Y_0$ is a time derivative of a bounded local operator of norm and derivative at most $R$, increasing the polynomial if necessary. By (128) the corresponding sum costs
$$
                C_K R u\sqrt M\sqrt e\le C_K\eta\sqrt e
$$
since $R M^{-1/3}\le R\theta$. We treat $Y_0$ by spatial differences.

Two bounds on means at spatial infinity will be used. Write $Z_{i,x}=\int_0^1 Y_{0,x+t e_i}\,dt$ and $C_{i,l,x}=[Z_{i,x},[H,Z_{i,x+l}]]$. For each $v$ as above,
$$
 \limsup_{|x|\to\infty}|\langle v,Y_{0,x}v\rangle|\le C\theta,\qquad
 \limsup_{|x|\to\infty}|\langle v,C_{i,l,x}v\rangle|\le C .          \tag{150}
$$
Indeed for the untruncated fields the limits equal vacuum means by the proof of (133). The first is zero. For the second, the norms on the vacuum of $f*U$ and its time derivative are bounded uniformly in $N$. On each unit energy block use the decay of $\widehat f$, the uniform bound on $\widehat g_N$ and the block bound before (128). These estimates persist under bounded spatial averages.

For the error on the translated vector use the spectral tail estimate of (128) with $m=64$. The squared norms for a single truncation error on $v$ are bounded by $C D^{-2m}$ times the moments of $|U|^{2m+2}$ and $|U^*|^{2m+2}$ on $v$, taken separately for the individual fields. On the common domain these are finite products of smeared fields. The clustering argument of (133) applies to any fixed number of factors by inserting a positive heat interval in every gap before removing them by the same summable block bounds. Their vacuum limits cost at most $\exp(C_m N^{4/5})(1+N)^{C_m}$ by (146), integrating the frequencies. For fixed $v,N$ the block bounds are uniform in all the bounded additional translates, permitting integration against $f$ and its derivatives. Thus the upper limit of the norm error is $O(\theta)$, including for the time derivative. Pairing single factors proves (150). This use of clustering takes the spatial limit separately for each $v$.

Solve $\sum_i(h_i(x-e_i)-h_i(x))=a_x$ as in (132). One has
$$
           \|h\|_2\le C_K\eta,\qquad
           \|h\|_\infty\le C_K uM^{1/3}=C_K\eta M^{-1/2}.
$$
The first estimate is (129). For the second the kernel of the inverse followed by one difference is bounded by $C(1+|x|)^{-2}$. Indeed on frequency annuli of radius $\rho$ about zero the multiplier has derivatives of order $j$ bounded by $C_j\rho^{-1-j}$. Integrating by parts three times gives $C\rho^2(1+\rho|x|)^{-3}$ per dyadic annulus, and the smooth remainder decays faster. Sum over the $M$ nearest sites.

Repeat the six conjugations of (132), with generators $\sum_x h_i(x) Z_{i,x}$ and arbitrary fixed real multiplier in place of $3z_n$. The linear term recovers the weighted mean of $Y_0$ up to $C_K Mu\theta$ by (150) and the discrete gradient argument following (128). The third order error costs at most
$$
          C_K R^3\|h\|_\infty\|h\|_2^2\le C'_K\eta^2
$$
with constants also depending on the fixed multiplier. For the quadratic term only finitely many $l$ occur. The constant part of the mean of $C_{i,l,x}$ costs $C\|h\|_2^2$ by (150). Its gradient norm is at most $C R^2\sqrt e$ by (128), since the operator and its time derivative have norm $O(R^2)$. The weights $b_x=h_i(x)h_i(x+l)$ satisfy $\|b\|_1\le C_K\eta^2$ and $\|b\|_2\le C_K\eta^2 M^{-1/2}$. Splitting the Fourier integral at $M^{-1/3}$ gives $\|b\|_{-1}\le C_K\eta^2 M^{-1/6}$. The remaining cost is therefore
$$
          C_K R^2\sqrt e\,\eta^2 M^{-1/6}
                              \le C'_K\eta\sqrt e ,
$$
since $\eta M^{-1/6}=\theta$. These estimates justify passage from finite truncations of $h$ by square summability. Choosing the conjugation multiplier sufficiently large for the desired coefficient of $e$, then using Young's inequality on $\eta\sqrt e$, proves (149). The boundedness of $\int g_N$ was used here.

For every fixed $a>0$ this implies
$$
                        \|e^Z T(a)\|\le e^{C_{a,K}\eta^2}.          \tag{151}
$$
Differentiate $e^{sZ}T(as)v$ for $0<s\le1$. In its generator $Z-ae^{sZ}He^{-sZ}$ the first commutator with $H$ is skew-adjoint. The higher commutators together cost $C_K M u^2 R^2 e^{C_K uR}\le C'_K\eta^2$ in norm. Indeed a term involving distinct sites vanishes by locality and all commutators after the first are bounded by iteration at that one site. Apply (149) with $\epsilon=a$ and integrate the bound on the squared norm.

**Removing both truncations.** In a single site write the sharp insertion in matrix elements as
$$
 Y+(Y^\infty-Y)+\int_{|\lambda|>N}
          (1+g_N*)\,\Phi(\chi(t)e^{i\lambda t})\,\frac{d\lambda}{2\pi}.
                                                                    \tag{152}
$$
Here $1+g_N*$ means the identity plus convolution in real time. First cut the integral off at $P>N$. The combined kernel is $g_P+g_N*g_P-g_N$, tending to a point mass in distributions. For fixed finitely many distinct sites this recovers the layer between the two heat factors on bounded energy vectors. Indeed the matrix elements are analytic in the individual real times near the whole product of the small supports by (124), and smearing gives the ordered field products by the boundary argument there. Fourier inversion with the smooth cutoff in each variable gives the limit.

Expand the layer using (152), keeping $1+w_xY_x$ intact at sites where neither error is selected. Write $B$ for the product of these bounded factors. For $v=T(1/2)\psi$ with $\psi$ a unit vector,
$$
                    \|B^*Bv\|\le\exp(C\eta^2).
$$
Indeed the factors commute with each other's adjoints by locality. Use $|1+w y|^2\le\exp(2\operatorname{Re}(w)y+|w|^2 y^2)$ for real $y$, then (151) and $M u^2 R^2\le C\eta^2$.

In a fixed term write $P_+$ for the product of fields with positive frequencies and $P_-$ for the product with negative frequencies, expanding the optional convolutions into translates. Write $E$ for the product of the errors $Y^\infty-Y$ at the remaining selected sites. Omit the scalar weights temporarily. For two heat-damped unit vectors $v,v'$ as above the absolute matrix element costs at most
$$
                         \|P_-^*v'\|\,\|P_+ E B v\| .
$$
By (147) the first factor costs a product of $C e^{-c|\lambda|^\beta}$ over its sites. For the second we bound the square first. At a truncation error site, Cauchy–Schwarz in the convolution and the spectral tail inequality give, as positive forms,
$$
       (Y^\infty-Y)^*(Y^\infty-Y)
          \le D^{-2m}\int G\,d\mu,\qquad m=64 ,
$$
where $G$ ranges over real-time translates of $|U|^{2m+2}$ and $|U^*|^{2m+2}$ for the individual loop fields and $\mu$ has mass at most $C(1+N)^C$. The measures include the fixed coefficients. Apply the norm inequality one site at a time on the common domain. Since $m$ is even we can write $G=L^*L$ there with $L=U(U^*U)^{m/2}$ or $U^*(UU^*)^{m/2}$, including the appropriate translate. These products preserve the common domain. So do the bounded convolutions in $B$ and $E$, since a compact Gevrey time convolution of a bounded operator has the block estimate of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304) without the positive growth term in the exponent. Thus factors at different sites may be commuted on this domain by locality and affiliation, using bounded spectral truncations in the pairings. The heat-damped vectors belong to the domain.

Thus after the indicated positive integrations and the factors $D^{-2m}$, the squared norm costs at most
$$
           \left\|P_+^*P_+\prod_x G_x\,v\right\|\,\|B^*Bv\| .
$$
The square of the first norm involves two successive adjoint pairs at every positive frequency site and powers of order $4m+4$ at the other sites. In particular no reordering inside one site is needed. Apply (147) and (146) respectively, taking $r\ge4m+4$. Integrating the frequencies in $U$ costs only an additional polynomial in $N$. Consequently, after taking roots, a truncation error costs at most
$$
                C_m D^{-m}(1+N)^{C_m}e^{C_m N^{4/5}}\le C\theta .
$$
A frequency error of either sign costs at most $C(1+N)^C e^{-c|\lambda|^\beta}$ including the optional convolution, hence at most $C\theta$ after integration for $C_0$ sufficiently large. The product of all unselected factors has already been charged once by $\exp(C\eta^2)$.

Restoring the weights and summing the subsets gives $\exp(C\eta^2)(1+Cu\theta)^M\le\exp(C'\eta^2)$ since $Mu\theta=\eta^2$. This is independent of $P$. Let $P$ tend to infinity at fixed sites and use density. This proves (148).

**Dependence on the massless atom.** Let $c$ be the coefficient in (68a) for $F$ in the selected state. In the range $Mu\ge1$, as $\theta=uM^{2/3}\to0$, uniformly in the placements and coefficients,
$$
            \log\|A(w)\|\le (C c+o(1))u^2 M^{5/3}.                 \tag{153}
$$
Here is the refinement of (149). Replace $f$ by $f_L(t)=L^{-1}f(t/L)$ and also average $Y_0$ over a spatial unit cube as in (132). The replacement concerns only the generator in the energy estimate. For each fixed $L$ the time derivative argument and (128) for spatial steps cost $O_L(Ru\sqrt M\sqrt e)=o_L(\eta\sqrt e)$, where $o_L$ denotes a limit at fixed $L$. The sites within a fixed distance of one another can be divided into finitely many classes as in (128). The local norm and derivative bounds for the generator may now cost $C_L R$.

In (150) the truncation error is $O_L(\theta^{4-o(1)})$, hence $o_L(\theta)$. Retain the actual vacuum double commutator in the quadratic term. The gradient error is $O_L(R^2\theta\,\eta\sqrt e)=o_L(\eta\sqrt e)$, and the third order error is $o_L(\eta^2)$. For each fixed displacement $l$ one may replace $\sum_x h_i(x)h_i(x+l)$ by $\|h_i\|_2^2$ at cost $O_l(u^2 M)=o(\eta^2)$ as in (134). There are only finitely many such displacements for fixed $L$. On the vacuum the multiplier $\widehat g_N$ converges to one and is uniformly bounded, so after convolution with $f_L$ it can be removed in the limit, also with one energy factor. The sum of the vacuum coefficients is therefore the integral in (134) with field $\Phi(f_L)$. It tends to $4\pi^2 c$ as $L\to\infty$, by the same scaling proof with the fixed preliminary smearing omitted. For the high energies use the block growth $\exp(C(1+E)^\alpha)$ against $\exp(-c_f(LE)^\beta)$, $\beta>\alpha$.

Thus for fixed $\epsilon,K$ the last coefficient in (149) can be taken to be $C_{\epsilon,K}c+o(1)$ by first taking $\theta\to0$ and then $L\to\infty$. The higher commutators in (151) cost $o(\eta^2)$ since $R^2 M^{-2/3}\to0$. In (152) increase $C_0$ so that both integrated errors cost $o(\theta)$ per site. This proves (153).

In particular (148) excludes the excess in (144), since $Q-1=O(\eta^2)$ when $\eta\to0$. In a cube of side $n$ the log norm per spatial site is bounded by $C u^2 n^2$. This gives the desired order $u^{4/3}$ through $n=O(u^{-1/3})$. If the massless atom vanishes, (153) makes the bound $o(u^2 n^2)$ for $un^3\ge1$ and $un^2\to0$. Neither estimate controls the supremum in (87) at arbitrarily large $n$.

## The contribution of the spatial mean

There is a comparison in which all errors cost $O(u^{4/3})$ per site, independently of the number of sites. In the definitions preceding (149) choose $N,D$ with $u$ in place of $\theta$, $0<u\le u_0$. Write $X_u=Y_0-\langle\Omega,Y_0\Omega\rangle$. Let $\bar X_u$ be its average under any probability measure on real spacetime translations of length at most $u^{-1/3}$. For $a_x=\operatorname{Re}w_x$,
$$
 \log\|A(w)\|\le C M u^{4/3}
       +\sup_{\|v\|=1}
         \left(\sum_x a_x\langle v,\bar X_{u,x}v\rangle
                           -\tfrac18\langle v,Hv\rangle\right).     \tag{154}
$$
The supremum is on the form domain. The same averaging measure is used at every site. In particular it may be uniform on a cube of side $u^{-1/3}$ centred at zero.

**Local second moments.** For $J=Y_0$ or its real-time derivative, $R=C(1+N)^C D\le C' u^{-1/10}$ and any $M$ sites,
$$
                  \sum_x J_x^2\le C M+C R^2 H                     \tag{155}
$$
as forms. Indeed for any subset of $k$ sites the norm of $\prod_x J_x T(1/2)$ costs at most $C^k$ with constant independent of $u$. Expand each $J$ into its untruncated value and error. For the former, $f*g_N$ and $f'*g_N$ have uniform Gevrey bounds. Their Fourier transforms have decay $C e^{-c|\lambda|^\beta}$ by the bound on $\widehat g_N$, and the supports lie in a fixed interval. For the latter use the positive form comparison after (152) with $f$ or $f'$ in the last convolution. In the squared norm each untruncated site thus costs a bounded two-factor moment by (146), and each error site costs at most $D^{-2m}(1+N)^{C_m}\exp(C_m N^{4/5})$. This proves the product bound, also under common translations since these commute with the heat operator.

Take $R$ large enough that $\|J\|\le R$. By commutativity and $e^s\le1+2s$ on $[0,1]$,
$$
       T(1/2)\exp\left(R^{-2}\sum_x J_x^2\right)T(1/2)
                           \le e^{CM/R^2} I .
$$
Indeed expand the product of the linear upper bounds and use the squared norm estimate. Undo the heat on its range and use operator monotonicity of the logarithm. Explicitly the form comparison with $e^{CM/R^2}e^H$ gives the reversed resolvent comparison at every positive shift by the variational formula. Integrating the resolvent difference for the logarithm gives (155).

**Translating the source.** Write $e=\langle v,Hv\rangle$ for a unit vector. For $J=Y_0$ and any spacetime translation $z$ of length at most $u^{-1/3}$,
$$
 \left|\sum_x a_x\langle v,(J_x(z)-J_x)v\rangle\right|
                  \le \epsilon e+C_\epsilon M u^{4/3}             \tag{156}
$$
for each fixed $\epsilon>0$ and sufficiently small $u$. First take $v$ of bounded energy. For a time derivative repeat the proof of (128) with generator $J_x$ and $K=H$. For a spatial step of length at most one use the line integral of $J$ over that step and the corresponding pair $H\pm P_i$, taking the direction of the step as axis. In either case the generators $V_x$ and $[K,V_x]$ have sums of squared norms on $v$ at most $C(M+R^2 e)$ by (155), including both endpoints of a spatial step. Thus for $|t_x|\le b$ with $bR\le1$ the whole remainder in the first variation costs at most $C b^2(M+R^2 e)$. Indeed
$$
 \|[K,V_x]e^{ir V_x}v\|\le
      \|[K,V_x]v\|+C R |r|\|V_xv\|
$$
and one sums by Cauchy–Schwarz over each of the fixed number of separated classes. The bounds hold at every common translate. Integrate in time and telescope the spatial steps, with total length and number of steps bounded by $C u^{-1/3}$. In each first variation take $t_x=B u^{-1/3}a_x$. After division and summation the cost is
$$
                    C e/B+C B u^{4/3}(M+R^2 e).
$$
Choose $B$ sufficiently large and then $u$ sufficiently small. This proves (156), extending by density.

The primitive of $g_N-(\int g_N)f$ used in (149) replaces $Y$ by $(\int g_N)Y_0$ at cost $\epsilon e+C_\epsilon M u^2 R^2$. Also $|\int g_N-1|\le C e^{-cN^\beta}$ by Fourier inversion, and the vacuum mean of $Y_0$ is $O(u^{4-o(1)})$ by (150) with the new cutoffs. Hence in the expectation of $2\sum_x a_x Y_x$ we may use $2\sum_x a_x\bar X_{u,x}$ at total cost $e/4+C M u^{4/3}$, by (156) and a sufficiently large $C_0$.

Apply the differentiation argument of (151) with $a=1/2$ to the exponential of $2\sum_x a_xY_x$. Its log norm after the heat factor is bounded by twice the supremum in (154) plus $C M u^{4/3}$, since the higher commutators cost $C M u^2 R^2$. The same holds for $\|B^* B T(1/2)\|$ in (152) with an additional $C k u R$ if $k$ sites have been omitted, by putting their linear terms back at this cost. The square root in the estimate of $\|P_+ E B v\|$ divides the log bound by two. The factor $e^{C uR}$ per omitted site is bounded, and each integrated error costs $O(u)$ before its weight. Summing as in (152) proves (154).

Thus a pressure growing faster than $u^{4/3}$ would require states with a scalar mean surviving the spacetime average in (154). More precisely if the log norm divided by $M u^{4/3}$ tends to infinity, one can choose unit vectors with
$$
 m=\frac1{Mu}\sum_x a_x\langle v,\bar X_{u,x}v\rangle,\qquad
             m/u^{1/3}\longrightarrow\infty,\qquad
             \langle v,Hv\rangle/M\le 8um=o(m^4).
$$
The observable in this conclusion can be taken to be the centred truncation of a single fixed smeared field. In fact (154) holds with $X_u$ replaced by the centred self-adjoint part of the polar truncation at $D=u^{-1/16}$ of $\Phi(f)$, again treating each loop separately. Denote the uncentred replacement by $V_D$. Then
$$
            \sum_x (Y_{0,x}-V_{D,x})^2\le C M u^2+C R^2 H .        \tag{157}
$$
To see this, the untruncated difference has kernel $f*g_N-f$. Its Fourier transform is bounded by $C\exp(-cN^\beta-c|\lambda|^\beta)$, using $|1-\widehat g_N(\lambda)|\le C\exp(-cN^\beta)$ for $|\lambda|\le N/2$ and the decay of $\widehat f$ elsewhere. Thus its Gevrey bounds have the extra factor $C\exp(-cN^\beta)$ by Fourier inversion. Both truncation errors cost $O(u^{4-o(1)})$ in the product norm proof of (155). Taking $C_0$ large, each site now costs $Cu$ in that proof, which gives (157). Pairing against $a$ costs at most $C M u^2+C u R\sqrt{Me}\le\epsilon e+C_\epsilon M u^{4/3}$, also after common translations and centring. Include this in the $e/4$ allowance above. This proves the assertion with only the height of the truncation and the translation average varying. The unresolved term is the energy cost of the spatially extended mean.

## Magnetic fluctuations at small energy per site

The small-square estimate (2) has a consequence on the states in (154) even if their total energies diverge. Fix $0<\epsilon<1/2$. For all sufficiently large $q$ there is a bounded self-adjoint local observable
$$
       P_D=\sum_{\alpha=1}^s c_\alpha
                  \min(L_\alpha^*L_\alpha,D),\qquad
       L_\alpha=\overline{\Phi_{C_q+y_\alpha}(f_\alpha)},\qquad
                  \int f_\alpha=0 ,                               \tag{158}
$$
with real coefficients, spatial displacements and compactly supported Gevrey test functions, possibly complex. The cutoff $D$ here is fixed independently of the volume. For $k$ distinct sites on a fixed sufficiently widely spaced compatible spatial grid write $P_{D,x}$ for the translates. For every unit vector $v$ with $e=\langle v,Hv\rangle$,
$$
 \begin{aligned}
   \#\{x\,|\,|\langle v,P_{D,x}v\rangle-1|>\epsilon\}
                               &\le C_{\epsilon,q}e ,\\
   \left\|\mathbf1_{\{|k^{-1}\sum_x P_{D,x}-1|>\epsilon\}}v\right\|^2
                               &\le C_{\epsilon,q}e/k+4e^{-c_{\epsilon,q} k}.
                                                                    \tag{159}
 \end{aligned}
$$
The translates commute. Deleting the negative coefficients in (158) increases the spatial average in the form order. Its compression to the complementary spectral subspace of (159) is therefore at least $1-\epsilon$ there. This measures a response to time variation of the magnetic loops. It does not identify a topological charge.

**Passage to real times.** Use a compatible cell of side $b$ large enough for (146)–(147) for the square, with all positions of the [test $G_2$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L999) in its interior window. Let $\mathcal R$ denote the large-period upper reflected root in this cell, with the pressure cost included when shortening. More precisely take the root on the original large period before shortening, then the ordered upper limits as in (88). The mixed interval norm bound costs $\mathcal R$ per occupied cell by the power proof in (141). It extends to the completion in the fixed-cube seminorm of (146), since $\mathcal R\le C_b\mathcal N$ by shortening. In using a spatial grid of step $b$ one can give all sites a common interior offset by translating the grid.

Put $G_2$ in the central cell of its original width $d$, taking $b/d$ a power of the odd blocking ratio. Then
$$
                           \mathcal R(G_2)\le\varepsilon_q=o(1).
$$
Indeed subdivide the repeated array into $d$-cells before taking the upper limits, as in (89), and apply [the reflected product estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061). Empty cells cost one. There is no loss depending on $b/d$. The same holds upon symmetrising in time reflection with conjugation.

We show that the complement of this symmetrised test can be approximated in $\mathcal N$ by a finite real combination $P$ of the forms $L_\alpha^* L_\alpha$ on the common domain as in (158). At each fixed spatial position of the square write $V(z_1,z_2)$ for the two-loop vector in the cell completion from (146), with $\operatorname{Re}z_1<\operatorname{Re}z_2$. Its boundary pairings at $(-it_1,-it_2)$ smeared against $\overline f(t_1)g(t_2)$ give the product $\Phi(f)^*\Phi(g)$. The real-time test functions may be confined to an arbitrarily small interval about zero. The ordered Euclidean region extends to all times of $G_2$ by taking $b$ large.

Suppose a continuous complex functional annihilates these boundary products whenever both integrals of the test functions vanish. Applied to $\partial_1\partial_2 V$, its boundary value vanishes against all tensor products of Gevrey test functions by integration by parts. Derivatives satisfy the same type of exponential gap bound by Cauchy's estimate. Convolve in both imaginary variables with small Gevrey approximate identities. For imaginary common centre the resulting scalar function of the time gap is holomorphic on the right half of a disc and continuous up to the imaginary diameter by the boundary estimate of (146). There it vanishes, including at small translates of the kernels. Extension by zero and Morera's theorem give zero throughout. Continue in the centre and remove the convolutions at positive real gaps. The functional thus kills every double difference on a rectangle of ordered times by integration of the mixed derivative. This applies to each summand of $1-G_2$. Hahn–Banach gives approximation in the closed linear span. Time reflection with conjugation is isometric in the cell seminorm and acts by adjunction on these boundary products, so symmetrisation and polarisation give the asserted real combination. Polarisation preserves the zero integral condition. Taking first $q$ and then the approximation sufficiently accurate gives
$$
      \mathcal R(1-P)\le\epsilon/8,\qquad
      \mathcal R((1-P)^2)<\infty .
$$
The square in the second bound is the ordered product of smeared fields. Its finiteness uses (146) for four factors, without any coincident unsmeared Wilson products.

**Energy and concentration.** Put $X=1-P$ and $X_D=1-P_D$. For a subset $I$ and $a=b/2$ in physical units,
$$
 \begin{aligned}
  \left\|\prod_{x\in I}(1+t X_x)T(a)\right\|
      &\le (1+|t|\epsilon/4+C_P t^2)^{|I|/2},\\
  \left\|\prod_{x\in I}(X_{D,x}-X_x)T(a)\right\|
      &\le (C_P/D)^{|I|}.
 \end{aligned}
$$
For the first inequality with real $t$ take the squared norm. At each site expand $1+2tX+t^2 X^2$ and use the mixed bound just proved. For the second, the square of a spectral truncation error for $L^*L$ is bounded by $D^{-2}(L^*L)^4$. Sum over the finite choices by Cauchy–Schwarz and apply (146) with eight factors per site, multiplying the positive form comparisons on distinct sites as in (152). The estimates on heat-damped vectors use the common domain and the bounded extensions of the resulting pairings.

Expand $\prod(1+tX_D)$ in the two displayed products. For each term move the errors to the left heat-damped vector, using locality, and apply the two bounds. Thus
$$
    \left\|T(a)\prod_x(1+tX_{D,x})T(a)\right\|
          \le \exp\big(k(|t|\epsilon/8+C_P t^2+C_P|t|/D)\big).
$$
Choose $D$ large and then $t_0>0$ small. By the scalar logarithm estimate on the joint spectrum, for $t=\pm t_0$ we have
$$
       T(a)\exp\left(t\sum_x X_{D,x}\right)T(a)
                    \le e^{k t_0\epsilon/2} I .                    \tag{160}
$$
Indeed the extra cost in the logarithm per site is $O(t^2\|X_D\|^2)$. The resolvent argument of (155) bounds $t\sum_x X_{D,x}$ by $2aH+k t_0\epsilon/2$. Apply this to each of the two subsets of sites with mean deviation above $\epsilon$ of the same sign. This proves the first line of (159). For the second line restrict first to energies at most $E=k t_0\epsilon/(8a)$. Undo both heat factors in (160) on this subspace. The two exponential bounds give exceptional probability at most $2e^{-k t_0\epsilon/4}$ on the projected vector. The remaining squared norm is at most $e/E$, proving (159).

**Effect on (154).** On a sequence violating the pressure bound, (148) implies $Mu\to\infty$. Choose a congruence class of the source sites with spacing a fixed compatible multiple large enough for (159) and count $k\ge c_q M$ by taking the most numerous class. The exceptional projection in (159) has squared norm on $v$ at most $C_{\epsilon,q}um+4e^{-c'_{\epsilon,q} M}$. In the scalar mean using (157), deleting the exceptional component of $v$ from both sides changes the result by at most
$$
       C_{\epsilon,q}u^{-1/16}
                   \left(\sqrt{um}+e^{-c''_{\epsilon,q} M}\right)=o(m)
$$
since $m/u^{1/3}\to\infty$. This uses the norm of the truncated observable and requires no commutation with the projection. The energy bound is used on the original vector only. Likewise the individual exceptional sites of the first line, summed over the fixed congruence classes, contribute at most $C_{\epsilon,q}u^{-1/16} e/M=o(m)$. Thus the excess mean must persist where the small-square fluctuation estimate holds. What is still missing is an energy cost for changing the scalar mean while retaining these fluctuations.

## Spatial fluctuations of the mean

For $X=X_u$ of (154), let $B$ range over $k$ disjoint cubes of $n^3$ sites in the spatial grid, $n\ge R^2$, with $R$ as in (155). Put $X_B=n^{-3}\sum_{x\in B} X_x$. The operators at distinct sites commute. For face neighbours in a common tiling and a unit vector of energy $e$,
$$
          \sum_{B\sim B'}\|(X_B-X_{B'})v\|^2
                       \le C\left(\frac e n+\frac{k}{n^2}\right).   \tag{161}
$$
The estimate concerns operator fluctuations, including the variance in the state. For cubes of a common tiling, possibly nonadjacent, and $n\le u^{-3}$ there is a second bound for the averages themselves,
$$
              \sum_B\|X_Bv\|^2
                     \le C\left(k^{2/3}\frac e n+\frac{k}{n^2}\right).
                                                                    \tag{162}
$$
The factor $k^{2/3}$ on the energy is the outstanding loss.

**First moments.** Write $m_x=\langle v,X_xv\rangle$. The proof of (156) gives for a unit spatial step and any real finitely supported $b$ with $R\|b\|_\infty\le1$,
$$
          \left|\sum b_x(m_{x+e_i}-m_x)\right|
                              \le Ce+C\sum b_x^2 .                 \tag{163}
$$
Indeed apply (155) on the level sets of $b_x^2$ and integrate. This bounds the weighted sums of the squares of the generator and its commutator on $v$ by $C\sum b_x^2+C R^2\|b\|_\infty^2 e$. The first variation remainder in (156) has this same bound. The constant subtracted in $X$ makes no contribution.

Write $m_B=\langle v,X_Bv\rangle$. For oriented neighbour pairs in one direction telescope the translation from $B$ to $B'$ in $n$ steps. At each step the starting cubes are disjoint. Use (163) with constant coefficient $\epsilon(m_B-m_{B'})/n$ on each of these translated cubes. It is admissible since $|m_B|\le C R$ and $n\ge R^2$. Summing gives
$$
      \epsilon n^2\sum_{B\sim B'}|m_B-m_{B'}|^2
                   \le C n e+C\epsilon^2 n^2\sum_{B\sim B'}|m_B-m_{B'}|^2 .
$$
Fix $\epsilon$ small and absorb.

**Passing to the second moment.** Measure any $l$ of the $k$ averages simultaneously with resolution $1/n$. Explicitly, for these $l$ cubes use
$$
       v_\lambda=\prod_B g(X_B-\lambda_B)v,\qquad
       g(t)=(n^2/(2\pi))^{1/4}\exp(-n^2 t^2/4).
$$
The integral of $\|v_\lambda\|^2$ is one. Against this probability the mean conditional variance of each measured $X_B$ is at most $n^{-2}$. Indeed the conditional mean on $v_\lambda/\|v_\lambda\|$ is the best scalar approximation, and using $\lambda_B$ costs exactly $n^{-2}$ after integration. Every original second moment of a function of the averages is the integral of its conditional second moment by commutation.

We have
$$
            \int \|H^{1/2}v_\lambda\|^2\,d\lambda
                                \le C(e+l/n).                      \tag{164}
$$
By Plancherel in $\lambda$ the left side equals the expected energy after applying $\exp(i\sum_B t_B X_B)$ with independent centred Gaussian $t_B$ of variance $n^2/4$. First use a bounded spectral truncation of $H$ and pass by monotone convergence. For the energy change, $[H,X_x]$ commutes with $X_y$ for $y\ne x$ by the strict spacelike margins. Hence the changes add over sites. The linear terms average to zero. At $x\in B$ the remainder is bounded by
$$
     C b^2(1+R|b|)\big(\|X_xv\|^2+\|[H,X_x]v\|^2\big),
                           \qquad b=t_B/n^3 ,
$$
by the integral estimate in (156), without restricting $b$. The prefactor has mean at most $C n^{-4}$. Apply (155) on the $ln^3$ sites, including the bounded centring constant, to get (164). These calculations hold first on bounded energy vectors and extend by form approximation.

Measure all $k$ averages. Apply the first moment estimate conditionally and integrate using (164). Each neighbour difference has mean conditional variance at most $4/n^2$, proving (161).

For one cube compare its conditional mean with that of its double in a nested tiling. The difference is bounded by $C\sqrt{e/n}$ before conditioning, since its seven siblings can be reached by at most three face steps. Repeat on successive doubles. The limiting upper bound in absolute value is $C u^3$ by the first estimate in (150) with its error $O(u^{4-o(1)})$, including centring. The latter bound extends by density at fixed $u$. Hence $|m_B|\le C(\sqrt{e/n}+u^3)$. Measure just this cube and use (164) to obtain
$$
               \|X_Bv\|^2\le C(e/n+n^{-2}+u^6).
$$

For each of the original cubes $B$ let $B_j$ be its ancestor of side $2^j n$. A parent at level $j+1$ has weight equal to its number of original descendants. The weights sum to $k$ and are bounded by $w_j=\min(k,8^{j+1})$. Apply (161) to all eight children of the parents above a given weight threshold, and integrate in the threshold. Differences between children and their parent are controlled by the internal neighbour differences. Thus
$$
        \sum_B\|(X_{B_j}-X_{B_{j+1}})v\|^2
          \le C\left(\frac{w_j e}{2^j n}+\frac{k}{(2^j n)^2}\right).
$$
In the Hilbert direct sum over $B$ telescope from level zero to infinity. The last single-cube bound leaves at most $C\sqrt k\,u^3$ in the limit. Since $\sum_{j\ge0}\sqrt{w_j/2^j}\le C k^{1/3}$, summing the square roots proves (162).

In the regime of (154) take $n$ comparable to $u^{-1/3}$. For $kn^3\asymp M$, $e/M\le8um$ and $m/u^{1/3}\to\infty$, the mean square per cube on the left of (161) is at most $C(u^{1/3}m+u^{2/3})=o(m^2)$. Thus spatial variation between neighbours is negligible at the scale of the putative mean. The estimate for the common part still incurs the factor $k^{2/3}$ in (162).

**Simultaneous scalar and magnetic measurements.** In a double cone $O$ define the energy extractable from a unit vector $v$ by local operations as
$$
       W(v,O)=\sup\left(\langle v,Hv\rangle-
                       \sum_i\|H^{1/2}L_i v\|^2\right).
$$
Take finite families in the local algebra with bounded commutators with $H$ and $\sum_i L_i^*L_i=1$. For strictly spacelike separated cones the sum of the $W$ is at most $\langle v,Hv\rangle$. Indeed the product families are admissible and their energy changes add by the Leibniz rule, since in distinct cones each $L_i$ commutes also with the time derivatives in the other family. The identity follows first on the generator domain and then on the form domain by approximation. In particular $W$ measures a possible decrease in energy. No local stress tensor is assumed.

Suppose the log norm in (154) divided by $Mu^{4/3}$ tends to infinity as $u\downarrow0$. There are then unit vectors $v$, real numbers $a$, and cubes made up of $\ell^3$ adjacent blocks of side $s$, with $\ell,s\to\infty$, such that
$$
          s|a|\to\infty,\qquad
          \max_K\|(X_K-a)v\|=o(|a|),\qquad
          (\ell s)W(v,O)\to0 .                                    \tag{165}
$$
Here $K$ ranges over the blocks and $O$ is a double cone of radius a fixed multiple of $\ell s$ containing the cube and the observables used there. For any fixed magnetic measurement constructed as in (159), smoothed in time as below, the vector can simultaneously be restricted to the spectral range $[1-\epsilon,1+\epsilon]$ of its average on a fixed compatible subgrid in every block.

Let $n$ be the largest power of two below $u^{-1/3}/4$. In (154) average over the $n^3$ spatial displacements in $\{0,\ldots,n-1\}^3$. Divide the source sites into their $n^3$ residue classes. The blocks anchored in each class are disjoint. Write $b_x=a_x/u$ for the normalised real source coefficients. Take a unit vector of energy $e$ approaching the supremum in (154) within $Mu^{4/3}$. On a class of $k$ sites the measured vectors of (164) preserve the integral of the expectation of $\sum b_x X_{B(x)}$, since this operator commutes with the measurement. The integrated energy costs at most $C(e+k/n)$, and the integral of $n\sum_B\|(X_B-\lambda_B)v_\lambda\|^2$ equals $k/n$.

Consequently we can select a class and a normalised measured vector $v$ with
$$
 m=\frac1k\sum_x b_x\langle v,X_{B(x)}v\rangle,\qquad
 nm\to\infty,\qquad
 e_v+n\sum_B\|(X_B-\lambda_B)v\|^2\le C k m .                        \tag{166}
$$
Indeed subtract from $u n^3\sum b_x X_{B(x)}$ in expectation a sufficiently small fixed multiple of the two costs on the left of (166). Average over the measurement and uniformly over classes. The energy penalty is at most $e/8$ and the additional costs are $O(M/n^4)$, whereas (154) gives a surplus arbitrarily large compared with $M/n^4$. The average of $k/n$ is $M/n^4$. Thus a nonempty class and outcome have surplus arbitrarily large compared with $k/n$. Use $u n^3\asymp1$ to get (166). In particular (162) gives $k\ge c(nm)^{3/2}$ for large $nm$.

For the magnetic observable first use the proof of (159) with tolerance $\epsilon/4$. Average $P_D$ over sufficiently small real-time translations with a smooth compactly supported probability density, calling the result $J$. Estimate (160) holds for $J$ with tolerance $\epsilon/2$. Indeed in the product bound before (160) one can translate the factors separately. The untruncated linear term is continuous in $\mathcal N$ by the boundary estimate of (146) applied to translated Gevrey kernels, and the quadratic and truncation costs stay bounded. Integrate the product bound first and then use the logarithm estimate. The supports still have strict spacelike clearance, and $[H,J]$ is bounded by differentiation of the kernel.

Temporarily for any block side $n$ sufficiently large, let $E_B$ be the exceptional projection at tolerance $\epsilon/2$ on the magnetic sites of a block for this $J$. A fixed subgrid gives at least $c n^3$ sites per block for large $n$. For any finite family $\mathcal B$ of blocks of this tiling,
$$
           \sum_{B\in\mathcal B} E_B
                   \le C H/n^3+C|\mathcal B| e^{-c n^3} I .        \tag{167}
$$
Indeed (160) allows either sign separately at every site by the same product expansion. For a subset of $j$ blocks, bound each exceptional projection by the sum of the two exponentials in the spectral tail estimate, including the factor $\exp(-t_0(\epsilon/2)\,\#\text{sites})$. The operators commute across the blocks. Applying (160) once to the union bounds the product between the two heat factors by $2^j e^{-c n^3 j} I$. Expand $\exp(c' n^3\sum E_B)$ using $E_B^2=E_B$, taking $c'$ sufficiently small, and use the logarithm argument of (155). This proves (167).

**Choice of the region.** Return to the selected blocks $B$ of (166), of side $n$. Put $a_B=\langle v,X_Bv\rangle$. For $p=2^j$ with $s=n/p\ge n^{31/50}$ subdivide each $B$ into $p^3$ cubes $K$ of side $s$ and set
$$
      V_{B,j}=p^{-3}\sum_{K\subset B}\|(X_K-a_B)v\|^2,\qquad
      D_{B,j}=p^{-3}\sum_{K\subset B}\|E_Kv\|^2 .
$$
Uniformly over these subdivisions,
$$
      \sum_B V_{B,j}\le C k(m/n+p^2/n^2),\qquad
      \sum_B D_{B,j}\le C k m/n^3 .                                \tag{168}
$$
For the first, telescope down the subdivisions in the Hilbert direct sum with weights $p^{-3}$. The initial squared error is at most $Ckm/n$ by (166). At a level with $b$ children along an edge of the original cube, (161) bounds the squared cost of the step by $C(e_v/(n b^2)+kb^2/n^2)$, since deviations from a parent are bounded by the face differences within it. Sum square roots geometrically, using $n^{31/50}\ge R^2$ for large $n$. For the second use (167) at side $s$ and divide by $p^3$.

Write $O_B$ for concentric double cones of radius a sufficiently large constant times $n$. They can be partitioned into a fixed number of strictly spacelike separated classes. Thus the sum over $B$ of
$$
   W(v,O_B)+m\sum_j p^{-1/8}
               \left(\frac{V_{B,j}}{m/n+p^2/n^2}
                         +\frac{D_{B,j}}{m/n^3}\right)
$$
is at most $C k m$. Since $\sum_B|a_B|\ge km$, choose $B$ with $|a_B|\ge m/2$ on which this expression is at most $C'|a_B|$. Set $a=a_B$, $A=n|a|$, and take $p$ the largest power of two at most $A^{2/7}$. This subdivision is allowed since $|a|\le C R\le C n^{3/10}$, so $s\ge c n^{22/35}$. We obtain
$$
 \frac{V_{B,j}}{a^2}\le C A^{1/28}
             \left(A^{-1}+\frac{A^{-3/7}}{nm}\right),\qquad
 \frac{R^2 D_{B,j}}{m^2}
       \le C\frac{n^{-7/5} A^{29/28}}{(nm)^2}.
$$

Take $\ell=\lfloor(nm)^{1/100}\rfloor$. Partition as much of $B$ as possible into disjoint cubes of $\ell^3$ children. At least $c(p/\ell)^3$ fit. The last two bounds still tend to zero after multiplication by $\ell^3$, since $nm\to\infty$, $nm\le2A$ and $A\le C n^{13/10}$. The double cones of radius $C\ell s$ about these cubes fit in $O_B$ and again admit a fixed number of separated classes. Their total extractable energy is therefore at most $C W(v,O_B)\le C'|a|$ by the product argument. By averaging choose one cube with
$$
 \sum_K\|(X_K-a)v\|^2=o(a^2),\qquad
 R^2\sum_K\|E_Kv\|^2=o(m^2),\qquad
 W(v,O)\le C |a|(\ell/p)^3 .
$$
In particular $\ell s W(v,O)\le C\ell^4 A/p^4=o(1)$ and $s|a|=A/p\to\infty$.

Let $J_K$ be the average of $J$ over the magnetic sites in $K$. Choose a smooth function $\phi$ equal to zero on $[1-\epsilon/2,1+\epsilon/2]$, equal to $\pi/2$ outside $[1-\epsilon,1+\epsilon]$, and valued in $[0,\pi/2]$. Put $P=\prod_K\cos\phi(J_K)$. Since $(1-P)^2\le\sum_K E_K$, replacing $v$ by $v'=Pv/\|Pv\|$ changes each scalar norm error and the global signed mean by $o(m)$.

For the energy, $\|[J_K,[H,J_K]]\|\le C s^{-3}$ since cross terms at distinct magnetic sites vanish. Functional calculus gives the same estimate for $C=\cos\phi(J_K)$ and $S=\sin\phi(J_K)$. Indeed subtract the constant at infinity from each function, use Fourier inversion and integrate the commutator twice, at cost the square of the absolute first Fourier moment. The identity
$$
          C H C+S H S=H+\tfrac12[C,[H,C]]+\tfrac12[S,[H,S]]
$$
bounds the energy increase summed over the two outcomes by $O(s^{-3})$ on unit vectors. Perform these operations successively, stopping at the first $S$. The branch with all $C$ has operator $P$. The total increase is at most $C'\ell^3/s^3$. Appending any admissible family in $O$ on the branch $P$ gives
$$
         \|Pv\|^2 W(v',O)\le W(v,O)+ C'\ell^3/s^3 .
$$
Since $\ell^4/s^2\to0$ this proves (165) with the magnetic restrictions. Positivity of energy on the other branches also preserves the global bound $O(km)$ of (166).

## Spacetime translations of the measured scalar

There is a real-time estimate valid in any state of finite energy. For the $k$ cubes in (161) put $U_B=\exp(i\lambda X_B)$ and $U_B(t)=e^{itH}U_B e^{-itH}$. For $|\lambda|R\le n^3$,
$$
  \sum_B\|(U_B(t)-U_B)v\|^2
       \le C|t|\left((1+|t|/n)^3 e+k\lambda^2/n^3\right).          \tag{169}
$$
In particular for the measured vector of (166), with $n$ as there, $|t|\le n$ and $|\lambda|\le1/m$, the left side divided by $k$ is $O((nm)^{-1})$. The estimate includes the order of the two measurements.

Here is the argument. For unitaries $A,B$ localised in $O$ with bounded time derivatives, put $d(A)=\langle v,A^*[H,A]v\rangle$. For either sign the two operators
$$
               (A\pm i B)/2,\qquad (1\mp iA^*B)/2
$$
have adjoint squares summing to one. The corresponding change in energy is at least $-W(v,O)$. On expanding, the mixed terms before division by four are
$\pm i\langle v,([H,A]^*B-B^*[H,A])v\rangle$.
Indeed the terms containing $[H,B]$ cancel by the product rule. Thus
$$
 2|\operatorname{Im}\langle v,[H,A]^* Bv\rangle|
           \le 4W(v,O)+d(A)+d(B)+d(A^*B).                        \tag{170}
$$
With $A=U_B(t)$ and the second unitary $U_B$, the left side is the absolute derivative of the squared norm in (169).

Partition the cubes into $O((1+|t|/n)^3)$ classes with strictly spacelike separated double cones containing their time translates along the entire segment. Within one class each of the three sums of energy changes equals the change for the product of the corresponding unitaries. For a product $V$ over $j$ cubes of $U_B$ or of their common time translates, the integral remainder estimate of (164), now at $b=\lambda/n^3$, gives
$$
          d(V)+d(V^*)\le C b^2(jn^3+R^2 e).
$$
Since $d(V^*)\ge-e$, the final energy is at most $C(e+j\lambda^2/n^3)$. Apply this twice for the third product in (170), keeping the order. The sum of the available energies in each class costs at most $e$. Integration proves (169).

**A bound uniform over local observables.** In the selection of (165) one can arrange, with $r=\ell s$, that for every contraction $A$ supported in the central half of $O$,
$$
   \sup_{|z|\le c r}
       |\langle v,(\alpha_z(A)-A)v\rangle|=o(1),                    \tag{171}
$$
uniformly in $A$, where $\alpha$ denotes spacetime translation. In particular this holds for spectral projections depending on the chosen state and scale.

For a positive generator $G=H$ or $H\pm P_i$, use the same definition $W_G$ with the generator changed. The seven quantities have sum at most $7e$ on any family of strictly spacelike separated cones, since the generators sum to $7H$. Use their sum in both selections in (168). To preserve the bound after the magnetic restriction, smooth the magnetic measurement also in the three spatial directions with a compactly supported smooth probability density of sufficiently small support. We justify this smoothing below. Then $[G,J]$ is bounded and the proof after (168) applies separately for each $G$, yielding $r\sum_G W_G(v,O)=o(1)$.

For self-adjoint $A$ consider a segment of the $G$ translations of length $h>0$ inside $O$. The strong integral $Y=\int_0^h\alpha_t^G(A)\,dt$ has norm at most $h$ and $i[G,Y]=\alpha_h^G(A)-A$ has norm at most two. The first variation with $\exp(i bY)$ at either sign gives
$$
   |\langle v,(\alpha_h^G(A)-A)v\rangle|
                 \le W_G(v,O)/b+2bh,\qquad b>0 .
$$
Optimise $b$. Use also negative segments, splitting a general displacement into a bounded number of such segments of total length $O(|z|)$, and take real and imaginary parts. This proves (171).

The extra spatial smoothing is legitimate because the boundary products used before (160) are continuous in $\mathcal N$ under common small spatial shifts. At positive real time gaps the sixteen-copy calculation has this continuity by [continuity on disjoint placements](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L742). This includes mixed choices of the shift in the different copies. The continuation in (146) is locally uniformly bounded over these choices since the clearance between columns and the smaller cells at crossings can be chosen uniformly. Thus continuity holds on compact subsets of the complex domain by normality and uniqueness. For the smeared boundary values use the uniform remainder in the boundary estimate of (146) and then let the auxiliary real gaps decrease to zero. The sixteenth power of the norm of the difference tends to zero by expansion. This proves the required continuity. Consequently the same argument used for time smoothing preserves (160) with the indicated slack. All spacetime derivatives of the smoothed bounded observable are bounded. If necessary enlarge the fixed cone margins at selection so the cube and all its observables fit in the central half.

Let $E_K$ now denote the spectral projection of $X_K$ on $|X_K-a|\le |a|/2$. By (165) and the single-cube bound in (162),
$$
       \inf_{K,\,|z|\le c r}\langle v,\alpha_z(E_K)v\rangle
                   \longrightarrow1,\qquad
       \sup_K\langle\Omega,E_K\Omega\rangle
                   \le C/(s|a|)^2\longrightarrow0 .                \tag{172}
$$
The first inequality uses (171) after applying Chebyshev's inequality at zero. The second uses $|X_K|\ge |a|/2$ on that range. The joint good magnetic projection also has probability $1-o(1)$ on $v$ at every one of these translations. These statements compare separate probabilities at different times.

In particular a bounded operation localised spacelike to one block cannot connect this vector to the vacuum with appreciable amplitude. If $\|D\|\le1$ and $D$ commutes with $E_K$, then
$$
          |\langle\Omega,Dv\rangle|
                    \le \|E_K\Omega\|+\|(1-E_K)v\|=o(1).
$$
This includes the operators from any fixed finite number of local measurements leaving one block spacelike separated. The distinction in (172) persists even though all the available energies used in (171) vanish on the inverse length scale.

**Probability of the common mean.** The distinction extends to all vectors of energy below a multiple of $a^2r$, where $r=\ell s$. Put $S=\sum_{x\in B} X_x$ for the whole spatial cube of side $r$ in (165) and $E=\mathbf1_{\{|r^{-3}S-a|\le |a|/2\}}$. For a fixed $c_0>0$ sufficiently small,
$$
  \|(1-E)v\|=o(1),\qquad
  \|E Q_{c_0 a^2 r}\|\le e^{-c_0 a^2r^2}.                          \tag{173}
$$
Both assertions persist for the translated projections of (171), using that estimate for the first. The second is unchanged by unitary conjugation. Here $r|a|\to\infty$, even if the energy threshold tends to zero.

For real $t$ with $|t|R\le c_1$ small, the bound needed on the heat interval of length $r$ is
$$
       \|e^{t S}T(r)\|\le
                \exp\big(C t^2 r^4+C |t| r^3 u^3\big).             \tag{174}
$$
Indeed solve the difference equation preceding (151) with right side $t\mathbf1_B$. The solution has norms at most $C|t|r^{5/2}$ in $\ell^2$ and $C|t|r$ in supremum norm. Apply (163) on each axis to the solution divided by $\epsilon r$, with $\epsilon$ fixed small, decreasing $c_1$ as necessary. Summing by parts as after (128), using the $O(u^3)$ bound at infinity after (164), gives
$$
                     t S\le r H/4+C t^2 r^4+C|t|r^3u^3 .
$$
Here $X$ is already centred. To conjugate the heat generator as in (151), it is important to estimate the remainder in expectation. For $0\le b\le1$ the terms in $e^{btS}He^{-btS}-H$ add over the sites by locality. The first term is skew-adjoint. For the higher terms, in the second derivative at each site bound the form of
$e^{bt X_x}[X_x,[X_x,H]]e^{-bt X_x}$
on a unit vector $y$ by $C(\|X_x y\|^2+\|[H,X_x]y\|^2)$. Indeed the exponentials cost a constant, and applying $[H,X_x]$ after either exponential costs at most $\|[H,X_x]y\|+C R |t|\|X_x y\|$. Thus by (155) the real part of the change costs at most $C t^2(r^3+R^2\langle y,Hy\rangle)$. In the derivative of $e^{bt S}T(br)$ the energy term is absorbed for small $c_1$, proving (174).

The first assertion of (173) follows by averaging (165). For the second take $t=\epsilon a/r$ with $\epsilon>0$ small. This is admissible since $|a|\le C R$ and $s\ge R^2$. On the range of $E$ one has $tS\ge\epsilon a^2r^2/2$. Undo the heat in (174) on $Q_{c_0a^2r}$, using $u^3=o(|a|)$, and take $c_0$ sufficiently small. This proves (173). It yields $\langle v,Hv\rangle\ge(c_0-o(1))a^2r$ by spectral projection. A lower bound of order $a^4r^3$ would be larger by the diverging factor $(r|a|)^2$.

**Time between the original Wilson layers.** Let $M=n^3$ sites be arbitrary, with no shape restriction and with $n=M^{1/3}$ possibly nonintegral. At time width $1\le d\le n$ centre the original layer of (148) in the interval. For $|w_x|\le u$ its operator satisfies
$$
     \|T((d-1)/2) A(w) T((d-1)/2)\|
                \le \exp(C u^2 n^5/d).                             \tag{175}
$$
For a single vacuum layer this gives $\exp(Cu^2 n^4)$ by taking $d=n$. The same bound per layer holds in a product for time gaps at least $n$, by composition.

First assume $uM\ge1$. In (148)–(152) use
$\theta=u n^2/d$, so $\theta\ge n^{-2}$. As before only small $\theta$ needs proof. The bounds (155) and (163) apply with this cutoff, $R\le C\theta^{-1/10}$. For any real $|b_x|\le K u$, put $Z=\sum b_x Y_x$ and $Z_0=(\int g_N)\sum b_x Y_{0,x}$. For fixed $K$,
$$
        \log\|e^{Z_0}T(d/4)\|\le C_K u^2 n^5/d .                    \tag{176}
$$
Use (174) with the following changes. Solve for the differences with weights $b_x\int g_N$ divided by $\epsilon d$ in (163). The supremum bound times $R$ costs $C_{K,\epsilon}u n R/d=C_{K,\epsilon}\theta R/n$. Thus the first variation gives a form bound $dH/16+C_K u^2 n^5/d+C_K u M\theta$ upon choosing $\epsilon$ small, including the constant at infinity in (150). The real part of the heat conjugation remainder costs $C_K d u^2(M+R^2 e)$ by (155) exactly as in (174). This proves (176) since $d\le n$.

The difference between the two smearings can be charged on a fixed interval. For $0\le p\le1$ differentiate
$$
           e^{Z_0+p(Z-Z_0)}T(p/4)e^{-Z_0}.
$$
In the generator the logarithmic derivative of the first factor equals $Z-Z_0$ up to norm $C_K M u^2 R^2$. Indeed integrate the conjugates of $Z-Z_0$ by fractions of the exponent. Commutators between distinct sites vanish and conjugation at a single site costs at most $\exp(C_K uR)$. The heat contribution has real part at most $-H/4+C_K M u^2 R^2$ by the argument of (151). Finally $Z-Z_0$ is bounded in form by $H/4+C_K M u^2 R^2$ by the primitive estimate in (149). Thus
$$
              \log\|e^Z T(1/4)e^{-Z_0}\|\le C_K M u^2 R^2 .
$$
This fits the bound in (176) since $R^2\le C n^{2/5}$ and $n^2/d\ge n$. Composing and inserting the remaining heat gives the same estimate for $e^Z T(d/2)$. Use it on the bounded factors in (152). The error sites still have at least the original heat margins and cost $C u\theta$ each. This proves (175) for $uM\ge1$.

For $uM<1$ write the operator as $F(t)$ with weights $t b_x$, where $|b_x|\le M^{-1}$ and $t=u M$. On the unit circle the result just proved gives $\|F\|\le e^{C/(n d)}$. Between unit vectors $v,w$ put $\delta=1-|\langle v,T(d)w\rangle|$. Both damped energy norms $\|H^{1/2}T(d/2-1/8)y\|$ for $y=v,w$ cost at most $C\sqrt{\delta/d}$, since $1-\|T(d/2)y\|^2\le2\delta$. By (127) at margin $1/4$, polarisation and (129),
$$
             |\langle v,F'(0)w\rangle|\le C\sqrt{\delta/(n d)} .
$$
Rotate the scalar matrix element to have nonnegative constant term. Each positive-order coefficient costs at most $C(\delta+1/(n d))$ by taking Fourier coefficients of its real part subtracted from $e^{C/(n d)}$. Hence for small $t$ its modulus is bounded by
$$
  1-\delta+C t\sqrt{\delta/(n d)}
            +C t^2(\delta+1/(n d))\le 1+C' t^2/(n d).
$$
For $t$ bounded away from zero use the circle bound. This proves (175).

**Signed spatial sources.** For the original width-one layer and $0<u\le u_0$ the positions and signs can be retained in the bound. Write $a_x=\operatorname{Re}w_x$. In the notation of (127),
$$
           \log\|A(w)\|\le C\|a\|_{-1}^2+C M u^{8/5}.               \tag{177}
$$
In particular if the real coefficients sum to zero in each cube of side $l$ of a tiling, the first term is at most $C M u^2 l^2$. Indeed subtract the cube means from a finitely supported function paired with $a$ and apply the discrete Poincaré inequality in each cube. The dual norm for the gradient is (127) by Fourier transformation. Thus even with arbitrary spatial volume these sources cost at most $C M u^{4/3}$ when $l\le u^{-1/3}$.

To prove (177) keep the cutoff of (154) and omit the spacetime averaging. Before using Young's inequality with the target error $M u^{4/3}$, that proof gives
$$
 \log\|A(w)\|\le C M u^2 R^2
       +\sup_v\left(\sum_x a_x\langle v,X_xv\rangle
                          -\tfrac18\langle v,Hv\rangle\right).
$$
Indeed the primitive and higher commutators cost $C M u^2 R^2$, the integrated errors $C M u^2$, and the correction to the integral of the kernel and the centring cost at most this last amount. The omitted sites are restored as in (154).

Let $h$ be the solution preceding (132), so $\|h\|_2=\|a\|_{-1}$ and $\|\nabla h\|_2=\|a\|_2$. Clip each real component of $h$ to $[-\rho/R,\rho/R]$, writing $h'$ for the result, with $\rho$ a sufficiently small absolute constant. In pairing with $\langle v,X_xv\rangle$ the part from the divergence of $h'$ costs at most $e/8+C\|h\|_2^2$. Apply (163) to $h'_i/\rho$ and multiply by $\rho$, using square summability of the gradient of the mean for passage to the limit. The residual divergence is supported on at most $C R^2\|h\|_2^2$ sites. Its norm in $\ell^2$ is at most $C\|\nabla h\|_2$ since the residual of clipping is Lipschitz with constant one. Its pairing therefore costs at most
$$
       C R^2\|h\|_2\|a\|_2
            \le C\|h\|_2^2+C R^4\|a\|_2^2 .
$$
Both divergences are now finitely supported, and pairing the first with the constant at infinity costs at most $C u^3\|a\|_1$ since the residual has sum zero. This proves (177) by $R\le C u^{-1/10}$.

## Arbitrary finite sets in four dimensions

Let the loops in $F$ be parallel to a common coordinate plane, say the $23$-plane, with their centres in that plane. Use the original centred insertion at the centres of sufficiently large fixed cells. For $V$ occupied cells with complex $|w_x|\le u$ let $Z(w)$ denote the vacuum product of (137). Then
$$
                    |Z(w)|\le\exp(C u^2 V^{3/2}).                   \tag{178}
$$
In addition if the real coefficients have zero sum in each cube of side $l$ in a four-dimensional tiling,
$$
             \log |Z(w)|\le C V (u^2 l^2+u^{8/5}).                 \tag{179}
$$
For $l\le u^{-1/3}$ this gives the pressure bound of order $u^{4/3}$ per occupied cell, even when the individual column sums do not vanish.

For a real function $b$ on the cells write $I_j(b)$ for the sum over layers normal to coordinate $j$ of the squared norms in (127) of its restrictions to the layers. A weighted form of (177) charges $C u^{3/5}\sum |w_x|$ in place of $C M u^{8/5}$. Indeed keep $\sum|w_x|^2$ in place of $M u^2$ in the primitive estimate and commutators. In the product comparison the errors cost $C u\sum |w_x|$ and the omission of a site still costs at most $C uR$ in the exponent per error. The residual of clipping costs $C R^4\sum |w_x|^2$ as before. Thus the weighted bound follows from $|w_x|\le u$, also for $u$ bounded away from zero by the elementary product estimate.

For any finite real decomposition $\operatorname{Re}w=b_0+b_1$ with $\|b_j\|_\infty\le 2u$ and $\|b_j\|_1\le 2uV$, one has
$$
           \log|Z(w)|\le C(I_0(b_0)+I_1(b_1)+V u^{8/5}).             \tag{180}
$$
Indeed apply the three-lines theorem to $Z((1-z)b_0+(1+z)b_1+i\operatorname{Im}w)$ on $|\operatorname{Re}z|\le1$. The extra cells in the union of the supports may be included with zero coefficient at the centre. On the left boundary use direction zero as time. Composition and the weighted bound give a log cost at most $C I_0(b_0)+C V u^{8/5}(1+|\operatorname{Im}z|)^{8/5}$. On the right take direction one as time, which leaves the loops spatial, and use $I_1(b_1)$. Multiply by $\exp(C' V u^{8/5} z^2)$ with sufficiently large $C'$. The function before multiplication is a polynomial. This proves (180).

For (179) let $b_1$ be the difference of the real source from its average along coordinate zero within each cube, and $b_0$ the average. In a layer normal to coordinate one the first function has vanishing sums along the indicated intervals. In a layer normal to zero the second has vanishing sums on the spatial cubes of side $l$. Apply Poincaré in the corresponding intervals and cubes and use the $\ell^2$ contraction of averaging. This gives $I_0(b_0)+I_1(b_1)\le C l^2 V u^2$.

For (178) denote by $M_t$ the number of sites at coordinate zero equal to $t$ and by $N_s$ the number at coordinate one equal to $s$. Assign the real coefficient at $(t,s,y)$ to $b_0$ if $M_t\le N_s$ and to $b_1$ otherwise. In the layer at $t$ the sites assigned to $b_0$ use at most $V/M_t$ distinct values of $s$. For a single one of these values containing $m_s$ assigned sites, the sum from any point of $(1+\mathrm{distance})^{-1}$ over those sites is at most $C\sqrt{m_s}$ by counting in two dimensions. The kernel in (127) is bounded by this inverse-distance kernel up to a constant, by the annulus proof after (150) with multiplier of order $-2$. Cauchy–Schwarz thus bounds each row sum by
$$
        C\sum_s\sqrt{m_s}\le C\sqrt{(V/M_t) M_t}=C\sqrt V .
$$
The same argument applies to $b_1$ interchanging the two directions. Summing gives $I_0(b_0)+I_1(b_1)\le C u^2 V^{3/2}$. The remaining term of (180) is absorbed for $u\ge V^{-3/4}$. For smaller $u$ apply the bound on the circle of radius $V^{-3/4}/u$ to $Z(zw)-1$. It vanishes to second order by centring, so the maximum principle gives $|Z(w)-1|\le C u^2 V^{3/2}$, completing (178).

**The leading term uniformly over the support.** For $|S|=V$, $|b_x|\le1$ on $S$ and zero elsewhere, set
$$
             D_S(b)=\frac{c}{V^{3/2}}\sum_{x\ne y}
                                   \frac{b_x b_y}{|x-y|^2}.
$$
In the fixed selected state, uniformly in $S,b$ as $V\to\infty$ and locally uniformly in $z\in\mathbb C$,
$$
            Z(z V^{-3/4}b)=\exp\left(z^2D_S(b)/2\right)
                                      +o(1)|z|^2 .                 \tag{181}
$$
In particular there is no restriction on the diameter or aspect ratio. The error is absolute. On every fixed disc the modulus of the leading term is bounded below by a positive constant since $|D_S(b)|\le C$ by counting the $V$ nearest sites.

Put $R=V^{1/4}$. At fixed order $k$ the scaled correlation $R^k C_k$ differs from its pairing expression by $o(1)$ uniformly when all distances are at least $\epsilon R$ for fixed $\epsilon>0$. To verify uniformity take any sequence and pass to a subsequence on which all distances divided by $R$ have limits, possibly infinite. Group the points at bounded scaled distance. Within each group use translation and (68a). To factor the groups choose a time direction whose projections separate all pairs by at least a fixed fraction of their distances, as in (66). The first group, of size $j$, has diameter $O(R)$ and a projected gap $d$ to the rest with $d/R\to\infty$. Its reflection vector at a sufficiently large fixed multiple of $R$ from its centre costs $O(R^{-j})$ on the whole rotation orbit by (66) on the doubled list. As in the pair argument of (68a), the part orthogonal to the vacuum after propagation by $d/2$ costs $O(R^{-j}R/d)$ by the small-energy argument of (22). The other vector with margin $R$ costs $O(R^{j-k})$ by (66) again, irrespective of its diameter. Thus projection onto the vacuum changes the scaled moment by $o(1)$. Iterate, noting that every pairing joining different groups tends to zero.

The distinct tuples with a distance below $\epsilon R$ contribute $o_{\epsilon\downarrow0}(1)$ in the upper limit of the normalised sum. Indeed the $3/2$ moment bound of (86) holds on $S^k$ after extending the integrand by zero at collisions. The leaf estimates use only $\sum_{y\in S,\,y\ne x}(R/|x-y|)^j\le C V$ for $1\le j\le3$, and the exceptional fraction is $O_k(\epsilon^4)$. The same integrability holds for the pairing terms with coincidences allowed between different pairs, setting the kernel to zero on its own diagonal. Therefore their sums can be taken independently, giving the Taylor coefficients on the right of (181). Finally (178) bounds the entire left side by $\exp(C|z|^2)$. Cauchy estimates on larger circles sum the coefficient limits uniformly, also after dividing the difference by $z^2$ since both constant and linear terms agree.

Thus a sequence on which $\log|Z(w)|/(Vu^{4/3})$ tends to infinity must have $V u^{4/3}\to\infty$, by (178). At bounded $Vu^{4/3}$ the full normalising factor is controlled by (181), including for sign-changing sources. The large-volume problem still concerns real means persisting over many such regions.

## Local variations of the scalar mean

For a sufficiently small spatial square with a fixed nontrivial character, the magnetic estimate gives a signed bound on the response of the scalar observable itself. Take $F$ to be this centred square. One can choose the fixed time test function $f$ of (154) so that, for $X=X_u$ there and $\delta A=i[H,A]$, both $B=X$ and $B=J=\delta X$ satisfy
$$
 cM-C R^2H\ \le\
           \sum_{x\in S} i[\delta B_x,B_x]
                     \ \le\ C(M+R^2 H),\qquad M=|S| .              \tag{182}
$$
Here $c>0$ is independent of $u$ and the finite set $S$ on the fixed sufficiently separated grid, $u$ is sufficiently small and $R$ is the bound in (155), increased by a constant to cover three time derivatives. In particular $R\le C u^{-1/10}$. All inequalities involving $H$ are form inequalities. The constants can depend on the square. The two lower bounds concern the change of the mean and the change of energy, respectively.

**Velocity of the square.** Put $e=\langle v,Hv\rangle$ for a unit vector and $N=M+R^2e$. For $0\le j\le3$,
$$
             \sum_{x\in S}\|\delta^j X_x v\|^2\le C N .
$$
Indeed in (155) use $f^{(j)}$ in the last convolution. The proof uses only its uniform Gevrey estimate at this fixed order. We claim
$$
                    \sum_{x\in S}\|J_x v\|^2\ge c_1 M-C R^2e.      \tag{183}
$$

Use (158)–(159) at a fixed tolerance less than $1/2$. In choosing (158) we may take its time test functions to be $f*g_\alpha$ with $\int g_\alpha=0$ and one real even Gevrey $f$ of integral one. Indeed first choose the finite combination before truncation with slack in the root bound, and convolve its test functions with a sufficiently narrow Gevrey approximate identity. Continuity in the cell seminorm follows from the boundary estimate of (146), or directly by averaging small translates of the individual test functions in that proof. Fix this $f$ also in $X_u$. Take $p_\alpha$ compactly supported with $-p_\alpha'=g_\alpha$. With $\alpha_t$ denoting real time translation, form
$$
             Z_{\alpha,u}=\int p_\alpha(t)\alpha_t(J_{y_\alpha})\,dt .
$$
The untruncated version has kernel $g_\alpha*f*g_{N_0}$ in the notation of (152), with the frequency cutoff chosen as in (154). Here $y_\alpha$ is the fixed spatial shift of (158) and the constant in $X$ disappears.

Let $V_\alpha$ be the polar truncation of $L_\alpha$ at height $\sqrt D$, with $D$ the fixed cutoff of (158), so that $V_\alpha^*V_\alpha=\min(L_\alpha^*L_\alpha,D)$. For any $\epsilon>0$, taking $D$ sufficiently large and then $u$ sufficiently small,
$$
       \sum_{x\in S}\|(V_{\alpha,x}-Z_{\alpha,u,x})v\|^2
                         \le \epsilon M+C_\epsilon R^2 e .         \tag{184}
$$
This is the estimate of (157) with the two heights chosen separately. In detail, in the product proof of (155) the untruncated difference costs $C\exp(-c N_0^\beta)$ per site with $N_0$ the frequency cutoff, by Fourier inversion as in (157). The two truncation errors cost $C_m D^{-m/2}$ and $O(u^{4-o(1)})$, respectively, by the spectral tail comparison of (152). The former only uses $|L_\alpha|$ for the polar truncation. Thus the product norm can be bounded by $\epsilon'^{\,k}$ for $k$ sites. Apply the logarithm argument of (155) to the positive adjoint squares, with operator norm of each difference bounded by $C_\epsilon R$. This gives (184). The choice of $D$ is possible since (160) holds at every sufficiently large fixed cutoff after decreasing $t_0$.

Applying (159) to $P_D$ and then dropping the negative terms gives $\sum_{x,\alpha}\|V_{\alpha,x}v\|^2\ge c M-C_D e$. Use (184), then Cauchy–Schwarz in the integrals defining $Z_{\alpha,u}$. This bounds the same lower estimate by a fixed positive combination of sums of $\|J_x(z)v\|^2$ at bounded spacetime displacements $z$, up to $O(R^2 e)$.

**First variations.** To remove the displacements, and for later use, consider a self-adjoint local $Y$ of norm and first time derivative norm at most $C R^2$, with the sums of their squared norms on $v$ at most $C R^2 N$. For each fixed bounded displacement,
$$
       \left|\sum_{x\in S}\langle v,(Y_x(z)-Y_x)v\rangle\right|
                  \le \epsilon M+C_\epsilon R^2 e .                \tag{185}
$$
The same bound holds with the time derivative in place of the difference. Repeat (156) with coefficients of magnitude $b=\gamma/R^2$, where $\gamma$ is a small constant. The first variation remainder costs at most $C b^2 R^2 N$. Division by $b$ gives $C\gamma N+C_\gamma R^2 e$. This works for the spatial line integrals since the two endpoints have the same bounds under common translations. Take $Y=J^2$ to prove (183), choosing $\epsilon$ small. The hypotheses also hold for $\{B,\delta B\}/2$ for both choices of $B$, where $\{\cdot,\cdot\}$ denotes the anticommutator. This follows by using the norm bound for the left factor in each product.

**The sign of the double commutator.** Write $\omega$ for expectation on $v$ and $d(L)=\operatorname{Re}\omega(L^*[H,L])$. For $L=B+i t\delta B$, $|t|\le1$,
$$
                   \sum_{x\in S}d(L_x)\ge
                             -\epsilon M-C_\epsilon R^2 e .        \tag{186}
$$
Indeed at each site take the two operators $bL_x$ and $Y_x=(1-b^2 L_x^* L_x)^{1/2}$, with $b=\gamma/R$ small. Their adjoint squares sum to one. The sum of the energy changes is at least $-e$ for sites in one separated class, by the product argument in (165). The contribution $d(Y_x)$ is bounded in absolute value by $\|(Y_x-1)v\|\,\|\delta Y_xv\|$ since $\operatorname{Re}\omega([H,Y_x])=0$. Both norms are bounded by
$$
                   C b^2 R(\|L_x v\|+\|\delta L_x v\|).
$$
For the derivative expand the square root. In a differentiated power of $L_x^*L_x$ use the vector bound on its last factor and operator norms on the rest, then sum using $b\|L_x\|\le1/2$. Summation and division by $b^2$ give (186) by choosing $\gamma$ small.

For self-adjoint $B$ put $V=\delta B$. The exact expansion is
$$
 d(B+i t V)=d(B)-2t\|Vv\|^2
                  +t\,\omega(\delta\{B,V\}/2)+t^2 d(V),\qquad
          d(B)=\tfrac12\omega(i[V,B]) .                            \tag{187}
$$
For $B=X$, (183) bounds the second term in the sum from above for $t>0$, and the derivative term is controlled by (185). The last term costs at most $C t^2 N$ by Cauchy–Schwarz. Choose $t$ small and fixed and then the errors in (185)–(186) sufficiently small. This proves the lower bound of (182) for $X$. It also gives $\sum_x\|\delta J_x v\|^2\ge c M-C R^2 e$, since by (185)
$$
     \sum_x\|J_xv\|^2
       \le \left(\sum_x\|X_x v\|^2\sum_x\|\delta J_x v\|^2\right)^{1/2}
                          +\epsilon M+C_\epsilon R^2 e
$$
by differentiating $\{X,J\}/2$. Use Young's inequality and (183). Now repeat (187) for $B=J$ with this lower bound. Both upper bounds in (182) follow from Cauchy–Schwarz.

**Eliminating the first two time derivatives.** For real $|a_x|\le u$ define
$$
   P(a)=\sup_v\left(\sum_{x\in S}a_x\langle v,X_xv\rangle
                                          -\langle v,Hv\rangle/8\right).
$$
Use unit vectors in the form domain. Let $P_0(a)$ be the same supremum restricted to vectors on which
$$
        \langle v,J_xv\rangle=\langle v,\delta J_x v\rangle=0       \tag{188}
$$
at all but at most $C_0 R^2\langle v,Hv\rangle$ sites, for a sufficiently large fixed $C_0$. Then
$$
                0\le P(a)-P_0(a)\le C\sum_x a_x^2 .               \tag{189}
$$
For $|a_x|=u$ at all sites the difference is at least $c M u^2$. Thus for these sources the gain per site from the two variations is of order $u^2$.

For the proof set $B_1=X$, $B_2=J$. At a single site with the translation suppressed write
$$
       C_{ij}=\omega(i[\delta B_i,B_j]),\qquad
       F_i(t)=\langle v_t,\delta B_i v_t\rangle,\qquad
       v_t=\exp(-i(t_1B_1+t_2B_2))v .
$$
We use $t\in\mathbb R^2$. We use the following two properties, which hold outside at most $C R^2 e$ sites with constants independent of $u$.
* The norms of $Xv,Jv,(\delta J)v$ are bounded by a fixed constant, and the symmetric part of $C$ is bounded below by $c_* I$ for fixed $c_*>0$.
* For any sufficiently small fixed $\kappa>0$ one has $|F(0)|\le\kappa/R$, increasing the exceptional count constant depending on $\kappa$.

Indeed the norm bounds and diagonal lower bounds follow by applying the estimates before (183) and in (182) to the respective exceptional subsets. We have $C_{12}=0$ and $C_{21}=\omega(\delta i[J,X])$. Use (185) for each sign of the latter to make it smaller in magnitude than half the diagonal lower bound outside the stated number of sites. For the second assertion apply the first variation to the subsets where a component has fixed sign and magnitude above $\kappa/(2R)$. Use the generator $B_i$ at each site with coefficient of magnitude $\gamma/R$. On a subset of size $l$ the sum of the remainders costs $C\gamma^2(l/R^2+e)$ by (155)–(156) and the derivative estimates above. Thus $\gamma\kappa l/(2R^2)\le C e+C\gamma^2(l/R^2+e)$. Choose $\gamma$ sufficiently small compared with $\kappa$.

On every site satisfying both properties $F'(0)=-C$ and, for $|t|\le\rho/R$,
$$
     \|F'(t)+C\|\le C'R|t|,\qquad
     \left|\nabla_t\langle v_t,Xv_t\rangle\right|\le C' .
$$
Indeed in the commutator series for the expectation, a term with $j\ge1$ generators is a sum of words of length $j+1$. Use the bounds on the first and last factors on $v$ and operator norms on the intervening factors. The cost before division by $j!$ is at most $(C')^{j+1} R^{j-1}|t|^j$, and differentiation replaces $|t|^j$ by $j|t|^{j-1}$ up to a constant. Choose $\rho$ small enough that the symmetric part of $F'(t)$ is at most $-c_* I/2$. With $\kappa$ small compared with $\rho c_*$ there is $t$ in this ball with $F(t)=0$. Indeed $t\mapsto t+C^{-1}F(t)$ maps the ball into itself and is a contraction after reducing $\rho$.

Along this particular ray the generator is constant. Hence
$$
      \langle v_t,Hv_t\rangle-e
                  =-\int_0^1 t\cdot F(st)\,ds\le -c_* |t|^2/4 .
$$
Solving $F(t)=0$ directly avoids any assumption that $X$ and $J$ commute. Apply these changes simultaneously at the indicated sites. The generators commute with those at every other site and with their time derivatives, so the energy changes add and the equations at the chosen sites hold simultaneously. On each untouched site the expectations defining the exceptional subsets are unchanged. Applying the same counting estimates on the final vector thus bounds their number in terms of its final energy, as required in (188). The change in the scalar mean at each altered site is at most $C'|t|$. Absorb $C'|a_x||t|$ into the energy saving at cost $C a_x^2$ and take suprema. This proves (189).

For the lower bound start with vectors approaching $P_0(a)$. The vacuum is admissible, so their energies are at most $C M u R+o(1)$. The two site restrictions above and (188) therefore hold together on at least $M/2$ sites for small $u$, since $uR^3\to0$. Use $t=(0,\lambda a_x)$ there. The derivative of the scalar mean in the second direction at zero is $C_{11}\ge c_*$. Its change in derivative is at most $C'R|t|$ by the same series estimate. The energy has zero first derivative by (188) and increases by at most $C |t|^2$. Taking $\lambda>0$ sufficiently small gives the claimed gain after passage to the supremum.

For the square, the variational estimate in the proof of (177) now gives
$$
              \log\|A(w)\|\le P_0(\operatorname{Re}w)+C M u^{9/5}.
                                                                    \tag{190}
$$
The variations above cannot account for growth faster than $M u^{4/3}$. Such growth requires a mean persisting on vectors satisfying (188), with $e/M=o(m^4)$ as after (154). The terms of the mean from the exceptional sites cost at most $C R^3 e/M=O(u R^3 m)=o(m)$ there.

## The frequencies seen at small energy per site

We prove that (182) remains coercive on every fixed finite span of time derivatives. The reason is a spectral constraint on the states in the variational problem. We need no stationarity assumption on those states.

Keep the square and time kernel of (182). Let $u\downarrow0$, and allow the sets $S$ and unit vectors $v$ to vary with $R^2 e/M\to0$. For spacetime translates define
$$
      G_u(z,z')=\frac1M\sum_{x\in S}
                         \langle X_x(z)v,X_x(z')v\rangle .
$$
Every sequence has a subsequence converging locally uniformly, with any fixed number of time derivatives, to
$$
    G(z,z')=\int e^{i(E,p)\cdot(z'-z)}\,d\rho(E,p),
        \qquad \rho\ge0,\qquad \operatorname{supp}\rho
                    \subset\{(E,p)\,|\,E\ge|p|\}.                   \tag{191}
$$
There are uniform constants $c>0,C_j<\infty$ such that
$$
     \int E^2\,d\rho\ge c,\qquad
     \int(1+E)^j\,d\rho\le C_j,\qquad
     \int_{E>0}d\rho(E,p)
            \le \frac{C_j\,d^3p}{|p|(1+|p|)^j}.                    \tag{192}
$$
The last measure is the spatial marginal after removing the origin. An atom at the origin is allowed. In contrast, support on a bounded interval of positive energies is impossible.

**Compactness and spectrum condition.** The second moment bounds preceding (183) hold at every fixed derivative order by using the corresponding derivative of $f$. Spatial equicontinuity in the limit follows by applying the proof of (155) to the difference of two small translates of $\delta^j X$. More explicitly, with $h$ a spatial displacement the resulting estimate divided by $M$ is
$$
    M^{-1}\sum_x\|(\delta^j X_x(h)-\delta^j X_x)v\|^2
                      \le o_{h\to0}(1)+o_{u\to0}(1)+C_j R^2 e/M .
$$
Indeed for the untruncated part first replace $f^{(j)}*g_N$ by $f^{(j)}$ as in (157). The two errors, including the truncation, have vanishing cost per site in the product norm. For the squared difference of the fixed fields the cell seminorm tends to zero by the continuity argument of (171), with the two spatial arguments allowed to vary independently inside a cell. The mixed bound and the logarithm argument give the estimate. The same proof permits a common translation by any $z$ since it commutes with $H$. Time equicontinuity follows from the next derivative. Cauchy–Schwarz and diagonal extraction give compactness. The real and imaginary parts of each two-factor product satisfy the bounds in (185), by locality on a fixed enlarged region and the single-factor bounds. Hence the limit is invariant under common translations. Positivity and Bochner's theorem give the finite measure in (191).

For a smooth compactly supported complex test function $g$ use $L_x=\int g(z) X_x(z)\,d^4z$ in (186), with generator $K=H+\theta\cdot\mathbf P$ for $|\theta|\le1$. Indeed $0\le K\le2H$, differentiation falls on the kernel and the estimates on $L_x,[K,L_x]$ follow from integration of the single-factor bounds. The sets of translates can again be partitioned into finitely many separated classes at fixed support. Divide by $M$ and take limits, then let the error in (186) decrease to zero. With $\widehat g(\xi)=\int e^{i\xi\cdot z}g(z)\,d^4z$ one gets
$$
                \int (E+\theta\cdot p)|\widehat g(E,p)|^2\,d\rho
                                  \ge0 .
$$
This extends to Schwartz functions by cutoff, as the multiplier times the squared Fourier transform converges uniformly. Localise in frequency and take a countable dense set of $\theta$ to prove the spectrum condition. Even moments are determined by time derivatives, as is seen by taking squared finite differences first and using Fatou, then dominated convergence. This gives the moment bounds and the lower bound by (183).

**The spatial marginal.** The antisymmetric part $G(0,z)-G(z,0)$ vanishes for $|\mathbf z|>|z_0|+C$ by locality, with fixed $C$ since the support of the time kernels stays bounded. Its time derivative of odd order $l$ at zero time is, up to $i^l$, the Fourier transform in $p$ of
$$
                \int E^l\big(d\rho(E,p)+d\rho(E,-p)\big).
$$
It is bounded by $2C_l$ and supported in a fixed ball. Fourier inversion gives a bounded density. Taking $l=1$ and then arbitrarily large odd $l$, and using $E\ge |p|$, proves (192). If the positive energies were bounded, the transform for $l=1$ would be entire in space and vanish outside the ball, hence vanish identically, contradicting the second moment lower bound.

In particular for any $k$ distinct spatial grid points $y_i$ the limit satisfies
$$
  0\le k^{-2}\sum_{i,j}G((0,y_i),(0,y_j))-\rho(\{0\})
                                    \le C k^{-2/3}.                  \tag{193}
$$
For the integral of $|k^{-1}\sum_i e^{ip\cdot y_i}|^2$, fold the density in (192) onto the momentum cube. It costs $C/|p|$ there. Use the bound one inside $|p|\le k^{-1/3}$ and Plancherel outside. The estimate applies to the limiting correlations. It gives no rate in (191) for sets of points growing with the volume.

**Finite sets of variations.** In fact for every nonzero compactly supported real distribution $g$ in time,
$$
                         \int E|\widehat g(E)|^2\,d\rho>0 .          \tag{194}
$$
If this failed the nonzero energy support would be contained in the discrete zeros of the entire transform. Choose one such energy $\lambda>0$ of positive mass. Divide $\widehat g(E)$ by $(E-\lambda)$ to the multiplicity of that zero. The result is the transform of a compactly supported complex distribution. Indeed for one division modulate to move the zero to zero, take a primitive, which has compact support by the zero integral, and modulate back with the appropriate constant. All negative energies in the support of the reflected measure remain zeros since $g$ is real.

Apply this time filter to the antisymmetric part used in (192), with the sign of the time argument chosen to multiply by the divided transform. It leaves only the contribution at $\lambda$, with nonzero coefficient. At time zero this contribution vanishes outside a bounded spatial ball by locality and compact time support. Yet its spatial spectrum is supported in $|p|\le\lambda$ by (191). Analyticity gives a contradiction. The time derivatives needed for the distribution exist by the moment bounds.

For any fixed linearly independent family $g_1,\ldots,g_b$ of real distributions of this kind put $B_j=\int \alpha_t(X)\,dg_j(t)$, writing the integral for distributional pairing. Use supports in a common small time window preserving spacelike separation on the grid. Then, for real unit vectors $h$ and $B=\sum h_j B_j$, uniformly in $h$,
$$
           \sum_{x\in S} i[\delta B_x,B_x]\ge c_g M-C_g R^2 H ,
                       \qquad c_g>0 .                              \tag{195}
$$
Indeed the operators are bounded local operators since $X$ is smooth in real time. The upper moment estimates, including those for their derivatives, follow from the fixed-order bounds by integrating translates of derivatives against finite measures. To see the lower bound first take sequences with $R^2e/M\to0$, passing also to a limit of the unit vectors. By (191) the divided expectation tends to $2\int E|\sum h_j\widehat g_j(E)|^2\,d\rho$. Its positivity by (194) excludes any sequence along which the lower limit is zero or negative. This gives a uniform positive lower bound whenever $u$ and $R^2e/M$ are sufficiently small. The absolute upper bound $C_g(M+R^2e)$ covers the other energies by increasing the coefficient of $H$.

It follows that (188)–(190) hold with the simultaneous conditions
$$
                   \langle v,\delta B_{j,x}v\rangle=0
                             \quad (1\le j\le b)                   \tag{196}
$$
at all but $C_g R^2 e$ sites, provided the family contains $X$ and $J$. To verify the site count, first remove the sites of excessive vector norms as before. The matrix of commutators thereupon has bounded entries. Apply (195) on the exceptional subsets for a fixed sufficiently fine net of the real unit sphere. This bounds their union by $C_g R^2 e$ and gives a positive symmetric part on the remaining sites by continuity. The force bounds apply to all $b$ components. The same contraction and energy integral work for the exponential of the sum of the $b$ generators, since the word estimates only gain a constant to the power of the order. The lower estimate in (189) still uses the $J$ direction alone.

For example one may include the oriented indicators of the intervals from zero to any fixed finite collection of nonzero times in the window, removing linear dependencies. Then (196) sets the corresponding differences of the scalar mean exactly to zero. The constants need not stay bounded when the family increases. In particular the weight $E$ in (194) removes any atom at the origin.

**A shift bounded away from zero.** There is a consequence for the original vacuum sector. Consider the norm closure $\mathfrak A$ of the translation-smooth local operators on that sector. These include weak integrals of bounded local operators against smooth compactly supported spacetime test functions. If the square of (182) satisfies, along some sequence of nonempty finite supports and $u\downarrow0$,
$$
                    \log |Z(w)|\ge c_* u|\operatorname{supp}w|,
               \qquad |w_x|\le u,\quad c_*>0,                     \tag{197}
$$
then $\mathfrak A$ admits a second translation-invariant state with the forward-cone spectrum condition, distinct on a fixed bounded local observable. The same conclusion holds with $|Z(w)|$ replaced by the norm of a layer restricted to the vacuum sector. This concerns a state on the algebra. Uniqueness of a vacuum vector in the given representation does not settle it.

Indeed the [vacuum sector projection](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1480) reduces the time and space translations and the affiliated fields. It therefore reduces the layer operators by (152), passing first on bounded energy vectors and then by density. Use composition to choose a layer of $M$ sites with log norm at least $c_*uM$ there. The proof of (154) works on this sector since its exponentials use only the bounded local operators and the heat operators. Take no translation average. Thus there are unit vectors with $e/M\le C uR$ and
$$
              M^{-1}\sum_x|\langle v,X_{u,x}v\rangle|\ge c_*/2.
$$
Discard the sites of smaller absolute mean than $c_*/4$, and retain one sign on a set $S$ of size at least $c M/R$. In particular $R^2 e/|S|\to0$.

Take a weak star limit on $\mathfrak A$ of the states
$$
              \omega_u(A)=|S|^{-1}\sum_{x\in S}
                                \langle v,\alpha_x(A)v\rangle .
$$
Spatial translations are denoted here by $\alpha_x$. For every fixed smooth local operator, (185) on its real and imaginary parts gives invariance under every fixed translation in the limit. For $K=H+\theta\cdot\mathbf P$ with $|\theta|\le1$, (186) applied to a smooth local $A$ with this generator gives nonnegativity of the limiting expectation of $A^*[K,A]$. Indeed the proof needs only the norm and the derivative bound of $A$ and a fixed finite separation colouring. The imaginary part vanishes by invariance. Translations act continuously on $\mathfrak A$. In the cyclic representation of the limiting state apply the last inequality to spacetime convolutions of $A$. Fourier localisation as in (191) puts the spectral measure of every such local vector in the forward cone, hence the spectrum by density.

To separate this state from the vacuum, freeze the height in (157) at a large constant $D_0$. For any $\epsilon>0$, choosing $D_0$ sufficiently large and then $u$ sufficiently small gives
$$
    |S|^{-1}\sum_{x\in S}
        \|(Y_{0,x}-V_{D_0,x})v\|^2
                     \le \epsilon + C_\epsilon R^2 e/|S| .
$$
The proof is (157) with one error $C_mD_0^{-m}$ as in (184). It applies also to the vacuum and after each common spacetime translation. Replace $V_{D_0}$ by its convolution with a fixed smooth compactly supported probability density in a small neighbourhood of zero. The mean of $Y_0$ changes by $o(1)$ under this averaging by (185), uniformly on the fixed support. After centring, the resulting bounded local observable thus has limiting mean of absolute value at least $c_*/8$ for small enough $\epsilon$. The same argument with arbitrarily large frozen heights shows in (191) that $\rho(\{0\})\ge(c_*/4)^2$ on the retained sign set. Indeed the limiting first moment is constant under translations and the covariance after subtracting its square is positive definite.

This argument does not treat a mean tending to zero with $m/u^{1/3}\to\infty$. In that range the fixed-observable separation can tend to zero as well.

**Observation on growing regions.** Even a shift tending to zero gives a separation of representations if the log norm on the vacuum sector divided by $Mu^{4/3}$ is unbounded. In particular a positive scalar coefficient $c$ for the square suffices. Apply (136) to the constant source $z/n^3$, first fixing real $z$. The limiting log product is a positive constant times $z^2$. The whole product has $n^4$ sites and $n^4 u^{4/3}=|z|^{4/3}$. Use interval composition on the vacuum sector and take a diagonal sequence as $z\to\infty$.

Use (165) on that sector, translating the region centres to zero. Index the sequence by $j$, write $r_j=\ell_j s_j$ and take $b_j=s_j\sqrt{\ell_j}$. Consider bounded sequences of operators $A_j$ localised in $b_j O$ for a fixed bounded double cone $O$, with translations $\alpha^{(b)}_z(A)_j=\alpha_{b_j z}(A_j)$ continuous in the supremum norm. Take the norm closure of the union over $O$. On this algebra take a common weak star limit along a subnet of the two vector states given by $\Omega$ and $v_j$. Both limits are translation invariant with forward-cone spectrum. For every double cone with interior there is a positive contraction $D$ in it such that in the two cyclic representations
$$
                       \pi_{\Omega}(D)=0,\qquad \pi_v(D)=1 .        \tag{198}
$$

In (171) include also $K_\theta=H+\theta\cdot\mathbf P$ for a countable dense set of unit directions, with positive summable weights on the additional available energies in (168). The sum over disjoint regions is bounded by a constant times the energy since $K_\theta\le2H$, and the cost of the smooth magnetic restriction is uniform in $\theta$. Thus $b_j W_{K_\theta}(v_j,O_j)\to0$ for each such generator on the containing cone of (165). Translation invariance follows from (171). For $A$ smoothed in the rescaled translations with a fixed compactly supported smooth kernel, $\|A_j\|$ and $\|[b_jK_\theta,A_j]\|$ are bounded uniformly. The two-operator argument of (186) with small coefficient $t>0$ gives
$$
 \operatorname{Re}\langle v_j,A_j^*[b_jK_\theta,A_j]v_j\rangle
             \ge -t^{-2} b_j W_{K_\theta}(v_j,O_j)-C_A t^2 .
$$
Indeed the complementary square root costs $O(t^4)$ in the rescaled energy change. Take the limit and then $t\downarrow0$. The vacuum obeys the same bound with zero available energy. Fourier localisation as in (191) gives the spectrum conditions since smoothing is dense by norm continuity.

Use a projection in (172) near the centre. Its support radius divided by $b_j$ tends to zero. Translate it into the prescribed cone and average in the rescaled translations with a smooth probability density supported in a smaller cone there, putting finitely many initial terms equal to zero if necessary. The $L^1$ translation bound on the density gives norm continuity. Its limiting expectations are zero and one by (171)–(172), since $b_j/r_j\to0$.

In either representation a local operator annihilating the cyclic vector vanishes. Indeed it annihilates $U(z)\pi(B)\Omega_{\rm cyc}$ for every local $B$ at all sufficiently distant spacelike translations by locality. The vector matrix elements have positive spectrum along each future timelike line, so the vanishing extends from an open set to the whole space by half-plane continuation along four linearly independent future timelike directions successively. Now use cyclicity. Apply this to $D$ and $1-D$ respectively to obtain (198). The two representations are disjoint already on each local algebra of sequences. This is a statement at growing physical lengths, with no assertion of a second vacuum vector in the original Hilbert space.

## Comparison with the original real pressure

For the centred square of (182), use cells of unit width and take the spatial centres on the fixed grid and write $p(u)$ for the supremum of
$$
             \frac{1}{|\Lambda|}\log |Z(w)|
$$
over finite nonempty sets $\Lambda$ of spacetime cells and real $|w_x|\le u$ there. Use the selected vacuum throughout. Let $\mathcal H_g$ be the closed span of positive-time words of this one square at grid positions, allowing arbitrary positive Euclidean times and the empty word. Define $P_g(a)$ as in (189) before imposing (188), restricting to $\mathcal H_g$. Put
$$
           p_H(u)=\sup_{S,\ |a_x|\le u} |S|^{-1}P_g(a)
$$
for real spatial coefficients on finite nonempty sets, using $X_u$ at that same $u$. Then
$$
       p(u)\le p_H(u)+C u^{9/5},\qquad
       p_H(u)\le\tfrac18 p(8u)+C u^{9/5}.                          \tag{199}
$$
In particular a uniform bound by $C u^{4/3}$ for either pressure gives it for the other. The first inequality also bounds the supremum for complex coefficients of modulus at most $u$, since only their real parts enter the variational expression. This comparison uses no supremum over other vacuum components.

The subspace reduces the heat semigroup and all interval operators of words at these spatial positions by composition and the reflected adjoint identity. Thus it reduces the unit energy blocks of the square and the associated real-time smeared fields. Indeed its projection preserves the common domain and commutes there by the summable block construction, then passes to the closures by graph approximation. It therefore reduces the bounded truncations used in (154) as well. The variational bound before (177) with this restriction and composition over layers give the first inequality. The projection need not commute with arbitrary spatial translations. The estimates on a vector of this subspace used for (154) hold in the original space.

We give the mixed estimate needed for the reverse bound. Let $A_S(t)$ be the layer on a finite spatial set $S$ with one factor $1+tF$ at the centre of each cell, at width one. For real $|t|\le u$,
$$
     \|A_S(t)|_{\mathcal H_g}\|\le e^{|S|p(u)} .                    \tag{200}
$$
The dense words for the interval power formula can be taken with distinct successive times on the original time grid. Indeed choose any spatial positions and strictly order their positive times. In each time gap use the ordered product with fixed small heat margins. A scalar pairing vanishing for all grid times vanishes also for arbitrary positive gaps. In one gap at a time the powers of $T(1)$ span the continuous functions of $T(1)$ by polynomial approximation, so after the first allowed gap one can add any nonnegative time. Analytic continuation in the gap gives the whole positive interval. This also works at the first half-cell offset. Ties between disjoint loops follow by continuity. Expanding $\langle U,(A_S(t)^* A_S(t))^m U\rangle$ for a grid word $U$, the two end words cost only a fixed factor. Indeed write each bare $F$ as the difference of $1\pm uF$ divided by $2u$ for fixed $u>0$. The middle $2m|S|$ factors and the finitely many end factors cost $e^{p(u)}$ apiece. Taking roots proves (200). The square is invariant under all the coordinate reflections, using reversal invariance of its real character.

For a layer with some factors $1+t_x F$, $t_x$ real with $|t_x|\le u$, and arbitrary central cell factors $D_x$ on the remaining sites, one has
$$
  \|A|_{\mathcal H_g}\|
       \le e^{m p(u)}\prod_x \mathcal R(D_x),                       \tag{201}
$$
where $m$ counts the first kind and the product is over the second kind. Initially allow finite sums of words of the same square on the time line of the site, in a small window at the centre. The root $\mathcal R$ of (158) is used only on the error factors.

**Exterior words in the reflection argument.** Fix $0<\gamma<1/16$. In any exterior cell allow one $F$ divided by a constant $K_\gamma$ at time in $(\gamma,2\gamma)$ or $(1-2\gamma,1-\gamma)$ relative to its lower face, or the empty cell. Choose $K_\gamma$ large enough for each such cell to have reflected root at most one. Also require that any one layer of these factors in either window costs at most one in interval norm on the time interval of width $3\gamma$ adjacent to that face. This follows by taking the transverse columns separately as in the real-diameter estimate of (141), using smaller compatible time intervals with fixed positive margins in each column. The constants may depend on $\gamma$ and never enter an interior cost.

For each coordinate cut through cell faces use the closed span of words on one side, with spatial grid positions and arbitrary Euclidean times subject to this support restriction. The interval operators in the corresponding direction preserve this space, as do their adjoints. The products of allowed exterior cells span a dense subspace on the half-space. To see this, fix the spatial positions and any strict ordering of the Euclidean times. For a time cut the word vector is analytic inside the positive ordering region by the ordered formula. For a spatial cut its Gram kernel in two independent tuples of times is analytic near the diagonal by (124). Each time tie across the mirror is between loops with fixed spatial clearance. Analyticity of the vector follows by taking differences in both tuples in the squared norm, exactly as for the cell completion after (146). A pairing vanishing on exterior words thus vanishes on the whole ordering region. Indeed assign each time a different cell layer in the prescribed order, then vary it in its allowed open window. For a spatial cut there is no constraint on these time layers. Disjoint ties again follow by continuity. This step uses the spatial grid held fixed.

Now repeat the array by reflected copies in any subset of the directions, with arbitrary finite exterior words outside the repeated ranges in at least one of those directions. The product bound with the indicated costs per interior cell follows by descending induction on the number of repeated directions, initially with $p(u)$ replaced by $p(u)+C\gamma u$. At each induction step split the original rectangle completely along the new axis. Thus along already repeated axes the original block is one cell wide. In the last case of four repetitions there is just one original interior cell. For an error cell apply mixed reflected Hölder on the large period and the selected-state bound as in (158). For a cell of the first kind the repeated rectangle is homogeneous. Take Euclidean time as the transfer direction. All exterior factors cost at most one in the two end windows of each layer. The interior in between uses a centred layer of width $1-6\gamma$. At width $1/2$ the elementary expansion costs at most $e^{Cu|S|}$ by the fixed-cell mixed bound. Log convexity of the norm in the width between $1/2$ and one follows by inserting equal complex heat intervals on both sides and using the three-lines theorem. Thus (200) gives the claimed cost also at width $1-6\gamma$.

For the induction step take a new direction as time and split at its cell boundaries. The expectation is bounded by the product of the restricted interval norms. For each interval apply the power formula in (93) on its word space using the dense products just proved. This repeats the interval in the new direction with the previous exterior factors still exterior. The end words are exterior in the new direction. Intervals carrying only exterior factors cost at most one by the ordinary mixed bound. The induction hypothesis and the roots in the power formula give the claim. The same proof starting with the power formula in physical time gives the operator norm in (201). Let $\gamma$ decrease to zero at fixed array. Completion extends (201) to the smeared products of (146) by the uniform mixed estimate.

**Positive comparison.** Use the cutoffs of (154). Put $U=\overline{\Phi(g_N)}$ for the centred square, $D=u^{-1/16}$ and let $U_D$ be the self-adjoint part of its polar truncation as in (128). In a cell with $|a|\le u$ use the form
$$
               B=1+8a U+u^2(U^*U)^{17} .                            \tag{202}
$$
On the common domain its linear term is symmetric. More precisely take the real part in quadratic forms on $\operatorname{Dom}|U|^{17}$. The last term is $u^2\||U|^{17}v\|^2$ on a vector $v$. This gives a closed lower bounded form there since the linear term has arbitrarily small relative bound with respect to the last one at fixed $u>0$. Its associated operator is affiliated to the local algebra by invariance under the commutant unitaries. On the common domain it agrees with the displayed polynomial, including as an operator, by the adjoint identities. On the form domain,
$$
   8|a|\left|\operatorname{Re}\langle v,Uv\rangle
                    -\langle v,U_Dv\rangle\right|
       \le 8u D^{-16}\|v\|\||U|^{17}v\|
       \le u^2\||U|^{17}v\|^2+16u^2\|v\|^2 .
$$
Hence $B\ge1+8aU_D-16u^2\ge\tfrac12$ for small $u$. By monotonicity of the logarithm and scalar Taylor expansion,
$$
                         \log B\ge8a U_D-Cu^{15/8}.                \tag{203}
$$

The cell error satisfies
$$
              \mathcal R(B-1-8aF)\le C u^{9/5}.                    \tag{204}
$$
Indeed the one-factor integral defining $\Phi(g_N)$ differs from $F$ in the cell seminorm by at most $C\exp(-cN^\beta)$. For a single insertion the cell vector is holomorphic across the middle time, and multiplying its imaginary-time values by $\chi$ gives a compactly supported Gevrey function in that norm. Integrate its Fourier transform outside $[-N,N]$. For the last term of (202) use (146) in the cell seminorm for $34$ factors, integrating each frequency from $-N$ to $N$. Thus its cost is at most $u^2 C(1+N)^{34}\exp(C N^{4/5})$. These estimates imply (204) by the choice of $N$ in (154).

For each $x\in S$ use (202) with $a=a_x$. The positive operators $B_x$ strongly commute at distinct sites by locality and reduce $\mathcal H_g$. On this subspace (201) and expansion using (204) give
$$
       T(1/2)\left(\prod_x B_x\right)T(1/2)
                    \le \exp\big(M(p(8u)+C u^{9/5})\big) I .
$$
The products on heat-damped vectors agree with the joint spectral products since each field polynomial preserves the common domain and the operators strongly commute. Undo the heat on its range and take logarithms as in (155). By (203),
$$
          8\sum_x a_x U_{D,x}
                 \le H+M(p(8u)+C' u^{9/5}) I .
$$
Take $f$ in (154) nonnegative with integral one. Average the inequality under its time translations, which preserve $\mathcal H_g$ and $H$. Centring costs at most $C M u^{9/5}$ by (150) with the cutoffs of (154). Take the supremum and divide by eight to finish (199). In particular the real pressure on the original cells detects any failure of this static energy estimate, including when the mean tends to zero.

**Sitewise bound.** Define $\pi(t)$ by the supremum of $|S|^{-1}\log\|A_S(t)|_{\mathcal H_g}\|$ for a constant real coefficient $t$. One has
$$
 \log|Z(w)|\le\sum_x\pi(w_x),\qquad
 p(u)=\max(\pi(u),\pi(-u)),\qquad
 \pi(t)=\limsup_{\min_i n_i\to\infty}
          |S|^{-1}\log\|A_S(t)|_{\mathcal H_g}\|,                  \tag{205}
$$
where $w$ is real and on the right $S$ is a filled spatial rectangle of sides $n_i$. In the last step of (201) the layer with coefficient $t_x$ costs $e^{\pi(t_x)}$ per occupied site at width one. In that step we can require every spatial count to exceed any prescribed minimum since the power limit in each direction is unchanged. Thus the charge may use the supremum on rectangles with that minimum, proving the last identity. For a constant $t\ne0$ the end words in (200) can be expanded using only $(1+tF)-1=tF$. Hence $\pi(t)$ equals the supremum per occupied cell for vacuum products with that one coefficient. Composition gives the first bound, and the endpoint assertion follows from separate affinity of the products. In particular $\pi(t)\ge0$. Expanding a homogeneous layer at a convex combination of two coefficients and applying the mixed bound term by term also shows that $\exp\pi(t)$ is convex.

Keep the cutoff at $u$ on $X_u$. For $|b_x|\le\sqrt u$ the comparison (202)–(204) gives on $\mathcal H_g$
$$
     \sum_x b_x X_{u,x}\le H+
        \sum_x\big(\pi(b_x)+C u^2+C u^{-1/8}b_x^2\big)I .           \tag{206}
$$
Use $b_x$ in place of $8a$ and $b_x^2$ in place of $u^2$ in (202). The linear truncation error after absorption costs $C D^{-32}=C u^2$. The log estimate costs a further $C b_x^2 D^2$, and in (204) the higher moment costs $b_x^2 u^{-o(1)}$. This proves (206) with the individual charges of (205).

**The energy coefficient.** For every fixed $\epsilon\in(0,1/2)$ and real coefficients $|a_x|\le 2u$ we have
$$
 \log\|A(a)|_{\mathcal H_g}\|
    \le \sup_v\left(\sum_x a_x\langle v,X_{u,x}v\rangle
                                 -(1-\epsilon)\langle v,Hv\rangle\right)
                      +C_\epsilon M u^{9/5},                       \tag{207}
$$
where the unit vectors are in the form domain in $\mathcal H_g$. This uses the positive bounded factors of (152). We give details to avoid losing a fixed fraction of the energy in Cauchy–Schwarz.

Take a large fixed integer $l$ and $p=l/(l-1)$. For $B=\prod_{\rm unselected}(1+a_xY_x)$, split $B^{1/2}$ to either side in the Cauchy–Schwarz step of (152). All its factors are positive for small $u$. In the resulting squared norms apply Hölder with powers $p,l$ to $B$ and the positive error factors, respectively. In detail, on the right first use the same positive integrations against $G_x$ as in (152). The remaining two factors are $B$ and $P_+^*P_+\prod G_x$ on distinct sets of sites, so Hölder is applied to the joint spectral measure. On the left the second factor is $P_- P_-^*$. The bounds (146)–(147) for $l$ successive pairs and powers up to $(2m+2)l$ give the same $O_l(u)$ cost per integrated error after taking roots, increasing $C_0$ in the frequency cutoff if needed. The fixed cell works for each finite $l$. In the crossing proof of (146) the smaller cell containing the moving loop sets the radius. The other times may be strictly ordered arbitrarily close together in the distant open intervals. Only constants in the continuation and boundary estimates depend on the number of times. If the frequency cutoff is increased by a fixed factor, the change in the sum of the means of $X_u$ weighted by $a$ costs $\delta e+C_{\delta,l}M u^{9/5}$ by (157), comparing both versions to the same $V_D$.

The cost from $B$ is at most $\|B^{p/2}T(1/2)\|^{2/p}$, bounded using $B^{p/2}\le\exp((p/2)\sum_{\rm unselected}a_xY_x)$ on the joint spectrum. Restoring omitted sites costs $\exp(C_l u R)$ per error. Apply the differentiation in (151) with heat time $1/2$ and generator $(p/2)\sum a_xY_x$. The real part is bounded in form by
$$
       (p/2)\sum a_x X_{u,x}-(1/2-\delta)H+C_{\delta,l} M u^{9/5}
$$
by the primitive estimate before (177), allowing also for the change of cutoff. The path preserves $\mathcal H_g$. After multiplication by $2/p$ the energy coefficient is $(1-2\delta)/p$. Take $l$ sufficiently large and then $\delta$ small. Summing the errors as in (152) proves (207).

**Spatial uniformity of a large response.** Suppose $p(u)/u^{4/3}$ is unbounded at zero. There is a sequence $u\downarrow0$ on which, writing $P=p(u)$ and $m=P/u$,
$$
       P/u^{4/3}\to\infty,\qquad p(v)\le P(v/u)^{4/3}
                                  \quad(v\ge u).
$$
Indeed maximise the ratio on successive intervals bounded away from zero. It tends to zero at infinity by the elementary product bound, and (205) gives continuity. Pass to one sign $\sigma$ with $P=\pi(\sigma u)$. Along a further subsequence
$$
                \pi(\sigma t u)/P\longrightarrow f(t)
$$
locally uniformly for real $t$, with $f$ convex, $f(0)=0$, $f(1)=1$. Use compactness of the convex functions $(\exp\pi(\sigma t u)-1)/P$ and the record bound. Choose $1<t<2$ at a point of differentiability and put $d=f'(t)\ge1$.

There exist arbitrarily large filled rectangles $S$ and unit vectors $v$ in $\mathcal H_g$ for which, writing $M=|S|$,
$$
 \begin{aligned}
  M^{-1}\sum_{x\in S}\left|\sigma\langle v,X_{u,x}v\rangle/m-d\right|^2
                      &\longrightarrow0,\\
  \langle v,Hv\rangle/(MP)&\longrightarrow td-f(t).                \tag{208}
 \end{aligned}
$$
For any chosen block sides $n$ with $n^4P\to\infty$, take the minimum rectangle side divided by $n$ tending to infinity. Over the $k$ full disjoint cubes of side $n$ of the tiling inside $S$ we then have
$$
               k^{-1}\sum_B\|(\sigma X_B/m-d)v\|^2\to0 .             \tag{209}
$$
In particular $n$ can be $o(u^{-1/3})$. All these statements concern the original scalar direction, with $X_u$ as in (154).

By (205) choose rectangles attaining $\pi(\sigma t u)$ up to $o(P)$ per site, of arbitrarily large minimum side. Apply (207) with $\epsilon\downarrow0$ sufficiently slowly. With $\mu_x=\sigma\langle v,X_{u,x}v\rangle/m$ and $e=\langle v,Hv\rangle$ we obtain
$$
      t M^{-1}\sum\mu_x-(1-\epsilon)e/(MP)\ge f(t)-o(1).
$$
Equation (206) at $2\sigma t u$ bounds $2t M^{-1}\sum\mu_x-e/(MP)$ from above by a constant. Thus $e=O(MP)$ and (206) at $\sigma t u$ gives
$$
                  t M^{-1}\sum\mu_x-e/(MP)=f(t)+o(1).              \tag{210}
$$
We can require (188), or any one fixed system (196), at this step. The changes used in (189) preserve $\mathcal H_g$ and the same proof applies with any energy coefficient in $[1/2,1]$. The loss $O(Mu^2)$ is negligible.

We detail why (210) gives the first line of (208), even for an ensemble of unit vectors with (210) only in expectation and $e$ replaced by its average. For $|s|\le u^{-1/2}$ set
$$
              f_u(s)=\frac{\pi(\sigma u s)+C u^2+C u^{15/8}s^2}{P}.
$$
By (206) we have
$$
   \frac1M\sum_x \mathbb E
      \sup_{|s|\le u^{-1/2}}\big((s-t)\mu_x-f_u(s)+f_u(t)\big)=o(1).
                                                                    \tag{211}
$$
Indeed we can choose the coefficients separately at every site on each vector, and the supremum includes zero gain at $s=t$. On compact intervals $f_u\to f$. Using $s=t\pm h$ for fixed small $h$ gives convergence of $\mu_x$ to $d$ in probability under the joint average by differentiability. For $1\le |s|\le u^{-1/2}$ one has $f_u(s)\le C'|s|^{4/3}$ since $u^{15/8}|s|^{2/3}/P=o(1)$. For $|\mu_x|$ above a fixed large constant take $s$ with its sign and magnitude $\min(c|\mu_x|^3,u^{-1/2})$ with $c$ small. The gain is at least a constant times $|\mu_x|\min(|\mu_x|^3,u^{-1/2})$, which dominates $\mu_x^2$ since $|\mu_x|\le C R/m=o(u^{-1/2})$. This proves mean square convergence. The second line of (208) follows from (210).

Apply the Gaussian measurements of (164) on the $k$ cubes. Their operators preserve $\mathcal H_g$. They preserve the average linear term in (210) by commutation. Before enlarging constants in (164) the upper bound for the new mean energy is $e+C n^{-4}(M+R^2 e)$, by its proof. Here $n$ need not exceed $R^2$ since the remainder estimate only uses $R/n^2=O(1)$, which follows from $P\le C u$ and $n^4P\to\infty$. The additional cost is $o(MP)$ since $R^2P=o(1)$. Hence (206) gives (210) in expectation for the measured vectors. Apply (211) and average their site means within each cube. The missing conditional variance costs at most $1/(nm)^2=o(1)$ since $n^4 P\to\infty$ and $m/P^{1/4}\to\infty$. This proves (209) on the vector before measurement.

Thus a violation must persist on a proportion tending to one of the blocks of a filled rectangle. The energy density required in (208) is still $O(P)=o(m^4)$. Excluding this common mean remains open.

**Smaller blocks and real times.** In (209) it suffices that $n m\to\infty$. More precisely for $n\to\infty$ with $nm\ge1$,
$$
    \frac1k\sum_B\|(\sigma X_B(\tau)/m-d)v\|^2
         \le o(1)+\frac{C}{(nm)^2},
                \qquad |\tau|=o(m/\sqrt P) .                       \tag{212}
$$
Here $X_B(\tau)$ is the real-time translate. Choose the minimum rectangle side divided by $\max(n,L_*)$ tending to infinity, with $L_*$ defined below. In particular since $m^4/P\to\infty$, there is room for blocks with side much larger than $1/m$ but much smaller than $P^{-1/4}$.

Indeed (210) persists on the time-translated vector. At any time the sum of the absolute expectations of the first derivatives over $S$ is at most $C\sqrt{e(M+R^2e)}$. Use the first variation of (156) with signs matching those expectations and coefficient $\gamma\sqrt{e/(M+R^2e)}$, taking a limit if $e=0$. The change in the linear term of (210) costs $O(|\tau|\sqrt P/m)$. Hence the proof of (209) works on this vector at the larger scales.

Put $L_*=P^{-1/4}(m/P^{1/4})^{1/2}$. Then $L_*^4 P\to\infty$ and $L_*^2P=o(m^2)$. Use (209) for $n\ge L_*/2$. Otherwise take a dyadic multiple $L$ of $n$ between $L_*/2$ and $L_*$. We may replace $X_u$ in the averages by $X_\theta$ with $\theta=\max(u,1/n)$. Indeed
$$
      \sum_{x\in S}\|(X_{u,x}-X_{\theta,x})v\|^2
                            \le C(M\theta^2+R^2 e).
$$
Use (157) at both cutoffs. The difference of the two polar truncations has the same bound by the product proof of (155), using the tail comparison at the smaller height $\theta^{-1/16}$ and the operator bound at the larger height. In fact the first term on the right can be taken to be $C M\theta^4$, by retaining the error $\theta^{4-o(1)}$ per site in the proof of (157). Thus the mean squared error per site is $o(m^2)$ when $nm\ge1$, since $R^2P/m^2=O(u^{4/5}/m)$ and $\theta^4/m^2\to0$. The estimate also holds on the time-translated vector. The new cutoff has $R_\theta^2\le C n^{1/5}$, permitting (161) at all the subdivisions below.

Tile by full $L$-cubes and telescope from their averages down to the $n$-cubes. At a step with children of side $b$, the mean squared cost per child is at most $C(b^2e/M+b^{-2})$ by (161), comparing the eight siblings by face steps. Sum the square roots geometrically. The total squared cost is $O(L^2P+n^{-2})$. To cover all full $n$-cubes near the boundary use at most eight such tilings, aligning the $L$-cubes with either end of the array of full $n$-cubes along each direction. Each tiling uses a fraction tending to one of all sites as the minimum side divided by $L$ tends to infinity. Equation (209) on each tiling and the replacement estimate prove (212).

## A source on separated time layers

Suppose $p(u)/u^{4/3}$ is unbounded and take the sequence of (208). Write $L$ in this section for an odd integer time spacing and assume
$$
                      L\to\infty,\qquad L=o(m/\sqrt P).
$$
Put $\theta=Lu$ and $A_{S,L}(b)=T((L-1)/2)A_S(b)T((L-1)/2)$. The source acts on just one layer in each time interval of length $L$, with its strength multiplied by $L$. Then
$$
   \sup_S\frac{\log\|A_{S,L}(\sigma t\theta)|_{\mathcal H_g}\|}{L|S|}
                          =P(f(t)+o(1)).                           \tag{213}
$$
The supremum uses the original square. The argument of (200) and (205) identifies the supremum with the log pressure per spatial site and unit time for vacuum products on the grid of time spacing $L$. We show below that the scalar mean persists in the middle of the empty time interval. One may choose $u^{-1/3}\ll L\ll m/\sqrt P$ since $m/\sqrt P=u^{-1/3}\sqrt{P/u^{4/3}}$.

**Lower bound.** The proof of (201) works at width $L$, with the homogeneous layer log norm per spatial site at width $L$ as the charge for the original factors. The auxiliary factors can still be placed near the two faces and the loss from the end windows goes to zero at each fixed $L$. For the errors use the original unit cells centred on the times of the layers, filling the gaps by empty intervals. In detail, for odd $L$ each large interval is a union of unit intervals and the end words in the error estimate lie in the first or last unit interval. Their normalisation may be increased to keep their unit-cell roots at most one. The end word density proof works with times near multiples of $L$ and the spectral theorem for $T(L)$. These arguments compare pressures at each $L$ before taking the limit.

Use (202)–(204) with cutoff parameter $\theta$, coefficient $\sigma t\theta$ in place of $8a$, and outer heat length $L/2$. Write $\pi_L$ for the undivided log norm per site on the left of (213), taking the supremum over spatial sets. The result on any $M$ sites is
$$
       \sigma t\theta\sum_x X_{\theta,x}
                       \le L H + M(\pi_L+C\theta^{9/5})I .
$$
Use the rectangles and vectors in (210). That estimate holds also near the chosen $t$ without differentiability, since the upper bound $e=O(MP)$ and the two variational comparisons suffice. The mean change from $X_u$ to $X_\theta$ costs $C(\theta+R_u\sqrt P)=o(m)$ per site by (157) and the comparison in (212). Here $R_b\le C b^{-1/10}$ denotes the cutoff bound at parameter $b$. Also $\theta=o(\sqrt P)$ and $\theta^{9/5}=o(LP)$, since $\theta^{4/5}/m\le (u^2/m^3)^{1/5}$ and $m\ge u^{1/3}$. Thus (210) gives the lower bound in (213).

**An estimate with a restriction on the end vector.** Divide $S$ into disjoint groups $B$ with $M_B=|B|$. Write $E$ for the joint projection on
$$
             |\sigma X_B/m-b_B|\le\Delta,\qquad
                  X_B=M_B^{-1}\sum_{x\in B}X_{u,x}.
$$
For arbitrary real $|h_B|\le1$, let $h_x=h_B$ on each group. For every fixed large integer $l$ and $p=l/(l-1)$ we have on $\mathcal H_g$
$$
 \frac{\log\|A_{S,L}(\sigma t\theta)E\|}{MLP}
   \le\frac{f(pt)}{2p}
       +\frac1{2M}\sum_{B}M_B
           \left(\frac{f(pt+h_B)-h_B b_B}{p}
                                   +2|h_B|\Delta\right)+o_l(1).   \tag{214}
$$
The error tends to zero at fixed $l$, uniformly in the sets, intervals and weights. When all $h_B=0$ the bound holds also with $E=1$. Sending $l\to\infty$ in that case gives the upper bound in (213).

To prove it, put $D=\sigma\theta\sum h_x X_{u,x}/2$. In (152) and (207) take the cutoff at $\theta$, and use right end vector $T(L/2)e^D\psi$, $\psi\in E\mathcal H_g$ of norm one. The left end has $D=0$. In the Hölder bound for the right end, the error factors acquire the additional cost $\|e^D E\|^{1/l}$. The bounded factors, before taking the power $1/p$, cost at most
$$
          \|e^Z T(L/2)e^D\|,\qquad Z=(p/2)\sigma t\theta\sum_x Y_{\theta,x},
$$
up to $\exp(C_l\theta R_\theta)$ per omitted site as in (207). All operators here preserve $\mathcal H_g$.

For this last norm pass first from $Z$ to $Z_0=(p/2)\sigma t\theta\sum_x X_{\theta,x}$ on a time interval of length $1/4$ as after (176). Centring and replacing $\int g_N$ by one cost $O_l(M\theta^{9/5})$ including the commutator errors. For $T_*=L/2-1/4$ differentiate
$$
               e^{s Z_0-(1-s)D}T(sT_*)e^D,\qquad 0\le s\le1 .
$$
In the logarithmic derivative the derivative of the first exponential contributes $Z_0+D$ up to norm $C_l M\theta^2 R_u^2$. Indeed integrate conjugates by fractions of the exponent as in (176), commuting distinct sites. In the heat term the first commutator is skew-adjoint. The remaining real part costs in expectation at most $C_l L\theta^2(M+R_u^2 e)$ on a unit vector of energy $e$. Use (155) on the two cutoffs and the exponential remainder argument of (174). The terms at distinct sites vanish, and for the same site the norm of its exponent is at most $C_l\theta R_u=o(1)$. Here $\theta^2R_u^2=o(1)$, $L\theta^2=o(LP)$ and $\theta^2 R_u^2=o(LP)$, the last since $\theta R_u^2/m\le C u^{3/10}/\sqrt m$.

Replacing $X_\theta$ by $X_u$ in the linear term costs at most $C_l\theta\sqrt M(\theta\sqrt M+R_u\sqrt e)$ by (157). This is $o_l(MLP)+o_l(L)e$, using $\theta/m=o(1)$ and $u^2R_u^2/P=o(1)$ and Young's inequality. Thus the real part of the generator is bounded above by
$$
     \tfrac L2\left(\sigma u\sum_x (pt+h_x)X_{u,x}
                     -(1-o_l(1))H\right)+o_l(MLP)I .
$$
Apply (206) with the coefficients divided by $1-o_l(1)$. Local uniform convergence in (208) bounds the log norm by
$LP\sum_x f(pt+h_x)/2+o_l(MLP)$.
An increase of the frequency cutoff at fixed $l$, as in (207), is covered by the same comparison of the two approximations.

The integrated errors at the sites cost at most $C_l\theta^2$ each including their coefficients. The left end gives the same estimate with $h=0$. Finally undo $e^D$ on the right. The total extra factor from the restriction is $\|e^D E\|^{1/l}\|e^{-D} E\|$. Its logarithm is at most
$$
      \tfrac{LP}{2}\sum_B M_B
                  \left(-h_B b_B/p+2|h_B|\Delta\right).
$$
This proves (214).

**Readings in the gap.** Write $A=A_{S,L}(\sigma t\theta)$ and take filled rectangles with minimum side arbitrarily large, attaining (213) to $o(P)$ after division by $ML$, with $MLP\to\infty$. Let $v$ be any unit vector in the spectral band $|A|\ge\|A\|/2$ on $\mathcal H_g$. Then
$$
          \frac{\sigma}{M m}\sum_x\langle v,X_{u,x}v\rangle\to d,
         \qquad
          \frac{\langle v,Hv\rangle}{MP}\to td-f(t).               \tag{215}
$$
Thus these vectors themselves satisfy (210) and therefore (212), including when $1/m\ll n\ll L$. This range is available if $Lm\to\infty$. The times in (212) are real times in the reconstructed space, whereas the gap between the source layers is Euclidean.

Indeed divide the spectrum of the single normalised average into intervals of length $2\Delta$ with centres $b$. For fixed $\epsilon>0$ take $h=h_0\operatorname{sign}(b-d)$ with $h_0$ small. By differentiability at $t$, choosing $l$ large and then $\Delta$ small, (214) gives
$$
    \log\|A E\|\le MLP\left(f(t)+h_0\epsilon-c h_0 |b-d|\right).
$$
On the indicated band $\|Ev\|\le 2\|A E\|/\|A\|$ by inverting $A$ there. Summing the geometric tail for $|b-d|>C\epsilon$ controls even its second moment by $o(1)$. This proves the first limit.

For $|\gamma|<1/4$ we also have
$$
   \log\|T(\gamma L) A\|
           \le MLP\big((1+\gamma)f(t/(1+\gamma))+o(1)\big).
$$
Negative $\gamma$ means shortening the exterior heat interval. Use the proof of (214) with $h=0$, splitting the positive bounded product into powers $(1/2+\gamma)/(1+\gamma)$ on the left and $1/(2(1+\gamma))$ on the right. These are proportional to the heat lengths. In the generator estimate both arguments of $f$ become $pt/(1+\gamma)$. Take $l\to\infty$. By the band bound,
$$
 \log\|T(\gamma L)v\|\le
         MLP\big((1+\gamma)f(t/(1+\gamma))-f(t)+o(1)\big).
$$
Jensen bounds the left side below by $-\gamma L\langle v,Hv\rangle$. Take both signs and let $\gamma\to0$ to get the second limit.

For each rectangle the conclusions can also be realised to arbitrary accuracy by $A^j U/\|A^j U\|$ for sufficiently large $j$, where a grid word $U$ sees $|A|>3\|A\|/4$. Such a word exists by the density argument of (200). The discarded part below half the norm vanishes also in energy norm since $H^{1/2} A$ is bounded at fixed rectangle. These are finite products with their reflected normalisation, with no insertion within $L/2$ of the middle. Here the reading $X_u$ is bounded.

**An additional sharp layer.** Put a layer of coefficient $\sigma s\theta$ halfway between two layers of coefficient $\sigma t\theta$. Let $C_S(s)$ be its operator over the whole interval of length $2L$, with the two outer layers at distance $L/2$ from the ends. Thus $C_S(0)=A^2$. The middle insertion between the two copies of $A$ is the product of the original sharp factors. Define
$$
        q_L(s)=\sup_S\|C_S(s)|_{\mathcal H_g}\|^{1/M}.
$$
This is convex in $s$. Indeed apply the proof of (201) with the whole three-insertion column as cell factor. Reflection in a spatial face preserves the column, and time reflection interchanges the two outer entries. The norm at a slightly shorter width is controlled by interpolation as in (201), using the elementary bound on the three layers with fixed margins. Therefore in products of different such columns each costs its own $q_L(s)$. Expansion in convex combinations proves convexity. In computing $q_L$ one can again restrict to arbitrarily large filled rectangles.

For the one-sided derivatives at zero one has
$$
                 \frac{q_L'(0\pm)}{LP}\longrightarrow d .          \tag{216}
$$
Equivalently the response of the log norm per spatial site to the signed middle coefficient is $(d+o(1))m$, because $q_L(0)=e^{2\pi_L}\to1$ and $LP/\theta=m$. Equations (215) and (216) do not require interchanging differentiation and the infinite-volume limit.

In fact for $|s|$ sufficiently small we have
$$
         \lim_{u\downarrow0}\frac{\log q_L(s)}{LP}
                                =2 f(t+s/2).                          \tag{217}
$$
Indeed (217) implies (216) by the two secants of the convex root, $LP\to0$ and differentiability at $t$. In the proof of (217) one may vary $t$ in a small neighbourhood of the chosen point, without differentiability there.

First (214) holds also with the reading $Y_\theta$ of (152) in place of $X_u$. For the right endpoint replace $D$ by $D_Y=\sigma\theta\sum h_x Y_{\theta,x}/2$. On a time interval of length $1/4$ the factor $e^{-D_0} T(1/4)e^{D_Y}$ costs $\exp(C_l M\theta^{9/5})$, where $D_0$ uses $X_\theta$. This follows by adjunction from the short-interval calculation after (176) with both signs reversed. Use $D_0$ on the remaining long interval and compare with $X_u$ as before. This works also with the increased frequency cutoff used below.

Taking just one group and adjusting the split of the bounded product gives for small $|h|$
$$
 \limsup_{u\downarrow0}\limsup_{M\to\infty}
    \frac{\log\|A\exp(h\sigma\theta\sum_x Y_{\theta,x}/2)\|}{MLP}
                           \le f(t+h/2) .                       \tag{218}
$$
Indeed split the bounded product in the proof of (214) into powers $\lambda$ on the left and $1-\lambda$ on the right in place of the two square roots. The estimate replaces $pt$ in the first occurrence of $f$ by $2\lambda pt$, and in the second by $2(1-\lambda)pt$. This follows by multiplying $Z$ on each side by the corresponding factor $2\lambda$ or $2(1-\lambda)$. Take $\lambda=1/2+h/(4t)$ so both lie strictly between zero and one as fractions of the product. Split into the same spectral intervals. At centre $b$ use the parameter $ph+\delta\operatorname{sign} b$ in (214) and add $hb/2+|h|\Delta/2$ for the exponential. The remaining coefficient of $|b|$ is $-\delta/(2p)$, so summation costs $o(MLP)$ in the inner limit. The two arguments of $f$ are $p(t+h/2)$ and $p(t+h/2)+\delta\operatorname{sign} b$. Let $\Delta,\delta$ decrease to zero and $p$ decrease to one. The bounds are uniform over the rectangles, and the cutoff in the reading can be kept fixed in this last step by the comparison after (214).

Finally expand the middle layer by (152), taking the same Hölder exponents $p,l$ as in (207), with end vectors $A\psi$ and $A\psi'$. They can be written as $T(1/2)y$ with $\|y\|\le\exp(C MLP)$ for unit inputs. Indeed decrease both exterior margins by $1/2$ and apply the upper estimate of (213) at width $L-1$ with $t$ replaced by $tL/(L-1)$. The proof of the upper bound requires no parity restriction and is uniform for $t$ in compact intervals. Hence the error moments cost at most an extra $\exp(C MLP/l)$ by Hölder. On both sides together the bounded factors cost at most
$$
          \|\exp(p s\sigma\theta\sum_x Y_{\theta,x}/2) A\|^{2/p}
$$
apart from the charge per omitted factor already used in (207). All errors together give the additional log cost $C_l M\theta^2=o_l(MLP)$, after choosing the frequency cutoff constant sufficiently large at this fixed $l$. The expansion is valid as a form between the two heat-damped vectors because the middle is separated from both outer layers. Apply (218) with $h=ps$ and then let $l\to\infty$. This proves the upper bound in (217).

For the reverse write $q_L(t,s)$ with both parameters displayed and put $t'=t+s/2$. The average of the two single-column factors for $(t,s)$ and $(t+s,-s)$ agrees through first order in $\theta$ with that for $(t',0)$. The remaining terms cost $C\theta^2$ in the column norm, since each uses at most three original insertions with temporal gaps at least $L/2$. For this bound expand the columns, using fixed heat margins about the three times and the unit-cell mixed bound at each. The same reflection proof as for convexity gives the triangle inequality on these real time-symmetric columns. Hence
$$
               2 q_L(t',0)\le q_L(t,s)+q_L(t+s,-s)+C\theta^2 .
$$
By (213), $q_L(t',0)=1+2LP f(t')+o(LP)$. Apply the upper bound just proved to the second term and use $\theta^2=o(LP)$. This proves (217).

## The cost of an isolated layer

Use the bounded centred observable $X=X_u$ of (154) at fixed small $u$. For real summable $b$ on the spatial grid set $X(b)=\sum b_x X_x$. Let $\Delta$ be the spatial difference Laplacian with symbol $-\omega(p)^2=-4\sum_i\sin^2(p_i/2)$. For $R\|b\|_\infty\le c_0$ with $c_0$ sufficiently small, and $D>0$,
$$
 \log\|e^{X(b)}T(D)e^{-X(e^{D^2\Delta} b)}\|
   \le C\int_{[-\pi,\pi]^3}
        \min(D,\omega(p)^{-1})|\widehat b(p)|^2\,
                    \frac{d^3p}{(2\pi)^3}.                         \tag{219}
$$
In particular
$$
      \log\|e^{X(b)}\Omega\|
                  \le C\sum_{x,y}\frac{|b_x b_y|}{(1+|x-y|)^2}.    \tag{220}
$$
These constants are independent of the height used in (154).

Put $b(t)=e^{t^2\Delta} b$, $h(t)=2t\nabla b(t)$ with the sign chosen so its divergence is $b'(t)$. The heat kernel is a probability kernel, and $\|h(t)\|_\infty\le C\|b\|_\infty$. Indeed in one dimension the first difference $g$ of the kernel has $\sum_j(1+j^2/t^2)|g_j|^2\le Ct^{-3}$ for $t\ge1$, by Plancherel applied to $(e^{ip}-1)\exp(-4t^2\sin^2(p/2))$ and its derivative. Use Cauchy–Schwarz and the product formula in the other directions. For smaller $t$ use contraction.

Differentiate $e^{X(b(D-s))}T(s)e^{-X(b(D))}$ from $s=0$ to $D$. By commutation the first exponential contributes $-X(b'(D-s))$, bounded above by $H/4+C\|h(D-s)\|_2^2$ by (163) with a fixed enlarged coefficient. There is no constant term at infinity since this divergence has sum zero and $h(t)$ is summable. The heat contribution has real part at most
$$
           -H+C\|b(t)\|_2^2+C R^2\|b(t)\|_\infty^2 H,
           \qquad t=D-s .
$$
Use the remainder estimate of (174), integrating (155) over level sets of $|b(t)|^2$ as in (163). The smallness condition absorbs the last term. All sums at fixed $D$ converge in norm for the bounded terms and their time derivatives by summability. Now integrate the two squared norms. The multiplier in the integral is
$(1+4t^2\omega^2)e^{-2t^2\omega^2}$, proving (219).

For fixed $b,u$, $X(b(D))\Omega\to0$. By the spectral theorem for spatial translations only momenta in $2\pi\mathbb Z^3$ can survive. There are no atoms at a nonzero momentum by rotations and separability. At zero momentum off the vacuum, boosts of a compact positive energy interval give uncountably many disjoint joint spectral sets, again impossible. Centring removes the vacuum. The operator norms are bounded at fixed $b,u$ by $C R\|b\|_1$, so $e^{X(b(D))}\Omega\to\Omega$. Apply (219) on this vector and let $D\to\infty$. The inverse Fourier kernel of $\omega^{-1}$ costs $C(1+|x|)^{-2}$ by the annulus argument after (150). This proves (220).

For the original sharp Wilson product on a single spatial layer, $|w_x|\le u$ on $M$ sites and $a_x=\operatorname{Re}w_x$, we get
$$
        \log |Z(w)|\le C\sum_{x,y}
           \frac{|a_x a_y|}{(1+|x-y|)^2}+C M u^{9/5}.             \tag{221}
$$
Indeed use (152) on vacuum vectors. In the bound for $\|B^*B\Omega\|$ use $Z=2\sum a_xY_x$, restoring the omitted sites at cost $e^{CuR}$ each. Apply the short-interval bound after (176) with cutoff parameter $u$ to $e^Z T(1/4)e^{-Z_0}$ and (220) to $e^{Z_0}\Omega$, with $Z_0=2(\int g_N)\sum a_x Y_{0,x}$. The centring correction costs at most $CMu^2$. This proves (221) since $T(1/4)\Omega=\Omega$ and all other costs in the log are at most $C M u^2 R^2$. On a two-dimensional plane of $M$ sites the sum in (221) costs $C M u^2\log(2+M)$ by counting shells. The second term can exceed this logarithmic bound.

**The logarithm in the Wilson correlations.** Measure distances in cell units, and write $c$ for the coefficient in (68a) in these units. Put $n^2$ sites at $x=(0,0,i,j)$, $1\le i,j\le n$. For continuous real $g$ on the unit square,
$$
 \mathcal W_\xi\prod_x\left(1+
        \frac{z g(i/n,j/n)}{n\sqrt{\log n}}F_x\right)
        \longrightarrow
       \exp\left(\pi c z^2\int_{[0,1]^2}g^2\right)                 \tag{222}
$$
coefficient by coefficient. Thus a massless scalar atom produces a logarithm in the quadratic response of the original square. The next argument controls every fixed order, with constants depending on that order.

For $k\ge2$ use (66) with the extension in (86). Resolve ties in the nearest neighbours by one fixed order of the unordered edges. Each component has one mutual pair and trees directed towards it, since the ordered edge lengths strictly decrease up to a mutual pair. Sum the leaves at cost $C n$ each and the mutual pair at cost $C n^2\log n$. Thus diagrams with fewer than $k/2$ components vanish after normalisation. For $k=2l$ only $l$ disjoint pairs remain. In these terms restrict pair lengths to $[A,n/A]$ and the first points of the pairs to mutual distances at least $\epsilon n$, with $A>8/\epsilon$. The excluded contribution after normalisation is $O_k((1+\log A)/\log n+\epsilon^2)$ by the same sums, bounding the choices for a second nearby first point by $C\epsilon^2 n^2$.

On the restricted tuples the joint moment differs from the product of the pair moments by at most
$$
                  C_{k,\epsilon} A^{-1}\prod_{a=1}^l r_a^{-2},
$$
where $r_a$ are the pair lengths and $A$ is sufficiently large at fixed $\epsilon$. Indeed choose a direction separating the projections of the first points by at least $c_k\epsilon n$, and cut off the first pair. At a margin $4r_a$ its centred vector costs $C r_a^{-2}$ and propagation across half the gap gains $C_{k,\epsilon} r_a/n$ by the pair estimate after (68a). Reflect the remaining pairs at a distance comparable to $\epsilon n$. By (66) their vector costs at most $C_k\prod_{b\ne a}r_b^{-2}$. Repeat after taking the vacuum term. Thus the paired sums can be taken independently, since the same exclusions cost as above for the pair products.

For one pair the normalised ordered sum tends to $2\pi c\int g^2$ by (68a) and $\sum_{0<|y|\le n}|y|^{-2}=2\pi\log n+O(1)$ in two dimensions. The latter follows by comparison with the integral over unit squares. On the restricted range one may replace the second weight by the first by uniform continuity, losing only a boundary strip of relative width $O(1/A)$. Take $n\to\infty$, then $A\to\infty$ and $\epsilon\downarrow0$. The factor $(2l-1)!!/(2l)!$ proves (222).

**Summation on a plane.** In fact (222) holds locally uniformly for complex $z$. For $|b_x|\le u$ real on any $M$ sites of a single spatial layer and $|\lambda|=1$, put $K=M u^2$. Then
$$
   \log |Z(\lambda b)|\le C\sum_{x,y}
              \frac{|b_x b_y|}{(1+|x-y|)^2}
                 + C K\log^C(2+K).                                 \tag{223}
$$
This removes the error in (221) in the range needed for (222). Fix the cell unit sufficiently large throughout. It suffices to treat small $u$ by the elementary product bound.

Here is the cancellation estimate we use. Allow one column at each of $k$ distinct spatial positions, containing sharp factors at Euclidean times $-1,1$ and at most a fixed number of smeared factors at zero as in (146), with fixed Gevrey bounds and sufficiently small supports. Any entries can be absent. Allow bounded linear combinations and integrals of bounded total variation. At sites in $I$ take instead a linear combination of single insertions of $F$ at $-1,1$ or smeared at zero, annihilating the time polynomials $1,t$ with $t=-is$ at real time $s$. Put $d_i=\min_{j\ne i}|x_i-x_j|$. For some $\sigma>3/2$ the vacuum product costs at most
$$
        C^k \prod_{i\in I}
                \min\left(1,\frac{\log^C(2+k)}{d_i^\sigma}\right). \tag{224}
$$
For a single cancelling column this means zero. We prove the estimate before applying it.

We detail the changes in (139)–(141). The elementary bound for any such product is $C^k$. We can also have arbitrary single real Euclidean translates in separate spatial columns. Indeed in the mixed bound take spatial reflections first as on the real diameter in (139), cutting each resulting column in time separately. For columns with smeared factors take the cell about zero as in (146) and separate cells at $\pm1$. First use finite sums of real placements approximating the smeared product in the cell seminorm there. After the spatial reflections the time bound on that column uses precisely the root of the sum, so the bound passes to the completion. For a single translate centre its own time cell there. A finer compatible partition with the translate in the interior suffices. All columns have the same fixed transverse clearance.

Consider $l$ of the single translates at distances $d_i\ge r$ and vary their times as $p_i+a_i z$ with integer $p_i$, where $a_i$ are real multiples of $1/q$ of modulus at most $2m$. The other single translates are at integers or in a fixed small interval about zero. The integers can be arbitrarily large. Assume $m,q\ge1$ are integers. There are absolute exponents $B$ large enough that on
$$
      |z|\le r/(C m q)^B,\qquad
      r\ge (C m q)^B\log(2+k),                                    \tag{225}
$$
the product is holomorphic and costs $C^k$. If the coefficients at each moving site annihilate all powers of $a_i$ below $m$ at fixed $p_i$, the resulting sum at $z=s$ costs, in addition to their absolute sums,
$$
                    C^k\big((C m q)^B |s|/r\big)^{ml}.
$$
For $s$ outside the disc use the elementary bound. Inside, divide by $z^{ml}$ as in (139).

To prove (225) start on $|z|\le c r/m$. The continuation (124) allows an additional common complex displacement $\zeta$ of any subset of moving sites for $|\zeta|\le c r$, since these sites are spatially separated from all others by $r$. On these discs the logarithm of the absolute value is at most $C(2+k)^B$, with a possibly different fixed exponent. Here are details for the products at zero. Keep the real gaps inside each such product at least $a$, $0<a\ll1$. In the argument of (124) perturb all individual times by $jw$ in a disc of radius $c a/k$, numbering the factors consecutively. The number of crossing lines is $O(k^2)$. The ordered bound off the lines costs $Ck(1+d^{-4})$ in the logarithm at distance $d$ from them truncated at $a/k$. The subharmonic estimate there gives $C(2+k)^B a^{-4}$ by taking the initial fourth root larger than $C k^{1/4}k^2 k/a$. All possible crossings between columns preserve the strict spatial clearance. At a common boundary use the argument of (146), with bounded increasing slopes within each column and zero slopes at the single translates. For the product of the test functions the $j$th directional derivative in $L^1$ costs at most $C^k(C k)^j(j!)^{1/\beta}$ by the multinomial formula. Thus in that argument take the truncation order $\lfloor(c/(ks))^{\beta/(1-\beta)}\rfloor$ at gap parameter $s$. Below $s=(C(2+k))^{-B'}$ with $B'$ large, its negative exponential absorbs the log bound $C(2+k)^B s^{-4}$ since $\beta/(1-\beta)>4$. Starting at this value of $s$ gives the claimed polynomial log bound and locally uniform convergence to the boundary. The single-factor integrals without internal gaps need only (124).

Fix $z$ in the smaller disc $|z|\le c r/(2m)$. Give just the moving sites with $|p_i+\operatorname{Re}(a_i z)|\le1/4$ the additional shift $\zeta$. On $\operatorname{Re}\zeta=\pm1/2$ all moving sites are now at real distance at least $1/4$ from zero. The central group fits in a fixed interval with positive margins and costs $C^k$ by (146). This includes any single translates sufficiently near zero by the cell construction. The other layers have times of the form $p+a z+b\zeta$ with $p$ integral and $b=0,1$, or fixed integer times. Near each point of these sides perturb $(z,\zeta)$ by $(w,(5m+1)w)$ on a disc of radius $c'/m$. Distinct slopes differ by at least $1/q$, and parallel layers coincide or have integer separation. Merge identical layers. There are at most $(C m q)^C$ crossing lines, since only a bounded number of integers can meet any one moving layer there. The ordered estimate of (124) and its subharmonic bound now cost at most $k(C m q)^C$ in the logarithm, uniformly for $|\operatorname{Im}\zeta|\le c r/2$. For the ordered formula one may first keep strict gaps within the central products, then take their integrated boundary values with the free margins just reserved.

In this rectangle the harmonic measure at zero of the two short sides is $O(e^{-c' r})$ by separation of variables. Thus the polynomial log bound on them costs at most $C k$ under (225). We have the log bound $k(C m q)^C$ throughout the smaller $z$ disc at $\zeta=0$. On its real diameter we already have $C k$. The half-disc estimate of (139) on decreasing the radius by a further polynomial factor proves (225).

Group the cancelling arguments by $(j-1)^4\le\log d_i<j^4$ and set $r=e^{(j-1)^4}$, $m=32(j+1)^2$. Use the elementary bound for groups below the threshold in (225) with $q$ specified next. In an active group interpolate the time of each smeared singleton on $p+1$ equally spaced real nodes in $[0,1/Q]$, $p=\lceil\delta j^4\rceil$, $q=Qp$. Take $Q$ a fixed large integer and all test functions, including the translated kernels, supported within $1/Q$ of zero. The absolute sum of the interpolation coefficients at $-is$ is at most $C^p$ by the Lagrange formula. The remainder in the single-cell seminorm costs $C(C'/Q)^p$ by the Cauchy formula on a fixed circle in the domain of (146). First take $\delta$ small, then $Q$ large, so these two costs are at most $C e^{j^4/16}$ and $C e^{-8j^4}$ respectively. The fixed norms of the test functions only change the prefactor. The interpolated combination still kills $1,t$.

For such a combination $L$ let $A_s$ apply $L$ to the interpolating polynomial on $0,s,\ldots,(m-1)s$. Use dyadic $s$ up to $S$, the largest power of two at most $r$. Write
$$
                L=(L-A_1)+\sum_{s<S}(A_s-A_{2s})+A_S.
$$
The absolute sums in $A_s$ cost $e^{j^4/16}(Cm)^{Cm}s^{-2}$ up to a constant, by Taylor subtraction through degree one in units of $s$. The first term kills powers below $m$ on the rational grid. For each dyadic difference use the division by $(1-z)^m$ of (139), obtaining unit differences at integer offsets at extra cost $(Cms)^m$.

Fix a choice of terms in these expansions. In the elementary bound keep each discarded interpolation remainder in its small cell norm. To estimate one group instead, expand all other groups in their real translates and central integrals, paying the absolute coefficient costs also on their remainders. In the chosen group apply (225) at $z=1$ simultaneously to $L-A_1$ and to the unit differences, holding its remainders and $A_S$ fixed. Thus each active difference gains a factor $((Cmq)^{B+2}s/r)^m$ relative to the absolute coefficient bounds, using $s=1$ for $L-A_1$. Take the geometric mean with weight $3/m$ for each group and the remaining weight, greater than $1/2$, for the elementary estimate. Each remainder now costs at most $C e^{-3j^4}$. The sum per other active site costs at most
$$
    C e^{j^4/16}(Cmq)^{Cm}
       \left(S^{-2}+\sum_{1\le s<S}s^{-2}(s/r)^3+r^{-3}\right)
                  \le C' d_i^{-7/4},
$$
since $m\log(Cmq)=o(j^4)$ and the sum is dyadic. Inactive groups have $d_i\le C\log^C(2+k)$ by their threshold. This proves (224) with $\sigma=7/4$.

**Compensating the sharp factors.** Let $\Psi$ be the vector of the product at Euclidean time one, so $Z(\lambda b)=\langle\Omega,\Psi\rangle$. Write $\lambda=a+i d$. Choose real even Gevrey test functions $f,h$ of integral one supported sufficiently close to zero. With the real-time convention of (147) put
$$
 U=\overline{\Phi(h)},\quad D=u^{-1/16},\quad
 V=\int (a f+d f')(s) U_D(s)\,ds,\quad W=\sum_x b_x V_x ,
$$
where $U_D$ is the self-adjoint part of the polar truncation. All time supports including their sums fit in the interval of (224). Then
$$
       |Z(\lambda b)|\le \|e^W\Omega\|
                      \langle\Psi,e^{-2W}\Psi\rangle^{1/2}.        \tag{226}
$$
Equation (220) applies to centred $V$. Indeed in (155) the untruncated kernels and their derivatives now have fixed Gevrey bounds. The same proof with the tail bound of (152) gives (155) for $V$ and its derivative with $R=C D$, and hence (163) and (219). The centring costs $O(K)$ in the log by the vacuum tail estimate $C D^{-16}$ and $u D^{-16}=u^2$.

For the second factor write $V_\infty$ for the same integral with the symmetric untruncated field. At each site we have the positive form majorant
$$
   e^{-2b_x V_x}\le 1-2b_x V_{\infty,x}+C u^2 G_x,
$$
where $G$ is the identity plus the integral of
$|U(s)|^{34}+|U(s)^*|^{34}$ against $(|f|+|f'|)(s)\,ds$.
Indeed scalar Taylor expansion costs $C u^2 V_x^2$ since $uD$ is small. This square is bounded by $C G_x$ by Cauchy–Schwarz and the polar truncation bound. The linear error on a unit vector costs at most $C u D^{-16}\langle G_x\rangle^{1/2}$ as in (203). The comparison applies successively in disjoint columns. More explicitly the majorant is the closed form on the intersection of the integrated power domains, the linear term being infinitesimally form bounded there. Closedness of the integrated graph norms follows by almost everywhere subsequence convergence and closedness at each time. Its operator is affiliated by invariance under commutant unitaries. As in (202), on the common domain it acts by the integrated polynomial, preserving that domain by the uniform smeared block estimates. The factors in different columns strongly commute and $\Psi$ is heat damped. Thus the product majorises $e^{-2W}$ and its matrix element is the ordered integral of these polynomials.

Expand this last matrix element by columns. The linear coefficient at each site is
$$
            \lambda F(1)+\bar\lambda F(-1)-2 V_\infty .
$$
It kills the constant and the first power of Euclidean time since
$\int (-is)((a f+d f')*h)(s)\,ds=i d$. All remaining nonconstant terms cost $C u^2$ times allowed columns of (224). The adjoint fields give the same single insertion on the common domain because the test functions are real.

At order $k$ in occupied columns expose the ordinary columns first, then the cancelling ones in random order. Put $g(r)=\min(1,\log^C(2+k)/r^\sigma)$ as in (224) and $v=\sqrt{k/M}$. Bound each $g(d_i)$ by $v\max(1,g(d_i)/v)$. A nearest neighbour is earlier with probability at least half, so Jensen bounds the product by the average with each maximum squared and the distance taken only to earlier points. Use $g(\infty)=0$. For each such column, summing its bound at fixed earlier points costs at most
$$
       u\left(Mv+v^{-1} k\sum_{y\in\mathbb Z^3\setminus\{0\}}g(|y|)^2\right)
                          \le C\sqrt{K k}\log^C(2+k)
$$
since $2\sigma>3$. Sum in reverse order. The ordinary columns cost $C K$ each. The order one term costs $C K$ by centring, and the contribution at $k\ge2$ is bounded by
$$
               \frac{(C K+C\sqrt{Kk}\log^C(2+k))^k}{k!}.
$$
For $K\le1$ the sum is $O(K)$ by the factorial. For $K>1$, above $k=C'K\log^{C'}(2+K)$ the terms are at most $2^{-k}$ by increasing $C'$. Below that threshold replace $\log(2+k)$ by $C''\log(2+K)$ and use $(x+y)^k\le 2^k(x^k+y^k)$ and Cauchy–Schwarz with geometric weights to sum the terms with denominator $\sqrt{k!}$. This proves (223) by (226).

In (222) we have $K=O_g(|z|^2/\log n)$ and the first sum of (223) costs $O_g(|z|^2)$ on counting shells. The local bound on larger circles sums the coefficient limits. Thus even the full Wilson product at this normalisation sees the scalar atom. A continuous spectrum reaching zero without an atom gives the limit one as well.

**Two separated planes.** Let $B_n(z)$ denote the product in (222), $J=\int_{[0,1]^2}g^2$, and let $\tau_h$ translate by $h$ cell units in Euclidean time. Uniformly for integers $1\le h\le n$ and $z$ in compact subsets of $\mathbb C$,
$$
 \frac{\mathcal W_\xi[B_n(z)\,\tau_h B_n(z)]}
      {\mathcal W_\xi[B_n(z)]^2}
       =\exp\left(2\pi c J z^2\frac{\log(n/h)}{\log n}\right)+o(1).
                                                                    \tag{227}
$$
Rotate time into direction one, leaving both squares fixed in orientation. The combined support lies in a single spatial layer. Its row sums for (223) still cost $C\log n$, since each projected site occurs at most twice. Thus it again suffices to sum the pair contributions.

In the proof of (222) the leaf and pair bounds are unchanged up to constants, counting the point with the same planar projection separately. Exclude nearby first points using projected distance, and use full distance for the pair lengths. The excluded ranges cost the same by the ball counts, uniformly in $h$. The separating direction and the reflection proof then work unchanged. For a pair on different planes the sum over planar offsets $y$ uses
$$
          \sum_{|y|\le n}\frac1{h^2+|y|^2}=2\pi\log(n/h)+O(1)
$$
uniformly by integral comparison. The boundary and weight errors are as in (222). Summing the independent pairings cancels the two within-plane contributions against the denominator, which stays away from zero on compact sets by (222). This proves (227).

For real $z$ the ratio minus one is a connected correlation divided by the squared mean. At $h=\lfloor n^\alpha\rfloor$, $0<\alpha<1$, it tends to $\exp(2\pi c J z^2(1-\alpha))-1$. For a positive gap $\mu$ in cell units it is at most its value at $h=1$ times $e^{-\mu(h-1)}$ by reflection and the spectral theorem applied to the centred word at distance $1/2$ from the cut. The value at one is uniformly bounded by (227). The existing inverse-square estimate allows the nonzero limit when $c>0$, since the words grow with $n$. When $c=0$ the error in (227) gives no exponential rate.

In particular fix real $z\ne0$, $J>0$ and take $n_0$ large enough that the means are nonzero. Write $R_n(h)$ for the ratio in (227) minus one. Then
$$
         \lim_{H\to\infty}\ \sup_{n\ge n_0,\ h\ge H} R_n(h)
                       =\exp(2\pi c J z^2)-1 .                    \tag{228}
$$
Indeed $0\le R_n(h)\le R_n(1)$ for real $h\ge1$ by the same spectral representation. For $n$ above a sufficiently large fixed threshold, (227) at one thus gives the upper bound to any prescribed accuracy. Below that threshold use [clustering for the finitely many words](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1522). For the lower bound let $n\to\infty$ at fixed $h=\lceil H\rceil$ in (227). Thus the absence of a scalar atom for this square is equivalent to uniform clustering of these normalised products.

## The unperturbed pressure and the scalar pole

Work in the cell units of (181). Use the continuum differences of the [ordinary periodic pressures](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2378), subtracting the pressure of a fixed compatible reference cube. If necessary take a common further subsequence at the fixed periods, including the finite arrays used below. Write $p_{\rm per}(T)$ for this relative pressure per unit volume and $W_T$ for the periodic expectation. Thus $p_{\rm per}(T)$ decreases to a finite limit $p_{\rm per}(\infty)$ by the trace comparison and bounded spread. Take the cell side to be a sufficiently large compatible length, so the periods in these units are $T=2n$, $n=L^j$. Put
$$
                D(T)=T^4\big(p_{\rm per}(T)-p_{\rm per}(\infty)\big).
$$
For the centred square of (222) we have
$$
                  c>0\quad\Longrightarrow\quad
                  \lim_{j\to\infty}D(2L^j)=\infty .                \tag{229}
$$
The conclusion holds if even one selected state of the given periodic limit has this atom. The estimate uses no perturbation of the action in the definition of $D$.

**Imaginary sources on the torus.** For every fixed $A$, uniformly in real $|b_x|\le A T^{-3}$ on the unit cells of the torus,
$$
             \left|W_T\prod_x(1+i b_x F_x)\right|\le 1+o_A(1).
                                                                    \tag{230}
$$
The centring throughout is the selected mean. By mixed reflected Hölder it suffices to place the same $b$ at every site with the sign $(-1)^{\sum x_i}$, indexing cells from zero. Indeed the single-cell root is the $T^4$th root of this alternating product by conjugation and the reflection symmetry of the square. The weights at omitted sites are zero.

As in (138) set the moment to zero on coinciding cells. In the ordered series for the alternating product, summation by parts inserts $2^{-4}\Delta_0^4$ in every argument without changing the sum, by evenness of the period. Take $r=T^{1/3}$. In a tuple of $k$ anchors let $l$ be the number at periodic distance greater than $r$ from all other anchors. The differenced moment costs at most
$$
                              C^k r^{-4l}.                         \tag{231}
$$
We give details of the radius of continuation on a finite period, since the infinite-volume estimate alone would not imply (231).

In the $l$ indicated differences replace the time shifts $a=0,\ldots,4$ by $az$. Expand the other differences at their actual integer translates, dropping terms where fixed entries coincide. At a crossing of real times involving a moving point in $|z|<c_0 r$, the spatial separation on the torus is at least $r/2$ and the imaginary difference at most $4c_0r$. Here $c_0$ is sufficiently small. Off real-part ties the ordered trace bound at minimum cyclic gap $s$ is $\exp(C k(1+s^{-4}))$. Indeed enclose each layer in a compatible interval of width comparable to $\min(s,1)$ with free margins. Imaginary powers in the gaps are contractions. Use [trace Hölder and the transverse reflections](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1158) before shortening, then the [width estimate on a fixed cube](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285) for each occupied column. The pressure cost per column is bounded independently of $T$. This includes a merged layer at one common complex time. The ordered interpolation passes to $W_T$ by normality and the real values on the dense translation set.

For an adjacent crossing of two such points the real crossing identity used in (146) holds on a time disc of radius $c_1 r$, with no uniform height needed at this stage. Indeed take the [independent translation construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3667) with its length $q$ a compatible power comparable to a small fixed multiple of $r$ and the cell $Lb$ a fixed large power multiple of $q$. Arrange $Lb<r/20$ and $2Lb$ dividing $T$. The support and a displacement window of size $c_1r$ fit within $g/(10L)$ there, with $g=q/L^2$. The final two-copy kernel has free margins proportional to $q$ in each of the four directions. Thus the one-variable strips and the smaller Chebyshev neighbourhood in that proof have radii proportional to $q$ by rescaling the translation parameters by $q$. The constants bounding the kernels may depend on the period and on $q$. The [reflected difference argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3730) therefore gives $C_{T,r} m!(C/r)^m$ for a derivative of order $m$ in the moving cell. Choose the origin to put the first point in the prescribed window. The spatial faces can pass halfway between successive unit sites since the large cell width is integral and the window grows proportionally to $r$. The second point is in a different spatial cell and need only avoid the faces. Place the remaining times in their cyclic order in a distant open interval, avoiding all faces. The mixed bound, with the fixed lists in the other cells, gives the real crossing identity by the Taylor argument there.

As in (146), integrate the relative imaginary time against Gevrey test functions inside this window. The two ordered boundary values agree first on the real open set just constructed, hence on the connected strict cyclic ordering of the other times by holomorphy. Use a seam in a free gap, changing the seam by trace cyclicity. This extends the identity to every required adjacent crossing, taking a fixed small window for ties among spatially distinct fixed sites. Smoothing all variables and removing the smoothing as in (124) gives the joint continuation at multiple ties. In this qualitative step the number of variables is fixed. Take $c_0$ sufficiently small for all the moving differences to fit the windows.

On the line of the parameter $z$, merge identical layers. In any unit disc there are only boundedly many crossing lines, since the slopes are integers from zero to four and the intercepts are integers modulo $T$. Off them the ordered bound for $k^{-1}\log^+$ costs $C(1+d^{-4})$ at distance $d$ from the lines truncated at one. The local subharmonic estimate of (124) now bounds the product by $C^k$ on a smaller disc of radius comparable to $r$. The summed differences vanish to order $4l$ at zero by the joint Taylor expansion. This proves (231) as in (123).

For the sum, each isolated anchor costs $C |b| r^{-4}$. Join the others at distance at most $r$. A component of $s\ge2$ labelled points including a prescribed root has at most $s^{s-2}(C r^4)^{s-1}$ placements per root position by a spanning tree, allowing repeats. Drop separation between components and sum the exponential series with its factorials. The absolute sum above the empty term is at most
$$
       \exp\big(C T^4(|b|r^{-4}+|b|^2 r^4)\big)-1=o_A(1),
$$
since $|b|r^4=o(1)$. This proves (230).

**Averages of the imaginary sources.** Put $w(t)=e^{-t}\mathbf1_{[0,1]}(t)/(1-e^{-1})$ and let $\rho$ be the density of the difference of two independent variables with this density. Its Fourier transform satisfies
$$
             1\ge f(y)=\frac{|1-e^{-1+iy}|^2}
                            {(1-e^{-1})^2(1+y^2)}
                             \ge (1+y^2)^{-1}.
$$
For a block $B$ of $n^4$ sites and real $a$ form
$$
        G_{B,a}=\int_{-1}^1 \rho(t)e^{-ita}
                    \prod_{x\in B}(1+i t n^{-3} F_x)\,dt .
$$
This is a finite real linear combination of disjoint lists. It is invariant under each reflection of the block. Denote by $J_n(a)$ the expectation of its sixteen reflected copies on the torus of side $2n$. Then
$$
            J_n(a)\ge0,\qquad
            \int J_n(a)\,\frac{e^{-a^2/(2M^2)}}{\sqrt{2\pi}M}\,da
                          \le (1+o(1))\,C/M \qquad (M\ge1).         \tag{232}
$$
Positivity follows by reflection. In the integral use the sixteen independent frequencies. Averaging over $a$ gives $\exp(-M^2(\sum t_i)^2/2)$, and (230) with $A=8$ bounds the remaining expectation. Integrate one frequency using the bounded density. This step uses no pointwise positivity of a sharp Wilson product.

For $R^4$ adjacent blocks arranged in a cube the shortening inequality gives
$$
   \left|\mathcal W_\xi\prod_B G_{B,a}\right|
                 \le \big(e^{D(2n)}J_n(a)\big)^{R^4/16}.           \tag{233}
$$
Indeed in one layer of blocks repeat the [interval power argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1151) with time width $n$, and after time Hölder split the three spatial directions into individual blocks. Empty blocks cost one. Shorten each repeated occupied block to side $2n$ by [the trace comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740). Its pressure cost in the logarithm is $n^4(p_{\rm per}(2n)-p_{\rm per}(\infty))=D(2n)/16$. The two exterior words in the power argument cost a fixed factor lost on taking roots. The norm bound passes to each selected state by [compression](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). Compose the $R$ layers. All these bounds are at fixed $n,R,a$.

Suppose $c>0$. For fixed $R,a$, (181) gives
$$
           \lim_{n\to\infty}\mathcal W_\xi\prod_B G_{B,a}
                     =\mathbb E\prod_B f(X_B-a),                   \tag{234}
$$
where $X$ is a centred Gaussian vector indexed by the unit cubes $B$ of $[0,R]^4$, with covariance
$$
             C_{BB'}=c\int_B\int_{B'} |x-y|^{-2}\,dx\,dy .
$$
Indeed the frequencies lie in a compact set at fixed $R$, and the covariance sums converge by local integrability and counting shells. The same conclusion holds for any convergent sequence of $a$.

A constant shift $a$ of this vector costs at most $C_0 a^2 R^2/c$ in relative entropy. To see this, for real coefficients $v_B$ put $v=\sum_B v_B\mathbf1_B$ and let $\chi_R(x)=\chi(x/R)$ for a smooth compactly supported function equal to one on the unit cube. Then
$$
     \left|\sum v_B\right|^2
         \le \|\nabla\chi_R\|_2^2\,\langle v,(-\Delta)^{-1}v\rangle
         =\frac{R^2\|\nabla\chi\|_2^2}{4\pi^2 c}\,v^t C v .
$$
The inverse Laplacian has kernel $1/(4\pi^2|x|^2)$, so $C$ is positive definite. Taking the supremum gives the bound on $a^2\mathbf1^t C^{-1}\mathbf1/2$. Change to the shifted Gaussian law and apply Jensen to the logarithm, including the density ratio. Since $-\log f(y)\le y^2$,
$$
        \mathbb E\prod_B f(X_B-a)
           \ge \exp\big(-C_{BB}R^4-C_0 a^2R^2/c\big).
$$
Take the lower limit in (233) at fixed $a,R$, then let $R\to\infty$. We obtain
$$
            \liminf_{n\to\infty} e^{D(2n)}J_n(a)
                         \ge e^{-16 C_{BB}}\qquad(a\in\mathbb R).
$$
If $D(2n)$ were bounded on a subsequence, Fatou's lemma in (232) on that subsequence would bound a fixed positive number by $C/M$ for every $M$. This proves (229).

**The invariant sector.** Use the continuum rectangular limits and momentum decomposition of [(68an.273)–(68an.278)](LATTICE_MASS_GAP.md#L8943) on a common further subsequence. Subtract the infinite-volume pressure and write $p$ for the resulting rectangular pressure, so $D(R)=R^4p(R,R,R,R)$ also at intervening lengths. On the spatial cube of side $R$ write $F(t)$ for the transfer trace in vacuum units and $F_0(t)$ for its restriction to zero momentum, invariant under signed spatial permutations and the three electric centre transformations, as in [(68an.282)](LATTICE_MASS_GAP.md#L9090). In this paragraph put
$$
        A(R)=2\log F(R/2)-\log F(R),\qquad
        A_0(R)=2\log F_0(R/2)-\log F_0(R).
$$
Then
$$
 \begin{aligned}
     D(R)&\le15 A(R),\\
     |A(R)-A_0(R)|&\le C+6\log(1+A(R/2)).                         \tag{235}
 \end{aligned}
$$
In particular $c>0$ forces $A(R)\to\infty$ at the periods in (229), and $A_0(R)/A(R)\to1$ along their successive maxima of $D$. Hence a uniform bound on $A_0$ there would exclude the scalar pole.

Indeed $A(R)=R^4(p(R/2,R,R,R)-p(R,R,R,R))$. Lengthen the four sides one at a time from $R$ to $S>R$. At fixed transverse lengths the drop in pressure on lengthening from $R$ to $S$ is at most the drop from $R/2$ to $R$, by writing the log trace as an affine term proportional to time plus the nonnegative decreasing log trace in vacuum units. Thus if $d$ is the cumulative drop multiplied by $R^4$, the next drop in these units is at most $A(R)+d$ by shortening the other lengths to $R$. Four steps and $S\to\infty$ give the first inequality.

Set $B=A(R/2)$. Then $A(R)\le16D(R/2)\le240B$ and
$$
           \log F(R/4)\le (R^4/4)p(R/4,R/2,R/2,R/2)
                         =4(D(R/2)+B)\le64 B.
$$
Here we used that $\log F(t)$ is the four-volume times the pressure drop on sending the time period to infinity. Hence for $t=R/2,R$ the trace at excitation energies $\varepsilon>C_1(1+B)/R$ is at most $\exp(64 B-C_1(1+B)/4)<1/2$ for fixed large $C_1$.

In (68an.278) take spatial period $R$, both spectators $R$, and $h=R/2$. The energy $E$ there is $\varepsilon-g(R)$ with $g(R)\ge0$. In each momentum component $p_i$ this gives
$$
        3R |p_i|\le5R\varepsilon+4R g(R/2),
        \qquad 2R g(R/2)\le D(R)+A(R).
$$
The last bound follows by shortening the infinite direction to $R$ and discarding the nonnegative subtracted pressure. Thus at least half the trace is on at most $C(1+B)^3$ momentum triples, since $R p_i\in 2\pi\mathbb Z$. By positivity of the trace at real translations each momentum weight is at most the zero weight. The remaining finite symmetry average retains at least $1/(48\cdot8)$ of that weight by the same positive trace argument as in (68an.282). Consequently $1\le F(t)/F_0(t)\le C(1+B)^3$. Substitution proves (235).

At a successive maximum at $R=2L^j$ take a fixed $l$ with $L^l\ge4$. For $j\ge l$, monotonicity gives
$$
       B\le16D(R/4)\le16(L^l/4)^4 D(R/L^l)\le C_L D(R).
$$
The loss in (235) is therefore $o(A(R))$ along the indicated maxima. No bound on the number of invariant states follows from the momentum comparison alone.

## A bound using only states of odd momentum

There is an upper bound for the pressure in (229) which removes all zero momentum states from the positive terms. Work with the same continuum rectangular limit. Put $J(t,l,b,d)=tlbd\,p(t,l,b,d)$, with the infinite-volume pressure subtracted, and use $s=\sqrt2$. For time $t$ and spatial periods $2t,b,d$ let $u(t;b,d)$ be the fraction of the trace on states whose momentum in the direction of length $2t$ is $\pi k/t$ with $k$ odd. Define
$$
 \begin{aligned}
  \delta(t;b,d)&=-\log(1-2u(t;b,d)),\\
  K(t;l,b,d)&=2J(t/2,l,b,d)+J(2t,l,b,d)-3J(t,l,b,d).
 \end{aligned}
$$
Then
$$
   \delta(t;b,d)=J(t,2t,b,d)-J(st,st,b,d)\ge0,
                  \qquad K(t;l,b,d)\ge0 .                        \tag{236}
$$
Indeed insertion of translation by $t$ in the trace multiplies its terms by $(-1)^k$. The two generators $(t,t),(0,2t)$ of the shifted period lattice can be replaced by $(t,t),(-t,t)$, orthogonal and of equal length $st$. Use the [real change of generators](LATTICE_MASS_GAP.md#L8941) and the same volume subtraction. In particular the shifted trace is strictly positive. For $K$ use convexity of the log trace in time. Equivalently, with excitation energy $\varepsilon$ under the trace weights at time $t$,
$$
           K=2\log\mathbb E_t e^{t\varepsilon/2}
                  +\log\mathbb E_t e^{-t\varepsilon}.
$$

Set $r_j=s^j r_0$, $X_j=D(r_j)$, $Y_j=J(r_j,r_j,r_{j+1},r_{j+1})$. At $r=r_j$ put
$$
 \begin{aligned}
   U_j&=2\delta(r/2;r,r)+\delta(r;r,r),\\
   V_j&=2\delta(r/2;sr,sr)+2\delta(r/s;r/s,sr)
                             +2\delta(r/s;r,r)+\delta(r;sr,sr),\\
   K_j&=K(r;r,r,r),\qquad L_j=K(r;r,sr,sr),\\
   B_j&=3(U_j-K_j)+2(V_{j-1}-L_{j-1})+V_j-L_j .
 \end{aligned}
$$
For $j\ge1$ we obtain the exact difference
$$
        (4X_j-X_{j+1})-(4X_{j-1}-X_j)=B_j .                        \tag{237}
$$
Indeed (236) gives
$$
   3X_j=2Y_{j-1}+Y_j+U_j-K_j,\qquad
   3Y_j=2X_j+X_{j+1}+V_j-L_j .
$$
For the shorter time in the second equality first replace $r/2,r$ by $r/s,r/s$, then pair each of these lengths with $sr$, obtaining four sides $r$. For the longer time replace $r,2r$ by $sr,sr$. Substitution gives (237).

Consequently, with $H_0=4X_0-X_1$,
$$
       D(r_j)\le \frac{H_0}{3}+
          \sum_{i\ge1}\frac{4^{-(i-j)_+}}{3}
                (3U_i+2V_{i-1}+V_i),\qquad j\ge0.                 \tag{238}
$$
To see this, $4X_k-X_{k+1}\ge0$ by pressure monotonicity and $4^{-k} X_k\to0$. Sum (237) through $k$, drop the nonpositive terms and sum with weights $4^{j-k-1}$ for $k\ge j$. The series converges by the pressure estimate $p=O(1/r)$ at comparable lengths.

In particular if the sum over $j\ge0$ of the six fractions in $U_j,V_j$ is finite, $D$ is bounded and (229) excludes the scalar atom. Indeed $\delta\le4u$ for $u\le1/4$, and monotonicity bounds $D(R)$ between consecutive lengths by $4 D(r_j)$ for $r_j\le R\le r_{j+1}$. A uniform bound on these fractions strictly below $1/2$ gives $D(R)=O(1+\log(R/r_0))$ for $R\ge r_0$. Both implications concern the full pressure, including the invariant sector.

**How low the invariant energies must be.** Set
$$
       C_3(R)=R^4p(\infty,R,R,R),\qquad
       m(R)=C_3(R)-\tfrac14 R D'(R).
$$
Let $N_0(R,L)$ count invariant states of (235), with multiplicities, at excitation energies at most $L/R$. For $0<a\le1$ and $Q=C(1+C_3(R/2)+m(R))^3$ with an absolute constant sufficiently large,
$$
  D(R)\le C_3(R)+a m(R)+\log(2Q)
         +\log N_0\big(R,m(R)+a^{-1}\log(2Q)\big).               \tag{239}
$$
In particular at a maximum over a continuous interval of side lengths ending at $R$, one may replace $m(R)$ everywhere on the right by $C_3(R)$. This also applies at interior maxima. Thus if $C_3$ is bounded at large sizes, an unbounded $D$ requires unbounded multiplicity in the invariant sector below $C/R$ with a fixed $C$.

Indeed $\log F(R)=D(R)-C_3(R)$. By symmetry the partial time derivative of $J$ at the cube is $D'(R)/4$, so $m(R)$ is exactly the mean of $R\varepsilon$ at time $R$. The differentiability follows from the rectangular trace bounds and separate continuation as in [(68an.271)](LATTICE_MASS_GAP.md#L8912). At time $(1+a)R$ this mean can only decrease. At least half the trace therefore lies at $R\varepsilon\le 2m(R)$. In the momentum bound in (235) use
$$
         Rg(R/2)\le (R^4/2)p(\infty,R/2,R,R)
                                      \le 8 C_3(R/2).
$$
Thus at most $C(1+C_3(R/2)+m(R))^3$ momentum triples suffice for half the trace. The same positive symmetry average gives $F_0((1+a)R)\ge F((1+a)R)/Q$. Jensen gives $F((1+a)R)\ge e^{-a m(R)} F(R)$. Above $R\varepsilon=L$ the contribution is at most $e^{-aL} F(R)$. With $L=m(R)+a^{-1}\log(2Q)$ this discards at most half the lower bound. Each remaining weight is at most one. This proves (239).

There is a complementary lower bound on energies entering (236). Keep the periods $2t,b,d$ and put $h=2\lambda t$ for $0<\lambda<1$. For every state with momentum $\pi k/t$ in the first direction,
$$
  t\varepsilon\ \ge\
       \pi |k|\frac{1-\lambda^2}{1+\lambda^2}
          -\frac{h\,g(h)}{1+\lambda^2}+t g(2t).                  \tag{240}
$$
This is (68an.278) before bounding the vacuum terms, with the same spectators $b,d$. When $h\le\min(b,d)$, $h g(h)\le b d\, C_3(h)/h^2$ by monotonicity. In particular if $C_3(r)\to0$, the lower limit of $t\varepsilon$ on the odd states in all the terms of (238) is at least $\pi$. Take fixed small $\lambda$ first, then send it to zero. This separates those contributions from states with $t\varepsilon\to0$. The estimate leaves their total thermal weights open.

## From the pressure to a gap with several leading states

Here is a sufficient condition for a gap in the whole continuum reflection space. It allows the leading transfer eigenvalues to split at finite volume. With the same bulk subtraction as in (235), suppose
$$
               \sup_{R\ge R_0}D(R)<\infty,\qquad
                         C_3(R)\longrightarrow0 .                 \tag{241}
$$
Then for an integer $m\ge1$ and $\gamma>0$, uniformly on $1\le a_i\le12$,
$$
             \exp J(R\mathbf a)=m+O(e^{-\gamma R}).               \tag{242}
$$
The spectrum in every selected state avoids a common interval $(0,\mu)$ with $\mu>0$. We first prove (242) and then pass to the Wilson functions.

For each choice of time the relative partition function $Z=\exp J$ is a sum of exponentials with integral multiplicities. The largest weight at time $R$ with cubical space of side $R$ is $e^{C_3(R)}$, since the limiting log slope in time is the pressure with that period sent to infinity times the spatial volume. These facts use the [continuum trace construction](LATTICE_MASS_GAP.md#L9038). More explicitly the positive time traces bound the counts on compact energy intervals and a trace at half time controls the upper tail. The limiting measures therefore retain their integer counts. The slope at infinity is the negative of the lowest energy in the bulk subtraction.

**First convergence.** At a cube, $R D'(R)/4=C_3(R)-m(R)$ by (239). If $\liminf D<\limsup D$, choose a strictly intermediate value $v$ with $e^v$ nonintegral and arbitrarily late upward crossings. At each such crossing $0\le m(R)\le C_3(R)\to0$. For the excitation weights $w_i=e^{-R\varepsilon_i}$,
$$
       \sum_i w_i\to e^v,\qquad
       \sum_i w_i(1-w_i)\le\sum_i w_i R\varepsilon_i
                                  =m(R)\sum_i w_i\to0 .
$$
Rounding to the nearest integer now contradicts the choice of $v$. Hence $D$ converges. For a rectangle with sides in $[R,AR]$ the partial log partition derivative in any length is bounded above by its limiting slope, at most $A^3 C_3(R)/R$ by pressure monotonicity. Increase lengths from the smaller cube and then to the larger one. Thus $J$ converges to the same limit on every fixed compact range of ratios.

**Three time lengths.** Fix three spatial lengths in $[R,12R]$ and write $q_i$ for the weights at time $R$ including the bulk subtraction. Then
$$
    \sum_i q_i(q_i-1)^2=Z(R)-2Z(2R)+Z(3R)\longrightarrow0 .         \tag{243}
$$
Here only the time argument is displayed. The mass below $1/2$ tends to zero, and all weights above it tend uniformly to one. Their count is bounded, so the common limit of $Z$ is a positive integer $m$. This argument is uniform in the spatial lengths.

Let $h(R)=\sup_{1\le a_i\le12}|Z(R\mathbf a)-m|$. The $m$ leading weights satisfy
$$
   \sum_{i>m}q_i+\sum_{i\le m}(q_i-1)^2+
          \left|\sum_{i\le m}(q_i-1)\right|\le C h(R).
$$
Use (243) and the trace at time $R$. In particular $Z(tR)-m=O(h(R))$ for $1\le t\le24$ by Taylor expansion at one. This enlarges the range of one length. Repeat in each of the four directions to obtain the same order on $[1,24]^4$. At every step only the preceding three trace bounds are required.

For $2\le t\le24$ we have the stronger estimate
$$
       Z(tR)-m=\sum_{a=1}^3 {t\choose a}
                         \sum_{i\le m}(q_i-1)^a + O(h(R)^2).
$$
Indeed the omitted tail costs at most $(\sum_{i>m}q_i)^2$ and the fourth powers have the same bound in order by (243). The polynomial has zero constant term. Interpolate separately in each variable on three fixed distinct nodes in $[2,12]$, in the span of $t,t^2,t^3$. These interpolation operators have bounded norm on $[2,24]$. Telescoping the four errors gives
$$
      Z(R\mathbf a)-m=P_R(\mathbf a)+O(h(R)^2),\qquad
                       2\le a_i\le24 ,
$$
where every monomial in $P_R$ has degree between one and three in **each** variable.

**Overlapping rectangles.** Write $c_\alpha(R)$ for these coefficients. Comparing $P_R(2\mathbf a)$ and $P_{2R}(\mathbf a)$ on $[2,12]^4$ and using equivalence of norms in this fixed polynomial space gives
$$
    |2^{|\alpha|}c_\alpha(R)-c_\alpha(2R)|
                       \le C(h(R)^2+h(2R)^2).
$$
The coefficients tend to zero by the interpolation formula. For $H(R)=\sup_{r\ge R}h(r)$ iterate towards larger sizes with multiplier $2^{-|\alpha|}\le1/16$. This gives $|c_\alpha(R)|\le C H(R)^2$. Evaluate on $2[1,12]^4$ and take the supremum to get
$$
                              H(2R)\le C H(R)^2.                   \tag{244}
$$
Starting at $R_1$ with $CH(R_1)<1$ proves (242).

**Passage to the physical spectrum.** On a spatial cube of side $R$ use excitation energies and let $P_R$ project on the first $m$ states. By (242)–(243), at time $R$ the sum of the remaining weights is $O(e^{-\gamma R})$ and the leading weights before division by the largest differ from one by $O(e^{-\gamma R/2})$. Thus for all sufficiently large $R$ the remaining excitation energies are at least $\mu=\gamma/2$. At time $R/2$ the same argument started at size $R/2$ bounds the sum of the remaining weights by $O(e^{-\gamma R/2})$. Consequently the vacuum-normalised transfer $T_R$ satisfies
$$
 \sup_{R/2\le t\le R}\|T_R(t)-P_R\|_1=o(1),\qquad
 \|T_R(t)(1-P_R)\|\le e^{-\mu t}\quad(t>0).                       \tag{245}
$$

Let $Y$ be a linear combination of lists supported strictly between zero and a fixed compatible time $b$. Its interval insertion $A_R$ in vacuum units has norm bounded independently of large compatible $R$. Indeed the [time Hölder estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1158) with the transverse reflections and shortening gives $\|A_R\|_{R/b}\le C_Y F(R)^{b/R}$, and $F(R)\to m$. For the two insertions the normalised trace has numerator
$$
        \operatorname{Tr}\big(A_R^*T_R(t) A_R T_R(R-2b-t)\big)
$$
and denominator $F(R)$. These estimates can be used directly in the defining limits of the traces. At fixed $R$ first pass the eigenvalue sums and the first $m$ eigenvalues to the limit, controlling tails by a shorter positive time. The insertion norm enters only through its upper bound. Hence the trace comparisons require no convergence of individual eigenvectors or of the insertion matrices. The two free intervals can first be taken on the dense compatible set.

At fixed $t>0$, replace the last transfer by $P_R$ at cost $o(1)$ by (245), then the first by $P_R$ at cost $C_Y' e^{-\mu t}+o(1)$. The resulting expression is independent of $t$. Comparing two fixed times, taking the given periodic limit and then sending the larger time to infinity gives
$$
  \langle [Y],T(t)(1-P)[Y]\rangle\le C_Y' e^{-\mu t},
                   \qquad P=\mathbf1_{\{0\}}(H).
$$
Here the time gap between $Y$ and its reflected copy is $t$. Continuity removes the restriction on $t$. The spectral theorem and density exclude $(0,\mu)$ in the periodic reconstruction. For each $Y$ its spectral measure there is the $\rho$-average of the selected measures by the mixture formula and uniqueness of Laplace transforms. The integrals against continuous functions compactly supported in $(0,\mu)$ depend continuously on $\xi$, by polynomial approximation in $e^{-E}$ and [continuity of the compressed observables](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1574). Full support gives the same exclusion in every selected state. This proves the gap under (241) without any identification of the $m$ leading states.

**An inverse logarithm suffices.** For the pressure with one infinite direction it suffices that
$$
          \limsup_{R\to\infty} C_3(R)\log R<1/4 .                  \tag{246}
$$
Indeed $R D'(R)\le 4 C_3(R)$ gives $e^{D(R)}=O((\log R)^\alpha)$ for some $0<\alpha<1$. At any upward crossing,
$$
   \operatorname{dist}(e^{D(R)},\mathbb Z)
     \le e^{D(R)} C_3(R)+2e^{D(R)-C_3(R)}m(R)=o(1)
$$
by the rounding estimate before (243). An unbounded $D$ would have arbitrarily late upward crossings of half integers by $e^D$. This proves (241).

There is also a criterion using just the six odd momentum fractions. Write $u_j^*$ for their maximum in $U_j,V_j$. Then
$$
       \limsup_{j\to\infty} j u_j^*<1/20
                 \quad\Longrightarrow\quad\text{a positive gap}.   \tag{247}
$$
In particular no summability in $j$ is needed. Choose $\eta<1/20$ strictly above the upper limit. The positive part of the expression for $B_j$ before subtraction is bounded by $(60\eta+o(1))/j$ since the coefficient sums in $U_j,V_j$ are three and seven. With $\Delta_j=X_j-X_{j-1}$, (237) gives
$$
   \Delta_j=\sum_{k\ge j}4^{j-k-1} B_k
                        \le (20\eta+o(1))/j .
$$
The boundary term vanishes since $4^{-j}X_j\to0$. Hence $e^{X_j}=O(j^\alpha)$ for some $\alpha<1$.

Whenever $\Delta_j\ge0$ we have $\Delta_{j+1}\ge-O(1/j)$ by (237). Then $3K_j+2L_{j-1}+L_j=O(1/j)$ since $B_j=4\Delta_j-\Delta_{j+1}\ge-O(1/j)$. The two identities preceding (238) give $Y_j,Y_{j-1}=X_j+O(1/j)$ and (236) gives
$$
       J(r_j/2,r_j,r_j,r_j),\ J(2r_j,r_j,r_j,r_j)
                                  =X_j+O(1/j).
$$
With $q_i$ the weights at time $r_j$, write $z_i=\sqrt{q_i}$. We obtain
$$
       \sum_i z_i(z_i-1)^2(z_i+2)
          =\sum_i(z_i^4-3z_i^2+2z_i)=O(e^{X_j}/j).
$$
For $z_i<1/2$ this controls their sum, and for $z_i\ge1/2$ it controls $\sum(z_i-1)^2$. Since $\sum_i(2z_i-z_i^2)=e^{X_j}+O(e^{X_j}/j)$ and $2z-z^2=1-(z-1)^2$, the distance of $e^{X_j}$ to an integer is $o(1)$ at these steps. Also its positive increments are $O(j^{\alpha-1})$. Thus it cannot cross arbitrarily large half integers upwards, nor cross any fixed noninteger value upwards infinitely often. It converges to a finite limit.

Now $\Delta_j\to0$ at all steps and (237) forces all three nonnegative defects $K_j,L_{j-1},L_j$ to tend to zero. The preceding trace comparison therefore holds with $o(1)$ at all steps. The largest $q_i=e^{C_3(r_j)}\ge1$ tends to one by the same polynomial estimate. Monotonicity between consecutive lengths gives (241), proving (247).

The available bounds do not yet prove (246) or (247) for the Wilson action. In (247) the positive terms concern nonzero momentum alone, and (245) handles continuous spectral weight as well as atoms.

## Momentum transfer on a finite spatial torus

Fix the spatial periods $\ell,b,d$ and use the continuum trace representation of (235) in vacuum units. Write $\varepsilon_i\ge0$ for excitation energies, $p_i\in(2\pi/\ell)\mathbb Z$ for momenta along $\ell$, and $H,P$ for their operators here. We use the direction of [Gérard and Jäkel's cylinder argument](https://arxiv.org/abs/math-ph/0609088) in reverse. The [spectrum condition in Proposition VI.1 of Jaffe, Jäkel and Martinez](https://arxiv.org/abs/1302.5935) is for a scalar model. We give the estimate for the matrix elements available from the Wilson measure.

Use a bounded insertion in a time interval of fixed width, supported in an arc of length strictly less than $\ell/4$ in the chosen spatial direction. There is no restriction on the two other coordinates. Take the interval operator $A$ in vacuum units. Allow common limits of matrix elements in the finite energy spaces, using the same insertion for all choices of the free times. For the von Neumann algebra $\mathcal A$ generated by these operators and their translates under time and spatial translations, we have
$$
        A\in\mathcal A,\quad A_{ij}\ne0
               \quad\Longrightarrow\quad
            |p_i-p_j|\le \varepsilon_i+\varepsilon_j .             \tag{248}
$$
In particular $H\ge |P|$ on the closed subspace generated by $\mathcal A$ from any zero-momentum vacuum. The estimate also applies to operators of compact Wilson lists with positive margins inside sufficiently small cells, as detailed below.

**Two choices of time.** First take a single insertion and bound its absolute value by one. Write $w$ for its temporal width. On a time circle of length $2(w+T)$ use the insertion and its reflected adjoint separated by two free intervals of length $T$. Translate one of them by $y$ along the spatial circle. The expectation multiplied by the vacuum-normalised unmarked trace is
$$
   C_T(y)=\sum_{i,j}e^{-T(\varepsilon_i+\varepsilon_j)}
                        e^{iy(p_i-p_j)}|A_{ij}|^2 .                \tag{249}
$$
There is no centring. This is the limit of [(68an.281)](LATTICE_MASS_GAP.md#L9066). Indeed the operator norms in vacuum units are at most one by kernel domination, and the traces at half the free time bound the energy tails. One may first use the countable cyclic translations, with the simultaneous energy and translation projections used in (68an.282). On each bounded energy space there are finitely many states. Choose bases along a common subsequence and take matrix element limits there. The joint translation labels are ordinary integers by continuity of the shifted traces and positivity of their Fourier coefficients, as in [(68an.300)](LATTICE_MASS_GAP.md#L9396). For a countable family the same choice works for all products separated by positive heat times, by inserting the energy projections in each gap.

By (68an.278), for every $\eta>0$,
$$
                 |p_i|\le (1+\eta)\varepsilon_i+C_{\eta,\ell,b,d}.
$$
Indeed take the comparison length sufficiently small at these fixed periods. Thus (249) is holomorphic for $|\operatorname{Im}y|<T$. The following second bound matters even when $T$ grows:
$$
       |C_T(y)|\le\operatorname{Tr}\exp(-2(w+T)H),
       \qquad \ell/4<\operatorname{Re}y<3\ell/4,\quad
                                  |\operatorname{Im}y|<T.          \tag{250}
$$
Use $\ell$ as the time period, putting each insertion in an interval of length $\ell/4$. At a complex displacement the two free transfers have opposite imaginary increments. Their Schatten norms depend only on their positive real times. In the trace inequality take exponent four for each occupied interval and exponent $\ell/s$ for a free interval of real length $s$. The fourth power of the occupied norm is the trace with four alternating reflected copies, bounded by the unmarked partition function by ordinary positivity. The reciprocals of all exponents sum to one, so the normalised trace has modulus at most one on the entire vertical strip. These inequalities pass through the ordered limits by normality on compact substrips, taking compatible lengths tending to the indicated widths with fixed support clearance. Equivalently use four equal intervals for the norm calculation throughout the common approximations. At real displacements the two trace formulas agree on the dense translations. Analytic uniqueness gives (250) after restoring the trace in the first time direction. In particular the bound stays finite as $T\to\infty$.

Fix $|v|<1$ and put $y=x-i vT$. Suppose the largest value of
$$
               v(p_i-p_j)-\varepsilon_i-\varepsilon_j
$$
on the nonzero entries is positive. It is attained on finitely many pairs by the preceding momentum estimate with $(1+\eta)|v|<1$. Divide (249) by the exponential of $T$ times this maximum and let $T\to\infty$. The sum at any fixed positive $T$ gives a summable majorant after this division. The limit is a trigonometric polynomial, nonzero at zero by positivity of its coefficients. By (250) it vanishes on the open interval $(\ell/4,3\ell/4)$, a contradiction. Taking both signs and $|v|\uparrow1$ proves (248) for a single insertion.

**Products and translates.** A word of such insertions with positive empty time intervals is itself a bounded insertion if their translated supports lie together in an arc shorter than $\ell/4$. This works on a nonempty open set of their independent spatial translation parameters. Between fixed energy and momentum eigenvectors the word is real analytic in these parameters: the free intervals give exponential decay in every intermediate energy, while the momentum bound preceding (250) permits small independent imaginary translations. Thus for a pair violating (248) the matrix element vanishes for all spatial translates. The same argument in the complex time gaps on the right half-planes, followed by strong continuity at their imaginary boundaries, gives vanishing for arbitrary real-time translates in any order. Reflected adjoints are allowed from the start. Taking the weak closure proves (248).

For Wilson lists use a compatible cell of width $a<\ell/4$ containing the list with positive margins, with the other periods sufficiently large for the cell comparison. The [bounded approximations](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539) suffice at each fixed depth. To pass to the list take the squared Hilbert–Schmidt norm of the interval error in vacuum units. This is its reflected product on time period $2a$ times the vacuum-normalised trace there. The reflected product tends to zero by the mixed cell bound and shortening to the fixed cube, taking the depth to infinity after the continuum limit. For nonintegral transverse counts use the three separate Cauchy–Schwarz cuts [after (68an.281)](LATTICE_MASS_GAP.md#L9077) with the difference intact in every copy. The unmarked trace factors at fixed lengths are finite. Thus the limiting insertion matrix lies in the algebra by norm approximation. Heat padding, where required, multiplies individual matrix elements by strictly positive factors.

**States outside the cone.** Let $C$ denote complex conjugation of transfer wavefunctions. It preserves energy, reverses momentum and preserves $\mathcal A$ by conjugating the insertions. If an eigenvector $\psi$ has $\varepsilon<|p|$, then
$$
                 \overline{\mathcal A\psi}\perp
                 \overline{\mathcal A C\psi}.                      \tag{251}
$$
Indeed apply (248) to $A^*B$ between this pair for arbitrary $A,B\in\mathcal A$. The two spaces also reduce the time and spatial translations by covariance. On $\overline{\mathcal A\psi}$ every joint eigenvalue $(E,k)$ satisfies $|k-p|\le E+\varepsilon$ by (248). The inequality holds for every choice of vectors in the joint eigenspaces, as one sees by choosing adapted bases. Thus (251) is a restriction on any exceptional states in the trace. Cyclicity of the Wilson reconstruction on its own space does not prove cyclicity for this full finite-volume trace.

**Cost in the pressure.** Hold $b,d$ fixed and put
$$
   f(t)=t g(t)=t^2bd\big(p(\infty,t,b,d)-p(\infty,\infty,b,d)\big).
$$
For a spatial circle of length $t$ let
$$
   D_\lambda(t)=\max_i\{(1-\lambda^2)t|p_i|
                                -(1+\lambda^2)t\varepsilon_i\},
                     \qquad 0<\lambda<1 .
$$
The maximum exists by the bound preceding (250) and the discrete spectrum. The vacuum gives zero. Only pairs of orthogonal subspaces as in (251) can produce a positive maximum. For $R\ge t$ and $0<\nu<\lambda<1$,
$$
 \begin{aligned}
  (1+\lambda^2 t^2/R^2)f(R)
                &\le (1+\lambda^2)f(t)+D_\lambda(t),\\
  D_\lambda(t)&\le
   \big[2 f(\nu t)-(1+\nu^2) f(t)-2\pi(\lambda^2-\nu^2)\big]_+ .
 \end{aligned}                                                     \tag{252}
$$
For the first line use the monotonicity in [(68an.278)](LATTICE_MASS_GAP.md#L9030) at fixed $h=\lambda t$, retaining just the vacuum at $R$. For the second, at a positive maximiser subtract the two expressions for $\nu$ and $\lambda$. The difference is $(\lambda^2-\nu^2)t(|p_i|+\varepsilon_i)$, at least $2\pi(\lambda^2-\nu^2)$ by quantisation. Bound $D_\nu(t)$ by (68an.278) with $h=\nu t$. These bounds use the same two spectator lengths at all scales.

For example, at $b=d=t$ suppose $C_3(\nu t)\le\pi\nu^4$ for one $0<\nu<1/\sqrt2$. Then $f(\nu t)\le \nu^{-2} C_3(\nu t)$, so (252) at $\lambda=\sqrt2\,\nu$ gives, for every $R\ge t$,
$$
  p(\infty,R,t,t)-p(\infty,\infty,t,t)
       \le \frac{(1+2\nu^2)t^2}{R^2+2\nu^2 t^2}
             \big(p(\infty,t,t,t)-p(\infty,\infty,t,t)\big).       \tag{253}
$$
In particular the coefficient of $t^2/R^2$ can be taken to tend to one if $C_3$ tends to zero. Without any smallness condition, absence of the exceptional pairs at $t$ gives $f(R)\le f(t)$ by letting $\lambda\downarrow0$. Neither conclusion eliminates the pressure with the other two periods finite.

**A central operator.** Let $\mathcal B$ be generated by $\mathcal A$, the heat semigroup and the translations along the circle. There is a self-adjoint operator $Q$ affiliated to its centre such that
$$
              |P-Q|\le H,\qquad C Q C=-Q .                         \tag{254}
$$
To see this, (248) holds also on $\mathcal B$. Move translations to the ends of words by covariance and include the heat factors as empty intervals in the product proof. For a joint eigenspace with label $i$ let $z_i$ be the central support of its projection $e_i\in\mathcal B$. The centre is atomic. Indeed its restrictions to the finite-dimensional $e_i$ give finitely many characters there. Splitting the identity by the countably many $z_i$, each central summand under $z_i$ is faithfully represented on $e_i$ by the definition of central support. The $z_i$ cover the identity. If $z_i z_j\ne0$ then $e_i\mathcal B e_j\ne0$, since the projection onto $\overline{\mathcal B e_j\mathcal H}$ is $z_j$. Thus on each central atom $z$ the closed intervals
$$
                  [p_i-\varepsilon_i,p_i+\varepsilon_i],
                                  \qquad z\le z_i ,
$$
intersect pairwise by (248). They have a common point by compactness inside any one of them. Choose $\kappa_z$ nearest zero in the intersection. Conjugation takes the intersection to its negative on the conjugate atom. This proves (254) with $Q=\sum_z\kappa_z z$ on its spectral domain.

Write $E_z$ for the least excitation energy in this summand. On the torus with $\ell=t$ we obtain
$$
     D_\lambda(t)\le t\sup_z
           \big((1-\lambda^2)|\kappa_z|-2\lambda^2 E_z\big)_+ .     \tag{255}
$$
Indeed $|p_i|\le\varepsilon_i+|\kappa_z|$ there. Atoms fixed by conjugation make no contribution. In particular the ordinary electric flux labels alone cannot give a positive correction for $SU(2)$. Their projections are real since each centre transformation is a real involution and its characters are signs. This observation does not identify the full centre of $\mathcal B$.

## Two finite periods

Subtract the bulk pressure throughout. Write $P_k(r)$ for the pressure with $k$ periods equal to $r$ and all remaining periods infinite, $C_k(r)=r^4P_k(r)$. The comparison with one infinite direction gives
$$
 \begin{split}
    C_2(r)\to0&\ \Longrightarrow\ C_3(r)\to0,\\
    \limsup_{r\to\infty}(\log r) C_3(r)
              &\le 3\limsup_{r\to\infty}(\log r) C_2(r).            \tag{256}
 \end{split}
$$
Thus $\limsup(\log r) C_2(r)<1/12$ suffices for the full gap by (246). The factor three comes from retaining the integer momentum bound at comparable lengths. No assumption on the centre in (254) is needed.

Fix $0<a<1$. To pass from three lengths $R$ to three lengths $aR$, change the lengths successively. For a change in the first position and $aR\le b,d\le R$ the estimate [(68an.302)](LATTICE_MASS_GAP.md#L9435) gives
$$
   p(\infty,R,b,d)\le q\,p(\infty,aR,b,d)
                    +(1-q)p(\infty,\infty,b,d),\qquad
                      q=2a^2/(1+a^2).
$$
Each last term before its weight is bounded by $P_2(aR)$. Hence
$$
      C_3(R)\le a^{-4}\big(q^3 C_3(aR)+(1-q^3) C_2(aR)\big).         \tag{257}
$$
At $a=1/3$ the multiplier on $C_3$ is $81/125$. Iteration gives the first implication. It also gives $C_3(R)=O(1/\log R)$ for $C_2(R)=O(1/\log R)$, by stopping at a fixed length and splitting the geometric sum at $\sqrt R$.

When $C_3\to0$ take any fixed $0<\nu<1/\sqrt2$. At $t=aR$ with these two spectator lengths,
$$
              f(\nu t)\le (a\nu)^{-2} C_3(\nu t).
$$
Thus (252) at $\lambda=\sqrt2\,\nu$ removes $D_\lambda(t)$ for all sufficiently large $R$. We can use (257) with $q=a^2(1+2\nu^2)/(1+2\nu^2 a^2)$. If the right side of (256) is finite, take the upper limit after multiplying by $\log R$ and then send $\nu\downarrow0$. The finite upper limits $M_k=\limsup(\log r)C_k(r)$ obey
$$
            (1-a^2)M_3\le a^{-4}(1-a^6)M_2 .
$$
Let $a\uparrow1$ to prove (256).

**The full momentum vector.** A consequence of (241)'s second condition alone is that on spatial boxes of any fixed rational proportions, for every $\eta>0$ and all sufficiently large sizes,
$$
                    \varepsilon_i\ge (1-\eta)|\mathbf p_i|.        \tag{258}
$$
Here $|\cdot|$ is the Euclidean norm of the three momentum components. We need the estimate on the full trace, including the summands in (255). We prove the following bound without (241). Write $\mathbf r=R\mathbf a$ for the three periods with fixed positive rational $a_i$. For each $0<v<1$ and unit direction $e$ obtained from a coordinate direction by rational plane rotations,
$$
        R\big(v e\cdot\mathbf p_i-\varepsilon_i\big)
                       \le C C_3(cR) .                             \tag{259}
$$
The constants $c,C>0$ may depend on $\mathbf a,e,v$. A finite set of these directions suffices in (258), by density and $R|\mathbf p_i|\ge2\pi/\max a_j$ for nonzero momentum. In applying the result to a prescribed countable family of boxes take the joint limits for their translations as in (248).

Let $u e$ be the primitive period on this line. Then $u/R$ is rational. In the coordinates rotated to $e$ the projection of the spatial period group on the line has step $u/m$ for a fixed integer $m$. Its intersection with $e^\perp$ is a plane lattice $\Lambda$ with rational coordinates in units of $R$. Start with the additional period
$$
               w=k u(\sqrt{1-x^2}\,e_0+x e),\qquad -1<x<1,
$$
where $k$ is a large integer. Use $w\pm k u e$ as orthogonal axes, with lengths $W_\pm=\sqrt2\, k u e^{z_\pm}$, $z_\pm=\tfrac12\log(1\pm x)$. Keep the whole period group, varying these lengths independently. In the two new coordinates $w$ has coefficients $(1/2,1/2)$, and a spatial period projecting to $\alpha u$ has coefficients $(\alpha/(2k),-\alpha/(2k))$ and its old perpendicular component. In particular the projection step on the first axis is $W_+/(2km)$. Its kernel is exactly the product of $\Lambda$ and the circle of length $W_-$. Indeed a period with $j$ copies of $w$ in this kernel has spatial projection $-jku$, which can be removed by adding $jk$ copies of $ue$. The other axis works in the same way.

Thus with either length real and fixed we can vary the other in the right half-plane by the time transfer with fixed spatial shift. Removing that shift bounds the modulus by the ordinary trace with the real part of the height. Remove the shear of $\Lambda$ in a perpendicular coordinate in the same way, using its projection step and the period on the remaining axis, both fixed multiples of $R$. In the bulk subtraction the bound on $|\Re z_\pm|\le A$, $|\Im z_\pm|\le a<\pi/2$ for these separate extensions is
$$
                 \exp\big(C D(cR)+C k C_3(cR)\big).
$$
Indeed the resulting rectangle has three lengths comparable to $R$ and one comparable to $kR$. Shorten the first three to $cR$ in the pressure. The log partition function with these three lengths fixed increases at most at its limiting slope $C_3(cR)/(cR)$ in the fourth.

For the compatibility of these extensions use the [rational comparison and common limits](LATTICE_MASS_GAP.md#L8874) first for rational $W_\pm/R$. The period matrices in the rotated coordinates then have rational entries up to the common length, so the common divisor and aspect ratio requirements hold for each fixed finite family. For the identification with the original trace take $x=\cos(2\theta)$ with rational $\sin\theta,\cos\theta$. The two new directions are obtained by rational turns, and $W_\pm/(ku)$ are $2\cos\theta,2\sin\theta$ on the first quadrant. The rotations can be made successively on this finite family before taking limits. Separate normality and continuity give agreement on the real curve. No comparison error uniform in $k$ or in denominators is required.

Apply the joint Chebyshev continuation of [(68an.274)](LATTICE_MASS_GAP.md#L8956) to $x=i\sinh\omega$, $\tanh\omega=v$. The sum of the absolute imaginary parts of $z_\pm$ is less than $\pi/2$. The preceding bound persists up to a fixed factor with constants depending on the chosen compact continuation region. In the original trace the continued sum is
$$
          \sum_i\exp\{k u(\sinh\omega\, e\cdot\mathbf p_i
                           -\cosh\omega\, E_i)\},
$$
where $E_i$ uses the bulk subtraction. It converges near zero by the separate coordinate bounds preceding (250). For completeness add a common constant to make all energies nonnegative. Terms with $p=e\cdot\mathbf p_i\le E_i$ in this convention converge locally along the positive axis by a shorter time trace. For $p>E_i$ their exponents divided by $ku$ are
$-E_i+(p-E_i)y/(2(1-y))+(p+E_i)y/2$ with $y=1-e^{-\omega}$. Thus the exponentials have nonnegative Taylor coefficients. A first radius below one would contradict regularity on the positive real axis by expanding there and summing the nonnegative series, as in (68an.274). Undo the constant. Keep one term, take logs, divide by $k$ and send $k\to\infty$. Since $E_i\le\varepsilon_i$, this proves (259).

**A differential inequality for the partition function.** On the spatial cube of side $R$ the proof of (259) gives the same estimate for $E_i$, before subtraction of the lowest energy. We give a quantitative version. Suppose $C_3(R)=O((\log R)^{-\sigma})$ for some $\sigma>0$. For $n\le x=\log R\le n+1$, $n$ a sufficiently large integer, there exists $a_n=1-O((\log n)^{-2})$, $0<a_n<1$, such that
$$
                         E_i^2\ge a_n |\mathbf p_i|^2 .            \tag{260}
$$
Indeed set $\epsilon=(\log n)^{-2}$ and $v=1-\epsilon$. Use an $\epsilon$-net of directions obtained by two rational plane rotations with denominators polynomial in $1/\epsilon$. Approximate the half-angle tangents on bounded arcs by rationals and use signed coordinate permutations. Then $u/R,m$ and the reciprocal projected steps in (259) in units of $R$ are polynomially bounded. For example, clearing the common denominator of the rotation matrix puts the rotated cubic group between a multiple of the integer grid and its reciprocal multiple, and the same inclusions hold on the perpendicular coordinate plane.

In the Chebyshev estimate centre the real intervals at the real part of the evaluation point. Use half-length $H=C\epsilon^{-1/4}$ and ellipses of semiminor axis $b=\pi/2-c_0\sqrt\epsilon$ with small $c_0$. The two evaluation imaginary parts have absolute sum $\arcsin v\le\pi/2-\sqrt\epsilon$. Thus twice $\operatorname{arsinh}((\arcsin v)/(2H))$ is strictly below $\operatorname{arsinh}(b/H)$ by the cubic Taylor estimate with $C$ sufficiently large. The same choice works throughout the path of continuation. The resulting geometric series factor is independent of $k$ and disappears on division of its logarithm by $k$. The lengths after removing shifts, with the long one divided by $k$, are between $R e^{-C'H}$ and $R e^{C'H}$, since the centre costs $O(\log(1/\epsilon))$ in logarithmic lengths and $\cos b$ is of order $\sqrt\epsilon$. Consequently the right side of (259) is bounded by $e^{C''H} C_3(R e^{-C'H})=o(\epsilon)$, enlarging the constants if needed. Using the minimum nonzero momentum proves (260). The real comparison was taken at each fixed geometry before this estimate.

Write $Z(x,y)=\exp J(Re^y,R,R,R)$, $t=Re^y$. With subscripts on $Z$ indicating partial derivatives, we have
$$
               Z_{yy}+(4a_n-1)Z_y\ge a_n Z_x .                    \tag{261}
$$
To see this, in the partition function $\mathcal Z(t,l,b,d)$ write $\langle\cdot\rangle_t$ for the normalised spectral weights in direction $t$. The second derivative in the shift along $l$ of the real identity preceding (236) gives
$$
     t^2\mathcal Z\langle p_l^2\rangle_t
       =(l\partial_l-t\partial_t)\mathcal Z+
                            l^2\mathcal Z\langle p_t^2\rangle_l .
$$
Indeed the exchanged lengths are $lt/r,r$ and the new shift is $ly'/r$ for original shift $y'$ and $r=\sqrt{t^2+(y')^2}$. Differentiate at $y'=0$ using the exponential moments from (68an.274), or the coordinate bounds from (68an.278). In a compact neighbourhood these bounds and the shorter time traces give uniform moment tails. Thus continuity of the real shifted masses gives continuity of the second shift derivatives as well. At $l=b=d=R$ sum over all three spatial directions, discard the three nonnegative terms and apply (260) to $Z_{yy}-Z_y=t^2 Z\langle E^2\rangle_t$. This proves (261). Separate component bounds would lose a factor three here.

**A bound at the shorter time.** The following conditions suffice for a positive mass gap:
$$
        \limsup_{R\to\infty}(\log R) C_1(R)<1/2000,\qquad
        \limsup_{R\to\infty}(\log R)^{1/3} C_2(R)<1/400 .            \tag{262}
$$
In particular the two-period term can be larger than $1/\log R$. We give the argument with the constants to specify the loss in controlling the shorter time.

Equation (257) first gives $C_3(R)=O((\log R)^{-1/3})$. For $s=R/t\ge1$ we have
$$
 \begin{aligned}
  J(t,R,R,R)&\ge D(R)-C_3(R),\\
  J(t,R,R,R)&\le D(t)+(s^3-1)C_1(t)+12(s-1) C_2(t)
                                  +12(1-1/s) C_3(t).              \tag{263}
 \end{aligned}
$$
The first bound uses the limiting slope in the time direction. For the second increase all three spatial lengths together. Separate convexity bounds each derivative by the corresponding slope at infinity. Thus
$$
   \frac{d}{dv}J(t,vt,vt,vt)
      \le 3v^2 t^4 p(\infty,t,vt,vt)
      \le 3v^2 C_1(t)+12 C_2(t)+12v^{-2} C_3(t).
$$
Indeed apply (68an.302) to the two periods $vt$ with comparison length $t$. With $q=2/(1+v^2)$ the pressure is at most $(1-q)^2P_1(t)+2q(1-q)P_2(t)+q^2 P_3(t)$. Integrate from one to $s$.

Let $M(x)=\sup_{x_0\le z\le x}Z(z,0)$ for fixed $x_0$. On $n\le x\le n+1$ set $h_n=\log(7n^{1/3})$, $\gamma_n=4a_n-1$, taking $a_n=1-C/(\log n)^2$ in (260). For $-h_{n+1}-\log(3/2)\le y\le0$, (263) gives
$$
                    Z(x,y)\le(e+o(1)) M(x).
$$
Indeed $s\le (21/2)(n+1)^{1/3}$ and $\log t=n+O(\log n)$, so the excess over $D(t)$ is at most $(21/2)^3/2000+126/400+o(1)<1$. Here $e$ is the base of natural logarithms. Define
$$
       I_n(x)=a_n\int_{-h_n}^0 e^{\gamma_n y} Z(x,y)\,dy
                                    -\tfrac14 Z(x,0).
$$
By the lower bound in (263), $I_n(x)\ge(1/12-o(1)) Z(x,0)$. Symmetry gives $Z_y(x,0)=Z_x(x,0)/4$. Thus (261) and convexity of the partition function in $t$ give
$$
 \begin{aligned}
    I_n'(x)&\le -e^{-\gamma_n h_n} Z_y(x,-h_n)\\
           &\le 3e^{-\gamma_n h_n} Z(x,-h_n-\log(3/2))
            \le \frac{3e+o(1)}{343 n}\,M(x).                      \tag{264}
 \end{aligned}
$$
The second line uses the secant from $2t/3$ to $t$. The change to $I_{n+1}$ at $n+1$ costs at most $C(a_{n+1}-a_n+n^{-2})M(n+1)$ from above. The exponent increases and the new interval has length $O(1/n)$ with weight $O(1/n)$.

Integrate (264) from a fixed large integer, add the jumps and take running maxima. For any $36e/343<\alpha<1/3$ this gives, starting sufficiently late,
$$
 M(N)\le C+\sum_{n_0\le n<N}
       \big(\alpha/n+C'(a_{n+1}-a_n+n^{-2})\big)M(n+1).
$$
Move the last term to the left and iterate, or bound by $C$ times the product of the inverse factors $1/(1-\alpha/n-C'(a_{n+1}-a_n+n^{-2}))$. The differences of $a_n$ are summable, so $M(N)=O(N^\alpha)$. In particular $e^{D(R)} C_3(R)\to0$. The rounding argument of (246) now gives (241) and hence (245).

The remaining estimate is an upper bound on the ordinary pressure at one and two finite periods. Neither bound in (262) has been established for the Yang–Mills action.

**An upper bound without decay assumptions.** In every rectangular limit above, for $R\ge R_0>0$,
$$
 D(R)\le C\left(1+\int_{R_0}^{R}
          \big(C_1(r)+\Phi(C_2(r))\big)\frac{dr}{r}\right),\qquad
               \Phi(v)=\min(v,v^3).                               \tag{265}
$$
The constant can depend on the starting size. The cubic power uses the simultaneous change of lengths in (263) and the full vector estimate in (260).

Take $x_0=\log R_0$ integral by changing the starting size, put $c_i(x)=C_i(e^x)$, and fix $0<\delta<1$ with $3^\delta\,81/125<1$. For $i=1,2$ put
$$
   b_i(x)=\max\left(e^{-\delta(x-x_0)},
             \sup_{x_0\le z\le x}e^{-\delta(x-z)}c_i(z)\right),
       \qquad q(x)=\max(b_1(x)^{1/3},b_2(x)).
$$
The logarithms of $b_i$ and $q$ have slopes between $-\delta$ and four by pressure monotonicity. By (257) at length ratio $1/3$ we have $c_3(x)\le C b_2(x)$, summing back to the initial bounded range. For $\Psi(v)=v$ or $\Phi(v)$ we have
$$
       \sum_{x_0\le n\le N}\Psi(b_i(n))
            \le C\left(1+\int_{x_0}^N\Psi(c_i(z))\,dz\right).
$$
Indeed a value $c_i(y)$ at $y\ge x_0+1$ is bounded by $e^4 c_i(z)$ throughout $y-1\le z\le y$. Use $\Psi(e^{-\delta s}v)\le e^{-\delta s}\Psi(v)$ for $s\ge0$, integrate on that unit interval, enlarge to $[x_0,n]$ and sum the exponential kernels. The initial interval contributes a constant.

Choose the largest integer $h_n\ge0$ satisfying
$$
           q(n)\le e^{-h_n},\qquad
           q(n-j)\le e^{-j}\quad(0\le j\le h_n),
$$
setting $h_n=0$ if necessary. The initial exponential ensures $h_n\le\delta(n-x_0)$. Then $h_{n+1}\le h_n+1$ by the lower slope bound for $\log q$ and the shifted inequalities. Also
$$
       \sum_{n=x_0}^N e^{-3h_n}
              \le C\sum_{n=x_0}^N\min(1,q(n)^3).
$$
In fact failure of the first inequality at $h_n+1$ costs at most $e^3\min(1,q(n)^3)$. Otherwise put $j=h_n+1$ and charge $e^3e^{-3j}$ to $m=n-j$ where $q(m)>e^{-j}$. For each $m$ the geometric sum over all such $j$ is at most $C\min(1,q(m)^3)$. Finitely many initial indices can be absorbed in the constant.

On $[n,n+1]$ with $h=h_n$ sufficiently large, (263) gives $Z(x,y)\le C M(x)$ on $-h-\log2\le y\le0$. Indeed for $j$ the nearest integer to $-y$ clipped to $[0,h]$, the slope bounds give $c_1(x+y)\le C e^{-3j}$ and $c_2(x+y)+c_3(x+y)\le C e^{-j}$. On this interval in $x$, (261) holds for $-h\le y\le0$ with
$$
                 a(y)=1-\frac1{8(1-y)^2}
$$
in place of $a_n$. To verify this take $\epsilon=c/(1+h)^2$ in the proof of (260) with $c$ sufficiently small. All the errors in (259) for the bulk energies cost at most $C e^{C'\sqrt h} e^{-h}$ since $b_2(n)\le e^{-h}$ and the comparison lengths have logarithms within $O(\sqrt h)$ of $n$. They are absorbed by the minimum nonzero momentum. This gives (260) with the largest required coefficient $a(-h)$.

Set $w(y)=\exp(\int_0^y(4a(z)-1)\,dz)$, so $e^{3y}\le w(y)\le e^{1/2}e^{3y}$ for $y\le0$. Use
$$
       I_n(x)=\int_{-h}^0 a(y)w(y)Z(x,y)\,dy-\tfrac14 Z(x,0).
$$
As $\int_{-h}^0 aw=(1-w(-h)+\int_{-h}^0 w)/4$, the first bound in (263) gives $I_n(x)\ge c Z(x,0)$ for large $h$. Multiplication of (261) by $w$ and the secant in time give
$$
          I_n'(x)\le-w(-h)Z_y(x,-h)\le C e^{-3h}M(x).
$$
At consecutive such intervals a decrease of $h$ costs nothing from above. An increase costs at most $C e^{-3h_n}M(n+1)$ since it is at most one and the same bound on $Z$ holds in the new interval.

On each consecutive run with $h_n$ above a fixed large threshold, integrate and take running maxima as in (264). Starting with $I_n(n)\le C M(n)$, the increase in $\log M$ is bounded by a constant plus $C\sum e^{-3h_n}$ on the run. The threshold can be chosen so the coefficients multiplying the new maximum are below $1/2$. On the remaining intervals the increase is at most $C b_2(n)$ by (239). Their count, hence also the number of runs up to one, costs $C\sum e^{-3h_n}$. For $b_2(n)>1$ use $b_2(n)=\Phi(b_2(n))$. Since $\min(1,q^3)\le b_1+\Phi(b_2)$, the two sums above prove (265), stopping part way through the last interval when needed. Finiteness of its integral implies $C_2(R)\to0$ by the unit-interval bound, hence gives (241) by (256).

**Comparison with one finite period.** Write $M(t,l)=(tl)^2 p(\infty,\infty,t,l)$. For any decreasing sequence $r_0=r_1=R\ge r_2\ge\cdots\ge r_N=r_{N+1}=h$,
$$
      C_2(R)\le 2^N C_2(h)
                 +\sum_{i=0}^{N-1}2^i(r_i/r_{i+1})^2 C_1(r_{i+1}).
                                                                    \tag{266}
$$
Indeed, with $l$ fixed, (68an.302) at $u\le t$ gives
$$
  M(t,l)\le \frac{2t^2}{t^2+u^2} M(u,l)
        +\frac{t^2-u^2}{t^2+u^2}(t/l)^2 C_1(l).
$$
Take $(t,l,u)=(r_i,r_{i+1},r_{i+2})$ and exchange the two directions after each step. Thus at a bounded one-period coefficient the loss in the power comparison (68an.304) can be taken subpolynomial explicitly. Take the least $N\ge2$ with $N(N-1)\log2\ge4\log(R/h)$. Choose the successive log ratios from $i=1$ to $N-1$ proportional to $N-i$. Their sum is $\log(R/h)$, hence each ratio squared is at most $2^{N-i}$. This gives
$$
     C_2(R)\le 2^N\big(C_2(h)+N\sup_{h\le r\le R}C_1(r)\big).
$$
For $C_1(r)=O(r^{-\alpha})$, $\alpha>0$, take $r_{i+1}=r_i^{1/(1+\alpha/2)}$ from $i=1$ until a fixed bounded range above one is reached. Each term before the power of two is bounded and
$$
        C_2(R)=O\big((1+\log R)^{\log2/\log(1+\alpha/2)}\big).
$$
Equation (300) below removes the growing multiplier in (266). The initial two-period value still needs to be bounded.

## The one-period pressure seen by a Wilson square

Let $c_\xi$ denote (68a) for a fixed spatial square in the state $\mathcal W_\xi$. For any one selected state of [the infinite-volume theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132) we obtain
$$
            c_\xi>0\quad\Longrightarrow\quad
                     \liminf_{t\to\infty} C_1(t)>0 .              \tag{267}
$$
This uses local operations on the finite spatial torus. We first justify their use in the complete transfer trace. We only need parallel copies of one real square and real-time translates, without boosts.

**Locality in the trace representation.** At a fixed large ordinary spatial side $R$ let $H_R$ have the excitation energies of (235), $T_R(u)=e^{-uH_R}$ and $F_R(u)=\operatorname{Tr}T_R(u)$. Use the common rectangular construction of (248), including rational multiples of the common unit as time lengths, with the same spatial cube throughout. Denote by $B_R(s)$ the interval matrix for the square in the middle of time width $2s$, in vacuum units. It defines a form and real-time fields $\Phi_R(f)$ by the [energy blocks of the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1300). We will use the following properties.

* For fixed $R$ the interval matrices with positive margins are bounded, with $\log(1+\|B_R(s)\|)\le C_R s^{-4}$ for small $s$.
* In the state $\omega_R$ with density $T_R(R)/F_R(R)$, moments of any fixed number of the fields at one spatial position converge, along the given sequence of periods, to the corresponding vacuum moments of the periodic limit. The test functions have fixed compact supports and the Gevrey exponent of (146).
* For fields on opposite sides of two parallel coordinate cuts half a period apart, the graph algebras commute if the squares have distances greater than $\sup|\operatorname{supp} f|+b_0$ from both cuts on their own sides. Here $b_0$ is a fixed sufficiently large cell width and the supremum means the largest absolute time on the support. The separation applies separately to every field.

For the first two assertions we explain the matching of the ordinary marked cube to the compatible approximations of (68an.273). At fixed $R$ one may vary the three spatial periods by amounts tending to zero while retaining a finite list of translates in time of the same square. In the varying spatial direction enclose the list in a width $R/2$ and put the change in the empty interval. After normalisation by the vacuum power in this direction, the trace norm of the change of the free transfer is $O_R(|\Delta R|)$ in the limit, by the shorter positive time trace and $E e^{-sE}\le C_s e^{-sE/2}$. The same holds for the denominator, which is at least one. To bound the occupied Hilbert–Schmidt norm, square it by reflection, obtaining period $R$ in this direction. Cut in the other varying spatial directions successively in the same way, using Cauchy–Schwarz and the shorter unmarked traces at every step as after (68an.281). The final cube of side $R$ carries a fixed disjoint array with the original divisors. The bounds apply also if the insertions are repeated many times at fixed positive time separation. Widths in these comparisons can be rounded before passing to the limits. A small change of a positive time gap has the same continuity by the free transfer estimate. In particular a common rescaling of the auxiliary periods in the rational comparison leaves the prescribed marked limit at the ordinary cube unchanged.

For $2s$ dividing $R$ with even quotient, the Schatten bound with exponent $R/(2s)$ now uses the same repeated time column as on the ordinary cube. On that cube take the transverse reflections and use the [fixed-cube width proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285). This gives the first assertion on a geometric sequence, hence at every width by adding margins. The interval matrices are obtained on finite energy spaces as in (249), with an additional exterior heat margin for convergence of the tails. Composition at positive gaps follows by cutting off the intermediate energies and using the same argument. Uniformly over large $R$, the ordered thermal trace of $k$ sharp factors at minimum cyclic gap $s$ costs $\exp(C k(1+s^{-4}))$ on the ordinary cube, by the same trace Hölder argument as in (231). Imaginary displacements in the free intervals cost nothing. At fixed real ordered positions the limit is the prescribed periodic vacuum correlation. Normality and uniqueness give convergence at complex times with strict real gaps. Take the smeared boundary values by (146), with uniform errors at fixed $k$, leaving the long complementary gap free. At fixed $R$ these are the ordered operator products by the summable energy blocks, with the exponential of the complementary gap controlling the initial energy. This proves the second assertion.

For the third assertion we give the changes in the [two-reflection argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1340). In the Hilbert space of Hilbert–Schmidt matrices take the closed span $\mathcal D$ of all interval matrices of words of this square at arbitrary spatial translates, strictly ordered with positive margins, including free intervals. Allow **independent lengths** for any two words paired in this space. Positive heat factors can then be added independently on either side. In particular $\mathcal D$ reduces the left and right heats. Left multiplication by any $B_R(s)$ and its spatial translates reduces $\mathcal D$ by composition and adjunction. Thus $\mathcal D$ reduces the left fields and their graph entries. Indeed the projection commutes with the left energy projections and the smeared blocks, hence preserves the common domain for the left Hamiltonian and passes to the closed graphs. Here the closure of left multiplication is the direct sum of the individual closures over an orthonormal basis on the right, by finite column truncations.

Use one spatial coordinate $x$ for the other cut. Words strictly on the left in $x$ span a dense subspace of $\mathcal D$, even imposing a fixed large lower bound on the interval length. The length restriction follows by adding free time at the far end, since the right heat is injective with dense range on $\mathcal D$. To remove the spatial restriction vary each position independently. The positive time gaps make this orbit real analytic in Hilbert–Schmidt norm by the coordinate energy bound before (250). Each insertion can be put strictly on the left on an open set. This proves density. The words are also total in the topology of the common domain for left energy, by adding an arbitrarily small left heat and using its continuity into that domain. Rational times and compatible positions suffice by continuity.

Embed these matrices isometrically into the boundary ultraproduct of the two time faces as in the manuscript, dividing each interval kernel by its own vacuum power. The two faces have the same variables for any length. The isometry follows either from the Hilbert–Schmidt pairings or by restricting both energies to finite intervals and removing the restrictions by the exterior heat margins. Keep the same left and right boundary algebras at the spatial cuts. For a pair $F,G$ of left words of lengths $w_F,w_G$ the auxiliary spatial cut now uses time period $w_F+w_G$. For the two-cut identity use their respective quadrant kernels in the formula for $D_n$ there and divide by the product of the two vacuum powers. The norm squared of the representing functional is bounded by the product of the norms of the two matrices with their spatial mirrors inserted, using the lengths $w_F,w_G$ separately. Indeed integration of the squared pairing over the boundary data of the first quadrant gives its kernel times its adjoint, and integration over the second gives the other such product. Cauchy–Schwarz on the common face variables gives the bound in the manuscript. These two norms are finite by the positive time margins. To normalise the right spatial vector one may divide by its own spatial vacuum power, dividing the functional by the remaining scalar. The ratio of vacuum powers is bounded at fixed periods by the unmarked traces in the two directions. Equivalently normalise the complete pairing by the partition function at $w_F+w_G$. Only fixed lengths are used in each pairing.

In the spatial cut a single square on the right has free margins of any width less than its two clearances, after reserving a fixed interior interval. In this frame the original time translation acts by conjugation on matrices. Its orbit is analytic for imaginary displacements of modulus less than either free margin, since $|p|\le(1+\eta)\varepsilon+C_\eta$ for every $\eta>0$ in that frame. The estimate uses the two exterior heat factors separately. The interior matrix has bounded norm: enclose the square in a fixed compatible interval and use the reflected Hilbert–Schmidt estimate with the other lengths shortened as after (68an.281). The auxiliary time periods may be taken rational in the common units and larger than $R$ by the length restriction above. Thus the same finite-energy construction works simultaneously for these spatial cuts. On the dense group of tangential translates the analytic vector has precisely the required boundary representative.

The two branches in [the continuation argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1406) at zero rapidity therefore agree with a single analytic function across the time cut. Here time evolution on $\mathcal D$ uses the **left** Hamiltonian: adjoining the moving insertion near the common face is left multiplication. This proves the weak commutation identity on the dense words for each compressed left boundary operator and each right field inside the stated margins. Pass to the common domain by density and use the [time convolution argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1332) for graph entries. The same holds interchanging the sides. The [mutual commutant and compression argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1452) applies verbatim to this isometry since the two boundary algebras and their standard forms are unchanged. Hence the two graph algebras commute on $\mathcal D$. Their commutators act by left multiplication and annihilate $T_R(s)\in\mathcal D$ for $s>0$, which has dense range. This proves commutation on the full transfer space.

**A local excitation.** Fix a real even compactly supported Gevrey test function $f\ne0$ of integral zero, and a nonnegative even such test function $g$ of integral one. Put $f_n(s)=n^{-1}f(s/n)$ for $n\ge1$ and
$$
                Y_n=n\Phi(f_n),\qquad Y_{n,R}=n\Phi_R(f_n).
$$
In the selected vacuum the second and fourth moments of $Y_n$ are uniformly bounded. Indeed write $f=F'$ with $F$ compactly supported. For the real-time translate $b(s)$ of the sharp form, $Y_n=-n\int F(s/n)b'(s)\,ds$ on bounded energy projections. On energy intervals $[j/n,(j+1)/n)$ and $[k/n,(k+1)/n)$ its block costs
$$
         C(1+j+k)^2\exp\{C((j+k+2)/n)^\alpha
                                             -c |j-k|^\beta\},
                         \qquad 4/5<\alpha<\beta<1 .               \tag{268}
$$
Use (68) on the derivative at small energies, gaining $((j+k+2)/n)^2$ against the factor $n^2$ from the integral. At larger energies the width bound with one further energy factor suffices, increasing $C$. Integrate by parts after extracting the phase $e^{i(j-k)s/n}$, exactly as for the unit blocks. This proves (268). In a product of at most four blocks starting at index zero, every index is bounded by the sum of the jumps, so the bound is summable uniformly in $n$.

Average $Y_n$ under time translation by $nu$ with weight $g(u)\,du$ to give $A_n^\infty$. Write $B_n^\infty$ for its derivative in the rescaled time, using weight $-g'(u)$. With $\omega$ the selected vacuum state we have
$$
   -i\,\omega([A_n^\infty,B_n^\infty])
         \ \longrightarrow\
       2c_\xi\int_0^\infty x^2|\widehat f(x)\widehat g(x)|^2\,dx . \tag{269}
$$
Indeed let $\mu$ be the positive-energy measure of the sharp square on the vacuum, defined with the heat margins removed as in (68a). Its Laplace transform at $t$ is the selected connected two-point function. By (68a) and uniform clustering the measures $n^2\mu(d(x/n))$ have limiting Laplace transforms $c_\xi/t^2$, hence converge on compact sets to $c_\xi x\,dx$. For example, weight them by $e^{-x}$ and use polynomial approximation in $e^{-x}$. The commutator inserts $2x$ times the squared Fourier multiplier. The zero-energy part vanishes. The tails are uniform by (268), also for the derivative. This gives (269), whose right side is positive when $c_\xi>0$.

**Realising the selected signal.** On the finite cube take the self-adjoint part of the polar truncation of the closure of $Y_{n,R}$ at height $D_0$. Average its translates with weights $g(u)$ and $-g'(u)$ at time $nu$ to get $A,B$ respectively. Then $i[H_R,A]=B/n$. Write $V=-i[A,B]$. The norms of $A,B,V$ and their first time derivatives are bounded independently of $R,n$ at fixed $D_0$.

Take an ordinary compatible width $r$ comparable to $n$, sufficiently large that the time supports and the square fit in the small window of (146) even with width $r/L$. In a spatial layer use one copy at every centre of the $r$-cells, $M=(R/r)^3$. We claim that when $c_\xi>0$, for all large $n$ there are arbitrarily large $R$ and density matrices $\rho_0$ with
$$
   M^{-1}\sum_x\operatorname{Tr}(\rho_0 V_x)\ge c_0>0,\qquad
              M^{-1}\operatorname{Tr}(\rho_0 H_R)\longrightarrow0
                   \quad(R\to\infty\text{ at fixed }n).            \tag{270}
$$
The positive constant is independent of $n$. We give the selection argument because the periodic mixture may put zero mass on the desired character.

Form a single cell polynomial
$$
  P=-i[A^\infty,B^\infty]-C D_0^{-1}G,\qquad
  G=1+\int (|g|+|g'|)(u)Y_n(nu)^4\,du ,
$$
using the untruncated fields in the respective representations. On the common domain in the finite box, $P\le V$ as forms for an absolute $C$ depending on the test functions. Indeed the squared error of the polar truncation is bounded on a vector by $D_0^{-2}$ times the fourth moment, using $(x-D_0)_+^2\le D_0^{-2}x^4$ on both absolute values. These moments agree on the common domain by symmetry. Apply Cauchy–Schwarz in the time integrals and each commutator pairing, bounding each untruncated or truncated squared norm by $C\langle G\rangle$. In the selected vacuum $\omega_\xi(G)$ is bounded uniformly in $n$ by (268). Choose $D_0$ large enough that $\omega_\xi(P)\ge 2c_0>0$ by (269).

For $\lambda>0$ use the reflected root on the original cube for $1+\lambda P$. This cell is invariant under reflected conjugation. In time this is adjunction. In a spatial reflection conjugation reverses the imaginary time displacements, fixing the average with the even kernel and reversing the derivative. It also changes the sign of $i$. With $k=R/r$, $a=r/(2L)$, put
$$
         A_S=T_R(a)\prod_x(1+\lambda P_x)T_R(a).
$$
By the [selected root bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1580) and trace Hölder,
$$
     \log(1+2\lambda c_0)\le\limsup_R M^{-1}\log\|A_S\| .
$$
Indeed the repeated array gives the trace of the $k$th power of $T_R(r/2-a)A_S T_R(r/2-a)$ divided by $F_R(R)$. The two outer heats cost $F_R((1-1/L)R)^{1/k}$ in Schatten norm of order $k$ for the product, with log cost $o(M)$ at fixed $r$ by the pressure bound.

Here are details of compatibility for these arrays. First take finite sums of real ordered placements in a small central window, as in the cell completion of (146). For the period comparison used above one can have many spatial columns. Cut at the gaps in the changing direction, enclosing each occupied layer in its own common fixed compatible width strictly smaller than the spacing. The Hilbert–Schmidt bound on each such interval repeats that layer on a period twice this width. Repeat in the other spatial directions. For the final time cuts enclose the ordered group in each occupied layer in the same width. Thus the real bounds reduce to disjoint reflected lists on a fixed cube and to unmarked trace ratios, at fixed $R$. This proves continuity under changes of periods as above, placing the change at the seam. Equivalently one may use the full spacing for these bounds by taking slightly larger auxiliary periods. The estimates pass to smeared products by the common cell seminorm bound. The imaginary window can be a fixed small fraction of the cell width by the rescaling of the crossing argument in (231). Only a fixed number of factors in a column is needed. For identification with transfer products take positive real gaps first and then the smeared boundary values as in (146). This works both for spacing $r$ and for time spacing $2a$ with unoccupied spatial cells filled by the identity.

For any subset $I$ of sites these same mixed bounds give
$$
             \Big\|\prod_{x\in I} P_x^2 T_R(a)\Big\|
                           \le C_n^{|I|}\exp(o_R(M)).
$$
Indeed square the norm and bound it by the Schatten norm of order $R/(2a)$ of $T_R(a)\prod_{x\in I}P_x^4 T_R(a)$. Each occupied cell in the repeated array costs a fixed root by (146), and the unmarked trace costs $F_R(R)^{2a/R}$ before taking the square root. The error in the exponent is uniform in $I$.

For a unit vector put $v=T_R(a)\psi$. Cauchy–Schwarz bounds $\|A_S\|^2$ by the supremum of
$$
   \left\langle v,\prod_x(1+2\lambda V_x+\lambda^2 P_x^2)v\right\rangle .
$$
Indeed $\prod(1+\lambda P_x)$ is symmetric on the common domain, and the squared factors are bounded above there by the indicated positive forms. Apply the comparisons one at a time at distinct sites. The factors commute across sites by locality, and the squares in the expansion can be moved to the two sides of each pairing. The bounded factors $1+2\lambda V_x$ are positive for small $\lambda$ and preserve the common domain together with their square roots. For the latter assertion their time translates have Gevrey bounds by convolution and the product rule, also after taking the square root by the convergent power series at one. The summable block argument then applies. For the unbounded factors use the common-domain products and affiliation as after (152).

In the expansion charge $\prod_{I}P_x^2$ by the preceding norm bound and the bounded product on the other vector by
$\exp(C\lambda |I|)\|e^{2\lambda\sum V_x}T_R(a)\|$.
Summing subsets and differentiating the bounded exponential with its heat as in (151) gives
$$
  \log\|A_S\|\le
       \sup_{\|\psi\|=1}
         \left(\lambda\sum_x\langle V_x\rangle_\psi
                         -\tfrac a2\langle H_R\rangle_\psi\right)
                    +C_n M\lambda^2+o_R(M).
$$
Indeed the first heat commutator is skew and the remaining terms cost $C_n M\lambda^2$ by locality also for the time derivatives. First take $R$ large at fixed $n,\lambda$, then let $\lambda\downarrow0$ along a diagonal. The lower bound on the layer norm gives (270) since the $V_x$ are uniformly bounded.

**Entropy in separated regions.** Use $U_x=e^{i\theta A_x}$ with $\theta>0$ fixed small. By (270) a fixed fraction of the sites have $\operatorname{Tr}(\rho_0 V_x)\ge c_0/2$. Expanding the conjugation with remainder bounded by $2\theta^2\|A\|^2\|B\|$ gives on those sites
$$
          \operatorname{Tr}(\rho_0(U_x^* B_x U_x-B_x))\ge d_0>0,
          \qquad \|U_x^*H_R U_x-H_R\|\le C_0/n .                   \tag{271}
$$
The latter bound follows by integrating the bounded commutator. Retain $N\ge c_2(R/n)^3$ such sites in one cube of side $R/4$ by partitioning the torus. Distinct sites can be separated by a coordinate cut with both margins larger than the time supports plus $b_0$. Hence $U_i$ commutes with $U_j,B_j$ for $i\ne j$. Put
$$
              \rho_j=\tfrac12(\rho_{j-1}+U_j\rho_{j-1}U_j^*).
$$
The expectation difference in (271) persists in $\rho_{j-1}$, since every earlier unitary commutes with $B_j$ and $U_j$. Each step adds at most $C_0/n$ to the mean energy and at least a fixed $c_3>0$ to the entropy $S$.

For the latter assertion, the entropy increase is the mean of the two relative entropies with respect to their mixture. For density matrices $\sigma,\tau$ and a bounded self-adjoint $V$,
$$
   |\operatorname{Tr}((\sigma-\tau)V)|^2
                  \le 4\|V\|^2\,\operatorname{Tr}\sigma
                                         (\log\sigma-\log\tau).
$$
Indeed in the two eigenbases with eigenvalues $p_i,q_j$ use
$p\log(p/q)-p+q\ge(p-q)^2/(2(p+q))$ weighted by the squared overlaps. Apply Cauchy–Schwarz using $\sum_{ij}(p_i+q_j)|V_{ij}|^2\le2\|V\|^2$. All entropies are finite by the energy bounds and finiteness of the heat traces. Taking $V=B_j$ gives the claimed gain since the two deviations from the mixture have magnitude at least $d_0/2$.

By (270) the initial energy is $o_n(R^3)$ at fixed $n$. For $t=\delta n$ the Gibbs variational inequality now gives
$$
        \log F_R(t)\ge S(\rho_N)-t\operatorname{Tr}(\rho_N H_R)
                  \ge(c_3-\delta C_0)N-o_n(R^3).
$$
Fix $\delta>0$ with $\delta C_0<c_3/2$. Divide by $tR^3$ and let $R\to\infty$ at fixed $n$. The left side tends to $P_1(t)$ since the vacuum-normalised log trace divided by the volume is the pressure drop on sending the time period to infinity. Thus $t^4P_1(t)\ge c_2 c_3\delta^3/2$ for all sufficiently large $n$. The scale $n$ can vary continuously, or one can use pressure monotonicity between consecutive integers. This proves (267).

**Continuous spectral weight.** One can also compare exponential rates. Let $m_*$ be the infimum of the positive energy supports of the vectors of finite words of this square at positive Euclidean times in the selected states, over all the states, words and spatial positions. Then
$$
           \limsup_{t\to\infty}-t^{-1}\log C_1(t)\le m_* .         \tag{272}
$$
Thus if these energies accumulate at zero the one-period pressure cannot decay exponentially, irrespective of the spectral weight. The assertion concerns the space probed by the specified words.

Fix $m_*<b_0'<b_1$. In the periodic limit some such vector has spectral weight in $(0,b_0')$. Indeed use a continuous nonnegative energy multiplier supported strictly inside this interval and positive on part of the selected spectrum. Its expectation is continuous in the character by the argument after (245). We may also use a product $X$ of real-time smeared fields of these squares, with compact Gevrey test functions, such that $X\Omega$ has weight there. To check this density assertion pair against a vector in a compact energy interval. If every smeared product pairs to zero, convolve each real time with a Gevrey approximate identity. In the region of strictly ordered Euclidean times the result is holomorphic in the complex times and continuous to the real-time boundary by the energy blocks. For any fixed positive ordering of the Euclidean times vary them by a common complex multiplier in the right half-plane. On the imaginary boundary the pairing vanishes by the assumed orthogonality, including all translates of the test functions. Continue by zero across a boundary interval and remove the convolutions inside. This gives zero on every strictly ordered Euclidean word. Disjoint ties follow by continuity. The finite-volume locality and moment arguments above apply to the finitely many translates in $X$, all in one fixed spatial region.

Choose a Gevrey frequency multiplier supported in a compact subinterval of $(0,b_0')$ and nonzero on part of this weight. Let $k$ be its inverse transform, with the sign chosen to multiply $X\Omega$ by that function of $H$. Thus $|k(s)|\le C e^{-c|s|^\beta}$, $4/5<\beta<1$. With a compact Gevrey cutoff $\chi$ equal to one near zero set
$$
             Y_L=\int k(s)\chi(s/L)X(s)\,ds .
$$
Use the same notation with subscript $R$ on the spatial torus. These operators and their formal adjoints preserve the common domain. Their closures are affiliated to the graph algebra of the translated factors and their small time translates. The weak identities against its commutant hold first in the product pairings on the common domain, moving the factors one at a time onto the other vector. Apply the time convolution argument in the [graph criterion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1332). In the vacuum,
$$
   Y_L\Omega\to w_0,\qquad \|Y_L^*\Omega\|\le C e^{-c'L^\beta},
   \qquad \mathbf1_{(0,b_0')}(H)w_0=w_0\ne0 .
$$
This follows by spectral calculus and the integral tail of $k$ for the two vectors $X\Omega,X^\dagger\Omega$. The fourth moments needed for polar truncation are bounded uniformly in $L$ by the bounded $L^1$ norm of the kernel: the common-domain bounds for each fixed field product are uniform in all its real time translations. At fixed $L$ these moments and all pairings below of untruncated products converge in the thermal trace as $R\to\infty$ by the ordered boundary argument above.

Take the polar truncation of $Y_{L,R}$ at height $D_0$, retaining its complex value, and average its time translates against a fixed real smooth compact Gevrey kernel of integral one supported sufficiently near zero. Call the result $V$, put $A=V+V^*$ and let $w$ denote the same time average of $w_0$, with $q=\|w\|^2>0$. For any fixed small $\epsilon>0$ first choose $D_0$ sufficiently large. In the following estimates take $L$ large and then $R$ sufficiently large at this $L$. We have
$$
 \begin{aligned}
   \omega_R(VV^*)&\le C e^{-c L^\beta},&
   |\omega_R(V^*V)-q|&\le\epsilon,\\
   \tfrac12\omega_R([A,[H_R,A]])&\le b_0' q+\epsilon .
 \end{aligned}                                                     \tag{273}
$$
For the first bound use that the adjoint truncation only decreases the squared norm on each vector. For the others use the fourth moments as in (270), including with the derivative of the averaging kernel. After removing the truncation the limiting double commutator divided by two tends to $\langle w,H w\rangle$ by stationarity and time averaging. Both $\|A\|$ and $\|[H_R,A]\|$ are bounded at fixed $D_0$ independently of $L,R$.

Put $U=e^{i\theta A}$ and $P=\mathbf1_{[a,\infty)}(VV^*)$ with $a>0$ small. Given $\eta>0$, choosing $\epsilon,a$ and then $\theta>0$ sufficiently small gives
$$
 \begin{aligned}
 \omega_R(P)&\le C_a e^{-c L^\beta},\\
 \omega_R(U^* P U)&\ge \theta^2(q-\eta),\\
 \omega_R(U^*H_R U-H_R)&\le\theta^2(b_0' q+\eta).
 \end{aligned}                                                     \tag{274}
$$
Indeed $\|(1-P)V\|\le\sqrt a$. Expand $PU$ to first order in the thermal norm. The zeroth order and the term with $PV^*$ have exponentially small norms by (273), and the remainder costs $C_{D_0}\theta^2$. For the energy the linear term vanishes by stationarity and the remainder after the quadratic term costs $C_{D_0}\theta^3$ by the bounded commutator.

Now take $L=t^{2/\beta}$ and $p=e^{-b_1t}$. Starting from the thermal state apply the two alternatives in the entropy argument with probabilities $1-p,p$ at each of at least $c(R/L)^3$ separated positions. On every step the probability of the corresponding $P$ in the mixture is at most $2p$ for large $t$, and in the rotated state it is at least $\theta^2(q-\eta)$. The mean energy increase is bounded by $p\theta^2(b_0' q+\eta)$ because all earlier unitaries commute also with the local energy difference. Indeed that difference is an integral of conjugates of the time derivative.

The entropy gain is at least
$$
              p\big(\theta^2(q-\eta)\log(1/(2p))-\log 2\big).
$$
Keep just the rotated state's relative entropy against the mixture, multiplied by $p$, and use the binary measurement $P,1-P$. To recall the latter bound, for input and reference densities $\sigma,\tau$ compress the positive operator $X\mapsto\tau X\sigma^{-1}$ on Hilbert–Schmidt matrices to the normalised vectors $P\sqrt\sigma,(1-P)\sqrt\sigma$, omitting zero components. The compressed form is diagonal with entries the ratios of reference to input probabilities by cyclicity. The densities here are faithful. The resolvent variational inequality integrated for $-\log$ bounds the full expectation at $\sqrt\sigma$ below by that of the compression. The full expectation is the relative entropy by the two eigenbases, and the binary entropy is at most $\log 2$.

Take $\eta$ so small that $b_1(q-\eta)>b_0'q+\eta$. The initial thermal energy at time $R$ is $o(R^3)$ by convexity and the pressure bound at time $R/2$. The Gibbs inequality at $t$ therefore gives, on sending $R$ to infinity at fixed $t$,
$$
                     P_1(t)\ge c' L^{-3} e^{-b_1t}
$$
for all sufficiently large $t$. Taking $b_1\downarrow m_*$ proves (272).

## A third period in the two-period comparison

The factor $2^N$ in (266) can be avoided on a growing interval of scales by retaining one more finite period. Put
$$
        H_K(t)=t^4p(\infty,t,t,Kt),\qquad K\ge 2.
$$
Here $K$ is an aspect ratio. We have
$$
        C_2(t)\le H_K(t)\le C_2(t)+2K^{-2}C_3(t)                  \tag{275}
$$
by (68an.302). For an absolute $\epsilon>0$ suppose at $h=t/K$ that
$$
            K^5 C_1(h)+K^3 C_2(h)+K^{-1} C_3(h)\le\epsilon .
                                                                    \tag{276}
$$
Then for $1\le R/t\le2$,
$$
 H_K(R)\le H_K(t)+C\log(R/t)
                         \big(K^{-2} H_K(t)+C_1(t)\big).           \tag{277}
$$
In particular, if (276) holds throughout $t_0\le t\le t_1$, then
$$
 C_2(t_1)\le
 (t_1/t_0)^{C/K^2}\left[C_2(t_0)+2K^{-2}C_3(t_0)
                   +C\int_{t_0}^{t_1} C_1(t)\frac{dt}t\right].      \tag{278}
$$
The multiplier is bounded for $\log(t_1/t_0)=O(K^2)$.

Indeed for $h\le b,d$, in (252) we have
$$
 f(h)\le \frac{bd}{h^2}C_1(h)
         +2\left(\frac b d+\frac d b\right)C_2(h)
         +\frac{4h^2}{bd}C_3(h).                                  \tag{279}
$$
Drop the subtracted pressure and use (68an.302) separately at $b,d$ with comparison length $h$. For $t\le b\le R$ and $d=Kt$, (276) makes the right side at most $\pi/K^2$. Hence $D_{\sqrt2/K}(t)=0$ by (252) with $\nu=1/K$. This is where the finite third period is used.

Write $u=R/t$. By (252), on lengthening $t$ to $R$ with these two spectators the excess over $p(\infty,\infty,b,d)$ decreases by at least the factor
$$
        q=u^{-2}(1+2/K^2)/(1+2/(K^2u^2)),
$$
in the sense that the new excess is at most $q$ times the old one. Change the first two lengths successively and finally increase $Kt$ to $KR$ by monotonicity. Thus
$$
       H_K(R)\le u^4 q^2 H_K(t)
            + u^4(1-q^2)\big(C_1(t)+2K^{-2} C_2(t)\big),
$$
where we bounded $t^4 p(\infty,\infty,b,Kt)$ by shortening $b$ to $t$ and applying (68an.302). Now $u^4q^2-1\le C K^{-2}\log u$ and $1-q^2\le C\log u$. This proves (277). Iterate on a partition in $\log t$ and take its mesh to zero, using continuity of the pressures and (275), to obtain (278).

## A finite range of lengths with several leading states

Use the continuum relative partition function $Z=\exp J$ of (242). On a spatial box with lengths $\mathbf b$ let $p_i$ be the normalised transfer weights at time $t$, in decreasing order and with multiplicities. For an integer $k\ge2$ put
$$
   d_k(t;\mathbf b)=k!\sum_{i_1<\cdots<i_k}p_{i_1}\cdots p_{i_k},
   \qquad d(t)=\sup_{\mathbf b\in[t,2kt]^3}d_k(t;\mathbf b).
$$
Thus $d_k$ is the probability that $k$ independent draws give distinct indices. It is unchanged by a vacuum subtraction. We will prove that for a constant $B_k$ depending only on $k$,
$$
       d(t)\le (2B_k)^{-1}\quad\Longrightarrow\quad
                      d(2t)\le B_k d(t)^2 .                     \tag{280}
$$
In particular the hypothesis at one $t$ gives a positive gap for every selected state of the given limit. There is no assumption on the separation of the first $k-1$ levels. We only use integer multiplicities and the transfer formula in the four directions for the recursion.

Write $m=k-1$, $K=k(k-1)$. If $d_k\le\delta\le1/2$, then
$$
       p_1\ge 1/K,\qquad \sum_{i>m}p_i\le\delta^{1/m}.
$$
Indeed the probability of a collision is at most $\binom{k}{2}\sum_i p_i^2$. For the tail, condition successively on distinct earlier draws. The mass still available at each step after the first is at least the tail. At the doubled time the weights are $p_i^2/\sum_j p_j^2$, so
$$
                d_k(2t;\mathbf b)\le K^k d_k(t;\mathbf b)^2 .      \tag{281}
$$
Use $\sum p_i^2\ge1/K$ and bound the sum of squares of the products by the square of their sum.

**Changing a spatial length.** Put $r=2kt$. Suppose $d_k(t;\mathbf b)\le\delta\le1/2$ for all triples with lengths in $[t,2r]$ of which at most $j$ exceed $r$, $0\le j<3$. We bound the same probability with one additional long side $y\in[r,2r]$, holding the other two sides $b,c$ fixed. For $1\le a\le k$ put
$$
    Z_a(y)=Z(at,y,b,c),\qquad
    \lambda_a=\lim_{y\to\infty}y^{-1}\log Z_a(y).
$$
Since $Z_a\le Z_1^a$ by the time trace, $\lambda_a\le a\lambda_1$. Take $y$ as time. The spatial triple $at,b,c$ satisfies the induction hypothesis since $at\le r/2$. Thus for $y\ge r/2$,
$$
 \begin{aligned}
     Z_a(y)e^{-\lambda_a y}
       &=\sum_{i=1}^{m} e^{-y E_{a,i}}+e_a(y),\\
       0\le e_a(y)&\le K^k\delta,\qquad
       1\le Z_a(y)e^{-\lambda_a y}\le K ,
 \end{aligned}                                                     \tag{282}
$$
where $E_{a,i}$ are excitation energies. At $t$ the sum in vacuum units is at most $K$, and the tail is at most $K\delta^{1/m}$. Raise the weights to the power $y/t\ge k$ and use that each is at most one. This gives (282), including when there are fewer than $m$ states by omitting absent terms.

The distinct-index numerator is the signed sum
$$
       Z_1(y)^k d_k(t;y,b,c)
             =\sum_{\pi\in S_k}\operatorname{sgn}(\pi)
                   \prod_{C\ {\rm cycle\ of}\ \pi} Z_{|C|}(y).
                                                                    \tag{283}
$$
Indeed on expanding in indices, permutations within any repeated class cancel. Multiply by $e^{-k\lambda_1 y}$ and insert (282). The error from all omitted tails is at most $E\delta$ for $E=k!\,kK^{2k}$ by telescoping. Group the retained terms by the counts $n_{a,i}$ of cycles of length $a$ assigned the $i$th transverse energy. Their common exponential is
$$
       \exp\left(-y\sum_{a,i}n_{a,i}
                           (a\lambda_1-\lambda_a+E_{a,i})\right).
$$
All rates are nonnegative. Since $\sum_{a,i}a n_{a,i}=k$, the resulting sum $P(y)$ has at most
$$
         N=[z^k]\prod_{a=1}^k(1-z^a)^{-m}\le 2^k e^{2m}
$$
exponentials, by evaluation at $1/2$ and $-\log(1-v)\le 2v$ for $0\le v\le1/2$. On $r/2\le y\le r$ its modulus is at most $(K^k+E)\delta$.

Only finitely many values are needed. Put $h=r/(2N)$ and take $y\in[r,2r]$, $u=(y-r/2)/h\in[N,3N]$. Then
$$
        |P(y)|\le 2^{4N}\max_{0\le i<N}|P(r/2+ih)|.
$$
Indeed for each exponent $-\lambda$ of $P$ put $\rho=e^{-\lambda h}$. Interpolate $z^u$ at the distinct $\rho$ in $[0,1]$ by a polynomial of degree below $N$. The Newton coefficient of order $j$ costs at most $\binom{3N}{j}$ by the divided difference formula, since $u\ge N$. The corresponding product of linear factors has absolute coefficient sum at most $2^j$. Thus the polynomial has absolute coefficient sum at most $2^{4N}$. Applying it separately to each exponential gives the bound with the same coefficients for the whole sum. Since $Z_1(y)e^{-\lambda_1 y}\ge1$, (283) gives $A_k\delta$ for the new probability, with $A_k=2^{4N}(K^k+E)+E$. Three steps and (281) prove (280) with $B_k=K^k A_k^6$. Its smallness hypothesis ensures all intermediate bounds are below $1/2$.

In fact at the starting time it suffices to take the maximum over spatial triples with each entry in
$$
          \{t,2t,\ldots,2kt\}\ \cup\
                 \{kt+i kt/N:0\le i<N\}.
$$
The extension proof uses only these lengths as inputs, including for the transverse triples with entry $at$. It gives the same bound on adjoining the entire interval $[r,2r]$ to the set. After doubling time this covers the required integer multiples and the entire upper half $[k(2t),2k(2t)]$. Keep this upper half at every subsequent step. By (283) the initial condition only uses the relative partition functions at these spatial lengths and time lengths $t,2t,\ldots,kt$.

**The positive spectrum.** Fix a starting length $t_0$ satisfying (280) and write $t_j=2^jt_0$. Taking the maximum on the indicated sets in the finite version, $d(t_j)\le B_k^{-1}2^{-2^j}$. For each large ordinary spatial side $R$ choose $j$ with $kt_j\le R<2kt_j$. On the cubic section of side $R$ we have
$$
       \sum_{i>m}e^{-t_j E_{R,i}}\le K d(t_j)^{1/m},
         \qquad E_{R,i}\ge\mu=\frac{\log 2}{2m t_0}\quad(i>m)       \tag{284}
$$
for all sufficiently large $j$. Here again energies are in vacuum units. In particular $F_R(R)\le K$. Pass to a subsequence of the given periods on which the first $m$ energies converge in $[0,\infty]$, padding if necessary.

Use the two-insertion trace in the proof of (245), with a fixed word $Y$ of width $b$ and fixed gap $t$. The norm bound on its insertion is uniform since $F_R(R)\le K$. In the complementary transfer of length $R-2b-t$, (284) permits removal of the tail in trace norm. Among the first $m$ energies only those tending to zero can contribute there. On these indices replace the complementary weights by $e^{-R E_{R,i}}$ at cost $o(1)$. In the transfer of length $t$ the tail costs at most $C_Y e^{-\mu t}$ in the pairing. The first $m$ terms are exponentials with nonnegative bounded coefficients, independent of $t$ after the replacement. Extract the coefficients at fixed $Y$ before taking $t$ large. The resulting Laplace transform on $[Y]$ is a sum of atoms at the finite limiting energies plus a nonnegative remainder bounded by $C_Y e^{-\mu t}$. Indeed before the limit the remainder is the transform of a positive measure supported on $[\mu,\infty)$ of bounded mass; one may take a weak limit on the one-point compactification. These comparisons use only the trace estimates at fixed $R$, as after (245).

The [Poincaré representation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1107) in the periodic limit has no positive energy eigenvalue. If a vector had energy $E>0$, its scalar product with its boost by rapidity $s\ne0$ in direction one could only come from the spatial momentum level $p_1=\pm E\tanh(s/2)$, with sign fixed by convention. Its spectral measure has at most countably many such atoms, contradicting strong continuity at zero. Consequently the original spectral measure vanishes on $(0,\mu)$. Density and the selection argument after (245) give the claimed gap on the entire reflection space and in every selected state.

**A subsequence suffices.** In the notation of (256), the full gap follows if there are arbitrarily large $R$ along which
$$
                          D(R)=O(1),\qquad C_2(R)\to0 .              \tag{285}
$$
Here is why simultaneous smallness on a long interval can be recovered. For $u\ge R$ pressure monotonicity gives $C_2(u)\le(u/R)^4 C_2(R)$. Apply (257) with $a=1/3$ repeatedly, stopping in $[R,3R]$, where $C_3\le81D(R)$. With $\sigma=\log(125/81)/\log3>0$ this gives
$$
        C_3(u)\le C\big((R/u)^\sigma D(R)+(u/R)^4 C_2(R)\big).
                                                                    \tag{286}
$$
Choose $h\to\infty$ with $h^4 C_2(R)\to0$. Then $C_3$ tends uniformly to zero on $[\sqrt h R,hR]$. Its logarithmic integral on $[R,hR]$ stays bounded. Thus the positive variation of $D$ there is bounded by $uD'(u)\le4C_3(u)$, and nonnegativity gives bounded total variation. Divide the latter half in logarithmic length into a growing number of intervals of growing logarithmic length. On one the oscillation tends to zero. Take its geometric midpoint $t$ and extract a limit for $D(t)$.

On every fixed range of ratios about $t$, the relative partition functions therefore converge uniformly to the same finite number. Indeed sandwich the log partition by the two cubes as before (243), using the small limiting slopes. By (243) this number is an integer $m\ge1$. For $k=m+1$ the mass outside the first $m$ states tends uniformly to zero for time $t$ and sides in $[t,2kt]$, by applying (243) on this fixed enlarged range. The probability of $k$ distinct indices is at most $k$ times this tail probability. Thus (280) applies at one of the chosen sizes. This proves the implication from (285).

**Starting at a single size.** The use of $C_2$ in (276) can be confined to the starting estimate. There are absolute $c,b_*>0$ such that, if $0<b<b_*$ and
$$
 C_2(t_0)\le b,\qquad C_3(t_0)\le1,\qquad
 \sup_{t_0\le t\le T} C_1(t)\le b^{5/3},\qquad
                 T=t_0\exp(c b^{-2/3}),
$$
then
$$
       \sup_{t_0\le t\le T} C_2(t)\le32 b,\qquad
       \sup_{t_0\le t\le T} D(t)\le D(t_0)+C.                     \tag{287}
$$
In particular the unknown intermediate values of $C_2$ need no a priori bound.

Take $K=\kappa b^{-1/3}$ with $\kappa\in(0,1)$ small and fixed. Up to $K t_0$ applying the comparison before (266) twice gives $C_2(t)\le4b+(1+2K^2)b^{5/3}\le7b$. Up to a first arrival at $32b$, (257) at ratio $1/16$ gives
$$
                 C_3(t)\le C\big((t_0/t)^{5/4}+b\big).
$$
Indeed the multiplier is $16^4(2/257)^3<16^{-5/4}$ and $C_3(t)\le16^4$ on the initial factor sixteen. Hence $2K^{-2}C_3(Kt_0)=o(b)$. Starting at $K t_0$, (276) holds up to that first arrival since its left side is at most $\kappa^5+32\kappa^3+O(1/K)$. Choose $\kappa$ first, then $b_*$ small. The right side of (278) started there is at most $\exp(Cc/\kappa^2)(8+C c)b<32b$ for $c$ sufficiently small. This excludes the first arrival by continuity. Integrating the slope bound $tD'(t)\le4C_3(t)$ proves the second estimate.

**Allowing the initial multiplicity to grow.** Under the assumptions of (287), there is an absolute $c_*>0$ such that, for sufficiently small $b$, the full gap follows from
$$
                           e^{D(t_0)}\le c_* b^{-1/3}.              \tag{288}
$$
The value of $t_0$ is arbitrary. We prove this because the constant $B_k$ in (280) grows too rapidly to use (288) directly.

Argue by contradiction on a sequence with $b\downarrow0$, $e^{D(t_0)}=o(b^{-1/3})$ and no gap. Put $n=\lfloor b^{-1/3}\rfloor$. On the latter logarithmic half of the range in (287), $C_3\le C b$ and $e^D=o(n)$ uniformly. The positive variation of $e^D$ there is at most its supremum times $4\int C_3(t)\,dt/t$, so its total variation is $o(n)$ by nonnegativity. There are at least $c' n$ disjoint intervals of logarithmic length $4n$ in this half. On one the variation is $o(1)$. On rectangles in this interval with ratios at most $24$, the slope comparison preceding (243) costs $O(b)$ in the log. Hence $Z$ differs from one common value by $o(1)$ in absolute size. This value is within $o(1)$ of an integer $m\ge1$. Indeed in (243) the mass below $1/2$ and the sum of squared deviations above it are $o(1)$, so $2Z(R)-Z(2R)$ with the same spatial section is within $o(1)$ of the number above $1/2$. In particular $k=m+1=o(n)$.

Choose $n+1$ consecutive dyadic lengths $r_j$ inside this interval with $24r_j$ still inside. Put
$$
        h_j=\sup_{\mathbf a\in[1,12]^4}|Z(r_j\mathbf a)-m|,
        \qquad \epsilon=\max_{0\le j\le n}h_j=o(1).
$$
The constants in the polynomial argument for (244) are independent of $m$ since (243) controls the sum of squared errors and the tail, and the first trace controls the signed sum on the leading states. The same count $m$ applies at each spatial length by the $2Z(R)-Z(2R)$ comparison. Extension to $[1,24]^4$ costs only a fixed factor by extending each variable once. Thus for $1\le j\le n$, comparing successive polynomials and stopping at $n$ gives
$$
 h_j\le C\left[\sum_{i=j-1}^{n-1}16^{-(i-j+1)}(h_i^2+h_{i+1}^2)
                           +16^{-(n-j+1)}\epsilon\right].
$$
Multiply by $2^{\min(j,n-j)}$ and take the maximum $G$ over $j$. The weights change by a factor at most two per step, so $G\le C\epsilon+C\epsilon G$. Consequently $h_j\le C e^{-c n}$ on the middle third. On this third the same order with smaller $c$ holds on $[1,4k]^4$. Indeed to double the available upper length in one variable use the three traces at one quarter, one half and three quarters of that upper length and the Taylor bound following (243). This costs a fixed factor each time. There are only $O(\log(2k))$ steps.

On the middle third we can now replace (280) by
$$
         d(2t)\le e^{C k} d(t)^{2\theta^3},
                \qquad t=r_j,\quad \theta=9/10.                  \tag{289}
$$
Here all probabilities at time $t$ with sides in $[t,4kt]$ are already at most $e^{-c'n}$ by the tail estimate from (243) and the union bound on the $k$ draws. To prove (289) repeat (283) in the three successive spatial extensions. With $r=2kt$ keep the unnormalised leading $m$ terms of each $Z_a(y)$ in that formula. Their weights at $y=t$ differ from one by $O(e^{-c''n})$ by (243) on the enlarged range. Thus at $|y|\le A r$ their absolute values are at most two for any fixed $A$, since the exponents are multiplied by at most $2Ak$. Divide (283) by $m^k$. The resulting retained sum is bounded by $4^k$ on this disc since
$$
        \sum_{\pi\in S_k} (2m)^{\#\text{cycles of }\pi}
              =\prod_{j=0}^{k-1}(2m+j)\le (4m)^k
$$
by inserting successive labels into cycles. With $\delta$ the current probability bound, each unnormalised tail at time $t$ is at most $(2m)^k 2^m\delta/k!\le e^{Ck}\delta$. Indeed keep just the selections of all $m$ leading weights, each at least $1/2$, and one further index in the distinct draws. Raising the tail weights to powers at least one does not increase them. Telescoping the products and using the same cycle count bounds the error by $e^{Ck}\delta$ on $[r/2,2r]$. The retained sum therefore costs at most $e^{Ck}\delta$ on $[r/2,r]$.

For an analytic function bounded by one in $|y|\le A r$ and by $\delta$ on $[r/2,r]$, the bound on $[r,2r]$ is $C\delta^\theta$ for $A$ sufficiently large. Indeed truncate the Taylor series at the first degree $l$ with $(2/A)^l\le\delta$. The remainder on $|y|\le2r$ is $O(\delta)$. Interpolation at $l+1$ equally spaced nodes of the smaller interval costs at most $C_0^l$ by the Lagrange formula. Choose $A$ so that $\log C_0/\log(A/2)<1-\theta$. The zero case follows by analyticity. Apply this after division by the common exponential bound, then restore the tail and divide by $(Z_1(y)/m)^k\ge 2^{-k}$. For the doubling in (281) retain the factor $1/k!$ from squaring the sum over subsets. Since $\sum p_i^2\ge c/m$ by the leading weights, its multiplier is at most $(m/c)^k/k!\le e^{Ck}$. The three extensions and doubling give (289).

Since $2\theta^3>1$ and $k=o(n)$, iteration over the middle third makes $-\log d$ at least $e^{c'''n}$, starting at $c'n$ and subtracting $O(k)$ at each step after multiplication by $2\theta^3$. This exceeds $\log(2B_k)\le \exp(C k)$. We may now apply (280) without any further length restriction, proving the implication from (288).

**The pressure after the induction.** In fact the existence of a starting scale in (280) for some $k$ is equivalent to (241), and also to (285). We prove the remaining direction. In the finite version retain every length already treated when doubling time. At step $j$ this allows the initial set together with $[2kt_0,2kt_j]$ for each spatial length. Indeed the previous set supplies all $at_j$ and the interpolation points, and one adjoins $[2kt_j,4kt_j]$. The proof of (282) never uses a lower bound on the unchanged sides. Thus (281) applies also on the old set at the next step. For each fixed spatial triple with entries at least $2kt_0$, let $j\to\infty$ in (284). The excitation energies above the first $m$ are uniformly at least $\mu$ on **all** these triples.

By (235) and (284), $D(R)$ stays bounded for large $R$. Indeed $A(R)\le2\log F_R(R/2)$ and $F_R(R/2)\le m+o(1)$. Set
$$
             W(\mathbf a)=\limsup_{R\to\infty}Z(R\mathbf a),
                             \qquad a_i>0 .
$$
This is finite by shortening to the smallest length and separately convex by the trace formula. Its values on the diagonal are bounded by a constant $C$ independent of the common argument. With three arguments fixed, say $\mathbf b$, one has
$$
                 \limsup_{s\downarrow0}W(s,\mathbf b)\le m .
$$
Indeed for fixed $s>0$ the contribution above the first $m$ in vacuum units at time $sR$ is at most $e^{-\mu sR/2}$ times the trace in vacuum units at $sR/2$. The latter is bounded in $R$ by the same shortest-length estimate. The log of the removed vacuum weight is
$sR^4(\prod b_i)p(\infty,R\mathbf b)\le C_{\mathbf b}s$
by shortening to the smallest spatial length. This proves the face bound with the limits in the stated order.

For any $\mathbf a$ increase a single coordinate to $\max a_i$ or send it to zero in the convex bound on that interval. The value is at most the larger of $m$ and the value at the increased coordinate. Repeating gives $W(\mathbf a)\le\max(m,C)$ everywhere. But the largest term alone gives $W(s,1,1,1)\ge\exp(s\limsup_R C_3(R))$. Letting $s\to\infty$ proves (241). Now (242)–(243) bound the largest weight before vacuum subtraction by $1+O(e^{-\gamma R/2})$, so
$$
              0\le C_1(R)\le C_2(R)\le C_3(R)
                                     \le C'e^{-\gamma R/2}.        \tag{290}
$$
Conversely (241) implies (285), which gave the finite starting estimate for some $k$.

**Restrictions on the starting box.** Let $\delta$ be the maximal initial probability on the finite set of (280), $\delta\le1/2$, and put $Q=\log(m/(1-\delta^{1/m}))$. Then
$$
          C_i(t)\le \left(30+\sum_{a=1}^i(2k)^a\right)
                               \frac{Q}{(2k)^4},\qquad 1\le i\le4. \tag{291}
$$
Here $C_4=D$. The tail bound after (280) gives $p_1\ge (1-\delta^{1/m})/m$, so the time-$t$ log trace in vacuum units is at most $Q$ on each tested section. In particular $D(2kt)\le30Q$ by (235) and decreasing vacuum-normalised traces on this section. Change the lengths $2kt$ successively to $t$. The increase of pressure at step $a$ is at most the drop on sending the new length to infinity, at most $Q/(t^a(2kt)^{4-a})$. Sending the remaining lengths to infinity proves (291).

For the threshold in (280) a further restriction comes from the nontriviality of the Wilson square. Retaining the factor $1/k!$ in (281) gives $d(2t)\le (B_k/k!)d(t)^2$. Thus at that threshold (284) holds also with
$$
                           \mu=\frac{\log(2k!)}{2(k-1)t_0}.
$$
Indeed the iterated probability is at most $(k!/B_k)(2k!)^{-2^j}$. Choose one square with the positive contrast in [the small-square theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L891). Its vector has nonzero spectral measure in some fixed bounded positive interval $(0,E]$ since the second time difference kills the zero energy. Therefore every successful starting time for this threshold satisfies
$$
                    t_0\ge \frac{\log(2k!)}{2(k-1)E}.              \tag{292}
$$
In particular one cannot obtain (280) at arbitrarily small physical times by increasing $k$. The obstruction concerns this sufficient threshold.

The unresolved step is to establish the starting estimate (280) for a Wilson continuum limit, or to bound the pressures entering (285) or (287)–(288). The recursion uses neither an assumed vacuum multiplicity nor a prior gap.

## Variation of individual energies with a period

Keep two periods $b,d$ fixed. For this argument subtract $p(\infty,\infty,b,d)$, so
$$
 \begin{aligned}
  G(t,l)&=tlbd\,[p(t,l,b,d)-p(\infty,\infty,b,d)],\\
  Z(t,l)&=e^{G(t,l)}=\sum_i e^{-tE_i(l)},\\
  g(l)&=-\min E_i(l)=lbd\,[p(\infty,l,b,d)-p(\infty,\infty,b,d)] .
 \end{aligned}
$$
The energies include multiplicities. The function $g$ is convex as the limit of $G(t,l)/t$ and decreases to zero by (68an.275). For $0<h<l$ the following bounds hold on the complete trace:
$$
 \begin{aligned}
   (l-h)|E_i'(l)|&\le E_i(l)+g(h),\\
   (l-h)|G_l(t,l)|&\le -tG_t(t,l)+t g(h).                         \tag{293}
 \end{aligned}
$$
At a crossing the first assertion is about the multiset of first-order changes of that group of energies. It holds for both one-sided derivatives in increasing order. The second assertion divided by $bd$ passes in integrated form to one or both infinite spectator lengths. The ground contribution on the right is essential.

**A complex time bound.** The two-variable trace has the continuation $|\arg T|+|\arg z|<\pi/2$ by the logarithmic Chebyshev argument in [(68an.274)](LATTICE_MASS_GAP.md#L8956). Indeed on either separate half-plane the modulus is bounded by the trace at the real parts, using the corresponding direction as time. Fix $0<s<t$ and $l>h$. For each fixed $0<\rho<1$,
$$
 \limsup_{u\to\infty}\ \sup_{|\zeta|\le \rho(t-s)(l-h)}
       |Z(t+iu,l+\zeta/u)|\le Z(s,l)e^{(t-s)g(h)} .              \tag{294}
$$
The bound holds locally uniformly in $l$.

Use $0\le\Re w\le1$, $\alpha=\pi/2$ and the maps
$$
 T(w)=s+L e^{i\alpha w},\qquad
 z(w)=h+(l'-h)\frac{(1+\delta)q}{1+\delta q},\qquad
 q=e^{i\phi(1-w)},\quad |\phi|<\alpha ,
$$
where $\delta>0$ and $l'>h$. On the first edge $T$ is real and on the second $z$ is real. The range of $z$ lies in a fixed compact subset of the right half-plane with $\Re z\ge h$. On both edges we have
$$
   \log|Z(T,z)|-g(h)\Re(T-s)\le G(s,\Re z)
$$
by the limiting time slope and monotonicity of $g$. The left side at $w=x\in(0,1)$ is bounded by the Poisson integral of the right side. To justify this first decrease the angle in $T$ slightly. The two arguments then have absolute sum bounded strictly below $\pi/2$. The positive part of the log grows at most as $C_L(1+e^{\alpha|\Im w|})$. In the joint continuation centre the real intervals at the logarithms of the moduli and use the separate trace bounds there, linear in the larger time since the real lengths stay bounded below. The harmonic measure of the ends at heights $\pm M$ is $O_x(e^{-\pi M})$. Take $M\to\infty$ and then restore the angle at fixed $L,x$.

Choose $L=|t-s+iu|$ and $\alpha x=\arg(t-s+iu)$. Then $T(x)=t+iu$, $x\to1$, and
$$
      u(z(x)-l')=\frac{i\phi(t-s)(l'-h)}{\alpha(1+\delta)}+o(1)
$$
uniformly with first derivatives in $l',\phi$ on compact sets. Choose $\delta$ with $\rho(1+\delta)<1$. Varying $u(l'-l)$ in a fixed bounded interval and $\phi$ in a compact subinterval of $(-\alpha,\alpha)$ covers the disc in (294) for large $u$, by convergence to an invertible real affine map in these two parameters. The Poisson integrals converge uniformly to $G(s,l)$ since the second edge values are uniformly continuous near $w=1$ and both edges are uniformly bounded. This proves (294).

**Recovering the levels.** For any smooth compactly supported function $\chi$, $\sum_i\chi(E_i(l))$ is smooth in $l$. In fact apply Fourier inversion to $e^{tE}\chi(E)$. The $j$th length derivative of $Z(t+iu,l)$ costs $C_j(1+|u|)^j$ by (294) and Cauchy's inequality, using conjugation at negative $u$. Counts on energy intervals with endpoints off the spectrum are locally constant when the endpoints stay in small spectral gaps. Indeed smooth majorants supported in these gaps have sums tending to zero, excluding even a single level near the endpoints by integrality. Smooth cutoffs between them then count the levels.

At a level $E$ of multiplicity $m$ take these cutoffs around $E$. The sum over the cluster of $(E_i(l+x)-E)^2$ is smooth, nonnegative and zero at $x=0$, hence $O(x^2)$. Each displacement is $O(|x|)$, so the $j$th power sum of displacements is smooth and $O(|x|^j)$. Taylor expansion through order $j$ shows that the power sums of the quotients by $x$ have limits, identical from the two sides. The first $m$ sums determine the limiting multiset by Newton's identities. Denote its members by $d_i$.

Choose $u_n\to\infty$ with $e^{-iu_n E_i(l)}\to1$ for all levels, by simultaneous approximation on successive finite sets. For fixed real $v$,
$$
           Z(t+iu_n,l+v/u_n)\longrightarrow
                   \sum_i e^{-tE_i(l)}e^{-iv d_i}.                 \tag{295}
$$
The energy tails are uniformly small by the trace at $t/2$, and on bounded intervals use the multiset limits. By (294) the Fourier transform on the right is analytic in $|v|<(t-s)(l-h)$ with modulus at most the right side of (294). Its even Taylor coefficients after multiplication by $(-1)^j$ are the even moments divided by $(2j)!$. Indeed use centred second differences iterated $j$ times and Fatou to obtain finiteness first, then dominated convergence. Summing the hyperbolic cosine series gives absolute exponential moments in the open disc. In particular
$$
    \sum_i \exp(-t E_i(l)\pm (t-s)(l-h)d_i)
                           \le Z(s,l)e^{(t-s)g(h)}                \tag{296}
$$
by approaching the imaginary endpoints and using Fatou. Keep a single term and let $t\to\infty$ at fixed $s$. This proves the first line of (293). The bound is uniform on compact length intervals in the form $|d_i|\le C(E_i+C')$ with fixed $C,C'$. The ordered energies are locally Lipschitz by their one-sided derivatives, first for each index separately, then with this common relative bound. Integration and the shorter time trace justify differentiating the sum, giving the second line. Equivalently apply Jensen to (296) in the time-$t$ weights and let $s\uparrow t$.

**The subtraction between two periods.** An affine function of $l$ may be added to every $E_i$ in the proof of (294) if we use the corresponding maximum of the new limiting time slope on the real range of $\Re z$. Indeed the added log term is bilinear in $T,z$ up to a term proportional to $T$, so the separate trace bounds persist. Take a subgradient $p$ of $g$ at $l$ and add $g(l)+p(z-l)$. For $0<r<l$ use the map
$$
        z(w)=l'+r\frac{q-1}{q+1},\qquad
                   q=e^{i\phi(1-w)} .
$$
It lies in the disc of radius $r$ about $l'$. Its argument is bounded by $|\arg q|$, as is seen by writing it as $((l'+r)q+l'-r)/(1+q)$. The time slope is bounded on the real range by $\Delta_r g+o(1)$ as $l'\to l$, where
$$
                   \Delta_r g=g(l+r)+g(l-r)-2g(l).
$$
Indeed the two endpoint errors from the supporting line are nonnegative and sum to this number. The first-order displacement at $w=1$ now gives radius $(t-s)r/2$ in (294). Repeating (296) gives, with $\varepsilon_i=E_i+g(l)$,
$$
                \tfrac r2|d_i+p|\le \varepsilon_i+\Delta_r g .     \tag{297}
$$
In particular at differentiability points of $g$ this bounds the derivatives of the actual excitation energies. For any two levels,
$r|d_i-d_j|\le 2(\varepsilon_i+\varepsilon_j+2\Delta_r g)$.
This last estimate needs no choice of slope at a corner.

Apply this to the pressure difference $A(R)$ of (235), which is the quantity called $D(R)$ in the [action derivative formula (68an.286)](LATTICE_MASS_GAP.md#L9163). In vacuum units on the spatial cube put $\pi_s(i)=e^{-s\varepsilon_i}/F_R(s)$, $\delta_i=\pi_{R/2}(i)-\pi_R(i)$. Then, with $b=d=l=R$ in $g$,
$$
 \begin{split}
    R A'(R)&=-\sum_i\delta_i\big(R\varepsilon_i+3R^2(d_i+p)\big),\\
    |R A'(R)|&\le (1+6R/r)\sum_i|\delta_i|R\varepsilon_i
                    +6R^2\Delta_r g\,\sum_i|\delta_i|/r.           \tag{298}
 \end{split}
$$
Use the full bulk subtraction in the rectangular log trace. The extra linear term in each energy does not affect a difference of means. Symmetry makes the three spatial derivatives equal after taking the trace, and $\sum_i\delta_i=0$ removes both constant shifts. This proves the identity by differentiation, then (297) gives the inequality. In particular levels with identical energy may be grouped before the subtraction.

For $r=\theta R$, $0<\theta\le1/2$, let $m=R\sum_i\pi_{R/2}(i)\varepsilon_i$. The contribution to the first line of (298) of all levels with $R\varepsilon_i\le a$, using the indicated centring, costs for $0<a\le1$ at most
$$
                 C\theta^{-1}(a+R\Delta_r g)(a+m).
$$
Indeed $\pi_R(i)/\pi_{R/2}(i)=e^{-R\varepsilon_i/2}/q$ where $q=\sum_i\pi_{R/2}(i)e^{-R\varepsilon_i/2}\ge1-m/2$. If $m\le1$, sum the absolute differences on the indicated set to get $O(a+m)$, and for $m>1$ use two. This keeps the cancellation for close levels, but the curvature of the vacuum energy and the contributions at larger excitation energies still need control.

**Removing the loss in the pressure comparison.** The estimate on the individual levels gives
$$
     t^2\big[p(\infty,t,b,d)-p(\infty,\infty,b,d)\big]
                       \quad\text{nonincreasing in }t.             \tag{299}
$$
Indeed let $l\to\infty$ at fixed $h$ in the second line of (293) divided by $l$. By convexity $G_l(t,l)\to g(t)$, and $G_t(t,l)/l\to g'(t)$ at every differentiability point of $g$ by the two secants of the convex functions $G(\,\cdot\,,l)/l$. Thus $g(t)\le-tg'(t)$ almost everywhere. Use local absolute continuity and send either or both spectator lengths to infinity when desired. This proves the sharp coefficient of (253) on every scale, with no condition on the central summands of (254).

In particular for $s\ge r$,
$$
 \begin{aligned}
 C_1(s)&\le(s/r)^2 C_1(r),\\
 C_2(s)&\le C_2(r)+4\int_r^s C_1(t)\frac{dt}{t},\\
 C_3(s)&\le (r/s)^2 C_3(r)
                    +6\int_r^s (t/s)^2 C_2(t)\frac{dt}{t}.        \tag{300}
 \end{aligned}
$$
The first is direct. For $j=2,3$, lengthen each of the $j$ periods from $t$ to $t e^\delta$ successively. The pressure is then at most
$e^{-2j\delta}P_j(t)+(1-e^{-2j\delta})P_{j-1}(t)$
by (299) and monotonicity in the other lengths. Multiply by $(te^\delta)^4$ and sum on a logarithmic partition with mesh tending to zero. This proves (300). It removes both the growing multiplier in (266) and the smallness hypothesis of (278). If the logarithmic integral of $C_1$ is finite at infinity, $C_2$ has a finite limit, since $C_2(r)+4\int_r^\infty C_1(t)\,dt/t$ is decreasing. Its limit could still be positive.

**A consequence for the initial estimate.** The following improves (287)–(288). There is a constant $c>0$ such that the full gap follows if at one physical length $r$, for some sufficiently small $b>0$,
$$
 \begin{aligned}
     C_3(r)&\le1,\qquad b e^{D(r)}\le c,\\
     C_2(r)+4\int_r^{r\exp(b^{-2})} C_1(t)\frac{dt}{t}
                        &\le b .                                  \tag{301}
 \end{aligned}
$$
In particular $C_1$ enters only through its integral on the indicated finite interval.

Suppose otherwise along $b\to0$ with $b e^{D(r)}\to0$. Put $n=\lfloor b^{-1}\rfloor$. Throughout this interval (300) gives $C_2(t)\le b$ and $C_3(t)\le (r/t)^2+3b$. Also
$$
                        e^{D(t)}\le C e^{D(r)}=o(n).
$$
Indeed restart (265) at $x_0=\log r$ on the translated unit mesh. Its bound on $c_3$ by the envelope has a uniform constant by the displayed estimate on $C_3$ and (300), integrating the $c_2$ envelope with $\delta<1$. In the initial bounded range $c_i\le4$ and the log increase costs a fixed constant by the slope bound. Thereafter all comparisons in (260) used at a large cutoff $h$ are inside the range, since $h\le\delta(x-x_0)$ and require only the fixed geometric constants. Thus the proof bounds the log increase by a constant times one plus the integral in (265), here at most $b/4+b$ apart from the constant.

Write $X(x)=e^{D(e^x)}$. On the latter half of the logarithmic interval, whenever $X'\ge0$ we have
$$
                  \operatorname{dist}(X,\mathbb Z)
                           \le3 X C_3(e^x)=o(1)
$$
by (246)'s rounding estimate. Therefore $X$ differs by $o(1)$ from its running minimum on that half. Indeed a rise larger than twice the uniform rounding error would cross an open interval between the permitted integer neighbourhoods, on which the derivative is strictly negative. The minimum has total decrease $o(n)$, and there are at least $c' n$ disjoint intervals of length $4n$. On one of these $X$ has oscillation $o(1)$. The slope comparison for ratios at most $24$ costs $O(b)$ in the log, hence $o(1)$ in the partition function. We now have exactly the interval used after (288), with $k=o(n)$. The same interpolation and (289) give (280), a contradiction.

We do not have the simultaneous smallness in (301) for the Wilson pressure. In particular neither differentiation of the ordinary action nor the monotonicity in (299) gives the necessary decay of the one-period term.

**What contributes to the one-period integral.** In (293) take $l=b=d=R$ after differentiating in the **one** length $l$. Let $\pi_t$ be the time-$t$ weights. At every differentiability point of $P_1$,
$$
   \lim_{R\to\infty}\frac1{R^3}\sum_i\pi_t(i)|E_i+R d_i|
             =-2P_1(t)-tP_1'(t)=:U(t)\ge0 .                      \tag{302}
$$
In particular the absolute value may be taken on each level without changing the limiting signed answer.

Indeed $R^{-3}G(t,R)\to tP_1(t)$, by the definition of the pressure and the vanishing of the two-direction subtraction per volume. Time secants of the convex functions give
$R^{-3}\sum\pi_t E_i\to-(tP_1(t))'$.
At fixed $t$ and each fixed $v>0$ the same normalisation of $G(t,vR)$ tends to $vtP_1(t)$. Take secants in $v$ at one to obtain $R^{-3}\sum\pi_t R d_i\to-P_1(t)$. These prove the signed assertion. For fixed $h>0$ the negative part satisfies
$$
       (E_i+R d_i)_-\le \frac{h(E_i)_++R g(h)}{R-h}.
$$
This follows from (293). The mean of $(E_i)_+$ is $O_t(R^3)$ since $E_i\ge-g(R)$, and $g(h)\le h R^2 P_3(h)$ for $R\ge h$ by shortening the two spectator lengths. Hence the negative part divided by $R^3$ vanishes in mean. The argument uses all multiplicities in the trace.

Set $b_*=\lim_{t\to\infty}t^2P_1(t)$, which exists by (299). Since $tP_1(t)$ is finite and convex, local absolute continuity gives the exact positive decomposition
$$
    \int_r^s C_1(t)\frac{dt}{t}
      =\frac{s^2-r^2}{2}\,b_*
        +\frac12\int_r^\infty
              \big(\min(u,s)^2-r^2\big)u\,U(u)\,du,\qquad s>r.    \tag{303}
$$
Integrate $-(t^2 P_1(t))'=tU(t)$ first to infinity and then against $t\,dt$ on $[r,s]$. The residual term cannot be dropped on the basis of monotonicity. In particular $\int_r^\infty u U(u)\,du$ is finite, whereas a finite logarithmic integral of $C_1$ needs both $b_*=0$ and $\int_r^\infty u^3 U(u)\,du<\infty$.

**Sign of the action contribution.** Write $\mathcal T(t)$ for the response to a common increase of inverse coupling per physical four-volume, divided by the positive scale constant $\gamma$ of (68an.287). Use the balanced comparison there, taking the difference of the rectangle $(t,R,R,R)$ and $t/R$ times the log mass of the cube of side $R$ before the derivative and then sending $R$ to infinity. In continuum variables this is
$$
  -\lim_{R\to\infty}\frac{1}{tR^3}
       \left.\partial_z\right|_{z=0}
       \big[J(e^z t,e^z R,e^z R,e^z R)-(t/R)D(e^zR)\big] .
$$
The sign corresponds to the reference action minus the action in the rectangle. The [scale comparison](LATTICE_MASS_GAP.md#L9180) acts on both shapes by the same factor $e^{-\gamma z}$ for a strength change $z$, as in the [balanced rectangular subtraction](LATTICE_MASS_GAP.md#L9322). Use first compatible $t,R$, where the volume terms cancel and the fixed-period analytic comparison applies. For other lengths use the continuous extension of the continuum derivatives by the product continuation above. The derivative is taken before the thermodynamic limit.

At differentiability points of $P_1$ this gives
$$
             \mathcal T(t)=-4P_1(t)-t P_1'(t)=U(t)-2P_1(t).       \tag{304}
$$
Indeed the cube derivative divided by its volume tends to zero by the two secants at comparable lengths. In the rectangle the time derivative divided by $R^3$ tends to $(tP_1(t))'$ and each spatial logarithmic derivative divided by $R^3$ tends to $tP_1(t)$, as in (302). Thus positivity of $U$ leaves a negative term in the physical action subtraction.

More precisely, at large times through these differentiability points,
$$
              t^2 U(t)\longrightarrow0,\qquad
              t^2\mathcal T(t)\longrightarrow-2b_* .               \tag{305}
$$
For $v>0$ the convex functions $v\mapsto t^2 v P_1(tv)$ tend to $b_*/v$ by (299). Take secants at $v=1$ to obtain $t^2(tP_1(t))'\to-b_*$. This proves (305) including $b_*=0$. By (302) the vanishing in the first assertion holds with absolute values on the individual levels. In particular a positive area coefficient would force the negative sign at every sufficiently large regular time. Ruling it out by this argument still requires a lower estimate on the signed action difference.

**Simultaneous dilation of the three sides.** The leading sign in (305) also holds in mean square over the transfer levels. Use excitation energies $\varepsilon_i(R)$ on a cube of side $R$, and write $\dot\varepsilon_i$ for their right derivatives under $R\mapsto R e^z$ at zero. Put $M=R^3/t^2$. As $t\to\infty$ and $R/t\to\infty$ jointly,
$$
 \sum_i\pi_t(i)\left[
     \left(\frac{\varepsilon_i}{M}-b_*\right)^2+
     \left(\frac{\varepsilon_i+\dot\varepsilon_i}{M}+2b_*\right)^2
                        \right]\longrightarrow0 .                  \tag{306}
$$
Thus for $b_*>0$ the response must persist on states of excitation energy close to $b_* M$. The variation in the second term includes the explicit scaling of the time length.

To prove this, first use energies $E_i^{\rm bulk}$ in the full bulk subtraction. On fixed compact positive ranges of $s,v$,
$$
           \frac{J(st,vR,R,R)}{Mt}\longrightarrow b_* v/s .
$$
Indeed the pressure lies between $P_1(st)$ and the pressure with the three spatial lengths shortened to their minimum. In (263) the excess in the log on that cube is $O(Rt+t^2)$ since $D(t),C_2(t),C_3(t)=O(t^2)$ by (300) and the slope inequality. The same estimate after restoring the volume factor holds for the original shape. Separate secants give the mean limits
$$
   \frac{\langle E_i^{\rm bulk}\rangle_t}{M}\to b_*,
             \qquad \frac{R\langle d_{ij}\rangle_t}{M}\to-b_* ,
$$
where $d_{ij}$ is the level slope in the $j$th spatial length. The energies divided by $M$ concentrate at $b_*$. For either tail at fixed positive distance use the real traces at $(1\pm\delta)t$ and the displayed limit with $\delta$ sufficiently small. Higher moments are uniformly integrable by the same exponential bound for the upper tail and the lower bound $-C_3(R)/R$ for the energies.

For each direction apply (293) with $h=t$. In the two-direction subtraction $g(h)\le h R^2 P_3(h)=O(R^2/t)=o(M)$. Changing back to the full subtraction costs $O(R)$ on both the energy and the length times its derivative. Hence
$$
     R|d_{ij}|\le(1+o(1))E_i^{\rm bulk}+o(M)
$$
uniformly in the levels. Together with the mean limits this gives $R d_{ij}/M\to-b_*$ in thermal mean square. Indeed the negative part of $(E_i^{\rm bulk}+R d_{ij})/M$ tends to zero in mean, its mean tends to zero and its square is uniformly integrable.

One must combine the directional estimates within each multiple level. The localised sums $\sum_i\chi(E_i^{\rm bulk})$ before (295) are jointly smooth in all three lengths. Their separate derivative estimates are locally uniform by (294) and the same argument with the spectator lengths in compact intervals. Multiply by a smooth compact cutoff in the lengths and integrate by parts in the coordinate of largest Fourier frequency to obtain joint smoothness. At a multiple level $E$ the sum of squared deviations of the cluster from $E$ has a minimum zero. Half its Hessian in logarithmic lengths is a nonnegative quadratic form giving the sum of squared first-order slopes in every direction by the power sum proof of (295). This remains true after adding $b_* M$ times the sum of the log increments to the deviations, with $M$ held fixed. The value on $(1,1,1)$ is at most three times the sum on the three axes. Multiply by the common thermal weight and sum. The lowest energy and its logarithmic slopes cost $O(R)$ by the same individual bound with $h=R/2$. Subtracting the lowest level therefore gives (306).

Consequently for $b_*>0$ and fixed $0<\epsilon<b_*$ the number of states with
$$
    |\varepsilon_i/M-b_*|\le\epsilon,\qquad
    |(\varepsilon_i+\dot\varepsilon_i)/M+2b_*|\le\epsilon
$$
is at least $\exp((2b_*-\epsilon-o(1))R^3/t)$. Their total thermal probability tends to one and $\log F_R(t)=(b_*+o(1))R^3/t$. This rules out a contribution of this order from any fixed number of levels. It does not give an upper bound on the number of states with this response.

**The zero-momentum part of (302).** Write $r=vR$, $1\le v\le2$, and use the thermal probabilities $\pi^0_{t,r}$ restricted to zero spatial momentum on the cube of side $r$. Dots denote derivatives with respect to $\log r$. At the same differentiability points as in (302),
$$
     \lim_{R\to\infty}\int_1^2
        \sum_i \pi^0_{t,vR}(i)
         \frac{|\varepsilon_i+\dot\varepsilon_i/3|}{(vR)^3}
                    \frac{dv}{v}=(\log 2)U(t).                    \tag{307}
$$
In (306), with $M$ evaluated at $vR$, the mean square still tends to zero after this projection and integration in $dv/v$. The latter conclusion persists on imposing also the signed spatial permutations and the electric centre projections. The size average permits using the smaller trace without assuming convexity of its logarithm in the spatial lengths.

Here are the details for the projected traces. Write $F^0_r$ for the trace in vacuum units at zero momentum. For $1\le t\le r$,
$$
                1\le F_r(t)/F^0_r(t)\le C r^{12} .                  \tag{308}
$$
Indeed (68an.276) and the trace at $t/2$ put at least half the weight at $\varepsilon_i\le C r^3/t^2$ (enlarge the fixed comparison range down to $1/2$). The momentum bound in (235) puts these states on at most $C r^{12}/t^6$ triples. More precisely the same proof gives $C(1+r^4/t^2)^3$. Each triple costs at most the weight at zero by Fourier inversion using nonnegative real shifts. Thus the log cost is $O(\log r)$.

We justify the spatial derivatives used under the integral. For a fixed rational fractional shift in the three directions the corresponding unnormalised trace with bulk subtraction is continuous in the four lengths. Indeed in each direction separately the projection of the period group has a fixed positive rational fraction of that length as step, with the perpendicular period group and the closing shift fixed as the length varies. The transfer interpolation therefore applies. Its modulus is bounded on compact sets by removing the shift, then successively removing shears of the perpendicular group in the other coordinates. All the ratios of projection steps to lengths in these cuts are fixed positive rationals. Use the simultaneous rational approximations of (68an.271) first on a countable dense set and then separate normality. Thus finite translation projections have continuous traces. The spectrum and momentum labels agree with those used in (235), by continuity in the lengths for each rational shift and the coordinate marginal bounds. More explicitly, on a compact length interval the labels below any given energy are bounded by (68an.278), and the ordinary traces at half time give uniform energy tails. Passing from the dense set on each fixed finite group and then increasing the orders recovers the integer triples with those marginals. Positivity of the shifted trace persists.

The weights counting zero-momentum states in any isolated energy cluster are locally constant as long as the cluster boundaries stay off the spectrum. Indeed use a finite translation projection with order larger than all the labels in the cluster, and recover the count by continuous compactly supported energy cutoffs, approximating after one heat factor by polynomials in a further heat factor. Thus the ordered levels in that sector are continuous selections of the ordinary ordered levels, locally from finitely many of them. They are locally Lipschitz with the same relative derivative bound. To see this one can use the one-sided difference quotients of a selection, restricting to the finitely many branches through its value. At almost every length all the ordinary levels are differentiable and equal levels have the same derivative. The summable tails with one energy factor then give
$$
      \partial_{\log r}\log F^0_r(t)
                     =-t\sum_i\pi^0_{t,r}(i)\dot\varepsilon_i
$$
almost everywhere, with local absolute continuity.

In detail, for $1\le t\le r/2$ the one-length inequalities with $h=t$, and the vacuum bound at $h=r/2$, give
$$
       |\dot\varepsilon_i|/3\le
              (1-t/r)^{-1}\varepsilon_i+C r^2/t .                \tag{309}
$$
Telescope the changes of the three lengths before taking the derivative of an ordered level. At each step one can use the two-direction subtraction of (293), with the other two lengths fixed. Its difference from full bulk subtraction and the corresponding logarithmic derivative in the varying length are $O(r)$ by (300). The error from $g(t)$ is at most $Ct r^2 P_3(t)\le Cr^2/t$. This proves (309) also through crossings in the almost-everywhere sense used here. For fixed smaller $t$ the constant may depend on $t$.

By (308), $r^{-3}\log F^0_r(t)\to tP_1(t)$, and time secants give convergence of the energy densities. For the length derivative integration by parts gives
$$
 \int_R^{2R}\frac{\langle\dot\varepsilon\rangle_{t,r}^0}{r^3}
             \frac{dr}{r}
   =-\frac1t\left[\frac{\log F^0_r(t)}{r^3}\right]_R^{2R}
      -\frac3t\int_R^{2R}\frac{\log F^0_r(t)}{r^3}\frac{dr}{r}.
$$
The limit is $-3(\log2)P_1(t)$. The negative part in (307) is negligible by (309). In the joint limit of (306) the same calculation applies after multiplying by $t^2$, since the error $O(\log r)$ is $o(r^3/t)$. The concentration proof by real time secants and the moment tail estimate hold for the projected traces by (308). This proves the mean square assertion, using (309) for uniform integrability. The two remaining projections retain at least $1/(48\cdot8)$ of this trace by (68an.282). Hence they preserve convergence to zero of the nonnegative mean square, also with upper integrals if the subsequences for these projections are taken separately at each size.

**The contribution lost on projection.** Put $R=st$, $s,t\ge1$. In vacuum units write $L_1,L_2$ for the log traces at time $t$ on the spatial boxes $(R,R,R)$ and $(t,R,R)$, restricted to zero momentum and to invariance under the electric centre transformations and the signed permutations preserving the side lengths. There is a constant $C$ such that with $B=C+12\log R$ and all $C_j,D$ evaluated at $t$,
$$
 \begin{aligned}
  -B-3s C_1-3 C_2/s-C_3/s^3
       &\le L_1-s^3 C_1\le D+6s C_2+3 C_3,\\
  -B-2 C_2-C_3/s^2
       &\le L_2-s^2(C_2-C_1)
                \le D-C_2+2(C_3-C_2)\log s .                      \tag{310}
 \end{aligned}
$$
In particular the pressure contribution of the second finite period is determined by the invariant sector with an error at most logarithmic in the large aspect ratio in the log trace at fixed $t$.

For the projection use the proof of (308) on either section. The trace at half time has log at most $C R^3$ by the pressure bound at shortest side $1/2$. Hence half the weight has excitation energy at most $C'R^3$. The component estimate (68an.278) at comparison length half the respective spatial side bounds each momentum number there by $C''R^4$, since the product of the two spectator lengths is at most $R^2$ and all comparison lengths are at least $1/2$. The finite symmetry group costs a factor at most $384$ as before. Thus the lost logarithm is at most $B$.

For the first line use $J(t,R,R,R)\ge s^3 C_1$. In the derivative argument of (263), (299) now allows $q=v^{-2}$, giving the stated upper error after integration. The vacuum term to subtract is $tR^3 P_3(R)$. Applying (299) in three successive lengths bounds it above by $3s C_1+3C_2/s+C_3/s^3$ and it is nonnegative. For the second line,
$$
       J(t,t,R,R)\ge s^2 C_2,\qquad
       \frac d{dv}J(t,t,vt,vt)
           \le 2v C_2+2v^{-1}(C_3-C_2).
$$
Indeed each derivative costs at most its limiting slope and (299) applies to the remaining long direction. Integrate from one to $s$. The vacuum term $t^2R^2 p(\infty,t,R,R)$ lies between $s^2 C_1$ and $s^2 C_1+2 C_2+C_3/s^2$ by (299) twice. This proves (310).

The unresolved contributions are the invariant traces themselves. In particular (310) gives no small upper bound for $L_2/s^2$ at large $t$ without further input on the invariant states.

## Varying the short spatial period

There is a sign difference between the two unresolved terms. In (306) increasing a spatial length lowers the energies to first order on the thermal scale. If the one-period integral is finite but the gap fails, there are scales on which increasing the short spatial length raises them by the full energy to first order.

More precisely, suppose $\int_1^\infty C_1(t)\,dt/t<\infty$ and the gap fails. There are $t\to\infty$ with $b_t=C_2(t)>0$ such that, locally uniformly for $v,w>0$,
$$
     C_1(vt)=o(b_t^3),\qquad
      (vwt^2)^2 p(\infty,\infty,vt,wt)=(1+o(1))b_t .               \tag{311}
$$
Indeed $C_2$ is bounded and has finite total variation on $[1,\infty)$ by (300). By (265), $\int_1^\infty C_2(t)^3\,dt/t=\infty$. Put $f(x)=C_1(e^x)$ and $q(x)=C_2(e^x)$. For each integer $N$ the function
$$
 x\longmapsto\int_{x-N-1}^{x+N} f(y)\,dy+
                  \operatorname{Var}_{[x-N-1,x+N]}q
$$
is integrable on $[N+1,\infty)$ by Fubini, where $\operatorname{Var}$ denotes total variation. Thus at arbitrarily large $x$ with $q(x)>0$ it is at most $q(x)^3/N$. Use $t=e^x$, let $N$ increase and bound each value of $f$ by a constant times its integral on the preceding unit interval, by pressure monotonicity. This proves the first assertion and $C_2(vt)/b_t\to1$. For $u\le l$, (299) gives
$$
 C_2(l)-(1-u^2/l^2) C_1(l)
    \le (ul)^2 p(\infty,\infty,u,l)
    \le C_2(u)+(l^2/u^2-1) C_1(u).
$$
Apply this on the chosen intervals to conclude (311).

Take spatial lengths $\ell=vt$, $R_2=wR$, $R_3=zR$, at thermal time $s t$. Put $M=b_t R^2/t^3$. Send $R$ to infinity first at fixed $t$ and then take the scales in (311). In vacuum units the log trace divided by $tM$ tends to $wz/(sv)$. Indeed the full bulk-subtracted log trace has this limit by (311). Its limiting time slope multiplied by $st$ costs $o(tM)$ by the first assertion of (311). Convergence of the log traces is locally uniform by the rectangular pressure comparison and (311). The same holds on restricting to zero momentum, since the proof of (308) works on every such fixed compact range of ratios with at most logarithmic loss in $R$.

Let $\partial_j$ denote the derivative in the logarithm of spatial length $j$ and set $q_*=wz/(s^2v)$. In the full thermal trace the four quantities
$$
           M^{-1}(\varepsilon_i,\ \partial_1\varepsilon_i,\
                    \partial_2\varepsilon_i,\ \partial_3\varepsilon_i)
                   \ \longrightarrow\ q_*(1,1,-1,-1)              \tag{312}
$$
converge in mean square in the indicated order. At multiple levels take the slopes for each direction separately. The convergence also holds after projection to zero momentum and averaging over $1\le v,w,z\le2$ with logarithmic measure. The projected assertion persists on the part invariant under electric centre transformations and signed coordinate reflections.

For the proof first use full bulk energies. Real time secants and exponential tails as in (306) give concentration of the energies. The three spatial secants of $wz/(sv)$ give the claimed signs and means. In (293) take the comparison length $h=\lambda t$ with $\lambda>0$ fixed smaller than all the ratios. For the short direction the error $g(h)/M$ has upper limit bounded by $wz C_1(\lambda t)/(\lambda^3 b_t)$ after sending $R$ to infinity. For either long direction $g(h)=O_{t,\lambda}(R)$ at fixed $t$. The changes of subtraction, including their spatial logarithmic derivatives in the varied direction, are $o(M)$ since the subtracted pressure is independent of that direction and approaches zero for the short direction and $P_1(vt)$ for a long direction. Thus (293) bounds the absolute spatial slopes by the energy to leading order after sending $\lambda\downarrow0$. At the lowest level it bounds all three slopes by $o(M)$ since the full bulk energy there is $o(M)$. As in (306) each mean is now at an endpoint of its permitted interval, giving mean square convergence by uniform integrability. For the projection use (307) in each variable separately. Integration by parts against smooth weights gives the same limiting first moments from the log trace limit. The absolute slope bounds and the energy tails are uniform on the indicated compact range, so the endpoint argument applies to the integrated second moments. The further finite projections retain a fixed fraction of the trace as in (308).

The sign in the second entry of (312) prevents treating both pressure contributions as one common dilation response. In particular $\varepsilon_i+\sum_j\partial_j\varepsilon_i$ divided by $M$ tends to zero in this regime. For the sum at multiple levels use the nonnegative Hessian argument of (306) with the three different centring constants. The common scale derivative can therefore miss the leading two-period contribution. A bound on the response to changing the short spatial period alone remains necessary for this approach.

## Tilting the short circle

There is a joint bound on the slope and momentum missing from the separate estimates (259) and (293). Use $E_i(l),g(l)$ from (293) and $p_i=2\pi j_i/l$. Within a multiple level take its slopes $d_i$ in the fixed translation sectors. Fix $0<\kappa<1$. For each $\eta>0$ there are $c_\eta,C_\eta>0$ depending also on $\kappa$ and independent of the lengths such that
$$
              l d_i+2\kappa |p_i|\le
                   (1+\eta) E_i+C_\eta g(c_\eta l).                 \tag{313}
$$
We prove the estimate by a change of generators involving a large integer, keeping the vacuum contribution on the two boundary lines separate.

**The two time directions.** With $l$ fixed consider two generators $v,w$ in the changing plane with Gram data
$$
     |v|=z,\qquad |w-nv|=ny,\qquad
                  v\cdot(w-nv)=-n l^2 ,
$$
where $n$ is a positive integer and initially $y,z>0$, $yz>l^2$. Write $\mathcal Z(T,L,u)$ for the mass in the subtraction of (293), with time height $T$, space period $L$ and shift $u$. The same mass has the two descriptions
$$
 \mathcal F_n(y,z)=
  \mathcal Z\left(n\sqrt{y^2-l^4/z^2},z,n(z-l^2/z)\right)
  =\mathcal Z\left(\sqrt{z^2-l^4/y^2},ny,-l^2/y\right).            \tag{314}
$$
Use $v$ and $w-nv$ successively as space generator. This is the real change of generators of (68an.271). For either fixed real space length the corresponding formula continues in the other variable throughout the open first quadrant and across the real interval $yz>l^2$. The real part of the height is positive. For instance
$\Re\sqrt{y^2-l^4/z^2}\ge\Re y\sqrt{1-l^4/|yz|^2}$ for $z$ real, by squaring. The modulus costs the ordinary trace at the real height.

We use joint neighbourhoods of these separate continuations. Near the real region this follows by the product Chebyshev argument of (68an.271). For fixed real $z$ continue along a compact path in $y$ in the stated domain, keeping a small common real interval in $z$. The Chebyshev coefficients on this interval are holomorphic and locally bounded uniformly in degree along the path by the real height bound. They decay exponentially in degree on a disc at the start, hence also locally about the endpoint by the three-circles theorem on overlapping discs. Summing them gives a joint neighbourhood. The same argument interchanges $y,z$. On the regions used below these germs agree near the real pairs by construction.

**The deformation.** Set $\alpha=\pi/2$, $Y=l\sqrt{\kappa^{-2}-1}$, $u_n=nl/\kappa$. For a large fixed $B$ put
$$
         f(v)=\alpha\cot(\alpha/B)\tanh(v/B).
$$
It is real on the real axis, $f(i\alpha)=i\alpha$, and $f'(0), f'(i\alpha)\to1$ as $B\to\infty$. For $0\le v\le\alpha$,
$$
     0\le\Im f(x+iv)\le\alpha\cot(\alpha/B)\tan(v/B)\le v,\qquad
     |\Re f(x+iv)-f(x)|\le C/B .
$$
These follow from the explicit real and imaginary parts of $\tanh$. To keep the ends of the contour in the real continuation region put
$$
 \begin{aligned}
  A&=\max(0,\log(4l/Y)),\qquad d=\tan(\alpha/B),\\
  F(v)&=f(v)+A\big(\tanh^2(v/B)+d^2\big)^2 .
 \end{aligned}
$$
The correction and its derivative vanish at $i\alpha$. For $B$ sufficiently large depending on $A$, $0<\Im F(x+iv)<\alpha$ for $0<v\le\alpha$ except at $x=0,v=\alpha$. Indeed for $u=\tanh(x/B)$, $s=\tan(v/B)$, the uncorrected imaginary part is $\alpha(s/d)(1-u^2)/(1+u^2s^2)$. Its deficit from $\alpha$ is comparable to $\alpha-v+u^2$. By writing $\tanh((x+iv)/B)=(u+is)/(1+ius)$, the imaginary correction costs
$$
       C A s(1-u^2)|u|(u^2+s|u|+d^2-s^2).
$$
This is at most $O(A/B)$ times both the uncorrected imaginary part and its deficit. In particular the deficit remains comparable to $\alpha-v+u^2$.

Fix $0<\phi<\alpha$, put $\alpha_n=\alpha-1/u_n$ for large $n$ and take, on $0\le\Re w'\le1$,
$$
      y=Y\exp F(i\alpha_n w'),\qquad
      z=l\exp f(i\phi(1-w')).                                    \tag{315}
$$
Both moduli are comparable to $l$ with constants depending on $\kappa,B,\phi$. At either horizontal end the limits are real and their product is $Yl\exp(A(1+d^2)^2)\ge4l^2$.

The two vertical edges have $y$ real or $z$ real respectively. To justify continuation inside, first replace the prefactor $Y$ by a sufficiently large fixed multiple of $Y+l$ so that $|yz|>2l^2$ even when both angles are multiplied by any common $0<\lambda\le1$. At small $\lambda$ the whole image lies in the joint neighbourhood of a compact real set. Increase $\lambda$ to one and then decrease the prefactor to $Y$. The horizontal ends at sufficiently large heights stay in the real continuation neighbourhood during both changes, by uniform convergence at the ends. On each vertical edge the other variable stays in the open first quadrant at every finite height, so the joint germs apply there even when $|yz|\le l^2$. On the boundary of any such rectangle the values are locally holomorphic in the parameter of each change, agreeing at the corners by the neighbourhood at the ends. Thus their contour integrals against every polynomial in $w'$ remain zero by uniqueness from small $\lambda$. The Cauchy integral gives a holomorphic filling agreeing in the neighbourhoods. Its exterior part vanishes by the polynomial moments, and the jump of the integral across the contour is the given holomorphic germ. Increasing the rectangles gives consistent fillings, bounded on the strip for each fixed $n$ by the edge and end bounds. This argument only continues along (315).

**Bounds on the edges.** Write $G_*=g(cl)$ with $c>0$ sufficiently small depending on $\kappa,B,\phi$. On the left edge the second description in (314) has real part of the height at least $cl$, and spatial period at most $C u_n$. On the right edge write $w'=1+ia$. There the first description has
$$
          c'\le \Re T\le C\big(1+u_n\min(a^2,1)\big).
$$
Indeed the maximum of $\Im F(x+i\alpha_n)$ occurs at zero with deficit from $\pi/2$ comparable to $1/u_n$. The additional deficit is $O(\min(x^2,1))$ by the even dependence on $x$. The ratio $\Re\sqrt{y^2-l^4/z^2}/\Re y$ stays between positive constants by compactness after division of the lengths by $l$. At the ends use the strict product bound. At $a=0$ in the limit the ratio extends to $Y/\sqrt{Y^2+l^2}>0$. On the left edge the argument of $z$ stays strictly between zero and $\pi/2$ off the ends and $y$ is real, giving the asserted lower bound by the same compactness argument.

Using the limiting time slope in the direction of the longer length, the log modulus on the two edges is therefore at most
$$
             C_0+C u_n G_*,\qquad
             C_0+C u_n\min(a^2,1)G_* ,
$$
respectively. Here $C_0$ may depend on all fixed lengths, but $c,C$ in the terms multiplied by $u_n$ are independent of them. For $w'=1-\tau/u_n$ the Poisson bound on the strip gives locally uniform boundedness for $\Re\tau\ge0$. More precisely the upper limit of the log modulus on the positive real ray is at most $C_0+C\tau G_*$. The far edge has harmonic measure $\tau/u_n$ there, and the near edge kernel against $\min(a^2,1)$ integrates to $O(\tau/u_n)$ by comparison with $(\tau/u_n)/(a^2+(\tau/u_n)^2)$ near zero and exponential decay off that interval. Translating by $-\Im\tau/u_n$ gives the local bound for complex $\tau$.

**Boundary values and slopes.** In (295) the multiset construction can be made at fixed momentum integer. To see this, take a rational shift fraction with denominator $m$. In the other time direction this gives height $l/m$, spatial period $mt$ and shift a fixed fraction of $mt$. Hence the separate half-plane estimates and proof of (294) still give local uniform boundedness for the shifted trace in discs of radius $c/(1+|u|)$ in $l$ at time $t+iu$, with constants now allowed to depend on $m$. On the left edge use the bound $G(\Re z/m,mT)$, which grows at most linearly in $T$ there. Finite Fourier averages therefore give smooth localised sums as before (295). In an isolated cluster a fixed sufficiently large denominator separates the integers by the local bound (68an.278).

Choose a subsequence of integers $n$ with $\exp(-iu_n E_i)\to1$ for every level. Put
$$
       D_0=\phi f'(0),\qquad s_0=(1-\kappa^2)f'(i\alpha),\qquad
       a_0=\alpha s_0+\kappa^2 D_0 .
$$
On $\Re\tau=0$ the length $z$ in (315) is real. For bounded $\tau$ on this line (314) gives
$$
    z=l(1+i D_0\tau/u_n)+O(u_n^{-2}),\qquad
    T=i u_n+s_0+a_0\tau+o(1),\qquad
    n(z-l^2/z)=2i\kappa D_0\tau+o(1).
$$
Consequently the boundary values converge locally uniformly to
$$
      \sum_i e^{-s_0E_i}
           \exp\{\tau[D_0(l d_i-2\kappa p_i)-a_0 E_i]\}.             \tag{316}
$$
Use the real length slopes with the specified momentum integer. The energy tail is bounded by the trace at a fixed smaller positive time. The series is analytic near the imaginary axis by (293) and (68an.278).

Every subsequential holomorphic limit in the right half-plane agrees with (316) near zero. Indeed on a small half-disc subtract the series and use the two constants theorem with the uniform convergence on the diameter. The sum also converges at every positive real $\tau$. Split by sign of the coefficient of $\tau$. The nonpositive part is analytic for $\Re\tau>0$, and the remaining Taylor series has positive coefficients and therefore cannot have a finite positive convergence boundary at a regular point, by the argument after (259). On the positive ray retain a single term, divide the log estimate by $\tau$ and let $\tau\to\infty$. Reflect the momentum and use $a_0/D_0\to1$ as $B\to\infty$, $\phi\uparrow\alpha$ with $\alpha-\phi<B^{-2}$. In replacing the ratio by $1+\eta$ on negative energies, use $E_i\ge-g(l)\ge-g(cl)$, decreasing $c$ to at most one. This proves (313).

**The sum over momenta.** With $a=1+\eta$, $q>1$ and $\theta=2\kappa(1-q^{-a-1})/(a+1)$, (313) gives
$$
     \sum_i e^{-t(E_i(l)-\theta |p_i|)}
          \le e^{C_\eta t g(c_\eta l)}
                         Z(t q^{-a},ql).                          \tag{317}
$$
Indeed order the energies separately at each momentum integer and integrate the derivative of $x^{-a} E_i(xl)$ from one to $q$. The momentum in this ordering is $p_i/x$. Use monotonicity of $g$ to get
$$
      q^{-a} E_i(ql)\le E_i(l)-\theta |p_i|+C_\eta g(c_\eta l).
$$
The branches within an integer sector can be followed across the whole interval. Locally this follows from the cluster counts in the proof of (316). At either endpoint of a maximal subinterval the relative bound (293) prevents escape to infinite energy by integration, and local finiteness of the trace prevents accumulation of infinitely many levels at bounded energy. Exponentiating and summing proves (317).

On the scales of (311) use time and short spatial period both $t$ and remaining lengths $R,R$. Write $p_i$ for the momentum along the short circle and $\pi$ for the trace probabilities there. For each $0<\theta_0<1$,
$$
          \lim_{t\to\infty}\limsup_{R\to\infty}
             \frac{t^2}{b_t R^2}\log\sum_i\pi(i)e^{\theta_0 t|p_i|}
                            =0 .                                  \tag{318}
$$
Choose $\kappa>\theta_0$ and then $q$ so that $\theta>\theta_0$ for all sufficiently small $\eta>0$. Divide (317) by $Z(t,t)$ and take the indicated upper limits. At fixed $q,\eta$ the term with $g$ vanishes by $C_1(c_\eta t)=o(b_t^3)$, and the two log traces give $q^\eta-1$ by (311). Now send $\eta\downarrow0$. The reverse bound follows from positivity of the weights. In particular for $\delta>0$ the log probability of $|p_i|\ge\delta b_t R^2/t^3$, divided by $b_t R^2/t^2$, has upper limit at most $-\delta$. This is an exponential estimate on the full trace. It allows a leading contribution with small total momentum, including states with cancelling momenta.

**Real shifts.** Write $Z_{t,R}(\Lambda)$ for the partition function with full bulk subtraction, two periods $R,R$ and the plane lattice $t\Lambda$ in the other two directions. Set $N=b_tR^2/t^2$. Along (311),
$$
      \lim_{t\to\infty}\limsup_{R\to\infty}
       \sup_{\Lambda\in K}
         \left|N^{-1}\log Z_{t,R}(\Lambda)
                       -\frac{1}{\operatorname{area}(\Lambda)}\right|=0
                                                                    \tag{319}
$$
on every compact set $K$ of nonsingular plane bases. In particular a real shift around the short circle has log cost $o(N)$ even at a prescribed shift fraction. Positivity of Fourier coefficients by itself would not control a dip at one fraction.

First the normalised logarithms are locally equi-Lipschitz in the Gram matrix of $\Lambda$, for large $t$ and then all sufficiently large $R$ at each $t$. To prove this take one long period as time $T$, eventually setting $T=R$. Keep one short generator fixed of length $L$ and change only the height $x$ of the other over it, keeping its shift fixed. In a fixed compact shape range $x,L$ are comparable to $t$. In the time $T$ the transfer formula still gives a positive sum of exponentials with integer multiplicities. Indeed for rational plane data take the common limits of (68an.271) with this unshifted time direction. The time traces with this spatial shear are bounded by removing the shift in direction $x$. The same bound at a shorter time gives finite counts on bounded energy intervals, and the large-time ordinary limiting slope bounds all energies from below. These counting measure limits extend to all plane data by the continuity of the shifted masses, with the same compactness argument. At this stage a zero trace can be allowed.

Let $E_i$ denote these energies with the full bulk subtraction. In the notation of this paragraph,
$$
             t|\partial_x E_i|\le C(E_i+C' N/R).                   \tag{320}
$$
For the proof repeat (294)–(296) with the disc map of (297), of radius a small fixed multiple of $t$, without the tangent subtraction. For $x$ real the time interpolation uses the positive trace just described. At real $T$ the complex height interpolation uses the fixed real shift in direction $x$, so on both edges the ordinary rectangle at the real lengths is a majorant. Its limiting slope in $T$ costs at most $C'N/R$ throughout the disc. In fact the slope is $xLR\,p(\infty,x,L,R)$, bounded as claimed by monotonicity and (311) at the shortest allowed $x,L$, with $R$ taken large after $t$. Joint continuation uses the same separate trace bounds as in (294). The finite constant on the right of (294) may now come from the ordinary rectangle. It disappears when extracting the slope by sending the heat time to infinity in (296). This proves (320) wherever the trace is nonzero. The lowest energy continues along the height interval by (320), since it cannot escape to infinity at a finite endpoint and the localised counts are continuous across spectral gaps.

Changes of this kind in the three bases $(v,w),(w,v),(v+w,v)$ allow variations of the Gram matrix by multiples of
$$
                e_2e_2^t,\qquad e_1e_1^t,\qquad (e_1-e_2)(e_1-e_2)^t
$$
respectively. They span the symmetric matrices. On compact sets the corresponding changes of height cost at most $Ct$ times the changes of matrix entries. Connect each shape to a rectangle by such steps in a larger compact set, with bounded total variation, by subdividing the line segment of positive matrices. At the rectangle the lowest energy is nonpositive. Integration of (320) gives a nonempty trace and lowest energy at most $C N/R$ throughout. Thus $\log Z_{t,R}\ge-CN$. At $T=R/2$ removing the short shift and using (311) gives an upper bound $CN$ on the log trace. Time convexity therefore bounds the mean energy at $R$ above by $C N/R$. Summing (320) proves the stated Lipschitz estimate, also across multiple levels.

Finally fix the short height and length $st,vt$. Divide the shifted trace by its value at zero shift and use the shift in units of $t$ as complex parameter. On any fixed closed substrip of $|\Im z|<s$ its log modulus is bounded above by $o(N)$ by (317)–(318), whose proof at these lengths replaces $q^\eta-1$ by $(q^\eta-1)/(sv)$. The bound is uniform on compact ranges of $s,v$ by (311). The value at zero is one. A loss of $\epsilon N$ at any real shift would give a loss of at least $\epsilon N/2$ on a real interval of fixed positive length by (320) and the Lipschitz estimate. By periodicity take the interval at bounded distance from zero. Apply the two constants theorem on a bounded rectangle in the strip with this interval removed. Its harmonic measure at zero is bounded below uniformly, by compactness after shortening the interval and taking a subinterval away from zero. This contradicts the value at zero. Thus all these real shifts have log cost $o(N)$. The unshifted limit in (311) proves (319).

## Algebraic decay for differences of orientations

Work in any selected state. Let $X$ be a centred linear combination of Wilson lists in the open ball of radius $b$ and put
$$
 u_X=e^{bH}[\tau_b X],\qquad
 D_b(X)^2=\int_{O(4)}\|[\tau_b OX]\|^2\,dO
$$
with Haar probability. Use $u_X$ on bounded energy projections. Suppose $X$ is invariant under all coordinate half turns and its average over the proper signed permutations is zero. Differences of two coordinate squares of the same size and character satisfy both conditions. For $X,Y$ of this kind and $|z|\ge 8b$,
$$
 |\mathcal W_\xi(X;Y+z)|\le C D_b(X)D_b(Y)(b/|z|)^6 .              \tag{321}
$$
The constant is independent of the numbers of loops, their placements and $b$. Moreover for $t\ge0$ and arbitrary $\psi$,
$$
 \sum_{y\in b\mathbb Z^3}
  \sup_{D_b(X)\le1}|\langle S_y[\tau_{4b}X],T(t)\psi\rangle|^2
       \le C(1+t/b)^{-3}\|\psi\|^2 .                               \tag{322}
$$
The supremum uses the same symmetries but the choice of $X$ may vary at each site.

**Angular coefficients.** Measure lengths in units of $b$. For any centred $X$ with $D_1(X)\le1$, omit the symmetry conditions for now. For a rotation of time and one spatial axis let $u_j$ be the angular coefficient of $u_{R_\theta X}$ of order $j$. For $0<\lambda\le1/2$,
$$
                  \|Q_\lambda u_j\|\le C\lambda^{1+|j|}.           \tag{323}
$$
The extra power for nonzero $j$ comes from the two transverse momentum coordinates.

First, $f(O)=Q_3 u_{OX}$ has uniformly bounded derivatives of each fixed order. Indeed in each time-space rotation the [holomorphic boost formula](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1496) on $|\Re s|\le1$ bounds the continued vector at $s=i\theta+x$ by $e^{3e}\|[\tau_1 R_\theta OX]\|$. Integrating the square in $O$ and applying Cauchy's formula bounds $\|A_i^k f\|_2$ for every $k$, where $A_i$ generates left multiplication by the rotation in $0i$.

Here are details for the spatial derivatives. Put $B_{ij}=[A_i,A_j]$ for $i<j$ and use the eigenspaces of the rotation Laplacian $-\sum A_i^2-\sum B_{ij}^2$, which commutes with these generators. On an eigenspace of eigenvalue $l\ge1$, integration by parts gives
$$
 \|B_{ij}h\|_2^2
 \le \|A_jh\|_2\|A_iB_{ij}h\|_2+\|A_ih\|_2\|A_jB_{ij}h\|_2
 \le C\sqrt l\sum_i\|A_i h\|_2^2 .
$$
Commute $B_{ij}$ to the left in each product and use its norm bound $\sqrt l$ and the rotation commutators. Thus $\sqrt l\|h\|_2^2\le C\sum_i\|A_i h\|_2^2$. Raising the normalised inequality to power $k$ and using spectral Jensen gives $l^{k/2}\|h\|_2^2\le C_k\sum_i\|A_i^k h\|_2^2$. Sum over eigenspaces and apply Sobolev embedding. In particular the spatial rotation orbit of $Q_3 u_j$ has bounded derivatives through order two, uniformly in $j$, by integration in $\theta$.

For any angular cap of radius $\delta$ on the momentum sphere let $\Pi$ project onto nonzero momenta pointing into it. For $v=Q_3u_j$,
$$
                    \|\Pi v\|^2\le C\delta^2 .                     \tag{324}
$$
Indeed apply Sobolev evaluation at the identity on $SO(3)$ to $\Pi U(R)v$ with two derivatives. Each squared integral is the cap fraction times the squared norm off zero momentum of the corresponding derivative vector, by using derivatives along $R\exp(sA)$ and rotation covariance.

For $j\ne0$ use (8) with $p$ the chosen momentum component and $m^2=E^2-p^2$. The two null rays have zero measure by (324) and the origin is absent by centring. On $m>0$ the undamped measure in $p=m\sinh s$ is $e^{2js}\,ds\,d\nu_j(m)$ since (8) differentiates in $s$. For $0<m\le\lambda$ its integral in $s$ over $E\le\lambda$ is at most $C\lambda^{2|j|}$ times that over $1\le\operatorname{sgn}(j)p\le2$. Indeed with the sign of $s$ adjusted, the first upper endpoint has exponential at most $2\lambda/m$, and the second interval starts at exponential at least $2/m$ and has length bounded below. On this latter region $E\le3$ and the transverse momentum is at most $\lambda$, so (324) gives the remaining factor $\lambda^2$ in squared norm.

For order zero, the bounds for the nonconstant coefficients show that changing orientation by a time-space rotation costs $O(\lambda^2)$ below energy $\lambda$. A bounded number of these rotations suffices throughout $SO(4)$. For the proper rotation average the [radial proof of algebraic decay](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1514) gives $O(\lambda)$ in norm since its vector at margin one is bounded by Cauchy–Schwarz. This proves (323).

**Summation.** Restore the symmetries. In each coordinate time-space plane the odd orders vanish. Thus a quarter turn costs $O(\lambda^3)$ by (323). The coordinate quarter turns involving time generate the proper signed permutations, and each transform still has the half-turn symmetries. Subtract the zero average to get $\|Q_\lambda u_X\|\le C\lambda^3$. Also $\|[\tau_2 X]\|\le C$ by the same Sobolev argument for $Q_n u_{OX}$ with $|\Re s|\le\log(3/2)$, giving $C e^{3n/2}$ before damping. Spectral integration gives $\|[\tau_s X]\|\le C s^{-3}$ for $s\ge2$. Choose the largest coordinate of $z$ as time and split the separation equally. The reflection and coordinate changes preserve the conditions. This proves (321).

For (322) choose one such $X$ at each of finitely many sites. By (321) the absolute Gram row sums of their propagated vectors are bounded by
$$
         C\sum_{k\in\mathbb Z^3}(8+2t/b+|k|)^{-6}
                   \le C'(1+t/b)^{-3}.
$$
Duality and exhaustion give (322). In particular for $0<b\lambda\le1/2$ on $Q_\lambda$ the left side at $t=0$ is at most $C(b\lambda)^3\|\psi\|^2$, by undoing time $1/\lambda$. On a band $\lambda/2<H\le\lambda$ this is at most $C(b\lambda)^2\mathcal L_b(\psi)$.

**Recovery of the scalar contribution.** In the same class of test functions define
$$
 \mathcal R_b(\psi)= b^{-3}\int_{\mathbb R^3}\sup_{D_b(X)\le1}
            |\langle S_y[\tau_{4b}X],\psi\rangle|^2\,d^3y .
$$
Let $\mathcal H_b^0$ be generated by the spatial translates and heat evolutions of $[\tau_b F]$, for centred proper rotation averages $F$ of lists supported in the ball of radius $b$. On this subspace,
$$
        \mathcal R_b(\psi)\ge
           c\langle\psi,(bH)^3 e^{-8bH}\psi\rangle .              \tag{325}
$$
In particular on $\lambda/2<H\le\lambda$ with $b\lambda\le1/2$, (322) and (325) give matching bounds of order $(b\lambda)^3\|\psi\|^2$. No lower estimate on the amount of spectral weight in the band is needed.

For the proof take finitely many such $F_i$ and use (41) with three spatial directions. Write $d\mu$ for the trace of the undamped matrix measure in mass and $v_i(m)$ for vectors with Gram matrix $d\nu/d\mu$. Use their span at each $m$ as fibre. The formal vectors $u_{F_i}$ correspond to $v_i(m)/\sqrt{2E}$ in $d^3p\,d\mu$, where $E=\sqrt{m^2+|p|^2}$. The heat-damped versions and their translates give the isometric representation by (41).

Let $\partial_i$ differentiate the common Euclidean translation and $\Delta=\sum_{i=0}^3\partial_i^2$. Use
$$
 X=(\partial_0^2-\partial_1^2)\sum_i P_i(\Delta) F_i .
$$
For polynomials $P_i$ these are limits in $D_b$ of allowed test functions. Use central differences with equal steps in all axes. The supports retain a positive margin, and the symmetries hold by averaging the approximations of $F_i$ over proper signed permutations. The translation multipliers converge in the reflected norms by the free margin and the cone bound, uniformly in orientation. In the unrotated frame $u_X$ is represented by
$$
          (E^2+p_1^2)\frac{a(m)}{\sqrt{2E}},\qquad
                     a(m)=\sum_i P_i(m^2)v_i(m).
$$
The Laplacian multiplier stays $m^2$ in every orientation and the other multiplier is bounded by $C E^2$. An improper rotation on the averages acts by a fixed spatial reflection, preserving their Gram measure. Thus
$$
 D_b(X)^2\le C\int \|a(m)\|^2 W_b(m)\,d\mu(m),\qquad
 W_b(m)=\int_{\mathbb R^3} E^3 e^{-2bE}\,d^3p\le C b^{-6}.
$$
The measure $W_b\,d\mu$ has a finite exponential moment by taking a slightly smaller common margin in (41). Polynomials in $m^2$ are dense in its $L^2$. Indeed the cosine transform of an orthogonal density is analytic in a strip and all its derivatives at zero vanish. Fourier uniqueness for the even extension gives the claim. Since the $v_i$ have norm at most one and span each fibre, the polynomial combinations are dense in the corresponding space of sections by duality.

Consequently, for every section $a$ with $\int\|a(m)\|^2\,d\mu(m)\le1$, the supremum admits the limiting vector
$$
             c b^3 e^{-4bE}(E^2+p_1^2)\frac{a(m)}{\sqrt{2E}} .
$$
Indeed approximation uses $W_b\,d\mu$, and the displayed map into the reflection space is continuous for that norm. Take the supremum over $a$ separately at each $y$. Hilbert space duality and spatial Plancherel give
$$
 \mathcal R_b(\psi)\ge c b^3\int
   e^{-8bE}\frac{(E^2+p_1^2)^2}{2E}\|\psi(p,m)\|^2\,d^3p\,d\mu(m).
$$
This proves (325) for each finite family. Averaging (322) over spatial offsets bounds $\mathcal R_b^{1/2}$ by $C\|\psi\|$, so closure proves the assertion.

**All radii.** For $b=2^j b_0$, $j\in\mathbb Z$, and $s>0$,
$$
 \begin{aligned}
 \sum_b\mathcal R_b(\psi)&\le C\|(1-P)\psi\|^2,\\
 \sum_b\min(1,s/b)\mathcal R_b(\psi)&\le C\mathcal L_s(\psi).
 \end{aligned}                                                      \tag{326}
$$
On $\mathcal H_{b_0}^0$ restricted to $0<H\le 1/b_0$ both reverse bounds hold already summing over $b\ge b_0$. Indeed $\mathcal H_{b_0}^0\subset\mathcal H_b^0$ there by injectivity of the extra heat factor on the smaller invariant space. At each energy choose $1\le bE<2$ in (325).

For the upper bounds split $\psi$ into bands $\lambda/2<H\le\lambda$ with $\lambda=2^k/b_0$. The vacuum gives zero. On each band the norm of the analysis map in $\mathcal R_b^{1/2}$ is at most $C\min((b\lambda)^{3/2},e^{-b\lambda/2})$. For the exponential bound reserve time $b$ out of the margin $4b$. The proof of (321) still works at separation $6b$ by choosing the largest coordinate and using margins $3b/2$ instead of $2b$ (use $|\Re s|\le\log(5/4)$ in the high energy estimate). Thus the Gram bound at the remaining margin $3b$ is uniform. The triangle inequality and convolution on the dyadic indices prove the first bound. For the second, the additional ratio
$$
 \left(\frac{\min(1,s/b)}{1-e^{-s\lambda}}\right)^{1/2}
                   \le C\max(1,(b\lambda)^{-1/2})
$$
leaves the sequence summable.

The full response on these scalar states is therefore recovered at radii of order the inverse energy. The factor $s/b$ there reduces it by precisely the order of the transfer loss.

**Translation-invariant expectations.** All the central differences used for (325) have expectation zero in every translation-invariant state, even before passage to derivatives. There is a converse obstruction. Let $L$ be any translation-invariant linear functional on lists, let $X$ be as in (321), and write $M^2=H^2-|\mathbf P|^2$. There are finite linear combinations $X_n$ of arbitrarily small translates of $X$ in the same symmetry class with
$$
 L(X_n)=L(X),\qquad
 \lim_n D_b(X_n)^2=
    \int_{O(4)}\|\mathbf1_{\{0\}}(M)[\tau_b OX]\|^2\,dO .          \tag{327}
$$
Indeed let $\sigma$ be the average of the mass measures in this integral before projection. It has an exponential moment since $M\le H$ and the support has a free margin. Approximate $\mathbf1_{\{0\}}(m)$ by polynomials $P_n(m^2)$ in $L^2(d\sigma+\delta_0)$ as in (325). Subtract $P_n(0)-1$ so the constant coefficient is one. Approximate $P_n(\Delta)X$ to within $1/n$ in $D_b$ by the central differences above, with all translations shorter than $1/n$ and inside the free margin. Each difference of positive order has coefficient sum zero. This proves (327) without taking any limit under $L$.

In particular if $X$ has no massless component in these orientations, a nonzero translation-invariant signal on $X$ cannot be bounded by a constant times $D_b$ on this class, even at fixed $b$. The summability in (321) controls vacuum matrix elements. Estimating the diagonal thermal contribution in (312) requires additional information.

## Momentum transfer in the thermal state

There is a difference between the small total momentum in (318) and the momentum transferred by a local operator. We estimate the second quantity directly in the full thermal trace, including transitions between states of equal energy. We then use locality around the short circle to include zero momentum transfer at nonzero frequency.

**Rate in (318).** Continue to assume that the one-period integral is finite and the gap fails. Use time $t$, a short spatial period $\ell=A t$ and two transverse periods $R,R$. In this section $H=tH_R$ in excitation units, $P$ is $t$ times the momentum around the short circle and
$$
 \rho=\frac{e^{-H}}{\operatorname{Tr}e^{-H}},\qquad
 d_{t,R}=\frac{t^2}{R^2}\log\operatorname{Tr}(\rho e^{vP})
$$
for a sufficiently small fixed $v>0$. The value is unchanged at $-v$. On a choice of scales in (311), uniformly for $A$ in each fixed compact subinterval of $(0,\infty)$,
$$
 \limsup_{R\to\infty} d_{t,R}=
 \begin{cases}
 O(b_t^{9/8}) &\text{if } b_t\to0,\\
 o(1)&\text{if } \lim b_t>0 .
 \end{cases}                                                       \tag{328}
$$
The second line follows from (317) as in (319).

For the first line take $\kappa=1/100$ in (314). For $0<r\ll1$ the constants in (313) can be taken as
$$
             \eta=C r,\qquad c_\eta=c r^2,\qquad C_\eta=C'/r .
                                                                    \tag{329}
$$
To check this use $F=f$ in (315) with $\phi=\alpha-r$ and
$$
 f(z)=\frac{\alpha}{\alpha-2\arctan r}
           \log\frac{e^z+r}{1+r e^z}.
$$
On $z=x+ih$, $0\le h\le\alpha$, the argument before multiplication by the prefactor is
$$
 \arctan\frac{(1-r^2)\sin h}{(1+r^2)\cos h+2r\cosh x}.
$$
Thus the imaginary part has maximum $\alpha$ only at $i\alpha$, $f'(0),f'(i\alpha)=1+O(r)$ and the first two derivatives are uniformly bounded. The modulus of $\exp f$ lies between $cr$ and $C/r$. Also $|\Re f(x+ih)-f(x)|\le\log 2$ for small $r$, by comparing each modulus in the quotient with its value at $h=0$. On the two edges of (315) we have $|yz|\ge 4l^2$ for large $n$. Indeed $f$ is odd and
$\sup_a|f(\alpha_n a)-f(\phi a)|=O(r\log(1/r))$
by $|f'(x)|\le C\min(1,e^{-|x|}/r)$. The same continuation as in (315) applies, with product $Yl$ at the ends.

The ratio of real parts in the square root on either edge lies between $\sqrt{1-1/16}$ and one by the product bound. The left height is therefore at least $cr^2 l$ since $\alpha-\Im f(i\phi)\ge cr$. On the right it is bounded below by a positive constant at fixed $r$ and above by
$C r^{-1}(1+u_n\min(a^2,1))$
by evenness of the imaginary part in $x$ and the derivative bounds. The real spatial lengths are at most $C u_n/r$ on the left and at least $crl$ on the right. Thus the coefficients of $u_n$ in the edge bounds after (315) cost at most $C g(cr^2l)/r$ with the same factor $\min(a^2,1)$ on the right. The constants independent of $n$ can depend on $r$. In (316) the ratio $a_0/D_0$ is $1+O(r)$ and $D_0$ stays bounded below. This proves (329).

In the notation of (311) use the measure $d\zeta=f(x)\,dx+|dq|(x)$ there, so $f(x)=C_1(e^x)$ and $q(x)=C_2(e^x)$. Extend the finite measure by zero below the starting scale. There are arbitrarily large $x$ with $q(x)>0$ and
$$
 \int e^{-|x-y|/4}\,d\zeta(y)=o(q(x)^3)
$$
along the chosen sequence, since the convolution is integrable and $\int q^3=\infty$. At $t=e^x$ this gives (311), with errors $o(b_t^3)$ in the second formula before division by $b_t$, by the two bounds following (311). Take $r=b_t^{1/8}$. We can require $r^2t\to\infty$ by discarding $q(x)<e^{-x}$ in the selection. At each fixed $c'>0$ the first inequality of (300) and integration over the preceding unit interval give $C_1(c'r^2t)=o(r^{-1/2} b_t^3)$, locally uniformly in $c'$.

For clarity write $\Pi(x,y)=(xy)^2p(\infty,\infty,x,y)$. Without either assumption of (311), (317) with length multiplier two, (329) and $v$ smaller than the resulting $\theta$ give
$$
 \limsup_{R\to\infty} d_{t,R}
 \le\frac{2^\eta\Pi(2^{-1-\eta}t,2\ell)-\Pi(t,\ell)}{A}
       +\frac{C}{A^3r^7} C_1(cr^2\ell).                            \tag{329a}
$$
Indeed the subtracted pressure $p(\infty,\infty,R,R)$ tends to zero and $g(h)/R^2\to hP_1(h)$. On the chosen scales the first term is $(2^\eta-1)b_t/A+o(b_t^3)$, and the preceding estimate on $C_1$ bounds the second by $o(r^{-15/2}b_t^3)$. This proves (328).

**Local operators.** Take $\ell,R$ on the compatible sequence, with $A=\ell/t$ in a fixed compact interval $[A_-,A_+]$. One may always take the next compatible length above $A_-t$ and enlarge $A_+$ by the fixed ratio. Use contractions $B$ in the local algebras of the spatial square in the proof of (267), supported within transverse widths $Ct$ and real times $[-Ct,Ct]$. They may extend around the entire short circle. The required locality is that translates in separate transverse boxes commute, also with adjoints, after additional real-time translations of at most $Lt$ if the clearances from two separating cuts exceed $(C+L)t+b_0$.

For clarity, the construction preceding (268) applies on these rectangles. For the energy blocks repeat the time column to length $\ell$ and shorten both transverse periods to $\ell$ by the reflected trace bounds, since $R/\ell$ is an integer. The unmarked ratios may depend on the fixed periods. This gives the same small-width growth from the compatible cube of side $\ell$. In the two-cut argument the reflection planes are half of the actual period apart in the cut direction. For the auxiliary spatial transfer take the sums of the word lengths larger than $R$, as there. The other two spatial lengths are unchanged. The interior matrix bound uses shortening to a fixed compatible cell, and the momentum bound in the original time direction uses (68an.278) at these fixed spectator lengths. The density argument and the two boundary pairings are unchanged. Thus the commutation holds on the full trace space. Only the norm bound one and these commutations enter below.

Write $H_i,P_i$ for the joint labels, $\omega=H_j-H_i$, $P_j-P_i=2\pi k/A$ in each summand. For $K,L\ge1$ and $R/t$ sufficiently large compared with $C+L$ we have, for every integer $m\ge1$,
$$
 \sum_{k\ne0,\ |\omega|\le K}\rho_i |B_{ji}|^2
       \le C_m (1+K)e^K\big(L^2 d_{t,R}+L^{-m}\big).               \tag{330}
$$
The sum is over all pairs $i,j$. Constants may depend on the fixed shape range, $v$ and $C$. Both (330) and the finite bound (333) below hold without the assumptions of (311). Only the smallness conclusions (332) and (334) use (328).

**Auxiliary levels.** First take $1\le k\le n$ and write $p_k=2\pi k/A$. Fix $0<d<v\pi/(2A_+)$ and take a smooth function $\chi$ supported in $(-d/2,d/2)$ equal to one on $[-d/4,d/4]$. Centre the frequency window at $w$. Introduce one auxiliary system with levels $0,1,\ldots,n$ of energies
$$
                h_0=0,\qquad h_k=vp_k-d-w .
$$
Its Gibbs probabilities $r_k$ at inverse temperature one satisfy $r_0\ge c e^{-\max(w,0)}$ uniformly in $n$. Set $G=H+h$, $J=G-vP$, $\Gamma=\rho\otimes r$. Let $D$ have only the following entries from level zero to the other levels,
$$
          D_{jk,i0}=\mathbf1_{\{P_j-P_i=p_k\}}
                              \chi(\omega-w) B_{ji}.
$$
Put $X=D+D^*$ and $M=\sum_{i,j,k}|D_{jk,i0}|^2\rho_i$. On each indicated entry
$$
     G_{jk}-G_{i0}=vp_k-d+\omega-w\ge d/2,\qquad
           -3d/2\le J_{jk}-J_{i0}\le-d/2 .                        \tag{331}
$$
Thus a rotation out of the more populated level decreases the expectation of $J$.

The norms of $X,[J,X]$ are bounded independently of $w,n$. Indeed first apply the time multiplier $\chi(\omega-w)$ to $B$ by integrating its real-time translates against a modulated Schwartz kernel. Taking the column of the first $n$ positive Fourier coefficients of its translates around the circle is contractive by Parseval on each input vector. For the commutator replace $\chi(z)$ by $(z-d)\chi(z)$ on this column. For fixed $n,w$ the separate commutators with $H,P$ are bounded as well. The entries and (331) give
$$
      \|X\Gamma^{1/2}\|_2^2+\|[J,X]\Gamma^{1/2}\|_2^2
                         \le C r_0 M .
$$
For $U=\exp(i\epsilon X)$ the linear term of $\operatorname{Tr}\Gamma(U^*JU-J)$ vanishes. The quadratic term is
$$
 \epsilon^2 \sum_{i,j,k} r_0\rho_i |D_{jk,i0}|^2
        (1-e^{G_{i0}-G_{jk}})(J_{jk}-J_{i0})\le-c\epsilon^2 r_0 M .
$$
All higher terms together cost at most $C\epsilon^3 r_0 M$ for $\epsilon\le1$. Expand the iterated commutators starting with $[J,X]$. Bound the two exterior factors in each word by the weighted Hilbert–Schmidt bounds and the interior factors in norm. Fix $\epsilon>0$ small enough to retain half the gain.

**Localisation and the trace.** Cut the time kernel off smoothly at $|u|\le L$ in units of $t$, leaving it unchanged for $|u|\le L/2$. The errors in $X,[J,X]$ are $O_m(L^{-m})$ uniformly. For the commutator differentiate the cut kernel after removal of the modulation, since $w$ cancels in (331). The column estimate still applies. The conjugation formula obtained by integrating the first commutator therefore changes the gain by at most $C_m L^{-m}$.

Pack at least $c(R/(Lt))^2$ translates in a transverse square of side $R/4$ with the stated clearances, giving each its own independent auxiliary system. Use $G,J$ with all auxiliary energies added. The localised unitaries commute across sites, also with the other commutators with $J$. Indeed the differentiated kernels retain the time supports and the short translations do not change the transverse boxes. Thus the changes of $J$ add. Conjugation preserves entropy, and the added Gibbs partition functions cancel exactly in the difference between the log traces for $J$ and $G$. The Gibbs variational inequality now gives
$$
                      c r_0 M\le C L^2 d_{t,R}+C_m L^{-m}.
$$
All operations use finite $n$ and finite mean energies by the shorter heat traces and the separate commutator bounds. Let $n\to\infty$, reverse the tilt for negative momenta, and cover $[-K,K]$ by $O(1+K)$ windows. This proves (330).

**Zero momentum transfer.** For this step take $A_-$ large, for example $A_-\ge 20000+16C$, and restrict $B$ to an arc of length at most $\ell/8$ around the short circle. For every fixed $K_0<\infty$ we obtain
$$
 \limsup_{R\to\infty}\sup_B
 \sum_{|\omega|\le K_0}\rho_i |B_{ji}|^2
       \big(\mathbf1_{\{k\ne0\}}+\omega^2\big)=o(b_t).              \tag{332}
$$
If $b_t\to0$ the right side can be replaced by $O_{K_0}(b_t^{1+1/16})$.

Indeed the translate of $B$ by half a circle and by real time $u$ in units of $t$ commutes with $B^*$ for $|u|\le1024$, by the two cuts halfway between the arcs. Taking the Gibbs expectation of the commutator gives
$$
          \sum_{i,j}(-1)^k e^{iu\omega}(\rho_i-\rho_j)|B_{ji}|^2=0 .
$$
This series is absolutely summable since $B$ is a contraction. For $K\ge1$ put $n=\lfloor256K\rfloor$ and
$$
              f_K(\omega)=
            \left(\frac{\sin(512\omega/n)}{512\omega/n}\right)^{2n}.
$$
Pair the identity with the derivative of the convolution density of $2n$ uniform variables on $[-512/n,512/n]$. This replaces the exponential by $\omega f_K(\omega)$ up to a constant. The resulting summands before the sign $(-1)^k$ are nonnegative. The sum over even $k$, including zero, therefore equals the sum over odd $k$. At $|\omega|>K$ we have $|\omega| f_K(\omega)\le K 2^{-2n}$. Below $K$ bound the odd sum by (330) for $B$ and $B^*$, interchanging the indices for the term with $\rho_j$. Thus
$$
 \sum_{i,j}\rho_i |B_{ji}|^2\omega(1-e^{-\omega}) f_K(\omega)
      \le C_m K(1+K)e^K(L^2 d_{t,R}+L^{-m})+4K2^{-2n}.            \tag{333}
$$
For bounded $\omega$, $f_K\to1$ uniformly and $\omega(1-e^{-\omega})\ge c_{K_0}\omega^2$ on the target interval. If $\lim b_t>0$, take the ordered limits $R,t\to\infty$ and then $L,K\to\infty$ in that order. If $b_t\to0$ take $K=\log(1/b_t)/64$, $L=b_t^{-1/64}$ and $m=80$. The first contribution with (328) costs $O(K^2 b_t^{1+5/64})$ and the others are smaller. This proves (332) using also (330).

In particular the estimate applies to local matrix elements between states of zero total momentum and to transitions between states with cancelling constituent momenta. For $k=0$ the factor $\omega^2$ still permits a static contribution. The proof estimates the dynamical part in the thermal trace. It gives no count of thermally occupied states on which all the indicated local operators act almost diagonally.

**Nearly static transitions.** For smooth compactly supported $f$ put $(B_f)_{ji}=f(\omega)B_{ji}$ and $\|X\|_\rho^2=\operatorname{Tr}(\rho X^*X)$. For any fixed such $f,g$ and two local contractions as in (332), including overlapping supports,
$$
       \limsup_{R\to\infty}\sup_{B,C'}
                 \|[B_f,C'_g]\|_\rho^2=o(b_t).                     \tag{334}
$$
This includes functions equal to one near zero frequency. The rate in (332) holds here as well.

Use $f_K$ of (333) with the same $K,L$ and put $B^\flat=B_{f_K}$. Its norm is at most one and it uses only real times within $1024$ of the original support. For a short-circle translate $S_y$ acting by conjugation,
$$
 \|B_f-f(0)S_y B^\flat S_y^*\|_\rho^2
 \le C_f\left[K(1+K)e^K(L^2 d_{t,R}+L^{-m})+K2^{-2n}\right] .
$$
Indeed for $k\ne0$ below $K$ use (330). For $k=0$ the squared multiplier difference is bounded by $C_f\omega(1-e^{-\omega})f_K(\omega)$. On a fixed interval containing the support this follows from $f_K\to1$ uniformly and the uniform first derivative bound, for $K$ large. Outside it use $f_K^2\le f_K$, taking the interval to contain $[-1,1]$. Above $K$ the tail bound also handles $k\ne0$.

Choose $y$ so the two arcs have opposite centres. Then $S_y B^\flat S_y^*$ commutes with $(C')^\flat$ by the same cuts, allowing the extra time on both sides. The approximation errors can be taken in $\|\cdot\|_\rho$ even in the products. In $B_f C'_g$ first replace the left factor, since right multiplication by $C'_g$ costs at most $\|\rho^{-1/2} C'_g\rho^{1/2}\|\le C_g$. This is the bounded time multiplier $e^{\omega/2}g(\omega)$ applied to $C'$, by Fourier inversion. Then replace the right factor using the norm of the left one. Reverse the roles in the other product. This proves (334).

The estimate allows a common fluctuating scalar observed throughout the short circle. A bound on its variance or on the entropy invisible to these local operators does not follow from (334).

## The transverse momentum of the static contribution

Take the geometry, scales and local contractions of (332). In either long spatial direction let $Q$ be momentum multiplied by $t$ and set $p=Q_j-Q_i$. For fixed $K_0<\infty$,
$$
 \limsup_{R\to\infty}\sup_B
   \sum_{|\omega|\le K_0}\rho_i |B_{ji}|^2\min(1,|p|^8)=o(b_t).
                                                                    \tag{335}
$$
This includes $\omega=k=0$. The tilt in a long direction costs order $b_t$. To get the little-oh estimate we amplify the momentum change by a local unitary with an auxiliary spin.

**Pressure cost.** Write $b=b_t$. All small errors below are uniform in the indicated operators, with $R\to\infty$ before $t\to\infty$. In (317) take the varying length $R$ with spectators $\ell,R$, length multiplier two and $\eta=1$. For sufficiently small fixed $v>0$ this gives
$$
         d^\perp=\frac{t^2}{R^2}\log\operatorname{Tr}(\rho e^{v Q}),
               \qquad \limsup_{R\to\infty}d^\perp\le C b.           \tag{336}
$$
Indeed $g(cR)/R^2\to0$ at fixed $t,\ell$ by the two-direction subtraction. The upper trace uses lengths $t/4,2R,\ell,R$ and its full log mass in these units tends to $t^3\ell\,p(t/4,\infty,\ell,\infty)/2=O(b)$ by (311). The same holds with $-v$.

Use a spin with Hamiltonian $h_s=h(1-\sigma_3)/2$, $0<h\le1$, and Gibbs density $(1+m\sigma_3)/2$ with $m=\tanh(h/2)$. Here $\sigma_i$ are the Pauli matrices. Write $\Delta_J$ for the expectation of $U^*JU-J$ in the product of this state and $\rho$. For a unitary $U$ supported within transverse widths $C(1+r)t,Ct$, with real times in a fixed multiple of $[-t,t]$, the packing argument of (330) gives
$$
              v|\Delta_Q|\le C(1+r)d^\perp+\Delta_H+\Delta_{h_s}.
                                                                    \tag{337}
$$
We use $1+r<cR/t$ for a sufficiently small fixed $c$. Pack $c'(R/t)^2/(1+r)$ copies. The conjugations below are differentiable in time and the transverse coordinate with bounded derivatives at each fixed geometry. Hence the commutations with the derivatives follow by leaving a strict margin. The absolute value uses both tilts.

**Localisation.** First take $B$ self-adjoint and put $Z=B^\flat$ as in (334). Write $\partial J=i[Q,J]$, and use a dot for $i[H,J]$. The cutoffs in (333) can be chosen with $K\to\infty$ so that
$$
       (1+K)^2\|\dot Z\|_\rho^2=o(b),\qquad
       \|\dot Z\|\le C K,\qquad
       \sup_{x,y}\|[Z(x),Z(y)]\|_\rho^2=o(b),                     \tag{338}
$$
where $Z(x)=e^{ixQ}Ze^{-ixQ}$. For the first estimate use $\omega^2\le C(1+K)\omega(1-e^{-\omega})$ on $[-K,K]$, $f_K^2\le f_K$ and the exponential bound on $|\omega| f_K$ outside. The operator norm follows by differentiating one uniform density in the convolution. The last assertion follows by approximating both factors by a fixed smooth frequency multiplier equal to one at zero, as in the product proof of (334). Their transverse positions do not enter the cut around the short circle. For $b\to0$ the logarithmic choice in (333) absorbs the extra powers of $K$. For $\lim b>0$ take a sufficiently slow diagonal choice in those ordered limits.

**An estimate at all transverse scales.** Take real smooth compactly supported $\phi$ with $|\widehat\phi|\ge c_0>0$ on $[-2,2]$ by rescaling an integral-one function. For dyadic $r>0$ put
$$
 X=\int\phi^{(4)}(x) Z(rx)\,dx,\quad
 D=r\partial X,\quad E=r\partial D,\quad
 S_r=\|X\|_\rho^2+\|D\|_\rho^2+\|E\|_\rho^2,\quad
 a_r^2=\|\dot X\|_\rho^2+\|\dot D\|_\rho^2 .
$$
All three operators have uniformly bounded norms by integration by parts. Write $M_r$ for the sum of $\rho_i |Z_{ji}|^2$ over $1\le r|p|<2$. With $w_r=(1+r)^{-6}$ we have
$$
 \begin{aligned}
    c M_r&\le\|D\|_\rho^2,\qquad
    S_r\le C\sum_q \min((r/q)^8,(q/r)^8) M_q,\\
    \sum_r w_r S_r&\le C\sum_r w_r M_r,\qquad
    \sum_r a_r^2\le C\|\dot Z\|_\rho^2 .                           \tag{339}
 \end{aligned}
$$
Indeed the multipliers have moduli $|rp|^j|\widehat\phi(rp)|$, $j=4,5,6$. Sum the geometric bounds using $w_r/w_q\le\max(1,(q/r)^6)$.

We prove that for every $\delta>0$, in the range of (337),
$$
       M_r\le\delta S_r+C_\delta
       \big(r(1+r)^4d^\perp+(1+r)^4(1+K)^2 a_r^2\big).            \tag{340}
$$

Use
$$
             U=e^{i\epsilon X\sigma_1}e^{-i\epsilon D\sigma_2},
                          \qquad 0<\epsilon\le1 .
$$
We give the errors since a bound independent of $S_r$ would lose the small pressure coefficient. For self-adjoint $F$,
$$
             \|[F,\sqrt\rho]\|_2\le C\|\dot F\|_\rho
$$
by $(\sqrt{\rho_i}-\sqrt{\rho_j})^2\le C\omega^2(\rho_i+\rho_j)$. Moving a factor $V$ to the right costs at most
$\|JV\|_\rho\le\|V\|\|J\|_\rho+\|J\|\|[V,\sqrt\rho]\|_2$.
For spin matrices use the unnormalised spin trace in these two norms. It is uniformly equivalent to the spin Gibbs weight. Put $W=U-1$. By the integral formula for the exponential and telescoping,
$$
 \|W\|_\rho\le C\epsilon\sqrt{S_r},\quad
 \|[W,\sqrt\rho]\|_2\le C\epsilon a_r,\quad
 \|\dot U\|_\rho\le C\epsilon(1+K)a_r .
$$
In the last estimate differentiate one exponential and move its right factors past $\sqrt\rho$, using $\|\dot X\|+\|\dot D\|\le CK$ by (338). Since the mean of $[H,U]$ vanishes, this bounds
$|\Delta_H|\le C\epsilon^2(1+K)a_r\sqrt{S_r}$.

Also
$$
          |\Delta_{h_s}|\le C\epsilon^2 h(m S_r+a_r\sqrt{S_r}).
$$
Indeed sum the squared entries of $W$ in the spin basis with weights given by initial probability times energy difference. The polarisation term costs $C h m\|W\|_\rho^2$. For the tracial spin part interchange each entry with its adjoint in the sum weighted by final energy. This costs at most $C h\|[W,\sqrt\rho]\|_2\|W\|_\rho$ by Cauchy–Schwarz and normality of $W$. The remaining two sums cancel since $WW^*=W^*W$.

In $-irU^*\partial U$ the linear term has zero spin mean. The quadratic term is
$$
          \epsilon^2\left(2D^2\sigma_3+
                        \tfrac i2[D,X]+\tfrac i2[E,D]\right).
$$
The two commutator means cost $C a_r\sqrt{S_r}$ by moving $X,D$ across $\rho$ and splitting $\rho$ into its square roots. Higher terms together cost $C\epsilon^3 S_r$ by expanding the exponentials and bounding the two end factors of each word in thermal norm and all others in operator norm. Thus (337) gives
$$
 \|D\|_\rho^2\le C\left(
 \frac{r(1+r)}{h\epsilon^2} d^\perp+
 (rh+\epsilon/h)S_r+
 \frac{(1+r)(1+K)}h a_r\sqrt{S_r}\right).
$$
Take $h=h_0/(1+r)$ and $\epsilon=\gamma h$ with $h_0,\gamma$ small depending on $\delta$. Young's inequality and (339) give (340).

Multiply by $w_r$ and sum. The excluded radii contribute $O((t/R)^6)$ by $\sum M_r\le1$. The pressure coefficient sums since $\sum_r r/(1+r)^2<\infty$ on dyadic radii. Choose $\delta$ to absorb the first term using (339). By (336) and (338) we obtain
$$
                      \sum_r w_r M_r=O(b).                         \tag{341}
$$
In particular $S_r=O_r(b)$ at each fixed radius. Reapply (340) at $r\le u<1$ with arbitrary $\delta$ and use this already fixed bound (341). It gives
$$
       \limsup_t\limsup_R\sup_B b^{-1}\sum_{r\le u} M_r
                              \le C\delta+C_\delta u .              \tag{342}
$$
This controls the high momentum tail by taking $u\downarrow0$ and then $\delta\downarrow0$.

**Amplification at fixed radius.** Fix $r$ and a positive integer $n$. For a real polynomial $Y=Y(D)$ with $Y(0)=0$ take
$$
             U_j=e^{in X\sigma_j} e^{-iY\sigma_2},
                  \qquad j=1,3 .
$$
Write $\langle\cdot\rangle$ for the field trace against $\rho$. At fixed $n,Y$,
$$
 \begin{aligned}
 r\Delta_Q(U_1)&=nm\langle D\sin(2Y)\rangle+o(b),\\
 r\Delta_Q(U_3)&=nm\langle D\cos(2Y)\rangle+o(b),\qquad
                 |\Delta_H(U_j)|=o(b).                            \tag{343}
 \end{aligned}
$$
Indeed (338) gives $\|[X,D]\|_\rho=o(\sqrt b)$ by integration. Scalar factors from the two spin exponentials commute with $\sqrt\rho$ in Hilbert–Schmidt norm up to $o(\sqrt b)$ and with one another in thermal norm up to $o(\sqrt b)$. For the latter expand a commutator by the product rule and the integral formula for exponentials, using the right multiplication bound after (340). For the energy estimate use the same proof as for (340), with $\|U_j-1\|_\rho=O_{n,Y}(\sqrt b)$ by (341) and $\|\dot U_j\|_\rho\le C_{n,Y}(1+K)a_r=o(\sqrt b)$.

In the differentiated products for the momentum there is one factor $D$ or $E$ from $r\partial$. Its operator norm is bounded and its thermal norm is $O_r(\sqrt b)$. Expand in the spin entries, preserving the matrix order. In each scalar trace rotate the factors before the derivative to the end and collect the exponentials of $X$ and the functions of $D$ after the derivative. This costs $o(b)$. In fact for a product $V$ moved across $\rho$ split $[\rho,V]$ at $\sqrt\rho$ and use the two thermal norms of the remaining product and its adjoint, both $O_r(\sqrt b)$ by the right multiplication bound. After the rotation every interchange costs the norm of a commutator times the thermal norm of the derivative by Cauchy–Schwarz. The scalar factors can therefore be treated as commuting in the spin calculation. The second rotation contributes zero since $\sigma_2$ has zero mean. The first gives $nD$ times the spin mean of $e^{iY\sigma_2}\sigma_j e^{-iY\sigma_2}$, proving (343).

First use $U_3$ at $h=1$. The first rotation commutes with $h_s$, so $\Delta_{h_s}=hm\langle\sin^2Y\rangle$. Take $Y_\pm=a(D\pm D^2)$ for fixed $a>0$ so small that $|2aD|,2aD^2\le1$ in norm. Both costs are $O_r(b)$ independently of $n$. The difference of the two momentum expressions involves
$$
 D(\cos(2Y_-)-\cos(2Y_+))
             =2D\sin(2aD)\sin(2aD^2)\ge c_a D^4 .
$$
By (336), (337) and (343), $\limsup_t\limsup_R\sup_B\langle D^4\rangle/b\le C_r/n$. Send $n$ to infinity. Thus $\langle D^4\rangle=o(b)$.

Now use $U_1$ with $Y=nD$. For each fixed $n$,
$\langle D\sin(2nD)\rangle=2n\langle D^2\rangle+o(b)$
by the fourth moment. The spin cost is bounded by $C hm n^2 S_r+o(b)$ by the tracial comparison for (340), since $\|U_1-1\|_\rho\le C n\sqrt{S_r}$ and $\|[U_1,\sqrt\rho]\|_2\le C n a_r$. Thus
$$
    \limsup_t\limsup_R\sup_B\frac{\langle D^2\rangle}{b}
                              \le C_r\left(\frac1{mn^2}+h\right).
$$
Send $n\to\infty$ at fixed $h$ and then $h\downarrow0$. By (339), $M_r=o(b)$ for each fixed dyadic $r$. Use (342) for the high momenta and (341) for the low ones, since $r^{-8}/w_r\to0$ as $r\to\infty$. This proves (335) for $Z$. Its multiplier $f_K$ tends uniformly to one on $[-K_0,K_0]$. Taking real and imaginary parts of $B$ proves the stated result.

**Growing wavelengths.** If $b=b_t\to0$, the left side of (335) is $O_{K_0}(b^{1+1/400})$. In particular the unweighted sum for $|\omega|\le K_0$ and $|p|\ge b^{1/4000}$ is $o(b)$. Here are the uniform errors in the preceding proof.

Put $\eta=b^{1/32}$ and $u=1+r$. By (333) with the logarithmic choice of $K$,
$$
 (1+K)\|\dot Z\|_\rho+\sup_{x,y}\|[Z(x),Z(y)]\|_\rho
            \le C\eta\sqrt b,\qquad S_r\le C b u^6 .
$$
The first bound uses $5/64>1/16$ to absorb powers of $K$ and the second follows from (339)–(341). All bounds hold for sufficiently large $R$ at each $t$.

For $Y=Y_\pm$ or $Y=nD$, the errors in (343) are at most $C n^4\eta b u^3$. Indeed each scalar exponential has commutator with $\sqrt\rho$ bounded in Hilbert–Schmidt norm by $C n\eta\sqrt b$. Commuting two scalar exponentials costs $C n^2\eta\sqrt b$ in thermal norm by two integrations of the first commutator of their exponents. In this estimate expand $\exp(iY_\pm)$ by the integral commutator formula with $Y_\pm$ fixed, and use $\|[X,D]\|_\rho\le C\eta\sqrt b$. Right multiplication of the commutator by the integrated unitaries costs at most one further factor $C n$ by the bound after (340). There are boundedly many scalar factors after writing each spin exponential with its two spectral projections on the spin space. Differentiation costs a prefactor at most $C n$ and the remaining derivative has thermal norm at most $C\sqrt b\,u^3$. The cyclic permutations cost at most $C n^2\eta\sqrt b(\sqrt b\,u^3+n\eta\sqrt b)$. For the energy term use $\|\dot U_j\|_\rho\le C n^2\eta\sqrt b$ and $\|U_j-1\|_\rho\le C n\sqrt b\,u^3$.

Use $N$ in the first rotation argument and $n$ with $h=1/n$ in the second. The two bounds from (337) become
$$
 \frac{\langle D^4\rangle}{b}\le C u^7(N^{-1}+N^3\eta),\qquad
 \frac{M_r}{b}\le C u^7(n^{-1}+n^3\eta)
                         +C n^2\frac{\langle D^4\rangle}{b}.
$$
Indeed the pressure cost after multiplication by $r$ is $O(bu^2)$ and the corresponding spin costs are $O(bu^7)$ in both estimates. The error in replacing $\sin(2nD)$ by $2nD$ costs at most $C n^2\langle D^4\rangle$ after division by $mn^2$. Take $n=\lfloor\eta^{-1/12}\rfloor$ and $N=n^3$. Then $M_r/b\le C u^7\eta^{1/12}$ in the packing range. The sum for $r\ge1$ with weight $\min(1,(2/r)^8)$ is geometric, with the excluded tail vanishing as $R\to\infty$. For $\eta^{1/2}<r<1$ the sum costs $C\eta^{1/12}\log(2/\eta)$ after division by $b$. Below this range use (340) with $\delta=\eta^{1/12}$. Its constant is $O(\delta^{-5})$ by taking $h_0,\gamma$ fixed small multiples of $\delta$. Summing as in (342) costs $C(\delta+\delta^{-5}(\eta^{1/2}+\eta^2))$ after division by $b$. This proves the assertion since $1/(32\cdot12)>1/400$.

Thus on these scales a thermal contribution of order $b_t$ visible to bounded local operators at bounded scaled frequency must concentrate at zero transfer in all four directions. The argument leaves open still longer wavelengths and states indistinguishable by this local algebra.

## Spatial reflection and entropy

The fourth differences in (335) control first differences by reflection in the transverse direction. Write $Z=B^\flat$ as in (338), with $B$ any self-adjoint local contraction as in (332), formed from the coordinate square. Write $e_t=o(b_t)$ for a common error in (335) for $Z$ summed over all frequencies and in (332) for $|\omega|\le1$. We can take $e_t=O(b_t^{1+1/400})$ if $b_t\to0$. In either transverse direction, for every fixed $a_1$,
$$
       \limsup_{R\to\infty}\sup_{B,\ |a|\le a_1}
                    \|Z(a)-Z\|_\rho^2\le C_{a_1} e_t.              \tag{344}
$$
Distances are in units of $t$. Integrating over $0\le a\le1$ also replaces $\min(1,|p|^8)$ by $\min(1,|p|^2)$ in (335) at the same rate.

**Positivity for the real-time algebra.** Reflect the transverse coordinate $x$ about zero. Denote the spatial reflection combined with complex conjugation by $\Theta$. It is an antilinear automorphism on the local operator algebras, reversing real time and preserving the centred coordinate square. For $V$ in the algebra on the positive side with the clearances in (330),
$$
                     \operatorname{Tr}(\rho V\Theta V)\ge0.        \tag{345}
$$
Here is the verification for the full finite-volume trace. Use the Hilbert–Schmidt space $\mathcal D$ in the proof of (267) and its isometry $\iota$ into the ultraproduct of the two-face boundary spaces. The involution $\mathfrak j$ of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1450) is adjunction on the Hilbert–Schmidt fields obtained by identifying the two sides of the spatial cut. It takes each embedded word to its spatially reflected complex conjugate. This holds first for the quadrant kernels and then by closure, since the coordinate square has the same factors after reflection. On $\mathcal D$ this operation conjugates left multiplication by $V$ to left multiplication by $\Theta V$. Indeed this holds for the interval matrices and the heat operators, hence for the energy blocks and the smeared fields with conjugate test function at reversed time, and passes to the closed graphs and their algebras.

The vector $T_R(t/2)/\sqrt{F_R(t)}$ embeds as a limit of positive Hilbert–Schmidt fields. At each cutoff the empty time interval at fixed common boundary data has kernel in the two side variables of the form
$$
              c\int K(u;l)\overline{K(u;r)}\,du,\qquad c>0,
$$
by reflecting its two spatial halves, as in [the two-cut calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1366). The separate vacuum normalisations are positive. One can take compatible time lengths first and pass by Hilbert–Schmidt continuity. By the reducing lift in the proof of (267), left multiplication by $V$ lifts to a side operator $A$ reducing $\iota\mathcal D$. Thus $A\mathfrak j A\mathfrak j$ acts there as left multiplication by $V\Theta V$. It preserves positivity of the fields, since at each cutoff it acts by $X\mapsto AXA^*$, with the same assertion for strong limits. Pairing with the embedded vector proves (345). Compatible planes and positions suffice by translation continuity in thermal norm.

**First differences.** Centre the support in $x$ and split $Z$ into its even and odd parts under $\Theta$. The time convolution is real and even. Each part is again a self-adjoint contraction of the indicated form. For either part $V$ let
$$
 g(a)=\operatorname{Tr}(\rho VV(a)),\qquad
             d\mu(p)=\sum_{i,j}\rho_i|V_{ji}|^2\,\delta_{Q_j-Q_i}(dp).
$$
Then $g(a)=\int e^{iap}\,d\mu(p)$. Take $a$ in a fixed bounded interval above a sufficiently large constant for the clearances. For the even part apply (345) to $V(a/2)-V(3a/2)$. It gives
$$
                    g(a)-2g(2a)+g(3a)\ge0.
$$
For the odd part use $V(a/2)$ to get $g(a)\le0$. The displayed correlations are real by locality. With $u=|e^{iap}-1|^2$ the even inequality says $\int u\cos(2ap)\,d\mu\le0$. Since $1-\cos(2ap)\le2u$,
$$
 \int u\,d\mu\le2\int u^2\,d\mu
       \le2\left(\int u\,d\mu\right)^{2/3}
             \left(\int u^4\,d\mu\right)^{1/3}.
$$
In the odd case $\int 1\,d\mu\le\frac12\int u\,d\mu$ gives the same conclusion $\int u\,d\mu\le C\int u^4\,d\mu$ by Hölder. Now use (335) for the two parts before removal of the time multiplier. Every smaller displacement is the difference of two allowed ones, so the triangle inequality gives (344). The averaged multiplier $2(1-\sin p/p)$ is comparable to $\min(1,p^2)$, and $f_K\to1$ uniformly on compact frequency intervals.

**Joint measurements along the other transverse direction.** Keep the width in $x$, the time support and the short arc as in (332). Allow width $Cwt$ along the other long spatial axis, with $w=w_t\ge1$ fixed when $R$ tends to infinity. For a self-adjoint contraction $B$ in this region put $D=B(a)-B$, $|a|\le a_1$. Then
$$
  \limsup_{R\to\infty}\sup_{B,a}
       \operatorname{Tr}(\sqrt\rho D\sqrt\rho D)
                 \le C w e_t+\epsilon_t,\qquad \epsilon_t\to0.     \tag{346}
$$
In particular one may take $w=b_t^{-1-1/800}$ when $b_t\to0$.

To check the dependence on $w$, in (330) the area per operation in units of $t^2$ is bounded by $C(1+L)(w+L)\le C'wL^2$. Thus (333) and the errors in (338) in squared norm acquire at most a factor $w$. The cuts used for (334) are perpendicular to the short circle and have unchanged clearances. In (337) the area per operation is at most $Cw(1+r)$, since differentiation and averaging are in $x$. Consequently (339)–(343) apply with $w d^\perp$ in place of $d^\perp$ and $wb_t$ in place of the size bound $b$. The frequency cutoffs remain those for $b_t$. More explicitly the bounds on $S_r$ and $a_r^2$ and the squared commutator bound all scale by $w$. The two errors in (343) use two thermal norms, each enlarged by at most $\sqrt w$, with the same operator norms. Thus in the quantitative argument keep $\eta=b_t^{1/32}$ and multiply all moment bounds by $w$. This proves (344) with $C_{a_1}w e_t$ since the reflection is in $x$.

For $D^\flat$ the trace in (346) is at most $\|D^\flat\|_\rho^2$ by the arithmetic-geometric mean inequality. For $D-D^\flat$ each squared matrix element in that trace has the factor
$$
 \sqrt{\rho_i\rho_j}|1-f_K(\omega)|^2
 \le (\rho_i+\rho_j)\sup_z e^{-|z|/2}|1-f_K(z)|^2 .
$$
The supremum tends to zero by compact convergence. This proves (346) since $\|D\|\le2$.

**Information in the thermal state.** Write $\rho=\sum_\lambda q_\lambda\sigma_\lambda$ for any countable ensemble of states. No restriction on their energy distributions is needed. Make a finite measurement with positive effects $F_j$ summing to one in the region of (346). Let $p_x(\lambda)$ be the probability vector of its translate by $x$ in state $\sigma_\lambda$. Uniformly over the ensemble, the number of outcomes and the measurement,
$$
    \limsup_R\mathbb E_q\|p_{x+a}(\lambda)-p_x(\lambda)\|_2^2
                         \le C w e_t+\epsilon_t .                  \tag{347}
$$
Indeed for any self-adjoint $D$,
$$
 \sum_\lambda q_\lambda|\operatorname{Tr}\sigma_\lambda D|^2
                     \le\operatorname{Tr}(\sqrt\rho D\sqrt\rho D).
$$
Define $M_\lambda$ by $\sqrt\rho M_\lambda\sqrt\rho=q_\lambda\sigma_\lambda$. These are positive contractions since each summand is dominated by $\rho$, and sum weakly to one by faithfulness. The Gram matrix of $\rho^{1/4}M_\lambda\rho^{1/4}$ in Hilbert–Schmidt norm has nonnegative entries and row sums $q_\lambda$. Thus its quadratic form is bounded by the diagonal form with entries $q_\lambda$, by twice-product comparison. Duality against $\rho^{1/4}D\rho^{1/4}$ proves the inequality. Apply it to the translated difference of $\sum_j s_j F_j$ and average independent fair signs $s_j$. Every signed sum is a self-adjoint contraction. This proves (347).

**Entropy per unit area.** Use strips of transverse dimensions $Ct,Cwt$ on a rectangular array of fixed spacings $a t,a'wt$, with the short arc and time window as above. Take $w\ge1$ with $\liminf w b_t>0$ and $w e_t\to0$. In particular $w=\max(1,1/b_t)$ works. Write $N$ for the number of strips, comparable to $(R/t)^2/w$. Suppose each strip carries a label $Y_i(\lambda)$ with $k\ge2$ possible values. Measure with translates of one $k$-outcome measurement along each row in the $x$ direction. Allow different measurements on different rows. Let $\epsilon$ be the mean probability of misreading the label, averaged over the ensemble and the sites. No independence of labels or simultaneous implementation of measurements is required.

In row order let $q_i^*$ be the minimum error of predicting $Y_i$ from the preceding labels and put $\bar q^*=N^{-1}\sum_i q_i^*$. Then
$$
 \bar q^*\le\epsilon+o(1),\qquad
 H(Y_1,\ldots,Y_N)\le
        N\,[h_2(\bar q^*)+\bar q^*\log(k-1)] ,                     \tag{348}
$$
where $h_2$ is binary entropy in natural units. Errors tend to zero in the ordered limits, uniformly in $k$. For the first inequality divide rows into groups of $m$ consecutive sites, discarding a vanishing fraction at fixed $m$. In each group replace the conditional output vectors $p_i(\lambda)$ by the first one. The change in mean success is at most $C m\sqrt{w e_t+\epsilon_t}$ in the upper limit by (347) and telescoping. For each $\lambda$ the success using one vector is at most the largest empirical frequency of the labels in that group. With $e_j$ the coordinate vectors put
$$
           d_i=e_{Y_i}-\mathbb E[e_{Y_i}\mid Y_1,\ldots,Y_{i-1}].
$$
These differences are orthogonal in mean square and $\mathbb E\|d_i\|^2\le1$. Thus the expected largest empirical frequency is at most the group average of $1-q_i^*$ plus $m^{-1/2}$ by bounding the maximum coordinate error by the Euclidean norm. Let $t$ and then $m$ tend to infinity. For the entropy bound, given earlier labels specify whether the best prediction is correct and, on error, which of the remaining labels occurs. Use the chain rule and concavity.

At these same periods (311)–(312) give
$$
       S(\rho)=\log\operatorname{Tr}e^{-H}+\langle H\rangle
              =(2/A+o(1))\,b_t(R/t)^2 .                           \tag{349}
$$
Consequently if $\log k=O(w b_t)$ and $\epsilon\to0$, then $H(Y_1,\ldots,Y_N)=o(S(\rho))$. This includes joint measurements on strips with $w b_t\to\infty$ when $b_t\to0$. For independent uniform labels the first bound in (348) already limits the mean success to $1/k+o(1)$. If the ensemble is an orthonormal eigenbasis of $\rho$ with its Gibbs weights, the conditional entropy of the eigenstate index given any such reliably readable labels is $(1-o(1))S(\rho)$.

The last conclusion leaves open information accessible only to measurements extending across many rows, as well as information stored in multiplicities outside the local Wilson algebra. There is no estimate here showing that a positive fraction of (349) must be readable in the indicated strips.

## The complete time face

There is an observable of the full transfer space which detects an extensive amount of information on the scales of (349). This uses the positive Wilson kernels in the defining limits. We first give the construction at fixed periods, without (311). Write $T(s)$ in excitation units, $F(s)=\operatorname{Tr} T(s)$ and $\rho=T(t)/F(t)$.

**The boundary variables.** There is a probability space $(\mathcal X,\mu)$ representing the entire transfer space as $L^2(\mu)$, including all multiplicities. Each $T(s)$, $s>0$, has a nonnegative kernel. Every bounded multiplication operator on $\mathcal X$ is the compression of a uniformly bounded family of gauge invariant time-face functions in the defining limits. Conversely every uniformly bounded family of time-face functions compresses to multiplication.

To see this use real orthonormal eigenfunctions $\phi_{i,n}$ of the approximating transfers in the construction of (235), ordered by increasing energy. Take a common ultralimit, choosing bases within limiting clusters and retaining all the finite energies. Denote the normalised thermal probabilities by $p_{i,n}$ and their limits by $p_i$. The shorter trace bound gives tightness of the counts with these weights, so $\sum_i p_i=1$. Form
$$
    w_n=\sum_i p_{i,n}\phi_{i,n}^2,\qquad
    v_{i,n}=\sqrt{p_{i,n}}\,\phi_{i,n}/\sqrt{w_n}.
$$
Ignore sets of zero weight. Use the law of the coordinates $v_{i,n}$ under $w_n$ times the reference probability on the face. Its limit $\mu$ on the compact product of the intervals $[-1,1]$ has $\int v_i v_j\,d\mu=\delta_{ij}p_i$ and $\sum_i v_i^2=1$ almost surely, by the finite partial sums and their expectations. Thus $e_i=v_i/\sqrt{p_i}$ for $p_i>0$ represent the energy basis isometrically.

For completeness take a real finite sum $f=\sum c_i e_i$ and $f_n=\sum c_i\phi_{i,n}$. Since the heat kernels are nonnegative,
$$
          \langle |f_n|,T_n(s)|f_n|\rangle
                        \ge\langle f_n,T_n(s)f_n\rangle .
$$
On the left the coefficient at any retained index converges to $\langle e_i,|f|\rangle$ by the coordinate law. The heat suppresses the tail uniformly at fixed $s>0$. Send $s\downarrow0$ after the limit. The projection of $|f|$ to the closed span of the $e_i$ has norm at least $\|f\|$, so $|f|$ belongs to the span. This closed vector lattice contains one, by approximating the Euclidean norms of the finite coordinate vectors by maxima of finitely many linear forms. It contains the coordinates and is therefore dense by lattice approximation on the compact product. This proves completeness. Nonnegative vectors can be approximated by absolute values of finite sums, so the limiting heat preserves positivity. Its Hilbert–Schmidt kernel is then nonnegative by pairing with indicators.

For a bounded family $a_n$ the same coordinate law weighted by $a_n$ has limiting density $\bar a$ with respect to $\mu$, bounded by the common bound. Matrix elements between basis vectors give exactly multiplication by $\bar a$. Every bounded density can be realised by approximating it by continuous cylinder functions with the same bound and diagonalising on the countably many matrix elements. The coordinates are gauge invariant. Spatial translations and reflections act on this representation by measure preserving transformations. Indeed they preserve $w_n$, act orthogonally on each energy cluster and fix the constant in the weighted coordinates in the limit.

**Opposite faces.** Put $K=\sqrt\rho$ in this representation and use the probability law
$$
                  K(x,y)^2\,d\mu(x)\,d\mu(y).
$$
Its two marginals are $\mu$ since $\sum_i p_i e_i(x)^2=1$. It is the limit on the boundary coordinates of the joint laws on the two opposite time faces. For a product of two functions this follows by cutting the two transfers on finite energy spaces before passing to the limit, with the Hilbert–Schmidt tails controlled by the thermal weights. The mutual information obeys
$$
                        \log F(t)\le I(X;Y)\le S(\rho).            \tag{350}
$$
For the first inequality Jensen gives $e^{-I/2}\le\int K\,d\mu\,d\mu\le\|K\|=F(t)^{-1/2}$ as in (65a). For the second use the ensemble of unit vectors $K(x,\cdot)$ with law $\mu$. Its mean density is $\rho$. A finite partition of the other face is a projective measurement. As in the proof of (272), the relative entropy of the resulting probabilities against the marginal is at most the expectation of $-\log\rho$ in the vector. Indeed apply the resolvent compression there to all the cells, first mixing the pure input with a fraction $\alpha$ of $\rho$. The mixed entropy is at least $\alpha S(\rho)$ by concavity, so passage to the pure input gives the stated bound. Integrate in $x$ and refine the partitions to obtain (350).

In particular in (349) the complete faces share at least $(1/2-o(1))S(\rho)$. This conclusion concerns classical information in the full trace and does not require cyclicity of the local Wilson operators.

**Local boundary algebras.** For a spatial set $U$ write $\mathcal F_U$ for the sigma field generated by the densities $\bar a$ of families supported in $U$. Supports in an open region are taken with a positive margin, and cuts can be moved inside the free margins. Use gauge averages if needed. For boxes as in (346), all the estimates (330)–(348) hold with the bounded functions of $\mathcal F_U$ as the time-zero algebra and with real-time translates subject to the same clearances.

Here are the details for locality, since a compression alone would not give this assertion. Use the space $\mathcal D$ of the argument before (268) with the following words. The letters are compressed bounded time-face functions in boxes of widths less than a quarter period in each direction. Use arbitrary positive gaps and positive exterior margins. Each letter is a contraction after scaling by its original bound. All matrix limits for words follow from those of the letters by inserting finite energy projections in the gaps. The subspace reduces left multiplication by each letter and the left heat, by adding a positive margin and taking it back to zero in Hilbert–Schmidt norm, also for adjoints. It therefore reduces the left real-time translates as well. The left words on one spatial side are total as before (268), since each letter can be moved strictly to that side on an open set and the positive gaps give joint analyticity in the displacements. On the dense translation group their representatives are the translated face functions by the simultaneous momentum labels of (249).

Use the same isometry of $\mathcal D$ and the two-cut functional for a pair of such left words. For a right letter its spatial transfer matrix has norm at most the original bound in vacuum units, by domination of the interval kernel. In the spatial direction it has the free margins given by the clearances of the box. The dependence on the original Euclidean time is conjugation by tangential translations between those margins. The momentum bound preceding (250) gives Hilbert–Schmidt continuation to imaginary translations shorter than both margins. This uses the auxiliary period equal to the sum of the left word lengths, first on the compatible dense group as in (267). Thus the two-cut functional continues across time zero just as there. On the time side take the two boundary values by strong continuity of the heat factors, since the letter is bounded. They give commutation of the compressed opposite boundary algebra with the left real-time translate. This proves the reducing lift by the same commutant argument. Taking the generated von Neumann algebras includes all bounded $\mathcal F_U$ functions. The empty heat vector and its cone in (345) are unchanged. This proves the stated extension. Widths $Cwt$ fit for large $R$ at fixed $t,w$, and the shorter arc in (332) suffices in the compact direction.

**Separate regions on one face.** Suppose $U,V$ lie in opposite open halves between two parallel cuts and have strictly positive clearances. Then
$$
       \overline{a_n b_n}=\bar a\,\bar b,\qquad
                  \mathcal F_{U\cup V}=\mathcal F_U\vee\mathcal F_V ,
                                                                    \tag{351}
$$
where the overline denotes compression, and the two bounded families in the first identity are supported in $U,V$ respectively. The join is taken modulo null sets. The second identity also concerns functions on the union with no uniform bound on their separation rank.

First write $A,B,C$ for the three multiplication operators $\bar a,\bar b,\overline{a_n b_n}$. Take a compatible period $2s$ in time. The Hilbert–Schmidt norm squared of $T(s/2) C T(s/2)$ is the two-copy trace with insertions $a_nb_n$ and their complex conjugates at times $0,s$. Move both $V$ factors simultaneously forward by $\delta$. The limiting trace is continuous at $\delta=0$. Indeed in the transverse transfer the two groups are separated by positive gaps and moving the second group conjugates its matrix by the tangential translation. Use finite energy cutoffs in these gaps, the bound by the product of the two original suprema for each group, and the ordinary momentum labels on the time circle. Normalising by the unmarked trace in this direction gives the same correlation. For $0<\delta<s$ the time transfer formula uses four distinct times. Send $\delta\downarrow0$ in it to get the norm squared for $AB$ instead of $C$.

For the cross pairing place the second conjugate $V$ factor at $s+\epsilon$ initially, keeping period $2s$. Move both $V$ factors again by $\delta$, and send $\delta\downarrow0$ with $0<\epsilon<s/2$ fixed. Only the first pair has been replaced by $AB$ in the limiting time trace. Now send $\epsilon\downarrow0$. All these limits use strong continuity between bounded operators with at least one fixed positive heat gap in the trace. The cross pairing thus equals the same squared norm, proving the first identity by injectivity of the exterior heat.

**Arbitrary functions on the union.** On the same two faces write $x,y$ for the variables in $U,V$ and $z=(x',y')$ for those on the other face. At each approximation their joint density $P$ relative to product reference measure has, for any $\epsilon>0$, two approximations within $\epsilon$ in $L^1$,
$$
        P_1=\sum_{i=1}^d a_i(x,y)b_i(z),\qquad
        P_2=\sum_{j=1}^d c_j(x,x')d_j(y,y').                       \tag{352}
$$
Here $d$ may depend on $\epsilon$ and the geometry but is uniform in the defining limits. Indeed cut in time for $P_1$ and in the separating spatial direction for $P_2$. In either direction keep positive empty intervals of widths $s_1,s_2$ between the two groups. Expand the transfers in those gaps in their energy bases. For each pair of indices the two matrix elements on the groups define signed densities of norm at most one, by testing against arbitrary functions bounded by one and using interval kernel domination. The coefficients in vacuum units are at most $e^{-s_1 E_i-s_2 E_j}$ since the normalising trace is at least one. Half-gap traces therefore bound the deleted tail in $L^1$ and give finitely many retained terms uniformly. In particular one can take $\sum_i\|a_i\|_1\|b_i\|_1$ bounded independently of $\epsilon$.

We detail why changing the grouping in (352) suffices. There is a partition of the $z$ space of uniformly bounded size and a function $P_0$ constant in $z$ on its parts with $\|P-P_0\|_1\le 2\epsilon$. Put $g=\sum_i\|a_i\|_1|b_i|$ and replace the reference probability on $z$ first by one with density proportional to $1+g$, dividing all three densities by this factor. The rescaled $b_i$ multiplied by $\|a_i\|_1$ are then uniformly bounded. Use a grid of mesh $\epsilon/d$ for these rescaled entries and take the resulting simple approximation to $P_1$. The change of reference depends on $z$ only and preserves the product form in $x,y$ of each fixed slice of $P_2$.

On each part choose a slice of $P_2$ whose $L^1(dx\,dy)$ distance to the corresponding value of $P_0$ is at most twice the mean distance on the part. Null parts are irrelevant. The resulting function differs from $P$ by at most $8\epsilon$ in $L^1$ and each of its finitely many values is a sum of at most $d$ products in $x,y$. In the first marginal $x$ the factors span a space of uniformly bounded dimension $D$. Choose an $L^1$ unit basis whose coordinate functionals have norm one, by maximising the absolute determinant of a basis in the unit ball in any fixed coordinates. In this basis each coefficient as a function of $(y,z)$ has $L^1$ norm at most $1+8\epsilon$, by applying the coordinate functional to the slices. Repeat the change of reference on $x$ with density proportional to one plus the sum of absolute values of the basis elements. Quantise the rescaled basis to accuracy $\epsilon/(D(1+8\epsilon))$ and do the same in $y$ on the resulting finite span. This gives, with product reference in $x,y$, a density approximation of error at most $C\epsilon$ constant on a uniformly bounded rectangular partition in $x,y$ for each $z$.

Now for any $|h_n(x,y)|\le1$ take its averages $h'_n$ on that partition in the new product reference. Then
$$
 \left|\int (h_n-h'_n)(x,y)\,f(z)\,P\right|\le C'\epsilon
                         \qquad(\|f\|_\infty\le1),                 \tag{353}
$$
where the integral uses the corresponding reference and density together. Indeed the approximating function pairs to zero and the error costs at most twice its $L^1$ norm. Take $f$ equal to the conjugate difference on the second face divided by two. After passage to the limit, for the two compressions $H,H'$ this gives
$$
             \|T(s/2)(H-H')T(s/2)\|_2^2\le C'' F(2s)\epsilon .
$$
By the first part of (351), $H'$ belongs to the multiplication algebra of $\mathcal F_U\vee\mathcal F_V$, since its number of terms is uniformly bounded at fixed $\epsilon$. Its norm is at most one. As $\epsilon\downarrow0$ the bound gives weak operator convergence to $H$ by density of the range of $T(s/2)$. This proves (351). No estimate uniform in shrinking the separation was used.

**Information across a transverse cut.** Use the geometry of (349) and let $x$ be either long direction. Let $U,V$ be two arcs in $x$ extended over the whole of the other spatial directions. Suppose the two intervening gaps each have length at least $g>0$. For finite records $A,B$ measurable respectively in $\mathcal F_U,\mathcal F_V$ on the same face,
$$
             I(A;B)\le 2\log F_x(g)-\log F_x(R),                   \tag{354}
$$
where $F_x$ is the excitation trace with $x$ as time and spatial lengths $t,\ell,R$. The bound also holds for the two arcs of the full Euclidean cylinder in the defining measures.

Indeed fix the entire fields in the two arcs, including their end faces, and integrate the two gaps. In excitation units the density with respect to the two separate arc integrals is
$$
                F_x(R)^{-1}K_{g_1}(u_+,v_-)K_{g_2}(v_+,u_-).
$$
Here $u_\pm,v_\pm$ are the endpoints and $K_s$ denotes the kernel in this direction. Put $k_s(u)=\sqrt{K_s(u,u)}$. By cutting each gap in half its kernel is bounded by the product of the two $k_s$. The product majorant separates the two arcs. Its normaliser on an arc of length $a$, before the factor $F_x(R)^{-1}$, is at most
$$
         \langle k_{g_2},T_x(a)k_{g_1}\rangle
                   \le \sqrt{F_x(g_1)F_x(g_2)}\le F_x(g).
$$
For rounded lengths one can use equal shorter halves and the contraction on the remaining interval. Normalise each arc separately. Relative entropy against this product dominates mutual information and is bounded by the logarithm of the density bound, giving (354).

To pass to the sigma fields it suffices to realise jointly finitely many compressed real functions with their law under $\mu$. For each use the mean of $m$ copies of its representative in a short time interval about the face at distinct times, keeping the times distinct between functions. In each fixed joint moment the repeated indices cost $O(1/m)$ by boundedness. For the other terms first take the defining limit with distinct times, then shrink the interval at fixed $m$. Positive-gap composition followed by strong continuity gives the trace against $\rho$ of the product of the compressed functions. This is their ordinary moment under $\mu$. Let $m\to\infty$. Compactness of the ranges gives convergence in law. Partition with null boundaries and approximate arbitrary events in the generated sigma fields in probability. All records are finite, so their entropies converge. This also gives the argument for real $t$ by first taking compatible time periods tending to $t$, since the trace is continuous at positive time and the same spatial transfer matrices are used.

On the selected scales the right side of (354) is at most
$$
                       C_A b_t R/g,\qquad t\le g\le R/2,            \tag{355}
$$
for sufficiently large $R$ at fixed $t$. Indeed by (299),
$$
 \log F_x(g)
  =g t\ell R[p(g,t,\ell,R)-p(\infty,t,\ell,R)]
  \le \frac{t^3\ell R}{g}\,p(t,t,\ell,R).
$$
Use $\ell\ge t$ and send the last period to infinity to bound $t^4p(t,t,\ell,R)$ by $C_3(t)+o_R(1)$. By (300), $C_3(t)=O(b_t)$ on these scales. For a positive limit of $b_t$ use boundedness of $C_2$. For a zero limit use the exponential convolution preceding (329a), which bounds $C_2(u)$ for $1\le u\le t$ by $b_t+o(b_t^3)(t/u)^{1/4}$. Integrate against $(u/t)^2\,du/u$ and use $t^{-2}=o(b_t)$ from the choice of scales.

**Exactly static labels.** Consider the sigma field generated by all the events on the time face which belong to some $\mathcal F_U$ with $x$ width at most $R/4$ and whose multipliers commute with the time evolution. On the scales of (349) its entropy, the supremum of the entropies of finite partitions, satisfies
$$
                            H_{\rm static}\le C_A b_t .             \tag{356}
$$
Indeed each such projection and all its spatial translates commute with each other as multiplication operators. They preserve each finite-dimensional energy eigenspace. On that space the commuting family of projections is finite by simultaneous diagonalisation. Strong continuity of translations makes the orbit constant on every eigenspace. Thus every event can be moved into either of two fixed opposite arcs of width $R/3$ without changing it. Both sigma fields therefore contain the entire generated field modulo null sets. Use the same finite partition in both arcs in (354) with $g=R/6$. This proves (356), including labels whose definitions originally used different regions. One can include both long directions by subadditivity.

**Labels confined to the cuts.** Fix any $x_0$. Every bounded multiplier $B$ in
$$
                 \bigcap_{\epsilon>0}\mathcal F_{|x-x_0|<\epsilon}
$$
commutes with the Hamiltonian. Thus (356) applies to the joint information on any number of such cuts. For the locality assertion needed here use just the $x$ cut in the proof following (350). The letters may extend over both other spatial periods since only translation in $x$ is needed for density. The clearance loss is just the width of the support when using bounded time-face functions. There is no square to enclose.

For a self-adjoint $B$ put
$$
 c(s,y)=\operatorname{Tr}\rho[B,e^{isH+iyQ}B e^{-isH-iyQ}],
$$
where $H,Q$ use the units of (335). This is continuous and $c(0,0)=0$. For $|s|$ small the support in $y$ has length at most $4|s|$ on the circle of length $R/t$. Indeed for circular distance greater than $2|s|$ use cuts midway between the two locations and take the supporting intervals sufficiently narrow. Every spatial Fourier coefficient $c_p(s)$ with Haar probability is therefore $o(|s|)$ at fixed periods. On the other hand, for $\tau>0$,
$$
 \frac1{\tau^2}\int_0^\tau\Im c_p(s)\,ds
   =\sum_{Q_j-Q_i=p}(\rho_i-\rho_j)|B_{ji}|^2
                   \frac{1-\cos(\tau\omega)}{\tau^2\omega},
                  \qquad \omega=H_j-H_i ,
$$
with zero at $\omega=0$. The undifferentiated series is absolutely summable. All terms on the right are nonnegative. Fatou's lemma gives $B_{ji}=0$ for every nonzero $\omega$ by letting $\tau\downarrow0$. Take real and imaginary parts for general multipliers.

Consequently the extensive information in (350) cannot be stored in labels confined to individual separating planes. This does not imply that the two open sides generate the full sigma field when a gap between them shrinks to zero. A variable requiring joint access to both sides need not be measurable on the separating plane.

## Operators on a time face

The preceding result about a cut extends beyond multiplication operators. Work in the full transfer space at fixed periods and use one transverse coordinate $x$ of period $R$. Before compression, group the links of a single time face into two tensor factors according to a partition in $x$. Assign links at the endpoints consistently, for instance by midpoints. All strict inclusions below leave a positive margin. Denote by $\mathcal N(I)$ the von Neumann algebra generated by compressions of uniformly bounded families acting on the factor for an arc strictly inside $I$. Use the energy-space embedding into the ultraproduct of the full single-face spaces, with gauge projection included in the transfer. Compression is taken on the whole continuum transfer space. In particular $\mathcal N(I)$ contains the corresponding multiplication algebra.

**Changing transfer direction.** Let $A$ be a contraction acting on the time face inside an $x$ interval of width $d$. In the $x$ transfer of the cylinder it defines an interval operator $K_A$ with
$$
                        \|K_A\|\le1,\qquad K_1=T_x(d)               \tag{357}
$$
in excitation units. The same bound applies to a finite sequence of such contractions on distinct time faces in that interval. We verify it before taking the limit. Split the time face at an insertion and pair the two sets of interior link variables by the operator instead of the identity, keeping the usual half weights on each side. The exterior variables are identified. Plaquettes touching the support are inside the $x$ interval by the margin, so the two $x$ boundaries are unchanged. First do this for finite rank contractions on the interior factors. Reflect the interval in $x$ and conjugate the pairings, obtaining the adjoint interval kernel. Assemble $2k$ alternating intervals around the $x$ circle. In the original time direction each occupied face carries a tensor product of contractions on disjoint factors. Hölder in the time gaps therefore bounds the integral by the unmarked integral on this longer circle. In the $x$ direction this gives
$$
       \operatorname{Tr}(K_A^*K_A)^k\le F_x(2kd).
$$
The vacuum factor in $x$ is the same per unit length in every copy. At fixed approximation let $k\to\infty$ to get (357). Arbitrary contractions follow by strong approximation with finite rank contractions on each indicated factor. In the folded integral a difference has squared Hilbert–Schmidt norm given by a time trace with the difference and its reflected conjugate on separate factors. This tends to zero by bounded strong convergence against the positive-gap trace class products. This argument uses no commutation of the contractions with the gauge projection.

**Commutation after compression.** For arcs $I,J$ with both intervening gaps positive,
$$
       [\,\mathcal N(I), e^{iuH_R}\mathcal N(J)e^{-iuH_R}\,]=0
               \quad\text{if } |u|<\operatorname{dist}(I,J).      \tag{358}
$$
Here $u$ is physical time. For individual compressions use two insertions in each arc on a time circle of length $2s$. At time zero put $A$ in $I$ and at time $z$ put $B$ in $J$. Put $A',B'$ in the same respective arcs at $s,s+\epsilon+z$, where $0<\epsilon<s/2$. Start with small real $z$ of either sign and move both $J$ insertions together. In the $x$ transfer the two occupied intervals have the bounds (357). The motion is tangential translation by $z$ in the interval containing $B,B'$. The two free gaps give a common continuation to $|\Im z|$ less than either gap, by the momentum bound before (250) with arbitrarily small $\eta$. Indeed insert energy bases across the two gaps and bound the phase at complex $z$ by $\exp(|\Im z|(|p_i|+|p_j|))$. The shorter heat traces give local normal convergence. This constructs the continuation from the limiting real displacements on the compatible dense group, using the same vacuum ratios as in (351).

In the original transfer the two cyclic orders are holomorphic for $0<\Re z$ and $-\epsilon<\Re z<0$ near the crossing. Both agree with this continuation. At $z=iu$ take strong boundary values between the remaining positive heat gaps. Thus the difference between $AB(u)$ and $B(u)A$ pairs to zero in the trace against the second pair in the order $A',B'$, where $B(u)$ denotes the translated operator up to the choice of sign of $u$. Send $\epsilon\downarrow0$. Taking $-\epsilon$ for the initial offset of the second pair gives the reversed order there. With $A',B'$ the adjoints, subtraction gives
$$
 \|T(s/2)[A,B(u)]T(s/2)\|_2^2=0.
$$
All operators here are the compressed ones. Exterior heat has dense range and the commutation passes to the generated algebras. At $u=0$ simultaneous shifts of the two $J$ entries as in (351) also prove that the compression of a disjoint product is the product of the compressions.

**Removing one cut.** Write $I_d$ for the open arc of width $d$ about $x_0$ and define
$$
             \mathcal Z=\bigcap_{d>0}\mathcal N(I_d),\qquad
             \mathcal M=\bigvee_{d>0}\mathcal N((\overline{I_d})^c)
$$
using $0<d<R/2$. Then
$$
              \mathcal Z\ \text{is abelian},\qquad
              \mathcal M=\mathcal Z',\qquad
              [\mathcal Z,H_R]=0 .                                \tag{359}
$$
In particular on each atom of $\mathcal Z$ the increasing union of the algebras avoiding the cut generates every bounded operator.

The commutator proof after (356) uses only (358) and continuity, so it applies to every self-adjoint element of $\mathcal Z$. Distinct translates of the cut algebra commute by (358) and the same holds at coincidence by strong continuity. Translation of the algebras follows first on the dense group from the joint momentum labels and then with arbitrarily small enlargements of the arcs by strong continuity. As for (356) the finite energy eigenspaces imply that translation in $x$ fixes $\mathcal Z$ pointwise. Thus $\mathcal Z$ is independent of $x_0$ and commutes with every algebra on a proper arc. It is atomic since its representations on the finite-dimensional energy eigenspaces together are faithful.

For the converse inclusion fix $d$. Every projection in $\mathcal N(I_d)'$ lifts to a projection acting outside $I_{d/2}$ and reducing the embedded transfer space. Indeed take the full tensor factors of the single face inside and outside $I_{d/2}$. The two factors are separable infinite-dimensional spaces and can be identified as conjugates, giving the standard representation on Hilbert–Schmidt operators. Their bounded families have mutually commuting strong closures which are each other's commutants by [the ultraproduct argument of the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1450). The compression of the inside algebra is contained in $\mathcal N(I_d)$. For a projection commuting with this compression use the projection onto the span generated from its range by the inside algebra, exactly as in the reducing lift there. Hence $\mathcal N(I_d)'\subset\mathcal N((\overline{I_{d/3}})^c)$. Taking the join gives (359).

The lift works simultaneously for any finite partition by projections. The generated ranges are orthogonal, since the given projections commute with all the compressions. Add the unused orthogonal complement to one range and lift a self-adjoint sum with distinct real coefficients by bounded self-adjoint approximants. On the embedded space take disjoint spectral windows about the coefficients, assigning the remainder to one window. On each target eigenvector the error is bounded by the approximation error divided by the distance to the other windows. Diagonalising on a countable basis gives a partition at the approximating faces with the required reductions.

**Entropy at the cut.** On the same scales as (356),
$$
                    H_\rho(\mathcal Z)\le S(\rho_x)
                      \le 2\log F_x(R/2)\le C_A b_t ,             \tag{360}
$$
where $\rho_x=T_x(R)/F_x(R)$. Thus the Shannon entropy of the sector probabilities is bounded independently of the transverse area.

To prove the first inequality, take a finite partition $P_i$ in $\mathcal Z$. By commutation with all operators outside a smaller arc, the simultaneous lift just proved, with the two sides interchanged, gives projections $A_i$ supported strictly inside $I_d$ for every $d>0$. Take the $x$ transfer of these insertions with the physical time circle of length $t$. At fixed $d$ take common limits on finite energy spaces and then weak limits as $d\downarrow0$, denoted by $B_i$. One can fix the transfer eigenbases in the $x$ direction independently of $d$. By (357) the sum of these limits is one, and every signed sum is contractive. For the latter statement apply (357) directly to the same signed sum of the disjoint projections on the time face. In particular $\|1-2B_i\|\le1$.

Insert one copy and then a second copy translated by half the $x$ period. The product rule after (358) and invariance give the same expectation $\pi_i=\operatorname{Tr}(\rho P_i)$ in both cases. In the $x$ transfer leave the intervals of lengths $R-d$ or $R/2-d$ free, respectively. Their heat tails justify passage to both limits, so
$$
         \pi_i=\operatorname{Tr}\rho_x B_i
               =\operatorname{Tr}\sqrt{\rho_x} B_i\sqrt{\rho_x} B_i .
$$
Put $D_i=1-2B_i$. It follows that
$$
  1=\Re\operatorname{Tr}\sqrt{\rho_x}D_i\sqrt{\rho_x}D_i
       \le\sum_{a,b}\sqrt{p_a p_b}\,|(D_i)_{ab}|^2
       \le\tfrac12\operatorname{Tr}\rho_x(D_i^*D_i+D_iD_i^*)\le1
$$
in a basis diagonalising $\rho_x$ with eigenvalues $p_a>0$. Equality gives $D_i=D_i^*$, commutation with $\rho_x$ and unitarity. Thus the $B_i$ are projections commuting with $\rho_x$ and summing to one. Their Shannon entropy is at most $S(\rho_x)$ by simultaneous diagonalisation. Take the supremum over partitions. The second inequality of (360) follows by Jensen on the eigenvalues of $\rho_x$, and the last by (355).

In particular take the atoms $z$ of $\mathcal Z$ with probabilities $\pi_z=\operatorname{Tr}\rho z$. Since $\rho$ commutes with the atoms, the mean entropy of the states $z\rho z/\pi_z$ is $S(\rho)-H_\rho(\mathcal Z)$. Within each atom all these degrees of freedom are available in (359). The result allows operators extending almost all the way around the circle.

## Several cuts

In fact the algebra in (359) is generated by operations in arbitrarily short arcs, extending without restriction in the other two directions. We first treat positive separations. For a finite union of open arcs define $\mathcal N$ as before, allowing joint operators on the links in the union. For disjoint arcs $I_j$ with disjoint closures we claim
$$
            \mathcal N\Big(\bigcup_j I_j\Big)=\bigvee_j\mathcal N(I_j).
                                                                    \tag{361}
$$
An operator on a tensor product of two factors may require arbitrarily many products to approximate, so taking the compression of a product does not by itself prove (361).

**Two separated groups.** Partition the arcs into two consecutive groups around the circle. Use enclosing intervals $L,M$ separated by gaps $g_1,g_2>0$, with all supports strictly inside. In this paragraph $A,B$ denote the actual two sets of supported links on a single time face. Fix a time circle of length $2s$. We show, before passage to the limit, that for suitable probability densities $\tau_A,\tau_B$ on the two Hilbert spaces and any joint contraction $D$ on $A,B$,
$$
  \|T(s/2)D T(s/2)\|_2
   \le C_s\|(\tau_A^{1/4}\otimes\tau_B^{1/4})
                   D(\tau_A^{1/4}\otimes\tau_B^{1/4})\|_{\rm op,2}.
                                                                    \tag{362}
$$
The last norm is the largest Schmidt coefficient in the tensor product of the two Hilbert–Schmidt spaces. The constant may depend on the geometry but is uniform in the defining limits. Use even compatible subdivisions for the half times and take the enclosing widths and extra margins below from the dense compatible lengths.

Identify the normalised kernel $T(s)/\sqrt{F(2s)}$ with a unit vector in the tensor product of the time-face space and its conjugate. Its expectation of $D\otimes\overline D$ is the square on the left of (362) divided by $F(2s)$. Here the overline denotes the conjugate operator. For $Y$ on the doubled $A$ space form the $x$ interval matrix $L(Y)$ by inserting $C,E^*$ on opposite time faces for $Y=C\otimes\overline E$, extended linearly. Reserve equal extra empty margins $h>0$ at both ends of $L$, with $2h<\min(g_1,g_2)$. Write $\widetilde L(Y)=T_x(h)L(Y)T_x(h)$.

Reflect this enlarged interval to make an $x$ period twice its width. Write $\omega_L$ for the state of the normalised time kernel on this new box and $\widehat Z$ for the reflected complex conjugate of an operator $Z$ on the doubled $A$ space. The folded integral gives
$$
 \operatorname{Tr}\widetilde L(Z)^*\widetilde L(Y)
         = F_x(2|L|+4h)\,\omega_L(Y\widehat Z).                    \tag{363}
$$
Indeed for products the two time faces carry the disjoint products of the original and reflected entries. Contracting the reflected interval in $x$ gives the adjoint. Extend by sesquilinearity. Use finite sums of products first.

The reduced density of $\omega_L$ on the doubled $A$ space is bounded above by $C_s \tau_A\otimes\overline{\tau_A}$ for some probability density $\tau_A$. In the eigenbasis of the time transfer on this box the vector has Schmidt coefficients $\lambda_j=e^{-s E_j}/\sqrt{F(2s)}$. With $D_0$ diagonal of entries $\sqrt{\lambda_j}$, its rank-one projection is bounded by $(\sum_j\lambda_j)D_0\otimes\overline{D_0}$ by Cauchy–Schwarz on the Schmidt expansion. Both sums $\sum_j\lambda_j$ and $\operatorname{Tr}D_0$ are uniformly bounded by shorter time traces. Take the normalised marginal of $D_0$ on $A$ as $\tau_A$. The same bound holds on the mirror by reflection and conjugation.

Put $W=\tau_A\otimes\overline{\tau_A}$. Since the two regions commute, Cauchy–Schwarz in (363) bounds $|\omega_L(Y\widehat Z)|$ by both
$$
 C_s\|W^{1/2}Y\|_2\|Z W^{1/2}\|_2,\qquad
 C_s\|Y W^{1/2}\|_2\|W^{1/2}Z\|_2 .
$$
Interpolation gives
$$
             \|\widetilde L(Y)\|_2\le C_s\|W^{1/4}Y W^{1/4}\|_2 .
$$
Indeed on finite positive spectral subspaces apply the three-lines theorem to the pairing at $W^{-z/2}Y W^{-(1-z)/2}$ and $W^{-(1-\bar z)/2}Z W^{-\bar z/2}$ for $0\le\Re z\le1$. The two bounds handle the opposite edges. Kernel rows and columns drop out by the same bounds. Exhaustion is legitimate by strong approximation on the doubled factors, since (363) controls the squared error by the two marginal norms.

Use the same construction for $M$. The remaining two $x$ gaps have positive lengths $g_i-2h$. Expand their transfers in energy bases. Every pair of indices gives a product of two linear functionals on the doubled Hilbert–Schmidt spaces with the indicated weights, each of norm at most $C_s$. The coefficients have uniformly bounded absolute sum by the two gap traces. The denominators in excitation units are at least one. Regroup $D\otimes\overline D$ according to $A$ and $B$. After weighting, its largest Schmidt coefficient is the square of the norm on the right of (362), by multiplying the two Schmidt expansions. This proves (362), first for finite sums of products and then for all $D$ by bounded strong-star approximation with finite product projections. The weighted Hilbert–Schmidt norms converge by Schatten Hölder and finite rank truncation of the weights.

**Recovering operators from (362).** Put $h_D=(\tau_A^{1/4}\otimes\tau_B^{1/4})D(\tau_A^{1/4}\otimes\tau_B^{1/4})$. Its Hilbert–Schmidt norm is at most one. Keep the Schmidt coefficients $s_j\ge N^{-1/2}$ of $h_D$, at most $N$ terms. Each unit Schmidt vector on $A$ with coefficient $s_j$ is $\tau_A^{1/4}D_j\tau_A^{1/4}$ for an operator of norm at most $1/s_j$. Indeed contract $D$ against the functional on $B$ given by the paired unit vector with the two weights $\tau_B^{1/4}$, and divide by $s_j$. Schatten Hölder bounds the functional norm by one. Treat the other factor in the same way. Thus the retained sum is $h_{D_N}$ for a sum of at most $N$ products with $\|D_N\|\le N^{3/2}$. For self-adjoint $D$ take the self-adjoint part of $D_N$, retaining the same error bound by the triangle inequality.

Pass to the limit at each $N$. Write $D,D_N$ also for the compressions. By (358) and the product rule the approximants belong to the join for the two groups. We have
$$
             \|T(s/2)(D-D_N)T(s/2)\|_2\le C_s N^{-1/2}.             \tag{364}
$$
One can use arbitrarily small fixed $s>0$ here, choosing the approximants separately for each $s$. To control the growing norms, average the real-time translates of $D_N$ against the convolution of $m=\lceil 5\log N\rceil$ uniform probabilities on $[-a/m,a/m]$, with $a>0$ strictly within the clearances of the original supports in their arcs. Each translated factor still belongs to the corresponding algebra. For a single arc this follows from (358) and the reducing lift applied to the exterior of a slightly enlarged support inside the arc. For several arcs use induction on the number of arcs, applying (361) for the smaller groups first to strictly smaller arcs. Denote the resulting self-adjoint average by $V_N$.

On input energies at most $E_0$ the output above $L=E_0+2m/a$ has norm tending to zero, since each input eigenvector has there the multiplier $\operatorname{sinc}^m(a(E-E_i)/m)$ of modulus at most $2^{-m}$ and $\|D_N\|\le N^{3/2}$. On output below $L$ the averaged error against the same average of $D$ is bounded by $C_s e^{s(L+E_0)/2}N^{-1/2}$ by (364). Choose $s<a/20$. The averages of $D$ converge strongly to $D$ since the variances of the time shifts tend to zero. Hence $V_N$ converges to $D$ on the bounded-energy core. The resolvents $(V_N+i)^{-1}$ converge strongly to $(D+i)^{-1}$ by applying them first to $(D+i)$ of this core and using their uniform bound. This proves membership in the join by the spectral theorem. Taking real and imaginary parts and inducting proves (361).

**Normality for separated arcs.** For fixed disjoint closures multiplication defines a normal surjective homomorphism
$$
           \overline{\bigotimes}_{j=1}^k\mathcal N(I_j)
                     \longrightarrow \bigvee_j\mathcal N(I_j) .     \tag{365}
$$
Here the tensor product is spatial. The map may have a kernel, since the factors can share $\mathcal Z$.

To see this, consider $\Phi(a_1,\ldots,a_k)=\operatorname{Tr}\rho a_1\cdots a_k$ on the unit balls. Choose bounded reducing lifts supported in slightly larger arcs with positive gaps remaining. They exist by (358) and the reducing lift applied to the complementary tensor factor. A common norm bound two suffices, by treating the real and imaginary parts separately using spectral step approximations and the simultaneous projection lift, or its norm-closed compression image. The lifts need not be chosen linearly.

For every $r$ the function $\Phi$ on these balls is uniformly approximable by $r$ products of bounded scalar functions, with error $O_m(r^{-m})$ for every fixed $m$. Indeed expand the $k$ spatial heat gaps exactly as in (352), now applying (357) to each interval. There is a single term for each tuple of gap eigenvectors. The scalar matrix entries have uniformly bounded modulus. The coefficient products of heat weights have bounded sums of every positive power by the gap traces, with the common normalising denominator at least one. Ordering by decreasing coefficient gives the asserted tails. Pass the finitely many functions to the common ultralimit.

We justify the passage to normal functionals. For any one position the slices obtained by fixing all other entries are in the predual of that algebra. As functions on its unit ball they are within $\epsilon_r=O_m(r^{-m})$ of a subspace of dimension at most $r$. They are therefore within $(1+2r)\epsilon_r$ of the span of at most $r$ of the actual slices. Indeed choose a basis among their approximants with determinant at least half the supremum in their span. Each approximant has coefficients of modulus at most two in this basis by Cramer's rule. Replace the basis by its original slices.

Project the predual onto this latter span with norm at most $r$ by the unit basis construction of (352) and Hahn–Banach. The adjoint is a normal map $P_j$ on the algebra of rank at most $r$. Inserting $P_j$ in each position changes $\Phi$ by $O_m(r^{-m})$ for every $m$, by telescoping with at most polynomial losses in $r$. The resulting forms are finite sums of products of normal functionals. Their differences at successive dyadic $r$ are summable in the predual norm on the spatial tensor product. Indeed in each position the old and new spans together have dimension at most $3r$. Expand in unit bases with norm-one coordinate functionals. Each coefficient is bounded by the supremum of the difference on the unit balls, since those coordinate functionals extend to evaluations at elements of the unit balls. There are at most $(3r)^k$ terms.

This gives a normal state on the spatial tensor product, positive by its values on algebraic squares and bounded strong density. Its cyclic representation is normal since all the vector functionals on the dense cyclic span are normal. On the algebraic tensor product this representation identifies with multiplication in the cyclic representation of the join for $\rho$, by equality of the inner products. The latter representation is faithful and normal by faithfulness of $\rho$. The image of the normal homomorphism is weakly closed and contains each factor, proving (365).

**Fixed widths.** Fix any finite set $F$ of points on the $x$ circle. Write $U_d$ for the union of their open radius-$d$ neighbourhoods. Then
$$
           \bigcap_{d>0}\mathcal N(U_d)=\mathcal Z,\qquad
           \bigvee_{d>0}\mathcal N((\overline U_d)^c)=\mathcal Z'. \tag{366}
$$
Use only sufficiently small $d$ with disjoint closures. In (365) take a fixed such outer family. For an element in the unit ball of the intersection, (361) and normality give a contractive preimage in each of the smaller tensor products. Indeed the image of each smaller tensor product is the join of its factors, and a von Neumann algebra quotient by a central summand allows contractive lifting. A weak-star cluster point as $d\downarrow0$ is still a preimage and belongs to their intersection. In each position the normal slices therefore belong to the single-point algebra $\mathcal Z$ by (359). Equivalently the preimage commutes with the commutant of $\mathcal Z$ in each tensor factor. Since $\mathcal Z$ is atomic abelian this makes it scalar on each tensor product of its atom spaces. Its image belongs to $\mathcal Z$. The opposite inclusion is immediate. For the second equality apply the reducing lift to the complementary factors of $U_d$ exactly as in (359), then take the join.

By choosing the points sufficiently close and using (361) on the complement, for every $a>0$ we conclude
$$
           \bigvee_{|I|<a}\mathcal N(I)=\mathcal Z'.               \tag{367}
$$
In particular every energy eigenbasis chosen within the atoms of $\mathcal Z$ has its rank-one projections in the algebra generated by operations of arbitrarily small width in $x$. The global measurement of that basis can use products across the whole circle. Equation (367) does not bound the information recoverable by separate measurements in the individual arcs.

## Information on opposite strips

Use the normalised time kernel $\sqrt\rho$ as a unit vector on the transfer space and its conjugate. For an arc $I$ of length $u$ in one long direction, let $G(u)$ be the supremum of the quantum mutual information between finite-dimensional outputs of separate channels on $\mathcal N(I)$ and its conjugate. Thus in the Heisenberg picture the two maps are unital completely positive maps from matrix algebras into the indicated algebras. The other two directions in the face are unrestricted.

Write $S=S(\rho)$ and use the scales and order of limits of (349). There is a constant $C_A$, locally bounded in $A=\ell/t$, such that for every fixed sufficiently large $m$,
$$
       \limsup_{t\to\infty}\limsup_{R\to\infty}
       \left|\frac{G(mt)}{b_t R/t}-\frac{4m}{A}\right|\le C_A .
                                                                    \tag{368}
$$
In particular the error is independent of $m$. This localises the leading quantum information in one direction. The measurements in (348) have classical outputs and a further restriction on support.

**Separated arcs on both copies.** Work first in the transfers defining the limit. Group the two copies of each spatial region together. For two such groups in separated $x$ intervals with free gaps $g_1,g_2$,
$$
       I_{\rm q}(L;M)\le
            2\log F_x(g_1/2)+2\log F_x(g_2/2)-\log F_x(R).        \tag{369}
$$
The gaps here may be shortened to leave strict clearances. The bound also applies after discarding any of the degrees of freedom within the groups.

Indeed the interval map $Y\mapsto L(Y)$ used in (363) is contractive in operator norm even for a joint operator on both copies. For a finite sum of products reflect the interval and repeat the pair $k$ times. As in (363) the time expression is the expectation of the tensor product of the $2k$ disjoint operators in the normalised time kernel on the longer box. Hence
$$
         \operatorname{Tr}(L(Y)^*L(Y))^k
                 \le F_x(2k|L|)\|Y\|^{2k}.
$$
Take $k\to\infty$ at fixed approximation. Finite-dimensional product compressions suffice in the following argument. Expand the two spatial transfers in the gaps. On any finite output spaces the density on $L,M$ has the form
$$
          D=\sum_{ij} c_{ij} X_{ij}\otimes Y_{ij},\qquad
          c_{ij}=\frac{e^{-g_1E_i-g_2E_j}}{F_x(R)},\qquad
          \|X_{ij}\|_1,\|Y_{ij}\|_1\le1 .
$$
The trace norm bounds follow by duality from contractivity and the unital completely positive output maps. For a general such decomposition let $a=\sum\sqrt{c_{ij}}$ and put $U=\sum\sqrt{c_{ij}}|X_{ij}|$, $V=\sum\sqrt{c_{ij}}|Y_{ij}|$, defining $U',V'$ with the adjoints. Polar decomposition and Cauchy–Schwarz give
$$
           D\le (U\otimes V+U'\otimes V')/2 .
$$
Normalise $U+U'$ and $V+V'$ to density matrices. By operator monotonicity of the logarithm the relative entropy against this product is at most $\log(2a^2)$. It dominates the mutual information. Apply the same argument to arbitrarily many tensor copies, with $a$ raised to the corresponding power. Additivity removes the factor two, proving (369).

In these approximations we use the entropy identities for finite regions. For clarity the local entropies at fixed approximation are finite. The heat vector is smooth in finitely many compact group variables. Each marginal has finite expectation of the sum of the positive group Laplacians, which has a finite heat trace at positive time by the character decomposition. The Gibbs inequality gives finite entropy. One may pass from finite output spaces by keeping increasing spectral projections of each marginal and erasing the remainder. The entropy of the discarded environment is bounded by the binary entropy of the tail weight plus that weight times the entropy of the normalised tail. This tends to zero. The chain rule and the triangle inequality for entropy bound the loss of mutual information by twice this quantity on each side.

**Deleting the gaps.** In a pure state on two copies of a circle write $D_U$ for both copies of a set $U$ and $U_1,U_2$ for its separate copies. Put
$$
       f(U)=I_{\rm q}(U_1;\mathrm{all}_2),\qquad
       G_{\rm fin}(U)=I_{\rm q}(U_1;U_2).
$$
The two marginals in our state are conjugate, so $f$ is unchanged on exchanging copies. If $E$ is removed and $C=E^c$, then
$$
          2S-2 f(E)\le G_{\rm fin}(C)\le 2S .                      \tag{370}
$$
Indeed purity gives $f(E)=S+S(E_1)-S(C_1)$ and $G_{\rm fin}(C)=2S-2 f(E)+G_{\rm fin}(E)$. Here and in the next calculation $S$ denotes the entropy at the given approximation.

For disjoint sets $U_j$ write $J=\bigcup U_j$. Expanding the entropies gives
$$
 \begin{aligned}
 \sum_j f(U_j)&\le 2S+\mathcal T((U_j)_1),\\
 G_{\rm fin}(J)-\mathcal T(D_{U_j})&\le\sum_j G_{\rm fin}(U_j)
                 \le 2S+\mathcal T((U_j)_1)+\mathcal T((U_j)_2),
 \end{aligned}                                                     \tag{371}
$$
where $\mathcal T(V_j)=\sum_j S(V_j)-S(\bigcup V_j)$. The first inequality uses subadditivity conditional on the second copy and the second line drops nonnegative total correlations. If the sets are arcs separated by gaps of width at least $h$, each total correlation costs at most their number times
$$
                           Q(h)=4\log F_x(h/4).
$$
Indeed in the chain rule enclose all the previous arcs in the complementary arc leaving gaps at least $h/2$ from the current one. Apply (369). Grouping the arcs can only decrease the total correlation by subadditivity.

Divide the circle into $N$ consecutive intervals of length $2kh$, for an integer $k\ge3$. Let $E$ consist of the first $h$ in each interval. Its $k$ translates by $0,2h,\ldots,2(k-1)h$ consist in total of $Nk$ separated arcs. Thus $f(E)\le2S/k+NQ(h)$ by (371) and translation invariance. The complement consists of $N$ arcs of length $(2k-1)h$ separated by $h$. By (370) and (371),
$$
    (2-4/k)S/N-3Q(h)\le G_{\rm fin}((2k-1)h)
                          \le 2S/N+2Q(h).                         \tag{372}
$$
If the counts do not divide, take the largest common integral width fitting $2kN$ pieces and leave the excess in the last complementary arc. The translates of $E$ still have identical information. The lower bound in (372) then applies to the largest complementary width by monotonicity, and the upper to the smallest. At fixed $k,N$ both widths converge to the indicated one.

**Passage to the local algebras.** Denote the value on the approximating face by $G_n(I)$ and the common ultralimit by $\lim_\omega$. At fixed physical periods, for strict inclusions with free margins $I_-\Subset I\Subset I_+$,
$$
                G(|I_-|)\le\lim_\omega G_n(I)\le G(|I_+|).          \tag{373}
$$
We give the argument for both inequalities because a bound on the full entropy alone does not imply continuity of local mutual information.

First a finite output map into $\mathcal N(I_-)$ lifts to unital completely positive maps on the approximating factors in $I$. Indeed the image of the reducing lifts on these factors contains $\mathcal N(I_-)$ by (358) and the argument of (359). Lift the positive matrix of images of matrix units by lifting its square root entrywise and multiplying by the adjoint. For the sum $S_0$ of its diagonal entries, conjugate the matrix by $\max(1,S_0)^{-1/2}$ on each entry and add the remaining positive deficit to one diagonal entry. This preserves the compression since $S_0$ acts as one on the embedded space. The resulting matrices give unital completely positive maps at every approximation. The joint output densities converge entrywise by truncating the heat vector in energy, since each copy has bounded operators. Continuity on the fixed output spaces gives the first inequality.

For the reverse bound choose an arc $J$ strictly between $I$ and $I_+$ and an arc $L$ separated from $J$ which contains the exterior of a slightly smaller arc than $I_+$. There is a normal unital completely positive map
$$
         \Psi\colon\mathcal B(\mathcal H)\longrightarrow
           \mathcal N(I_+),\qquad \Psi|_{\mathcal N(J)}=\mathrm{id}
                                                                    \tag{374}
$$
on the full transfer Hilbert space $\mathcal H$. Indeed (365) represents the spatial product of $\mathcal N(J)$ and $\mathcal N(L)$ normally on $\mathcal H$. It therefore has an intertwining isometry $V$ into an amplification of its defining tensor representation. To see this, decompose the representation into cyclic summands. A normal cyclic functional is dominated by a sum of vector functionals in the defining representation, by taking the positive part of a self-adjoint trace class representative of the functional. The cyclic representation embeds in that for the dominating sum by the polar decomposition of the intertwining contraction taking its cyclic vector to the target vector. Taking direct sums gives $V$. Now $\Psi(D)=V^*(D\otimes1\otimes1)V$ fixes $\mathcal N(J)$ and commutes with $\mathcal N(L)$. The reducing lift in (359) places this commutant in $\mathcal N(I_+)$.

For each approximating operator $D_n$ on $I$ let $C_n(D_n)$ be its compression to the matched energy basis, regarded as a unital completely positive map to $\mathcal B(\mathcal H)$. Match increasing initial segments tending to the entire basis along the ultralimit and fill the unused summand by a scalar state. Uniformly on the unit ball, in every fixed finite energy block,
$$
                  C_n(D_n)-\Psi(C_n(D_n))\longrightarrow0
                       \quad\text{along }\omega .                  \tag{375}
$$
Otherwise choose a violating family. Its weak operator ultralimit after compression is in $\mathcal N(J)$ by definition, and normality of $\Psi$ on bounded sets gives a contradiction.

Here is a uniform entropy estimate for using (375). For two channels on an input of dimension $d$, an error $\delta$ in trace norm on their normalised Choi matrices allows them to be made equal by adding $O(d\delta)$ times other channels and dividing by the common new mass. Indeed use the positive and negative parts of the difference. Their input marginals coincide, and adding the same positive matrix to both completes the marginal to $\delta$ times the identity. Mixing with probability $p$ changes mutual information from its weighted mean by at most the binary entropy $h_2(p)$, by adjoining the mixing label and using the chain rule. For outputs from a pure bipartite input of Schmidt rank $d$ every term has mutual information at most $2\log d$ by data processing. Hence the replacement error tends to zero for fixed $d$, independently of output dimensions. On a fixed input block (375) gives vanishing Choi error after any output map, by trace norm duality for each of the $d^2$ entries.

It remains to justify the finite input truncation uniformly. Drop a tail of Schmidt probability $p$ in the heat vector and renormalise. The difference of the two pure densities has positive and negative parts of trace $\sqrt p$, each on a unit vector in the span of the normalised head and tail. The entanglement entropy of either vector is at most $\log 2+S_{\rm head}+S_{\rm tail}$ by disjoint Schmidt supports. Use the same mixing argument on the input densities. The entropy error tends to zero since
$$
 \sqrt p\,S_{\rm tail}\le
       \sum_{\rm tail}\sqrt{p_i}\log(1/p_i)\longrightarrow0
$$
by the shorter heat traces, and $S_{\rm head}$ stays bounded. The analogous bound holds in the approximations, with the same tail control. On any fixed retained block the pure densities converge in trace norm, and the mixing estimate there again applies. Thus the two approximating output channels, composed with $C_n$ and then $\Psi$ on each copy in the Heisenberg picture, reproduce their mutual information up to a vanishing error. This proves (373).

Take $N=\lfloor R/(16kt)\rfloor$ and $h=R/(2kN)$, so $h/t\to8$ at fixed $t,k$. The ordinary entropy passes to the limit by the heat tails. By (355) the limiting $Q(h)$ is at most $C_A b_t R/t$. Inserting (349) in (372) gives $4(2k-1)h/(At)+O_A(1)$ after division by $b_t R/t$ in the ordered limits, with the error independent of $k$. For a prescribed large $m$ apply (373) using the two nearest lengths strictly bracketing $mt$ from this family, leaving a fixed positive margin by taking one more step if necessary. Their offsets in units of $t$ are bounded. This proves (368).

### Rectangles in both transverse directions

There is a bound on the total correlation of an entire rectangular array with a single cost for each gap. In the same defining transfers take $N$ columns of width $u$ separated by gaps $h$ and $M$ rows of width $v$ separated by gaps $h$, so $R=N(u+h)=M(v+h)$. Call the retained rectangles $C_{ij}$ and their union $C$. Use $h=8t$ and $u,v\ge h$. Put $w=u+h/2$. Write $F_{y;2w}$ for the excitation trace in the other transverse direction $y$ when the $x$ period is $2w$ and the remaining periods are $t,\ell$. Then
$$
 \mathcal T(D_{C_{ij}})\le
 N\big(\log F_x(2w)+2\log F_x(h/2)\big)
                       +2NM\log F_{y;2w}(h/4).                    \tag{376}
$$
Integer roundings are immaterial with the free margins below, or one can use compatible periods throughout.

**The first cut.** In each column take the doubled degrees of freedom on the retained rectangles, with joint marginal $\omega$ over all columns. Denote by $\sigma_i$ the corresponding single-column marginal in the normalised time kernel after reflecting that column with $x$ margins $h/4$ on each side. Its $x$ period is $2w$. Put $\sigma=\bigotimes_i\sigma_i$. Then
$$
 D_{\rm rel}(\omega\Vert\sigma)
        \le N\big(\log F_x(2w)+2\log F_x(h/2)\big).                \tag{377}
$$
Use finite-dimensional local outputs first. The proof of (363) with the actual marginal $\sigma_i$ as weight bounds the Hilbert–Schmidt norm of the enlarged interval matrix for $Y$ by
$\sqrt{F_x(2w)}\|\sigma_i^{1/4}Y\sigma_i^{1/4}\|_2$.
For output channels the same two endpoint bounds hold by the Schwarz inequality for unital completely positive maps, taking the reflected conjugate map on the mirror. Expand all remaining $x$ transfers, each of length $h/2$, in energy bases. At fixed gap indices the functional on the columns is a product, bounded in the Hilbert tensor norm by $F_x(2w)^{N/2}$. Summing the coefficients and dropping the denominator $F_x(R)\ge1$ gives
$$
       \|\sigma^{-1/4}\omega\sigma^{-1/4}\|_2
                 \le F_x(2w)^{N/2} F_x(h/2)^N .
$$
The functional vanishes on the kernel directions by the weighted bound. To see (377), interpolate the Hilbert–Schmidt norms of
$\sigma^{-z/4}\omega^{(1+z)/2}\sigma^{-z/4}$ on $0\le\Re z\le1$ on the support of $\sigma$. The norm is one on the left and bounded by its value at one on the right, by Schatten Hölder applied to the two factors $\sigma^{-1/4}\sqrt\omega$ and its adjoint with an imaginary power between them. The right derivative of the log norm at zero is $D_{\rm rel}(\omega\Vert\sigma)/2$.

**The second cut.** In the reflected box the state $\sigma_i$ has a product expansion over the $M$ rows by the proof of (369). Use gaps of length $h/2$. For each cycle of indices $a_1,\ldots,a_M$ the term is a tensor product of matrices $X^{(j)}_{a_j a_{j+1}}$ with trace norm at most one, multiplied by $\prod_j e^{-hE_{a_j}/2}$ and divided by $F_{y;2w}(R)$. Put
$$
       U_j=\sum_{a,c}e^{-h(E_a+E_c)/4}|X^{(j)}_{ac}|
$$
and define $U'_j$ with the adjoints. The polar decomposition bound gives
$$
             \sigma_i\le\tfrac12(\bigotimes_j U_j+\bigotimes_j U'_j).
$$
Indeed enlarging the positive sums from matched to independent indices preserves the order. Each $U_j,U'_j$ has trace at most $F_{y;2w}(h/4)^2$. Normalise the sums $U_j+U'_j$ to get a product density dominating $\sigma_i$ up to the factor $2^M F_{y;2w}(h/4)^{2M}$. Apply monotonicity of the logarithm in (377) to compare $\omega$ with the resulting product over all rectangles. Its relative entropy dominates $\mathcal T$. Apply the whole argument to tensor powers, grouping the copies at each site, to remove $NM\log 2$ as in (369). Removing the finite output truncations proves (376).

In the ordered limits the cost in (376) is at most
$$
                   C_A NM\big(D(t)+b_t(u+v)/t\big).                \tag{378}
$$
Indeed use (355) for the first cut. For the second,
$\log F_{y;2w}(2t)\le 2A J(t,t,t,2w)$
by pressure monotonicity. The limiting slope in the last variable gives $J(t,t,t,2w)\le D(t)+(2w/t-1)C_3(t)$ and $C_3(t)=O(b_t)$ as in (355). This bound has no factor growing with the number of columns in the cost per rectangle.

The remaining loss has a precise location. Write $E=C^c$ for the union of the horizontal and vertical gaps. Equations (370)–(371) give
$$
       \sum_{ij}G_{\rm fin}(C_{ij})
           \ge 2S-2 f(E)-\mathcal T(D_{C_{ij}}).                   \tag{379}
$$
For large widths and $uv/t^2$ sufficiently large compared with $D(t)/b_t$, (378) controls the last term relative to (349). The translations used in (372) no longer give disjoint copies of $E$. Even when each family of parallel gaps has little information, their union may carry additional information in correlations between the two families. An upper bound on this joint contribution is still needed in (379).

**Gaps on opposite copies.** The loss can be bounded if the vertical gaps $E_x$ are removed only on the first copy and the horizontal gaps $E_y$ only on the second. Indeed the proof of (370), with different retained sets, gives
$$
 I_{\rm q}((E_x^c)_1;(E_y^c)_2)
                 \ge 2S-f(E_x)-f(E_y).
$$
If $u=(2k-1)h$ and $v=(2l-1)h$, applying the translate estimate of (372) separately gives in the ordered limits
$$
 I_{\rm q}((E_x^c)_1;(E_y^c)_2)
                 \ge (2-C_A/k-C_A/l-o(1))S .                       \tag{380}
$$
This holds also for the continuum output supremum with the retained strips enlarged by any fixed margin smaller than $h/2$. To see this, use (373) separately on the two inputs. For a union of intervals the two algebras used in (374) are the joins on the retained intervals with slightly larger widths and on the shortened complementary gaps. Their spatial product acts normally by (361) and (365) applied to the alternating arcs. The reducing lift for the exterior of a union follows from the same two complementary tensor factors as in (366). This gives (375) with the two different choices of intervals. No claim of localisation to the individual intersections follows from (380).

### One long direction with arbitrary spectator periods

One can avoid the crossing gaps by keeping a transverse period finite. Here is also an unconditional estimate for the one-period pressure. Take periods $t,R,l_2,l_3$ with $x$ of length $R$. Each spectator length $l_i$ is either fixed or equal to $R$. Write $l=(l_2,l_3)$, let $l^*$ denote the limiting pair and put
$$
 \begin{aligned}
 L&=l_2 l_3/t^2,\\
 B&=t^4[p(t,\infty,l^*)-p(\infty,\infty,l^*)],\\
 B_+&=t^4[p(t,t,l^*)-p(\infty,t,l^*)].
 \end{aligned}
$$
Let $G_l$ denote the same continuum output supremum for this geometry. For $m\ge64$,
$$
 \liminf_{R\to\infty}\frac{G_l(mt)}{L}
                  \ge m B-12 q_m B_+,                              \tag{381}
$$
where $q_m=32/m$ if a spectator tends to infinity and $q_m=1$ otherwise. No integrability assumption enters (381). For example with $l=(R,R)$,
$$
 \liminf_{R\to\infty}\frac{G_l(mt)}{(R/t)^2}
      \ge m C_1(t)-\frac{384}{m}(C_2(t)-C_1(t)).                   \tag{382}
$$
For $l=(t,R)$ the successive coefficients on the right are $C_2-C_1$ and $C_3-C_2$.

Indeed use (372)–(373) with $k=4$, $N=\lfloor R/(mt)\rfloor$, $h=R/(8N)$. The complementary widths tend to $7mt/8$. In excitation units $S\ge\log F(t)$, so $\liminf S/(NL)\ge mB$. When both spectators stay finite use $F_x(h/4)\le F_x(t)$ by monotonicity of the excitation trace. Otherwise take the large-period limit first. Writing $a=mt/32$ we have
$$
 \lim_{R\to\infty}\frac{\log F_x(h/4)}{L}
   =a t^3 [p(a,t,l^*)-p(\infty,t,l^*)]
   \le\frac{t}{a} B_+
$$
by (299) with the infinite spectator. This proves (381).

With $l=(At,wt)$ on (311) for fixed $A\ge1$, there are constants $c_A,C_A>0$ such that for all sufficiently large $t$ on the selected scales and $m,w\ge C_A$,
$$
 c_A m w b_t-C_A D(t)
     \le\liminf_R G_l(mt)\le\limsup_R G_l(mt)
                            \le C_A(m w b_t+D(t)).                 \tag{383}
$$
In particular a bounded region in the long direction carries quantum mutual information of order $m w b_t$ once $m w b_t$ exceeds a sufficiently large multiple of $D(t)$. The periods $wt,At$ are part of the geometry of this result. It does not identify a marginal in the geometry with two long periods.

For the lower bound, by shortening the period $wt$ and using (299) in the vacuum subtraction,
$$
      B\ge (1+o(1))b_t/A^2-C_1(At)/A^4-C_3(t)/w^2 .
$$
Indeed the first term uses (311) with $wt$ replaced by infinity, and the vacuum pressure above $P_1(At)$ costs at most $w^{-2}p(\infty,t,At,t)$. Since $C_3(t)=O(b_t)$ and $C_1(At)=o(b_t)$, the bound is at least $b_t/(2A^2)$ for large $w,t$. Moreover
$$
               L B_+\le A J(t,t,t,wt)
                       \le A[D(t)+(w-1) C_3(t)].
$$
Insert both in (381), absorbing the term of order $w b_t$ by increasing the lower threshold on $m$. For the upper bound take $N=\lfloor 3R/(4mt)\rfloor$ with $k=4$ in (372), so that the complementary width tends to $7mt/6$. The same estimate controls $L B_+$. For the entropy use $S\le2\log F(t/2)$ by Jensen. In the limit $\log F(t/2)/(LR/t)$ is at most $8 C_3(t/2)=O_A(b_t)$ by shortening the two spectators to $t/2$ and the argument of (355) at $t/2$. These estimates are uniform in the choices of $m,w$ made before the limit in $R$.

## Cyclic permutations on one strip

The term involving the next pressure coefficient in (381) can be removed. We use the whole complement of the strip in an optimisation over boundary operators. There is no contribution from an individual endpoint.

Use fixed periods $t,R,l_2,l_3$ as in (381). For $0<r<R$ let $\sigma$ be any finite output state in the definition of $G_l(r)$. Regard $\sqrt\sigma$ as a unit vector in the tensor product of the two Hilbert–Schmidt spaces and write $\lambda(\sigma)$ for its largest squared Schmidt coefficient. Define
$$
     J_l^{\rm loc}(r)=\sup_\sigma[-\log\lambda(\sigma)] .
$$
Then
$$
 \begin{aligned}
 G_l(r)\ \ge\ J_l^{\rm loc}(r)
      &\ge \log F_x(R)
           +r t l_2 l_3\,[p(\infty,t,l_2,l_3)-p(\infty,r,l_2,l_3)] .
 \end{aligned}                                                      \tag{384}
$$
Here $F_x$ uses the original time circle of length $t$ among its spatial periods. The first inequality follows since
$$
 \operatorname{Tr}\sqrt\sigma(\sqrt{\sigma_1}\otimes\sqrt{\sigma_2})
    \le\sqrt{\lambda(\sigma)}.
$$
In the two eigenbases, Jensen for the likelihood ratio to power $-1/2$ bounds the left side below by $\exp(-I_{\rm q}(\sigma)/2)$.

**Permutation and optimisation.** First take the full strip of width $r$ in a defining transfer. Denote the normalised heat vector on the two time faces by $\psi$ and its reduction to the two strips by $\sigma$. In $n$ independent copies of $\psi$ cyclically permute the $n$ first strips, leaving the second strips fixed. Denote this permutation by $V$. The root fidelity
$$
       f_n(\sigma)=
            \big\|\sqrt{\sigma}^{\,\otimes n}
                        V\sqrt{\sigma}^{\,\otimes n}\big\|_1
$$
is the supremum of
$|\langle\psi^{\otimes n},VU\psi^{\otimes n}\rangle|$
over contractions $U$ on **all** the complementary factors together. Indeed take the Schmidt expansion between retained and complementary factors and use trace norm duality on the complement. Moreover
$$
          \lambda(\sigma)^n\le
     \operatorname{Tr}(\sqrt{\sigma}^{\,\otimes n}
                 V\sqrt{\sigma}^{\,\otimes n} V^*)
                         \le f_n(\sigma).                          \tag{385}
$$
The trace is the sum of the $n$th powers of the squared Schmidt coefficients, by applying the permutation to the Hilbert–Schmidt vectors and contracting the untouched factors first. In a product basis one uses the same real permutation on the row and column indices.

Inside any concentric interval of length $r'<r$, the $x$ transfer has a single time circle of circumference $nt$. Indeed each time seam on the first face continues into the next copy and each second face joins within one copy. Leave both transitions between the two identifications strictly in the complementary interval of length $R-r'$. Write $K$ for its unnormalised $x$ kernel with the joint contraction $U$ and the two remaining margins of the permutation. If $\Lambda_x(s;d)$ denotes the vacuum multiplier for $x$ length $d$ with time circle $s$, then
$$
                         \|K\|\le \Lambda_x(t;R-r')^n .            \tag{386}
$$
To verify this bound glue $k$ alternating pairs of the interval and its adjoint in $x$. The outer faces of the interval have the joined identification. At a gluing the seam is the same permutation on both sides, so the interiors can be indexed by the same $n$ copies of the two time halves. In the original time direction this is an expectation in $n$ copies of the heat vector of spatial period $2k(R-r')$. The inserted factors are the contractions and their reflected complex conjugates, together with the unitary permutations on the margins. Their supports on the doubled time faces are disjoint between intervals. Equivalently for a product on the two time faces insert the first factor and the transpose of the second, as in (363). The identification on the margins supplies exactly the cyclic permutation at the joins. Therefore
$$
                \operatorname{Tr}(K^*K)^k
                         \le Z(2k(R-r'),t,l_2,l_3)^n ,
$$
where $Z$ here denotes the unnormalised partition function. One can first use finite product compressions for $U$. The squared Hilbert–Schmidt norm of a kernel difference is the same reflected pairing at $k=1$ with the difference on both reflected intervals, so bounded strong-star approximation suffices. Taking $2k$th roots gives (386). Crucially this uses the vacuum multiplier of the original circle for the complement even though its two ends carry the joined circle.

The interior transfer has trace $Z(r',nt,l_2,l_3)$. Pair it with $K$, restore the $n$ original normalisations and use (386). In the limit this gives
$$
 f_n(\sigma)\ \le\
 \frac{\exp\{n r' t l_2 l_3
       [p(r',nt,l_2,l_3)-p(\infty,t,l_2,l_3)]\}}{F_x(R)^n}.      \tag{387}
$$
Here the left side for the defining transfers denotes its upper limit. All bulk terms cancel. Indeed remove $\Lambda_x(t;R)^n$ from the denominator and use the $x$ slope at infinity for the remaining factor $\Lambda_x(t;r')^{-n}$. These ratios use the same ordinary pressure comparison as (235), with $n$ fixed. Equivalently one may use rounded time halves repeated exactly $n$ times and leave $r'$ strictly interior until after the limit.

**Continuum outputs.** For fixed $n$ the same upper bound holds for the infimum of $f_n$ on finite continuum outputs with an arbitrarily small spatial enlargement. To see this first approximate both restricted faces of the defining heat vector by finite output spaces in trace norm, using finite rank projections and sending the unused mass to a flag. In comparing fidelities identify the retained subspaces and use the same projections on identical copies. The approximation can be arbitrarily accurate at each fixed geometry. Next use the channels of (374)–(375). On any fixed retained energy block the trace distance between joint output densities tends to zero uniformly in the output dimensions, by the matrix entry estimate after (375). Removing an input tail of Schmidt probability $q$ costs at most $2\sqrt q$ in trace norm, uniformly by contractivity, and the shorter heat traces control this tail. These comparisons pass to $f_n$, since the square root is continuous from positive trace class to Hilbert–Schmidt norm with $\|\sqrt a-\sqrt b\|_2^2\le\|a-b\|_1$. For this inequality pair $a-b$ with the sign of $D=\sqrt a-\sqrt b$, using $a-b=\sqrt a D+D\sqrt b$. In an eigenbasis of $D$ the diagonal entries of $\sqrt a+\sqrt b$ dominate the absolute eigenvalues of $D$.

Use widths $r'<r''<r$, retaining $r''$ before passing to outputs on $r$. By (385)–(387),
$$
 J_l^{\rm loc}(r)\ge\log F_x(R)+r't l_2l_3
                     [p(\infty,t,l_2,l_3)-p(r',nt,l_2,l_3)] .
$$
First send $n\to\infty$ and then $r'\uparrow r$. This proves (384). No uniform approximation in the number of copies is required.

**Pressure bounds for a single width.** With $B,L$ as in (381), (299) and (384) imply for every fixed $m>1$,
$$
       (m-m^{-1})B
           \le\liminf_{R\to\infty}\frac{J_l^{\rm loc}(mt)}L .       \tag{388}
$$
In fact at finite lengths apply (299) to the difference above $p(\infty,\infty,l_2,l_3)$ and discard $\log F_x(R)\ge0$. For $l=(R,R)$ the coefficient is $C_1(t)$, for $(t,R)$ it is $C_2(t)-C_1(t)$ and for $(t,t)$ it is $C_3(t)-C_2(t)$. For example,
$$
             t^4 P_1(t)
        \le\frac23\liminf_{R\to\infty}
                   \frac{t^2}{R^2}J_{(R,R)}^{\rm loc}(2t).
                                                                    \tag{389}
$$
Thus (388) has no contribution from the next pressure coefficient even at a fixed ratio.

On (311) take $l=(At,wt)$ with $A\ge1$ fixed. The lower bound on $B$ in (383) now gives for all sufficiently large $t,w$ and every $m>1$ fixed before taking $R\to\infty$,
$$
       \liminf_R J_l^{\rm loc}(mt)\ge
                       \frac{m-m^{-1}}{2A}\,w b_t .                \tag{390}
$$
In particular one can take $m=2$ and $w=\max(w_0,1/b_t)$, with a fixed sufficiently large $w_0$. No comparison to $D(t)$ is needed. If both transverse lengths are to be comparable, one can instead take $w=m=\max(w_0,b_t^{-1/2})$.

These are also bounds on distinguishability from product states. For any number $d<J_l^{\rm loc}(r)$ there are finite outputs with
$$
     \inf_{\alpha,\beta}\tfrac12\|\sigma-\alpha\otimes\beta\|_1
                            \ge 1-e^{-d/2} ,                       \tag{391}
$$
where the infimum runs over density matrices. Indeed the inner product of $\sqrt\sigma$ with any unit product vector in the Hilbert–Schmidt spaces is at most $\sqrt{\lambda(\sigma)}$ in absolute value. Use the square root inequality preceding (388). The trace distance permits a joint measurement on the two outputs.

**Looking along the short circle.** In the geometry of (332) take $x$ along $\ell=A t$ instead, so both spectators are $R$. Use $0<r=a t<\ell$. The two terms on the right in (384) combine exactly to give
$$
 \frac{t^2}{R^2}J_{(R,R)}^{\rm loc}(a t)
    \ge A t^4 p(t,A t,R,R)
           -(A-a)t^4p(\infty,t,R,R)
           -a t^4 p(\infty,a t,R,R).                              \tag{392}
$$
Here the strip lies on the spatial circle of length $A t$. On (311), for any fixed $0<a<A$, the right side after $R\to\infty$ is $b_t/A+o(b_t)$ by the first assertion of (311) at $t$ and $at$. Thus even a short arc with unrestricted transverse support has almost the full log excitation trace as a lower bound for this quantity. Equations (332) and (334) require bounded transverse widths, and (391) does not give separate classical measurements.

**A common geometry for the two estimates.** Suppose $b=b_t\to0$ on the scales of (328). Keep $A>0$ fixed and take $w=c_0/b$ for fixed $c_0>0$. On spatial periods $R,At,wt$ take the entire algebra $\mathcal N(I)$ for an $x$ interval of length $2t$, including operators wrapping both compact spatial directions. Equation (390) gives
$$
                  \liminf_R J_l^{\rm loc}(2t)\ge 3c_0/(4A).
                                                                    \tag{393}
$$
Nevertheless for translations $S_y$ around the $At$ circle we have, with $D=B-S_y B S_y^*$,
$$
       \limsup_R\sup_{\|B\|\le1,\ B\in\mathcal N(I),\ y}
                  \operatorname{Tr}(\sqrt\rho D^*\sqrt\rho D)
                         =O_{A,c_0}(b^{1/64}).                     \tag{394}
$$

To see this write $P$ for $t$ times momentum on that circle and keep $v$ as in (328). In these units the tilt cost per unit long length satisfies
$$
     \limsup_R\frac{t}{R}\log\operatorname{Tr}(\rho e^{vP})
                  \le C_A(w b^{9/8}+b^{5/8}/w).                    \tag{395}
$$
Repeat (329a) with $r=b^{1/8}$, keeping $wt$ finite. For $s,l'$ comparable to $t$, (299) gives
$$
  0\le p(\infty,s,l',wt)-p(\infty,\infty,s,l')
      \le C_A w^{-2} b/t^4 ,
$$
by comparison at the smallest of $s,l',t$ and the bound on $C_3$ in (355). Also $t^4P_1(wt)\le C_1(t)/w^2$. Hence the trace difference in (317) costs at most $O_A(w b^{9/8}+b/w)$ after the subtraction of $p(\infty,\infty,wt,R)$ and the limit in $R$. For the ground term put $h=cr^2 At$. Now
$$
 \limsup_R g(h)/R
 \le hwt\left[P_1(h)+(h/(wt))^2P_2(h)\right]
$$
by (299) again. By (329) its cost is at most
$C_A(wr^{-7}C_1(h)+C_2(h)/(wr^3))$.
The choice of scales preceding (329a) gives $C_1(h)=o(r^{-1/2}b^3)$ and $C_2(h)=O(b)$. This proves (395).

The auxiliary rotations in (330) now require only one direction of packing. Each translate on the short circle stays in $\mathcal N(I)$ since it translates parallel to its boundaries. By (358) one can use at least $cR/(Lt)$ copies with real-time radius $Lt$ for $L\ge1$ and $R$ large. Thus the right side of (330) in the upper limit becomes
$$
           C_{A,c_0}(1+K)e^K(Lb^{1/8}+L^{-8}).
$$
Take $K=\log(1/b)/32$, $L=b^{-1/32}$. In (394) use $\sqrt{\rho_i\rho_j}\le(\rho_i+\rho_j)/2$ and apply this estimate to $B,B^*$ below $K$. Above $K$ the geometric mean is bounded by $e^{-K/2}(\rho_i+\rho_j)$. Only nonzero momentum transfers enter, proving (394).

Thus in the same region the joint distinguishability in (391) stays positive while translating any single contraction around the short circle has vanishing effect in the norm of (394). This leaves contributions of zero momentum transfer and correlations requiring many operator matrix elements. A bound on (394) for individual contractions does not control the trace distance in (391).

## Joint measurements and the short-circle translation

Use (393)–(395). Let $\sigma$ be an output from the two strips and let $\sigma^{(y)}$ be the output of the same channels after translation of the first input by $y$ around the $At$ circle. Write $F_*(s)$ for the excitation trace with spatial periods $32t,At,wt$ at time $s$. Use $F_x$ with the original time circle of length $t$ as in (384). Put
$$
             a=1/1024,\qquad B_*=F_x(16t) F_*(at)^2 .
$$
There is an estimate independent of the output dimensions,
$$
 \limsup_R\sup_{\sigma,y}\|\sigma^{(y)}-\sigma\|_1
        \le C_{A,c_0}\big(B_* b^{7/512}+B_*^5 b^{1/20}\big).
                                                                    \tag{396}
$$
The factors $B_*$ have not been bounded uniformly at large $t$.

**A local energy cutoff.** Write $\Gamma(B)=\rho^{1/4}B\rho^{1/4}$ with Hilbert–Schmidt norm in the range. Use families of contractions on a width $4t$ about the strip centre, before compression. Call their compressions in the original and the reflected box $B$ and $B^{\rm ref}$ respectively. The same family fits in both boxes since the support is in the common interior. Use the given transverse periods in both limits and centre the supporting interval inside a width $16t$. Write $H_*$ for the dimensionless excitation Hamiltonian of the reflected box, $P_j=\mathbf1_{[0,j]}(H_*)$. For $j\ge1$ and $R\ge32t$,
$$
       P_j B^{\rm ref} P_j=0
           \quad\Longrightarrow\quad
                 \|\Gamma(B)\|_2\le C B_* e^{-j/32}.              \tag{397}
$$

Indeed put the operator on one time face and its conjugate on the other. In the $x$ transfer apply (363) on the width $16t$. The remaining heat has trace at most $F_x(16t)$ and the normalising denominator is at least one. Thus
$$
 \|\Gamma(B)\|_2^2\le F_x(16t) F_x(32t)^{1/2}
      \left(\frac{\sum_{i,k}e^{-(E_i+E_k)/2}
                 |\langle i|B^{\rm ref} V|k\rangle|^2}
                  {F_*(t)}\right)^{1/2},
$$
where $E_i$ are the energies of $H_*$ and $V$ is the reflected conjugate in the other half. The two reflected insertions on each face compress as a product by (358). One first uses (363) in the defining transfers and then passes the positive time gaps to the limit. In particular no assertion about simultaneous high-energy eigenbases in the two boxes is required.

If $E_i,E_k\le j/2$, on the right and left half-discs $|z|<1$ use respectively
$$
 \langle i|B^{\rm ref} e^{-z H_*} V e^{zH_*}|k\rangle,
 \qquad
 \langle i|e^{-z H_*} V e^{zH_*} B^{\rm ref}|k\rangle .
$$
Their boundary values agree by (358) since the two intervals have clearance greater than $t$. Each modulus is at most $e^{-j|\Re z|/2}$ since the intermediate energies exceed $j$ on the side of $B^{\rm ref}$. The mean value inequality for the logarithm gives $e^{-j/\pi}$ at zero. For the other terms the thermal weight costs at most $e^{-j/8}e^{-(E_i+E_k)/4}$. Thus the numerator costs at most $2 e^{-j/8} F_*(t/4)^2$, proving (397).

**Summation over the energy spaces.** The map to $P_j B^{\rm ref}P_j$ has rank at most
$$
                         d_j=B_* e^{2aj}
$$
since each counted level contributes at least $e^{-aj}$ to $F_*(at)$. Choose a basis of its range with unit vectors and norm-one coordinate functionals in the quotient norm as in (352), and lift those vectors to families of norm at most two. The images under $\Gamma$ of the original-box compressions of these lifts span a space $W_j$ of dimension at most $d_j$. Subtracting the indicated linear combination from a unit family leaves norm at most $1+2d_j$ and zero reflected block. Every contraction in $\mathcal N(I)$ has a reducing lift on the larger width $4t$ of norm at most two by (359). Thus the distance of its image under $\Gamma$ to $W_j$ is at most $C d_j B_* e^{-j/32}$. We need no linear choice of these latter lifts.

Let $\Pi$ remove the translation-invariant part in Hilbert–Schmidt space, by subtracting the average of conjugations over the short circle. The difference of the joint output states pairs on products through
$$
                  \langle\Pi\Gamma(C),\Gamma(S_y B S_y^*-B)\rangle_2 .
$$
Here $B,C$ are the images under the two output maps, using the conjugate convention on the second copy. Both vectors lie in the range of $\Pi$. On unit inputs both are bounded by
$$
                 q_R=\sup_{B,y}\|\Gamma(S_y B S_y^*-B)\|_2
$$
by averaging on the first vector. The uniform approximation above holds for both vectors with $\Pi W_j$ since translations parallel to the boundaries preserve $\mathcal N(I)$.

Project onto $\Pi W_j$ and then successively onto the new orthogonal directions when adjoining $\Pi W_{j+1},\Pi W_{j+2},\ldots$. A component in any unit direction pairs by a product of two linear functionals. The corresponding contribution in trace norm costs at most the product of their norms, by trace duality on each output space. For the first projection the cost is thus at most $d_j q_R^2$. In the additional directions at level $k+1$ each functional costs at most $C d_k B_* e^{-k/32}$ by the error at $k$. The errors tend to zero on the two vectors. Summing gives
$$
 \|\sigma^{(y)}-\sigma\|_1
   \le d_j q_R^2+
        C\sum_{k\ge j}d_{k+1}d_k^2 B_*^2 e^{-k/16}
   \le B_* e^{2aj}q_R^2+C B_*^5 e^{-j/20}.                          \tag{398}
$$
Use $j=\lceil\log(1/b)\rceil$ and (394) to get (396). This argument bounds the joint trace norm without a factor depending on the number of matrix elements in the outputs.

For example the current rectangular bounds imply
$$
                        \log B_*\le C_{A,c_0}(1+D(at)).             \tag{399}
$$
Indeed both traces are bounded by the corresponding full masses, whose log values are at most $C_A J(at,at,at,wt)$ by pressure monotonicity. Lengthening the last period costs at most $(w/a-1)C_3(at)=O_{A,c_0}(1)$ by the slope at infinity and the choice of scales in (328). In particular (396) would vanish for $D(at)=o(\log(1/b))$. The estimates used for (393) do not give that growth bound. Even if (396) is small, it estimates the change under translation and leaves the invariant part of the output state.

**Size of the heat factors.** Under the assumptions of (393) one can choose the scales so that
$$
                 B_*\ge c_{A,c_0}\,b^{-3}.                         \tag{400}
$$
Thus (396) by itself cannot prove smallness on these scales. The obstruction occurs already in the actual heat traces.

Use $q,f,\zeta$ from the proof of (328). In addition to the exponentially weighted bound there we can impose, at $x=\log t$ and $b=q(x)$,
$$
              \zeta([x-2b^{-2},x+2b^{-2}])=o(b).                  \tag{401}
$$
Indeed fix $\epsilon>0$ and associate to every centre violating the bound with $\epsilon b$ its displayed interval. Select disjoint intervals by taking dyadic classes of $q$ in descending order, starting above its supremum. Within each class take a maximal disjoint family among intervals disjoint from the previous selections. For each selected centre of value $p$, all centres charged to it have intersecting intervals and values at most $2p$. Those of values between $2^{-j}p$ and $2^{1-j}p$, $j\ge0$, lie within $C4^jp^{-2}$ of it. Their total integral of $q^3$ is therefore at most $C2^{-j}p$. Summing first in $j$ and then over selected centres gives at most $C\zeta(\mathbb R)/\epsilon$ by disjointness. The bad set for the exponential convolution also has finite integral of $q^3$. Use $\int q^3=\infty$ and then let $\epsilon\downarrow0$ to get (401) simultaneously.

Set $W=wt=c_0t/b$. On $[c t,W]$ for each fixed $0<c<1$, (401) gives $C_2(s)=(1+o(1))b$ uniformly. Also $C_3(s)\le C_c b$ by (355) at $ct$ and (300). Apply (301) at $W$ with parameter $2b$. The required interval lies in (401) in logarithmic coordinates, so failure of the gap forces
$$
                    D(W)\ge \log(1/b)-C .
$$
For any three fixed positive ratios $d_i$ one has
$$
              J(d_1t,d_2t,d_3t,W)\ge D(W)-C_{d,c_0}.              \tag{402}
$$
First increase the three short sides to the largest of them. The upper bound for each derivative by the slope at infinity costs at most $C Wb/t^2$ by pressure monotonicity at the smallest side. Then increase the three equal sides $s$ to $W$. The derivative of $J(s,s,s,W)$ is at most $3s^2 W P_3(s)\le C W b/s^2$. Integration costs $O(1)$ since $Wb/t=c_0$. In either heat trace of (396) the vacuum term to be subtracted is at most $C W b/t$ by the same pressure comparison. Consequently each log trace is at least $\log(1/b)-C$, proving (400). This does not assert that their product is necessary for the joint measurement bound.

**Counting only the momentum transfers.** Let $N_j(p)$ count the reflected-box eigenstates of $H_*$ up to $j$ with momentum number $p$ around the $At$ circle. Put
$$
             d_j(k)=\sum_p N_j(p)N_j(p+k),\qquad
 \widehat\sigma_k=\int_0^1 e^{-2\pi i k s}\sigma^{(sAt)}\,ds .
$$
For $k\ne0$ and every integer $j\ge1$,
$$
 \|\widehat\sigma_k\|_1
 \le d_j(k)q_R^2+
     C B_*^2\sum_{l\ge j}d_{l+1}(k)(1+d_l(k))^2 e^{-l/16}.        \tag{403}
$$
Here $q_R$ is the supremum used in (398). Project both Hilbert–Schmidt vectors in the pairing onto transfer number $k$. They have norms at most $q_R$ by Fourier averaging the differences. The compressions in (397) respect this projection in both boxes, since the short translations are parallel to the cuts. More precisely average a lifting family over a finite cyclic subgroup of the compatible translations with the indicated character. On each fixed energy block in either box the projection stabilises at the exact integer by separation of finitely many labels. Increasing the subgroup orders therefore gives the two projected compressions in the weak operator topology, hence also in the heat-weighted Hilbert–Schmidt norm by the heat tails. The approximation argument of (398) on the projected families now uses only the $d_j(k)$ entries in the reflected block. This proves (403), including zero-dimensional images.

In particular there are constants $c,C>0$ depending only on $A,c_0$ such that for all sufficiently large $K$,
$$
       \sup_\sigma\sum_{|k|> K}\|\widehat\sigma_k\|_1
                           \le C B_*^5 e^{-cK}.                    \tag{404}
$$
Indeed apply [(68an.278)](LATTICE_MASS_GAP.md#L9030) in the reflected box at length $At$ and comparison length $h=At/2$. Its ground correction in dimensionless units is bounded by
$$
 t g(h)\le t h (32t)(wt)P_3(\min(h,32t,wt))\le C_{A,c_0}
$$
by (355) at a fixed multiple of $t$. Thus $|p|\le C_{A,c_0}(1+j)$ on the block, after using $E\le E-E_{\min}$ in the subtraction of (68an.278). For large $|k|$ choose $j$ proportional to $|k|$ with a sufficiently small coefficient so that $d_j(k)=0$. The tail in (403) is bounded as in (398), proving (404) by summation. This controls every joint measurement above a threshold of order $1+D(at)$ by (399). The estimate does not bound the number of low-energy pairs of a fixed small nonzero momentum difference.

## Total momentum before the spatial limit

There is a way around the large factor in (400) if one keeps both transverse periods finite. Use (311) with $b_t\to0$. We will choose scales $t$ and write $b=b_t$. Take periods
$$
                         t,\quad At,\quad L,\quad L,\qquad L=st
$$
with $A$ in a fixed compact subinterval of $(0,\infty)$. The probability below is for the complete Gibbs trace with time $t$. Write $p_i$ for the physical momentum around $At$. For some fixed $v>0$ we have
$$
      \log\mathbb E e^{vt|p_i|}
               \le C_A b^{4/17}(1+b s^2),
              \qquad 1\le s\le b^{-1}.                            \tag{405}
$$
The estimate will follow by reversing (317) with the two short periods exchanged. We first select scales to control the small change in the area in this reversal.

**Choice of scales.** We may retain (401) and the convolution bound before (329a) while requiring
$$
     |D(tz)-D(t)|\le C b\log(1/b)
                     \quad(b^2\le z\le b^{-2}).                    \tag{406}
$$
To see this set $d(x)=D(e^x)$ and $J_0(x)=\int_{x_0}^x(f+q^3)$ with the notation of (401), starting far enough out that $q\le1$. The proof of (265) gives
$$
        d(y)-d(x)\le C+C[J_0(y)-J_0(x)]\qquad(y\ge x\ge x_0).
$$
Indeed restart at the next integer, using the bounded $C_1,C_2,C_3$ for the initial envelopes. The initial rise up to this integer is bounded by (239). The running maximum in the proof starts at the partition function there, so taking its logarithm leaves coefficient one on the initial value. All constants are uniform as in the restart in (301). Thus
$$
                 m(x)=\sup_{y\ge x}[d(y)-C J_0(y)]
$$
is decreasing and $0\le m(x)+C J_0(x)-d(x)\le C$ for a sufficiently large common $C$. Its total drop up to $Y$ is $O(1+J_0(Y))$ since $d\ge0$.

First select centres $x$ satisfying (401) with $8$ in place of $2$, and write $p=q(x)$, $H=p^{-2}$. We can insist that $q(x)\ge x^{-2/5}$ and that $m$ drops by at most one on $[x-4H,x+4H]$. Indeed the first exclusion costs a finite integral of $q^3$. For the second fix a small tolerance in the strengthened (401), so $p/2\le q(y)\le2p$ on the indicated interval. Count only centres with $x+4H\le Y$. By integration against $-dm$, the integral of $q(x)^3$ on centres with drop greater than one is bounded by
$$
                   C\int_{x_0}^Y q(y)\,(-dm(y))+O(1).
$$
For each $y$ the centres contributing there have $|x-y|\le C q(y)^{-2}$ and $p\le 2q(y)$. The integral is $o(J_0(Y))$ since $q\to0$ and the total drop is $O(1+J_0(Y))$. Centres lost at the right endpoint cost $O(1)$ since $p^3\le C(1+Y-x)^{-3/2}$ there. As $J_0(Y)\to\infty$, the selection proof of (401) applies with the additional exclusions. Send the tolerance to zero.

On $[x-2H,x+2H]$ we have $C_3(e^y)=O(p)$ by (300) starting at $x-4H$. The oscillation of $d$ is bounded there by the bound on $m$ and $J_0(x+4H)-J_0(x-4H)=O(p)$. Since $(d')_+\le4 C_3(e^y)$, its total variation on this interval is $O(1/p)$. Average over $x'\in[x-H,x+H]$. The mean variation on $[x'-3\log(1/p),x'+3\log(1/p)]$ is $O(p\log(1/p))$. The mean convolution of $\zeta$ with $e^{-|\cdot|/4}$ is $o(p^3)$ by the strengthened (401) and the exponentially small exterior tail. Choose $x'$ with both estimates, by bounding each by three times its mean. Then $t=e^{x'}$ has $b=(1+o(1))p$, satisfies (406), and retains both asserted conditions.

**Reversing the comparison.** For $u,v'$ comparable to $t$ we have
$$
            J(u,v',L,L)=D(t)+O_A(b\log(1/b)+b s^2).               \tag{407}
$$
Indeed (300) gives $C_3(z)=O_A(b)$ from a fixed small multiple of $t$ up to a fixed large multiple of $L$ by (401). For the upper bound start at a cube of width comparable to $t$ below all lengths. First make the two short periods $u,v'$, then increase the other two together. At width $z$ their combined derivative is at most $2uv'z\,p(\infty,u,v',z)\le C_A b z/t^2$ by the limiting slopes. For the lower bound increase first the smaller short period up to the larger, then both up to $L$. At common width $z$ the derivative is at most $2zL^2 P_3(z)\le C_A bL^2/z^3$. The first step costs $O_A(bs^2)$ by the same bound at the smaller length. For bounded $s$ simply compare with two enclosing cubes. Apply (406) to the cubes in both comparisons. By separate convexity the error in (407) also bounds the two logarithmic derivatives in the short periods by secants. This remains true in the subtraction of (293), which changes the logarithm and either derivative by $uv'L^2P_2(L)=O_A(b/s^2)$.

Set $r=b^{4/17}$ and $\eta=C r$ as in (329). Apply (317) first with multiplier two to $(t,At)$, retaining a fixed $v>0$ below the resulting $\theta$. Apply it again to $(2At,2^{-1-\eta}t)$ with the same multiplier and discard the second momentum weight. By the symmetry of the real unshifted trace, the final pair is $2^{-\eta}(t,At)$ up to order. The change of its log trace costs $O_A(r[b\log(1/b)+b s^2])$ by (407).

For both ground terms the comparison length $h$ is comparable to $r^2 t$. Applying (299) in both lengths $L$ gives
$$
 \begin{aligned}
 p(\infty,h,L,L)&\le P_1(h)+2(h/L)^2P_2(h)+(h/L)^4P_3(h),\\
 \frac t r g(h)&\le C_A
       \big(s^2 r^{-7} C_1(h)+r^{-3}C_2(h)+rs^{-2} C_3(h)\big).
 \end{aligned}
$$
On these lengths $C_2(h)+C_3(h)=O_A(b)$ by (401) and (300), starting at logarithmic length $\log t-b^{-2}$. Also $C_1(h)=o_A(r^{-1/2} b^3)$ by integrating over the preceding unit interval in the convolution bound at $t$. Thus $r^{-3}b=b^{5/17}$ and $s^2 r^{-15/2}b^3=s^2 b^{21/17}$. This proves (405).

**All joint measurements on the same box.** Let $S_y$ act around $At$. Write $\psi$ for the normalised heat vector and $\psi_y=(S_y\otimes1)\psi$. Since $t|p_i|\ge 2\pi/A$ for nonzero momentum, (405) yields
$$
 \sup_y\|\psi_y-\psi\|^2
 \le 4\mathbb P_t(p_i\ne0)
 \le C_A b^{4/17}(1+bs^2) .                                       \tag{408}
$$
For the second inequality use the minimum positive increment of the exponential when the right side of (405) is at most one, and the trivial probability bound otherwise. Thus for any joint output on the two complete time faces, including restrictions to any subregions, the trace distance under this translation is at most $C_A b^{2/17}(1+bs^2)^{1/2}$. This follows directly by trace distance of pure states and contractivity. There is no heat-trace factor as in (396).

Consider now $s=b^{-1/2}$. Use the first $L$ direction for $x$ in (384), with $r=L/2$ and spectator lengths $At,L$. As in the proof of (390),
$$
       t^4[p(\infty,t,At,L)-p(\infty,\infty,At,L)]
                          \ge b/(2A^2).
$$
Using (299) in (384) therefore gives
$$
            J_{(At,L)}^{\rm loc}(L/2)\ge
                    \log F_x(L)+\frac{1-4b}{4A}.                \tag{409}
$$
Moreover $\log F_x(L)\ge D(t)-O_A(1)$ by (407), since the vacuum term is at most $t(At)L^2 P_3(\min(1,A)t)=O_A(1)$. As in (400), (301) at $t$ gives $D(t)\ge\log(1/b)-C$. Thus (391) permits finite outputs whose trace distance from every product tends to one, although (408) controls the change of every joint measurement.

More precisely one may project the first input of $\psi$ onto zero short-circle momentum and normalise. This changes trace distance by $\sqrt{\mathbb P_t(p_i\ne0)}=O_A(b^{2/17})$. Since the heat vector pairs each momentum space with its conjugate, the second input also has zero short-circle momentum. The same finite output channels still have distance at least $1-O_A(b^{2/17})$ from every product. Thus the nonzero momentum transfers can be removed in this geometry, including for collective measurements. The zero momentum part carries the surviving distinction.

**Three momentum components.** Take either of the two spatial sections below at time $t$, and put
$$
 \begin{array}{c|c}
 \text{section}&\delta\\ \hline
 (At,L,L)&b\log(1/b)+bs^2\\
 (L,L,L)&b\log(1/b)+bs
 \end{array}
 \qquad L=st,\quad 1\le s\le b^{-1}.
$$
Let $F$ denote the excitation trace at time $t$ and $\mathbf p$ the three physical momenta. In both cases
$$
        |\log F-D(t)|+t\langle H_R\rangle_t=O_A(\delta),
        \qquad\mathbb P_t(\mathbf p\ne0)=O_A(s\delta),             \tag{410}
$$
where $H_R$ now denotes the excitation Hamiltonian of the indicated section. For any spatial coordinate, use the notation of (384) with that coordinate of period $R'$ as $x$, its two spectators denoted by $l$. For $ct\le r\le R'/2$ and fixed $c>0$,
$$
       0\le S(\rho)-G_l(r)\le S(\rho)-J_l^{\rm loc}(r)
                      \le C_{A,c}\delta .                         \tag{411}
$$

Here are the pressure comparisons. On $(At,L,L)$ use (407). On $(L,L,L)$ use (263) and (406) with time $u$ comparable to $t$, including $t/2$. The lower bound costs $C_3(L)=O(b)$ from $D(L)$. The upper cost from $D(u)$ is $O_A(s^3 C_1(u)+sb+b)=O_A(sb)$ by (311). For $u>L$ in the bounded-ratio range compare with enclosing cubes. To remove any one period from these log masses we need to subtract the corresponding vacuum contribution. For the first section even the shortest-side bound by $P_3$ costs $O_A(bs^2)$ after multiplication by the volume. For the second, removing time costs $O(b)$, and removing a spatial direction costs $O_A(sb)$ by the first line in the proof of (405) at $h=u$. Thus $\log F$ at $t/2$ and $t$ differs from $D(t)$ by $O_A(\delta)$. The time secant bounds the mean excitation energy in (410).

In each spatial direction of length $d$, (68an.278) with comparison length $d/2$ gives $3|p|\le5H_R+4g(d/2)$ in the joint basis. In the first section the shortest-side bound on the subtracted pressure gives $tg(d/2)=O_A(bs^2)$, and in the second it gives $O(b/s)$. Quantisation and summation give (410).

For (411) the upper bound $G_l(r)\le S(\rho)$ follows from (370) and monotonicity of $f$ there, since $f$ equals $S$ on a half circle. For widths strictly smaller than half use (373) and for the open half circle use increasing interior arcs. In detail, normal finite output maps on the generated algebra can be approximated on the heat vector by maps on these arcs. Approximate the square root of their matrix of images of matrix units strongly-star with a common norm bound by Kaplansky density. Use the same unital correction as in (373), which converges strongly to the identity correction. The lower bound for $J_l^{\rm loc}$ follows from (384) at the smallest width $ct$ by monotonicity. The subtracted term $ct^2 l_2 l_3 p(\infty,ct,l_2,l_3)$ costs $O_{A,c}(bs^2)$ in the first case. In the second it costs $O_c(b)$ by (299) applied to both spectator lengths, using $s^2 C_1(ct)=O_c(b)$. Together with the vacuum bounds and (410) this proves (411).

Suppose $s\delta\to0$, for instance $s=o(b^{-1/3})$ in the first case or $s=o(b^{-1/2})$ in the second. Form the projection
$$
                P=\mathbf1_{\{\mathbf p=0,\ t H_R\le\sqrt\delta\}} .
$$
Then
$$
       \operatorname{rank}P=e^{D(t)}(1+O_A(s\delta+\sqrt\delta)),
       \qquad \left\|\rho-\frac{P}{\operatorname{rank}P}\right\|_1
                            \le C_A(s\delta+\sqrt\delta).           \tag{412}
$$
Indeed the omitted probability is at most $C_A(s\delta+\sqrt\delta)$ by (410), and the retained unnormalised weights are between $e^{-\sqrt\delta}$ and one. These bounds also give the rank assertion. The normalised heat vector is within $O_A((s\delta+\sqrt\delta)^{1/2})$ in norm of the vector corresponding to $P/\sqrt{\operatorname{rank}P}$ by the square root inequality. Hence the latter vector still gives outputs at distance $1-o(1)$ from all products on each strip of (411), by (391) and the divergence of $D(t)$ in (400). This last comparison uses trace distance. The entropy of the growing projection cannot be compared by continuity from trace distance alone.

## Classical labels for the nearly degenerate levels

There is a stronger conclusion than trace distance to a uniform mixture in (412). In the complete face representation of (350) write $d=F(t)$ and $\epsilon=F(t/2)/F(t)-1$. For $\epsilon$ sufficiently small there are disjoint measurable sets $C_1,\ldots,C_k$ of probabilities $m_i$, each invariant modulo null sets under all spatial translations, such that
$$
 \begin{aligned}
   k&=d(1+O(\epsilon)),\qquad 4/5\le d m_i\le 11/10,\\
   \sum_i|m_i-1/d|+
     1-\sum_i\mathbb P(X,Y\in C_i)&\le C\epsilon,\\
   \left\|\sqrt\rho-k^{-1/2}\sum_i
               |\phi_i\rangle\langle\phi_i|\right\|_2^2
           &\le C\epsilon,\qquad \phi_i=m_i^{-1/2}\mathbf1_{C_i}.
 \end{aligned}                                                     \tag{413}
$$
Here $X,Y$ are opposite time faces. The constants are numerical. In (410) one has $\epsilon=O_A(\delta)$, so this works whenever $\delta\to0$ without requiring $s\delta\to0$.

**Proof.** Write $K=\sqrt\rho$, let $u_x=K(x,\cdot)$ and use the diagonal defined by the positive spectral expansion of each kernel. Almost surely $\|u_x\|=1$ and $\rho(x,y)=\langle u_x,u_y\rangle$. The operator $D=K/\sqrt d-\rho$ is positive since $\|K\|=1/\sqrt d$. Put $a(x)=D(x,x)$, so $\int a\,d\mu=\epsilon$ and $|D(x,y)|\le\sqrt{a(x)a(y)}$. In particular $K(x,x)=\sqrt d(1+a(x))$.

For $\ell(x)=\int (1-\rho(x,y))K(x,y)^2\,d\mu(y)$,
$$
                \int\ell\,d\mu\le\epsilon,\qquad
                \int |D(x,y)|^2\,d\mu(y)\le a(x)/d .             \tag{414}
$$
For the first estimate use $1-z\le z^{-1}-1$ at $z=K(x,y)/\sqrt d>0$. Its right side integrates against the joint law to at most zero since $\sqrt d\langle1,K1\rangle\le1$. The correction $D(x,y)$ costs at most $\epsilon$ by the marginals. The second estimate follows from $D^2\le D/d$.

Use distance $\|u_x-u_y\|$. Fix $\alpha=1/100$ and a sufficiently small numerical $\gamma>0$. Good points have $a(x)+\ell(x)\le\gamma$, so the exceptional mass is $O(\epsilon)$. For any good $x$ the open $\alpha$ ball has measure at least $.99/d$. Indeed its conditional probability under $K(x,y)^2\,d\mu(y)$ is at least $1-2\gamma/\alpha^2$. On this ball the row of $\rho$ has $L^2$ norm at least
$d^{-1/2}(\sqrt{1-2\gamma/\alpha^2}-\sqrt\gamma)$
by (414), and $\rho(x,y)\le1$. No two good points have distance in $[2\alpha,1/2]$. Otherwise their two disjoint $\alpha$ balls would give
$$
  \int|\rho(x,y)|^2\,d\mu(y)\ge
           (1-(1/2+\alpha)^2/2)^2\,1.98/d>1/d ,
$$
contrary to $\rho^2\le\rho/d$ as operators.

Thus distance less than $2\alpha$ is an equivalence relation on good points. There are finitely many classes by the disjoint balls, and each has mass at most $1.1/d$ by the same squared row bound on a ball of radius $2\alpha$. Discard classes of mass below $.8/d$. Each has at least $.19/d$ of exceptional mass in its chosen $\alpha$ ball, so the total discarded mass is $O(\epsilon)$. The remaining classes are the $C_i$. All distances, the good set and the masses are preserved by translations, since the spectral kernels are invariant under simultaneous translations. The resulting permutation of finitely many positive-mass classes is trivial by strong continuity and connectedness.

The probability of different retained classes is $O(\epsilon)$ by (414) and the separation. On each $C_i^2$, $K/\sqrt d$ lies between $1/2$ and $2$, and
$$
       |K^2-d|\le C K^2(1-\rho(x,y))+C d(a(x)+a(y)),
$$
where $K^2$ here denotes the pointwise square. Integrate and sum, using $d m_i\le1.1$. This gives $\sum_i|m_i-dm_i^2|=O(\epsilon)$ by the marginals and the disagreement bound. Since $d m_i\ge.8$, the first two assertions of (413) follow. The squared kernel $K(x,y)^2$ therefore differs in $L^1$ by $O(\epsilon)$ from the uniform mixture of the products of the conditional measures on each $C_i$. Take square roots, using nonnegativity of the heat kernel, to prove the last assertion.

## Relative probabilities of the two signs

The measure question in (26) concerns the law of exterior observations after restricting the fillings in the interior. A change confined to the interior, applied to every sample with its original probability, preserves the exterior law exactly. If the change has a density with respect to the original law, its conditional mean on the exterior is one. To obtain a relative probability one has to compare the masses of the two sets of fillings.

Use the positive joint law of the bounded gauge-invariant cell variables in the selected state, constructed in the [selection following (77)](CONTINUUM_BUBBLE.md#L1476) and [before (78)](CONTINUUM_BUBBLE.md#L1514). All the following estimates hold for any of the indicated joint limits. They concern ordinary probabilities. They do not require a pointwise product of sharp loop insertions.

In a cell of admissible side $b$, let $O$ be a bounded real gauge-invariant observable transforming by the determinant under signed permutations of the spacetime coordinates about the centre. Only a reversal of spacetime orientation exchanges the signs in this symmetry group. One choice is the determinant average in (74) of the bounded approximation to the polygon deficit of (30) when admitted. Let $M$ be a collection of gauge-invariant observables invariant under this group. For any Borel condition on $M,|O|$ select the two events $E_+,E_-$ by imposing that condition and $O>0,O<0$, respectively. Write
$$
             Y=\mathbf1_{E_+}-\mathbf1_{E_-},\qquad
             p=\mathbb E Y^2 .
$$
The probabilities are $p/2$ each. The estimate is uniform in these conditions and in the depth of the bounded readings. No identification of $O$ with integer charge is used.

Group $2^4$ neighbouring cells into a cube and let $Z_{j,x}$ be the mean of $Y$ over it, where $j$ indexes layers and $x\in\mathbb Z^3$ the transverse positions. Put the cut between layers $-1$ and $0$. Let $\mathcal E$ be the sigma field of the bounded gauge-invariant observations in layers $j<0$ of this joint law. For probability weights $h_x$ of finite support choose a group in layer $n\ge0$ with these weights and a cell in it uniformly, independently of the field. Do not include the chosen position in $\mathcal E$. Denote by $\nu_\pm$ the laws on $\mathcal E$ conditional on the two events at that cell and by $\nu$ the unconditioned exterior law. If $p>0$, then
$$
 \int\left|\frac{d\nu_+}{d\nu}-\frac{d\nu_-}{d\nu}\right|^2 d\nu
                      \le\frac{16}{p(2n+1)}\sum_x h_x^2 .           \tag{415}
$$
For a uniform choice among $N^3$ transverse positions and $n\ge N$ the bound is $8/(pN^4)$. For a single group the factor $N^{-3}$ is absent.

Indeed let $Z_j(h)=\sum_x h_x Z_{j,x}$. In any direction let $C_k$ be the matrix of second moments between two layers at separation $k$, on a fixed finite transverse set. For $k\ge1$, $-C_k$ is positive semidefinite by reflection in the middle plane. The groups ensure that this plane is always a cell boundary. This uses the reflection of the whole condition on the readings. Reflection positivity extends from polynomials to bounded measurable functions of finitely many readings by approximation in the two marginal $L^2$ norms. Positivity of the ordinary second moment of a sum over consecutive layers gives $2\sum_{k\ge1}(-C_k)\le C_0$ as quadratic forms, as in (76a). For varying layer coefficients the diagonal forms therefore bound the full second moment with factor two, by applying Cauchy–Schwarz to each $-C_k$. Iterating in the three transverse directions and using $\mathbb E Z_{j,x}^2\le p$ gives
$$
            \mathbb E Z_0(h)^2\le8p\sum_x h_x^2 .
$$
Put $a_k=-\mathbb E Z_0(h) Z_k(h)$ for $k\ge1$. The matrix $(a_{i+j+1})_{i,j\ge0}$ is positive by reflection at the cut and $(a_{i+j+2})_{i,j\ge0}$ is positive by reflection through the centre of a group layer, also a cell boundary. The two sets of principal minors give $a_{k+1}^2\le a_k a_{k+2}$ for all $k\ge1$. An increase between positive terms would imply geometric growth, contradicting boundedness, and a zero forces all later terms to vanish. Hence $a_k$ is nonincreasing. It follows that
$$
       a_{2n+1}\le\frac{\mathbb E Z_0(h)^2}{2(2n+1)}.
$$
For every bounded exterior variable $F$, reflection Cauchy–Schwarz gives $|\mathbb E F Z_n(h)|^2\le a_{2n+1}\mathbb E|F|^2$. Pass to the exterior sigma field by density. The density difference in (415) is exactly $2\mathbb E[Z_n(h)\mid\mathcal E]/p$, proving the estimate.

One can replace the mean over a group by a single signed event on that cube. Take $O$ to be the average of the sixteen odd readings and impose any invariant magnitude condition on the group. Use $Z_{j,x}=\mathbf1_{E_+}-\mathbf1_{E_-}$ for the group events and $p$ their combined probability. The same proof applies since it used only the change of sign and the second moment. For a fixed group in layer $n$ it gives
$$
         \mathbb E\operatorname{Var}(Z_{n,x}\mid\mathcal E)
                      \ge p\left(1-\frac4{2n+1}\right).
$$
In particular no choice of the centre is needed here. The power $N^{-4}$ in (415) still requires the spatial average.

For either choice let $W>0$ be an exterior density with $\mathbb E W=1$ and $W\in L^2$. Use the selected position as in (415), or take one fixed group. Write $\mathbb P_W$ for the changed probability and $L_\pm=\log(\mathbb P_W(E_\pm)/(p/2))$. With $E=E_+\cup E_-$,
$$
 \left|\tanh\frac{L_+-L_-}{2}\right|
 \le \frac{2\sqrt p\,\|W-1\|_2}{\mathbb P_W(E)}
                \left(\frac{\sum_x h_x^2}{2n+1}\right)^{1/2}.
                                                                    \tag{415a}
$$
Indeed the numerator in the probability ratio on the left is $|\mathbb E (W-1) Z_n(h)|$ and its denominator is $\mathbb P_W(E)$. Apply the conditional second moment bound. In the fixed group case take a single weight one.

**The part unchanged by reflection.** Return to the single-cell events with $E=E_+\cup E_-$ and take a fixed Wilson list $F$ in a bounded ball beyond the cell. Use a separating coordinate direction as time and let $D$ be the free distance from the cell face to the ball. The conditional Wilson mean denotes the mixed pairing with an indicator divided by its probability. For a single cell, $D\ge b$ sufficiently large and $p>0$,
$$
 \begin{aligned}
 \left|\frac{\mathcal W_\xi(F\mid E_+)+\mathcal W_\xi(F\mid E_-)}2
                      -\mathcal W_\xi(F)\right|
       &\le C_F\frac b{D^2}\sqrt{\frac{1-p}{p}},\\
 \left|\mathcal W_\xi(F\mid E_+)-\mathcal W_\xi(F\mid E_-)\right|
       &\le C_F\frac{b^2}{D^3\sqrt p}.
 \end{aligned}                                                     \tag{416}
$$
The first line also applies to any reflection-even event invariant under signed coordinate permutations, using its conditional mean on the left.

Indeed put $X=\mathbf1_E-p$. Across the upper face the mixed pairings give vectors $v_X,v_Y$ on the selected reflection space, with norms at most $\sqrt{p(1-p)}$ and $\sqrt p$ by reflection Cauchy–Schwarz and ordinary Cauchy–Schwarz. Both are centred. This construction extends from polynomials of the bounded readings to the indicators by the same norm bounds. The two vectors satisfy (71) since a quarter turn preserves both readings. Therefore (72) gives
$$
                    \|Q_\lambda v_X\|\le C b\lambda\sqrt{p(1-p)}.
$$
For $Y$ the proof of (76a) gives the stronger bound $\|Q_\lambda v_Y\|\le C(b\lambda)^2\sqrt p$. Indeed the layer sum in (76a) costs at most $C p\sum_x |h_x|^2$ by the proof of (415) with the normalised groups. This bounds the projected norms by reflection in the cut, since pairing against Wilson lists projects onto their reflection space. Taking $h_x=1$ in a cube of $m^3$ positions and summing over $m$ consecutive propagation times gives $c m^7\|Q_\lambda v_Y\|^2\le C p m^3$ when $m b\lambda$ is sufficiently small. For larger $\lambda$ use the norm bound.

Integrate the spectral estimates against the heat and give the centred list half the free distance. Its norm after propagation is at most $C_F/D$ by [clustering](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L139). The two conditional expressions before absolute values are the resulting pairings with $v_X/p$ and $2v_Y/p$, respectively. This proves (416).

The distinction between the two lines persists for positive probabilities. At the two reflected cells let $c_{\alpha\beta}$ be the probability of $E_\alpha$ at the first and $E_\beta$ at the second, using the same orientation at both. Reflection of a transverse coordinate interchanges the signs. Reflection in the separating plane gives
$$
 \begin{aligned}
 4c_{+-}-p^2 &= \mathbb E[X\,\Theta X]+\mathbb E[Y\,\Theta Y],\\
 4c_{++}-p^2 &= \mathbb E[X\,\Theta X]-\mathbb E[Y\,\Theta Y].
 \end{aligned}                                                     \tag{417}
$$
Both terms on the right of the first line are nonnegative. Thus the opposite-sign excess dominates the absolute same-sign excess for nonlinear selections, even after restricting the magnitudes. Summing the two lines leaves the full fluctuation of the occurrence probability. The cancellation in (415) gives no estimate of this term.

**Occurrence and absence with the same observations on one side.** Let $A_+,A_-$ be disjoint events in a time interval of length $s$, interchanged by reflection about its middle plane. Take $s$ an even multiple of $b$, with endpoints on cell boundaries. Write $A=A_+\cup A_-$, $A_0=A^c$, $q=\mathbb P(A)$ and
$$
                 \delta=\mathbb P(A\cap(\tau_s A)^c),
$$
where $\tau_s$ shifts by one interval in time. Keep fixed all the observed variables in the half-space ending $ns$ before the interval, $n\ge0$ an integer. Let $m_+,m_-,m_0$ be the conditional probabilities and $m=m_++m_-$. Then
$$
 \mathbb E[m(1-m)]\ge\delta,\qquad
 \mathbb E[m_+m_-m_0]\ge\frac{\delta^2}4-\frac{q}{8(2n+1)} .        \tag{418}
$$
The product on the left of the second inequality gives the probability of the three specified outcomes in three conditionally independent samples given the same observations, averaged over those observations.

Indeed at $n=0$ reflection Cauchy–Schwarz gives $\mathbb E m^2\le\mathbb P(A\cap\tau_s A)$, by pairing $\mathbf1_A$ against an arbitrary exterior variable of unit $L^2$ norm. Moving the cut away only decreases this squared norm. The one-dimensional argument of (415) for $\mathbf1_{A_+}-\mathbf1_{A_-}$ at spacing $s$ gives $\mathbb E(m_+-m_-)^2\le q/(2(2n+1))$. Now use $4m_+m_-=m^2-(m_+-m_-)^2$ and $\mathbb E[m^2(1-m)]\ge(\mathbb E[m(1-m)])^2$.

**Strict positivity for Wilson observations.** We exhibit events with $\delta>0$ in each selected $SU(2)$ state. First we need a nonzero odd observable. Centre a sufficiently small spatial square $C$ of the [nontriviality theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L891) at zero and use the real fundamental trace for $SU(2)$. For signed coordinate permutations $g$ set
$$
             F_x=\sum_g\det(g)\,g(C+x)
$$
as a linear combination of Wilson insertions. For arbitrarily small $x$ we obtain a nonzero vector $[\tau_{b/2} F_x]$. To see this, put $v_g=[\tau_{b/2}gC]$. For $b$ large enough to contain the lists as in (74), the second difference in the small-square theorem is $\|(1-T(r))[\tau_r C]\|^2>0$, where $r$ is the side of $C$. Hence $v_1$ has a nonzero positive-energy component by injectivity of the heat operator. On a bounded positive-energy interval time shifts of either sign act by the heat multiplier since all lists have a common positive time margin. The summands before the signs are
$$
               \exp\{-E(gx)_0+i\mathbf p\cdot(gx)_{\rm sp}\}\,v_g
$$
in the joint spectral representation. The exponents are distinct linear forms in $x$ almost everywhere. Indeed $E>0$ distinguishes the signed time rows. A coincidence for different spatial rows requires $\mathbf p$ in a proper linear subspace. Such a subspace has zero spectral projection at positive energy. A boost normal to a plane through zero containing the subspace moves each momentum through the plane at most once since the derivative of its normal momentum is the positive boosted energy. Integrate in rapidity, then use strong continuity. If the sum vanished on a neighbourhood of zero, take a countable dense subset there and use independence of distinct exponentials in each fibre, by restriction to a generic line. This would force $v_1$ to vanish on every bounded positive-energy interval.

By (75) a fixed finite depth therefore gives a bounded odd observable $O$ with nonzero projected vector. Its average over a group of sixteen cells still has nonzero projection by the multiplier in (76a). Each spatial factor can vanish only on countably many planes, null by the same boost argument. Let $Y$ be the sign of that average, with value zero at zero, so $p=\mathbb E Y^2>0$.

Take translates $Y_i$ on a line at time spacing $d=2kb$ with $k\ge1/p$ an integer. Use the events $A_\pm=\{Y_0=Y_1=\pm1\}$ in the interval of length $s=2d$ centred between these groups. The midpoint and endpoints are cell boundaries. Here $A_0$ means the two signs fail to agree at a nonzero value. With $A_i'$ denoting the event $Y_i=Y_{i+1}\ne0$, put $d_j=\mathbb P(A_0'\cap (A_j')^c)$. Then
$$
              q\ge p^2/4,\qquad \delta=d_2\ge q^2/(12p).            \tag{419}
$$
Indeed $2q=\mathbb E[Y_0^2Y_1^2]+\mathbb E[Y_0Y_1]\ge p^2-p/(2k)$ by centred reflection positivity and the bound on $a_k$ in (415) at the original group spacing. For $l=\lceil2p/q\rceil$, the probability that $A_0',\ldots,A_{l-1}'$ all occur is at least $q-(l-1)d_1$. On this event the sum of $Y_0,\ldots,Y_l$ has squared magnitude $(l+1)^2$, whereas its second moment is at most $(l+1)p$ by the nonpositive cross terms. Thus $d_1\ge q^2/(4p)$. Finally $d_j$ is half the probability of disagreement and satisfies the triangle inequality. For $j\ge2$ it is nondecreasing by reflection positivity. Indeed for $c_j=q-d_j$ the matrices $(c_{i+l+2})_{i,l\ge0}$ and $(c_{i+l+3})_{i,l\ge0}$ are positive by reflecting the intervals across a common endpoint or the middle of a gap of length $d$. Thus $c_j$ decreases for $j\ge2$ by the log convexity argument of (415). Hence $d_1\le d_2+d_3\le d_2+d_4\le3d_2$.

Consequently the three alternatives have simultaneously positive conditional probabilities on a set of exterior observations of positive measure for sufficiently large $n$. The alternatives concern Wilson observations, and the fixed observations occupy one half-space. For (26) we need the relative masses of fillings differing by one unit of charge with the entire exterior of a ball fixed. Neither that identification nor the dependence of the ratio on $\rho$ follows from (418)–(419).

## Two Wilson squares and the intermediate planes

Fix a sufficiently small spatial square with nontrivial real character in a selected state and take its side as unit. For the connected correlation $G(t,x)$ of parallel copies put
$$
 D(t,x)=G(t+2,x)-2G(t+3,x)+G(t+4,x)
       =\langle S_xv,T(t)v\rangle,\qquad h(t)=D(t,0)\;,
$$
where $v$ is the vector in (5). Here spatial inversion preserves the square and (5) gives $h(t)\le C(1+t)^{-4}$. Taking the differences multiplies the energy measure by $(1-e^{-E})^2$ and leaves its positive support unchanged.

Starting with $u_0=T(R)v$ for $R\ge16$, take $N=\lfloor\sqrt R/2\rfloor$ steps of length $\tau=\sqrt R/(2N)$ with $U=T(\tau)$. At step $j$ choose any set $Y_j$ in the spatial ball of radius $R$ with mutual distances at least $L$, where $L\ge1$ is large enough for (5). Let $P_j$ project orthogonally onto any subspace of the span of the vectors $S_xv$ for $x\in Y_j$ and put $u_j=(1-P_j)Uu_{j-1}$. Then
$$
 \left|h(2R+\sqrt R)-\|u_N\|^2\right|
 \le C\min\left(\sqrt R\int_{|x|\le R}|D(R,x)|^2\,d^3x,\,
                 h(2R)-h(2R+\sqrt R)\right)\;.                    \tag{420}
$$
The bound extends to continuous averages. In that case take any positive contraction $P_j$ satisfying
$$
 \langle f,P_jf\rangle\le C_0\int_{|x|\le R}
                     |\langle S_xv,f\rangle|^2\,d^3x\;.
$$
Here $C_0$ is fixed and the constant in (420) may depend on $C_0$ and the square.

Indeed for the discrete projections the same bound holds with counting measure on $Y_j$ by the lower Gram bound in (5). In both cases $P_j\le C(1-U^2)$ by (11). For counting measure, the Gram kernel of $(1-T(1))^{1/2}(1-P_\Omega)B\Omega$ in that proof is $O((1+|x|)^{-4})$, so its absolute row sums on $Y_j$ are uniformly bounded. Here $P_\Omega$ projects onto the vacuum.

Write $z=u_0$, $d_j=u_j-U^j z$ and
$$
 A=\sum_{j=1}^N\|P_j^{1/2}U^jz\|^2,\qquad
 B'=\sum_{j=1}^N\|P_j^{1/2}U^{2N-j}z\|^2\;.
$$
Since $d_j=(1-P_j)Ud_{j-1}-P_jU^jz$, the contraction $((1-P_j)^{1/2},-P_j^{1/2})$ gives $\|d_j\|^2\le\|(1-P_j)^{1/2}Ud_{j-1}\|^2+\|P_j^{1/2}U^jz\|^2$. Summing yields
$$
 \|d_N\|^2+\sum_{j=1}^N\|P_j^{1/2}Ud_{j-1}\|^2\le A\;.
$$
Thus $\sum_j\|P_j^{1/2}Uu_{j-1}\|^2\le4A$. In the identity $d_N=-\sum_j U^{N-j}P_j Uu_{j-1}$ pair with $U^Nz$ to bound the left side of (420) by $A+4\sqrt{AB'}$. Using $P_j\le C(1-U^2)$, the resulting bounds on $A$ and $B'$ telescope separately to at most $C(\|z\|^2-\|U^Nz\|^2)$.

For the other bound put $\chi=\mathbf1_{B_{R/2}}*\mathbf1_{B_{R/2}}/|B_{R/2}|$ with balls centred at zero. For $t\ge R+1$, $|\beta|\le2$ and any displacement $y$,
$$
 \int\chi(x-y)|\partial_x^\beta D(t,x)|^2\,d^3x
              \le C\int\chi(x)|D(R,x)|^2\,d^3x\;.
$$
Indeed integrate against two copies of the joint spectral measure of $v$. The common Fourier factor $\widehat\chi(p-p')$ is nonnegative. Drop the phase from $y$ and use $|p|^{|\beta|}e^{-(t-R)E}\le C$ by the cone bound. Since $\chi$ is bounded below on $B_{R/2}$, a bounded number of translates covers $B_{R+1}$ with this lower bound. For the discrete sum use also the Sobolev $H^2$ point evaluation bound on disjoint balls of radius $1/3$ about the sites. Thus each summand in $A,B'$ costs at most a constant times the integral in (420), since $\tau\ge1$.

The second bound in (420) persists when each site uses a time difference of an arbitrary local Wilson list. Fix $b\ge1$ and take centred linear combinations $X$ in the ball of radius $b$, normalised by $D_b(X)\le1$ as in (321). For $w_X=[\tau_{4b} X]$ and any unit-separated set $Y$,
$$
 \sum_{y\in Y}\sup_X |\langle S_y(1-T(1))w_X,f\rangle|^2
                \le C_b\langle f,(1-T(1))f\rangle\;.               \tag{421}
$$
Thus the sum on the left can replace the integral bounding $P_j$ for this part of the proof.

Indeed the proof of (323) gives $\|[\tau_s OX]\|\le C b/s$ for $s\ge 2b$, uniformly over orientations, by summing the angular orders at low energy and using the high-energy bound following (324). Split each $X$ into its two parities under time reflection and treat each parity separately. Both parts still have $D_b\le1$. For two lists of the same parity the correlation at spatial separation $y$ is even in the time displacement. For $|y|\ge 20b$ its second time derivative is $O_b(|y|^{-4})$ by the argument of (5) in the direction of $y$. Its difference at times $8b,8b+1$ is therefore $O_b(|y|^{-4})$. This bounds the off-diagonal Gram entries of the translates of $(1-T(1))^{1/2}w_X$, with an independent choice of $X$ at each site. The remaining entries are bounded by the norm estimate. Sum the absolute rows and apply duality to $(1-T(1))^{1/2}f$ to get (421).

For exponential decay it suffices to choose the measurements at each large $R$ so that, for some fixed $\delta>0$, $\|u_N\|^2\le(1-\delta)h(2R+\sqrt R)$. Indeed $|D(R,x)|\le h(R)$ by Cauchy–Schwarz. For $R'=2R+\sqrt R$ and $b(R)=R^4 h(R)$ we get $b(R')\le C_\delta R^{-1/2} b(R)^2$. Since $b$ is bounded, iteration gives $b(R_n)\le C\exp(-c2^n)$ from $R_0$ large enough. The product of the ratios $R_{n+1}/(2R_n)$ converges, so monotonicity gives exponential decay of $h$ and hence of $G(t,0)$ by the spectral theorem.

The second term in (420) shows that whenever $h(2R+\sqrt R)/h(2R)$ tends to one, the residual divided by $h(2R)$ also tends to one uniformly in the measurements. Controlling this residual in the Wilson state remains open.

## Colour correlations in the instanton ensemble

We use the regular gauge instantons of [Lenz, Negele and Thies, (1)–(4), (14), (20)](https://arxiv.org/pdf/0708.1687#page=5). In a four-dimensional cube $B$ of volume $V$ take $N$ independent uniform centres $z_i$, half of each sign, with independent Haar colour rotations $R_i$ in $SO(3)$. Take a fixed positive radius or independent radii with any common law on $(0,\infty)$, independent of all the other variables. Write $P$ for this probability. In the basis $-i\sigma_a/2$ the bracket is the cross product. Absorb the coupling into the connection and put
$$
 A=\sum_i a_i,\qquad
 (a_i)_\mu(x)=2R_i\eta^{\pm}_{\mu\nu}
               \frac{(x-z_i)_\nu}{|x-z_i|^2+\rho_i^2},\qquad
 S=\frac{1}{2}\int_B\sum_{\mu<\nu}|F_{\mu\nu}(A)|^2\,dx\;.
$$
Here $\eta^\pm$ are the two 't Hooft symbols. All fields are written in the frame of a common flat reference connection. Under a change of frame it transforms as a connection and the summands as differences of connections. Thus the curvature $F_i$ of the reference connection plus $a_i$ and the mixed brackets
$$
 (C_{ij})_{\mu\nu}=[(a_i)_\mu,(a_j)_\nu]-[(a_i)_\nu,(a_j)_\mu]
$$
transform by simultaneous conjugation. Write $\|\cdot\|$ for the $L^2(B)$ norm of two-forms. We have $F(A)=\sum_i F_i+\sum_{i<j} C_{ij}$.

For $d\mu_\beta=Z_\beta^{-1}e^{-\beta S}\,dP$ with $\beta>0$ we obtain the following bound, where $\operatorname{Ent}$ denotes relative entropy and $Z_\beta$ normalises the law.
$$
 \beta\,\mathbb E_{\mu_\beta} S+
       \operatorname{Ent}(\mu_\beta\mid P)
       =-\log Z_\beta\le C(1+\beta)N\;.                            \tag{422}
$$
The constant is independent of the radii and the density. By dilation take $V=N$. We prove that with probability at least $e^{-CN}$ the action is at most $CN$.

Partition the cube into equal cubes of side in $[1,2]$. With probability at least $2^{-N}$ each contains at most 32 centres, since before each draw the full cubes occupy at most half the volume. For the counting argument divide the particles into four independent groups with the same numbers of each sign, leaving at most six particles over. Impose the occupancy bound separately on each group and the remainder.

Cut off each summand smoothly to zero within distance one of its centre, keeping it unchanged beyond distance two. Denote the sum of the cut fields in one group by $L$. Its derivatives of order four are uniformly bounded. Indeed each term costs at most $C(1+|x-z_i|)^{-5}$ and the occupancies are bounded. The lower derivatives through order three are bounded by $CN$. Record their values, including order zero, rounded to integers at the cube centres. There are at most $e^{CN}$ records. The first cube has polynomially many choices and Taylor's formula gives a bounded number at each new cube adjacent to a recorded one. The same formula bounds the $C^1$ distance between fields with the same record by a constant.

Given the separate occupancy bounds, the probability of four identical records is $\sum p_k^4\ge e^{-CN}$, where $p_k$ are the record probabilities. Rotate the four groups respectively by the identity and the three coordinate half turns in colour space. The four matrices sum to zero and these fixed rotations preserve $P$. On the image event the total cut field has bounded $C^1$ norm, including the remainder. This counts sets of positive measure in the original integral without changing its weight.

Restore the cores. In its ball of radius one, each core taken alone has bounded action by the single-instanton formula. In its cutoff annulus all terms are bounded. Each core has bounded $L^2$ norm as a one-form and only boundedly many cores meet at a point. The bracket of two cores has squared integral at most $C(1+\log_+(1/|z_i-z_j|))$ when they meet. Indeed integrate $|x-z_i|^{-2}|x-z_j|^{-2}$ within distance two of both centres, splitting at twice their separation. Consequently $S\le C(N+H)$ on the image event, where $H$ sums these positive logarithms over pairs.

On the occupancy event $\mathcal B$ for the groups, $\mathbb E_P[\mathbf1_{\mathcal B}e^{cH}]\le e^{CN}$ for a numerical $c>0$. Given the cube assignments, join particles in the same or neighbouring cubes. The degree is bounded, so a greedy colouring partitions the edges into boundedly many matchings. Apply Hölder across matchings and independence within each, using local integrability of $|z|^{-1}$ in four dimensions. Thus imposing $H\le C'N$ with $C'$ large leaves at least half the probability of the image event. This proves (422).

Write $\mathcal C=\sum_{i<j} C_{ij}$. At fixed $\beta$ and for bounded radii in units of the mean spacing, as $N\to\infty$,
$$
 \mathbb E_{\mu_\beta}\|\mathcal C\|^2
 \le \frac{C_\beta}{\log^2 N}\,
       \mathbb E_{\mu_\beta}\sum_{i<j}\|C_{ij}\|^2\;.                \tag{423}
$$
Under $P$ the two expectations are equal since a rotation occurring just once has mean zero. Each is $O(N^2)$ since $\mathbb E_P|a_i(x)|^2\le C N^{-1/2}$ by integrating the inverse squared distance and the particles are independent. The diagonal sum is at least $cN^2$ for every placement. Indeed in units $V=N$, for each pair take points at distance comparable to $N^{1/4}$ from both centres, occupying at least a fixed fraction of the volume. Each colour map there is a multiple of an isometry on the orthogonal complement of its radial direction, with multiplier comparable to $N^{-1/4}$. The mixed bracket of two such unit maps is bounded away from zero by compactness. If their kernels differ, evaluate on a vector in the first kernel and vary the second argument. For equal kernels the bracket on the common three-space is, up to isometries, $(\operatorname{tr}(O)I-O^t)(u\times v)$ for an orthogonal $O$, which cannot vanish identically.

To bound the sum before squaring, let $M$ count the particles in cubes with occupancy exceeding $N^{1/4}$. Under $\mu_\beta$ the probability of $M>K_\beta N/\log N$ is at most $e^{-N}$ for $K_\beta$ large. Indeed under $P$ take a union over at most $2^N$ subsets of at most $N^{3/4}$ cubes. Each union has relative volume at most $16N^{-1/4}$, so a further union over the particle labels gives the claim by (422). The corresponding $M$ individual curvatures cost at most $CM$ in $L^2$. For the other particles, the norm of $F_i$ on a cube at distance $r$ is at most $C(1+r)^{-4}$ by (5) of Lenz, Negele and Thies and the bounded single-instanton action. Summing on each cube costs at most $CN^{1/4}\log N$, hence $CN^{3/4}\log N$ in $L^2(B)$. Apply (422) to $\mathcal C=F(A)-\sum_i F_i$ to conclude. Thus the off-diagonal terms cancel a fraction tending to one of the diagonal sum.

### Two separated squares

In units of density one write $L=N^{1/4}$ and $B=L[-1/2,1/2]^4$. Take fundamental Wilson squares of side $a$ in the $12$-plane at $Lu$ and $Lv$, where $u$ is uniform on $[-1/4,1/4]^4$ independently of the field and $v=u+\delta e_0$. Call their half traces $W,W'$. Include the common translation in the expectations and put
$$
 \mathcal R(Q)=\frac{\mathbb E_Q[WW']}{\mathbb E_Q[W]\,\mathbb E_Q[W']}-1\;.
$$
This connected correlation divided by the two means is unchanged by multiplicative loop normalisations. For bounded radii, sufficiently small fixed $\delta>0$ and then sufficiently small fixed $a>0$, at each $\beta>0$,
$$
 \liminf_{L\to\infty}\mathcal R(P)\ge1,\qquad
 |\mathcal R(\mu_\beta)|\le C(1+\beta^{-1})a^4\;.                   \tag{424}
$$
In the second estimate take $a$ small enough that the means are at least $1/2$. The constant is independent of the separation for $\delta<1/8$. Under $P$ both raw means tend to zero at fixed $a$, so (424) compares the normalised correlations.

Indeed the distance of a square holonomy from the identity is bounded by the integral of $|F_{12}|$ over the square, by varying one side from zero to $a$ and integrating the conjugated curvature. Thus $1-W\le(a^2/8)\int_{\rm square}|F_{12}|^2$ by Cauchy–Schwarz. Averaging in $u$ costs at most $Ca^4 S/V$. Apply (422) and $|W'|\le1$.

For the independent colours we retain the oscillations in both traces. Write $X_\mu=A_\mu(Lu)/L$ for $\mu=1,2$, and $n_\mu=X_\mu/|X_\mu|$. On each side integrate the component along the positive coordinate direction, subtracting its value at the centre before integrating. Call the resulting three-vectors $Z_1^-,Z_1^+,Z_2^-,Z_2^+$ for the bottom, top, left and right sides. Use $X,Z$ collectively at one or both centres. All comparisons use the common flat frame.

In this calculation cut each summand smoothly to zero within distance $L^{-1/4}$, restoring it beyond $2L^{-1/4}$. The probability of changing either trace is $O(L^{-3/4})$ by the volume of the tubes. Add to the field on and inside each square an independent constant Gaussian pair of covariance $L^{-1}I$. This costs $O(L^{-1/2})$ in mean in the traces by variation of the connection and unitarity. It smooths $X$ with covariance $L^{-3}I$ and leaves $Z$ unchanged.

At fixed centres the limiting covariance $\Sigma$ of $X$ is the second moment of the unit-cube kernels of radius zero over a uniform centre, Haar rotation and equal weights on the two signs. Indeed each particle contributes $L^{-2}$ times the kernel with scaled radius $\rho_i/L$. Convergence in $L^2$ of the kernels follows from the integrable square of the inverse distance. For positive definiteness, in a vanishing linear combination approach one pole along the time axis and multiply by its distance. The two surviving vectors are a common Haar rotation of a fixed orthogonal pair of equal nonzero length. Taking the mean square forces both coefficients to vanish. Repeat at the other pole. For fixed $\delta$ the bounds are uniform on the indicated compact set of centres.

Define $f_L(x,t)\,dx=\mathbb E_P[e^{it\cdot Z}\mathbf1_{\{X\in dx\}}]$ at fixed centres and write $\operatorname{Cov}(Z)=K\log L+O_\delta(a^4(1+|\log a|))$. For one or two squares and bounded $t$ we claim
$$
 e^{\langle t,Kt\rangle\log L/2} f_L(x,t)
 =\gamma_\Sigma(x)+O_\delta\big((a^2+o_L(1))e^{-c|x|}\big)\;,       \tag{424a}
$$
also after one $x$ derivative, where $\gamma_\Sigma$ is the Gaussian density. The conditional Fourier transform here is continuous in $x,t$ by the Gaussian smoothing, so the estimate also applies with $t$ depending on the directions of $x$.

To compute $K$, at distances $r>2a$ expand each side integral to first order. The leading term is $\pm a^2/2$ times the derivative of that field component in the other direction of the square, with error $O(a^3/r^3)$. Above a fixed radius larger than the radii bound, setting the profile radius to zero in the derivative costs $O(r^{-4})$. The derivative of $x/|x|^2$ is $r^{-2}M$ with $M=I-2nn^t$, $n=x/r$. Its squared radial integral gives $\log L$. The two centres have zero cross coefficient since they are separated by $\delta L$. On the differences $Y_1=Z_1^--Z_1^+$, $Y_2=Z_2^+-Z_2^-$ the coefficient is
$$
 K_Y=\frac{4\pi^2a^4}{9}
       \begin{pmatrix}5&1\\1&5\end{pmatrix}\otimes I_3\;.          \tag{424b}
$$
Indeed spherical averaging gives $\mathbb E M_{ik}M_{jl}=(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/6$. Contract $-M_{\cdot 2},M_{\cdot 1}$ with the rows $\eta_{1\cdot},\eta_{2\cdot}$. Their mean squared norms are $5/6$ and their mean inner product $1/6$. Multiply by $4a^4$, sphere area $2\pi^2$ and the Haar factor $1/3$.

Within $2a$ of a centre the integrals of the second and third powers of a single contribution to $Z$ are $O(a^4)$ by Jensen along the sides and integration of $r^{-2},r^{-3}$ in four dimensions. Outside use $Ca^2/r^2$. This proves the covariance error above, including the cross integral bounded by $C_\delta a^4$. It gives also $\operatorname{Cov}(X,Z)=O_\delta(a^2)$ by integrating the additional kernel $C/(Lr)$, and the sums of third absolute moments of the individual contributions to $X,Z$ are $O(L^{-2}),O(a^4)$ respectively.

For $w=\xi-i\lambda$ with $|\lambda|\le1$, $|\xi|\le L^{7/4}$, independence gives
$$
 \log\mathbb E_P e^{iw\cdot X+it\cdot Z}
 =-\tfrac12\mathbb E_P(w\cdot X+t\cdot Z)^2
 +O\left(a^4+\frac{(1+|\xi|)^3}{L^2}
          +\frac{(1+|\xi|^2+\log L)^2}{L^4}\right).
$$
Indeed the imaginary part of the phase per particle is $O(L^{-3/4})$. Use the third moment bound in Taylor's formula. The squared errors in taking logarithms sum to the last term by centring and the individual second moments. After restoring the prefactor in (424a), the real part of the logarithm is at most $C_\delta-c_\delta|\xi|^2$. The remaining Fourier tail, even with one derivative, is negligible by the Gaussian factor $e^{-|\xi|^2/(2L^3)}$ and the bounded exponential moment of $\lambda\cdot X$. Inverting the transform of the measure weighted by $e^{\lambda\cdot X}$ proves (424a). Indeed the difference of the corrected exponent and the Gaussian exponent on the inner region is bounded by $C_\delta(a^2+o_L(1))(1+|\xi|)^4$, which integrates against the Gaussian bound. Choose $\lambda$ along $x$.

We next justify replacing each side by the rotation about $n_\mu$ through the signed angle
$$
             aL|X_\mu|+n_\mu\cdot Z_\mu^\pm
$$
with the sign of traversal applied to the whole expression. Except on a set of probability $O_\delta(L^{-1/4}\log L)$ all $|X_\mu|\ge L^{-1/8}$ and the total variations of the field along the sides and the segments from the centres to their endpoints are bounded by $L^{1/8}$. Use (424a) at zero and the bound $C\log L$ on the second moment of a field derivative, obtained by integrating the square of $C(r+L^{-1/4})^{-2}$. On this event the unit direction along a side differs from $n_\mu$ by $O(L^{-3/4})$ with variation of the same order. Rotate to this direction by a smooth local choice of frame near the identity. The endpoint rotations and the integrated derivative of the frame cost $O(L^{-3/4})$ in the closed trace by unitarity. Replacing the magnitude by its projection onto $n_\mu$ costs $O(L^{1/4}/L^{7/8})$. Thus the total error in either moment is $O_\delta(L^{-1/5})$.

Expand each rotation with the projections $(I+s n_\mu\cdot\sigma)/2$, $s=\pm1$. Terms with different signs on opposite sides contain $e^{\pm iaL|X_\mu|}$. Their expectation costs $O_\delta((aL)^{-1})$ by one radial integration by parts using (424a). The coefficients of $Z$ depend only on directions, so the derivative does not act on them. With matching signs $s,t$ on the two pairs of sides the half trace of the four projections is $(1+st c)^2/8$, where $c=n_1\cdot n_2$. The remaining phase is $\pm(s n_1\cdot Y_1+t n_2\cdot Y_2)/2$. Thus by (424b) the angular weight after summing signs is
$$
 H_\ell(c)=\frac14\sum_{\epsilon=\pm1}(1+\epsilon c)^2
                   e^{-\ell(5+\epsilon c)},\qquad
 \ell=\frac{\pi^2}{9}a^4\log L\;.
$$
Put $h_\ell=\int_{-1}^1H_\ell(c)\,dc\asymp e^{-4\ell}(1+\ell)^{-3}$. For $k=1,2$ the moment of the product of the $k$ traces at distinct centres equals the Gaussian expectation of the product of these angular weights, up to
$$
 C_\delta(a^2+o_L(1))h_\ell^k+O_\delta(L^{-1/5}+(aL)^{-1})\;.
$$
Indeed the absolute error in (424a) integrates in the radial variables at bounded cost, leaving independent surface measures in the error bound. The last two errors are $o(h_\ell^2)$ for fixed $a$ with $8\pi^2a^4/9<1/5$.

Each Gaussian expectation of $H_\ell$ is comparable to $h_\ell$ uniformly in the central region, by the upper and lower bounds on its angular density. We show that by taking $\delta$ small enough, the Gaussian joint mean exceeds any prescribed multiple of $h_\ell^2$ for all sufficiently large $L$. Put $d=\delta\sqrt{\log(1/\delta)}$. For the limiting Gaussian pair the covariance of $(X(u), (X(v)-X(u))/d)$ is bounded above and below uniformly as $\delta\downarrow0$. Indeed the calculation of (424b) with the same column $M_{\cdot 0}$ in both rows gives the covariance of the increment as $(20\pi^2/9)d^2 I_6+O(\delta^2)$. Use Taylor's formula outside distance $2\delta$ with error $O(\delta^2/r^3)$ and integrate the squared kernels inside. The cross covariance with $X(u)$ is $O(\delta)$ by integration of $C\delta/r^3$ outside.

Consequently the joint density is at least $c_0 d^{-6}$ for $1\le|X_\mu(u)|\le2$ and $|X(v)-X(u)|\le d$. The measures $H_\ell(c)\,dc/h_\ell$ converge to equal atoms at $\pm1$. Restrict both angle cosines to $1-c\le(d/100)^2$, the first directions at the two points to within $d/100$ and the corresponding radii to within $d/100$. The two radial restrictions cost a factor $d^2$ and the directional restriction another $d^2$. These choices lie in the stated density bound and give at least $c_1 d^{-2} h_\ell^2$. Choose $\delta$ small, then $a$ small to absorb the errors in the moments. The estimates are uniform in $u$, giving (424).

If $aL\to\infty$ and $a^4\log L\to0$, the unnormalised connected correlation under $P$ itself stays bounded below for small fixed $\delta$. Indeed $H_0(c)=(1+c^2)/2$ is the average of the half trace of the group commutator over two independent uniform rotation angles. Its Gaussian variance is positive by nondegeneracy, and the two angle cosines converge jointly in law to identical copies as $\delta\downarrow0$. Bounded convergence gives the claim. The upper bound under $\mu_\beta$ still tends to zero.

### Comparison with the continuum state

Let $a=u_{\rm ref}L_0^{-q}$ now denote the side in the [small-square theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L891), writing $u_{\rm ref}$ for the reference length and $L_0$ for the blocking factor. For $q$ sufficiently large and at the same separations $t=\delta L\gg a(\log q)^{80}$ the selected continuum state satisfies
$$
       0\le G_q(t,0)\le C a^2(\log q)^{160}/t^2\;.                  \tag{425}
$$
Indeed the bound on the centred square vector in the [proof of (22)](CONTINUUM_BUBBLE.md#L394) is $C d_q/t$ at time $t/2$, with $d_q\asymp a(\log q)^{80}$. Its squared norm is the connected correlation. The one-square mean tends to one as $q\to\infty$, so the same bound up to a constant holds for the ratio in (424). Thus the persistent relative correlation of the independent colours is absent. This estimate uses no decomposition of the Wilson state into instantons.

There is a quantitative obstruction to a direct change of probability. Restore arbitrary density $N/V$. For $a$ sufficiently small compared with the box width, suppose a probability $Q$ on the collective coordinates reproduces the one-square mean and the connected correlation at time $2a$ of the selected state using the fundamental traces times a common factor $b_q$, with the same translation average as above. Then
$$
  \frac{\operatorname{Ent}(Q\mid\mu_\beta)}{V}
       \ge \frac{c\beta}{a^4 q^2}-C(1+\beta)\frac NV\;.            \tag{426}
$$
Indeed if either raw mean is below $1/2$, the square bound in (424) already gives $\mathbb E_Q S/V\ge c/a^4$. Otherwise $|b_q|$ stays bounded since the continuum one-square mean tends to one. By convexity and the [small-square limits](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L898) the connected correlation at $2a$ is at least $c/q^2$ in every selected state. Applying the same square bound to the covariance gives $\mathbb E_Q S/V\ge c/(a^4q^2)$. Now use $\operatorname{Ent}(Q\mid\mu_\beta)=\operatorname{Ent}(Q\mid P)+\beta\mathbb E_Q S+\log Z_\beta$ and (422).

Consequently fixed density and bounded relative entropy per volume cannot reproduce the Wilson correlations at all small scales, even with shrinking radii. The estimate (424) gives no decrease with distance in the weighted ensemble. How the colour correlations in (423) interact with the remaining quantum fluctuations in the selected state is open.

### Cost of a coherent two-loop signal

For (424) put $Y=W/\mathbb E W-1$, $Y'=W'/\mathbb E W'-1$ with the two means including the common translation. Put $J$ equal to the average of $YY'$ over this translation at fixed field. For large $L$,
$$
 P(J>1/4)\ge c h_\ell^2,\qquad
 \mu_\beta(|J|>1/4)\le \exp(-c\beta V/a^4)\;.                      \tag{427}
$$
The first bound follows from $\mathbb E_P J\ge1/2$ and $|J|\le C/h_\ell^2$ for large $L$. Under $\mu_\beta$ the square bound gives $|J|\le C a^4(S/V+1+\beta^{-1})$. On the indicated event $S\ge c V/a^4$ for small $a$, so use (422).

There is also an exponential cost in the positive law of the [bounded Wilson measurements](CONTINUUM_BUBBLE.md#L1514) in a selected state. Take the same square of sufficiently high fixed level $q$ in cells of a fixed compatible width $b$ and take the depth $j$ large enough depending on $q$. For $m$ translated pairs on the grid of step $2b$, use $Y=H_j/\mathbb E H_j-1$ at each end, where $H_j$ approximates the fundamental loop. For a common nonzero grid displacement and distinct starting points,
$$
 \mathbb P_{\xi,j}\left(\left|\frac1m\sum_{i=1}^m Y_iY'_i\right|>1/4\right)
                   \le 2e^{-c_{q,j}m}\;.                            \tag{428}
$$
The same argument bounds averages over a common shift of the grid under any coupling of the shifted laws, by convexity of the exponential. In particular one may tile the central region by $m\asymp_b V$ grid cubes and average the offset inside a cube by finite quadratures and weak limits. Rounding the displacement to a grid step and the region to whole cubes preserves (427), since the estimates there are uniform for $\delta$ in a sufficiently small neighbourhood and the starting points in the central region.

Indeed the absolute mixed moment of $k$ distinct $Y$ is at most $\epsilon^k$ with $\epsilon<1/8$. The same bound holds for the sharp insertions normalised by their mean and centred. To see this, the [reflected product for $G_1$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061) gives cost $o_q(1)$ per copy of the deficit. Subdivide the $b$-cell as in (159) and use the same interior placement in each cell, with the step $2b$ preserving the reflection parity. The [mixed estimate preceding (81)](CONTINUUM_BUBBLE.md#L1540) preserves this cost in the selected state and replacing the insertion by $H_j$ adds at most $C_q\eta_q^j$ per factor by (74). Centring at the mean costs at most another copy of this bound before division by the mean, which tends to one in the indicated order.

For a matching of $n$ disjoint pairs we obtain
$$
 \mathbb E_{\xi,j}\exp\left(s\sum_{i=1}^n Y_iY'_i\right)
        \le \exp\big(n(|s|\epsilon^2+C_{q,j}s^2)\big)
$$
for sufficiently small $|s|$. Indeed use boundedness to replace each exponential by $1+sY_iY'_i$ at multiplicative cost $e^{C_{q,j}s^2}$, then expand. The pairs are a union of two matchings by alternating along each chain of translates. Cauchy–Schwarz and a fixed small $s$ of either sign give (428). Only the multilinear bound applies directly to the sharp insertions. The constant $C_{q,j}$ uses the fourth power of the uniform bound on $Y$, which can grow with $j$.

In particular a signal above this fixed threshold contributes at most $C_{q,j}e^{-c_{q,j}m}$ to the averaged pair expectation in (428). The event controls coherence at fixed amplitude. It does not control an amplitude tending to zero with separation.

For the sharp Wilson insertions one can compare the two ensemble laws and the continuum functional without taking a depth limit. Keep the normalisation $Y=W/\mathbb E W-1$ and its primed version, now using the mean averaged over positions and labels within each of the two families of squares. In the selected state use $\mathcal W_\xi$ in place of $\mathbb E$. Put $m\asymp_{q,\delta} L$ pairs at displacement $\delta L e_0$. Choose the first times in $m$ disjoint intervals of width $b$ separated by gaps $2b$ inside $[-\delta L/4,\delta L/4]$, with $b$ a fixed sufficiently large cell width. Average independently over the first position of each pair, uniformly on its interval times the central spatial cube of side $L/2$. Include this averaging in each functional $Q$ and form
$$
 \mathcal Z_Q(s)=Q\left(\prod_{i=1}^m(1+sY_iY'_i)\right)\;.
$$
For $s=c_\delta h_\ell^4$ with $c_\delta>0$ sufficiently small, $a$ sufficiently small as in (424) and $L$ large,
$$
 \log \mathcal Z_P(s)\ge ms/2,\qquad
 \log \mathcal Z_{\mu_\beta}(s)\le ms/8,\qquad
 |\mathcal Z_{\mathcal W_\xi}(s)|\le e^{ms/8}\;.                             \tag{429}
$$
Here $ms\to\infty$ since $16\pi^2a^4/9<1$. Under $P$ the average over $i$ of $\mathbb E_P[Y_iY'_i]$ is at least $3/4$ by the bounds proving (424), which are uniform over this region. Each product has modulus at most $C_\delta h_\ell^{-2}$. Apply Jensen to the logarithm and use $\log(1+x)\ge x-x^2$ for $|x|\le1/2$.

Under $\mu_\beta$ the two pooled means differ from one by at most $C_\delta a^4(1+\beta^{-1})$, since the sampling regions together have volume comparable to $V$. At fixed field the sum of the placement averages of $|Y_iY'_i|$ is at most $C_\delta ma^4(1+\beta^{-1}+S/V)$ by the square bound. Independence of the placements therefore gives the second estimate for small $a$ using
$$
 \log\mathbb E_{\mu_\beta}e^{rS}
   =\int_{\beta-r}^\beta\mathbb E_{\mu_t}S\,dt
   \le C r(1+\beta^{-1})V\;,
$$
from (422) for $r=C_\delta msa^4/V\le\beta/2$.

In the selected state all the loop times are separated by at least $2b$. By the $G_1$ interval bound in the proof of (20) and convergence of the single mean to one, the centred normalised insertion in its time interval has norm at most $\epsilon_q=o_q(1)$ uniformly in position. By [interval composition](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1144) the term from any $k$ pairs costs at most $\epsilon_q^{2k}$. Summation proves (429). This uses the sharp correlations only at disjoint placements.

### Isolating the mixed brackets at fixed coupling

Retain all interactions between individual curvatures by taking $\widehat\mu_\beta$ with density proportional to $\exp(-\beta\|\sum_iF_i\|^2/2)$ relative to $P$. Thus only $\mathcal C$ has been deleted from the curvature in the action. The Wilson loops in both laws are evaluated in the full superposition. Suppose the radii are at most $\rho_*\le C$ and $0<\beta\le\beta_0$. If
$$
     \epsilon=\beta\rho_*^4(1+\log(L/\rho_*))^2,\qquad
                         \epsilon\log L\le C_0\;,                  \tag{430}
$$
the lower bound in (424) holds also for $\widehat\mu_\beta$, with $a$ taken sufficiently small depending on $\delta,\beta_0,C_0$ and the radius bound. In particular for any fixed $\beta>0$ we can take $\rho_*\le C(\log L)^{-3/4}$ and a fixed small square. The comparison concerns the normalised correlation since the individual means under $\widehat\mu_\beta$ tend to zero. For $aL\to\infty$, $a^4\log L\to0$ the lower bound for the raw covariance after (424) also persists. This last comparison gives suppression of the raw covariance by the mixed brackets when $a^4/\beta\to0$, including fixed bounded radii with $\beta=(\log L)^{-3}$.

First include the individual weights $\exp(-\beta\|F_i\|^2/2)$ in the independent one-particle probabilities $P_i$. Their densities relative to the original ones are bounded. They differ from one by $O_{\beta_0}(L^{-1})$ outside a boundary layer of width $L^{1/4}$, since the omitted action at boundary distance $r$ costs $C\min(1,\rho_*^4/r^4)$ and the whole-space action is constant. Thus the proof of (424a) for independent particles still applies. The boundary layer contributes $o(1)$ to the covariance of $X$ and $O(a^4)$ to that of $Z$ since its distance from the squares is of order $L$.

For $V_{ij}=\beta\langle F_i,F_j\rangle$ we have
$$
   \sup_{z_i,R_i,\,0<\rho_i\le\rho_*}\int |V_{ij}|\,dP_j\le C\epsilon/N,
   \qquad \sum_{i,j\in I,\ i<j}V_{ij}\ge-C\beta |I|\;.
$$
For any $i\ne j$ the first bound uses $\int_B|F_i|\le C\rho_*^2(1+\log(L/\rho_*))$ twice, integrating also over the second centre. The second follows by completing the square on any subset $I$.

For $k=|I|\ge2$ let $c_I$ be the sum over connected graphs on $I$ of the products of $e^{-V_{ij}}-1$ on their edges. Then
$$
       |c_I|\le C^k\sum_{T\ {\rm tree\ on}\ I}
                                  \prod_{ij\in T}|V_{ij}|\;.
$$
Indeed order edges by increasing $V_{ij}$ with fixed tie breaking. Group the graphs by the tree obtained by adding edges in order unless they close a cycle. For a given tree the optional edges are those later than every edge of the tree path joining their endpoints. Their sum supplies the exponential of minus the sum of their potentials. Within each component of the negative tree edges every nonnegative edge is optional. The sum of optional potentials there is at least the sum of all potentials on the component. Optional edges between components are nonnegative. Apply the second bound above and $|V_{ij}|\le C\beta$.

For the smoothed variables of (424a), keeping the potentials unchanged, write $y_i=w\cdot X_i+t\cdot Z_i$ for the contribution of particle $i$, $m_i=\mathbb E_{P_i}e^{iy_i}$ and
$$
 b_I(y)=\int c_I\prod_{i\in I}\frac{e^{iy_i}}{m_i}\,\prod_{i\in I}dP_i\;.
$$
For the inner Fourier region of (424a) put $D=1+|\xi|^2+a^4\log L$. We have $|1-m_i|\le CD/N=o(1)$ by centring and the second moments. Uniformly in the label $i$,
$$
 \sum_{I\ni i,\,|I|\ge2}2^{|I|}|b_I(y)|\le C\epsilon,\qquad
 \sum_{|I|\ge2}2^{|I|}|b_I(y)-b_I(0)|\le C\epsilon D\;.             \tag{431}
$$
Indeed each tree integrates from its leaves at cost $(C\epsilon/N)^{k-1}$. For the first sum there are at most $\binom{N-1}{k-1}k^{k-2}$ choices. In the difference, simultaneous colour rotation makes the linear term in $\sum_{i\in I}y_i$ integrate to zero against $c_I$. The absolute Taylor remainder including the change of the denominators is at most $C^k\sum_{j\in I}(|y_j|^2+D/N)$ since $|\Im y_j|\le C L^{-3/4}$. Root the tree at $j$ and integrate that particle last at cost $CD/N$, then sum over $j$. Both series converge for $L$ large by (430).

For a label set $J$ let $Z_J(b)$ sum the products of $b_I$ over disjoint families of subsets of $J$ of size at least two, including the empty family. For the full label set the interaction multiplies the independent characteristic function by $Z_J(b(y))/Z_J(b(0))$, by expansion in connected components. Interpolate linearly between $b(0)$ and $b(y)$. At every point $|Z_{J\setminus\{i\}}/Z_J|\le2$ by induction. Indeed separate the sets containing $i$ and divide by $Z_{J\setminus\{i\}}$. The difference from one is bounded by the first sum in (431). Differentiating $\log Z_J$ along the interpolation now costs at most the second sum in (431), by removing one set and bounding the ratio by $2^{|I|}$.

The change in the logarithm of the characteristic function is therefore at most $C\epsilon D$. This is absorbed in (424a) since $\epsilon\to0$ and $\epsilon a^4\log L\le C_0 a^4$. The outer Fourier estimate only uses the independent Gaussian smoothing and the exponential moment at $\xi=t=0$. The cutoff probability and derivative estimate used after (424b) persist as well. For a nonnegative one-particle function the component containing its label costs at most a constant times its $P_i$ mean, by the rooted tree estimate and the ratio bound, allowing a singleton with $c_{\{i\}}=1$. For the squared derivative of the field, terms in different components vanish by separate simultaneous rotations. Within a component use $|\sum_{i\in I}d_i|^2\le |I|\sum_{i\in I}|d_i|^2$ for the individual derivatives and absorb the extra factor in the convergent tree sum. Thus (424a) and the subsequent moment estimates hold for $\widehat\mu_\beta$. The lower bounds in (427) and (429) persist with $P$ replaced by $\widehat\mu_\beta$ at fixed $\beta$ under (430).

### A measurement of the relative colour directions

For a pair of adjoint loops the correlation persists in the model without the mixed brackets even before normalisation at fixed loop size. Keep the geometry there and fix $\beta>0$. Write $W_{\rm ad}$ for the adjoint trace divided by three, and use a prime at $v$. For $Q=P$ or $Q=\widehat\mu_\beta$ under (430), sufficiently small fixed $\delta>0$ and then sufficiently small fixed $a>0$,
$$
 \liminf_{L\to\infty}\operatorname{Cov}_Q(W_{\rm ad},W'_{\rm ad})\ge c_0,\qquad
 \liminf_{L\to\infty}
 \frac{\operatorname{Cov}_Q(W,W'_{\rm ad})}{\mathbb E_Q W}\ge c_0 \;. \tag{432}
$$
Here $c_0>0$ is independent of $a$ and the lower bounds hold also for fixed starting positions in the central region. In the full action law, after the common translation average, both quantities are bounded in modulus by $C(1+\beta^{-1})a^4$ by the square bound of (424) and $1-W_{\rm ad}\le(8/3)(1-W)$. In the selected continuum state both are bounded by $C a^2(\log q)^{160}/t^2$ at the separations of (425), by reflection Cauchy–Schwarz applied to the two characters separately.

To see which term is measured, use the adjoint rotations in the proof of (424). Their weights are $-1,0,1$. Unequal weights on opposite sides cost $O_\delta((aL)^{-1})$ by the same radial integration. For matching weights $s,t$ on the pairs of sides the phase is now $s n_1\cdot Y_1+t n_2\cdot Y_2$ up to sign. By (424b) the factor is $e^{-\ell(10s^2+10t^2+4st c)}$, at most $e^{-10\ell}$ for a nonzero pair. For zero weight the two projections are $n_i n_i^t$. The normalised trace of their alternating product is
$$
 \Phi(c)=\frac{c^4}{3}
        =\frac{(1-|[n_1,n_2]|^2)^2}{3}\;.
$$
Thus the adjoint means and joint moment converge to those of $\Phi(c_u),\Phi(c_v)$ in the limiting Gaussian law. At Fourier argument zero in (424a) the error tends to zero for fixed $a$, since the terms involving $Z$ vanish and the correction (431) is $O(\epsilon(1+|\xi|^2))$. As $\delta\downarrow0$ the limiting covariance tends to the strictly positive variance at $u$. This holds uniformly on the central region by continuity and nondegeneracy, and also after the common translation average.

For the mixed pair the same expansion gives
$$
 \frac{\mathbb E_Q[W W'_{\rm ad}]}{\mathbb E_Q W}
 =\frac{\mathbb E_\Sigma[H_\ell(c_u)\Phi(c_v)]}{\mathbb E_\Sigma H_\ell(c_u)}
     +O_\delta(a^2)+o_L(1)\;.
$$
Indeed the absolute Fourier error integrates to $O_\delta(a^2+o_L(1))h_\ell$ and the other errors are $o(h_\ell)$. The Gaussian quotient tends to $1/3$ on sending $L\to\infty$ and then $\delta\downarrow0$. The angular weight concentrates on $|c_u|=1$. Its normalisation is comparable to $h_\ell$, so the Gaussian density bound permits restriction of both radii at $u$ to a compact subinterval of $(0,\infty)$ with arbitrarily small error. There, given the vectors at $u$, the Gaussian vectors at $v$ converge to them in probability uniformly by the covariance estimate after (424b). Since the unweighted adjoint mean stays strictly below $1/3$, this proves (432).

The signal in (432) has an extensive entropy cost already on the measured variables. Use two cubes of side $\delta L/4$ with centres $0,\delta L e_0$. Take $m\asymp_{b,\delta} L^4$ disjoint pairs of cells on the grid of (428), with the displacement rounded to a grid step. Divide each adjoint measurement by its own mean and subtract one. Denote by $Q_L$ the joint law of these variables under $\widehat\mu_\beta$, and by $P_L$ their law from the bounded adjoint approximations in the selected state. For sufficiently high fixed $q$, then sufficiently large fixed $j$,
$$
                   \operatorname{Ent}(Q_L\mid P_L)\ge c_{q,j}m\;. \tag{433}
$$
Indeed let $J$ average the $m$ products. The pointwise Gaussian calculation in (432) bounds $\mathbb E_{Q_L}J$ below by a constant $c>0$ uniformly in $a$ small. The matching estimate of (428) applies to the adjoint character by the same small-square theorem. Take $\epsilon^2<c/4$ there. For any law $Q$ of the measured variables with $\mathbb E_Q J\ge c$ and small $s>0$,
$$
 \operatorname{Ent}(Q\mid P_L)\ge smc-\log\mathbb E_{P_L}e^{smJ}
                  \ge m(3sc/4-C_{q,j}s^2)\;.
$$
Fixing $s$ sufficiently small proves (433) and shows that the bound uses only the mean of the paired statistic. For the comparison with $\mu_\beta$ use the regional means and the common offset average of (427) in the two model laws. On a sufficiently small central cube the adjoint means vary by $o_\delta(1)+o_L(1)$ by continuity of the limiting angular density. Thus the mean product under $\widehat\mu_\beta$ retains a positive lower bound. Under $\mu_\beta$ the upper tail bound in (427) applies with constants depending on $\delta$, by the same adjoint deficit inequality as above.

### Coupling to the angular observable

One can bound what the sharp loop detects even when the observable on the other side of the reflection plane depends on the other fluctuations. For either character in (432) write $Y_x$ for the centred square divided by its mean at a fixed positive time, with spatial centre $x$. Take $x$ on a cube of $n^3$ sites at fixed spacing at least one in the central eighth of the spatial box, $n\asymp L$ a power of two. In the selected state let $B_x$ be any observables of the joint law of bounded gauge-invariant measurements on the negative side, with
$$
  \|B_x\|_2\le1,\qquad
  \|B_x-B_y\|_2\le K(|x-y|/L)^\alpha,\qquad 0<\alpha<1\;.
$$
The mixed pairing of (75) satisfies
$$
 \frac{1}{n^3}\sum_x|\mathbb E_\xi[Y_xB_x]|
                      \le C_{q,\alpha}(1+K)L^{-\alpha}\;.          \tag{434}
$$
All constants are independent of the number and depths of the measurements defining $B_x$. The proof uses only the bounds in reflection norm, which is dominated by the ordinary $L^2$ norm for these measurements. Thus (434) holds also in any joint extension preserving reflection positivity across this plane and the sharp Wilson correlations.

Choose phases $s_x$ to remove the absolute values. For a cube $U$ of $k^3$ sites the reflected norm of $k^{-3}\sum_{x\in U}s_xY_x$ is at most $C_q/k$. Indeed its squared norm is bounded by $C_q k^{-6}\sum_{x,y\in U}(1+|x-y|)^{-2}$ by [clustering](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L139) and the fixed time margin. Approximate $B_x$ by its value at a representative of each dyadic cube. The coarsest pairing costs $C_q/n$ by reflection Cauchy–Schwarz. At side $k$ the change from the parent costs at most $C_{q}K k^{-1}(k/n)^\alpha$ after summing the volumes. Sum to $k=1$. This proves (434), using the [mixed reflection bounds](CONTINUUM_BUBBLE.md#L1540) for the sharp insertions.

The function $\Phi$ of the relative angle satisfies the variation bound with $\alpha=1/2$ under $\widehat\mu_\beta$. At each spatial site take $B_x=\Phi(c)$ from the superposition on the opposite side at fixed negative time. This is a simultaneous colour invariant relative to the flat reference. For the scaled central vectors $X=A/L$ before smoothing, and physical separation $1\lesssim r\le L/2$, we have
$$
 \mathbb E_{\widehat\mu_\beta}|X(z)-X(z')|^2
       \le C (r/L)^2 (1+\log(L/r))\;.
$$
Here $z,z'$ are physical positions. Use the component estimate after (431) for sums of centred one-particle differences. Within $2r$ of either point integrate the squared inverse distance, and further away integrate $Cr^2$ times the inverse fourth power of the distance. The same argument on the cutoff balls shows that the mean square change to the smoothed vector of (424a) is $O(L^{-5/2})$, including the extra Gaussian.

The smoothed vector in each direction has a bounded density by (424a) at zero Fourier argument. For a smoothed vector of length at least $s$, the change in direction is at most $2/s$ times the change in the vector. Thus for $s=(r/L)^{1/3}$ the mean squared increment of the angle observable is bounded by
$$
 C s^3+C s^{-2}\big(L^{-5/2}+(r/L)^2(1+\log(L/r))\big)\le C' r/L\;.
$$
This also bounds the error of using the smoothed angle at the loop centre in place of the one across the plane, for fixed separation at least one. Its contribution even after dividing the fundamental insertion by its mean is $O(L^{-1/2}/h_\ell)=o(1)$. At the loop centre inserting the angular factor in the projection calculation simply multiplies the angular weight by $\Phi(c)$. Thus the same variance and concentration arguments as in (432) give a positive lower bound for the left side of (434) in the law with the brackets deleted.

The same lower bound up to a constant can be detected entirely with closed traces. Take the average of adjoint squares in a spatial cube of side $\delta L/4$ centred at $x$, translated back by $\delta L$ in time from $Y_x$. The adjoint traces have modulus at most one, so $B_x$ has increments bounded by $C\min(1,|x-y|/(\delta L))$. The lower bounds in (432) hold pointwise in the starting position and uniformly for these displacements. Indeed the cross integral in (424a) is bounded for scaled separations in $[\delta,2\delta]$ and the limiting Gaussian vectors approach one another uniformly as $\delta\downarrow0$ by translation continuity of the kernels. Apply (432) before the spatial average, centring at each position. After the common translation average the coupling of the centred loop to any such bounded signal in the full model is $O_\beta(a^4)$ by the integrated deficit estimate. In the selected state (434) also covers nonlinear measurements with the indicated variation. The comparison excludes a persistent observable response to this angle. It does not identify a decomposition of the quantum action into individual and mixed curvatures.

### The sign when the mixed brackets are restored

The action difference has order $N^2$ under $\widehat\mu_\beta$. Keep (430) at fixed $\beta>0$, set $S_0=\|\sum_iF_i\|^2/2$, $D=(S-S_0)/N^2$ and weight $\widehat\mu_\beta$ by $e^{-\theta D}$ divided by its mean. The full law is at $\theta=\beta N^2$. Take centres $0,\delta L e_0$ without translation averaging. For two fundamental loops and also for two adjoint loops,
$$
 \left.\frac{d}{d\theta}\log(1+\mathcal R_\theta)\right|_{\theta=0}
                  \le -c<0                                                 \tag{435}
$$
for sufficiently small fixed $\delta$, then sufficiently small fixed $a$, then all large $L$. For the adjoint pair the derivative of the raw covariance is strictly positive. Thus the change in the means matters even for the sign. These are first variations at the law with the brackets deleted.

Let $G$ denote the centred Gaussian field of all four scaled components on the unit cube $B_1$, with the covariance of the zero-radius kernels as in (424a). Put
$$
 \mathcal E(G)=\frac12\int_{B_1}\sum_{\mu<\nu}
                   |G_\mu(z)\times G_\nu(z)|^2\,dz\;.
$$
For products with at most one trace at each of the two centres, insertion of $D$ in the moment estimates of (424) and (432) inserts $\mathcal E(G)$ in the Gaussian expectations. The error for $k$ fundamental traces is $O_\delta(a^2+o_L(1))h_\ell^k$ and is $o_L(1)$ for $k=0$. We give the estimates since the fundamental means tend to zero.

For $f_i=a_i(Lz)/L$ and its cutoff version $f_i^*$ used before (424a), radial integration gives uniformly in $z$
$$
 N\mathbb E_{P_i}|f_i|^2\le C,\quad
 N\mathbb E_{P_i}|f_i-f_i^*|^2\le C L^{-5/2},\quad
 N\mathbb E_{P_i}|f_i^*|^4\le C L^{-4}\log L\;.
$$
The first two bounds give a mean squared error $O(L^{-5/2})$ under $\widehat\mu_\beta$ in cutting off the scaled mixed bracket sum at $z$. To see this, expand the squared error into products of two pairs of distinct labels, with at least one difference in each pair. Use the component expansion of (431). A component with only one occurrence vanishes by colour rotation. For two components with two occurrences each use Cauchy–Schwarz within each tree and integrate from the leaves, rooting at each of the two occurrences in turn. Each mark costs the square root of its one-particle second moment. For four occurrences in one component use Cauchy–Schwarz between the pairs. For either squared pair drop a tree edge on the path between its two labels at cost $C_\beta$. Integrate the two trees rooted at the two labels. For component size $k'$ the count is at most $\binom N{k'}(k')^{k'-2}(k')^4$, with tree cost $C^{k'}(\epsilon/N)^{k'-2}$ before the four marks. The two powers of $N$ left by summation cancel the $N^{-2}$ of the marks. With two components one power cancels in each. The ratio bound of (431) costs at most $2^{k'}$ per component, so the sums converge and the two differences supply $L^{-5/2}$.

The diagonal brackets of $f_i^*$ are centred vector marks by equivariance, so the last bound and the second moment argument following (431) give $O(L^{-4}\log L)$ for the mean square of their sum. Likewise $\mathbb E_{\widehat\mu_\beta} S_0\le CN$ by the bounded individual action. Hence $D$ differs from $\mathcal E(\sum_i f_i^*)$ by $O(L^{-5/4})$ in $L^1$, by Cauchy–Schwarz.

For the uniform moments used here include the factor $\exp(\zeta\cdot\sum_i f_i^*)$ at any one point $z$ in the transform of (424a), with $|\zeta|\le1$ complex. Its individual exponents cost $O(L^{-3/4})$ and the summed third moments cost $O(L^{-2})$. Covariances with $X$ converge to the Gaussian ones. Those with $Z$ cost $O(a^2)$ uniformly since the additional kernel is bounded by $C/(Lr)$ about the new point. Indeed the integral of the product of two radially decreasing bounds is largest at coincident centres by integration over their level balls. The proof of (431) is unchanged. This gives bounded exponential moments and proves (424a) with the corresponding Gaussian exponential inserted, since bounded linear terms in the Fourier variable are absorbed by Gaussian decay. At Fourier argument $t=0$ for the side integrals, the error is $o_L(1)$. Differentiate four times at zero by Cauchy's formula and integrate in $z$. Approximating the traces by rotations costs $O_\delta(L^{-1/10})$ by Cauchy–Schwarz and boundedness of the traces. Take $8\pi^2 a^4/9<1/10$ to make this $o(h_\ell^2)$. This proves the moment assertion. In particular, using (422) and $-\log\mathbb E_P e^{-\beta S_0}\le C\beta N$,
$$
 \lim_{L\to\infty}N^{-2}\operatorname{Ent}(\widehat\mu_\beta\mid\mu_\beta)
                        =\beta\,\mathbb E\mathcal E(G)>0\;.         \tag{436}
$$

Write $X=(G_1(0),G_2(0))$. By cubic symmetry these are independent isotropic three-vectors of variance $\sigma^2$ per component. Gaussian regression gives
$$
 g(X)=\mathbb E[\mathcal E(G)\mid X]
       =b_0+b_1(|X_1|^2+|X_2|^2)+b_2|X_1\times X_2|^2
$$
with $b_1\ge0$ and $b_2>0$. Indeed the predicted vectors are scalar linear combinations of $X_1,X_2$ by colour symmetry. The residual bracket has zero mean by the same symmetry. The terms quadratic in $X$ are expected squares of mixed brackets, invariant under exchanging and separately reflecting the first two axes. The quartic coefficient integrates squared two-row determinants, one of which equals one at zero and is continuous there.

For a product $U$ of traces let $d_U=\mathbb E_{\widehat\mu_\beta}[UD]/\mathbb E_{\widehat\mu_\beta}U$, including $U=1$. Differentiating the ratio in (435) gives $-d_{WW'}+d_W+d_{W'}-d_1$. For fundamental traces the four values, computed first at large $L$, then small $a$, then small $\delta$, are
$$
 \begin{aligned}
 d_1&\simeq b_0+6\sigma^2 b_1+6\sigma^4 b_2,\qquad
 d_W,\ d_{W'}\simeq b_0+6\sigma^2 b_1,\\
 d_{WW'}&\simeq b_0+8\sigma^2 b_1\;.
 \end{aligned}                                                       \tag{437}
$$
Here the successive upper limits of the absolute errors vanish. The single angular weight forces parallel or antiparallel directions with no change of radii, by the endpoint concentration after (424b). For the joint weight a radial bias remains.

Indeed, by the signed permutations fixing $e_0$, the two new Gaussian vectors have the joint law $X'=\alpha X+\kappa Z$ with $Z$ here an independent standard six-vector, $\alpha\to1$ and $\kappa\asymp\delta\sqrt{\log(1/\delta)}$. In the regression of $\mathcal E$ on $X,Z$ the coefficients converge to those of $g(X)$. In fact the covariance of each field value with $X'-X$ is $O(\delta)$ uniformly, by the kernel difference estimate and integration of $Cr^{-3}$ as above. Thus the covariances with $Z$ tend to zero. The same regression argument applies at $v$ for a single insertion.

For fixed $\delta$, first send the two angular weights divided by $h_\ell$ to their endpoint measures in the Gaussian integrals. This is justified in polar coordinates by Gaussian decay. Given parallel or antiparallel $X_1,X_2$ of lengths $r,s$, the extra density from the second alignment is proportional to
$$
 \int_{-1}^1(1+R^2z^2)(1+S^2z^2)
             e^{-(R^2+S^2)(1-z^2)/2}\,dz,\qquad
        R=\alpha r/\kappa,\quad S=\alpha s/\kappa\;.
$$
Indeed the sum of the direction densities at opposite points for a standard three-vector shifted by $R$ along an axis is proportional to $(1+R^2z^2)e^{-R^2(1-z^2)/2}$, by radial integration over the whole line, with $z$ the axial cosine. Multiply the two densities and integrate over the common direction. After multiplication by $\kappa^2$ the integral tends to a positive constant times $r^2s^2/(r^2+s^2)$ by rescaling at the two endpoints. It is bounded by $C(1+r^2+s^2)$, also with a factor $1+|Z|^4$ inside the conditional expectation by doubling the Gaussian variance. Thus the regression errors vanish by dominated convergence. The limiting bias is homogeneous of degree two. It raises the mean squared six-dimensional radius from $6\sigma^2$ to $8\sigma^2$, proving (437). The resulting derivative tends to $-2\sigma^2 b_1-6\sigma^4 b_2<0$.

For the adjoint pair take $L\to\infty$ and then $\delta\downarrow0$. Both angular factors become $c^4/3$ for $c$ uniform on $[-1,1]$. After integrating the radii, differentiation of a mean of a function of $c$ amounts to covariance with $9\sigma^4 b_2 c^2$. Hence the signs of the derivatives of the raw covariance and of the logarithm in (435) are respectively the signs of
$$
 (1/11-1/27)-(2/5)(1/7-1/15)>0,\qquad
 9(1/11-1/27)-10(1/7-1/15)<0\;.
$$

For the adjoint pair the same signs hold for the changes from zero to a sufficiently small fixed $\theta>0$, for all large $L$. Indeed $D\ge-C$ by the individual action bound. Replacing $D$ in $e^{-\theta D}$ by the nonnegative cutoff polynomial costs $O(\theta L^{-5/4})$ in mean. Its bounded second moment gives a uniform $O(\theta^2)$ Taylor error, and the adjoint means and joint moment stay bounded below. The comparison at fixed $\theta$ changes the coefficient of $S-S_0$ by $\theta/N^2$. It gives no monotonicity up to $\theta=\beta N^2$.

### Measuring the action difference with disjoint Wilson squares

The perturbation in (435) can be tested on the continuum functional without introducing colour variables there. We compare the responses to the same family of Wilson insertions. Take the two fixed squares of (435) at $0,\delta Le_0$, of an admitted sufficiently high common level, and use the six coordinate planes for the additional fundamental squares. At side $b=u_{\rm ref}L_0^{-j}$, take $\epsilon_j=o(1)$ as an upper bound on the interval norm of the small-square deficit at margin $d_j\asymp b(\log j)^{80}$ in coordinate time as in (20). We use levels $j=j(L)$ satisfying
$$
 \lambda=Lb\longrightarrow0,\qquad
 \lambda\gtrsim1/\log L,\qquad \epsilon_j/\lambda^4\to0\;.
$$
For example round $Lb$ to within a factor $L_0$ of the maximum of $1/\log L$ and $\sup_{k\ge(\log L)/(2\log L_0)}\epsilon_k^{1/8}$.

Draw $m=\lceil(\log L)^{10}\rceil$ centres independently and uniformly in $B$ and planes independently and uniformly among the six. Require the centres to be at distance at least $r=L/(\log L)^{12}$ from one another, the boundary and the time axis. The rejected probability is $O(mr/L+m^2(r/L)^4)=o(1)$. With the accepted distribution define
$$
 \Pi_\theta=\mathbb E_{\rm positions,planes}
      \prod_{i=1}^m\left(1-\frac{24\theta}{m\lambda^4}(1-W_{b,i})\right),
 \qquad Q_\theta(F)=\frac{Q(F\Pi_\theta)}{Q(\Pi_\theta)}\;.
$$
Here $Q$ uses its own Wilson insertions. In particular every product for $\mathcal W_\xi$ is expanded on disjoint lists. Write $\mathcal R_Q(\theta)$ for the ratio in (424) under $Q_\theta$.

For either pair in (435), under (430) and for bounded nonnegative $\theta$,
$$
 \begin{aligned}
 \left.\partial_\theta\log(1+\mathcal R_{\widehat\mu_\beta}(\theta))
                  \right|_0&\le -c,\\
 |\mathcal R_{\mathcal W_\xi}(\theta)-\mathcal R_{\mathcal W_\xi}(0)|
             &\le C|\theta|L^{-4}(\log L)^C\;.
 \end{aligned}                                                       \tag{438}
$$
The second bound holds on bounded complex discs. In particular the derivative at zero is $O(L^{-4}(\log L)^C)$. The continuum quotient is a correlation with a source. Positivity of a changed continuum measure is not assumed. For the full instanton law the change in each raw moment of bounded traces is $O_\beta(\theta L^{-4})$. Indeed the factors lie in $[0,1]$ for large $L$. Before rejection the expected sum of their deficits at fixed field is at most $\theta S/L^8$ by the square bound in (424), integrating the base points of squares contained in the box. For this estimate set the deficit to zero for squares crossing the boundary. Rejection costs at most the reciprocal acceptance probability. Apply (422).

**Identification in the instanton ensemble.** Under $\widehat\mu_\beta$ the negative derivative of the weight at zero before rejection is
$$
 D_b^{\rm loop}=\frac4{\lambda^4}\int_{B_1}
                  \sum_{\mu<\nu}(1-W_b^{\mu\nu}(Lz))\,dz\;.
$$
In mean it differs from $D$ by $o(1)$. More precisely each summand with the prefactor $4/\lambda^4$ can be replaced in mixed moments with the two fixed traces by
$$
 \tfrac12|Y_\mu\times Y_\nu|^2
 \operatorname{sinc}^2(\lambda|Y_\mu|/2)\operatorname{sinc}^2(\lambda|Y_\nu|/2),
 \qquad Y=\sum_i f_i^*(z),\quad \operatorname{sinc}(t)=\sin(t)/t\;,       \tag{439}
$$
at cost $o(h_\ell^2)$ away from the boundary strip. Indeed freezing at the centre costs $O(b^2\sqrt{1+\log(L/b)})$ in the trace by the increment proof after (434), valid also below unit distance by the same two integrals. Replacing the frozen field by its cutoff costs $O(\lambda L^{-5/4})$ in mean. Divide both bounds by $\lambda^4$ and use the group commutator formula for the constant field. The boundary strip omitted from this estimate has width $O(b/L)$ in the unit cube. Its contribution to the mean absolute error is $O(b/(L\lambda^4))$ by boundedness of the trace and the cutoff moments. The sixth moment bound in the proof of (436) permits removal of the sinc factors in $L^1$ at cost $O(\lambda^2)$. Together with the approximation of $D$ there this proves the mean absolute error claim.

For the fundamental pair one must retain the accuracy relative to $h_\ell^2$. Each sinc is the spherical average of $\exp(i\lambda e\cdot Y_\mu/2)$ for a three-dimensional unit vector $e$. Thus (439) uses the same four derivatives of the exponential as in (436), now at imaginary arguments of size $O(\lambda)$. The corresponding Gaussian moments differ from those at zero by $o_L(1)$ with an integrable Gaussian bound on the central vectors, so after angular integration the error is $o_L(1)h_\ell^k$ for $k$ fundamental traces. These mixed bounds are uniform in $z$. The accepted single-centre marginal has density at most $1+o(1)$ relative to uniform and total variation error $o(1)$. It therefore gives the same limits in (437). This proves the first line of (438).

In fact $\mathbb E_{\widehat\mu_\beta}|\Pi_\theta-e^{-\theta D}|\to0$. Before rejection the independent average equals $(1-\theta D_b^{\rm loop}/m)^m$, with error $O_\theta(1/(m\lambda^8))$ against its exponential. Rejection costs $o(1)$ since the products are bounded by one. Use the $L^1$ approximation and $D\ge-C$. Thus the finite changes for the adjoint pair following (437) hold for these Wilson insertions as well.

**The continuum estimate.** Factor the single-insertion means out of $\Pi_\theta$. These scalar factors cancel in the quotient. Each remaining factor has the form $1+w X_i$ with $X_i$ the centred small square and $|w|\le C|\theta|/(m\lambda^4)$. At any orientation its interval norm at margin $27d_j$ is at most $2\epsilon_j$. Indeed the three-lines argument of (62) needs only the estimates at the two endpoints of the quarter turn. In the coordinate frame of the square a time direction with $k$ nonzero components lies on a quarter arc from a direction with $k-1$ components to a signed coordinate axis perpendicular to it. Spatial rotations do not change the norm. Start with the coordinate estimates and triple the margin at most three times, then centre the insertion. At an end of a product the stronger vacuum bound at margin $s\ge 30d_j$ is $C d_j/s$ by the vacuum estimate in the proof of (22).

For an accepted configuration, take $k\ge1$ of the $X_i$ and $p=0,1,2$ of the centred fixed squares. The absolute correlation of their union is at most
$$
 C(\log L)^C\frac{d_j}{L}\,L^{-p}(2\epsilon_j)^{k-1}\;.           \tag{440}
$$
Here the logarithmic exponent is independent of $k$. To prove this take the unit spatial direction $n$ of one retained centre from the time axis. Move each fixed square along a unit ray with direction $v$ satisfying $n\cdot v<-1/2$. The directions can be chosen so every distance involving a moving centre is at least
$$
                 c m^{-1}(r+s_i+s_l)
$$
at travel distances $s_i,s_l$ (zero for stationary points). Indeed avoid the caps of radius $c/m$ about the finitely many directions to the stationary points. For two moving points also require the time axis and the two directions to have smallest singular value bounded below. This last condition occupies a fixed positive fraction of the two caps of allowed directions by rotation symmetry. The excluded caps cost $O(m(c/m)^3)$.

At each position choose a time normal within $c r/L$ of $n$. The distinguished stationary centre remains beyond both moving centres in this projection. One may keep all projected distances at least $c' r/(Lm^2)$ times their lengths, since a belt of relative width $\eta$ occupies at most $C\eta L/r$ of this cap. Thus the last insertion is a small square. As in the proof of (66) give each insertion margins equal to one third of its nearest projected distance. These exceed $c(r+s_i)/(\log L)^C$. Differentiate once along each moving ray. The last insertion costs at most $C(\log L)^C d_j/L$ and every other small insertion at most $2\epsilon_j$. Each derivative costs $C(\log L)^C/(r+s_i)^2$ by (68) for the fixed loops. Integrate to infinity on the rays, using centring and clustering in successive limits. This proves (440).

Summing the nonempty subsets costs at most an additional factor $Cm|w|\exp(2m|w|\epsilon_j)$ after the common factors in (440) are removed. Thus the denominator after scalar cancellation is $1+O(|\theta|L^{-2}(\log L)^C)$. The centred single means cost $O(|\theta|L^{-3}(\log L)^C)$, and the unperturbed connected pair is $O(L^{-2})$. Apply (440) at $p=2$ and use the nonzero one-loop means to obtain (438).

This comparison concerns the term of order $N^2$ in the action of the unscreened ensemble. The perturbation of that size measured by (439) cannot change a coefficient of $L^{-2}$ in the continuum two-loop correlation. It does not control the effect of restoring the entire action or identify the action of the quantum fluctuations with the model action.

### An effective interaction from closed squares

Fix a selected $SU(2)$ state, two cell centres $z_+,z_-$ at distance $d$ on the time axis reflected in a common cell boundary, and a sufficiently small admitted square of side $a$. At each centre use the same finite family of square orientations. For an oriented orthonormal edge pair $e,f$ write
$$
  u=\eta^+(e,f),\qquad v=\eta^-(e,f),\qquad
  D(u,v)=8a^{-4}(1-H_j(e,f))\;,
$$
where $H_j$ is the bounded fundamental measurement in (74). Fix an edge pair for each plane used below. All unit pairs $u,v$ occur since the two projections of a unit simple bivector have equal norm, and conversely equality of the norms makes the exterior square vanish. Time reflection interchanges $u,v$. So does spatial inversion, since inversion of both edges preserves the centred square. Use reflected copies and symmetrise over the stabiliser of each square under these reflections. The finite family and its reflections can be taken jointly in the [selected positive law](CONTINUUM_BUBBLE.md#L1540), retaining the finite reflection symmetries as in (75).

The following coordinates record the scalar intensity $k$ and a real matrix $M$. For $n$ among the three coordinate vectors and the three normalised pairwise sums use
$$
 n^t M n=\frac{D(n,n)-D(n,-n)}4\;.
$$
Here the first square is spatial and the second has a time edge. For one of these $n$ also take $k=(D(n,n)+D(n,-n))/2$. For three further pairs with linearly independent $u\times v$ determine the skew part by
$$
             u^t(M-M^t)v=\frac{D(u,v)-D(v,u)}2\;.                 \tag{441}
$$
Thus each reflection sends $(k,M)$ to $(k,M^t)$.

To calibrate the coordinates, use ordinary half traces in the two-particle field of (422), with one centre of each sign and rotations $R_+,R_-$. At either centre $z$ put
$$
 f_\pm(z)=\frac{4\rho_\pm^2}{(|z-z_\pm|^2+\rho_\pm^2)^2},
 \qquad R=R_+^tR_-\;.
$$
There the mixed bracket in the curvature vanishes since the centred potential is zero. By the single-instanton curvature and the small-square expansion,
$$
 D(u,v)=|f_+R_+u+f_-R_-v|^2+O(a),\qquad
 k=f_+^2+f_-^2+O(a),\qquad M=f_+f_- R+O(a)\;.                     \tag{442}
$$
Indeed the holonomy logarithm is the area times the curvature to error $O(a^3)$ and the half trace deficit starts with one eighth of its squared norm. The errors are uniform on compact sets of positive sizes and separations. The quantum measurements retain their own normalisations and (442) serves only to calibrate the projection.

With $x=16/\rho_+^4$, $y=16/\rho_-^4$ and $g(x)=x/(1+d^2\sqrt x/4)^4$, the predicted intensities are
$$
        K(\rho_+,\rho_-)=(x+g(y),y+g(x))\;.
$$
They determine both sizes uniquely. Indeed $|g'(x)|<1$ on the positive axis, so equality of the two outputs forces equality of both inputs by the mean value theorem. The Jacobian is nonsingular there. Put $m_i=f_+(z_i)f_-(z_i)$ and $\alpha_i=m_i/(m_1^2+m_2^2)^{1/2}$ in the order $+,-$.

Let $P$ denote the joint law of $(k_i,M_i)$ at the two cells and $P_0$ the product of its marginals. For resolution $1/s$ add independent centred Gaussian errors of variance $s^{-2}$ to each scalar entry. Invert $K$ on the resulting intensities, retaining an unassigned outcome outside its image. Fit $R$ by minimising the sum of the two squared Frobenius errors against $m_iR$. Thus if $W=\alpha_1M_1+\alpha_2M_2$ the fitted rotation is
$$
   \Pi(W+s^{-1}G),\qquad
   \Pi(A)=\arg\max_{U\in SO(3)}\operatorname{tr}(U^t A)\;,
$$
where $G$ is standard Gaussian on real $3\times3$ matrices. Indeed $\alpha_1^2+\alpha_2^2=1$ and the noise in the matrices is independent of that in the intensities. The fit is unique almost surely by singular value decomposition. Singular matrices and those with repeated singular values have measure zero.

For $Q=P,P_0$ denote the resulting density relative to $d\rho_+\,d\rho_-\,dR$ by $p_s^Q$, with Haar probability $dR$. The effective interaction is
$$
      U_s(\rho_+,\rho_-,R)=-\log\frac{p_s^P(\rho_+,\rho_-,R)}
                                       {p_s^{P_0}(\rho_+,\rho_-,R)}\;.       \tag{443}
$$
Applying the same fit to independent cells removes correlations induced by the fit itself. This adapts [Millo and Faccioli's projection](https://arxiv.org/pdf/1105.2163#page=4) to gauge-invariant measurements.

Writing $H=\Pi(G)^tG$, $k=(k_1,k_2)$ and $R:W=\operatorname{tr}(R^tW)$, we obtain
$$
 p_s^Q=\frac{s^2|\det DK|}{2\pi}
 \mathbb E_{Q,H}\exp\!\left(s(RH):W-
           \tfrac{s^2}{2}(|k-K|^2+W:W)\right)\;.                   \tag{444}
$$
Indeed $\Pi(G)$ is Haar and independent of $H$ by left invariance. Shift $G$ by $sW$ in its Gaussian density conditional on the measured variables and the two noisy intensities. This gives (444) including the Jacobian for the sizes. Both densities are strictly positive on the positive size domain. For another bounded observable of the joint law its conditional mean at the fit is obtained by inserting it in the expectation and dividing by the same expectation without it.

To prove that (443) depends on the relative rotation, first consider the sharp functional. Let $X$ be the difference of a square centred at the origin and its time reflection. For some orientation with $u\times v\ne0$ and every separation $d$ exceeding the time extent,
$$
      \mathcal W_\xi(X\cup(\tau_d X))=-\|[\tau_{d/2}X]\|^2<0\;.       \tag{445}
$$
Indeed if all the reflected differences had zero norm at a common large margin, then at sufficiently large separation reflecting just one square about its centre would preserve the two-loop function whenever the projection of the separation on the reflection normal exceeds twice that margin. This follows by pairing the null vector with the other square and rotating both arguments. At fixed large separation the allowed normals contain an open cap. Their reflections generate $O(4)$, since products with a fixed reflection give small rotations in every plane through its normal. Thus one square could be rotated arbitrarily, keeping its centre fixed.

Take two identical spatial squares and rotate one into another spatial plane so that the planes meet along a side direction of the first and a diagonal direction of the second. At coincident centres their contours are disjoint. Equality of the two correlations at large time separation extends to all positive separations by analyticity of the heat semigroup. At zero the rotated correlation has a finite limit by continuity, whereas the identical-square correlation diverges by [the planar loop theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1249) and the [selected small-square limits](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L143). This contradiction proves nonvanishing. Continuity permits a nonparallel pair $u,v$, and injectivity of the heat semigroup gives (445) at every allowed separation.

Use this orientation in (441) and complete the three directions by spatial rotations. For a real matrix $B$ write $C(B)=\operatorname{Cov}_P(B:M_1,B:M_2)$. By spatial inversion the symmetric and skew parts have zero cross term. Reflection positivity in the separating face gives $C(B)\ge0$ for symmetric $B$ and $C(B)\le0$ for skew $B$. By (445) and convergence of mixed products on distinct cells in (74), the latter inequality is strict for some $B$ at every sufficiently large fixed $j$.

One can see the sign without any measurement error. For any bin $A$ of $(k,M)$ let $A^t$ denote its transpose image. Applying the same reflection inequality to $\mathbf1_A-\mathbf1_{A^t}$ gives $P(A,A^t)\ge P(A,A)$. Some bins give strict inequality. Otherwise these differences would all have zero reflected norm. Their span approximates every bounded odd function in $L^2(P_1)$, including the skew component just found, where $P_1$ is the first marginal.

For each fixed pair of positive sizes at these depths, even the axis average of $e^{-U_s}$ is nonconstant in the rotation angle for all $s>0$ outside a discrete set. To see this write
$$
 R=cI+(1-c)nn^t+\sqrt{1-c^2}\,J_n,\qquad J_n v=n\times v\;.
$$
Denote the average for uniform $n\in S^2$ by $A_s(c)$. It is real analytic in $s$ on the real axis, including zero, after cancelling the common prefactor in (444), by boundedness of the measurements and Gaussian integrability. The linear terms of the two expectations agree. The coefficient of $s^2$ in their ratio, up to a term independent of $R$, is $\alpha_1\alpha_2\mathbb E_H C(RH)$, since the only angle-dependent difference comes from the cross term in $((RH):W)^2$.

By orthogonal conjugation invariance and symmetry of $H$,
$$
 \mathbb E H_{ij}H_{kl}=a_0\delta_{ij}\delta_{kl}
                 +b_0(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}),
 \qquad a_0+b_0=\tfrac{1}{10}\mathbb E\big((\operatorname{tr}H)^2+
                                          \tfrac{1}{3}\operatorname{tr}H^2\big)>0\;.
$$
The coefficient of $c^2$ in the axis average of $R_{ij}R_{kl}$ is $(6\delta_{ij}\delta_{kl}+6\delta_{il}\delta_{jk}-4\delta_{ik}\delta_{jl})/15$ by the second and fourth moments of $n$. It is unchanged on exchanging $j,l$. Contracting with the preceding identity, the coefficient of $s^2c^2$ in $A_s(c)$ is therefore
$$
 \alpha_1\alpha_2(a_0+b_0)
      \int_{S^2}\big(C(I-nn^t)-C(J_n)\big)\,dn>0\;,                \tag{446}
$$
where $dn$ is uniform probability. The integrand is nonnegative and strict on an open set. Hence $A_s(1)+A_s(-1)-2A_s(0)$ has isolated zeros. This argument varies the measurement resolution at fixed Yang–Mills weight.

The coefficient (446) has a strictly positive limit as $j\to\infty$ since it uses only correlations on distinct cells. The full potential uses the chosen joint limit, depth and resolution. It measures the probability of a fit and does not establish the occurrence of two topological cores. Replacing $M_i$ inside the observables by $m_iR$ would give a nonnegative product of the same skew component for every shared rotation and positive amplitudes, contrary to (445) and centring by inversion. Thus reweighting the collective coordinates alone cannot reproduce the Wilson measurements. One has to retain the conditional response in (444).

### A finite change of the measured background between the loops

Work in the [joint law of the bounded measurements](CONTINUUM_BUBBLE.md#L1540) of a selected state. Measure length in fixed cell units. Take two fixed admitted spatial Wilson squares at times $-2R,2R$, centred at spatial zero, and subtract their respective vacuum means to obtain $X_-,X_+$. Let $w=e^{-V}/\mathbb E e^{-V}$ be a normalised weight of the measurements in the central cube $[-R,R]^4$. Write $\mathcal C_R(w)$ for the connected two-loop function in this weight, using mixed pairings for the sharp insertions. There are $2<p<\infty$ and $C$ independent of $R$, the number of measurements and their depths such that, for all sufficiently large $R$ and $w\in L^p$,
$$
 R^2|\mathcal C_R(w)-\mathcal C_R(1)|\le C(D+D^2),
 \qquad D=\|w-1\|_p\;.                                             \tag{447}
$$
One can also take $D=\sup_{n\ge1}\|w-\tau_{-ne_1}w\|_p$, using translates of the same function of the observations in the original law.

For the proof let $F$ be one or both centred insertions, $k$ their number. For a bounded function $B$ of the measurements in the cube and one of its negative translates as above, consider
$$
             f(t)=\mathbb E_\xi[B\,\tau_{t R e_1}F]\;.
$$
Here $\tau$ moves all the insertions together. We claim
$$
 |\mathbb E_\xi[B F]|\le C R^{-k}\|B\|_p\;.                         \tag{448}
$$
Indeed $f$ is holomorphic and bounded by $CR^{-k}\|B\|_\infty$ on $|\operatorname{Im}t|<1/4$. Across the temporal interval containing the measurements, $B$ has operator norm at most $\|B\|_\infty$ between the two Wilson reflection spaces. Use the [interval argument of (75)](CONTINUUM_BUBBLE.md#L1487) with bounded middle factor. Each repeated copy costs its supremum norm and the end costs disappear on taking roots. The exterior vectors translate by the spatial group, with $\bar t$ used in the antilinear argument of the pairing. The free gaps leave at least $R/2$ of propagation for each loop after complex translation by the cone bound. Each such vector costs $C/R$ by clustering. The empty end costs one.

For $3\le t\le4$ cut instead in the first spatial direction at a cell boundary near $2R$. Reflection Cauchy–Schwarz gives $|f(t)|\le CR^{-k}\|B\|_2$. The reflected product has $2k$ centred squares mutually separated by at least $cR$, so its expectation is $O(R^{-2k})$ by (66). Both cuts use the same mixed pairing. On the strip slit along $[3,4]$ let $\omega>0$ be the harmonic measure of the slit at zero. The two bounds give
$$
       |f(0)|\le C R^{-k}\|B\|_\infty^{1-\omega}\|B\|_2^\omega .
$$
Start with continuous functions of the bounded measurements, extending them without increasing their supremum bound. Approximation in $L^2$ with a uniform bound now extends the pairing to bounded measurable functions. For $\|B\|_p=1$ split at height one and then into dyadic levels. Level $l\ge0$ costs at most $CR^{-k}2^{l(1-p\omega/2)}$. Take $p>2/\omega$. This proves (448) and gives the extension to $L^p$.

For the translated version use $\mathbb E_\xi[(\tau_{-ne_1}w)F]\to\mathcal W_\xi(F)$ at fixed $R$. For bounded $w$ cut halfway in space, subtract the mean of $F$ and use clustering of the two reflected copies of this fixed list combination. Truncation using (448) gives the general case. Apply (448) to $B=w-1$, or to the translation difference followed by this limit, in the identity
$$
 \mathcal C_R(w)-\mathcal C_R(1)
  =\mathbb E_\xi[(w-1)X_-X_+]
     -\mathbb E_\xi[(w-1)X_-]\mathbb E_\xi[(w-1)X_+]\;.
$$
This retains the joint insertion and the full normalisation.

For example take any bounded local function $Y$ of the measurements in (441) at fixed depth, with translates $Y_x$. For fixed real $h$ and continuous $g$ supported in the interior of the unit cube $[-1,1]^4$, take
$$
 V_R=hR^{-4}\sum_x g(x/R)Y_x\;.
$$
Then the change in the connected pair is $o(R^{-2})$. Indeed $V_R$ converges in every finite $L^p$ to a translation-invariant variable by the mean ergodic theorem on rectangles, step approximation and boundedness. The same holds for its normalised exponential. The translation difference in (447) therefore goes to zero uniformly in the shift, even when the limiting variable is random.

There is a quantitative bound for changing the observed distribution of the profile. Let $Z$ contain the records $(k_x,M_x)$ in the middle cube. Use the same finite resolution as in (443), writing $P$ for the law of $Z+\sigma G$ with independent standard Gaussian noise $G$. For a displacement $\Delta$ of the records, possibly dependent on the whole measured background but independent of the noise given that background, let $P'$ be the law of $Z+\Delta+\sigma G$. Among changes of probability giving the noisy records law $P'$, the likelihood $w=dP'/dP$ evaluated at $Z+\sigma G$ has minimum relative entropy, by the chain rule. The Gaussian variables specify the observation resolution only. In computing the joint insertion, first average $w$ over the detector noise with the original background fixed. If $|\Delta|\le\sigma b$ almost surely, with the norm over all coordinates and sites, and $N$ is standard normal, then
$$
 \operatorname{Ent}(P'\mid P)\le b^2/2,\qquad
 \|w-1\|_p\le
       \left(\mathbb E|e^{bN-b^2/2}-1|^p\right)^{1/p}\;.                             \tag{449}
$$
Indeed $w$ is the conditional mean given the original noisy records of
$\exp(G\cdot\Delta/\sigma-|\Delta|^2/(2\sigma^2))$.
Apply Jensen, using that the Gaussian exponentials at increasing variances form a martingale. This averaging can only decrease the norm in (447).

In the normalisation of (442) the isolated curvature-squared profile of an instanton of radius $R$ centred at zero adds $16R^4/(|x|^2+R^2)^4$ to the scalar coordinate. This displacement has $b=O_\sigma(R^{-2})$ and changes the connected pair by at most $O_\sigma(R^{-4})$ under the minimum-entropy weight. A mixed signal of order $R^{-2}$ per cell over the same volume gives only $b=O_\sigma(1)$. The latter bound still allows a change of order $R^{-2}$ of either sign.

For the mixed signal let $d=\Delta/\sigma$, $m=\mathbb E[d\mid Z]$ and $T=\mathbb E[dd^t\mid Z]$, with the matrix indexed by all sites and components. With $|d|\le b$,
$$
 \|w-1\|_2^2\le
  \mathbb E\big(e^{d\cdot d'}-1\big)
   \le \mathbb E|m|^2+\tfrac12 e^{b^2}\mathbb E\operatorname{tr}(T^2)\;,        \tag{450}
$$
where $d,d'$ are drawn independently at the same $Z$. Indeed first average the likelihood over the displacement at fixed $Z,G$. Squaring and integrating the common Gaussian gives the first upper bound by Jensen. The second follows from $e^x-1-x\le x^2 e^{|x|}/2$. The two draws are used only for the squared likelihood. The loop pair in (447) remains in one field.

Consequently at bounded $b$, a change comparable to $R^{-2}$ requires that $\mathbb E|m|^2+\mathbb E\operatorname{tr}(T^2)$ stay bounded below, by interpolation between (450) and (449) with exponent $2p$. For example, in matrix coordinates take $d_x=h_x U$ with one independent Haar $U\in SO(3)$ and deterministic real $h_x$. Then $m=0$ but $T_{xy}=h_xh_y I_9/3$ by Haar orthogonality. Thus $\operatorname{tr}(T^2)=(\sum h_x^2)^2$, which need not go to zero even when $\max|h_x|=O(R^{-2})$. Independent rotations at separate sites would give only $\sum h_x^4$. Replacing the common rotation of (442) by independent ones would therefore discard a contribution of the required size in the upper bound.

This distinction matters for [Agasyan's effective action, (5)–(11)](https://arxiv.org/pdf/hep-ph/9803252#page=3). The term containing the bracket of the imposed field $A$ and the background $B$ belongs to the covariant derivative $d_B A$. The bracket alone changes under a local change of frame. The displacement of the measured law in (449) does not implement $B\mapsto B+A$ on quantum connections. In particular the isolated profile estimate cannot be used for the full action difference.

### The cost of a persistent response at successive separations

There is a stronger estimate when the weight sees only the central cube of radius $b\le R$. With the notation of (448), for any centred function $B$ of these measurements,
$$
          |\mathbb E_\xi[B F]|
             \le C R^{-k}\frac bR\|B\|_p\;.                         \tag{451}
$$
Here $b\ge1$ in cell units and we take $p$ in (447) larger than four.

First use a spatial coordinate as time and pair $B$ across the corresponding face with Wilson lists. The representing vector $v$ in the Wilson reflection space has norm at most $\|B\|_2$, is centred and satisfies
$$
                       \|T(s)v\|\le C(b/s)\|B\|_2\;.
$$
To check the last bound for arbitrary $B$, take the cube centred on the array with faces on cell boundaries, enlarging it by at most a fixed factor. Include all its signed coordinate images in the joint selection. In each coordinate time-space plane split $B$ into eigenfunctions of the quarter turn. For eigenvalue different from one the right side of (71) acquires a nontrivial fourth root of unity. The same proof of (73) therefore gives the boundary identification up to this phase or its inverse. In the strip proof that follows (73), the analytic continuation is multiplied by this phase on translation by $i\pi/2$. It has period $2\pi i$ and zero constant Laurent coefficient. The two circles in that proof now give $\|Q_\lambda v\|\le C b\lambda\|B\|_2$ for the noninvariant parts. Thus changing $B$ by any coordinate quarter turn costs at most this amount below energy $\lambda$. Average over the finite group they generate, using (72) for the invariant part, and integrate the resulting bound against the heat kernel.

For bounded $B$ consider $f$ of (448) on the circle $|t|=1/8$. Where $s=R|\operatorname{Re}t|\ge C_0 b$, use the spatial cut on the side facing the translated loops. Reserve one third of the separation for $v$ and one third for the loops, using centring to remove the vacuum component. The latter vector costs $C s^{-k}$ by (66). The imaginary translation in this direction is unitary in the spatial reflection space. Hence
$$
                 |f(t)|\le C b s^{-1-k}\|B\|_2\;.
$$
The two holomorphic expressions agree by continuation from the real interval in each half-strip. On the remaining arcs use the temporal estimate $C R^{-k}\|B\|_\infty$. Their fractional length $\eta$ is $O(b/R)$. Averaging $\log|f|$ on the circle and using integrability of $\log|\cos\theta|$ gives
$$
        |f(0)|\le C R^{-k}(b/R)^{1-\eta}
                    \|B\|_2^{1-\eta}\|B\|_\infty^\eta\;.
$$
For $b/R$ small, $\eta\le1/2$ and $(R/b)^\eta$ is bounded. Apply the dyadic argument of (448) to each level after centring it, with $p>4$. Estimate (448) covers the remaining range of $b/R$.

Let $R_l=2^l R_0$ for sufficiently large $R_0$. Use one change of law on the whole array and denote its likelihood on the central cube of radius $R_l$ by $w_l$. In particular it suffices to take normalised exponential weights on these cubes with each obtained by integrating out the extra measurements of the next. For $B_l=\|w_l-1\|_p$ we obtain
$$
 \sum_{l=0}^n
 \left(R_l^2|\mathcal C_{R_l}(w_l)-\mathcal C_{R_l}(1)|\right)^p
                  \le C(B_n+B_n^2)^p\;.                            \tag{452}
$$
Indeed put $w_{-1}=1$. By (451) and the joint identity after (448) the expression inside the power is at most $C(a_l+a_l^2)$ with
$$
              a_l=\sum_{j=0}^l 2^{j-l}\|w_j-w_{j-1}\|_p\;.
$$
The likelihoods form a martingale. The scalar inequality
$|x+y|^p\ge |x|^p+p|x|^{p-2}xy+c_p|y|^p$
with $x=w_{j-1}-1$ and $y=w_j-w_{j-1}$ gives $\sum_{j\le n}\|w_j-w_{j-1}\|_p^p\le C_p B_n^p$. Sum the geometric convolution in $\ell^p$ to obtain (452).

In particular the response is $o(R^{-2})$ on this sequence for any one such change with bounded $L^p$ cost. This includes the minimum-entropy weight in (449) for a single displacement of finite uniformly bounded squared norm, allowing an arbitrary common orientation. Indeed define the shifted noisy law on the whole array and restrict both noisy laws to each cube. Their likelihoods are consistent and (449) is uniform. The estimate applies also to a fixed positive local weight at arbitrary finite strength with a finite $p$th moment. In that case (451) gives $O(R^{-3})$ directly.

For instance the curvature factor $f_\rho(x)=4\rho^2/(|x|^2+\rho^2)^2$ in (442) satisfies
$$
 \sum_x f_\rho(x)^2\le C,\qquad \sum_x f_\rho(x)^4\le C\rho^{-4}
$$
by summing on shells, uniformly for $\rho\ge1$. Thus (452) is uniform even for a displacement of the form $(f_\rho^2,f_\rho B_x)$ with arbitrary uniformly bounded matrix measurements $B_x$, including a single common colour rotation. The same profile and background law must be used across the sum. This does not exclude an effect concentrated at $R$ comparable to $\rho$. The estimates do not give the required moment bound for the normalised exponential of the full action difference in Agasyan’s (5).

### What is held fixed in Agasyan's average

In [Agasyan's (5)–(6)](https://arxiv.org/pdf/hep-ph/9803252#page=3) the law of $B$ is left unspecified. If it is the full Yang–Mills law, his weight has mean one and changes neither $\mathcal W_\xi$ away from the imposed field nor $G_\xi(t)$. No moment bound is needed for this.

The exponential of the action difference is defined before the cutoff is removed, so we work with the [regularised expectations that define $\mathcal W_\xi$](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1596). We use invariance of the Haar measure there and no estimate. Let $S$ be the action including the bare coupling and let $U$ be the field. Choose an origin $x_0$ and orient each bond $b$ from its endpoint $b_-$ nearer to $x_0$, in the sum of the coordinate distances. Join $x_0$ to $b_-$ by a path along which this distance increases, with transport $\Phi_U(b)$. For any group elements $v_b$, equal to one outside a ball smaller than half the period, put
$$
              (TU)_b=\Phi_U(b)\,v_b\,\Phi_U(b)^{-1}U_b\;.
$$
This is the regularised form of $B\mapsto B+A$ with $A$ transported from $x_0$ as in his (12)–(14). A gauge transformation conjugates all $v_b$ by its value at $x_0$, which the average over global colour rotations removes. The bonds of the path have both endpoints nearer to $x_0$ than the far endpoint of $b$. Hence $T$ can be inverted bond by bond and preserves the product Haar measure.

Let $\Sigma$ be the fields on the two remote time faces and suppose that $T$ leaves them fixed. For every bounded $F$ with $F\circ T=F$,
$$
 \mathbb E\big[F\,e^{-S\circ T+S}\,\big|\,\Sigma\big]
                    =\mathbb E[F\,|\,\Sigma]\;.                    \tag{453}
$$
Indeed the left side is the integral of $F e^{-S\circ T}$ divided by the partition function at fixed $\Sigma$, and we substitute $T^{-1}U$ for $U$. The [insertion of a loop](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L611) uses only bonds within a bounded number of lattice spacings of the loop. We apply (453) with $F$ equal to one, to each loop insertion and to the joint insertion, and then take the limits defining $\mathcal W_\xi$. The normalised functional with the weight is therefore $\mathcal W_\xi$ on all lists at positive distance from the support of $A$. The partition function and both one-loop subtractions are included, and the $v_b$ may depend on the cutoff in any way. If loops meet the support, the same substitution gives $\mathbb E[(F\circ T)e^{-S\circ T+S}\,|\,\Sigma]=\mathbb E[F\,|\,\Sigma]$.

Thus $S_{\rm eff}[A]=0$ for every profile, including one of unit charge in singular gauge, since the regularised integral is not divided into topological sectors. For two imposed fields we use the composition of their maps. Their effective interaction vanishes at every separation and relative colour orientation, and the same holds for any number of them at any density.

To compare with his expansion take $v_b=e^{i\theta a_b}$, giving maps $T_\theta$, and write $S\circ T_\theta=S+\theta J+\theta^2H/2+O(\theta^3)$. For $F$ as in (453), two derivatives at $\theta=0$ give
$$
             \mathbb E[HF\,|\,\Sigma]=\mathbb E[J^2F\,|\,\Sigma]\;. \tag{454}
$$
Formally in the continuum, with $G$ the curvature of $B$,
$$
 J=\frac1{g^2}\int\operatorname{tr}G_{\mu\nu}(d_BA)_{\mu\nu}\;,\qquad
 H=\frac1{g^2}\int\operatorname{tr}\big((d_BA)_{\mu\nu}^2
                    -2iG_{\mu\nu}[A_\mu,A_\nu]\big)\;,
$$
where $(d_BA)_{\mu\nu}$ contains the mixed bracket $-i[A_\mu,B_\nu]-i[B_\mu,A_\nu]$. The bracket thus enters the joint measurement through the weight, together with the derivative of $A$. Its energetic penalty in $H$ is cancelled by the response $J^2$, also with both loops inserted.

In (11) and (16) Agasyan replaces $J$ by $J_1=g^{-2}\int\operatorname{tr}G_{\mu\nu}(dA)_{\mu\nu}$ at this order. Under his conditions $\langle B\rangle=\langle G\rangle=0$ the sum of the three terms in (9), to second order in $A$, is $\frac12\langle H-J_1^2\rangle$. By (454) this equals $\frac12\langle J^2-J_1^2\rangle$, which consists of the omitted bracket terms. For the full law the profile equation (30) and the screening mass derived from it are therefore not consequences of (5).

A nonzero effective action requires a restriction on $B$. If $B$ is restricted to an event $D$, the substitution in (453) gives $\mathbb E[\mathbf1_D e^{-S\circ T+S}F]=\mathbb E[\mathbf1_{TD}F]$. The normalisation is then $\mathbb P(TD)/\mathbb P(D)$ and the joint insertion is measured in the original law conditioned on $TD$. The probabilities already contain the entropy and the response of the fluctuations. If $TD$ is an event of fixed positive probability for the bounded measurements in a fixed central cube, conditioning on it changes the connected pair at separation $4R$ by $O(R^{-3})$, by (451).

### The net penalty at a fixed boundary field

The [conditional law given two time faces](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1619) is a restriction with known relative weights. Take the periodic regularised law and let $w$ be the field on the two slices fixed by reflection in time zero. Write $x=g_0^{-2}$, let $\mathsf B$ be the [half-action](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4330), and put
$$
 Z_+(w)=\int e^{-x\mathsf B(U_+,w)}\,dU_+\;,\qquad
 p(w)=Z_+(w)^2/Z\;,\qquad M(w)=\mathbb E[I(\tau_R C)\,|\,w]\;.
$$
Here $p$ is the density of $w$ relative to Haar measure by the [reflected square](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4338), and $I(\tau_RC)$ is the normalised insertion. Given $w$ the two sides are independent, so the connected pair of this law at separation $2R$ is exactly $\operatorname{Var}M=\mathbb E|M|^2-|\mathbb EM|^2$.

Change $w$ on the slice at time zero by maps $T_\theta$ as above, with $x_0$ on that slice. The paths to its sites then stay in it, so $T_\theta w$ depends only on $w$. Extend the maps to the bonds of $U_+$ in any way that leaves a neighbourhood of the loop unchanged, and put $w_\theta=e^{-x(\mathsf B\circ T_\theta-\mathsf B)}$. The substitution in (453) now gives
$$
 \frac{Z_+(T_\theta w)}{Z_+(w)}=\mathbb E[w_\theta\,|\,w]\;,\qquad
 M(T_\theta w)-M(w)=\frac{\operatorname{Cov}(I(\tau_RC),w_\theta\,|\,w)}
                              {\mathbb E[w_\theta\,|\,w]}\;.        \tag{455}
$$
This is Agasyan's weight with the boundary field held fixed. The left sides depend on $A$ only through its boundary values, so there is again no equation for an interior profile.

Let $J_+,H_+$ be the coefficients of $x\mathsf B\circ T_\theta$ as in (454). Put $j=\mathbb E[J_+|w]$ and
$$
 \kappa(w)=\mathbb E[H_+\,|\,w]-\operatorname{Var}(J_+\,|\,w)
          =-\partial_\theta^2\log Z_+(T_\theta w)\big|_{\theta=0}\;.
$$
This is the energetic penalty minus the response at the boundary field $w$. We have
$$
 \mathbb E\kappa=2\,\mathbb E j^2\;,\qquad \int\kappa(w)\,dw=0\;,\qquad
 |\mathbb E\,\partial_\theta M|^2\le 2\operatorname{Var}(M)\,\mathbb E\kappa\;,
                                                                    \tag{456}
$$
where $dw$ is Haar measure and $\partial_\theta M$ is the derivative of $M(T_\theta w)$ at zero. For the first identity differentiate $\int p(T_\theta w)\,dw=1$ twice, using that the first two derivatives of $\log p(T_\theta w)$ at zero are $-2j$ and $-2\kappa$. For the second differentiate the integral of $\log Z_+(T_\theta w)$, which is constant. Differentiating $\int p(T_\theta w)M(T_\theta w)\,dw$ gives $\mathbb E\,\partial_\theta M=2\mathbb E[Mj]$. Since $\mathbb Ej=0$, the last bound follows from Cauchy–Schwarz and the first identity.

With the boundary field fixed, the penalty therefore exceeds the response on average in the actual law, strictly unless $j=0$ for every $w$. When the inequality is strict, the second identity shows that the response exceeds the penalty on a set of boundary fields of positive Haar measure. The last bound shows what the average gives for the loops. It is a lower bound on the connected pair in terms of the mean response of one loop. The mean of $\kappa$ alone gives no upper bound on a variance. For example a density on the line with two narrow symmetric peaks has large mean curvature of this kind and variance bounded below. The identities (455)–(456) hold at each cutoff and we do not assert a limit for $\kappa$.

### Raising the penalty on the whole curvature

The total curvature contains the mixed bracket gauge-covariantly, and the response to its penalty can be found by a change of scale. Let $x_K=g_0(K,\bar g)^{-2}$ be the bare coefficient of the action on a torus of period $T_s$, and let $b$ be the constant of the [coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L95). Fix $p\ge1$. There are infinitely many $K$ with $x_{K+p}-x_K\ge bp/2$, since otherwise $x_K$ would eventually grow with slope at most $b/2$ along a progression of step $p$, contrary to $x_K\ge\bar g^{-2}+bK-C_W$.

Along these $K$ we add the penalty $(x_{K+p}-x_K)\sum(1-\operatorname{Re}\operatorname{tr}U(\partial\mathsf p))$ over the plaquettes $\mathsf p$, with the joint insertion and the partition function. The result is the regularised law with $K+p$ in place of $K$ and period $T_{s-p}$, with all lengths multiplied by $L^p$. In the normalisation of that law every periodic limit on lists on the coordinate grids has the form
$$
                     \mathcal W^{(p)}(X)=\mathcal W'(L^{-p}X)\;,      \tag{457}
$$
where $\mathcal W'$ is a periodic limit at the original $\bar g$, possibly along another sequence of periods. The connected pair divided by the two means does not depend on the choice of normalisation.

Let $\gamma\ge0$ be the largest common exponential rate of the pairs of spatial loops in all these limits, after subtracting their values at infinity. By (457) the rate with the additional penalty is $L^{-p}\gamma$. The stronger penalty lowers a positive rate and leaves a zero rate at zero. The leading term at short distance moves the other way. By the [small-square limits](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L898) the second difference of the connected pair for squares of level $q$ is asymptotic to $m_\pi/(\nu q)^2$ at fixed shape, and the penalty replaces $q$ by $q+p$. A smaller correlation of nearby small loops under the penalty is thus no evidence for faster decay at large separation.

**What remains open.** None of this improves $G_\xi(t)=O_C(t^{-2})$. In the setting of (455) one needs an upper bound on $\operatorname{Var}M$ as $R$ grows, and hence on the response of a normalised loop to typical changes of a boundary field at distance $R$. The averaged penalty in (456) does not give it. An estimate would have to control the boundary fields for which $\kappa$ is negative with their weights $p(w)$.

### Rotations of links and the stiffness at fixed cutoff

The proof of [exponential decay for the $O(n)$ models](https://github.com/openai/math/tree/main/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026) rotates the spins by slowly varying angles about fixed axes. The second variation of the action is then at most $b\|df\|_2^2$, since a constant rotation is a symmetry. We check the corresponding step for links at fixed $\beta>0$.

Take the periodic Wilson law of $SU(2)$ with action $S=\beta\sum_p(1-\frac12\operatorname{tr}U_p)$ and put $|X|^2=-\frac12\operatorname{tr}X^2$ on the Lie algebra. For a fixed Lie algebra valued function $F$ on the positively oriented links let $V_F$ be the derivative along $U_e\mapsto e^{tF_e}U_e$. With $w=\mathbb E\,\frac12\operatorname{tr}U_p$ we have
$$
 \mathbb E(V_FS)^2=\mathbb E\,V_F^2S
 =\beta w\sum_{x,\,\mu<\nu}\left(|F_{x,\mu}-F_{x,\nu}|^2+|F_{x+\mu,\nu}|^2+|F_{x+\nu,\mu}|^2\right)
 \ge3\beta w\|F\|_2^2\;,\qquad w>0\;.
                                                                    \tag{458}
$$
The first equality is integration by parts, since $V_F$ preserves Haar measure. For the second write the plaquette as $U_1U_2U_3^{-1}U_4^{-1}$ and differentiate $\frac12\operatorname{tr}(e^{-tD}e^{tA}U_1e^{tB}U_2U_3^{-1}e^{-tC}U_4^{-1})$ twice, where $A,B,C,D$ are the values of $F$ on its four links. The law is invariant under independent rotations at the starting vertices $x,x+\mu,x+\nu$ of these links. Averaging over them removes every product of two factors at different vertices and replaces the remaining holonomies by half their traces. Each link is in the position of $B$ or $C$ for three plaquettes, which gives the lower bound. Finally $w$ is a positive multiple of the derivative in $\beta$ of the logarithm of the partition function with weight $\exp(\frac\beta2\sum_p\operatorname{tr}U_p)$, which is strictly convex with derivative zero at $\beta=0$.

There is no derivative of $F$ on the right of (458). For $F_{x,\mu}=N^{-1}f_\mu(x/N)a$ with $f$ smooth of compact support and $a$ fixed, the cost is of order $\beta N^2$, whereas $\beta\|dF\|_2^2$ is of order $\beta$. The logarithmic gain from summing over frequencies does not compensate this. In particular $V_FS=0$ for every field only if $F=0$, so no fixed rotation of links takes the place of the constant rotations of spins. The argument does not cover functions $F$ depending on the links, for which $V_F$ need not preserve Haar measure.

A gauge-invariant stiffness does decrease at every fixed coupling. By (68ao) and (68at) of [the lattice note](LATTICE_MASS_GAP.md#L19025) with $\eta=L^{-1/2}$,
$$
 \frac{x_*}{1+x_*}\le O_\beta(L^{-1})
      +2\sum_{\substack{i<j\\ d_{ij}<\eta}}p_ip_j\;.
                                                                    \tag{459}
$$
Here $p_i$ are the thermal weights of the transfer eigenstates and $d_{ij}$ is the squared length of the vector of link current matrix elements between two of them. Thus (60) at such a size would follow from a bound on the last sum slightly below $1/98$. The stiffness gives no information on that sum. It contains the pairs of states in distinct sectors of the centre transformations. By the coexistence example (72) it stays at least $1/98-O_{b_*}(L^{-1})$ at every size for some representations and couplings, while the first term tends to zero.

For the $O(3)$ model the rotations likewise control only observables of one spin with mean zero over the sphere. The invariant observables are treated separately by Ginibre's inequalities and positive association, for which we have no counterpart here. All observables of the gauge theory are invariant under the site gauges.

**What remains open.** A bound on the last sum in (459) for the defining representation of $SU(2)$. The loss of stiffness does not give it.

### Correlation inequalities for the invariant observables

For the $O(3)$ model the invariant observables are treated by Ginibre's inequalities and positive association. We test the corresponding statements for $SU(2)$ in its defining representation, with $s_p=\frac12\operatorname{tr}U_p$ and weight $e^{\beta S}$, $S=\sum_p s_p$. In four dimensions they fail, because closed non-orientable surfaces of plaquettes exist. We then write the inequality which would give the mass at every coupling in closed form. It is open.

#### Closed surfaces of plaquettes

Let $\mathcal S$ be a finite connected set of plaquettes such that every link of one of them belongs to exactly two. Let $\chi$ be the Euler characteristic of the closed surface obtained by gluing along links. For square integrable class functions $w_p$ put $a_j(w)=d_j^{-1}\int w\chi_j$, $d_j=2j+1$, $\nu_j=(-1)^{2j}$. If there are at least five plaquettes, then under product Haar measure
$$
 \mathbb E_0\prod_{p\in\mathcal S}w_p(U_p)=\sum_{j}(\nu_jd_j)^{\chi}\prod_{p\in\mathcal S}a_j(w_p)\;.
                                                                    \tag{460}
$$
Indeed expand $w_p=\sum_j d_ja_j(w_p)\chi_j$ and integrate one link at a time. If the link lies in two different faces, $\int\chi_j(UA)\chi_k(UB)\,dU=\delta_{jk}d_j^{-1}\chi_j(AB^{-1})$ joins them, and the opposite orientation reduces to this case since $\chi_j(g)=\chi_j(g^{-1})$. If it occurs twice in one face, use $\int\chi_j(UAU^{-1}B)\,dU=d_j^{-1}\chi_j(A)\chi_j(B)$ or $\int\chi_j(UAUB)\,dU=\nu_jd_j^{-1}\chi_j(AB^{-1})$. Faces contribute $d_j$, links $d_j^{-1}$ and vertices $d_j$. The number of factors $\nu_j$ has the parity of the number of crosscaps, hence of $\chi$. The series converges absolutely since $|a_j(w)|\le\|w\|_2/d_j$ and $\chi\le2$.

In $\mathbb Z^4$ there is such a surface with $\chi=1$ and $28$ plaquettes. Write $(x;\mu\nu)$ for the plaquette at $x\in\mathbb Z^3$ in the directions $\mu\nu$. The seven plaquettes
$$
 (0,0,0;12),\ (-1,0,0;12),\ (-1,0,0;23),\ (-1,-1,0;23),\ (-1,-1,0;13),\ (0,-1,0;23),\ (0,-1,0;12)
$$
form in this cyclic order a Möbius band $\mathcal B$, whose boundary $C$ is a simple closed curve of length $14$. The seven plaquettes
$$
 (0,0,0;12),\ (0,-1,0;12),\ (-1,-1,0;12),\ (-1,0,1;12),\ (-1,-1,1;12),\ (0,0,0;23),\ (-1,1,0;13)
$$
have the same boundary. Put the first set in the layer $x_4=0$, the second in the layer $x_4=1$, and add the $14$ plaquettes over $C$ between the layers. The union $\mathcal S$ has $29$ vertices, $56$ links and $28$ plaquettes, every link lies in exactly two plaquettes and no vertices are identified. It is a projective plane. In $\mathbb Z^3$ a set of plaquettes with exactly two at each of its links bounds a region and is orientable.

For $\chi=1$ the coefficients $\nu_j=\int\chi_j(a^2)\,da$ are those of the density of $a^2$ for a Haar distributed $a$. This density is $K(g)=(2+\operatorname{tr}g)^{-1}$, by the change of variables to half the angle on the two preimages. Thus (460) becomes
$$
 \mathbb E_0\prod_{p\in\mathcal S}w_p(U_p)
 =\Big(\prod_{p\in\mathcal S}\int w_p\Big)\,\mathbb E\,K(g_1\cdots g_{28})\;,\qquad K(\mathbf 1)=\tfrac14\;,
                                                                    \tag{461}
$$
for nonnegative $w_p\ne0$, with independent $g_p$ of density proportional to $w_p$.

**Consequences.** Put $r(\beta)=I_2(\beta)/I_1(\beta)$, the ratio $a_{1/2}/a_0$ for the weight $e^{\beta s}$.

1. *Products of plaquette traces.* We have $a_j(s)=\frac14\mathbf 1_{j=1/2}$, so
$$
 \mathbb E_0\prod_{p\in\mathcal S}s_p=-2^{-55}\;.
                                                                    \tag{462}
$$
Fix $q\in\mathcal S$. The functions $\prod_{p\ne q}s_p$ and $s_q$ have mean zero, so their covariance is $-2^{-55}$. The function $\prod_{p\ne q}(1+s_p)$ is nonnegative and increasing in every trace, and its covariance with $s_q$ is also $-2^{-55}$, since no proper nonempty subset of $\mathcal S$ covers each link an even number of times. Given all other links, the density of the links of $\mathcal S$ relative to Haar measure lies between $e^{-C\beta}$ and $e^{C\beta}$. Hence for $0\le\beta\le\beta_0$ with an absolute $\beta_0>0$ the three signs persist at uniform coupling in every box containing $\mathcal S$. Both Griffiths inequalities and positive association of the plaquette traces are therefore false there.

2. *Two plaquettes.* Take coupling $\beta$ on $\mathcal S\setminus\{p,q\}$ and zero elsewhere. For every $\beta>0$,
$$
 \operatorname{Cov}(s_p,s_q)=-\tfrac18\,r(\beta)^{26}<0\;.
                                                                    \tag{463}
$$
Thus Ginibre's inequality fails for two plaquettes and nonnegative couplings, and increasing a coupling can decrease a plaquette mean. With coupling $\beta$ on $\mathcal B$ and zero elsewhere the simple loop $C$ has mean $-\frac12r(\beta)^7<0$, already in three dimensions.

3. *Abelian angles.* There is no parametrisation of the product Haar measure by a random parameter and independent uniform angles in which every $s_p$ is a combination of cosines of characters with nonnegative coefficients. It would make the left side of (462) nonnegative. Such a structure is what Ginibre's inequality requires.

4. *Small fields.* Let $E_p$ be the event that the angle of $U_p$ is at most $\epsilon$. For $28\epsilon<\pi$ equation (461) gives
$$
 \mathbb P_0\Big(\bigcap_{p\in\mathcal S}E_p\Big)\le\frac{1}{4\cos^2(14\epsilon)}\prod_{p\in\mathcal S}\mathbb P_0(E_p)\;,
                                                                    \tag{464}
$$
with ratio tending to $1/4$ as $\epsilon\to0$. The small-field events are thus negatively correlated under Haar measure at every small threshold.

5. *The ratio in (60).* On the time circle of length $l\ge4$ take direction $1$ as time. Join $\mathcal S$ to the torus $\{(t;\cdot)\}\times\partial([0,1]\times[2,3])$ in the directions $2,4$ at $x_3=0$ by the boundary of the cube over the plaquette $(0,0,0,1;12)$. The result is a connected surface with $\chi=-1$ and $F=30+4l$ plaquettes, and its lift to the circle of length $2l$ is connected with $\chi=-2$. With coupling $\beta$ on the surface and its translates by $l$, and zero elsewhere, (460) gives
$$
 \log(1+x)=2\log\frac{Z(l)}{a_0^F}-\log\frac{Z(2l)}{a_0^{2F}}=-r(\beta)^F\,(1+O(\beta))<0
$$
for small $\beta>0$. Hence $\log(1+x)$ is not increasing in the separate couplings, and (60) cannot be transported between couplings by such a monotonicity. For uniform coupling $x\ge0$ by positivity of the transfer.

**Large coupling.** Consider a cubic box with free boundary, symmetric about a three-dimensional cube, and let $\beta\to\infty$. After fixing a tree gauge, the scaled curvatures $\sqrt\beta F_p$ converge to three independent copies of a Gaussian field $dA$. For the outward orientation the six faces of the cube satisfy $\sum F_p=0$. With $g_0$ the variance of one face, $g_1$ the covariance of adjacent and $g_2$ of opposite faces, $g_0+g_2+4g_1=0$ and $g_2>-g_0$, so $g_1=-cg_0$ with $0<c\le\frac12$. For three faces at a corner, normalised to unit variance, put $u=|F_1|$, $w=|F_2|$ and $\kappa=c/(1-c^2)$. Then
$$
 \mathbb E\big[|F_3|^2\,\big|\,u,w\big]=3-\frac{6c^2}{1-c}+\frac{c^2}{(1-c)^2}
 \Big(u^2+w^2-2uw\big(\coth(\kappa uw)-\tfrac1{\kappa uw}\big)\Big)\;.
                                                                    \tag{465}
$$
Indeed $F_3$ has conditional mean $-c(F_1+F_2)/(1-c)$, and given $u,w$ the angle between $F_1$ and $F_2$ has density proportional to $e^{-\kappa uw\cos\theta}$. For small $u$ the bracket is $w^2+u^2(1-\frac23\kappa w^2)+O(u^4)$, which decreases in $u$ if $\kappa w^2>\frac32$. A law satisfying the lattice condition of Fortuin, Kasteleyn and Ginibre has increasing conditional means of this kind, and the condition passes to weak limits. It therefore fails for the plaquette energies at every sufficiently large $\beta$ on each such box. This does not decide positive association itself at large $\beta$.

**These inequalities would not suffice.** Ginibre's inequality holds for $U(1)$, also with the Villain weight, which is a limit of convolutions of Wilson weights. For that weight the four-dimensional photon is massless at large $\beta$ ([Fröhlich and Spencer, preprint pp. 44–52](https://archives.ihes.fr/document/P_81_40.pdf)). Suppose instead only that $\operatorname{Cov}_\beta(s_p,s_q)\ge0$ for all pairs at uniform coupling, which the examples above do not exclude. Since $\int_0^B\sum_q\operatorname{Cov}_\beta(s_p,s_q)\,d\beta\le2$ in every box, Fatou's lemma gives a summable covariance in the limit for almost every $\beta$. A massless decay of order $R^{-8}$ is summable too.

#### The derivative of the gap in the coupling

Use the metric of (458), in which each link group is the unit three-sphere, and let $\Delta$ be the Laplacian of the product Haar measure. On the periodic box of side $L$ let
$$
 \gamma_L(b)=\inf\left\{\mathbb E_b|\nabla f|^2 : f\text{ invariant under site gauges},\ \mathbb E_bf=0,\ \mathbb E_bf^2=1\right\}
$$
in the law with weight $e^{bS}$. The infimum is attained at eigenfunctions of $\mathcal L_b=\Delta+b\nabla S\cdot\nabla$. At almost every $b$ and for every minimiser $f$,
$$
 b\,\gamma_L'(b)=\gamma_L(b)+\mathbb E_b[f\Delta f]\;.
                                                                    \tag{466}
$$
Indeed $\gamma_L$ is locally Lipschitz. For fixed $f$ the quotient $\mathbb E_{b'}|\nabla f|^2/\operatorname{Var}_{b'}f$ is at least $\gamma_L(b')$ with equality at $b'=b$, so the derivatives agree where $\gamma_L$ is differentiable. That of the quotient is $\operatorname{Cov}_b(S,|\nabla f|^2-\gamma_Lf^2)$. Since $\mathcal L_bf=-\gamma_Lf$, the function $|\nabla f|^2-\gamma_Lf^2$ equals $\frac12\mathcal L_b(f^2)$. Integration by parts gives $\gamma_L'=-\mathbb E_b[f\nabla S\cdot\nabla f]$, and $b\nabla S\cdot\nabla f=-\gamma_Lf-\Delta f$.

**The missing inequality.** Suppose that for some locally bounded $C(b)\ge1$ and all large $L$, a minimiser $f$ at almost every $b\ge7/20$ satisfies
$$
 \mathbb E_b[f(-\Delta f)]\le C(b)\,\mathbb E_b|\nabla f|^2\;.
                                                                    \tag{467}
$$
Then (466) gives $\gamma_L(B)\ge\gamma_L(7/20)\exp\big(-\int_{7/20}^B(C(b)-1)\,db/b\big)$. The first factor is bounded below uniformly in $L$ by the [estimate at strong coupling](LATTICE_MASS_GAP.md). A lower bound on $\gamma_L$ uniform in $L$ gives exponential decay of invariant local covariances. To see this, compare $\mathbb E_b[FG]$ with $\mathbb E_b[P_tF\,P_tG]$ for the semigroup at $t=c_bR$, where $R$ is the distance of the supports. The influence of $F$ on links at distance $k$ is at most $C_F(C_bt)^k/k!$ by the bounded range of the Hessian, and the gap bounds the covariance of $P_tF,P_tG$ by $e^{-2\gamma t}$. The spectral argument after (5) then gives a mass at every coupling. So (467) is a sufficient correlation inequality. Both sides are means in the Wilson law. The left side has the Laplacian of Haar measure, the right side the Dirichlet form of the Wilson law.

Equation (466) and this argument hold for every representation, starting at a small coupling. For those in (72) they show that no $C(b)$ bounded on compact intervals can exist from strong coupling up to a neighbourhood of $b_*$. A proof of (467) must therefore use the defining representation.

**It is false for general functions.** For every $b>0$ and $C<\infty$ there are, for all large $L$, invariant $f$ of mean zero which violate (467). Take $f=g\,e^{\epsilon S/2}$ with $g$ in the span of $1$ and one plaquette trace, chosen with $\mathbb E_bf=0$ and normalised by $\mathbb E_{b+\epsilon}g^2=1$. Put $X=\mathbb E_{b+\epsilon}[g^2|\nabla S|^2]$. Dividing both sides by $\mathbb E_bf^2$, integration by parts gives
$$
 \frac{\mathbb E_b[f(-\Delta f)]}{\mathbb E_bf^2}\ge\frac{b\epsilon}2X-C_b\;,\qquad
 \frac{\mathbb E_b|\nabla f|^2}{\mathbb E_bf^2}\le\frac{\epsilon^2}2X+C_b\;.
                                                                    \tag{468}
$$
For the first use $b\,\mathbb E_b[f\nabla S\cdot\nabla f]=-\frac b2\mathbb E_b[f^2\mathcal L_bS]$ and $\mathcal L_bS=\mathcal L_{b+\epsilon}S-\epsilon|\nabla S|^2$. The term with $\mathcal L_{b+\epsilon}S$ is $\frac b2\mathbb E_{b+\epsilon}[\nabla g^2\cdot\nabla S]$, which is bounded since $g$ is local. By comparison with Haar measure near each link away from the plaquette, $X\ge c_bL^4$. The ratio of the two sides thus tends to at least $b/\epsilon$, and $\epsilon$ is arbitrary. These functions follow the change of the whole law with the coupling. An inequality of quadratic forms, for all invariant functions at once, therefore cannot give the mass by this route.

**What a direct estimate gives.** Bochner's formula for a minimiser reads
$$
 \mathbb E_b|\nabla^2f|^2=\gamma_L^2-2\gamma_L+b\,\mathbb E_b\langle\nabla^2S\,\nabla f,\nabla f\rangle\le C(1+b)\gamma_L\;,
$$
since $\gamma_L$ and the norm of $\nabla^2S$ are bounded. By Cauchy–Schwarz $|\mathbb E_b[f\Delta f]|\le\|\Delta f\|_2$, and the trace costs $\|\Delta f\|_2^2\le12L^4\,\mathbb E_b|\nabla^2f|^2$. Even without the factor $L^4$ this would give only $b\gamma_L'\ge-C\sqrt{(1+b)\gamma_L}$, which allows the gap to close at a finite coupling. In (467) a further factor $\sqrt{\gamma_L}$ has to come from cancellation in $\mathbb E_b[f\Delta f]$ over the volume.

**What remains open.** Inequality (467) for the slowest invariant function and the defining representation of $SU(2)$, uniformly in $L$. We have no proof and no counterexample. In (459) the remaining sum is at most $x_*/(1+x_*)$, since $2\sum_{i<j}p_ip_j$ over all pairs equals this ratio. So up to $O_\beta(L^{-1})$ the bound asked for there is (60) itself.

#### По-слаби достатъчни неравенства

**Разлика на две средни действия.** Нека $f$ е минимизираща функция за $\gamma_L(b)$ с $\mathbb E_bf=0$, $\mathbb E_bf^2=1$. Тогава $\mathbb E_b|\nabla f|^2=\gamma_L$, така че $\nu_0=f^2\mu_b$ и $\nu_1=\gamma_L^{-1}|\nabla f|^2\mu_b$ са вероятностни мерки. Производната преди (466) е $\operatorname{Cov}_b(S,|\nabla f|^2-\gamma_Lf^2)$, а $|\nabla f|^2-\gamma_Lf^2$ има средно нула. Следователно за почти всяко $b$
$$
 \frac{\gamma_L'(b)}{\gamma_L(b)}=\mathbb E_{\nu_1}S-\mathbb E_{\nu_0}S\;.
                                                                    \tag{469}
$$
Условието (467) е еквивалентно на $\mathbb E_{\nu_0}S-\mathbb E_{\nu_1}S\le(C(b)-1)/b$. В този запис множителят $\gamma_L$ се отделя сам. Остава да се ограничи разликата на пълното действие в две мерки, които се отличават от вакуума с едно възбуждане.

**Логаритмична загуба.** Нека $\gamma_L\le c_0$ при всички $L$ и $b\in[7/20,B]$. Достатъчно е при всички големи $L$ и почти всяко $b$ да имаме
$$
 \mathbb E_{\nu_0}S-\mathbb E_{\nu_1}S\le C(b)\log\frac{e\,c_0}{\gamma_L(b)}
                                                                    \tag{470}
$$
с локално ограничено $C(b)$. Наистина за $u=\log(ec_0/\gamma_L)\ge1$ от (469) следва $u'\le C(b)u$, откъдето
$$
 u(B)\le u(7/20)\exp\Big(\int_{7/20}^BC(b)\,db\Big)
$$
равномерно по $L$. Долната граница за $\gamma_L(B)$ може да е двойно експоненциално малка, но е положителна. При скала $R=\gamma_L^{-1/2}$ условието (470) допуска принос от ред единица от всяка двоична скала до $R$. Степен на логаритъма, по-голяма от единица, не е достатъчна за този аргумент, защото решенията на $u'=u^{1+\epsilon}$ стават безкрайни при крайно $b$.

**Условие само за плакети.** Използваме означенията от (66)–(67) в [бележката за решетката](LATTICE_MASS_GAP.md#L2704), където $l=L/2$, $m=L/4$, $h=L/8$ и $C_l=\operatorname{Cov}_l(Y,\tau_mY)$. Да предположим, че за някое $K_B$ и всички $L=L_j$ от (67)
$$
 C_l(b)\le K_B(\log L)^2\qquad\text{при } b\in(0,B],\quad 42\delta^2\le x_*(L)\le\delta\;,\quad \delta=1/48\;.
                                                                    \tag{471}
$$
Тогава (60) е изпълнено при всяко $b\in(0,B]$ за подходящо $L$ и имаме маса в цялата област. Наистина, ако (60) не е вярно при някое $b_*\le B$ за всяко $L_j$, то (67) и $\mathcal D_L\le\mathcal C_L\le C_l$ дават
$$
 K_B(\log L_j)^2\,|I_j|\ge\int_{I_j}\mathcal D_{L_j}\,db\ge\frac{c_\delta}{|I_j|}\;,\qquad c_\delta>0\;.
$$
Следователно $|I_j|\ge c/\log L_j\ge c'/j$. Интервалите $I_j\subset[0,b_*]$ не се пресичат, а $\sum 1/j$ е разходяща, което е противоречие.

В $C_l$ участват $(6hL^3)^2=\frac{9}{16}L^8$ двойки плакети с разстояние по окръжността на времето между $L/8$ и $L/4$, като половинките тегла по краищата не променят реда. Затова (471) иска единствено средната ковариация на два плакета на разстояние от ред $L$ да е най-много от ред $L^{-8}(\log L)^2$. С точност до логаритъма това е спадането на свободното безмасово поле. **За маса при всяка връзка е достатъчно корелациите на плакетите никъде да не спадат по-бавно, отколкото в слабо свързана безмасова теория.** Условието трябва да важи по целия път от силната връзка, а не само при голямо $b$.

За представянията от (72) условието (471) се нарушава, защото там две фази съществуват едновременно при $b_*$. То не може да следва само от положителност при отражение, от положителни коефициенти по характери или от инвариантност: теглата $e^{bs_n}$ на $SU(2)$ с големи четни $n$ имат всички тези свойства.

**Какво е известно.** Елементарната оценка след (67) дава $\int_0^B\mathcal C_L\,db\le C L^4$. За средната ковариация това е ред $L^{-4}$ след интегриране по $b$ вместо $L^{-8}(\log L)^2$. Липсва множител $L^4$. Положителността на отделните ковариации не го дава, както видяхме по-горе.

**Какво остава отворено.** Всяко от неравенствата (467), (470) и (471) е достатъчно, а (470) следва от (467). За дефиниращото представяне на $SU(2)$ нямаме нито доказателство, нито опровержение за никое от тях.

#### Условие за една двуточкова функция

В (471) участва сума по $L^8$ двойки плакети. Производната на $\log(1+x_*)$ обаче е разлика на едноточкови средни. Както в (65) на [бележката за решетката](LATTICE_MASS_GAP.md#L1254), но с множител $6L^4$ вместо записания там $3L^4$ (FINDINGS.md, F609),
$$
 \partial_b\log(1+x_*)=6L^4\big(p_{L/2}(b)-p_L(b)\big)\;,
                                                                    \tag{472}
$$
защото в $2\log Z_{L/2}$ и в $\log Z_L$ участват по $6L^4$ плакета. Нека $y_i$ е сумата на следите в един слой по времето: плакетите между срезовете $i$ и $i+1$ и половината от пространствените плакети на всеки от двата среза. Положим $\bar y_i=y_i/(6L^3)$. На окръжността с дължина $l=L/2$ нека
$$
 G_L(b)=\operatorname{Cov}_{L/2}\big(\bar y_0,\bar y_{L/4}\big)\;.
$$
Тогава $G_L\ge0$ и
$$
 \big|p_{L/2}(b)-p_L(b)\big|^2\le x_*(1+x_*)\,G_L(b)\;.
                                                                    \tag{473}
$$

**Доказателство.** Нека $k=l/2$, $T'=\partial_bT$, $\eta=\mathbb E_ly_0$ и
$$
 H=\frac{T^k}{\sqrt{Z_l}}\;,\qquad A=\frac{T^{(k-1)/2}(T'-\eta T)T^{(k-1)/2}}{\sqrt{Z_l}}\;.
$$
Вмъкването на $y_0$ в следата заменя един множител $T$ с $T'$. Със $z=Z_{2l}/Z_l^2=(1+x_*)^{-1}$ получаваме
$$
 \operatorname{Tr}HA=0\;,\qquad \operatorname{Tr}H^3A=z\,(\mathbb E_{2l}y_0-\mathbb E_ly_0)\;,\qquad
 \operatorname{Tr}A^2=\operatorname{Cov}_l(y_0,y_k)\;.
$$
Операторът $A$ е самоспрегнат, откъдето $G_L\ge0$. По неравенството на Коши–Шварц
$$
 z^2|\mathbb E_{2l}y_0-\mathbb E_ly_0|^2=|\operatorname{Tr}(H^3-zH)A|^2\le\|H^3-zH\|_{\rm HS}^2\operatorname{Tr}A^2\;.
$$
Нека $a_i$ са собствените стойности на $H^2$, подредени в намаляващ ред. Тогава $\sum a_i=1$, $\sum a_i^2=z$ и
$$
 \|H^3-zH\|_{\rm HS}^2=\sum_ia_i^3-z^2\le\sum_ia_i(a_i-a_0)^2\le1-a_0\le1-z=\frac{x_*}{1+x_*}\;,
$$
защото $\sum_ia_i(a_i-c)^2$ е най-малко при $c=z$ и $z\le a_0$. Деленето на $z^2(6L^3)^2$ дава (473).

**Следствие.** Да предположим, че за някое $K_B$ и всички $L=L_j$ от (67)
$$
 G_L(b)\le K_B\,\frac{(\log L)^2}{L^8}\qquad\text{при } b\in(0,B],\quad 42\delta^2\le x_*(L)\le\delta\;.
                                                                    \tag{474}
$$
Тогава (60) е изпълнено при всяко $b\in(0,B]$ за подходящо $L$ и имаме маса в цялата област. Наистина върху $I_j$ величината $\log(1+x_*)$ нараства с $c_\delta=\log\frac{1+\delta}{1+42\delta^2}>0$. От (472)–(474) следва
$$
 c_\delta\le6L_j^4\,|I_j|\,\sqrt{\delta(1+\delta)K_B}\;\frac{\log L_j}{L_j^4}\;,
$$
така че $|I_j|\ge c/\log L_j\ge c'/j$, което противоречи на $\sum|I_j|\le B$ както след (471). Достатъчна е и по-слабата едноточкова оценка $p_{L/2}-p_L\le K_B L^{-4}\log L$ при същите $b$.

Условието (474) казва колко могат да са свързани средните енергии на два слоя на разстояние $L/4$. Флуктуацията на самото $\bar y_0$ е поне от ред $L^{-3/2}$. Общата част трябва да е най-много от ред $L^{-4}\log L$. В (473) участва само диагоналната част на $A$, защото $H^3-zH$ е диагонален. Затова $G_L$ може да се замени с $(6L^3)^{-2}\sum_iA_{ii}^2$, а преходите между вакуума и възбудените състояния отпадат.

**Какво е известно за $G_L$.** За $1\le t\le l-1$ ковариацията $\operatorname{Cov}_l(\bar y_0,\bar y_t)$ е сума с неотрицателни коефициенти на $\lambda_i^{t-1}\lambda_j^{l-t-1}+\lambda_j^{t-1}\lambda_i^{l-t-1}$ и е най-малка при $t=l/2$. При $t=0$ тя е дисперсия и също не е по-малка. Сумата по $t$ е $\partial_bp_l/(6L^3)$, следователно
$$
 \int_0^BG_L(b)\,db\le\frac{p_l(B)-p_l(0)}{6lL^3}\le\frac1{3L^4}\;.
                                                                    \tag{475}
$$
Това дава само $|I_j|\ge cL_j^{-4}$, а такъв ред е сходящ. Между (475) и (474) липсва множител $L^4$, с точност до логаритъм.

При връзки $b_K\to\infty$ и $L=RB^K$ с фиксирано $R$ левата страна на (68an.286) е ограничена, така че там $p_{L/2}-p_L=O_R(L^{-4})$. Редът $L^{-4}$ в едноточковото условие следователно е естественият. Равномерност по $R$ не е доказана. Условието (474) дава маса при всяка фиксирана връзка, ако важи за всяко $B$. То не дава физическия мащаб: от $\sum_{j\le J}c'/j\le B$ следва само $J\le e^{CB}$, а (68an.266) иска успешен размер $L_0\le DB^{K_0}$, чийто логаритъм е линеен по $b_{K_0}$ (в последната формула $B$ е блоковият множител от (68an.266)). Затова въпросът не се свежда до краен интервал от връзки.

**Какво остава отворено.** Оценката (474), или едноточковата оценка, при всяко крайно $B$ за дефиниращото представяне на $SU(2)$. По (72) тя не е вярна за всички представяния.

#### Колко не достига

**Общата оценка.** Ковариацията $G_L$ е най-много средното по $t$ от $\operatorname{Cov}_l(\bar y_0,\bar y_t)$, тоест $\partial_bp_l/(3L^4)$ за $l=L/2$. От (472) и (473) следва
$$
 |\partial_b\log(1+x_*)|\le2\sqrt3\,L^2\sqrt{x_*(1+x_*)\,\partial_bp_l(b)}\;.
                                                                    \tag{476}
$$
Ако $\partial_bp_l$ е ограничено равномерно по $L$ върху $I_j$, оттук $|I_j|\ge cL_j^{-2}$. Без това предположение остава $|I_j|\ge cL_j^{-4}$ от (475). И двата реда са сходящи, а за противоречие е нужно $|I_j|\ge c/\log L_j$.

**Същото условие за енергиите.** Нека $\lambda_i=e^{-E_i}$ са собствените стойности на $T$ с $E_0\le E_1\le\cdots$, $a_i=\lambda_i^l/Z_l$ и $d_i=\partial_b(E_i-E_0)$. В израждане избираме базис, в който $T'$ е диагонален върху собственото подпространство. Тогава $A_{ii}^2=a_i(\partial_b\log\lambda_i-\eta)^2$ и $\eta=\sum a_i\partial_b\log\lambda_i$. Следователно $\sum_iA_{ii}^2$ е дисперсията на $d_i$ при тегла $a_i$. Тъй като $d_0=0$, неравенството на Коши–Шварц дава $(\sum_{i\ge1}a_id_i)^2\le(1-a_0)\sum_{i\ge1}a_id_i^2$ и
$$
 a_0\sum_{i\ge1}a_id_i^2\ \le\ \sum_iA_{ii}^2\ \le\ \sum_{i\ge1}a_id_i^2\;,\qquad a_0\ge\frac1{1+x_*}\;.
                                                                    \tag{477}
$$
Диагоналният вариант на (474) следователно е еквивалентен, с точност до константи, на
$$
 \sum_{i\ge1}a_i\big(\partial_b(E_i-E_0)\big)^2\le K_B'\,\frac{(\log L)^2}{L^2}
$$
при същите $b$ и $L$. Там енергиите със забележимо тегло $a_i$ са от ред $1/L$. Условието казва, че техният логаритъм се мени по $b$ със скорост най-много от ред $\log L$.

**Какво означава това (евристика).** При критична точка $b_*$ с показател $\nu$ на корелационната дължина енергиите от ред $1/L$ имат производна от ред $L^{1/\nu-1}$. Оценката (476) с ограничено $\partial_bp_l$ отговаря на $1/\nu\le2$, а (475) на $1/\nu\le4$, което е редът при съвместно съществуване на фази. Условието (474) изисква $1/\nu=0$. **И (467), (470), (471), и (474) изключват критична точка с крайно $\nu$ при крайна връзка.** Еквивалентност между тях не е доказана. Преходът от едното към другото обаче досега не е внесъл нова информация за динамиката, която да изключва такава точка за дефиниращото представяне.

#### Кутии с фиксирана къса страна

**Неравенство чрез центъра.** Нека $C_1,\dots,C_k$ са затворени криви и $s_C$ е нормираната следа по $C$. Нека $\langle\cdot\rangle_b$ е $\mathbb Z_2$ калибровъчната теория на същата кутия с тегло $e^{b\sum_p\sigma_p}$. Тогава
$$
 \Big|\mathbb E_b\prod_is_{C_i}\Big|\le\Big\langle\prod_i\sigma_{C_i}\Big\rangle_b\;.
                                                                    \tag{478}
$$
Наистина мярката на Хаар е инвариантна при $U_e\mapsto\sigma_eU_e$ със $\sigma_e=\pm1$. При фиксирано $U$ получаваме $\mathbb Z_2$ теория с връзки $J_p=bs_p(U)$, $|J_p|\le b$, а $|\prod s_{C_i}(U)|\le1$. За $\sigma_A=\prod\sigma_{C_i}$ и независими копия $\sigma$ с връзки $|J|$ и $\sigma'=\sigma\tau$ с връзки $J$ числителят на $\langle\sigma_A\rangle_{|J|}\pm\langle\sigma_A\rangle_J$ е
$$
 \sum_{\sigma,\tau}\sigma_A(1\pm\tau_A)\,e^{\sum_p\sigma_p(|J_p|+J_p\tau_p)}\ge0\;,
$$
защото всички коефициенти са неотрицателни. По второто неравенство на Griffiths за $\mathbb Z_2$ имаме $\langle\sigma_A\rangle_{|J|}\le\langle\sigma_A\rangle_b$. Това е вярно корелационно неравенство за $SU(2)$, но лявата страна не е ковариация. За две плакети дясната страна не клони към нула с разстоянието, така че (478) не дава (474).

**Твърдение.** Нека $N\ge1$ е фиксирано. Разглеждаме $\mathbb Z_N\times\mathbb Z_L^3$ с действието на Wilson в дефиниращото представяне и еднаква връзка $b$ на всички плакети. Нека $P_x$ е нормираната следа на произведението на $N$-те връзки по късата посока над $x\in\mathbb Z_L^3$ и $m=L^{-3}\sum_xP_x$. Има $b_1(N)$ и $R$, такива че за всяко $b\ge b_1(N)$ и всички достатъчно големи $L=2^kR$
$$
 \mathbb E_bm=0\;,\qquad \mathbb E_bm^2\ge\tfrac12\;,\qquad \gamma_{N,L}(b)\le\frac{2N}{L^3}\;,
                                                                    \tag{479}
$$
където $\gamma_{N,L}$ е цепнатината от (466) за тази кутия.

**Следствие.** За нито едно $N$ няма функция $C(b)$, ограничена върху компактни интервали и независима от $L$, с която (467) или (470) да важи върху $\mathbb Z_N\times\mathbb Z_L^3$ за всички големи $L$ и почти всяко $b$. Наистина кривината на Ricci на единичната $S^3$ е $2$, а нормата на $\nabla^2S$ е най-много абсолютна константа $C_0$. Критерият на Bakry и Émery дава $\gamma_{N,L}(b_0)\ge1$ при $b_0=1/C_0$ за всяко $L$. Тъждеството (466) и извеждането след (470) важат дословно и за тези кутии. Те биха дали положителна долна граница за $\gamma_{N,L}(b_1(N))$, равномерна по $L$, което противоречи на (479).

**Какво изключва това.** За $N\ge3$ кутията има същата локална структура като $\mathbb Z_L^4$: същата група и представяне, същата еднаква връзка, действие, линейно по всяка връзка, същите условни закони на отделните връзки, неотрицателни коефициенти по характери, положителност при отражение, и (478). **Доказателство на (467) или (470), което използва само тези свойства и дава $C(b)$, независимо от формата на кутията, е следователно невъзможно.** Константата може да важи само за кутии, чиято най-къса страна е поне $N_0(b)$, и доказателството трябва да използва това. За куба $\mathbb Z_L^4$ твърдението не дава контрапример, защото там всички страни растат при фиксирано $b$.

**Доказателство на (479): ефективният потенциал.** Използваме тегла $e^{-b(1-s_p)}\le1$. Нека $P_x=\cos\theta$ е постоянно и връзките са плоски. Линейните отклонения се разпадат на неутрална компонента, която не вижда $\theta$, и една комплексна заредена компонента с фаза $e^{2i\theta}$ при обиколка по късата посока. Нека $D_0$ е линейното калибровъчно преобразуване, а $D_1$ е линеаризираната кривина. Имаме $D_1D_0=0$ и $D_0D_0^*+D_1^*D_1=-\Delta_\theta\otimes1_4$. Гаусовият интеграл по модул калибровка дава за двете реални заредени компоненти множител $\det(D_0^*D_0)/\det{}'(D_1^*D_1)=\det(-\Delta_\theta)^{-2}$. С $\hat p^2=\sum_{i=1}^3(2-2\cos p_i)=2\cosh u-2$ и тъждеството $\prod_{k<N}\big(2\cosh u-2\cos\tfrac{2(\pi k+\theta)}N\big)=2\cosh Nu-2\cos2\theta$ отрицателният му логаритъм на единица обем клони към
$$
 F(\theta)=2\int_{[-\pi,\pi]^3}\log\big(2\cosh(Nu(p))-2\cos2\theta\big)\,\frac{dp}{(2\pi)^3}\;.
                                                                    \tag{480}
$$
Интегралът е краен и при $\theta=0$, а $F$ расте строго върху $[0,\pi/2]$ и $F(\pi-\theta)=F(\theta)$. Флуктуациите следователно предпочитат $P_x=\pm1$, с предимство, което не зависи от $b$.

**Блокове.** Вземаме $\epsilon=1/10$ и делим $\mathbb Z_L^3$ на блокове със страна $R$. Блокът е положителен, ако $P_x\ge1-\epsilon$ във всичките му точки, отрицателен, ако $P_x\le-1+\epsilon$ във всичките, и лош в останалите случаи. Нека $\cos\vartheta=1-\epsilon/2$ и $\kappa=\frac12(F(\vartheta)-F(0))>0$. Ще покажем, че за всяко $R$ при $b\ge b(R,N)$ и всички големи $L$ вероятността даден набор от $k$ блока да е лош е най-много $e^{-\kappa R^3k}$. Събитията са инвариантни и се запазват при отразяване в равнините между блоковете. По шахматната оценка е достатъчно
$$
 \frac{Z(\text{всички блокове са лоши})}Z\le e^{-\kappa L^3}\;.
                                                                    \tag{481}
$$

**Оценка отгоре на числителя.** Делим $\mathbb Z_L^3$ на кутии от цели блокове със страни между $n$ и $2n$, където $n$ е от ред $(\log b)^2$. Махаме плакетите между кутиите, чиито тегла са най-много едно, и интегрираме свободните връзки. Приносът на конфигурациите в една кутия с $\sum(1-s_p)>Kn^3\log b/b$ е най-много $b^{-Kn^3}$ и е пренебрежим при голямо $K=K(N)$. В останалите всяка плакета е на разстояние най-много $(\log b)^Cb^{-1/2}$ от единицата. Използваме дървесна калибровка: връзките по късата посока са единица освен последната, а пространствените връзки в един слой са единица по дърво. Кутията е едносвързана в пространствените посоки. Затова всички пространствени връзки са близки до единица, а всички линии са близки до линията $V_0$ в корена, с грешки $(\log b)^Cb^{-1/2}$. В лош блок няма как $P_x$ да е близо до $1$ в една точка и до $-1$ в друга, затова ъгълът на $V_0$ е в $[\vartheta,\pi-\vartheta]$. Около плоската конфигурация с линия $V_0$ членовете от трети ред дават общо $O((\log b)^Cb^{-1/2})$ в показателя. Остава гаусов интеграл с формата $q_\theta=\|D_1X\|^2$ върху свободните връзки, равномерно по $\theta\in[\vartheta,\pi-\vartheta]$.

**Оценка отдолу на знаменателя.** Ограничаваме всички връзки, които докосват стените на кутиите, до разстояние $b^{-1/2}$ от единицата. Те са $O(L^3/n)$ на брой и струват най-много множител $b^{-C}$ всяка. Минимумът на квадратичната форма по вътрешните връзки при такива гранични стойности е най-много $C/b$ на гранична връзка, както показва нулевото продължение. Вътрешните връзки в дървесна калибровка спрямо стената имат гаусова дисперсия най-много $n^C/b$. Ограничаването им до $(\log b)^{C'}b^{-1/2}$ не променя водещия ред и членовете от трети ред отново са пренебрежими. Остава гаусовият интеграл с условия на Dirichlet при $\theta=0$.

**Сравнение на детерминантите.** Собствените стойности на тези форми, различни от нула, са между $n^{-C}$ и $C$. Преходът от свободни или Dirichlet условия към периодични в пространството променя размерността и ранга с $O(n^2)$. По преплитането на собствените стойности логаритъмът на детерминантата се мени с $O(n^2\log n)$. Дървесната калибровка дава якобиан $\pm1$ извън корена и ограничен множител в него. На тора с усукване детерминантата е изчислена преди (480). При $\theta=0$ се отделят $O(1)$ нулеви моди, а сумите на Риман клонят към интеграла, защото особеността е логаритмична. Броят на степените $b^{-1/2}$ в двете оценки се различава с $O(n^2)$ на кутия. Общата грешка в логаритъма е следователно
$$
 O\Big(\frac{L^3}{n^3}\big(n^2\log b+n^2\log n+o(n^3)\big)\Big)=o(L^3)\qquad(b\to\infty)
$$
равномерно по $L$. Неутралните приноси и нормировките се съкращават. Получаваме $\log(Z(\text{всички са лоши})/Z)\le-L^3(F(\vartheta)-F(0)-o(1))$, откъдето следва (481).

**Съседни блокове с различен знак.** Нека $x,y$ са съседни точки с $P_x\ge1-\epsilon$ и $P_y\le-1+\epsilon$. Линията над $y$ е спрегната на линията над $x$, умножена по спрегнати на $N$-те плакета $p$ над връзката $(x,y)$. Затова $\sum_p\arccos s_p\ge\pi-2\arccos(1-\epsilon)\ge2$ и $\sum_p(1-s_p)\ge8/(\pi^2N)$. От друга страна $Z\ge(cb^{-3/2})^{4NL^3}$, като ограничим всяка връзка до разстояние $b^{-1/2}$ от единицата. Шахматната оценка и неравенството на Hölder по $O(1)$ класа връзки дават за всеки набор $\mathcal S$ от такива пространствени връзки
$$
 \mathbb E_b\prod_{(x,y)\in\mathcal S}\exp\Big(\frac b2\sum_p(1-s_p)\Big)\le(C_Nb^{C_N})^{|\mathcal S|}\;.
$$
Вероятността над всички връзки от $\mathcal S$ да има такава смяна на знака е най-много $\big(C_Nb^{C_N}e^{-4b/(\pi^2N)}\big)^{|\mathcal S|}$.

**Контури.** Ако блокът $B$ е положителен, а $B'$ е отрицателен, границата на свързаната компонента от положителни блокове около $B$ съдържа свързана повърхност, която отделя $B$ от $B'$, или повърхност с поне $c(L/R)^2$ стени. Зад всяка стена има лош или отрицателен блок. По Коши–Шварц и двете оценки вероятността за дадена повърхност с $r$ стени е най-много $q^r$, където $q\to0$, когато първо $R$, а после $b$ расте. Повърхностите с $r$ стени около дадена стена са най-много $C^r$, а началните стени за дългите повърхности са $O((L/R)^3)$. Следователно вероятността $B$ и $B'$ да са с противоположни знаци е най-много $\eta(q)+o_L(1)$, където $\eta(q)\to0$. За всички $x,y$ получаваме
$$
 \mathbb E_bP_xP_y\ge(1-\epsilon)^2-C\big(e^{-\kappa R^3}+\eta(q)\big)-o_L(1)\ge\tfrac12
$$
при подходящи $R$ и $b_1(N)$. Осредняването дава $\mathbb E_bm^2\ge\frac12$. Умножаването на всички връзки по късата посока в един слой по $-1$ запазва действието и сменя знака на $m$, така че $\mathbb E_bm=0$. Накрая $|\nabla P_x|^2\le N$, а различните $P_x$ зависят от различни връзки, откъдето $\mathbb E_b|\nabla m|^2\le NL^{-3}$. Това доказва (479).

**Какво остава отворено.** Неравенствата (467), (470), (471), и (474) за куба остават без доказателство и без опровержение. Новото изискване към доказателството на (467) или (470) е да използва, че най-късата страна е голяма спрямо $b$.

#### Още три опита за куба

**Колко голяма трябва да е най-късата страна.** Доказателството на (479) дава $b_1(N)\le CN^C$. Наистина $F_N(\vartheta)-F_N(0)\ge cN^{-3}$, което се вижда от областта $|p|\le1/N$ в (480). Вземаме $R\ge CN$ и $n$ от ред $N^5(\log b)^2$. Грешките от стените на кутиите са $O(Nn^2\log(nNb))$ и са малки спрямо $N^{-3}n^3$. Членовете от трети ред са най-много $(nN\log b)^Cb^{-1/2}$, а смяната на знака струва $C_Nb^{CN}e^{-cb/N}$ на връзка. Всичко това е достатъчно малко при $b\ge CN^C$. Да предположим, че (467) или (470) важи с локално ограничено $C(b)$ за всички кутии $\mathbb Z_N\times\mathbb Z_L^3$ с $N\ge N_0(b)$ и достатъчно големи $L$, където $N_0$ не намалява. Тогава
$$
 N_0(b)\ge c\,b^{c'}\qquad\text{при големи } b
                                                                    \tag{482}
$$
с положителни $c,c'$. В противен случай за някое $N$ условието би важало върху целия интервал $[b_0,b_1(N)]$, което противоречи на (479). Никакъв праг, независим от $b$, не е достатъчен.

**Условна цепнатина на $\mathbb Z_2$ теорията.** При фиксирано $U$ подстановката $U_e\mapsto\sigma_eU_e$ дава $\mathbb Z_2$ теория с връзки $bs_p(U)$. Оценка на цепнатината на нейната динамика по отделни връзки, равномерна по $U$ и $L$, би отделила дискретната част. Такава оценка не е вярна при голямо $b$, дори върху куба. При $U\equiv1$, $L=2^k$ и $b\ge b_2$ цепнатината е най-много
$$
 C L^4e^{-cbL}\;.
                                                                    \tag{483}
$$
Наистина плакетите със $\sigma_p=-1$ образуват затворено множество: във всеки тримерен куб броят им е четен. Свързваме два такива плакета, ако лежат в общ куб. По шахматната оценка вероятността всички плакети от дадено множество с $r$ елемента да имат $\sigma_p=-1$ е най-много $e^{-cbr}$. Нека $G$ е събитието всяка компонента да има по-малко от $L/16$ плакета. Тогава $\Pr(G^c)\le CL^4e^{-cbL}$. Върху $G$ всяка компонента лежи в кутия със страна под $L/2$ и е граница на $1$-коверига с носител в тази кутия, защото $H^2_c(\mathbb R^4;\mathbb Z_2)=0$. Премахваме компонентите и остава плоска конфигурация. Нека $f=\pm1$ е нейната холономия по първата посока и $f=0$ извън $G$. Тя не зависи от избора, защото $H^1_c(\mathbb R^4;\mathbb Z_2)=0$. Смяната на знаците на връзките в един слой дава $\mathbb Ef=0$, а $\mathbb Ef^2=\Pr(G)\ge\frac12$. Смяната на една връзка променя шест плакета, всеки два от които лежат в общ куб. Ако и двете конфигурации са в $G$, засегнатите компоненти лежат в обща кутия със страна под $L/2$ и $f$ не се променя. Формата на Дирихле на $f$ е следователно най-много $CL^4\Pr(G^c)$, което дава (483). При фиксирано $L$ непрекъснатостта по $U$ пренася оценката върху околност на $U\equiv1$ с положителна мярка. Този път следователно изисква да се използва, че типичното $U$ в голяма кутия е далеч от плоско. Това отново е непертурбативна информация за мярката $\mu_b$.

**Пряк опит за (467).** Нека $A_e$ е сумата на шестте произведения от по три връзки около $e$, така че частта от $S$, която съдържа $U_e$, е $\langle U_e,A_e\rangle$. Положим
$$
 h_e=3\langle U_e,A_e\rangle-b\big(|A_e|^2-\langle U_e,A_e\rangle^2\big)\;.
$$
Тогава $\mathbb E_b[h_e\, | \,(U_{e'})_{e'\ne e}]=0$ и за минимизиращата функция от (466)
$$
 \mathbb E_b[f(-\Delta f)]-\gamma_L=\frac b2\sum_e\mathbb E_b[f^2h_e]\;.
                                                                    \tag{484}
$$
Наистина $h_e=-\mathcal L_{b,e}\langle U_e,A_e\rangle$ за частта $\mathcal L_{b,e}$ на оператора по връзката $e$, $\sum_eh_e=-\mathcal L_bS$, а $b\,\mathbb E_b[f\nabla S\cdot\nabla f]=-\frac b2\mathbb E_b[f^2\mathcal L_bS]$. Условието (467) е следователно $\sum_e\mathbb E_b[f^2h_e]\le2(C(b)-1)\gamma_L/b$. Всяко събираемо е равно на $2\,\mathbb E_b[f\nabla_ef\cdot\nabla_eS]$. Ако събираемите се оценят поотделно, сумата е най-много $C_bL^2\sqrt{\gamma_L}$, а е нужно $C_b\gamma_L$. Липсва множител $L^2\gamma_L^{-1/2}$, който може да дойде само от съкращаване между връзките. Ако пък сумата се преобразува чрез уравнението за $f$, се получава отново (469). Върху $\mathbb Z_N\times\mathbb Z_L^3$ всички тези тъждества важат, а по (479) съкращаването не настъпва за всяко $b\le b_1(N)$. То следователно не е следствие от тъждествата и от локалните условни закони.

**Състояние.** И трите опита завършват на едно и също място. Нужно е сведение за мярката $\mu_b$ на мащаб, който расте с $b$, при връзки, при които няма малък параметър. За куба (467), (470), (471), и (474) остават без доказателство и без опровержение.

#### Опит чрез двумерни сигма модели

**Идеята.** Нека $V_x$ са връзките в посока $4$ с начала в двумерен лист $\{x_3,x_4\text{ фиксирани}\}$, $x=(x_1,x_2)\in\mathbb Z_L^2$. При фиксирани останали връзки те образуват $O(4)$ модел върху $S^3$ с връзка $b$, транспорти от връзките в посоки $1,2$ и външно поле от плакетите в равнината $(3,4)$. При плосък фон и нулево поле това е двумерният $O(4)$ модел. Ако цепнатината на условния закон беше положителна равномерно по $L$ и по фона при всяко $b$, методите за двумерните модели щяха да дадат контрол лист по лист.

**Твърдение.** Такава равномерна оценка не е вярна. Има $b_3$ и $C$, такива че за всяко $b\ge b_3$ и всяко голямо $L=2^k$ съществува отворено множество от фонове, при които цепнатината на условния закон в листа е най-много
$$
 \frac C{L^2}\;.
                                                                    \tag{485}
$$

**Доказателство.** Вземаме връзките в посоки $1,2$ до листа равни на единица. Всяко $V_x$ участва в два плакета в равнината $(3,4)$, чиито останали връзки включват $V'_{x+e_3}$ и $V'_{x-e_3}$. Те са различни за различни $x$. Затова полето $h_x$ в члена $b\,h_x\cdot V_x$ може да бъде произволен вектор в $\mathbb R^4$ с $|h_x|\le2$, независимо за всяко $x$. Избираме
$$
 h_x=\big((-1)^{x_1},(-1)^{x_2},(-1)^{x_1+x_2},0\big)\;,\qquad
 u_x=\Big(\tfrac{(-1)^{x_1}}4,\tfrac{(-1)^{x_2}}4,\tfrac{(-1)^{x_1+x_2}}8,0\Big)\;,
$$
така че $|h_x|=\sqrt3$ и $-\Delta u=h$ за решетъчния лапласиан. Допълването до квадрат дава с точност до константа
$$
 \sum_{\langle xy\rangle}(1-V_x\cdot V_y)-\sum_xh_x\cdot V_x=\frac12\sum_{\langle xy\rangle}\big|(V-u)_x-(V-u)_y\big|^2+\text{const}\;.
                                                                    \tag{486}
$$
Дясната сума е нула само ако $V=v+u$ с постоянно $v$. Условието $|V_x|=1$ за всички $x$ изисква $v\cdot u_x$ да не зависи от $x$, откъдето $v=\pm\rho e_4$ и $\rho^2=1-\frac1{16}-\frac1{16}-\frac1{64}=\frac{55}{64}$. Минимумите са следователно точно два, $g^\pm=\pm\rho e_4+u$. Същото пресмятане важи за един единичен квадрат, защото $u$ има период $2$ и е симетрично спрямо всяка линия от точки.

Нека енергията на квадрат е половината от сумата в (486) по четирите му страни. Наричаме квадрата лош, ако четирите му стойности не са на разстояние под $\epsilon$ от $g^+$ или от $g^-$. По компактност енергията на лош квадрат е поне $\delta(\epsilon)>0$. Отразяването в линии от точки запазва $h$, а при фиксирани стойности върху линията двете страни са независими. Затова важи шахматната оценка. Ограничаването на всяко $V_x$ до разстояние $b^{-1/2}$ от $g^+_x$ дава $Z\ge(cb^{-3/2})^{L^2}$. Вероятността дадени $k$ квадрата да са лоши е най-много $\big(Cb^{3/2}e^{-\delta b}\big)^k$. Два съседни добри квадрата имат обща страна и следователно един и същ знак. Смяна на знака изисква контур от лоши квадрати. Сумирането по контурите, както след (481), показва, че за всички $x,y$ вероятността $V_x$ и $V_y$ да са близо до един и същ минимум клони към единица при $b\to\infty$, равномерно по големите $L$.

Нека $f=L^{-2}\sum_xV_x\cdot e_4$. Отражението $e_4\mapsto-e_4$ запазва закона, така че средното на $f$ е нула. За малко $\epsilon$ и голямо $b$ средното на $f^2$ е поне $\frac12$, защото $\rho^2>\frac12$. Накрая $|\nabla f|^2\le L^{-2}$. Това дава (485) с $C=2$ за избрания фон. При фиксирано $L$ непрекъснатостта дава същото с $C=3$ върху околност на този фон.

**Какво означава това.** Аргумент, който пренася резултата за двумерните $O(n)$ модели лист по лист, трябва да използва типичния фон, а не най-лошия. Освен това условните закони на листовете са същите върху $\mathbb Z_N\times\mathbb Z_L^3$, когато листът и посоката на връзките са в дългите посоки. Там (467) и (470) са неверни по (479). Затова и равномерна оценка за листовете, дори да беше вярна, нямаше да е достатъчна без сведение за взаимодействието между листовете на големи мащаби.

**Състояние.** Този път също не дава (467), (470), (471), или (474) за куба.

#### Листове при типичен фон

**Условният закон.** За $b\to\infty$ при фиксирано $L$ и близо до плоска конфигурация с тривиални холономии фонът в (485) не е типичен. Съседните листове дават поле $h_x$ с дължина близо до $2$ и бавно менящо се направление. Пишем $V_x=e^{X_x}$ и линеаризираме. При фиксирани останали връзки формата за всеки цвят на $X$ в един лист е $\frac b2\langle X,(-\Delta_2+2)X\rangle$ с двумерния лапласиан $\Delta_2$. В гаусовата граница условният закон има следователно цепнатина от ред $b$ и експоненциално спадане, равномерно по $L$. Пречката от (485) изчезва.

**Влиянието между листовете.** Вземаме $w$ съседни листа в посока $3$ като един блок. Нека $K_w(x,y)$ е производната на условното средно на $X_x$ в блока по стойността $X_y$ в двата листа, съседни на блока. Тогава $K_w(x,y)\ge0$ и
$$
 \sum_yK_w(x,y)=1\qquad\text{за всяко } w,\ L \text{ и всяко } x \text{ в блока}\;.
                                                                    \tag{487}
$$
Наистина условното средно е хармонично продължение за тримерния решетъчен лапласиан в блока. Ядрото е неотрицателно по принципа за максимума. Постоянната функция е хармонична, което дава сумата. Същото важи за всеки краен блок от връзки в посока $4$ при фиксирано $x_4$, защото постоянно изместване на тези връзки не променя линеаризираната кривина.

**Извод.** Критерий от типа на Dobrushin иска сумата на влиянията да е строго под единица за някой краен блок. Във водещия ред при $b\to\infty$ тя е точно единица за всеки блок. Увеличаването на блока не помага. Свиване може да дойде само от поправките към гаусовата граница. По асимптотичната свобода очакваме те да станат от ред единица чак при блокове със страна от ред $e^{cb}$. Това последно изречение е евристика. При такива блокове критерият е по същество (60).

**Състояние.** При най-лошия фон условната цепнатина не е равномерна, (485). При типичния фон тя е добра, но влиянието между листовете не свива, (487). Разлагането по листове не дава (467), (470), (471), или (474) за куба.

#### Друг път до същата мярка

**Идеята.** Аргументът след (470) използва само, че мярката в края на пътя е $\mu_b$, а в началото му цепнатината е равномерна. Пътят не е длъжен да върви по $b$. Фиксираме $b$ и добавяме член
$$
 \kappa\,\mathcal M\;,\qquad \mathcal M=\sum_e\tfrac12\operatorname{tr}U_e\;.
                                                                    \tag{488}
$$
Това е фундаментално поле на Хигс с фиксирана дължина в унитарна калибровка. При $\kappa=0$ получаваме $\mu_b$. Нека $\gamma_L(\kappa)$ е цепнатината на съответната динамика върху всички функции. При $\kappa=0$ тя е най-много цепнатината върху инвариантните функции, така че долна граница за нея е достатъчна.

**Началото на пътя.** Има $C'$, такова че при $\kappa_0=C'(1+b)$ цепнатината е положителна равномерно по $L$. Наистина условният закон на $U_e$ има плътност, пропорционална на $e^{\langle U_e,\kappa_0+bA_e\rangle}$ с $|A_e|\le6$. Концентрацията му е поне $\kappa_0-6b$, а ковариацията му е най-много $C/(\kappa_0-6b)$. Влиянието на съседна връзка е най-много $Cb/(\kappa_0-6b)$, а съседните връзки са $18$. За голямо $C'$ сумата е под $\frac12$. Критерият на Dobrushin дава равномерна цепнатина за топлинната баня, а равномерната константа на Poincaré за отделна връзка я пренася върху динамиката.

**Достатъчното условие.** Както при (469), $\partial_\kappa\log\gamma_L=\mathbb E_{\nu_1}\mathcal M-\mathbb E_{\nu_0}\mathcal M$ за почти всяко $\kappa$. За цепнатина при $\kappa=0$ е достатъчно
$$
 \mathbb E_{\nu_1}\mathcal M-\mathbb E_{\nu_0}\mathcal M\le C(\kappa)\log\frac{ec_0}{\gamma_L(\kappa)}\qquad(0<\kappa\le\kappa_0)
                                                                    \tag{489}
$$
с ограничено $C(\kappa)$, независимо от $L$. Знакът е обратен на този в (470), защото $\kappa$ намалява по пътя.

**Защо и това не се затваря.** Върху $\mathbb Z_N\times\mathbb Z_L^3$ с фиксирано $N$ и $b\ge b_1(N)$ условието (489) не е вярно с никакво ограничено $C(\kappa)$, независимо от $L$. Началото на пътя има равномерна цепнатина и там, а в края му тя е най-много $2N/L^3$ по (479). Следователно и по този път доказателството трябва да вижда формата на кутията. За куба има и евристична пречка. При $b=\infty$ и тривиални холономии моделът е четиримерният $O(4)$ модел с връзка $\kappa$, който има фазов преход при крайно $\kappa_c$. При голямо крайно $b$ очакваме преход и по пътя с фиксирано $b$. За да се заобиколи, пътят трябва да мине през малки $b$ и да се върне по $b$ при $\kappa=0$ или при малко $\kappa$, а там въпросът отново е (470).

**Състояние.** Смяната на пътя не дава (467), (470), (471), или (474) за куба.

#### Сравнение с огрубена решетка

**Огрубяване.** Нека $f>0$ е класова функция на $SU(2)$ с неотрицателни коефициенти по характери и $\lambda\ge2$ е цяло. Полагаме
$$
 R_\lambda f=\big(f^{\lambda^2}\big)^{*\lambda^2}\;,
$$
където степента е поточкова, а $*$ е навивка по нормираната мярка на Хаар. Така $R_\lambda f$ има същите свойства. За тор $\Lambda$, чиито страни се делят на $\lambda$, нека $Z_\Lambda[f]$ е статистическата сума с тегло $f(U_p)$ на всеки плакет. Тогава
$$
 Z_\Lambda[f]\le Z_{\Lambda/\lambda}[R_\lambda f]\;.
                                                                    \tag{490}
$$
Наистина запазваме само плакетите в равнина $(\mu\nu)$, чиито други две координати се делят на $\lambda$, и повдигаме тяхното тегло на степен $\lambda^2$. Логаритъмът на общото тегло се променя с
$$
 D=\sum_p\big(\lambda^2\mathbf1_{\text{запазен}}(p)-1\big)\log f(U_p)\;.
$$
Запазените плакети са дял $\lambda^{-2}$ за всяка ориентация, затова по транслационна инвариантност средното на $D$ в първоначалната мярка е нула. Неравенството на Йенсен дава, че статистическата сума не намалява. Връзките във вътрешността на всяко квадратче $\lambda\times\lambda$ от запазени плакети участват само в неговата равнина. Интегрирането им дава навивката на $\lambda^2$ множителя.

**Сравнението, което е нужно.** Нека $x_f(L)=Z_{L/2}[f]^2/Z_L[f]-1$ с пространствени страни $L$, $f_0=e^{bs}$ и $f_{n+1}=R_\lambda f_n$. Да предположим следното.

1. За някое четно $L_0$ има $n$ с $x_{f_n}(L_0)\le\delta=1/48$.
2. За всяко $k<n$ и $L=\lambda^{n-k}L_0$
$$
 x_{f_{k+1}}(L/\lambda)\le\delta\quad\Longrightarrow\quad x_{f_k}(L)\le\delta\;.
                                                                    \tag{491}
$$

Тогава $x_b(\lambda^nL_0)\le\delta$, тоест (60) е изпълнено и има маса при връзка $b$. Това следва с индукция по $k$ от $n$ надолу. Първото условие следва, ако $f_n/\int f_n\to1$ равномерно. Числено това е така за $b=30$ и $\lambda=2,3$, но тук не е доказано.

**Защо няма загуба на обем в първи ред.** Нека $E_{l,t}$ е средното върху тора с дължина по времето $l$ при тегло, умножено с $e^{tD}$, и $x_t$ е съответното отношение за $l=L/2$ и $2l$. Тогава $x_0=x_f(L)$, $x_1=x_{R_\lambda f}(L/\lambda)$ и
$$
 \frac{d}{dt}\log(1+x_t)=2E_{l,t}D-E_{2l,t}D\;,\qquad \frac{d}{dt}\log(1+x_t)\Big|_{t=0}=0\;.
                                                                    \tag{492}
$$
При $t=0$ двете средни са нула поотделно. В (472) те са от ред $L^4$ и трябва да се съкратят. Функцията $D$ съдържа само импулси, различни от нула, от вида $2\pi m/\lambda$. Това е предимство пред (474). За (491) е достатъчно например дясната страна на (492) да е неотрицателна, докато $x_t\ge\delta$.

**Проверка спрямо досегашните пречки.**

- *Кутии с къса страна.* Върху $\mathbb Z_N\times\mathbb Z_L^3$ огрубяването може да се приложи най-много $\log_\lambda N$ пъти, така че (479) не противоречи на (491).
- *Други представяния.* За теглата от (72) при $b_*$ условието (60) не е вярно. Ако и там $f_n$ клони към константа, (491) трябва да се нарушава. Доказателството трябва да използва дефиниращото представяне.
- *Групата $U(1)$.* Очакваме потокът и там да отива към силната връзка, но експоненциално бавно, докато теорията с тегло на Villain е безмасова при голямо $b$. Доказателството трябва да използва и некомутативността.
- *Слаба връзка (евристика).* За $f$, близко до топлинното ядро с време $1/(2b)$, една стъпка намалява $b$ с $\frac13(1-\lambda^{-2})$ във водещия ред. Асимптотичната свобода дава намаляване $\frac{11}{3\pi^2}\log\lambda$. За $\lambda=2$ числата са $0.2500$ и $0.2575$, а за $\lambda=3$ са $0.2963$ и $0.4081$. Истинската теория достига силната връзка по-бързо от огрубената, което е знакът, нужен за (491). За $\lambda=3$ има запас.
- *Силна връзка.* Там сравнението на масите е обратно: $-4\log(b/4)$ на стъпка за първоначалната теория срещу $-8\log b$ за огрубената при $\lambda=2$ и малко $b$. Затова (491) е формулирано само при прага $\delta$ и за $L\ge\lambda L_0$, където двете страни вече са малки при силна връзка и голямо $L_0$.
- *Пълното неравенство $x_f(L)\le x_{R_\lambda f}(L/\lambda)$ не е общо вярно.* За двумерния модел на Изинг с $K=0.4$, $L=4$ точното пресмятане дава $1.3789$ срещу $1.3295$. При малки $x$ в разгледаните случаи знакът е правилният.

**Какво остава отворено.** Условието (491) за дефиниращото представяне на $SU(2)$ и първото условие за всяко $b$. Нямаме доказателство на (491). За разлика от (467), (470), (471), и (474), то сравнява две крайни системи при всяка стъпка и не съдържа производна по $b$.

**Връзка с литературата.** Идеята за (490)–(492) не е нова. [Tomboulis](https://arxiv.org/abs/0707.2179) сравнява по същия начин отношението на статистическите суми с усукване и без усукване с огрубените им стойности, и обявява доказателство за задържане при всяка връзка. [Ito и Seiler](https://arxiv.org/abs/0803.3019) показват, че доказателството е непълно. Общ параметър на интерполация за двете суми не е доказан, а несъответствие от ред $1/|\Lambda|$ вече разваля сравнението. [Обзорът им](https://arxiv.org/abs/0901.4246) формулира нужното неравенство като (2.2). Условието (491) е негов аналог за $x_*$ и е отворено по същата причина. Kanazawa също изброява [четири пропуска](https://arxiv.org/abs/0805.2742) в доказателството. Първото условие преди (491) е теорема на Ito за $SU(N)$ и $U(N)$ при $D\le4$ (Phys. Rev. Lett. 55 (1985) 558), цитирана в тези статии. Оригиналът не е проверен тук. Теоремата важи и за $U(1)$, където при слаба връзка няма задържане. Затова (491) не може да е вярно за $U(1)$ и доказателството трябва да използва некомутативността, както отбелязват и Ito и Seiler.

**Какво различава $SU(2)$ при слаба връзка.** За $f$, близко до топлинното ядро, разликата между ефективната връзка на огрубената и на първоначалната система на един и същ голям мащаб е в еднопримково приближение
$$
 \delta b(1)=\frac{11}{3\pi^2}\log\lambda-\frac13\big(1-\lambda^{-2}\big)\;.
                                                                    \tag{493}
$$
Това е $0.0075$ за $\lambda=2$, $0.1119$ за $\lambda=3$, и расте неограничено с $\lambda$. За $U(1)$ първият член липсва и сравнението в този ред няма нужния знак. Различаващото свойство следователно е коефициентът на асимптотичната свобода. Това е евристика и не покрива връзките, при които няма малък параметър.

**Пътят в (492) не е монотонен.** Достатъчното условие след (492), че производната е неотрицателна по целия път, не важи при слаба връзка. Теглото $e^{tD}$ дава нееднородни връзки $b\,w_p(t)$ със средно $1$. Класическата твърдост за еднородна кривина не се променя, защото $w_{\mu\nu}$ не зависи от $x_\mu$ и $x_\nu$. Знакът се определя от еднопримковата поправка $\delta b(t)$. Числено, с фоново поле, за $\lambda=2$ и след екстраполация по размера получаваме $\delta b(0.1)\approx-0.0044$ и $\delta b(0.5)\approx-0.091$, докато $\delta b(1)>0$. Методът възпроизвежда коефициента $\frac{11}{3\pi^2}\log2=0.2575$ с грешка, която намалява с размера. Отношението $x_t$ следователно първо намалява. Положителният знак се появява едва когато $(1-t)b$ стане от ред единица, където махнатите плакети флуктуират силно. Това е числен резултат, а не доказателство.

**Състояние.** Условието (491) остава отворено. Пътят от (492) не го доказва. Нужно е сравнение само на двата края, което използва (493) при слаба връзка и друг аргумент при междинните връзки.

**Сравнение само на двата края.** Условието (491) не е нужно с едно и също $\lambda$ при всяка стъпка. Нека $\lambda_k$ може да зависи от $f_k$. При $\lambda\to\infty$ огрубяването има граница. За $f=e^{bs}$ коефициентите на $R_\lambda f$, нормирани с нулевия, клонят по метода на Лаплас към
$$
 e^{-(n^2-1)/(2b)}\;,\qquad n=2j+1\;,
                                                                    \tag{494}
$$
тоест $R_\infty f$ е топлинното ядро с време $1/(2b)$. Всяка следваща стъпка дава отново топлинно ядро и според (493) намалява връзката с около $\frac13$, когато тя е голяма. За достатъчно големи $\lambda_k$ условието (491) казва само следното: ако при $f_{k+1}$ критерият е изпълнен при размер $L_0$, при $f_k$ той е изпълнен при някакъв по-голям размер. Ако при всяко $f_k$ има маса, това е вярно за всички достатъчно големи $\lambda_k$. Обратно, ако е вярно при всяка стъпка и веригата започва от силна връзка, при всяко $f_k$ има маса.

**Извод.** Със свободно избрани $\lambda_k$ условието (491) по веригата е равносилно на наличието на маса при всяко $f_k$. С фиксирано $\lambda$ то е по-силно, защото дава и количествена граница за мащаба. Сравнението с огрубена решетка следователно не намалява трудността на задачата. То я записва за редица от връзки със стъпка около $\frac13$. За междинните връзки пак е нужно независимо доказателство.

#### Крайна проверка при една опорна връзка

Условието (68an.266) в [бележката за решетката](LATTICE_MASS_GAP.md#L8824) иска един успешен размер при една достатъчно голяма връзка. По принцип това е крайно пресмятане. Преценяваме дали прагът за връзката, който дава сегашното доказателство, го допуска. Сметката е груба: приемаме, че всички неназовани константи са равни на единица. Това е благоприятно предположение, а не доказана граница.

**Блокът.** В [избора на радиусите](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3106) първият член е $Ck_c(1+d)^4/M$ с $d=\lceil C(1+\log M)^2\rceil$ и трябва да е под $k/2$. При единични константи това дава $M\ge9\cdot10^{11}$. Ако $d$ се избере икономично, от ред $\log M$, остава $M\ge3\cdot10^4$.

**Връзката.** Последният член в същата формула иска $CM\,C_Mh_{\rm cut}/r_0$ да е малко спрямо $k$, където $h_{\rm cut}=X^{-3/8}$, а $r_0$ и $k$ са отрицателни степени на $M$. Дори само от $Mh_{\rm cut}\le1$ следва $X\ge M^{8/3}$. Това е $10^{31}$ при избора в текста и $10^{12}$ при икономичния. С $h_{\rm cut}$ близо до $X^{-1/2}$, което е границата на метода, остава $X\ge M^2$, тоест поне $10^9$.

**Размерът.** По (68an.258) и еднопримковия коефициент логаритъмът на корелационната дължина при връзка $X$ е около $\frac{3\pi^2}{11}X\approx2.7X$. Успешен размер от ред $16$ до $64$ отговаря на $X$ между $1$ и $1.6$ в тази нормировка.

**Извод.** Между прага на доказателството и връзките, достъпни за пресмятане, има поне девет порядъка дори при единични константи и подобрени показатели. Явното извличане на $C_M$ от това доказателство не би направило проверката изпълнима. Нужен би бил различен метод за слаба връзка, който работи още при $X$ от ред единица, а такъв нямаме.

### Симетрията с изместване на полето

При $U(1)$ изместването $A\mapsto A+\eta$ със затворена 1-форма $\eta$ запазва действието при всяко $A$. При $SU(2)$ изместването има вида $A\mapsto A+\eta\,n$, където $n$ е единично адюнгирано поле, и
$$
 F\mapsto F+d\eta\,n-\eta\wedge D_An\;,
                                                                    \tag{495}
$$
защото $[\eta n,\eta n]=0$. Симетрията остава точна само при $D_An=0$. Тогава $[F,n]=0$ и връзката е приводима. Питаме дали големината на нарушението дава маса.

**Мярка за нарушението.** За конфигурация $U$ върху тор със страна $L$ нека
$$
 \lambda_1(U)=\min_{\varphi\ne0}\frac{\sum_{e=(x,y)}|\varphi_x-\operatorname{Ad}(U_e)\varphi_y|^2}{\sum_x|\varphi_x|^2}\;.
$$
Това е най-малката собствена стойност на ковариантния лапласиан върху адюнгирани полета. Тя е нула точно когато има ковариантно постоянно поле.

**Твърдение.** За всяко крайно $b$ и всяко гладко действие, което е класова функция на плакетите, има $c_b>0$, такова че върху $\mathbb Z_L^d$, $d\ge2$, с вероятност, клоняща към единица при $L\to\infty$,
$$
 \lambda_1(U)\ge c_b(\log L)^{-2/d}\;,\qquad\text{откъдето}\qquad \lambda_1(U)L^2\to\infty\;.
                                                                    \tag{496}
$$

**Доказателство.** Вземаме отделени един от друг блокове $q$ с фиксиран размер. Всеки съдържа два плакета с обща базова точка $x_q$ и холономии $h_1,h_2$. Наричаме $q$ добър, ако $\sum_i|v-\operatorname{Ad}(h_i)v|^2\ge\sigma_0|v|^2$ за всяко $v$. Лошите двойки $(h_1,h_2)$ при $\sigma_0\to0$ се свиват към двойките с обща ос, които имат мярка на Хаар нула. При фиксирани останали връзки плътността в блока е ограничена от константа $C_b$. Затова можем да изберем $\sigma_0=\sigma_0(b)>0$ така, че условната вероятност $q$ да е добър да е поне $\frac12$. В куб $Q$ със страна $\rho$ вероятността по-малко от една четвърт от блоковете да са добри е най-много $e^{-c\rho^d}$. При $\rho^d=C\log L$ с вероятност, клоняща към единица, всички кубове от разбиването имат поне една четвърт добри блокове.

Нека $E_Q(\varphi)$ е сумата по връзките в $Q$. От $\big||\varphi_x|-|\varphi_y|\big|\le|\varphi_x-\operatorname{Ad}(U_e)\varphi_y|$ и неравенството на Poincaré следва $\sum_Q(|\varphi|-m)^2\le C\rho^2E_Q$, където $m$ е средното на $|\varphi|$ в $Q$. В добър блок пренасянето по двата плакета дава $\sigma_0|\varphi_{x_q}|^2\le CE_q(\varphi)$. Сумираме по добрите блокове, чийто брой е поне $c\rho^d$. Получаваме $m^2\rho^d\le C(\sigma_0^{-1}+\rho^2)E_Q$ и
$$
 \sum_{x\in Q}|\varphi_x|^2\le C(\sigma_0^{-1}+\rho^2)E_Q(\varphi)\;.
$$
Сумирането по кубовете дава (496).

**Следствие.** Растежът на $\lambda_1L^2$ не влече (60) и не дава граница за цепнатината. Твърдението (496) важи и за теглата от (72) при връзката $b_*$, където (60) не е изпълнено. То важи, със степен $-\frac23$ и трите дълги посоки, и върху $\mathbb Z_N\times\mathbb Z_L^3$ при $b\ge b_1(N)$, където по (479) цепнатината на динамиката е най-много $2N/L^3$. Нарушението (495) е налице при всяка връзка. То обяснява защо теоремата на Голдстоун не се прилага, но не изключва безмасовост или съвместни фази по друга причина.

**Изгладен вариант (евристика).** Ако $U$ се замени с полето, усреднено до мащаб от ред $L$, шумът от малките мащаби отпада. При слаба връзка тогава $\lambda_1L^2$ е от ред $1/b(L)$, където $b(L)$ е ефективната връзка на този мащаб. Величината става определение на течащата връзка. Въпросът дали тя достига ред единица е отново въпросът за междинните връзки.

**Състояние.** В този вид симетрията с изместване не дава корелационно неравенство. Самата големина на $D_An$ не е достатъчна. Остава тъждеството за тока $\langle n,F\rangle$, чиято дивергенция е $\langle D_An,F\rangle$.

#### Токът на изместването

Питаме дали тъждеството за тока дава оценка отгоре за ковариациите. Нека $\mu\propto e^{bS}$ върху краен тор, $L=\Delta+b\nabla S\cdot\nabla$ и за гладко калибровъчно-ковариантно векторно поле $V$ нека $W_V=-\operatorname{div}V-b\,VS$. При $V_e=\eta_en_x$ това е токът на изместването заедно с члена от якобиана. Интегрирането по части дава $\mathbb E\,Vf=\mathbb E\,W_Vf$ и $\mathbb E\,W_V=0$.

**Твърдение.** За всяка гладка непостоянна инвариантна $f$
$$
 \operatorname{Var}f=\max_V\frac{(\mathbb E\,Vf)^2}{\mathbb E\,W_V^2}\;,
                                                                    \tag{497}
$$
където максимумът е по полетата с $\mathbb E\,W_V^2>0$.

**Доказателство.** От $\mathbb E\,Vf=\mathbb E\,W_V(f-\mathbb E f)$ и неравенството на Cauchy–Schwarz следва $\geq$. За $V=\nabla(-L)^{-1}(f-\mathbb E f)$ имаме $W_V=f-\mathbb E f$ и равенство.

Следователно всяко пробно поле с малка цена $\mathbb E\,W_V^2$ дава оценка **отдолу** за дисперсията. Изместването $\eta n$ е такова пробно поле. Нарушението $\eta\wedge D_An$ увеличава цената му и само отслабва тази оценка. За оценка отгоре е нужна долна граница на $\mathbb E\,W_V^2$ за всички градиентни полета наведнъж, а това е въпросът за цепнатината на $-L$.

**Цената на градиентно поле.** Нека $V=\nabla f$ и за плакет $p$ с холономия $s_p+h_p$, $h_p$ в алгебрата, нека $v_1,\dots,v_4$ са компонентите на $V$ по четирите му връзки, взети със знака на обхождането и пренесени до базовата точка по реда на обхождането. С $|dv|_p=|v_1+\dots+v_4|$ тъждеството на Bochner дава
$$
 \mathbb E(Lf)^2=\mathbb E|\nabla^2f|^2+2\,\mathbb E|\nabla f|^2
   +b\,\mathbb E\sum_p\Big(s_p|dv|_p^2+\sum_{i<j}\langle[v_i,v_j],h_p\rangle\Big)\;.
                                                                    \tag{498}
$$
Константата $2$ е кривината на Ричи на единичната $S^3$. Последният член е втората производна на $-s_p$ по $U_e\mapsto e^{tv_e}U_e$. Наистина $\frac12\operatorname{tr}$ от втория ред в подреденото произведение е $\frac12\operatorname{tr}\big((\sum v_i)^2(s_p+h_p)\big)+\frac12\sum_{i<j}\operatorname{tr}([v_i,v_j]h_p)$, а $(\sum v_i)^2=-|dv|_p^2$. Това е същото тъждество, което [бележката за решетката](LATTICE_MASS_GAP.md#L6999) ползва с подредените произведения от (68w).

**Къде влиза некомутативността.** При $U(1)$ комутаторите липсват. При $SU(2)$ само те могат да направят скобата отрицателна в плакет с $s_p\ge0$. Ако $V_e=\eta_en_x$, пренесените стойности на $n$ около плакета се различават най-много с $C(|D_An|+|h_p|)$, където $|h_p|$ идва от завъртането с холономията. Затова сумата от комутаторите е най-много $C|h_p||\eta|^2(|D_An|+|h_p|)$. Тя е нула, когато $n$ е ковариантно постоянно около $p$. За една проста примка $f=\frac12\operatorname{tr}U(C)$ градиентът има точно този вид: $\nabla_ef=\mp\operatorname{Im}U_x(C)$, и тази посока е ковариантно постоянна по $C$. За сума от примки градиентите в една точка имат различни посоки и комутаторите остават. Класът на полетата $\eta n$ не е затворен спрямо събиране, затова положителност върху него не се пренася върху собствените функции.

**Комутаторният член не е малка поправка.** Върху $\mathbb Z_N\times\mathbb Z_L^3$ при $b\ge b_1(N)$ най-малката положителна собствена стойност е $\gamma\le2N/L^3$ по (479). За нейната собствена функция лявата страна на (498) е $\gamma\,\mathbb E|\nabla f|^2$. Следователно последният член там е най-много $-(2-2N/L^3)\,\mathbb E|\nabla f|^2$, тоест унищожава почти целия принос на кривината. Долна граница $c(b)\,\mathbb E|\nabla f|^2$ за (498) с $c(b)>0$, независимо от $L$, следователно не може да се докаже, без да се използва формата на тора.

**Извод.** Токът $\langle n,F\rangle$ не дава оценка отгоре. Симетрията с изместване влиза в (497) от грешната страна. Приносът на действието, който различава $SU(2)$ от $U(1)$ в (498), е комутаторният член, а за куба $L^4$ нямаме достатъчна оценка за него. Такава оценка би трябвало да използва формата на тора и знака на корелацията между $[v_i,v_j]$ и $h_p$ за $v=\nabla f$, а не само големините им. Условията (467), (470), (471), (474) и (491) остават отворени.

#### Комутаторният член върху куба

Питаме дали кубът $\mathbb Z_L^4$ дава на комутаторния член в (498) знак, който тънкият тор не дава. Отговорът е не, когато $b$ е голямо спрямо $L$.

**Твърдение.** Има абсолютна константа $C_1$, такава че за всяко $L\ge2$ и $b\ge C_1L^4\log L$ цепнатината от (466) върху $\mathbb Z_L^4$ удовлетворява
$$
 \gamma_L(b)\le\frac{8}{L^2}\;.
                                                                    \tag{499}
$$

**Доказателство.** Нека $P_x$, $x\in\mathbb Z_L^3$, е нормираната следа на правата примка в посока $0$ през $x$ и $m=L^{-3}\sum_xP_x$. Умножаването на връзките в посока $0$ от един слой с $-1$ запазва закона и сменя знака на $m$, така че $\mathbb E_bm=0$. Градиентът на $P_x$ по всяка от нейните $L$ връзки има норма най-много $1$, а примките за различни $x$ нямат общи връзки. Затова $|\nabla m|^2\le L^{-6}\cdot L^3\cdot L=L^{-2}$.

За една примка имаме $P_x^2=\frac14(1+\chi_1(P_x))$, където $\chi_1$ е характерът на присъединеното представяне на холономията. Вземаме посока $0$ за време. Нека $\widetilde T$ е трансферният оператор преди проекцията върху инвариантните функции. Той е положителен и комутира с калибровъчните преобразования $U(g)$ в точките на слоя. Тогава
$$
 \mathbb E_b\chi_1(P_x)=\frac{1}{Z}\operatorname{Tr}\Big(\widetilde T^L\int\chi_1(g_x)\,U(g)\,dg\Big)\ge0\;,
$$
защото интегралът е една трета от ортогонална проекция, която комутира с $\widetilde T$. Следователно $\mathbb E_bP_x^2\ge\frac14$ при всяко $b$.

Остава да сравним различни $x$. Нека $\varepsilon=\mathbb E_b(1-s_p)$. Примките през $x$ и $y$ се свързват през най-много $n=\frac32L^2$ плакета, а всеки от тях променя следата най-много с $|1-U_p|=\sqrt{2(1-s_p)}$. Затова $\mathbb E_b|P_x-P_y|^2\le2n^2\varepsilon=\frac92L^4\varepsilon$ и
$$
 \mathbb E_bm^2=\mathbb E_bP_x^2-\frac{1}{2L^6}\sum_{x,y}\mathbb E_b|P_x-P_y|^2\ge\frac14-\frac94L^4\varepsilon\;.
$$
Логаритъмът $\varphi(b)$ на статистическата сума с тегло $e^{-b\sum(1-s_p)}$, разделен на броя плакети, е неположителен и изпъкнал, и $\varphi'=-\varepsilon$. Ограничаваме връзките до разстояние $b^{-1/2}$ от единицата и получаваме $\varphi(b)\ge-C(1+\log b)$ за $b\ge1$. Тъй като $\varepsilon$ намалява по $b$, следва $\frac b2\varepsilon(b)\le\varphi(b/2)-\varphi(b)\le C(1+\log b)$. При $b\ge C_1L^4\log L$ това дава $\varepsilon\le1/(18L^4)$ и $\mathbb E_bm^2\ge\frac18$. Функцията $m$ е пробна функция за $\gamma_L$ и дава (499).

**Следствие за (498).** За собствената функция на $\gamma_L$ при такива $b$ последният член на (498) е най-много $-(2-8/L^2)\,\mathbb E|\nabla f|^2$. Това е същото почти пълно унищожаване както върху $\mathbb Z_N\times\mathbb Z_L^3$. Тъждество или неравенство, което важи върху всички кубове и при всички $b$, не може да даде долна граница $-(2-c)\,\mathbb E|\nabla f|^2$ с $c>0$, независимо от $b$ и $L$.

**Интегрирането по части.** При прехвърляне на $\nabla_i$ в $b\,\mathbb E\langle[\nabla_if,\nabla_jf],h_p\rangle$ приносът на самия плакет $p$ от производната на теглото изчезва, защото $\langle h_p,[v_j,h_p]\rangle=0$. Без числовите множители остават членове от три вида: $b\,\mathbb E f\langle v_j,h_p\rangle$, $b\,\mathbb E f\,\langle h_p,[\nabla_i,\nabla_jf]\rangle$ със смесената втора производна на $f$, и $b^2\,\mathbb E f\langle v_j,[h_p,h_{p'}]\rangle$ за различни плакети $p,p'$ с обща връзка. Първият вид е от типа $b\,\mathbb E f\,\nabla S\cdot\nabla f$, който по (466) се изразява чрез $\gamma_L$ и лявата страна на (467). За другите два нямаме оценка. Знак не може да излезе от самото пресмятане, защото то важи и в случая на (499).

**Следствие за (467).** Нека (467) важи с $C(b)$ за всички $L\ge L_0$. За големи $B$ избираме $L$ от ред $(B/\log B)^{1/4}$. От (499) и долната граница след (467) следва
$$
 \int_{7/20}^{B}(C(b)-1)\,\frac{db}{b}\ge\frac12\log B-\frac12\log\log B-O(1)\;.
                                                                    \tag{500}
$$
Константата в (467) следователно не може да клони към число, по-малко от $\frac32$, когато $b\to\infty$. Ако $\gamma_L$ за големи $L$ спада като $e^{-cb}$, както се очаква от асимптотичната свобода, $C(b)$ трябва да расте линейно. Последното изречение е евристика.

**Извод.** Действието и симетрията с изместване се записват чрез локални тъждества, които важат за всяко $L$ и всяко $b$. По (499) те сами не дават нужната граница и върху куба. Доказателството трябва да използва, че $L$ е голямо спрямо $b$. Това е режимът на асимптотичната свобода след малките физически обеми и е същият въпрос за междинните връзки. Условията (467), (470), (471), (474) и (491) остават отворени, а (499) и (500) са само ограничения за това какви константи са възможни.

#### Мащабната симетрия

Класическото действие в четири измерения е инвариантно и при смяна на мащаба. Питаме какво дава тази симетрия за неравенството. Най-ясно е в непрекъснато време. Върху пространствен тор $\mathbb Z_L^3$ нека $H_\kappa=-\Delta-\kappa S$ действа върху инвариантните функции на пространствените връзки, със $S=\sum_ps_p$ по пространствените плакети. Нека $\psi_0,\psi_1$ са нормирани собствени функции за двете най-ниски собствени стойности, $\delta(\kappa)$ е разликата между тях и $D_i=\langle\psi_i,-\Delta\psi_i\rangle$. При почти всяко $\kappa>0$
$$
 \kappa\,\delta'(\kappa)=\delta(\kappa)-(D_1-D_0)\;,\qquad
 \kappa\,\partial_\kappa\log\frac{\delta}{\sqrt\kappa}=\frac12-\frac{D_1-D_0}{\delta}\;.
                                                                    \tag{501}
$$
Наистина $\delta'=-(\langle S\rangle_1-\langle S\rangle_0)$ по първи ред на теорията на пертурбациите, а $\delta=(D_1-D_0)-\kappa(\langle S\rangle_1-\langle S\rangle_0)$. При израждане избираме базис, в който $S$ е диагонален върху собственото подпространство.

Величината $\delta/\sqrt\kappa$ е пропорционална на енергията в единици на решетката, когато времето и пространството имат един и същ мащаб в класическата граница. Класическата мащабна симетрия казва, че тя не зависи от $\kappa$, тоест че електричната част $D_1-D_0$ е точно половината от енергията. Отклонението от половината измерва нарушението на симетрията.

Условието $D_1-D_0\le C(\kappa)\,\delta$, равномерно по $L$, има същата роля за $H_\kappa$, каквато (467) има за динамиката: от (501) следва $\delta(\kappa)\ge\delta(\kappa_0)\exp\big(-\int_{\kappa_0}^{\kappa}(C-1)\,d\kappa/\kappa\big)$. То иска нарушението на мащабната симетрия да е ограничено при всяка връзка. Това е твърдение за бета функцията извън теорията на пертурбациите. Самото тъждество (501) не казва нищо за големината му, защото важи за всяка група и всяко действие, включително когато цепнатината изчезва.

**Кои симетрии различават $SU(2)$ от $U(1)$.** Теорията $U(1)$ с тегло на Villain е безмасова при голямо $b$ по резултата на Fröhlich и Spencer, цитиран преди (466). Довод, който използва само свойства, общи за двете групи, следователно не може да даде маса при всички $b$.

| Свойство | $U(1)$ | $SU(2)$ | Дава ли неравенството |
|---|---|---|---|
| калибровъчна инвариантност, симетрии на решетката, положителност при отражение | да | да | не, общо свойство |
| $\int\lvert F\rvert^2\ge\lvert\int F\wedge F\rvert$ и самодуалност | да | да | не, общо свойство |
| мащабна инвариантност на класическото действие | да | да | не, общо свойство |
| изместване със затворена 1-форма | точна симетрия | нарушена чрез $\eta\wedge D_An$ | не, по (496), (497) и (499) |
| център | $U(1)$ | $\mathbb Z_2$ | не самостоятелно, по (478) и (479) |
| знак на нарушението на мащабната симетрия при голямо $b$ | без члена $\frac{11}{3\pi^2}\log\lambda$ | с този член, (493) | отворено, това са (467) и (491) |

**Извод.** Сред изброените свойства само последното може да даде нужния знак, и то е проверено само при голямо $b$. Условията (467) и (491) са негови точни форми при произволна връзка. Списъкът съдържа симетриите, които разгледахме, и не е доказано, че е пълен. Мащабната симетрия не дава корелационно неравенство. Тя обяснява защо липсващото неравенство е именно това.
