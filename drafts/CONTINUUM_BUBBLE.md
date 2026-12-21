# Bubble insertion in the continuum

Work in an ergodic state $\mathcal W_\xi$ of [the infinite-volume manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L117). Write $\Omega$ for its vacuum, $T(t)=e^{-tH}$, $S_y$ for spatial translation and
$$
 \mathcal L_s(v)=\|v\|^2-\|T(s)v\|^2,\qquad s>0 .
$$
A mass $m>0$ requires $\mathcal L_s(v)\ge(1-e^{-2ms})\|v\|^2$ for every $v\perp\Omega$, at one fixed physical time $s$. This follows in both directions by the spectral theorem. The estimates below are uniform in $\xi$.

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
