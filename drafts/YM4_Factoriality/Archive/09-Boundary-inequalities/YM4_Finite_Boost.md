# Finite-radius estimate using both edges of the Wilson boost strip

Use the selected vacuum, the Hermitian kernels and [the two crossing relations](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). Write $v=a1-\omega(a)1$ for an arbitrary admissible column at $(R,d)$ and $\delta=K_0(v,v)-K_d(v,v)$. Let $d\le s\le R$.

Choose points $p_j=R n_j$ on the sphere with mutual distances at least $s$, $|n_j|=1$. At each point use a Hermitian probe with column $y_j$ assigned inside a cone of radius $s/8$ about $p_j+2s n_j$ at time zero. The same result holds with all centres $p_j-2s n_j$. We take smooth probes with the needed small translation margins, for example arbitrary bounded Hermitian kernels averaged in the indicated open sets against real smooth functions of the translations. Coefficients can be absorbed into the individual probes. Put
$$
      E_{\rm r}=\sum_j\left(\|H^{1/2}y_j\|^2+
                                  s^4\|H^{5/2}y_j\|^2\right).
$$
With $P_j=n_j\cdot\mathbf P$ we obtain for either light component
$$
 \boxed{\displaystyle
 \left|\left\langle v,\sum_j (H\pm P_j)y_j\right\rangle\right|^2
       \le C\,\delta\,\big(s^{-1}+s/(Rd)\big) E_{\rm r}.}         \tag{1}
$$
The constant is independent of the cardinality of the array and the operator norms. In particular for $s^2\le Rd$ the right side is $C'\delta E_{\rm r}/s$. Adding or subtracting the two bounds gives the estimate separately for the time derivative and the sum of the outward spatial derivatives. For a finite-energy $v$ the right side in (1) can instead be taken to be
$$
             C\max(d/s,s/R)\,\|H^{1/2}v\|^2 E_{\rm r}.            \tag{2}
$$
These are bounds on the **complex** scalar. On strictly separated placements its real energy part already vanishes. The other quadrature is needed here.

## Motion in the two orders

First use the outer probes. Denote the boost about $(0,p_j)$ along $n_j$ by $B_j(t)$, with the sign of [the two-reflection formula (82)](../../../FACTORIALITY_4D.md#L1656). The right wedge is measured from $p_j$. Write $L_{j,\pm}$ for $H\pm P_j$ with the labels ordered so that
$$
          B_j(t)L_{j,\pm}B_j(-t)=e^{\pm t}L_{j,\pm}.
$$
The probes $iL_{j,\pm}y_j$ are also Hermitian columns, by real displacement differentiation. By (82) the vector functions $B_j(z)iL_{j,\pm}y_j$ are holomorphic for $0<\operatorname{Im}z<\pi$, continuous and bounded on the closed strip. On the upper edge they are $-i B_j(t)L_{j,\pm} J_j y_j$ with $J_j$ the wedge reflection with conjugation. Translations of the wedge origins do not affect the momentum identities.

For the moment take $v$ of finite energy, allowing its thickness to be as large as $2d$. Set
$$
          F_\pm(z)=\left\langle v,\sum_j B_j(z)iL_{j,\pm}y_j\right\rangle .
$$
Choose $e^b=c\min(s/d,R/s)$ with a sufficiently small numerical $c$. When $b\ge1$, both edges of each function are real for $|\operatorname{Re}z|\le b$. On the lower edge the boosted probes are spacelike to the enlarged ball. On the upper edge they lie in the smaller ball. In fact write a point relative to $p_j$ as $(t,l n_j+y)$ with $y\perp n_j$. Before boosting on the outer side $l\pm t$ lie between $15s/8$ and $17s/8$, and on the reflected side use $-l$ instead. Boosting multiplies the two light coordinates by opposite exponential factors, leaving $y$ unchanged. On the inner side $R+l\ge R/2$ and the transverse increase of the spatial radius over $R+l$ is at most $C s^2/R$. Take $c$ small compared with the fixed margin. Both inclusions follow, including a strict margin for the derivatives. Thus the two real boundary values use the two different membership conditions.

## A uniform bound throughout the strip

We prove
$$
            |F_\pm(z)|\le C e^{\pm\operatorname{Re} z/2}
                              \|H^{1/2}v\|\sqrt{E_{\rm r}} .       \tag{3}
$$
It suffices to prove on **both entire real edges**
$$
       \left\| e^{\mp t/2}H^{-1/2}
                      \sum_j B_j(t)L_{j,\pm}y_j\right\|^2
                       \le C E_{\rm r},                          \tag{4}
$$
and the same estimate replacing all $y_j$ by $J_j y_j$. The vacuum is omitted. Indeed one may use $(H+\epsilon)^{-1/2}$ instead in the vector functions, multiply by $e^{\mp z/2}$, and apply three lines. The growth for fixed $\epsilon$ and finite array is at most exponential in $|\operatorname{Re}z|$, so a multiplier $e^{\gamma z^2}$ with $\gamma\downarrow0$ suffices. Pair with $H^{1/2}v$ and remove $\epsilon$ by strong convergence of $\sqrt{H/(H+\epsilon)}$ on the vacuum complement. This avoids a domain assumption for an inverse power inside the strip.

### The range with separation

For $e^{|t|}s\le c_1 R$ with a sufficiently small fixed $c_1$, the boosted supports remain separated except for boundedly many neighbours at each site. Indeed two points at signed radial distances $l_i,l_j$ from the respective origins have, before the bounded transverse corrections, squared spatial distance minus squared time difference
$$
          (l_i-l_j)^2-(t_i-t_j)^2+
                           (R+l_i)(R+l_j)|n_i-n_j|^2 .
$$
The first two terms together are bounded below by $-Cs^2$ by the common boost in the corresponding two coordinates. For the transverse corrections the term involving $l_i-l_j$ is controlled with the same precision: a transverse vector at $n_i$ has dot product at most its norm times $|n_i-n_j|$ with $n_j$. Thus the extra error is at most $C Rs |n_i-n_j|+Cs^2$. Separation follows for $R|n_i-n_j|>C's$. Partition into boundedly many colours of pairwise separated supports by packing. This works also on the reflected edge.

For one colour write $u_j=B_j(t)y_j$ or $B_j(t)J_jy_j$. The following inequality keeps the small light component in the estimate:
$$
  \left\|H^{-1/2}\sum_j (H\pm n_j\cdot\mathbf P)u_j\right\|^2
                    \le 2\sum_j\langle u_j,(H\pm n_j\cdot\mathbf P)u_j\rangle .
                                                                    \tag{5}
$$
In the joint spectral representation set $\beta=\mathbf P/H$. The number $1\pm n_j\cdot\beta$ is the scalar product of the unit vector $(\pm\beta,\sqrt{1-|\beta|^2})$ with $(n_j\pm\beta,\sqrt{1-|\beta|^2})$. Bound by the squared norm of the corresponding four-component sum with weights $H^{1/2}u_j$. Its cross terms use the real pairing with multiplier
$$
                 (1+n_i\cdot n_j)H\ \pm\ (n_i+n_j)\cdot\mathbf P .
$$
They vanish by differentiating the real vacuum pairing at spacelike separation in time and space. The diagonal gives (5). Apply the boost scaling of $L_{j,\pm}$ to (5). The left side of (4) uses $e^{\pm t/2}H^{-1/2}\sum_j L_{j,\pm}u_j$, so the exponentials cancel. Sum over the colours.

### The range without separation

At larger rapidities the reflected supports can pass through the centre of the sphere. We use momentum instead. The spatial energy measure of each initial column $y$ or $J_jy$ satisfies
$$
       \int_{\angle(\mathbf p,e)\le\theta} E\,d\mu_y(E,\mathbf p)
           \le C\theta^2\big(\|H^{1/2}y\|^2+s^4\|H^{5/2}y\|^2\big)
                                                       \quad (0<\theta\le\pi).
                                                                    \tag{6}
$$
Here $e$ is any direction. The real spatial autocorrelation of $H^{1/2}y$ has support in a ball of radius $Cs$ by separation and time differentiation. Thus the symmetrised momentum density is at most $Cs^3\|H^{1/2}y\|^2$, which bounds the unsymmetrised measure by twice this density. Integrate up to $|\mathbf p|=1/s$. Above that radius use the identical bound for $H^{1/2}H^2y$ and multiply by $|\mathbf p|^{-4}$ by the forward cone. The column $H^2 y$ is a signed second time derivative with the same localisation. These two radial integrations give (6).

Suppose $t\ge0$ and set $\kappa=e^{-t}$, $N=R/s$, so $N\kappa\le c_1^{-1}$. For an output momentum let $r=L_{j,+}/H\in[0,2]$, depending on the site. Its light components are $\kappa L_+^{\rm in}$ and $\kappa^{-1}L_-^{\rm in}$ in terms of the input. The individual squared spectral weights in (4), pulled back before the boost, are exactly
$$
                         r L_+^{\rm in},\qquad (2-r)L_-^{\rm in}.
$$
On $r\le\kappa^2$ the output supports have bounded overlap by angular packing. On a dyadic range $a\le r\le 2a$ above $\kappa^2$, their overlap is at most $C(1+N^2a)$. Indeed when $a$ is small the site normals must lie in a cap of radius $C\sqrt a$ about a prescribed signed momentum direction, and for larger $a$ use the whole array count. For inputs in this range,
$$
                L_-^{\rm in}/L_+^{\rm in}\le 2\kappa^2/a .
$$
Thus their directions lie in a cap of radius $C\kappa/\sqrt a$ about the opposite signed direction, allowing the whole sphere when this ratio is not small. By (6) the two squared norms per site on this dyadic range cost at most $C\kappa^2$ and $C\kappa^4/a^2$ times the corresponding individual regular energy. Multiply by the overlap count and take square roots. The bounds for the two sums at that range are
$$
       C(\kappa+N\kappa\sqrt a)\sqrt{E_{\rm r}},\qquad
       C(\kappa^2/a+N\kappa^2/\sqrt a)\sqrt{E_{\rm r}} .
$$
Both are summable over the dyadic ranges from $\kappa^2$ to $2$, with numerical total since $N\kappa$ is bounded and $\kappa(1+|\log\kappa|)$ is bounded. At negative $t$ interchange the light components. This proves (4) on both edges, hence (3).

## Extracting the gain

For $b\ge1$ reflect $F_\pm$ at the two real boundary intervals. The result is holomorphic for $|\operatorname{Re}z|<b$, with imaginary period $2\pi$. On the vertical lines $t=\pm(b-1/4)$ the bound (3) holds throughout the period by reflection. Write its Laurent series in $e^z$. For $F_-$ the coefficients of $e^{kz}$ for $k\ge0$ are bounded by $C e^{-(k+1/2)(b-1/4)}\|H^{1/2}v\|\sqrt{E_{\rm r}}$ by integrating on the right line. For $k<0$ the other line gives the bound with $|k|-1/2$ in place of $k+1/2$. For $F_+$ interchange the lines. In particular the constant coefficient always uses the smaller of the two bounds. Summation at both $0$ and $i\pi$ proves (2) for the two choices of side. If $b<1$ use (4) at zero, since $\max(d/s,s/R)$ is then bounded below by a numerical constant.

For an arbitrary $v$ average its time displacements with a real even smooth probability density supported in $[-d/4,d/4]$, scaled from a fixed function. The averaged vector $v'$ is admissible with the enlarged margins used above and satisfies
$$
            \|v-v'\|^2\le C\delta,\qquad
            \|H^{1/2}v'\|^2\le C\delta/d
$$
by the two spectral multiplier bounds. At $t=0$ the probe sum $G_\pm=\sum_j L_{j,\pm}y_j$ obeys
$$
      \|H^{-1/2}G_\pm\|^2\le C E_{\rm r},\qquad
      \|H^{1/2}G_\pm\|^2\le C s^{-2} E_{\rm r}.
$$
The first is (4). For the second apply the separation argument (5) to $iH y_j$ and use $E^3\le s^{-2}(E+s^4E^5)$. When $s$ is comparable to $R$ use individual estimates and the bounded packing count. Interpolation gives $\|G_\pm\|^2\le C s^{-1}E_{\rm r}$. Apply (2) to $v'$ and use the ordinary norm estimate for the difference. This proves (1).

The margins and the fixed numbers $1/8,2$ can be changed to any fixed compact geometry in a strict wedge, with a constant depending on that geometry. Concretely, require $|t|+|x|\le C_1 s$ in coordinates based at the tangent point and $x_1>|t|+c_2s$ for fixed $c_2>0$, or the reflected condition. The two initial light coordinates then range between $c_2s$ and $2C_1s$. All estimates use just those bounds, the fixed transverse extent and the packing count. A bounded union of probe assignments in this geometry can be used at a site, provided the Hermitian column has the derivative bounds used in $E_{\rm r}$.

In applying such estimates at maximal band normalisation $M$, the resulting squared bound on the pairing with $\sum_j s(H\pm P_j)y_j$ is
$$
       C\frac{\delta}{M}\left(1+\frac{s^2}{Rd}\right)s E_{\rm r}             \tag{7}
$$
for the column $v/\sqrt M$. The tests in (1) lie on the allowed sides. This finite estimate does not place an unrestricted input list in their span with controlled cost.

## The positive Euclidean time value

In fact (1) holds with **each outgoing $y_j$ replaced by $B_j(i\pi/2)y_j$ on the left**, keeping the same $E_{\rm r}$ on the right. This gives a direct estimate at the reflection plane's spatial boundary and **positive Euclidean time**. For the finite-energy part of the proof use the same Laurent sum at $i\pi/2$; its coefficient bound holds throughout the period at real part zero. The relation
$$
 B_j(i\pi/2)i L_{j,\pm}y_j
                    =\mp L_{j,\pm} B_j(i\pi/2)y_j
$$
follows by continuation of the two light components. For example pair the real relation with a vector in the domain of $L_{j,\pm}$ and transfer that generator to the probe of the identity. Both boost orbits have their strip domains. Uniqueness gives the weak equality and self-adjointness gives the asserted domain.

For the error $v-v'$ we need an ordinary norm bound at this height. On both edges, while $e^{|t|}s\le c_1R$, the squared energy norm of $\sum_j B_j(t)iL_{j,\pm}y_j$ is at most $C e^{|t|}s^{-2} E_{\rm r}$ by the separation colouring, the Hermitian derivative columns and the cone. Combine with (4) by interpolation. Beyond that range the triangle inequality and the site count give an ordinary norm bound $C (R/s)s^{-1/2}\sqrt{E_{\rm r}}\le C'e^{|t|}s^{-1/2}\sqrt{E_{\rm r}}$. The estimates hold on the reflected edge too. Apply the strip maximum principle after multiplication by $e^{z^2}$. This proves the required bound at $i\pi/2$. When $b<1$ one still uses the inverse norm from (3) before summing any Laurent series.

Here is an example entirely in terms of the divided Euclidean Wilson data. At the point $p_j$ let $C_j$ be a real spatial mark (or real Hermitian combination) in the two spatial directions transverse to $n_j$, with small assigned radius compared with $s$. Write $c_j$ for its time-zero **blocks** so $T(l)c_j=[\tau_l C_j]$ for $l>0$. Take a real Gevrey test function $g_j$ in $(-s/32,s/32)$ as in [the Wilson block construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1293). Choose the assignment small enough that $y_j=U_{2s n_j}\widehat g_j(H)c_j$ has the margins used above. With the convention $U_{x n_j}=e^{ixP_j}$ the rotated column is
$$
         B_j(i\pi/2)y_j
              =\int g_j(t)e^{-tP_j} T(2s)c_j\,dt.               \tag{7a}
$$
The right side has a positive heat margin by the cone. In particular for $L_{j,\pm}=H\pm P_j$ the two versions of the estimate give
$$
  \left|\sum_j\int g_j(t)
         K_0\big(v,(H\pm P_j)e^{-tP_j}[\tau_{2s} C_j]\big)\,dt\right|^2
               \le C\delta\big(s^{-1}+s/(Rd)\big)E_{\rm r}.      \tag{7b}
$$
Both $H$ and $P_j$ and the exponential in this formula use only the translation transforms of the Schwinger functions. The signs can be combined to keep just $H$.

For (7a) first use a strictly positive initial time $h$. The Euclidean rotation taking $(h,2s)$ to $(2s,-h)$ in time and normal coordinates stays in positive time and fixes the transverse mark relative to its centre. The [quarter-turn proof](../../../FACTORIALITY_4D.md#L1658) gives
$$
          B_j(i\pi/2)U_{2s n_j}T(h)c_j
                           = e^{-ihP_j}T(2s)c_j .
$$
Continue $h$ in $\operatorname{Re}h>0$, $|\operatorname{Im}h|<2s$. The pair of holomorphic vectors stays in the graph of the closed boost exponential by uniqueness after pairing with its graph orthogonal complement. Take $h=\epsilon-it$, integrate against $g_j$, then send $\epsilon\downarrow0$ using the energy-block bounds on the left and the spare heat on the right. This explains the real exponential of $P_j$ in (7a). In applying (1) to these smeared columns use bounded Hermitian graph approximations followed by fixed smooth time averages, and then shrink the averaging width. They converge through $H^{5/2}$ by the smearing and the existing block regularity. The boost strip bound on each Hermitian difference passes the quarter turn to the limit. One can similarly approximate the differentiated columns, or use closedness in the light-component identity. At no point is an unheated individual Wilson character used as a row variable.

## Moving the measured part through the sphere

There is a consequence on an entire positive spectral interval, **including** observations which meet the sphere. Use [the maximal signal normalisation](YM4_Rescaled_Boosts.md#why-1-applies-to-the-ratio-problem), and suppose
$$
     \delta_n/M_n\to0,\qquad
        \frac{\delta_n s_n^2}{M_n R d_n}\longrightarrow0.          \tag{8}
$$
These imply $s_n\to0$, since $M_n/\delta_n\le s_n/d_n$. Set $H_n=s_n H$, $v_n=(a_n1-\omega(a_n)1)/\sqrt{M_n}$. Take arrays of arbitrary Hermitian probes supported in cones of radius $C s_n$ about points $p_{n,j}=R n_j$ of the sphere, with bounded multiplicity in every ball of radius $s_n$ and $\sum_j\|y_{n,j}\|^2\le C$. No bound is imposed on the probe kernel norms. Then for each smooth $\varphi$ of compact support in $(0,\infty)$,
$$
        \left\langle v_n,\varphi(H_n)\sum_j y_{n,j}\right\rangle
                                  \longrightarrow0 .             \tag{9}
$$
The same holds in the presence of any fixed $O(s_n)$ offsets by enlarging the cone radius. In contrast with the initial-drop normalisation of the rescaled pairing, the energy interval in (3) of the maximal signal argument carries squared norm bounded **below** on this scale.

Here is the continuation argument. Average the columns in chart time with a fixed real even smooth compactly supported function whose Fourier transform is bounded away from zero on the desired interval. Denote the new columns by $\xi_j$ and omit $n$ in the indices. Put $P_{n,j}=s_n n_j\cdot\mathbf P$ and
$$
     G_n(t,x)=\left\langle v_n,\ iH_n e^{itH_n}
                           \sum_j e^{ixP_{n,j}}\xi_j\right\rangle .
$$
For $t,x$ in a fixed small open rectangle with $x$ sufficiently large and positive these are the outer placements of (7), with $s_n E_{\rm r}$ bounded. Split into a fixed number of separated colours if needed. Hence $G_n$ tends to zero there by (8).

For completeness we show the bounds needed to move back to $x=0$. For real $x$ in a compact set write $\xi_j(x)=e^{ixP_{n,j}}\xi_j$. For $q=1/2,5/2$ and each integer $k\ge0$,
$$
     \left\|\sum_j (P_{n,j}/H_n)^k H_n^q\xi_j(x)\right\|^2\le C' .      \tag{10}
$$
Use the tensor of direction cosines $n_j^{\otimes k}$. The left vector is the contraction of the corresponding tensor sum with $(\mathbf P/H)^{\otimes k}$, of norm at most one. In the tensor sum real energy orthogonality removes all but boundedly many neighbours of each site. Indeed the coefficients are real and the tensor inner products have modulus at most one. Apply this to $\xi_j(x)$ or $H_n^2\xi_j(x)$, and use their time smoothing. This proves the uniformity in $k$. The same argument applies with higher half-integer $q$ differing from $1/2$ by an even integer.

On the dyadic band $l\le H_n\le2l$ the absolute contribution to $G_n$ on the real variables is bounded by $C\min(\sqrt l,l^{-3/2})$ using (10) and the uniform bound (1) of the maximal signal argument. For complex time with imaginary part $a>0$ there is the extra factor $e^{-al}$. To change the imaginary part of $x$ by $u$, expand the exponential in $u$, using (10) at each order and paying at most $e^{2l|u|}$ on the band. Thus we have locally uniform analytic bounds for $2|\operatorname{Im}x|<\operatorname{Im}t$. There is uniform continuity down to real $t,x$ with real $x$, by the summable tails and the corresponding first-derivative estimates on any finite set of bands. The real bounds for $x$ in a fixed compact set are uniform over **all** real $t$.

Take subsequential limits in the tube and on the real boundary. At each real $x$ of the open rectangle, continuation through the zero interval in $t$ and uniqueness give zero in the upper half-plane. At positive imaginary time continue in $x$ to every real $x$. Taking the boundary again gives zero at $x=0$ for all $t$. Every subsequential limit agrees. Integrating there against the inverse Fourier transform of $\varphi(E)/(iE\widehat g(E))$, where $g$ is the chosen time averaging function, proves (9) by dominated convergence. The quotient is extended by zero off the compact band. This argument gives vanishing in (9) and does not claim that continuation preserves the numerical rate in (7).
