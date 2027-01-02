# Spherical averages of real Wilson correlations

The comparison (S) below is open for the full Wilson optimum. We prove the spatial estimate (2), the implication for (AL), an equivalent signed sum on one geometric grid, the failure for a two-column restriction in the Wilson vacuum and the two comparison cases.

The [moving-ball estimate](../07-Grids-and-energy/YM4_Moving_Balls.md#statement) gives the rate in (S) for the contribution of joint observations within each cylindrical region on the entire sphere. It also allows [the deeper interior in a joint observation](../07-Grids-and-energy/YM4_Moving_Balls.md#allowing-the-entire-deeper-interior-in-a-joint-observation). [Equation (11) there](../07-Grids-and-energy/YM4_Moving_Balls.md#the-omitted-projection-genuinely-varies-with-the-radius) shows that the omitted projection can vary by a fixed amount even as the widths decrease to zero. For estimates keeping all competitors and restricting the inputs, see [the mixed estimate](YM4_Radial_Propagation.md#a-direct-comparison-for-the-full-optimum-on-spatially-localised-inputs) and [the overlapping projections](YM4_Radial_Propagation.md#overlapping-translated-projections).

## One inclusion and one Euclidean difference

Fix a selected ergodic functional. Use the [divided expectations](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129), then [the limits in cutoff, period, selector separation and selector index](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625) on each fixed list. Write $K_t(F,G)=\mathcal W(\Theta F\cup\tau_tG)$ and use the underlying real Hilbert space with scalar product $(F,G)=\operatorname{Re}K_0(F,G)$. The shifts are $T_t=\tau_t=e^{-tH}$. Write $U_x$ for spatial translations.

For a bounded Hermitian kernel $b$ take the column
$$
 g_b=\lim_{\epsilon\downarrow0}
           \big((1-T_\epsilon)/\epsilon\big)^{1/2}b1
     =H^{1/2}b1
$$
when the limit exists. This means precisely that $(K_0(b1,b1)-K_\epsilon(b1,b1))/\epsilon$ stays bounded, by the spectral theorem. Use all such $b$ with the **outer** inclusion of [the Gram prescription](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) in a ball strictly inside $B_r(x)$. In that notation the inclusion at $(r',x)$ is $b\in\mathcal D_{r'}(x)^\circ$ with $r'<r$. Let $P_r(x)$ be the real projection onto the closed real span of these columns. Define
$$
 u_F(r,x)=\|P_r(x)F\|^2
   =\sup_{g_b\ne0}\frac{(\operatorname{Re}K_0(F,g_b))^2}{K_0(g_b,g_b)} .
$$
The permitted kernels are closed under finite real sums. Computations with completed columns use reflection norm limits at fixed positive $\epsilon$ before removing $\epsilon$. The supremum is taken in the selected completion. No sharp loop on a row or optimisation at a finite cutoff is involved.

Write $u_F(r)=u_F(r,0)$, $I=(R/2,3R/2)$, and use normalised area $d\sigma$ on $S^2$. The two averages are
$$
 S_hu_F(r)=\int_{S^2}u_F(r,hn)\,d\sigma(n),\qquad
 A_hu_F(r)=\frac1{2h}\int_{-h}^h u_F(r+t)\,dt .
$$
All these functions are measurable by monotonicity in $r$ and strong continuity of spatial translations. The proposed inequality, for every positive-time list combination $F$ and $0<h<R/8$, is
$$
 \boxed{\displaystyle
 \int_I [S_hu_F(r)-A_hu_F(r)]_+\,dr
       \le C_R h\|F\|\,\|(1-T_h)F\| .}                         \tag{S}
$$
The last norm squared is $K_0(F,F)-2K_h(F,F)+K_{2h}(F,F)$. Both sides are continuous in $F$. The positive part is taken after the angular average and after the entire optimisation. The dependence on $h$ is the same for all lists.

## A signed spherical comparison equivalent to (AL)

For [the original (AL)](YM4_Boundary_Correlation.md#L13) the optimisation can be removed entirely. Fix $0<d<R/10$, take one Hermitian $a$ satisfying [both inclusions (3)](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) at $(R,d)$, and put $v=a1-\omega(a)1$. Write
$$
   D(t)=K_t(v,v)-K_{t+d}(v,v),\qquad \delta=D(0).
$$

### Two fixed proportions at each scale

Choose one spatial unit vector $n$ at each scale. It suffices to prove
$$
 \boxed{\displaystyle
   \operatorname{Re}\big[K_\ell(v,U_{\ell n}v)-K_{2\ell}(v,U_{\ell n}v)\big]
                  \le C_R\,\delta,\qquad
    \ell=2^{-j}R\ge8d,\quad j\ge0 .}                            \tag{S_0}
$$
The left side uses $d$ only through the choice of observation and the range of scales. It has no small time difference at a large separation. No absolute value is needed. The direction may depend on the observation and the scale. A bound on the spherical mean also suffices.

To prove equivalence let $B(\ell)=K_\ell(v,v)-K_{2\ell}(v,v)$ and denote the left side by $B_n(\ell)$. Necessity follows from $B_n(\ell)\le B(\ell)\le(\ell/d)D(\ell)$ for $\ell\ge d$, by the spectral theorem. For sufficiency write $d\mu(E,p)$ for the joint energy and spatial momentum measure of $v$. At $x=\ell E$ the forward spectrum gives
$$
 \begin{split}
 0\le B(\ell)-B_n(\ell)
   &=\int e^{-x}(1-e^{-x})(1-\cos(\ell p\cdot n))\,d\mu\\
   &\le \int \tfrac45 x e^{-x}(1-e^{-x})\,d\mu
     \le q B(\ell/2),\qquad q=\frac{12}{5\mathrm e}<1 .
 \end{split}
$$
Indeed $1-\cos u\le(4/5)|u|$. Up to $|u|=1$ use $u^2/2$, and thereafter use $\min(2,|u|-1/2)$ by the Lipschitz bound from $1$. Dividing the last two multipliers to compare gives $\tfrac45 x(e^{-x/2}+e^{-x})\le q$. The same bound holds for any displacement of length at most $\ell$. Below $8d$, $B(\ell)\le 8\delta$ by $1-e^{-\ell E}\le\max(1,\ell/d)(1-e^{-dE})$. Iterating therefore gives $B(\ell)\le (8+C_R/(1-q))\delta$ for every dyadic $\ell\le R$.

For any $d\le s\le R$ choose a dyadic $\ell$ with $s/4<\ell\le s/2$. Then
$$
       D(s)\le d\int E e^{-sE}\,d\mu
          \le (d/\ell) B(\ell)\le (4d/s)B(\ell),
$$
since $e^{-\ell E}(1-e^{-\ell E})\ge\ell E e^{-2\ell E}$. This recovers the entire factor $d/s$. For the spherical mean at displacement $\ell n$, $1-\operatorname{sinc}x\le x^2/6$ improves the contraction factor to $16/(3\exp(2))$.

The [frequency identity](YM4_Frequency_Pairing.md#the-frequency-on-the-actual-wilson-sequence) gives a smaller equivalent initial quantity $q_d(v)$ directly on the selected Wilson sequence. For the actual two heat times the [mixed pairing (13)–(17)](../07-Grids-and-energy/YM4_Meeting_Regions.md#including-a-joint-action-across-the-boundary-of-the-intersection) controls the contribution of a joint observation on the entire intersection together with two opposite caps. It retains the contribution of operations coupling the uncovered band to the rest.

### Keeping a signed spherical integral

There is a version retaining the short time difference and allowing cancellation across both angles and lengths. Define
$$
 M(t)=\int_{S^2}\operatorname{Re}
     \big[K_t(v,U_{tn}v)-K_{t+d}(v,U_{tn}v)\big]\,d\sigma(n).
$$
The displacement $tn$ is the same in both terms. The following **signed** estimate suffices and is implied by (AL), up to numerical constants.
$$
 \boxed{\displaystyle
       \int_{s/2}^s t\, M(t)\,dt\le C_R\,d s\,D(0),
       \qquad s=2^{-j}R,\quad j\ge0,\quad s\ge8d .}             \tag{S_{\rm AL}}
$$
Only the prescribed ball occurs in the two inclusions. Both copies are of the same observation. The time and spatial displacements in the integral are at least $4d$. This asserts no disjointness of the translated spherical regions.

Indeed let $d\nu=(1-e^{-dE})\,d\mu_v(E,p)$ in the joint time and spatial spectral measure. Then
$$
 D(t)=\int e^{-tE}\,d\nu,\qquad
 M(t)=\int e^{-tE}\operatorname{sinc}(t|p|)\,d\nu .
$$
For $x\ge0$, $1-\operatorname{sinc}x=\int_0^1(1-\cos(ux))\,du\le x/2$. Since $|p|\le E$, for $t>0$
$$
        D(t)+\tfrac t2 D'(t)\le M(t)\le D(t),
        \qquad (t^2D(t))'\le 2tM(t).
$$
The derivative is taken at positive time, where $Ee^{-tE}$ is bounded. The upper estimate proves necessity immediately. Conversely, writing $B(s)=sD(s)$, integration over $[s/2,s]$ gives
$$
             B(s)\le \tfrac12 B(s/2)+2C_R d D(0).
$$
Below $8d$, $B(s)\le8dD(0)$. Iteration gives $B(s)\le (8+4C_R)dD(0)$ at all dyadic scales. For any $d\le t\le R$ choose the next dyadic scale $s\le t<2s$ and use $tD(t)\le 2sD(s)$. This proves (AL) for Hermitian kernels. The adjoint-symmetrised version follows by adding the inequalities for the two Hermitian parts.

All formulas use the selected completion after the divided Wilson limits. For fixed $d,s$ the correlations of approximating lists converge uniformly in these displacements by contractivity, so there is no interchange with an optimisation at the cutoff.

This proves the equivalence and leaves the signed estimate itself open. The remainder of this note concerns the stronger assertion (S).

## What follows from translation covariance

Let $P_r=P_r(0)$. If $|x|\le h$ and $|t|\le h$, both $P_r(x)$ and $P_{r+t}$ lie between $P_{r-h}$ and $P_{r+h}$. Any difference $B_r$ of two such projections has norm at most one and is supported on $J_r=P_{r+h}-P_{r-h}$. Thus
$$
 \int_I |(Y,B_r Z)|\,dr\le 2h\|Y\|\|Z\| .                    \tag{1}
$$
Indeed $\int_I\|J_rY\|^2\,dr\le2h\|Y\|^2$ by integration of the increasing function $u_Y$. This also proves (1) for averages of the differences.

For $B_r=P_r(x)-P_r$, the opposite displacement gives $-U_{-x}B_rU_x$. Subtract the quadratic forms on $F$ and $U_xF$ and apply (1). Since $|e^{ip\cdot x}-1|\le C(1-e^{-hE})$ on the forward cone, averaging the two signs gives
$$
 \int_I |S_hu_F(r)-u_F(r)|\,dr
      \le C h\|F\|\,\|(1-T_h)F\| .                            \tag{2}
$$
Consequently (S) is equivalent, up to constants, to the same estimate with $u_F$ in place of $S_hu_F$. For the latter difference (1) bounds the change from $F$ to $G$ in integrated absolute value by $2h(\|F\|+\|G\|)\|F-G\|$. In particular one may replace $F$ by $T_hF$ at this cost.

## Recovering the prescribed radius

Put $\mu_F=du_F$, a positive measure of mass at most $\|F\|^2$. A jump at an endpoint is immaterial for the following integral identity. For $a<b$ in $I$,
$$
 \int_a^b (u_F-A_hu_F)(r)\,dr
     =(k_h*\mu_F)(a)-(k_h*\mu_F)(b),\qquad
 k_h(t)=\frac{(h-|t|)_+^2}{4h}.                              \tag{3}
$$
It suffices to integrate one step function and then use Fubini. Here $\int k_h=h^2/6$ and $k_h\ge h/16$ on $[-h/2,h/2]$.

Apply (S) and (2) to $Y=T_{s/2}F$, $0<s\le R$. The spectral theorem gives $\|(1-T_h)Y\|\le C(h/s)\|F\|$. In (3) take $a=R$ and average $b$ over $(R,R+s/4)$. The mean of the second convolution is at most $2h^2\|F\|^2/(3s)$. Therefore
$$
 \mu_{T_{s/2}F}([R-h/2,R+h/2])\le C_R(h/s)\|F\|^2.           \tag{4}
$$
There is no choice of a good inner radius.

Let $a$ now be a Hermitian kernel satisfying [both inclusions (3)](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) at $(R,d)$ and $v=a1-\omega(a)1$. Choose a real even smooth probability density $k$ supported in $(-1/32,1/32)$. For $0<b\le d$ put $z_b=H^{1/2}\widehat k(bH)v$. The averaged kernel belongs strictly inside the outer ball of radius $R+2d$, so $P_{R+2d}z_b=z_b$. For an interior kernel $c$ at radius $R-2d$, the pairing of $\widehat k(bH)v$ with $e^{itH}c1$ is real for small $|t|$ by the inner inclusion. Differentiating its imaginary part at zero gives $(z_b,g_c)=0$. The derivative is justified by the two finite half-energy norms. Thus $P_{R-2d}z_b=0$.

Use (4) with $h=4d$ and real Hilbert space duality to obtain
$$
 \|T_{s/2}z_b\|^2\le C_R(d/s)\|z_b\|^2,\qquad d\le s\le R .
$$
Closed endpoints in (4) cover either convention for the increasing projections. If $4d\ge R/8$ use contractivity and $s\le R$. Integration over $0<b\le d$ uses only nonnegative measures, with weight
$$
 \int_0^d E|\widehat k(bE)|^2\,db
       =\int_0^{dE}|\widehat k(t)|^2\,dt\asymp 1-e^{-dE}.
$$
This proves [the full (AL)](YM4_Boundary_Correlation.md#L13) conditional on (S). The adjoint-symmetrised version follows by taking the two Hermitian parts.

## How much regularity is being asked for

For $F\in\operatorname{Dom}H$, (S) and (2) imply, for $0\le\phi\le1$ smooth and compactly supported in $I$,
$$
             -\langle u_F'',\phi\rangle
                \le C_R\|F\|\|HF\| .                           \tag{5}
$$
Move $A_h$ onto $\phi$ and use $(A_h\phi-\phi)/h^2\to\phi''/6$. This bounds the negative variation of the distributional derivative of $\mu_F$. In particular $u_F''$ is a signed measure locally, by bounding arbitrary smooth functions on a compact subinterval using a nonnegative cutoff. The measure $\mu_F$ has a locally bounded-variation density, by taking a primitive of $u_F''$.

Conversely (5) on $(R/3,2R)$ gives (S). Indeed $A_hu_G-u_G=k_h*u_G''$ on $I$, so the integrated positive part of $u_G-A_hu_G$ is bounded by $C_R h^2\|G\|\|HG\|$. Use $G=T_hF$, $h\|HT_hF\|\le\|(1-T_h)F\|$, (1) and (2). This identifies an extra assertion in (S). A bounded density alone need not have bounded variation, for instance the indicator of alternating intervals with endpoints accumulating at $R$.

## Where an excess can come from in the full Wilson optimum

Here is an exact expression in terms of four optimisations at a time. All the optimisations use the original real Wilson Gram space. The grid is geometric and is introduced **after** the Wilson limits.

Partition a box containing $B_{3R}$ into closed cubes with disjoint interiors of diameter at most $\eta<R/16$, with centres $p_i$. For a subset $J$ use the closed real span of all the $g_b$ available in balls compactly contained in the interior of the union of these cubes. Denote the squared projection of $F$ by $f(J)$, with $f(\varnothing)=0$. Write
$$
 J(t,x)=\{i:|p_i-x|<t\},\qquad q(t,x)=f(J(t,x)).
$$
In the range $t\in I+[-h,h]$, $|x|\le h$, the ball inclusions give
$$
           u_F(t-2\eta,x)\le q(t,x)\le u_F(t+2\eta,x).
$$
All the bounding spaces are contained in $\operatorname{ran}P_{2R}$. Thus the $L^1(dt)$ error is at most $4\eta\|P_{2R}F\|^2$ uniformly in $x$ by monotonicity. In particular
$$
 \|(S_hq-A_hq)-(S_hu_F-A_hu_F)\|_{L^1(I)}
             \le 8\eta\|P_{2R}F\|^2 .                           \tag{6}
$$
This approximation takes all available observations at each stage.

Let $\Pi_{ij}$ be the perpendicular bisector plane of $p_i,p_j$. On this plane put $\rho=|x-p_i|=|x-p_j|$, $J=J(\rho,x)$ and write $Ji=J\cup\{i\}$. Define the excess of the separate gains over the joint gain by
$$
           L_{ij}(x)=f(Ji)+f(Jj)-f(J)-f(Jij).
$$
Sets of triple ties have area zero in each such plane. With $dA$ plane area set
$$
 B_{\eta,h}(r)=\frac{1}{8\pi h}\sum_{i<j}
  \int_{\Pi_{ij}}
   \mathbf1_{\{|x|+|r-\rho|<h\}}
   \frac{|p_i-p_j|}{|x|\rho}\,L_{ij}(x)\,dA(x).
$$
Then, in $L^1(I)$,
$$
 \begin{split}
 S_hq(r)-A_hq(r)&=B_{\eta,h}(r)-C_{\eta,h}(r),\\
 C_{\eta,h}(r)&=\frac{1}{8\pi h}
   \int_{\{|x|+|r-t|<h\}}\frac{2}{|x|t}\,d_t q(t,x)\,d^3x
   \ \ge0 .                                                     \tag{7}
 \end{split}
$$
The second term satisfies
$$
    \int_I C_{\eta,h}(r)\,dr
           \le C\frac{h^2}{R}\|P_{2R}F\|^2
           \le C h\|F\|\|(1-T_h)F\| .                          \tag{8}
$$
For the first bound integrate in $r$ first, use $t\ge3R/8$, and observe that all the spaces entering the integral are contained in $\operatorname{ran}P_{2R}$. For the second, the spatial autocorrelation proof of the first bound in (10) below applies in the Wilson vacuum and uses only locality and the forward cone. Hence
$$
 \|P_{2R}F\|\le \|(1-T_h)F\|+CR\|HT_hF\|
                  \le C(R/h)\|(1-T_h)F\|.
$$
Use $\|P_{2R}F\|\le\|F\|$ on the other factor. This same bound absorbs (6) at $\eta=h^2/R$. It follows from (6)–(8) and the Lipschitz property of the positive part that (S) is equivalent up to constants to
$$
   \boxed{\displaystyle\int_I [B_{\eta,h}(r)]_+\,dr
       \le C_R h\|F\|\|(1-T_h)F\|,\qquad \eta=h^2/R .}          \tag{9}
$$
One grid per $h$ suffices. Its mesh is unrelated to the Wilson lattice spacing. The order of summation and positive part in (9) matters. The statement allows cancellations between all pairs, with distinct spatial locations and common sets $J$. There is no uniform assertion about individual conditional correlations.

**Proof of (7).** Expand the finite set function as $f(J)=\sum_{A\subseteq J}m_A$ by subset inversion. The coefficients may have either sign. The term of $q$ for $A\ne\varnothing$ is $m_A\mathbf1_{\{\rho_A(x)<t\}}$ where $\rho_A(x)=\max_{i\in A}|x-p_i|$. In the distribution $(\partial_t^2-\Delta_x)\mathbf1_{\{\rho_A<t\}}$ the derivatives of the delta function cancel since $|\nabla\rho_A|=1$ almost everywhere. Equivalently integrate by parts on each region of a single farthest point. The result is $\delta_{t=\rho_A}\Delta_x\rho_A$. Inside each region the Laplacian is $2/\rho_A$. At a tie for the maximum it has surface density $\|\nabla |x-p_i|-\nabla |x-p_j|\|=|p_i-p_j|/\rho$ from the jump of the normal derivative. Summing the coefficients for a given tie gives
$$
     \sum_{\{i,j\}\subseteq A\subseteq Jij}m_A=-L_{ij}(x).
$$
The interior terms give $(2/t)d_t q(t,x)\,d^3x$.

For a smooth function $q$ put $W(l,t)=l\int q(t,ln)\,d\sigma(n)$. The radial Laplacian identity gives
$$
   (\partial_l^2-\partial_t^2)W=-l S_l(\partial_t^2-\Delta_x)q,
   \qquad W(0,t)=0,\quad \partial_l W(0,t)=q(t,0).
$$
Integrating the one-dimensional wave equation on the triangle with vertex $(h,r)$ gives $A_hq(r)-S_hq(r)$ as the integral of $(\partial_t^2-\Delta_x)q$ against $\mathbf1_{\{|x|+|t-r|<h\}}/(8\pi h |x|)$. This proves the formula also for the finite set function by smoothing in $(t,x)$ and pairing in $r$ against a smooth compactly supported function. On the left, for every $x$ only finitely many $t$ are discontinuities. On the right the paired kernel is continuous off $x=0$. Near zero its bound $C/|x|$ has integral $O(\delta)$ on a plane in $|x|<\delta$ uniformly under small translations of the plane, and $O(\delta^2)$ against volume. There are only finitely many planes at fixed mesh, and the interior measure has bounded mass in $t$ uniformly in $x$ here. These bounds justify removal of the smoothing before the grid limit. No separate limit of the subset coefficients is used.

## Two Wilson columns can defeat the restricted comparison

Even allowing every vector in the intersection of a fixed two-dimensional real span with $\operatorname{ran}P_r(x)$ gives a false version of (S). Here the columns can have genuine, distinct localisation thresholds.

Choose a real energy unit column $z$ of a bounded Hermitian kernel in $B_{R/20}(0)$. Such columns exist by [nontriviality in each selected vacuum](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625), separation, centring and smooth time averaging with a strict margin. Fix a unit direction $e$. Along each segment towards $p_\pm=\pm Re$ choose a sequence of small closed balls tending to $p_\pm$, inside the convex hull of $B_{R/20}(0)$ and $p_\pm$. Choose them pairwise separated, also from the central ball. In each small ball choose a real energy unit column $z_{\pm,j}$ by the same argument. All the columns, including $z$, are mutually orthogonal in the real scalar product by differentiation of the real pairing at spacelike separation.

Let $w_\pm$ be normalised positive sums of the corresponding $z_{\pm,j}$ with every coefficient nonzero. The coefficients may be chosen summable even after multiplication by the respective kernel norms. The sum defines a bounded Hermitian kernel with the stated energy column by closedness of $H^{1/2}$. Use the span of $z+\epsilon w_+$ and $z+\epsilon w_-$ for a fixed small $\epsilon>0$.

Near $(R,0)$, a generator belongs to $\operatorname{ran}P_r(x)$ if $|p_\pm-x|<r$, by convexity and approximation by partial sums. If $|p_\pm-x|>r$, a late ball is disjoint from $B_r(x)$ with strict margin. Pairing with its column shows that every vector in the intersection has zero coefficient of that generator. At the origin the restricted optimum thus vanishes below $R$.

Take a fixed unit list combination $F$ sufficiently close to $z$ so that each normalised generator has squared real correlation above $9/10$ with $F$. For $R<r<R+h/4$ the restricted radial average is at most $5/8$. At centre $hn$ at least one generator is available whenever $|n\cdot e|>h/(2R)$. The restricted spherical average is at least $(9/10)(1-h/(2R))$. This costs at least a constant times $h$ in (S), whereas the right side is $o(h)$ by strong continuity. For the full optimum the common column $z$ itself is available throughout this range. Optimising on arbitrary finite subfamilies before taking a uniform bound would lose that information.

## A sign for the Wilson grid projections

For the [commuting increment projections (11)](../07-Grids-and-energy/YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted) on one common grid, let the available cells be those contained in $B_r(x)$. The squared projection of any fixed vector onto the corresponding space is a positive sum of indicators that all cells in a required set are available. This follows from the joint orthogonal splitting by minimal sets. The empty set contributes a constant.

For a nonempty set choose a farthest point $p$ of the closed cells from zero, with $|p|=\rho$. Availability after moving the centre to $hn$ entails $r\ge |p-hn|\ge\rho-h n\cdot p/\rho$. In three dimensions $h n\cdot p/\rho$ is uniform on $[-h,h]$. Thus the spherical average is at most the radial average for each required set. The excess in (S) is zero. The argument uses one fixed grid and all joint components, with no cost in coefficients. Its projections act on the increment space. [The time displacement obstruction](../07-Grids-and-energy/YM4_Grid_Energy.md#why-the-weighted-representation-cannot-include-every-admissible-column) precludes identifying all the physical columns with those supported increments.

## The full comparison under geometric dilations

Under the [conformal vacuum hypotheses on the two time cones](../../../AL_Low_Energy.md#full-al-in-conformal-vacuum-nets), (S) holds on the entire one-sided family, with a numerical constant. The proof needs a bound on the local part of a dilation difference for an arbitrary source. It does not require a dilation derivative of the source.

Let $V(t)$ implement dilation by $e^t$, so $V(t)HV(-t)=e^tH$ and $P_{e^t r}=V(t)P_rV(-t)$. Put $P=P_{2R}$. We first prove, for $G\in\operatorname{Dom}H$ and $|t|\le1/4$,
$$
 \|PG\|\le C R\|HG\|,\qquad
 \|P(V(t)-1)G\|\le C|t|(\|G\|+R\|HG\|).                        \tag{10}
$$
For $z\in\operatorname{ran}P$ the real spatial autocorrelation vanishes for $|x|>4R$ by the same differentiated locality argument as above. Its Fourier transform is the spatial momentum measure symmetrised in sign. The density is bounded by $CR^3\|z\|^2$, so the energy mass below $\lambda$ is at most $C(R\lambda)^3\|z\|^2$ by the forward cone. Integration against $E^{-2}$ gives $\|H^{-1}z\|\le CR\|z\|$. This proves the first assertion by real duality.

For the second it suffices to prove
$$
      \|(1+RH)^{-1}(V(t)-1)z\|\le C|t|\|z\| .                   \tag{11}
$$
Take first $z=H^{1/2}q$, $q=b1$ with $b$ Hermitian in the specified ball. For $a=\pm 4R$ put $V_a(t)=e^{ia(1-e^t)H}V(t)$. For the two tips $V_a(\zeta)q$ has the [opposite Tomita strips of width $\pi$](../../../AL_Low_Energy.md#the-variation-of-a-heated-vector-under-a-small-dilation), with other edge $V_a(t)J_a q$ and $J_a H J_a=H$.

Take the energy projections $Q_0$ on $[0,1/R)$ and $Q_j$ on $[2^{j-1}/R,2^j/R)$ for $j\ge1$. Use $\widetilde Q_j$ for the interval enlarged by all factors between $e^{-1}$ and $e$. The enlarged intervals have bounded overlap. On the corresponding strip the continuation
$$
           e^{\zeta/2} Q_j H^{1/2} V_a(\zeta)q
$$
of $Q_jV_a(t)z$ has norm at most $\|z\|$. On the edges this follows from the covariance of $H$ and the identity for $J_a$. For the interior apply the maximum principle with a factor $e^{-\delta\zeta^2}$, then send $\delta$ to zero. The energy projection makes the operator on the continued $q$ bounded.

On the real diameter $|t|\le1$ its norm is at most $b_j=\|\widetilde Q_jz\|$. In the half-disc $|\zeta|\le1/2$ it is bounded by $b_j+C|\zeta|\|z\|$. Indeed the harmonic measure of the unit semicircle there is at most $C|\zeta|$, by mapping the half-disc into a quadrant with $(1+\zeta)/(1-\zeta)$ and using the argument. Apply the scalar bound against unit vectors.

Multiply on the projected space by $e^{-ia(1-e^\zeta)H}$. Its norm is uniformly bounded on $|\zeta|\le c\,2^{-j}$. The two halves agree on the real diameter, giving a holomorphic extension of $Q_jV(t)z$ on this disc. Cauchy's estimate gives
$$
       \|Q_j(V(t)-1)z\|
          \le C|t|2^j\big(b_j+2^{-j}\|z\|\big)
$$
for $|t|\le c\,2^{-j}/2$. For larger $|t|\le1/4$ use the bound $2b_j$. Square after weighting by $2^{-j}$ and sum by bounded overlap. This gives (11), first on the generating columns and then by continuity. Taking real adjoints proves (10).

Now set $u=u_G$. For $0\le t\le1/4$ the projection $D_r=P_{e^t r}-P_r$ is supported in $P$ for $r\in I$, and
$$
       \int_I\|D_r Y\|^2\,dr\le C R t\|PY\|^2 .
$$
This follows by integrating over the possible $r$ for each radius in $du_Y$. Subtract the quadratic forms of $D_r$ on $G$ and $V(t)G$. The translated form is the increment from $e^{-t}r$ to $r$. Each projected vector is bounded by $\|P_{2R}G\|$ on the corresponding two radius intervals. Cauchy–Schwarz followed by (10) yields
$$
 \begin{split}
 \int_I |u(e^t r)+u(e^{-t}r)-2u(r)|\,dr
   &\le C R t\|PG\|\|P(V(t)-1)G\|\\
   &\le C R^2 t^2\|G\|\|HG\| .                                 \tag{12}
 \end{split}
$$
In the last line use both $\|PG\|\le\|G\|$ and the first inequality of (10).

For $0\le l\le 2h/R$ put $t=\log(1+l)$. Replacing $(1+l)^{-1}r$ by $(1-l)r$ in (12) costs at most $C R l^2\|PG\|^2$ in the integral by monotonicity, again bounded by $C R^2l^2\|G\|\|HG\|$. In the symmetric radial average change the positive displacement from $v$ to $l=v/r$. After taking absolute values enlarge the range to $0\le l\le2h/R$ and bound the Jacobian by $3R/2$. This proves
$$
          \int_I |A_hu_G-u_G|\,dr
               \le C h^2\|G\|\|HG\|.
$$
Finally take $G=T_hF$ and apply (1) and (2). This proves (S) with the stated Euclidean difference. No geometric dilation action has been inferred for the selected Yang–Mills correlations.

## An attempt to break (S) by oscillating in radius

This argument uses the **full** family $P_r$. The oscillations are applied to the input column, leaving every competitor in the optimum. It gives a necessary condition for (S) and explicit violating inputs if that condition fails.

### The response to time displacement

On the underlying real Hilbert space put $a=R/4$, $b=2R$ and
$$
 D=b\,1-\int_a^b P_r\,dr .
$$
This is the radius variable clamped to $[a,b]$. By the spectral theorem for a nested family, on $(a,b)$ its scalar measure on $\xi$ is $du_\xi$. In particular $\|\xi\|^2=\mu_\xi(I)$ for $\xi$ supported in a compact subinterval of $I$ in this spectral variable. Write $A_0=iH$ and $A_j$ for the three infinitesimal spatial translations, as real skew-adjoint generators. The expression $iH$ here uses the original complex structure.

For any of the four one-parameter groups $U(t)$, covariance and containment give
$$
 P_{r-|t|}\le U(t)P_rU(-t)\le P_{r+|t|}.
$$
Integrating and using the two end intervals gives $\|U(t)DU(-t)-D\|\le |t|$. Thus $D$ preserves each generator domain and
$$
                  V_\alpha=[A_\alpha,D]
$$
extends to a real self-adjoint contraction. Indeed the weak commutator on the generator domain is bounded by differentiating the matrix elements, and the definition of the adjoint then gives domain preservation. Each $V_\alpha$ commutes with $D$. To see this, $U(t)$ has zero blocks between radius intervals separated by more than $|t|$, by the inclusions above. The weak difference quotient of $U(t)DU(-t)$ therefore has zero blocks at every fixed positive separation for small enough $t$. Its weak limit has this property on the entire space by uniform boundedness. Approximation by separated spectral intervals gives commutation, including at an atom. Consequently
$$
             [A_\alpha,f(D)]=f'(D)V_\alpha                     \tag{13}
$$
for continuously differentiable $f$ by polynomial approximation with the derivative.

### Exact cost of the oscillating input

Use the complexification of the **real** Hilbert space, writing $\mathrm i_c$ for its imaginary unit and $B_\alpha=-\mathrm i_c A_\alpha$. Here $|B_0|$ is the extension of $H$. On the two conjugate summands the joint translation spectrum lies in the forward and backward cones. Put $V=V_0$. For real $\xi$, $\theta\in[0,2\pi]$ and $\kappa>0$ use
$$
       F_{\theta,h}=\cos(\kappa D/h+\theta/2)\xi .
$$
The exact Euclidean cost is
$$
 \lim_{h\downarrow0}\int_0^{2\pi}
       \|(1-T_h)F_{\theta,h}\|^2\,\frac{d\theta}{2\pi}
       =\tfrac12\|(1-e^{-\kappa |V|})\xi\|^2 .                  \tag{14}
$$
In fact (13) gives
$$
 e^{-\mathrm i_c\kappa D/h}\,h B_\alpha\,e^{\mathrm i_c\kappa D/h}
                  = hB_\alpha+\kappa V_\alpha .
$$
The right side tends in strong resolvent sense to $\kappa V_\alpha$. For example, apply the resolvent identity to inputs $(\kappa V_\alpha-\mathrm i_c)y$ with $y$ in the generator domain, then use density and the uniform resolvent bound. The multiplier $e^{-|x|}$ is continuous and vanishes at infinity, so its bounded functional calculus converges strongly. Use the two signs of $\kappa$ and average out the cross terms of the cosine. This proves (14) without an energy assumption on $\xi$.

### Size of the radial excess

Fix $\kappa=\pi/2$ and let the radius spectrum of $\xi$ be supported in a compact subinterval of $I$. If $h$ is smaller than the distance to the endpoints, then
$$
 \int_0^{2\pi}\!\int_I
    [u_{F_{\theta,h}}(r)-A_hu_{F_{\theta,h}}(r)]_+
                         \,dr\,\frac{d\theta}{2\pi}
        \ \ge\ \frac{h}{8\pi}\|\xi\|^2 .                       \tag{15}
$$
Indeed put $\lambda=\pi/h$ and $p_\theta(r)=(1+\sin(\lambda r+\theta))/2$. Bound the positive part below by the signed difference multiplied by $p_\theta$. The difference is supported strictly inside $I$. By (3) its integral against $p_\theta$ equals
$$
 \int (k_h*p_\theta')(r)\,
                  \frac{1+\cos(\lambda r+\theta)}{2}\,d\mu_\xi(r).
$$
Since $\widehat k_h(\lambda)=(1-\sin(h\lambda)/(h\lambda))/\lambda^2$, the first factor is $\cos(\lambda r+\theta)/(2\lambda)$. Averaging proves (15) even for singular measures.

If (S) holds, (2), (14), (15) and Cauchy–Schwarz in phase imply
$$
     \|\xi\|\le 4\pi(C_R+C)\|(1-e^{-\pi|V|/2})\xi\|
              \le 2\pi^2(C_R+C)\|V\xi\| .                       \tag{16}
$$
This extends by density to the whole open radius interval. Conversely, if there are unit vectors with radius spectrum in $I$ and $\|V\xi_n\|\to0$, one may truncate them to compact subintervals and renormalise. For each $n$ choose $h_n$ inside its clearance tending to zero and small enough in (14). The average radial excess divided by $h_n$ is bounded below by (15) and bounded above pointwise by $2$ by (1). Thus a set of phases of measure bounded below has radial excess at least $h_n/(16\pi)$. On that set choose a phase with Euclidean cost tending to zero, using (14). Estimate (2) transfers the lower bound up to $o(h_n)$ to the actual spherical excess. At each fixed $h_n$ replace the resulting input by a positive-time list combination within $o(1)$ in reflection norm. Equation (1) costs $o(h_n)$ in the excess and the heat difference costs $o(1)$. These would violate (S).

### Constraints on this construction

The four $V_\alpha$ commute mutually. Conjugate the commuting translation generators as above and take strong resolvent limits for the four generators. Their commuting resolvents still commute in the limit. The cone bound applied to the same modulated smooth input gives
$$
              \sum_{j=1}^3\|V_j\xi\|^2\le\|V\xi\|^2 .            \tag{17}
$$
Indeed apply the cone bound to the four conjugated $hB_\alpha$ and let $h$ tend to zero on the common generator domain, then use density. Time reversal preserves $D$ and reverses $V$, so a sequence violating (16) can be taken in one time parity after passing to a subsequence.

There is a restriction on singular radius measures independent of (S). With $E_D$ the radius spectral projection, write $\mu_{f,g}=(f,E_D(\cdot)g)$. For $f,g$ in the time generator domain, (13) gives on $(a,b)$
$$
       \partial_r\mu_{f,Vg}
                       =\mu_{A_0 f,g}+\mu_{f,A_0 g}.
$$
Thus $\mu_{f,Vg}$ has a locally bounded-variation density. For arbitrary $f,g$ it is absolutely continuous by approximation in total variation. In particular $V$ kills the spectral subspace of every Lebesgue null set of interior radii.

Finally consider a real energy unit column $z$ of a Hermitian observation in a ball of radius $\delta$ centred at $p$. Translate it along a ray from the origin, writing $z_l=U_{le-p}z$ for a unit spatial direction $e$. For $a+\delta<l<b-\delta$, its radius spectrum is in $[l-\delta,l+\delta]$, by containment and real energy orthogonality at spatial separation. For an interval $[l_0,l_1]$ in this range and $V_e=\sum e_jV_j$,
$$
 \int_{l_0}^{l_1}\big(1-\|Vz_l\|^2\big)\,dl
       \le 2\int_{l_0}^{l_1}(1+(z_l,V_e z_l))\,dl
       \le 4\delta .                                           \tag{18}
$$
The first inequality follows from (17) and $(1+V_e)^2\ge0$. For the second, $\frac d{dl}(z_l,Dz_l)=-(z_l,V_e z_l)$ by bounded commutation, and the expectation differs from $l$ by at most $\delta$. Hence a small response cannot persist along translates of such a packet over a distance much greater than its width. This does not give a lower bound on $V$ for general columns. No sequence violating (16) has been established in the selected Wilson space.

## A loss arbitrarily close to one with the full Wilson optimisation

For an open spatial set $U$ let $f_F(U)$ be the squared projection onto the closed real span used in (6), with all balls compactly inside $U$. For every $\epsilon>0$ there are bounded spatial regions $U_1,U_2$ and a unit positive-time list combination $F$ with
$$
 f_F(U_1)+f_F(U_2)-f_F(U_1\cap U_2)-f_F(U_1\cup U_2)>1-\epsilon.
                                                                    \tag{19}
$$
This uses [the two-reflection wedge identity and its real closure](../../../FACTORIALITY_4D.md#L1656) in the selected vacuum. It disproves a sign argument for arbitrary additions to a common set even after taking the full optimum. The additions in (19) have a different geometry from a pair in (9).

### Resolving one spatial direction

Fix the first direction $e$. Off the vacuum write $m=(H^2-(e\cdot\mathbf P)^2)^{1/2}$ for the transverse mass. It is positive almost everywhere. The only possible extra zero set is two open null rays, whose projections vanish by separability and spatial rotations. Resolve the two translations as $E=m\cosh\theta$, $p=m\sinh\theta$, with measure $d\theta=dp/E$ in rapidity. Keep the transverse mass measure and multiplicities. The boosts act by $\theta\mapsto\theta-t$ on functions, and the wedge conjugation acts by a conjugation on the multiplicities, in a choice of frame. Indeed the joint spectral measure class is invariant under shifts of rapidity. Averaging a finite representative against a strictly positive integrable shift density gives a measure equivalent to the product of its mass marginal and Lebesgue measure in rapidity. The fibre identifications of the boosts are a unitary translation cocycle. In coordinates $C(\theta,\eta)$ from the fibre at $\eta$ to the one at $\theta$ they obey $C(\theta,\eta)C(\eta,\rho)=C(\theta,\rho)$ for almost all triples. Fix a common reference rapidity $\rho$ by Fubini, also in the mass variable, and transport the frame by $C(\theta,\rho)$. This removes the cocycle, first for almost all shifts and then by continuity. The antiunitary wedge reflection preserves $(E,p)$, commutes with the boosts and squares to one, giving the claimed real form of the multiplicities.

In these coordinates write a real energy column as
$$
      E^{1/2}\big(\widehat f(p)+i E\widehat g(p)\big),
      \qquad
      \|f\|_2^2+\int_{\mathbb R}(|g'|^2+m^2|g|^2)\,dx          \tag{20}
$$
where the second expression is its squared norm in the fibre. Use the unitary Fourier transform with sign $-ipx$ and real multiplicity-valued data. Any column has this unique real decomposition by splitting under $\psi(p)\mapsto\overline{\psi(-p)}$. We can first work on compact mass intervals in $(0,\infty)$.

For the right half-space the actual energy projection has range given by (20) with **both data supported in the right half-line**, and likewise on the left. Here are details of the equality. Compact smooth data on the open right half-line give a vacuum column $\widehat f+iE\widehat g$ in the wedge fixed space. In the rapidity strip $\theta-iv$, $0<v<\pi$, the imaginary part of $p$ is $-m\cosh\theta\sin v$. Fourier transformation on the half-line and integration by parts give bounded Hilbert norms through the strip, and on the opposite edge $p,E$ both change sign, giving the conjugate boundary value. This is exactly (82) for a Hermitian column. The other half-line gives the opposite strip. Conversely the imaginary pairing of two vacuum columns of this form is the integral of $f_1g_2-g_1f_2$ over position and multiplicity. Pairing with opposite half-line data therefore forces the stated support in each mass interval. The real wedge fixed spaces reduce under mass restriction. Smooth interior data are dense for the supported $L^2$ and $H^1$ norms by translation and smoothing.

To pass from real wedge closure to energy closure, shift a finite-energy wedge column a distance $\delta$ into its wedge, then smear in real time at width less than $\delta/2$. At fixed width, ordinary real norm approximation in the wedge suffices because the smeared half-energy multiplier is bounded. The wedge is the increasing union of double cones based on bounded balls compactly inside its time-zero half-space, so the approximating bounded Hermitian observations can be taken there. After the shift, small time averages of each still fit in a bounded cone inside the wedge. Let the width and $\delta$ decrease to zero using the original finite energy. This proves the assertion on the physical one-sided optimum. It uses no particle or independence hypothesis on Wilson insertions.

### A common narrow region

Use half-spaces $x<l$ and $x>0$ with $l>0$. On the second summand of (20) the unit evaluation vectors are
$$
           k_y(x)=(2m)^{-1/2}e^{-m|x-y|},\qquad
           (k_y,k_z)=e^{-m|y-z|}.
$$
Indeed $(-\partial_x^2+m^2)k_y=\sqrt{2m}\,\delta_y$. Put $q=e^{-ml}$ and take the unit vector
$$
                   G_m=\frac{k_0-k_l}{\sqrt{2(1-q)}} .
$$
It is orthogonal to all $H^1$ data supported in $[0,l]$ since those vanish at both endpoints. The projections on the two half-lines are $(k_0-qk_l)/\sqrt{2(1-q)}$ and $(qk_0-k_l)/\sqrt{2(1-q)}$. Each has squared norm $(1+q)/2$. Choose a unit real multiplicity section on a nonzero compact mass band and weight $G_m$ by it. As $l$ decreases the two squared projections tend to one, and the common projection is zero. The union projection is at most one.

Fix $l$ after making the excess greater than $1-\epsilon/3$. Intersect both regions with the same increasing bounded boxes. The separate projections converge strongly by exhaustion and the common projection is still zero. One can use boxes on a cubical grid with the two cuts on cell faces. Finally approximate the input by normalised positive-time list combinations in reflection norm. All four quadratic forms are continuous with norm bound one. This proves (19). Telescoping over the added cells shows that some individual four-term losses with the full optima are strictly positive for such grids. The common sets in this telescoping need not be ordered by distance as in (9).

The same example works for two balls. Translate the interval to $(-l/2,l/2)$ and exhaust the two half-spaces by balls of radius $T$ centred at $\pm(T-l/2)e$. The intersection stays inside the common interval. In this exhaustion the displacement divided by the radius tends to one.

### What survives for two displaced balls

Let $Q_J$ denote the projection in (20) onto data supported in an interval $J$ in the given direction. For $J_1=(-d,L)$, $J_2=(0,L+d)$, $J_0=(0,L)$, one has
$$
 Q_{J_1}+Q_{J_2}
 \le 2Q_{J_0}+\left(1+\frac d{L+d}\right)(1-Q_{J_0}).          \tag{21}
$$
On $L^2$ the two residuals are orthogonal. In the second summand, a residual on the left with value $a$ at zero must equal $a\sinh(m(L-x))/\sinh(mL)$ on $(0,L)$ by orthogonality to $H^1_0(0,L)$. The right residual with value $b$ at $L$ has the reflected profile. Integration by parts gives mixed energy $-mab/\sinh(mL)$ for a scalar fibre. The left norm squared is at least $ma^2(\coth(mL)+\coth(md))$ by the energy minimum with fixed endpoints on $(-d,0)$, and likewise on the right. The cosine in absolute value is at most
$$
                        \frac{\sinh(md)}{\sinh(m(L+d))}
                         \le \frac d{L+d}.
$$
The same bound holds for vector multiplicities. The sum map from the two residual spaces thus has norm squared at most $1+d/(L+d)$, proving (21).

For $r\in I$, $0<h<R/8$, $|n|=1$ put $Y=(P_{r+h}-P_{r-h})F$ and let $Q$ be the common interval projection in direction $n$ with endpoints $\pm(r-h)$. Both displaced ball spaces lie between the two centred ones. Each is contained in the two half-space bounds for its axial interval, by isotony. Apply (21) with $L=2(r-h)$ and $d=2h$ to obtain
$$
 \begin{split}
 &u_F(r,hn)+u_F(r,-hn)-u_F(r+h)-u_F(r-h)\\
 &\qquad =\|P_r(hn)Y\|^2+\|P_r(-hn)Y\|^2-\|Y\|^2\\
 &\qquad \le (h/r)\|Y\|^2+(1-h/r)\|QY\|^2.                      \tag{22}
 \end{split}
$$
The first term has integral at most $4h^2\|P_{2R}F\|^2/R$ and obeys the required bound by (8). The second term belongs to the common axial interval and is orthogonal to the smaller physical ball, since $P_{r-h}\le Q$. It need not be small. Thus (19) does not disprove (S). The comparison in (22) uses the two radial endpoints. Averaging the two endpoints over widths from zero to $h$ gives $A_h$, and (2) controls the change of spherical averages at this cost.

At any $0<h<r/8$ the left side of (22) can actually equal one on a unit column. Put $p$ perpendicular to $n$ with $|p|=r-h/2$. A ball of radius $h/8$ about $p$ fits strictly inside both displaced balls and is strictly outside $B_{r-h}$. Take a real energy unit column there. Containment and differentiated locality give the four values $1,1,1,0$ in (22). Its real energy pairing with its own translate through $h$ vanishes by separation, so $\|(1-U_{hn})F\|=\sqrt2$. The cone bound forces $\|(1-T_h)F\|$ to be bounded below by a numerical constant. Such a column cannot violate the rate through this example, since (1) always bounds the integrated excess by $2h$ on a unit input.

## Checking the nominal radius of a rectangular insertion

There is a separate obstruction to producing a sudden gain by making a large rectangle just fit its assigned cone. This argument is conditional on the [size continuation of Claim 33](../../../FACTORIALITY_4D.md#L1851), including its strict shape margins. For a centred rectangle of half-sides $p,q$ in its rest frame, one may replace the declared radius $2\sqrt{p^2+q^2}$ by **any** radius larger than $p+q$ for membership in the physical ball with the prescribed time support.

Indeed follow the decreasing half-side steps of [the argument for (92)](../../../FACTORIALITY_4D.md#L1954) to a native rectangle with half-sides $p',q'$ as small as desired. Start there with its usual assigned radius. On reversing the finitely many steps the loss of available time under (89) is at most $p+q-p'-q'$ plus arbitrarily small slack. At each step reserve a positive time margin for the neighbourhood of lengths in (89). This works by induction on these neighbourhoods, since unused strict margins persist for nearby target lengths. Thus $2\sqrt{p'^2+q'^2}+p+q-p'-q'$ plus the slack suffices. Partition the prescribed time support as in the proof of (92) and use the weak graph argument for the full field. Only finite paths at fixed slack are needed.

If the centre was offset by $m$ from the declared ball centre and the declared rest cone had radius $l$, then
$$
       |m|+p+q\le |m_1|+p+|m_2|+q+|m_3|
                         \le \sqrt3\,l/2 .
$$
After a boost of rapidity $\beta$ the reduction in the enclosing rest cone gives a margin at least $c l e^{-|\beta|}$ in the containing lab-frame ball, for any fixed $0<c<1-\sqrt3/2$ with small enough slack. Indeed both tip displacements have time component minus absolute spatial length at least this large. If the placement fits in $O_r$, its time width gives $l\cosh\beta\le r$. Thus $l e^{-|\beta|}\ge l^2/(2r)$. For any family with declared rest radii at least $l_0$ the whole generated family, including joint observations, is already available with a common inward margin $c l_0^2/(2r)$. This excludes a threshold at the nominal radius from such a family alone. It gives no uniform margin as $l_0$ tends to zero and makes no claim for arbitrary polygons.

## Moving a planar mark perpendicular to its plane

Let $C$ be a centred Hermitian combination of a planar mark and its adjoint with vacuum expectation subtracted. The formulas below use the [normal-plane identity of the volume construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1209) on the selected correlations. Denote normal momentum by $p$. Remove the positive heat from the joint spectral measure of $[\tau_a C]$ by the weight $e^{2aE}$ at fixed $a>0$. The resulting locally finite measure is independent of $a$ and satisfies
$$
       \int e^{-tE+izp}\,d\rho_C(E,p)
            =f_C\big(\sqrt{t^2+z^2}\big),\qquad t>0 .
$$
It has the form
$$
        d\rho_C=d\nu_C(m)\frac{dp}{E},\qquad E=\sqrt{m^2+p^2}.     \tag{23}
$$
Indeed differentiating the normal rotation identity gives
$\int(i t p+zE)e^{-tE+izp}d\rho_C=0$. Thus the distributional divergence of $(p,E)\rho_C$ is zero by Laplace and Fourier uniqueness, first continuing the time variable in the right half-plane. In rapidity the vector field is $\partial_\theta$, giving (23). There is no atom at the origin after centring and no nonzero null ray by the same rotation argument as above, applied before removing the heat.

For a real Gevrey time smearing $g$ supported in $[-d,d]$, the energy column has scalar multiplier $E^{1/2}\widehat g(E)$ in (23). In this section the Fourier transform uses no normalising factor. The real energy autocorrelation along the normal vanishes for $|z|>2d$. Indeed the time-gap kernel at this $z$ continues through the imaginary interval $|t_{\rm real}|<|z|$ with real values by the displayed normal-plane identity. Its time derivative in the real-time variable has zero imaginary part there. Smearing both insertions and differentiating gives the assertion. The spectral tails are summable after the prescribed Gevrey smearing. Fourier inversion and the cone bound give
$$
    \|\mathbf1_{H\le\lambda}w\|^2\le C d\lambda\|w\|^2            \tag{24}
$$
for this energy column $w$, independently of the smearing coefficients. This rules out obtaining a large low-energy fraction by optimising the time profile of one planar mark. It makes no assertion about the optimum after subtracting a projection onto other observations.

A different construction uses a real smooth spatial average $f(z)$ of normal translations. Its sharp-time energy norm squared, allowing infinity, is
$$
             \nu_C((0,\infty))\int |\widehat f(p)|^2\,dp .         \tag{25}
$$
This follows by inserting $e^{-tE}$ and increasing to the limit. Thus the finiteness condition for a nonzero average is exact. The logarithmic lower bound on the unaveraged norm alone does not decide it.

Suppose for this paragraph that $0<\nu_C((0,\infty))<\infty$. Normalise $f_l(z)=l^{-1/2}f(z/l)$, $f$ supported in $(-1,1)$, so the energy column $w_l$ in (25) is a unit vector. If $C$ is in a centred plane disc of radius $R/2$, the translated loops are in a ball of radius $\sqrt{(R/2)^2+l^2}$. Consequently $P_{R+3l^2/R} w_l=w_l$ for small $l$ (enlarge a strict support radius by arbitrarily small slack). To see this first smear in time with a real Gevrey approximate identity in the spare margin. Each Hermitian smeared insertion can be replaced in ordinary vacuum norm by bounded Hermitian graph truncations. An additional real time average of fixed positive width in the remaining margin gives energy convergence, and then its width can decrease by the energy regularity of the smeared insertion. Spatial integration at fixed time width follows by strong continuity. Removing the original time average is justified by (25) and dominated convergence. This construction never puts the unsmeared individual loop in the Hilbert space.

In (25) change variables to $lp$. For $l^2/R\ll s_l\ll l$ the fixed integrable measure in these coordinates gives $\|(1-T_{s_l/2})w_l\|\to0$. Therefore (4) would force
$$
                   \|(1-P_{R-3l^2/R})w_l\|\longrightarrow0 .     \tag{26}
$$
Here one uses $h=6l^2/R$ in (4). Failure of (26) for such a mark would disprove (S). For the rectangles treated above the uniform inward margin already gives (26) independently of (S).

There is a further restriction on (25) using actual disjoint correlations. Suppose two disjoint coplanar marks have finite measures in (25). Their energy columns after arbitrary real smooth compact normal smearings are orthogonal. Write the mixed correlation at normal distance $z$ and Euclidean time separation $t$ as $\psi(\sqrt{z^2+t^2})$. It is continuous at zero by disjointness. For the convolution $c$ of one smearing with the reflected other smearing the pairing is the limit of
$$
   \frac1t\int_{\mathbb R}c(z)
            \{\psi(|z|)-\psi(\sqrt{z^2+t^2})\}\,dz .
$$
This is the heat difference quotient of the two finite half-energy columns. To evaluate it take the even part of $c$ and change variables in the second integral on the positive axis. The difference of the two weights
$$
     c(r)-\mathbf1_{r>t}\,c(\sqrt{r^2-t^2})\,r/\sqrt{r^2-t^2}
$$
has zero integral, $L^1$ norm $O(t)$ and $L^1$ norm $O_\delta(t^2)$ on $r>\delta>0$. For the first bound use $\int_t^\infty(r/\sqrt{r^2-t^2}-1)\,dr=t$ and the Lipschitz bound for $c$. Subtract $\psi(0)$ and use continuity to conclude that the limit is zero. No derivative at a coinciding time has been assumed.

## Trying almost identical columns on opposite sides

Let $v$ be a centred unit vector in the real closure of the Hermitian vacuum columns in $O_R$, and $w$ a centred vector in the corresponding closure for $\mathcal D_R$, the kernels commuting with all the observations in $O_R$. Suppose $\|v-w\|\le\delta<1/4$. A consequence of (S) would be
$$
 \sup_{\lambda\ge1/R}
   \|\mathbf1_{[\lambda,2\lambda]}(H)v\|^2
                     \le \frac{C_R}{\log(1/\delta)}.            \tag{27}
$$
To see this take $s=1/\lambda$ and $0<b\le s/128$. Use the time density $k$ from (4) and $z_b(v)=H^{1/2}\widehat k(bH)v$. The same two separate arguments used there give
$$
   P_{R+2b}z_b(v)=z_b(v),\qquad P_{R-2b}z_b(w)=0 .
$$
Both pass to real norm limits at fixed $b$ by the bounded multiplier. Hence $\|P_{R-2b}z_b(v)\|\le C\delta/\sqrt b$. The projection to $[\lambda,2\lambda]$ is bounded in norm on any input by $e$ times the norm after $T_{s/2}$. On this band $E^{1/2}|\widehat k(bE)|\ge c/\sqrt{s}$. Apply the real adjoint of (4) at $h=4b$ to the remaining projection of $z_b(v)$ to get
$$
  \|\mathbf1_{[\lambda,2\lambda]}(H)v\|^2
        \le C_R b\|z_b(v)\|^2 + C(s/b)\delta^2 .
$$
Sum at $b=2^{-j}s/128$ from $j=0$ through $\lfloor\log_2(1/\delta)\rfloor$. The first sum is bounded by spectral integration of the uniformly summable dyadic weights $bE|\widehat k(bE)|^2$. The second sum is $O(\delta)$. This proves (27) uniformly even when $\lambda$ diverges.

For a pair in opposite parallel wedges with a spatial normal, the actual Wilson wedge relation gives a stronger bound $C\delta$ on every such band, **without** (S). Translate the separating plane to zero. Use the boost generator $K$ of (82), choosing the side of $v$ as the right wedge. In the positive boost spectral space write $v_+,w_+$ for the positive components. The negative components are $J e^{-\pi K}v_+$ and $J e^{\pi K}w_+$ respectively. There is no boost-invariant part off the vacuum by the rapidity description. Minimising the squared distance to $(w_+,e^{\pi K}w_+)$ in the two components gives
$$
                    \|\tanh(\pi K)v\|\le\delta .
$$
Indeed at boost frequency $k>0$ the two graphs have slopes $e^{-\pi k},e^{\pi k}$ and the sine of their angle is $\tanh(\pi k)$. Write $v=v_0+v_1$ by cutting at $|K|=1$, retaining the low part in $v_0$. Then $\|K v_0\|+\|v_1\|\le C\delta$. At each transverse mass the rapidity set with $\lambda\le m\cosh\theta\le2\lambda$ has length at most $2\operatorname{arcosh}(2)$. The one-dimensional bound $\sup_\theta\|g(\theta)\|^2\le2\|g\|_2\|g'\|_2$ applied fibrewise to $v_0$ and Cauchy–Schwarz in the mass variable give a squared band norm at most $C\|v_0\|\|K v_0\|$. Adding $v_1$ gives the assertion. An exterior observation distributed around the sphere need not fit into a single such wedge.
