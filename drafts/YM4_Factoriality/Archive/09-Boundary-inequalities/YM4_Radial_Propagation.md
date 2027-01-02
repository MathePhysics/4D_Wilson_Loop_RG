# Real energy propagation for the spherical comparison

Use the selected Wilson space, real scalar product, $P_r$, $T_h$ and $I$ of [the spherical comparison](YM4_Spherical_Means.md). All the translations below are taken on that same space. In particular one first takes [the divided loop limits](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129) and [the selection limits](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625) on fixed lists. Write $U(t)=e^{itH}$. No dilation action is assumed.

## Moving the factors of an ordered product

The two-factor continuation without separation is already in [the earlier calculation (CQ)](YM4_Boundary_Correlation.md#two-independently-displaced-factors). Here we extend the motion bound to arbitrary ordered words, including coherent sums, and pass to the half-energy norm.

Put
$$
      L(s,d)=\overline{\operatorname{span}}_{\mathbb R}
             \{U(t)\operatorname{ran}P_s: |t|<d\}.
$$
By containment this is a subspace of $\operatorname{ran}P_{s+d}$. Let $b_i$ be arbitrary bounded kernels available inside $O_{\rho_i}$, with $\rho_i<s$. Use $x_i=(t_i,y_i)$ for a placement and
$$
       X=\alpha_{x_1}(b_1)\cdots\alpha_{x_n}(b_n),\qquad
       |x|_* = |t|+|y|.
$$
Take either Hermitian part $Y$ of $X$. If its energy column exists, then
$$
        H^{1/2}Y1\in L(s,d)
        \quad\text{if}\quad
        |x_i|_*+\rho_i<s+d/c\quad\text{for every }i,           \tag{1}
$$
with $c=1$ for $n=1,2$ and $c=n$ in general. For two factors there is **no** commutation assumption, including at coincident placements. One can also use $c=1$ for arbitrary $n$ if the placements can be moved by less than $d$ each into the strict inner ball, with the moved factors pairwise commuting in open neighbourhoods along the straight motion. In these statements the kernels themselves may already be joint observations.

Here is a more precise motion estimate. Start at $z=(z_i)$ with $|z_i|_*+\rho_i<s$ and move to $x=z+a$. For any ordered word the admissible cost is at most
$$
        \min\left(\sum_i |a_i|_*,
           |a_n|_*+\sum_{i<n}|a_i-a_{i+1}|_*,
           |a_1|_*+\sum_{i<n}|a_{i+1}-a_i|_*\right).             \tag{2}
$$
For two factors or under the stated commutation hypothesis the cost is at most $\max_i |a_i|_*$. Cost strictly below $d$ suffices. Thus a common motion of a long consecutive group counts just once in the variation bounds.

### Proof

Let $\xi\perp_{\mathbb R} L(s,d)$ and use $\eta=H^{1/2}\widehat k(\epsilon H)\xi$, where $k$ is a real even smooth probability density supported in $(-1,1)$. This auxiliary vector avoids an energy restriction on the products during continuation. For $Z=(Z_i)$ use $X(Z)$ for the ordered product and set
$$
  G(Z)=\langle\eta,X(Z)1\rangle
             +\overline{\langle\eta,X(Z)^*1\rangle}.
$$
Its real and imaginary parts give twice the two real pairings for the Hermitian parts. Let $e$ denote the simultaneous unit time translation of all slots. For every $d'<d$ and $\epsilon<d-d'$ sufficiently small, $G$ vanishes on an open neighbourhood of the segment $z+t e$, $|t|\le d'$. Indeed move the common small time average to the product. The strict margins keep its average before the common translation inside $O_s$, with finite energy. Apply the orthogonality of $\xi$.

With covectors oriented so that positive energies belong to the future cone $\overline V_+$, the analytic wavefront set of $G$ has covectors in the union of the two cones
$$
       C_1=\{p:\ \sum_{j\ge i}p_j\in\overline V_+\ \forall i\},
       \qquad C_2=\{p:\ \sum_{j\le i}p_j\in-\overline V_+\ \forall i\}.
$$
Indeed the first term uses in succession the translations $Z_1,Z_2-Z_1,\ldots,Z_n-Z_{n-1}$ with bounded operators between them. Their imaginary parts in the open future cone give a bounded holomorphic function by the translation spectrum. Equivalently the Fourier support in those variables is in the product of the future cones, by the spectral theorem applied on product smearings. For the second term reverse the order and conjugate. The analytic wavefront bound also follows directly by convolving each tempered Fourier transform with the Fourier transforms of local analytic cutoff sequences in cones of strict separation from its support.

At a point of contact with an exterior sphere of the support of $G$, **both signs** of the normal occur in the analytic wavefront set by [Hörmander, Remarks on Holmgren's uniqueness theorem, (1.2)](https://aif.centre-mersenne.org/item/10.5802/aif.1371.pdf#page=3). A nonzero such covector cannot have total time component zero. Otherwise its total is zero by the cone condition, the two alternatives above coincide on this hyperplane, and imposing both signs forces all partial sums to vanish. Choosing the sign with $p(e)>0$, the total $q=\sum_i p_i$ and every partial sum $q_j=\sum_{i\le j}p_i$ obey
$$
                  0\le_{\overline V_+} q_j\le_{\overline V_+}q .
$$
In particular $|q_j(a)|\le q^0|a|_*$ for one displacement $a$. Also $p_j=q_j-q_{j-1}$ has time component of modulus at most $q^0$, and spatial norm bounded by both $q_j^0+q_{j-1}^0$ and $2q^0-q_j^0-q_{j-1}^0$, hence by $q^0$. It follows directly and by summation by parts in the two orders that $|p(a)|\le p(e)$ times (2). For $n=2$ both $p_1$ and $p_2$ are themselves future causal. With commutation in a neighbourhood all permutations give the same local distribution, so again each $p_i$ is future causal. In these cases summing the individual time components gives the maximum cost.

Choose $d'$ strictly between the cost and $d$. Choose a smooth bump $f$ supported in $(-d',d')$, between zero and one, $f(0)=1$, whose maximum absolute slope times the cost is less than one. Deform the segment by the arcs
$$
                 z+t e+\lambda f(t)a,\qquad 0\le\lambda\le1.
$$
If the final arc meets the support, for sufficiently small $\gamma>0$ there is a first arc at distance $\gamma$ from the support. A nearest pair exists by compactness of the arc. Its parameter is interior because the endpoints are fixed. The joining vector is a normal to an exterior ball at a support point and annihilates the tangent $e+\lambda f'(t)a$. This contradicts the cost bound. In the commutative case take $\gamma$ within the common open neighbourhood of the compact family of arcs. The argument retains all variables throughout, including those with zero displacement.

Thus $G(x)=0$. Letting $\epsilon$ decrease to zero for each Hermitian part with finite energy gives (1) by spectral convergence. The starting positions needed for (1) can be chosen on the segments from zero to $x_i$ with strict residual margins. For the commutative version the positions must obey the stated path condition.

### Joint observations and the limitation of the proof

For a finite family of double cones moving with pairwise strict spacelike clearance, (1) with maximum cost applies to the entire bounded Hermitian generated family, provided the margins persist for small common time shifts. Indeed the commuting algebras allow each monomial to be grouped into one bounded kernel per cone. Take bounded strong-star approximants and average in common time at a fixed sufficiently small width. The averaged energy columns converge since the half-energy multiplier times the smoothing is bounded. Remove this last average by finite energy of the target. There is no condition on the number or norms of the expansion coefficients.

For a general ordered triple the conormal $(p_1,p_2,p_3)=(q,-q,q)$ with $q$ future timelike satisfies both partial sum conditions. An alternating displacement in time can have cost three times the largest displacement. In particular applying the two-factor continuation with other variables frozen would omit possible normals involving those variables.

## A direct comparison for the full optimum on spatially localised inputs

The next estimates concern $P_r(x)$ itself, with all competitors retained. Suppose $G=\sum_j g_j$ is a finite sum of real energy columns available in balls of radii at most $\eta<R/100$ about $p_j$, with $R/4\le |p_j|\le 7R/4$. Set
$$
             \Gamma=\sup_{|c_j|\le1,\ c_j\in\mathbb R}
                            \left\|\sum_j c_j g_j\right\|.
$$
There is no separation assumption. In particular, for disjoint balls with strict clearances $\Gamma=\|G\|$, by differentiated locality. For arbitrary $F$ put $u_{F,G}(r,x)=(F,P_r(x)G)$ and let $\mu_{F,G}$ be its radial Stieltjes measure at $x=0$. Write
$$
      w_h(r,l)=\frac{(h^2-(r-l)^2)_+}{4hl}\quad(l>0).
$$
For $0<h<R/8$ we obtain
$$
 \left\| S_hu_{F,G}-A_hu_{F,G}
                  +\int w_h(\cdot,l)\,d\mu_{F,G}(l)\right\|_{L^1(I)}
                  \le C\eta\,\Gamma\,\|P_{2R}F\| .              \tag{3}
$$
In particular, since $\mu_{G,G}$ is positive,
$$
        \int_I [S_hu_G-A_hu_G]_+\,dr
                      \le C\eta\Gamma\|G\|.                     \tag{4}
$$
For disjoint balls of radius at most $h^2/R$ this proves (S) by $\|G\|\le C(R/h)\|(1-T_h)G\|$ on $\operatorname{ran}P_{2R}$, proved using spatial autocorrelations in [the spherical note](YM4_Spherical_Means.md#where-an-excess-can-come-from-in-the-full-wilson-optimum). The same conclusion holds with a factor $C_0$ if $\Gamma\le C_0\|G\|$.

For the proof take $l_j=|p_j-x|$. The radius spectral support of $g_j$ about $x$ lies in $[l_j-\eta,l_j+\eta]$. Containment gives one endpoint, and real energy orthogonality to every strictly separated ball gives the other. Compare $P_r(x)G$ with $G_0(r,x)=\sum_{l_j<r}g_j$. The error only involves the labels in $[r-\eta,r+\eta]$ and belongs to the radial band $[r-2\eta,r+2\eta]$. Its integrated squared norm is at most $C\eta\Gamma^2$. Indeed the error is the sum of a projection of the labels on one side and a complementary projection of those on the other. For a moving interval of length $\eta$, split the integral into $r=t+k\eta$, $0<t<\eta$. At each $t$ the label sets are disjoint, so the sum of the squared norms of the corresponding sums is bounded by $\Gamma^2$ by averaging independent signs. Endpoints are immaterial. The integral of the squared radial-band norm of $F$ over $I+[-h,h]$ is at most $4\eta\|P_{2R}F\|^2$ for the centres used here. Cauchy–Schwarz now proves the scalar replacement in $L^1$ for both averages.

For $G_0$ the spherical mean minus the radial mean is exactly $-\sum_j w_h(r,|p_j|)(F,g_j)$ by the uniform cosine distribution in three dimensions. Replace the discrete radial measure in this formula by $d\mu_{F,G}$ using integration by parts in $l$. The preceding scalar replacement at zero centre and $\sup_{l\in I+[-h,h]}\int_I|\partial_l w_h(r,l)|\,dr\le Ch/R$ bound this additional error by $C(h/R)\eta\Gamma\|P_{2R}F\|$. This proves (3).

The same estimate holds for arbitrary centres, with $w_h$ used only on $I+[-h,h]$. Indeed columns with centres outside the specified radial range contribute zero to the difference and to the correction on $I$. They can be omitted before applying (3). The mixed form on the left of (3) will be denoted by $B_h(F,G)$, with values in $L^1(I)$.

## A simultaneous estimate on the unrestricted input

Put $P=P_{2R}$. The original excess functional
$$
          L_h(F)=\int_I [S_hu_F-A_hu_F]_+\,dr
$$
depends only on $PF$. Its difference from $\int_I [B_h(F,F)]_+\,dr$ in absolute value is bounded by $Ch^2\|PF\|^2/R$, since $\int_I w_h(r,l)\,dr\le Ch^2/R$ on the relevant range. By the spatial autocorrelation bound this is at most $Ch\|F\|\|(1-T_h)F\|$.

Call $Q$ any orthogonal sum of the real energy projections onto balls of radii at most $\eta$, with pairwise strict spatial separation. We may use any finite number of balls. By (3),
$$
           \|B_h(Y,QX)\|_1\le C\eta\|PY\|\|QX\| .
$$
Starting from $F_0=PF$ put $F_j=(1-Q_j)F_{j-1}$, with unrestricted overlap **between** passes. Since $\sum_j\|Q_jF_{j-1}\|^2\le\|PF\|^2$, linearity and Cauchy–Schwarz give
$$
 \|B_h(F,F)-B_h(F_N,F_N)\|_1
       \le C\left(\sum_{j=1}^N\eta_j^2\right)^{1/2}\|PF\|^2 .
$$
No estimate on the energy of the individual residuals is needed here.

There is also a simultaneous version, with a single residual $G$ for all resolutions. For any $b>0$ let $G$ be the real metric projection of $PF$ onto the closed convex set
$$
        \mathcal C=\{Y:\ \|QY\|\le(\eta/b)\|PF\|
               \text{ for every such }Q,\ 0<\eta<R/100\}.
$$
Then $\|G\|\le\|PF\|$ and
$$
        |L_h(F)-L_h(G)|\le C(b+h^2/R)\|PF\|^2 .                \tag{10}
$$
For the proof let $T_\phi$ be the real self-adjoint operator of the scalar bilinear form $\int_I\phi B_h$, $|\phi|\le1$. By (3), $\|QT_\phi Y\|\le C\eta\|PY\|$. Hence $T_\phi Y$ lies in $(Cb\|PY\|/\|PF\|)\mathcal C$ when $PF\ne0$. The metric projection identity gives $\sup_{Z\in\mathcal C}|(PF-G,Z)|\le(PF-G,G)\le\|PF\|^2$. Apply it with $Y=PF+G$ and take the supremum over $\phi$. This controls the mixed difference by $Cb\|PF\|^2$, and the correction estimate gives (10). For $PF=0$ both sides vanish.

In particular at $b=h^2/R$ the loss in (10) obeys the right side of (S). The estimate handles arbitrary numbers of local projections simultaneously, but $G$ can still correlate with joint observations that use more than one region.

## Joint observations around whole latitude circles

The next estimate does not require a small-ball presentation. Fix an axis $e$ and $0<\kappa<1$. For label $j$ allow the entire joint Hermitian kernel in the region
$$
    |t|+\big||x|-\rho_j\big|<\eta,\qquad
    |t|+|x\cdot e-z_j|<\eta,\qquad
    R/3\le \rho_j\le5R/3,\quad \kappa\rho_j\le |z_j|\le\rho_j.
$$
More precisely use the family generated by balls compactly in that region, with finite-energy Hermitian columns and their real norm closure. Either sign of the latitude is allowed in the same sum. For $G=\sum_j g_j$ and $\Gamma$ as above,
$$
 \boxed{\displaystyle
  \int_I [S_hu_G-A_hu_G]_+\,dr
      \le C_\kappa\left(h\|G\|\|(1-T_h)G\|
                                     +\eta\Gamma\|G\|\right).} \tag{5}
$$
In particular this proves (S) with the actual optimum for arbitrary sums on pairwise strictly spacelike separated such regions at $\eta\le h^2/R$, with no cost per region or per operator in a joint observation. For large $\eta/R$ one can use the universal $2h\|G\|^2$ bound, so in the proof assume $\eta$ sufficiently small in terms of $\kappa R$.

### Two spectral coordinates

Use $D$ for the clamped radius in [the spherical note](YM4_Spherical_Means.md#the-response-to-time-displacement), now clamped to $[0,3R]$. Use $Z$ for the similarly clamped axial coordinate on $[-3R,3R]$ whose increasing projections come from real energy columns in the half-spaces $x\cdot e<z$. In both cases the global spectral family can be defined by integrating the projections on the clamping interval. There is no need for the two spectral families to commute.

Put $g_j(t)=U_{te}g_j$ for spatial translations and take $0\le t\le t_0=c_\kappa h$ with $c_\kappa$ small. The spectral supports for $D$ and $Z$ separately lie within $C\eta$ of
$$
             \rho_j(t)=\sqrt{\rho_j^2+2t z_j+t^2},
             \qquad z_j(t)=z_j+t                                \tag{6}
$$
respectively. This follows by the containment and exterior commutation argument of (3), applied to the whole generated family. The radii stay in $[R/4,2R]$ and $|z_j(t)|\ge c\kappa R$. The first assertion follows also by squaring the translated spatial radius, since it depends only on the initial radius and height. At these placements $\Gamma$ is unchanged.

If $B$ is one of the two coordinates, with label values $b_j$, and $f$ is Lipschitz, then
$$
           \left\| f(B)G-\sum_j f(b_j)g_j\right\|
                      \le C\eta\,\operatorname{Lip}(f)\Gamma .   \tag{7}
$$
The same holds after translation. Partition the labels into bins of side $C\eta$. Within each bin subtract the common value at its centre. For the operator term use the spectral support of the sum in that bin. For the scalar term use signed coefficients of magnitude at most $C\eta\operatorname{Lip}(f)$. Outputs from non-neighbouring enlarged bins are orthogonal, and sums of squared norms on disjoint index sets are bounded by sign averaging as above. This proves (7). Applying it twice, $f(D)g(Z)$ on $G$ differs from the label multiplier $f(\rho_j)g(z_j)$ by at most
$$
        C\eta\Gamma\big(\|f\|_\infty\operatorname{Lip}(g)
                            +\|g\|_\infty\operatorname{Lip}(f)\big).
                                                                    \tag{8}
$$
In the second application use the coefficients $g(z_j)$ before estimating. This is where an error linear in $\Gamma$ suffices.

### Integrating in the axial direction

By (2) of the spherical note it suffices to bound $\int_I [u_G-A_hu_G]_+$. Fix an arbitrary measurable $0\le\phi\le1$ on $I$, extended by zero. Write
$$
     m(l)=\int_l^\infty(\phi-A_h\phi)(v)\,dv,\qquad
     M(l)=\int_{-\infty}^l m(v)\,dv.
$$
Then $\int\phi(u_G-A_hu_G)=(G,m(D)G)$ by Fubini. We have $\|m\|_\infty\le Ch$, $\operatorname{Lip}(m)\le1$, and $M=k_h*\phi$ with $k_h$ of (3) in the spherical note. In particular $\|M\|_\infty\le h^2/6$ and $\operatorname{Lip}(M)\le Ch$. These functions are supported in $I+[-h,h]$.

With $a_j=(G,g_j)$ define the scalar
$$
              b(t)=\sum_j a_j\,\frac{\rho_j(t)}{z_j(t)}
                                          M(\rho_j(t)).
$$
Replace the multiplier by the ordered product $(D M(D))g(Z)$ with $g(z)=1/z$ on the allowed heights, continued with bounds $C_\kappa/R$ and $C_\kappa/R^2$ for its supremum and Lipschitz constant. Equation (8) bounds the scalar replacement error by $C_\kappa h\eta\Gamma\|G\|$ at either endpoint, pairing with $U_{te}G$. The operator norm is at most $C_\kappa h^2$. Since $\|(U_{te}-1)G\|\le C\|(1-T_h)G\|$ on this interval,
$$
     |b(t_0)-b(0)|\le C_\kappa
        \big(h^2\|G\|\|(1-T_h)G\|+h\eta\Gamma\|G\|\big).           \tag{9}
$$
On the other hand $\rho'_j(t)=z_j(t)/\rho_j(t)$ gives
$$
 b'(t)=\sum_j a_j\left[m(\rho_j(t))+
       \left(\frac1{\rho_j(t)}-\frac{\rho_j(t)}{z_j(t)^2}\right)
                                              M(\rho_j(t))\right].
$$
For the first term use (7) at time $t$ and move the translated input back to $G$, at cost $C\eta\Gamma\|G\|+Ch\|G\|\|(1-T_h)G\|$. For the second term use (8) on the two products, extending the reciprocal heights as before. This costs at most $C_\kappa(h^2\|G\|^2/R+\eta h\Gamma\|G\|/R)$. Integrate over $[0,t_0]$ and divide by $t_0$. Equation (9) now bounds $|(G,m(D)G)|$ by the right side of (5), using $G\in\operatorname{ran}P_{2R}$ to absorb the $h^2/R$ term. Taking the supremum over $\phi$ proves (5).

## Simultaneous subtraction for joint observations

Fix $e$. For $0\le a\le R/8$ and any $z\in\mathbb R$ use the region
$$
       |t|+\big||x_\perp|-a\big|<\eta,\qquad
       |t|+|x\cdot e-z|<\eta,\qquad 0<\eta<R/200.
$$
Allow the full real energy space of joint observations there, as in (5). In this section $Q$ ranges over sums of the orthogonal projections on any finite collection of these spaces in pairwise strictly spacelike separated regions of common width $\eta$. In particular the entire set of permitted $Q$ at each width is invariant under axial translation.

Put $b=h^2/R$, $\delta=\|(1-T_h)F\|$ and $\mathcal J_h(Y)=\int_I[u_Y-A_hu_Y]_+$. For every input $F$ there exists one $G$ with
$$
 \begin{split}
     \|G\|&\le\|P_{2R}F\|,\qquad
     \sup_{|t|\le h}\|(U_{te}-1)G\|\le C\delta,\\
     \|QG\|&\le(\eta/b)\|P_{2R}F\|\quad\text{for all the above }Q,\\
     |L_h(F)-\mathcal J_h(G)|&\le C h\|F\|\delta .              \tag{11}
 \end{split}
$$
Only the centred radial expression is used on $G$. Its regularity in the other translation directions is not assumed.

**Mixed estimate.** Write $\Delta Y=\sup_{|t|\le h}\|(U_{te}-1)Y\|$. Suppose $X$ is a finite sum of vectors $X_i$ in the respective ranges of $Q_i$ at widths $\eta_i$. For the scalar function $m$ from the proof of (5),
$$
 \begin{split}
 |(Y,m(D)X)|\le C\bigg(&h(\|Y\|\Delta X+\|X\|\Delta Y)
              +\frac{h^2}{R}\|Y\|\|X\|\\
              &+\|Y\|\sum_i\eta_i\|X_i\|\bigg).                \tag{12}
 \end{split}
$$
To check this, use the summands $g_j$ of each $X_i$ under its orthogonal $Q_i$. During axial translation by $t$ the label becomes $(\sqrt{a_j^2+(z_j+t)^2},z_j+t)$. On the support of $m$ or $M$ its height is bounded away from zero by a numerical multiple of $R$, since $a_j\le R/8$. Use a smooth reciprocal cut off near zero. Labels outside the clamped spectral intervals may be clamped too, since the radius multipliers vanish there. The errors in (7) and (8) add with $\eta\Gamma$ replaced by $\sum_i\eta_i\|X_i\|$. Take weights $(Y,g_j)$ in $b(t)$ and use the two translated vectors $U_{te}Y,U_{te}X$ on the operator side. Moving them back separately costs the two differences in (12). The rest of the calculation is exactly the derivative of $b(t)$ above, with the term $h^2\|Y\|\|X\|/R$ retained. In particular the translation cost involves the **sum** $X$.

**Choice of the residual.** Let $F_0=\chi(D)F$, with $\chi$ smooth between zero and one, equal to one on $[3R/8,13R/8]$, supported in $(R/4,7R/4)$, and with derivative bounded by $C/R$. Then $\mathcal J_h(F_0)=\mathcal J_h(F)$ and $\Delta F_0\le C\delta$. For the last inequality use the clamped radius commutator (13) of the spherical note to bound $[U_{te},\chi(D)]$ by $C|t|/R$. It vanishes on the orthogonal complement of $P_{2R}$ for $|t|\le h$, by the support margin. Apply the spatial autocorrelation bound to $P_{2R}F$.

Write $N=\|P_{2R}F\|$, omitting the trivial case $N=0$. Take the metric projection of $F_0$ onto
$$
      \mathcal C_e=\{Y:\|QY\|\le (\eta/b)N
                \text{ for all permitted }(\eta,Q)\}.
$$
This gives $G$. Projection commutes with the axial translations and is nonexpanding. Hence $\Delta G\le\Delta F_0$ and $\Delta(F_0-G)\le2\Delta F_0$.

Set $X=F_0-G$. The projection identity gives $\sup_{Z\in\mathcal C_e}|(X,Z)|\le (X,G)\le N^2$. By the real bipolar theorem $X$ belongs to the norm closure of finite sums as in (12) with $\sum_i\eta_i\|X_i\|\le bN$. Indeed the polar of the union of radius $b/(\eta N)$ balls in $\operatorname{ran}Q$ is precisely $\mathcal C_e$. Thus (12) passes to $X$ by norm convergence at fixed $h$, using continuity of $\Delta$. Apply it with $Y=F_0+G$. The right hand side is at most $C(hN\delta+bN^2)\le C'h\|F\|\delta$. This holds for every $0\le\phi\le1$ in the definition of $m$, so it bounds $|\mathcal J_h(F_0)-\mathcal J_h(G)|$. Finally use (2) of the spherical note on $F$. This proves (11).

## Overlapping translated projections

The estimate below allows arbitrary interference within a spectral subspace of a positive operator made from the observations. It gives a uniform estimate on an unrestricted input measured against that subspace.

Fix $e$ and $\eta$ as above. Choose a finite family of transverse radii $a_j\in[0,R/8]$ with spacing at least $5\eta$. Write $Q_j$ for the joint projection at radius $a_j$ and height zero in the preceding construction. On the real Hilbert space define
$$
  (\mathcal L X)_j(t)=(4\eta)^{-1/2}Q_j U_{-te}X,\qquad
                  B=\mathcal L^*\mathcal L                        \tag{13}
$$
with Lebesgue measure in $t$. This uses **all** heights, with continuous overlap. At each fixed offset $0\le v<4\eta$, the projections at $t=v+4k\eta$ for all $j,k$ are orthogonal by strict spacelike separation and differentiated locality. Thus $0\le B\le1$. The operator commutes with axial translations by the shift of the integration variable.

For $X=\mathcal L^*g$, the last sum in (12) can be replaced by $\eta\|g\|_2$. In fact for a fixed $v$ the contribution before integration is
$$
       X(v)=\sum_{j,k}U_{(v+4k\eta)e}Q_jg_j(v+4k\eta).
$$
The squared norm integrates to at most $\|g\|_2^2$. Integrate $X(v)$ with weight $(4\eta)^{-1/2}$. The cost bound follows by Cauchy–Schwarz. More precisely the polar bound in the proof of (11) applies to this integral by duality against each element of the polar, giving approximation in norm at the stated cost. Thus it is the translation difference of $X$ in (12) that occurs, without any derivative of the coefficients $g$.

For $0<\alpha\le1$ put $E_\alpha=\mathbf1_{[\alpha,1]}(B)$ and $N=\|P_{2R}F\|$. The full optimum obeys
$$
 \boxed{\displaystyle
  \left|L_h(F)-\mathcal J_h((1-E_\alpha)\chi(D)F)\right|
   \le C h\|F\|\|(1-T_h)F\| + C\eta\alpha^{-1/2}N^2 .}           \tag{14}
$$
Indeed $X=E_\alpha F_0=\mathcal L^*g$ with $g=\mathcal L B^{-1}E_\alpha F_0$ and $\|g\|_2\le\alpha^{-1/2}N$. Also $\Delta X\le\Delta F_0$ by commutation. Take $Y=2F_0-X$ in (12), then take the supremum over $\phi$ and use (2) of the spherical note. The constant in (14) is independent of the number of radii.

For an input $F=E_\alpha F$ one can apply (12) to $X=F$ and $Y=F_0$ because $\chi=1$ on the support of $m$. This gives
$$
   L_h(F)\le C h\|F\|\|(1-T_h)F\|
                 + C\eta\alpha^{-1/2}\|P_{2R}F\|\,\|F\| .       \tag{15}
$$
In particular, whenever $\eta\le (h^2/R)\sqrt\alpha$, (S) holds on the entire range of $E_\alpha$ at the specified $h$ with a numerical constant. This subspace is nonzero for some numerical $\alpha$ if there is at least one tube. A real energy unit column in a sufficiently small ball at height zero on its central circle is fixed by the projections for $|t|<\eta/4$, so its quadratic form in (13) is at least $1/8$.

There is a complementary estimate with no restriction on the input. Let $D_{e,\lambda}$ be a smooth even real cutoff of $e\cdot\mathbf P$ equal to one below $\lambda$ in absolute value and zero above $2\lambda$, with one fixed rescaled profile. For $\lambda\ge1/R$ and the energy projection $Q_\lambda^H=\mathbf1_{[0,\lambda]}(H)$,
$$
       \|\mathcal L D_{e,\lambda}m(D)Q_\lambda^H\|
                         \le C(h^2\lambda+\eta) .                \tag{16}
$$
Apply (12) with $Y=Q_\lambda^H F$, $X=D_{e,\lambda}\mathcal L^*g$. The axial cutoff is a real convolution of uniformly bounded first norm, so again $X$ has cost at most $C\eta\|g\|_2$ by translation invariance. Both translation differences in (12) cost at most $Ch\lambda$ times the original input norms. Real duality proves (16), uniformly in the direction and in $0\le\phi\le1$. No variation of the Wilson lattice or interchange of a spectral cutoff with the Wilson limits is required.

## Combining intersecting axes

One can combine the measurements without assuming that their projections commute and without paying for the number of axes. Use any probability distribution of the measurements (13), with axes, ring radii, widths $\eta_i$ and thresholds $0<\alpha_i\le1$ allowed to vary, subject to
$$
                         \eta_i/\sqrt{\alpha_i}\le h^2/R .
$$
It suffices to take finite families with arbitrary probability weights. A measurable family, for example one obtained by rotating a fixed measurement, works by the same argument using the direct integral. Fix a smooth even function $0\le\psi\le1$ equal to one on $[-1/2,1/2]$ and zero outside $(-1,1)$. Put
$$
      W_i=\psi\big(\sqrt{B_i/\alpha_i}\big),\qquad
      S=\left(\int W_i^2\,d\pi(i)\right)^{1/2}.
$$
For the **single** residual $G=S F_0$, with $F_0=\chi(D)F$ as in (11), we have
$$
 \boxed{\displaystyle
       |L_h(F)-\mathcal J_h(G)|
                \le C h\|F\|\|(1-T_h)F\|,\qquad
       \|G\|^2=\int\|W_iF_0\|^2\,d\pi(i).}                      \tag{17}
$$
No regularity of $G$ under any translation is asserted.

First write $M_0=m(D)$ for a choice of $\phi$ as above. For each $i$, the subtracted part $X_i=(1-W_i^2)F_0$ is in the spectral range $B_i\ge\alpha_i/4$. Its translation difference along its own axis is at most $C\delta$ by commutation. Apply (12) with $Y=F_0$ as in (14). Thus
$$
             |(F_0,M_0(1-S^2)F_0)|
                     \le C(h N\delta+(h^2/R)N^2).              \tag{18}
$$

Next, $[M_0,W_i]$ has norm at most $C\eta_i/\sqrt{\alpha_i}$. Indeed, on the range space of $\mathcal L_i$ use the multiplier $M_i$ by $m(\sqrt{a_j^2+t^2})$ in coordinate $(j,t)$. The estimate
$$
                 \|\mathcal L_i M_0-M_i\mathcal L_i\|
                           \le C\eta_i
$$
follows by taking the adjoint, applying (7) at each offset $v$ in (13) and integrating. Specifically the error on $g$ at each offset before the common normalisation is bounded by $C\eta_i(\sum_{j,k}\|Q_j g_j(v+4k\eta_i)\|^2)^{1/2}$ by orthogonality. Cauchy–Schwarz does the remaining integral. For the self-adjoint block matrix $Z_i$ with lower off-diagonal entry $\mathcal L_i$, upper off-diagonal entry $\mathcal L_i^*$ and zero diagonal, the commutator with $\operatorname{diag}(M_0,M_i)$ has this same bound. Apply the Fourier formula for $\psi(Z_i/\sqrt{\alpha_i})$ on the complexification and integrate the unitary commutator estimate. The constant uses only the finite first absolute moment of the Fourier transform. Its upper diagonal block is $W_i$.

Finally let $W$ be the column operator with components $W_i$ in the probability direct integral, so $W^*W=S^2$. Write $\widehat M_0$ for the constant diagonal action of $M_0$ there. Then $\|W M_0-\widehat M_0 W\|\le C h^2/R$ and
$$
                  \|[S,M_0] S\|\le C' h^2/R .                   \tag{19}
$$
For the last step take the polar decomposition $W=U S$ and set $A=U^*(W M_0-\widehat M_0 W)$. With $X=[S,M_0]$ one has $S X+X S=S A-A^*S$. Consequently
$$
      X S=-A^* S+
              \int_0^\infty S e^{-tS}(A+A^*)S e^{-tS}\,dt .
$$
To verify, apply the anticommutator with $S$ to both sides and integrate the derivative. The difference has zero anticommutator and vanishes on the kernel of $S$, hence vanishes by conjugation on both sides by $e^{-tS}$ and passage to infinity. The integral has norm at most $\|A\|\|S\|$ by Cauchy–Schwarz and $\int_0^\infty S^2e^{-2tS}\,dt=S/2$. This proves (19) with no inverse at zero.

Together (18) and (19) compare $(F_0,M_0 F_0)$ with $(SF_0,M_0 SF_0)$ at the claimed cost. Take the supremum over $\phi$ and use the spatial estimate (2) of the spherical note. This proves (17).

The norm equality in (17) is an average. It does not identify a projection onto the common kernel. A single axis has a genuine kernel, for example energy columns of small balls far enough transversely from its entire cylinder by locality.

## Covering the sphere with three directions

This version uses the two signs of three axes, allows all six subtractions in full, and controls the average over the location of the interfaces. It permits arbitrarily many different widths and does not use a spectral threshold on $B$.

Choose three orthogonal coordinate axes. Index the six signed directions by $j$, write $e_j$ for the corresponding unit vector, and for a displacement $y$ let
$$
   C_j(y)=\{x: (x-y)\cdot e_j>\max_{e_k\perp e_j}|(x-y)\cdot e_k|\}.
$$
These regions cover space except for the ties. Average $y$ with normalised volume on $K=[-R/128,R/128]^3$. In region $j$ allow the same observations as in (11) around axis $e_j$ with **any** transverse radius $a\ge0$, restricted to cones with bases compactly inside $C_j(y)$. A single observation may be jointly generated on the entire allowed portion of its tube. Use all orthogonal sums $Q$ from pairwise strictly spacelike separated such tubes in that region at any common width $\eta<R/200$.

Take $X_j(y)=F_0-G_j(y)$ where $G_j(y)$ is the metric projection of $F_0$ onto the constraints $\|QG_j(y)\|\le(\eta/b)N$ for that region, $b=h^2/R$ and $N=\|P_{2R}F\|$. Write
$$
       G(y)=F_0-\sum_{j=1}^6 X_j(y),\qquad
       v(r)=\fint_K u_{G(y)}(r)\,dy .
$$
Then for **each** $y$ we have $\|G(y)\|\le N$ and
$$
     \|QG(y)\|\le(\eta/b)N
         \quad\text{for every allowed }Q\text{ in every region}.
$$
The comparison with the original input is
$$
 \boxed{\displaystyle
       \left|L_h(F)-\int_I[v(r)-A_h v(r)]_+\,dr\right|
                 \le C h\|F\|\|(1-T_h)F\| .}                    \tag{20}
$$
The positive part on the left is taken **after** averaging the squared correlations in $y$.

**Orthogonality and measurability.** As in (11), each $X_j(y)$ is a norm limit of sums in its region with cost $\sum_i\eta_i\|X_i\|\le bN$. These six vectors lie in mutually orthogonal real spaces. For observations reaching the sector edges, first translate each by a small positive distance in its own signed direction. This puts the translated sectors at positive separation across a bisecting plane, so differentiated locality applies even to the joint observations. Remove the shifts by strong continuity. The vectors satisfy $(F_0,X_j(y))\ge\|X_j(y)\|^2$ by metric projection. This proves both assertions for fixed $y$.

If $y_n\to y$, translation by $3|y_n-y|e_j$ puts the whole region $C_j(y)$ inside $C_j(y_n)$. The displacement translates the height labels and preserves the transverse radii and all pairwise separations. Thus every unit vector in a permitted range at $y$ is the norm limit of vectors in permitted ranges of the same width at $y_n$. For a weakly convergent sequence of constrained vectors at $y_n$, the weak limit is consequently constrained at $y$. Distances from any fixed input to the constraint set are lower semicontinuous by weak compactness of bounded balls. Their squares determine the metric projection by directional differentiation in the input, since the derivative of squared distance to a closed convex set is twice the residual. This gives strong measurability by separability.

**An integrated identity.** Fix $j$, write $U_t=U_{te_j}$ for spatial motion, $t_0=h/16$, and use $Z$ for this axis. Choose $g$ equal to $1/z$ for $|z|\ge R/12$ on the clamped interval, smoothly cut off at smaller heights, with the same bounds as in (9). Use the two bounded operators
$$
             M_0=m(D),\qquad B_0=(D M(D))g(Z).
$$
Their norms are bounded by $Ch$ and $Ch^2$ respectively. These operators are independent of $y$. For a vector $X=X_j(y)$ with $y\in K$ and arbitrary $Y$ we claim
$$
 \left|\int_0^{t_0}(U_tY,M_0 U_t X)\,dt
       -(U_{t_0}Y,B_0 U_{t_0}X)+(Y,B_0 X)\right|
                                      \le C h b N\|Y\| .        \tag{21}
$$
Indeed for every occupied tube the radius label during this motion is $l(t)=\sqrt{a^2+(z+t)^2}$. Whenever $l(t)\in I+[-h,h]$, its height is greater than $R/12$. To verify, choose a base point in the tube and region. At that point $x\cdot e_j\ge |x|/\sqrt3-2|y|$, and the initial height and radius errors are at most $\eta$ and $2\eta$ respectively. Use $l(t)\ge3R/8$, $|y|\le\sqrt3R/128$ and $t_0\le R/128$. Thus the reciprocal is valid wherever $M$ or $m$ contributes. Apply the scalar derivative calculation in (9) separately to the labels, keeping the two translated inputs on the operator side. Equations (7)–(8) cost at most $ChbN\|Y\|$ at the endpoints and $CbN\|Y\|$ in the integrand. The term from differentiating $l(t)/(z+t)$ is bounded in the integrand by $C(h^2/R)N\|Y\|$ using (8) on the sum, as in (12). Pass to the norm limit. No bound on $\|(U_t-1)X\|$ has been used.

**Moving the interface.** Put $Y_j(y)=2F_0-X_j(y)$. For either $A=M_0$ or $A=B_0$,
$$
 \left|\fint_K\!\big[(U_tY_j(y),A U_t X_j(y))-
                              (Y_j(y),A X_j(y))\big]\,dy\right|
     \le C\|A\|\left(N\delta+\frac tR N^2\right),\qquad
                    \delta=\|(1-T_h)F\| .                       \tag{22}
$$
Under $U_t$ the constraints for $j$ go exactly to the constraints for $j$ at $y+te_j$. The transverse coordinate is unchanged and the height label shifts by $t$. Use the same threshold $N$ for the two inputs. Metric projection and its residual are nonexpanding, so both translated vectors differ from their counterparts at $y+te_j$ by at most $C\delta$, using $\|(U_t-1)F_0\|\le C\delta$. Changing the integration cube back to $K$ costs the relative volume $Ct/R$. This proves (22). Applying it in (21) with $Y=Y_j(y)$, then dividing by $t_0$, bounds the absolute value of the averaged $(Y_j(y),M_0 X_j(y))$ by $C(hN\delta+bN^2)$.

**The mixed terms.** For $k\ne j$, $(X_k(y),M_0 X_j(y))$ is bounded in absolute value by $CbN^2$ at every $y$. In fact (7) replaces $M_0 X_j(y)$ by a sum with scalar coefficients $m(l(0))$ up to norm error $CbN$ on its approximants. Those sums still lie in the real energy space of region $j$ and hence are orthogonal to $X_k(y)$. Expanding the two quadratic forms gives
$$
 \left|(F_0,M_0F_0)-\fint_K(G(y),M_0G(y))\,dy\right|
                                          \le C(hN\delta+bN^2).
$$
The estimate is uniform in $0\le\phi\le1$. Since $bN^2\le ChN\delta$, taking the supremum gives (20) by the spatial bound on the original input.

The remaining term in (20) involves the full ball projection on $G(y)$. The constraints above control measurements in each region individually. They give no bound here on the optimum over joint observations extending across these regions or across different tubes inside one region. The comparison (S) for unrestricted inputs remains open.
