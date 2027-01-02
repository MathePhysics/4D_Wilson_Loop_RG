# The two-sided inequality on observations at the comparison scale

Use the [Gram prescription for the two crossing conditions](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) in one selected ergodic Wilson functional. The Hilbert space here is the cyclic vacuum sector. The allowed probes on a double cone are the bounded kernels of the construction assigned there, including their bounded weak closure. A cone for a probe can be displaced or tilted. Pairings, products and the scalar unitary transforms are the ones defined by the Gram rule. We use [the full two-sided Wilson reconstruction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L165) and the [quarter-turn identity (82)](../../../FACTORIALITY_4D.md#L1656). In particular there is no assumption of a probability representation of a Hermitian kernel on one row.

## Statement

Fix $R>0$. Let $s_n\downarrow0$, $0<d_n\le s_n$, $\sigma_n=d_n/s_n\to\sigma\in[0,1]$. Let $a_n$ be arbitrary admissible Hermitian kernels at $(R,d_n)$ and $v_n=a_n1-\omega(a_n)1$. Put
$$
        H_n=s_n H,\qquad
        b_\tau(E)=(1-e^{-\tau E})^{1/2},\qquad
        w_n=b_{\sigma_n}(H_n)v_n .
$$
Normalise $\|w_n\|\le1$. There is **no** bound required on $\|a_n\|$ or $\|v_n\|$.

Take a finite sum of products $Y_n$ of bounded probe kernels. Each factor is assigned within a cone of radius $C s_n$ about its own spatial centre at time zero. The centres can vary freely with $n$, even on or off the sphere. The number of terms, number of factors, their operator norms and $C$ are bounded along the sequence but otherwise arbitrary. Then
$$
 \limsup_n\left(
    |\langle Y_n1,T(s_n/2) w_n\rangle|^2-C_0\sigma\,\|Y_n1\|^2
          \right)\le0 .                                           \tag{1}
$$
The constant $C_0$ is numerical. The estimate is relative to the norm **after** summing, and all values of $\sigma$ use the same constant. Equivalently in a Hilbert limit the squared projection of $T(s_n/2)w_n$ on the closed complex span of all such probe vectors is at most $C_0\sigma$. In particular all these pairings vanish when $\sigma=0$.

This estimates the original two-sided columns on the probe span. At $\sigma=0$ it is a vanishing statement, with no asserted rate of approach in $n$. A norm estimate on the complement of the span does not follow from (1).

## The correlation spaces at separated centres

All Wilson cutoff, period and selection limits have been taken at each fixed geometry before entering this argument. Pass to a free ultralimit in $n$ and combine centres at bounded distance in units $s_n$. After finite grouping the distinct centres are separated by distances tending to infinity in those units. Commutation allows the factors of a group to be put together, preserving the internal order. On each group at bounded rescaled distance from the sphere recentre on the closest point of the sphere. Rotate its outward normal to the first coordinate. Groups at diverging signed distance can use any first coordinate. Thus the $j$th group has a chart
$$
       (t,x)\longmapsto(s_n t,\ x_{j,n}+s_n R_{j,n} x).
$$
All bounded regions in a chart fit in some fixed larger chart cone. The constants used for grouping may depend on the finite family.

In one chart take the closed Hilbert span of the vectors $B_n1$ of uniformly bounded chart-localised kernels, smoothed by fixed compact smooth averages in the chart translations and the boost in the first spatial direction. We can use the semidirect product of these motions and its Haar measure. Call this space $\mathcal H_j$. We use actual unitary actions in the chart, conjugating motions by the coordinate change. The smoothing gives strong continuity of the limiting motions by first-norm continuity of the averaging functions. The chart time generator $H^{(j)}$ and chart spatial momentum satisfy the forward cone. For instance the spectral measures of smoothed vectors have tight time frequencies by the bounded derivatives, their Fourier transforms converge to the matrix elements in the chart, and the closed cone contains every original spectral measure. The original time group has generator $H_n$ in the chart. The corresponding spatial signs are fixed consistently in every chart.

Here is a uniform small-frequency estimate that will also be used on products. For a Hermitian probe $B_n$ on a fixed finite union of chart cones of bounded scaled diameters, subtract its mean and let $u_n$ be its column. Then
$$
    \|\mathbf 1_{(0,l]}(H_n)u_n\|^2\le C l^2\|u_n\|^2
                                   \qquad (0<l\le1).             \tag{2}
$$
The constant here may depend on the union, independently of the relative positions. Use $H_n^{1/2}\widehat k(H_n)u_n$ with $k$ a smooth real even probability function of sufficiently small support about zero, so $|\widehat k|\ge1/2$ on $[0,1]$. The real part of its spatial autocorrelation in scaled units vanishes outside a union of balls of fixed radius about the differences of the centres. Indeed the two copies commute for all the required short time shifts there. Differentiate their real-order identity, as in [the local energy calculation](YM4_Scalar_Cancellation.md#the-local-energy-form). Its absolute value everywhere is bounded by $C\|u_n\|^2$. Fourier inversion bounds the density of the symmetrised spatial measure by this bound times the volume of that union. The cone then bounds $\int_{(0,l]} E\,d\mu_{u_n}(E)$ by $C l^3\|u_n\|^2$. Divide on dyadic intervals to get (2). For complex probes one can use their two Hermitian parts, with a constant times the squared operator norm in place of the last norm. In particular in $\mathcal H_j$ the only zero-energy vectors are multiples of the vacuum, by approximation. The same estimate gives
$$
    \int_{(0,l]} E^{-1}\,d\mu_{u_n}(E)\le C' l\|u_n\|^2           \tag{3}
$$
for the Hermitian probes, by a second dyadic sum. All formulas involving a negative power of energy omit the vacuum.

For a uniformly bounded family $B_n$ in a single fixed chart cone and a bounded product $D_n$ in the other charts, write $L_n$ for a time commutation margin in scaled units tending to infinity. The scalar
$$
     \omega(B_n e^{itH_n}D_n)-\omega(B_n)\omega(D_n)
$$
continues through $|t|<L_n$ by the reversed order. On either side its modulus is at most $C/|\operatorname{Im}t|$, using (2) on the centred column of $B_n$ or its adjoint and the heat multiplier. On the circle of radius $L_n/2$, multiplication by $1-4t^2/L_n^2$ gives a bound $C'/L_n$, also at the two real endpoints by continuity. Thus the scalar tends to zero at zero. Iterating, also on the products within each chart obtained in a Gram entry, gives factorisation over all distinct charts. This argument is uniform on fixed compact sets of independent chart motions.

Consequently products of the smoothed families give an isometry
$$
          \mathcal H_{\rm c}=\bigotimes_{j=1}^m\mathcal H_j
                      \longrightarrow \lim_{\mathcal U}\mathcal H .
$$
Let $P$ project onto its image. It reduces the common time translations and the limiting heats. On the tensor space their generator is $H_*=\sum_j H^{(j)}$. For the heat assertion use time smearing and spectral truncation on the dense products with uniform time derivatives. The same argument gives restriction of every bounded continuous function of the scaled energy vanishing at infinity. It also works for a uniformly convergent sequence of such functions. We use **independent** translations within the tensor representation, without assuming any independent motion of the original $a_n$.

## The real spaces in each chart

Write $W_+=\{x_1>|t|\}$ and $W_-=-W_+$. Let $L_+^{(j)}$ be the closed real span of Hermitian smoothed columns with a fixed chart assignment strictly inside $W_+$, allowing finite products inside that region before taking Hermitian parts. Define $L_-^{(j)}$ likewise. If $K_j$ denotes the chart boost generator and $J_j$ the reflected conjugation in the wedge identity, then
$$
      L_\pm^{(j)}=\operatorname{Fix}\big(J_j e^{\mp\pi K_j}\big).
                                                                    \tag{4}
$$
To see the inclusion apply (82) in the original translated and rotated frame at each $n$. The conjugation in that frame maps smoothed families into smoothed families, and its restriction gives $J_j$. On a bounded spectral cutoff of $K_j$ the identity passes by integrating the boost group against first-norm Fourier kernels. In detail multiply the original equality $e^{-\pi K}B_n1=J B_n1$ by $\chi(K)$ with $\chi$ smooth and compactly supported. The multipliers $\chi$ and $\chi e^{-\pi\,\cdot}$ have integrable inverse transforms and the boost orbits of the smoothed columns are uniformly continuous. Increase the cutoffs to conclude the domain statement and equality. The left side uses the opposite boost sign.

For equality the complex span is dense. Translates of any fixed localised smoothed column can be put strictly in the wedge on an open set of chart translations. Orthogonality to all these translates implies orthogonality to the original column by the forward spectrum. For example continue successively along four independent timelike directions from an open parallelepiped, using uniqueness from an interval of zero boundary values. Both Hermitian parts are available. The real span is boost invariant. Thus its complex span is a core for $J_j e^{-\pi K_j}$: apply smooth compact spectral cutoffs to Hilbert approximations and realise the cutoffs in graph norm by Fourier integration of the real boost orbits with complex coefficients. Then increase the cutoffs in graph norm. Taking $(1+J_j e^{-\pi K_j})/2$ on this core proves (4). The same proof with the other sign applies to the opposite wedge.

Let $L_\pm$ be the closed real spans in $\mathcal H_{\rm c}$ of products of the corresponding Hermitian wedge columns in all charts, including identities. The tensor conjugation $J_*=\bigotimes J_j$ and $K_*=\sum K_j$ give the same fixed-space formulas by the identical graph core proof: the complex spans are dense, the common boost leaves them invariant and the fixed-space identities hold on products. Hence
$$
               L_+^{\prime}=L_-,\qquad L_-^{\prime}=L_+,           \tag{5}
$$
where the prime denotes the real symplectic complement for $\operatorname{Im}\langle\cdot,\cdot\rangle$. Indeed the adjoint of the closed antilinear involution in (4) has the opposite sign in the exponential because $J_*K_*J_*=-K_*$. The fixed space of the adjoint is the symplectic complement, by writing its defining pairing on the complex span of the original fixed space.

## Using both crossing conditions

Let $D(x)=e^{ixP_*}$ translate each chart by $x$ along its own first spatial direction. This is a single group on the product space, with $|P_*|\le H_*$. Fix $0<\epsilon\le1$, use the same $k$ as in (2), supported in $(-1,1)$, and write
$$
     z_\epsilon=P\big(\sqrt{\sigma_n H_n}\,
                    \widehat k(\epsilon H_n)v_n\big)_{\mathcal U}.
$$
This is a bounded sequence for fixed $\epsilon$ because the multiplier on $w_n$ is
$$
       f_n(E)=\left(\frac{\sigma_n E}{1-e^{-\sigma_n E}}\right)^{1/2}
                        \widehat k(\epsilon E).
$$
It converges uniformly to $f(E)$ defined by replacing $\sigma_n$ by $\sigma$, with the ratio continued by one at zero. Indeed the square of the ratio factor is at most $1+E$, and convergence is uniform on compact intervals. Thus with $w=P(w_n)_{\mathcal U}$,
$$
       z_\epsilon=f(H_*)w,\qquad
       \|z_\epsilon\|^2\le C(1+\sigma/\epsilon)\|w\|^2 .           \tag{6}
$$
Both vectors are centred.

Take $a>\sigma+\epsilon$. On compactly contained probes in $D(a)W_+$ in each chart on the sphere, all assignments lie in the spacelike exterior of the enlarged ball of radius $R+d_n$, even after time displacement of size $\epsilon s_n$. In the notation for placements $D(a)W_+$ means $x_1>a+|t|$. Indeed uniformly on each compact chart set,
$$
   |x_{j,n}+s_nR_{j,n}x|=R+s_n x_1+O(s_n^2/R).
$$
The corresponding probes in $D(-a)W_-$ lie strictly in the smaller ball of radius $R-d_n$ with the same margin. Any chart escaping the layer lies entirely on one of the allowed sides on every fixed compact set. The two crossing conditions therefore give commutation with each displaced product. In particular for the product column $Y_n$ of these Hermitian probes, which is Hermitian at all sufficiently large indices, the pairing
$$
        \operatorname{Im}\langle \sqrt{\sigma_n}\,
                \widehat k(\epsilon H_n)v_n,Y_n\rangle=0
$$
vanishes. Here $Y_n$ denotes the column, not its kernel. This uses the scalar time transform with even averaging function, and applies also to finite real linear combinations. There is no uniform norm assumption on the vector in the first slot.

Let $Y$ be the limiting product column. Subtract the vacuum coefficient in the last slot. Move the missing $H_n^{-1/2}$ there. Equation (3) controls the part below $l$ in norm by $C\sqrt l$ uniformly in $n$, while above $L$ the cost is $O(L^{-1/2})$. Using continuous spectral cutoffs between those two energies therefore proves
$$
        \operatorname{Im}\langle z_\epsilon,H_*^{-1/2}Y\rangle=0
                   \quad\text{on the two product families}.     \tag{7}
$$
It is important to apply (3) only to the fixed probe families, never to $v_n$.

To pass to the closed real spaces in (5), let
$$
      R_\pm(\gamma)=1-\int_0^\infty
                       \gamma e^{-\gamma t} D(\pm t)\,dt,\qquad\gamma>0.
$$
These maps preserve $D(\pm a)L_\pm$ respectively, by translation into the same wedge. Their multipliers have modulus at most $\min(1,|P_*|/\gamma)$. In particular $H_*^{-1/2}R_\pm(\gamma)$ are bounded. Apply (7) first to the translated product probes and integrate. This is justified in the inverse norm since translations preserve that norm and the first-norm weight is integrable. Thus (7) holds with $R_\pm Y$ in place of $Y$ on the entire respective closed spaces. By (5),
$$
  y_+=H_*^{-1/2}R_+(\gamma)^*z_\epsilon\in D(a)L_-,
  \qquad
  y_-=H_*^{-1/2}R_-(\gamma)^*z_\epsilon\in D(-a)L_+ .
$$
For $x>2a$ the symplectic pairing of $y_+$ and $e^{itH_*}D(x)y_-$ vanishes for $|t|<x-2a$, by wedge separation on product generators and closure. Differentiating yields
$$
       \operatorname{Re}\langle R_+(\gamma)^*z_\epsilon,
                           D(x)R_-(\gamma)^*z_\epsilon\rangle=0 .
$$
Both $y_\pm$ have finite energy. The derivative is the pairing of their two energy square roots by spectral dominated convergence.

The kernel of $P_*$ is just the vacuum. Indeed under the common boosts the pair $(H_*,P_*)$ transforms as a two-dimensional energy and momentum. On every nonzero forward momentum the spatial coordinate of its boost vanishes for at most one rapidity. Integrating the norm squared of the zero-momentum projection of the boosted vector on any bounded rapidity interval therefore gives zero on the complement of zero energy, by the joint spectral measure. Continuity removes the averaging and (2) in each chart takes care of zero energy. Consequently $R_\pm(\gamma)^*z_\epsilon\to z_\epsilon$ as $\gamma\downarrow0$. By evenness and then $a\downarrow\sigma+\epsilon$ this proves
$$
    \operatorname{Re}\langle z_\epsilon,D(x)z_\epsilon\rangle=0
                         \qquad (|x|>2(\sigma+\epsilon)).         \tag{8}
$$
No imaginary part of this energy pairing has been set to zero.

## Concentration

The left side of (8) is the Fourier transform of the symmetrised $P_*$ measure. Its first norm is at most $4(\sigma+\epsilon)\|z_\epsilon\|^2$. Fourier inversion and the forward cone give
$$
     \|\mathbf 1_{[0,\lambda]}(H_*)z_\epsilon\|^2
          \le C(\sigma+\epsilon)\lambda\|z_\epsilon\|^2 .
$$
For $\sigma>0$ take $\epsilon=\sigma$. For $\lambda\le1/\sigma$ the multiplier in (6) is at least $1/2$ in modulus below $\lambda$. For larger $\lambda$ use the norm directly. When $\sigma=0$, send $\epsilon$ to zero at fixed $\lambda$ in (6). We have proved
$$
        \|\mathbf 1_{[0,\lambda]}(H_*)w\|^2
                      \le C\min(1,\sigma\lambda)\,\|w\|^2 .       \tag{9}
$$
In particular $w=0$ at $\sigma=0$. Integrating (9) against $e^{-\lambda}d\lambda$ proves the squared norm bound for $e^{-H_*/2}w$. This estimate holds for each finite choice of charts, with a common numerical constant.

## Removing the preliminary smoothing on probes

Let $p$ denote the projection off the kernel of $(e^{-H_n})_{\mathcal U}$ on the full Hilbert limit. All positive heats have the same support $p$ by taking positive powers. On its range they are strongly continuous at zero. The vector in (1) being probed lies in this range.

First consider a single chart column $B_n1$, without smoothing, with bounded kernel norm and fixed bounded scaled localisation. Its projection onto $p$ lies in the smoothed chart space in this chart's frame. To see this average over small chart time translations with a smooth compact approximate identity. The resulting column has uniformly bounded scaled energy derivative. The time averages converge, after the Hilbert limit, to the $p$ component as the averaging width goes to zero. This follows by applying continuous functions of $e^{-H_n}$, since each averaging multiplier vanishes at energy infinity. The averaged kernels remain uniformly bounded and localised in a fixed cone.

Here is the boost regularity needed for a further small group average at each fixed time smoothing. First use Hermitian parts, writing the averaged column as $\xi_n$. Put it in the right and left wedges with edges translated a fixed scaled distance in opposite directions. The two conjugated boost generators have opposite exponential domain bounds from (82), with norm at most $\|\xi_n\|$ at imaginary rapidity of magnitude $\pi$ in the respective directions. Consequently the first moment of the positive spectral part of one generator and of the negative part of the other is uniformly bounded. To avoid needing a common domain of the unbounded generators the following argument uses only the unitary groups. For small real $\theta$ their actions on $\xi_n$ differ in norm by $O(|\theta|)$, since both are the same centred boost followed by translations of size $O(|\theta|)$ in scaled units. The cone and the bounded time derivative give this estimate also on the boosted vectors at bounded rapidities.

Denote the scalar spectral measures by $\mu_n,\nu_n$, with the positive part controlled for $\mu_n$. The integrals of $\sin(tk)$ against their difference are $O(t)$ for small positive $t$. Average over $0<t<\theta$. The multiplier becomes $(1-\cos(\theta k))/(\theta k)$ with the sign of $k$. The two uncontrolled half-lines therefore contribute with the same sign to the difference. The two controlled contributions are $O(\theta)$ by the first moments. This bounds the mass on $1/\theta\le |k|\le2/\theta$ on each uncontrolled half-line by $C\theta$. Dyadic summation gives uniform tightness. Thus the translated boosts and also the centred boost act continuously at zero uniformly on these vectors. Translation continuity is already uniform. A further fixed small smooth group average now approximates the time average in norm uniformly. The argument for the two Hermitian parts uses the common norm bound. This proves the assertion for the unsmoothed probe.

For a product of unsmoothed families one can avoid all continuity assumptions on the product itself. Its pairing after a common fixed positive heat with a second such product factors in the limit into the product of the corresponding heated pairings in the separate charts. Indeed write the heat as the average of the time unitaries with the Poisson density $t_0/(\pi(t^2+t_0^2))$ for heat width $t_0$. On a fixed bounded time interval the difference of the time correlations from their factorisations tends uniformly to zero by the cluster proof above. Control the tails by the kernel bounds, and use the positive spectra to integrate the product of the individual correlations as the product of their heats **before** the ultralimit. Thus the projected product has exactly the Gram entries of the tensor product of the single projected columns, by decreasing the common heat to zero afterwards. This also holds against every smoothed product. Equality of these pairings and of the squared norms gives membership in the tensor image. This argument does not interchange an ultralimit and a time integral on discontinuous vectors.

Finally any fixed finite sum of products can be grouped in a single finite choice of charts as at the start. Its $p$ component belongs to the image just considered, so Cauchy–Schwarz and (9) prove (1) along the ultralimit. Taking a subsequence attaining a contrary upper limit would contradict that conclusion. Taking the closed span is legitimate because the bound is on the norm of the entire finite sum. All constants lost in proving (2), cluster convergence and smoothing disappear before the numerical estimate (9).
