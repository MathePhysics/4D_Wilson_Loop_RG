# Euclidean time differences observed through a spatial plane

Use the same selected Wilson correlations as in [the one-face construction](../10-Time-faces/YM4_Remote_Face.md). The observations here can depend on the cutoff, with **no bound on their number of links** in a fixed physical window. They can also use many times simultaneously. We show a width estimate directly in the Euclidean probability norm.

Let $\mathcal E$ be the completion for expectations of squared absolute values of bounded local lattice readings in the ordered limit. A reading is any family with a common supremum bound and support in a fixed bounded space-time box. Use the positive selectors below and a common ordered filter. The closed span for $|x_1-b|\le r$ will be denoted by $\mathcal W_{b,r}$ and its orthogonal projection by $P_{b,r}$. Arbitrarily large fixed extents are allowed in the other three coordinates. For $r=0$ take functions of the links in the plane. One can equivalently enlarge the ambient probability Hilbert space by the stationary chain below, keeping these same closed spans.

Write $V_t$ for translation of readings in Euclidean time. For a reflected column $v$ use its stationary row representative $v_0$ as specified below, with $v_t=V_t v_0$. If $v$ is supported on energies $0\le E\le\Lambda$ in the reflection norm, then for $a>0$
$$
 \boxed{\displaystyle
      \|P_{b,r}(v_a-2v_0+v_{-a})\|_{\mathcal E}^2
         \le C a\min(1,(r+a)\Lambda)\,\|H^{1/2}v\|^2.}            \tag{1}
$$
Initially use displacements in the common dense mesh. In particular the constant is independent of the centre. For $r>0$ the estimate uses all link functions supported in the indicated spatial interval, including arbitrary joint functions. We also obtain
$$
 \|P_{b,r}(v_a-2v_0+v_{-a})\|_{\mathcal E}^2
          \le C a\,\frac{r+a}{s}\,\|H^{1/2}w\|^2 ,
          \qquad v=T(s/2)w,\quad w\in\operatorname{Dom}H^{1/2}.  \tag{2}
$$
The estimates are on the original positive-time data after the RG and selector limits. No analytic continuation of an individual observed function at its own time is used.

## Reflection in the diagonal plane for bounded readings

The large-distance argument will use positivity in the spatial direction $x=x_1$ and in $x+t$, with $t$ the original Euclidean time. The latter requires some care on the periodic sequence. The diagonal time circle closes by a tangential shift. Dropping that shift as if the ordinary cubic measure were already a diagonal reflection square would be insufficient.

First work before selection. Use the [diagonal cuts](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3680) with coordinates $u=(x+t)/2$, $v=(x-t)/2$. In this proof the coordinate $v$ is unrelated to the input column. Use the **positive** factorisation of each crossing plaquette. The Wilson chord weight on the two paths between the intermediate corners is a positive constant times a real matrix heat kernel restricted at its ends to the group. Split the kernel at half time retaining the intermediate real matrix on the face. Reflection exchanges the two path arguments and fixes this extra variable. This factorisation is valid also without choosing temporal gauge. Together with the links in the plane this gives nonnegative transfer kernels with ordinary integration over face variables. The two-layer step $K$ from $u$ to $u+h$ is positive self-adjoint by the middle reflection. Its kernels are strictly positive off null sets. At fixed cutoff all logarithms used below are integrable, since the compact variables have bounded positive weights and the finitely many extra variables have heat densities with centres in a compact set.

Let $S$ be the physical period, $N=S/(2h)$ the number of diagonal steps and $D$ translation by $S/2$ in $v$ modulo its period $S$. The other spatial directions have period $S$. In unnormalised units the original mass is $Z_{\rm tw}=\operatorname{Tr}(D K^N)$, with $D^2=1$ and $D$ commuting with $K$. Write $Z_j^0=\operatorname{Tr}K^j$ and $\gamma=\log\|K\|$. Then
$$
 \big|\log Z_{\rm tw}-N\gamma\big|\le C S^3,\qquad
     0\le\log Z_j^0-j\gamma\le C S^3\quad(N/2\le j\le 2N).       \tag{3}
$$
Indeed $Z_{\rm tw}\le Z_N^0$. In $(x,t)$ the periods for $Z_j^0$ are $(jh,jh),(S,-S)$. For $j=N,N/L$ their untwisting in $x$ gives ordinary sides $jh,2S$ by adding an integral multiple of the first vector to the second. Removing the resulting unitary shift gives an upper bound by that rectangle. Its pressure differs from the original cubic pressure by $O(1/S)$ by the [pressure lemma](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2386). The volume ratio to the original cube is $j/N$. Thus $\log Z_j^0\le (j/N)\log Z_{\rm tw}+CS^3$ at both lengths. Use
$\log Z_N^0\le\log Z_{N/L}^0+(N-N/L)\gamma$ to get the lower bound on $\gamma$. The other bound and (3) follow by the norm bound and monotonicity of the excess over the linear part. All lengths used here are integral on late compatible meshes.

Normalise $K$ now to norm one and divide each mass by the corresponding power. Let $p$ be the normalised density of a diagonal face in the twisted law. Its successive marginals are the same by translation invariance. For $m<N/2$ use as reference $P_m$ the unnormalised $m$-step history with amplitudes $\sqrt p$ at its ends, as in the [one-face entropy calculation](../10-Time-faces/YM4_Remote_Face.md#a-reference-measure-with-two-free-ends). Write $h_m$ for the relative entropy of the actual marginal of this history against $P_m$. The closing kernel is $K^{N-m}(y,Dx)$ in normalised units. Spectral Cauchy and Jensen on the two ends, using invariance of $p$ under $D$, give
$$
     0\le h_m\le
       \log (Z_{N-m}^0 e^{-(N-m)\gamma})
          -\log (Z_{\rm tw}e^{-N\gamma})\le C S^3,
$$
where the displayed masses refer to their unnormalised values. Moreover $h_{km}\ge k h_m$ when $km<N/2$. To see this subtract the entropy against the law formed by concatenating $k$ copies of the actual marginal conditionally independently at their joining slices. The density relative to $P_{km}$ of that concatenation is the product of the $k$ individual densities relative to $P_m$. Taking its logarithm in the actual law gives $k h_m$. Hence $h_m\le C(m/N)S^3$ for $m\le N/4$.

Glue two $m$-step histories independently given the diagonal face at zero and reflect one. This probability $Q$ is reflection positive there. Each half has the ordinary marginal by the coordinate reflection symmetry of the original cube. Its entropy against the free-ended reference on $2m$ steps is $2h_m=O(S^2)$ at fixed physical width. We show that $Q$ and the original measure agree in the local total variation limit. Extra face variables can be integrated out for this assertion.

### Arrays in the diagonal direction

Here are details for the exponential estimate replacing (5) in the one-face proof. Place a bounded packet well inside a diagonal interval $0<u<b$, at $u=b/L,\ v=0$ relative to its lower face, with $b$ a sufficiently large power of $L$ in the physical units of the construction. Repeat by $2b$ in $v$ and in the other two spatial coordinates, giving $M=(S/(2b))^3$ copies. Translate the interval and enlarge the two histories as needed. For a real insertion $A$ in the packet and $\lambda>0$ use $e^{\lambda\sum_i A_i}$. Trace Hölder as in the one-face proof bounds its integral against the reference by the Schatten $p_0=S/b$ norm of this interval kernel. Its $p_0$-th power repeats the reflected intervals on diagonal periods $(S,S),(S,-S)$. The centres in the $(x,t)$ coordinates are
$$
        (\pm b/L+2kb+2jb,\ \pm b/L+2kb-2jb)
$$
with matching signs, up to a common translation. Thus the whole array stays away from the planes $x=0\bmod S$. The periods can be written $(S,S),(0,2S)$. Cut in $x$ at zero and use Cauchy–Schwarz for the closing unitary, or trace Hölder on the two half intervals, with a cut also at $S/2$. These cuts avoid all packets since $S/(2b)$ is integral. This bounds the unnormalised integral by the geometric mean of the two reflected ordinary integrals of sides $S,2S,S,S$.

For each ordinary integral apply the mixed axial chessboard inequality. The packets lie in separate axial cells of side $b/L^2$ after choosing a common origin offset, with arbitrarily large margins compared to the packet size by first taking $b$ large. Indeed their $(x,t)$ projections are on the indicated grid, and both its sign classes have the same residue modulo the cell width. Each reflection is just a signed permutation of the coordinates. One can place the packet at the required central subcell corner by the common offset. The cells across the new mirror remain separated by the stated clearances. The reflected counts, averaged over the two halves, are exactly $M p_0$. Restoring the normalisation costs at most $\exp(C_b S^2)$ **after the $p_0$-th root**, since the ordinary rectangle has twice the original volume and (3) compares its log mass with $2N\gamma$ to $O(S^3)$. We obtain
$$
 \int e^{\lambda\sum_i A_i}\,dP_{2m}
      \le \exp(C_b S^2)\ \max_{\sigma}
                       \mathcal N_\sigma(e^{\lambda A})^{M}.     \tag{4}
$$
Here $\mathcal N_\sigma$ ranges over the ordinary axial chessboard roots for the finitely many placements and reflections just used. Rectangular shortening works as on the cube, since all side counts are even and the pressure bound is the same. In particular the [bounded packet difference bound](../10-Time-faces/YM4_Remote_Face.md#continuation-through-the-near-face) holds for each root in any fixed displacement direction, including the diagonal by the joint estimate.

Apply the variational entropy inequality at fixed $\lambda$ and then send $\lambda$ to zero as in (6)–(7) of the one-face proof. The error divided by $M$ tends to zero. Thus in any ordered limit the difference from the ordinary expectation of a translated bounded local reading is real analytic in its diagonal displacement. It is zero when the entire reading lies inside one half, so it vanishes at zero. This proves local total variation convergence by choosing the bounded readings along the sequence. In particular the **original** limiting expectations are reflection positive for the diagonal, on arbitrary bounded compact readings in a strict half-space. The assertion for the opposite diagonal follows by a sign change.

## Selection and the probability space

One can use a single positive selector symmetric in the needed planes. In the finite group of signed coordinate permutations take the orbit of an integer direction in a strict chamber, with nonzero, pairwise different absolute coordinates. Put a copy of the [positive bounded selector](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state) far out on each ray, using the corresponding signed permutation on the entire packet. In one chamber average the bounded restarts of a real $G$ over $k$ centres at distinct positive multiples of this direction times the separation, then take $\delta$ plus the square. Choose the offsets as even multiples of the comparison cell and position the packet in its cell, carrying the entire cell with the signed permutations. Take the product over chambers. Each mirror splits the product into a positive half and its reflection. The selector functions are bounded above and below at fixed parameters, and the supports are in fixed boxes before the cutoff and period limits. Thus the diagonal result applies before taking any selector limits. Ordinary spatial and temporal reflections require no change of periods.

The distinct-copy expansion for the selected Gram entries gives the weight $(\delta+|D_G(\xi)|^2)^{m_0}$, with $m_0$ the orbit size. Use power $2m_0$ in the uniform approximation of the concentrating functions in [the ergodic construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). Repeated indices in any square cost $O(1/k)$ at fixed restart and bound. Distinct packets have the reflected restart replacement estimate, one packet at a time in the mixed array. The central packet can use its own time interval, since all ray positions are far from time zero. Indeed in time Hölder one can treat that occupied interval separately, without moving any of the distant occupied intervals, since the remaining empty lengths have normalised factors one. The central time cell may be translated to put the packet at its centre and the distant ones retain the common spatial grid. The leading displacement vectors are distinct, so one Euclidean axis separates their time projections after rotation in the continuum. Separation gives the product of the vacuum functions since spatial translations fix the zero-energy subspace. The component functions are invariant under the coordinate permutations and reflections of the lists.

For translation invariance no averaging of the whole orbit over independent four-dimensional displacements is needed. Each **single ray average** $Z$ and its translate by any fixed bounded displacement have a difference tending to zero in every fixed finite even moment of the original periodic law. Indeed expand that moment. Repeated indices cost $O(1/k)$ at fixed depth and bound. Distinct indices on this ray occupy disjoint time intervals since the time component is nonzero. Each interval can now have its own displacement. Apply trace Hölder in time first and translate each interval in space for its own transverse bound, as in the [selector shift argument](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1936). The divided terms in the expansion have identical separated limits, and the restart errors go to zero with depth. This also bounds each fixed moment of $Z$ before concentration. Hölder and telescoping give translation invariance of the positive products in second norm, including just the upper factors. Take the limits through depth before concentration. For (14) of the one-face proof at any fixed bounded input this second-norm estimate suffices by conditional contraction, since the joint bounded selector moments in the chain agree with the periodic ones at fixed parameters. Pass to the divided inputs last by the restart approximation. This proves the required covariance and invariance also for arbitrary bounded local families.

For definiteness take the common translation group in each coordinate to be $2u_* \mathbb Z[1/L]$, where $u_*$ is the length unit. Reflections and translations by half these amounts can also be used on the lattice. Time and spatial translations on the probability space of arbitrary readings may have a discontinuous part. We keep it when taking projections.

There is a convenient simultaneous ambient space. Take the probability Hilbert ultraproduct of the stationary chains of [(13)](../10-Time-faces/YM4_Remote_Face.md#choice-of-a-transition), with the original conditional auxiliary links of each step. Embed a bounded local reading $B$ as $B\,\omega_{0,n}(X_0)$, where $\omega_{0,n}=v_g/\|v_g\|_{L^2(p)}$ is the selected positive unit representative. This gives exactly $\mathcal E$ on taking closed spans. In fact the two exterior weights on any fixed time window can be displaced to its endpoints by the selector averages. Their conditional means are the displaced copies of $\omega_{0,n}$. They differ from the weight on $X_0$ in second norm by a quantity tending to zero, since the squared difference for displacement $k$ steps is $2\langle\omega_{0,n},(1-\mathsf P^k)\omega_{0,n}\rangle$ and the selector has a receding heat margin. Hence the product of weights can be replaced in first norm. Now use local total variation on that window at each fixed selector stage. This argument also proves equivariance for fixed translations, using the spatial selector averages in the spatial directions. Discrete translations act on the ambient space by the rounded lattice translations, exact on the chosen dense mesh at late cutoffs.

The row representative $v_0$ is the image of $v$ from [(14)](../10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup) evaluated at time zero of the stationary chain. It need not be assumed to be in $\mathcal E$. Its temporal covariance is
$$
                \langle v_0,V_t v_0\rangle
                       =\langle v,T(|t|)v\rangle .               \tag{5}
$$
Its spatial translations represent those of $v$, by the common selector displacement and the restart approximation. Hence it is in the continuous part for these translations. The projections $P_{b,r}$ refer to the closed spans of compact readings defined at the start, on this ambient space. They commute with the original time translations and preserve their continuous part.

## Transmission between two parallel observation regions

If the spatial intervals of two such regions have distance $\ell>0$, then on temporal frequencies $|\omega|\ge\lambda$ in the continuous part,
$$
                        \|P_{b,r}P_{b',r'}\|
                                 \le e^{-c\lambda\ell}.           \tag{6}
$$
Here $c>0$ is numerical. The uniformity in the sizes of the packets along the planes is important.

To prove it, form the reflection space in $x$ for **all** bounded compact readings on the positive side. One may include the $x=0$ links by the original axial reflection. For any reading $B$ on that side its reflection norm is at most its probability norm by Cauchy–Schwarz. Positive $x$ translations are symmetric contractions. Indeed symmetry follows by reflection, and iteration of Cauchy–Schwarz up to translation by $2^k r$ bounds the translated norm by the original one in the limit since the probability norms are bounded. Positivity follows by splitting the displacement in half. These arguments apply also in the diagonal reflection space for strictly positive supports and positive translations along $(1,1)$. On the dense mesh each semigroup is a family of positive powers of one contraction by uniqueness of the positive roots. A kernel of the contraction is killed at every positive displacement. On its complementary subspace the powers are $e^{-rH_x}$ for the axial semigroup and analogously in the diagonal direction.

We claim that on the surviving $x$-reflection space translations parallel to the plane in the $t$ direction are continuous and their frequency satisfies $H_x\ge c|\omega|$. Take $B$ bounded of fixed compact support and consider
$$
       h_R(t)=\langle[B],e^{-R H_x}V_t[B]\rangle
$$
using the positive power notation also before removal of its kernel. This is the ordinary expectation of the reflected packet paired with the other packet translated by $(R,t)$. For $R$ much larger than the whole packet diameter and its distance from the origin, $h_R$ extends to $|t|<c_0 R$ with modulus at most $C\|B\|_\infty^2$, with numerical constants. In detail, vary the second packet by $u(1,0)+w(1,1)$ in the $(x,t)$ coordinates on a box $|u|,|w|<R/32$. Holding the other variable fixed on the real mesh, the two supports can be put on opposite sides of the corresponding axial or diagonal plane, retaining a positive translation gap at least $R/16$ in that variable. Translate the entire pair first to put the chosen plane through zero. This gives a holomorphic contraction bound in that variable on a disc of fixed radius times $R$, using the positive powers above. Norms of both end vectors are bounded by $\|B\|_\infty$, also for reflected orientations. The uniform separate bounds give joint continuation on a smaller box. After rescaling, Cauchy first gives equicontinuity on the dense real mesh. The tensor Chebyshev coefficient with indices $k,j$ then has bound $C\|B\|_\infty^2 e^{-c_1\max(k,j)}$ by estimating in the larger index. Sum on smaller ellipses and use $(u,w)=(-t,t)$. The lower threshold on $R$ can depend on $B$, whereas $C,c_0$ do not.

Continuity at zero gives temporal continuity on $e^{-R H_x/2}[B]$. Bounded spectral truncation in $H_x$ removes that factor on the surviving part of $[B]$, and density gives continuity on the entire surviving space. Write $d\sigma_B(E,\omega)$ for the joint measure there. Positivity and the disc bound imply
$$
             \int e^{-R E}\cosh(cR\omega)\,d\sigma_B
                           \le C'\|B\|_\infty^2
$$
for $c<c_0/2$. Indeed Fatou on the even difference quotients with multiplier $|e^{ih\omega}-1|^{2k}/h^{2k}$ bounds each even moment by the corresponding Cauchy bound. Sum the nonnegative series. Sending $R$ to infinity excludes $E<c|\omega|$. The result passes to the whole surviving space by density.

For two arbitrary compact readings in the separated regions, express their ordinary pairing across the gap as an $x$-reflection pairing with a positive power of length arbitrarily close to $\ell$. This uses just the two supports on opposite sides. The end maps into the reflection space are contractions for the probability norm, intertwining time translations (with the harmless frequency reversal for conjugation). On the continuous part this also intertwines the frequency cutoffs, by approximation with temporal convolutions. Equivalently first extend the contractions on the dense mesh and then restrict to continuous vectors. The spectral estimate proves (6) by passing to closed spans. No expansion of a joint function as a sum over the links within either region is necessary.

## The second difference

Take $m$ parallel translates of the interval of radius $r$ by $j l$, $0\le j<m$, with $l$ in the dense group. On temporal frequencies $|\omega|\ge\lambda>0$, the squared norm of the analysis map $g\mapsto (P_{b+jl,r}g)_j$ is bounded by the row sum of the matrix of products of the projections. By (6) this is at most
$$
                      C(1+r/l+1/(\lambda l)).
$$
Indeed there are $O(1+r/l)$ possible overlaps, and afterwards the bounds decrease geometrically. Now suppose in addition $g$ has $x$ frequency at most $\Lambda$ in modulus. Choose $ml$ between $1/(2\Lambda)$ and $1/\Lambda$. Each
$\|P_{b+jl,r}U_{jl}g\|$ is $\|P_{b,r}g\|$ by covariance, with $U$ denoting the spatial translation. In the direct sum expand $U_{jl}g$ in powers of $jl$. The $k$-th coefficient vector before the scalar factor $(jl)^k/k!$ has norm at most $\Lambda^k\|g\|$ and the same temporal frequencies. Summing gives a factor at most $e$. Divide the squared bound by $m$ and send $m\to\infty$ to get
$$
         \|P_{b,r}g\|^2
               \le C\min(1,\Lambda(r+1/\lambda))\,\|g\|^2.       \tag{7}
$$
This argument requires no measurability of a continuously varying family of microscopic walls.

By (5), if $\mu_v$ is the original heat spectral measure of $v$, the Euclidean time frequency measure of $v_0$ off zero is
$$
      d\nu_v(\omega)=\int_{E>0}\frac{E}{\pi(E^2+\omega^2)}
                                        \,d\mu_v(E)\,d\omega .
$$
This is Fourier inversion of the single decaying exponential. In particular the density is at most $\|H^{1/2}v\|^2/(\pi\omega^2)$. The squared second-difference multiplier is at most $C\min(1,a^4\omega^4)$ and kills the atom at zero. The forward cone bound of the Wilson reconstruction gives the required spatial frequency bound on $v_0$. Apply (7) on dyadic bands of $|\omega|$ and add squares, since the projections commute with temporal frequency projections. Use
$$
  \int_0^\infty \min(1,a^4\omega^4)\omega^{-2}\,d\omega=O(a),
  \qquad
  \int_0^\infty \min(1,a^4\omega^4)\omega^{-3}\,d\omega=O(a^2).
$$
This proves (1), including the version without the factor $(r+a)\Lambda$ by contraction. For (2) sum (1) in norm over $E\in(\Lambda/2,\Lambda]$, with $\Lambda=2^k/s$, $k\in\mathbb Z$. Cauchy–Schwarz costs $\sum \Lambda e^{-s\Lambda/2}\le C/s$. The second difference avoids the small-frequency logarithm of a first difference.

In particular the projection onto all bounded observations of one spatial plane, divided by $\sqrt a$ after taking the second difference, tends to zero on every $\operatorname{Dom}H^{1/2}$ input. First use the band estimate and then the uniform bound without the spatial gain. The proof gives a bound for a projection onto a single interval in the spatial coordinate. One cannot sum these projections to handle an arbitrary function of observations around the sphere.

## Products and arbitrary linear combinations around a sphere

The [joint observation argument](../10-Time-faces/YM4_Joint_Observations.md) and its [extension by displacing the times](YM4_Separate_Times.md) remove the product expansion for arbitrary strictly positive clearance. They use the independent shifts and the displacement count below.

Use the Euclidean second moment and write $f_t=V_t f$ for a one-time reading. Define its temporal energy by
$$
             e(f)=\lim_{a\downarrow0}
                 \frac{\mathbb E |f_a-f_0|^2}{2a}.
$$
Use a cubic grid of spacing $l\le d$ in the dense mesh. Take any finite set of distinct cubes meeting $\{x: ||x|-R|\le d\}$, $0<d<R/10$. In each cube use bounded one-time readings of its spatial links with a strictly positive margin to its faces. These can be arbitrary uniformly bounded lattice families, with $L^2$ continuity under Euclidean time translations in the limit. The same proof works for bounded readings in the corresponding closed spans with this continuity. Consider
$$
                    w=\sum_\alpha c_\alpha\prod_i f_{i,\alpha}.  \tag{8}
$$
Here $i$ labels cubes, $1$ is allowed, and coefficients are complex. Only **the whole $w$** is required to have finite temporal energy. No moment of the individual heat spectra is required.

Write $\mu_w$ for its stationary heat measure. Then for every $\lambda>0$,
$$
 \boxed{\displaystyle
       \int_{0<E\le\lambda} E\,d\mu_w(E)
           \le C\min(1,d\lambda)\int E\,d\mu_w(E) .}             \tag{9}
$$
There is no dependence on the grid size, minimum clearance, number of terms or sum of absolute coefficients. In particular
$$
              \|(T(s)-T(2s))w\|^2\le C d\, e(w),\qquad s\ge d.   \tag{10}
$$
Here the heat on a general row reading is the stationary heat on its continuous part. On a Wilson column it is the original heat.

For one-time readings (5) holds with their stationary heat measure. This follows by putting the two selected unit weights at the two observation times. Temporal continuity excludes a component killed at every strictly positive time. Hence $e(f)=\int E\,d\mu_f(E)$ by monotone convergence, allowing infinity. The spatial band bound $|p_j|\le C E$ holds for bounded continuous one-time readings. Indeed use the large-distance reflection argument with the original time as reflection axis and the $j$-th spatial direction as tangential displacement. The one-time embedding intertwines spatial translations and preserves the heat pairings, so the same band bound holds on the stationary row. Equivalently take all spatial translates in (5) and use uniqueness of the Laplace transform.

### Reversing the times on one side of a grid plane

Suppose $A,B$ are continuous under Euclidean time translations, supported at times $[-b,b]$ on opposite sides of a spatial plane with gap $\ell>0$, and both odd under reflection of the time coordinates about zero. We use linear time reflection on the readings, separating off the complex conjugation in the scalar product. Reflection positivity in the **original time** implies
$$
                  \langle A,V_t A\rangle\le0\quad(|t|>2b).
$$
Indeed reflect at the midpoint between the two positions and use the odd sign. This works for complex $A$ as well and first on the mesh, then by continuity. For the temporal frequency projection $Q^{\mathrm{time}}_{\le\lambda}$ onto $|\omega|\le\lambda$,
$$
        \|Q^{\mathrm{time}}_{\le\lambda}A\|^2
               \le C\min(1,b\lambda)\|A\|^2 .
$$
Average $V_t A$ for $0<t<1/\lambda$. Its multiplier is bounded below in modulus on this band. In the squared norm only $|t-t'|\le2b$ is needed for an upper bound. The same holds for $B$. Summing (6) on dyadic temporal frequency bands gives
$$
          |\langle A,B\rangle|
                \le C(b/\ell)\,\|A\|\,\|B\| .                    \tag{11}
$$
The band starting at $\lambda$ costs at most $C b\lambda e^{-c\ell\lambda}$ times the two norms. There is no atom at zero by the preceding bound. Membership in the closed observation regions for this use of (6) follows by enclosing the bounded spatial supports in the respective intervals of the normal coordinate.

Take any **fixed** finite product, allowing conjugates, of the bounded readings at times $a t_j$, $t_j$ fixed real numbers. All products at nonmesh times mean the $L^2$ limits of the corresponding products on the mesh, which exist by boundedness and temporal continuity. Reflect just the times on one side of a grid plane. The change of expectation is
$$
                               o(a) \quad (a\downarrow0).        \tag{12}
$$
In fact collect the readings into the left and right products $A,B$. Decompose each into even and odd parts at the origin. The mixed parities drop out by reflection, and the change is twice the expectation of the odd parts multiplied together, up to sign. Each odd part tends to zero in second norm by continuity. Apply (11) with $b=a\max_j|t_j|$ and the positive clearance of the fixed finite family. The same argument works if there are several times at the same cube. There is no requirement of a bound on a difference divided by $a$ for an individual factor.

### Independent shifts of every occupied cube

In (12) one may add $a u_i$ to all times at cube $i$ **independently for the different cubes**, for any fixed real $u_i$, still at cost $o(a)$ in the expectation. Here is the argument. On the finite union of cubes in the product, let $\mathscr S$ be the finite group of sign vectors generated by the grid-plane reversals. Each pair of different cubes is separated by some such plane. The coordinate characters $\sigma\mapsto\sigma_i$ of $\mathscr S$ are consequently distinct, so
$$
             \frac1{|\mathscr S|}
                      \sum_{\sigma\in\mathscr S}\sigma_i\sigma_j
                                      =\mathbf1_{i=j}.
$$
Conjugate a common time translation by any of the reversals in $\mathscr S$. The result adds $a u\sigma_i$ at cube $i$ with cost $o(a)$, using exact common translation invariance. The displayed identity writes a translation of one cube alone as a finite composition of these moves. All intervening times remain $O(a)$ for the fixed expression. This proves the independent shift assertion. It does not require that a single reversal distinguish one cube from all the others.

### Splitting the energy without differentiating the individual readings

Extend the grid over all space, and label its cubes by $\mathbb Z^3$. For $b\in l\mathbb Z^3$ put $w_b=U_b w$. For a finitely supported vector of real numbers $u$ indexed by the cubes, write $[w_b]_{a u}$ for (8) with the translated sites read at their respective times $a u_i$. Form the following vectors in the Euclidean probability space:
$$
              Z_{b,u}^{(a)}=
           \frac{[w_b]_{a(u+1)}-[w_b]_{au}}{\sqrt{2a}} .
$$
Here $1$ adds a unit to the time parameter on the entire finite support of $w_b$. For every fixed $b,u$ their norms squared tend to $e(w)$ by the independent shift assertion applied to the expanded square. Its error $o(a)$ is precisely what is needed before dividing by $2a$.

Use integer $u$ for the remainder of the argument. Extract a common subsequence of the Gram entries of these countably many vectors as $a\downarrow0$. Denote the resulting Hilbert space vectors by $Z_{b,u}$. They have three properties.

1. Simultaneous addition of any integer profile to the two indices $u,u'$ in a Gram entry leaves it unchanged. Apply the independent shift assertion to the finite union of the translated cubes in that entry. Thus addition at cube $i$ gives a unitary $S_i$ on the closed span. The $S_i$ commute.
2. Grid translations act by unitaries $L_b$ moving both the cube indices and their time profiles. In particular $L_b Z_{0,0}=Z_{b,0}$ and $L_b S_i L_b^*=S_{i+b/l}$.
3. The squared norm of $\sum_{k=0}^{n-1} S_I^k Z_{0,0}$ is $n e(w)$, where $I$ is the finite set of original cubes and $S_I=\prod_{i\in I} S_i$. The sum telescopes before the limit to the increment of $w$ over time $na$ divided by $\sqrt{2a}$.

Let $P_i$ be the projection onto the fixed vectors of $S_i$. These commute, for example by the mean ergodic theorem. Outside $I$, $P_i Z_{0,0}=Z_{0,0}$. The component fixed by every $S_i$ inside $I$ is zero, since its squared norm is at most $e(w)/n$ by property 3. Therefore
$$
       Z_{0,0}=\sum_{\emptyset\ne J\subset I}Z_J,\qquad
       Z_J=\prod_{i\in J}(1-P_i)\prod_{i\in I\setminus J}P_i\, Z_{0,0} .
$$
These are orthogonal. A translated component $L_b Z_J$ pairs only with the component labelled by $J+b/l$, as every other label differs in some fixed-vector projection. In each nonempty label take its lexicographically first cube. This choice commutes with translations. Group the components by that cube and call their squared norms $e_i$. It follows, using (5) for the increment Gram entries, that
$$
       \sum_i e_i=e(w),\qquad
       |\langle H^{1/2}w,U_b H^{1/2}w\rangle|
                    \le\sum_{x_i=x_j+b}\sqrt{e_i e_j}.            \tag{13}
$$
Here $x_i$ denotes the centre of the cube. Indeed before taking the limit the pairing on the left uses $(1-T(a))/a$ and the spatial translation. This establishes (13) for the full energy including cancellations between the terms of (8). There is no assumption that a simultaneous change of several cells has negligible energy.

### Arbitrary cutoff-dependent readings as factors

Temporal continuity of the separate factors in (8) can in fact be removed. Assume just that they are uniformly bounded spatial readings at time zero with the same margins as before, and the whole sum of products is of finite temporal energy.

First (11) is still valid on the dense mesh for bounded readings without temporal continuity. In the spatial reflection pairing across the positive gap, only the temporally continuous part contributes. Indeed the map of each side into the surviving spatial reflection space is a contraction intertwining the mesh translations, and the target is continuous, as proved before (6). Its adjoint has continuous range, so the original map kills the orthogonal complement of the continuous part. For the small-frequency estimate of an odd reading before (11), use an average at $m$ equally spaced mesh times spanning a length between $1/(2\lambda)$ and $1/\lambda$. The norm squared is at most $C(b\lambda+1/m)\|A\|^2$ by the same sign argument, and the multiplier on the continuous low frequencies is bounded below. Send $m$ to infinity. This proves the claim without any pathwise continuity.

Consequently (12) is available with error $O(a)$ in place of $o(a)$ for arbitrary bounded factors, uniformly for all time parameters in a fixed bounded range on the scaled mesh. The same holds for independent shifts, taking the desired shifts in $|\mathscr S|$ times the mesh to allow division in the sign identity. Write $W(u)$ for (8) read at the actual displaced times $u_i$. We claim
$$
          \|W(u)-W(0)\|^2=O_w(a)
              \quad\left(\max_i|u_i|\le a\right) .               \tag{15}
$$
Use a fixed finite sum of sign profiles $\sigma$ with scalar shifts $h$ of size $O(a)$ to reach $u$. In each successive squared increment $\|W(y+h\sigma)-W(y)\|^2$, first remove the common profile $y$ from both copies by the independent shifts and then reverse the signs to get $\|w_h-w_0\|^2$, up to $O_w(a)$. For these intermediate steps simply restrict $u$ to $|\mathscr S|^2$ times the mesh. The remaining norm is $O_w(a)$ by the assumption on the whole $w$. Triangle inequality over a fixed finite number of increments proves (15) on this still dense subgroup, which suffices.

For each bounded reading $f$ at one time, average $f_t$ over an increasing number of distinct times in this subgroup approaching zero, symmetrically about zero. The averages converge in second norm to a bounded time-even vector $f^{\rm c}$ continuous under temporal translations. Indeed on the stationary row split off the kernel of one fixed positive heat step. All nonzero translates of that component at distinct times are mutually orthogonal by (5) and positivity of the mesh roots. Their average thus tends to zero. On the remaining part the heat is continuous down to zero, so the translated vectors converge in norm. In particular the limit remains a row vector. It is in the closed span of measurements in every temporal enlargement of the same spatial cube.

Average (15) **independently in every coordinate**. This replaces each factor of (8) by its own time average, since there is only one factor per cube in each term. Uniform boundedness and convergence in second norm show that the resulting sum with $f^{\rm c}_{i,\alpha}$ in place of $f_{i,\alpha}$ equals $w$ exactly. For these factors the proof of (12) works by limits from arbitrarily narrow temporal enlargements, using their time reflection symmetry. Thus (9), (10) and (14) hold with no separate regularity of any factor.

### Index sums growing with the cutoff

The argument permits one further class of joint readings in (9), (10) and (14). For a fixed grid take a finite graph on the occupied cubes, allowing several edges between different vertices. At each end of an edge use paired dual finite-dimensional Hilbert spaces. Their dimensions may tend to infinity with the cutoff and the period. In cube $i$ take a bounded reading $A_i$ with values in the Hilbert tensor product of its end spaces. Contract all the paired indices to obtain a scalar reading. Finite sums of these contractions are allowed. Require a uniform bound on the Hilbert norm of the array at each vertex at fixed expression. No such bound enters the final constants. For example, one may use $\sum_{j=1}^{m_K} f_j(X_I)g_j(X_J)$ for two cubes if the two pointwise sums of squared moduli are bounded, with no bound on $m_K$.

Here are details ensuring uniformity in the index ranges. Contracting two arrays over all their common edges has Hilbert norm bounded by the product of their Hilbert norms by Cauchy–Schwarz. Merge vertices successively this way, including a tensor product for disconnected pieces. This proves the same bound for any partial contraction with the outgoing indices retained. In a Gram entry take separate copies of the edge labels for the two expressions. After grouping by an axial plane the integrand is a Hilbert pairing of two arrays on the respective sides. Taking two copies at one cube just uses a tensor product there.

Both (6) and (11) hold for Hilbert-valued readings even with dimensions varying in the ordered limit. For this assertion use the completion of bounded vector readings with the integrated Hilbert inner product. Reflection positivity at the cutoff follows componentwise. For the diagonal apply the total variation comparison to the **single scalar inner product** of the reflected and unreflected arrays, bounded by the pointwise Hilbert norm bounds. Thus positivity passes at varying dimension, as do translation invariance and the contraction estimates. The two-direction continuation uses only these contractions and the bound on the end vectors. The sign of the displaced odd pairing and the frequency estimate then apply in this Hilbert space with the original constants. This avoids summing cutoff-dependent scalar estimates after the limits.

Consequently each expectation with a plane reversal changes by $O(a)$ on the mesh, by (11) on the two partial contractions. The same is true of the expanded squared increments in (15), with fixed constants depending on the arrays only through their bounds. The proof of (15) now applies. Average independently at the vertices as in that proof. The averages converge to temporally continuous vector readings by the same one-time spectral argument tensored with the identity on the value spaces. The contraction bound permits passing through each vertex in second norm. Thus the expression with the continuous vertex readings equals the original scalar column. With those readings, the odd parts of the two partial contractions tend to zero in norm, giving (12) with $o(a)$. The rest of the independent shift proof is unchanged. If several vertices occur at the same cube in intermediate Gram entries, all of their time arguments are moved together.

All physical scalar readings may be taken gauge invariant. One may impose invariance on the vertex readings themselves. If an invariant contraction is given using noninvariant entries at strictly separated cubes, average over the spatial site gauges of each cube separately. No bond of another cube has an endpoint affected by this averaging at late cutoffs. The resulting vertex arrays give the same invariant scalar and their Hilbert norm bounds have not increased. This operation would not preserve an open transporter between distinct cubes.

### Counting displacements

For $s=1/\lambda\ge d$ average $U_b$ over the grid shifts in a cube of radius $c_0 s$ about zero, including zero. Choose $c_0$ small enough for the modulus of this average to be at least $1/2$ on energies at most $\lambda$, by the spatial band bound. Write $m$ for the number of shifts, so $m\ge c(s/l)^3$. In the squared norm of the average on $H^{1/2}w$, each difference of shifts occurs at most $m$ times. A fixed cube has at most $C ds^2/l^3$ neighbours at the possible displacements, by the volume bound on a spherical layer enlarged by $O(l)$ in a ball of radius $O(s+l)$. Thus (13) and $2\sqrt{e_i e_j}\le e_i+e_j$ bound this squared norm by $C(d/s)e(w)$. This proves (9). For $s<d$ use the total mass.

On every dyadic interval $(\lambda/2,\lambda]$, (9) gives $\mu_w((\lambda/2,\lambda])\le C d\,e(w)$. The squared multiplier of (10) has summable suprema on these intervals, uniformly in $s$, proving (10). Also, on the physical subspace, for a fixed positive-time list $F$ one has
$$
                  |\langle w,F^\circ\rangle|
                          \le C_{F,R}\sqrt{d\,e(w)} .             \tag{14}
$$
Indeed the sum of the norms of the dyadic pieces of $F^\circ$ converges. At high energy use the positive margin, and at low energy use the [small positive energy estimate on lists](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1496). The vacuum drops out of the pairing on the selected cyclic sector. If the row vector is outside the physical subspace use its projection on that sector, which reduces the heat.

Bounds (10) and (14) apply also to form-norm limits of (8) on varying grids of the stated kind. They give the (EP) and (P) dual estimates on this class, with no logarithm. They do not say that an arbitrary admissible column has such a presentation. In particular a finite second moment for a path average does not by itself give finite temporal energy of a joint reading.

## The finite drop for one observation region and for separated sums

The spatial projection estimate also gives a bound with the **finite** initial drop. Suppose that $w$ is a temporally continuous one-time reading in a spatial interval of width at most $C_0d$ in one coordinate. The transverse extents are unrestricted. Or let
$$
                 w=\sum_i w_i
$$
where the $w_i$ are arbitrary such readings in cubes of side at most $d/4$ centred at points $x_i$ on the prescribed sphere with $|x_i-x_j|\ge d$. Coefficients are included in the readings. A reading in one cube may be a joint function of its entire link data. In both cases
$$
       \int e^{-sE}(1-e^{-dE})\,d\mu_w(E)
              \le C(d/s)\int (1-e^{-dE})\,d\mu_w(E)
                            \qquad (s\ge d).                     \tag{16}
$$
No finite temporal energy is needed. The assertion for sums here is linear in the site readings before the squared norm is taken. The proof of (9) for products did use finite total temporal energy and proves a different bound.

Use the Euclidean third difference $g=(V_d-1)^3 w_0$, where $w_0$ denotes the time-zero representative. By (5) its squared norm is the integral of $p(dE)$ against $\mu_w$, where $p(0)=0$ and for $v>0$
$$
           p(v)=\int_{\mathbb R}|e^{iu}-1|^6
                              \frac{v}{\pi(v^2+u^2)}\,du .
$$
This is comparable to $1-e^{-v}$. The upper bound follows from $\min(1,|u|^6)$ up to a constant. For a lower bound restrict to $|u|>K$ for **any fixed** $K\ge1$. On $0<v\le1$ a single interval with the oscillatory factor bounded below gives $c_K v$. For large $v$ use the fixed positive fraction of $[v,2v]$ on which the factor is bounded below, then use continuity for intermediate $v$.

Let $Q_L^x$ be the probability-space cutoff to spatial frequencies $|p|\le L$. We use the following bound for $dL\le1$ on the temporal band $\lambda\le|\omega|<2\lambda$:
$$
 \left\| Q_L^x\sum_i g_{i,\lambda}\right\|^2
   \le C dL\,(1+1/(d\lambda))^3\sum_i\|g_{i,\lambda}\|^2,          \tag{17}
$$
where $g_i=(V_d-1)^3(w_i)_0$ and the subscript denotes the band part. In the single-interval case (7), by duality on the band, gives the same bound with the first power instead of the third.

For cubes, (6) in the coordinate of greatest separation gives
$$
 |\langle g_{i,\lambda},U_b g_{j,\lambda}\rangle|
   \le C \exp[-c\lambda(|x_i-x_j-b|-d)_+]
                 \|g_{i,\lambda}\|\|g_{j,\lambda}\| .
$$
Indeed a temporal frequency restriction preserves the spatial observation interval. At $b=0$ the loss of $d$ can be removed with a smaller $c$ for distinct sites since $d/\sqrt 3-d/4>0$. Consequently for $\lambda\ge K/d$, with $K$ sufficiently large, the sum over $j\ne i$ of the off-diagonal bounds without the norm factors is at most $1/2$ by packing. This also works on the single band $|\omega|\ge K/d$. Thus
$$
       \sum_i \int (1-e^{-dE})\,d\mu_{w_i}(E)
                      \le C\|g\|^2
                      \le C'\int (1-e^{-dE})\,d\mu_w(E).          \tag{18}
$$
The first inequality uses the lower estimate on the restricted integral defining $p$. It controls the individual norms even when the sum has cancellations.

For (17) average the spatial translations of the band sum over a ball of radius $c_1/L$ for small fixed $c_1$. The multiplier is bounded below on $Q_L^x$. Its squared norm uses the difference of two displacements, with density bounded by $CL^3$ in a ball of radius $2c_1/L$. For $\lambda\ge L$ relax the exponential to
$$
  C(1+L|x_i-x_j|)^{-4}
                   \exp[-c'\lambda(|x_i-x_j-b|-d)_+] .
$$
This follows by reserving half of the exponential and using $dL\le1$. Integration costs at most $C L^3(d+1/\lambda)^3$ times the polynomial weight. The sum of those weights at fixed $i$ is at most $C/(Ld)^2$ by surface packing. For $\lambda<L$ use the unintegrated row sum at most $C(1+1/(d\lambda))^2$ for every displacement by the same packing about the translated centre. This is bounded by the coefficient in (17). Apply $2xy\le x^2+y^2$ in both cases. The translation bound passes from the dense mesh by spatial continuity of the readings on the surviving temporal space.

Sum (17) in orthogonal temporal bands. With $v=dE$ the weighted integral is controlled by
$$
      \int_{\mathbb R}
       (1+1/|u|)^3 |e^{iu}-1|^6
                  \frac{v}{\pi(v^2+u^2)}\,du
                      \le C(1-e^{-v}).
$$
For $v\le1$ divide by $v$ and use the integrable bound $C\min(1,|u|^3)/u^2$. For larger $v$ the multiplier of the probability density is bounded. Thus (18) gives $\|Q_L^x g\|^2\le C dL\|g\|^2$. The third difference allows the spatial volume factor in (17) without a logarithm.

Finally the joint space and time version of (5) uses the same spatial frequencies with the temporal Poisson density at energy $E$. Since $|p|\le C E$, the lower bound on $p(dE)$ gives
$$
          \int_{0<E\le L}(1-e^{-dE})\,d\mu_w(E)
                   \le C d L \int (1-e^{-dE})\,d\mu_w(E).
$$
For $CdL>1$ use the total mass. Integration with $s e^{-sL}\,dL$ proves (16). This gives the finite-sum dual estimate on these columns by the calculation in [the prediction note](../09-Boundary-inequalities/AL_Euclidean.md#why-the-finite-sum-suffices).
