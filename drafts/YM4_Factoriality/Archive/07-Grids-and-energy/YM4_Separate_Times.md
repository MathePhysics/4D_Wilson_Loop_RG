# Removing the small-cube restriction by displacing the times

The [joint observation estimate](../10-Time-faces/YM4_Joint_Observations.md) allows a further improvement. In its spherical energy estimate the observed cubes can be **any strictly interior subcubes of the grid cells**. There is no fixed ratio between the size of a subcube and the width left unused next to it. We retain arbitrary joint bounded readings, with finite energy required only for their limiting column. In particular neither their ranks across the grid nor the complexity of their dependence on the links enters the final constant.

We give an alternative proof of the reversal estimate. We use a single set of equally spaced spatial grid cells with only finitely many occupied cells. At a fixed stage enclose the readings in concentric cubes of common width $b<l$, where $l$ is the grid spacing, increasing $b$ inside that strict inequality if necessary. Write $I$ for the finite index set. It is harmless to include every cell in a finite block of the grid, leaving unused variables out of the functions. As in the joint observation argument use a short time window $[-a,a]$ above each spatial cube. The reference measures below are all specified at a fixed grid before the cutoff limit.

For $J\subset I$ use the projection $D_J=\prod_{i\in J}\tfrac12(1-\theta_i)$ onto functions odd in the separate reversals at the designated sites, with $D_\emptyset=1$. We prove
$$
 |\mathbb E_\nu D_J B|\le
   C a^{|J|/2}\|B\|_{L^2(\rho)}+\epsilon(a)\|B\|_\infty,\qquad
             \epsilon(a)=o(a^m)\quad\text{for every fixed }m.     \tag{1}
$$
For $J=\emptyset$ we will use the bound with exponent $16$ instead of $2$, without an error on a whole fixed window. The constants here can depend on the positive margins. The final energy estimate has no such dependence. The proof of (1) uses the [free-margin decomposition](../10-Time-faces/YM4_Joint_Observations.md#fixed-quotients-and-free-margins), with its order of upper limits and its rule for vanishing errors. All masses on fixed auxiliary quotients use the common volume rescaling in that argument.

## A choice of periods

As in [the first reduction](../10-Time-faces/YM4_Joint_Observations.md#geometry-of-the-cuts), return to the fixed comparison cube with sixteen reflected copies of the collection. Choose this cube sufficiently large that distinct spatial projections in the same coordinate are separated by at least $l$ between centres, including across the reflecting faces. Use first only the cut in time separating the two widely separated groups of copies. Fix a compatible mesh width $b'$ strictly between $b$ and $l$, and take $W$ a sufficiently large integer multiple of $b'$. We may take all auxiliary lengths to be multiples of an even mesh unit. Choose the first comparison cube large enough that intervals of length $W$ around the two time levels have positive free gaps. Put each level at a small fixed offset $\delta$ from its lower cut. Here $\delta$ is much smaller than both $b'-b$ and $l-b'$. This choice is possible separately for both occupied intervals.

Use the spectral expansion on the empty time intervals, then square the norm for each occupied interval as in (3) of the joint observation argument. This leaves a rectangular quotient of time period $2W$ with the original spatial periods. In that quotient we have two time layers at $\pm\delta$ and an array of distinct spatial centres, the same in the two layers. A bounded reading may couple **all** the observations in this rectangle, including those at both time levels. We estimate its integral when designated packets are odd in their individual time reflections. Call this reading $A$ and the number of its odd designations $k$. We allow a different designation at each occurrence. By rescaling assume $\|A\|_\infty\le1$.

## Analyticity for translations of a whole group of arguments

Group the centres by their first spatial coordinate. We can translate all arguments in one such group in Euclidean time, with a common complex continuation radius, uniformly for arbitrary bounded joint $A$ in the cutoff limit. The same is true in the other two spatial directions. Here is the proof including the dependence of $A$ on the other groups.

In the chosen spatial direction $x$ put each group inside an interval of width $b'$ centred at its projected centre. There are fixed positive empty gaps. The scaled empty transfer has bounded traces through any fixed subgap. Use its eigenbasis diagonalising also the tangential time translations. Write $\sigma_{ij}(B)$ for the matrix entry of the interval kernel of a reading $B$ of this one group. Translating the group by a mesh displacement $s$ in time multiplies this entry by $e^{i s p_{ij}}$, where the difference frequency is taken in $(-\pi/h,\pi/h]$ with the appropriate sign.

Uniformly in the indices,
$$
                \|\sigma_{ij}\|_{\rm TV}
                     \le C e^{-c|p_{ij}|}+o_K(1).                 \tag{2}
$$
The bound holds also when all the original time arguments have been shifted separately within a sufficiently small fixed neighbourhood, with the same observation supports enlarged to allow those shifts. For $|B|\le1$ consider the Gram kernel
$$
          G_B(s)=\operatorname{Tr}
                   \big(J_B^* J_{\tau_s B}\big)
                    =\sum_{i,j}|\sigma_{ij}(B)|^2 e^{isp_{ij}} .
$$
The doubled spatial length is $2b'$ and the time period $2W$ is an integral multiple of it. The two copies lie in opposite $x$ intervals with clearances. They also have positive clearances in $x+t$, since all their time coordinates are within a small multiple of $\delta$ of zero and their projected spatial width is at most $b$. The other spatial coordinates need no extra separation. The period of $x+t$ is $2b'$.

Apply the two-direction Gram interpolation of [the array proof](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3706), using $x$ and $x+t$ and writing $e_t=(e_x+e_t)-e_x$. In either direction the two projection intervals fit on opposite sides of two cuts, leaving fixed free margins. Vary the position by putting opposite complex powers on the two empty sides of one packet. All real endpoint norms are bounded by the empty rescaled masses, since $|B|\le1$. This uses a single packet containing the **whole** group, even if it extends across the transverse spatial period. The cuts are only in the two indicated directions. Uniform equicontinuity on the mesh near zero follows since both unit steps are available. Separate one-variable extensions and the tensor Chebyshev bound give a uniformly bounded holomorphic extension near zero of each subsequential limit, for any cutoff-dependent $B$.

For clarity, the measures in the Fourier sum are tight on the real line after choosing the indicated frequency representatives. Average $G_B(0)-\operatorname{Re}G_B(jh)$ for $0\le jh\le r$. Uniform equicontinuity makes this small as $r\downarrow0$ in the cutoff upper limit. For $|p|>C/r$ the average of $1-\cos(jhp)$ is at least $1/2$ by the finite geometric sum and $|hp|\le\pi$. Any weak limit has a uniform exponential moment by the even difference and Cauchy argument of [the plane estimate](YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions). The moment bound applies to every sequence of $B$ on the unit ball. A violating matrix entry with a fixed positive excess in (2) would thus have bounded frequency after passage to a subsequence, by tightness. Its limiting coefficient squared is bounded by the exponential moment times the exponential of minus the absolute frequency times a fixed constant. This proves (2), with adjusted constants, by choosing $B$ approaching the variation norm at each index.

In the spectral expansion for the **joint** reading, integration over all other groups against their matrix-entry measures leaves a bounded function of the one group. Its bound costs the product of the variation bounds of the other entries. Displacing the arguments of this group multiplies the term by the same scalar phase. Thus (2) and the bounded absolute sum of the empty eigenvalue weights give bounded holomorphic interpolation in the limit. More explicitly discard entries whose frequency exceeds $P$ with real-axis error at most $C e^{-cP}+o_K(1)$. For bounded frequency pass to a limit on the real mesh. Summing the resulting exponential tails over unit frequency ranges gives a holomorphic strip of fixed smaller width. This does not continue the error $o_K(1)$ to complex arguments.

Do this for every coordinate group in the three directions, with the other shifts real in a common small box. The estimates are uniform on that box. Hence any cutoff sequence admits further subsequences with locally uniform real-mesh convergence and bounded joint continuation to a smaller complex neighbourhood. Indeed separate equicontinuity gives joint equicontinuity, and in the tensor Chebyshev expansion one estimates in a coordinate of largest degree and then sums on smaller ellipses. The number of coordinates is fixed in this argument.

## Displacing the times and returning to equal time

Let $j=(j_1,j_2,j_3)$ label the three projected positions of a spatial centre. Choose integers $c_j=c^1_{j_1}+c^2_{j_2}+c^3_{j_3}$ distinct for all these centres, for instance by positional notation. Translate both packets at centre $j$ by $c_j z$ in time. For a fixed sufficiently small complex disc $|z|<r$ the limiting integral $F(z)$ is holomorphic and bounded by a constant times $\limsup\|A\|_\infty$ by the previous section. Decrease $r$ so that packets from opposite time layers stay separated for real shifts in this disc.

Write $x=\operatorname{Re}z$. For $|x|>C_0 a$ with $C_0$ sufficiently large all the individual time positions are separated by at least a fixed multiple of $|x|$. Take a compatible width $b_x$ between two small fixed multiples of $|x|$, with $b_x>4a$, using a geometric sequence of widths and increasing $C_0$ if necessary. Give each packet a centred time interval of width $b_x$ with empty gaps of length at least $c|x|$. The time interval kernel moves with the packet and is independent of its absolute position.

For each designated odd packet the corresponding entry measure composed with its odd projection satisfies
$$
       |\sigma_{ij}((B-\theta B)/2)|
          \le C_{b_x}\sqrt a\,\|B\|_{L^2(\rho_{b_x})}.             \tag{3}
$$
Indeed use its Hilbert–Schmidt norm and double this interval. On the time circle of length $2b_x$ the negative of the correlation of a time-odd packet and a translated conjugate is nonnegative and convex when the packets are disjoint. This is the positive empty-power calculation [in the normal direction](../10-Time-faces/YM4_Joint_Observations.md#one-odd-packet-at-the-final-cut). At the midpoint the negative correlation is at most $C(a/b_x)$ times the equal-time second moment. This follows by summing the correlation around the circle, with nonnegative sum by translation invariance, and using Cauchy–Schwarz on the exceptional shifts within $2a$ of zero. Here $\rho_{b_x}$ is the probability marginal at the centred position in that doubled quotient, with the original spatial periods. Its reflection preserves the law. The square root gives (3) after including the mass and width constants. For an undesignated packet use simply Cauchy–Schwarz on the two copies, obtaining the bound without $\sqrt a$.

Inserting the eigenbasis in the time gaps, a given joint function is integrated against a product of these measures. At complex displacement only the gap powers change. Their imaginary powers have norm at most one and their real powers have the same summable eigenvalue bounds as for the real positions. Thus on the separated part of the disc one obtains the bound
$$
          |F(z)|\le \exp(C|x|^{-5})\,
                a^{k/2}\,\limsup_K\|A\|_{L^2(\rho_{\rm prod})}.   \tag{4}
$$
Here are the uniformity details.

* The time expression at any mesh displacement with the indicated real part ordering agrees with the original path integral. In a small open real interval around this displacement one keeps the packet widths fixed and varies the empty powers. The resulting holomorphic functions are locally uniformly bounded on the strip with those real gaps, at fixed $a$. Their subsequential limits agree with the preceding $F$ by uniqueness from real mesh values. The intersection of the strip with the disc is connected. This proves (4) at complex arguments without any assertion of complex positivity of the Wilson action.
* For the mass bounds one only needs the [ordinary small-side pressure comparison](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3475) on the time circle and the empty time gaps. More explicitly for ordinary compatible side $b$ the [one-ratio calculation](../../../AVERAGED_WILSON_PATHS.md#L213) gives $b^4(p_K(b)-p_K(Lb))\le C(1+|\log b|)$ in cutoff upper limit, which is already more than sufficient. Use a common compatible stop with a fixed number of sites on the two cubes. The cover constant cancels. The absolute coefficient bound and the small-ball lower mass cost $O(1+\log(2+X))$ in the reduced logarithms, with $X\le C(1+|\log b|)$ by the bounded increments. Sum over the geometric sides up to a fixed physical length, and bound a rectangle by a cube on a smaller comparable side by separate monotonicity. This bounds the logarithm of every required rescaled mass from above by $C|x|^{-5}$, even with fixed transverse periods. For varying real gap powers one may interpolate the trace between fixed bracketing mesh lengths by log convexity. The number of factors is fixed. No bound is required at a width tending to zero together with the ultraviolet mesh.
* A single reference per packet suffices. Take a mixture with weights proportional to $2^{-j}$ over the geometric sequence $b_j$. The small reference on $[-b_j/4,b_j/4]$ can be extended to the original fixed observation window by independent Haar variables on the other links, preserving the reflection. Only restrictions inside that small interval are used at scale $j$. At each cutoff one may fill unavailable very fine scales arbitrarily and symmetrically. The norm price for a particular scale is at most a fixed power of $1/|x|$ and can be included in (4). Take the product of these mixtures for $\rho_{\rm prod}$. The same mixture is used on a packet and on its reflected copy after pulling back to the original links. The product estimate follows by ordinary $L^2$ duality in (3), regardless of the rank of $A$.

To evaluate $F(0)$ take a narrow rhombus with tips $\pm i r_0$ strictly inside the disc, enclosing zero. Choose the half-angles at the tips below $\pi/24$. On each edge near either tip, $|\operatorname{Re}z|$ is comparable with distance to that tip. Multiply by
$$
             \exp\big[-(r_0+iz)^{-6}-(r_0-iz)^{-6}\big].
$$
Both inverse powers have positive real part there, with the singular one at least $c|\operatorname{Re}z|^{-6}$. On edges where $|x|>C_0 a$ this beats the entire loss in (4). On the remaining parts use the bounded continuation from the spatial transfers. Their contribution is bounded by $C e^{-c/a^6}\limsup_K\|A\|_\infty$. The product extends continuously by zero at the tips. The maximum principle, followed by division by its fixed nonzero factor at zero, proves
$$
     |F(0)|\le C a^{k/2}\limsup_K\|A\|_{L^2(\rho_{\rm prod})}
                       +C e^{-c/a^6}\limsup_K\|A\|_\infty .      \tag{5}
$$
The bound applies to every converging subsequence. In using (5) on a projected function, the $L^2$ norm of the projection costs at most one by reflection invariance of the reference.

## Returning through the cuts

At each fixed $a$ the estimate (5) holds with an additional $o_K(1)$ times the supremum norm uniformly over the original readings. Otherwise select a violating sequence with norm at most one, and extract so that its reference norms, integrals and the analytic functions used above converge. This would contradict (5). Use the matrix-entry rule (3) in the joint observation proof for the initial time cut, taking square roots. There are two groups and their coefficient sum is bounded independently of $a$. The $L^2$ bounds multiply after the measure decomposition stated there. A term with an error in either group is bounded in variation by a constant times the sum of the square roots of the errors. Take the final sixteenth root, using the product reference on the original copies. Doubling and taking a square root preserve the exponent per odd occurrence. Thus the result is (1), since fixed roots of $e^{-c/a^6}$ are still smaller than every power of $a$.

For the undesignated case on a fixed window an estimate without the error is needed. The original chessboard upper bound with no time split gives
$$
             |\mathbb E_\nu B|\le C\|B\|_{L^{16}(\rho_{\rm cell})}
$$
by Hölder on the sixteen copies, where $\rho_{\rm cell}$ is the fixed comparison-cube marginal. Symmetrise it over the finitely many individual reversals. For the germ argument take the average of this reference and that in (1), increasing the common exponent to $16$. This changes (1) only by a fixed factor on its first term.

## What this proves

Apply [the shrinking-window argument](../10-Time-faces/YM4_Joint_Observations.md#from-oa-to-oa-on-increments) with this common reference. In the bound for a partial reversal only terms with at least two odd designations survive. Its first term is $O(a)$ and the error on bounded readings is $o(a)$. Thus for a uniformly bounded sequence of increments with first moment tending to zero the reversal still costs $o(a)$. The proof uses the limiting density on the intersection of the shrinking windows. Equations (8) and (9) of the joint observation proof are used here with the vanishing additive error in (8).

The independent shifts of increments and [the displacement count](YM4_Euclidean_Planes.md#counting-displacements) now give, for **an arbitrary bounded joint reading** $w$ of finite total temporal energy in these grid cells meeting the spherical layer,
$$
      \int_{0<E\le\lambda}E\,d\mu_w(E)
                \le C\min(1,d\lambda)\int E\,d\mu_w(E).
$$
In particular the constant does not deteriorate as the ratio $b/l$ increases to one. For any fixed grid the positive separation is kept until after taking the temporal increment limit. This has not proved an assertion about the information carried by all links on the grid faces themselves.

## Joint shifts of the observation times

There is a stronger equal-time regularity statement for the same grid. For fixed positive clearances, the expectation of any bounded joint reading of the spatial links, with each site read at its own Euclidean time $s_i$, is analytic in the $s_i$ near zero, uniformly on the unit ball of readings in the cutoff and volume limit. In particular the change from equal time in total variation is at most $C_{\rm grid}\max_i|s_i|^2$. This refers to data read once at each site. Repeated observations at the same spatial site need not have this regularity.

Here are details of the continuation, including why the time parameters can be independent even when there are many more sites than distinct projected coordinates. Work first on the fixed rectangular quotient in the proof of (2), with its two time levels. Use the same displacement $c_j z$ of each spatial centre and allow an additional real mesh shift $s_i$ at **each occurrence**, including different shifts at the two levels. With all $s_i$ small enough, the proof of (2) gives separate holomorphic bounds in the group displacements, uniformly for all the additional real parameters. Along $z$ this gives a common complex disc. Fix a real interval of strictly positive $z$ inside this disc and then shrink the $s_i$ box and packet time widths. On that interval all the times are disjoint with fixed margins. The empty powers in time therefore give a bounded holomorphic interpolation in the full set of $s_i$ on a common complex neighbourhood, holding $z$ fixed. One uses the summable eigenvalue expansion for a joint function, with no parity projections.

For precision one can first extract the analytic functions of $z$ for each tuple $s$ on a countable dense mesh. The bound on the positive interval gives equicontinuity in $s$ there, hence throughout smaller discs by the two constants theorem applied to differences in $s$. Moreover the dependence on $s$ near $z=0$ is analytic. Indeed on a closed smaller real box of $s$ take its tensor Chebyshev coefficients as functions of $z$. They are holomorphic on the disc and uniformly bounded there. On the positive real interval they are bounded by $C e^{-c\max_i n_i}$ by the common complex neighbourhood in $s$. Apply the two constants theorem on a smaller disc slit along a subinterval. The harmonic measure of the slit has a strictly positive minimum on a sufficiently small closed disc around zero disjoint from the slit. Thus the coefficients have an exponential bound with a smaller positive exponent there. Their series converges on a product of complex neighbourhoods of the $s_i$. This proves uniform joint bounds. The argument also gives convergence on varying real mesh displacements in compact subsets, by applying the same two constants bound to two sequences of parameters converging to the same point.

To return to the selected law take a difference of order $m$ along a fixed profile of shifts with maximum speed one. Carry this **whole difference** through the original sixteenth-root bound. The two occupied groups in the initial time split each contain eight such differences. In the spectral expansion in the empty gaps the two functions are now separated, so for each use its Hilbert–Schmidt bound (3) in the joint observation proof. The square has sixteen independently differenced occurrences in the rectangle just considered. Cauchy's estimate for the joint parameters bounds the cutoff upper limit by $C[m!(C|h'|)^m]^{16}$ for displacement step $h'$ and small total displacement. This bound follows by integrating the separate $m$-th derivatives along the sixteen segments. Each occurrence may use the reflected profile. After the square roots, the bounded spectral sums and the original root, the estimate is $C m!(C|h'|)^m$. This is uniform in the bounded joint reading. Taking one coordinate at a time, continuous extension from the mesh and the Chebyshev argument give the asserted analyticity in the selected limit. Simultaneous reflection changes every $s_i$ to $-s_i$ and fixes spatial link readings, so all first derivatives at zero vanish. Taylor's formula on each line proves the total variation estimate, using bounded families chosen before passage through the limits. In this argument all constants can depend on the fixed collection. No uniform radius of analytic continuation in the number of sites is used.

## Measurements in arbitrarily short time windows

The same conclusion holds under ordinary Euclidean second-norm approximation, with **no energy control on the approximants**, on any fixed collection of the separated spatial subcubes. Write $\mathcal G_a$ for the closed probability subspace generated by bounded readings of all the link data in these subcubes between times $-a$ and $a$, and $\mathcal G_*=\bigcap_{a>0}\mathcal G_a$. Use the actual selected expectation in this definition and the stationary common probability space of [the plane proof](YM4_Euclidean_Planes.md#selection-and-the-probability-space). We claim the spherical energy bound for every $w$ of finite temporal energy in $\mathcal G_*$. Here finite temporal energy means that the second moment of the Euclidean time increment is $O(a)$. The claim includes unbounded $w$.

### A distant reading and a reversal

For a product $\theta$ of any of the separate time reflections in the subcubes, and $B$ supported in the window of width $2a$, we have
$$
      |\mathbb E_\nu (B-\theta B) C|
                         \le C_1\sqrt a\,\|B\|_\infty\|C\|_\infty       \tag{6}
$$
when $C$ is a bounded compact reading in a sufficiently distant fixed positive time interval. In fact the sixteenth-root estimate **before** return to the selected expectation bounds the seminorm of every component odd at one or more packets by $C\sqrt a$ times the supremum norm. Expand $B-\theta B$ by the parity projections. Place the extra reading in a separate time interval with its own trace Hölder exponent, chosen even. Its normalised factor is at most its supremum by the ordinary positive integral of the repeated copies. The distant selector interpolation is unchanged since the occupied intervals are fixed while the selectors recede. This proves (6) without reflecting $C$ in any of the separate reversals. Only one odd designation is guaranteed in this argument.

### The continuous part of a germ

Use the two-sided stationary chain in the probability representation of (5) of the plane proof. Let $P$ be the projection onto the entire row at zero and $P_{\rm c}$ its positive-time heat support, the complement on the row of the common kernel of the strictly positive time powers. For $Y,Z\in\mathcal G_*$, and $s>0$ on the mesh, we have
$$
                    \langle Y,V_s Z\rangle
                              =\langle P Y,T(s)P Z\rangle .              \tag{7}
$$
Here the heat is the stationary heat, acting by zero on the omitted kernel. To verify this, condition at the two rows at $b$ and $s-b$ with $0<2b<s$, using readings in the two windows of half-width $b$. The two boundary projections, translated back to zero, are $PV_{-b}Y$ and $PV_b Z$. The middle transition is $T(s-2b)$ by the lattice Markov identity. In the ambient space the weight of a compact reading can be placed at its own time within its interval as in the proof of (5). Closing in probability norm proves the assertion with these two boundary projections for all $Y,Z$ in the indicated windows. At any fixed $u>0$,
$$
       \|T(u)(PV_{\pm b}Y-PY)\|
               \le C\sqrt{b/u}\,\|Y\| .
$$
Indeed pair with row vectors of norm one and use (5) on their $T(u)$ images, with $2(1-e^{-bE})e^{-2uE}\le Cb/u$. Thus fixed parts of the middle heat on the two sides allow passage to $b\downarrow0$, proving (7). The same proof works for a row vector as the second argument, whether or not it belongs to the measured germ.

Averages of $V_tY$ over an increasing number of distinct mesh times tending uniformly to zero converge in second norm to $P_{\rm c}PY$. For the squared norm use (7) on the off-diagonal terms. The diagonal contribution vanishes. For the cross term use (7) with the row vector $P_{\rm c}PY$. The averages stay in each fixed $\mathcal G_a$ eventually, so $P_{\rm c}PY\in\mathcal G_*$. In particular a temporally continuous $Y$ in the germ equals this row vector. This applies to $w$ since it has finite temporal energy.

### Recovering separate symmetries and using the increments

For bounded $w$ the separate reversals fix $w$ in the selected probability norm. To prove this, their action on the germ is first well defined and isometric because (8) of the joint observation proof, with the vanishing error from (1) here, gives invariance of the germ law. More explicitly one can use the common reference of (1), with selected density $h$. Its conditional density $h_*$ on the reference germ is invariant. The completed selected germ has representatives there. Indeed for a bounded selected germ element, take uniformly bounded representatives in each shrinking window, equal to the element in the selected law. Their weak-star accumulation points for the reference are measurable in every window and have the same selected values by absolute continuity. This argument uses the fixed-window dominance with exponent $16$. It avoids any interchange of completion with decreasing sigma fields.

By (6), $w-\theta w$ pairs to zero with every distant bounded reading. In taking the limit use bounded approximations on the shrinking windows in the reference norm, so their reversed versions converge as well in selected second norm. In particular
$$
                      \langle w-\theta w,V_s w\rangle=0
$$
for all sufficiently large mesh times $s$. Approximate the second $w$ in a fixed small window first, taking the distance large enough to fit the two intervals. By (7) the left side is analytic in $s>0$, hence zero there. Let $s$ decrease to zero by continuity of $w$. Since $\theta$ preserves the germ norm, $\theta w=w$.

Now for each increment scale $a$ choose a uniformly bounded representative $B_a$ supported in a window of half-width at most $a^2$ with second-norm error $o(\sqrt a)$ relative to $w$. This is an approximation of a **fixed** germ element inside each of the specified windows, so it imposes no rate on an original limiting sequence. Make the approximation in the common reference norm as above, then symmetrise under the finite group of reversals. The resulting error can still be chosen $o(\sqrt a)$ in the selected norm since the limiting orbit is constant there. The independent shifts proof now applies to $B_a$ with every packet shifted as a whole. The reversals change the signs of the displacement parameters exactly, by the individual symmetries. Every intermediate placement uses a window of half-width $O(a)$. The common-profile increment at zero divided by $\sqrt{2a}$ has vanishing norm difference from the one for $w$, which is all that was needed to identify its translated Gram entries and the telescoping limit. In particular no derivative of $B_a$ is taken.

For unbounded $w$ clip radially in the complex plane. This preserves membership in the germ and does not increase the squared time increments by the Lipschitz bound for projection onto a disc. The clips converge in second norm. For fixed $\lambda$ the left side of the energy bound uses a bounded spectral multiplier, while the right sides for the clips are bounded by the one for $w$. This proves the assertion.

One can also start with upper readings in shrinking windows whose Euclidean second norms stay bounded, and take weak limits of their conditional predictions on the entire row. Any common weak cluster point of the readings is in $\mathcal G_*$ by weak closedness. Its row projection gives the weak limit of the predictions and its continuous part belongs to the same germ by (7). Thus the estimate applies if that limiting row vector is of finite temporal energy. In this last statement an ordinary probability second-norm bound on the upper readings is important. A bound only on the reflected pairings does not imply it.

## Finite drops for time derivatives

There is a finite-drop consequence for joint readings, including some columns that need not be functions of the measured links. For a measured germ $w$ as above and $\alpha\ge\tfrac12$ suppose $v=H^\alpha w$ exists in the stationary row norm. In particular $w$ has finite temporal energy. Then
$$
      \int (1-e^{-dE})e^{-sE}\,d\mu_v(E)
               \le C\frac ds \int (1-e^{-dE})\,d\mu_v(E)
                  \qquad(s\ge d) .                               \tag{8}
$$
The same bound holds after a constant phase and for finite positive sums of such spectral measures. For example it holds for $w_1+i H w_2$ when $w_1$ is a real reading with the finite-drop estimate of [the plane proof](YM4_Euclidean_Planes.md#the-finite-drop-for-one-observation-region-and-for-separated-sums) and $w_2$ is a real measured germ in the generator domain. Indeed the transfer is real, so the interference terms disappear from the heat expectations in this case.

To prove (8), use the finite measure $d\eta=E\,d\mu_w$. Its mass fraction on $[0,L]$ is at most $C d L$ by the energy estimate unless it vanishes altogether, in which case (8) is immediate. The initial-drop measure of $v$ is obtained from $\eta$ by multiplying by the nondecreasing function $E^{2\alpha-1}(1-e^{-dE})$. This can only reduce the fraction below any given $L$, as seen by integrating the difference of the two weights over $[0,L]\times(L,\infty)$. Integrate the distribution bound against $s e^{-sL}\,dL$ to obtain (8). In particular the dual finite-sum estimate for these columns uses their actual initial drop. The proof needs no rate for approximating the differentiated column by local readings. For $\alpha=1$ the derivative itself is obtained by the second-norm limit of $(w-T(u)w)/u$ at positive Euclidean displacements.

This argument for (8) does not give the same conclusion for $\alpha=0$ on the full class of joint readings. In that case the reweighting function would be $(1-e^{-dE})/E$, which decreases.

## A collection of parallel planes

The estimates also give an unconditional cancellation for observations near any fixed finite collection of parallel planes. This includes arbitrary joint readings, with no spatial restrictions in the tangential directions other than a fixed compact window. They may use the Euclidean history in that window.

For a bounded spatial box $B$ and a finite set $D$ of real levels, let $P_\epsilon$ be the probability projection onto all observations in
$$
       |t|\le\epsilon,\qquad x\in B,\qquad
                  \operatorname{dist}(x_1,D)\le\epsilon .
$$
For **every** form-domain stationary row vector $v$ on which spatial translations are continuous in form norm (in particular each such Wilson column),
$$
 \lim_{\epsilon\downarrow0}\limsup_{a\downarrow0}
       \left\| P_\epsilon\,\frac{V_a v-V_{-a}v}{2\sqrt a}\right\|_2=0 .       \tag{9}
$$
We prove the bound for the iterated limits. A bound only on observations using $|t|\le a$ would not imply this.

First let $v$ be bounded. Denote the normalised difference by $z_a$. It has bounded second norm by the spectral formula, and $\|z_a\|_\infty\le\|v\|_\infty/\sqrt a$. Clipping approximants in the row probability interpretation justify this pointwise bound. The projection $p_a=P_\epsilon z_a$ is a conditional expectation and satisfies the same bounds. Choose $m$ small fixed spatial shifts $b_j$ along the first coordinate in the dense mesh, distinct with all sets $D+b_j$ mutually disjoint. They may lie in any prescribed neighbourhood of zero. Fix $\epsilon$ sufficiently small for those separations.

For different shifts $b_i,b_j$ we need a bound on the correlation of $U_{b_i}p_a$ with $V_s U_{b_j}p_a$ near $s=0$. The expectation of the product of two readings of modulus at most one in these two observation regions has two bounded derivatives there, with a constant depending on the fixed shifts and windows. Here are the details for applying (2) in this situation. In the initial comparison choose the reflected spatial positions far outside the observed box and align the two time levels by the same time cut used above. All the distinct first-coordinate strips, including their spatial reflections, remain separated. Choose a common width $b'$ larger than $2\epsilon$ and smaller than their spacings, with $W$ a multiple of $b'$. The displacements under consideration translate entire first-coordinate groups. No separations in the transverse coordinates are needed for (2). In the Hilbert–Schmidt bound the temporal mirrors in the second copy move with the **opposite** sign, so a derivative of only the desired occurrences must be justified. For the two layers with opposite signs, keep the copies separated in time by $2\delta$ as in the first cut. A small common displacement of a subset within just one layer can be continued by first staggering the first-coordinate groups at distinct speeds. In a real interval of the staggering parameter where all groups and their mirrors are separated in time, use the empty time transfers. Continue the additional displacement back to zero staggering by the two constants argument above. For this use take $\epsilon$ smaller than the gaps in that interval. The initial choices of the spatial group widths, $\delta$ and the staggering interval can be fixed first using the limiting plane positions, uniformly for sufficiently small $\epsilon$. The same proof applies to the two spatially reflected sets of copies. The squared root argument therefore bounds the second time difference of the correlation by $C |s|^2$. By bounded approximation the estimate holds in the limiting closed spans with the same supremum bounds.

For clarity about copies sharing a first coordinate, the transverse reflections in the initial array do not change which of the two observations a group belongs to. Their time displacements therefore agree. The time cut is made separately on each time layer in the original array. Each Hilbert–Schmidt square then has just the two time levels of that one layer. In the staggered configuration there is only **one displacement per first-coordinate group per time level**, even when several transverse copies are present. The analyticity argument uses these parameters and not separate displacements of the transverse copies.

Take mesh $s=s(a)$ comparable to $a^{3/4}$, and put $p'_a=p_a-N^{-1}\sum_{k=1}^N V_{t_k}p_a$ with $0\le t_k\le s$ equally spaced mesh times. For $i\ne j$, cancellation in both time variables and the second derivative bound give
$$
     |\langle U_{b_i}p'_a,U_{b_j}p'_a\rangle|
                   \le C\,s^2\,\|v\|_\infty^2/a=o(1).
$$
Choose $N$ sufficiently large at each fixed $a$ that the corresponding backwards average of $z_a$ differs by $o(1)$ from its integral average over $[0,s]$. This is allowed by continuity of $v$. The latter average has norm at most $C\sqrt{a/s}\,e(v)^{1/2}$ by cancellation of the two shifted integrals. Indeed only intervals of length $2a$ at the two ends remain, and times differing by $s$ cost at most $\sqrt{2s e(v)}$ in norm. Hence
$$
      \langle z_a,p'_a\rangle=\|p_a\|^2+o(1),\qquad
      \left\|m^{-1}\sum_j U_{b_j}p'_a\right\|
                        \le 2m^{-1/2}\|p_a\|+o(1).
$$
The norm of $U_{-b_j}z_a-z_a$ is bounded by $e(U_{-b_j}v-v)^{1/2}$, uniformly in $a$. Pair the average with $z_a$ and take the shifts so small that every such error is below $\eta$. It follows that
$$
               \limsup_{a\downarrow0}\|p_a\|
                      \le 2m^{-1/2} e(v)^{1/2}+2\eta .
$$
First decrease $\epsilon$, then increase $m$ and decrease $\eta$.

There is a minor point for unbounded $v$. On the stationary row, radial clips $v_M$ converge to $v$ in form norm. Indeed the projection onto a disc is firmly nonexpansive, so the sum of the squared increments of the clip and the discarded part is at most the original squared increment. Apply the spectral formula and lower semicontinuity to the clips, which converge in second norm. It follows that $e(v-v_M)\to0$. One can use the bounded proof with $P_\epsilon z_a(v_M)$ while moving $z_a(v)$ in the final spatial comparison. Their difference in norm is bounded uniformly by $e(v-v_M)^{1/2}$. In particular no uniform estimate for the spatial continuity of the clips is needed. Sending $M$ to infinity gives (9).

The assertion is for projection onto the plane observations themselves. Conditional prediction after **discarding** those observations is a different projection. In particular (9) cannot be subtracted from the full variance as if observations in the planes and in their complement were independent.
