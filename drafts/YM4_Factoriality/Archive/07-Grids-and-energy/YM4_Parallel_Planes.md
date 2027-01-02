# Parallel spatial planes with fixed observation time

The time interval in [the plane projection estimate (9)](YM4_Separate_Times.md#a-collection-of-parallel-planes) may be kept fixed. This is useful when conditioning on a boundary of a Euclidean cell. We use the selected Wilson probability, the stationary row, its isometry $j$, and the common translation mesh of [the one-face](../10-Time-faces/YM4_Remote_Face.md) and [two-direction](YM4_Euclidean_Planes.md) arguments. All observations of links are in the original periodic laws before the limits. A region of observations means the closed probability space of arbitrary bounded families supported there, allowing joint dependence on all the indicated links.

Let $D$ be a finite set of levels of the spatial coordinate $x$, $B$ a fixed bounded spatial box, and $T<\infty$. Denote by $P_{\epsilon,T}$ conditional prediction from
$$
          x\in D+[-\epsilon,\epsilon],\qquad
          \mathbf x\in B,\qquad |t|\le T .
$$
Here $t$ is Euclidean time and $V_a$ translates the readings in that direction. For each stationary row vector $v$ of finite temporal energy $e(v)$, continuous in that form norm under spatial translations, we have
$$
     \lim_{\epsilon\downarrow0}\limsup_{a\downarrow0}
       \left\|P_{\epsilon,T}
              \frac{V_a v-V_{-a}v}{2\sqrt a}\right\|_2=0 .          \tag{1}
$$
In particular this holds for every $v=jF$ of finite temporal energy. Neither the number of links nor a separation rank of a joint reading is bounded. The constant $T$ is not sent to zero and may be much larger than all the spacings in $D$.

## Empty spatial gaps and a longer comparison interval

We first prove a translation estimate in a fixed comparison rectangle. Take finitely many spatial intervals separated by positive gaps in $x$. The transverse spatial periods are fixed. All times of interest are in $|t|\le T_0$ about a common origin, and the time period $2W$ is much larger than $T_0$ and the spatial interval widths. The statement allows all the data in each interval, including their dependence on both transverse coordinates. Give the intervals fixed positive outside margins while keeping positive free gaps of at least $g$. Use the transfer in $x$ in units with its largest eigenvalue one. The sums of the empty spectral weights through any fixed positive length are bounded by the ordinary pressure comparison, as in [the free-margin argument](../10-Time-faces/YM4_Joint_Observations.md#fixed-quotients-and-free-margins).

Write $E_i$ for excitation energies and choose simultaneous eigenvectors for temporal translations. A displacement by $s$ of a group of arguments inside one interval of width $r$ multiplies its matrix-entry measure $\sigma_{ij}$ by $e^{isp_{ij}}$, using representatives $|h p_{ij}|\le\pi$ for mesh $h$. For a bounded reading $A$ in that interval, the defining entry is $\sigma_{ij}(A)=\langle e_i,J_A e_j\rangle$. In particular $\|\sigma_{ij}\|_{\rm TV}\le1$ by pointwise domination of the path kernels. We claim
$$
            e^{-g(E_i+E_j)/4}\|\sigma_{ij}\|_{\rm TV}
                          \le C e^{-c |p_{ij}|}+o_K(1) .           \tag{2}
$$
The error is uniform in the indices, at fixed geometry, as the ultraviolet cutoff is removed.

The difficulty with using a diagonal cut on a double of width $2r$ is that the time extent need not fit the empty margin in $x+t$. After extracting the matrix entry, keep the **same transfer cross section** and extend that one interval on each side by $b=(W-r)/2$ with empty transfer. Its new entry measure is exactly $e^{-b(E_i+E_j)}\sigma_{ij}$. Use compatible widths with integral extensions, which can be arranged before starting. The doubled rectangle now has period $2W$ in both $x$ and $t$. All the arguments in the interval lie close to its middle compared to $W$ in both coordinates. The Gram interpolation in [the proof of (2) for group translations](YM4_Separate_Times.md#analyticity-for-translations-of-a-whole-group-of-arguments) applies without any change in the transverse state. It gives
$$
            e^{-b(E_i+E_j)}\|\sigma_{ij}\|_{\rm TV}
                          \le C e^{-c_0 |p_{ij}|}+o_K(1) .         \tag{3}
$$
In more detail, for $|A|\le1$ the Fourier weights of this Gram function are $e^{-2b(E_i+E_j)}|\sigma_{ij}(A)|^2$. The two strips in the directions $x$ and $x+t$ have fixed free margins. Contractive interpolation and the two real endpoint bounds on the auxiliary quotients give a common analytic disc in the time displacement in each mesh limit. Averaging the first difference of the Gram function over a short mesh interval gives tightness of the positive weights, including near the lattice frequency edge. The even difference bounds give an exponential moment in each limit. Choosing a violating sequence of entries and readings gives (3). The change of normalisation from bulk units on the double to excitation units costs a bounded factor at this fixed geometry by the pressure bounds.

Raise (3) to the power $\gamma=\min(1,g/(4b))$ and use $\|\sigma_{ij}\|_{\rm TV}\le1$ on the remaining power. This proves (2). The cost in the exponent is harmless for a fixed positive $g$. In particular there is no requirement that $T_0$ be comparable with $g$.

The empty spectral expansion in $x$ for the joint law can spend a quarter of each incident gap at each end as in (2), leaving at least half of each gap to sum the indices. Thus the joint expectation extends analytically under translating the different interval groups independently in $t$, with bounds uniform on the unit ball of **joint** readings. For this step separate complex continuation at the cutoff is not needed. Truncate the difference frequencies at $P$. The discarded terms on the real mesh cost $C e^{-cP}+o_K(1)$, by (2) and the remaining trace sums. The truncated terms converge on subsequences and the limiting tails converge in a smaller strip. This argument is periodic in the real translations, so the strip can be used at real displacements much larger than the gap $g$.

## Returning to the selected probability

Let $A,C$ be readings supported on different groups of parallel intervals of positive mutual clearance, with fixed compact time and transverse windows. Keep their supremum bounds at most one. In the selected law
$$
                       \mathbb E_\nu \bar A\,V_s C                \tag{4}
$$
has bounded first and second derivatives on a neighbourhood of $s=0$ uniformly in the readings, including readings depending on the cutoffs.

Here are details about the time copies in returning through the reflected array. Use a fixed comparison cube sufficiently large for all the following cuts. The initial time cut in [the separate times argument](YM4_Separate_Times.md#a-choice-of-periods) separates its two time groups. For each of these groups take an interval of length $W$ with its observed time window centred at offset $\delta$ from the lower end. Choose $\delta$ much larger than the time window times the number of distinct spatial interval groups including the reflected copies, and then $W$ much larger than $\delta$ and the original spatial extents. The comparison cube is chosen larger still. After taking the Hilbert–Schmidt bound the two copies in a rectangle are centred at $\pm\delta$.

A translation of $C$ in the original expression moves its temporal mirror with the opposite sign. To justify a bound on the separate arguments, use a common displacement $c_i z$ at both time levels of group $i$, with distinct integers $c_i$ from one to the number of groups. Equation (2) gives a holomorphic continuation on a neighbourhood of a real interval starting at zero. The interval can be taken long enough to include displacements for which the groups have disjoint time windows within each level, with the two levels still separated. The same continuation holds uniformly when each group at **each level** first receives its own small real displacement. In the separated portion, the empty powers in time give independent analytic continuations in these extra parameters. The tensor Chebyshev coefficients in the parameters are bounded throughout the common $z$ neighbourhood, and exponentially small in the largest degree on the separated subinterval. The two constants theorem on a domain slit along that subinterval propagates exponential decay back to $z=0$. This gives uniform joint analyticity there. It is enough to give all transverse copies in one spatial interval at one time level the same extra displacement.

Carry the difference in (4) through the sixteenth root, keeping the product of the eight differences in each initial time group together. Its Hilbert–Schmidt square has sixteen differences, and transverse copies sharing a displacement need attention. One can give them separate displacements by first grouping on the transverse axes too, using (2) in each axis with a free gap between different reflected transverse copies. These latter gaps are available by taking the comparison cube sufficiently large. Choose distinct integer speeds for the sum of the three group translations as in [the joint-shift argument](YM4_Separate_Times.md#joint-shifts-of-the-observation-times) and choose $\delta,W$ for that finite number of groups. Each triple then corresponds to at most one occurrence at each level. The preceding interpolation with these speeds gives independent Cauchy bounds. This bounds each fixed order $m$ of difference of (4) by $C_m |s|^m$ after the root, and in fact gives local factorial bounds by estimating all sixteen derivatives. For clarity, when the original $A,C$ each contain more than one interval, give all the intervals of the same occurrence the same extra displacement at the differentiation step. The bounded positive selectors lie outside the whole central cell and the usual trace interpolation at the two ends removes their constants before concentration. This proves (4).

## Prediction of the time increment

First let $v$ be bounded. Denote the normalised difference by $z_a$. It has bounded second norm by the spectral formula, and $\|z_a\|_\infty\le\|v\|_\infty/\sqrt a$. Clipping approximants in the row probability interpretation justify this pointwise bound. The projection $p_a=P_\epsilon z_a$ is a conditional expectation and satisfies the same bounds. Choose $m$ small fixed spatial shifts $b_j$ along the first coordinate in the dense mesh, distinct with all sets $D+b_j$ mutually disjoint. They may lie in any prescribed neighbourhood of zero. Fix $\epsilon$ sufficiently small for those separations.

The two sets of shifted spatial intervals in any off-diagonal pair have a fixed positive distance for all sufficiently small $\epsilon$. We can therefore use (4) on their common time window even if it is much longer than this distance. Use bounded approximations to the conditional expectations, clipping at the indicated bound. They pass in second norm in the probability space, with the same second difference estimate.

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

The order in (1) keeps $T$ fixed before shrinking $\epsilon$. In particular (1) does not exchange the supremum over unbounded transverse windows with a temporal derivative.
