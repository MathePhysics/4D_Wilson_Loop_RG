# The response of Core averages on a time interval with its two end rows fixed

Use the exact [Core map $M$](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1017), with the full and relative derivatives distinguished as in [the hard response calculation](YM4_Core_Coherent_Response.md). Take the microscopic period in sites $P$, spatial torus unchanged, and cut at time zero to obtain $0\le t\le P$. The two spatial end rows in the Wilson integration agree and are fixed to the measured value $R$. For the linear calculation allow separate variations $r^0,r^P$ of the two rows. Count temporal links from zero to $P-1$ and give the spatial plaquettes at the ends weight $1/2$. Use unit input spacing, output spacing $b=L^n$, and the metric of the Wilson action.

We describe an auxiliary observation $Y$ in this interval. The interior coarse spatial links are at $b,\ldots,P-b$; temporal links include the two end intervals. The observation omits spatial links of the end rows. It agrees with the ordinary iterated average on every link for which the determining set stays in the interval. For the end temporal links we give an extension rule that respects the gauge action. It makes the linear response at the end particularly simple.

## The extension and the stationary lift

Near either end extend the physical field over the reflected strip. Write $R^s$ for the row at the chosen end $s$. First transport the positive-side spatial links to that row by the temporal paths from it. If their value in those frames is $C_{xy}$, set the reflected link to $R^s_{xy} C_{xy}^{-1} R^s_{xy}$, and set the temporal links in the reflected strip to identity. Here positive side means inside the interval at either end. Use the fields in their original frames on the interior. All reflected stencils fit in strips of width $O(b)$; take $P$ much larger than $b$. Complete unused links arbitrarily on the doubled torus. The construction is gauge covariant since the gauged spatial links transform at their two end-row vertices, and transformations constant on the external normal paths preserve the inserted identities. Thus each measured coarse link transforms at its own two endpoints. Apply $M^n$ to the extended field. For estimates of the raw link law no extra temporal identifications at the end are made.

Let $\theta$ reflect time as a pullback of cochains on the doubled period, including the sign when an oriented link reverses. Write $E_-z$ for extension by $-\theta$ to the doubled lattice of any link cochain whose spatial trace vanishes at both ends. In particular the reflected temporal components are even in the positive orientation. Denote by $P_b$ the full derivative of $M^n$ in angle units on the double, by $P_\partial$ the derivative to the interval outputs including the extension rule, and by $D^0$ the initial minus terminal difference. Then
$$
        P_\partial z=(P_b E_- z)|_{\rm out}
              \quad\text{if }z_{\rm spatial}(0)=z_{\rm spatial}(P)=0. \tag{1}
$$
In temporal gauge from each end the derivative of the spatial reflection is just negation and the temporal variations on the crossing stencils vanish. In general go to those frames by gradients identically zero at the ends. Extending those gradients by odd site reflection and using covariance gives precisely the same changes on the retained endpoints. The calculation is local at either end and does not require a simultaneous temporal gauge through both ends. Since $P_b$ commutes with $\theta$, its odd input has zero spatial output at the ends.

Take any output velocity $v$, with the unobserved spatial end velocities set to zero. Let $S_b$ be the full flat minimum matrix on the double, in angle units, for input curl energy at fixed $P_b$. It agrees with the minimum at fixed relative $Q_b$ in these units. To see this, a lift with the specified relative average has full average differing by a coarse gradient. Correct it by a fine gradient with the required values at the coarse sites. In the reverse direction prescribe the corresponding block means of a scalar, since $Q_b$ maps gradients to gradients of block means. Both corrections have zero cost. This uses the [two maps in Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1206) on the *whole* doubled torus.

The constrained minimum on the interval at zero spatial traces has value
$$
 \min_{\substack{P_\partial u=v\\ \operatorname{tr}_{\rm ends}u=0}}
                   \|du\|_+^2
              =\tfrac12(E_-v,S_b E_- v).
                                                                    \tag{2}
$$
Here $d$ is the increasing exterior differential and the subscript $+$ denotes the interval with the weights above. An odd extension doubles that energy, and projecting an arbitrary lift of $E_-v$ to its odd part preserves its constraint and cannot increase the energy. In particular the terminal multiplier in the first variation of the half squared energy is $\lambda=(S_b E_-v)|_{\rm out}$, with no endpoint displacement derivative. It is divergence free off the coarse row vertices.

Take $v$ supported on one output link of unit magnitude. There is a minimiser $u_v$ with
$$
                |du_v(p)|\le C b^{-2} e^{-c\,d(p,e)/b},           \tag{3}
$$
using distance to that link $e$ in the interval and allowing its reflected copies on the double. In addition one can arrange $|u_v(f)|\le C e^{-c\,d(f,e)/b}$. These are consequences of [Core's background derivative](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6937) on the full sequence with last mesh as length unit. Use the derivative in the relative representative at identity, where the input velocity is the physical form multiplied by $1/b$ and an input difference gains another $1/b$. At the trivial field it minimises the quadratic form on the relative constraint. Project to the odd part on the double. The site correction from the relative to the full average uses the derivative of the site factors of Core, bounded by $C b$ times the supremum of the input angle on each final block, as also follows from (3) of the hard response calculation. It is odd as a site field, hence zero at the ends. It can be extended by zero at noncoarse sites for the correction. It leaves the curl unchanged. In particular the link bound of order one here allows the gauge correction. On layer $n$ the weighted distance in Core is in units $b$, and the two reflected sources give the bound in (3). The periodisation is harmless on the compatible periods in the theorem. This use of the minimiser involves no assertion about the probability on a constrained fibre.

## The boundary current including its frame term

At an end let $C_b^x r$ be the sum of the successive mean connector integrals for the **spatial** static cochain with temporal components zero, as in (3) of [the hard response calculation](YM4_Core_Coherent_Response.md#the-two-linear-maps-in-core). More precisely evaluate that formula at the end sites on the time-independent extension of $r$, using the spatial translated averages and the marginal weights on the spatial coordinate orders. Time steps do not contribute, and the marginal orders are uniform. Let $C_{\rm end}$ be the corresponding site array on the two end grids, zero on other coarse sites.

For any variation $a$ with spatial traces $r=(r^0,r^P)$,
$$
  (du_v,da)_+
      =(\lambda,P_\partial a-D^0 C_{\rm end} r)
                                     +(j_v,r)_{\rm ends}.          \tag{4}
$$
The last term is a sum over the two rows. At each end $j_v$ is the signed mixed curl of $u_v$ on the first temporal interval at that link, with sign from the temporal difference, and in particular
$$
                |j_v(x)|\le C b^{-2} e^{-c\,d(x,e)/b}.            \tag{5}
$$
To check (4), subtract the variation supported only on the two spatial end rows and use stationarity for what remains. On a row-supported variation the left side is just the first mixed curl pairing, since the spatial trace of $u_v$ is zero. In the extension of the row-supported variation, internal spatial variations are zero and all external reflected ones are twice the row variation. The positive spatial output stencils do not meet the row. The straight temporal average sees no temporal variation. In the site factors at the end the external double value and the internal zero give exactly the static value by symmetry, equivalently by subtracting the static extension and using the oddness of the remaining field there. Thus $P_\partial a=D^0 C_{\rm end}r$ on the row-supported variation. This proves (4). Identity (5) is the gain from the boundary condition. For a column in temporal gauge from the end the tangential velocity at $h$ layers, before a gauge adjustment at its other end, is a sum of $h$ such curls.

The endpoint term cannot be omitted in a fixed common-frame calculation. For example for a fine pure gradient the left side of (4) vanishes and the right side has the coarse site differences of the *spatial block means* of the fine scalar. This follows from the distinction between $P_b$ and $Q_b$. Equivalently the divergence of $j_v$ balances the coarse charges distributed by these block means. The identity includes both ends even when the same measured row occupies both.


## A local identity in the interacting integral

We now work with the original Wilson probability. This part is for $b\le K^\epsilon$ with a sufficiently small fixed $\epsilon$, including a growing number of steps. Choose an output link $e$ within $C b$ of the lower end; the upper-end version is identical. Use a patch of radius $C b K^{\epsilon}$ with fixed spare multiples, increasing the radius by a fixed power of $K^\epsilon$ if needed for the frame paths. All action and projection stencils mentioned below fit in this patch and a fixed enlargement. Coordinate errors denoted by $O(K^{-c})$ refer to sufficiently small $\epsilon$ first. A logarithmic width growing more slowly than every positive power can also be used for $b$.

For the row vertices choose frames based at an end-row root using fine row paths. At the internal output vertices use coarse paths from the boundary with the appropriate row start. Use, for instance, temporal columns from their bases, and extend these frames to the remaining fine sites within their blocks. Use the prescribed row frames for the fine row itself. These are fixed deterministic paths in the relevant fields. All output frames use only $R,Y$. In these frames write $r,y$ for the $\sqrt\beta$-scaled clipped link logarithms on the fine row and the output respectively. The two copies of the row at opposite ends represent one physical row; contributions of the remote end to a local formula below are exponentially small. For the correction use the following measurable change of the output. In the fine row frames rotate the coarse sites at the end by
$$
                 \exp[-C_b^x r(y)/\sqrt\beta],
$$
and use identity on all other vertices. Apply this on the patch with a spare margin. Equivalently conjugate these rotations back to the original frames and then act on $Y$. This defines $Y^\circ$. Its internal edges are unchanged and every transformation at an end is prescribed by $R$. In particular it changes no function of the output invariant under the site rotations there. Write $y^\circ$ for its scaled logs in the same base frames. This local change is used at fixed $R$; it does not require knowing $R$ from the two observed sides.

For a unit direction $v$ on $e$ in these base frames let $D_v$ differentiate the link of $Y^\circ$ by left multiplication in the indicated direction, holding the frames fixed at the point of differentiation. As a vector field on the output this means the corresponding coefficient in original coordinates, evaluated at $(R,Y^\circ)$ by undoing the prescribed endpoint transformation. Let $\lambda$ and $j_v$ be from (2)–(5), truncated in the displayed pairings outside the patch. There is a common smooth local cutoff $\eta$ equal to one except for probability smaller than every inverse power, such that
$$
   \left|\mathbb E_\mu\left[
       \frac{\eta}{\sqrt\beta}D_v\Phi(R,Y^\circ)-
            \Phi(R,Y^\circ)\big\{(\lambda,y^\circ)+(j_v,r)\big\}
                                 \right]\right|
                        \le C K^{-c}\|\Phi(R,Y^\circ)\|_2 .        \tag{6}
$$
It suffices that the table be bounded and smooth with bounded derivatives in the differentiated output variables at the fixed cutoff. Dependence on the measured row and the other output arguments is unrestricted. The cutoff can be omitted with an additional error $O_q(K^{-q})\|D_v\Phi\|_\infty$ for any fixed $q$. The same computation works under bounded positive selectors at fixed clearance by including them before integrating by parts.

Here are the fibre and error details.

* For each affected interior output choose a private fine bond crossing the corresponding two-block face as in [the hard average calculation](YM4_Core_Coherent_Response.md#returning-to-the-microscopic-probability). For a temporal link leaving the end, use the central crossing in the **physical** half. It has coefficient $b^{-3}$ at identity in link-angle units and occurs only in that output. Indeed the crossing is at time $(b-1)/2$ from the end and the paths used for the reflected spatial links of the starting block reach at most that last site, never the crossing link itself. For a spatial link in the first interior layer its crossing lies in the positive blocks. Its bond is unused in the end extension; the same geometric support assertion holds at the other end. The endpoint rotations depend only on $R$. Thus no pivot is a pin, and their differential to affected outputs is block diagonal. In a fixed small frame chart the inverse norms are at most $2b^3$, after reducing $\epsilon$ as below.
* Truncate $u_v$ to a slightly smaller inner patch, using the pointwise bounds after (3). The flat output response is $v$ up to a tail $O(K^C e^{-cK^\epsilon})$, since $P_\partial$ has fixed range in final units and polynomial row bounds. The weights $\lambda$ also have exponential tails in final units, by polarisation of (2) and the curl bound (3) on two lifts. On the true field vary each incoming link by the truncated velocity in its base frame. It vanishes on the pinned row. Correct the output discrepancies by the inverses at the private bonds to prescribe exactly the velocity $v$ on $Y^\circ$, zero on every other output. The derivative from the additional endpoint rotation is just the rotation of the outgoing tangent, since the incoming pin is fixed.
* Take $\eta$ supported where all needed microscopic plaquettes are within $2 K^{-1/4}$ of identity and equal to one up to $K^{-1/4}$, using squared chord cutoffs. In a fine tree frame all links in the region, the extension, and every average are within $K^{C\epsilon} K^{-1/4}$ of identity by path fillings and iteration of the fixed-size maps. The row correction also has this bound. Passing to the specified frames and taking their derivatives costs at most another fixed power of $K^\epsilon$ since all are products of polynomial length of these same entries. The exponents $C$ are independent of $\epsilon$ at fixed choices of the enlargement powers. Thus the correction to the truncated velocity, before dividing by $\sqrt\beta$, has norm at most $C K^{C\epsilon-1/4}$ there by Taylor and the pivot bounds. On the stronger success with plaquettes bounded by $(1+\log K)^{12}/\sqrt\beta$ it is at most $K^{C\epsilon}(1+\log K)^{C}/\sqrt\beta$. Both failure sets cost less than every inverse power by the microscopic plaquette bound and the polynomial count.
* Multiply the corrected field by $\eta/\sqrt\beta$ and integrate by parts against $\Phi$. Its Haar divergence has second norm at most $K^{C\epsilon}(1+\log K)^C/\sqrt\beta$ after charging the cutoff derivative on the exceptional shell. This includes all derivatives of the chosen frames, the corrected output direction and the inverses. Indeed only incoming variables in the finite patch are differentiated; pivots, local products and frame operations have first and second derivatives polynomial in $K^\epsilon$ on the smaller chart. Affected decisions of the average are constant on this support. All other measured bonds have zero variation. In the leading potential derivative of the Wilson action the frames can be held fixed. On the stronger success it equals $(du_v,da)_+$ up to $K^{C\epsilon}(1+\log K)^C/\sqrt\beta$ in absolute value, where $a$ is the incoming scaled log array. Use zero extension beyond the margins for this linear formula. Every discarded term is bounded on the cutoff by a polynomial, so this error also holds in second norm after removal of the exception.
* Apply (4). The measured scaled logs are $P_\partial a$ up to the same Taylor error; also $y^\circ=y-D^0 C_{\rm end}r$ up to that error. The measured frame convention is important in both statements. The remote row and terminal contributions beyond the patch cost $K^C e^{-c K^\epsilon}$ using the lift tails. All retained variables have polynomial bounds with the clipped logarithms, also off the chart. This proves (6) by Cauchy–Schwarz.

Thus, for the conditioned Wilson integral and this choice of observation, the boundary multiplier couples to a fine current with the pointwise $b^{-2}$ gain. Equation (6) is local in the differentiated link, and its error has not been multiplied by the number of links on a physical sphere.


## Carrying the first derivative to a coarser spatial row

Let $c=L^m$ divide $b$, with $1<c\le b/10$. In this section $c$ denotes a spacing. Let $T_c$ be the relative spatial segment average in link angles, $P_c^x=T_c+D^0 C_c^x$ its full version and $A_c$ the site mean. In particular
$$
 T_cD^0=D^0 A_c,\quad
 P_c^xD^0\phi=D^0(\phi|_c),\quad C_c^xD^0\phi=\phi|_c-A_c\phi .
$$
The full version is the derivative obtained on a static spatial field from the plain Core average. Use the marginal coordinate-order weights from (4). Sum the directed current $j_v$ across each common face of two adjacent $c$-blocks on the row. Denote the result by $j_v^c$, in the same orientation. Then
$$
 \begin{split}
  (j_v,r)-(\lambda,D^0 C_b^x r)
     ={}&(j_v^c,P_c^x r)-(\lambda,D^0 C_{b/c}^x P_c^x r)
                                      +(q_v,r),\\
  q_v={}&j_v-T_c^{\rm t}j_v^c,\qquad d_x^*q_v=0 .                 \tag{7}
 \end{split}
$$
Endpoint arrays are extended to boundary sites as in (4), with the same convention for both ends. The charge is essential in (7).

Indeed write $\sigma=(D^0)^*\lambda$ on the coarse end sites, with zero off them. Applying (4) to pure fine gradients gives $(D^0)^* j_v=-A_b^*\sigma$ at the end. Summing over $c$-blocks gives $(D^0)^* j_v^c=-A_{b/c}^*\sigma$ since the blocks are nested and cross-face terms are the only ones remaining. This proves the zero divergence assertion. Applying (3) of [the hard response calculation](YM4_Core_Coherent_Response.md) to the composition gives
$$
        C_b^x r=C_{b/c}^x(T_c r)+(C_c^x r)|_b.
$$
Substitute $P_c^x r=T_c r+D^0 C_c^x r$. The two terms involving $A_{b/c} C_c^x r$ cancel by the charge identity, proving (7).

There is a uniform estimate with **no area factor** on the remainder in this deterministic equation. Use any $\alpha>0$ strictly below the Hölder exponent of [Core's background derivative](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6955). For arbitrary output velocities $v$, including a simultaneous array on the whole period,
$$
           |(q_v,\tau_{\rm ends} z)|
                    \le C (c/b)^{1/2+\alpha}\|v\|\|d z\|_+        \tag{8}
$$
on all input link cochains $z$. The two ends are separate even if their readings agree. This is a bound on the linear remainder, and $\alpha=0$ uses only (3). Here is the proof.

For clarity use $r$ for the end-row array and one end at a time. Let $L_E$ be the sum of $|v_e|$ times $e^{-c' {\rm dist}(e,E)/b}$ over the output edges, for $E$ an end block of side $b$. Thus $\sum_E L_E^2\le C\|v\|^2$ by the absolute row and column sums on the coarse lattice. Bound the variation of $j_v$ over each pair of $c$-blocks by $C b^{-2}(c/b)^\alpha L_E$ with the adjacent $L_E$ included. This is the first-difference Hölder bound in Core in final units applied to the curl in the representative before its gradient correction. One may cover adjacent last cells by a bounded number of the interior patches in that theorem. The curl removes the axial gradient at identity. The transpose $T_c^{\rm t}$ interpolates the means of the two parallel faces linearly between them, since the translated-segment counts are triangular; on a shared face it assigns exactly the mean of that face. Hence $q_v$ has the same pointwise bound as this variation and has zero total across each shared face. In particular, with $F_c$ the set of all crossing edges,
$$
     \|q_v\|_2^2+c\|1_{F_c}q_v\|_2^2
                     \le C b^{-1}(c/b)^{2\alpha}\|v\|^2.         \tag{9}
$$

There is an array $p$ of spatial plaquettes with $d_x^*p=q_v$ and
$$
             \|p\|\le C c(\|q_v\|+\sqrt c\,\|1_{F_c}q_v\|).
$$
For each shared face take the column of crossing entries, of sum zero, and complete it to a divergence-free current in the two adjacent cubes. In each cube the required divergence has sum zero and is supported on its boundary face. It admits a link solution of norm at most $C\sqrt c$ times the second norm of the face entries. Indeed the scalar trace on that face after subtracting the block mean has norm at most $C\sqrt c$ times the norm of the spatial gradient, by averaging along perpendicular lines and applying Poincaré in the block. Duality on the space of gradients gives the solution. Subtract these completions from $q_v$. The rest is a sum of divergence-free currents on individual cubes. For each cube or pair of cubes use the interval-complex argument of (6) of [the packet estimate](../04-Wilson-RG/YM4_Packet_Suppression.md#deterministic-response-for-an-entire-packet) to write the current as the codifferential of an internal two-form of norm at most $C c$ times its norm. Use bounded overlap to obtain the asserted $p$. This argument controls the possible winding of the current by its zero total on each face.

Taper $p$ linearly to zero through $c$ time units from the end. The discrete Bianchi telescoping (9) of the packet estimate costs at most $C(c^{-1}\|p\|^2+c\|q_v\|^2)^{1/2}\|d z\|_+$. Apply (9) above. This proves (8).

### Use of (7) in the probability identity

For a single output direction in (6) or a bounded number of them, the size in second norm of the scaled row error $(q_v,r)$ is at most
$$
                     C(c/b)^{1/2+\alpha}\|v\|+O(K^{-c_1}).        \tag{10}
$$
Indeed keep the local plaquette completions in the preceding proof for blocks in the patch, discarding the rest with the exponential lift tails. Equivalently taper first outside a smaller interior of the frame box by discarding whole face and single-block completions. Both norms in (9) for the resulting cochain obey the same upper bound, since the completions have bounded overlap and the same current costs. Its pairing with the row logs is the pairing of its filling with the scaled rooted plaquette readings up to the small Taylor error in (6). To use the moment bound for this filling at time zero, its norm after projection to curls is bounded by (8) via duality against arbitrary four-dimensional cochains; the same proof works on the cover for the truncated completions. Thus the [curvature identity](../04-Wilson-RG/YM4_RG_Curvature.md#the-local-equation-with-all-curvature-components) gives (10), with the first-norm error suppressed by decreasing $\epsilon$ so the patch and the first norms fit that estimate. This applies also at the identified end of the time circle by lifting to the cover. The same conclusion holds after a fixed selector tilt by domination for this error.

Restore the unrotated output in (6) and combine its contribution with the row terms by (7). The coarser row in (7) can be read as the scaled log of the ordinary spatial iterate $M_x^m R$ taken in the restricted fine-row frames, up to $O(K^{-c_1})$ in second norm, by Taylor on the regular set. In particular the coarser endpoint term is the one appropriate to this new spacing. The argument has removed a part of the boundary response without requiring smallness of the eliminated degrees of freedom in a pointwise norm. The true second-norm comparison (10) uses local frames on a patch; the deterministic estimate (8) alone does not prove a period-wide second-norm bound for a field-dependent arrangement of those frames.
