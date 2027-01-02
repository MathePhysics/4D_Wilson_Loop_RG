# Conditional exchange of centre defects on the Wilson sequence

Let $G$ be the compact connected simple gauge group in the Wilson construction, $Z=Z(G)$ and $\pi:G\to G/Z$. Use the original Wilson probability with the positive distant selectors of [the fixed-vector construction](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state). Write $\nu$ for this probability, with period $S$, mesh $h_K$ and the remaining indices suppressed. We always take the cutoff limit at fixed period before the period and selector limits. Denote the spatial links at time zero by $X_0$. Let
$$
     \mathscr Q_b=\sigma\{\pi(U_e): e\text{ has both ends at times in }
                                   [-b h_K,b h_K]\}
$$
with the full spatial period retained, including the time links between the layers. The integer $b$ below is independent of the period, cutoff and selector. This is the **pushforward of the given measure**. There is no change to an action written in a different representation.

For any bounded gauge-invariant family $F$ supported on a fixed compact subset of strictly positive time,
$$
 \boxed{\displaystyle
     \lim_{\rm ord}\big\|\mathbb E_\nu[F\mid X_0]
                  -\mathbb E_\nu[F\mid\mathscr Q_b]\big\|_2=0.}   \tag{1}
$$
As throughout the row construction one can take the same ordered extraction on the bounded families. The limit holds for arbitrary such families by extraction. The statement for a centreless group follows from the time comparison below without using the exchange.

In particular **every physical vector**, including $p\Omega$ for a projection in a prescribed local centre, has a representative in the probability second-norm closure of the bounded gauge-invariant families on $\mathscr Q_b$. This uses the same row isometry as [the periodic predictions (26)–(27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). We also give a local version for the compression of a row reading.

## Exchange at fixed cutoff

Choose a small threshold $\delta$ so that two elements of $G$ differing by a nonidentity central multiplier cannot both have $1-\operatorname{Re}\operatorname{tr}(U)<\delta$. This is possible by faithfulness and finiteness of $Z$. Call the other plaquettes marked. We use just the [Wilson sparsity bounds (M1)–(M2)](../../../FIXED_VOLUME_FLUX.md#2-uniform-sparsity-at-the-microscopic-scale), for this threshold on $G$. The cochains used here take values in the centre of $G$ itself.

There is an integer $k$ such that, for every fixed integer $D$, the probability of $k$ or more marked plaquettes in any box of radius $D$ in lattice units tends to zero. In fact the upper bound before selection is $C_{D,k}(S/h_K)^4 e^{-c_1 g_0(K)^{-2}k}$. Choose $k$ by the bare-coupling window before choosing $D$. At each fixed selector stage the change of probability has a bounded density independent of the late cutoff. This is where the order of the limits matters.

Take two conditionally independent samples $U,U'$ given $\mathscr Q_b$. On the observed links write $U'_e=z_e U_e$ uniquely with $z_e\in Z$. Write the cochain operation additively. The relative plaquette field is $\theta=dz$. In the interior of the observed region $d\theta=0$, and every plaquette in the support of $\theta$ is marked in at least one of the samples. Both individual laws are $\nu$, so the sparsity bound applies by a union bound, without any independence assumption about the marked sets.

Group the support by dual plaquette adjacency along dual edges, including all plaquettes sharing a given dual edge in one component. Adjacency moves the centre by at most two in lattice units. Take, for example, $D=1000(k+1)$ and $b=100D$. Except on an event of vanishing probability each component has less than $2k$ plaquettes, since the first $2k$ in a connected exploration would fit in one $D$-box, contradicting the two sparseness bounds. Use as the good event the component size bound itself. It depends only on the support of $\theta$.

Select **all** components meeting a spatial plaquette at time zero. They lie strictly inside the observed time band and are closed dual two-cycles. Indeed the four-dimensional cube identity giving $d\theta=0$ uses only plaquettes belonging to the same component when nonzero. Each selected component lifts to a box of diameter $O(k)$ in lattice units, since the period in sites tends to infinity. In that box bound the dual cycle by a dual three-chain, for example by the cubical contraction to a fixed vertex one coordinate at a time. The contraction is linear over the finite coefficient group and uses only the enclosing box. Choose the lift, box and contraction from the support alone, projecting the result back to the torus. By duality there is a one-cochain $c$ supported in the interior of the band, with room for every plaquette incident to its links, satisfying
$$
          dc=\theta\ \text{on the selected components},\qquad
          dc=0\ \text{elsewhere}.
$$
Sum the fillings when their boxes overlap. The choices give $-c$ when all selected signs are reversed.

On the good event perform
$$
                 U_e\mapsto c_e U_e,\qquad
                 U'_e\mapsto c_e^{-1} U'_e,                      \tag{2}
$$
using multiplicative group notation on links. On the bad event do nothing. On a selected plaquette this exchanges the two holonomies in their respective original frames because the relative multiplier is central. Other plaquettes do not change. The relative two-cochain changes sign exactly on the selected components. The support remains fixed, so (2) is an involution, also for elements of order two.

This involution preserves the conditional pair law. At fixed quotient links the lift coordinates have counting measure on the finite central fibres before applying the Wilson weights. With the other links fixed the transformation is a permutation of these fibres in the pair. It preserves the product of Wilson weights plaquette by plaquette, and the two conditional normalisers depend only on the fixed quotient data. The selector readings are outside the changed links, at the stages with the prescribed distant placements. Equivalently one can omit the initial selector separations for which this clearance has not been reached. This is an identity of the actual unblocked integrations.

The first transformed zero row differs from the original second zero row by a **flat** central one-cochain, since $d(c-z)=0$ on all spatial plaquettes there. Thus (2) exchanges the values of every row function invariant under flat central multiplications. The invariant need not be a function of the quotient row. In particular on the torus the argument has not discarded possible periods of a flat cochain.

If $Y$ is such a bounded row function, and $D'$ is a bounded reading unaffected in the first sample by (2), then
$$
 \left|\mathbb E_\nu[\bar Y D']-
       \mathbb E_\nu[\overline{\mathbb E_\nu[Y\mid\mathscr Q_b]}D']\right|
          \le 2\|Y\|_\infty\|D'\|_\infty\,\Pr(\mathrm{bad}).     \tag{3}
$$
Here $D'$ can use all links outside the band and all quotient links. Indeed replace the first $Y$ by the second in the paired integral, paying only the bad event, and use conditional independence. For any finite outcome partition of such $Y$ the same replacement holds against one bounded table of the outcome and the unchanged data, without an outcome count.

## Applying the exchange to the physical prediction

Let $f=\mathbb E_\nu[F\mid X_0]$ and $q=\mathbb E_\nu[F\mid\mathscr Q_b]$. The function $f$ is invariant under all flat spatial central multiplications. Extend such a multiplication to every spatial row identically, leaving the temporal links alone. This preserves every Wilson plaquette. On a fixed contractible box a flat central multiplication is a site gauge transformation. At sufficiently large period the support of $F$ and each of the individual compact readings in the selectors are in such boxes. Each is gauge invariant by [the restart construction in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1540). The boxes need not be the same. This proves the invariance of the conditional mean by change of variables, including for twists with nonzero period. The statement uses the explicit preparation of the vacuum. No exhaustion of any electric sector is involved.

Take $Y=f$ and $D'=F$ in (3). It follows that
$$
                  \langle f,q\rangle=\|f\|_2^2+o(1).             \tag{4}
$$
There is also an upper bound in the opposite direction, needed because $\mathscr Q_b$ includes several times. For any fixed compatible $s>0$ below the clearance of $F$, the band is eventually in the past of row $s$. Keep a common remote row at $D=S/2+2s_0$ for $0<s<s_0$ as in [the periodic identity (26)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). The past arc runs from $D$ to $s$ through zero. Its conditional prediction of $F$ uses just $X_s,X_D$ by the plaquette product and the separation of the two selector pieces. Hence
$$
            \|q\|_2\le\|\mathbb E_\nu[F\mid X_s,X_D]\|_2 .
$$
The ordered limit of the right side is $\|[\tau_{-s} F]\|$ by [remote-face removal (8)](../10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions) on that fixed compact input and bounded displacement of the selector averages. At zero the corresponding norm is the ordered limit of $\|f\|_2$. The strict margin makes these upper vectors continuous as $s\downarrow0$, by reserving a fixed positive heat before $F$. First take the ordered limits at each fixed $s$, then decrease $s$. This yields $\limsup_{\rm ord}(\|q\|_2^2-\|f\|_2^2)\le0$. Expanding the squared distance with (4) proves (1).

The gauge action descends to the quotient links, and the conditional means can be chosen gauge invariant by averaging. The [positive-selector restart comparison](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history) approximates sufficiently translated Wilson list vectors by these bounded compact upper inputs, with the cutoff and volume limits before increasing restart depth. Their closed complex span contains the physical space by positive heat analyticity. Thus (1) extends to every physical vector by the isometry and closedness. In particular for two bounded restart inputs the physical Gram pairing can be computed as the limiting pairing of the two quotient-band predictions. We have never put a bare divided Wilson trace in the bounded-function estimate (3).

## A local replacement

Let $B$ be a fixed contractible spatial grid box in a coordinate chart with a positive spare spatial margin. Use a gauge-invariant row reading $Y$ of bound one supported there. Condition the two samples only on quotient links in the $b$-step enlargement of $B$ in all four directions. Select the difference components meeting a spatial plaquette of $B$, including a layer of plaquettes enclosing the support if needed. The same bounds keep all their fillings in that enlargement. On the original box the residual central cochain is exact, by contractibility. Hence (3) holds with the **local** conditioning field and arbitrary unchanged first-sample data. These include all distant readings, as well as the entire quotient field in the first sample. One may use any finite contractible cubical neighbourhood with the indicated room, or fill the required cycles inside the observed region and select all components meeting the chosen fillings.

For physical vectors $u,v$ approximate their row values by bounded predictions on the full quotient band using (1). Their product is unchanged by the local exchange. Apply (3) to it first at fixed approximation bounds and then remove those bounds by Cauchy–Schwarz. Writing $Q_B$ for the local conditional mean of $Y$, we obtain
$$
         \lim_{\rm ord}\mathbb E_\nu[
                     \overline{(ju)_0}\,(Y-Q_B)\,(jv)_0]=0.      \tag{5}
$$
Here and in (5) representatives are understood in the ordered probability limit. In particular the whole compression of any bounded compact gauge-invariant row reading is unchanged on replacing it by this local quotient reading. Its time support has width at most $2b h_K$. This does not assert equality of the two unprojected random variables.

If the raw bounded row variable itself has a physical vacuum column, take $u$ to be that vector and $v=\Omega$ in (5). Orthogonality of conditional expectation then gives $\|Y-Q_B\|_2\to0$ in ordered limit. For a row multiplier obtained instead by first projecting a raw observation onto the continuous row part, one can take averages of compatible distinct translates tending to zero as in [the germ calculation](../07-Grids-and-energy/YM4_Separate_Times.md#the-continuous-part-of-a-germ). For the raw-minus-conditional difference, (3) against the translated difference at any fixed nonzero lag gives zero covariance in the limit, since the two enlarged windows are disjoint. Thus the difference averages have squared norm bounded by $4/N$ for $N$ translates. This places the continuous projection in the **local quotient germ**. Use bounded clips first and then second-norm closure for square-integrable projected readings.

## Local representatives for entire positive-time packets

There is a version that keeps spatial compactness. Let $F$ have modulus at most one in a fixed contractible space-time box strictly above the reflecting plane. Define $F^{\pi}$ to be its conditional mean from the quotient links of the $b$-step enlargement of this box. In the selected reflection space
$$
                             [F]=[F^{\pi}].                        \tag{6}
$$
For this statement use a gauge-invariant $F$. An arbitrary bounded packet with strict clearance can first be averaged over the site gauges of its supporting box. Its difference from that average has zero reflected norm since the other packet is on disjoint sites.

To prove (6) select all components meeting **any plaquette of the four-dimensional box**. Its enlargement accommodates all their fillings on the same good event. After the exchange the relative central one-cochain is flat on the box and therefore a gauge. Use (3) with $Y=F$ and $D'$ the reflected conjugate of $F-F^\pi$, which has disjoint support for sufficiently large cutoff. The reflected squared norm of the difference is at most $4\Pr(\mathrm{bad})$. This proves (6) directly in the periodic measure. It also allows arbitrary bounded readings at fixed positive gaps on the two sides of the packet in the same identity. Conditioning on quotient links preserves gauge invariance by equivariance.

In particular the enlarged space generated by all bounded compact positive-clearance readings is equally generated by bounded gauge-invariant quotient readings of the same kind. The identification preserves the heat, since the packet can be translated with its representative and (6) is equality of vectors. For the Wilson sector use the quotient representatives of the bounded restarts before taking their closure.

## Computing the representative without the outside measure

Enlarge the fixed integer $b$ if necessary. Let $\mathcal D$ be the enlarged cubical box of (6), the enlargement of a spatial box in (5), or the entire periodic spatial band of (1). For quotient data $Q$ in $\mathcal D$ choose link lifts $V$. Put $a(U)=1-\operatorname{Re}\operatorname{tr}U$. Define
$$
 \mathcal L_{\mathcal D}Y(Q)=
 \frac{\displaystyle\sum_{\zeta\in Z^{E(\mathcal D)}}
      Y(\zeta V)\exp\!\left[-\beta\sum_{P\subset\mathcal D}
                                     a((d\zeta)_P V_P)\right]}
      {\displaystyle\sum_{\zeta\in Z^{E(\mathcal D)}}
         \exp\!\left[-\beta\sum_{P\subset\mathcal D}
                                     a((d\zeta)_P V_P)\right]} . \tag{7}
$$
Here the sum in the action uses only plaquettes with all links inside, including those on the faces, and $\beta$ denotes the coefficient in the Wilson weight. We use one orientation per link and per plaquette. All boundary lift variables are summed. Changing the section permutes the sum, and gauge transformations have lifts at all sites, so (7) is gauge invariant for invariant $Y$. We claim, uniformly for the readings of modulus at most one with the support and flat invariance required in each case, that
$$
  \lim_{\rm ord}\|\mathbb E_\nu[Y\mid Q]-\mathcal L_{\mathcal D}Y(Q)\|_1=0 .
                                                                    \tag{8}
$$
For a joint partition this also holds in expected total variation, with no factor for its size. In the periodic band case $Y$ is a function of the central spatial row invariant under flat central multiplications.

Draw $U$ from the original selected measure and, given its quotient links in $\mathcal D$, draw $U'$ on $\mathcal D$ by (7). We prove that the relative field $\theta$ again has bounded components with probability tending to one. There is nothing to check if $Z$ is trivial. Otherwise make the marking threshold small enough at the start that
$$
      a(zU)-a(U)\ge d_0>0
        \quad (z\ne 1,\ z\in Z,\ a(U)<\delta).
$$
This follows by compactness and continuity at the identity. On other plaquettes the difference is bounded below by $-2$.

Choose $k$ from the sparsity bound on the **first sample alone**. Choose $n_0$ sufficiently large that $3k(d_0+2)/n_0<d_0/2$, subject also to the counting requirement below. Take the sparsity box radius greater than $10n_0$ and the working margin $b$ greater than $100n_0$. In a connected set of $m\ge n_0$ plaquettes at most $3km/n_0$ distinct plaquettes are marked on the good first sample. Indeed a spanning-tree walk visits all the plaquettes in at most $2(m-1)$ steps. Partition its list of visits into consecutive groups of $n_0$ visits, including the last partial group. Each of the at most $3m/n_0$ groups fits in a sparsity box. Thus the action excess of $U'$ over $U$ on any such relative component is at least $d_0 m/2$ before multiplication by $\beta$.

In a contractible box every component of $\theta$ is a closed relative difference on the available plaquettes, in the sense that it is a cocycle for every three-cell of the box. This follows by the same common-edge adjacency rule, also at the boundary. It is exact because the box has vanishing second cohomology. For the periodic spatial band, each component of size below $n_0$ is exact for all sufficiently fine cutoffs. It is closed, and in each of the three spatial coordinate two-torus classes one can choose a representative missing its support. These classes detect $H^2(\mathbb T^3\times I;Z)$, for instance by retracting to a spatial slice and using the cellular product of three circles. Since $\theta$ itself is exact, **the union of all components of size at least $n_0$ with their coefficients is exact**, even if some separate large components have nonzero periods.

Fix that union and its coefficients, of total size $m$. Subtract a chosen primitive of it from the second lift labels. In counting this is an injection from the event with that specified union into all possible lift labels at the same $Q$. It removes precisely the indicated difference plaquettes and changes no other internal plaquette. There is no constraint on the boundary lift labels in (7). Conditional on the first sample the probability of the specified union is therefore at most $\exp(-\beta d_0m/2)$, by comparison with the full denominator of (7).

Writing $N=S/h_K$, the number of specifications for given $m$ is at most $C^m(C N^4)^{m/n_0}$. A connected set of size $j$ costs a starting plaquette and at most $C^j$ choices by its tree walk in the bounded-degree adjacency graph, including its coefficients. The ordered lists of sizes cost at most $2^m$ and there are at most $m/n_0$ components. Fix $n_0$ sufficiently large that $4\log N/n_0\le\beta d_0/4$ at all sufficiently late cutoffs at every fixed period, by the same bare-coupling bound. Summing over $m\ge n_0$ gives $o(1)$. All the choices of fixed radii and margins can now be made. This proves the joint component bound without assuming an estimate for the free law by itself.

On this event apply (2) using local fillings only for the components meeting the support or its designated fillings as above. The transformation preserves the actual joint density of the new pair. Indeed the only changed first-sample plaquettes are strictly internal, where the two actions have identical coefficients. The second-sample normaliser in (7) is unchanged. The exceptional event for this transformation is defined by the relative component sizes, regardless of whether $U$ passes its sparsity bound. The latter was used only for the probability estimate. Thus the integral identity now compares $Y(U)$ with $Y(U')$ against **any** bounded function of $Q$. Taking the sign of the conditional difference proves (8). For a partition take the sign separately on each outcome, using a single bounded table. Boundedness gives the second-norm version for bounded scalar readings. This proves (5) and (6) with the explicit rule in place of the conditional average as well.

## Two independent lift sums at a prescribed sphere

Fix $R>0$ and a finite outer cube large enough to contain the sphere with a spare margin. There is a fixed integer $C$ such that one may retain on the zero row all spatial links in the inner ball up to radius $R-C h_K$ and all spatial links from radius $R+C h_K$ to within $C h_K$ of the outer cube boundary. Denote the two configurations modulo separate site gauges by $I_-,I_+$. Let $Y_K=Y_K(I_-,I_+)$ have modulus at most one, with arbitrary joint dependence. There are disjoint four-dimensional regions $\mathcal D_\pm$ on their own sides and of temporal half-width $b h_K$, such that the two sums (7) act on this table independently. With $\mathscr Q^{\rm all}$ the field of quotient links on the whole periodic lattice,
$$
 \left\|\mathbb E_\nu[Y_K\mid\mathscr Q^{\rm all}]
       -(\mathcal L_{\mathcal D_-}\otimes\mathcal L_{\mathcal D_+})Y_K
 \right\|_1\longrightarrow0 .                                    \tag{8a}
$$
The tensor product refers to the **conditional lift kernels at the given quotient configurations**. The quotient configurations themselves remain correlated. We may include the unchanged full links outside both regions in the conditioning field. This holds in expected variation for the joint outcome law.

Here are details of the geometry and of the cohomology issue in the exterior. Work in units of $h_K$ about a nearest lattice site to the prescribed centre. Write $r=R/h_K$. Use all closed unit cubes entirely in the ball of radius $r-2b-4$ for the inner complex. For the outer one take all closed unit cubes of a concentric lattice cube of half-side $L$ lying entirely outside the open ball of radius $r+2b+4$. Take $L$ approximating the chosen fixed physical half-side, so $L-r\to\infty$. Include all faces and take products with $[-b,b]$ in the time coordinate. The extra four units cover the shift of the centre. The $2b$ offset keeps the entire windows in their respective causal regions. One can take $C=10b+100$ with the earlier choice of sufficiently large $b$.

In any closed orthant the farthest and nearest corners of a unit cube determine the two respective radius conditions. Thus the inner union is preserved by radial contraction towards zero and the outer union by increasing the radius on each ray up to the outer cube boundary. On grid faces one uses the closed cube containing the point on the admissible side, and the coordinate comparisons remain weak inequalities. In particular the outer union retracts to the outer cube boundary. Both complexes have vanishing first cohomology. The exterior has a second cohomology class to check in the primitive argument for (7). Any small component of the relative two-cochain there has zero class. Indeed there are two concentric cubical surfaces at integer radii strictly between $r+2b+10$ and $L-2$, at the same time, separated by more than $10n_0$ for sufficiently fine cutoffs. Each represents the generator by the radial retraction. A component of fewer than $n_0$ plaquettes misses at least one of the two, so evaluates to zero on that generator. The total relative two-cochain is exact and hence the union of all large components is exact, as in the periodic band. This gives the same counting bound on both sides.

Conditional on the first sample, draw the two free lifts independently from (7). Select the components meeting plaquettes of the two smaller spatial complexes at time zero, taking the same cubical definitions with radii $r-5b$, $r+5b$ and outer half-side $L-5b$. These contain the requested links and again have zero first cohomology. Their margins accommodate all selected fillings. The simultaneous exchange in the two disjoint enlargements leaves the first sample's quotient links and its exterior links unchanged. On each smaller complex the remaining flat difference is a site gauge. Thus the joint outcome of the first sample is replaced by that of the two new samples on the good event. Taking bounded tables against the unchanged data proves (8a). In fact the constants $k,n_0,b,C$ can be chosen for any prescribed polynomial error power in $h_K$ at the cutoff stage. Increase $k$ in (M2) and then $n_0$ in the large-component sum. The prefactors can depend on the fixed period and selector bounds, so this is not a rate in the full ordered limit.

For physical $u,v$, pair the difference between $Y_K$ and the two-kernel reading with $\overline{(ju)_0}(jv)_0$. By (1) the product can first be approximated in first norm by bounded functions of the quotient links. Equation (8a) then gives zero in the ordered limit. Thus the replacement keeps **all physical matrix elements** even for a joint table with cutoff-dependent complexity. It does not show that either of the two kernels defines a physical multiplier in its own local algebra. Nor does it remove the missing spatial collar for an arbitrary observation.

## A reversible transition on the quotient data

Fix **one** compatible $s>0$ with $s/2$ on the translation mesh. Write $R$ for linear reflection in time $s/2$ including bond reversal. Use a copy $\nu^\circ$ of the selected law with its positive selector pair centred at this plane. The [translation averages of the selectors](../07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space) give
$$
                       \|\nu^\circ-\nu\|_{\rm TV}\to0             \tag{9}
$$
in the ordered limits. This comparison concerns two preparations on the **same periodic measure**. The shift changes only the selector factors. Their products change by a quantity tending to zero in first norm under the original periodic law, by the finite even moment estimates for the individual ray averages and Hölder, taking the restart depth limit before concentration. The common normalisation has a positive limit at each concentration stage. The same reasoning applies to the other fixed temporal shifts used below. It does not require a total variation comparison of a stationary chain with the periodic law on an entire unbounded spatial region.

At each sufficiently fine cutoff define the transition on $L^2(\mathscr Q_b,\nu^\circ)$ by
$$
                 L_{s,K} B=\mathbb E_{\nu^\circ}[RB\mid\mathscr Q_b].
                                                                    \tag{10}
$$
It preserves $1$ and nonnegative functions, is a contraction, and is self-adjoint by reflection symmetry. In addition it has nonnegative spectrum. Indeed the two windows are strictly on opposite sides for $b h_K<s/2$. Conditional on the full two reflecting rows the two arcs are independent with reflected laws, since the selectors are also a reflected pair. Hence
$$
        \langle B,L_{s,K} B\rangle
          =\|\mathbb E_{\nu^\circ}[B\mid X_{s/2},X_{s/2+S/2}]\|_2^2 .
$$
The transition uses the actual joint quotient marginal on the two windows, with the second window read in reverse order. No assertion of a Markov property for consecutive quotient observations at fixed cutoff is needed.

Let $j_b$ denote the isometry on the physical sector given by (1), initially on the larger space of bounded gauge-invariant upper packets at positive clearance. Its target is the ordered Hilbert limit of the spaces in (10). The isometry follows from (1) and (9), applied on bounded packets before taking the closure. Then
$$
                  (L_{s,K})_{\rm ord}j_b=j_b T_s .               \tag{11}
$$
To check the strong assertion, put $q(F)=\mathbb E_\nu[F\mid\mathscr Q_b]$. By (1), (9) and reflection, $Rq(F)$ differs in second norm by $o(1)$ from the **same spatial-row function** $\mathbb E_\nu[F\mid X_0]$ evaluated on $X_s$. This is because reflection takes a function of spatial links exactly to that function on the other row. The latter agrees up to $o(1)$ with $\mathbb E_{\nu^\circ}[\tau_s F\mid X_s]$ by translation and (9). Here conditional means of uniformly bounded functions are stable in second norm under total variation perturbations of the law. To see it choose bounded versions, subtract their defining integral identities against bounded functions of the conditioning variable, then pair with their bounded difference. This costs at most a constant times the total variation in squared norm.

By [remote-face removal](../10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions) we may put back the common remote row $X_D$ on that predictor with vanishing second-norm cost. Take $D=S/2+2s_0$ with $s_0>s$ fixed, using the [periodic conditioning identity (26)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). The result is the prediction of $\tau_s F$ on the whole past arc from $D$ through $s$, containing $\mathscr Q_b$. Thus conditioning once more gives
$$
           \|L_{s,K}q(F)-q(\tau_s F)\|_2\longrightarrow0 ,
$$
where the last change from $\nu^\circ$ to $\nu$ in the conditional mean again uses (9). This is (11) for the upper packets. Contraction and the bounded restarts extend it to the physical space. In particular the subspace reduces the limiting transition by self-adjointness. The same assertion holds for each fixed positive integer power, by iteration. On that subspace the transition is injective and its spectral logarithm is $-sH$. The spectrum may reach zero, so the logarithm is used on its spectral domain.

For a projection $p$ write $f=j_b p\Omega$ and $c=\omega(p)$. With $f_K$ denoting representatives, (11) gives
$$
         c-\langle p\Omega,T_s p\Omega\rangle
                  =\tfrac12\lim_{\rm ord}\mathbb E_{\nu^\circ}
                                   |f_K-R f_K|^2 .               \tag{12}
$$
One may first use bounded approximants to $f$ on both sides and then remove their error by the contraction bound. Within the conditionally independent pair given $\mathscr Q_b$ the two values of any such approximant at zero agree exactly. In (12) the data are instead on two different windows with their actual Wilson joint law. The centre exchange keeps **each** of these quotient fields fixed. It cannot by itself cancel (12).

For the two membership conditions let $\mathscr B$ be the sigma field of all **physical** bounded row multipliers lying individually in $M_R$ or $M_R'$. This includes the [admitted sharp measurements](../02-Reconstruction/YM4_Sharp_Multiplication.md) on the respective sides. They are represented in the quotient space by their columns on $1$. Indeed (1) identifies those columns in ordinary probability second norm, and multiplication on bounded functions extends to the physical vectors by truncating the latter. The generated multiplication algebra reduces the physical subspace. For $p\in M_R\cap M_R'$ and arbitrary physical $u,v$,
$$
   \mathbb E\!\left[\overline{j_b p u}\,j_b(1-p)v\mid\mathscr B\right]=0 .
$$
For a bounded function $D$ of these measurements its pairing is $\langle u,p M_D(1-p)v\rangle$, which is zero by the two commutations and bounded functional calculus on the physical space. Taking $u=v=\Omega$ gives
$$
       m=\mathbb E[f\mid\mathscr B]=\mathbb E[|f|^2\mid\mathscr B],
       \qquad 0\le m\le1,\qquad
       \|f-m\|_2^2=\mathbb E[m(1-m)] .
$$
The upper bound follows also by applying the identity to $1-p$. In contrast, (1) represents $f$ on $\mathscr Q_b$ with its whole spatial extent. The argument has not replaced $\mathscr B$ by that larger observation in the orthogonality identity.

## Conditional law of a whole future box

Let $A$ denote **all** the links in a fixed compact space-time box with strictly positive time clearance. Keep the entire past arc $\mathscr P$ from the remote row $D=S/2+2s_0$ to time zero, including both ends. Use the periodic selected law with $s_0$ fixed, and first take the cutoff limit. Then
$$
 \boxed{\displaystyle
   \lim_{\rm ord}\mathbb E_\nu
       \big\|\mathcal L_\nu(A\mid\mathscr P\vee\mathscr Q_b)
                 -\mathcal L_\nu(A\mid\mathscr Q_b)\big\|_{\rm TV}
                      =0 .}                                     \tag{13}
$$
The statement includes families of partitions whose sizes grow with the cutoff and tables chosen using the past. It does not use a rate of convergence of the one-row representation. The same conclusion holds with $\mathscr P\vee\mathscr Q_b$ replaced by $X_0$, by (1) and the finite partition argument below with both $X_0$ and $\mathscr Q_b$ retained in $B$.

First use $|F(A)|\le1$. Haar averaging over the sites of $A$ changes neither conditional expectation since the conditioning links have disjoint endpoints and the selectors are distant. For any fixed compatible $0<s<s_0$ below the clearance, let $\mathscr P_s$ be the past arc extended to $s$. For all sufficiently fine meshes the three fields $\mathscr Q_b$, $\mathscr P\vee\mathscr Q_b$, $\mathscr P_s$ are nested in this order. The squared second norm of the difference of the first two predictions is bounded by
$$
        \|\mathbb E_\nu[F\mid X_s,X_D]\|_2^2
                       -\|\mathbb E_\nu[F\mid\mathscr Q_b]\|_2^2 .
$$
Use (1) on the second term and the fixed-time argument following (4) on the first. This tends to zero on decreasing $s$ after the selected limits. The conclusion is uniform over the scalar unit ball, since the proof applies to any family depending on all cutoff indices with the common box and bound. Equivalently one can extract on a family approaching the suprema and use the same strict clearance on that extraction.

To pass from a scalar bound to the whole law, use the [reverse Wilson comparison (12)](../../Working/YM4_History_RG.md#separated-sets-of-arbitrary-shape) on $A$ and the unrestricted group $B$ of conditioning data. They have a fixed positive gap. For fixed $\epsilon>0$ the joint law is within $\epsilon$ in variation in ordered upper limit of a mixture of boundedly many product laws with the true marginals. The component count is independent of the cutoff. It follows that one can redraw $A$ from a partition $I=I(A)$ of bounded size with error $O(\epsilon)$ in the joint law with $B$. Indeed discard weights below $\epsilon$ divided by the component count. The remaining first-coordinate densities with respect to the true marginal are uniformly bounded by the reciprocal threshold. Quantise these finitely many densities in steps of $\epsilon$ and take their common partition. Redraw from the original first marginal conditional on that partition. The retained densities change in first norm by at most $\epsilon$ under the redraw. Restore the deleted mass and use variation contraction on the initial approximation error.

For the redrawn law both conditional predictions of the entire box are obtained from the corresponding probabilities of $I$ by that same stochastic kernel. Their expected variation distance tends to zero by the scalar assertion summed over the bounded number of cells. For the two original conditional laws the cost of the redraw is at most twice its joint variation error, by disintegration with the unchanged conditioning marginal and restriction to the smaller field. Now send $\epsilon$ to zero. This proves (13). Without the separated-region comparison, summing the scalar estimate on the original partition would not justify this conclusion.

Equations (1) and (6) are complementary. The former gives a common microscopic time band over the full spatial period, while the latter keeps each bounded packet spatially compact at positive clearance. Neither identifies an arbitrary local projection with multiplication by its vacuum column.
