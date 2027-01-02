# Joint spatial observations on the Wilson sequence

The [argument by displacing the times](../07-Grids-and-energy/YM4_Separate_Times.md) removes the fixed smallness of the subcubes in (1) below. It uses the free-margin estimate and the final shrinking-window argument of this note.

Here is a version of [the spherical energy estimate](../07-Grids-and-energy/YM4_Euclidean_Planes.md#products-and-arbitrary-linear-combinations-around-a-sphere) for an arbitrary joint observation on separated small cubes. In particular, the function of the links need not have a bounded expansion into products. The argument uses the actual finite-volume integrations before the limits.

Use the selected Euclidean probability, stationary row and mesh conventions of [the plane argument](../07-Grids-and-energy/YM4_Euclidean_Planes.md). Write $l\le d$ for grid spacing in the common dense mesh. Take any finite collection of grid points on or within $d$ of the sphere of prescribed radius $R$. Around each point allow a cube of half-side $\kappa l$ at time zero, where $\kappa>0$ is a sufficiently small fixed constant depending on the lattice ratio. Use **any one bounded joint function** of the links in the union, allowed to vary with the cutoff and period, with a common bound. Suppose the limiting reading $w$ has finite temporal energy $e(w)$. Then
$$
       \int_{0<E\le\lambda} E\,d\mu_w(E)
                       \le C\min(1,d\lambda)\,e(w).               \tag{1}
$$
All constants in (1) are independent of the reading bound, the grid, and the number of occupied cubes. Thus the dual bounds for (EP) and (P) hold on these readings, with the squared rate $O(d)$ in (P). We prove this without passing from ordinary second-norm approximation by separated products to an energy estimate. We use no assumption that all admissible kernels have these vacuum readings.

## A probability estimate with separate reversals

Fix the grid and collection first. In a sufficiently small fixed time interval about zero take the local link data at every occupied cube. On their product let $\theta_i$ reflect the time arguments at cube $i$ only, with the ordinary bond convention, acting linearly on functions. For a subset $J$ put
$$
                 D_J=\prod_{i\in J}(1-\theta_i)/2 ,
$$
where the product means a product of the projections $(1-\theta_i)/2$. The empty product is the identity. There is a reference probability $\rho$, independent of the smaller time width $a$, invariant under every $\theta_i$, and an exponent $p<\infty$, such that on bounded readings $B$ in times $[-a,a]$,
$$
             |\mathbb E_\nu D_J B|
                 \le C\,a^{|J|/2}\|B\|_{L^p(\rho)} .              \tag{2}
$$
Here $\nu$ denotes the selected expectation in the ordered limit. Constants in (2) may depend on the entire fixed grid and support geometry. The reference will be a limit of products of auxiliary probabilities on the individual boxes. The norm uses the **whole** function $B$. We take $a$ in the dense mesh, sufficiently small at this fixed geometry. All bounds needed at the cutoff may have errors going to zero for each fixed $a$ before $a$ is decreased.

### Fixed quotients and free margins

Use [the rescaling and diagonal transfer rules](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3676). On auxiliary quotients rescale the Wilson measure by the exponential of minus its volume times a common ordinary reference pressure. We use only finitely many fixed quotients at fixed grid. Their rescaled masses have uniform upper bounds. Indeed one can untwist one axial coordinate at a time by dropping the closing translation in trace Hölder. The remaining periods have coordinates in a fixed multiple of the dense mesh unit. This reduces to ordinary rectangles with positive fixed sides, bounded by the [ordinary pressure comparison](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2386) and the fixed native comparisons for smaller sides. Equivalently one can use the [empty auxiliary quotient bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3688). On the original comparison cube the rescaled mass also has a uniform positive lower bound. Allocate the rescaling by volume to every interval. Below, fixed positive empty widths can always be chosen as even multiples of a sufficiently small compatible unit, with all occupied packets at strict clearance. For an axial or a diagonal direction the trace of an empty positive transfer through such a width with the same tangential periods and no closing shift is bounded by the same argument. In particular so are its operator and Hilbert–Schmidt norms. Diagonal widths use even numbers of layers.

Here is the rule for splitting a **joint function**, including the norm accounting. Cut the time circle in any one of the permitted directions into groups of packets, with strictly positive empty gaps between the occupied intervals. No individual packet is split. A packet means all the variables in one of the small boxes. Write the integral by inserting a common orthonormal eigenbasis in the empty transfers, diagonalising also the closing unitary on their positive spectrum. The law on the groups is a sum of products of complex measures $\sigma_{ij}$ on the separate groups. The measures are the matrix entries of the occupied interval kernels, with a coefficient given by the product of the empty eigenvalues and a phase. The sum of absolute coefficients is bounded by the product of empty traces. This is true before any limits. The total variation of each $\sigma_{ij}$ is uniformly bounded by positivity of the path kernels, by replacing the boundary vectors by their absolute values. For the diagonal kernels use the nonnegative feature factorisation of [the diagonal argument](../07-Grids-and-energy/YM4_Euclidean_Planes.md#reflection-in-the-diagonal-plane-for-bounded-readings). The expansion is therefore valid on arbitrary bounded joint functions, by absolute convergence of the measures.

Distribute the separate reversals to the groups containing their packets. To bound one signed measure on a group with $m$ designated odd packets, pair it with an arbitrary bounded $A$. For the relevant reversals $D$ we have
$$
       |\sigma_{ij}(D A)|^2
         \le \|J_{D A}\|_2^2
         =\int \overline{D A}^{\,\mathrm{refl}}\,D A\,d\Gamma .  \tag{3}
$$
Here the norm is Hilbert–Schmidt and $\Gamma$ is the rescaled doubled interval, with its old tangential periods. On the right there are $2m$ designated odd packets. Their reflection axes are carried by the same signed permutations as the packets. If the bound on that integral for arbitrary functions before applying the odd projections is $C a^m$ times an $L^p$ norm for a product of reference laws, (3) gives $C' a^{m/2}$ times the corresponding $L^p$ norm for $A$. If the two copies have different references for a packet use their average after pulling them back. All such finite mixtures cost fixed constants. Apply the finite-dimensional measure duality on the separate groups and multiply their $L^{p/(p-1)}$ bounds. The product estimate costs just the product of the bounds, and adding over the empty eigenvalues costs the bounded trace sum above. An undifferentiated group uses the same rule with $m=0$.

For precision, an estimate at a child with an extra $\epsilon_K\|A\|_\infty$, $\epsilon_K\to0$, is sufficient. The square root in (3) gives another vanishing error. A bound
$|\sigma(A)|\le C_0\|A\|_{L^p(\rho)}+\epsilon\|A\|_\infty$
splits the measure into an $L^{p/(p-1)}(\rho)$ density of norm at most $C_0$ and an error of variation at most $\epsilon$. Apply Hahn–Banach to the diagonal embedding into the sum of the two normed spaces, first on continuous functions on the compact spaces of the original link observations. The dual of the supremum norm gives a countably additive measure there. The estimate then holds on bounded measurable readings. Products with at least one error still give a vanishing error in variation at fixed geometry, since the number of groups is fixed and the other norms and trace sums are bounded. This explains the use of upper limits uniform over bounded functions in the terminal estimate below.

### Geometry of the cuts

Use first the [selected cell inequality](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) on a sufficiently large ordinary cube around the entire observation. The central time interval can have its aligned centre within one lattice spacing of the near face, by choosing an integer mesh offset. Spatial positions can be translated within the cell with fixed clearances. The resulting upper bound is a constant times the sixteenth root on the fixed doubled cube. In that integral there are sixteen copies of the entire collection, and the underlying joint function before odd projections is a product of the sixteen original functions with the prescribed reflections and conjugations. We keep groups of variables together even if this function does not split across a subsequent cut.

Choose $q$ twice a power of $L$ times the length unit, with
$$
                    l/(10^4L)<q\le l/10^4,
$$
adjusting the lower endpoint to a weak inequality if necessary. Put $W=1000q$, $A=200q$ and $c=20q$. Take $\kappa$ small enough, and the initial allowed time width small enough, that packet radii in maximum norm are below $q/100$. The axes in this calculation are called $x,y,v,w$, and one of them is the original Euclidean time. In these names use occupied intervals of width $W$ in the four successive axial cuts, with the packet offsets in them $A,A,2A,2A$, respectively. On an axis group all packets with a common projected centre. Distinct original projections are separated by at least $l$ on a spatial axis and the reflected neighbours across large cell faces can be kept much farther apart than $l$, also in time. There is room for strictly positive empty gaps. A translation by one mesh in an exterior cell placement can equivalently be included in the allowed packet radius, keeping the actual time reflection centred at the actual packet. In taking (3) on a group, the earlier axes have already been reflected while the uncut projections retain their old separations.

After the four steps each resulting integral has the sixteen images of just one small box in the cube of side $2W$. The positions are the independent signs of $(A,A,2A,2A)$. The following variant of [the separating cuts](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3693) leaves **empty gaps at every split**, needed for the trace sums.

* In time $x+v$ there are four projections $\pm A,\pm3A$ modulo $2W=10A$. Use separate intervals of width $A$ with occupied offset $2c$. Apply (3). The two resulting $(x,v)$ centres differ by $2c$ in the first coordinate. The periods there are $(A,A),(2W,-2W)$.
* Use the same widths in $y+w$ with offset $4c$. Now the first coordinates in that pair differ by $4c$. In the resulting four-centre integral the projections in $x+y$ are, up to a common shift, $0,-2c,-4c,-6c$ modulo $A=10c$.
* In $x+y$ choose separate intervals of width $c$ with occupied offset $4q$. In each double there are two centres whose $x$ coordinates differ by $4q$. The $x$ period is $c$, since the tangential periods have $x$ entries divisible by $A$ and the new period is $c(e_x+e_y)$.
* In $x$ take intervals of width $2q$ centred at the two projections. Each last interval contains a single packet. Its doubled quotient has axial period $4q$ and tangential periods in $c\mathbb Z^3$.

In particular the widths in all applications of (3) are exact. The unused lengths can be divided into empty transfers with fixed positive margins. The original reflection, under each of the spatial or diagonal mirrors, becomes reflection in a coordinate plane through the new packet centre. It may change its normal axis.

### One odd packet at the final cut

For a single packet let $B$ denote its odd part under reflection in its designated direction $n$. It is supported in $|n-n_0|\le a$ in that coordinate. It suffices first to consider $|B|\le1$. With $J_B$ the last interval kernel, we claim that
$$
              \|J_B\|_2^2
                   \le C a\left(\int |B|^2\,d\rho_0\right)^{1/3}
                         +o_K(1),                                \tag{4}
$$
where $\rho_0$ can be taken as a fixed finite mixture of packet marginals on auxiliary quotients, symmetrised in the packet reflection. Fixed here means the geometries and mixture coefficients are independent of $a$ and $B$. The measures themselves are at the cutoff. The upper error tends to zero at every fixed $a$, uniformly on the stated unit ball. For an undesignated packet the bound without $a$ follows immediately by Cauchy–Schwarz on the two copies.

We first give two estimates in the normal direction of an odd packet. Take an untwisted time circle in that direction, with a fixed transverse quotient and fixed physical length. Work with the rescaled measure. At displacements $s$ with both cyclic gaps greater than $2a$, the correlation of the packet and its displaced conjugate is real nonpositive by reflection. This follows also by writing the kernel on a centred interval of width $2a$ as $J$ and using $J^*=-J_{\bar B}$. The negative of the correlation is then a sum of nonnegative squared entries times two empty transfer powers. Hence it is convex about the half period, with its minimum there by symmetry. The total over all displacements is nonnegative by the squared norm of the full average. Consequently the absolute value at the half period costs at most $C a\int|B|^2$ in this measure. This proves (4) when $n=x$, by normalising the reference marginal, since in this case the last two packets are opposite along that axis.

For later use let $B_I=h\sum_{s\in I}\tau_s B$ with the sum over mesh shifts in a fixed bounded interval of length at most a fixed small fraction of the period. The interval can be arbitrarily short and can be translated. On the same untwisted circle,
$$
         \int |B_I|^2\le C a\int |B|^2,\qquad
                              \int |B_I|^8\le C a^4.              \tag{5}
$$
The first inequality is the sign bound just used, counting only pairs within $2a$. We give the details of the second one. Separate real and imaginary parts. Divide the shifts into residue classes with stride between $4a$ and $6a$, for $h$ sufficiently small at fixed $a$. Within one class use consecutive disjoint intervals centred at the selected shifts, taking equal widths slightly above $2a$ and below the stride. In units with the empty step divided by its norm, the kernel with insertion $e^{\lambda B}$ has operator norm at most $e^{C\lambda^2}$. Indeed for $|\lambda|\le1$ it is $P+\lambda J+O(\lambda^2)$ in norm, with $P$ a positive contraction and $J$ a skew-adjoint contraction, by the pointwise bound on the path kernel. For a unit vector $f$ the cross term uses only $(P-1)f$ in pairing with $Jf$, and $\|(P-1)f\|^2\le 1-\|Pf\|^2$. Completing the square gives the bound. For larger $|\lambda|$ use $e^{|\lambda|}$. The empty remainder contains a fixed positive gap for the trace norm. Restoring the rescaling costs a fixed constant since the norm of a full period is bounded by its rescaled empty trace. Hence the exponential moment of a sum of $k$ terms in one class is at most $C e^{C k\lambda^2}$. By the two signs and integration of the tails its eighth norm is at most $C\sqrt k$. Summing the eighth norms with weight $h$ over $O(a/h)$ classes with $k\le C/a$ proves (5).

On an auxiliary quotient with a closing shift in $n$ one consequently has
$$
                \int |B_I|^2\le
                  C a\left(\int |B|^2\,d\rho_0\right)^{1/3}.      \tag{6}
$$
Isolate the translated average in an axial interval in $n$ with fixed margins. Bound the remaining empty transfer in Hilbert–Schmidt norm, dropping the closing unitary. The other squared norm is the integral of the product of $|B_I|^2$ and its reflection on the doubled interval, hence at most the fourth moment by Cauchy–Schwarz. In that doubled quotient the normal period is untwisted. Interpolate the fourth moment between the second and eighth in (5), using weights $2/3,1/3$, and then take the square root. This gives (6). The length for the average can be chosen small enough at the outset for every member of the finite list of auxiliary geometries. The same argument applies when the normal has been permuted by a mirror.

It remains to remove the normal averages when $n$ is tangential to the final $x$ cut. On its doubled quotient consider the Gram kernel
$$
           G_K(z,z')=\operatorname{Tr}
                 (J_{\tau_z B}^* J_{\tau_{z'} B})
$$
at real mesh displacements in $n$. At the limit complexify the two real arguments separately. The two centres differ by $2q$ in $x$. In both directions $x$ and $x+n$ the time period is $4q$ and the projections are opposite. With either normal coordinate held fixed on the real mesh a translation of the other in $n$ is the difference of displacements in $x+n$ and $x$. Use those two directions for the [last Gram interpolation](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3706). In detail, cut halfway between the two projections, leaving free margins on either side of the moving packet, and vary the two empty powers oppositely. Imaginary powers cost at most one and the two endpoint Hilbert–Schmidt norms bound the interpolation by three lines. The steps along $e_x$ and $e_x+e_n$ generate the two-coordinate mesh. Separate Cauchy bounds, compactness on the real mesh and the two-variable Chebyshev argument give holomorphy with a common bound on smaller complex discs. The kernel depends only on the relative displacement, so one can also use a single disc for the difference and then two smaller ones for $z,z'$. The discs depend on the fixed geometry, independently of $a$.

Apply the same argument with $B_I$ at one occurrence and $B_{I'}$ at the other. In the two endpoint squared norms each integral of two copies is bounded by Cauchy–Schwarz and (6). These comparisons use a fixed finite number of geometries, since only the positions of the packets vary on the displacement window. Use a common mixture of the reference marginals of (6), pulling back by the packet placements. Axial translation invariance on the corresponding quotients removes the dependence of the marginal on those positions. Thus the common complex bound for the **averaged** Gram kernel is
$$
                    C a\left(\int |B|^2 d\rho_0\right)^{1/3}       \tag{7}
$$
in the cutoff limit. To be precise, take a subsequence along which the integral in (7) has a limit and the unaveraged Gram functions converge locally uniformly on the mesh. The analytic bound on real endpoints has the same application along every such subsequence. On the real mesh the averaged kernels are the two ordinary Riemann sums of the original kernels. Hence in the limit they are the corresponding integrals of the analytic function $G$, also after continuation by uniqueness. In particular for all sufficiently small intervals $I,I'$ centred at zero and for small real $u,u'$,
$$
                \left|\int_I\int_{I'}G(s+iu,s'+iu')\,ds'\,ds\right|
                       \le C a\left(\lim\int |B|^2 d\rho_0\right)^{1/3}.
$$
First take rational intervals, then use continuity. Use the area mean-value formula at the origin on a fixed disc in **each** variable. Each horizontal section is just one of the integrals displayed above. The fixed area normalisations therefore give (4). There is no division by a shrinking interval length. The argument works along arbitrary sequences of bounded odd readings, which proves uniformity of the positive excess in (4) as $K\to\infty$ at fixed $a$.

For a general $A$ before the odd projection, (4) gives an estimate with the factor $C\sqrt a\,\rho_0(E)^{1/6}$ on $|A|\le\mathbf1_E$, by the symmetrisation of the reference. Layer integration gives $C_p\sqrt a\|A\|_{L^p(\rho_0)}$ for any fixed $p>6$, plus a vanishing multiple of the supremum norm. Indeed integrate $\min(1,\|A\|_p^p/t^p)^{1/6}$ for $t>0$. This can be applied directly to the scalar matrix entries, or to the Hilbert–Schmidt norm by its triangle inequality. The undesignated estimate is weaker only in omitting $\sqrt a$.

### Assembling the estimate

Apply (3) successively, starting with the terminal bound (4). Each branch at a cut is doubled by (3) and its exponent is then halved. Thus an odd designation in the original collection costs exactly $\sqrt a$, also after the final sixteenth root. The finite mixtures of reference laws can be formed for each individual site, averaging over the finitely many copies and over its reflection. For example one can use $p=8$ throughout. In the initial rooted integral the norm of a product of sixteen functions on distinct copies under the product references is the product of their norms. This is where a handle on **joint** functions in each application of (3) is essential.

The bound returning to the selected law uses the normalised outer interval estimates in (2) of the sharp-row proof, separately above and below the comparison cell. One may use the chamber selectors of the plane proof. The outer interpolation uses only the lower and upper bounds at fixed selector parameters, and the separation limit removes those constants. Thus (2) follows for arbitrary uniformly bounded families on the grid. The case $J=\emptyset$ applies also at a fixed small window $[-a_*,a_*]$. The references for all $a\le a_*$ can be taken as restrictions of the same product reference at $a_*$. Indeed all cuts, auxiliary periods and outer margins were fixed before $a$, and the reference laws in (5)–(7) are ordinary packet marginals on these fixed quotients. In particular the factor $\sqrt a$ was obtained without varying a reference with $a$.

## From $O(a)$ to $o(a)$ on increments

This step allows the rank of the joint function to grow arbitrarily. Use the commutative probability space for the fixed-window readings with the reference law $\rho$. For instance one can take the spectrum of the supremum norm algebra of all uniformly bounded families of continuous functions of these links with the ordered reference state, and then complete in measure. Bounded Borel families can equivalently be included from the outset. Time reflections of the individual boxes act by measure-preserving transformations. The case $J=\emptyset$ of (2) gives a nonnegative density $h=d\nu/d\rho$ in $L^{p/(p-1)}$. Put $\mathcal F_a$ equal to the sigma field generated by all readings on the smaller window and $\mathcal F_*=\bigcap_{a\downarrow0}\mathcal F_a$ along nested mesh sizes. All inequalities pass to these sigma fields by bounded approximation. In particular this argument does not require an identification of the sigma field of several boxes with the join of their individual limiting sigma fields.

For any set $I$ of sites write $\theta_I$ for their simultaneous reversal. Time reflection of **all** the sites leaves $\nu$ invariant. In expanding $1-\theta_I$ in the independent even and odd projections, terms of odd total parity therefore integrate to zero. Every remaining term has at least two odd factors. Hence (2) gives
$$
            |\mathbb E_\nu(B-\theta_I B)|
                         \le C a\|B\|_{L^p(\rho)}
                               \qquad(B\in\mathcal F_a).          \tag{8}
$$
The constant may depend on the finite set of sites. For $B$ in $\mathcal F_*$ this proves invariance of the restricted law. In particular $h_*=\mathbb E_\rho(h\mid\mathcal F_*)$ is invariant under all the reversals.

Suppose $B_a\in\mathcal F_a$ are uniformly bounded and $\mathbb E_\nu|B_a|\to0$. By the backwards martingale theorem $\mathbb E_\rho(h\mid\mathcal F_a)\to h_*$ in first norm, so $\int |B_a|h_*\,d\rho\to0$. Hence $\mathbf1_{\{h_*>0\}} B_a$ tends to zero in $L^p(\rho)$ by truncating away $0<h_*<\epsilon$ and using the uniform bound. Both the original and the reversed expectations may discard $\{h_*=0\}$ because that set is invariant and $\nu$-null. Apply (8) to the restricted variable to get
$$
                        \mathbb E_\nu(B_a-\theta_I B_a)=o(a).   \tag{9}
$$
The same argument applies in windows of half-width a fixed multiple of $a$.

## Independent translations and the energy bound

For a joint reading $w$ denote by $W(u)$ its evaluation with the observations at site $i$ taken at time $u_i$. This is defined on the lattice before the limits. Take mesh times $a$ tending to zero, with enough factors of two to make any fixed finite list of dyadic fractions mesh times eventually. For example take $a=2^j u_* L^{-2j}$ in the notation of the plane proof. Use integer profiles $u/a$ and any fixed dyadic combinations needed below. The maps just reverse the corresponding time arguments, since the original observations were spatial links on one slice.

For finite unions of the support with grid translates the same estimates hold by using the union as initial collection. As in the [independent shift argument](../07-Grids-and-energy/YM4_Euclidean_Planes.md#independent-shifts-of-every-occupied-cube), plane reversals and common translations implement any profile of shifts of size $O(a)$ by a fixed finite number of operations. Indeed on each finite set even the individual reversals are now available. To move a single coordinate, combine a common translation by half the desired amount and its conjugate by the reversal of all other sites. First use (8) on the squared increments, which are uniformly bounded. For any common increment $a$ about a shifted profile the expectation of its square is $O(a)$ by comparison to the diagonal increment of $w$, since $e(w)$ is finite. Every intermediate reversal or common translation in the comparison preserves this order by (8) and stationarity. This remains true for the product of two such increments at different profiles and grid translates by Cauchy–Schwarz, also with complex conjugation. Therefore (9) applies at **every** step of the same comparison.

It follows that the limiting Gram entries of
$$
           \frac{W(a u+a\mathbf1)-W(a u)}{\sqrt{2a}}
$$
and their grid translates are invariant under common shifts of the time profile at each site separately. This statement uses the two increments together, with the shifts at coincident sites identical. Subsequences of Gram entries, the commuting integer shifts, the telescoping identity and the grouping by the first active site now give [the energy pairing bound (13)](../07-Grids-and-energy/YM4_Euclidean_Planes.md#splitting-the-energy-without-differentiating-the-individual-readings). The displacement count there proves (1).

Thus no expansion of a joint measurement into individual-site functions is required for this result. The spaces between the observed cubes are used to obtain the empty transfer margins. No estimate on an observation reading all intervening links is implied. The dual inequality on all admissible columns in [the prediction problem](../09-Boundary-inequalities/AL_Euclidean.md) remains open.
