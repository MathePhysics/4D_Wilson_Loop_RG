# Filling on the simply connected cover

[Programme](FIXED_VOLUME_FLUX_PLAN.md) · [Original filling argument](LATTICE_MASS_GAP.md#L8521)

Let $K$ denote a compact connected simply connected simple Lie group, in a faithful unitary representation. It may be the universal cover of the gauge group of the Paper. Use the Hilbert–Schmidt chord $f_p=|1-U_p|$ and counting norms. Constants may depend on this representation. Let $Q$ be a cubical four-dimensional lattice box of side $2r$, or half of it cut at the middle of one coordinate, and $\Sigma$ its boundary. For prescribed boundary links put $e=\sum_{p\subset\Sigma}f_p^2$. The estimate needed for the local change is

$$
       \min_{\text{fillings}}\sum_{p\subset Q} f_p^2
                     \le C\min\{r e,(r e)^{3/4}\}.
 \tag{F1}
$$

The boundary links are kept exactly. The proof below deals with the group dependence of the local frame and its gluing. The last step is included to specify how the exponents enter.

## 1. Small energy in a three-dimensional chart

On a lattice three-cube of side comparable to $s$ with curvature sum $E$ suppose $sE\le\delta$. For a frame $g$ use $D_i g(x)=U_i(x)g(x+e_i)-g(x)$. Then there is a $K$-valued frame with

$$
                 \|Dg\|_6\le C\sqrt E .
 \tag{F2}
$$

First choose coordinate paths from one vertex to each site and parallel transport the identity. Averaging the vertex uniformly gives a frame $g_0$ with $\|Dg_0\|_2^2\le Cs^2E$. Indeed a circuit for one extra edge fills by at most two coordinate strips with $O(s)$ plaquettes. For an edge in direction one, the strip in directions one and two has the third coordinate fixed by the root. Each face of that orientation costs at most $Cs^2$ endpoint choices times root probability $O(1/s)$. The strip in directions one and three has the second coordinate fixed by the endpoint, giving at most $Cs$ endpoint choices. Direction two has just its last strip and direction three needs none. Cauchy–Schwarz along each filling supplies the other factor $s$.

Reflect both the links and this frame to the doubled periodic box. The norms change by bounded factors. Use the positive covariant Laplacian $P=\sum_iD_i^*D_i$ on matrices, with left unitary action, and put

$$
             v=(1+s^2P)^{-1}g_0 .
$$

Spectral calculus gives $\|Dv\|_2\le Cs\sqrt E$, $\|Pv\|_2\le C\sqrt E$ and $\|v-g_0\|_2\le Cs^2\sqrt E$. The resolvent is a convex combination of powers of the average of the six unitary shifts, so $\|v\|_\infty\le |1|$.

Set $B=\sum_{i,j}\|D_iD_jv\|_2^2$. Commute $P$ through $D_j$ in $\sum_j\langle D_jv,PD_jv\rangle$ as in [the covariant calculation](LATTICE_MASS_GAP.md#L7128). The commutators of forward or backward shifts are differences of parallel transports around one plaquette. Hölder gives

$$
 B\le \|Pv\|_2^2+C\sqrt{BE}\|v\|_\infty+C\sqrt E\,\|Dv\|_4^2.
$$

The differences of the scalar norms $|D_jv|$ are bounded by the covariant differences. Scalar Sobolev on the doubled grid gives $\|Dv\|_6^2\le C(B+s^{-2}\|Dv\|_2^2)$. Interpolation gives $\|Dv\|_4^2\le C\sqrt{s}\|Dv\|_6^2$. Absorption yields $B\le CE$ for small $\delta$. The distance of $v$ to $K$ has differences bounded by $|Dv|$, because left translations preserve $K$. Its mean is at most $Cs^{-3/2}\|v-g_0\|_2\le C\sqrt{sE}$, and its oscillation is at most $C\sqrt s\|Dv\|_6$ by Morrey. These scalar lattice inequalities follow by multilinear interpolation on unit cells and scaling. Thus $v$ stays in a fixed tubular neighbourhood of $K$. Nearest-point projection is Lipschitz there after shrinking the tube, and equivariant under left multiplication. Projecting $v$ proves (F2). No assumption that a nonzero matrix can be normalised to a group element is made.

## 2. Mesh and local frames on the boundary

Use the [boundary charts of the box argument](LATTICE_MASS_GAP.md#L8529). In a neighbourhood of meeting faces use differences of the inward distances to those faces and the remaining free coordinates. The least inward distance is zero, so this is a uniformly bi-Lipschitz lattice chart. Lift each chart edge by a bounded boundary path. Each resulting chart plaquette has a filling by boundedly many boundary plaquettes, and conversely for a boundary edge and its chart path. This follows by moving the inward coordinates down to their common minima before increasing them, keeping one zero coordinate on each piece. The bounded paths and fillings have bounded multiplicity. Thus (F2) holds on boundary patches using the curvature sum on a fixed enlargement. Relative frames $g_i^{-1}g_j$ have ordinary differences bounded by $|Dg_i|+|Dg_j|$ on overlaps. On a common chart of size $s$ their oscillation is at most $C\sqrt{s(E_i+E_j)}$.

For small $re$, take a fixed finite triangulation after rescaling the box to unit size. Use frames on enlarged vertex stars and choose constant right multipliers making them agree within $C\sqrt{re}$ on overlaps. In detail, evaluate each transition at one site near its edge. The product around each triangle differs from identity by $O(\sqrt{re})$ by evaluating at one common point. Fix the multipliers on a spanning tree. All fundamental circuits bound finite sums of triangles with connecting paths since the triangulated boundary is a three-sphere. Thus all transitions have the claimed accuracy. Project the partition-of-unity average to $K$. Differencing the weights costs $C\sqrt{re}/r$ per edge, by subtracting a common frame. The result satisfies $\|Dg\|_6\le C\sqrt e$ globally. For bounded $r$ use a tree on the boundary and finite fillings of its circuits.

For $re$ bounded below, start with cubes of side $r$ on the faces and subdivide dyadically. At side $s>1$ stop when $s$ times the boundary energy in the concentric enlargement of radius $A s$ is at most $\delta$, with fixed large $A$. Also require $s\le c_0r$ for a fixed small $c_0$ so all necessary local charts fit. Stop unconditionally at side $s\le1$. The mesh is geometric and its vertices need not be lattice sites. Meeting cubes have comparable sides, also across faces. Indeed if one is much smaller, its parent enlargement lies within the larger enlargement and would have passed the test. This argument works for contact of fixed smaller enlargements by choosing $A$ large.

For terminal cubes of sides $s_i$,

$$
 \sum_i s_i^3\le Cr^3,\qquad
 \sum_i s_i^{-1}\le C_\delta(e+r^{-1}),\qquad
 \#\{i\}\le C_\delta(1+re)^{3/4}.
$$

For the second bound remove the bounded number at the cap. Every other parent has energy at least $\delta/(2s_i)$ in its checking enlargement. Select disjoint checking boxes in increasing size order. At each larger dyadic size a selected box discards only boundedly many by packing, so the inverse sizes discarded sum geometrically. The last bound follows by Hölder. For bounded $r$ the count is absorbed in the constants.

Make a common triangulation by splitting each interface into its smaller dyadic faces, including hanging edge vertices, then coning the resulting boundary subdivisions to face centres and cube centres. Touching sizes are comparable, so after rescaling there are only finitely many simplex shapes. On the enlarged star of each vertex $v$ choose a frame $g_v$ by (F2). For stars of bounded size use arbitrary frames. At large size $s$ the enlarged charts fit inside the energy checks and the pairwise relative frames at vertices of a common simplex have oscillation at most $C\sqrt{\delta}$ on that simplex and its unit collar.

## 3. Equivariant interpolation on the mesh

For a simplex $\sigma$ seek a function $F_\sigma(t;(h_v)_{v\in\sigma})\in K$ of barycentric coordinates and group elements. It must be equivariant for simultaneous left translation, agree on a face with the function using only that face's vertices, and have a uniform Lipschitz constant in both arguments. It suffices to construct it for tuples **near a single orbit for each simplex**, not for arbitrary tuples. Choose the reference tuple by evaluating the frames at a common lattice site near the barycentre. Restrict to the subcomplex of large tetrahedra and their faces. Choose the size threshold so every incident star used there has the local estimate. On overlaps a tuple restricted to a face differs from that face's reference by at most $C\sqrt\delta$ after common left multiplication, by the relative-frame estimate. This holds also on the unit collars.

At a vertex use its own input. At each subsequent dimension divide all inputs on the left by the first one, writing $z$ for the resulting relative tuple. The prescribed boundary map $F(t,z)$ in these coordinates is uniformly Lipschitz on a ball about the reference $z_0$, by the lower-dimensional construction. The map at $z_0$ has an extension with bounded Lipschitz constant. Indeed $K$ is connected, simply connected and has $\pi_2(K)=0$ by [Cartan's theorem, §3](https://fenix.tecnico.ulisboa.pt/downloadFile/563568428782607/The%20topology%20of%20Lie%20groups.pdf#page=12). These are exactly the extension conditions for dimensions one, two and three. For a single boundary map approximate a continuous filling uniformly by piecewise affine interpolation in the matrix space followed by tubular projection. Restore the exact boundary by a thin collar using the short geodesics. Uniformity for bounded Lipschitz boundary data follows from compactness in the uniform norm, using a finite net and the same fixed collar to transfer its finitely many fillings.

For nearby $z$ keep the reference filling on the inner half and interpolate on the outer collar from $F(t,z_0)$ to $F(t,z)$ in the radial coordinate by short geodesics. This is uniformly Lipschitz jointly in $t,z$. Restore the first input by left multiplication. There are only three induction steps. Choose smaller positive orbit radii successively and then $\delta$ sufficiently small so every prescribed face map is available. The interpolation is evaluated at the actual frames at each fine site. At sites outside the large subcomplex choose any group elements.

For an edge $xy$ in a large cell of size $s$, freeze all inputs first at $x$ along the edge, using the enlarged stars. Across simplex faces the frozen values match. The change costs $C/s$ from the barycentric gradients. At $y$ compare these inputs with $U_{xy}g_v(y)$ by joint Lipschitz continuity and equivariance. Thus

$$
 |Dg(xy)|\le C/s+C\sum_{v\text{ nearby}}|Dg_v(xy)|,\qquad
       \sum_{\text{cell}}|Dg|^4\le C/s .
$$

For the second bound there are boundedly many nearby vertices and Hölder costs $Cs\|Dg_v\|_6^4\le C/s$. Cells meeting a discarded tetrahedron have bounded size and satisfy the same bound with a larger constant. This proves the fourth-power estimate on each cell and every fixed bounded enlargement by neighbouring cells.

## 4. Filling

Take a Lipschitz width $w(x)$ comparable to the local cell size, for example a small multiple of $\inf_i(s_i+\operatorname{dist}(x,Q_i))$ for the terminal cubes $Q_i$. In the small-energy case use a small multiple of $r$. In the outer collar project radially from the centre to the boundary, rounding to lattice vertices. On each lattice depth layer the multiplicities are bounded and neighbouring projections are a bounded distance apart, since the widths are at most $r/8$. Use fixed bounded boundary paths between these projections, keeping the original edges at the boundary. In the chosen frame write $A_e$ for shortest Lie logarithms of their transports, reversing with a minus sign. At depth $d$ taper with $t=(1-d/w(x))_+$ using the projected vertex $x$. Use $\exp(t_e A_e)$ with endpoint average $t_e$, identity deeper in the box, and undo the frame change on the boundary by any extension to the interior sites.

The projected boundary paths of a plaquette bound a uniformly small patch, and taper differences are $O(1/s)$ at width comparable to $s$. Expand the four exponentials to first order and subtract a common taper times the untapered linear sum. The squared defect is bounded by

$$
 C\sum_{\rm nearby} f_p^2+
          C\sum_{e\ {\rm on\ the\ square}}(|A_e|^4+s^{-2}|A_e|^2).
$$

For a large logarithm use compactness and the fourth power instead of the expansion. Shortest logarithm size is bounded by a constant times chord distance. At variable size $s$, per cell and per depth layer the three terms sum to $O(1/s)$ by the energy check, the fourth-power estimate and Cauchy–Schwarz on $O(s^3)$ edges. There are $O(s)$ layers. In the small-energy regime the global sixth norm gives $\sum|A|^4\le Cr e^2$ and $\sum|A|^2\le Cr^2 e$ per layer. Summing gives $C(re+(re)^2)$. The two regimes and the mesh count prove (F1).

The use of simple connectivity is essential in this gluing proof. Applying (F1) directly to a quotient group would require a new argument. The [sector lift](FIXED_VOLUME_SECTOR_LIFT.md) instead changes the integration variables and keeps track of the restrictions on their plaquettes.
