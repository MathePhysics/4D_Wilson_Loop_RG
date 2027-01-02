# Varying the lengths in a divided spatial Wilson insertion

Work with the [loop classes, ordered limits and vacuum sectors of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L104), for any of its compact gauge groups and any of its ergodic vacua. Use the original admissibility bound, including equality in it. Let $\mathbb D=u\mathbb Z[1/L]$ be the union of the physical grids. For a native simple spatial polygon $C$ with a fixed irreducible character, choose the origin on the grid. For $t\in\mathbb Z[1/L]$, $t>0$, use the homothetic polygon $tC$ at any one admissible level for it. Write $B_a(C)$ for [the insertion with heat $a$ at each end](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1174).

**Length dependence.** There are nonzero scalar factors $c(tC)$ such that, for each $a>0$ and each fixed positive-time list $X$ (also the empty list), the vectors
$$
                         c(tC) B_a(tC)[X]                         \tag{1}
$$
on this dense set extend real analytically in the Hilbert norm on $0<t<\infty$. The factors just put the native divisions in one perimeter and corner convention. They can depend on a common further extraction. The statement is about the individual vectors up to those scalar factors. It does not assert boundedness of a sharp, unsmeared insertion at time zero.

**Consequence.** In the globally cyclic vacuum sector, the vacuum is cyclic for every nonempty double cone. In fact it suffices there to use the graph entries of single spatial loops of arbitrarily small prescribed maximum diameter and their allowed transforms. The size restriction here concerns the actual physical contours. The proof of the consequence uses complex linear spans.

The point in [the remark on moving a side](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L578) is that the plane crosses the loop. We keep the crossing indices. Only two finite lengths bounding a neighbourhood are required for the interpolation. The argument below uses no bound at unbounded length and inserts no new corners into the deformed polygon.

## Divisions before cutting

Use the [perimeter and corner formula](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3530) at one fixed sufficiently large reference level for each character and its conjugate. Average the real part of this formula over the signed permutations, and over the reversal with conjugate representation. This gives a positive numerical divisor
$$
             N^*_K(P)=\exp\{m_{\pi,K}\,p(P)+z_{\pi,K}\,k(P)\},   \tag{2}
$$
where $p$ is physical length, $k$ counts right-angle turns, and conjugate representations use the same coefficients. We used transitivity on oriented coordinate directions and on ordered orthogonal pairs. The coefficients of the formula are defined independently of the polygon. On an admitted native polygon at this level, (2) is the modulus of the prescribed divisor by [box symmetry](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L192). At any other fixed level for that polygon, the ratio in modulus is bounded above and away from zero at late cutoffs. Indeed only a fixed finite number of steps with fixed counts changes in the [level-change formula](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L178). One may use these coefficients on an even finer geometry by comparing the formulas after raising the reference level. Along a common further extraction put $c(P)=\lim_K \kappa_K^{(q(P))}(P,\chi)/N^*_K(P)$. There are only countably many native choices. The ratios are independent of period, and none of the limits is zero. Take conjugate choices on reflected adjoints. We use these rescaled representatives only for the variable native marks.

We need a fact about the **fixed** arrays at the ends of the interpolation. On a fixed compatible ordinary rectangle, the expectation of a fixed disjoint array of simple rectilinear cycles divided by (2) stays bounded, including the cycles produced by reflection which might fail the original chord–arc constraint. The latter are auxiliary words only. This fact follows from the straight part of IV as follows.

* Use [the rounded path proposition](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2412) on a sufficiently fine fixed stop aligned with the corners and periods. Subdivide straight runs into unit stop intervals. All nonincident intervals have positive separation in these units, including across the periods, the outward angles have a positive lower bound and there are at least five slots per cycle after subdivision. This also works for a simple winding circuit. The word on the fine coordinate bonds is unchanged. These are the local geometric conditions of the proposition. It gives bounded divided expectation and comparison of individual factors with a common working cube, at a bounded total logarithmic cost. Indeed $j$ steps before the end the count is $O(M^j)$ at fixed terminal count, and the per-factor cost is $O(e^{-c M^j})$. Choose the common block ratio and a late enough stop for the finite set of patterns under consideration, in the cutoff residues of IV.
* To match the divisor use the [two-square argument for the time-zero construction](../../../WILSON_VACUUM_TIME_ZERO.md#comparing-the-two-normalisations-on-a-fixed-polygon). Here are the details for general characters. For each nontrivial $\pi$ the [two small-square limits of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L887) ensure a nonzero reflected pair for each of two sufficiently small squares of distinct lengths. Fix one large cube of the volume sequence where these two native pairings are bounded away from zero after the bare limit. The straight divided pairings there are bounded by the proposition. This bounds $|N^*_K/D_K|$ above for the two squares, where $D_K$ is the auxiliary divisor, using aligned placements and the same modulus on the conjugate. The reverse bound follows from [the comparison with the native factors](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L681) and the preceding short-polygon comparison there. A change to any finer fixed compatible stop and working period has bounded cost. For conjugate representations the straight factors agree by reality and conjugation of the original integrals.
* On a common aligned stop the logarithm of $D_K/N^*_K$ is a linear combination of length in stop units and number of turns, up to the bounded period change. This follows from [restriction to one interval and an adjacent pair](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L621). The coefficients for equal straight intervals, straight joins and right-angle joins agree by the cube symmetries with the corresponding choices of frames. Equivalently average the logarithms over signed copies on the cube, using the bound for each copy and invariance of the bare expectation. The two square counts determine the two coefficients with uniformly bounded inverses of the fixed linear system. The calculation of the divisor uses only the intervals and joins of the word, even for an auxiliary cycle. This proves the fixed-array fact. For the trivial representation one omits the letter.

In using an auxiliary common ratio for a finite set of words the native comparison for a square may be made with that same straight ratio, as in the different-representations comparison in IV. No lower bound for the expectation of any of the cut polygons is involved.

## Transfer with the crossing indices

Take one coordinate $x$ as the transfer direction, with fine spacing $\epsilon$. Keep a colour space at each straight crossing of an empty range of $x$ levels. Use the dual representation on a backwards strand with the indices interchanged. On the transverse link space let $H_0$ denote the one-step kernel in temporal gauge, including the two half spatial weights. It is positive by the positive-type expansion of the plaquette weight and sandwiching by the two half weights. For transverse links $V,W$ the unintegrated step has kernel
$$
              H_0(V,g\cdot W)\,\Pi(g),
$$
where $g$ consists of the longitudinal links and $\Pi$ is the product representation at the crossing sites, with the above orientations. Changing variables on the next row gives the step
$$
         (H_0\otimes1)\mathcal P,\qquad
           (\mathcal P f)(V)=\int\Pi(g)f(g^{-1}\cdot V)\,dg .     \tag{3}
$$
The Haar average is an orthogonal projection commuting with $H_0\otimes1$. Thus the step is positive also with open indices. The scalar division on this range is a fixed positive factor per step by (2), which preserves positivity. Use spectral powers on the positive support, zero on the kernel for exponents of positive real part. Fubini gives the original integral when contracting the end indices. No independent gauge is chosen for different parts of a crossing.

Reflection of an open packet with its adjoint joins each cut endpoint to the matching one. In the doubled interval every resulting component is an unbranched simple cycle. A through arc can wind on the double. There are no turns at the cut since the bonds are normal there. This calculation uses the actual matrix entries before taking the normalised traces, so that changing the number of cycles only introduces fixed powers of the representation dimensions. See also [the open-index reflection](../../../AVERAGED_WILSON_PATHS.md#L196). The scalar factors on the two halves multiply to the division (2) on the double. In particular the Hilbert–Schmidt squares are bounded by the corresponding fixed closed integrals times the unmarked masses and the stated dimension factors.

## Uniform bounds when the real lengths vary

Use a fixed combinatorial arrangement of simple rectilinear cycles on an ordinary rectangular period. In each spatial coordinate take the distinct levels of the vertices, keeping ties together and fixing the order. Allow each level to vary on a small interval in $\mathbb D$, retaining strictly positive gaps between distinct levels and a fixed pattern through the seams. In an array of reflected copies we use the same rule on the combined levels. The following bound is uniform on smaller real parameter boxes after the cutoff upper limit,
$$
          \left|\mathbb E_K\prod_P W_P/N^*_K(P)\right|\le C .      \tag{4}
$$
Here $W_P$ is the bare normalised character. It is enough to use (4) for any finite choice of parameters before the cutoff limit, with a constant independent of the choice.

In the first varying coordinate choose fixed cuts on the dense grid strictly between successive levels, allowing the whole variation. Add empty levels with cuts if needed to have at least two intervals. An interval between cuts $l,r$ with one level $v$ has kernel
$$
                    T_-^{(v-l)/\epsilon}\,D\,
                    T_+^{(r-v)/\epsilon}.
$$
Use (3) on each side. The tensor $D$ at the level contains the transverse transports and the joins, including identities at through sites. It is unchanged by moving $v$ alone. The two exponents can be shortened by fixed steps if those steps are included in $D$. At each cutoff the Hilbert–Schmidt norm is logarithmically convex in $v$ by the spectral formula in the two end bases. Thus it suffices to bound it at the two fixed endpoints of a dense-grid interval enclosing the variation. Bound the trace of the product by the product of the Hilbert–Schmidt norms. In each squared norm the reflection has fixed period $2(r-l)$ on this axis. All remaining coordinate variations pass to the reflected patterns, with ties preserved. Iterate in the other varying coordinates. There are just finitely many terminal arrays of the preceding fixed kind. A separate interpolation is used at each cut, with no common choice of colour coordinates on different cuts.

The unmarked factors introduced at an axial division are the square roots of the masses on the doubles divided by the original mass. Their volumes with the half weights sum to the original volume, so [the pressure spread of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2375) bounds the ratio. All periods here are fixed and compatible. For any small fixed side one can first bound its pressure by the pressure of a smaller compatible cube, then use [the one-ratio estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1067) up to a large fixed side. This proves (4). One can include fixed packets of IV words separated in one coordinate from the varying native packets. First isolate those fixed packets by cuts in empty gaps on that coordinate and use their own fixed reflected-array estimates in IV. Preserve exact reflected copies of their representatives. Only the rectilinear groups need any subsequent divisions through strands.

In particular the physical operators $c(tC)B_a(tC)$ have uniformly bounded norms at fixed $a>0$ on compact positive ranges of $t$. Apply [the proof by interval powers in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1142) on the periodic limit first. A smaller fixed compatible time cell can be used with an interior marked level and positive heat left on both sides. The Hölder and shortening argument needs the central packet only on the array of a fixed cube at the end. That array has (4), since the time copies align and the spatial copies are in cells with strict margins. The two extra end intervals in the power proof are fixed before the number of repetitions is sent to infinity. The bound passes to each ergodic vacuum by [the positive compression to energy zero](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). This argument uses only admitted marks in the physical space.

## A single stretch separated from the other insertions

Take one variable native rectilinear polygon on the right of all the other marks in each spatial coordinate that varies. Use a strict gap on every one of these axes. In addition to fixed spectators, the left side may have one other copy of the polygon at a different homothety parameter in a compact range. Arrange it in a separate box from the fixed spectators also, with all the indicated coordinate projections separated. We use this layout only at the beginning of the analytic argument.

Use as real parameters the differences between consecutive distinct vertex levels in each used spatial coordinate, and the first level if needed. Vary a difference by translating all the levels to the right of that gap in this coordinate by $v$. In the gap the crossing sites and colours are fixed. All the entries on each of the two sides are unchanged up to common translation, and the only variation of (2) is the linear change of the perimeter in the logarithm. For the first level use the empty gap to the left of the polygon. Positions of vertices for these parameters are on the dense grid. We take the original vertices in $\mathbb D$, so the homothety is a line in this parameter space.

At large period $S$ cut at a fixed grid plane inside the chosen gap and at its opposite plane, in an empty interval. The right half has a charged power at the first end and an empty power at the second. Translating its packet changes the exponents by $v/\epsilon$ and $-v/\epsilon$. Use (3) for these powers. The left half is fixed. The two windows have the same length $S/2$ throughout. The trace pairing divided by the unmarked mass is holomorphic on the vertical strip of allowed real displacements. Its absolute value is bounded by the product of the two Hilbert–Schmidt norms divided by that mass. On a smaller closed strip it suffices to bound the right norm at its two fixed real endpoints by log convexity and the imaginary powers of the same transfers. The squared norms divided by the mass are reflected expectations on the **original** period. The cut can be placed within the gap for the entire parameter box. Only one difference is varied at a time.

### Maintaining the bound at a prescribed ergodic character

Apply this calculation with the [four distant insertions of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). Use the real probes $G_m$ there with $\int |D_{G_m}|^4\,d\rho=1$. Place the four packets at displacements with time coordinate $\pm l u$ and spatial vector $\pm lu(1,1,1)$, with both choices of sign independent. Use time reflections and conjugates on the lower copies. Add to the two positive-spatial displacements the total shift of the rightmost levels from a fixed reference placement, coordinate by coordinate. Thus for **any** one of the stretches the two selectors on its right travel with the moving part and the two on its left stay fixed. All real parameters use this one prescription. At fixed parameters the additional translations are bounded. The [dense-grid translation convention](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L747) allows the translated words literally at late cutoffs. The limit in the order cutoff, period, $l$, $m$ is unchanged on admitted lists. Indeed a Euclidean rotation gives distinct time projections of the four leading displacement vectors and zero. The positive gaps then give the common energy-zero projection in the periodic limit. Reflections, conjugations and bounded translations give exactly the fourth-power weight by the identities for the ground-space algebra of IV.

For the endpoint bound on a doubled half, its central packet consists of the reflected cycles and possibly the fixed spectators. Its times are bounded independently of $l,m$. At fixed $m,l$ its pairing with the two distant pairs of selectors is bounded after the cutoff and volume limits by a uniform constant times the two outer reflection norms with the **central interval removed**. Here is a direct verification, including the case of auxiliary reflected cycles.

Choose the central interval of fixed compatible length $b$ wide enough to contain this packet strictly. Let its kernel be $D$, and denote the two outer positive-time lists, measured from the adjacent faces, by $F,G$. Use the original time reflection form with the normalisation by the full periodic mass. For the off-diagonal pairing use Cauchy–Schwarz on the central kernel, followed by the power inequality for $D^*D$. More explicitly one can take the cutoff and volume ultralimits of the positive forms on the words made from these lists, the central packet and its reversed adjoint in consecutive intervals. Every fixed concatenation and its reflected square have finite upper limits by the interval Hölder argument: the normalized Schatten cost per central packet is bounded by a constant $C$ through shortening and (4). The endpoint costs may depend on $F,G$ at this stage. The reflected products are disjoint between successive intervals by the strict margins. Empty spacings can be chosen on the compatible grid, and the endpoint words fit inside larger compatible cells at fixed $m,l$. Translation and reflection give the formal adjoint identity. For a word $v$ at the end,
$$
       0\le (v,(D^*D)^jv)\le C_v^2 C^{2j}.
$$
For powers of two $j$, Cauchy–Schwarz gives
$\|Dv\|^2\le\|v\|^{2-2/j}(v,(D^*D)^j v)^{1/j}$.
These statements can first be made on formal words with their seminorm, so they also prove passage through the null space. Sending $j$ to infinity at fixed $m,l$ gives the bound $C\|F\|\|G\|$ on the matrix element. In each end norm the two actual selectors and their time reflections have four distinct large displacement vectors, even after doubling in the spatial cut since the two spatial positions differ by order $l$ on that axis. The same rotation and projection therefore give limit one for the squared norms as $l\to\infty$, for **each** $m$. This removes the selector cost before taking $m\to\infty$.

For this use of (4) the spatial cuts needed to bound the compact central packet on the shortened cube have only fixed coordinate levels and the finitely many remaining real variations. Choose the large spatial cell to allow the fixed spectators and the other variable mark on the left to remain separated from each other along the cutting axis and from their reflected copies. On the right only a native array occurs. On the left take the auxiliary cuts isolating all fixed nonnative packets before using (4) on the variable copies. All these estimates are uniform on smaller parameter boxes with the stated strict separations. In the power argument only the central bound $C$ must be uniform in the variable parameters.

Thus the one-variable continuation bounds pass to every selected vacuum. In detail, for real parameters on the dense grids use a common product of the ordered ultrafilters, also on intermediate shapes that may not meet the original admissibility bound. The endpoint argument bounds the strip suprema in iterated upper limit. One can restrict at each stage to bounded subfamilies on sets of full filter membership. Normal families on smaller strips then give holomorphic limits agreeing with the real grid values. The same real-grid values occurred for every choice of the varied gap. All limits in the other real variables are uniform in the sense of a common bound on the smaller strips. Cauchy in each variable gives a continuous extension from the grid by changing one real coordinate at a time. The tensor Chebyshev coefficient with multi-index $j$ on a smaller real box is bounded by $C\exp(-c\max_i j_i)$ by continuing the coordinate of largest degree. Thus the series gives a joint holomorphic extension to smaller product ellipses. In particular there is a bounded holomorphic continuation along the homothety, locally near each positive parameter. Only its native admitted values on this line will be used as physical labels.

## Returning to the original positions in the vector norm

Fix $a>0$ and a list $X$ strictly in positive time. Allow $X$ to contain tilted marks. In the Gram pairing of two copies of (1), translate the two central spatial marks and the two end lists independently in the spatial coordinates. Their respective time windows have strict gaps. In the two end lists each translation is common to that list. The resulting scalar is holomorphic on a product of spatial strips of a fixed positive width about the real displacement axes with a bound independent of the two real homothety parameters in a small compact interval $I$. Indeed reserve heat at every interface and use $|\mathbf P|\le H$ to continue the spatial translations on these heats. The marks are bounded between the remaining fixed heats by (4) and the interval power argument. The end lists can be translated back a fixed positive amount in Euclidean time, giving bounded vectors before their reserved heat. These are estimates on the selected representation.

For the variable parameter of the second central mark, the preceding stretch proof gives a holomorphic bound in a complex neighbourhood of $I$ on an open box of the **real** spatial displacement variables. Shrink $I$ locally as needed. Take that mark to the right on every used axis, the first central mark in a middle box, and both end lists farther to the left. This bound is uniform in the first real homothety parameter. All four displacement variables can be restricted first to the dense grid. By continuity and normal families the same bound holds throughout the real box.

Take a finite complex measure $\nu$ on the dense parameter grid in $I$, of total variation at most one and annihilating polynomials of degrees less than $n$. Sum the second label against $\nu$ and the first against $\bar\nu$. On the separated real box the absolute value of the sum is at most $C e^{-c n}$ by polynomial approximation in the **second** variable. On the complex displacement strips it is bounded by $C$. Apply the two-constants inequality from the real box to zero one coordinate at a time. For each coordinate take a bounded rectangle in the strip containing zero and the relevant interval in its interior and slit along a smaller interval. Its harmonic measure at zero is positive, or the bound at zero already holds. The number of coordinates and all distances are fixed independently of $n$. We obtain
$$
        \left\|\sum_{t}\nu(t)c(tC)B_a(tC)[X]\right\|
                                      \le C' e^{-c'n}.            \tag{5}
$$
This is a squared norm before taking the square root. In particular the return uses only positive-time matrix elements, with no interchange of a shape limit with a boundary value at zero time.

For clarity, (5) implies vector analyticity without assuming continuity on the dense parameter set. Choose $n$ grid points arbitrarily close to the Chebyshev nodes on $I$ so that their degree $n-1$ interpolation has Lebesgue constant at most $C n^2$. Such a bound already follows at the roots of the degree $n$ Chebyshev polynomial from its derivative upper bound $n^2$ on the unit interval in absolute coordinates and its derivative lower bound $n$ at those roots. Use continuity of the finite system for nearby nodes. The interpolation error at any other grid point is a linear combination as in (5) with total variation at most $1+C n^2$. The vector polynomials converge uniformly there with exponential error. Their successive differences obey the same estimates on the entire interval by density. Expanding the differences in Chebyshev polynomials then gives normally convergent sums on a smaller complex ellipse. Uniqueness patches the local results. This proves (1).

## Cyclicity for bounded double cones

Take a prescribed $O_\epsilon$ and the globally cyclic sector of IV. Start with individually small spatial polygons centred in balls of radius less than $\epsilon/8$, short Gevrey time smears and transformations near their rest frames, with a strict margin in the [original doubled assignments](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317). Allow all spatial rotations about their centres. The diameter restriction can be made arbitrarily smaller throughout. Let $\mathcal H_1$ be the closed span on the vacuum of products of their bounded graph entries translated independently over spacetime, with the empty product included. Then
$$
                    \mathcal H_1\subset
                           \overline{M(O_\epsilon)\Omega}.
$$
Indeed a vector orthogonal to the right side annihilates the product on an open product set of translations. Positivity of energy gives continuation in the first translation and successive differences in future timelike directions. Use small parallelepipeds in these variables and uniqueness in one variable at a time to get every real translation. This argument only uses bounded graph entries.

The projection onto $\mathcal H_1$ reduces these translated graphs and all translations. It therefore reduces each heat-sandwiched tiny form in the initial range of frames. To see this, take its matrix elements on heat vectors and apply the graph identity to an approximate identity of allowed time smearings. Removal of the smearing is justified by the positive heats in [the form prescription of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1174), also in each fixed transformed frame by the spectrum condition. By [the holomorphy between heat margins already proved in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1391), the same reduction holds at all real rapidities by uniqueness, for each chosen spatial direction and initial rotation.

Write $\mathcal S$ for the closed span on $\Omega$ of products of these heat-sandwiched tiny forms in **all** real frames and translations, also allowing translation unitaries and arbitrary positive heats between letters. These are bounded products. Thus $\mathcal S\subset\mathcal H_1$. It reduces translations and is invariant under the proper orthochronous group. In fact under a fixed Lorentz transformation a heat becomes the exponential of minus a future timelike translation generator times the length. One can keep a strictly positive ordinary heat for the transformed letter and write the remaining factor as a bounded translation multiplier, by the forward cone. These multipliers preserve $\mathcal S$ by the spectral theorem. Apply also the inverse transformation.

A total set in $\mathcal S$ consists of actual positive-time lists of tiny spatial marks, permitting small independent Euclidean tilts, with disjoint ordered time windows and spare margins. Here is the verification. Start with products of the bounded heat-sandwiched forms with independent real frame parameters and purely spatial shifts, choosing the shifts after changing frames. With the heat on each side fixed these products are separately holomorphic near the real parameters by the same result of IV. Small imaginary parameters are precisely the tilted Euclidean insertions. Hence their vectors lie in $\mathcal S$, and a vector annihilating these lists annihilates the products for all real frame parameters by the same one-variable uniqueness in reverse. Empty heat gaps can be arbitrary. Continue them to the right half-plane and take the strong boundary value on the bounded products to insert arbitrary real time translations. Spatial translations can be moved through the products by shifting the centres. This proves totality. The passage to frames here uses the existing reconstruction. The 3D proof following F240 (Unrestricted_Nuclearity_3D.md L4451) uses a related ordered-word argument with a different input, the local subdivision by open lines.

Now take any native single spatial polygon $C$ and any list $X$ of that total set. For every sufficiently small grid $t>0$ the vector (1) belongs to $\mathcal S$. By (1) it belongs to $\mathcal S$ also at $t=1$. The scalar there is nonzero. Thus $B_a(C)$ preserves $\mathcal S$, by boundedness and totality. Apply the same argument to the conjugate character. Spatial motions now give all spatial single-loop placements. If the spatial letter is a disjoint list, place its members at distinct nearby Euclidean times and let these approach the same time within fixed outside margins. The interval operator norms are uniformly bounded on that compact set of disjoint placements by IV, and the matrix elements on list vectors converge by continuity. Since the separated operators preserve $\mathcal S$ in both orders, so does their weak limit.

Finally the projection onto $\mathcal S$ commutes with the energy bands and with all these sandwiched forms. The [block construction on the common Gevrey domain](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1294) gives commutation on this domain with every smeared spatial field. The projection preserves the domain, so passage to the graph closure and the complementary projection gives reduction of the graphs. Covariance of $\mathcal S$ covers every transformed assignment. Hence $\mathcal S$ contains the globally cyclic vacuum sector, which proves the assertion by the two inclusions above. In carrying this out on the full reflection space one may first take the projection onto the globally cyclic sector. As in [the restriction argument in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1480), this projection reduces the fields and translations, and therefore also their heat sandwiches by the same approximate-identity argument. Alternatively project (1) onto that sector before the final argument.

The result gives complex cyclicity, with no estimate on the two Hermitian parts of an approximating operator. It does not identify the real subspace of a double cone with a wedge intersection. In particular there is no inference of (AL) from this cyclicity statement.

## Propagating an actual commutation identity in the size of a loop

There is a stronger real statement. Write a native spatial polygon $C$ in its own coordinate axes about a centre on the dense grid. Put
$$
                w_\mu=\max_{x\in C}|x_\mu|,\qquad
                W_C=\sum_{\mu=1}^3 w_\mu .
$$
A constant coordinate on a plane through the centre has cost zero. Use the same character at all scales. Let $Y$ be a bounded operator in the vacuum representation. Suppose it commutes with the graph entries of the fields on $t C$, at every sufficiently small positive $t\in\mathbb Z[1/L]$, with all time smearings supported in $(-T,T)$. Then it commutes with the graph entries on $C$ for all smearings supported in
$$
                             |v|+W_C<T.                           \tag{6}
$$
One can use just a relatively open interval of positive scales about $t_*>0$ in the hypothesis. For that version use $|1-t_*|W_C$ in place of $W_C$. There is no analyticity of a graph projection in a length parameter in the proof. We use the graph criterion on the real boundary after continuing matrix elements of the two orders.

In particular the original smeared field on $C$ belongs by affiliation to the double cone of radius $R'$ about the centre whenever
$$
                   W_C+\sup_{v\in\operatorname{supp} f}|v|<R'.  \tag{7}
$$
For each prescribed upper size of the generating loops one can use just the join of the graphs of sufficiently small homothetic copies with their time smears inside that same cone. This follows by taking $T$ strictly between the two sides of (7), then taking the scale small enough for the original doubled assignments throughout $(-T,T)$, and applying (6) to the commutant of that join. In particular if $W_C\le 2r$ for a rest ball of radius $r$, this gives local generation at the original assignment. To apply it in an open region about the union of the assigned cones, partition the time support with a little spare room as in the last step of [locality in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1464), and use covariance. The inequality $W_C\le 2r$ holds for a planar coordinate polygon centred on its plane inside that ball. For a square of side $a$ about its centre the infimum of the radii in (7) for short smearings at zero is at most $a$, compared with $\sqrt2 a$ from the original prescription. Centres off the dense grid may be approached with a strict margin, or one may use spatial translation covariance.

### Auxiliary shapes and the original vacuum

We give the details of the joint parameter argument because a homothety can run along the edge of the admissible shapes. Include as auxiliary labels all simple rectilinear polygons on the dense grids, with the positive divisor (2). Keep the original labels too. These additions are made before the volume and character limits. The [straight construction of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L619) applies to these extra fixed shapes as follows.

1. There remain countably many classes. At each fixed choice of shapes one can subdivide as in the proof following (2). The [straight rounding hypotheses](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2412) are the same on compact disjoint placements, including their rotations. The polygons and reference patterns are fixed in this step. The comparison with the short template cycles and the comparison at rounding ties precede the estimate on the native normalisation in IV. In the placed word of IV use (2) in place of $N_{i,K}$ for the additional labels. The needed bound on $|A_{i,K}(C_0)/N^*_K(C_0)|$ follows from the bounded log difference between $A_{i,K}$ and the straight divisor on the representative, followed by the two-square comparison above. Thus the [rotation-source bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L683) holds for the extra marks. No invocation of the Paper's convergence theorem on an inadmissible shape is needed.
2. This is the only extra comparison with the physical division needed in the remaining rotation proof. In particular the common-grid quotient argument uses the very same unmarked histories, the change between two straight prescriptions uses the short cycles, and the products of the end ratios are bounded at the fixed set of marks. Signed symmetry and conjugation for the new division are exact. Extract further for the enlarged countable set in [the return to the cubes](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L730). The original limits are unchanged. The orientation corrections on the original orbits are determined by their own multipliers and can be kept as in IV. On native coordinate placements the correction is one. The fixed-cell estimates, the two reflections and the continuous placement arguments use disjoint fixed arrays with these same bounds. They give the enlarged reflection space, positive translation spectrum and bounded insertions at fixed heat. In the [width bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1278) and [local restart](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1544) the change to a finer fixed stop uses the same geometric count of intervals after the rotation-source bound. Hence the proof with the commutative ground-space algebra applies to this family. We need the extra marks only in positive-time correlations.
3. Every original ergodic character is covered. Indeed the moments on the vacuum of products of the old ground-space compressions are unchanged, by writing the products as limits at large time separations. The norm of a polynomial of those commuting operators is recovered from its even absolute moments by full support. Thus their unital algebra after norm closure embeds isometrically in the enlarged commutative algebra. Restriction of characters is onto by compactness and separation of points by continuous functions. Choose an extension of the prescribed character. The old reflection space embeds isometrically by the list map and reduces every old interval insertion by concatenation and its adjoint. The same is true for its globally cyclic sector on the heat-sandwiched old spatial letters, as in the proof of cyclicity. At an admitted native placement the new label agrees on all matrix elements with the original multiplied by $c(P)$, by the identity of the bare words and passage of their fixed scalar ratio to the limits. These assertions include matrix elements with auxiliary words. We extend $Y$ by zero on the orthogonal complement of the original vacuum sector when using this larger space.

### A quantitative continuation in one coordinate

Fix a spatial axis $x$ and the distinct levels of the vertices in this coordinate, ties retained. A change of these levels moves the intervening normal strands and translates the transverse pieces. Use a small real box keeping the order. The other coordinate levels stay in small compact boxes about their initial distinct levels, again with ties retained. We work away from collisions of nonincident sides of an individual polygon. The quantitative bound needed below in a fixed band of imaginary coordinates of size $O(a)$ is $\exp(C a^{-5})$ as $a\downarrow0$. Constants are allowed to depend on the fixed polygon and the compact boxes.

First consider a scalar Gram entry at times $-a,a$ with the two sets of $x$ levels independently variable. There may also be fixed lists at earlier and later times, placed strictly to the left of all the variable levels in $x$, with ample clearance. In the Gram calculation the two polygons have the same transverse coordinates. When the $x$ levels in the combined list are separated by at least $c a$ the entry continues holomorphically in **all** these levels, with their real parts in that order chamber. On smaller boxes with this separation the bound is
$$
                                \exp(C_c a^{-5}),                \tag{8}
$$
uniformly in their imaginary parts. We give the details for the two-circle transfer issue here.

Use $x$ as Euclidean time. The real correlation in the chosen state is evaluation of the insertion compressed to energy zero in the periodic limit, after rotating $x$ to time, by [the ground-space identity of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1487). The signed permutation preserves the normalisation and the character's correlations. Choose a compatible interval containing the packet with room. In the variable part divide it into cells of width $w=uL^{-j}$ comparable to $a$, with a sufficiently small fixed ratio $w/a$. Choose the grid offset with all the variable levels a fixed fraction of $w$ away from their nearest boundaries, shrinking the real boxes about the given levels by a fixed multiple of $a$. This is possible by excluding short intervals for the finitely many levels. Equivalently embed this sequence of cuts in the interior of the full interval with a short unmarked interval at either end, since no strand reaches the outside. Any fixed spectator lists lie in a separate interval with empty margins. For the normalised Schatten estimates it need not start at an integer multiple of its width. Use compatible individual widths for occupied cells. The spare unmarked pieces have normalised cost one at their own Hölder exponents.

On a cube of side $S$ take exponent $S/w$ for each variable cell, and include the factor $Z_K(S)^{-w/S}$ in its norm. The norm bound for an empty or occupied cell carrying through colour is obtained as follows.

* For real placements the $S/w$ power of the Schatten norm is the trace of the repeated interval and its adjoint alternately, with ordinary colour traces. Every cell boundary is normal to its crossing wires. Apply reflection in the three transverse axes to this whole repeated column with one fixed transverse width $b$ large enough for the packet. Cut only in empty transverse margins. Shorten the four counts to those of a fixed cube with side $S_0$ divisible by $2w,2b$. This is the [open-colour calculation for through lines](../../../AVERAGED_WILSON_PATHS.md#L196). In the longitudinal direction one keeps all indices at both ends and takes the Schatten norm of the resulting matrix kernel. In any transverse direction the colour contractions take place inside the occupied piece. Reflection reverses the order of each cut transfer. These facts also apply to a packet at a level with transverse runs, since the same end spaces occur in its double and no transverse cut meets those runs. Rescaling by (2) is multiplicative through the array. The resulting root has exponent $w b^3/S_0^4$, with the pressure cost of IV at this cell volume.
* At the variable level the imaginary changes of the two powers in (3) cost at most one in operator norm. Log convexity of its Schatten norm between two fixed real placements follows by three-lines interpolation applied to the same powers. Use endpoints on a compatible mesh of scale comparable with $a$, keeping the stated clearances. Through cells without a vertex level use the fixed full width. The resulting shortened arrays have $O(1/a)$ copies of packets with a bounded number of arcs in each copy. The fixed powers of the colour dimensions cost at most $\exp(C/a)$ before taking the root.
* For transverse coordinates take first the time separation on a grid comparable with $a$ and the other two coordinates on fixed grids. At the stop of spacing comparable with $a$ chosen sufficiently fine, all nonincident distances are at least a fixed multiple of the stop spacing. Here the clearances at each reflected end are of order $w$, and any close original and reflected-time strands within one packet are separated in time by $2a$. On the fixed cube there are $O(a^{-4})$ sites and at most $O(a^{-2})$ terminal slots. Use the absolute marked-norm and reduced-mass estimates in [the proof of the width bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1285). The log cost is at most $C a^{-4}(1+|\log a|)$. To check (2) at this varying stop, compare the same two calibration squares with their fixed aligned stops. Continuing the straight calculation through the intervening levels costs $O(1/a)$ in log for either square by the geometric count. The two fixed perimeter and turn counts therefore bound the two log coefficients of the discrepancy by $C/a$ in physical units. The total extra log cost is at most $C/a^2$. If $K-1$ is confined to a residue, the stop may be advanced a bounded number of levels. The constants are uniform at sufficiently small $a$ after the cutoff limit at each $a$.
* The other two spatial coordinates, identical in the two copies, can take arbitrary real grid values in their compact boxes. On the shortened cube use the last two coordinate divisions of (4) first. The number of distinct levels in either of those directions is bounded independently of $a$, with fixed separations of distinct levels. This is because the $O(1/a)$ repetitions translate only in $x$. Their real endpoint levels may now be chosen on fixed grids. Their doubles have fixed periods in these directions and retain the $x$ and time separations just used. This proves the same bound, with a changed constant, on the whole real range. For time gaps not aligned on the chosen stop, the same real interpolation in that coordinate uses a fixed number of cuts on the shortened cube with endpoints on a mesh comparable to $a$. In this case one can equivalently obtain general $a$ by the real heat continuity at fixed labels, approximating with arbitrarily fine grids and performing the time interpolation before the limit. Details on short periods at these cuts are given below.

There are $O(1/a)$ longitudinal cells of normalised root cost at most $\exp(C w a^{-4}(1+|\log a|))$ each. This suffices for (8). To justify using the resulting bound on a character, apply the interval power proof on the full packet, with the complex powers in its interior. Products of rectangular operators with the intermediate colour indices contracted obey trace Hölder with the indicated exponents. The exterior boundaries of the packet are uncharged. Fixed list vectors on either side have their own finite interval costs, removed by the power argument. For example first take the realisations of any finite number of powers and their adjoints together along the cutoff and period filters. Their limiting positive forms and Cauchy–Schwarz give the same bound on the operator as in the proof before (5). This construction works pointwise on the complex boxes. On compact subsets the locally uniform bounds for the original matrix elements give holomorphic limits by normal families. One may first work on the dense formal list vectors, and then use the uniform operator bound to obtain norm holomorphy by the Cauchy formula. At real grid points the operator coincides with the actual interval insertion, by its matrix elements against lists. Compress to energy zero. Its values lie in the closed linear space of the ground-state algebra, by analytic uniqueness on the real grid after applying any functional annihilating that space. Thus character evaluation is contractive also in the continuation. Overlapping boxes agree by the same uniqueness. No Schatten estimate at a complex time is being inferred by continuing an inequality between real expectations.

On a short transverse period introduced in the last interpolation, one can keep the estimates on fixed periods instead. In the time coordinate only the two levels at distance $2a$ in each transverse period cell occur, with the other cells a fixed distance away. Put the cut between the two levels in the middle of their gap and the cuts between distinct pairs in the middle of the long gaps, up to rounding on a mesh finer than a small multiple of $a$. Each resulting interval includes a fixed part of a long gap and has length bounded above and below by fixed constants. To keep its doubled period literally fixed as $a$ varies, place the pairs symmetrically about fixed compatible grid centres, take the cuts through those centres and midway in the long gaps, and choose the centres and the original transverse cell widths to allow these cuts on the grids. For example choose a fixed grid point near the centre of that transverse cell as the midpoint of the two times, and use the cell boundaries for the long-gap cuts. The distances to the short-gap cut are $a$ and are interpolated between positive endpoints comparable to $a$. Each double still has clearance of order $a$ at the reflected short end. Only the fixed comparison rectangles of the count above are needed.

### Removing the coincident levels

Fix the other coordinates of a spatial polygon in the indicated ranges. Let $X=(X_j)$ and $Y'=(Y'_j)$ be the two lists of $x$ levels in its two copies in the Gram entry. Use $z_j=X_j-Y'_j$, $y_j=Y'_j$. We work near the real diagonal $z=0$, allowing $|\operatorname{Re}z_j|\le C_0 a$ with any fixed $C_0$, and $y$ near one real configuration on the same scale. The underlying distinct levels of either single polygon have a fixed positive minimum spacing. Thus for small $a$ only corresponding levels can meet. The preceding calculation gives joint holomorphy where every $\operatorname{Re}z_j\ne0$. On compact sets in the rescaled variables staying off these hyperplanes the log bound is $O(a^{-5})$.

For fixed **real grid** configurations translate the first polygon relative to the second by $c$ in $x$. This gives a holomorphic function of $c$ for $|\operatorname{Im}c|<2a$. Indeed in original time the gap is $2a$ and the exterior list vectors have large additional margins. The complex displacement uses at most $|\operatorname{Im}c|$ in either adjacent heat by the spectrum condition. On any closed fraction of this strip the bound is again $\exp(C a^{-5})$. For the individual marks with the remaining heat use the real width estimate uniformly in the real levels. It follows from the same shortened array as in (4), using time width comparable to $a$. For this estimate the spatial copies in distinct time cells have identical spatial levels. Thus the three spatial endpoint divisions in (4) involve only a bounded number of fixed, uniformly separated levels. The terminal count after these divisions is the one in (8). The bound is independent of a common real spatial translation.

Here are details giving holomorphy throughout
$$
                     |\operatorname{Im} z_j|<2a
                                \quad\text{for every }j          \tag{9}
$$
on the above real-part neighbourhoods, with the same form of log bound on closed fractions and compact rescaled boxes in $y$. Write all distances temporarily in units of $a$.

First there is a neighbourhood of each point with real $y$ and **all** imaginary parts of $z$ equal to a common $t\in(-2,2)$. Write $z=z^0+c\mathbf 1$. For real $z^0,y$ in the box use $c$ on a fixed real interval far enough to the right to move all the differences off the hyperplanes by at least one. On this interval we have a joint complex neighbourhood in $z^0,y$ from (8). For real grid parameters use the strip in $c$ to return to $it$. To spell out uniformity, real grid values vary continuously after this return. Differences have a Lipschitz bound in the initial box by Cauchy, a common strip bound, and hence a Hölder bound on compact subsets of the strip by two constants. This extends the values continuously to all real parameters and preserves holomorphy in $c$. Expand in tensor Chebyshev polynomials in the real parameters $z^0,y$. Each coefficient is holomorphic in $c$ with the same strip bound times a dimension constant. On the initial real interval of $c$ it has also a factor $\exp(-c_1\max_j k_j)$ at multi-degree $k$. Two constants again give this gain with a smaller positive exponent on the return compact. Thus there is a joint complex neighbourhood at the required point. All bounds cost $\exp(C a^{-5})$ on compact rescaled boxes.

To pass to unequal imaginary parts induct on the number of vanishing real differences. Near a point with $k\ge1$ vanishing real differences, choose one of them, $z_i$, and fix its imaginary coordinate $t$. Write $\eta$ for all the remaining variables. Connect their target values to ones with common imaginary difference $t$ and real $y$ inside a compact rescaled box. Keep all the initially nonzero real differences away from zero. On $\operatorname{Re}z_i>0$ and on $\operatorname{Re}z_i<0$ the induction hypothesis applies, throughout a neighbourhood of this path. We explain why the extension through $z_i=it$ travels the whole path.

Take the Taylor coefficients in $z_i$ at $it+b$ with small fixed $b>0$. On a neighbourhood of the path the degree-$n$ coefficient has bound
$$
           \exp(C_\delta a^{-5})(b-\delta)^{-n}
$$
for any sufficiently small fixed $\delta>0$ by the positive-side continuation. In an open ball at the common-imaginary end the bound holds with $b+\delta_0$ instead for some $\delta_0>0$, by the first step, choosing $b$ small enough. On a finite chain of overlapping balls in $\eta$, three circles on complex lines gives the geometric interpolation of the two bounds with a fixed strictly positive exponent on the better one. The chain and this exponent are independent of $\delta$. Choose $\delta$ small enough that the resulting Taylor radius exceeds $b$. This extends through $it$ along the path, with the asserted log bound. The extension agrees on the negative side by uniqueness in $\eta$, starting at the common-imaginary end. For $k=1$ the half-domains are exactly those of (8). This proves the induction. The compact bounds are uniform by working in slightly larger rescaled boxes at each stage and taking finite covers. Local branches agree on overlaps by the same positive-side identity, or by using intersecting polydiscs meeting an already continued open chamber. Only finitely many levels are involved.

For an upper list $F$ with ample clearance in time and far to the left in $x$, take the Gram matrix of the vectors $\widehat B_a(C_X)F$, where the hat indicates (2). The end lists in this matrix satisfy the required clearances. By (9) the vectors have holomorphic extensions in the individual $x$ levels for
$$
              \max_j|\operatorname{Im} X_j|<(1-\epsilon)a       \tag{10}
$$
near the original real levels, with bound $\exp(C_\epsilon a^{-5})$ for $0<\epsilon<1$. Indeed on a polydisc about a real point use the Gram extension on the product of that polydisc and its conjugate, taking radii slightly below $a$. Mixed difference quotients are Cauchy vectors by differentiating the Gram kernel in the two variables. The Cauchy estimates on the resulting mixed coefficients give the norm-convergent vector series on smaller polydiscs. Its equality to the original real grid vectors follows by expanding the squared error with the Gram kernel. Use real overlap to patch. This is where the separation $2a$, as opposed to just an unspecified fraction of $a$, is used.

### The two orders at real time

Use first lists $F,G$ in the enlarged space with arbitrarily large positive time margin, lying sufficiently far to the left on **all** the used spatial axes. Write $v$ for time and $t$ for the scale. With scalar product linear on the right, consider the two functions on the physical grid of scales,
$$
\begin{split}
    F_+(v,t)&=\widehat b_{tC}
                   (e^{-i\bar vH}Y^* F,e^{-ivH}G),
                                  &&\operatorname{Im}v>0,\\
    F_-(v,t)&=\widehat b_{tC}
                   (e^{-i\bar vH}F,e^{-ivH}Y G),
                                  &&\operatorname{Im}v<0 .
\end{split}                                                       \tag{11}
$$
Here $\widehat b$ denotes the form in the same division. On compact positive scales, for bounded real time ranges, one has local holomorphy on the two sides with
$$
                W_C|\operatorname{Im}t|
                        <(1-\epsilon)|\operatorname{Im}v|
                                                                  \tag{12}
$$
and bound $\exp(C_\epsilon|\operatorname{Im}v|^{-5})$ at sufficiently small heights. The list margins may be chosen large depending on the indicated ranges and $\epsilon$.

We justify the cost in (12). With $v=x+i y$, $y>0$, take $a$ slightly smaller than $y$ and apply (10) to $\widehat B_a$ on the right vector $e^{(a+y)H}e^{-ixH}G$. Initially take $x$ purely imaginary on a long centred interval. Then the vector before $\widehat B_a$ is an actual end list and (10) applies uniformly as long as its time margin is kept. For independent scale parameters $t_\mu$ multiplying all coordinates on their respective axes, this gives separate widths $(1-\delta)a/w_\mu$ when the other parameters are real. Omit zero $w_\mu$. The real boxes of $t_\mu$ can be chosen of fixed size locally independent of $a$. Coordinate levels scale with their ties intact. On real grid parameters the vector is analytic in $x$ in a large disc, with bound $\exp(C a^{-5})$ by the uniform real width bound. The small scale-parameter boxes used here are inside the simple-polygon domain, with the original pattern on each axis. Their intermediate grid points need not satisfy the original chord–arc restriction.

For precision take equal real half-lengths $b>0$ in the independent scale parameters, at a real centre. The tensor Chebyshev coefficients have the bound
$$
     C\exp(C_\delta a^{-5})
          \exp\left(-\max_\mu k_\mu
                  \operatorname{arsinh}\frac{(1-2\delta)a}{b w_\mu}\right),
$$
where the maximum is over the displayed products. Indeed use the ellipse on just the axis giving the maximum, keeping a little extra real room for its endpoints. Continuity on the real boxes follows first by the separate Cauchy estimates on dense grids. For general $x$ on the return compact the same argument as before (9) extends the real values continuously and propagates the coefficient bound by two constants. The loss in the negative exponent can be made arbitrarily small by taking the disc in $x$ and the interior imaginary interval sufficiently large. After rescaling, the harmonic measure of the interval tends to one as the return points approach its middle. The needed real time range is fixed first.

On the common-scale line at the centre the growth of the product polynomial is at most $\exp(\sum_\mu k_\mu |\operatorname{Im}t|/b)$. The same estimate with a factor $1+O(\delta)$ in the exponent holds in a sufficiently small real neighbourhood of the centre, by the derivative of $\arccos$ there in scaled coordinates. Since $\operatorname{arsinh} z/z\to1$, the series converges with a spare fixed fraction of the negative exponent for $W_C|\operatorname{Im}t|<(1-\epsilon)y$, after choosing all losses small in terms of $\epsilon$. The polynomial summation cost is absorbed in the log bound. For joint holomorphy near each $v$ keep $a$ fixed and let the complex displacement of the end list vary with $v$. The other argument has the spare positive heat $y-a$. Uniqueness patches the scale continuations. The reverse order uses the conjugate mark with the end list $F$ and conjugation of the parameters. On native admitted labels the rescalings in the two orders agree, including for a non-real character. This proves (12).

To handle the singular real boundary, convolve in the real time variable with a compact Gevrey function of exponent $\beta'>\max(\alpha,5/6)$ in the convention of IV. Keep its support in the spare time margin. The convolutions are continuous up to the real edge in any strictly smaller cone (12). For example use the [almost analytic extension of the time function](../../../YM4_Nuclearity.md#gevrey-boundary-values-with-a-uniform-error), for which the $\bar\partial$ bound at height $u$ is $C\exp(-c|u|^{-\beta'/(1-\beta')})$. Shift the contour into the corresponding half-plane. The integral of the $\bar\partial$ term is absolutely dominated since its exponent exceeds five and the height on the function in (11) has increased by $|u|$. This proves uniform convergence to the edge on compact real subintervals. At the original labels the real values are exactly the two smeared matrix elements. This follows by the heat-vector limit of [the weak graph argument in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1437). In particular no equality of unsmeared row values is used.

### Propagation on an interval

Here is a direct contour proof of the continuation of the zero. Use the two convolutions just obtained, denoted $f_+,f_-$. Their real values agree near the starting scale $t_*$ for time in a compact subinterval of $(-T,T)$ with the support margin removed. This is the assumed commutation, first at dense admitted scales and then by the real continuity. We only need homothetic scales for this equality.

Fix the desired real time $v_0$ with $|v_0|+W_C|1-t_*|<T$, taking the convolution support sufficiently small. Choose $b>W_C |1-t_*|$ such that $[v_0-b,v_0+b]$ has the required clearance. Take a real polynomial $p$ on $[-b,b]$ with $p(\pm b)=0$, $p(0)=1-t_*$,
$$
                     W_C\sup|p'|<1-\epsilon
$$
for some $\epsilon>0$, and with $t_*+\lambda p(x)$ in a compact subinterval of $(0,\infty)$ for $0\le\lambda\le1$. Smooth the triangular path with those three values using the strict slope margin, approximate the derivative by polynomials and correct the three values by small quadratic interpolants. The case of no change of scale needs no continuation.

For every polynomial $q$ integrate
$$
     q(x)\big(f_+-f_-\big)(v_0+x,t_*+\lambda p(x))
$$
over the real interval. As a function of real $\lambda\in[0,1]$ the integral is real analytic. Indeed in the first term move the interval to the path $z=x+i c(b^2-x^2)$, and in the second use the opposite sign. For real $\lambda$ the paths and the deformation to them lie in (12) with a spare slope margin, taking $c$ small. The endpoint limits use the continuity just proved. For complex $\lambda$ sufficiently close to $[0,1]$ the displaced paths still lie in that cone: $p(\pm b)=0$ gives $|p(z)|\le C(b^2-x^2)$ there. The bounded integrals on the displaced contours are therefore holomorphic in the parameter. The original difference integral vanishes for small real $\lambda$, hence also at one. Polynomial density and continuity give equality at $x=0$. Arbitrarily small positive $t_*$ prove (6) with the full stated margin.

For the original fields one recovers every allowed smearing inside the margin by integrating the short convolutions and taking an approximate identity. On the common domain this is just averaging small translates of a fixed smeared field, with convergence by domain continuity. The far upper lists used in (11) have dense span in the common smooth topology. Indeed a fixed positive heat maps the Hilbert space continuously into that topology with dense range. A continuous linear functional vanishing on the indicated lists vanishes on the whole spatial translation orbit of each heated list by analyticity, since an open set of translations puts the list to the left in all three coordinates. This is [the argument of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1441) with a common orthant. The extension of $Y$ by zero only needs to be bounded, since both weak identities put the smeared operators on the smooth end vectors. Pass by density, restrict to the original sector, and use the same argument for $Y^*$. The [weak commutation criterion](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1334) with the spare translates now gives the graph conclusion.

## Using the full strips before passing to vectors

The following improvement gives the original localisation for **every** admitted spatial polygon. Omit coordinates with $w_\mu=0$ in the formulas below. Define $V_C\ge\max_\mu w_\mu$ by
$$
                  \sum_\mu\arcsin(w_\mu/V_C)=\pi/2 .             \tag{13}
$$
There is exactly one solution for any nonconstant contour. Then **(6) and (7) hold with $V_C$ in place of $W_C$**, including the version with a starting interval about $t_*$. In particular
$$
 V_C\le 2\max_\mu w_\mu\le 2r
 \quad\text{if } C\subset\overline B_r,\qquad
 V_C=\sqrt{w_1^2+w_2^2}\quad\text{on two axes}.                 \tag{14}
$$
Indeed $3\arcsin(1/2)=\pi/2$, and the two angles in the two-axis case are complementary. For the centred square of side $l$ the improved cost is $l/\sqrt2$.

### Separate continuations of the two-copy scalar

Use the same Gram entries with end lists far to the left on every used axis, with independent dilations $t_\mu,t'_\mu$ on each coordinate of the two copies. All parameters are initially real and close to the same positive $t_0$. Translation of the end lists in Euclidean time in a fixed compact range with clearance is allowed. All bounds below are uniform for $t_0$ in a fixed compact positive interval.

For the continuation on one axis $x$, (8) and (9) still apply if the other real coordinates differ between the two copies. Here is the required uniformity even when transverse levels of different copies are arbitrarily close. After shortening the longitudinal array in (8), first divide the original **time** coordinate as in the paragraph immediately before (9). In every transverse cell the two rows are at the fixed centre plus and minus $a$, possibly interchanged. Every arc, including each longitudinally reflected continuation, stays on its own row. There are no colour joins across the time cuts. Cut at the fixed centre and at the long-gap cell boundaries and apply the Hilbert–Schmidt bound in (4). Each double now uses only a single transverse shape and its copies. Interpolate the time level within its interval to endpoints with distances comparable to $a$ from the short end. The other two coordinate divisions of (4) on each resulting array therefore have uniformly separated distinct levels, exactly as in (8). The periods in these three directions all belong to a fixed finite set and the number of time divisions is bounded. The log bound in (8) follows unchanged. For the translation strip in the proof of (9) the bound uses the two individual widths separately, so this part already allows independent transverse levels.

Set
$$
       c_\mu=(t_\mu+t'_\mu)/2=t_0+a b_\mu,\qquad
       t_\mu-t'_\mu=(2a/w_\mu)\sinh u_\mu .                       \tag{15}
$$
With every other axis real, the scalar continues jointly in $(b_\mu,u_\mu)$ on any fixed bounded box with
$$
                   |\operatorname{Im} u_\mu|<\pi/2.             \tag{16}
$$
There is no corresponding fixed restriction on $\operatorname{Im} b_\mu$. The bound is $\exp(Ca^{-5})$ on compact subsets for sufficiently small $a$, with $C$ depending on the boxes. Indeed if $\operatorname{Re}u_\mu\ne 0$, the real part of the scale difference is nonzero, by (16). For a nonzero original level $x_j$, its difference in the two copies is $x_j(t_\mu-t'_\mu)$. On a compact box away from $\operatorname{Re}u_\mu=0$ its real part has absolute value at least a fixed multiple of $a$. Different original levels stay apart. Use (8), retaining a level $x_j=0$ if present as a single stationary packet of both rows. The same transfer applies to this packet since the rows are disjoint. At $\operatorname{Re}u_\mu=0$ the imaginary parts of **all** the level differences have moduli at most $2a|\sin(\operatorname{Im}u_\mu)|<2a$. Thus (9) applies on a neighbourhood, restricting the independent complex levels there to (15). These continuations agree on the overlap by uniqueness from the real values. In particular for the stationary packet the restriction in (9) at the real tie is the original value by the translation strip argument. The overlap in either half is connected to real values by decreasing $|\operatorname{Im}u_\mu|$ and $|\operatorname{Im} b_\mu|$.

For clarity, all changes of real variables in (15) can be made after continuous interpolation of the original grid data. For fixed $a$ the separate Cauchy bounds on slightly larger boxes give continuity in the real variables jointly by changing one axis at a time. Uniqueness and normal families then give the stated one-axis continuations at all other real values. This requires no closure of the grid under division by two.

### Simultaneous continuation and the cost in (13)

The scalar is jointly holomorphic, with bound $\exp(Ca^{-5})$, on compact sets in the scaled coordinates with
$$
                         \sum_\mu|\operatorname{Im}u_\mu|<\pi/2. \tag{17}
$$
To prove this, choose a large fixed real box $[-B,B]$ in each variable of (15) in the $(b,u)$ coordinates, with some extra real room. In the tensor Chebyshev expansion let $k_j$ be the degree in coordinate $j$, and put $h_j=\pi/2-\delta$ for a $u$ coordinate, $h_j=M$ for a $b$ coordinate. By (16), continuing just the coordinate giving the best estimate gives the coefficient bound
$$
 C\exp(Ca^{-5})
      \exp\left[-\max_j\big\{ k_j\operatorname{arsinh}(h_j/B)\big\}\right].
$$
Here the continued coordinate ranges over an ellipse of imaginary semiaxis $h_j$, with the real range enlarged correspondingly. At a point $\zeta=(b,u)$ in the prescribed compact set the product polynomial costs at most
$\exp((1+o(1))\sum_j k_j|\operatorname{Im}\zeta_j|/B)$, by integrating the derivative of $\arccos$ near zero, uniformly as $B\to\infty$. First choose $\delta$ small and $M$ large enough that $\sum_j|\operatorname{Im}\zeta_j|/h_j$ is strictly below one uniformly. Then choose $B$ large, and only then take $a$ sufficiently small. A fixed fraction of the coefficient exponent remains and gives normal convergence. The expansion recovers the continuous real values. This proves (17).

On the common-scale line take the two variables $t,t'$ independently in the discs
$$
                |t-t_0|,\ |t'-t_0|<(1-\delta)a/V_C .
$$
Use the inverse near zero in (15). Its arguments have modulus at most $(1-\delta) w_\mu/V_C<1$. Since $\operatorname{Im}\sinh u=\cosh(\operatorname{Re}u)\sin(\operatorname{Im}u)$, one has
$$
        |\operatorname{Im}u_\mu|
          \le\arcsin\big((1-\delta)w_\mu/V_C\big).
$$
The sum stays strictly below $\pi/2$ by (13), and the $b_\mu$ stay bounded. Applying the mixed coefficient argument of (10) on these two discs proves holomorphic extension in norm of $\widehat B_a(tC)F$ to the single disc, with bound $\exp(C_\delta a^{-5})$ on a slightly smaller disc. The same holds for the conjugate character. One can take real centres along the entire fixed scale interval. Where the vector was initially specified only at grid scales, density of those scales determines the extension.

Now repeat the passage to (11) with **one** Chebyshev expansion in the common real scale on a fixed interval. The preceding discs give width $(1-\delta)a/V_C$ for the vector at purely imaginary values of the auxiliary time shift. Thus the factor at degree $k$ on a real interval of half-length $b$ is $\exp(-k\operatorname{arsinh}((1-2\delta)a/(bV_C)))$. The real-scale bound for the long time disc and the two-constants argument in (12) apply unchanged. This proves (12) with $V_C$ for every fixed loss $\epsilon>0$. The Gevrey contour and polynomial paths following (12) now give the claimed improvement of (6) and (7).

## Local generation and a common time axis

For every open $O$ the generating graphs can be restricted to individual spatial loops with assigned sets of arbitrarily small spacetime diameter in the given coordinates. More precisely for any open cover of $O$ one has
$$
                        M(O)=\bigvee_i M(O_i)                   \tag{18}
$$
when the $O_i$ are open subsets covering $O$.

First consider an individual loop. Its spatial placement has a native model using at most three coordinate directions, since its edge directions span a subspace of dimension at most three. Choose spatial axes and a centre in the native grid arbitrarily near the desired centre. The enlargement of the containing radius and change of centre can be absorbed by the strict assignment margin. At all positive grid scales there is an admitted copy, by the invariance of the geometric conditions under a homothety and sufficiently fine subdivision at its own level. In each application the frame is fixed. The compact union of assigned closed cones has a neighbourhood inside $O$. For a time $v_0$ of the smearing support take $T>2r$ close enough that the segment of centre times $v_0+[-T,T]$ and a small neighbourhood of it are still inside $O$ after the given motion. Cover this compact segment by the $O_i$ and use a Lebesgue number. At all sufficiently small scales each sufficiently short time smearing on this segment fits in one member of the cover, with the desired bound on its diameter. For a general time probe compactly supported inside the segment use a finite Gevrey partition, first for the weak commutations on the common domain. Such partitions follow, for example, by convolving a partition of the interval by indicators with a short Gevrey approximate identity. Small time translates have the same margins. The graph criterion therefore gives the hypothesis of (6) for the commutant of this restricted join. By (13)–(14) its conclusion holds in a neighbourhood of $v_0$. A second finite partition gives the whole original smearing, again using weak commutation before applying the graph criterion. Covariance gives this argument in the prescribed frame.

The assertion also holds if the generating prescription includes a whole disjoint spatial list as one field. Here are details of passage to graphs in this case. Each individual loop has the same available containing ball as the joint list. For a bounded $Y$ in the commutant above, individual graph commutations hold with a spare time interval for each letter. Use the [two external blocks at common time](../09-Boundary-inequalities/YM4_Wilson_Transfer.md#a-whole-disjoint-spatial-list-at-one-time) with the [uniform positive-gap estimate](../../../WILSON_COMMON_TIME.md#uniform-blocks-at-positive-relative-times). In both orders the approximating words $L_\epsilon$ have
$$
 \|P_j L_\epsilon P_k\|\le C\exp(C(2+j+k)^\gamma),
 \qquad \gamma=\max(\alpha,5/6),
$$
and converge strongly on each pair of external blocks to the joint insertion, respectively its formal adjoint. Here $\alpha$ is the original common-domain exponent. Choose an extra common time smearing $g$ of exponent $\beta'>\max(\gamma,\beta,9/10)$ with compact support in the spare interval. Integration by parts as in [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1305) adds the factor $C_g\exp(-c_g|j-k|^{\beta'})$. For fixed input block the output tail is now summable uniformly in $\epsilon$. Thus we have norm convergence on every finite-energy input for the two orders. At fixed $\epsilon$ weak commutation holds for the words and the extra time averaging by the convergent separated smearing expansion in the two-block proof. For a product, move $Y$ past one letter at a time using preservation of each closed graph on the successive input vectors. This also follows directly by weak commutation applied to the smooth subwords on either side of $Y$. The same applies to $Y^*$. Pass to the limit on finite energies, then to the original domain by continuity of the joint smeared field there. To recover any original probe convolve it with increasingly short such $g$ of integral one, using the same margin. These convolutions converge on the original domain by averaging translates of the fixed smeared field. The graph criterion proves the assertion. No common-time operation on intersecting contours is involved.

There is now a short independent deduction of bounded-cone cyclicity from (18). In the globally cyclic sector take an arbitrarily small upright double cone $G$ whose closure fits inside the given cone. The algebra generated by all translates of $M(G)$ contains every bounded-cone algebra by (18). If a vector annihilates the given cone on the vacuum, it annihilates every product of elements of $M(G)$ independently translated within a sufficiently small open set about zero. Continue first in the initial translation and then in each successive difference. In these variables the bounded pieces have positive-spectrum translations between them. Along any basis of future timelike vectors one variable at a time the scalar is bounded holomorphic in the upper half-plane with continuous edge. Vanishing on a real open box gives vanishing for all real values by reflection and uniqueness. Thus the vector annihilates the globally generating products and is zero. The proof of (18) itself uses density of heated lists on an unbounded spatial orthant, which needs no cyclicity hypothesis on a bounded cone.

In particular for any $0<\eta<R$ we have the exact identity
$$
             M(O_R)=\bigvee_{|v|<R-\eta}
                       \alpha_{(v,0)} M(O_\eta).                 \tag{19}
$$
To verify it let $Y$ commute with the right side. For a bounded $B$ in $M(O_\rho)$, $\rho<\eta$, the commutation with $\alpha_{(v,0)}B$ holds for $|v|<R-\rho$ by containment. For finite-energy $F,G$ take the two orders
$$
   \langle Y^*F,U(v,s e)B U(-v,-s e)G\rangle,\qquad
   \langle U(-v,-s e)F,B U(-v,-s e)YG\rangle
$$
at real parameters, for a spatial unit vector $e$. The first continues to $\operatorname{Im}v>|\operatorname{Im}s|$ and the second to $\operatorname{Im}v<-|\operatorname{Im}s|$ by positive spectrum, using conjugate variables on the first argument of the second pairing. They are continuous at the real edge. For small real $s$ the two orders agree on any compact time subinterval by the same containment with spare margin. The polynomial path argument following (12) now gives agreement throughout $|v|+|s|<R-\rho$. Density therefore puts every translate of $M(O_\rho)$ with this clearance in the right side of (19). Such translates for arbitrarily small $\rho$ cover $O_R$. Apply (18). The reverse inclusion is isotony.

## Detection in the two shortened intervals

There is an exact consequence for the [one-tip projections (CO)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#moving-one-tip-with-unrestricted-interior-and-exterior-operations). Use the two inclusions $A=A^*\in M(O_{R+d})\cap M(O_{R-d})'$, $0<d<R/10$, in the globally cyclic vacuum. Write $L=R+d$ and $I(a,b)$ for the open cone with its two tips at times $a,b$ on the axis. For **any** $0<h<L$ let
$$
       N_+=M(I(-L+h,L)),\qquad N_-=M(I(-L,L-h)).
$$
With $k$ a real even smooth probability density supported in $(-1/32,1/32)$, set
$$
 m(E)=\int_0^d E|\widehat k(uE)|^2\,du,\qquad
 z=m(H)^{1/2}A\Omega,\quad
 P_\pm=[\,\overline{m(H)^{1/2}(N_\pm)_{\rm sa}\Omega}^{\,\mathbb R}\,].
$$
Brackets denote the real orthogonal projection. Then
$$
                   P_+ z=P_- z=0\quad\Longrightarrow\quad z=0. \tag{20}
$$
In particular the same holds for the two larger joins in (CO) with $h=3d+t<L$. For $A$ of either definite time parity it suffices to use just one of the two projections since time reversal interchanges their ranges. The squared norm of $z$ is comparable to the initial drop, by the change of variable $uE=v$ in $m$. The result concerns actual bounded admissible $A$.

Here are details including the singular multiplier at the edge. Extend $m$ oddly to $\mathbb R$. Let $g_\epsilon$ be a real even smooth probability density supported in $(-\epsilon,\epsilon)$. Put $k_u(t)=u^{-1}k(t/u)$ for $u>0$. The bounded self-adjoint time average
$$
     B_\epsilon=-\int_0^d\!\int
          (g_\epsilon' * k_u * k_u)(t)\,\alpha_t(A)\,dt\,du
$$
has column $i m(H)\widehat g_\epsilon(H)A\Omega$ in the Fourier convention $\int e^{itE}g(t)\,dt$. Its defining signed weight has first norm at most $d\|g_\epsilon'\|_1$. Choose $C=M(O_\rho)$ with $0<\rho<\min(L-h,R-2d)$. For all sufficiently small $\epsilon$ the inner inclusion gives $[B_\epsilon,C]=0$ and $C$ is inside both shortened cones with an additional time margin $\epsilon$.

For $X$ in either shortened cone with both tips moved inward by $\epsilon$, and arbitrary $D,F\in C$, put $Y=DXF$ and $W_\epsilon=m(H)^{1/2}\widehat g_\epsilon(H)$. Then
$$
 \big|\langle D^*\Omega,[B_\epsilon,X]F\Omega\rangle\big|
      \le \sqrt{2}\,\|P_\pm z\|
        \big(\|W_\epsilon Y\Omega\|^2+
                    \|W_\epsilon Y^*\Omega\|^2\big)^{1/2}.        \tag{21}
$$
In fact the matrix element is $\omega([B_\epsilon,Y])$. On a Hermitian $Y_j$ this is $-2i(z,W_\epsilon Y_j\Omega)_{\mathbb R}$. Time averaging $Y_j$ with $g_\epsilon$ puts the second vector in the indicated range. Use the two Hermitian parts of $Y$ and the parallelogram identity.

If both responses vanish, cyclicity of $C$ and (21) imply that $B_\epsilon$ commutes with both inward shortened algebras as an operator. By (19) their join is $M(O_{L-\epsilon})$. Indeed use one fixed sufficiently small $\eta$ so the two intervals for translates of $M(O_\eta)$ overlap, possible since $h<L$. Consequently for every Hermitian $X$ strictly inside $O_L$,
$$
        0=\lim_{\epsilon\downarrow0}\omega([B_\epsilon,X])
          =-2i(z,m(H)^{1/2}X\Omega)_{\mathbb R}.
$$
This limit uses just the bounded multiplier on the column. The inner union generates $M(O_L)$ by compact assignments, so bounded strong approximation gives the same identity for $X=A$ by the outer inclusion. This proves (20). For parity use the time reflection of [the two orders](../07-Grids-and-energy/YM4_Parity_Pairing.md#time-reflection-and-the-spatial-support-of-the-increment-vector).

In (21) one may restrict $X$ to translates of a single smaller algebra as in (19). In that case it suffices in the zero assertion to use the two real spans generated by the corresponding $DXF$ and small common translates with the indicated clearances, taking both Hermitian parts. The step using cyclicity in (21) eliminates an exact kernel. It gives no uniform estimate on $D,F$ for approximating specified vectors. In particular (20) does not assert a lower bound for the sum of the two projection norms.

### A quantitative bound on all the commutator columns in one interval

Use the **larger** projection $\widetilde P_+$ of (CO), with $h=3d+t<L$, or its time reverse $\widetilde P_-$. Fix $0<\epsilon\le d/2$. Take any finite family of Hermitian $X_j$ in the corresponding shortened cone with both tips moved inward by $\epsilon$, satisfying $\sum_j X_j^2\le1$. Write
$$
       Y_j=i[B_\epsilon,X_j],\qquad
       L_Y^2=\sum_j\|Y_j\Omega\|^2,\qquad e=\|\widetilde P_\pm z\|.
$$
For $0<s\le R$ one has
$$
 \left(\sum_j\|T_sY_j\Omega\|^2\right)^{1/2}
           \le L_Y^{1-\theta}\min(L_Y,C e)^\theta,\qquad
 \theta=\frac{s}{10R}\left(1-\frac4\pi\arctan(1/2)\right).       \tag{22}
$$
Use zero if $L_Y=0$. In particular $L_Y\le 2\|B_\epsilon\|\le 2d\|g_\epsilon'\|_1\|A\|$. The estimate keeps the quadratic family bound and has no cost for approximating a vector by a column from the common interior.

Fix a spatial direction $n$. For real $v,x$ with $|x|-|v|>5R$ put $D_j=\alpha_{(v,xn)}Y_j$. Indeed $Y_j\in M(O_{R+2d})$. Even with an additional common shift of modulus less than $\epsilon$, the $D_j$ are spacelike to the outer cone defining the commutant in (CO), which is contained in $O_{R+2d+t}$. They commute with $B_\epsilon$ and all $X_k$. Thus $D=\sum_j D_j X_j$ is Hermitian and its $\epsilon$ time average is in the join defining $\widetilde P_\pm$. The row bound gives
$$
 \|D\Omega\|=\left\|\sum_j X_jD_j\Omega\right\|\le L_Y.
$$
Applying the identity behind (21) gives
$$
   \left|\sum_j\langle Y_j\Omega,U(v,xn)Y_j\Omega\rangle\right|
      =|\omega(i[B_\epsilon,D])|\le C e L_Y .
$$
Here $\|W_\epsilon\|\le C$ by the boundedness of $m$. The same sum has absolute bound $L_Y^2$ throughout the forward translation tube.

Take $b=10R$. For $w$ in the upper half-plane set
$$
            v=(w-b^2/w)/2,\qquad x=(w+b^2/w)/2 .
$$
The two null coordinates have positive imaginary parts. On the real boundary away from zero, $|x|-|v|=\min(|w|,b^2/|w|)$. At $w=ib$ the harmonic measure of the good set $b/2<|w|<2b$ is $p=1-(4/\pi)\arctan(1/2)$. The bounded analytic two-constants theorem gives
$$
        \sum_j \|T_{b/2}Y_j\Omega\|^2
                  \le L_Y^{2-p}\min(L_Y,C e)^p .
$$
Log convexity between zero and $b/2$ proves (22). At zero response this argument gives operator commutation by separation on the bounded cone. For nonzero response the exponent decreases with $s/R$, and the other factor involves the actual unsmoothed commutator norms. The initial drop alone has not replaced that factor.

## A three-point estimate without the norm of the middle operation

There is a different contour for positive Euclidean times on both sides. Here $B=B^*$ can be any bounded insertion. Only its **vacuum column** occurs in the bound. For a fixed $s>0$ suppose
$$
  [B,\alpha_t(Y)]=0\quad(|t|\le16s),\qquad
  [B,\alpha_t(X)]=0\quad(-s/2\le t\le-s/25).                    \tag{23}
$$
One may instead use $[s/25,s/2]$ for the second interval. There is no required commutation at $t=0$ for $X$. Suppose
$$
           \|T_r B\Omega\|\le K(s/r)^p,\qquad 0<r\le s,
                      \qquad p\ge0 .
$$
There are absolute numbers $0<c<1$, $0<\eta<1$ such that
$$
 |\omega(Y T_{cs} B T_s X)|
 \le C_p K\,(\|Y\|\|X\Omega\|)^{1-\eta}
                   (\|X\|\|Y^*\Omega\|)^\eta .                  \tag{24}
$$
In particular $Y$ and $X$ may contain arbitrary joint operations inside their respective allowed families. No commutation between $X$ and $Y$ is used in (24).

If in addition $[Y,\alpha_t(X)]=0$ for $|t|\le20s$, and
$$
       \max(\|T_r X\Omega\|,\|T_r X^*\Omega\|)
                                \le J(s/r)^q,\qquad 0<r\le s,
$$
then the **same** two heat lengths give
$$
                |\omega(Y T_{cs} B T_s X)|\le C_{p,q} KJ\|Y\| . \tag{25}
$$
In all the formulas $T$ denotes the physical semigroup on the selected Wilson completion. For fixed bounded entries the scalar can be evaluated by inserting finite Gram resolutions on lists with the indicated positive heat gaps. Thus the new estimates apply on the original order of limits.

### A disc with a short return on one side

In the unit disc define
$$
 v(w)=i(1-1.01w)-w/2+w^2/4,\qquad b=\operatorname{Im}v.
$$
Writing $w=x+iy$ gives $b=(1-x)(1-y/2)-0.01x$. If $b\le0$ on the closed disc then $1-x\le0.02$ and $|y|\le0.2$. Thus
$$
         -1/2<\operatorname{Re}v
             =-1/4+(1-x)^2/4-y^2/4+1.01y<-1/25 .
$$
For the opposite interval replace $v$ by $-\overline{v(\bar w)}$. In either case on the circle put $b_\pm=\max(\pm b,0)$, use normalised angular measure, and write $m_-=\int b_->0$, $\eta=\int_{\{b<0\}}1$. We have $\int b_+=1+m_-$ and $0<m_-\le0.01$.

Choose $c=m_-/4$. Let $u$ be holomorphic, real part zero at zero, and with boundary imaginary part
$$
      a=\delta b_+-k b_-,\qquad
        \delta=\frac{k m_- -c}{1+m_-},\qquad
          k=2\text{ for (24)},\quad k=1/2\text{ for (25)} .
$$
Then $u(0)=-ic$, $v(0)=i$, and $0<\delta<1/2$. The functions are continuous on the closed disc. In fact the angular Lipschitz constant of $a$ is at most $2(1.01+1/2+1/2)$, so the conjugate Poisson formula bounds $|\operatorname{Re}u|<16$. To see the bound subtract the value at the point in the cotangent integral and use $|t\cot(t/2)|\le2$ on $[-\pi,\pi]$. The resulting bound is twice the Lipschitz constant. Also $|\operatorname{Re}v|<3$. Inside,
$$
            \operatorname{Im}u
           =\delta\operatorname{Im}v-(k-\delta)\mathcal P b_-
           <\delta\operatorname{Im}v,
$$
where $\mathcal P$ is Poisson extension. In the first choice one also has $\operatorname{Im}u<\operatorname{Im}v$ throughout the open disc by the boundary inequality.

Use the ordered vacuum functions with $Y,B,X$ placed at times $su,0,sv$. At the centre this gives the left side of (24) before taking absolute values. In the interior order the three entries by **increasing imaginary time**. These scalar functions are holomorphic by the spectrum condition. At each change of order the adjacent entries have the same imaginary time, so the switch uses the ordinary real commutation at their relative real time, between the remaining heat factors. At $\operatorname{Im}u=0$ use the first part of (23), and at $\operatorname{Im}v=0$ the second. Only for (25) can $u,v$ switch, using the additional hypothesis. The continuous functions glue holomorphically by Morera on the regular level arcs. The isolated critical points are removable by boundedness for the fixed operators. The ordered functions are continuous up to the circle from every relevant order by strong continuity, including on ties.

On $b>0$ the order is $B,Y,X$. The first heat has length $s\delta b$, the second $s(1-\delta)b$. On $b<0$ in (24) the order is $Y,X,B$ with both heat lengths $s|b|$. In (25) the negative arc has order $X,Y,B$ with both lengths $s|b|/2$. Thus the boundary estimates in (24) are $K\|Y\|\|X\Omega\|$ on the positive arc and $K\|X\|\|Y^*\Omega\|$ on the negative one, each times $C_p\max(1,|b|^{-p})$ by heat contraction. In (25) they are both $C_{p,q} KJ\|Y\|\max(1,|b|^{-p-q})$. Use the logarithmic mean inequality. The log of the last weight is integrable since $b$ is a nonzero trigonometric polynomial. Zero constants follow by approximation of the upper bounds. This proves both estimates.

One may sum over finitely many pairs $Y_j,X_j$ with one common $B$ and common intervals. In (24) use the row norm of $(Y_j)$ and column norm of $(X_j)$, with the ordinary column norms of $(X_j\Omega)$ and $(Y_j^*\Omega)$ respectively. Indeed on the positive arc the row acts on the vector of the heated $X_j$ columns, and on the negative arc the column acts on the heated $B$ column before pairing with $(Y_j^*\Omega)$. In (25) require both the row and column norm of $(Y_j)$, taking their maximum, and take the square sums in the two bounds on $X_j$. These are operator estimates before the scalar logarithmic mean. The constants are independent of the length of the sum.

### Applying the estimate to the initial drop

For $B=B_\epsilon$ above with $\epsilon\le d/2$, one has
$$
       \|T_rB\Omega\|\le C\sqrt{d/r}\,\|z\|,\qquad r>0,           \tag{26}
$$
since $m(E)\le dE$ and $|\widehat g_\epsilon|\le1$. Thus (24) has $K=C\sqrt{d/s}\|z\|$ at $p=1/2$. In (25) one may use for $X$ a second such differentiated average of a Hermitian $X_0$, under its stated commutations. The bound then reads
$$
         C(d/s)\,\|Y\|
          \sqrt{D_A(0,d)D_{X_0}(0,d)} .                          \tag{27}
$$
Here $D$ uses [the original time differences](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#a-conjecture-about-the-loss-of-correlation-over-equal-time-intervals). Both constants are independent of the removed time regularisation. For completeness at positive heat $T_{cs}B_\epsilon T_s$ converges in norm as $g_\epsilon$ approaches the identity. Move the derivative to $T_{cs}\alpha_t(A)T_s$, which is norm differentiable with uniformly continuous derivative by the two positive heats. Integrate the result against $k_u*k_u$ and in $u$ on $(0,d)$. At the end $T_s X$ on the vacuum only needs column convergence. There is no sharp-time limit of the individual Wilson fields in this step.

For example take $s\le R/64$, $d\le s/200$ and the original relative $A$. For (24) take $Y$ anywhere in $M(O_{R-20s})$ and
$$
 X\in M(I(-R+2s,R+d))\ \vee\ M(I(-R-3d,R+2s))'.
$$
Under the indicated negative shifts the first cone fits in $O_{R-2d}$ and the cone defining the second commutant covers $O_{R+2d}$. Both (23) follow, for the second join using **both** memberships of $A$. The future tip of the first cone reaches the full outer assignment. The proof works with reversed times as well. In particular one need not estimate the word length in a presentation of $X$.

Equation (27) controls a middle operation with a separate end observation. It has two differentiated entries. The self-pairing in (AL) has just one short difference, and the entire original $A$ cannot be placed in the displayed shortened cone by containment. These distinctions matter even though the dimensional factor in (27) is the desired one.

### When both outside entries reach an end of the interval

For two one-sided commutations there is an exact interpolation exponent. Again take $B=B^*$, and assume $[B,\alpha_t(X)]=[B,\alpha_{-t}(Y)]=0$ for $-b\le t\le-a$, with $0<a<b$. Either interval may independently be reversed. Put
$$
   \alpha=\frac1\pi\big(\arctan(b/s)-\arctan(a/s)\big),\qquad
   \lambda=1-2\alpha
      =\frac2\pi\big(\arctan(a/s)+\arctan(s/b)\big).
$$
Then
$$
 \begin{split}
 |\omega(Y T_s B T_s X)|
 \le{}&(\|B\Omega\|\|Y\|\|X\Omega\|)^\alpha
       (\|B\Omega\|\|X\|\|Y^*\Omega\|)^\alpha\\
      &\cdot(\|B\|\|X\Omega\|\|Y^*\Omega\|)^\lambda .             \tag{28}
 \end{split}
$$
This includes the same finite sums as in (24), using the row of $Y_j$ and column of $X_j$. For the two opposite joins in (CO) one can, for instance, use $a=4d$, $b=R/2$ for $B=B_\epsilon$, $\epsilon\le d/2$, and the joins at $t=R/2$. In fact the two shifted interior cones fit in $O_{R-2d}$ and the cones defining the shifted commutants contain $O_{R+2d}$. No presentation of an element of either join is needed. Thus for row and column contractions the bound is at most
$$
           C\,D_A(0,d)^{(1-\lambda)/2}\|A\|^\lambda
$$
with $\epsilon=d/2$ and a fixed rescaled time function. The exponent is smallest at $s=\sqrt{ab}$.

For the proof place $Y,X$ respectively at complex times $u,v$, using conformal maps from the unit disc to the lower and upper half-planes with centres $-is,is$. The vacuum pairing in the order $Y,B,X$ is bounded analytic. On the circle the two intervals of real commutation each have preimage an arc of normalised length $\alpha$ by the Poisson kernel. Rotate the two parameters independently so that these arcs are disjoint. On the first arc put $B$ at the left end, on the second put it at the right end, and elsewhere use the original order. Only real-time commutations are used. Take the logarithmic mean. The radial limits at the two possible poles are irrelevant by boundedness. For sums use the row and column estimates in each of the three orders.

There is also a limitation on generalising this contour. Suppose that along a holomorphic change of the three times either outside entry can pass the middle one only at real relative times in its specified interval. Use the relative time with centre $is$, reversing the relative sign where needed. Before its first crossing this time is in the upper half-plane. Its harmonic measure of the specified real interval is a bounded positive harmonic function of the parameter there, with value $\alpha$ at the centre. At a crossing this function tends to one, using a slightly enlarged interval for the argument. Hence the portion of the boundary on which such a crossing has been used has harmonic measure at most $\alpha$, counting as well the points where the time first reaches the interval on the boundary. One direct proof on the disc is to take the component of the upper-half-plane preimage containing zero, use this harmonic function there and set it equal to one on the rest of the disc. This gives a superharmonic majorant by the pasting lemma, since the inside limit is one along the interior boundary. Apply the mean inequality and Fatou, then remove the enlargement. This argument concerns disc deformations using just the two stated real intervals, with continuous finite interior parameters. Therefore a portion of measure at least $\lambda$ must remain if putting $B$ at an end is the only way of replacing its operator norm by its column norm. This is an obstruction to that method, without any claim that (28) is optimal as a correlation inequality.

### Retaining the two-point ratio with bounded unitaries

For the actual ratio one can avoid any hypothesis on the size of $\|A\|$ compared to the initial drop in using (28). The observations in this paragraph are products on independent copies of the selected Wilson theory. The estimate on their two outside entries is uniform even when those entries couple the copies.

Put $a_0=(A-\omega(A))\Omega$ and $\Delta_t=\langle a_0,(1-T_t)a_0\rangle$. Suppose $\Delta_d>0$ and fix the time $d\le s\le R$ of the desired comparison. With $\sigma^2=\Delta_s$ let
$$
             V_n=\left(\exp(i(A-\omega(A))/(\sigma\sqrt n))\right)^{\otimes n},
                        \qquad x=\Delta_d/\Delta_s .
$$
Then $d/s\le x\le1$ by concavity. Use the product vacuum and the product heat $T_t^{\otimes n}$. All products at finite $n$ use independent copies **after** the original ordered limits. Equivalently on any fixed finite families of lists the product Gram identities are limits on independent copies in the same order. The two inclusions hold on the product net by functional calculus, and its two shortened joins satisfy exactly the same time inclusions. No estimate from a volume bound in the product theory is required.

For every fixed $t\ge0$ one has
$$
      \langle V_n\Omega_n,T_t^{\otimes n} V_n\Omega_n\rangle
                               \longrightarrow e^{-\Delta_t/\Delta_s}.
$$
In fact the single-copy expression is $1-\Delta_t/(n\sigma^2)+O_{A,s}(n^{-3/2})$ by expansion through degree two, since $T_t\Omega=\Omega$. The adjoint gives the same limit. The error uses only the fixed bounded operator before taking $n\to\infty$. Thus the symmetrised drops satisfy
$$
 \begin{split}
    D_{V_n}(0,d)&\longrightarrow 1-e^{-x},\\
    D_{V_n}(s,d)&\longrightarrow
             e^{-1}\big(1-\exp(-D_A(s,d)/\Delta_s)\big).
 \end{split}                                                     \tag{29}
$$
In particular the limiting ratio is between $e^{-1}(1-e^{-1})$ and $1/(e-1)$ times the original one by concavity on $[0,1]$. The variance of $V_n$ has lower limit at least $1-e^{-1}$ by comparison with the heat at $s$. These statements keep the two unnormalised differences separate until after taking the limits.

Use the signed average defining $B_\epsilon$ on $V_n$, with $\epsilon=d/2$ and a fixed rescaled $g$. Apply (28) separately to the Hermitian parts. For $r=\sqrt{2dR}$, arbitrary row and column contractions $(Y_j),(X_j)$ in the two opposite joins at $t=R/2$ on the product space, we obtain
$$
 \limsup_{n\to\infty}\ \sup_{(Y_j),(X_j)}
 \left|\sum_j\omega_n\left(Y_j T_r^{\otimes n}
                  B_{d/2}(V_n) T_r^{\otimes n} X_j\right)\right|
                                      \le C \sqrt{x}.             \tag{30}
$$
Indeed each differentiated part has norm at most a numerical constant and squared vacuum norm bounded by $C D_{V_n}(0,d)$, by (26) in its bounded-multiplier version. The power in (28) for $a=4d$, $b=R/2$ is at most $C\sqrt{d/R}$ here. The resulting extra factor $x^{-\lambda/2}$ is bounded by $\exp(C\sqrt{d/R}\log(R/d))$, uniformly bounded. More generally the estimate holds at either common heat length $r$ for which $(d/r+r/R)\log(s/d)$ stays bounded, with the corresponding change in constant. The estimates precede the supremum in (30), so the outside operations may depend on $n$.

This removes the power of the operator norm for the indicated three-point calculation on a sequence retaining the ratio. It does not place $V_n$ itself in either shortened join, nor does it estimate its self-correlation by (30).

## What an unbounded two-point ratio forces in the product theory

The following statement keeps the original self-correlation. It does not require any approximation of an admissible observable by operators from the shortened intervals.

Write $a=(A-\omega(A))\Omega$, $\delta=D_A(0,d)>0$ and $M=(s/d)D_A(s,d)$ for $d\le s\le R$. Define $f(t)=\operatorname{Im}\langle a,e^{itH}a\rangle$. Then for some $0<t\le s/8$,
$$
                        f(t)\ge c_0 M .                           \tag{31}
$$
Indeed the average of $\sin(tE)$ on $0<t<h$ is $(1-\cos(hE))/(hE)$. Average this on $s/16<h<s/8$. With $x=sE$ the result is bounded below by $c\min(x,1/x)$ for $x>0$. This follows near zero by Taylor expansion, for large $x$ by integrating the cosine, and on compact positive intervals by strict positivity and continuity. It dominates $c_0 x e^{-x}$. Use the spectral measure of $a$ and $1-e^{-dE}\le dE$. Moreover
$$
 |\langle a,(U(y)-1)U(y')a\rangle|
       \le C(1+|y|_*/d)\delta,\qquad |y|_*=|y^0|+|\mathbf y|,   \tag{32}
$$
for any two four-translations, by the forward spectrum. In particular, on a sequence $M/\delta\to\infty$, the times in (31) satisfy $t/d\to\infty$.

Use the centred self-adjoint $Z=(A-\omega(A))/\sigma$, $\sigma^2=2f(t)/\pi$, and put
$$
  W_n(y)=\big(\exp(i\alpha_y(Z)/\sqrt n)\big)^{\otimes n},
  \quad W=W_n(0),\quad V=W_n(te_0).
$$
We use $H$ for the original Hamiltonian and count copies separately. Define
$$
  L_n=\sum_{j=1}^n (1-|\Omega\rangle\langle\Omega|)_j,\qquad
  Q_m=1_{[0,m]}(L_n).
$$
A vector in $Q_m$ may be entangled over all $n$ copies and the energies in the occupied copies have no upper cutoff. At each fixed original $A,d,s$ one has
$$
       \lim_{n\to\infty}\|(WV+VW)Q_{m_n}\|=0
                    \quad\text{whenever }m_n=o(n).             \tag{33}
$$
For each fixed $m$, any fixed $b>0$, and either sign of the exponent of $W_n$, one has
$$
 \limsup_{n\to\infty}
 \sup_{|y-y'|_*\le bd}
       \|(W_n(y)-W_n(y'))Q_m\|
 \le C_b\big(\sqrt{(m+1)\delta/M}+\delta/M\big).               \tag{34}
$$
The bounds also hold after arbitrary matrix amplification of the displayed operators and projections. The product limit always follows the Wilson limits at fixed observations. The constants in the errors that vanish in $n$ may depend on $A$.

To prove these statements, for any centred $D$ let $D^{[n]}=n^{-1/2}\sum_j D_j$. Decompose a slot into vacuum and orthogonal complement. The creation block sends a vector with $l$ occupied slots to one with $l+1$ slots. For a fixed output subset there are $l+1$ possible new positions. Cauchy–Schwarz there and summation over subsets give a norm bound $\sqrt{(l+1)(n-l)/n}\,\|D\Omega\|$. Use the adjoint for the annihilation block and sum the preserving blocks on each input subset. Thus
$$
 \|D^{[n]}Q_m\|
 \le\sqrt{m+1}\|D\Omega\|+\sqrt m\|D^*\Omega\|
                         +m\|D\|/\sqrt n .                     \tag{35}
$$
In particular the average of any fixed bounded operator differs from its vacuum mean by $o(1)$ on $Q_{m_n}$ for $m_n=o(n)$, directly by (35) divided by $\sqrt n$.

Set $Z_y=\alpha_y Z$. The one-copy logarithm near the identity of the group commutator in the order $W^*V^*WV$ is $-[Z,Z_{te_0}]/n+O_Z(n^{-3/2})$. Summing and using (35) shows that its exponential tends to $-1$ on the indicated inputs, since $\omega([Z,Z_{te_0}])=i\pi$. Here the logarithms are skew-adjoint, and for a scalar $i\theta$ one can estimate the difference of their exponential from $e^{i\theta}$ on a vector by the norm of their difference from $i\theta$ on that vector. Left multiplication by $VW$ gives (33). For $W_n(y')^*W_n(y)$ the sum of logarithms is
$$
   i(Z_y-Z_{y'})^{[n]}+\frac{1}{2n}\sum_j[Z_{y'},Z_y]_j
                          +O_Z(n^{-1/2}).
$$
Use (32) on the vacuum norm squared of $Z_y-Z_{y'}$ and on the vacuum mean of the bracket. The power series errors are uniform in all placements since $\|Z_y\|=\|Z\|$. This proves (34), also for the adjoints.

There is a quantitative consequence involving **both** geometric conditions. For $d<R/32$ let $\mathcal N_+$ be the join in (CO) at parameter $R/2$, and let $\mathcal N_-$ be the time-reversed join. Use the corresponding product algebras for $n$ copies. For $X$ in their respective unit balls and $h=4d$ one has
$$
   [W_n(\pm he_0),X]=0,\qquad
 \limsup_n\sup_X\|Q_m[W,X]Q_m\|
       \le C\big(\sqrt{(m+1)\delta/M}+\delta/M\big).             \tag{36}
$$
In fact the shifted inner cone contains the first member of the join and the shifted outer cone is inside the cone defining the second commutant. Thus the first identity includes arbitrary joint observations of these two members, and (34) on the two ends gives the second. Translation by $te_0$ gives the same result for $V$ and the shifted joins. One may sum finitely many jointly controlled actions by using the matrix versions. No commutation with an excitation projection is asserted for $X$.

The use of $Q_m$ on both sides is material. For example if $X_1,\ldots,X_l$ are contractions in any order from the two joins, the matrix element of $[W,X_1\cdots X_l]$ between unit vectors in $Q_m$ is bounded by $l$ times the error in (36) at a larger cutoff $k$, plus
$$
  2\sum_{j=1}^l
   \Big(\|(1-Q_k)X_{j-1}^*\cdots X_1^*\xi\|
                    +\|(1-Q_k)X_{j+1}\cdots X_l\eta\|\Big).
$$
This follows by the product rule and insertion of $Q_k$ on the two sides of each bracket. The proof permits intermediate rectangular matrices. Generation (19) bounds neither the accumulated error nor these tails. The exact phase calculation does not assume those bounds.

## Displacements on heated joint observations of all copies

There is a way to remove $Q_m$ in (33)–(36) on an entire class of states. Use the [single-copy estimate (1) of the selected interval calculation](../10-Time-faces/YM4_Selected_Intervals.md#short-wilson-intervals-on-the-full-double-cone-algebra), with its stated Wilson finite-section inputs. Only compactness of the vacuum column map **in nuclear norm on one copy**, in the sense of approximation by finite sums of normal functionals times vectors, will be used. Write $H_n=\sum_j H_j$ and $T_r^{(n)}=e^{-rH_n}$.

For any fixed bounded cone $G$, allow contractions $C$ in $M(G)^{\overline\otimes n}$ and also rectangular columns of such operations. They can couple all the copies with no bound on the matrix sizes. Put $\psi=T_r^{(n)}C\Omega_n$, $r>0$. At fixed $A,d,s$ and for the choices in (31)–(34),
$$
 \begin{split}
 \lim_{n\to\infty}\sup_C \|(WV+VW)\psi\|&=0,\\
 \limsup_{n\to\infty}\sup_{\substack{C\\ |y-y'|_*\le bd}}
       \|(W_n(y)-W_n(y'))\psi\|
       &\le C_b\big((1+\sqrt{d/r})\sqrt{\delta/M}+\delta/M\big).
 \end{split}                                                     \tag{37}
$$
The adjoint displacements obey the same bound. The constants on the right are independent of $G$ and of the one-copy thermal cost. In particular $r$ can be a fixed positive multiple of $d$ before taking the product limit.

### The number of excited copies

Let $\lambda>0$ and write $E_\lambda=1_{(0,\lambda]}(H)$. The map $X\mapsto E_\lambda X\Omega$ has a decomposition into normal functionals times Hilbert vectors of total cost $\nu_G(\lambda)\to0$ as $\lambda\downarrow0$. Indeed start from one fixed positive heat on a single copy. The finite-section approximations give a summable series of finite-rank normal maps in nuclear norm. For normality one can project the range of the actual heated column map orthogonally onto the approximating spaces, expanding in a finite orthonormal basis there. Sum the successive differences, whose rank times error is summable by (1) of the cited calculation. Apply the bounded operator $E_\lambda e^H$ to the series at heat one, using strong convergence to zero and dominated convergence of the costs.

Slice all copies except $j$ on the vacuum input. The resulting column of operators $X_i\in M(G)$ satisfies $\sum_i X_i^*X_i\le1$. This follows by expanding the other outputs including the matrix index in an orthonormal basis. For each functional $\ell$,
$\sum_i|\ell(X_i)|^2\le\|\ell\|^2$, since every scalar unit combination is a contraction. Consequently
$$
 \|E_\lambda^{(j)} C\Omega_n\|
       =\left(\sum_i\|E_\lambda X_i\Omega\|^2\right)^{1/2}
       \le \nu_G(\lambda).
$$
Unique vacuum and commutation of the spectral projections with the heat now give
$$
   \frac1n\langle\psi,L_n\psi\rangle
       \le \nu_G(\lambda)^2+\frac{1}{2\mathrm e\, n r\lambda}.    \tag{38}
$$
Here the second term uses the total energy to count copies above $\lambda$. First take $n\to\infty$, then $\lambda\downarrow0$. Uniformly in the permitted inputs there exist $m_n=o(n)$ with $\|(1-Q_{m_n})\psi\|\to0$, by Markov's inequality. This already gives the first part of (37).

### Retaining the energy in the displacement estimate

The factor $\sqrt m$ in (34) cannot be used with (38). Set $D=Z_y-Z_{y'}$, $w=D\Omega$. The spectral bound for the displacement gives
$$
 \|w\|\le C_b\sqrt{\delta/M},\qquad
 \|H^{-1/2}w\|\le C_b\sqrt{d\delta/M}.                            \tag{39}
$$
The second estimate follows from $\min(4,b^2d^2E^2)/E\le C_b d(1-e^{-dE})$. Denote by $J$ the creation part of $D^{[n]}$. For any vector $\zeta$ of finite energy, including arbitrary auxiliary multiplicity,
$$
       \|J^*\zeta\|\le \|H^{-1/2}w\|\,\|H_n^{1/2}\zeta\|,\qquad
       \|J\zeta\|^2\le\|J^*\zeta\|^2+\|w\|^2\|\zeta\|^2 .          \tag{40}
$$
For the first use Cauchy–Schwarz in the sum of the $n$ annihilations, then the single-slot form inequality $|w\rangle\langle w|\le\|H^{-1/2}w\|^2 H$. For the second expand $[J^*,J]$, where different slots commute.

For the part preserving the occupied subset, let $p_j$ be the nonvacuum projection at slot $j$ and $D_0=n^{-1/2}\sum_j p_j D_j p_j$. On the joint cutoff $Q_m 1_{[0,E]}(H_n)$ we have
$$
          \|D_0 Q_m 1_{[0,E]}(H_n)\|
              \le C_b\|Z\|(1+\sqrt{dE})\sqrt{m/n}.               \tag{41}
$$
Indeed the outputs with individual energy at slot $j$ greater than $E$ are orthogonal for distinct $j$ since all other slots retain energies at most $E$. Their squared norm costs $4\|Z\|^2 m/n$. The remaining output has total energy at most $2E$ and at most $m$ occupied slots. For that output projection, pair against a unit vector with those two cutoffs. After conjugating by the common translation, expand the difference on the individual slot with $U_j(y-y')-1$ on the left or its adjoint on the right. For either vector $\chi$ the sum $\sum_j\|(U_j(y-y')-1)\chi\|^2$ is at most $C_b d\langle\chi,H_n\chi\rangle$ by the cone. On the other side use $\sum_j\|p_j\chi\|^2\le m$. Cauchy–Schwarz gives (41).

Apply the logarithm argument for (34) on $\zeta=Q_{m_n}1_{[0,E]}(H_n)\psi$. Its half-energy norm is at most $(2\mathrm e r)^{-1/2}$. Thus (39)–(40) give the first term of the second bound in (37). Equation (41) tends to zero at fixed $E$ by (38), and (35) divided by $\sqrt n$ removes the centred bracket. The scalar bracket costs $C_b\delta/M$. Removing the input cutoffs on the difference of unitaries costs at most $2\|(1-Q_{m_n})\psi\|+2e^{-rE}$. Send $E\to\infty$ last. There is no uniformity assumption on $\|Z\|$ as $d$ changes.

### Arbitrarily many intermediate operations

In (37) one can also use
$$
        \psi=T_r^{(n)} C_0 T_{r_1}^{(n)} C_1\cdots
                   T_{r_l}^{(n)} C_l\Omega_n,\qquad
        \sum_{i=1}^l r_i\le R_0,\quad r_i\ge0                    \tag{42}
$$
for any fixed $R_0$, without any restriction on $l$. The matrices $C_i$ are contractions over the same bounded enclosure with compatible sizes. Use the Poisson formula on each internal gap. It expresses the vector before the last outside heat as an integral of a product of jointly translated contractions. The translation times are partial sums of independent symmetric Cauchy increments of scales $r_i$, interpreted as zero when $r_i=0$. The probability that a partial sum exceeds $K$ in modulus is at most twice the probability for the final sum, by stopping at the first exit and using symmetry of the remaining sum. The latter probability is at most $2R_0/(\pi K)$ by the characteristic functions of the increments. On the retained event all entries belong to a common bounded cone enlarged by $K$. Its integrated column is a contraction there. Use (37) on this fixed cone, then let $K\to\infty$. No iteration of the thermal cost is involved.

For example in (36) take arbitrary vectors of the form (42) on the two ends of the bracket, with heat lengths $r_-,r_+$. Even when $X$ is an arbitrary joint operation of the indicated join on all copies and on the matrix indices, the upper limit of the absolute matrix element is bounded by
$$
 C\left((1+\sqrt{d/r_-}+\sqrt{d/r_+})\sqrt{\delta/M}
                                     +\delta/M\right) .          \tag{43}
$$
Move the commuting copy $W_n(\pm4de_0)$ through $X$ and use (37) separately on the two ends. Products in (42) with zero internal gaps are allowed. The outside heats in (43) are at the two sides of the bracket. They cannot be moved past arbitrary nonsmooth entries by contractivity.

## Moving the insertion through a sequence of arbitrary contractions

The short gaps in (42) can also be used to move the insertion itself. In the next estimate the number of gaps may diverge. The only cost for a stationary insertion depends on the **sum** of their lengths. We continue to use the one-copy input from (37).

First take any fixed bounded Hermitian $Z$ with bounded derivatives under four-translations, in the sense of norm-smooth translation averages. Set
$$
  \gamma=\|H^{1/2}Z\Omega\|^2,\qquad
  B_n(y)=\exp(i(\alpha_y Z)^{[n]}) .
$$
With the notation of (42) write
$$
 P=C_0 T_{r_1}^{(n)} C_1\cdots T_{r_l}^{(n)} C_l,\qquad
 t_0=0,\quad t_j=\sum_{i=1}^j r_i,\quad t_l=L .
$$
Suppose for an absolutely continuous path $y$ in spacetime that
$$
            [C_j,B_n(y(t_j))]=0\quad (0\le j\le l) .
$$
This means intertwining on the two matrix dimensions of $C_j$. Use the speed $v=|\dot y|_*$ in the sum of temporal and spatial lengths. For unit-ball local columns $\xi,\eta$ applied to the product vacuum, one has
$$
 \limsup_n\left|\langle\eta,(B_n(y(0))P-PB_n(y(L)))\xi\rangle\right|
   \le C\sqrt\gamma\big(\sqrt L+\|v\|_2\big)(1+\sqrt{\gamma L}). \tag{44}
$$
The end columns can already include sequences as in (42), with their outside heat allowed to be zero. The enclosure of all controls and an upper bound on all total lengths are fixed before the copy limit. When taking a supremum one can use a common upper bound on the speed, depending on the original observations but independent of $n$. The estimate then uses the displayed second norm. One may always take piecewise linear motion at constant speed on each gap, provided the choices at its ends have the requisite commutations. With a constant path every zero gap is allowed. For a varying path the two locations at a zero gap must agree.

### The collective commutator as a form

Write $E(\xi)=\|H_n^{1/2}\xi\|^2$ and $p(\xi)=\langle\xi,L_n\xi\rangle/n$. The estimates in this proof are for vector norms at most one. For a translation generator $G$ in a direction of length at most one and its sum $G_n$, one has
$$
 \begin{split}
 |\langle\eta,(B_n^*G_nB_n-G_n)\xi\rangle|
 \le{}& \sqrt\gamma\big(\sqrt{E(\eta)}+\sqrt{E(\xi)}\big)+\gamma\\
 &+C_Z\left[(1+\sqrt{E(\eta)})\sqrt{p(\xi)}
       +(1+\sqrt{E(\xi)})\sqrt{p(\eta)}
       +\frac{1+\sqrt{E(\eta)E(\xi)}}{\sqrt n}\right].           \tag{45}
 \end{split}
$$
The same estimate holds for the inverse and at any common displacement. To see it, use the bounded first commutator and expand the individual conjugation by integrating its derivative. The sum of the first terms is $(i[G,Z])^{[n]}$. The second term is the mean of $[Z,[G,Z]]/2$ and the remaining norm costs $C_Z/\sqrt n$. The vacuum scalar of the mean is bounded by $\gamma$, since $|G|\le H$. For any centred bounded mean the matrix element is bounded by its single-copy norm times $\sqrt{p(\xi)}+\sqrt{p(\eta)}$, by inserting the nonvacuum projection on at least one side in every slot and using Cauchy–Schwarz.

For the first term the creation and annihilation blocks obey (40) in form pairings with $\|H^{-1/2}G Z\Omega\|\le\sqrt\gamma$. For the preserving blocks use
$$
              \|H^{1/2}Z\chi\|\le
                    \|Z\|\|H^{1/2}\chi\|+C_Z\|\chi\| .
$$
Indeed in the heat integral for the square-root commutator the integrand before the weight $t^{-3/2}$ has norm bounded by $\min(2\|Z\|, t\|[H,Z]\|)$. Insert the nonvacuum projection on both sides of each preserving block. In the form commutator place one half power on each side using $|G|\le H$. The displayed bound and Cauchy–Schwarz over slots give the last three terms of (45). The argument also proves the form identities by spectral approximation. It entails the coarse bound $E(B_n^*\eta)\le C_Z(1+E(\eta))$ uniformly in $n$. Furthermore $\sqrt{p(B_n^*\eta)}\le\sqrt{p(\eta)}+2\|Z\|/\sqrt n$, by commuting each nonvacuum projection past the one-copy exponential.

### Summation at the actual lengths

At a point $u$ in a heat gap denote the left adjoint column through $u$ by $\eta(u)$ and the right column through $u$ by $\xi(u)$, splitting that heat at $u$. Both norms are at most one. The spectral identity on each gap and contractivity of every intermediate matrix give
$$
      \int_0^L E(\xi(u))\,du\le\tfrac12,\qquad
      \int_0^L E(\eta(u))\,du\le\tfrac12 .                        \tag{46}
$$
Indeed each integral is half the sum of the decreases of squared norm in the heat intervals, which telescopes after including the nonnegative decreases at the matrices. There is no division by a short length.

Both integrals of $p$ tend to zero uniformly. Use the argument for (38) and (42) without the final fixed heat. In every slot, the low nonvacuum output norm on any partial product is at most $\nu_{G_K}(\lambda)+C R_0/K$, with one bounded enlargement $G_K$ and $R_0$ now bounding all the lengths including the preparations. For individual energies above $\lambda$ the fraction is bounded by $E/(n\lambda)$ at the given point. Integrate by (46), then take $n$ large, $\lambda$ small and $K$ large, keeping $K$ fixed when sending $\lambda$ to zero. Consequently all $C_Z$ terms in (45) have integral tending to zero, also with $\eta(u)$ replaced by $B_n(y(u))^*\eta(u)$, by the coarse bound and the estimate on $p$. This remains true with the weight $1+v$ for the stated uniform class.

For the sharper estimate apply (45) with $G=H$ to the inverse on the diagonal of $\eta(u)$. The leading terms give
$$
  \int_0^L E(B_n(y(u))^*\eta(u))\,du
       \le \big(1/\sqrt2+\sqrt{\gamma L}\big)^2+o(1).             \tag{47}
$$
Now insert $B_n(y(u))$ at $u$ and differentiate the scalar on the open heat intervals. The time derivatives of the two halves of the heat give $[B_n,H_n]$, and the motion contributes $i[G_n,B_n]$ with direction $\dot y$. The insertions agree across each intervening matrix by their exact commutations. For either bracket use (45) with $B_n^*\eta(u)$ on the left and $\xi(u)$ on the right. Integrate using Cauchy–Schwarz, (46) and (47). This proves (44), including the case of gaps converging to zero. For each finite $n$ the commutators are bounded, so endpoints of the differentiation use just strong continuity. One can also integrate first over closed subintervals and then remove the endpoint cutoffs.

### Size at the original thickness

In (31)–(34) smooth $Z$ by a real smooth probability density in four variables supported in $|y|_*<d/8$, using one fixed rescaled density. Call the result $Z_d$. By the spectrum bound and Fourier decay,
$$
                \|H^{1/2}Z_d\Omega\|^2\le C\,\delta/(d M).
$$
Indeed $dE$ times the squared multiplier is bounded by $C(1-e^{-dE})$. For both translates in (33) the change of the scalar commutator is $O(\delta/M)$ by (32), averaging over the two displacements. Thus the smoothed product unitaries still anticommute up to an error tending to zero on the vacuum along a divergent ratio, after the copy limit. The signed phase error is controlled without an upper bound on the total variance divided by $M$.

In particular (44) gives error $C(\sqrt{\delta/M}+\delta/M)$ on paths of length in Euclidean time at most $C_1 d$ and squared speed integral at most $C_1 d$. At a stationary insertion this includes arbitrary strings of joint controls from the deeper interior and boundedly enclosed parts of the exterior with the time and space margins for the smoothing. A path moving from $-4de_0$ to $4de_0$ in a heat gap of length $d$ interchanges the two commuting joins of (36), using the same shifted containments with the $d/8$ margin. All of the intervening controls on either side of this gap are allowed if they meet the indicated commutations and enclosure. No outer heat on either end of the full product is required in (44).

## Removing the finite-section assumption from (37), (43) and (44)

There is a direct proof of all three estimates at bounded placements using only locality, the forward spectrum and the product of the selected vacua. This version supersedes the additional one-copy hypothesis for these estimates. It need not establish the separate occupation estimate (38).

Call a family of vectors $\xi_n$ locally prepared here if for each tolerance it can be uniformly approximated by $C_n\Omega_n$, with $C_n$ a rectangular column over the $n$ copies of one bounded cone and with a common bound on its matrix norm. The bound and cone can depend on the tolerance. Include auxiliary Hilbert multiplicities. In the proof we allow additional parameters, always with uniform approximation. This class contains (42), by the Poisson and partial-sum argument there. It is stable under bounded local matrices, under linear combinations with fixed coefficient bounds, and under fixed smooth spectral cutoffs of $H_n$ with compact support, by their integrable Fourier kernels and time-translation covariance. These assertions also hold in intervals of integration of uniformly bounded length.

### A local average on states of controlled energy

Write $\overline D_n=n^{-1}\sum_i D_i$ for a bounded one-copy operation $D$ placed identically in each slot. For locally prepared bounded vectors with bounded energy,
$$
                 \|(\overline D_n-\omega(D))\xi_n\|\to0          \tag{48}
$$
uniformly for $D$ in the unit ball of any fixed bounded cone. In fact this holds in squared norm integral for families with $\int E(\xi_n(u))du$ bounded. One can take $D$ from a uniformly norm-approximable family of such local operations with bounds depending on the tolerance.

Centre $D$ and translate it by a fixed spatial vector $x$ far enough that $D(x)$ commutes with every entry of the chosen approximating column. On $C_n\Omega_n$ the norm of $\overline{D(x)}_n$ acting on this vector is at most $\|C_n\|\|D\Omega\|/\sqrt n$ by the product state. Passing back to the original vectors costs at most $\|D\|$ times the tolerance. For the difference **of squared norms**, in a term $D_i^*D_j$ translate just the indicated one or two slots. On the vectors this translation differs from the identity in norm by at most
$$
       \big(2|x|\,\langle\xi_n,(H_i+H_j)\xi_n\rangle\big)^{1/2}
$$
by the forward spectrum, counting a repeated index once if desired. Change both ends of the pairing and average over $i,j$. The error is at most $C\|D\|^2\|\xi_n\|\sqrt{|x| E(\xi_n)/n}$. With integrated energy use Cauchy–Schwarz in the parameter as well. First take $n\to\infty$ at the chosen $x$ and then remove the tolerance. This proves (48).

### A quadratic estimate from positivity alone

Let $G\ge0$ be a translation generator with $G\le 2H$, and $B=B^*$ bounded with two bounded translation derivatives in this direction. It suffices that $B$ and its first derivative are norm limits of uniformly local approximations in the sense above. Write $G_n=\sum_i G_i$, $D=i[G,B]$ and $\gamma_G=\langle B\Omega,G B\Omega\rangle$. For every real bounded $q$,
$$
 0\le\langle e^{iq B^{[n]}}\xi,G_n e^{iq B^{[n]}}\xi\rangle
   =\langle\xi,G_n\xi\rangle+q\langle\xi,D^{[n]}\xi\rangle+
      q^2\langle\xi,\overline K_n\xi\rangle+O_B(|q|^3 n^{-1/2})\|\xi\|^2,
 \quad K=[B,[G,B]]/2 .                                         \tag{49}
$$
The sum of the conjugations on separate slots gives this formula, with $\omega(K)=\gamma_G$. First, using just $\|\overline K_n\|\le\|K\|$ at $q=\pm1$ gives a coarse energy bound for the conjugated vectors by $2\langle\xi,G_n\xi\rangle+C_B\|\xi\|^2$. Next for the locally prepared inputs of (48) use (49) as a quadratic inequality with an arbitrary fixed parameter. The discriminant gives
$$
 |\langle\xi,D^{[n]}\xi\rangle|
       \le 2\sqrt{\gamma_G}\|\xi\|\langle\xi,G_n\xi\rangle^{1/2}
                +o(1).                                         \tag{50}
$$
The assertion about the upper error follows, for example, by taking subsequential limits of the three bounded coefficients and using all rational $q$. For different inputs use complex polarisation, rescaling by their norms when those norms are bounded below. In particular on total energies at most $E$ the mixed bound is $C\sqrt{\gamma_G E}\|\xi\|\|\eta\|+o(1)$. If a norm can vanish, the same upper limit follows by first rescaling by the norms enlarged by a fixed positive number, then decreasing that number to zero. The inputs must be locally prepared on both sides. A general spatial generator in a unit direction is the half difference of the two positive generators $H\pm P_e$.

For integrated energy the following version is useful. Let $w(u)\ge0$ be uniformly bounded, let the inputs have norms at most one, and use $\gamma_G\le2\gamma$. Then
$$
 \int w\,|\langle\eta,D^{[n]}\xi\rangle|
       \le C\sqrt\gamma\|w\|_2
           \left(\int E(\xi)+E(\eta)\right)^{1/2}+o(1).           \tag{51}
$$
Use (49) with $q=\pm t w(u)$, choosing the sign for the diagonal pairing, and integrate before optimising the fixed $t>0$. The term involving the centred mean tends to zero by (48). Apply this to the four polarisation vectors. This proof allows the direction and displacement to depend measurably on $u$ with fixed uniform bounds.

For (44) the two partial columns are locally prepared and satisfy (46). The coarse bound in (49) with $G=H$ gives bounded integrated energy for $B_n^*\eta$. Its preparation is still local by the bounded displacement and the product of local unitaries. The sharper bound (47) follows by applying the integrated diagonal discrimination in (49) to $\eta$ and the inverse, with weight one. Inserting $B_n$ and differentiating as before, use (51) with $w=1+v$ and with $B_n^*\eta,\xi$ on the two sides. Apply (48) to the second commutator in the conjugation expansion. This gives (44). In particular this proof of (44) involves no one-copy nuclearity assumption or uniform approximation by finite-energy sectors of the intermediate operations.

### The unsmoothed displacement

Here is a separate verification of (37) when the original $Z$ has no bounded derivative. We give details since an energy inequality on a vector need not control the energy after applying a sharp bounded operator to it.

Put $D=Z_y-Z_{y'}$, $|y-y'|_*\le bd$. Use first $y'=0$ by translating the input and the enclosure, or keep both displacements in a fixed bounded set. Uniformity under arbitrary translations at the end is discussed below. For each fixed $E>0$ and locally prepared vectors $\zeta,\xi$ of bounded norm with $\xi$ in total energies through $E$, we claim
$$
 |\langle\zeta,D^{[n]}\xi\rangle|
  \le C_b(1+\sqrt{dE})\sqrt{\delta/M}\,\|\zeta\|\|\xi\|+o(1).     \tag{52}
$$
Only the input has a prescribed energy bound. Let $\chi$ be real even, smooth, equal to one on $[-2,2]$ and zero outside $[-4,4]$. In the next formulas a multiplier on an operator denotes the real-time translation average with this Fourier transform, with the convention in (20). Put $\lambda=\min(E,1/d)$ and decompose
$$
 D = (1-\chi(\cdot/E))D
      + (\chi(\cdot/E)-\chi(\cdot/\lambda))D
      + \chi(\cdot/\lambda)D .
$$
The first term $F$ satisfies $1_{[0,E]}(H)F1_{[0,E]}(H)=0$ by the spectral formula. Consequently $F_i\xi$ are pairwise orthogonal. In slot $i$ the output is above $E$ and in every unchanged slot the output remains at most $E$. Thus
$$
   \|F^{[n]}\xi\|^2=\langle\xi,\overline{F^*F}_n\xi\rangle
                  =\|F\Omega\|^2\|\xi\|^2+o(1).
$$
Use (48) and $\|F\Omega\|\le C_b\sqrt{\delta/M}$ by (39).

The middle term is $i[H,B]$ with real smearing of $D$ by the multiplier $(\chi(\nu/E)-\chi(\nu/\lambda))/(i\nu)$, zero near zero. This is a smooth compact spectral function. Its energy $\|H^{1/2}B\Omega\|^2$ is at most $C_b d\delta/M$ by (39). The last term is a displacement difference of the smoothed $Z$ with multiplier $\chi(\nu/\lambda)$. Integrate its translation derivative on the straight segment. One may first smooth in all four variables to justify the spatial derivatives. To do so without a growing error from $n$ use the joint translation multiplier described just below. The smoothed vacuum energy is at most $C\delta/(dM)$ by $d\lambda\le1$, and the path length is at most $bd$. In these two terms the total output energy is at most $5E$, because only one slot changes and the temporal transfer is at most $4E$. Insert on $\zeta$ a smooth spectral cutoff equal to one up to $5E$, supported on positive energies up to $6E$ when restricted to the spectrum, of supremum norm one. Apply the mixed form of (50). This gives the asserted $C_b\sqrt{dE\delta/M}$ coefficient.

More precisely for the last term use in addition to $\chi(\nu/\lambda)$ a smooth real even spatial momentum cutoff equal to one on the ball of radius $6E$ and zero outside the ball of radius $7E$. This makes no change in its action on the input. Indeed the spectral variables on the two ends of the affected slot have energies at most $E,5E$ respectively. The extra factor is identically one on every possible momentum difference by the forward cone. This transfer statement follows by pairing the translation averages against joint spectral projections in small boxes, and summing first on fixed compact spectral ranges. The smoothed generator and its derivatives are norm limits of local integrals by the integrable tails. Thus (50) applies with no limiting transfer error. This completes (52).

The direct argument uses bounded placements throughout, in particular $y'=0$ or $te_0$ in (31). The earlier occupation proof, under its stated additional inputs, gives the unrestricted supremum in (37).

For $\psi=T_r^{(n)} C\Omega_n$ or (42), decompose the heat by a smooth dyadic energy partition into locally prepared vectors $\xi_j$ supported up to $C2^j/r$ with norms at most $C e^{-c2^j}$ for $j\ge1$ and bounded at $j=0$. On a finite partial sum $\psi_J$ put $\eta=(e^{iD^{[n]}}-1)\psi_J$. In the Duhamel integral for $\|\eta\|^2$ use $\zeta=e^{-iuD^{[n]}}\eta$, $0\le u\le1$, and apply (52) on each $\xi_j$. These are uniformly locally prepared vectors since $D$ itself is bounded and local. The left vector has norm $\|\eta\|$. Taking upper limits first on the finite sum, dividing if the limiting norm is nonzero, and then restoring the exponentially small tail by unitarity gives
$$
 \limsup_n\|(e^{i D^{[n]}}-1)\psi\|
        \le C_b (1+\sqrt{d/r})\sqrt{\delta/M} .
$$
Finally $W_n(y')^* W_n(y)$ differs from $e^{iD^{[n]}}$ times the exponential of the mean bracket in the proof of (34) by $O_Z(n^{-1/2})$ in norm, by the separate slot expansions. Use (48) on the input to replace that mean by its scalar, which costs $O_b(\delta/M)$ in the bound on the displacement. The same mean argument without the first-order term proves the statement about the group commutator. This proves (37) for bounded placements and hence (43), independently of the finite sections.

## Two readings of the same Wilson history

There is a comparison for arbitrary bounded history tables in which the loss is a probability in the actual process, with no time-mesh entropy or number of outcomes in the constants. It is useful to distinguish the real and imaginary row components before using the comparison.

Use the [stationary selected Wilson row](../10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup) and denote by $a$ the centred row column of a Hermitian $A$. Write $a_u$ for the value on the row at Euclidean time $u$. Use genuine sharp physical multipliers and their partitions as in [the multiplication result](YM4_Sharp_Multiplication.md#reduction-to-the-physical-sector). The hypotheses on an individual multiplier are retained. The calculation applies to any family with this same multiplication and stationary transfer property. Assume that every projection of the measurements commutes with the real translates of $A$ through $|v|<g$. For a relative $A$ one can use the inner algebra and the outer commutant, allowing the extra clearance $g$ on each side.

Take measurements at finitely many times from $0$ through $h$, including the trivial measurement at either end when needed. Use their **whole** record $I$. Continue the same stationary path to $2h$ with the same schedule reflected back from $2h$ and write $I'$ in the order corresponding to $I$. Conditional on the full row at $h$, the two records are independent with identical laws. This follows from the Markov property and reversibility, including the shared label at $h$. Define
$$
    D_h= \|a\|^2-\langle a,T_h a\rangle,\qquad
    G_h=\|(1-T_h)a\|,\qquad
    \varepsilon=\Pr(I\ne I').
$$
For $0<h\le c g$ one has
$$
 \begin{split}
 \big\|\mathbb E[\overline{a_0}-a_h\mid I]\big\|_1
     \le {}& C(h/g)\sqrt{q_g(a)} +G_h
             +2\sqrt{\varepsilon}\,\mathcal U_a(\varepsilon),\\
 \mathcal U_a(p)^2
     ={}&\sup_{0\le b\le1,\ \mathbb E b\le p}\mathbb E[b|a_0|^2],
 \qquad q_g(a)=\langle a,gH(1+g^2H^2)^{-1}a\rangle.              \tag{53}
 \end{split}
$$
The first two terms are at most $C\sqrt{D_h}$ since $q_g\le C(g/h)D_h$ and $G_h^2\le D_h$. For the time-even part, the whole left side in second norm is at most $\sqrt{2D_h}$ directly, independently of the information conditioned on. For a time-odd column $\overline a=-a$, the left side of (53) concerns a **sum**. A single measurement of commuting multipliers has zero pairing with this imaginary component by the real vacuum commutation identity. One cannot simply infer this for a history.

Here is the bound before discarding any information in the two records. Put
$$
   L_i=P_{m,i_m}T_{u_m} P_{m-1,i_{m-1}}\cdots
                        T_{u_1}P_{0,i_0},\qquad u_j=t_j-t_{j-1}.
$$
For the scalar matrix with entries
$$
   D_{ij}=\mathbb E[(\overline{a_0}-a_{2h})
                                 1_{\{I=i,I'=j\}}],
$$
one has the trace-norm estimate
$$
                           \|D\|_1\le C(h/g)\sqrt{q_g(a)} .        \tag{54}
$$
In fact $\sum_i L_i^*L_i\le1$ by successive summation over the last label using $T_u^2\le1$. The entire column $L$ is one chronological product of rectangular contractions, storing a new label in an orthogonal summand at each measurement. For any matrix contraction $F$ the word $L^* F L$ has duration $2h$. With the heats replaced by real translations in this same order the left and right matrices still have norm at most one. Use the [continuation and reversal (9)–(10)](../08-Currents-and-forces/YM4_Local_Current.md#analyticity-across-a-whole-euclidean-word) with the single-frequency bound there and integrate the first derivative over $2h$. This gives
$$
                    |\omega([A,L^*FL])|\le C(h/g)\sqrt{q_g(a)} .
$$
The two endpoint identities on the stationary law identify the left side with $|\sum_{i,j}F_{ij}D_{ij}|$ up to the order chosen for the indices. The product at the shared time is just the product of two indicators. Trace duality proves (54). All finite partitions use the selected limits first.

Use the diagonal matrix $F_{ii}=f(i)$, $|f|\le1$. In the omitted part $I\ne I'$ apply Cauchy–Schwarz on the event and then condition it separately on each endpoint. This costs $2\sqrt\varepsilon\,\mathcal U_a(\varepsilon)$ by stationarity. In the resulting **unrestricted** pairing with $f(I)$, changing $a_{2h}$ to $a_h$ costs at most $G_h$ by conditioning on the past through $h$. Taking the supremum proves (53). In particular the estimate is uniform for readings whose entire records have small conditional disagreement, however fine their time meshes. The disagreement itself is $1-\mathbb E\sum_i\Pr(I=i\mid X_h)^2$ with $X_h$ the full row.

There is a version that need not keep the individual labels. Assign a unit vector $e(i)$ to each record by starting with one fixed unit vector and successively applying isometries chosen by the current label, with a fixed sequence of finite memory spaces. For any contraction $F$ on the last space the same proof gives
$$
  \left|\mathbb E[(\overline{a_0}-a_{2h})
                   \langle e(I),F e(I')\rangle]\right|
                                      \le C(h/g)\sqrt{q_g(a)} .    \tag{55}
$$
Indeed at stage $k$ take the sum of the projection onto label $j$ tensored with the isometry assigned to $j$. This is an isometry by orthogonality of the projections. Expand the resulting product and its adjoint. Thus (53) applies to any statistic recorded in orthogonal final states, with the probability of disagreement of the **statistic**. For instance products of permutations of a register depending successively on the labels may be used. For the full fine record the probability in (53) can be large. The trace norm in (54) alone does not control summing all entries against a prescribed bounded function of just $i$.

### Removing disagreement for some statistics on arbitrarily fine meshes

There is a separate calculation using the unsquared amplitude. In particular it applies to **all nonnegative quadratic forms** of the single-time readings, including off-diagonal coefficients in time, with no bound on the coefficients. One need not guess any part of the record from the middle row.

Let $t_0=0\le t_1\le\cdots\le t_m=h$, $u_j=t_j-t_{j-1}$. Use genuine bounded sharp measurements as in (53), with all the real-time translates through $|t|<g$ in a fixed algebra $N$. Write $F(I)$ as a product of rectangular matrices of functions of the successive labels, starting and ending with dimension one. Assume each matrix is a contraction pointwise. Allow convex combinations and bounded pointwise limits on the actual law, with a uniform contraction bound. In this paragraph put $W_F$ for the forward Euclidean word, beginning with the earliest label on the left. Then there is a contraction $D\in N$ such that for **all** physical $v$,
$$
   \|W_Fv-Dv\|\le
       \sqrt{2\langle v,(1-T_h)v\rangle}+C(h/g)\|v\|.           \tag{56}
$$
In particular the first term vanishes on the vacuum. If $h/g$ is small enough, the [analyticity argument (9)–(10)](../08-Currents-and-forces/YM4_Local_Current.md#analyticity-across-a-whole-euclidean-word) gives
$$
       |\mathbb E[(\overline{a_0}-a_h)F(I)]|
                       \le C(h/g)\sqrt{q_g(a)} .                 \tag{57}
$$
There is no condition on the number or entropy of the intervals in either estimate.

For (56), replace each heat by a real unitary averaged against the Cauchy probability of the same scale, using a point mass at scale zero. Write $s_j$ for the partial sums of the random shifts. The product of the translated matrices is a contraction $D(s)$ and the final free translation is $U(s_m)$. Use the integral of $D(s)$ on $\max |s_j|<g$ for $D$. The omitted probability is at most $C h/g$ by the first-exit argument of (42). Jensen on $U(s_m)-1$ gives (56). This use of the Cauchy formula is the operator version of [the recorded calculation (8)](../08-Currents-and-forces/YM4_Local_Current.md#recording-all-the-outcomes-of-successive-measurements). For (57) both real-time orders have norm at most one. For the passage to limits use
$$
              jW_F v=\mathbb E[F(I)v_h\mid X_0]                 \tag{58}
$$
in the stationary representation $j$, with $v_h$ the row representative at time $h$. This follows by successive conditioning and the physical multiplication identity. Dominated convergence after truncating $v_h$ gives strong convergence for bounded pointwise limits. Use weak compactness in $N$ for $D$. The original Wilson limits on the given finitely many readings precede every further limit here.

In particular let $L$ take values in any finite-dimensional real Hilbert space and be a sum of arbitrary vector functions of the separate time labels, including a constant if desired. For every $\lambda\ge0$ both conclusions apply with
$$
                  F=\exp(-\lambda\|L\|^2).                       \tag{59}
$$
Indeed in orthonormal coordinates put $L=(L_k)$. The functions
$\prod_k \cos(\sqrt{2\lambda/n}\,L_k)^n$ are averages of products of unit complex numbers, one per observation time after collecting the exponents. They converge pointwise to (59). An arbitrary positive semidefinite matrix on all components of the joint list can be used by taking a square root before forming $L$. For example this permits all sums of squared increments, arbitrary positive weights on them and any rescaling as the mesh or duration shrinks. Single-time functions need only be measurable and finite almost surely, by approximation with simple functions. There is no differentiability assumption on the sharp reading.

For a family of such observations on $[0,h]$ with $h\downarrow0$ and $h/g\to0$, **every weak-star cluster point** $p$ in the row probability space of
$$
                 p_h=\mathbb E[F(I)\mid X_0]
$$
acts by multiplication on the physical space, and its restriction is in $N$. Indeed by (58),
$$
 \|j W_F v-p_h jv\|_2\le\|v_h-v_0\|_2\to0 .
$$
The same is true of $D$ by (56). Take a common weak operator subnet. Since the physical row subspace is weakly closed this gives the multiplication identity on the physical vectors. Apply the same proof with conjugate tables. This is the [prediction argument](../10-Time-faces/YM4_Separated_Rows.md#locality-of-short-time-predictions-and-their-second-moments) without a spacing bound for the stated functions. The same result holds for cluster points of $\overline{p_h}p'_h$ from two families with the stated property. Put the reversed conjugate observation on $[-h,0]$ and the other on $[0,h]$. Their product is still in the class, and conditional independence gives $\overline{p_h}p'_h$ on the central row. In pairing the product with arbitrary continuous row vectors at zero one can move the vectors to the two ends at vanishing cost. Both predictions at fixed $h$ are bounded physical columns by (58). Their product and its product with a physical row vector are in the closed temporally continuous space, using truncation for the latter. Thus pairing against that space suffices, including to identify the multiplication before compression.

In fact the weights themselves have only row variables as weak-star limits on the full path space. They are made of temporally continuous readings, a closed invariant subspace of the probability Hilbert space. They belong eventually to every positive-time window at zero. For a fixed point $s>0$ condition the two windows at distance $s$ apart on the two facing rows, as in [the germ identity (7)](../07-Grids-and-energy/YM4_Separate_Times.md#the-continuous-part-of-a-germ). On shrinking the windows this gives $(Y,V_sY)=(P Y,T_s P Y)$ for the limit $Y$, where $P$ is conditioning on the row and $V$ is path translation. Indeed the two shifted conditional predictions converge in second norm by temporal continuity of $Y$, and the positive heat is continuous away from zero. Now $s\downarrow0$ gives $\|Y\|^2\le\|P Y\|^2$. Thus $Y=P Y=p$.

In particular suppose any of the quadratic statistics $Q_h=\|L_h\|^2$ converge in probability to a possibly extended nonnegative variable $Q$. Then $Q$ is a row variable and every bounded Borel function of $Q$ is a physical multiplier in $N$, by (59) at $\lambda=1$ and spectral calculus for $e^{-Q}$. Joint bounded functions of any countable family obtained in this way are included. An imaginary row component of an insertion in $N'$ has zero pairing with every such real function, by ordinary commutation in the physical sector. This argument does not identify the whole measured germ with those statistics.

### The instantaneous quadratic variation of a measured field

For a real bounded physical row multiplier $v$ with $e(v)=\|H^{1/2}v\|^2<\infty$, whose translates have the clearance above, the following iterated limit exists in probability on the selected law:
$$
       c_v=\lim_{h\downarrow0}\lim_{|\mathcal P|\downarrow0}
             \frac1h\sum_{[u,w]\in\mathcal P}|v_w-v_u|^2,
                   \qquad \mathcal P\text{ a partition of }[0,h].\tag{60}
$$
It is a row variable, $\mathbb E c_v\le 2 e(v)$, and every bounded Borel function of $c_v$ is a physical multiplier in $N$. This also gives all mutual quadratic variation densities by using sums and differences. The assertion is about the density with respect to ordinary time. Equality of the two energies is not needed, and no assertion that an individual unsmeared Wilson contour has finite energy is made.

Here is a proof with the time limits specified. First take a real row function $w$ in the domain of the stationary Markov generator $H_{\rm row}$, with the convention $T_t=\exp(-t H_{\rm row})$. In this step $w$ need not be an admitted measurement. The process
$$
            w_t-w_0+\int_0^t (H_{\rm row}w)_u\,du
$$
is a square-integrable martingale by the Markov property, integrating the derivative of the semigroup between fixed deterministic times. This can first be done on the countable time mesh. Mean-square continuity of both translated rows extends the martingale to all times, including for the completed right-continuous filtration by taking right limits. The integral has an absolutely continuous version by the second moment bound on every compact interval. Use martingale regularisation and the [quadratic variation theorem for a martingale plus a finite variation process, Seppäläinen, §3.4](https://people.math.wisc.edu/~tseppalainen/courses/735/notes2014.pdf#page=109). The unscaled sums on any fixed time interval converge in probability to the mass of a random locally finite positive measure. Its distribution is stationary by the same assertion on finite lists of intervals and stationarity of the original sums. Its expected mass on an interval of length $h$ is at most $2h e(w)$ by Fatou and the spectral estimate on the individual increments. Lebesgue differentiation of this measure holds almost surely at almost every starting time. Stationarity and Fubini make zero such a time with probability one. This proves (60) for $w$. Only scalar process versions were used, without a topological model of the complete row.

For general finite-energy $v$, take $w=T_\epsilon v$ on the row, converging in form norm. For **every** partition and $h$ the second norm of the difference of the square roots of the two displayed sums divided inside by $h$ is bounded by $\sqrt{2e(v-w)}$. This follows from the triangle inequality in the interval index and $1-e^{-rE}\le rE$. It gives the Cauchy criterion in probability first as the mesh decreases for fixed $h$, then as $h\downarrow0$, by Fatou on subsequences. It also gives the claimed expectation bound. Choose a deterministic diagonal of partitions realising the two limits for $v$ and apply (59) to the squared increments **of $v$ itself**. The observation hypothesis was never applied to the regularised $w$. This proves the multiplier statement. All finite sets of times here come after the selected Wilson limits as in (58).

## Bounded products with control of all intermediate energies

Here is a strengthening of (19) in the direction needed after (36). All individual operations can be taken unitary. We allow three auxiliary coordinates, initially and finally in one fixed unit vector. The auxiliary coordinates carry no physical translation. No hypothesis on the length of the product is needed for its intermediate **state** bounds.

Let $D=I(-L,L)$ and $D_\pm$ be its two shortenings by $0<h<L$, as in (20). We may translate all three by the same displacement and use any fixed number of independent copies. Take a Hermitian $A$ in the algebra of $D$. There are finite products $C_m\cdots C_1$, each factor a unitary matrix over just one of the two shortened algebras, with the following property. At each intermediate index there is a parameter
$0=u_0\le u_1\le\cdots\le u_m=1$. On the initial auxiliary vector the action of **every** consecutive segment $C_k\cdots C_{j+1}$ approximates
$$
                         e^{i(u_k-u_j)A}.                       \tag{61}
$$
The convergence is strong with adjoints, uniform over $j,k$ on any fixed finite set of vectors. One can prescribe an arbitrarily small upper bound on the distance of each $C_i$ from the identity.

If $A$ is a smooth translation average from a strictly smaller cone with support leaving a strict margin, this convergence holds in the graph norm of $H$ on any fixed finite family in its domain. In particular it holds in the half-energy norm there. Only bounded generators occur in the approximations. Finite real sums are allowed. The same proof works with finitely many derivatives and their respective graph norms.

To see this, first approximate $A$ strongly with adjoints and uniformly bounded norms by Hermitian noncommutative polynomials in strictly interior elements of the two shortened algebras, using (19), inner generation and Kaplansky density. For the smooth version do this **before** the translation average, shortening all three cones by a further common margin sufficient for the averaging. For instance use the two shortenings of the smaller cone, decreasing $h$ only if necessary to keep overlap and choosing the common inward margin accordingly. More precisely for inward margin $\rho<L-h$ and translations of size less than $\rho$, use $I(-L+\rho,L-\rho)$ with shortenings of the original length $h$. Average the polynomials. Each time derivative converges strongly and is bounded uniformly by the first norm of the respective derivative of the smooth weight times the uniform norm bound. These statements follow by integration, also on compact sets of input vectors. For each polynomial first make its individual factors norm smooth by small translation averages within their spare margins, with the same strong limiting statements for the common average. Then approximate that average in the norm including the required derivatives by a finite Riemann sum. Thus one has smooth polynomials with uniformly bounded whole-polynomial derivatives. Their exponential paths converge strongly on the indicated domain in graph norm, uniformly on compact parameter intervals, by the power series and the Leibniz rule. The argument for a fixed smooth average inside $D$ uses an enclosing strictly smaller cone on the same axis, or a finite partition of the averaging support into smaller pieces with these clearances.

For matrix indices $a\ne b$ let $L_{ab}(X)=e_{ab}X-e_{ba}X^*$. For distinct $a,b,c$,
$$
                   [L_{ab}(X),L_{bc}(Y)]=L_{ac}(XY).
$$
By recursion $L_{12}(A_{\rm pol})$ is a finite real Lie polynomial in skew adjoints from the two separate matrix algebras. On the auxiliary vector $(1,i,0)/\sqrt 2$ its exponential acts as $e^{iA_{\rm pol}}$. For any fixed such Lie polynomial $F$ construct a word $V(\tau)=1+\tau F+o(\tau)$ by multiplying for sums, inverting for negatives and using the four-factor group commutator of the two words at $\sqrt{\tau}$ for a bracket. Indeed subtract the products in opposite orders before multiplying by the inverses. Every partial word tends to one. This works in operator norm, and in the smooth case also in the submultiplicative norm $\sum_{k\le m_0}\|\delta^k(\cdot)\|/k!$, $\delta=i[H,\cdot]$, with any fixed $m_0$. Repeat the word at $1/N$ exactly $N$ times. Uniformly in the number $j$ of whole repetitions the error from $e^{jF/N}$ tends to zero by telescoping, since the norms of whole repetitions are at most $1+O_F(1/N)$. The two partial repetitions cost $o(1)$ uniformly. Label all intermediate points by the number of completed repetitions divided by $N$. First fix the polynomial, then choose $N$ sufficiently large for it. This proves (61).

### Arbitrary placement of the heat in these products

If a unit input $\psi$ has energy at most $B$ after **every** initial segment of a unitary product, any insertion of positive heat factors of total length $l$ changes the output in norm by at most
$$
                            \sqrt{2l B}.                        \tag{62}
$$
The bound includes heat at the two ends. Indeed interpolate the scalar product of the original and modified paths. Only the heat intervals contribute. At a point in a heat interval the original path is fixed, and the derivative of the scalar product is minus the energy form between the two paths. Its integral in modulus is bounded by $\sqrt{lB/2}$ by (46). The two final norms are at most one. The slightly enlarged constant in (62) follows, also by first avoiding the initial points of the heat intervals.

Use now the smoothed $Z_d$ of (44) on $n$ copies. For $A=(\alpha_y Z_d)^{[n]}$, the action in (61) can be arranged to have
$$
 \sup_{j\le k}\left\|(H_n)^{1/2} C_k\cdots C_{j+1}\Omega_n\right\|^2
                  \le \gamma+o(1),\qquad
 \gamma=\|H^{1/2}Z_d\Omega\|^2\le C\delta/(dM).                  \tag{63}
$$
Here and in (62) the fixed auxiliary input is implicit. Use an enclosing cone with strict margins for the smoothing and the same displacement $y$. Indeed the ideal segment at parameter difference $v$ has energy
$n\|H^{1/2}e^{iv\alpha_y Z_d/\sqrt n}\Omega\|^2=v^2\gamma+o(1)$ uniformly, by the single-copy exponential series with one bounded translation derivative. More generally use any fixed number $k_0$ of such paths in succession, including inverse paths. The upper bound becomes $k_0^2\gamma+o(1)$ by expanding the single-copy product to first order and using the triangle inequality on that coefficient. At each fixed $n$ the required intermediate inputs are in compact subsets in graph norm by continuity in finitely many path parameters. Choose the approximations first to the last path and then backwards, to retain the estimates under the bounded graph norms of the already chosen finite products. This argument makes no uniform assertion on those graph norms as $n$ increases.

In particular the nonzero commutator phase of (31)–(34) survives replacing the four collective unitaries by the bounded products and inserting arbitrary heat of total length $O(d)$ anywhere, with error $O(\sqrt{\delta/M}+\delta/M)$ after the copy limit. Thus neither large norms of intermediate operators nor high energy of intermediate vacuum vectors is necessary to realise the phase. Each product uses the two shortenings of **its own translated cone**. Equation (62) does not put them all in the same commutation interval for a different insertion. The approximation in (61) controls the maximum excursion of each partial word and does not bound the number of changes between the two algebras.

## The self-correlation of one fixed projection

Work in the selected vacuum, with the group and ordered limits as above. Only the bounded projection $p\in Z(M_R)$ and its time translates are needed in the correlation. Use the nonvacuum space, $z=(p-\omega(p))\Omega$, $U_t=e^{itH}$ and the real inner product $(x,y)=\operatorname{Re}\langle x,y\rangle$. Write $E_b$ for the closed real space of [energy columns of strict interior observables](../09-Boundary-inequalities/YM4_Spherical_Means.md#one-inclusion-and-one-euclidean-difference), and $P_b$ for its real projection. Time-smooth bounded Hermitian generators with a strict margin suffice by time averaging. Denote the space with both tips moved by $c$ by $E_b(c)$.

For $a<b$ use the bounded integral of the centred translates on $[a,b]$. Its energy column is
$$
 g_{a,b}=H^{1/2}\int_a^b U_tz\,dt=v_a-v_b,\qquad
             v_t=U_t v,\quad v=i H^{-1/2}z .
$$
In particular for $l>0$
$$
  \int_0^l\operatorname{Im}\langle p\Omega,U_t p\Omega\rangle\,dt
    =\tfrac12\|g_{0,l}\|^2
    =\int_{E>0}\frac{1-\cos(lE)}{E}\,d\mu_z(E).                 \tag{64}
$$
The sum of the squared norms over any partitions of a fixed time interval tends to zero with the mesh. Indeed $\|g_{0,l}\|^2/l\to0$ by bounded convergence. Its sum over dyadic $l$ is finite by geometric summation at each $E$. Neither statement assumes finite energy of $p\Omega$.

Here are the infrared bounds justifying the inverse powers. For $y\in E_b$, the function $(y,U(0,x)y)$ has spatial support in $|x|\le2b$ by differentiated locality. Its Fourier measure has density bounded by $C b^3\|y\|^2$. Hence
$\|\mathbf1_{(0,k]}(H)y\|^2\le C(bk)^3\|y\|^2$ by the cone condition, and $\|H^{-1}y\|\le C b\|y\|$. For $z$ first multiply by $H^{1/2}\widehat k_0(R H)$ with a real even probability density smooth and supported in $(-1/8,1/8)$ before scaling. This gives a vector of squared norm at most $C\|z\|^2/R$ in $E_{2R}$. The multiplier without the half power is bounded below through $1/R$. Summing the preceding estimate on dyadic bands gives $\|\mathbf1_{(0,k]}(H)z\|^2\le C(Rk)^2\|z\|^2$ below $1/R$, hence $v$ exists. This argument only needs $p\in M_R$.

The two memberships give
$$
    v_t\perp E_R(t), \qquad
    v_u-v_t\in E_{R+h}(c)\quad\text{for}\quad u,t\in[c-h,c+h]. \tag{65}
$$
The first follows from the vanishing imaginary pairing by $p\in M_R'$. For the second first shorten the interval of integration slightly at its ends. The integral then has strict margin by $p\in M_R$ and is form regular by its bounded endpoint difference. Send the shortening to zero using (64). In particular the orthogonal component of $v_t$ outside $E_{R+h}(c)$ is exactly **constant** on the closed interval. In the formula for a sum of consecutive increments the off-diagonal terms are still present.

### A bounded skew operator on the larger cone

For $b=R+h$ let
$$
            C_b=P_b(-iH^{-1})|_{E_b},\qquad D_b=|C_b| .
$$
This is a bounded real skew adjoint of norm at most $C b$, with zero kernel. Indeed for a smooth strict energy column $y$, the derivative $iH y$ is another such column and $C_b(iHy)=y$. Thus the range is dense. The construction uses the vacuum heat scalar products by the spectral calculus. No inverse of a Wilson operator is involved.

Under [the single-letter compact sandwich input](../10-Time-faces/YM4_Selected_Intervals.md#short-wilson-intervals-on-the-full-double-cone-algebra), $C_b$ is compact. In fact $T_s$ is compact on the real space of Hermitian vacuum columns by the [spectral clipping proof](../11-Joint-operations/YM4_Sharp_Slices.md#compactness-with-only-the-vacuum-norm-of-a-hermitian-observable). For an energy unit column subtract the mean before applying this fact. The ordinary centred column has norm bounded by $C\sqrt b$ by the preceding infrared estimate and lies in the same real local space. Thus $T_s$ is compact also on $E_b$ by spending half the heat on the half power. On any fixed closed positive energy band this gives compactness of the inverse with the band restriction. The squared operator cost of energies below $k$ is at most $C b^3 k$ by the same dyadic summation, and the high end tends to zero in operator norm. This proves the assertion, keeping the finite-section hypotheses of the single-letter result.

Put $x_h=P_{R+h}v$. Use reciprocal spectral values $\lambda=1/d$ for $D_b$ and let $\rho_h$ be the scalar measure in these values for $x_h$. Thus in the compact case it is a sum of masses $\|\mathbf1_{\{1/\lambda\}}(D_b)x_h\|^2$, with finitely many frequencies in each bounded interval. Then
$$
 \boxed{\displaystyle
   \int_0^l\operatorname{Im}\langle p\Omega,U_t p\Omega\rangle\,dt
                      =\int(1-\cos(l\lambda))\,d\rho_h(\lambda)
                   \quad(0\le l\le 2h).}                        \tag{66}
$$
In particular the masses appearing in the sum before multiplication by $1-\cos$ add to $\|(P_{R+h}-P_R)v\|^2$. Formula (66) holds with the spectral measure also without compactness.

Indeed $x(t)=P_b v_t$ on $[-h,h]$ satisfies the bounded integral equation
$$
          C_b(x(t)-x(u))=\int_u^t x(s)\,ds.
$$
Use (65) before applying $-iH^{-1}$. The equation then follows directly on the physical spectrum. Restrict to $D_b\ge\epsilon$. The bounded rotation equation there has solution $\exp(t C_b^{-1})x(0)$ with the same restriction. Its symmetric part is the cosine at frequency $1/d$ on spectral value $d$ of $D_b$. Taking the squared difference between $t=l/2$ and $u=-l/2$, then decreasing $\epsilon$ to zero proves (66) by (65).

There is an additional control of the large reciprocal frequencies. Write $d\nu_h=\lambda\,d\rho_h$. For $0<l\le2h$,
$$
 \int\min(1,l\lambda)\,d\nu_h(\lambda)
       \asymp\int\min(1,l E)\,d\mu_z(E) .                        \tag{67}
$$
To justify differentiation even at an infinite first moment of $\rho_h$, use first $0<l\le h$ and average $1-\cos(t\lambda)$ over $l/2\le t\le l$. This average is bounded below by a positive constant when $l\lambda\ge1$. By (64), (66) and summing the averages divided by $l$ at $l=2^{-j}h$, the part of $\int\lambda\,d\rho_h$ above $1/h$ is finite. Its part below $1/h$ is finite by boundedness of $x_h$. Hence one can differentiate (66), giving equality of the sine transforms of $\mu_z$ and $\nu_h$ on the specified interval. Integrate with $dt/t$ starting at a positive lower endpoint and decrease that endpoint to zero. The primitive $\int_0^x \sin(t)\,dt/t$ is uniformly bounded and comparable to $\min(x,1)$ for $x\ge0$, by the decreasing alternating lobes. This proves (67). In particular the entire $\nu_h$ mass above $1/h$ tends to zero as $h\downarrow0$.

The short interval in (66) is essential in this argument. At $b=R$ one has $P_Rv=0$, but the integral equation for positive times used a larger cone. Equation (67) does not eliminate the contribution at frequencies below $1/h$ when dividing (66) by $l^2$.

There is a direct obstruction to inferring cancellation from (64)–(67), including discreteness. Apply the argument to the [earlier example at radius one](../../../WILSON_DIFFERENTIATION_THRESHOLD.md#sharpness-within-the-logarithmic-powers). There the inverse on the nonvacuum space is already bounded and compact by the positive lowest excitation and the finite heat trace. Thus the spatial estimate used above to establish these properties of the compression is unnecessary in that example. The remaining argument needs only the time inclusion, the two memberships and uniqueness of the vacuum, all present there. Yet the given projection is nontrivial, so (64) is strictly positive for all sufficiently small positive lengths by restricting to one positive frequency of positive mass. This concerns the inference from the time identities alone and makes no assertion of a counterexample for the Wilson net.
