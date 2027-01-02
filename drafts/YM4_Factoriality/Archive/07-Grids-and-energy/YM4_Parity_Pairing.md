# Time reflection and the spatial support of the increment vector

Here $J$ is [time reflection on the Wilson columns](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1134), $j$ the [stationary row isometry](../10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup) and $U_y$ a spatial translation. Conjugation on the row corresponds to $J$ by the real selectors, the conditional means and conjugation of characters. We write $H$ for the positive generator, also for its extension on the continuous stationary row when using arbitrary row functions.

For a Hermitian kernel $a$ satisfying [the two crossing conditions (3)](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data), both
$$
                a_\pm=\tfrac12(a\pm J a J)
$$
are admissible. This follows by time reflection of the allowed placements, with the adjoint and complex conjugation in the reflected order. For $v_\pm=a_\pm 1$, $jv_+$ is real and $jv_-$ purely imaginary. The two heat drops add exactly because $T(s)$ is real. The obstruction in [the time displacement argument](YM4_Grid_Energy.md#why-the-weighted-representation-cannot-include-every-admissible-column) uses different times and by itself does not address a separate representation of each parity by weighted increments.

Here we show that **each parity separately** has a failure of that representation, even on the selected Wilson columns. More precisely there are a fixed $d>0$ and $R_0<\infty$ such that, for every $R\ge R_0$, in each parity some bounded Hermitian admissible kernel with a smooth column fails to have its row increment in the [weighted space (10)](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted) of the layer. There is also a failure if one allows any fixed multiple of the thickness by increasing $R_0$ and the separations in the proof. The construction only uses small Wilson insertions and pairs of them with disjoint assignments. It does not give a failure of (AL).

## Products after averaging a spatial separation

Use one spatial coordinate and denote translation by a fixed positive mesh length in that direction by $U$. Averages below are Cesàro averages over $U^n$, with the ordered Wilson limits taken first for each fixed $n$. Work first on the selected stationary path probability, including all bounded compact readings in the [simultaneous representation](YM4_Euclidean_Planes.md#selection-and-the-probability-space). Write $P$ for the invariant projection of this discrete translation and $P_0$ for conditioning on the full row at time zero. Expectations here are ordinary probability expectations. For a bounded upper reading $F$ put $f=P_0 F$ and use linear time reflection $\theta$. Define
$$
   D_F=F\,\theta\bar F,\qquad R_F=F\bar f,\qquad S_F=|f|^2 .
$$
By conditional independence of the two halves given the row, $P_0D_F=P_0R_F=S_F$. The finite history identities are those of [the stationary calculation](YM4_Increment_Matrix.md#the-temporal-calculation).

We claim $P D_F=P S_F=P R_F$. First, the invariant projection of any bounded compact reading $B$ is invariant under temporal mesh translations $V_t$. Indeed apply the spatial reflection transfer to $\langle B,U^n V_t B\rangle$ for large $n$. The separating power tends to its zero-energy projection. The temporal translations on that projection are trivial by [the tangential frequency bound](YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions). Any part killed by every positive power contributes zero. Averaging over $n$ proves $\langle PB,V_t PB\rangle=\|PB\|^2$. Also $PB$ is a second-norm limit of linear combinations on the same bounded time window. Translate this window entirely into the past and then entirely into the future. It follows that $PB$ is measurable on the row since it belongs to both histories and they are conditionally independent given that row. This proves $PD_F=PS_F$ by commutation of $P_0$ with spatial translations.

For bounded compact upper readings $F,G$, put $g=P_0G$. Directly expanding the square gives
$$
 \begin{split}
 \|P_0(F U^n G)- f\,U^n g\|_2^2
 &=\mathbb E[D_F\,U^n D_G]-2\operatorname{Re}\mathbb E[R_F\,U^n R_G]
                         +\mathbb E[S_F\,U^n S_G].
 \end{split}                                                     \tag{1}
$$
Use $G=\bar F$ and average. The right side then tends to $2\|PS_F\|^2-2\|PR_F\|^2$. But $P_0 PR_F=PS_F$, so nonnegativity forces $PR_F=PS_F$. This proves the claim. Applying it to both readings in (1) now gives
$$
       {\rm Av}_n\,\|P_0(F U^n G)-f\, U^n g\|_2^2=0,             \tag{2}
$$
where the notation denotes the limit of the averages. In particular this is a consequence of the repeated reflected correlation and the sign of a square. No multiplication property of $j$ is assumed.

## Passing to Wilson insertions

We give the details needed below for single spatial marks and their linear combinations, the vacuum included. Fix disjoint positive-time intervals, one earlier and one later, each far enough from zero and wide enough for the [bounded restarts](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539) of the fixed marks. For a spatial mark $C$ write $C(t)=[\tau_t C]$ at $t>0$. Allowing $t$ in any one open interval spans densely in its full positive-time cyclic span by heat analyticity. This span contains its vacuum columns obtained by Gevrey time smearing and their energy derivatives. Indeed a vector annihilating the span has zero scalar Laplace transform on the interval. With a fixed positive heat attached, uniqueness gives a zero spectral measure on each bounded energy block. Remove the heat on each such block and use the [summable smeared block estimates](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1293). A real mark and a $J$-real target allow real approximations by taking real parts.

For two lists $F,G$ consisting of these linear combinations in the two respective intervals, the product denotes the disjoint union, extended bilinearly. Use bounded restarts $F_l,G_m$ in the two cells. With $f_l=P_0F_l$, $g_m=P_0G_m$,
$$
 \begin{split}
      f_l&\longrightarrow j[F],\qquad g_m\longrightarrow j[G],\\
 \big\|j[F\cup U^n G]-P_0(F_l\,U^nG_m)\big\|_2
          &\le C_{F,G}(\eta^l+\eta^m),\qquad 0<\eta<1.           \tag{3}
 \end{split}
$$
Here and below $U^n G$ in a list means the literal translated marks on compatible grids. For the second line use the two separate occupied time intervals in the [restart estimate for a column](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history). Telescope at one occupied cell at a time, with its reflected root bounded by $C\eta^l$ or $C\eta^m$. The other occupied cell costs a bounded root also when already replaced, by the root triangle inequality. Trace Hölder uses the same fixed total removed length in the selector interpolation, regardless of the spatial displacement in either interval. Pass the bounded upper readings at fixed depths to the stationary predictions by [the one-face comparison](../10-Time-faces/YM4_Remote_Face.md#the-same-functions-of-the-row). This gives (3) uniformly in the fixed spatial shifts in the limiting expressions. It does not bound a bare renormalised character in ordinary second norm.

We also need
$$
                 P(\overline{jX}\,jY)=K_0(X,Y)\,1                 \tag{4}
$$
in first norm for the columns of these individual marks and their closed spans. Here $P$ in first norm means conditional expectation onto the invariant events. To see it first take $X=Y=[F]$ with a bounded restart $F_l$. The invariant projection of $D_{F_l}$ is invariant in time as proved above. Its squared norm can therefore be calculated by averaging
$$
             \mathbb E[\overline{D_{F_l}}\,U^n V_T D_{F_l}]
$$
at a fixed $T$ so large that the second pair of packets is wholly separated in time from the first. The four original time cells are disjoint. Replace their bounded readings by the Wilson insertions at cost $O_F(\eta^l)$ by the same interval estimate, now on the two sides of the reflection plane. For these fixed placements the resulting expectations are the selected Wilson correlations. By [clustering in the selected law](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132) their limit at large $n$ is $K_0(F,F)^2$. The spatial limit here is taken after the ordinary ordered limits. Since $PD_{F_l}=P|f_l|^2$ and $\|f_l\|_2^2\to K_0(F,F)$, this gives convergence of $P|f_l|^2$ to the constant in second norm. Also $|f_l|^2\to |j[F]|^2$ in first norm. Polarisation within one common sufficiently deep cell and then approximation give (4). Any fixed finite set of spatial positions can be put into such a cell. The temporal cyclic span argument allows that choice before the approximations.

Let $b,c$ now denote single smeared marks with any fixed spatial placements. Use $p=b1$, $q=c1$ and let $p\star_n q$ denote the column of the product with the second mark translated by $U^n$. Large $n$ makes the assignments disjoint. For any $r$ in the closed span used in (4) and any bounded row function $k$ one has
$$
  {\rm Av}_n\, \langle j(p\star_n q),\,(jr)\,U^n k\rangle
                           =\langle p,r\rangle\langle jq,k\rangle.          \tag{5}
$$
For positive-time lists use (3) and (2). At fixed restart depths the average of the resulting product is
$$
               \mathbb E\big[P(\bar f_l\,jr)\ P(\bar g_m k)\big].
$$
First let $l$ tend to infinity at fixed $m$, so the second factor is bounded, and apply (4) to the first. Then let $m$ tend to infinity. The error in (3) is paired with a vector of norm at most $\|r\|\|k\|_\infty$.

For clarity, the passage from these positive-time lists to the smeared products uses the following norm limit:
$$
     \lim_{n\to\infty}\|p\star_n q-[F\cup U^nG]\|^2
                         =\|p\otimes q-[F]\otimes[G]\|^2 .        \tag{6}
$$
Expand the squared norm. For strictly ordered positive real heat widths the entries separate into the two spatial clusters by the same selected clustering estimate. Continue each temporal gap into its right half-plane. On compact subsets the energy-block sums give holomorphic bounds uniform in $n$ since translations commute with the heat. The identity theorem and normal families therefore give the product limit at complex gaps. Approach the smeared boundary in the required gaps. After integrating the Gevrey test functions, the summable majorant of [the block argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1307) is uniform in $n$, with real parts of the gaps decreasing to zero. One can first remove the common high-block tail, then vary the real parts on the finitely many retained blocks. In a mixed pairing keep the widths of the list factors strictly positive. The physical smeared factors occur at one end of that ordered word, so the time variables of that group control the intervening unsuppressed energies by successive differences from the vacuum end. This proves (6) and the same limit with derivatives of the smearing functions. Approximate $p$ and $q$ separately in their two positive-time spans, using (6) in (5). This proves (5) for actual smeared columns, with the product understood by the indicated insertions.

## A weighted pairing with a distant coefficient

For row functions $v,f$ in the generator domain and $k,Hk$ bounded and real set
$$
  B(v,f;k)=\tfrac12\big(
       \langle Hv,kf\rangle+\langle v,kHf\rangle-
                              \langle v,(Hk)f\rangle\big).
$$
Here $k$ belongs to the generator domain. In the notation of [the weighted increment proof](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted),
$$
 B(v,f;k)=\lim_{h\downarrow0}(2b)^{-1}
    \mathbb E\sum_{l<b/h} (V_{lh} k)\,
           \overline{(V_{(l+1)h}-V_{lh})v}\,(V_{(l+1)h}-V_{lh})f .           \tag{7}
$$
Indeed the three-term formula at positive $h$ uses $h^{-1}(1-T(h))$ instead of $H$. On $v,f$ this converges in second norm. On $k$ it converges in second norm and is bounded in supremum norm by $\|Hk\|_\infty$, so it can be paired with the integrable product $\bar v f$. This does not require fourth moments for the two columns.

If the two increment vectors belong to the weighted spaces for disjoint compact spatial sets at positive distance, (7) is zero. In detail, multiplication by the time-dependent coefficient in (7) can be approximated on $Z_h(f)$ by the left-end values on a fixed finite time partition. Condition at $lh$. For lag $t$ from the last partition point, the conditional squared difference of the coefficients is $T(t)|k|^2-2kT(t)k+|k|^2$. The argument of (10) in the grid proof applies first to bounded form functions $f$, then by form-norm clipping to the stated $f$. For each fixed time partition the multipliers are single bounded scalar functions times projections on sets of indices. They preserve the spaces of (11) there, and their orthogonal complements. Thus the two disjoint weighted spaces remain orthogonal for this pairing.

Apply (5) to the three terms of $B$, using
$$
                H(p\star_n q)=(Hp)\star_n q+p\star_n(Hq).
$$
The differentiated columns in this notation are obtained by differentiating the test functions with the corresponding scalar factors. Simultaneous displacement gives the displayed identity on the common domain. Since $j$ intertwines the heat, the terms with $\langle jHq,k\rangle$ and $\langle jq,Hk\rangle$ cancel. We obtain
$$
 \boxed{\displaystyle
   {\rm Av}_n\, B\big(j(p\star_n q),jr;U^n k\big)
                        =\langle Hp,r\rangle\langle jq,k\rangle .}        \tag{8}
$$
Take $r$ in the generator domain with $r,Hr$ in the closed single-mark spans. No estimate of the kernel norm of a general product occurs in (8).

## Both time parities

Take a centred Hermitian single mark $a$ with even real smearing, $w=a1$ real and nonzero. One can take a self-adjoint real-character combination of the small spatial square, with an even Gevrey approximate identity. The [nonzero small-square columns](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1479) and the positive heat reconstruction ensure a nonzero centred energy block for some such smearing. Write $u=Hw$, so $u\ne0$ by vacuum uniqueness. The differentiated Hermitian insertion $b$ has column $iu$ and odd time parity. All these columns are smooth.

Let $e_1$ be the direction of $U$ and $e_2$ an orthogonal spatial coordinate. There are a spatial displacement $y$ with $y\cdot e_2$ as negative as prescribed and a bounded arbitrarily small $t$ such that
$$
                 M=\langle H^2 w,U_y\cos(tH)w\rangle\ne0.        \tag{9}
$$
Indeed for all $y$ in this far half-space and small real $t$ the scalar $\langle w,U_y e^{itH}w\rangle$ is real by separation of the two assignments and even in $t$ by $J$. It continues through this interval by Schwarz reflection. If its second derivative vanished there for every such $y$, the derivative would vanish throughout the upper half-plane. At imaginary time $i$ this would give $\langle H^2 w,U_y T(1)w\rangle=0$ on the open half-space, hence everywhere by the forward cone. This contradicts $\|T(1/2)Hw\|^2>0$. Continuity permits mesh-compatible $y$. Fix such $y,t$.

Choose a real bounded $k$ with $Hk$ bounded and $\langle ju,k\rangle\ne0$. For example average a bounded clip of $ju$ over a short heat interval starting at zero. Use the end difference formula for its generator and convergence of the clips and the averages in second norm.

* In even parity use $p=q=iu$ for the two separated odd marks, and $r=U_y\cos(tH)w$. The right side of (8) is $-M\langle ju,k\rangle$.
* In odd parity use $p=w$, $q=iu$ and $r=iU_y\cos(tH)u$. The right side of (8) is $M\langle ju,k\rangle$.

In both cases the first argument of $B$ and its second argument have the same parity. Thus there are arbitrarily large finite separations for which (7) is nonzero in each case. One may choose those two separations separately. The ordinary unweighted energy pairing at disjoint supports has zero real part. The distant coefficient in (7) is essential.

To pass to bounded Hermitian kernels, first fix one such separation per parity. The two factors in each product are assigned to spacelike separated small regions. Use the closures of the smeared marks on their natural product domain, taking linear combinations term by term if needed. The common domain is stable and dense. The adjoint contains the reversed adjoint product there, and the two orders of the separated marks agree there by locality. The closure $S$ of the natural product is therefore affiliated with the join of the assigned kernels and $S1=S^*1$ for the Hermitian product, with the same equality at the level of the symmetrised sum for a linear combination. This is the [bounded graph truncation](../../../FACTORIALITY_4D.md#L1446). Replace $S$ by $S(1+S^*S/l^2)^{-1}$ and take the Hermitian part, summing before taking parts if necessary. Both vacuum columns converge by polar decomposition. Enforce the required parity by the half sum or half difference with $J$ conjugation. Apply also to the single mark in the second argument. To obtain convergence in the graph norm of $H$, first average the truncations by a common smooth even real displacement density of fixed small width. The multiplier of this average maps the Hilbert space to the generator domain continuously. Then decrease the width, using the existing graph regularity of the desired columns. Strict margins suffice and the parity is preserved. All terms of $B$ are continuous in these two graph norms for the fixed $k$ and the fixed finite separation. Consequently **bounded** Hermitian kernels of the respective parity give a nonzero value too.

Finally the two sets of assignments in each pairing can be enclosed in two disjoint layers of the same radius. Choose a fixed $d$ larger than the small assignment radii including the extra displacements just used. In (9) take $-y\cdot e_2$ greater than $10d$ in advance. Write $x$ for the chosen displacement $n$ times the mesh translation along $e_1$. Use the centres
$$
        \frac x2+\sqrt{R^2-|x|^2/4}\, e_2,\qquad y-R e_2 .
$$
The first sphere passes through $0,x$ and the second through $y$. For all sufficiently large $R$ the distance of the two centres exceeds $2(R+d)$, by their $e_2$ coordinates. The thickness can be chosen with strict margins, by initially bounding $|t|$ and the final smoothing widths. Each Hermitian kernel is admissible for its own centre by the two crossing relations. If both had weighted increment representations in the respective layers, (7) would vanish, a contradiction. Translate to the origin for the desired counterexample to the representation. Enlarging the initial separation from the probe in (9) accommodates any fixed enlargement factor on the two layers.

This rules out the separate weighted representations. In particular the problem is already present for products of two separated marks. The correlation inequality itself for such a pair is consistent with this argument.
