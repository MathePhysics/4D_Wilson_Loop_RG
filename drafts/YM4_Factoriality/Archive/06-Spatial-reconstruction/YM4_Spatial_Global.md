# A history estimate for the entire spatial reconstruction

Use the prescribed aperture, original periodic Wilson probability, selectors at fixed bounds, spatial quotient sides $S_0$, grid indexing and index $k=K-o(K)$ of [the bridge](YM4_Spatial_Bridge.md). There $w/a_k\asymp(1+\log K)^2$. We use a different spatial averaging rule on the common steps. It is defined even when several neighbouring links are completely irregular. As in the bridge, the comparison with the actual Wilson histories is made on the original group by its adjoint image. Write $d=\dim G$, so the link matrices used here act on a real $d$-dimensional space.

Here is the scope of the result. For a sufficiently large target index $i=o(k)$, including a fixed sufficiently large $i$, compare a computation on the full microscopic spatial row and a computation from $S_0$ alone. After the initial bridge they use the very same spatial map. Their outputs $W^0_i,W^1_i$ are matrices of norm at most one in operator norm, with orthogonal site frames. With a coupling and comparison rotations $\theta_y\in O(d)$,
$$
  \mathbb P\left\{\max_e
        \|W_i^0(e)-\theta_{e_-}W_i^1(e)\theta_{e_+}^{\rm t}\|>e^{-c k}\right\}
                                                           \le e^{-c' k}. \tag{1}
$$
In fact the probability exponent can be prescribed first. The output can be read after independent Haar site rotations and independent smooth additive noise of size $e^{-c k/2}$ per matrix, with a vanishing variation error for the **whole period**, jointly with the original field. Neither the comparison rotations nor the location of the exceptional regions is supplied to the predictor. The individual estimate against $\pi V_i$ is still of the order in the spatial bridge. This is a comparison of spatial reconstructions. The assertion does not identify the full spatial computation with the conditional expectation of a general physical packet.

The counting principle is related to [Core's sum over histories](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17427). A history that can affect the final result must have many bad steps. We charge those steps on disjoint microscopic regions, including for a nested sequence of sites. Core's own bound is on its component factors in its positive representation. The [large-field estimate for Wilson loops](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3706) uses that representation at the stopping scale, with its count of terminal sites. An error of a separately defined spatial average is not a compulsory component of that expansion. For example an exceptional draw of the independent IV chord can occur while holding the Core history fixed. In the proof below the bad events used in the count are defined in the spatial computation itself, without those chord draws. We use the shortened chessboard comparison of the same microscopic Wilson construction.

## A stable averaging rule on a spatial block

For a jump of odd ratio $b$ put centred cubes of $b^3$ sites around the coarse vertices. We allow arbitrary real contraction matrices on edges with transpose on reversal. On a block $Q$ use the real symmetric matrix $H_Q$ with form
$$
  \sum_{xy\ {\rm internal}}\big(|f_x|^2+|f_y|^2
                                      -2 f_x^{\rm t}W_{xy} f_y\big).
$$
Thus each term is nonnegative and dominates $(|f_x|-|f_y|)^2$. Write $\lambda_j$ for the ordered eigenvalues, counted with multiplicity.

There is a fixed $c_0>0$ with $\lambda_{d+1}\ge 4c_0 b^{-2}$ on every block, for every assignment of the matrices. In fact if $d+1$ orthogonal eigenvectors had eigenvalues at most $4c_0 b^{-2}$, take them orthonormal in **mean** square. For each vector and each normalised pairwise sum the scalar length has variance at most $C c_0$ by the elementary box Poincaré inequality and its second moment equals one. Consequently the mean squared deviation of each length from one is at most $2 C c_0$. Choose $c_0$ small enough, depending on $d$, for there to be one point at which all these lengths are sufficiently close to one. The Gram matrix of the $d+1$ vectors there is then strictly positive by polarisation, impossible in dimension $d$.

Use a Lipschitz scalar cutoff $r_Q$ equal to one for $b^2\lambda_d\le c_0$, zero for $b^2\lambda_d\ge 2c_0$, with values between. When $r_Q>0$ write $P_x$ for the matrix of the first $d$ eigenvectors evaluated at site $x$, as columns normalised in mean square, with any fixed measurable choice of orthonormal basis of the span. Thus $b^{-3}\sum_Q P_x^{\rm t}P_x=1$. For $r_Q=0$ set $P_x=0$. For adjacent blocks $Q,Q'$ form
$$
  W_{\rm new}(Q,Q')=r_Q r_{Q'}\,
       \Phi\left(b^{-2}\sum_{x\in Q,\ y\in Q',\ x\sim y}
                                      P_x^{\rm t} W_{xy} P_y\right).     \tag{2}
$$
Use $\Phi$ the singular value map equal to orthogonal polar projection near orthogonal matrices, otherwise clipping to a contraction. One choice is the Euclidean projection of twice the argument onto the operator norm unit ball. It is Lipschitz, commutes with the two orthogonal actions and transposition, and agrees with polar projection when all singular values exceed $1/2$. This prescription is made for every possible input, with no random decision on the spectrum. Changes of basis at a block are just site rotations of all its outputs.

For a pair of computations with input comparison $\theta_x$ define the output comparison by the orthogonal polar part of
$$
                       b^{-3}\sum_Q (P_x^0)^{\rm t}\theta_x P_x^1 . \tag{3}
$$
Use identity if the matrix is singular. Write $D_e=\|W^0_e-\theta_{e_-}W_e^1\theta_{e_+}^{\rm t}\|$ in Frobenius norm. With $E$ the edges of the two blocks including their common face, there is a fixed power $C_0$ with
$$
                           D_{\rm new}\le b^{C_0}\max_{e\in E}D_e . \tag{4}
$$
To verify, use the aligned matrices on both inputs. The difference of the two matrices $H_Q$ has norm at most $C\max D_e$ by bounded degree, so the eigenvalues differ by this amount. If either output cutoff vanishes, the cutoff bound gives (4). When the difference is at least $c b^{-2}$ use boundedness. Otherwise the two low spaces have projections differing by at most $C b^2\max D_e$, by the resolvent identity on a circle of radius $3c_0 b^{-2}$ and the separation just proved. For two isometries with close range projections their columns after the overlap polar alignment differ in norm by at most a constant times this projection error: the singular values of the overlap are the square roots of the eigenvalues of the first projection compressed to the other range, and the component outside the range is at most the projection error. This is exactly (3) with the normalisation by block volume. The pointwise column bound loses at most $b^{3/2}$. Apply (2) and Lipschitz continuity to prove (4). In particular a region where the two inputs already match in the prescribed comparison produces identical outputs in the new comparison.

### The derivative on a regular pair

Suppose all edges in both aligned inputs are orthogonal, with distances at most $\eta$ from identity in common site frames on the pair, where $\eta\le b^{-C_1}$ for a sufficiently large fixed $C_1$. After a common rotation at each output vertex put the first block bases in the representatives with positive symmetric mean. The first output is within $C b^C\eta$ of identity. For a specified edge the aligned difference has the bound
$$
     D_{\rm new}\le \left|T_b^3 e\right|+
                            C b^{C_1}\eta\,\max_{f\in E}D_f,\qquad
     e_{xy}=\operatorname{skew}
             (\theta_x W^1_{xy}\theta_y^{\rm t}(W^0_{xy})^{\rm t}). \tag{5}
$$
The $e$ are expressed in the common input frames. $T_b^3$ is the translated straight-segment mean in link angles, with weights at most $b^{-2}$ and second row norm at most $b^{-1/2}$. The power $C_1$ can be increased before the choice of thresholds.

Indeed near identity the low projection and the choice of basis oriented by its overlap with constant columns have first and second derivatives bounded by a fixed power of $b$. Use the same resolvent circle, constant columns followed by the inverse square root of their compressed projection, and the pointwise normalisation. The cutoffs equal one and the polar maps act in their smooth neighbourhoods. The same is true of the comparison (3). To compute the derivative, put $P_x=1+p_x$ to first order for a skew input $a_{xy}$. The restriction of the first derivative of $H_Q$ to constants vanishes, since opposite directed edges have opposite skew increments. Thus the first variation of $H_QP=P\Lambda$ gives
$$
               \sum_{y\sim x\ {\rm in}\ Q} (p_x-p_y-a_{xy})=0 .
$$
The mean of $p$ vanishes by the basis choice and normalisation, so $p_x$ is skew. The increments of $P_x^{\rm t} W_{xy}P_y$ are $a_{xy}-p_x+p_y$. Their divergence vanishes on internal links. The plane-mean summation of [the spatial estimate](YM4_Spatial_Proxy.md#proof-of-the-error-in-2) gives the stated derivative $T_b^3$. At the trivial pair the overlap has zero derivative since the two means vanish. The pair difference vanishes on the diagonal, so the mean value theorem with the second derivative bound proves the error in (5). This estimate is unchanged by a simultaneous input gauge change of the aligned pair, since (3) compares the low spaces and the orthogonal changes at the two final ends are isometries.


### Response to a sparse set of arbitrary input links

For any contraction matrix $U$ define
$$
                   e(U)^2=d-\operatorname{tr}U .
$$
This is nonnegative, dominates $\|1-U\|^2/2$, and equals that quantity for orthogonal $U$. In any common frames put $\mathcal E=\sum_{a=0,1}\sum_{e\in E} e(W^a_e)^2$ on the aligned pair. If $\mathcal E\le c b$ with sufficiently small fixed $c$, both output matrices are orthogonal. They admit common frames, consistent at every such adjacent pair, in which
$$
       W^a_{\rm new}=1+ T_b^3\,\operatorname{skew} W^a
                                      +O(C\mathcal E/b).             \tag{6}
$$
One may also orient the first output basis by taking the positive polar part of its mean overlap with prescribed site transports $\Gamma_x$ from the block centre to $x$. In the latter convention suppose the transports in the given frames are within $\lambda$ of identity. For both outputs there is the additional linear term $D^0\bar c$ of the mean connector logs and an additional error $C b^C\lambda^2$, assuming $b^C\lambda$ sufficiently small. This is the convention used only for comparison with the true history.

Here is the proof. The constant columns as trial fields give $\lambda_d\le C\mathcal E/b^3$, so the two weights are one. There is an absolute bound $\sup_x|P_x|\le C$ on each low basis. In fact the kernel of $e^{-tH_Q}$ is dominated in matrix operator norm by that of the free scalar graph Laplacian heat operator on the same cube. Expand with generator $6 I-H_Q$, which has contraction matrices off the diagonal and nonnegative holding coefficients. Take $t=b^2$. The scalar kernel is bounded by $C b^{-3}$ from the product of the three interval cosine expansions, since their normalised eigenfunctions have supremum $C b^{-1/2}$ and the eigenvalues at index $j$ are at least $c j^2/b^2$. Apply the kernel to each normalised column and multiply by $e^{t\lambda_j}\le C$. The energy bound for the columns and
$$
       |P_x-P_y|^2\le 2|P_x-W_{xy}P_y|^2+2|(W_{xy}-1)P_y|^2
$$
therefore give $\sum_{\rm internal}|P_x-P_y|^2\le C\mathcal E$. After orienting the first mean and applying the overlap convention (3) to the second basis, one has
$$
 \sum_Q|P_x-1|^2\le C b^2\mathcal E,\qquad
                 \sum_{\rm face}|P_x-1|^2\le C b\mathcal E.          \tag{7}
$$
Indeed block Poincaré gives the first bound about the mean. The matrix of inner products of the mean columns differs from identity by at most $C\mathcal E/b$ by normalisation. Orienting by its polar part costs no more in squared norm. The overlap of two such bases is within $C\mathcal E/b$ of identity by centring the product, so the comparison orientation has the same bound. The face estimate follows by averaging along normal paths. With prescribed connectors the first mean is oriented by $\operatorname{avg}_x \Gamma_x P_x$ positive symmetric. Its distance from the preceding orientation is at most $C\lambda$ by smoothness of the polar map. In (7) one may then replace $\mathcal E$ by $\mathcal E+C b^C\lambda^2$. With $z_x=-\operatorname{skew} P_x$ the block mean of $z$ is zero in the first convention up to $C\mathcal E/b$, and equals $\bar c$ up to $C\mathcal E/b+C b^C\lambda^2$ in the second, for both members, by expanding the symmetry condition and the overlap.

On each edge expand
$$
      \operatorname{skew}(P_x^{\rm t}W_{xy}P_y)
                    =\operatorname{skew} W_{xy}+z_x-z_y+r_{xy}.
$$
The sum of $|r|$ on the internal edges and the crossing face is at most $C b\mathcal E+C b^C\lambda^2$. For the term without $W-1$ use that $P_x^{\rm t}P_x$ is symmetric, so the error has size at most $C|P_x-1||P_y-P_x|$. For the rest use the bounded columns, (7) and Cauchy–Schwarz. On the face use (7) on both sides. The divergence of the left side over internal neighbours is $-\operatorname{skew}(P_x^{\rm t}P_x\Lambda)$ from the eigenvalue equation, where $\Lambda$ is the compression of $H_Q$ to the low basis. Its absolute sum is at most $C b^3\|\Lambda\|\le C\mathcal E$. Thus each partial plane sum of projected internal values in the preceding derivative proof costs at most $C\mathcal E$. Passing to averages divides by $b^2$ and summing through a block costs at most an extra $b$. The $r$ terms have weights at most $b^{-2}$. Finally the argument of $\Phi$ is within $C\sqrt{\mathcal E/b}+C b^C\lambda$ of identity by the face estimate. Its projection has linear term its skew part, with the quadratic error of (6). This proves the assertion. In particular, with zero connector choice, if all but $m$ edges have distance at most $\xi$ from identity and are orthogonal there, and the exceptions have $e(W)\le u$, the resulting bound for each output is
$$
  \|W_{\rm new}-1\|
          \le C\left(b\xi+b^2\xi^2+m b^{-2}u +m b^{-1}u^2\right)  \tag{8}
$$
when $\mathcal E\le c b$. It is valid for both aligned arrays in common output frames. A bounded number of arbitrary exceptions, or even $O(b^{1/4})$ arbitrary exceptions, is allowed for large $b$.


## The two computations and the estimates on a short cube

Use $B_j=j^\delta$ and common jumps from $j$ to $l$ with ratio $b\asymp B_j$ as in [the spatial agreement](YM4_Spatial_Agreement.md), choosing the schedule backwards from $i$. Take $\gamma$ sufficiently small as in [the bridge](YM4_Spatial_Bridge.md), then $\delta$ sufficiently small compared with $\gamma$ and the fixed constants in the estimates below. Round the first common grid $j_0$ so the jump $b_0=a_{j_0}/a_k$ from the bridge grid is between $k^\gamma$ and $C k^{\gamma+2\delta}$. Use on the full raw spatial quotient row the independent site gauges and the reconstruction of [the spatial estimate](YM4_Spatial_Proxy.md) down to $k$. The same computation on the sides uses the same seeds wherever its stencils fit. Make the following choices at $j_0$.

* For $W^0$ use (2) at ratio $b_0$ on the whole output. For $W^1$ do the same wherever both ends lie outside a buffer of width $C b_0$ in the input units about the opening, taking $C$ large. At a vertex within the buffer use the assigned fine root of the bridge calculation as its new frame. On edges incident to such a vertex use the bridge rule with the observed bank paths and measured connector instead of (2). At an incident vertex outside the buffer use the polar part of $(P_y^0)^{\rm t}$ to take its fine centre frame to its block basis. This is available from the same side, and may be replaced by identity at singular values. Use the fine centre itself as assigned site there.
* For the comparison at a vertex in the buffer take its full computation's polar frame change just described, preceded in the product from the centre by transport in the full spatial $W_k$ along a fixed short path from the centre to its assigned site. In matrix order this is the polar factor multiplied on the right by that transport, taking the assigned site to the block basis. This definition of $\theta$ uses the full spatial computation only in the proof. Elsewhere take $\theta=1$. Continue comparing by (3) at every subsequent common step.

These choices use only microscopic spatial links and the initial seeds. In particular there is no true bulk-history data in the pair comparison $\theta$. The auxiliary site rotations used for estimates against $\pi V_j$ below are separate. All rules are local at their own scale with a fixed bound on the preceding radius measured in output units: sum the geometric physical spacings. By (4) there is a constant $C_\Sigma$ such that the nonzero $D_e$ at every common grid are confined to spatial distance $C_\Sigma$ in that grid's units from the sphere. The support conclusion follows also when the two block bases were chosen differently. In a box of radius $s\ge1$ small on the physical scale this gives at most $C s^2$ possibly nonzero inputs, uniformly in the box and the lattice rounding.

We detail the probability estimates used for a single witness, since changing the volume on which one bounds a field event can change the claimed gain. In the central range $\sqrt k\le j\le k/2$, with a fixed additional number of jumps allowed at either end, use $b\asymp j^\delta$. On the full period, or on a microscopic comparison torus of side at least $c b^\sigma a_j$ used below, with $\sigma=1/100$, we have the following bounds. On the comparison torus all finer stencils are placed with matching phases in a lifted cell. Use only readings within the cell, with deterministic translated choices of the same local paths; the rest of the torus is unnecessary. Allow constants for fixed enlargements. At a site on this grid, except with probability $O_q(j^{-q})$ for each $q$:
1. In the auxiliary frames of the true $V_j$, both input arrays $W^0_j$ and $(W^1_j)^\theta$ are orthogonal and differ from $\pi V_j$ by at most $j^{-1/32}$.
2. On any specified box of polynomial size in $b$ fitting the chart, joint small frames for the two arrays can be used with tolerance $b^{-H_1}$, for the fixed large $H_1$ in the argument below, after choosing $\delta$ small enough for that size. In particular the first array has this plaquette bound and all relative $D_e$ satisfy this bound.
3. For a smaller box of side $s=b^\xi$ with fixed sufficiently small $\xi>0$ and deterministic coefficients $c_x$, the transported sum bound (1) of [the local sum calculation](../04-Wilson-RG/YM4_RG_Local_Sums.md) holds with $s$ as the spatial size and $s^{3/40}$ in the first term. It applies also to **arbitrarily clipped** covariant inputs bounded by one, including functions of the two computations in these auxiliary frames. In the second term one may use $C b^C j^{-1/8}(1+\log j)^C$ in place of $s^C j^{-1/8}(1+\log j)^C$. The comparison only requires that the box with its bounded stencil margins fit the chart.

Here and below the auxiliary frame at a coarse site takes the first output into the frame of the true grid. If the input is already put in its true frames, take the polar part of $\operatorname{avg}_x\Gamma_x P_x^0$, with $\Gamma_x$ the nested path of the spatial estimate, inserting the input rotations on $P_x^0$. When this is singular one can use the incoming auxiliary gauge at the central site. This makes the choice equivariant under changes of true frames. Use this same alignment on the second field after the relative comparison (3). All these auxiliary rotations are excluded from the eventual witness events. In the local sum proof the skew matrix representation now carries the conjugation action of $\operatorname{Ad}G$. It has no invariant vector: the complexified adjoint representation is irreducible by simplicity of the complexified Lie algebra, hence a real commuting matrix is scalar, and a skew scalar vanishes. This is the only change to the centring step in that argument.

### Verification on the large and small periods

First consider enough available space for the local sum bound at size $B_j$. The proof of the individual estimate (1) in the spatial bridge applies with the following modifications. For each of the two fields measured in the common auxiliary frames use
$$
        E_e^a=e(W^a_e(\pi V_j(e))^{-1}),
$$
where both arrays are now in these frames. The elementary identity $2e(W)^2=d-\|W\|_{\rm HS}^2+\|1-W\|_{\rm HS}^2$ shows that on a true patch of smallness $\lambda$ the energy of the pair in (6) is at most $C\sum_{a,e}(E_e^a)^2+C b^C\lambda^2$. The error matrices used in the sum bound are $\operatorname{skew}(W^a_e(\pi V_j(e))^{-1})$, of norm at most $C E_e^a$. Formula (6) with connectors gives exactly (2) of the spatial estimate for both arrays. Indeed the linear term of $\operatorname{skew} W^a_e$ is the true log link plus the indicated error matrix up to $C((E_e^a)^2+\lambda^2)$, also for contractions by the identity just given. On $\mathcal E>c b$ one can charge the bounded output distance directly to $C b^{-1}\sum (E_e^a)^2+C b^C\lambda^2$. For smaller energy the output is orthogonal and $E_e^a$ there agrees with chord distance up to a fixed factor.

It follows by precisely the plane sum, fresh-step telescoping (5) and rare-edge packing used in (5) of the bridge that, writing $t_j=\max_a\sup_e\|E_e^a\|_p$, for each fixed even $p\ge8$ and $t_j\le j^{-\gamma/16}$,
$$
            t_l\le B_j^{-1/4} t_j+C_p B_j^{1/10}/\sqrt{X_j}.      \tag{9}
$$
The smallness powers in this estimate are uniform in the moment order. To check the start, near the initial bridge all the $W_k$ are within $B_k^{1/10}/\sqrt{X_k}$ in fixed moments of the true finer links in their comparison frames. On the polynomial $b_0$-box they are within $k^{-1/16}$ of identity in suitable common frames except with arbitrarily high inverse powers, by the original bounds with increased moment. The first block bases after auxiliary alignment therefore differ from identity by at most $b_0^C$ times the maximum discrepancy from the flat configuration there, by the smooth projection proof of (5). This applies also to the polar changes at the chosen central sites. Comparing the anchored paths in the initial $\theta$ with the true $V_k$ paths costs a polynomial in $b_0$ times the individual errors by telescoping. Thus (4) of the bridge gives $t_{j_0}\le C_p b_0^{-1/8}$ after reducing $\gamma$. All output matrices there are orthogonal except with arbitrarily small polynomial probability. This suffices to start (9). It proves the same individual bound as in the bridge on all later grids in the indicated range. The chance that an output is nonorthogonal is bounded by the chance that the two input blocks are outside the small neighbourhood for (6). The high moments and the polynomial count make this smaller than every inverse power.

For the available space in the local sum argument, there exists a **fixed** $A_*>1$ such that for spatial size $B$ the proof works with analysis radius $B^{A_*}$ whenever the period is at least a sufficiently large multiple of that radius in the current units, and $B=i^\theta$ with $\theta$ sufficiently small. Here $i$ in this observation is the current mesh index. To see this, in the local sum proof the only inverse powers of the analysis radius $r$ needed before multiplying by the fixed polynomial counts are $r^{-1/2}P_i$ from removing the smooth curl and $B^C r^6 P_i/\sqrt{X_i}$ from the chart expansion. The counts to be absorbed in the rotation comparison concern the number of entries, copies and norms on the good set, without a power depending on the moment order. Choose $A_*$ to absorb these counts first and then $\theta$ small for the second error. On moments one only needs the multiplier for the differential inequality to tend to zero before applying the moment estimate. All uses for the law of the smaller boxes in that proof remain valid. The comparison of the local history laws works also on this torus. When its grid counts exceed the fixed polynomial enlargements in that argument, use the existing sparse-region proof. Otherwise require that entire grid to be regular at that step, at a cost smaller than every inverse power by the one-plaquette comparison and the polynomial count. Then all compulsory terms are absent, and the finite correction and its frozen-chart bounds cost a polynomial times an exponential in the period in current units. The needed periods tend to infinity by a fixed power. The small comparison cells of logarithmic side still fit. To see the same point for the reverse steps beyond polynomial ratios, either the global reverse bound applies or the current polynomial grid fits inside the margin, in which case the complete-grid regular estimate applies. Only a fixed polynomial in a mesh index and the actual period upper count $e^{C i}$ enter these proofs. All stops and pressure subtractions are at compatible counts. This justifies the uniform use down to these periods.

In particular conclusion 3 holds on the smallest stated torus by taking $\xi A_*<\sigma/4$. To prove 1 and 2 there, stop (9) a fixed number $q_0>A_*+5$ of jumps from the desired level. At that preceding level the period is larger than the required $B^{A_*}$ in its own units by the product of the jump ratios, and the size condition for (9) holds throughout the preceding, finer steps. The ratios of the available counts grow geometrically towards finer scales while the required spatial sizes grow only by a power of the mesh index. The starting bridge and its first construction have the needed room since $j\le k/2+O(\log k)$ and the remaining distance to $k$ is linear in $k$. For the last $q_0$ jumps use the deterministic smooth bound of (5) around the trivial pair and the analogous bound for the oriented individual output, or (6) with the absolute first sum of its weights. This loses only a fixed power of $b$ on true patches and incoming errors, since $q_0$ is fixed independently of $\delta$. Choose $\delta$ sufficiently small for these powers and all fixed enlarged box sizes. The high moments at the preceding level, the true small-plaquette bounds and union over the polynomial subtrees prove 1 and 2, including equality of the output singular values to one. This argument needs only stencils contained in the chosen period. The local path and alignment choices at the sphere can be copied to a lift of the observation box on a short torus. If specifying the rest of the geometry, extend the bounded-slope graph in these charts across the torus, with a parallel return at a fixed fraction of the period away from the cell. The bounds use only the local path lengths, the available-bank margins and the bounded number of sites of a layer per parameter column. No periodicity of a sphere is used.


## Witnesses away from a finer location

Take one edge of a common output with input index $j$ in $\sqrt k\le j\le k/2$, ratio $b\asymp j^\delta$, and let $E$ be its pair of blocks of incoming sites and edges with the common face. A fixed enlargement is allowed. Put $\eta=b^{-H_0}$ with $H_0>2C_1+10$ fixed, where $C_1$ is from (5). Use $s$ a rounded power comparable to $b^\xi$, with $\xi>0$ as above, decreased if needed so that $\xi<\sigma/10$. The following implication concerns arbitrary actual values in the two computations, with no reference to $V_j$.

Call the edge exceptional if
$$
           D_{\rm new}> b^{-\alpha}\max_{e\in E}D_e+e^{-k^2/2},
                      \qquad \alpha=\xi/5 .                        \tag{10}
$$
Fix any point $p$ on the spatial section within a sufficiently large fixed multiple of $b a_j$ of the edge. We will cover this event by a polynomial number of local events, each having a support cell disjoint from a small neighbourhood of $p$, and each costing an arbitrary inverse power in the shortened chessboard norm. The cells are four-dimensional, with the readings themselves on the spatial section. Their sides will be compatible powers of $L$ times the initial mesh. Their distances to $p$ and diameters are measured on the microscopic torus. Constants denoted by $C$ may increase by fixed factors.

### Failure of a common chart

Take a fixed number $J_*$ of preceding jumps, in the direction of finer grids, sufficiently large in terms of $H_0$. Write $u$ for the index at their beginning in the direction of averaging, so $u>j$. All these ratios are comparable with $b$ at late $j$. In a deterministic enlarged spatial box, of side $C b a_j$ with an additional fixed margin for all required subtrees, remove the box about $p$ of radius $C_2 b^\sigma a_u$, with $C_2$ large. At scale $u$ on the rest require:
* both arrays orthogonal and $D_e\le b^{-H_1}$;
* all elementary plaquettes of the first array within $b^{-H_1}$ of identity.

Here $H_1$ is a sufficiently large fixed constant after $J_*$ is chosen. Failure requires just one edge or plaquette in the indicated exterior. Each event uses only a fixed-radius neighbourhood in $u$ units and hence fits, with margin, inside a four-dimensional cell of side comparable with $b^\sigma a_u$ at distance at least $c b^\sigma a_u$ from $p$. Enlargements for the microscopic stencil are included. The number of choices is polynomial in $b$ since $J_*$ is fixed. The probability on twice such a cell is smaller than every inverse power of $j$ by 1 and 2 of the preceding section. This estimate is for the actual local algorithm in the chart of a lift of the cell. The physical hole in the original spatial reconstruction and the auxiliary excluded box about $p$ in this argument are distinct.

If these requirements hold, **irrespective of all data inside the excluded box**, the two aligned arrays admit common frames on $E$ at index $j$ with orthogonal links within $\eta$ of identity. We give the deterministic details. At scale $u$ choose frames on the exterior of the removed box to put the first array near identity. This is possible with a polynomial loss in $b$, since every edge return to a tree in this three-dimensional cubical annulus has a filling by a polynomial number of exterior plaquettes. For an explicit construction centre a somewhat larger cube on $p$, with the same requirements on its exterior, and use integer-centred nested cube boundaries. The graph outside the inner cube is radially retractable to its boundary by clamping the three coordinates to the next smaller centred cube one unit at a time. A single edge and its clamped image, with the two connecting paths moving the coordinates in fixed order, are joined by a bounded number of plaquettes on the two adjacent cubical layers. They lie in a fixed-radius box about the original edge, in the closed region outside the inner cube; at the innermost layer one may use an additional fixed margin by enlarging the ignored box first. On the final cube surface each simple edge loop bounds a portion of the tiled surface with at most the total number of tiles, and a walk splits into at most its length many simple loops by cutting at repeated vertices. Thus the number of tiles is polynomial. Noncommuting products are controlled by adding chord lengths under successive conjugations and inversions. A tree of polynomial length therefore gives common small frames using also the assumed $D_e$ bound. Use arbitrary frames on the omitted sites.

In the first step from $u$, at most $C b^{3\sigma}$ edges are completely arbitrary in the affected block pairs. The remaining errors are bounded by $b^{C(J_*)-H_1}$, with the exponent independent of $H_1$. By (8) the affected outputs are orthogonal and within $b^{-3/4}$ of identity at late $b$. There are only a fixed number of them since the ignored box has side $o(b)$ in that grid. Both arrays are in the same output frames after the prescribed comparison: in verifying (6) one chooses the first basis orientation and uses (3) for the second. All other edges retain an arbitrarily small inverse power by taking $H_1$ large. After this first step the exceptional region stays in a bounded number of sites, since every subsequent step has range a fixed multiple of its output spacing. If its current errors are at most $b^{-a}$ with $a\ge 3/4$, (8) gives on its successors at most
$$
        C(b^{-2-a}+b^{-1-2a})+\text{the regular exterior error}.
$$
In particular the exponent can be increased by $1/2$ at each step up to $H_0+1$, paying the fixed comparison of the ratios. The regular exterior error loses at most a fixed power per step. Taking $J_*>2H_0+6$, then $H_1$ sufficiently large, and then $\delta$ sufficiently small for 2 above proves the assertion. We may take all the arrays and frames on a spare enlargement of $E$. This is the point that prevents one nested region from being counted at many scales.

### Failure of averaging on a common chart

Assume the joint small frames on the pair. If (10) occurs, choose a dyadic $t$ between $e^{-k^2}$ and a fixed bound such that
$$
                 \max_{f\in E}D_f\le t\le 2\max_{f\in E}D_f.
$$
This is possible for late cutoffs by (4) and (10), allowing a fixed factor at the last dyadic endpoint. There are $O(1+k^2)$ choices, polynomial in $j$ on the specified index range. Define a covariant bounded input on the pair by
$$
     a_f(t)=t^{-1}1_{D_f\le t}
            \operatorname{skew}(\theta_xW^1_f\theta_y^{\rm t}(W_f^0)^{\rm t})
                       \qquad(f=xy).
$$
It has norm at most one even without orthogonality, since the first array times its own transpose is symmetric. It vanishes where the aligned link difference is zero. In the common frames the sum with the weights of $T_b^3$ must have norm at least $c b^{-\alpha}$ by (5). The clipping is important for applying the probability estimates uniformly even when the incoming discrepancy is exponentially small.

Delete from this sum all sites at distance at most $C_2 b^\sigma$ from $p$ in the $j$ units, at cost $C b^{-2+3\sigma}$ by the support weights. Partition the rest into subboxes of side comparable with $s=b^\xi$, intersecting the deterministic remainder with each subbox. By the bounded thickness of the support at the sphere, at most $C (b/s)^2$ such boxes can contribute, and each has at most $C s^2$ candidate sites. The sphere count follows also by covering the portion in a box of side $b$ by a fixed number of bounded-slope graphs. Some box must have a partial weighted sum in these frames of norm at least
$$
                            c b^{-\alpha}(s/b)^2 .                 \tag{11}
$$
To make this witness depend only on the small box, take a root and a coordinate tree inside its rectangular intersection with the two-block rectangle (the intersection before deleting sites near $p$). Use the first array there as orthogonal transports if all those links are orthogonal; otherwise declare this witness absent. The paths can be taken within the rectangle of original weak frames. In the latter frames each such return differs from a common rotation by at most $C s\eta$. The change in the norm of the selected sum is at most $C s\eta\,s^2/b^2$. Hence decreasing $c$ in (11) gives a witness using just these transported values. The clipping comparison uses the first site's rotation on the skew matrix. The subbox and every earlier stencil for these calculations have a fixed margin in a cell of side comparable to $b^\sigma a_j$, at distance at least $c b^\sigma a_j$ from $p$. Boxes meeting the cutoff boundary still have this margin by the choice of $C_2$.

On the short comparison cube pass to the auxiliary true frames in estimating the probability of (11). By 1 above and the ordinary weak-field bounds, the first-array transports there differ from the true transports by $O(s j^{-1/32})$ in the good part, with arbitrarily high inverse powers on the exception. This error in the weighted sum is negligible relative to (11). The clipped matrix in the auxiliary frames is a bounded local history reading transforming by conjugation of the starting frame. Conclusion 3 on the small period, with the second weight norm at most $C s/b^2$, bounds its transported sum in $p_0$-norm by
$$
            C_{p_0} b^{-2}s^{1+3/40}
                       +C_{p_0} b^{C} j^{-1/8}(1+\log j)^C
                       +O_q(j^{-q})
$$
for every fixed even $p_0$. In comparison to (11) the first term gains $b^{-(1-3/40)\xi+\alpha}$, a fixed inverse power. The second is smaller by choice of $\delta$. The local sum proof allows an indicator at an arbitrary deterministic threshold; there is no derivative of the clipping and the bound uses the supremum one. Increase $p_0$ and $q$ first. Thus each of the polynomially many witnesses has probability smaller than any chosen power on the short period. This completes the witness alternatives for (10).


## The mixed count

We give the counting details for events on distinct scales. Use open microscopic cells of sides compatible powers $L^h h_K$ and a common microscopic offset, where $h_K$ is the microscopic spacing. The period divided by each cell side is even as on the ordinary comparison periods. On disjoint cells of possibly different sizes from this nested grid,
$$
        \mathbb E_\mu\prod_\lambda F_\lambda
                             \le\prod_\lambda \|F_\lambda\|_{{\rm cb},\lambda}
                                                                    \tag{12}
$$
for nonnegative bounded functions of strictly interior bonds. The right side uses the root of the fully reflected product in the original period separately at each cell's own size. Here is a derivation. At one size allow different functions on every cell, pulling each back to the reference cell by the prescribed parity reflections. For one coordinate direction normalise every distinct slice function by its full reflection norm in that direction (first add a positive constant). Consider all sequences of these normalised functions and choose one maximising the integral. By reflection Cauchy–Schwarz both its reflected halves are maximisers. A longest constant run can be doubled up to the whole length by a reflection at an endpoint retaining the half containing the run, or taking a half already constant. Thus a constant sequence attains the maximum, which equals one. Remove the positive constant by passage to the limit. Applying this in successive directions gives the mixed ordinary chessboard inequality, as in [the reflection proof of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L230). For different sizes use that inequality on the largest tiling with the product of all smaller functions inside each as one entry. In the full reflection norm of such a product, its reflected copies form disjoint entries on the next tiling. Apply the same bound there. The number of copies of each contained factor cancels the root from the larger tiling. Translations and reflections by grid faces preserve the corresponding chessboard norms. Descend through the finite list of sizes. This proves (12).

For each prescribed witness first integrate the independent initial seeds inside its support. Disjoint supports use disjoint seeds. This gives a function between zero and one of the microscopic cell. By [shortening in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L738) its chessboard norm on that scale is at most
$$
       \exp(C(1+\log j))
            \big(\mathbb P_{\rm twice\ cell}(\text{witness})\big)^{1/16}.
$$
Keep only one factor on the shortened cube. The pressure term follows by stopping both cubes with the same number of straight steps at spacing comparable with the cell side, leaving sufficiently many but bounded sites on the short cube. The common extensive term cancels and the reduced log masses per site cost $C(1+\log j)$ by [the pressure estimate](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube). Both indices $u,j$ and the chosen stop differ by $O(\log j)$ at most. The orientation of an individual copy and the subgrid positions may be carried on the short cube. One can translate the entire cube by a microscopic translation to use the indicated reached phase. Increasing the individual moment bounds gives $j^{-q}$ for any fixed $q$ on the right of (12).

Fix a descending chain of dependencies from an output site back to one fine edge, picking at each jump an edge of its two blocks including the common face. Let $p$ be a fine endpoint of the chain. The physical distance to $p$ of each such pair is at most $C b a_j$ by geometric summation. For any specified subset of $r$ exceptional jumps in the central range select at least $r/(J_*+5)$ of them separated by $J_*+5$ jumps (greedy selection suffices). For each retained jump choose one of its witnesses with this same excluded point $p$. Each support is within distance $C b a_j$ of $p$ but at least $c b^\sigma a_u$ away, including its cell size on making $C_2$ large. All supports and enclosing cells of the finer chosen jumps are inside that latter distance for late $k$ by the spare jumps. Thus the witnesses are disjoint even when the unmodified dependencies are nested.

For clarity about the grid offset in (12), first choose only the supports and nominal compatible sizes, leaving fixed slack in each cell. A uniformly shifted nested grid puts any given support strictly in a cell of its size with probability bounded below by a numerical constant, since the supports are a small fixed fraction of the side, also in time. Thus for the prescribed list there exists a single offset putting a fixed positive fraction of them inside such cells. Keep that fraction. Their cells are still disjoint by the separation. This offset and subfamily are chosen from deterministic support specifications before evaluating any fields. There is no summation over offsets. Apply (12) to this subfamily. Summing over the polynomially many possible witnesses per retained jump and increasing $q$ beforehand proves, for each fixed $q'$,
$$
 \mathbb P_\mu(\text{the specified }r\text{ jumps on the chain are exceptional})
                                                        \le k^{-q'r}. \tag{13}
$$
Here we used $j\ge\sqrt k$ and all fixed fractions were absorbed in the exponent. The same estimate after tilting costs only the upper density bound at the final event.

### Completion of the count

In the central range the sum of $\log b$ over jumps is at least $c k$ by the grid ratios and the interval of mesh indices. Each such jump has $\log b$ between fixed positive multiples of $\log k$. The number of chains in the period is at most $e^{C k}$: the number of endpoints is bounded by the full spatial period count, and the number of choices at each jump is at most $C b^3$, with the log ratios summing to $O(k)$. The number of subsets of jumps is within the same exponential allowance. Consequently, for any fixed small $\lambda>0$ and any fixed $q_1$, except with probability at most $e^{-q_1 k}$ each chain has fewer than $\lambda k/\log k$ exceptional jumps in this range, by (13) with $q'$ sufficiently large.

On every nonexceptional jump use (10) with the reverse inequality and choose an incoming edge attaining the maximum. On an exceptional one use (4). The product of the factors over this range is at most
$$
                 \exp(-c\alpha k+C(C_0+\alpha)\lambda k).
$$
Choose $\lambda$ sufficiently small. The additive terms of (10) cost at most $k e^{-k^2/2+Ck}$. The incoming errors at the fine end of the range are bounded by the diameter without any agreement assumption. From the coarse end, near $\sqrt k$, down to the target when it is smaller, use just (4), losing at most $e^{C\sqrt k}$. For a target above $\sqrt k$ but $o(k)$ use the same argument on the truncated central range. This proves (1).

Finally one may take independent Haar orthogonal gauges at the measured output sites and smooth each matrix by an ordinary smooth radial bump of radius $e^{-ck/2}$ in its matrix space. The site gauges allow comparison in the $\theta$ frames without giving those rotations to the estimator. At fixed paired inputs a translated bump changes in first norm by at most $C e^{ck/2}D_e$. Sum on the success event over at most $\exp(C i)$ links, and charge the failure probability separately. This proves the asserted full-array simulation, also jointly with any function of the original field. Bounded orbit readings with Lipschitz constants $\exp(o(k))$ in the sum of coordinate distances require no smoothing.

The history argument suppresses the **accumulated effect** of the irregular comparisons. It does not require the absence of exceptional cells on the whole surface. The number of steps, the bounded response (4) on an entirely irregular pair, and the smallness of a sparse disturbance in (8) are all used. A per-cell absolute probability estimate without (13) would leave the volume problem in the earlier spatial comparison.
