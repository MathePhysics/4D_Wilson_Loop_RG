# The same charged test in both transfer directions

24 December 2026 · [Plan](FIXED_VOLUME_CHARGED_PLAN.md) · [Detailed recheck of Sections 4 and 7](FIXED_VOLUME_CHARGED_RECHECK.md) · [Geometry and notation](FIXED_VOLUME_WINDING_TEST.md)

This version changes the auxiliary tests in (W3). All integrals are of the original periodic Wilson links with the indicated insertions. The assertion about the original distribution at the end concerns the closed flux. No estimate comparing two open lines divided by a small perimeter factor is used.

## 1. One restriction for all cuts

Use $x=1,y=2$ and direction zero of length $lR$. Put $a=R/(2L^j)$ and $N=R/a$. Take $p=2,s=1,b=6a$ as in the buffered comparison. Work first at fixed $j,l$, at sufficiently fine cutoff. Use additive notation for the kernel $\Gamma$ of the universal cover. Use a unitary irreducible representation of the cover of dimension $d$ with central character $\chi$ on $\Gamma$. Such a representation exists for every $\chi$ by decomposing the nonzero $\chi$-isotypic subspace of the regular representation under the finite central translations.

Choose $k_*$ by [M1 and M2](FIXED_VOLUME_FLUX.md#2-uniform-sparsity-at-the-microscopic-scale). Tile by closed cubes of side $B$ fine spacings with corners on the $B$ grid, $B$ a fixed large power of $L$. Insert

$$
 E=\prod_Q 1_{\{\#\text{ marked plaquettes in }Q<k_*\}},
 \qquad Z_E=\int E\,d\mu,\qquad \langle f\rangle_E=Z_E^{-1}\int Ef\,d\mu
$$

with $\mu$ the unnormalised measure. Boundary faces can be counted in several cubes. Every plaquette belongs to a cube. The probability of rejection tends to zero by M2 for fixed $B$, including on the small comparison cubes below. The product splits over the two sides of any dividing plane of the grid, and reflections there preserve the law. Include independent uniform real site labels with product probability. Share the labels on the face just as for tangential links.

Here is the order of the constants. Use the [bounded box argument](FIXED_VOLUME_FLUX.md#3-repair-and-restriction-to-a-face) with count $k=3^4 k_*+1$. First bound the components of the dual current of $dz$, then the face solutions of (M3), then the interval fillings, then primitives of differences. At each stage the required range is finite. Indeed for data supported within $r$ of marks, group marks at distance $2r+10$. A connected exploration of $k+1$ marks would lie in a box of radius $(k+1)(2r+10)$, so each component has at most $k$ marks. A filling in its bounding box has range at most $10(k+1)(r+10)$ from a mark. Include the determining ranges in the next enlargement. Choose the final checking radius $D$ larger than all these bounds, then $B>10D$. Each $D$-box now meets at most $3^4$ tiles. Thus all assertions hold on **every** accepted configuration up to null ties in nearest-centre readings.

Use $c^0_{\rm bulk}$ for the four-dimensional component filling without faces. For each coordinate $i$ define $c^{[i]}$ by solving (M3) on **every** $i$-face of the $B$ grid first. Solve separately on connected sets of allowed variables, joining variables appearing in one equation. Existence follows by restricting the bulk filling and removing the closed components as in (M3). Extend the face values by zero. Subtract their coboundary from $dz$. The residual is dual to a closed one-chain on the inner grid of each interval since the normal edges through its ends are zero. Fill each component in its box intersected with this grid and add back the face values. This gives $dc^{[i]}=dz$. Any two of these corrections, including the bulk one, differ by $d\alpha$ with a locally determined $\alpha$. Fill the dual two-cycle of each difference component by a three-chain in its box. These arguments work also for finite noncyclic $\Gamma$.

For specificity, order cells in each finite problem by their sorted vertex labels, orienting by the least labelled vertex and its ordered adjacent vertices in the cell. Use an independent random order of $\Gamma$ at that vertex for the coefficients, and take the first solution in the resulting order. Use separate label families for the different operations, and the same families on translations. Use primal cells for the variables including those dualised for filling. Choices are equivariant under grid reflections and translations, and their joint law under negation of the data is the negation of their law by transporting each random order. In particular a reflection fixing a face fixes its face choice. Use zero on empty problems. Explorations can be stopped at the fixed bounds with arbitrary local defaults on failure. Face readings see only the face. An interval uses only its own data and its two faces. On the support of the integral no default is needed. The bulk and face rules use only marks, $dz$ and labels and so are independent of link lifts.

## 2. Exact identities

For a ribbon $\Sigma$ use the lifted traces oriented by $\partial\Sigma$ and the phase

$$
 \chi\big(-\langle z-c^{[y]},\Sigma\rangle\big).
 \tag{T1}
$$

Include the trace divisor $d$ for each rectangle and no trace divisor for a winding circuit. Place the corners and winding paths on the $a$ grid. The Wilson factors with half weights on boundary plaquettes and the tile factors give the interval kernels with common face Haar and label law. On a fixed face choose the same measurable lift of each oriented link, with the reverse the inverse. The adjoint reflects the interval and conjugates the observation. On a reflected $y$ interval this reverses the ribbon orientation twice, so adjacent factors give precisely (T1) on the union. The neutral kernel $T$ is self-adjoint. Its even powers agree with those of $|T|$, and $\operatorname{Tr}|T|^N=Z_E$. The end factors $T^h$ in the trace argument can be taken as $|T|^h$ since only $T^{2h}$ and even residual powers enter the closed words. The kernels are Hilbert–Schmidt at each finite cutoff by boundedness on probability spaces.

For the second cut take $c^{[x]}-c^{[y]}=d\alpha$. On the portion $\Sigma_m$ between the two interior transition planes use $z-c^{[x]}$ and multiply the result by

$$
                 \chi(-\langle\alpha,\partial\Sigma_m\rangle).
$$

This is the sign for (T1), since $z-c^{[y]}=z-c^{[x]}+d\alpha$. Put each circulation into its own end interval of width $2a$. Choose a plane between $a/3$ and $2a/3$ from the circuit towards the gap, rounding on the fine grid and reflecting this choice with the interval. Its local readings fit strictly inside. The middle gap is tiled by $x$ intervals with the $x$ rule. This proves equality of the two expressions for $P$ on the support of $E$. In each reflected end norm the same argument applies to the reflected transition plane and the new gap of length $2sa$. Indeed the reflected primitive is exactly the reading on the reflected field. Consequently **both** $H_i$ are products of $k'=N/(2L)$ pairs with (T1), with circuit separation $4a$ inside a pair and $(2L-4)a$ between pairs. There is no extra line at a transition plane. The $y$ norm $H$ has $k=N/(2L)$ rectangles of size $6a$ by $2a$.

With all quantities normalised by $Z_E$, [W1 and W3](FIXED_VOLUME_WINDING_TEST.md#putting-the-boundary-terms-inside-time-intervals) now give exactly

$$
 F\le H^{1/k}P^{2/N},\qquad
 P\le (H_1H_2)^{1/(2k')} C_x^{2/N},\qquad
 C_x=\langle\chi(m_{12})\rangle_E .
 \tag{T2}
$$

The last equality uses all $x$ intervals around the torus. The sign convention can conjugate this expectation, which is real and nonnegative by the trace. Here $m_{12}$ is the period of $z-c^{[x]}$, equal to that of every other correction above. The original bounded flux expectation differs by at most $2\Pr(E=0)$ plus twice the probability of disagreement with the original face convention on accepted fields. The latter tends to zero by (M2) and the bounded support comparison. This is the only removal of the indicator needed in (T2).

## 3. Removing twists before integrating marked paths

Write $I_{u,v}(A\theta B')$ for the unnormalised restricted integral in one prescribed six-period class. The reflection $\theta$ includes complex conjugation. The two observations are functions of their respective halves. Here $u\in\Gamma^3$ lists periods involving the cut direction $i$ and $v$ lists the tangential periods. Compute the periods with $c^{[i]}$. The tangential label is a function of the common boundary by the face rule. For each transverse coordinate circle take the half rectangle from one boundary to the other times that circle at fixed other coordinates. Its integral of $z-c^{[i]}$ gives one component of a half label $r$. With common lifts at the boundaries the two half labels subtract to give $u$.

At fixed boundary data $\eta$, let $a_r(\eta)$ be the integral of $A$ over the first half at label $r$, including its tile factors. Define $b_r$ similarly for $B'$ pulled back to the first half. Split boundary action weights equally. All pairs of halves with nonzero weights give accepted fields, so the interval and face formulae hold for every such pair almost surely. Boundary data admitting no half contribute zero. Hence

$$
 I_{u,v}(A\theta B')=\int 1_{\{v(\eta)=v\}}
     \sum_r a_r(\eta)\overline{b_{r-u}(\eta)}\,d\eta ,
 \qquad
 |I_{u,v}(A\theta B')|^2
 \le I_{0,v}(A\theta A)\,I_{0,v}(B'\theta B').
 \tag{T3}
$$

The shift acts unitarily on the counting space. The derivation uses the actual half integrals, so it tolerates arbitrarily large numerical divisors. Repeat in directions $0,3,x$. Each previous zero stays zero, whether it is transverse or tangential to the next cut. Every two-plane involves at least one of these three directions. Therefore each class integral in modulus is bounded by the maximum of the resulting **zero-class** integrals in modulus. The sum costs at most $|\Gamma|^6$. With empty insertions this also proves exact domination by the zero class on these grids.

For a product reflected over an even array of cells with all paths in the interiors, choose opposite cell boundaries. Each double is still an array with the same number of tests. For $H,H_i$ after shortening direction zero to $R$, keep the two copies away from the cuts in directions zero and 3. The $x$ support of $H$ has width $6a$ and fits in the interior of one half with a margin of several $a$. Its double gives two separated arrays or the empty product. For $H_i$ the $x$ positions have residues $0,4a$ up to common translation modulo $2La$. Choose opposite cuts with residues $a\lfloor(L+4)/2\rfloor$ and $a(L+\lfloor(L+4)/2\rfloor)$. The half period is an odd multiple of $La$. Both cuts miss every line by several $a$ for the large $L$ here. Each winding pair fits on one side, since the cuts are in the outer gaps. Use the reading (T1) with its fixed microscopic enlargement, which fits in these margins for fine cutoff. Reflections of the pairs still carry (T1). No cut in direction $y$ is required.

## 4. A local insertion on the untwisted cover

Write $\widetilde G$ for the cover. Apply [L1](FIXED_VOLUME_SECTOR_LIFT.md#2-counting-lifts) at fixed labels using $E$ and $c^0_{\rm bulk}$. The proof counts the same $|Z^1|$ lifts for every accepted zero-class field. In the resulting integral $z=c^0_{\rm bulk}$. Choose the local primitive $d\xi=c^{[y]}-c^0_{\rm bulk}$ by Section 1. Then (T1) becomes exactly

$$
 \chi(\langle \xi,\partial\Sigma\rangle),\qquad
 V_e\longmapsto \chi(\xi_e)\rho(V_e)
 \tag{T4}
$$

in the matrix products, using inverses on reversed edges. This also holds for the two winding traces. Thus the only marked change is confined to individual edges, independently of the area between paths. Use one common set of labels for all occurrences. In the integral divided by $Z_E$ the scalar prefactor is just the probability of the zero class, at most one.

### First integration

Use the [lifted unmarked calculation](FIXED_VOLUME_WILSON_LIFT.md#4-the-first-integration-with-frozen-decisions). The change in the bulk choice preserves its support estimate. Add the tile indicators to the residual factors of modulus at most one. Any rejection has a marked witness. Choose the checking and frozen neighbourhoods to include whole tiles and the ranges of Section 1 before choosing the block $M=L^n$, divisible by $B$. Grid translations on the first output and signed coordinate symmetries preserve the scalar law. Thereafter the ordinary output symmetries suffice. Thus [the calibration](FIXED_VOLUME_COVER_COMPARISON.md#2-calibration) still uses one strength, with (T3) for the probability comparison on its probes. This uses no symmetry exchanging the marked direction with another axis.

Keep the bare old word and add its difference under (T4). The difference is the old matrix times $\chi(\sum_e\xi_e)-1$ with the sum over its oriented edges. The factor vanishes unless there is a mark in the fixed enlargement of the word. It is bounded by two. Put these differences into the contacting terms of [the actual substitution](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2982). In the straight aligned geometry the bins begin and end at retained sites, so no extra microscopic connector is needed. Equivalently a connector introduced for a change of frame is left undressed. Use the [two thresholds in the first integration](FIXED_VOLUME_CHARGED_RECHECK.md#1-a-polynomial-at-each-declaration). A mark forces either an output failure or a displacement of size at least $b_0/2$ within a fixed enlargement, where $b_0$ is the taper cutoff. A displacement just above $x^{-3/8}$ alone does not freeze the links. All arguments deciding the phase there are frozen. For a word with a witness include its entire fixed length in this enlargement. Thus its changed part has zero central reading, uses only the actual collar variables, and is unchanged on deleting a disjoint declaration. Uniform labels can be integrated there jointly with the bulk choice and the scalar indicators. They add no factor to an absolute bound.

Here are the costs in [A2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2097). At fixed $B,M$ a flag can witness at most $C_{B,M}$ such old slots by the bounded local multiplicity. Include all candidates at a flag and include each changed slot once in the [polynomial of the unique nearby declaration](FIXED_VOLUME_CHARGED_RECHECK.md#1-a-polynomial-at-each-declaration). The square-zero slot variables exclude repetitions. Even with slot weight $e^\mu$ and the degree weight $\alpha/g$, summing subsets costs at most

$$
 (1+C_{B,M}/g)^{C_{B,M}(n_B+n_{\rm cut})}
$$

per declaration, including fixed support weights. Here $x=g^{-2}$ denotes the strength in the integration estimates only. The log cost per flag is $O_{B,M}(1+\log x)$. The [marginal bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3033) retains $\exp(-c x n_B-c x^{1/4}n_{\rm cut})$. A fixed fraction pays this cost and the collar costs, retaining a positive failure price and the small factor for a nonempty declaration. One can perform the subset sum before the remaining contact sums by dropping exclusions between the two lists in the upper bound. A root at a changed slot has a witness in its fixed neighbourhood. The empty declaration has no such term. This proves the extra bound also at a prescribed root. There is no variation of the discontinuous factor in an active chart. The usual open polynomial covariance holds since $\xi$ is gauge invariant and only the endpoints of the matrix transform.

For clarity, at a fixed real microscopic field, if $\sigma_e$ denotes the old slot and $U_e,\Delta_e$ its bare matrix and change, then

$$
 1+\sigma_e(U_e+\Delta_e)
       =(1+\sigma_e U_e)(1+\sigma_e\Delta_e).
$$

This is in the disjoint slot algebra, by $\sigma_e^2=0$. It explains why the extra contact is an exact insertion even if a bare reading uses the same link, or the phase depends on the same labels as a scalar constraint. In the joint integral keep this equality before the label average. Do not average the two factors independently. The value of a changed reading on a partial declaration can be set by the frozen data whenever it has its witness there and set to zero otherwise. On the full selected family this is the precise difference since outside the collars all possible witnesses are excluded by the displacement tests. The extra occurrence entails no spatially extended test of the success of the correction.

### Subsequent steps and numerical factors

The new terms have now been integrated. The [marked iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3226) uses the same regular lift, degree and support bounds and the exact open covariance. The initial marked perturbation just estimated enters its ordinary error, with no change of the deterministic reference. The enlarged coefficient balls needed subsequently concern the output lists. At the first step the old matrices are fixed, and the same bound holds on multiplying the new occurrences by arbitrary bounded numerical coefficients. The [opposition involution](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1746) sends $z,dz,c,\xi$ to their negatives in law, with the orders transported as in Section 1. Thus the open identity scalars are real and unchanged on reversal. The one-bin and adjacent-pair factors are positive by their small deviations from one. This verifies where the finite central character enters that argument.

Use the cube of side $R$ in the zero class as the reference for the numerical divisions. Stop with mesh $a/A$, where $A$ is a sufficiently large power of $L$ from a fixed finite list, chosen by the cutoff residue for one initial $LM$ step and ordinary $M$ steps. All directed unit bins on the output mesh are aligned. At step $r$ of output spacing $h_r$ let $f_{r,t}$ be the one-bin factor in direction $t$ and $b_{r,t,t'}$ the ratio of the two-bin value to the two individual values. These are the [identity evaluations](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327) after earlier divisions. The evaluation depends only on the indicated preimage by selection of whole bins. By translation, reversal and axis reflections write $d_{r,t}=f_{r,t}b_{r,t,t}$ for $t=x,y$. Let $J_r$ be the product over the four turns of the ratios $b_{r,t,t'}/b_{r,t,t}$, with the appropriate signs of the directed axes. Put

$$
 u=\prod_r d_{r,y}^{a/h_r},\qquad
 v=\prod_r d_{r,x}^{6a/h_r} J_r^{1/2}.
 \tag{T5}
$$

Each outgoing straight adjacency was counted once and replaced at exactly the turns. A straight cycle includes the closing adjacency. Thus the factors are $u^8v^2$, $(u^4v^2)^k$, $u^{2N}$ and $u^{2Nk'}$ for $F,H,P,H_i$ respectively. This is the [line and corner formula](FIXED_VOLUME_WINDING_RENORMALISATION.md#1-substitution-in-the-inequality) with the actual open coefficients of (T4). There is no identification of these numerical coefficients with those for a representation descending to $G$.

## 5. Reflected arrays

Write hats for division by (T5), and $p_E$ for log restricted mass per physical volume. For an array $Y$ of type $\widehat H$ or $\widehat H_i$, regard the entire product as a single observation in one interval of length $R/2$ in direction zero. Translate it to a point of the $a$ grid near the middle. Apply trace Hölder on $2l$ intervals and shorten the unnormalised repeated word to two intervals by monotonicity of Schatten norms. This gives

$$
 |\langle Y\rangle_{E,l}|
 \le \exp\{(R^4/2)(p_E(R)-p_E(lR,R,R,R))\}
       \langle Y\theta_0Y\rangle_{E,1}^{1/2}.
 \tag{T6}
$$

Here $p_E(R)$ is the cube pressure. The exponent has cutoff upper limit at most $\tfrac12\limsup_K\log F_K(R)$ uniformly in the fixed integer $l$. Indeed $E$ costs $o(1)$ in log mass for each fixed geometry. For the original mass the difference times $R^4$ is $\log F_K(R)-l^{-1}\log F_K(lR)$ by the [original transfer trace](FIXED_VOLUME_GAP.md#1-only-a-pressure-difference-is-needed).

Apply (T3) to the product on the right. On the fixed cube each resulting zero-class product is covered by Section 4. At fixed $j$ the strength is bounded above as the cutoff is removed, with finitely many terminal grids. The [absolute terminal bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1289) is finite since the number of terminal slots and sites is bounded. The scalar mass lower bound follows by the same ball at identity. Include the fixed powers of $d$ for the unnormalised traces. Thus for some $D_j\ge1$ independent of $l$,

$$
   \limsup_K\max(\widehat H,\widehat H_1,\widehat H_2)\le D_j .
 \tag{T7}
$$

## 6. Pressure cost on a shrinking cube

Use $X$ for the final strength at mesh $a/A$. At fixed $j$ it is bounded in the cutoff limit. As $j$ then increases the minimum strength up to that stop tends to infinity by calibration. Also $X=O(1+j)$ in the cutoff upper limit, by continuing the scalar calculation on the reference cube to a fixed coarser stop and using the [bounded increment](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2241). Put $h=\log(2+X)$, take a power $D$ of $L$ comparable to $h^2$, and take $m=(2L^q)^4$ comparable to $h$. Constants of comparison may depend on $L$. Let $b_*=Da$ and $P_*=m^{1/4} b_*$. For large $j$ these are compatible cell and cube sizes, $P_*<R$. At fixed $j$ there are only finitely many choices in the cutoff tail.

We need the following bound with constants independent of $j,l$ in the ordered limits,

$$
 b_*^4\{p_E(P_*)-p_E(lR,R,R,R)\}
             \le C(1+h)/m+O_R(b_*^4)+o_K(1).
 \tag{T8}
$$

For the part from $R$ to $lR$ use (T6). Telescope from $P_*$ to $R$ by cubes of sides $S=L^i P_*$ and $LS$. For each pair run the **unmarked** calculation to a common mesh with the side of the first cube in a fixed finite range of large integer counts. Choose the mesh by residue and take the counts large enough even at $S=R/L$ for calibration. These stops are on the same straight history. For all large $j$ the first such stop is coarser than $a/A$ and at most $C(1+\log h)$ steps later. Subsequent stops are at most $C(1+\log h+i)$ steps from $a/A$. Hence their strengths are at most $X+C(1+\log h+i)$. The extensive constants cancel in $\log Z_E(S)-L^{-4}\log Z_E(LS)$. Indeed by (T3) and (L1) the switch to the zero-class lifted mass costs a common extensive term and a bounded remainder. By the [fixed-grid mass bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2249) the remaining difference is at most $C(1+h+\log(2+i))$. Multiply by $b_*^4/S^4=L^{-4i}/m$ and sum. This proves (T8) without any rate of matching the auxiliary strength to the original one.

## 7. A product of differences

Place the $6a$ by $4a$ rectangle near the centre of a $b_*$ cell with corners on the $a$ grid. Let $W$ denote its normalised trace with (T1) divided by $u^8v^2$. Its expectation is $\widehat F$. Apply [mixed reflection](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532) to $1-W$ in one cell and one elsewhere. All counts are even, including in direction zero. Shorten the fully reflected integral in each direction to the side $P_*$. The same Hölder proof works with the tile factors split over the cells. This gives

$$
 |1-\widehat F|\le e^{b_*^4(p_E(P_*)-p_E(lR,R,R,R))}
       \left\langle\prod_{\nu=1}^m(1-W_\nu)\right\rangle_{E,P_*}^{1/m}.
 \tag{T9}
$$

Apply (T3) **before** expanding the differences. In every resulting product there are $m$ rectangles, with separation at least $b_*/2$. It suffices to bound the absolute expectation in the normalised lifted zero class times $|\Gamma|^6$. The terminal side count is $m^{1/4}DA$ and the site count $V=m(DA)^4=O(h^9)$. Each rectangle has at most $20A$ terminal slots. The number of slots per rectangle is bounded independently of $h$.

**Changing the numerical factors.** Let $r_\nu$ be the divisor of the lifted rectangle computed on the small cube divided by its reference divisor from (T5). By [the period comparison for individual factors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397), with the common initial rule of Section 4, at an earlier output whose mesh is smaller than the final one by a factor $M^i$, at most $C A M^i$ factors enter per rectangle. The period there is $m^{1/4}DA M^i$. Hence

$$
 |\log r_\nu|\le C\sum_{i\ge0} A M^i e^{-c m^{1/4}DA M^i}
                 \le C'e^{-c'D}.
$$

In particular the extra numerical coefficient in every selection of rectangles is a product of the corresponding $r_\nu$. All earlier divisions restrict to that selection. The first-step period comparison uses identical lifted tile origins and the determining support enlarged in Section 4. A changed slot or tile cannot read across an unidentified seam unless its enlarged record reaches that seam on the lift.

**Discarded terminal fields.** Work after removing the common extensive factor. The empty reduced mass is at least $\exp[-CV(1+h)]$ by a product ball of radius $cX^{-1/2}$. The [absolute coefficient estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1289) bounds the cost of all ordinary and marked terms, including expansion of the differences, by $\exp(CV+Cm)$. If there are failures, extracting their mandatory variables gains at least $e^{-\lambda X}$ by the weighted norm. On passing fields with any plaquette distance above $X^{-1/4}$ the classical lower bound gains $e^{-c\sqrt X}$. Thus the combined relative loss is at most

$$
 \exp\{CV(1+h)+Cm-c\sqrt X\}.
$$

Its $m$-th root tends to zero. On the remaining fields use the actual positive scalar density for integration. No inverse mass bound will be applied to the next two errors.

**One rectangle on the retained fields.** Such a terminal connection is uniformly close up to gauge to some flat one, also on these growing cubes. To see this, gauge a coordinate tree starting from a corner, using ordered coordinate paths. Each remaining fundamental word differs from the identity or the corresponding single seam return by at most $C(m^{1/4}DA)^2 X^{-1/4}$. Indeed commute the coordinate steps into order, at a cost of one conjugate of a plaquette per interchange, and cancel inverse steps. With a seam crossing, compare with the straight return from the corner. The four returns commute up to the same bound by filling the coordinate squares. Compactness of $\widetilde G^4$ gives distance $o(1)$ to the closed set of commuting tuples, uniformly as this error vanishes. Put these commuting returns on the seams and identity elsewhere.

The [marked error bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3365) and its fixed norm iteration give distance $o(1)$ from the deterministic reference in incidence per slot. Indeed take the two marked repair radii fixed first, let the minimum strength tend to infinity, then increase the radii. The actual divisions and evaluated polynomials are independent of these radii by [the compensation identity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411). For one rectangle only a bounded number of slots enter. Its divided value $S_\nu$ on passing fields is obtained by exponentiating the log restricted to those slots and extracting the full cycle. The partition sum and its first derivative are bounded by constants depending only on the slot bound and the chart radii, as in [the single product estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3409). For the derivative take the common straight line in the product log chart about the flat field. A simultaneous maximum-norm displacement uses a single complex parameter, so there is no volume factor. The reference reads one on a flat field by cancellation on a contractible loop. Thus uniformly on these fields

$$
              \delta=\sup_\nu |1-r_\nu S_\nu|=o(1).
$$

**Terms meeting more than one rectangle.** At each such field take the marked logarithm with no failure labels and separate terms by the rectangles they meet. The terms meeting at least two have total absolute sum norm at most $Cm e^{-c D}$ since their connected supports span the separation in terminal units. The entire marked logarithm has sum norm at most $Cm$ by incidence. In the disjoint slot algebra, deleting the former terms before exponentiation therefore costs at most $Cm e^{-cD}e^{Cm}$ in sum norm. The linear functional extracting all selections of complete cycles with signs and the factors $r_\nu$ has norm at most $\prod_\nu(1+|r_\nu|)\le e^{Cm}$. Without the deleted terms the exponential is a product over rectangles, so its signed evaluation is exactly $\prod_\nu(1-r_\nu S_\nu)$. Integrating against the positive density and adding the discarded fields bounds the lifted absolute expectation of the product in (T9) by

$$
 \delta^m+Cm e^{Cm-cD}
       +\exp\{CV(1+h)+Cm-c\sqrt X\}.
 \tag{T10}
$$

In this formula absolute value is taken **after** the original marked integration. The [separate calculation (R6)](FIXED_VOLUME_CHARGED_RECHECK.md#4-direct-bound-on-products-of-differences) keeps the cancellation on untouched rectangles and gives a second estimate for the first two terms. Since $D\asymp h^2$ and $m\asymp h$, each $m$-th root tends to zero. Equations (T8) and (T9) now give

$$
 \lim_{j\to\infty}\sup_{l\ge1}\limsup_{K\to\infty}
                      |1-\widehat F|=0 .
 \tag{T11}
$$

The supremum is outside the cutoff limit. Thus the rejection probability never has to be uniform on arbitrarily long lattices at fixed cutoff.

## 8. Strict ordering

For this step [one fixed marked compensation radius suffices](FIXED_VOLUME_CHARGED_RECHECK.md#5-other-fields-and-limits). Fix a sufficiently large $j$ so that $\liminf_K\widehat F\ge 1/2$ for every fixed $l$. Substituting (T5) into (T2) gives

$$
 \widehat F\le\widehat H^{1/k}
       (\widehat H_1\widehat H_2)^{1/(Nk')} C_x^{4/N^2}.
$$

Indeed $P^{2/N}$ supplies $u^4$ and the two end norms together supply exactly $u^{2N}$ in the bound on $P$. By (T7) and the removal at the end of Section 2,

$$
 \liminf_K\operatorname{Re}\mathbb E_K\chi(m_{12})
 \ge c_\chi=\left(\frac{1}{2D_j^{\,1/k+2/(Nk')}}\right)^{N^2/4}>0 .
 \tag{T12}
$$

No uniform estimate for a winding trace by itself was required. In particular this proves the lower estimate on the Wilson flux expectation using one choice of corrected tests. It gives no equivalence between open tests using arbitrary different repairs.

On any common spectral extraction, write $Z_l(m)=\operatorname{Tr}P_m e^{-lRH_R}$ in common vacuum units. By [the flux trace identification](FIXED_VOLUME_FLUX_ENERGIES.md#3-fourier-comparison) the left hand side along the extraction equals

$$
        \operatorname{Re}\frac{\sum_m\chi(m_{12}) Z_l(m)}{\sum_m Z_l(m)} .
$$

Use [simplicity in class zero](FIXED_VOLUME_WILSON_GAP.md#3-a-gap-in-physical-units) and [E5](FIXED_VOLUME_FLUX_ENERGIES.md#4-restrictions-on-a-tie). If the tied classes are $H^3$ with $H\ne0$, take a character nontrivial on $H$. As $l$ increases the displayed ratio tends to zero by character orthogonality, contradicting (T12). Thus only class zero carries a vacuum. If $\Gamma$ is trivial there is no charged comparison to make.

### A uniform bound using finitely many powers

Here is a quantitative version that avoids needing a rate of convergence to the ground projection in the other classes. Write $J=|\Gamma|^3>1$, $c=\min_{\chi\ne1} c_\chi$ and choose $0<\epsilon<\min(1/20,c/(4J))$. In [the class-zero comparison](FIXED_VOLUME_WILSON_GAP.md#3-a-gap-in-physical-units) write $l_0$ for the fixed power with $Z_{l_0}(0)\le100/81$. By (E4) this also bounds $Z_{l_0}(m)$ for all $m$. In any sector the second and all later individual weights at that power are at most $50/81$. Thus at $l=n l_0$,

$$
 0\le Z_l(m)-e^{-n l_0 R E_m}
 \le (100/81)(50/81)^{n-1}.
$$

Use $E_m=\infty$ for an empty sector. Take $n_0$ large enough for the right hand side to be below $\epsilon/2$. Put $\alpha=\epsilon/2$, $\beta=\log(2/\epsilon)$ and choose an integer $B_1>\beta/\alpha$. The $J$ disjoint intervals

$$
 [\alpha/n_i,\beta/n_i],\qquad n_i=n_0 B_1^i,\quad 0\le i<J
$$

cannot all contain one of the at most $J-1$ numbers $l_0R E_m$ for $m\ne0$. At an empty interval take $l=n_i l_0$. The weights $Z_l$ are within $\epsilon$ of the indicator of the set $S$ of classes with $l_0R E_m<\alpha/n_i$. This includes zero and is invariant under spatial permutations and reflections.

The slice argument in (E5) still works here. On a two-coordinate slice $f(u)=Z_l(u,w)$ meeting $S$, (E4) gives $1-\epsilon\le f(0)\le1+\epsilon$. Its nonnegative Fourier weights give

$$
 f(0)-f(u-v)\le 2(f(0)-f(u))+2(f(0)-f(v))
$$

by the squared triangle inequality on characters. If both arguments are in the selected slice, the right hand side is at most $8\epsilon$, so $f(u-v)>\epsilon$ and the slice is a subgroup. The axis and slice argument of (E5) gives $S=H^3$. For $H\ne0$ the character sum in (T12) has modulus at most $J\epsilon$ and denominator at least $1-\epsilon$, impossible. Hence $S=\{0\}$. In particular a common lower bound in the complete transfer, including the class-zero excitation, is

$$
 \boxed{\displaystyle
 \min\left\{\frac{\log(81/19)}{l_0R},
           \frac{\alpha}{n_0 B_1^{J-1}l_0 R}\right\}>0 .}
 \tag{T13}
$$

The constants can be very small. They are specified through estimates, with no numerical evaluation. This argument uses neither survival of every class nor the separate estimates on twisted quotients. The [cutoff independence argument](FIXED_VOLUME_CUTOFF_INDEPENDENCE.md) is needed for equality of the entire ordered spectrum across extractions, independently of this common bound.

## Status of the argument

This is a proof draft for the fixed spatial torus. The [self-review](FIXED_VOLUME_CHARGED_RECHECK.md) gives separate estimates for the two analytic steps, namely the masked first integration with open coefficients in Section 4 and the increasing number of separated tests in Section 7. The draft uses the local integration and packing bounds of the manuscript and the earlier [lift and final-step arguments](FIXED_VOLUME_WILSON_REVIEW.md). Those extensions have not been independently verified. The finite cochain, Fourier and matrix checks do not verify the analytic bounds. No positive lower bound as $R$ increases is claimed.
