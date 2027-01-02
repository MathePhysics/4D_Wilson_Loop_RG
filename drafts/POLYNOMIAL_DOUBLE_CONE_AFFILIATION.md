# From Three-Plane Contours to the Wilson Algebra of a Double Cone

**Status.** This is a proposed proof of the forward inclusion in the double-cone problem, subject to the inputs and the checks below. It needs independent scrutiny, particularly at the common-time continuation in Sections 5–6. It is stronger than the [two-cut argument](POLYNOMIAL_DOUBLE_CONES.md), which gives relative locality and hence inclusion in the dual algebra. The argument does not establish the reverse inclusion.

Use the periodic-limit reflection space $\mathcal H$, [I, Sections 9.5–9.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1274), and [P, Sections 20–25](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2602). Take $\Lambda_*>2$ and include the detecting representation of P and its conjugate. Write $\mathcal W(O)$ for I's graph algebra on $\mathcal H$, and $\mathcal P(O)$ for the polynomial graph algebra of [the double-cone note](POLYNOMIAL_DOUBLE_CONES.md#1-which-algebra-can-we-reach). We use the closed fields and compact Gevrey tests specified there.

**Target.** For every double cone $O$,
$$
 \mathcal P(O)\subseteq\mathcal W(O).
 \tag{1}
$$
This would in particular justify restriction of every polynomial graph to I's Wilson vacuum sector. Nothing about the centre of the gauge group is required in (1).

The reason for changing the approximants is geometric. A single contour meeting all the curvature planes in P can span four Euclidean dimensions. Such a contour is an interval insertion but need not be any Euclidean rotation of a spatial Wilson field. Instead we use a finite product of disjoint contours, **each** a quarter turn of a spatial contour or spatial already. The long axis of the small configuration will be Euclidean time. All numerical coefficients and relative diameters below may depend on the weight bound, which is fixed first.

## 1. The Choice of Contours

Fix a constant $R>10\pi$. Later it will be taken large enough for a harmonic measure estimate, independently of the templates. Require the following geometry in template units.

* Each component is a simple closed coordinate polygon in a translate of a coordinate three-plane. One lies in the plane of spatial coordinates. The others lie in planes containing time and two spatial axes.
* Each is centred in a ball of radius $\rho_i$ about $x_i=(\tau_i,\mathbf d_i)$ in that plane. The $\tau_i$ are strictly increasing. Put $\rho_*=\max(1,\max_i\rho_i)$ and require consecutive time separations greater than $20\sigma$, where $\sigma=32 L e^R \rho_*$. We first bound the radii of the finite patterns used below and then space the centres. A subsequent common dilation scales all these distances by the same factor, with the unit lower bound in $\rho_*$ scaled if necessary.
* All vertices and centres are native after a common dilation. All components and alternatives satisfy the allowed shape bound. After multiplication by $h_q$ the whole configuration lies in a ball of radius $C_D h_q$, where $C_D$ is independent of $q$. The large fixed time separations do not change this conclusion.

In each three-plane use the switch construction of [P, Section 22.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2782). Retain one longitudinal axis and two transverse axes, omitting the movements in the absent coordinate. The intervening runs, the two flanking lengths for a switch of transverse directions, and the clearances from the other sides still satisfy the proof there. In particular the bound $2+\eta$ remains true. The base points of the switches vary independently in open boxes in the three-plane. Its transverse position in the missing coordinate is a further independent translation of that component.

### The Gaussian span

A component with switches gives one ordered trace. In a configuration take the product of the traces and allow all Gaussian contractions, including between different components. The kernel between two switch squares is the $K_{ij}$ of [P, (22.1)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2818). After dividing out their areas and sending the sides to zero, the unpaired slots read curvature components of the polynomial Maxwell potentials and the pair weights are the rational kernels $D_{IJ}(x-y)$ of P. Truncate at the prescribed weight $D$.

We show directly that this span contains all of $\mathscr P_D$. Let a real functional on that space annihilate one and the two real components of every such Gaussian reading. Extend it complex linearly. For each pattern the functional vanishes also on the point expression by the area limit. Clear all denominators of that expression. The polynomial obtained on the affine parameter space of points in their specified three-planes vanishes on an open set, even with the large gaps above. It therefore vanishes identically on that parameter space. All the following collisions take place only in these rational identities.

By [P, Lemma on contracted traces](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2748) it suffices to obtain one ordered trace with any prescribed disjoint index pairings, leaving $r$ free slots at which we want to evaluate labelled curvature components $I_i$ at arbitrary points $y_i\in\mathbb R^4$. Use the following arrangement.

1. Place the full ordered trace in the spatial three-plane at time zero. At each internal prescribed pair use the same spatial curvature plane at its two ends. For each free slot $i$ in this trace put a switch at $z_i$ with a spatial plane $J_i$ to be specified.
2. For each such $i$ choose a spatial axis $k_i$ absent from $I_i$. Take a separate two-switch trace in the plane with $k_i$ coordinate constant. Let $J_i$ be the plane of the two remaining spatial axes. Put the first switch of the two-switch trace at $w_i$ in plane $J_i$ and the second at $y_i$ in plane $I_i$. The only affine restriction on this pair is $(w_i)_{k_i}=(y_i)_{k_i}$. Such a choice is possible also when $I_i$ contains time.
3. Force each internal pair of the first trace as in [P, Section 22.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2840), approaching along its remaining spatial normal. Next impose $(z_i)_{k_i}=(y_i)_{k_i}$ and approach $w_i=z_i+t e_0$. This is allowed by the affine restriction. The other two spatial components of $z_i$ may be chosen freely to keep all the collision centres distinct and away from the remaining points. For each required pair multiply by $t^4$ at its own collision before taking the limit. The normal kernel is nonzero. Each surviving contraction from $z_i$ to $w_i$ passes the colour index through the second trace by $T_2(X,Y)=-\kappa_\pi X\cdot Y$.
4. The resulting expression is a nonzero scalar times the desired contracted trace, with possible further contractions between the remaining $y_i$. Eliminate the latter by induction on $r$. Indeed each further pair contributes its known scalar kernel times the same type of contracted trace with two fewer free slots. The constant and one-free-slot cases follow from the choice of functional and simplicity. As the $y_i$ are still unconstrained apart from avoiding collisions, the curvature evaluations span every required free spacetime leg, by the radial argument of P.

This proves the span. In particular the first trace never needs a temporal tangent. The new traces deliver the missing temporal components without changing the order of the first trace. The actual shapes are chosen in the original separated boxes. Use the finite minor argument of P to take native rational data there, then dilate the finite list by a common power of $L$. Each free weight has the same dilation factor for all lists and the pair integrals are unchanged. Take the dilation large enough for every nonincident separation and for at least five slots on each component. The ratios of the gaps to $\rho_*$ can be chosen with slack before dilating.

## 2. The Single Mark for a Whole Configuration

We give the modifications to [P, Proposition 23.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2909) and [the matching estimate](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3205). A configuration of several alternative contours in Section 1 is **one** mark, with one source variable. Put $h=\log q$, $g=X_{K,q}^{-1/2}$, and use the early grid $i$ with $A=h_q/h_i\asymp h^4$. Let $m$ be the total switch count. At the microscopic level take the alternating sum over all switches of the product of characters divided separately by their early flat responses, with the common factor $g^{-m}$ as in P. The number of components is fixed here.

At grid $i$, on a passing field, the complete divided selection is a sum over partitions of the slots, tracing the runs separately on their respective cycles. Split off the partitions using a block meeting two or more components. Such a block has a determining support of size at least $c A$ by separation. For each fixed Taylor order its summed norm has an exponential in $A$ to spare. In using this statement we must not pay a factorial in the total number of slots, which is of order $A$.

Indeed use the estimates of [P, lines 2921–2931](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2921). Undifferentiated singletons at identity have norm one. On a ball of log radius $g h^C$ their product costs at most $\exp(C' A g h^C)$. The absolute sum of nonsingleton bounds over the $O(A)$ possible assigned slots is at most $C A q^{-\eta}$, with a spare support exponent. Drop disjointness after assigning the distinguished connecting block. The other blocks cost at most the exponential of this last sum, by the exponential list factorials. A fixed number of derivatives costs a polynomial in $A$. Thus the entire contribution of the selected partitions is $O(A^C e^{-c'A})$, also after the factor $g^{-m}$ with a reduced rate. The argument for a single assignment of a derivative or a support is unchanged on the auxiliary cubes of P.

The remaining partitions factor as products of the individual divided selections by restriction. Consequently the alternation factors **before the last conditional Gaussian integration**. Each factor has the cancellation through its number of switches of [P, Section 23.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2917). The first surviving expression is the product of the ordered traces of the linear circulations. At grid $q$ the conditional integration uses a single common noise for the product. The estimates of [P, Sections 23.3–23.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3017) apply to this polynomial of degree $m$. In particular each contracted pair uses the sum of the conditional and coarse covariances, including pairs in different traces. Every two switch squares in a physical template have positive separation in template units. This proves the Gaussian reading of Section 1. The norm estimate requires $N_*\ge m+1$. All bounds depending on the fixed number of square sites, derivatives or factors are chosen before sending $q$ to infinity. For clarity, in the interpolation step [P, lines 3062–3064](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3062) the whole configuration eventually lies inside the $C_*h$ ball about its common root in grid $q$. Its fixed diameter contributes only a fixed multiplier to the exponential tail. The Taylor remainder is $O(g^{N_*+1-m}h^C)$ and the number of coefficient tuples is polynomial in $h$. Take $C_*$ large compared with $m$ and then shrink the coefficient exponent as there. This yields the bounded scaled norm for the whole mark, including mixed Taylor coefficients.

For the unscaled starting norm, at $q$ there are only a fixed number of slots altogether. Select every cycle of this configuration at once in the exponential over the failure labels. Its coefficient in the new source parameter is the whole selected product, including the terms connecting different component cycles. To convert it into a single coefficient in the new logarithm factor out the unmarked exponential first. The partitions of this fixed slot set cost a constant. Join the component supports to the common root by paths of bounded length in $q$ units. This gives the unscaled bound $C g^{-m}$, with the single period discrepancy bounded by $C g^{-m} e^{-cN}$ at large period $N$ in $q$ units. These are the arguments of [P, Section 5.5](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L814). Between distinct configuration roots, any connection still pays the exponential of the distance less a fixed constant.

We can now use [P, Sections 24–25](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3102). The initial columns are the independent Gaussian readings just proved. The comparison with the polynomial section uses the same estimate for the previous histories. For the larger column of separate alternatives the unscaled norm is bounded without $g^{-m}$. At each fixed $q$ products at one root consist of disjoint loops, and a witness a positive fixed distance away is disjoint from the whole configuration. Thus the continuum moment matrices exist with these new columns by W and the mixed theorem of P. Use the right inverse with the original exterior convention or with a fixed invertible reflected polynomial test matrix. For this step keep the whole rectangular column of alternatives. Each component's reference mean divided by its early flat response tends to one by the individual comparison in [P, lines 3096–3100](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3096) applied to that one contour. Hence for each alternative the corresponding product of ratios is bounded with bounded inverse. Express the alternating columns through the rectangular column at finite cutoff, at cost $O(g^{-m})$ per column. Do this before taking the right inverse. Replacing the individual ratios by one inside a growing alternating sum would not be justified. Calibrate inhomogeneous labels weight by weight as in [P, line 3315](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3315). We have obtained the following two facts for every fixed polynomial $P$.

* There is a sequence $X_q$ of combinations of the configurations of Section 1 using reference-divided characters with coefficient sum $\le Ce^{C_D q}$. Real and imaginary parts are expanded using conjugates. The term with no contours is a constant.
* For each fixed $a>0$, with $q$ running in a fixed progression and the common centre at zero,
$$
 \|B_a(X_q)-B_a(P)\|\le C_a e^{-\gamma q},
 \qquad \gamma>0
 \tag{2}
$$
with $\gamma$ independent of $a$. This uses the second inequality of (24.4) against the matched polynomial and the right inverse of norm $C q^{C_D} M^{(D+1/8)(q-f)/n}$, exactly as in (25.2). The full reflected cell comparison passes to interval norm by [P, lines 3404–3408](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3404). We write $B_a$ as in [the double-cone note](POLYNOMIAL_DOUBLE_CONES.md#2-a-uniform-bound-for-rotated-small-contours). The time extent of the configurations is eventually smaller than $a$.

The estimates are at fixed degree. They do not require any comparison uniform in the number of components as $D$ increases.

## 3. Moving Each Plane Back to Space

Let $O$ be an open double cone. We first consider a field centred on a rest line with a compact time segment strictly inside $O$. It suffices to work near any interior centre of this segment. Work in units $u=1$. Every component of the configuration in (2) is obtained from a spatial loop about the origin by a translation $(\tau_i h_q,\mathbf d_i h_q)$ in Euclidean space and a rotation through angle $0$ or $\pi/2$ in a time-space plane. For a nonspatial component take the plane of time and the missing coordinate, choosing its sign once. The rotated component at $\pi/2$ is native, with the same divisor as its spatial precursor by signed permutation symmetry. Its reference mean is the same as well. These assertions are for individual components. The union need not be the image of a single spatial placement.

Write $b_C$ for I's time-zero form of a spatial precursor. For each component that needs a rotation use its own boost generator $K_i$ in the assigned plane, and set
$$
 b_i(\lambda)(\xi,\eta)
 =b_{R_{i,\theta} C_i}(e^{-isK_i}\xi,e^{-isK_i}\eta),
 \qquad \lambda=s+i\theta .
\tag{3}
$$
Use generator zero for the spatial component. Translate each form by its fixed spatial centre, with the translation **after** the boost. We suppress this spatial translation in the notation. For real $\lambda$, the form is the transformed sharp-time form used in I, with the chosen real lab time of its centre still free. The original spatial radius is at most $\rho_* h_q$. By [I, lines 1391–1406](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1391), (3) is holomorphic as a form between heat vectors of margins greater than $e^R\rho_* h_q$ for $|\lambda|\le R$. At $\lambda=i\pi/2$ the forms are the required Euclidean insertions with their actual time extents. The imaginary offsets of their centres will be inserted by heat factors, independently of this angular variable.

We record two bounds, with constants uniform for $|\lambda|\le R$ and the finitely many precursors. Here $P_l$ denotes the energy projection on $[l,l+1)$.

1. For $\sigma$ fixed as in Section 1 and $a=\sigma h_q$,
$$
 \|T(a)b_i(\lambda)T(a)\|\le C q^C .
 \tag{4}
$$
   The notation denotes the bounded operator associated with the sandwiched form. The cone bound reduces the assertion to a margin $a e^{-R}$ for the rotated Euclidean precursor. Use a native time width at most twice this margin and large enough for the contour, and a spatial cell of comparable width. For instance take the largest native power of $L$ no larger than $a e^{-R}$ for the full cell width. It is at least $32\rho_*h_q$. Place the centre within one terminal spacing of the midpoint on the retained grids and pad the unused time separately on the two sides. Shorten the array to a cube of a fixed even number of cells per side. The pressure bound of [I, lines 1068–1072](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1068) costs at most $C\log q$ in the logarithm. At a working stop $q+c$ with $c$ fixed large, the terminal counts and the slot numbers are fixed up to a bounded choice of residues. The rounded images have bounded geometry. The reflected product divided by the auxiliary factors is bounded by [I, Proposition M.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2416) at these counts. The individual conversion factors are bounded by the single-mean argument of [Section 2 of the double-cone note](POLYNOMIAL_DOUBLE_CONES.md#2-a-uniform-bound-for-rotated-small-contours), using its larger cell only to estimate these numbers. The period comparison from the cover to the present small cube costs a bounded sum per loop. This proves (4) with this choice of $\sigma$. The same bound holds at larger heat widths by contraction.
2. For real $s$, $|s|\le R$, and some $3/4<\alpha<\beta<1$ we have
$$
 \|P_l b_i(s) P_k\|\le C\exp\big(C(1+l+k)^\alpha\big).
 \tag{5}
$$
   For a spatial precursor this is the small-width argument of [the spatial loop note, Section 4](POLYNOMIAL_SPATIAL_LOOP_FIELDS.md#4-a-uniform-width-estimate-for-2), applied to one template. For margins larger than a fixed multiple of $h_q$ one can simply pad (4) or use the small-cell estimate of the double-cone note. More precisely for margins at least $C h_q(\log q)^4$ the latter gives a constant bound, and on the intervening range (4) costs $C\log q$ in the logarithm, absorbed by $C a^{-3}(1+|\log a|)$ there. For smaller margins shorten to a fixed physical cube using the slot count at the finer working stop as in the spatial loop note. This gives the width bound of I uniformly in $q$. A real boost takes finite-energy bands into energy at most $e^R$ times their upper endpoints, by the cone bound. Use heat width $(2+l+k)^{-1/4}/4$ in the rest frame, and absorb the two inverse heat factors at that energy. This proves (5). Spatial translations, including real time translation of the form, do not change either bound.

Only (4) is needed for complex $\lambda$. The high-energy bound (5) at real rapidities is needed for passing a commutant operator through a single sharp form.

## 4. The Two Orderings with a Local Commutant

Let $D\in\mathcal W(O)'$. Fix a compact real interval $I_0$ of lab times with all the centres on the chosen rest line strictly in $O$. Work on a slightly larger interval. Smear time translations of $D$ with a compact Gevrey approximate identity of width $\epsilon$, fixed for now, and denote the result by $D_\epsilon$. The adjoint is treated at the same time. On the two sides of the commutation relation use finite-energy vectors $\xi,\eta$.

At all sufficiently large $q$, the assigned cones of the spatial precursors translated by any of the chosen lab times and boosted by any real $s\in[-R,R]$ lie inside $O$, including a common margin for small translations and small smearing intervals in their own rest times. Indeed the centres have spatial displacements $O(h_q)$ and the boosted radii are $O(e^R h_q)$. The large relative Euclidean time offsets are not real displacements of these centres. Take $\epsilon$ smaller than the allowed time-translation margin. For real $s$, $D_\epsilon$ and its adjoint commute with the graphs of all those smeared fields. Their blocks satisfy
$$
 \|P_l D_\epsilon P_k\|\leq C_\epsilon \exp(-c_\epsilon |l-k|^\beta)
 \tag{6}
$$
by [I, line 1339](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1339). They preserve $\mathscr E_\alpha$. By taking a rest-time approximate identity in each individual field, (5) and the weak identity on this domain imply
$$
 b_i(s,t)(D_\epsilon^*v,w)=b_i(s,t)(v,D_\epsilon w),
 \qquad v,w\in\mathscr E_\alpha,\quad t\in I_0 ,
 \tag{7}
$$
where $b_i(s,t)$ denotes lab time translation by $t$. The restriction of the assigned compact sets used in (7) is strict.

Take one configuration with $m$ components, ordered by increasing Euclidean centre times. Set $z=t+iy$, $\tau_i'=\tau_i h_q$, $y_i=y+\tau_i'$. Denote the lab-time translates of (3) by $C_i(t,\lambda)$. In a product we write heat factors on both sides of each form. Move the whole configuration by $z$ in lab time. On an upper strip where all $y_i>\sigma h_q$ put
$$
 G_+(z,\lambda)=
 \langle \xi,D_\epsilon T(y_1)C_1(t,\lambda)
 T(y_2-y_1)\cdots C_m(t,\lambda)T(-y_m)\eta\rangle .
 \tag{8}
$$
On the lower strip where all $y_i<-\sigma h_q$ put
$$
 G_-(z,\lambda)=
 \langle \xi,T(y_1)C_1(t,\lambda)
 T(y_2-y_1)\cdots C_m(t,\lambda)T(-y_m)D_\epsilon\eta\rangle .
 \tag{9}
$$
The negative free times in these formulas act on finite-energy exterior vectors. The intermediate gaps are greater than $20\sigma h_q$. Both functions are holomorphic on their strips in $z$ and on $|\lambda|<R$. Indeed the common real time translations cancel internally, leaving complex translations at the outside, and each intermediate heat factor can be split between its two neighbours. With fixed positive imaginary offset away from the central strip and bounded $z$, the norms cost at most $C_\epsilon e^{Cq}$ by (4), including after taking the finite linear combinations with coefficients of Section 2. One may first work with the heat-sandwiched bounded forms on fixed local margins and then vary $z$.

At $\lambda=i\pi/2$ these are exactly the two exterior orderings for the actual Euclidean list. This follows from gluing the interval operators of I, since the rotated supports fit strictly inside disjoint time intervals. The individual rotations are only used to construct the forms. The heat gaps describe the actual, ordered, simultaneous product and keep all its connected contributions.

## 5. Moving the Commutant across Each Component

For real $\lambda=s$ continue (8) downwards in $\operatorname{Im}z$. When the first $k$ of the $y_i$ are negative and the rest positive, put $D_\epsilon$ between components $k$ and $k+1$. Replace the intermediate heat $T(y_{k+1}-y_k)$ there by
$$
 T(-y_k)D_\epsilon T(y_{k+1}) .
 \tag{10}
$$
The other gaps are unaltered. For $k=0,m$ use (8),(9). These formulas are holomorphic on the open substrips. For example, to the left and right of (10) the common translation factors are moved to the ends of the corresponding partial product. Its factors next to $D_\epsilon$ then carry opposite complex translations with positive real heat widths. For fixed $q$ every strict split allows a small positive heat width on every inner end.

At $y_i=0$ precisely one component crosses. All others are separated from the crossing by the stated gaps. The exterior vectors at that component thus have either a fixed positive heat margin for that $q$ or finite energy. After applying $D_\epsilon$ or $D_\epsilon^*$ as appropriate, they are in $\mathscr E_\alpha$. Equation (7) identifies the two boundary values there. The energy-block sum converges locally uniformly up to this boundary by (5)–(6), as is also quantified below. Thus the piecewise function is continuous and holomorphic through each crossing by Morera's theorem. In particular no product of sharp fields at equal time is formed.

**Uniform cost at a crossing.** It would not suffice to have a different unquantified bound for each $q$. Away from the strips $|y_i|<2\sigma h_q$, split the available positive times and use (4). Near a crossing isolate the pair consisting of $D_\epsilon$ and the one crossing field. Except at the very ends of the chain we can reserve $\delta=4\sigma h_q$ of heat on each outer side of this pair, leaving positive margins for its neighbours. At an end insert $T(\delta)$ and pay $T(-\delta)$ on a finite-energy exterior vector, with uniformly bounded cost. The intervening heat at the pair is nonnegative and may vanish.

For the order with $D_\epsilon$ first, the operator norm of the pair with its reserved heat is bounded by the sum over energy bands $j,k,l$ of
$$
 e^{-\delta(j+l)}
 \|P_jD_\epsilon P_k\|\,\|P_k C_i(t,s)P_l\| .
$$
For $k\le 2(1+j+l)$ use
$$
 \|P_k C_i(t,s)P_l\|\le C q^C
                    \exp\big(\sigma h_q(k+l+2)\big)
$$
by (4). The net exponential leaves $e^{-\sigma h_q(j+l)}$ up to a fixed factor, and the number of $k$ for each pair is at most $C(1+j+l)$. The sum costs $C q^C h_q^{-3}$, at most $C e^{C'q}$. For $k>2(1+j+l)$ use (5) and (6). The exponent is at most $C(1+k)^\alpha-c_\epsilon(k/2)^\beta$, summable with the polynomial band multiplicity. Interchanging the outer indices treats the reverse order. The same estimates at fixed $q$ imply continuity up to the boundary, by truncating the sum and using norm continuity on finite bands for the translated forms. Neighbouring pieces have strictly positive margins and are norm-continuous there.

There are finitely many components, independently of $q$. The common continuation for real $s\in[-R,R]$ is therefore bounded on a fixed complex neighbourhood of any compact subinterval of $I_0$ by $C_\epsilon e^{C q}$ after taking the linear combinations of Section 2. We always keep $\epsilon$ fixed here.

## 6. The Quarter Turn and the Point Limit

Fix $t$ in the interior of $I_0$. Choose $e>0$ independent of $q$ so that the real-rapidity continuation of Section 5 covers closed discs of radius $4e$ about $t\pm ie$, with the real parts staying inside the available interval. Consider the $k$th Taylor coefficient in $z$ of (8) about $t+ie$, with the finite linear combinations taken. For $|\lambda|\le R$ it costs at most $C_\epsilon e^{C q}(2/e)^k$ by (4) on a disc of radius $e/2$, since the offsets are $O(h_q)$. On the real diameter it costs at most $C_\epsilon e^{C q}(4e)^{-k}$ by Section 5. Take the geometry with strict slack in $R$ so all closed-disc bounds are available.

By the two-constants inequality in the two half discs in $\lambda$, the coefficient is bounded by $C_\epsilon e^{C q}(2e)^{-k}$ on a connected neighbourhood of the segment from $0$ to $i\pi/2$. Indeed the harmonic measure of the real diameter must exceed $2/3$. On the imaginary axis of the upper half disc at $i v$ that measure is $1-(4/\pi)\arctan(v/R)$, as is seen by the conformal map $(R+\lambda)/(R-\lambda)$. Our fixed $R$ suffices. Treat (9) at $t-ie$ in exactly the same way.

The two Taylor series now overlap across the real $z$ axis. They agree on their overlap first for real rapidities near zero and then throughout the indicated neighbourhood by the identity theorem. This gives a common function $G_q(z)$ at $\lambda=i\pi/2$, bounded by $C_\epsilon e^{C q}$ on a fixed neighbourhood of $t$. All choices are uniform on a slightly smaller compact interval of real times. The large ratio of the template time gaps to the component radii was used only to keep the intermediate heat factors available on the rapidity disc. It was fixed before constructing the basis.

We still have to pass to the point limit **through** the real axis. On the horizontal sides of any fixed sufficiently thin rectangle, with half width $d>0$ along the real axis and half height $v>0$, (2) gives
$$
 |G_{q+n}(z)-G_q(z)|\le C_{\epsilon,v,d} e^{-\gamma q}.
 \tag{11}
$$
Indeed outside the shrinking time extent, (8) and (9) at the quarter turn can be read using the single form of the whole simultaneous Euclidean configuration. At a fixed positive imaginary height the argument on the $D_\epsilon$ side has at least that much heat and the opposite inverse heat acts on a fixed finite-energy vector. The other ordering uses the opposite margin. Common time translations at real $t$ preserve these bounds. Here $n$ is the fixed step of the progression.

On the vertical sides use the bound $C_\epsilon e^{Cq}$ just proved. The exponent $C$ is independent of the final height $v$ since we are working on a smaller rectangle inside a fixed disc. The harmonic measure of the two vertical sides in the middle half is bounded by
$$
 \frac{\cosh(\pi d/(8v))}{\cosh(\pi d/(4v))\cos(\pi/4)} .
$$
This follows by using the harmonic majorant proportional to $\cosh(\pi (\operatorname{Re}z-t)/(4v))\cos(\pi\operatorname{Im}z/(4v))$. Decrease $v$ so that this ratio is less than $\gamma/(2(C+\gamma))$. The two-constants inequality now gives the summable bound $C_{\epsilon,v,d}e^{-\gamma q/2}$ on the middle rectangle. Consequently $G_q$ has a holomorphic limit through the real segment. In the two half rectangles this limit is given by (8) and (9) with one limiting point form at the centre, by (2).

For the polynomial form the two boundary values on finite-energy test vectors exist directly, since $D_\epsilon$ and its adjoint preserve $\mathscr E_\alpha$ and the point field has the polynomial band bound of [the infinite-volume note](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#7-real-time-and-global-cyclicity). Equality of the boundary values and integration against a test $f$ in the interval give
$$
 \langle\Phi_P^\dagger(f)\xi,D_\epsilon\eta\rangle
 =\langle\xi,D_\epsilon\Phi_P(f)\eta\rangle .
$$
The dagger denotes the reflected conjugate field with conjugate test on the common domain. Now let $\epsilon\downarrow0$. Strong convergence on the two fixed Hilbert vectors suffices. The estimates in (6) were never required to be uniform in $\epsilon$. Repeat for $D^*$ and extend from finite-energy vectors by the common-core bounds. We have the identity also for all sufficiently small translates of $f$.

For a general compact support inside $O$ use finitely many such time intervals and the Gevrey subdivision of I. The same identities hold for the sum. For this passage from the common core, the polynomial fields act continuously on $\mathscr E_\alpha$ by the polynomial band bound and Gevrey decay with exponent $\beta>\alpha$, exactly as for (6). By [I, lines 1334–1339](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1334), $D$ commutes with every entry of the orthogonal projection onto the closed graph. The finite-energy core identifies the closure with the one used in (1). Conjugate by the Poincaré representation, working on the inverse image of the specified cone, to treat every transformed field. This gives the proposed inclusion (1).

## 7. What the Argument Would and Would Not Settle

The reasoning uses more than approximation by one four-dimensional contour. Each of the extra traces in Section 1 carries one of the desired field components, while contractions transmit its index to the trace specifying the invariant tensor. In Section 5 the local commutant passes through the components one at a time in real frames. At the quarter turn it is the product of all the components in one Euclidean configuration that converges to the polynomial. No assertion that a general nonspatial contour is already in the local Minkowski algebra is needed.

If (1) holds, the Wilson vacuum subspace reduces the polynomial graph entries as well. The inclusion then restricts to this common representation. Together with relative locality it leaves
$$
 \mathcal P(O)\subseteq\mathcal W(O)\subseteq\mathcal P(O')'
$$
on the common space, with the primed algebra recomputed there. Haag duality for the polynomial net would give equality. This implication cannot be reversed just by taking commutants. Without such a result, equality and strict inclusion remain unresolved. A centre charge on a linked ring supplies no operator in the required commutant of the entire double cone. The [local criterion](POLYNOMIAL_DOUBLE_CONE_CRITERION.md) tests the missing inclusion on the Wilson vacuum sector without imposing Haag duality. The [joining estimate](POLYNOMIAL_WILSON_JOINING.md) treats a different question at the cutoff.

**Points to recheck.** The proof is contingent on P's marked induction and the bounds used in the two earlier notes. The steps particularly worth testing are the use of a single source parameter for several cycles after the last Gaussian integration, the uniform individual normalisation in (4) for arbitrarily oriented shapes, and the continuation through successive crossings with the smoothed commutant. The proof concerns the periodic infinite-volume representation, with its common geometric normalisations. The [factoriality note](POLYNOMIAL_FACTORIALITY.md#transferring-the-point-fields-to-each-selected-state) gives the passage to each selected state using I's interval contraction.
