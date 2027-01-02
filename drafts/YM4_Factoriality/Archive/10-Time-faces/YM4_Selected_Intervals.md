# Short Wilson intervals on the full double-cone algebra

Here is an extension of [the two-insertion estimate](../11-Joint-operations/YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations). It uses the finite-section construction in [the nuclearity argument, §§3–6, 8–9](../../../YM4_Nuclearity.md), with the marked quotient, regularity and simultaneous strip assertions there. The dependence on that working proof matters. In particular this is not a consequence just of ordinary vacuum nuclearity. We use neither a common microscopic representative at intersecting cuts nor a uniform comparison of vacuum probabilities with product probabilities.

Fix a bounded double cone $O$, a selected ergodic vacuum and the original gauge group. In $M=M(O)$ take rectangular matrices $X_0,\ldots,X_m$ of mutually compatible finite sizes starting and ending in size one. Put
$$
 W=X_0(T_{t_1}\otimes 1)X_1\cdots (T_{t_m}\otimes 1)X_m,\qquad
                 t_i\ge0,\quad \sum_i t_i\le1 .
$$
For a fixed length list take the linear map on the algebraic Haagerup product given by
$$
             \Phi_s(X_0\odot\cdots\odot X_m)=T_s W T_s .
$$
Here $\odot$ denotes matrix multiplication with tensor products of entries. Its input norm is the infimum of the product of the matrix norms over presentations. For $0<s\le1$ and $E\ge1$, the unit ball image has distance at most
$$
       C\exp(C E^{5/6}-c s E)                                   \tag{1}
$$
from a space of dimension at most $\exp(C E^{5/6})$ in **operator norm**. In particular the nuclear norm is at most $\exp(C s^{-5})$. Constants are independent of the lengths, matrix sizes and number of letters. There is no assertion that unrelated lists have one simultaneous approximating subspace. Lengths in a fixed bounded range instead of one only change the initial cell size.

## Selecting the representation before estimating an operator norm

Use the full finite-energy sections in [§3](../../../YM4_Nuclearity.md#3-finite-volume-kernels-and-the-heat-cost), after the original microscopic limit at each fixed period $S$. Write $H_S,T_S,z_S$ for excitation Hamiltonian, heat and heat trace. Divide the transfers by their top powers. Use the selectors of [the ergodic construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633), with $|D_{G_k}|^4\,d\rho$ tending to the point mass at the selected character. The two positive-time copies can be placed at Euclidean times $l,2l$. The negative copies then have times $-l,-2l$. The four distinct time projections suffice by the intervening heat limit. First take $S\to\infty$, then $l\to\infty$, finally $k\to\infty$. Use normalised upper kernels $Y_S(F)$ with the two copies and $F$ near the origin, the common scalar chosen so $\|Y_S(1)\|_2=1$. Positive margins on both ends give the kernels after the bare limit by energy truncation, as for the lists in §8. The reflection Gram matrices are those of the selected representation. This construction only uses the divided lists in disjoint placements.

We detail two changes concerning the selectors in the proof of the reducing action. Let $\Gamma(a,b)$ denote the operator for the two copies with the empty near and remote lengths changed by signed amounts $a,b$. For fixed bounded changes,
$$
 \limsup_{\rm ordered}
 \frac{ z_S(S)^{-(S/2+a+b)/S}
                  \|\Gamma(a,b)\|_{S/(S/2+a+b)}}
      {z_S(S)^{-1/2}\|\Gamma(0,0)\|_2}\le 1 .                   \tag{2}
$$
Indeed extend the changes along the same ray by a multiple $D$ so large that the fraction $1/D$ tends to zero with $l$, keeping both empty ends positive. At this far endpoint the numerator is bounded at fixed $k$ by a constant independent of $l,S$, by the separate fixed-length list bounds of [the interval argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154) and Schatten Hölder. The denominator tends to one after the first two limits for each $k$. Log convexity along this ray holds by interpolation of the two empty powers, whose imaginary powers are unitary and whose reciprocal Schatten exponent is affine. Apply it at fraction $1/D$. This proves (2) uniformly for the required bounded range. At the same time a fixed bounded translation of the two copies makes a vanishing difference on each upper column. Expand the square using the four distinct leading displacements, also for the mixed term.

Write $j$ for the resulting isometry into the Hilbert limit of Hilbert–Schmidt matrices. At fixed $S$ set $\mathscr L_S Z=H_S Z-Z H_S$. Small signed displacements of any upper list with spare end margins are implemented by $e^{-u\mathscr L_S}$ including the change in selector placements. Squared norms give two-sided exponential moments on an interval about zero and identify the limiting measures by uniqueness of the Laplace transform. By polarisation and the norms of the squared multipliers, bounded continuous spectral functions intertwine on $j$ with their functions of $H$. For $Y_S(1)$ the limiting measure is at zero and the displacement interval may be any prescribed fixed one. Tightness at both ends follows from the same shifted norms.

Use the finite-section simultaneous graph algebra of [§§6–7](../../../YM4_Nuclearity.md#6-a-common-strip-representative-on-unequal-sections), for a box containing $O$ with spare margins. Take its first-section image $\mathcal M_S$. Every contraction in $M$ is the reducing restriction of a family of contractions in the $\mathcal M_S$. Here is how the proof in §§8–9 applies to the selected embedding. In the one- and two-letter functions (16) there, the two end lists now carry the selectors. At fixed positive gaps the norm bounds are unchanged in the ordered upper limit by (2) for the two selector factors and the same fixed list bounds. At real positive gaps before angular differentiation the limits follow by four separated selector placements. For each fixed derivative order, finite differences with (8) there at the next orders give convergence of the differentiated values on smaller positive gap boxes. The complex bounds follow by the same trace Hölder estimates since imaginary powers are isometries.

In removing the middle gap in (17) of that proof the end changes stay in a fixed compact interval. Thus (2) bounds their contribution uniformly down to the edge, before integrating the Gevrey remainder. The middle width cost is still $\exp(C h^{-3}(1+|\log h|))$ for each fixed pair of orders, with constants independent of the selectors in successive upper limits. To obtain the uniform finite-stage integrable bound, first keep $k$ fixed and take $l$ large enough to bound the ratio in (2) by two, then take $S$ sufficiently large. Use the separate fixed-section estimates for the edge identification on each section. For widths too small to use a fixed large-cell argument directly, the small-width bounds in §§3 and 5 use compatible lengths below the current width, on the **continuum section**. There is no lower bare-mesh cutoff on these lengths. The integrable bound from (3) there applies to all remaining $S$ at this $k,l$. Equivalently use the contour from positive height and retain the integrated remainder before taking the limits. This gives convergence of the graph vector and formal adjoint on the dense lists, by the paired norm as well as matrix elements. The argument from (18) through the compressed commutant in §9 is on the limiting physical space. The selected field bounds needed there follow from [the component interval inequality](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). Consequently the compressed commutant of the left section families commutes with $M$.

For clarity, use the reducing-span construction with that commutant, and approximate the resulting operator strongly with adjoints by section families on finite sets of embedded vectors. The restriction on families reducing the embedded space is a normal quotient from the reducing part of the strong closure. This gives the matrix assertion at every fixed finite size by lifting block matrices and taking corners. Diagonalise the approximations on a countable total set in the physical space. Reduction to the cyclic sector is allowed throughout. At each $S$ the first-section image is a normal quotient of the simultaneous algebra, so lift each matrix there with the same norm. These steps give matrix actions on all four sections. The single-coordinate microscopic lifts for consecutive pairs from §6 also hold at matrix levels by the same reducing construction.

## A trace bound that retains the entire interval

Let $\ell$ be a fixed compatible cell size, large compared with the strip width in §6 and greater than $8$. Take $a=\ell$, $h=\sum t_i$, $b=(a-h)/2$. In the four sections use the lifted matrices to form $W_S$ and the corresponding operators on the shortened sections. Adjacent zero gaps may be combined at the outset by matrix multiplication, which does not raise the cost. Write $D$ for a common bound on the product of the lifted matrix norms. For the physical restriction and its first-section representatives we have
$$
  \|T_b W T_b\|\le
        \limsup_{\rm ordered} z_S(S)^{-a/S}
                  \|T_S(b)W_S T_S(b)\|_{S/a}.                   \tag{3}
$$
One may take the ordered limits throughout on a common ultrafilter.

To check the product formula, start with an upper list $F$. Put a fixed finite sequence of these matrices on its left, separated by nonnegative heat lengths, and remove the sum of the lengths from the remote empty end by right multiplication. For each suffix and each fixed extra positive relative length the Hilbert–Schmidt norm stays bounded. This follows by trace Hölder with the empty powers in their length exponents, the matrices in operator norm and the shortened selector factor in (2). Expand finitely many matrix indices if necessary for this convergence argument. For a sequence of vectors tending to $jv$ and bounded after one larger relative length $c$, $e^{-t\mathscr L_S}$ intertwines at $0\le t<c$ by truncation. Below $-D'$ the error is bounded by $e^{-(c-t)D'}$ times the larger-length bound, and the high positive tail is controlled by norm convergence and the bounded spectral intertwining. Induction alternating this fact and the reducing actions gives the physical ordered product, also for adjoints and repetitions. This is [the relative-power argument (1)–(2)](../08-Currents-and-forces/YM4_Local_Current.md#the-time-order-including-collapsing-gaps) on the full section matrices.

For $V=T_b W T_b$ use the squared norm of $(V^*V)^n F$ with a fixed number of repetitions. Apply Hölder before the period limit, now using the **whole** interval factor on the right of (3) for each occurrence, with the same factor for its adjoint. The remaining list factor is bounded by $C_F$ and the cost of shortening the remote gap is at most one in the limit by (2) for each fixed $n$. The resulting bound is $C_F$ times the right side of (3) to power $2n$ for the norm. Let $n\to\infty$ by spectral calculus on the dense lists. This proves (3).
## The four cuts with independent slots

Denote by $\mathcal T$ the normalised sixteen-slot array on periods $(2a,2\ell,2\ell,2\ell)$. Each cell has an interval of duration $h$ with the two margins $b$. At reflected positions use the corresponding conjugations, reversing order and taking adjoints under time reflection. Slots may be varied separately with that same layout. For fixed $S$,
$$
 z_S(S)^{-a/S}\|T_S(b)W_S T_S(b)\|_{S/a}
 \le \exp\!\big\{a\ell^3[\pi(2a,2\ell,2\ell,2\ell)
                             -\pi(S,S,S,S)]\big\}
              |\mathcal T(Z^{(1)},\ldots,Z^{(16)})|^{1/16}.     \tag{4}
$$
The $Z^{(i)}$ on the right are the fourth-section tensor and its reflected versions. The pressure factor is bounded at these fixed final lengths.

In detail, the power $S/a$ on the left gives the alternating time column. Fill all three spatial directions before reducing the periods, using the trace Hölder inequality for the two alternating reflected layouts of a layer. The exponent after filling is $1/((S/a)(S/\ell)^3)$. Now shorten the even repetition counts to two by the monotonicity of the Schatten norms of the layer operator, changing one spatial period at a time, then the time period. Using the unnormalised integrals for this shortening gives exactly the pressure ratio in (4) on renormalising. The following points are needed with matrix entries and simultaneous representatives.

* In any one spatial cut use the strip representatives for that direction alone on the pair of sections in the step, or on equal sections for a filling step. Other copies in the layer are obtained by the tangential reflections and translations. At each time slice multiply their matrices with distinct auxiliary indices, in a fixed order within the strip. Between slices use the original heat with identities on those indices. Each product has norm bounded by the product of the individual bounds, since each acts on its own auxiliary index as well as the physical space. The initial and final indices have dimension one. Time reflection takes the adjoint of this entire product with its order reversed. A spatial reflection transports the link coordinates and may conjugate the entries. The matrix norm bounds are unchanged.
* At the same time coordinate, operations in distinct spatial cells commute on the full finite-energy section by using the separated strips in any coordinate in which the cells differ. At fixed cutoff it suffices to keep the chosen order within the current strip. In the limit this product has the indicated action, since every lifted entry reduces the full finite-energy section. Between distinct times the positive gaps identify all traces by truncation, first at fixed $S$, number of slots, number of letters and positive lengths. Thus the scalar at a switch of direction is the same full-section trace. Coincident entries are combined before taking that limit. In particular there is no error to multiply by an inverse power of the smallest gap.
* Spatial cuts of an arbitrary matrix entry are justified first for finite-rank bounded-kernel approximations in the strip fibres, and then by bounded strong convergence with adjoints at fixed cutoff. Doubling a layer gives the original time transfer with these matrices and their reflected copies, so the norm estimates pass through the positive exterior gaps. Cut boundaries can be fixed on lattice site walls with reflected placements, as in [§7](../../../YM4_Nuclearity.md#7-three-changes-of-spatial-period). All gauge actions are on the invariant sectors. Equivalently average the lifts by the site gauges on the strip and its boundary. The action and adjoint on invariant vectors are preserved and the matrix cost does not increase. The same interior and boundary variables are used on both sections of the pair.

For any slot input of cost at most one the array has, across each of the four partitions into opposite layers, a rank at most $\exp(C E^{5/6})$ approximation with error $C e^{-cE}$ uniformly on independent unit inputs. For the time partition there is a fixed empty margin at both ends. In a spatial partition the same holds by the width chosen for the strip. With half the margins retained, the squared Hilbert–Schmidt bound of the remaining layer kernel follows by doubling. In time the matrices are contractions after reciprocal rescaling. In space read the doubled kernel back in the original time direction. At any occupied time the product norm bound just proved applies. The intermediate diagonal propagators are contractions in excitation units. One fixed empty interval with **all auxiliary indices closed** supplies the trace, independently of $m$. Empty normalisations involve fixed periods only. Project the two transverse transfers in the remaining margins onto energies through $E$. The error is at most $C e^{-cE}$ by the positive margins and the layer bounds. On each fixed transverse section the dimension through $E$ is at most $\exp(C E^{5/6})$, by the heat trace bound (4) of the nuclearity note at length $E^{-1/6}$. The retained joint rank is bounded by the product of the two dimensions. The argument can be performed on unit input presentations. Rank bounds pass on arbitrary finite tables and then globally by compactness of bounded scalar tables. Only the exact array has to be linear in the unreflected slot, with conjugate spaces at the appropriate reflected slots.

Apply the column selection in §7 successively to the layer of eight slots opposite the first, then to the opposite four of the remaining slots, then two and one. At each step a rank $q$ table on the two sets of variables can be reconstructed in its column space using at most $q$ actual columns with coefficients bounded by two, by taking a basis with determinant at least half the supremum in that space. Replacing those columns by the original ones costs $O((1+q)e^{-cE})$. Freezing earlier choices leaves the next rank bound valid. Thus at most $\exp(C E^{5/6})$ scalar evaluations of the **exact** first slot separate off a subspace on which the array is bounded by
$$
             C\exp(C E^{5/6}-cE)
$$
on the product of the unit balls. Those evaluations are bounded linear functionals on the fourth-section Haagerup product. Multilinearity follows by contracting the finite indices, and continuity by the matrix product bound. Their common kernel works for (4). Taking the sixteenth root changes the constants only.

## Returning to the physical input norm

Use as a lift algebra the bounded simultaneous section families with first-section left action reducing the embedded physical subspace and restricting there to $M$. This is a $*$-algebra, and the restriction is onto at matrix levels with the unit ball lifting property by the preceding construction. For the tensor input use its Haagerup product. The selected scalar evaluations on fourth sections may depend on $S$. Pad their lists to the common dimension and take coordinate limits on the same ordered filter. The functionals have uniformly bounded norms by the array estimates. On their common kernel, (3)–(4) give
$$
             \|T_a W T_a\|\le C\exp(C E^{5/6}-c E)
$$
on the lifted unit ball, since $a\ge b$. Indeed for inputs in this kernel the finitely many selected evaluations tend to zero at each fixed $E$ and their coefficients are uniformly bounded there. Taking the infimum over presentations is permissible after the estimate on each presentation. No simultaneous linear section for physical observables has been assumed.

Use a unit basis with dual coordinate norms one on the finite-dimensional quotient by that kernel. Lift the basis with cost at most two each. Subtract the resulting linear section, costing at most $\exp(C E^{5/6})$ at heat zero. The three-lines inequality between zero heat and $a$ on the two sides gives error (1) at heat $s$. The image of the section has the required dimension. Lifting any particular physical presentation suffices, since the approximating space was obtained on the full family space. This proves the assertion for the physical unit ball. To get nuclear norm, project in the target onto the approximating spaces with norm at most their dimensions and sum differences at dyadic $E$ starting with $E\asymp s^{-6}$ sufficiently large. Each rank $q$ map has nuclear norm at most $q$ times its norm by the same unit basis argument. This proves the claim.

## Consequence for the correlation bound

Under the finite-section inputs specified at the start, [the estimate (1) and the decreasing clearances (9)](../11-Joint-operations/YM4_Quantum_Histories.md) now hold with **all groups unrestricted** inside their respective polar regions. Indeed the normal product argument (1) of [the slice proof](../11-Joint-operations/YM4_Sharp_Slices.md#a-normal-product-with-a-time-margin) uses just the one-letter case of (1) here. All the groups, and each enlargement by a bounded number of nearby copies, belong to a common fixed double cone. Use (1) for one or two letters in that cone in every occurrence of the corresponding compact-face bound. Restrict the maps to the subalgebras of the groups, which does not increase the presentation cost. For complex internal gaps on the initial deformation one uses the two one-letter maps with positive heat portions just as in [the proof of (8)](../11-Joint-operations/YM4_Polar_Operations.md). No microscopic support choice is needed for displaced groups. The separate polar commutations and the angular clearances are still used. This does not give an assignment of an arbitrary element of the full relative commutant to such separated groups.

## Strong compactness with the original interval normalisation

Take arbitrary centred Hermitian $A$ in a fixed bounded double cone. No split presentation is needed here. Use the [interval quantities](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) $J,\gamma$ and allow $d$ to vary, with $J\le1$. For every $\epsilon>0$ the set
$$
                       (1+H)^{-\epsilon} A\Omega                 \tag{5}
$$
is precompact. In particular this holds at every fixed positive heat time in every fixed graph norm. It applies to the entire prescribed relative commutant.

Indeed use (1) at a single letter on a fixed larger double cone. Its heat sandwiches on the operator unit ball are precompact. As in [the real column argument](../11-Joint-operations/YM4_Sharp_Slices.md#compactness-with-only-the-vacuum-norm-of-a-hermitian-observable), $\|T_s P T_s\|\to0$ uniformly for projections of vacuum probability tending to zero. This follows by strong convergence on the dense commutant columns and norm precompactness. For Hermitian $X$ with $\|X\Omega\|\le1$ the spectral tail above $n$ in absolute value has heated norm at most $\|T_s P T_s\|^{1/2}$ with $\omega(P)\le n^{-2}$. The remaining bounded part has precompact heated columns by (1). Thus $T_s$ is compact on the real closed subspace of these Hermitian columns with the Hilbert norm.

The band bound (B) and the high tail bound after (A) give a uniform bound on the whole bottom interval and every dyadic band above it. In particular the norm in (5) above energy $D$ is at most $C_\epsilon D^{-\epsilon}$ for large $D$. For a fixed $D$, average the observable in real time against a smooth even probability density supported in $(-1/(2D),1/(2D))$. The resulting column has uniformly bounded Hilbert norm by rapid decay and the same bands, and the observable lies in the fixed larger cone. On energies through $D$ the multiplier is bounded below by $\cos(1/2)$. Thus $1_{[0,D]}(H)A\Omega$ is the image under a fixed bounded operator of the precompact heated columns of the averages, undoing heat only on this fixed interval. Taking $D$ to infinity proves (5). The same proof applies to any family with the stated band bounds, including those obtained by summing several such real columns.

## Removing all joint terms at fixed positive time

Use the separated polar regions as above, including the decreasing gaps in (9) of the several-group proof. Let $J\le1$, $d\downarrow0$. Take $A=A^*$ in the join, centre it and let $a=A\Omega$. Neither $A$ nor its marginals need have a prescribed norm bound. There is a concrete choice of centred one-group Hermitian columns $b_i$ such that
$$
    \sum_i\|b_i\|^2\le C L,\qquad
    \left\|(1+H)^{-\epsilon}\left(a-\sum_i b_i\right)\right\|
                             \longrightarrow0
                        \quad\text{for every }\epsilon>0 .        \tag{6}
$$
Here $L=1+\log(R/d)$ and the number of groups is fixed. In particular $\|a\|^2=o(L)$ implies vanishing of (5) in this class regardless of the spectral tails of the observable in its vacuum law.

Choose $0<\zeta<1/4$ and clip $A$ at $K=L^{1+\zeta}$, writing $F$ for the clip. The band bound gives $\|a\|^2\le C L$. Therefore
$$
    \omega(|A-F|)\le C L^{-\zeta},\qquad
             \|F\Omega\|\le\|a\|.
$$
Let $\omega_*$ denote the independent product of the actual marginals. Take $b_i$ to be the vacuum column of the slice of $F$ over all groups other than $i$, centred by $\omega_*(F)$. Write $N=\|F\Omega_*\|$ on the product space. By [the comparison (2)](../11-Joint-operations/YM4_Quantum_Histories.md#the-product-state-comparison) on $F^2$ at a single time,
$$
     N^2\le\|a\|^2+C_\eta(L^{-1+\eta}K N+L^{-2+\eta}K^2)
                  \le \|a\|^2+\tfrac12 N^2+C_\eta L^{2\zeta+2\eta}.
$$
In particular $N^2\le C L$ and $N^2=o(L)$ if $\|a\|^2=o(L)$, by choosing $\eta$ sufficiently small. Product orthogonality gives $\sum_i\|b_i\|^2\le N^2$.

We give the scalar estimate needed for (6). Fix $C$ of norm at most one in a bounded exterior cone strictly separated from the whole configuration, with $\omega(C)=0$. Then
$$
 \left|\omega(CF)-\sum_i\langle C^*\Omega,b_i\rangle\right|
       \le C_\eta\left(L^{-1+\eta}N+L^{-3/2+\eta} K\right).       \tag{7}
$$
For finite tensors centre the slots of $F$ separately as in the product comparison. The empty term vanishes and one active slot gives the indicated marginal exactly. With at least two active slots put $C$ **strictly between two active ends** in the ordered expansion of that proof. All slots are at a single time. The real equality on a common diameter permits extrapolation in this one order. For precision use the same Chebyshev extrapolation on intervals of size a fixed fraction of the smallest gap. On the small disc the bound on the tensor list is $\exp(C g^{-5})K$ by (1) on the intervening slots, the single-slot slicing inequality and the suppressor of the several-group argument. Here $g$ denotes a sufficiently small fixed fraction of the available gap. The scalar slot $C$ has cost one. One may use the uncentred $C$ in intermediate vector constructions, since it is a fixed bounded operation with exactly the required spacelike margins. The rank approximations and suffix projections (6) of that proof are valid with this one fixed operation inserted. The suffix vectors used in its (5) still come from products separated from the slot being estimated. Their approximation by local operations is immediate in this single-time application. Thus every remaining middle scalar functional has (4) of that proof with cost $L^{o(1)}$ on the forward centred column and error $L^{-1/2+o(1)}$ in operator dual norm. Both active ends have (3) there with cost $L^{-1/2+o(1)}$ each and a power-small error in $d$. The fixed exterior factor contributes at most one. All estimates allow $g$ as in (9) since $g^{-5}=o(\log L)$, with the same energy cutoff and grid size used there.

The term with only Hilbert functionals on the active slots costs $L^{-1+o(1)}N$ by acting on the appropriate orthogonal product component. Each term with a middle error costs at most $L^{-3/2+o(1)}K$ by slicing, including the two end gains. The remaining approximation errors can be any inverse power times $K$. This proves (7) without a reordering of the middle errors. For the passage from finite tensors use bounded strong approximation and normality of the product representation. The tensor comparisons concern the clip itself, without imposing a uniform bound on the input $A$.

Since $C$ commutes with $A$, restoring $A$ in (7) costs at most $\omega(|A-F|)$ by the spectral theorem. With $\eta$ sufficiently small all three errors tend to zero. The one-group band bounds (2)–(4) of [the polar concentration proof](../11-Joint-operations/YM4_Polar_Concentration.md#energy-bands-for-a-subset-of-the-grid) and $\|b_i\|^2\le C L$ give uniform bounds on all bands up to energy $d^{-1/4}$ for $R=1$. The rest has total mass at most $C L$. This last bound by itself suffices for the tails of (5), with a possibly smaller exponent. Thus the compactness proof of (5) also applies to each $b_i$. The fixed exterior columns with small smooth real time smearings are a core in every graph norm. Indeed use the union over bounded cones in a distant exterior wedge. Take the dense span of their local vacuum columns in a smaller translated wedge by [wedge cyclicity](../../../FACTORIALITY_4D.md#L183), the boundedness into the graph norm after fixed smooth smearing and then an approximate identity. Apply (7) to their centred parts, retaining a strict exterior clearance and treating each bounded cone separately. All cluster points of the difference in (6) pair to zero with the image of that core under $(1+H)^\epsilon$, a dense set. Precompactness gives (6). When $N^2=o(L)$ the one-group bounds give $b_i\to0$ in each of the indicated negative norms.

The clipping in this argument is only in **first** vacuum norm for the original input. Equation (6) imposes no condition on $\gamma$ and makes no claim about the separate initial drops of the $b_i$. Those drops cannot be estimated by applying the unbounded multiplier $(1+H)^\epsilon$ to (6).

## The momentum contribution needed to cancel a surviving marginal

There is an extra constraint on (6) when $\gamma\to0$. In this paragraph take fixed positive gaps and set $R=1$. Pass to a subsequence along which (5) converges for the original and the individual marginal columns, writing
$$
                a=\lim a_n=\sum_i b_i,\qquad b_i=\lim b_{i,n}
$$
in all negative powers of $1+H$. Take subsequences also for the polar axes and the compact closures of the spatial assignments, using Hausdorff convergence in a fixed compact set and discarding empty groups. Each limiting support lies on the sphere. For every fixed small time smoothing of $b_i$, its column is in the real closed span of observations in arbitrarily small neighbourhoods of that support enlarged by the smoothing time. This follows from convergence on applying a Schwartz multiplier to the defining sequence and support of the real translates. This assertion has no relation between the convergence rate of supports and $d_n$.

Fix a nonzero marginal $b=b_i$, its limiting axis $e$ and $P=P_e$. Write $\mu_b$ for its spectral measure, defined on bounded energies first. There is $c>0$ such that for **each** open interval $I$ with closure in $(-c,c)$,
$$
 \begin{split}
     &\sum_{j\ge0} r_j <\infty,\qquad
           \sum_{j\ge0}\sqrt{r_j}=\infty,\qquad
       r_j=\mu_b\{2^j\le H<2^{j+1},\ P/H\in I\},\\
     &\lim_{n\to\infty}\mu_{a_n}\{H\ge1,\ P/H\in I\}=\infty.      \tag{8}
 \end{split}
$$
In particular a loss of the initial comparison at a fixed positive time would require unbounded high-energy weight of the original columns in arbitrarily narrow disjoint intervals of this ratio. The sums concern the limiting column and the last assertion concerns the original sequence.

To prove this, let $k$ be a real even smooth time probability density supported in $(-1/32,1/32)$. Take a nonzero smooth real function $f$ supported in a short interval about zero, with nonzero integral. For small $c$ and $|v|\le c$, the real pairing
$$
 \operatorname{Re}\left\langle
    H^{1/2}\widehat k(d_n H)a_n,\
       e^{iu(P-vH)} H^{1/2}\widehat k(d_n H)b
                        \right\rangle
$$
vanishes for $C d_n<|u|\le u_0$, with $u_0$ fixed sufficiently small. Indeed the spatial translate of the limiting polar part is wholly on the inner or outer side for each of its two signs, with clearance at least $c_0|u|$ before time and width costs. The two memberships of $A_n$ thus give commutation with the entire translated polar join for the small real time variations, including both smearings. For fixed $n$ use the defining approximants of $b$ sufficiently late for those strict clearances, then take their limit. The differentiated real pairing is justified by rapid decay, or by differentiating the imaginary pairing on the open interval. For $b$ against itself the same assertion follows by disjointness. For $b_j$ from any other group against $b$ there is vanishing even for $|u|\le Cd_n$, by the fixed gaps.

The first vector has squared norm at most $C\delta_n/d_n$ where $\delta_n\le C\sqrt{\gamma_n}$ by (B). The second has squared norm at most $C/d_n$ by the band bounds. Integrate in $u$ against the autocorrelation of $f$ supported in $(-u_0,u_0)$, then in $v$ against any nonnegative smooth $w$ compactly supported in $(-c,c)$. With the nonnegative spectral multiplier
$$
             M(E,p)=E\int w(v)|\widehat f(p-vE)|^2\,dv
$$
we get
$$
 \left|\operatorname{Re}
          \langle a_n,M(H,P)|\widehat k(d_n H)|^2 b\rangle\right|
                       \le C_{f,w}\sqrt{\delta_n}\longrightarrow0. \tag{9}
$$
Using $b$ on both sides gives a uniform bound. Fatou's lemma gives $\int M\,d\mu_b<\infty$. In the formula for $M$ change variables to $p-vE$. It is bounded, bounded below for $E$ large and $p/E$ in any compact interval where $w$ is strictly positive, and rapidly decreasing in $E$ for $p/E$ at fixed positive distance from $\operatorname{supp} w$. Taking $w$ positive on $\bar I$ proves the first sum in (8).

Now choose a nonzero $w$ supported strictly inside $I$. The same pairing with $a$ replacing $a_n$ in (9) is **exactly** the self-pairing of $b$ at each sufficiently large $n$, by the cross-group vanishing. It tends to $\int M\,d\mu_b>0$ by dominated convergence. Positivity is strict since the Fourier transform of $f$ cannot vanish on an interval, $b$ is nonzero and its projection onto the vacuum vanishes.

If the second sum in (8) were finite, the difference of the two pairings would tend to zero. On fixed bounded energies use strong convergence. The tail outside the indicated ratio interval is uniformly small by rapid decay. Inside it use Cauchy–Schwarz separately on each dyadic band and the uniform mass bound of $a_n$ and $a$ on that band. This costs $C\sum_{j\ge j_0}\sqrt{r_j}$. If instead the last assertion of (8) failed, take a subsequence with bounded total mass on the indicated set. Its limit has the same bound by bounded-energy convergence. Cauchy–Schwarz on the whole tail would then cost $C(\sum_{j\ge j_0} r_j)^{1/2}$. Either conclusion contradicts (9). The argument uses the actual small initial interval only on the original $A_n$. It does not transfer the initial estimate through spectral clipping.
