# Spatial Wilson measurements of quadratic currents on a reached grid

Use the actual unselected straight history on a fixed compatible periodic comparison cube. The microscopic limit is always first with the physical observing mesh fixed. The [strength and marked prefix estimates](../../../MICROSCOPIC_WILSON_LOCALISATION.md) are used with $\theta_j=P_j/j$, where $P_j$ can increase by fixed powers of $1+\log j$. We use the [fourth moment and through estimate](YM4_Reflected_Wilson_Intervals.md) on the same cube. All real traces below are real parts of normalised traces. The representation is fixed and nontrivial.

## Deterministic transports on the actual random field

Take a bounded-shape spatial polygon of diameter $O(a_j)$, with a fixed bound on its number of straight pieces and a positive clearance in these units for nonincident pieces. Use the straight slot geometry down to a sufficiently small fixed fraction of $a_j$ as comparison stop. Small graph perturbations are allowed with the uniform packing and nested rounding in the path construction. At a finer reached level $l$ with $1\le B=a_j/a_l\le j^{7/10}$ consider the deterministic reference product $D_l$ of its slots on $V_l$. This is the unitary product from the prepared deterministic singletons, not the microscopic word without its divisions. Use a common regular extension on the local weak patch, with an arbitrary unitary default on failure. For every finite $p$,
$$
                     \|\|D_l-1\|\|_p\le C_p P_j\sqrt{B/j}.         \tag{1}
$$
The quantity inside the probability norm is independent of the choice of frame at the initial point. The use of a regular extension here and below can be made by folding a passing rectangle with polynomial margins about the entire polygon. The logarithmic or polynomial physical scale ratios in this note leave the working cube much larger than all those margins. The complement of such a passing event has probability smaller than every inverse power of $j$. Two extensions agree to the same accuracy in the products by the exponential tails of the deterministic references.

Here are details of the estimate. Work on one ordinary transition to the next coarser level, with the coarse links and choice variables held. In the [forest coordinates of the reverse estimates](../../Working/YM4_Local_RG.md#a-regular-separating-region) centre the remaining links at the deterministic stationary input $\Xi(V)$ for this step. Use real group log differences $z_e$ about this input, in fixed frames. On the regular patch their absolute maximum is $P_j/\sqrt j$ outside probability $O_N(j^{-N})$ for every $N$. Indeed use the actual small plaquette and last chord estimates at both levels, compare to the flat forest extension on the fixed blocks by the chord and drift comparison, and use the stationary local solution bound or its convolution estimate for the centre. The weak solution and its chart can be taken on the common folded patch since the longer terms obey the same exponential bounds. All estimates here concern polynomially many sites of the true joint law, without requiring a uniform conditional failure bound.

For completeness the elementary integration formula on this patch is as follows. Let $\Gamma$ be the Hessian of the one-step classical energy including its normalised chord exponent in units of the incoming strength $X$, at its stationary input. Use the principal section with a large polynomial margin. The [uniform precision bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2818) gives $\Gamma\ge c1$ with exponential row decay. Thus $\Gamma^{-1}$ has bounded exponentially weighted row sums at a smaller rate, by conjugation. For an interior coordinate $e$ and smooth polynomially bounded $A$ with polynomially bounded first derivatives there, supported by continuation on the regular charts, the estimate used below is
$$
   |\mathbb E\, z_e A|
    \le \frac{P_j}{j}\,
       \mathbb E\left[|A|+\sum_f e^{-c\,{\rm dist}(e,f)}
                                              |\partial_f A|\right]
                              +O_N(j^{-N}).                      \tag{2}
$$
Here fixed constants or a fixed increase of $P_j$ are understood. The derivatives are only in the input at fixed output. A continuation agreeing on the high-probability event is sufficient.

To verify (2), in the exact joint integral restrict a polynomial patch with spare margin to the regular branch by smooth link cutoffs in the small charts, equal to one at the stated tolerances and with a larger tolerance by a fixed factor. Include fixed exterior regularity conditions beyond the derivative patch. Differentiating a taper costs a polynomial on an event smaller than every inverse power, by increasing the initial logarithmic tolerances. For the scores one can work with the truncated drift computation of the reverse estimates, with width $j^{24}$ and larger polynomial margins. The resulting change of integral of any bounded polynomial-size integrand is negligible by the per-link log discrepancy summed over the cube. No derivative of a decision outside its passing chart is needed. Inside the derivative patch the forward choices are the regular ones. The lower order terms have bounded differentiated rows by the frozen auxiliary argument in the proof of (7) there, including the Haar term. For a direct use of the exact incoming density use the [one-link finite difference](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) on the local log comparison; its uniform second derivative bound comes from the last noise. Equivalently integrate the smooth local expression before restoring the uniformly small log error. Use the true conditional density, with the **incoming and chord** classical terms together. Their first derivatives vanish in sum at $\Xi(V)$ on the passing fold, by the stationary equation of [the regular lift](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2573). Taylor's formula with the exponential derivative sums has error at most $C X\|z\|_\infty^2\le P_j$ per coordinate in the force after subtraction of $X\Gamma z$. Missing terms at the outer margin and the truncation of the saddle contribute negligible errors on the interior. Integrate by parts at the interior coordinates, multiply by $\Gamma^{-1}/X$ and discard its exponential tail before the boundary. The inverse depends only on the held coarse data. Use the polynomial bound for the exact incoming log derivative on the sparse-comparison exceptional event. This proves (2) with errors in ordinary expectation. The use of a taper on the input can be justified by first holding the data beyond the derivative region and multiplying the unnormalised integrand by the smooth cutoffs. There is no derivative of a characteristic function of global sparseness.

In the same fixed local frames compare the ordered product $D(z)$ of the deterministic input slots with $D(0)$. Choose the common basepoint on the input, before the endpoint identification of the stationary pullback. The derivative in any one coordinate of the full product has bounded norm. Indeed each real slot is unitary and the sum over slots of their derivative bounds at one link is bounded by packing and exponential locality. Each slot has bounded summed first and second derivative norms on the smaller regular charts, uniformly in its earlier history, by the [prepared reference bounds](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3283). These are also bounds after the restriction of the analytic deterministic singleton to the physical diagonal. Terms outside the comparison patch can be discarded to arbitrary polynomial accuracy, including after differentiation on the smaller chart. No bound on the norm of a long product at complex arguments is needed.

Write $D(z)-D(0)$ by replacing one slot at a time, keeping the preceding real partial product and the subsequent product at zero. In the changed slot take its first Taylor term at zero and a remainder bounded by $P_j/j$. Pair this telescoping identity with the matrix $D(z)-D(0)$ times its Hilbert–Schmidt norm to power $2k-2$, for $k\ge1$. Apply (2) to every coordinate in the first Taylor term. The two partial products have norm bounded by one and a bounded derivative at each link. When a derivative hits the paired matrix power it costs at most $C_k\|D(z)-D(0)\|_{\rm HS}^{2k-2}$ by the preceding derivative estimate. Summing the Taylor coefficients per slot costs a constant. Thus with $l_0$ slots and $d=\|D(z)-D(0)\|_{\rm HS}$,
$$
       \mathbb E d^{2k}
             \le C_k P_j l_0 j^{-1}\mathbb E d^{2k-2}
                                 +O_N(j^{-N}).
$$
Use boundedness of $d$ for the undifferentiated terms. The Poincaré or concentration constant of an unrestricted conditional distribution has not been assumed.

On the passing fold $D(0)$ is conjugate to the next deterministic product by cancellation of the pullback connectors. The reference division is one at the identity. Thus the $L^{2k}$ difference of the two distances to identity is at most $C_k P_j\sqrt{l_0/j}$. The numbers of slots decrease geometrically to a bounded count. At that last stop the contractible deterministic product differs from identity by $P_j/\sqrt j$ in every fixed moment: in a local tree gauge use the plaquette estimates and the first derivative and support bounds at the flat field. A logarithmic-square collar suffices for the tails. Sum the geometric estimates to prove (1). In particular a real normalised trace differs from one in second norm by at most $C P_j B/j$, by unitarity.

## Conditioning the divided readings

Use a smaller starting width $a_*=a_j/B_*$ on the straight hierarchy with $B_*\asymp j^{69/100}$. The spatial sampling family in a tube of width $c a_*$ is the one used in (8) of the reflected interval calculation. The coarse polygon at that width has its corners on the corresponding mesh with the fixed separation allowances there. Keep the divisions through the earlier comparison stop of size comparable with $a_j$, so the remaining factor from a cut at $a_l$ to that stop costs $O(P_j B/j)$ in log. Here and below the coarsening can use an earlier fixed list of comparable intervals rather than silently changing the rounding of an edge. Only families satisfying the stated straight slot bounds are used. Denote one such averaged real reading by $Y_\alpha$.

Consider two such families whose entire tubes at their specified times are at distance at least $c a_j/L$ with $1\le L\le C B_*$. Take a reached stop at $a_l$ with
$$
                       B=a_j/a_l\asymp L(1+\log j)^4.
$$
At fixed $j$ take the microscopic cutoff sufficiently fine. In particular the two sets of stops and words are on a common history. This construction allows a finer stop than the starting width of the graph series. Then
$$
 \begin{split}
  \|P_{V_l}Y_\alpha-1\|_2 &\le C P_j L/j,\\
  \big|\mathbb E(Y_\alpha Y_{\alpha'})
     -\mathbb E[(P_{V_l}Y_\alpha)(P_{V_l}Y_{\alpha'})]\big|
                                      &\le C_D j^{-D}             \tag{3}
 \end{split}
$$
for each fixed $D$. The first line holds for either family alone at any of the specified stops, with the indicated count of slots.

Indeed the conditional integral at the reached grid is the marked density divided by the scalar density, since the transitions are positive and normalised before inserting any marks. On the sparse event require also the absence of failures within $j^{40}$ sites of either contour. Use the [relative component estimate of the marked calculation](../04-Wilson-RG/YM4_Marked_Suppression.md) for that ratio. A marked record reaching a failure there has size at least a constant times $j^{40}$, and the cost of opening the components it touches is absorbed in the exponential tail. Explicitly that price is at most $C j^{13}(1+|A|/j^{24})$ in the log for a support $A$ reaching them. Total costs $O(B)$ even without the small local strength are harmless for this deletion. The remaining ordinary records may be evaluated on the regular fold with negligible errors by the same support estimate.

On this fold use the deterministic singleton plus error expansion of Lemma 3 of the microscopic localisation calculation. The ordinary perturbing records have total sum $O(P_j B/j)=o(1)$ and the remaining deterministic factors are unitary. Therefore the whole open correction to the deterministic product is at most $C P_j B/j$. Together with (1) and the remaining scalar factor this gives the first line on the good event. For the two families the records connecting their slot sets have length at least $c(1+\log j)^4$. Their absolute sum is smaller than every inverse power after all incidence counts. The completion of the other slots still costs at most $\exp(C P_j B/j)$, a bounded quantity. Records restricted to a single path coincide with its individual ones by restriction to complete bins and separate divisions. Hence the product expression holds on the good event. All bounds hold before averaging the two independent paths. The exceptional contribution in (3), including that of the individual conditional means, is smaller than every inverse power by Hölder, conditional Jensen and (8) of the reflected interval calculation. Here the averages must precede the estimate on the exceptional event. This proves (3) for the actual conditional law, even though individual microscopic divided traces have no uniform ordinary second moments.

## The three offsets

Take an offset grid in three dimensions with spacing comparable to $1/B_*$ on a box of width $\gamma$, $B_*^{-1}\ll\gamma\le c$. Assume the four-dimensional distance of the tubes of two distinct samples is at least $c a_j$ times their offset distance. Use weights of bounded total absolute mass and of individual size at most $C(\gamma B_*)^{-3}$. For the resulting average $Z$ of $j(Y_\alpha-\mathbb E Y_\alpha)$ one has at a common stop $1\ll B=a_j/a_l\le j^\kappa$, for small fixed $\kappa$,
$$
          \|Z-P_{V_l} Z\|_2^2
              \le C P_j\gamma^{-3}\big(B^{-1}+j^2 B_*^{-3}\big).
                                                                    \tag{4}
$$
Here $j$ is an index. All norms are in ordinary joint probability on the comparison cube.

Indeed for offset distance above $C(1+\log j)^4/B$ the contribution to the conditional variance is negligible by the second line of (3) at the common stop. For distinct offsets of separation comparable to $1/L$ closer than that threshold apply (3) instead at their own finer stop. Their unconditional covariance multiplied by $j^2$ is at most $C P_j L^2$. The covariance of their predictions at the common stop costs at most $C P_j B^2$ by the first line, absorbed by increasing $P_j$. The pair mass per dyadic class is at most $C\gamma^{-3}L^{-3}$. Sum over $L\ge cB/(1+\log j)^4$. Equal indices cost at most $C j^2\gamma^{-3} B_*^{-3}$ by the fourth moment estimate. The choice $B_*\asymp j^{69/100}$ above $j^{2/3}$ is essential here.

One offset is Euclidean time. For the spatial offsets prescribe a linear isomorphism from the other two parameters to the normal two-plane of each edge. At a turn from oriented unit axis $v$ to $w$ write $n=v\times w$. For incoming displacement $a w+b n$ take outgoing displacement $(-a+\lambda b)v+b n$, moving the common vertex by $(-a+\lambda b)v+a w+b n$. This preserves transverse coordinates along a segment. The two incident rays of different samples are separated by a fixed multiple of parameter distance. Indeed the common normal difference suffices if $|b|$ is a fixed fraction of that distance in the difference of the two parameters. Otherwise the two in-plane offsets have opposite signs in the incoming and outgoing coordinates. Nonincident clearances persist for a small enough parameter box.

For planar polygons the list of linear maps closes with $\lambda=0$ by the accumulated parallel rotation. For a general template one can include a short routing segment in a free part with successive directions
$$
                e_1,\ e_2,\ e_3,\ e_1,\ -e_2,\ -e_3,\ e_1
$$
in local axes. Match the two lengths in each transverse direction and split the longitudinal length into three positive parts. This is a simple detour. The zero-shear transport around the loop is a rotation by a multiple of $\pi/2$ in the initial normal plane. In the frame transported without shear the indicated turns give alternating upper and lower shears. Three shears with parameters $1,-1,1$ give a quarter turn up to orientation, and four with parameters $1,-2,1,-2$ give minus identity. The coordinate signs can be absorbed in the parameters. Thus the offset maps can be closed. Round the vertex levels on a grid of step $20a_*$ using common rounding for a shared coordinate. Choose a sufficiently large fixed multiple of $1/B_*$ for the offset spacing. Rounding and the path spreads then fit inside the pair clearance. Use compatible temporal placements. Further independent template translations or choices with the same bounds can be averaged after (4) by the triangle inequality.

## The response at the retained weak field

Take $B$ comparable to $j^\kappa$ with $\kappa$ sufficiently small below. Write $A=\sqrt{X_l}\log V_l$ in a common coordinate tree frame, with smoothly clipped logs. Write $\ell_\alpha$ for the derivative of the sampled deterministic group holonomy at the flat field on this grid. It is a colour-diagonal linear current. Write $\mathring G=G-\mathbb E G$ and let $c_\pi>0$ be the negative second derivative of the real normalised character at identity in a unit Lie direction. The measured variable
$$
       -\frac{2X_l}{c_\pi}\sum_\alpha w_\alpha\mathring Y_\alpha
$$
differs in second norm from
$$
             \sum_\alpha w_\alpha
                    \int\mathring{|\ell_\alpha A|^2}
                                      \,d\mathcal P_\alpha         \tag{5}
$$
by at most
$$
   C P_j\left\{\gamma^{-3/2}
       ( B^{-1/2}+ j B_*^{-3/2}) + j^{-1/2} B^{C_0}\right\}.       \tag{6}
$$
The $w_\alpha$ are the averaging weights, $\mathcal P_\alpha$ the graph law and $C_0$ a fixed exponent. Finite template lists can use one extending root tree. The physical scales and observation lists are fixed before the microscopic limit.

Use the regular calculation of (3) at this stop. Work on an enlargement by $C B$ in reached units with room for exponential tails beyond $c B$. In tree frames the links have logs bounded by $C P_j B^2/\sqrt j$ except at cost smaller than every inverse power. The deterministic product is a group transport in the representation. The group derivative is common to the representations by the stationary lift and cancellation of connectors. The real trace has zero first derivative, and quadratic term $-c_\pi|\ell_\alpha A|^2/(2X_l)$ by the trace metric on a simple algebra. The third order remainder costs $C P_j B^{C_0}j^{-3/2}$ by differentiating the unitary product on the real segment, using the uniform slot derivatives and polynomial slot count.

For the perturbing records subtract their flat value as a scalar for each path. The derivative sum on the smaller charts is $C P_j B^{C_0}/j$ by Cauchy, using the $O(P_j B/j)$ perturbation and differentiating also the remaining deterministic slots. The change costs at most $C P_j B^{C_0}j^{-3/2}$ after increasing $C_0$. The numerical transport of the divisions costs $1+O(P_j B/j)$ and the constant disappears by centring. The exponential truncation errors and the unused terms on rare events are negligible as in (3), using the crude polynomial bounds for the clipped Taylor polynomials. Apply (4) and $X_l\le C j$ to obtain (6). The leading random form in (5) is evaluated in the original reached law.

## Replacing the linearised lifts inside the quadratic reading

In (5) one can use the signed edge current $l_\alpha$ of the offset polygon itself rounded on the $a_l$ mesh. Use the same rounding on shared segments. The extra squared error is at most
$$
           C\gamma^{-3} B^{-1}+C P_j B^{C_1} j^{-c_1}.           \tag{7}
$$
Here and below the fixed positive $c_1$ can be decreased and the fixed power $C_1$ enlarged. Choose $\kappa$ small after these powers. The small graph spread is at scale $a_*$, much less than $a_l$.

We give the current and moment details. The derivative in one colour of an open deterministic slot has boundary exactly its two coarse endpoints with signs, by gauge covariance. In a subdivision of the rounded centre polygon allocate to each slot the matching bare segment and short connectors to its actual two endpoints. The internal connectors telescope. Removing this bare assignment leaves a closed current per slot with exponentially summable coefficients about that slot by the deterministic derivative bounds. Such a current has a plaquette filling with the same property at a smaller rate: close each edge to the root along coordinate paths and fill the resulting loop in the corresponding rectangle at polynomial cost in its distance. The paths cancel by zero divergence. One can do this on the cover with an exponentially small tail at the comparison boundary; for the finite chart truncate and close the cut edges on that boundary before applying the same argument. Thus $\ell_\alpha-l_\alpha=d_4^* q_\alpha$ up to negligible tails, where $q_\alpha$ has uniformly bounded absolute mass per slot with exponential distance weights. The polygon current itself has a filling of polynomial size in its $O(B)$ box.

Here is the use of moments for these and subsequent linear functionals. On the regular charts the readings of a closed current $l=d_4^*u$ are the contractions of the actual rooted plaquette logs with $u$ up to $P_j B^C/\sqrt j$ for polynomial-size lists and fillings. This is the plaquette Taylor expansion in the common frame. Its exceptional cost is negligible by clipping. For products through any fixed order, the reached integration identity used in (4) of [the reached spherical calculation](YM4_Reached_Spherical_Layer.md#from-the-cover-trace-to-regular-readings) contracts one chosen component in turn with each of the others, with error $C P_j B^{C_1}j^{-c_1}$. Indeed insert the product of the remaining components in that identity, using the fixed moment bounds there for the error multiplier, and sum the polynomial counts. The contractions for closed currents are
$$
                  (u,\mathcal K u')=(l,G l') ,
$$
with a colour delta and the actual reached matrix $G=(Q+d_0d_0^*)^{-1}$. For centred products of two readings the internal pair cancels, leaving the two cross pairings at fourth order. This is a finite number of integrations by parts in the Yang–Mills density.

For two offsets with template distance lower bound $r$ in reached units the estimates for contractions are
$$
 \begin{array}{ll}
            C B/(1+r) &\text{for two ordinary currents},\\
            C B/(1+r)^2 &\text{with one difference current},\\
            C B/(1+r)^3 &\text{with two difference currents}.
 \end{array}
$$
Indeed use the cover kernel $G$ bounded by $C(1+|x|)^{-2}$ and its one or two differences, costing one further inverse distance each. Sum along the second list by counting $O(1+d)$ slots within distance $d$ of a point, then over the $O(B)$ first slots. Exponential tails of the difference fillings preserve these estimates. For a separation below the rounding error use $r=0$. In the centred difference of the two squares every surviving pairing therefore costs at most $C B^2/(1+r)^4$ plus the moment error. Sum using $r$ of order $B$ times the offset distance outside the rounding range. The mass within $r\le L$ for $L\ge1$ is at most $C\gamma^{-3}(L/B)^3$, including equal offsets. This proves (7).

## Allowing changes of the two offset frames

Add a common translation chosen on the $a_l$ lattice in a four-dimensional cube of radius $\epsilon a_j$, with weights of total mass one and at most $C(\epsilon B)^{-4}$ each. Write $\gamma\ll\epsilon\ll1$, $B^{-1}\ll\gamma$. After this additional averaging one may remove the three small offsets in the quadratic expression, retaining the translation. The change has squared norm bounded by
$$
         C\epsilon^{-4}\gamma^{1/20}
                             + C P_j B^{C_1}j^{-c_1}.             \tag{8}
$$
In particular the two-plane offset constructions need not agree between different polygons in a signed combination.

Here is the estimate. In each of the four pairings in the squared error use independent translations for the two factors. Conditional on all other choices the relative translation has atom weights at most $C(\epsilon B)^{-4}$. For parallel segments the contraction bound is $C/(d+1/B)$ with $d$ their transverse supporting-line distance in template units by the same summation as in (7). For perpendicular segments it is $C[1+\log_+(1/(d+1/B))]$ using the two perpendicular summation variables and distance in the remaining two directions. Consequently the ordinary integral of the $5/2$ power of a contraction in the relative translation over a fixed box, in counting measure divided by $B^4$, is uniformly bounded. This uses three transverse variables for parallel lines. Take $r=\gamma^{1/8}$. The set where any of these distances before or after offset is less than $r$ has normalised counting volume at most $C r^2$. Hölder for the products of two contractions costs at most $C\epsilon^{-4}r^{2/5}$ there. On its complement the changed supports move by at most $C\gamma B$ lattice units. The first-difference kernel estimate and the $O(\gamma B+1)$ possible end discrepancies per segment bound the change of a contraction by $C\gamma r^{-3}$. Multiplication by another contraction costs at most $C r^{-2}$. Subtract the terms before summing on the complement. Since $\gamma r^{-5}\le\gamma^{1/20}$ this proves (8). The statement applies also to extra averages of templates uniform in their fixed clearances.

## Two separate curvature readings from a signed choice of paths

Use two separated spatial squares in template units, with small, independently chosen spatial translations of each. Take the translations on the grid $1/B$ with masses from fixed smooth compactly supported probability densities by normalised Riemann sums. Let $l_1,l_2$ be the two resulting averaged oriented loop currents, at a common chosen time. They are deterministic currents before application to $A$. Use the same tree for both sets. The scalar
$$
                         (l_1 A)\cdot(l_2 A)                     \tag{9}
$$
admits an estimator made from the averaged spatial adjoint readings at compatible times within $C\epsilon a_j$ of this time. Its error in second norm on the comparison cube is at most $C j^{-\alpha}$ for some fixed $\alpha>0$. The two square and translation geometries are fixed in template units. The constants and exponent may be made common to a fixed finite list.

To construct it, choose opposite corners on each square. Use either two-edge route between them with fixed directed endpoints. Complete either choice at the two squares to the same simple circuit by two connecting paths. At the ends use a perpendicular approach to the square plane. All four completed polygons can have a common positive separation of nonincident pieces, and include the routing segment above on a connector. For example choose the paths first at the central positions. After the short perpendicular leads use disjoint rectilinear routes in the complement of the two small boxes, enlarging the working box if necessary. Such routes can be obtained by approximating two disjoint simple piecewise linear arcs with disjoint tubes, clearing the boxes and leads except at the endpoints. In a small end box move the first bend with its square and use a succession of three coordinate segments of nonzero lengths to return to a fixed point of the route. Take the translation supports small enough to preserve these clearances. A finite subdivision of larger translation supports with the same disjointness can be used. The extra short six-turn detour is in a separate empty box. Rounding uses identical endpoints and routing for the common pieces. For the small area changes at rounding one may choose initial template sides and positions on a common lattice and move by integral grid steps so that at the retained grid the current identities below hold literally. For successive finer offset rounding an $O(1)$ lattice discrepancy at this retained grid is allowed by (7)–(8).

Take the mixed alternating difference over the two choices, with the signs giving the indicated orientations, of one half of the centred squared currents in (5) after the replacements. At each translation the two connectors cancel. If the four current arguments are $a,a+b,a+c,a+b+c$, then
$$
 \tfrac12\left(|a+b+c|^2-|a+b|^2-|a+c|^2+|a|^2\right)=b\cdot c.
$$
Average the two square translations independently. The result is precisely the centred version of (9), averaged over the remaining common translation. This uses no product of overlapping unrenormalised insertions.

The last common translation can be removed from (9). Indeed a spatially averaged square has link coefficients of size $C/B^2$, first spatial differences $C/B^3$, and support in a spatial cube of side $C B$ at one time. A spatial displacement by $C\epsilon B$ changes its coefficient count norm pointwise by $C\epsilon/B^2$. The kernel bound $C/(1+|x|)^2$ summed in three dimensions up to $C B$ costs $C B$. A temporal displacement $a$ with $|a|\le C\epsilon B$ changes the kernel by at most
$$
                 C\min((1+|x|)^{-2}, |a|(1+|x|)^{-3})
$$
at spatial separation $x$, by the uniform first difference estimate. Its spatial sum is $O(B\epsilon(1+|\log\epsilon|))$ when $\epsilon B\ge1$. Thus the change in any of the contractions of the two smeared currents is at most $C\epsilon(1+|\log\epsilon|)$. Use the fourth-order identity and subtract to bound the squared second-norm error of the product, with the same additional moment error as in (8). Add back the deterministic expectation of (9) under the comparison law. All scalar centring constants use this same law throughout.

For example take $\gamma=B^{-1/20}$ and $\epsilon=\gamma^{1/200}$ after choosing $\kappa$ sufficiently small. Then (6)–(8) and the last displacement estimate cost a fixed negative power of $j$ in second norm. The powers can be kept after a fixed polynomially small reduction in the exponent of the conclusion. The procedure uses one compatible spatial hierarchy with all extra grid offsets on it. The time lists per template and all position and choice counts are polynomial in $j$. The graph average for each polygon remains a single reading.

## What is measured after the limits

For the adjoint representation the inputs to (9) can be taken as genuine sharp variables in the local algebras of their assigned neighbourhoods, under the hypotheses of [the invariant-contact argument](YM4_Invariant_Contacts.md), in particular the indicated chord allowance for its small squares. Here are details on the probability representative because the estimator uses the original joint law.

At each fixed observing scale and spread the ordinary graph reading on the selected row is continuous in second norm under time translations. Use the [proof on the selected row](../../Working/YM4_Sharp_Row.md#opening-the-time-separation) with the corner normals and interpolation of the polygon calculation. For each corresponding edge the two independent sampled graphs have positive separation almost surely: a contact would give occupation at least a constant times the resolution at every sufficiently fine level by the bounded slopes, contrary to the occupation sum. For two incident perpendicular arms from different samples a contact requires each of the longitudinal distances from the turn to be bounded by the other times the small slope, since both begin on their prescribed common coordinate levels. Thus both must vanish and the two independent endpoint heights would be equal. Nonincident pieces are already separated. Consequently a fixed stop with clearance exists for almost every pair, including the fixed reflected copies. The two-input restart estimate and convergence on the retained grids as the time separation closes apply to this pair, using the actual transported divisors. Almost sure rounding on these grids uses the endpoint densities and the transverse series in the interior. For uniform integrability use the original occupation majorant on the reflected roots, with any fixed multiple of its coefficient, and the reflection Cauchy estimate for moving one time. This is the argument of (3)–(4) of the selected-row proof. All path lengths in starting units are fixed at this passage. It gives the same vanishing second-norm translation difference for the polygon. Thus projection onto the continuous row leaves this variable unchanged.

The [polygon graph identification](YM4_Polygon_Rows.md#genuine-multipliers-when-there-is-strict-chord-room) with [the extension to centre-trivial targets](YM4_Invariant_Contacts.md) now applies to the ordinary reading. Any change of the auxiliary scalar stop of an individual fixed staircase uses finitely many coarser divisions, each nonzero with the earlier estimates. For arbitrary sampled graphs, changing the finitely many scalar levels above their starting width can alternatively be treated by weighting the graph law by their factor ratios. At fixed scales these weights are uniformly bounded and converge on fixed retained grids along a common extraction by the marked contraction and almost sure rounding. The same dominated path arguments and graph identification apply first to simple choices of weights and then by bounded convergence. In particular the measurement uses bounded functions of the real sharp variables and does not use any measurement of their microscopic errors.

The uniform errors (3)–(9) are on the unselected comparison cube. In using a local estimator on another period one must transport the same prescription and use the cell comparison, or redo its moment bounds there. The individual constants in the estimator may be retained from the comparison cube. For each fixed observing index the number of labels is finite and all these constants are bounded in the microscopic limit. One can take a common subsequence for their values. When a choice of a bounded function of the observations is discontinuous on a set of positive limiting measure, approximation at continuity sets must precede the passage to the selected probability. The raw values at the cutoff cannot be recovered merely by allowing arbitrarily fine partitions after that limit.
