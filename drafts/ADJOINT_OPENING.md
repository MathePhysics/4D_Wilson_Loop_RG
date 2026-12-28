# A positive physical opening in an adjoint loop

This working argument builds on the [marked estimate and the shrinking neighbourhoods](MICROSCOPIC_WILSON_LOCALISATION.md) and the [one-bond calculation](MICROSCOPIC_WILSON_CUTS.md). Here the two sides are already separated in physical units **before** the microscopic limit. The norm is the sixteen-copy reflected cell norm $Q_K$ of the [local averaging lemma](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532). We do not take a norm of a bare divided trace as a function on the lattice.

## The target

Use a native spatial adjoint rectangle $C$ in a fixed large comparison cell, with the prescribed physical divisor and normalised adjoint trace. A coordinate plane perpendicular to two sides crosses their interiors, with fixed positive distance to the corners. Choose the usual compatible meshes and reflected copies. Denote the two open half cells by $U_-,U_+$. In the cell take the time coordinate of the rectangle to be zero.

**Theorem 1.** For any $\epsilon>0$ and $\zeta>0$ there are $d>0$ and two gauge-invariant lattice functions $A_{-,K}$ and $A_{+,K}$ such that
$$
   \limsup_{K\to\infty} Q_K(I_K(C)-A_{-,K}A_{+,K})<\epsilon .
                                                                    \tag{1}
$$
Each function is uniformly bounded in $K$ with a bound depending on the choices. Its links lie inside the corresponding half cell, at least $d$ from the cutting plane, within distance $\zeta$ of the original contour and within time distance $\zeta$ of zero. One can additionally prescribe an upper bound on the ratio of the time width to $d$. The two functions are on the original microscopic field with the original Wilson action.

The width $d$ and the two norms need not be uniform in $\epsilon$. Equation (1) is a claim about divided Euclidean probes. The two sides of (1) are not asserted to be bounded operators of equal norm on the transfer space.

### Scales used in the proof

Write $a_i=h_f M^{-i}$ for the ordinary meshes, decreasing towards the ultraviolet, with $N$ the microscopic depth as in [Theorem 1 of the localisation note](MICROSCOPIC_WILSON_LOCALISATION.md#statement). Use two ordinary indices $r<s<N$. Make the opening on the grid $a_r$ and restart the actual path readings at $a_s$. Use $b$ ordinary steps from $a_r$ towards the fixed stop for a local coefficient calculation, $b<r$. The choices, from outermost to innermost limit, are as follows.

1. Choose a large even gap $m$ and a larger tangential size $n$, both in units of $a_r$. We take $n$ polynomial in $m$.
2. Choose $b$ large at fixed $m,n$.
3. Take $r$ sufficiently large, then $s$ sufficiently large at fixed $r$, then remove the microscopic cutoff at fixed $r,s$.

The estimates are in the corresponding iterated upper limits. In particular an error denoted $o(1)$ for fixed $b,m,n$ tends to zero in $K$, then $s$, then $r$. The constants used to choose $m,n$ below do not depend on $b$.

## The endpoint readings and their division

Use only adjoint lines. Let $T^a$ be the infinitesimal adjoint matrices of an orthonormal basis of $\mathfrak g$ in the trace metric. They are real skew matrices and $-\operatorname{Tr}(T^a T^c)=c_{\rm ad}\delta_{ac}$ for a positive $c_{\rm ad}$ by simplicity. Define a vector-valued linear map on adjoint matrices by
$$
             F(U)^a=-c_{\rm ad}^{-1}\operatorname{Tr}(T^a U).
$$
It intertwines conjugation with the adjoint action, vanishes at the identity and has derivative the identity in Lie algebra coordinates at the identity. In expressions such as $F(\operatorname{Ad}U(P))$ the matrix $U$ in the definition acts on the adjoint space.

Choose coordinates $x,y,z$ with $x$ the normal to the cut. In $a_r$ units put the centre of the opening at a closest grid site on the original straight side. Use $x=\pm m/2$ for its ends. A displacement of the actual plane by at most one unit relative to the centre will be harmless. At each end allow elementary tangential squares normal to $x$ of a fixed integer side $h_*$, say $h_*=8$. Take their basepoints on an $h_*$-spaced square grid in $[2n,3n]^2$ in $y,z$ relative to the original straight side. Each has one incoming line from its own half. For example, from the old straight section at $x=\pm 10 n$ go in $y$, then $z$, then normally towards the plane to the basepoint. Take $n$ integral and, if needed, increase the two fixed length multipliers. These paths and the squares have no overlap except for incidence at the joint. The three rays at the joint have pairwise right angles. Work at sufficiently fine $r$ so that different openings and their reflected copies have fixed macroscopic separation.

The intended replacement of the old interval $P$ between the two outer ends at $\pm10n$ is the tensor of two transported $F$ vectors, one at each outer end, with the transpose at the far end. This replaces the adjoint matrix from one end to the other. At the second crossing use the reverse convention. Thus after both replacements the trace splits exactly as in [(3) of the one-bond calculation](MICROSCOPIC_WILSON_CUTS.md#L35), one invariant scalar on each side. We will include division matrices at the three-leg joints and a weighted sum over placements. These operations are performed separately on each half.

### The three-leg rule

We detail the small extension of the [open interval iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3220) used from $s$ down to $r$. At a joint of three segments leave the three ends open. The circuit round a terminal square is an open path starting and ending at the same site with the two indices retained. Only contract them with the third index after the iterations. Orient all ends outwards by the orthogonal metric. Along the ordinary arms keep the old rule. Subdivide in $a_r$ units and then by the ordinary factors so that distinct three-leg joints are never endpoints of one bin. Use the same connectors for every leg at a common end. At a vertex the common connector acts diagonally on the end indices.

After the ordinary single-bin divisions, for every subset $J$ of the three incident bins evaluate the open coefficient at identity divided by the empty density. Identify the remote indices with the incident ones along identity transports, so the result $B_J$ is an endomorphism of the tensor of the incident spaces. For the empty set and singletons it is one. For larger sets use $D_J=B_J^{-1}$ on the vertex indices when precisely $J$ has been selected there. This replaces the scalar adjacent-pair rule at that vertex. At a regular identity field $B_J$ commutes with the diagonal group by open covariance. Therefore $D_J$ commutes with all later common end connectors and can be carried back to the initial invariant tensor, in the order of application. If extending the numerical rule to noncovariant lists for the analytic estimates, average $B_J$ over diagonal conjugation before inversion. That extension agrees on the actual inputs. The order of the successive matrices is retained throughout.

Here are the norm and locality checks for this rule.

* Keep the disjoint-slot multiplication of [the open products](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2434) with a run ending at a three-leg vertex left open. It is associative and contractive in the same projective norm. A term on a partial selection of these three bins may have arbitrary tensor entries. The norm of applying a matrix to their joint end indices is at most a fixed dimensional constant times its matrix norm, by expansion in matrix units. A matrix close to the identity thus costs $1+C\|D_J-1\|$. All these constants are independent of $M$.
* Call any nonempty subset of a single star short, as well as the original singletons and ordinary adjacent pairs. The [packing geometry](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3242) is unchanged up to constants. There is bounded multiplicity, two distinct edges leaving the same joint separate linearly, and a set of bins not in one star and not short in the old sense contains two nonincident bins. There are no triangles of bins. In particular the long-output implication in that estimate still holds. The large block size can be fixed for this class before choosing $m,n$.
* The component expansion before division is unchanged. At the singleton reference $B_J=1$ and the perturbation has norm at most $C_M\eta$ in the notation of [the packing proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3325). The finite inversions are thus analytic on fixed smaller balls with the same rooted bounds. To insert them write $D_J=1+\sum_{I\subseteq J,\ |I|\geq2}E_I$, using subtraction on the three-element set. Keep the determining supports of all factors. Two such $I$ at one vertex necessarily overlap, so at most one can be used there in a disjoint selection. Join a used $E_I$ to the components sharing its bins, supplying singleton backgrounds at the other positions of $I$. At most three backgrounds are needed. This is the same rooted summation with bounded degree and constants times $\eta$. It gives the exponent and the first two derivative bounds with the same support reserves. In particular it is valid when only some of the bins of a star are selected.
* For the top derivative a variation hitting the set $Y$ is subtracted at identity on $Y$ itself. On a larger short selection $J$ its first variation at the reference is tensored with identities on $J\setminus Y$, so the proper-subset corrections already remove it. Thus there is no new linear term with a larger bin set. On a short star replace the scalar subtraction in [the top derivative](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3329) by the intertwining matrix on the used ends applied to their reference backgrounds. Its norm costs only a fixed factor. After division each short selection has value one at identity, so the connected correction there vanishes after subtracting the bare singles. In the individual preparation subtract the averaged value of the record at identity applied to the short bare runs. This is a covariant subtraction because that value intertwines the simultaneous constant action. Its sum is zero. The auxiliary Taylor correction and differentiation of the gauge orbit give the same [three jet identities](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3270). Thus the $M^{-2}$ gain on short inputs still applies. Summing over an old position at a specified bin gives the same $O(M^{-1})$ bound, up to a fixed factor, for this part of the derivative. For long output use the old gain from support length at least $cM$.
* The one-step integration sees open runs and their actual endpoint frames as before. The additional end transformations are bounded intertwiners after the integration. The [two exact changes](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3341) are made on each selected coefficient, before taking its end contraction. The null differences and assignment of a compensating exponential to each actual failure still hold in the open slot algebra. No product of invariant averages of separate open ends is used.

Consequently the finite ladder, with $M$ sufficiently large, has the same contraction and [inverse-strength source bound](MICROSCOPIC_WILSON_LOCALISATION.md#the-marked-contribution-of-one-step). A complete selected graph is divided by the ordinary factors on its segments and ordinary joins. At each vertex its initial dual tensor is the prescribed final dual tensor composed with the ordered product of its $D_J$ on the full star. This prescription is exact, since adding any later bin beyond the incident ends leaves the earlier numerical rule unchanged. In particular weights on one detached component use no slots on the other.

### Control at the joining grid

Write $X=X(r,K)$ for the strength at $a_r$. The divided marked lists there consist of the deterministic singleton reference and a remainder of rooted norm $O(1/X)$ including its mixed part. Indeed the earlier steps have a uniform bound on the ladder. In the last $cX$ steps before reaching $a_r$ all strengths are at least $X/2$ by bounded increments for sufficiently small fixed $c$. The marked folds can be taken of radius $D_0\log(2+X)$ even on the preceding finer grids by [the strength lower bound](MICROSCOPIC_WILSON_LOCALISATION.md#L103), since the fourth power of that radius is smaller than the reserved failure price there. Use the geometric recurrence on those last steps. This reasoning only needs $s-r$ sufficiently large at fixed $r$. The same bounds hold on compatible repeated periods.

## A perturbation on a complete interval

The old contour at mesh $a_r$ still has a large number of bins. We modify only the indicated intervals of length $20n$ at the openings. We explain how to use the usual iteration at all coarser levels, even though the detached graph has a different number of slots.

Write $P_j$ for the old string of slots in interval $j$ and $P'_j$ for its two detached ends and their squares. Include the new paths from the outer ends in $P'_j$. The interval endpoints on the old straight contour are ordinary subdivision sites. Regard the replacement as a tensor with the two old outer indices open. For a full selection of $P'_j$ contract the trivalent ends as above. Sum independently over the two choices of square with real weights specified below. This is a linear map to the old two-index space.

Let $\mathscr A$ be the marked polynomial on the old slots before extraction of the failure labels. For a set $J$ of openings let $\mathscr A^{J}$ be the analogous divided polynomial for the graph with just those replacements. They have the same scalar body. On deleting the slots $P_j$ or $P'_j$ for $j\in J$, their restrictions agree. To arrange this keep the same bare slots outside the change and the same connectors at their ends. In the packing rules every bin selection uses only its own preimage and the divisions for its own selected adjacencies or ends. In particular no division between the last exterior bin and a missing bin is made. The deterministic and raw records on the common selections can be made identical by using fixed roots, gates and corrections for each slot set and its own determining support. In the failure repair restrict every polynomial, including the compensating exponential, to that same selection. The connected expansion and both inversions commute with this restriction.

For an old selection $S$ take its old coefficient plus the following terms. For each nonempty $J$ with $\bigcup_{j\in J}P_j\subset S$ add the coefficient in $\mathscr A^J$ for which precisely these complete strings in $S$ have been replaced by the $P'_j$, with the indicated end maps and the multiplier $\prod_{j\in J}\tau_j$. Call the resulting polynomial $\mathscr A(\tau)$. This definition includes partial selections of any *unmodified* interval. In particular the coefficient of the whole contour, after extraction, is the desired linear combination of the physical graphs run to $a_r$.

### Bounds for the extra records

The new logarithm is the old one plus records containing the whole old string of each participating variation. Here are details of this assertion. In $\log\mathscr A^J$ split off the records missing every selected $P'_j$. Their exponential is the restriction of $\mathscr A$ outside the corresponding old strings, including all scalar variables. From the remaining exponential take the required full coefficients on the $P'_j$ and apply the endpoint maps. Every surviving record in this second calculation touches a required slot. Insert the resulting tensor with the whole old string $P_j$ recorded for each participating opening. Multiplying by $\mathscr A$ automatically kills terms of the first exponential that would reuse a slot of a removed string.

Connect the openings in a term by the records touching several required strings. The sum over products on disconnected components is exactly the exponential of the connected terms, by the selection rule just checked. Incompatible uses of exterior slots or failure labels vanish in the product. Distinct components using separate old runs are joined in the prescribed order if the runs become consecutive. Hence the claimed list is obtained by keeping the connected terms. For each incident record use one of its required slots as the root. There are at most $C n$ slots per opening and a fixed number of openings. The extra supports joining an old string and its two caps cost $C_n$ in the weighted norm. A record joining distinct openings retains its original distance charge. An exterior root on a term can be charged to one of its records with that root, using the incidence estimate, or lies on an added support in an opening. The fixed number of required slots bounds both the number of factors and the partition count. Thus the whole added list has bounded bottom norm $C_n\max_j|\tau_j|$ on a small polydisk, uniformly in $r,s,K$. We have used a fixed $n$ in this bound. It will only affect constants multiplying a geometric tail in the number of later steps.

On keeping just deterministic singletons the change for a single opening is one record with precisely the old string as its slot set. Its value and first variation at identity vanish, since each of the two endpoint maps kills the identity. This holds on the physical diagonal of the auxiliary and physical fields. The record is covariant with the two old ends. All other changes have bottom norm $O_n(\max_j|\tau_j|/X)$ by the preceding bounds with one distinguished remainder. Put the deterministic record initially on the bottom ladder. Choose the parameter disk small enough at fixed $n$ to stay in the enlarged coefficient balls. This use of a site set of size $O(n)$ does not change the constants of the underlying straight iteration.

### The later division factors

Run the ordinary straight iteration from $a_r$ down to the fixed stop. Preimages of numerical factors through this part see a variation only if its whole old string has been selected. The final mesh can be taken small enough that no one such preimage sees two openings. Let $\lambda_j$ denote the single log derivative on these later steps for opening $j$, and $\lambda_j^{[b]}$ the log derivative through the first $b$ of them. Uniformly for the small disks just chosen,
$$
       \limsup_{r\to\infty}\limsup_{s\to\infty}\limsup_{K\to\infty}
                  X|\lambda_j-\lambda_j^{[b]}|\leq C_n q^b,
                         \qquad 0<q<1 .                         \tag{2}
$$
Any nonconstant mixed derivative at zero in distinct variables of the **divided** expectation at the fixed stop is $O_n(q^r)$, taking the fixed terminal mesh as index zero. These statements also apply with any selection of the other reflected copies left unmodified.

We justify the gain $1/X$ in (2). Over the first $cX$ later steps the strengths stay at least $X/2$. Choose the marked folds on this prefix as above. Linearise at the unmodified trajectory. Denote by $v_l$ the derivative obtained using just the initial deterministic record and the successive deterministic ladder maps at the singleton reference. Its norm is bounded by $C_n q_1^l$ for some $q_1<1$, by the finite shift bounds and the top contraction in [the weighted ladder](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3372). At identity the total on each slot selection remains zero. Indeed deterministic reading evaluates at the identity lift there, all complete reference fillings equal one, and the changes of preparation preserve the real weak sum. This assertion uses the sum on the physical diagonal, including on a selection that has just become short. Therefore the deterministic variation of each numerical factor is zero.

The true linearisation differs initially by $O_n(1/X)$. The base error is $O(1/X)$ on this prefix. Bounded second derivatives of the deterministic updates and the small derivative of the marked source give for the difference $e_l$ in weighted norm
$$
         e_{l+1}\leq(q_1+C/X)e_l+(C_n/X)q_1^l .
$$
Here the coefficient in the first term can be increased to accommodate the fixed ladder weights, with $q_1$ chosen strictly between the deterministic contraction and one. Thus $e_l\leq C_n q^l/X$ after a fixed increase of $q<1$. Use the same comparison for the numerical inversions. Only the factors covering the whole old interval can respond, at most one bin and its two joins at each step. On the remaining steps use the ordinary contraction through the whole later trajectory with a fixed marked fold, as in [the one-bond tail bound](MICROSCOPIC_WILSON_CUTS.md#L78). This costs $O_n(q^{\lfloor cX\rfloor})$ in the scalar tail. The mixed derivative estimate follows on the fixed polydisk by Cauchy and contraction to the fixed stop. This proves the claims.

## The leading term on the joining grid

For a fixed $b$ with $M^b>100n$, each selected old string lies in one bin or in two neighbouring bins of the $b$-th output on the straight part. If it is in one, use the three undivided coefficients of [(8) of the one-bond argument](MICROSCOPIC_WILSON_CUTS.md#L103). If it straddles a join, only the pair can respond and the log derivative is just the pair ratio. In either case the coefficient of the first-order contribution below is one. No alignment of the plane with a terminal bin boundary is needed.

We describe the conditional integration for these short selections. Change to a compatible auxiliary cube with side $P$ in units of the $b$-th output, taking $P$ of order $(1+\log(2+r))^2$. The error is $O_{n,b}(e^{-c_b P})$ in the ratios and their derivatives. This uses [the reduced-exponent comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) before and after $a_r$. On earlier grids restrict to the actual preimages of the whole selected intervals and the two attached caps. They fit in a ball of diameter $O_{n,b}(1)$ in $a_r$ units. Their finer preimages fit in the corresponding lifts by the connector convention. The three-leg inversions and the finite extraction at $a_r$ are bounded on their enlarged balls. The earlier period errors sum as $\sum_{l\geq0} C^{l+1}e^{-c M^l P}$, with fixed constants for the finite calculation at the join. This justifies using the period comparison even though the entire original loop does not fit on the small quotient.

### The conditional integral and the two caps

At $a_r$ use the [actual stopped density](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2210). Remove only the common extensive normaliser. The leading action is $X H_w$ and the other ordinary terms have bounded rooted norm. A nonempty failure coefficient has a spare exponential in $X$ after the fixed selection of slots. The number of cells is polynomial in $\log X$ by (5) of the localisation note. Nonempty failures therefore contribute $O_{n,b}(\exp(-cX+(\log X)^{C_b}))$ relative to the passing lower bound obtained by integrating the identity neighbourhood. The absolute sum over failure partitions is bounded by exponentiating the incidence bounds before taking the coefficient. For the next $b$ normalised transitions use their exact chord costs. The action on passing fields is uniformly comparable to the squared plaquette sum by [the classical comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193).

Condition the $b$-th output to identity. The finite-step forest calculation of [the one-bond proof](MICROSCOPIC_WILSON_CUTS.md#L118) applies with two changes. First use the Hessian of $H_w$ at identity in place of the fine Wilson Hessian. Second retain the ordinary scalar corrections. On the chart where all inputs and intermediate links have size $O_b(X^{-1/2}(1+\log X)^{C_b})$ in the fixed forest frame, these corrections vary from their identity values by at most $C_b X^{-1/2}(1+\log X)^{C_b}$ by the summed chart derivatives. The constant cancels. To see that this chart suffices, take the cost bound $(1+\log X)^{20}$ as there. It dominates both the logarithm of the volume lower bound and the uniform $O_b((1+\log X)^8)$ ordinary scalar bound on the smaller quotient. Use the same filling, drift and linearised estimates on that event. Taylor errors in the classical action have the same power saving by the uniform chart bounds. Thus the change to Gaussian variables in the computation of a marked coefficient of order $1/X$ has error $o(1/X)$ provided its constant and first-order terms are absent or are separately retained below.

For a cap based at the tangential site $u$ let $\ell_{u,\pm}$ be the first derivative of $F$ applied to the four sides filled with the deterministic singleton transports on the joining grid. Here the sign indicates its normal position and $\ell_{u,\pm}$ is a real linear function of the unscaled tangent field, valued in $\mathfrak g$. Each square is traversed in the same orientation. Put $\ell_\pm=\sum_u w_u \ell_{u,\pm}$ with the same weights on the two layers. Denote expectation for the conditional **scaled** Gaussian by $\mathbb E_b$. At the reference all other paths and connectors are identity. Therefore the first term of the differentiated open coefficient at the output, multiplied by $X$, is
$$
               \frac{1}{D}\mathbb E_b
                     \langle\ell_-(z),\ell_+(z)\rangle .          \tag{3}
$$
This follows by expanding the two transported cap vectors, each of which starts with $X^{-1/2}\ell_{u,\pm}(z)$. The unmodified denominator tends to one on each of the fixed preimages.

For completeness consider the terms not obtained by filling with deterministic singletons. All terms involving two remainder records are $O_{n,b}(X^{-2})$ by the rooted bounds on the fixed number of slots. A single remainder can be evaluated at identity at error $o_{n,b}(1/X)$ by the chart bound on its derivative. There its contribution vanishes unless it reads a slot on **each** tangential square. Indeed a square left entirely on the singleton reference still evaluates to the identity, which is killed by its end map. A surviving record has support of size at least $c m$ on the joining grid. Root it on a slot of the first square. The other filled positions are identities of norm one, so their number does not enter. After the $X$ factor the error per pair is at most $C e^{-c m}$, with constants independent of $b$. With the weights below $\sum|w_u|\leq C n$, so the total cost is at most $C n^2 e^{-c m}$. This distinction between the uniform error and the terms vanishing at fixed $n,b$ is needed when $b$ is increased.

### Removing the effect of the terminal constraint in (3)

Let $P_{\rm curl}$ project onto the range of the linear curl on the joining grid. Write $C_0$ for the covariance of the curl for the Hessian of $H_w$ **before** imposing the last $b$ outputs. Equivalently invert the Hessian on the quotient by zero curl, then apply the curl on both sides. For constants independent of the earlier depth,
$$
       c P_{\rm curl}\leq C_0\leq C P_{\rm curl}.                 \tag{4}
$$
This is the second variation of the two real classical bounds on the regular branch. The later noisy transitions decrease this covariance by a positive operator of rank at most $4D P^4$ by [the linear recursion and Schur complement](MICROSCOPIC_WILSON_CUTS.md#L148). This proof works with the positive precision on the curl range in place of the identity. The transition maps, including their drift, are the derivatives of the actual maps.

Averaging the origin of the coarser grids by integer translations in $a_r$ units leaves every earlier grid fixed. At the joining grid the unconditioned Hessian and the singleton reference on the physical diagonal are translation covariant. Each of the finitely many linear readings in (3) can be written as convolution against the curl with absolutely summable kernel of bound $C_n$, as verified below. The sum over all translations of the squared action of this functional on a unit curl field is bounded by $C_n$ by the convolution inequality. Apply this to an eigenbasis of the covariance loss. Divide by the joining volume $M^{4b} P^4$. Thus the mean loss in each variance is at most $C_n M^{-4b}$. By positivity the same bound holds for the mean absolute error in the covariance of the two layers. Choose one origin for the finite array of marks and reflections by summing these nonnegative errors. It follows that (3) can be replaced by its value with $C_0$ at cost $C_n M^{-4b}$. This does not require changing the positions of the caps relative to the cutting plane.

## A lower bound for the two-layer covariance

Choose a nonnegative, nonzero smooth function $\phi$ supported in $(2,3)^2$ and put $w_u=n^{-1}\phi(u/n)$ at the basepoints of the $h_*$-squares. Let $f_n$ be the scalar array on the tangent two-plane constant with value $w_u$ on the elementary faces of the corresponding tile, zero elsewhere. Let $f_{n,\pm}$ denote its placement on the two normal layers at the chosen time. The old straight side is perpendicular to these layers. Use coordinates local to the opening. We have
$$
        \|f_n\|_2\leq C,\qquad
        \|\nabla f_n\|_2\leq C/n,\qquad
        \sum f_n\geq c n
                                                                    \tag{5}
$$
for large $n$. The discrete gradient is on the two tangential axes. Constants here can depend on $h_*$.

### The change from bare to deterministic edges

For a single unit edge on the joining grid, the deterministic singleton at identity equals the identity matrix. Its first derivative is the infinitesimal adjoint action of the derivative of the lifted transport. This follows inductively by evaluating the deterministic filling on the physical weak diagonal. The reference starts with the bare paths, intermediate end connectors cancel, there are no fluctuations in this part and its numerical divisions are one. Preparation preserves the physical sum there. Reversing an edge reverses its differential. In particular an edge common to two tiles has the same reading in either square, with opposite traversal signs. The regular construction is the same for every translate.

The difference of this derivative from the bare-edge derivative, as a Lie algebra reading, is a convolution on the joining grid of the curl with a kernel of uniformly bounded absolute sum. Here are details for the use of the top norm in this assertion. The singleton correction is a sum of prepared records of bounded incidence with an exponential weight in the size of the determining set. Its individual first variations vanish on gradients by the [jet identities](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3270). On the cover gauge a connected support of size $l$ to a coordinate tree in a ball of radius $C(1+l)$ about the edge. Integrating the linear curl over the fillings of the coordinate paths writes each remaining edge value as a sum of at most $C(1+l)^2$ plaquette values. The polynomial from these fillings, the number of edges and an extra sum over roots is paid by the exponential weight. Converting the total derivative to a Lie algebra reading uses the fixed inverse on the infinitesimal adjoint image. On a quotient apply this calculation on the lifted supports of diameter less than one fourth the period. For larger records the remaining derivative has exponentially small norm. On the curl range one may pay a polynomial inverse for it by the Fourier inverse of $\mathrm d$ on the nonzero modes. Constant one-forms give no correction in the total difference since the lift preserves flat transports, first on each commuting one-parameter family and then by linearity. This proves the assertion also on the smaller periodic cube.

Using the derivative of $F$, cancel the internal edges of each tile and take the sum over tiles. The coefficient of an edge on a shared side is the difference of the neighbouring weights. Consequently, writing $L_{n,\pm}$ for the bare pairing of $f_{n,\pm}$ with the tangential curl, (4)–(5) give
$$
             \|\ell_\pm-L_{n,\pm}\|_{L^2(C_0)}
                                       \leq C/n .                \tag{6}
$$
The notation uses the Gaussian with covariance $C_0$ on the curl range. The assertion on absolute sums used after (4) also follows, with a constant allowed to depend on $n$.

### The two remaining Fourier variables

For the projection $P_{\rm curl}$ the tangential entry has multiplier
$$
                 \frac{A}{A+\lambda_x+\lambda_t},
                      \qquad A=\lambda_y+\lambda_z,\qquad
                 \lambda_i=2-2\cos k_i .
$$
Set the value at the origin to zero. At fixed $n,m$ let the period in joining units tend to infinity. The sums for this projection converge to integrals by boundedness and Riemann integrability. The comparisons (4) are used on the finite grid, without a limit assumption on the other multipliers. For small $A>0$ the integral in $k_t,k_x$ of the displayed multiplier is bounded below by $c A\log(1/A)$, by integrating between radii $\sqrt A$ and a fixed small constant. In a sufficiently small annulus of tangential frequencies of size $1/n$ one has $|\widehat f_n|\geq c n$ by positivity and the support size in (5). Integrate over this annulus to obtain the first estimate below.

For the difference of the two layers the integrand has the additional factor $|1-e^{im k_x}|^2$. Its integral in the two normal variables is at most $C A(1+\log(1+m))$. Indeed on a disk of radius $1/m$ use $m^2 k_x^2$, and outside use four and integrate the inverse squared radius. Parseval and (5) give the second estimate. In the iterated limits, for either sign and all large $n$,
$$
 \begin{aligned}
     D^{-1}\|L_{n,\pm}\|_{L^2(C_0)}^2
                     &\geq c\,n^{-2}\log n,\\
     D^{-1}\|L_{n,+}-L_{n,-}\|_{L^2(C_0)}^2
                     &\leq C\,n^{-2}(1+\log(1+m)).
 \end{aligned}                                                    \tag{7}
$$
These inequalities allow an arbitrarily small relaxation at large finite period. Replacing the two readings by $\ell_\pm$ preserves (7) with different fixed constants by (6). Let
$$
            k_{r,s,K}=\frac1D\mathbb E_{C_0}
                                  \langle\ell_-,\ell_+\rangle .
$$
Choose $n$ the next multiple of $h_*$ above $m^B$ with a fixed sufficiently large $B$. Twice the inner product is the sum of the two squared norms less the squared difference. Therefore for large $m$ and sufficiently late inner limits,
$$
                        k_{r,s,K}\geq c_1 n^{-2}\log n .          \tag{8}
$$
The value is taken on the smaller quotient, with the prescribed $b$ understood. It is invariant under translating the whole configuration or reflecting its coordinate frame, by the straight rules on the earlier grids. For the other crossing one may use the corresponding value in its own coordinates. Only the uniform lower bound in (8) is needed.

## Putting back the physical normalisation

We give the coefficients of the two observations explicitly in terms of the straight construction. Write $D^0_{s,r}$ for the product of the ordinary scalar divisors from the bare restart at $a_s$ through $a_r$ on the original loop. At a modified placement use the corresponding ordinary divisors $D^J_{s,r}$ on its paths, leaving the special vertices to the three-leg matrices. Contract their ends on the input at $a_s$ with the dual tensors described above. Denote the resulting bare reading, including the weighted sum over the chosen squares, by $W_s^J$, with division by $D^J_{s,r}$ performed **inside** the placement sum when it varies. In the formulas we write $W_s^J/D^J_{s,r}$ for this sum. For the empty set use $W_s/D^0_{s,r}$. The uniformly bounded-at-fixed-depth scalar of [the local comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1549) is denoted $s_{s,K}$, using the original unshifted grids. Use the following reading at the restart:
$$
             s_{s,K}\,D^0_{s,r}
                 \left(\prod_{j\in J}\frac{X}{k_{r,s,K}^{(j)}}\right)
                               \frac{W_s^J}{D^J_{s,r}} .          \tag{9}
$$
For both crossings selected this is a product of two functions on separated graphs. Ordinary divisions act on each connected component separately. The end matrices at each star use only that star. The two placement sums are independent choices on the two sides, with product weights. The common scalar and the single normalised trace factor $1/D$ can be assigned to either side. The same construction holds on each reflected copy with its conjugation convention.

### The estimate on a common history

First integrate all sixteen readings using a single history down to $a_s$. Make the replacements (9) on any sublist of the copies, keeping the original reading $s_{s,K}W_s$ on the others. The graph construction means precisely that this expectation is obtained by taking the indicated mixed coefficient of $\mathscr A(\tau)$, then integrating the remaining steps and multiplying by the old scalar factors from (9). Denote the later product of numerical factors by $D_{\rm late}(\tau)$ and the expectation after their division by $J_{\rm late}(\tau)$. These are for the whole array. The mixed derivative of their product at zero is
$$
    D_{\rm late}(0)
          \left(J_{\rm late}(0)\prod_{j\in J}\lambda_j
                                    +O_n(q^r)\right),             \tag{10}
$$
where $J$ now runs over the openings selected in the array. Indeed the log of the later product is a sum of functions of single parameters by restriction to whole intervals, and the nonconstant derivatives of the divided expectation were estimated after (2). These are the same computations as for [the one-bond substitution](MICROSCOPIC_WILSON_CUTS.md#L168).

There is a normalisation issue here because the origin in the covariance estimate may be chosen after $a_r$. Take a translation by a whole number of $a_r$ units of the entire grid hierarchy. Every grid through $a_r$ is the same, with the same physical projection and early factors, up to relabelling. The original contour and the reflected positions are kept fixed. Use the ratio for the unmodified reading in (10). On one copy it has modulus
$$
                       |s_{s,K} D^{\rm shift}_{s,0}|,
$$
where the superscript indicates the choice of later grids. This stays bounded independently of $m,n,b$ in the iterated limits. Indeed $s_{s,K}=s_{N,K}D^0_{N,0}/D^0_{s,0}$. The ratio $D^{\rm shift}_{s,0}/D^0_{s,0}$ differs multiplicatively from $D^{\rm shift}_{N,0}/D^0_{N,0}$ by a factor tending to one as $s\to\infty$ at fixed $r$. In each ratio the factors through $a_r$ cancel. On the remaining finitely many levels at fixed $r$, [the restart comparison for individual factors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3395) gives the assertion by summing the log errors over the finitely many bins there. The bound on $|s_{N,K}D^{\rm shift}_{N,0}|$ is the original comparison with the physical normalisation on a compact set of translated placements, as in [the change of origin](MICROSCOPIC_WILSON_CUTS.md#L148). The original $J_{\rm late}(0)$ is uniformly bounded by the ordinary fixed-stop estimate. Thus the constants multiplying the main product in (10) stay bounded. No inverse of the unmodified Wilson expectation is used.

For each selected end pair the preceding estimates give, after the inner limits,
$$
         |X\lambda_j-k_{r,s,K}^{(j)}|
              \leq C n^2 e^{-c m}+C_n(q^b+M^{-4b})+o(1).
                                                                    \tag{11}
$$
This denotes an upper-limit bound on the absolute difference, without requiring either term to have a limit separately. The errors in (10) after the multipliers are bounded by $C_n(1+r)^{|J|}q^r$ at fixed $n$, by the upper bound on $X$ and (8). They disappear in the $r$ limit. Divide (11) by (8). First send $b$ to infinity at fixed $m,n$. The remaining relative error is bounded by $C n^4 e^{-c m}/\log n$, tending to zero under the polynomial choice of $n$. Thus in the specified iterated limits every mixed array has the same expectation up to an error tending to zero, with the replacement scales and placements chosen identically in the sixteen reflected copies. Only a fixed number of differentiations and copies is used.

### Removing the common history

Fix $m,n,b,r$ and choose a physical tube radius $w$ strictly below a quarter of the minimum distance of either detached graph to the plane and of all copies to the cell faces. Decrease $w$ as needed for the prescribed time width. This choice is possible since the gap is $(m-O(1))a_r$ and is held fixed as $s,K$ vary. The shifts in the comparison after $a_r$ have not changed any of these sets.

For each side of (9) retain only the microscopic links in its $w$-tube, complete the others with independent Haar links on the comparison cube, and average its own factor over that completion and the normalised transitions to $a_s$. Use the same procedure for each reflected side. Equivariance and the invariant vertex tensors make these functions gauge invariant. The realisations of the two completions and of the transition noise are integrated out separately, with no common extra random variable in their product. Use the unmodified local average for a whole original copy where no replacement is made.

To check the magnitude in this coupling, apply [the divisor count](MICROSCOPIC_WILSON_LOCALISATION.md#L136) to each graph up to the fixed $a_r$. A star matrix and its inverse have norm at most $1+C/X_i$ at sufficiently fine outputs by the same identity evaluation and finite inversions used for ordinary factors. Its product over the levels costs at most $\exp(C\sum_{i\leq s}\theta_i)$ per vertex, with $\theta_i$ from (1) of the localisation note. Even a fixed exponential in $s$ for these finitely many vertices would suffice. The lengths and number of slots per unit mesh are bounded in terms of the fixed geometry. The factors $X/k^{(j)}_{r,s,K}$ are bounded for fixed sufficiently late $r$ by (8) and the fixed-grid upper strength bound. Therefore the logarithm of the product of all supremum costs in an array is $o(1/a_s)$ as $s\to\infty$ at fixed $m,n,b,r$, uniformly in late $K$. Each side is separately bounded uniformly in $K$ at fixed $s$.

Couple the independent completions to a common history down to $a_s$ by [the tube estimate](MICROSCOPIC_WILSON_LOCALISATION.md#coupling-in-a-tube). Disjointness is required only between the two **different sides** and between distinct cells. Within a side use one completion for the entire finite placement sum. The union of the possible paths on that side stays in the same half. The mismatch probability is at most $C e^{-c w/a_s}$ in the inner limits, absorbing the polynomial count as in (9) there. After multiplication by the preceding supremum costs it tends to zero. Thus the mixed array computation holds for the separate functions as well.

Expand the sixteen reflected differences between the unmodified local average and the product of the two side functions. The common value cancels and (11) proves convergence to zero in $Q_K$ in the stated limits. By the triangle inequality the unmodified average can be replaced by $I_K(C)$, with additional cost bounded by $C\eta^s$ from the localisation note. Choose the parameters in order, allowing room for the sixteenth root and taking $r$ so large that the $O(n a_r)$ detours lie inside the required $\zeta$-neighbourhood. With the small tube widths above, take for instance $d=m a_r/8$ for large $m$. This proves (1). $\square$

## Limit still needed for factoriality

A uniform error in the reflected cell comparison controls joint expectations against tests in other reflected cells and the corresponding transfer with free margins. The error was obtained in a fixed large comparison cell while the separate readings approach the cutting plane. A central projection need not be an exterior test in another such cell. There is no uniform bound here on its pairing with the error at vanishing time margin. Also the gauge-invariant readings on the two sides use conditional averages of link functions in thin Euclidean neighbourhoods. Membership of their real-time limits in the Wilson double-cone algebras does not follow from the support of those functions alone. These distinctions remain even for the adjoint representation. Equation (1) improves the order of the limits in the microscopic calculation and does not yet prove factoriality.
