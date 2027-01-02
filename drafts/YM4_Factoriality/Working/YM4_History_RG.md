# Returning a bounded Wilson history through a reached mesh

Use the [local reverse sampling (10)–(11)](YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) and the [whole-interval estimate (27)–(29)](../Archive/08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors). The forward transitions and comparison periods are those of [the straight construction](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1544). The following replacement applies to *all outcomes together*. The observed links can form a connected set and include the time links.

Fix a compact space-time box and a temporal enclosure $[0,b]$ with bounded $b$. Use the selected probability and its ordinary compact-reading reflection space. For a partition of events on a set $E$ of links in the box write $Y_i$ for the interval operators of the indicators. One can first use intervals with mesh-compatible endpoints and the two time half weights. A time-end reading is included on that end. For a positive width on both outside ends the operator pairing is the ordinary expectation with the two exterior packets. Before taking the limits a bounded reading has kernel dominated by its supremum times the empty kernel. On the selected space its norm is at most the supremum, by conditioning on the two ends as in [the common remote-face proof](../Archive/07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). Equivalently translate the two exterior bounded packets out of the interval, apply conditional Cauchy–Schwarz there and use contraction through the spare remote margin. Density removes the packet bound. This applies to histories within an interval, including ones without a representation as products of row readings.

For a large reached $r$ put $\rho_r=C a_r(1+r)^{62}$ in fixed units. There is a probability kernel from the links in the $\rho_r$ neighbourhood of $E$ to the labels $i$, factoring through links on mesh $a_r$. Denote its probabilities by $D_i^{(r)}$. Use one common choice of the kernel to the coarse links for all partitions with this support. If the events are gauge invariant the replacements can be chosen gauge invariant as well.

Let $\widetilde Y_i^{(r)}$ be the interval operators of these probabilities in $[-\rho_r,b+\rho_r]$. Round the outside widths up on a compatible grid, with the same notation. For $2\rho_r\le s\le1$,
$$
  \boxed{\displaystyle
   \sum_i\left\|T_s Y_i T_s
         -T_{s-\rho_r}\widetilde Y_i^{(r)}T_{s-\rho_r}\right\|
       \le C\exp(C s^{-5}-c s r^{3/2}) .}                         \tag{1}
$$
Constants may depend on the containing box. The bound is uniform over finite partitions and the label count. It concerns the limit at each fixed geometry, including a common extraction for the two interval families. It does not require convergence of the microscopic reading itself. A spatial neighbourhood here means the stated enlargement in every space-time coordinate.

## First on the fixed comparison cube

Choose the fixed, sufficiently large comparison cube used in the [large heat estimate (28)](../Archive/08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors), allowing a fixed spare margin around the packet. Write $\mu$ for its unselected Wilson law. For an input table of coefficients $|c_i|\le1$ write $D=\sum_i c_i1_i$. Start with the actual forward transition from the microscopic configuration $U$ to $V_r$, and the sampled reverse law from $V_r$ to $\widehat U$. Let
$$
    d_r(v)=\mathbb E_{\rm reverse}[D(\widehat U)\mid V_r=v].
$$
This is linear and unital in the table. The local sampling construction makes $d_r$ depend only on the $C a_r(1+r)^{60}$ neighbourhood of $E$ at mesh $a_r$. In fact the conditional kernels used for each box inspect $V$ in the enlarged box in (5) of the reverse construction. Composition through the bounded number of colours and summation of the physical ranges through the finer meshes give this bound for the coarse input as well as for the independent draws.

For any $|G|\le1$ supported outside the $\rho_r$ neighbourhood, $D(\widehat U)$ and $G(\widehat U)$ use disjoint independent draws given $V_r$. Thus in the true joint law
$$
     \left|\mathbb E[(D(U)-d_r(V_r))G(U)]\right|
                         \le C e^{-c r^{3/2}} .                  \tag{2}
$$
This follows by comparing the whole difference in total variation. It therefore holds for arbitrary joint tables before any sum over outcomes. When $D$ is gauge invariant, average $d_r$ over coarse site gauges. Every such gauge extends to the microscopic vertices. In the true joint law the change of variables places the inverse extended gauge on $G$, preserving its support and bound, so (2) still holds. The same averaging can be used for every indicator in the partition.

Now $d_r(V_r)$ can be replaced in (2) by its exact forward expectation given $U$. For the local version $D^{(r)}(U)$ keep only the indicated $\rho_r$ neighbourhood in the fine input, complete the other links independently by Haar variables on this cube, and average the same forward rules and $d_r$. This latter replacement costs $C e^{-c r^{3/2}}$ even in supremum norm. Here are details for nonrectangular $E$. At the step with output mesh $a_j$, $j\ge r$, reserve collar width $w_j=c_0\rho_r L^{-(j-r)/2}$ inside the current common patch, with the sum less than $\rho_r/2$. Work with distance neighbourhoods of $E$ on the common grid. All finite decision paths fit into half the reserved collar, and all ties there use identical choices. The [weighted comparison of the drift and the last link noise](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1553) uses the distance from the target link to the disagreement set. It gives mismatch at most $C(1+j)e^{-c w_j/a_j}$ per retained output link. There are at most $C a_j^{-4}$ links on the fixed cube. The sum over $j$ is bounded by $C e^{-c' r^{3/2}}$ since $w_j/a_j\ge c(1+r)^{62} L^{(j-r)/2}$. Changes of the fixed block exponent or of the first step only improve this estimate up to constants. This comparison needs no regularity of $d_r$. The local version is a genuine conditional averaging with nonnegative weights. Its indicators give the promised probabilities and gauge covariance follows by extending the site gauges to the independent completion.

Consequently, still on the comparison cube,
$$
     \sup_{\|D\|_\infty,\|G\|_\infty\le1}
       |\mathbb E_\mu[(D-D^{(r)})G]|\le C e^{-c r^{3/2}}           \tag{3}
$$
with the stated separation. This uses the true forward kernel and the approximation to its reverse. Sampling a new independent microscopic field with no shared coarse input would not give (3).

## The selected heat bounds

Return the local prescription to the original lattice by the physical placement of its packet, with the same comparison cube for its auxiliary completion. Keep the prescription as part of that packet when translating and reflecting it. In the enlarged temporal enclosure put
$$
                B_D=T_{\rho_r}Y_D T_{\rho_r}-\widetilde Y_D^{(r)} .
$$
On the comparison spatial torus use excitation units. Write $P$ for its time period equal to the cube side and let $c_r=(P/2-b-2\rho_r)/2$. The square of
$$
                 \|\widehat T(c_r)\widehat B_D\widehat T(c_r)\|_2
$$
is the unnormalised excitation trace with the difference and its reflected adjoint at opposite positions. The other packet is bounded by two and has a fixed positive clearance. Hence (3) bounds this square by $C e^{-c r^{3/2}}$ for $\|D\|_\infty\le1$, since the unmarked excitation trace on this fixed period is bounded. This is first a lattice identity with consistent rounding of the two intervals. Positive margins allow energy truncation and passage to the fixed-period limit. It is important that the period here is the cube used to define the replacement.

Use log convexity in the two end heats, with the trivial Hilbert–Schmidt bound at a shorter fixed positive heat, to obtain the same estimate with changed constants at the fixed comparison heat of (28). The $c_r$ stay in a compact interval of positive lengths. Increasing the heat if needed costs nothing. Applying (28) to the difference, with supremum bound two, gives an error $C e^{-c r^{3/2}}$ at a fixed large selected heat. At zero the error is at most two by the two positive averaging rules. The three-lines theorem therefore gives
$$
          \sup_{\|D\|_\infty\le1}\|T_u B_D T_u\|
                       \le C e^{-c u r^{3/2}},\quad 0<u\le1 .    \tag{4}
$$
The reverse law has been used only on its own unselected comparison cube. No lifting of that law to all of infinite volume or inversion of a selected transfer on an error occurs.

For the variation estimate, use the linear maps of (29) on the **difference** of the two tables as one bounded reading linear in $D$. They retain at most $\exp(C E^{5/6})$ dimensions and have at most that norm after increasing $C$. The error at $u$ is at most $\exp(C E^{5/6}-c u E)$ on the coefficient unit ball. The first approximation and the dyadic differences also cost at most $\exp(C E^{5/6}-c u r^{3/2})$ by (4). Use the geometric mean of the two bounds on each difference, absorb the rank into $C E^{5/6}$ as for (27), and sum. Taking $u=s-\rho_r\ge s/2$ proves (1).

At each fixed $r$ one may replace the final function of the coarse links by a finite sum of matrix coefficients before averaging forwards. For a bound uniform over the label count use a nonnegative approximate identity on the finite product of groups. Square the modulus of a finite matrix-coefficient approximation to the square root of a continuous probability bump at the identity and normalise its integral. The resulting convolution has finite rank. The last forward noise densities have a common bound and a common modulus of continuity at fixed $r$ by the [actual chord factor](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#conditional-expectations-of-the-fixed-vector). Convolution therefore changes their integrals against any unit table by arbitrarily little uniformly in the other draws, at fixed $r$. Gauge averaging the finite functions preserves finite coefficient spaces. This last approximation does not identify the coefficients as sharp physical Wilson observables.

## Keeping the entire exterior, at the resolution of the coarse mesh

There is a stronger probability comparison. Choose the comparison cube so the observed set and a fixed enlargement fit strictly inside one of its sixteen original cells. Translate the local prescription from that cell to the observed position, with the grid phase of the original occurrence. At every cutoff let $I$ be the observed label in $E$. Generate $I^{(r)}$ by the kernel above with fresh random draws. Enlarge $\rho_r$ by a numerical constant if needed and write $\mathcal O_r$ for the **whole** field outside the $2\rho_r$ neighbourhood of $E$, with no compactness restriction. Then
$$
  \limsup_{\rm ordered}
   \mathbb E_\nu\sum_i
      \left|\mathbb P_\nu(I=i\mid\mathcal O_r)
            -\mathbb E_\nu[D_i^{(r)}\mid\mathcal O_r]\right|
                  \le C e^{-c r^{3/2}} .                         \tag{5}
$$
The label sets may grow through the cutoff, even for arbitrary joint partitions on the original field. Equivalently the joint laws of the observed label and the entire exterior change by at most the stated error in variation. Only one label is redrawn here. The assertion is simultaneous over all outcomes of that label.

To prove (5), first use the comparison cube. For an arbitrary table of exterior functions $|G_i|\le1$ apply the conditional independence in (2) to the **single** reading
$$
            P=\sum_i(1_{\{I=i\}}-D_i^{(r)})G_i .
$$
Before replacing the coarse conditional probabilities by their forward averages, this reading with $d_{r,i}(V_r)$ in the second term has conditional mean zero in the sampled law and modulus at most two. Thus the total variation error costs only a numerical factor. For gauge averaging use the same change of variables for every $G_i$. The local completion error is also a variation error since all the labels use the same coupled coarse links. This proves (3) in this stronger table form.

Next keep $G_i$ in a fixed compact enlargement still inside the comparison cell. Apply the [selected cell estimate (2)](YM4_Sharp_Row.md#control-of-close-pairs) to $P$ itself. In the resulting comparison expectation leave the original occurrence intact. Multiply each $G_i$ there by the product of the other fifteen reflected copies of $P$. These are bounded by $2^{15}$ together and supported outside the prescribed neighbourhood of the first observed set. The first occurrence uses exactly the comparison prescription, so the stronger table form bounds the expectation by $C e^{-c r^{3/2}}$. The sixteenth root only changes constants. No independence of the sixteen copies was used.

For an unrestricted $G_i$, put a fixed coordinate box around the local prescription strictly inside the comparison cell. Retain its wall links. The selectors are outside the box at all sufficiently distant placements. At fixed cutoff the plaquette product makes the interior and exterior conditionally independent over the walls. Replace every $G_i$ by its integral over the exterior of the box at fixed walls, retaining all its interior arguments. These bounded functions now use only the fixed compact enlargement and still avoid the required neighbourhood. This gives the same expectation of $P$. Take the signs of the conditional differences at the cutoff for (5).

## Ordinary second norm and arbitrary physical columns

For a bounded reading $D$ on one row in the compact set, $|D|\le K$, let $D^{(r)}$ be the average over the random replacement. For a compatible $t>3\rho_r$ one has in ordered upper limit
$$
    \mathbb E_\nu |D-D^{(r)}|^2
       \le C\mathbb E_\nu|D-\tau_t D|^2+C K^2 e^{-c r^{3/2}} .   \tag{6}
$$
The same inequality holds with the newly sampled reading in place of its average. More generally for an entire partition use the probability of a label discrepancy. Indeed by (5) the probability that $I^{(r)}$ differs from the label $I_t$ of the translated reading differs from $\mathbb P(I\ne I_t)$ by at most $C e^{-c r^{3/2}}$. Take the union with $\{I\ne I_t\}$. For (6) apply the same argument to the squared difference from $\tau_t D$, then the triangle inequality in second norm and Jensen. Bounded readings follow by simple approximation. For temporally continuous $D$ one can take compatible $t\asymp\rho_r$, with the ordinary error controlled by the heat drop at that scale. This includes the [genuine sharp functions of the averaged variables](../Archive/02-Reconstruction/YM4_Sharp_Multiplication.md).

There is a dual consequence that requires **no temporal regularity of the label**. Let $a$ be an arbitrary physical column and write $V_0(a)$ for its ordinary selected row value. For one-row $|D|\le1$ and $3\rho_r<t\le1$,
$$
  \left|\mathbb E_\nu\!\left[\overline{V_0(a)}D
                         -\overline{V_t(a)}D^{(r)}\right]\right|
     \le \|(1-T_t)a\|+C e^{-c r^{3/2}}\|a\| .                   \tag{7}
$$
Here $V_t(a)$ predicts to $V_0(T_t a)$ on the original row. For the replacement one has to allow for its time extent. If both pairings must use the same row, the estimate is
$$
  \left|\mathbb E_\nu\!\left[\overline{V_0(a)}(D-D^{(r)})\right]\right|
     \le 2\sqrt{2\langle a,(1-T_t)a\rangle}
                                     +C e^{-c r^{3/2}}\|a\| .    \tag{8}
$$
Indeed use [the common remote face (26)–(27)](../Archive/07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell) for the stated prediction or for the difference norm. The later row and the common remote face are exterior. Condition $D-D^{(r)}$ there. Its conditional mean is bounded by two and has exponentially small first norm by (5), hence exponentially small second norm. Cauchy–Schwarz and closure from bounded columns give both estimates. No inverse bound on $a$ relative to the selected density is required.

## A common set of coarse links in the selected law

The conditional comparison also holds if the coarse input is **kept**. In particular the selected law itself admits a coupling to a local sampling law in any fixed bounded box, with its full exterior retained beyond the indicated neighbourhood. Let $C_r$ be all the coarse links needed to sample that box, obtained by the actual forward rules with local completion. Use the same forward draw throughout the box. Let $\widehat U_E$ be the reverse sample using $C_r$ and independent draws, independent of the original field given $C_r$. Then
$$
       \left\|\mathcal L_\nu(U_E,C_r,\mathcal O_r)
                     -\mathcal L_\nu(\widehat U_E,C_r,\mathcal O_r)
             \right\|_{\rm TV}
                            \le C e^{-c r^{3/2}}                 \tag{9}
$$
in ordered upper limit. For this coupling use the local sampling kernel itself, with the original vertex frames and the forest gauges restored. Gauge averaging a final invariant reading in (2) was optional. No coupling of different gauge orbits by identifying a preferred continuum frame is needed.

In fact in the proof of (5) use any bounded function of the three arguments. Subtract its integral over the sampled first argument at the same last two arguments. On the comparison cube this still has mean zero under the sampled joint law, by conditional independence at fixed coarse input. In the central packet integrate the difference over the *common* forward draw conditional on the original microscopic field. Replacing this local draw by the true draw on the comparison cube still costs its variation error. In the sixteen-copy argument the other fifteen packets are functions of the microscopic exterior, since their auxiliary draws have already been integrated separately. The same wall conditioning works with the retained coarse input since the local completion uses only links strictly inside the fixed box of that conditioning. This proves (9) by variation duality at each cutoff. In particular it does not multiply an error by the number of coarse or fine outcomes.

One can include additional coarse links in $C_r$ in any fixed compact enlargement, using a correspondingly larger comparison cell and a common local completion. In (9) use a fixed box containing the completion input for the final reduction of the far exterior. For the use of reverse independence only the fine observations in $E$ and in $\mathcal O_r$ have to be separated. In this version, conditional on $C_r$, the fine field in any fixed finite number of mutually separated subregions in the box is obtained, up to the **one** error in (9), from independent groups of the sampling variables.

For example, take a bounded one-row reading $D$ in $E$ and include the row $t>3\rho_r$ in the exterior. With the common coarse law, (9) gives
$$
    \mathbb E_\nu |D-d_r(C_r)|^2
             \le C\mathbb E_\nu |D-\tau_tD|^2
                                  +C\|D\|_\infty^2 e^{-c r^{3/2}} .       \tag{10}
$$
Indeed conditional Jensen bounds the error in using $d_r(C_r)$ for $\tau_tD$ by the error of the reverse sample. The latter uses (9). For a physical column $a$, (7) also gives
$$
 \left|\mathbb E_\nu[\overline{V_0(a)}D
                         -\overline{V_t(a)}d_r(C_r)]\right|
   \le \|D\|_\infty\big(\|(1-T_t)a\|+ C e^{-c r^{3/2}}\|a\|\big),
                                                                    \tag{11}
$$
since the forward expectation of $d_r(C_r)$ is exactly the local replacement. For bounded measurable functions one uses the original conditional sampling rule on both sides.

## Separated sets of arbitrary shape

Here is a consequence for genuine coincidences of row times. Disjoint compact spatial sets may surround one another. No separating coordinate plane is needed.

First use finitely many compact **space-time** sets $E_1,\ldots,E_m$ at strictly positive mutual distances in one fixed box, together with an optional additional group $F$ of observations outside a positive neighbourhood of their union. The last group can extend throughout the rest of the periodic field. Write $\mu_j$ for the individual marginals. For every $\epsilon>0$ the joint law is within $\epsilon$ in variation of a mixture of at most $N_\epsilon$ product probabilities, with the **original marginals**. This holds in ordered upper limit, with $N_\epsilon$ independent of the mesh, the number of links and all partitions of the groups. The constant can be chosen for enclosing sets with the same clearances.

Indeed in (9) choose $r$ so the error is sufficiently small and all the neighbourhoods for the different groups in the reverse rule are disjoint. In the replacement the outputs on the $E_j$ are conditionally independent, using disjoint sublists of $C_r$. The joint distribution of these coarse inputs given the original fine field has a density with a common modulus of continuity at fixed $r$, by the product last noise and the fixed number of variables. This remains true after averaging against the conditional law given $F$. Replace the density by its averages on a fixed finite grid of Cartesian boxes in the coarse product, with arbitrarily small variation error. Given the box index, the new coarse variables have independent Haar restrictions, independent also of the last group. Applying the separate sampling kernels gives the finite product mixture. If a marginal differs from its true marginal, use a maximal coupling to the true marginal as a stochastic kernel in that coordinate alone. Such kernels separately applied to the mixture preserve its product form conditional on the index. The variation cost is at most the sum of the marginal errors. Choose the two initial errors accordingly.

For later use, a mixture with at most $N$ terms and true marginals has the form
$$
                \sum_{\alpha\le N} c_\alpha
                        \prod_j f_{j,\alpha}\,d\mu_j ,
       \qquad 0\le f_{j,\alpha}\le1/c_\alpha .                  \tag{12}
$$
The product includes the optional group when present. Terms with small $c_\alpha$ may be dropped at total cost at most $N$ times the threshold. Thus the joint law is uniformly absolutely continuous relative to the product, including for events defined by a table changing through the cutoff. In particular any uniformly bounded sequence tending to zero in product first norm tends to zero in actual first norm. One first fixes the variation error and weight threshold, then takes the product first-norm limit, then removes the threshold and error.

There is a useful version for a bounded table $D$ of the first $m$ groups, $|D|\le1$. It may depend arbitrarily on **all** their microscopic links. There are separate partitions of bounded size in each group and a rectangular table $D'$ on them of modulus at most one, such that
$$
     \sup_{|G|\le1,\ G\ {\rm on}\ F}
             |\mathbb E_\nu[(D-D')G]|\le\epsilon,\qquad
          \mathbb E_\nu|D'|^2\le\mathbb E_\nu|D|^2+\epsilon .     \tag{13}
$$
To see this, discard the small weights in (12) and approximate all remaining $f_{j,\alpha}$ on the first groups by step functions using a fixed mesh of their bounded ranges. Use nonnegative approximations. The total variation error can be made as small as desired. In the resulting positive measure, taking the conditional average of $D$ under the product of its true marginals on each rectangle preserves the first pairing and decreases the second norm. Restore the variation errors. This construction does not say that $D-D'$ itself is small in ordinary second norm.

## The continuous part of a joint germ

For a compact spatial set $E$ let $\mathcal G(E)$ be the probability germ obtained by intersecting the completed spaces of bounded readings in arbitrarily small space-time neighbourhoods of $\{0\}\times E$. Let $\mathcal G_{\rm c}(E)$ denote its temporally continuous part, in ordinary probability second norm. Use one common selected geometry. The claim is
$$
   \boxed{\displaystyle
        \mathcal G_{\rm c}\Big(\bigcup_{j=1}^m E_j\Big)
              = L^2\Big(\bigvee_{j=1}^m \mathcal G_{\rm c}(E_j)\Big)}
                                                                   \tag{14}
$$
for arbitrary compact spatial sets at positive mutual distances. On the right the join means the sigma field of the bounded readings in the indicated spaces. In particular any continuous input measured on the whole union, with no restriction on the complexity of joint dependence at the cutoff, can be approximated in second norm by finite sums of products of the **individual** continuous germs.

Here are details of the continuity convention. On a raw probability germ the projection $C$ onto continuous row functions is the second-norm limit of the averages of the translates by distinct times tending uniformly to zero. This is the [two-end conditioning argument (7)](../Archive/07-Grids-and-energy/YM4_Separate_Times.md#the-continuous-part-of-a-germ), which uses only temporal margins and applies to any compact spatial support. In particular $C$ preserves the germ and the supremum bound. For a bounded germ reading $f$ the translates of $f-Cf$ at distinct times are pairwise orthogonal. Indeed the covariance at any positive separation uses only $Cf$, by the same conditioning. All statements are on the compatible translation group. The continuous part is closed under bounded products, conjugation and bounded probability limits by the translation isometries. Thus it is the second-norm space of a sigma field.

For bounded $f_j\in\mathcal G(E_j)$ one has
$$
                    C\left(\prod_j f_j\right)=\prod_j C f_j .    \tag{15}
$$
Expand each factor into its two parts. For a product containing at least one remainder, take an average over $k$ distinct times tending uniformly to zero. Under the product of the marginal laws of the separate histories its squared norm is at most $C_0/k$ by the orthogonality just proved. All time translates in the calculation fit in fixed separated space-time boxes. Uniform absolute continuity from (12) sends this average to zero in the actual second norm as well, by the common supremum bound. The use of (12) can first be made at the cutoff on bounded approximations for the finitely many readings at each fixed $k$. On the all-continuous term the averages converge to the term itself. This proves (15).

It remains to handle a joint germ reading which has no given expansion in the separate ones. Take $Y$ continuous of modulus at most one in the left side of (14), and fix $\epsilon>0$. Use $Y$ translated by a sufficiently small **fixed** positive time as a reference, so close to $Y$ in second norm that their difference has norm less than $\epsilon$. Approximate this translate by a bounded compact reading $G$ in a time window strictly above zero, with error less than $\epsilon$ and the same supremum bound. For arbitrarily small $u$ approximate $Y$ by a bounded reading $D_u$ of the joint $u$ neighbourhoods with second-norm error tending to zero and the same bound. Apply (13) with the reference group containing $G$, at fixed positive clearance once $u$ is sufficiently small. The resulting rectangular sums $D'_u$ use a **bounded** number of terms independent of $u$, and
$$
                       \|D'_u-Y\|_2^2\le C\epsilon+o(1)          \tag{16}
$$
by expanding the square, using the second estimate of (13) and replacing $Y$ by $G$ in the cross term. At fixed $u$ the bounded partitions can be passed through the original limits as a finite collection of bounded families. Approximation of completed observations by these families preserves all the estimates.

Pass to a common weak cluster point of the individual factors as $u$ decreases, also taking limits of the finitely many scalar coefficients. Each factor limit is in its own germ and keeps the bound. Products converge weakly to the corresponding products. To justify this last assertion, work on fixed separated enlargements. On bounded separate functions the expectation of a product is jointly weakly continuous there, by (12). Indeed after the weight truncation the approximations are finite sums of products of bounded marginal functionals, with uniform error. The bounded densities give continuous functionals in marginal second norm after the ordered limits. When the approximated marginals vary with the cutoff, take their limits along the common filter on the bounded families and extend in second norm. The same argument applies with any fixed product of bounded separate functions inserted. These products are total in their closed span and both the products being considered and their proposed limit lie in it. This proves weak convergence in the ambient space, without asserting that the span already contains every microscopic joint reading.

By weak lower semicontinuity (16) holds for the limiting sum. Apply $C$ and (15) to that sum. This only decreases its distance from $Y$. Let $\epsilon$ tend to zero. Bounded clipping proves the unbounded assertion. The reverse inclusion in (14) follows immediately from the definition and continuity of products.

For example, take two arbitrary bounded one-row readings on disjoint compact spatial sets and translate just one in Euclidean time. At nonzero separation the two-row covariance uses the respective continuous projections and the heat. Its limit at zero equals the actual coincident covariance by (15), since $C$ preserves expectations. This includes configurations where one set surrounds the other. It establishes continuity at coincidence, with no assertion of a common analytic continuation through the two time orders.

## Entropy of separated histories

The variation argument also bounds the relative entropy of the joint law of the separated groups with respect to the product of their own marginals. Use the limiting law, first on any fixed finite partitions, and then on their generated sigma fields. If $L$ denotes the probability density relative to the product and $\nu$ the joint law, then at fixed geometry
$$
              \int (\log^+ L)^p\,d\nu\le C_{p},\qquad p<\infty .  \tag{17}
$$
In particular the mutual information of any two separated groups is finite. This applies to entire observed trajectories in fixed separated spatial boxes, with no limit on temporal resolution. The constants need not stay bounded when the boxes approach one another.

To see this keep the rank count in (12). For all large reached $r$ the variation error can be taken to be $\epsilon_r=C e^{-c r^{3/2}}$ with a number of terms satisfying
$$
                       \log N_r\le C e^{C r}.                    \tag{18}
$$
In fact the number $n_r$ of retained coarse links is at most $C e^{Cr}$. In each link the logarithm of the last chord density has Lipschitz constant $C(1+r)$ by the strength bound. Thus a product grid of diameter per coordinate at most $c'\epsilon_r/(n_r(1+r))$ changes the full density by a relative factor between $e^{-C'\epsilon_r}$ and $e^{C'\epsilon_r}$, also after averaging the centres. Each link uses at most a fixed power of the inverse diameter many pieces by compactness and finite dimension. This gives (18). The marginal corrections use no further mixture indices. One may use cofinal reached levels with bounded spacing.

For $m_0$ total groups, discard mixture weights below $\epsilon_r/N_r$. The discarded mass is at most $\epsilon_r$. By (12) the remaining density relative to the product of the true marginals is at most $(N_r/\epsilon_r)^{m_0}$, denoted by $A_r$. Thus for any event $D$,
$$
          \nu(D)\le A_r\,\mu(D)+C\epsilon_r ,
$$
with $\mu$ the product law. This holds through the limits on finite rectangles, then on finite unions from finite partitions and on the generated sigma field by measure approximation. In particular $\nu\ll\mu$ and $\nu\{L>2A_r\}\le 2C\epsilon_r$. One may increase $\log(2A_r)$ to $C'e^{C'r}$. Summation on those levels proves (17), since $e^{C'p r-c r^{3/2}}$ is summable for each fixed $p$. This order avoids any uniform-integrability assumption about entropy in the cutoff limit.

## An overlapping cover without a spatial separation hypothesis

There is a different factorisation for a connected observation set $E$. It uses a small space-time enlargement of each piece. For an open set $O$ let $\mathscr B(O)$ denote the completed probability field of all bounded families of readings on compact subsets of $O$ in the selected sequence. This definition includes raw links. The joint invariant part means the invariant part of the join. It is not necessary that the separate factors of a product be invariant.

Take any finite open cover $O_j$ of a compact $E$, inside a common fixed space-time box. Use the reached scales and the assumptions of (5). For large $r$, choose a numerical enlargement of $\rho_r$ so that all the $C\rho_r$ balls used below lie in members of this cover. For every observed partition $I$ on $E$, there is a stochastic table $\widetilde D^{(r)}$ on a **finite** collection of local labels in the different $O_j$ such that
$$
   \limsup_{\rm ordered}\,
     \mathbb E_\nu\sum_i
       \left|\mathbb P_\nu(I=i\mid\mathcal O_r)
                -\mathbb E_\nu[\widetilde D_i^{(r)}\mid\mathcal O_r]\right|
                        \le C e^{-c r^{3/2}}.                     \tag{19}
$$
The input labels are supported on individual balls of radius $C\rho_r$ and their total count and alphabet sizes are bounded at fixed $r$ independently of the cutoff and of $I$. Here the total count refers to input labels, with no bound on the output alphabet. The same input labels can be used for all observed partitions on $E$. The number of balls, counting repetitions, can be large. There is no assertion of independence between them. For invariant readings one can gauge average the resulting table as described below.

The extra point is how to use *different local completions for neighbouring output links*. It is essential to keep their correlations. Work first in the common forward draw defining $C_r$ in (9). For every final noise position at every step provide an independent infinite list of Haar proposals and independent uniform numbers on $[0,M]$, where $M$ is an upper bound on the single-link densities of that step. Select the first proposal whose uniform number is below the density at the proposal. Use the **same** list in every computation requesting this position. Two densities $p,q$ with variation distance $\delta=\frac12\int|p-q|$ produce different proposals with probability at most
$$
                    1-\frac{\int\min(p,q)}{\int\max(p,q)}
                              =\frac{2\delta}{1+\delta}.          \tag{20}
$$
Indeed look at the first proposal accepted by either rule. The bound applies conditionally on all previous stages and the drift centres. The earlier selection variables in a block are common uniforms as well, so they agree at identical local inputs. Rejection sampling uses the exact normalised chord kernels of the construction.

For each retained output link make a separate calculation in a $C\rho_r$ ball, completing other inputs by fresh Haar links. Couple all these calculations to the one original calculation by the proposal lists just given. For a specified output use the decreasing collars of the proof of (2), with the mismatch probability at a link multiplied by at most two by (20). The [forward comparison in the construction](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1553) is pointwise on the event of agreement on the preceding enlarged patch. The estimates are summed over first disagreements, with no multiplication of the factor two over the number of steps. Thus the probability of any mismatch for the specified output is at most $C e^{-c r^{3/2}}$, with room in the collar exponent. Sum over at most $C e^{Cr}$ outputs. This proves joint agreement up to the same type of error, even when all the neighbourhoods used in different computations overlap. Independent proposal lists for the different local completions would not give this agreement.

To make the input partitions finite first discretise the common output $C_r$ as in (18), to variation error $\epsilon_r=e^{-c' r^{3/2}}$ in its conditional law given the microscopic field. More precisely, given a grid box, redraw from Haar probability restricted to that box. The last noise bound controls the variation between this redrawn law and the original before applying the reverse sampling kernel. For each local computation keep only its own grid label. The preceding coupling controls the change to the whole grid-label distribution in variation. The number of possible grid tuples $N_r$ is fixed at this stage.

It remains to average the shared seeds. At each cutoff choose $M_r$ independent copies of the entire seed family, including the local completions. Conditional on the microscopic field $U$, the expected first-norm distance of the empirical grid law from its localised conditional law is at most $\sqrt{N_r/M_r}$, by the sum of the variances and Cauchy–Schwarz. Integrate over $U$ and fix a deterministic choice with error at most $2\epsilon_r$ for $M_r\ge N_r/\epsilon_r^2$. For fixed seeds each grid coordinate is a function of just its own small ball. The input labels consist of all these coordinates over the $M_r$ copies. The table averages the resulting grid tuples, applies the restricted Haar redraw and then the common reverse kernel. Total variation contracts under the last two steps, so the same labels work simultaneously for every observed partition. Combining with (5) gives (19).

For an invariant output one can average over all microscopic site gauges in the final formula. The conditional probability comparison remains valid, since joint gauge changes preserve the law, the observed invariant output, and the exterior sigma field. In the completed probability space the averaged table still belongs to $\bigvee_j\mathscr B(O_j)$ for each fixed finite output alphabet. Indeed sample common gauge transformations for all coordinates of the table, and use the same ordinary second-norm approximation by empirical averages. For a fixed transformation each label is still supported on its own links. Alternatively the invariant scalar reading is obtained by first averaging at the cutoff. This distinction allows open indices on a common overlap to be contracted only at the end.

### The continuous part of a connected row

For any compact spatial set $E_0$ and any finite open cover of $\{0\}\times E_0$ this proves
$$
              \mathcal G_{\rm c}(E_0)
                    \ \subset\ L^2\!\left(\bigvee_j\mathscr B(O_j)\right).
                                                                    \tag{21}
$$
In particular the time windows in the $O_j$ can be arbitrarily short and the patch diameters arbitrarily small. For a bounded one-row reading $w$ of bound $K$ one gets a function $\widetilde w_r$ of the local input labels such that for compatible $t>3\rho_r$
$$
        \|w-\widetilde w_r\|_2^2
           \le C\|w-\tau_t w\|_2^2+C K^2 e^{-c r^{3/2}} .        \tag{22}
$$
Use (19) for the joint law with the translated reading, including the square of the resampled value. Apply conditional Jensen and the triangle inequality as in (6). The proof also applies to readings on a neighbourhood of thickness $o(\rho_r)$ on increasing $r$, taking $t$ a sufficiently large multiple of $\rho_r$. To obtain (21), approximate a bounded continuous germ by such readings, choose $t\downarrow0$ in this range and use translation continuity of the germ. At fixed $r$ the finite input labels pass to the ordered probability space and their bounded table coefficients have joint limits. Remove the bound by clipping. For invariant readings the approximating function in (22) can also be gauge averaged by contraction. No regularity of the individual factors is required.

For a sharp row in the comparison problem and $t\asymp d$ with $3\rho_r<t$, the first error in **norm** in (22) costs at most $C\sqrt{\delta_d(w)}$. For any normalised sequence with $J=1$, $\gamma\to0$, one may choose $r$ separately at each $d$ to absorb an arbitrary growth of the supremum and to fit any prescribed open cover. Hence the resulting joint local table still has vanishing initial difference in ordinary probability, and all fixed or varying time-translated two-column pairings with contractions of bounded second norm change by $o(1)$. The approximation is a genuine Euclidean table with possible time extent. Formula (21) puts the intersection over shrinking windows **outside** the join. Unlike (14) for separated pieces it does not commute these operations or make individual factors into physical sharp multipliers.
