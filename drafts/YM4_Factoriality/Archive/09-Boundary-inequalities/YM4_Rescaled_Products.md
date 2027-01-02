# Products on growing arrays in the two-sided bound

We use the notation and [two crossing conditions of the rescaled pairing](YM4_Rescaled_Pairing.md). All arguments take place in the selected Wilson correlations or their Hilbert limits. In particular the isometries used below are the scalar transforms of these correlations. We use the real wedge identity from the two Wilson reflections as in (4) of that note.

## Result

Fix $R$, let $s_n\to0$, let $\sigma_n=d_n/s_n\to\sigma\in[0,1]$ and write $N=R/s_n$, $H_n=s_n H$. For an arbitrary admissible Hermitian kernel put
$$
        w_n=(1-e^{-d_n H})^{1/2}a_n1,\qquad \|w_n\|\le1 .
$$
All distances, translations and energies below use scaled units, unless specified otherwise.

Use any set of centres in a ball of radius $C N$ with at most $C$ centres in every unit ball. Take ordered tuples of $m$ centres, for any fixed $m$. Repetitions are allowed. At the $i$th position of tuple $\alpha$ take a bounded probe $B_{\alpha i}$ supported within fixed scaled radius of that position. Require a uniform kernel bound, with no restriction on the number of microscopic degrees of freedom. Put
$$
     B_{\alpha i}(g)=\int_{\mathbb R} g(t)\,
                     e^{itH_n}B_{\alpha i}e^{-itH_n}\,dt .
$$
In the result use Schwartz functions with smooth Fourier transforms supported in a fixed compact subset of $(0,\infty)$ in the convention $\widehat g(E)=\int g(t)e^{itE}dt$. One may use a family with uniform Schwartz bounds. Thus each factor raises the energy by an amount in a prescribed positive interval. This use of a time transform imposes no such restriction on $a_n$. Consider
$$
      Y_n=\sum_\alpha c_{n,\alpha}
              B_{\alpha1}(g_1)\cdots B_{\alpha m}(g_m)1,
                   \qquad \sup_n\sum_\alpha |c_{n,\alpha}|^2<\infty.       \tag{1}
$$
Each ordered tuple can occur a bounded number of times. The probes, coefficients and centres can change with $n$. The vectors are bounded and for every finite sum of families (1) we obtain
$$
 \limsup_n\left(
      |\langle Y_n,e^{-H_n/2}w_n\rangle|^2
                   - C_0\sigma\,\|Y_n\|^2\right)\le0.                     \tag{2}
$$
The constant is numerical and independent of the number of factors and all the stated bounds. If in each tuple at least one centre is at a distance from the sphere tending uniformly to infinity in scaled units, the pairing tends to **zero**, also at positive $\sigma$.

Equivalently, in a Hilbert limit the squared norm of the projection onto the closed span of (1) is at most $C_0\sigma$. Unlike a restriction to fixed product probes, this includes spatially diffuse sums of correlated products with an increasing number of terms. It still concerns a projection. The estimates below do not identify this closed span with the full positive-energy space of the limit.

## Separating configurations in the Gram sum

Here are two estimates used in the proof. The constants in this section may depend on the maximum tuple length $m$ of all the arrays in a calculation. Choose an even $p>100(m+1)$.

For two tuples use the Hausdorff distance $r$ of their finite sets of centres, disregarding multiplicity. If $r$ is large, one tuple has a point at least $r$ from the other. Join points of its own tuple at distances below $r/(100m)$, and take the component containing this point. All its members are within $r/100$ of the point and a distance at least $r/(100m)$ from every other point outside the component in the combined configuration. In particular it is a whole nonempty subset of one tuple.

For the probes in (1) the absolute Gram entry between the two tuples is bounded by
$$
                               C_q(1+r)^{-q}                    \tag{3}
$$
for every fixed $q$. Move the isolated factors as a block to the vacuum at the opposite end of the expectation. If they occur in the ket they have positive transfers and kill the left vacuum. If in the bra they have negative transfers and kill the right vacuum. To move them, commute through factors at distance at least $r/(100m)$. Each commutator has norm $O_q(r^{-q})$ by restricting all time integrals to a sufficiently small multiple of $r$ and using exact commutation there. Keep the order inside the isolated subset. Energy transfer follows directly by spectral resolution of the two time transforms on a matrix entry, first on compact spectral intervals. This proves (3).

For fixed one tuple the number of tuples at distance at most $r$ is at most $C_m(1+r)^{3m}$ because each point of the other tuple must be in the union of the corresponding balls. The same count holds with the roles exchanged. Thus the Gram matrices are bounded on coefficient second norm by the row and column sum estimate, with a uniformly vanishing tail as the Hausdorff distance increases. This proves the asserted boundedness. The argument also applies to positive-transfer factors that are products within fixed boxes, followed by a common Schwartz time smearing. It needs just their uniform norm bound, the indicated energy transfers, and approximation in norm by kernels in radius $t$ at cost $O_q(t^{-q})$ for $t$ sufficiently large.

### Compact supports with cancellation on each small subset

We will also use probes of compact spacetime support in the crossing identities. Start with Hermitian factors smoothed by compact smooth functions of the translations. First-axis boosts of bounded rapidity are allowed in local frames, and one can average such motions too. All derivatives used are operator norm derivatives with uniform bounds, obtained by differentiating the smooth functions. Give each factor at least $p$ derivatives along a fixed future timelike vector with bounded components, for instance the unit time direction in its frame. Write $\partial_\xi B$ for the infinitesimal translation of a kernel, so its column is multiplied by $iP(\xi)$ for the corresponding self-adjoint generator $P(\xi)$. Derivatives in different translation variables commute.

For the moment suppose the pairwise distances within each tuple tend uniformly to infinity. We will specify common directions for certain subsets $J$ of its positions. For each designated subset take also $p$ derivatives moving the entire subset by a **common physical** translation, either temporal or along a spatial unit vector. Require that the designated subsets include any possible isolated component used above. Such a differentiated tuple is a finite sum of products of compact Hermitian probes, by the product rule and eventual separation. It has the bound (3) with exponent $p$, also against the original probes (1).

To verify this, when the isolated component is from a differentiated tuple, keep the corresponding $p$ common derivatives to the last. Expand every other derivative. The isolated product $X$ can be placed together by commutation, and the rest $Y$ commutes with this product on a time interval of length at least $c_m r$ on each side. If the other tuple is from (1), truncate its time functions for this step at cost $O_q(r^{-q})$. The scalar with the last derivatives on $X$ extends from time displacement zero through the disc of radius $c_m r$ by the two orders. At imaginary height $u\ne0$ it is bounded by $C|u|^{-p}$. Indeed the corresponding vacuum column of $X$ or its adjoint has the factor $(iP(\xi))^p$, and $|P(\xi)|\le C H_n$ by the cone. Multiply by $(1-z^2/(c_m r)^2)^p$ on a slightly smaller such disc and use the maximum principle. This gives the bound at zero. If the isolated component is from (1), the preceding positive-transfer argument applies. After the differentiations any norm costs depend only on the fixed smoothing and the finite length.

The use of **all** the specified subsets is necessary in this estimate. A pair of nearby points in the isolated group could have small total transfer even if its individual factors have large transfers of opposite signs.

## Grouping the sites

We first prove (2) when distinct members of each tuple have mutual distances tending uniformly to infinity. We can work in an arbitrary Hilbert ultralimit. Separate the positions into ones within bounded distance of the sphere and ones at distance tending to infinity. This can be done with arbitrarily small error in coefficient second norm. Namely consider the finite family of distances to the sphere as random variables with finite measure given by the squared coefficients. For each distance choose a fixed bound $K$ retaining all but a prescribed small mass of its finite limiting part. Then by diagonal selection choose $D_n\to\infty$ so the mass between $K$ and $D_n$ is small in the ultralimit. This follows by first taking the limits of the masses below each integer. Use common choices for finitely many arrays. Below $K$ we call a position near, and above $D_n$ far. All omissions pass by (3). Decrease $D_n$ if necessary so it is less than every within-tuple separation.

Use a cubic grid of spacing $L_n$ with $L_n\to\infty$, $L_n=o(D_n)$ and $L_n^2/N\to0$. Discard centres within $\sqrt{L_n}$ of its faces. As in [the grouping estimate](YM4_Rescaled_Arrays.md#filling-the-gaps-between-the-groups), choose one offset making the sum of the discarded squared coefficients $o(1)$ by averaging the offsets. Charge each tuple at most $m$ times. Its retained centres now belong to distinct cubes, no cube has both near and far centres and different cubes have a diverging separation. Order the occupied cubes of a tuple by a fixed grid order. Permuting its factors into this order costs $o(1)$ in the full summed vector. For this assertion the difference per term tends uniformly to zero by the time tails. The Gram matrix of the differences has the common summable bound (3) by expansion, so its row and column sums tend to zero, first cutting at large fixed $r$ and then using the per-term bound. The multiplicity of a reordered tuple has increased by at most a fixed factorial.

For each near cube choose one nearby point of the sphere and use the chart there with first coordinate in its outward normal $e_j$. Here $j$ identifies the cube in the ordered tuple. All its positions have bounded normal coordinates by $L_n^2/N\to0$. As in (2) of [the array proof](YM4_Rescaled_Arrays.md#first-consider-well-separated-groups), bounded first-axis boosts and translations move the centres by bounded amounts. Use the original axes and only translations for the far cubes.

For every nonempty subset $J$ of the positions make the following choices, common to all tuples of centres in the same ordered cubes:

* If it contains no near position, designate it with common time direction.
* If the near normals in it have pairwise distances below $1/2$, designate it with common spatial direction the first of those near normals. Its scalar product with every near normal of the subset exceeds $1/2$.
* Other subsets need no designation.

An isolated component in the proof of (3) is always designated. Indeed when it contains a near point its diameter is at most $r/100$. If the ambient box has large constant $C$, use $r/(100m(1+C))$ in the definition of that component instead, so its diameter is a small fraction of $N$. The near normals then differ by less than $1/2$ also after the $O(L_n)$ changes to chart origins. The same argument applies after bounded displacements. Split into finitely many sectors according to length, near positions and the pattern of designations.

## The product Hilbert spaces

Use a direct sum indexed by the ordered tuples of cubes, and in each summand the tensor product of one copy of the physical Hilbert space for each cube in it. Each array gives the vector formed by **summing** the tensor columns with their coefficients inside the corresponding summand. Different sectors have distinct summands. Take the Hilbert limit. For the moment use the individual timelike derivatives above, without the common subset derivatives. Allow the uniform smearing bounds and the uniform coefficient bound to vary from family to family. The closed complex span of these vectors in a sector will be denoted by $\mathscr T$.

The squared norms in this construction are uniformly bounded by a constant times the sum of the squared coefficients. Within matched cubes use the product of the single-site Gram estimates (3) with $p$ timelike derivatives on one of the separated single marks. This estimate for one site is just the disc argument above. The matrix has bounded row and column sums by the spatial density bound. The estimate persists for any fixed number of additional translation derivatives, with constants depending on those derivatives. For boosts of near factors we can require compact smooth boost averages as well, or perform smooth group averaging before the timelike derivatives. Differentiating a boost of the averaged family costs uniformly bounded norms, since the change of origins along the boost plane is bounded. The order of timelike differentiation is preserved under a conjugating boost, with the timelike direction transformed. Consequently the independent chart translations and common near boosts are strongly continuous on this space. These assertions follow as well by writing a small group difference as an integral of the differentiated arrays, which obey the same Gram estimate.

Within $\mathscr T$ write $H_j,P_j$ for the time and first spatial generators in the individual factors, and $H_*=\sum H_j$. All satisfy the cone bound. No $H_j$ has a zero mode here. In fact on an individual tensor column the norm of its projection at $H_j\le l$ is $O(l^p)$ by the timelike derivatives. To see that the assertion persists in the sums, smooth in that time with a real compactly supported function of width $1/l$ whose multiplier is bounded below at $[0,l]$. Every entry then has the $O(l^{2p})$ bound. Outside distance $C/l$ in that factor use its original $O(r^{-p})$ bound by the disc argument with the enlarged time supports, keeping the other factors' decay. In the other factors distances and estimates are unchanged. The resulting row and column sums tend to zero by counting and $p>3$. This proves the claim by closure.

### Density with the common derivatives imposed

For a designated $J$ let $D_J(t)=e^{itQ_J}$ move its factors by the common translation specified above. The vectors of translation parameters in chart coordinates may depend on the ordered cubes. They are uniformly bounded at fixed $t$. These are strongly continuous groups by the derivative bounds, commute with one another and with all time translations, and preserve $\mathscr T$. We use families closed under all fixed bounded changes of the positions allowed in the previous paragraph, keeping the original labels of centres and cubes. The displacements in a summand are the same for all its terms.

Each $Q_J$ has zero kernel. This follows from the result about $H_j$ for a pure time direction. In the other case put $a_j=e_j\cdot e_{j_0}$ for the near positions in $J$, with $e_{j_0}$ the selected direction. The common near boost conjugates the spatial generator to
$$
               P_\perp+\cosh(\eta) P_\parallel+\sinh(\eta) H_a,
 \quad P_\parallel=\sum_{j\in J,\ {\rm near}} a_j P_j,\quad
       H_a=\sum_{j\in J,\ {\rm near}} a_j H_j .                  \tag{4}
$$
Choose the sign of rapidity for this formula. $P_\perp$ includes the far positions as well as the transverse part of the near positions. These are joint generators of commuting groups with the indicated parameters in each summand. The inequalities $|P_\parallel|\le H_a$ and $H_a\ge\frac12\sum_{j\in J,\ {\rm near}} H_j$ pass by the joint spectral measures on the continuous space. Thus $H_a$ has no kernel. At almost every joint spectral value the derivative of (4) in rapidity is strictly positive. Integrating the zero-eigenvalue projection in rapidity and using continuity, as in [the single translation argument](YM4_Rescaled_Pairing.md#using-both-crossing-conditions), proves the assertion.

The vectors with all the common derivatives therefore span densely. We need the real version with near probes required to stay inside given right wedges, or all inside given left wedges. Use only translations into those wedges, choosing the positive sign in $D_J(t)$ on the right and the negative on the left. The first-direction component of the common spatial shift has the required strict sign at every near member. The compact integrals
$$
             (1-D_J(t))^p \xi
                  =(-1)^p\int_{[0,t]^p}
                        D_J(u_1+\cdots+u_p)(iQ_J)^p\xi\,d^p u
$$
use oriented integrals. Apply them for every designated subset. Hence the products of the difference powers belong to the real closure of the differentiated arrays when the original coefficients are real and factors Hermitian. Averaging each $t$ over $[0,T]$ or $[-T,0]$ and sending $T$ to infinity gives the identity strongly: every term of positive degree in the binomial expansion has zero time average by the absence of a kernel. All operations commute. This proves the density assertion also with the wedge requirements. For a fixed finite average only finite displacements and ordinary Riemann sums are needed. No cutoff estimate has to be uniform as $T$ grows.

### The isometry into the physical Hilbert limit

On arrays with all common derivatives use the actual sum of products in place of the direct sum of tensors. Its Gram entries have the same limits. Indeed discard Hausdorff distances above $K$ by (3) and the summable tail, both for the actual sums and for the tensors. At any fixed $K$ eventually every matched pair uses precisely the same cubes, with exactly one point of each tuple in each of those cubes. Distinct lengths cannot occur in such a match. For each term of the finite product rule, pair the two factors in each cube by commutation. The joint expectation differs from the product of the expectations by $o(1)$ uniformly at fixed $K$, by [the spatial cluster estimate](YM4_Rescaled_Pairing.md#the-correlation-spaces-at-separated-centres) applied to the paired factors. Their individual diameters are bounded in terms of $K$, and the different pairs are at diverging distances. Only $O_K(1)$ entries in any row or column remain. Take the ultralimit then $K\to\infty$. This proves the Gram assertion, including orthogonality of distinct sectors. It gives an isometry $V$ on the direct sum of all $\mathscr T$ by density.

Simultaneous time displacement is preserved by the product rule, hence $V$ intertwines that group. It also intertwines the limiting positive heats. For example the uniformly bounded squared norms of the time derivatives of the differentiated sums follow from (3) on differentiating once more. This gives uniform continuity before the limit and allows time integration on the Poisson kernels. It follows that the range reduces the heat.

## Low frequencies in the physical correlations

For the crossing identity we need a uniform bound at zero energy on the actual differentiated sums. We give the proof because the number of terms can invalidate a bound obtained on any fixed product.

Fix one tuple. It contains a nonempty designated subset at distance at least $c_m N$ from the remaining members, or the designated subset is the whole tuple. Indeed take one connected component after joining points at distances below $N/(100m)$. Its diameter is at most $N/100$, giving the required condition on near normals. Denote by $\psi_\alpha$ the differentiated product column. For $l\le1$,
$$
      \|\mathbf1_{[0,l]}(H_n)\psi_\alpha\|
                                 \le C(l+N^{-1})^p .             \tag{5}
$$
For the whole tuple use the common generator on the vacuum column and the cone bound. Otherwise expand all derivatives except the $p$ common ones at this component $X$, keeping the other factors as a product $Y$. For a unit vector $f$ of energy $\le l$, use the two branches glued by commutation on the real interval $|z|<c_m N$,
$$
 \begin{cases}
   \langle f,Y e^{izH_n}(\partial_\xi^p X)1\rangle,
                                                   &\operatorname{Im}z>0,\\
   \langle f,e^{izH_n}(\partial_\xi^p X)e^{-izH_n}Y1\rangle,
                                                   &\operatorname{Im}z<0 .
 \end{cases}
$$
Here $\xi$ is its common direction. At height $u>0$ the upper branch is bounded by $Cu^{-p}$ by the cone. At height $-u$ expand the commutators with $P(\xi)$ in the lower branch, putting powers on the two end vectors. Their norms cost $l^j e^{lu}$ and $C u^{-(p-j)}$, respectively. The undifferentiated $X$ is bounded. On a circle of radius $a=c/(l+N^{-1})$ the resulting sum is at most $C' u^{-p}$. The same maximum principle as in (3) gives (5) on taking the supremum over $f$. No bound on the norm of a joint sum is substituted for a bound on its individual derivatives.

Write $F_n=\sum c_{n,\alpha}\psi_\alpha$ for the actual sum in one sector. For $N^{-1}\le l\le1$, use the time multiplier $\widehat k(H_n/l)$ of (2) in the rescaled pairing. Each smoothed tuple has norm $\le C l^p$ by (5) and rapid decrease, summing over dyadic intervals above $l$. Hence at Hausdorff distance $\le C'/l$ the Gram row and column sums cost at most $C l^{2p-3m}$. Farther away use (3), retaining the bound $C r^{-p}$ even after the common time smearings of the two tuples: they shift the two time levels by at most $2/l$ relatively, while the isolated component has separation at least $c_m r$. Take $C'$ large enough. Summing that tail gives
$$
       \|\mathbf1_{[0,l]}(H_n) F_n\|^2\le C l^{p-3m}
                                  \quad (N^{-1}\le l\le1).        \tag{6}
$$
For smaller energies one bound is $C N^{-(p-3m)}$ by monotonicity. Another for the part off the vacuum is $C N^2 l^2$ by (2) of the rescaled pairing on the whole containing cone of radius $O(N)$, using the uniform norm bound on $F_n$ from (3). Indeed the same proof rescales the unit of length to $N$ and uses the Hermitian column norm, with the vacuum component removed. Use the real and imaginary combinations separately if the coefficients are complex. On dyadic intervals below $1/N$ the sum of the two bounds' minimum divided by the lower endpoint is at most $C N^{1-(p-3m)/2}$, by splitting where they agree. In particular
$$
      \lim_{l\downarrow0}\limsup_n
                \int_{(0,l]} E^{-1}\,d\mu_{F_n}(E)=0 .            \tag{7}
$$
The power $p$ was chosen before taking these limits.

## The two crossing identities on the sectors

In one sector let $w=V^*(w_n)_{\mathcal U}$ and $z_\epsilon=f(H_*)w$ with $f(E)=(\sigma E/(1-e^{-\sigma E}))^{1/2}\widehat k(\epsilon E)$ as in (6) of [the rescaled pairing](YM4_Rescaled_Pairing.md#using-both-crossing-conditions). At $\sigma=0$ the ratio is one. For $a>\sigma+\epsilon$ put the near factors strictly in $x_1>a+|t|$ in their charts, or all strictly in $x_1<-a-|t|$. Far factors are unrestricted within their bounded assignments. All the physical factors lie strictly on permitted sides with the additional time margin. Thus for the differentiated arrays with real coefficients and Hermitian factors,
$$
         \operatorname{Im}\langle z_\epsilon,H_*^{-1/2}\xi\rangle=0.       \tag{8}
$$
In fact before taking the limit the Hermitian product and its finite sums commute with the smoothed $a_n$. Distinct factors of one tuple are spacelike separated throughout the required compact motions. Move the square root of $H_n$ to the smoothed $v_n$ as in the rescaled pairing. The inverse on the product columns passes by (7), the isometry and continuous truncation away from zero and infinity.

Equation (8) holds also on the generating arrays without the subset derivatives, still with the stated wedge margins and individual timelike derivatives. To check the inverse norm in this assertion use the single-factor low-frequency estimate in the product spaces above. Its bound $O(l^{p-3})$ on the squared norm implies finiteness of $\|H_*^{-1/2}\xi\|$. The subset motions commute with $H_*$ and the difference averages used in the density proof converge strongly on $H_*^{-1/2}\xi$ too. Finite translation derivatives of these smoothed arrays have the same inverse bound. This justifies the compact integrals and then removal of the difference averages in (8).

If at least one position is far, translate it alone by any fixed chart time. The imaginary pairing stays zero. Since this factor has strictly positive time spectrum, the whole complex pairing is zero. For instance use the Fourier transform of the finite complex spectral measure for $H_j$ between $z_\epsilon$ and $H_*^{-1/2}\xi$. Reality forces reflected conjugate symmetry and there is no atom at zero. To remove the near wedge restrictions take independent translations of the near factors. The same pairing is zero on an open set of these translations, so it vanishes everywhere by the forward spectrum in the individual factors, continuing along timelike directions. Hence $z_\epsilon=0$ in that sector. For the density in this last inference, the inverse images of the generating arrays span densely: they span a translation-invariant space whose closure reduces $H_*$, and applying bounded truncations of the square root to them recovers the original arrays in the closure. Sending $\epsilon$ to zero on bounded energy intervals gives $w=0$.

If every position is near, the two undifferentiated real wedge spans are symplectic complements. Indeed on the direct sum of tensors take the tensor product of the wedge conjugations within each summand and the common near boost. The conjugations reflect the first spatial coordinate and leave transverse positions unchanged, so the conjugation preserves the span under consideration, including the allowed timelike derivatives. The exponential boost identity on the Hermitian tensor columns passes to the Hilbert limit by compact spectral cutoffs, exactly as in [the real chart proof](YM4_Rescaled_Pairing.md#the-real-spaces-in-each-chart). For clarity, each real linear combination in a summand is fixed by the same antilinear boost involution. Its exponential endpoint norm therefore equals its own norm even when its tensor expansion has arbitrarily many terms. The complex wedge span is cyclic since a sufficiently large common translation in the first chart directions puts any one generating array strictly into the wedge, with an open set of such translations. Use analytic continuation along timelike directions and the common boost graph core argument. This gives the two fixed spaces and their duality. Inserting the regularising one-sided spatial differences of the rescaled pairing in (8) and then applying the real autocorrelation bound (8) there gives
$$
       \|\mathbf1_{[0,l]}(H_*) w\|^2\le
                       C\min(1,\sigma l)\|w\|^2.                 \tag{9}
$$
This last constant is independent of every configuration bound, of $p$ and of $m$. It comes entirely from the one-dimensional real pairing along the common first chart coordinates. The constants in (3), (5) and (6) are used only to verify the exact limit. The sector images are orthogonal and reduce the heat, so (9) can be summed over them with this single constant.

## The probes with positive transfers

We now verify that (1) belongs to these isometric images after the groupings. First keep the assumption of diverging separation within each tuple. In the direct sum of tensors form the arrays of the single positive-transfer columns. They belong to $\mathscr T$. Indeed on the vacuum a compact band in $(0,\infty)$ can be divided by $(iE)^p$ with a smooth compactly supported multiplier. Truncate its inverse transform smoothly in time and differentiate $p$ times. This gives compact-time derivatives converging in norm on the columns uniformly in the sites. The first norms of the undifferentiated time weights are bounded uniformly with all polynomial time moments. The required uniform summability of their Gram tails follows from the one-site form of (3): at distance $r$ cut the **undifferentiated** weights at a small fraction of $r$, differentiate the cutoff weights and use the disc estimate. The differentiated errors are $O_q(r^{-q})$ for each fixed $q$ by Schwartz decay. The same proof gives a common summable bound for cross terms with the untruncated weights. Thus the errors in the direct sums tend to zero by first cutting the Gram matrices at fixed matching distances.

Hermitian parts can be taken inside these compact time integrals with complex scalar coefficients on the two parts. At a fixed truncation further small compact group averages are allowed. To see uniform approximation here, for a single column after fixed time smoothing we have bounded energy derivatives and bounded local kernel norm. Its first-axis boosts act continuously at zero uniformly by the two translated wedge estimates and sine integral of [the smoothing argument](YM4_Rescaled_Pairing.md#removing-the-preliminary-smoothing-on-probes). The translated edges are at fixed offsets because the normal coordinates are bounded. For far positions only translation smoothing is used. Keep the individual timelike derivatives when averaging, transporting their directions. Their spacelike Gram tails are bounded uniformly by the disc estimate under the small group motions. Again truncate the Gram sums at fixed matching distances and then remove the small group averages. This proves membership using only the individual derivatives.

For the actual positive-transfer products the Gram entries with each other and with the compact commonly differentiated families converge to the entries of the corresponding tensors. The proof of the isometry applies: the tails are controlled by (3), while at bounded matching distances one may first truncate the Schwartz time integrals at a large fixed length to apply the cluster comparison to bounded kernels, then remove that truncation. Hence both the squared norm and the pairings with the dense image agree. This identifies the actual limiting vector with the image of the tensor vector. Integration of (9) against $e^{-l}dl$ gives (2) in the separated case, using $\sum_{\rm sectors}\|w\|^2\le1$.

## Coalescing positions

Apply the same finite-measure selection used for distances from the sphere to the finitely many pair distances within a tuple. At arbitrarily small cost in coefficient second norm, each distance is bounded by a fixed number or tends uniformly to infinity. Use the equivalence classes of bounded distances, enlarging the bound by the fixed factor $m$ if necessary. Choose a representative centre in each class. The number of original tuples producing one tuple of representatives is bounded at this stage by the unit-ball density and the fixed distance bound. Regroup the products, retaining their order within each class. The cost in the summed vector tends to zero by the commutator and Gram tail argument for reordering above, since the permuted factors have diverging mutual distances.

The product in a class is again a bounded positive-transfer factor. Its transfer lies in the sum of its individual compact bands. Take a common smooth transfer function of compact positive support equal to one on that sum and apply the corresponding time convolution to the class product. This leaves it unchanged, by spectral resolution. Truncate the **original** time weights in the class product at a large fixed length, keeping the last positive-band convolution. The base kernel before this last convolution now has bounded scaled assignment size, and the norm difference tends uniformly to zero as the truncation is removed. The bounds for approximation in radius $r$ with errors $O_q(r^{-q})$ remain uniform in the truncation, by the original absolute time tails and those of the last convolution. Thus (3) controls the Gram tails of the difference, so its coefficient sum tends to zero in Hilbert norm. We can therefore use the separated result for the representatives. A far centre remains far within its bounded class.

All omissions can be made simultaneously for any fixed finite sum of the arrays. The resulting norm errors tend to zero and the numerical constant in (2) does not change. This completes the proof of (2) and of the assertion about the far positions. No density in the full Hilbert limit has been presumed.
