# Smearing the Interacting Correlations and Choosing Contact Terms

Use the fields of [the all-insertion theorem](POLYNOMIAL_ALL_INSERTIONS.md). The distinction between renormalising a single polynomial and choosing contact terms for products is necessary even at two points. We give a construction **at the cutoff** which extends the separated functions to distributions. It is one choice of finite and divergent contact subtractions. Reconstruction, Ward identities at collisions and uniqueness of the contact prescription are not inferred from the extension.

## 1. Growth towards the Diagonals

Fix any finite list $\mathbf P$ and let $\Delta_i$ be the maximum weight used in its $i$th entry. Work first on $T\geq 2u$ and write $\delta(\mathbf x)$ for the minimum of $u$ and the pairwise maximum-norm periodic distances. For $m=1$ set $\delta=u$. If $h_K\leq u$ we have, with constants uniform in $T$ and late $K$,

$$
\left|\mathbb E_{K,T}\prod_i[P_i]_K(x_i)\right|
\leq C_{\mathbf P}
   \left(\frac{u}{\max(h_K,\delta(\mathbf x))}\right)^{\,\sum_i(\Delta_i+1)}\;. \tag{C1}
$$

The same bound holds for the connected expectation by its finite partition formula. On a fixed smaller torus the constants may depend on it. Changing the norm in the separation costs only a constant.

**Proof.** In (G5) choose $b_{1,i}<M^{\Delta_i+1/3}$, which is possible by the strict gap in [G3](POLYNOMIAL_GENERAL_STEP.md). For the identity use a uniform bound. From (3) of the all-insertion proof and boundedness of each microscopic stencil the individual bare supremum is at most $C_i(u/h_K)^{\Delta_i+1/3}$. This gives (C1) at collisions and whenever $\delta/h_K$ is bounded by any fixed constant.

Otherwise take the cell side $b$ to be a power of $L$ times $u$ between fixed positive multiples of $\delta$, smaller than $\delta/4$. Use the grid shift and the independent subcells of Section 3 of [the quadratic argument](POLYNOMIAL_CONTINUUM_LIMIT.md). The subcell sides $b'$ are still comparable to $\delta$ with constants depending on $m,L$. Make the upper multiple small enough that the chosen grid below is at least as fine as every reference end and all stencils fit. Take the terminal mark grid $j$ to be the least compatible index for which $b'/h_j$ is larger than a fixed constant giving the separation in G4 on the reflected array of sixteen copies. The admissible terminal counts form a finite set, since one additional block multiplies the count by $M$. We have

$$
j=\log_L(u/\delta)+O_{\mathbf P}(1)\;.
$$

If this grid is not reached with the required preliminary depth, then $\delta/h_K$ is bounded by a fixed constant and the first estimate applies. At a reached grid the end units of (3) are bounded by $C_i b_{1,i}^{j/n}$. On the cube of side $2b'$ remove the scalar vacuum. The marked exponential and mandatory coefficient bounds at fixed terminal counts in those units give a bounded numerator, since the classical energy is nonnegative. The passing neighbourhood of radius $c X_j^{-1/2}$ gives a lower mass at least a fixed inverse power of $1+X_j$. The pressure multiplier for shortening is at most a power of $2+j$ by (M3) and the argument of [M2](POLYNOMIAL_MATCHING.md), summing the one-ratio bounds with weights $L^{-4i}$ and then the fixed large-period spread. Thus the price beyond the end units is at most $C(2+j)^C$ by (M1). The mixed chessboard bound multiplies the individual estimates. Absorb the fixed polynomial in $j$ in the remaining exponent margin, increasing the constant for bounded $j$. This proves (C1). $\square$

## 2. Local Subtractions of Test Functions

We choose the prescription on connected functions first. Let $r\geq2$ be the order of a connected function $U_K$ and take the integer $p=\sum_{i=1}^r(\Delta_i+1)$. Write $d_{ij}$ for the Euclidean distance on the torus and $d=\min_{i<j}d_{ij}$. Fix $a>0$ smaller than one tenth of the period and at most $u/10$, taking one common $a$ on all $T\geq 2u$. Let $\chi$ be a smooth cutoff equal to one up to $a/2$ and zero beyond $a$. Off collisions partition a neighbourhood of the diagonals among the nearby pairs. For example use a continuous nonnegative function $\psi$ equal to one at $1$ and vanishing for arguments $\geq2$, and put

$$
\omega_{ij}(\mathbf x)=
\frac{\psi(d_{ij}/d)}{\sum_{k<l}\psi(d_{kl}/d)}\;.
$$

Only values multiplied by $\chi(d)$ are needed. For a contributing pair lift the shortest displacement uniquely and take its midpoint modulo the period. Let $T^p_{ij}F$ be the Taylor polynomial in that displacement through order $p$ of a smooth joint test $F$, evaluated at the actual displacement, with the midpoint and all other variables fixed. Thus all derivatives used are evaluated on the diagonal $x_i=x_j$. Put

$$
\mathcal R F(\mathbf x)=
F(\mathbf x)-\chi(d)\sum_{i<j}\omega_{ij}(\mathbf x)T^p_{ij}F(\mathbf x)
$$

off collisions, and set $\mathcal R F=0$ on collisions. The term for a pair of weight zero is understood to be zero without choosing a displacement. Since $d_{ij}\leq 2d$ for contributing pairs, Taylor's inequality gives

$$
|\mathcal R F|\leq C_{p,r}d^{p+1}\sup_{|\alpha|\leq p+1}|\partial^\alpha F|
$$

for $d<a/2$. No derivative of the nearest-pair weights is used. Ties between nearest pairs give the same continuous prescription. In particular the procedure does not require a projection onto the union of intersecting diagonals.

Define the renormalised connected functional on this test by

$$
U_K^{\rm ext}(F)=h_K^{4r}\sum_{\mathbf x} U_K(\mathbf x)\,\mathcal R F(\mathbf x)\;. \tag{C2}
$$

For a singleton use no subtraction. At the cutoff this is the ordinary connected functional minus a distribution supported on the union of diagonals. Indeed the difference uses only evaluations and derivatives on those diagonals, including the omitted collision values in the lattice sum. This is a joint-product renormalisation in addition to the single-site matrices. It does not alter the value on tests supported off the diagonals. In particular it is not a claim that moments of naively smeared, uncorrected lattice products have finite limits.

## 3. Convergence on All Smooth Tests

By (C1) the integrand in (C2) near a collision is bounded by $C d$ times the test seminorm, also when $d$ is comparable to $h_K$. Away from collisions it converges on the grid locally uniformly by (1) of the all-insertion theorem and the moment–cumulant identity. Thus taking a fixed distance cutoff first gives convergence by Riemann sums, and removing it costs a quantity tending uniformly to zero. The limiting integral defines a distribution of order at most $p+1$. On infinite volume the same argument works on compactly supported tests along the common period subsequence. The limit extends continuously to Schwartz tests on Euclidean space. In fact the subtractions compare configurations at bounded displacement, so each seminorm in the estimate can use a local supremum at distance at most $2a$ from the configuration. Multiply by an integrable inverse power of $1+|\mathbf x|$ and use the corresponding Schwartz weight. This proves temperedness.

For moments, take at the cutoff and in the limit the sum over set partitions of the tensor products of the connected extensions in the disjoint sets of variables. To see convergence on a general smooth test, apply the indicated $\mathcal R$ in each block separately. The weights for different blocks depend on disjoint variables. Iterated Taylor estimates use finitely many mixed derivatives and supply one factor $d_B^{p_B+1}$ for every block close to an internal collision. The product estimate and Riemann argument apply verbatim, without a density assumption about tensor products of test functions. The difference from the original moment functional at the cutoff remains supported on partial diagonals. Permutation, conjugation, and the orthogonal symmetries already proved for the separated functions are preserved by the midpoint and distance choices.

For tests in a reflection form with compact support in strictly ordered positive times, each integrated list and its reflection have no collisions. Their contact terms vanish. Positivity on those tests follows by the separated estimate and lattice reflection positivity. The construction makes no additional positivity assertion for arbitrary tests whose individual lists include collisions. Different diagonal extensions can have different such properties.

## 4. A Bound with One Constant per Insertion

At distinct points the order dependence in (C1) can be improved considerably. For $T\geq2u$ put $d_i=\min(u,\min_{j\ne i}|x_i-x_j|_{\infty,T})$, with $d_1=u$ for a singleton. For any $\epsilon>0$ there are finite constants depending only on each individual field and $\epsilon$, so that for every $m$,

$$
|S^T(P_1,x_1;\ldots;P_m,x_m)|
\leq\prod_{i=1}^m C(P_i,\epsilon)
        \left(\frac{u}{d_i}\right)^{\Delta_i+\epsilon}\;. \tag{C3}
$$

The same estimate holds on the infinite-volume limits with ordinary distances. The constants do not contain $m$. With a finite set of labels and minimum distance bounded below this gives an exponential bound in the number of observations. For the connected moment multiply the right hand side by at most $2^{m-1}m!$.

**Single-cell estimate.** First consider a single fixed field in the midpoint convention of M2. At cell width $b$ a power of $L$ times $u$, $b\leq u$, the calculation of (C1) bounds its cell quantity by $C_\epsilon(u/b)^{\Delta+\epsilon}$ in cutoff upper limit, uniformly in $T\geq2u$. We justify the arbitrary small loss without changing the physical scheme. At a fixed intermediate index $j$ in the common portion, the unscaled induced physical step matrix on the normalised sections is lower triangular in ordinary polynomial degree, up to $O(j^{-\eta'})$, with diagonal $M^{-w}$ in each weight. This is the jet comparison in [E4](POLYNOMIAL_EXTERIOR_TESTS.md), applied at this grid, before the exterior evaluation. Indeed the triangular system uses the diagonal blocks of (G4) at the common limiting lift. The physical row of each of those diagonal blocks vanishes on the stable part. The difference of normalised sections is bounded by the geometric sum of the errors on the preceding grids, at most $C j^{-\eta'}$, including the preliminary blocks as the cutoff increases. On the finitely many grids through any fixed $j$ the switch has already occurred for all sufficiently late cutoffs. The other blocks are uniformly bounded. We may therefore use a further equivalent physical norm with successively decreasing weights by ordinary grade so the strictly lower entries are as small as desired. At sufficiently large indices the inverse norm is at most $M^{\Delta+\epsilon/3}$. The bounded initial portion of this backward product near the reference end costs a fixed factor. The graph slope bound implies the same growth for the whole single-root norm, up to a fixed equivalence. This norm change only estimates the product. It redefines neither the controls nor the calibration.

For use with R5 one needs also a crude bound on **earlier** norms relative to the improved bound at $j$. This follows by the original uniform inverse estimate from that grid towards the microscopic input. Thus shortening to $2b$, with its bounded terminal counts, costs only $C_\epsilon (u/b)^{\Delta+\epsilon/3}$ times the polynomial in $2+\log_L(u/b)$ in the proof of (C1). Absorb the polynomial in the spare exponent. For $b$ in the remaining finite range use the bound at a fixed smaller subcell. All estimates are in the order of limits with $b$ fixed first, and require no estimate uniform in $m$ of how late the cutoff must be.

**Nested cells.** In a cell of side $b$ containing several factors, put them into its $L^4$ subcells and suppose their stencils miss the dividing planes. The cell quantity of their product is at most the product of the corresponding subcell quantities, with the actual positions in those subcells. To see this, repeat the full parent array, then apply the mixed chessboard inequality on the smaller cells to that product. Copies of a particular subcell have the same cell quantity under the reflections and translations. The exponent from taking the parent root cancels the number of its copies. Thus each child contributes exactly one factor. This reasoning works also for a rectangular stage of the subdivision. It can be used recursively, stopping the subdivision in different cells at different depths.

For each $i$ let $b_i$ be the largest $uL^{-j}\leq d_i/4$. Use one common shift of the nested tilings, starting with cells of side $u$. Stop at $b_i$ along the branch containing point $i$. No other point lies in that cell and $4\leq d_i/b_i<4L$. Let $a_i$ be the distance of point $i$ to its nearest face at that level. A common uniform shift in a cube of side $u$ gives
$$
\mathbb P(a_i/b_i<s)\leq 8s\qquad(0<s<1/2)\;.
$$
This uses only the marginal of the shift modulo $b_i$. Hence $\mathbb E\log(b_i/a_i)\leq 1+\log8$ by integrating the tail, regardless of correlations between the margins. For weights $w_i=\Delta_i+\epsilon$ there is a shift, avoiding all the faces, with
$$
\sum_i w_i\log(b_i/a_i)\leq 2(1+\log8)\sum_i w_i\;.
$$
For the fixed finite list round this shift to the microscopic grid. At late cutoffs the actual margins including the position errors are at least $a_i/2$ and all stencils fit. The ancestor faces are a subset of the faces at the stopped level. Use the independent subcell inequality (3) of [the quadratic proof](POLYNOMIAL_CONTINUUM_LIMIT.md) with the largest power-of-$L$ side at most $a_i/4$, placing the point at the prescribed relative midpoint offset. Its side is at least $a_i/(4L)$. The single-cell estimate now gives (C3), since the exponential of the weighted logarithmic loss is a product of constants depending on the individual weights. In particular an exceptionally small margin of one point is not charged to every other point.

In the moment–cumulant formula the distances within a subset are no smaller than the original $d_i$. The sum of absolute partition coefficients is bounded by the number of ordered partitions, which is at most $m!2^{m-1}$ by ordering the elements and cutting the order at a subset of its $m-1$ gaps. This proves the connected bound.
