# The Colour and Shape Lemmas for Shrinking Wilson Loops

We fix the compact connected group of [W, line 84](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84), with simple Lie algebra. Write $V=\operatorname{Lie}G$ in the skew convention, with the invariant real trace metric of the four manuscripts. Thus $V$ is the real colour space, of dimension $d$. For a unitary representation $\pi$ let $t_a=d\pi(e_a)$ in an orthonormal basis of $V$ and write $\operatorname{tr}_\pi$ for the normalised matrix trace. We work over the reals, allowing both real and imaginary parts of complex expressions. We will need a single representation, chosen using the group alone.

## L1 A Representation Which Distinguishes the Inner Group

**Lemma 1.** There is a nontrivial irreducible representation $\pi$ of $G$, factoring through the adjoint group, such that the common stabiliser in $O(V)$ of the real and imaginary parts of all ordered tensors
$$
T_m(X_1,\ldots,X_m)=\operatorname{tr}_\pi(d\pi(X_1)\cdots d\pi(X_m))
$$
is exactly $\operatorname{Ad}G$.

**Proof.** For any such representation $-T_2$ is a strictly positive multiple of the metric by simplicity, and
$$
T_3(X,Y,Z)-T_3(X,Z,Y)=T_2(X,[Y,Z])\;.
$$
It follows that the stabiliser preserves the bracket. We construct a representation for which a bracket automorphism preserving the traces must be inner.

Here are details to cover also groups with diagram automorphisms and nontrivial central quotients. Choose a maximal abelian subalgebra $\mathfrak t\subset V$. The commuting skew operators $\operatorname{ad}H$, $H\in\mathfrak t$, give the complex root decomposition with eigenvalues $i\alpha(H)$. The common zero space is $\mathfrak t_{\mathbb C}$ by maximality. The roots span $\mathfrak t^*$ since $V$ has zero centre. Choose $H$ with no root zero and all root values distinct. Call the roots positive when $\alpha(H)>0$.

We recall the two elementary root facts used in the proof. With complex conjugation relative to $V$, the adjoint of $\operatorname{ad}X$ is $-\operatorname{ad}\bar X$. For a unit root vector $X_\alpha$, invariance of the bilinear extension of the metric gives $[X_\alpha,\bar X_\alpha]=i\alpha^\sharp$, where $\sharp$ uses the metric on $\mathfrak t$. Consequently for a vector $Y$ in the $\beta$ space,
$$
\|[\bar X_\alpha,Y]\|^2-\|[X_\alpha,Y]\|^2
=(\alpha,\beta)\|Y\|^2\;.
$$
If $\beta=\alpha$ and $Y$ is orthogonal to $X_\alpha$ the first bracket is zero, by pairing it with $\mathfrak t_{\mathbb C}$. Hence the root spaces are one-dimensional. Two distinct positive roots that are indecomposable as sums of positive roots have nonpositive inner product, since otherwise their difference is a root by the displayed identity. The indecomposable roots span by successively splitting positive roots. They are independent since in any dependence, moving the positive and negative coefficients to opposite sides gives a common vector of nonpositive squared norm, while a nonempty positive combination has positive value on $H$. They thus form a basis. They generate the positive root spaces by brackets. Indeed if $\alpha=\beta+\gamma$ is a sum of positive roots, one of $(\alpha,\beta),(\alpha,\gamma)$ is positive, say the first. Then $[\bar X_\beta,X_\alpha]\ne0$ belongs to the $\gamma$ space and adjointness gives $[X_\beta,X_\gamma]\ne0$. This also excludes a double of a root. It follows that an automorphism acting trivially on $\mathfrak t$ is inner. Its unit phases on the indecomposable roots are realised by exponentiating a single element of $\mathfrak t$, and after removing these phases it fixes all root vectors.

List the positive roots in decreasing order at $H$ as $\alpha_1,\ldots,\alpha_s$ and put $\lambda_k=\sum_{i\le k}\alpha_i$. Their span is $\mathfrak t^*$. In $\bigwedge^k V_{\mathbb C}$ the top $H$ weight is $\lambda_k$, with multiplicity one, since the $k$ largest individual eigenvalues of $-i\operatorname{ad}H$ are distinct and positive. The group permuting the finite root set linearly on $\mathfrak t^*$ is finite. Choose positive integers $n_k$ so that $\lambda=\sum n_k\lambda_k$ is fixed by no nonidentity member. For instance take $n_k=t^k$ and avoid the finitely many positive integer zeros of the nonzero vector polynomials. In the tensor product of the corresponding exterior powers with these multiplicities the top weight line is unique. It belongs to a single irreducible summand, by orthogonal decomposition into invariant subspaces. Take that summand for $\pi$. This construction takes place in tensor powers of the actual adjoint representation.

For a bracket automorphism $\phi$ preserving all $T_m$, multiply it by an inner automorphism so that $(H,\phi H)$ is maximal on the inner orbit. First variation gives $[H,\phi H]=0$, so $\phi H\in\mathfrak t$. Its centraliser is exactly $\mathfrak t$ by dimension, and $\phi\mathfrak t=\mathfrak t$. In a real root plane the second variation is a strictly negative constant times $\alpha(H)\alpha(\phi H)$. Thus $\phi$ preserves the positive roots as a set. The weights of $\pi$ on $\mathfrak t$ are preserved with multiplicities since traces of all powers give the characteristic polynomial on each direction by Newton's identities, and factorisation of the resulting polynomial in the direction and the spectral variable identifies the multiset of linear forms. The highest weight is intrinsic to the positive set. Indeed the top line is killed by the positive root spaces, and applying products of negative root vectors to it spans the irreducible module. For the latter assertion commute positive factors to the right and Cartan factors past root vectors, using the bracket to reduce the number of factors in each commutator. The whole generated module is invariant and nonzero. Thus all other weights are $\lambda$ minus nonempty sums of positive roots. The unique highest weight must be fixed. Our choice of $\lambda$ forces the trivial action on $\mathfrak t$. The preceding root argument finishes the proof. $\square$

The same proof works with any nontrivial irreducible representation whose ordered traces have this stabiliser. For example the adjoint representation alone would retain all automorphisms of the algebra. An outer symmetry can then exclude some of the required tensors.

## L2 One Trace with Contracted Pairs

For an ordered set of $m$ places and a partial pairing $\mathcal P$ of some of them, contract the two colour indices of each pair in $T_m$ with the metric. Denote the resulting tensor on the remaining places by $T_{m,\mathcal P}$. Permutations of the free places are allowed. The empty trace has value one.

**Lemma 2.** For every $r$, the invariant tensors on $r$ colour variables are spanned by the real and imaginary parts of the $T_{m,\mathcal P}$ with $m-2|\mathcal P|=r$.

**Proof.** We first allow tensor products of traces. The metric itself is available from $T_2$. Identify tensors with their duals by the metric. For a real invariant tensor $u$ consider the orbit under $O(V)$ of the list of all real and imaginary trace tensors. The function carrying the list transformed by $k$ to $k u$ is well defined by Lemma 1 and continuous, since the compact homogeneous space maps bijectively onto this orbit. Polynomials in finitely many entries of the list approximate its coordinates uniformly by the real Stone–Weierstrass theorem. Averaging such a polynomial map $p$ by
$$
z\longmapsto\int_{O(V)} k^{-1}p(kz)\,dk
$$
gives an equivariant polynomial map with the same approximation error on the orbit. The averaging integrates finitely many products of matrix entries. Each integral is a sum of metric contractions. To see this directly, generate the columns of a Haar orthogonal matrix in succession by the uniform measure on the unit sphere orthogonal to the preceding columns. Integrate the last used column first. Its odd moments vanish and its even moments are sums of products of entries of the projection onto that orthogonal complement. This follows by polarising the moment in a single direction, which is a constant times the appropriate power of the projected squared norm. Substitute $1-\sum c c^t$ for the projection and continue with the earlier columns. Since $k^{-1}=k^t$, the variable indices of the tensors in the monomial are paired with one another or with output indices, including possible pairs between output indices. The latter use the available metric. This proves that $u$ lies in the closure of the contraction span. The target space at fixed $r$ is finite dimensional, so the span is closed.

For skew generators the conjugate trace is $(-1)^m$ times the reversed one. We can therefore work with complex ordered traces and take real and imaginary parts afterwards. To reduce a product of traces to a single trace, use the nonnegative operator on $\operatorname{End}(\pi)$
$$
\mathcal L B=-\sum_a[t_a,[t_a,B]]\;.
$$
Its kernel is the scalar matrices by irreducibility. The spectral projection onto that kernel is $B\mapsto\operatorname{tr}_\pi(B)1$ and is a polynomial in $\mathcal L$, by interpolation on its finite spectrum. Since $-\sum_a t_a^2$ is scalar, this is also a polynomial in $B\mapsto\sum_a t_a B t_a$. In particular
$$
\operatorname{tr}_\pi(A)\operatorname{tr}_\pi(B)=
\sum_{j=0}^{J}c_j\sum_{a_1,\ldots,a_j}
\operatorname{tr}_\pi(A t_{a_1}\cdots t_{a_j} B t_{a_j}\cdots t_{a_1})\;.
$$
Each new colour index occurs twice. The identity holds also with further contractions outside these two words by linearity. Iterate, replacing every remaining product by one word. $\square$

The sums over contracted indices in this lemma are not proposed as extra lattice observables. The next two steps show how they are generated by shrinking ordinary loops.

## L3 A Simple Contour with Independently Movable Corners

Fix $0<\eta\leq1$. For any positive integer $m$ prescribe an ordered coordinate plane $I_i=(a,b)$, $a<b$, at each successive place. We construct $2^m$ simple polygons differing in separate boxes. Their chord–arc constants are at most $2+\eta$, **independently of $m$**, so any fixed $\Lambda_*>2$ suffices by decreasing $\eta$. This checks the shape restriction of [W, lines 119–122](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L119).

Choose $\epsilon$ a power of $L$ with $0<\epsilon<\eta/200$. In template coordinates $(x_0,x_1,x_2,x_3)$ start with a square of side $S=10(m+1)$ whose outgoing side runs from $0$ to $S e_0$ and whose return lies at $x_1=-S$. Choose
$$
10i<x_{i,0}<10i+1/10\;,\qquad
5\epsilon<x_{i,j}<6\epsilon\quad(1\le j\le3)\;,\qquad
0<\delta_i<\eta\epsilon/2\;.
$$
Write $t_i=x_{i,0}$ and $y_i$ for the three transverse coordinates. The two routes at place $i$ go from $x_i$ to $x_i+\delta_i(e_a+e_b)$ in either order of the two positive coordinate steps. Index the contour by $\sigma\in\{0,1\}^m$, choosing $a,b$ for $1$ and $b,a$ for $0$.

Here are the connectors. Between all the specified transverse movements proceed in the positive $e_0$ direction.

* If $a=0$, move from the axis to transverse position $y_i$ by setting the three coordinates one at a time at normal coordinates $t_i-3,t_i-2,t_i-1$. Arrive at $x_i$ along $e_0$, and take the chosen route.
* If $a>0$, use the same three separate movements to reach $y_i-\epsilon e_a$ instead. At normal coordinate $t_i$ take a transverse step $\epsilon e_a$ to reach $x_i$, follow the chosen route, and then take another step $\epsilon e_a$.
* In either case return to the axis by setting the three transverse coordinates to zero one at a time at $t_i+1,t_i+2,t_i+3$. Continue to the next excursion. Merge collinear consecutive edges for the polygon but keep the common subdivision for the comparison.

On the outgoing side the normal coordinate never decreases. At each fixed normal coordinate the transverse pieces are simple and monotone. The nonnegative transverse locations and the end clearances separate the altered side from the three other sides except at its endpoints. A subarc of normal length $t\geq1/2$ has transverse length at most $8\epsilon(2t+1)\leq32\epsilon t$. Indeed each group of transverse movements has total length at most $8\epsilon$ and distinct groups are at least $1/2$ apart. A subarc of smaller normal length meets at most one group. With at most two coordinates changing monotonically its length is at most twice the maximum-norm distance. The only other case has $a>0$ and uses all three directions $0,a,b$. If it includes both an $e_0$ and an $e_b$ movement it contains at least one of the full $\epsilon e_a$ steps. The $e_b$ length is less than $\eta\epsilon/2$, and the other two lengths cost at most twice the maximum-norm distance. This proves the required bound along the altered side.

For points on the altered side and an adjacent side use the route by the common corner. The normal length to the corner and the distance travelled on the adjacent side are both bounded by the maximum-norm separation since $x_1\geq0$ on the altered side. The preceding long-arc bound gives the result, with no excursion when that normal length is below $1/2$. Opposite sides have distance at least $S$ and the half perimeter is at most $(2+16\epsilon)S$. The remaining corner comparisons are between ordinary perpendicular sides. All bounds hold on the torus once the family is sufficiently small.

The alternatives have equal length and endpoints. Their linear transport difference is the circulation around the positively oriented square $S_i$ based at $x_i$ of side $\delta_i$ in plane $I_i$. The ordering of the places is fixed and the $x_i$ still range independently over open four-dimensional boxes. After clearing denominators only finitely many positive clearances are needed for any one finite selection.

**The endpoint.** For a small simple coordinate polygon of perimeter $P$ in Euclidean space with chord–arc bound exactly two take opposite points in arclength. Their maximum-norm separation is at least $P/4$. A coordinate realising this separation uses at least $P/2$ of total variation on a closed curve. The sum of variations is $P$, so at most two coordinates qualify. One cannot suffice since each signed antipodal coordinate difference changes sign after half a turn and therefore vanishes somewhere. Thus exactly two coordinates vary, each with range $P/4$. Every point must lie on at least one of the four extreme faces of this square. A simple closed curve in its boundary is the entire boundary. The argument applies on a torus to a sufficiently small lifted contour. Hence one cannot quietly use the switched polygons under a strict square-only hypothesis.

## L4 The Polynomial Read at the Gaussian Limit

Use the polynomial potential $a=\sum_{l< D}a_l$ of [J1](POLYNOMIAL_JETS.md#j1-local-labels), where each $a_l$ is now a free Maxwell representative. Set $L_i(a)=\int_{S_i} da$ in colour space. Put
$$
K_{ij}=\int_{S_i}\int_{S_j}D_{I_i I_j}(z-z')\,d^2z'\,d^2z
\quad(i\ne j)\;,
$$
where $D_{IJ}$ is the free curvature kernel of [the local products note](POLYNOMIAL_LOCAL_PRODUCTS.md). With $R_{\le D}$ denoting truncation to weight at most $D$, define
$$
\mathcal H(S_1,\ldots,S_m)=
R_{\le D}\sum_{\mathcal P}
\left(\prod_{ij\in\mathcal P}K_{ij}\right)
T_{m,\mathcal P}\big((L_i(a))_{i\ \mathrm{free}}\big)\;. \tag{L1}
$$
The order of the remaining arguments is the order in the trace. The empty pairing is included. No same-place contraction occurs. [The calculation with the lattice integral](SHRINKING_LOOPS_GAUSSIAN.md) will produce this particular sum.

**Lemma 3.** The real and imaginary parts of (L1) together with one span $\mathscr P_D$. One may use a **finite** family of templates with integer vertices after one common dilation, all from L3.

**Proof.** Test the span by a real linear functional on $\mathscr P_D$, extended complex linearly, killing the constant and both parts of (L1). First divide by $\prod_i\delta_i^2$ and let each side tend to zero. Every place contributes one area factor including when it belongs to a paired edge. We obtain the same sum with $L_i(a)$ replaced by $(da)_{I_i}(x_i)$ and $K_{ij}$ by $D_{I_i I_j}(x_i-x_j)$. These are rational functions of the point coordinates, with values in the finite polynomial space. They vanish after applying the functional on the product of open boxes. Clearing denominators gives a polynomial identity, so the functional vanishes on these expressions at **every** distinct tuple of points. This is continuation of a finite algebraic calculation. No loop is physically moved through another loop.

Fix a desired partial pairing. For each desired pair assign both its places the same coordinate plane and approach one point by the other along a unit coordinate normal. Multiply by the fourth power of the pair distance before taking the limit. Only terms with that particular pair survive, since every other point remains separated, and the nonzero multiplier is $1/\pi^2$ by the explicit kernel. Repeat with distinct pair centres. The remaining sum still allows additional edges among the free places. Remove them by induction on the number of free places. For zero or one free place there are no such edges. A nonempty additional pairing on the free places gives a scalar multiple of an expression for a prescribed larger pairing with fewer free places, already annihilated by the induction hypothesis. We conclude that the functional vanishes on
$$
R_{\le D}T_{m,\mathcal P}\big(((da)_{I_i}(x_i))_{i\ \mathrm{free}}\big)
$$
for every prescribed pairing and arbitrary remaining planes and positions.

The scalar evaluations of the free curvature components at arbitrary positions span the dual of the uncoloured space of the $a_l$. Indeed if all vanish the polynomial potential is closed and hence a gradient by the radial formula. One can use an open set of positions separately in each place, since a polynomial vanishing there is zero. Thus linear combinations of the preceding expressions test every tensor of spacetime jet coordinates. Every invariant polynomial is a sum of these with invariant colour coefficients, by polarisation and projection onto the common colour-invariant subspace. Lemma 2 supplies all those coefficients. Truncating to weight $\le D$ preserves the conclusion since each monomial of the desired weight can itself be selected. The functional is zero.

It suffices to use the choices with coordinates and sides in $\mathbb Z[1/L]$, by continuity in the original open boxes. Select a finite basis from the spanning family. Multiply **all** lengths in it by the same sufficiently large power $b$ of $L$ to make every coordinate integral and each edge as long as required at the closure grid. This preserves the rank. The cross contractions are unchanged by dilation and the free direction of weight $l+1$ is multiplied by $b^{l+1}$. Thus on the entire target space the change is the same invertible diagonal operator. This proves the finite assertion. $\square$

## Selecting a Finite List without Taking a Singular Shape

For a fixed group given by exact Lie matrices and a weight bound $D$, the following selection uses finite linear algebra at each stage.

1. Form homogeneous polynomial one-forms in four variables through degree $D-1$, impose the linear Maxwell equations and quotient by the homogeneous gradients. On the symmetric products of the resulting colour variables of weight at most $D$, intersect the kernels of the infinitesimal colour actions of a Lie basis. Connectedness gives precisely the invariants. Record their dimension $s_D$.
2. Enumerate finite tuples of the choices in L3 with denominators powers of $L$, increasing the switch count and the exponent of the denominator together. Include all assignments of coordinate planes and the identity column. Compute (L1) in the chosen invariant basis. The area functionals integrate polynomials over rectangles, and the cross kernels have no poles on these separated products.
3. Retain a list once some $s_D$-rowed square minor is certified nonzero. For computable data one can use rational enclosures, subdividing the two squares in each cross integral and bounding the variation of the rational kernel by its first derivatives on the separated boxes. Increase precision on previously visited lists while enumerating new ones. A zero minor need not be recognised. A nonzero one is eventually exhibited by Lemma 3. Apply the one common dilation of that lemma **after** selection.

This procedure chooses the shapes. The response matrices of L13 or L14 are still needed to impose an interacting finite normalisation. The enumeration need not be efficient.

## L4a A Single Layout for the Whole List

There is a stronger finite choice. Write $s_D=\dim\mathscr P_D$. One can use **one** polygon layout with a finite number of switches and $s_D-1$ prescribed disjoint groups of switches, together with one constant. A group is measured by changing just its own switches, leaving all the others in position zero. One chosen real or imaginary component of this alternating sum gives one column. All polygons used have the same directed bond counts and the same counts of ordered corner types.

To prove this, first choose a basis from the point expressions in the proof of Lemma 3, including one. The argument with the rational identity proves spanning already for those expressions. Keep the selected words, component choices and planes, with independent point variables in every word. The determinant in this basis is a rational function of all the variables which is not identically zero. Require the first word to use the first consecutive boxes of L3, the second to use the next boxes, and so on. The resulting cartesian product is open and nonempty. A nonzero numerator polynomial cannot vanish on it. Thus we can choose positions in the new boxes with nonzero determinant, and choose them on the dense native grid group. Take the square sides sufficiently small and positive in that same group. After dividing by the respective products of areas the determinant stays nonzero by continuity at zero side. Now dilate everything together as in Lemma 3. When measuring any one group all unused excursions are simply part of the common unchanged contour.

For $a>0$ in L3 the change replaces the consecutive lengths $\epsilon,\delta_i,\epsilon+\delta_i$ in directions $a,b,a$ by $\epsilon+\delta_i,\delta_i,\epsilon$ in those same directions, or conversely. For $a=0$ it moves one transverse step of length $\delta_i$ along a straight run, shortening one axial piece and lengthening the other by $\delta_i$. In both cases the two flanking pieces are strictly positive. After merging collinear edges the cyclic list of directions is unchanged. The total in each direction is exactly the same. In particular the divisor of [W, `eq:normalisation-structure`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3535) is common to **all** these alternatives, without a choice of logarithmic phase. The same holds for I's auxiliary divisors through a common native grid: the singleton and two-bin values at identity are translation invariant and depend only on the directions of the one or two unit intervals in the final grid. Thus equality of the directed counts suffices even before using signed permutation invariance.
