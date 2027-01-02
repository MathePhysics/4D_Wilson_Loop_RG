# Joining Wilson Loops by Conditional Integration on the Original Lattice

This calculation follows the [electric Casimir argument in the literature notes](POLYNOMIAL_WILSON_LITERATURE.md#3-a-concrete-lattice-calculation-for-sun). The objective is a statement for the original Wilson measure, with no identification of the logarithm of the transfer with the Kogut–Susskind Hamiltonian. It works for every fixed irreducible unitary representation of the connected gauge group, in particular the fundamental representation of $SU(N)$.

**Result.** A fixed divided spatial rectangle can be replaced, in the reflected cell estimate used to construct interval operators, by a single numerical multiple of a product of bare characters on tiles of vanishing physical diameter. Adjacent tiles share an oscillating arc, traversed in opposite directions. The error tends to zero even after paying the perimeter divisor of the outer rectangle and taking the number of tiles to infinity. This is a simultaneous cutoff limit. It does not yet put the individual tiles in the continuum polynomial algebra or give convergence of their separate products as continuum operators.

## 1. Uniform loss on a nonsinglet link

Write $\beta=g_0^{-2}$, with the [tuning of W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L88), so $\beta\asymp 1+K$ at large cutoff. On fixing all the other links, the conditional probability on a single link $U$ is
$$
 \mathrm d\mu(U)=Z^{-1}\exp(-\beta V(U))\,\mathrm dU.
$$
Here $V$ is the sum of the incident plaquette terms involving this link. It is smooth with a uniform bound on its second derivatives, since there are only six plaquettes, all the other links are unitary, and all integrations use the same compact group. Use a bi-invariant metric, an orthonormal frame $D_a$ of invariant derivatives, and $\Delta=\sum_a D_a^2$. Haar integration by parts gives
$$
 \beta\int|\nabla V|^2\,\mathrm d\mu=\int\Delta V\,\mathrm d\mu\le C .
\tag{1}
$$

Let $\rho$ be a nontrivial irreducible representation, $v$ a unit vector, $F(U)=\rho(U)v$ and $m=\int F\,\mathrm d\mu$. With $c_\rho>0$ its Casimir we have $-\Delta F=c_\rho F$ and $\sum_a\|D_aF\|^2=c_\rho$ pointwise. The positivity uses connectedness. Integrate the derivatives against $F-m$ and take real parts. This gives
$$
\begin{aligned}
 c_\rho
 &=\operatorname{Re}\int\left\langle F-m,\,
       c_\rho F+\beta\sum_a(D_a V)D_aF\right\rangle\,\mathrm d\mu\\
 &\leq (1-\|m\|^2)^{1/2}
       \big(c_\rho+\sqrt{C\beta c_\rho}\big).
\end{aligned}
$$
Consequently for a constant $c>0$ depending on the representation and action,
$$
 \left\|\int \rho(U)\,\mathrm d\mu(U)\right\|
 \le \exp\left(-\frac{c}{1+\beta}\right).
\tag{2}
$$
The bound is uniform in the fixed other links. It holds also on the reverse orientation by adjunction. For a finite representation with no invariant summand use the minimum of the positive constants for its finitely many irreducible summands.

In fact for a simple Lie algebra and fixed metric there is a positive lower bound on $c_\rho$ over all nontrivial irreducibles, by the first positive eigenvalue of the Laplacian on the compact connected group. The displayed estimate then gives a common constant in (2). We only need a fixed finite representation.

## 2. A single shared path

Let $\pi$ be irreducible of dimension $d$, with $\chi=\operatorname{Tr}\pi/d$. Consider two oriented loops
$$
 C_1=A S,\qquad C_2=S^{-1}B,\qquad C=A B ,
$$
where $S$ is an edge-simple path of $n$ links used nowhere else in these words. The other paths may touch each other elsewhere. Write $U_S$ for the product on $S$. The two occurrences carry the unitary representation $\pi\otimes\bar\pi$ of $U_S$ acting on matrices by conjugation. Its invariant subspace is exactly the scalar matrices. Denote the orthogonal projection onto it by $\Pi$. It commutes with every transport. The invariant contribution to the product of the two normalised traces is
$$
 \int_G\chi(AU)\chi(U^{-1}B)\,\mathrm dU=d^{-2}\chi(AB)
\tag{3}
$$
by Schur orthogonality. In this formula the path names inside characters stand for holonomies. The Haar integral computes the projection only. The actual conditional law is the Wilson law.

From the $n$ links choose a subset of size at least $c_0 n$ no two of whose links occur in a common plaquette. Indeed the conflict graph has degree at most $18$. Condition on every link outside the selected subset. The selected links are then independent, with the single-link laws of Section 1. The expectation of the ordered product on the orthogonal complement of $\Pi$ is a product of contractions from (2) and fixed unitaries. On $\Pi$ it is the identity. Contracting the two outer matrices costs at most a fixed constant. For every bounded multiplier $Y$ measurable with respect to the links outside the selected subset this proves
$$
 \left|\mathbb E_K\,Y\big(d^2\chi(C_1)\chi(C_2)-\chi(C)\big)\right|
 \le C_d \exp\left(-\frac{c n}{1+\beta}\right)\mathbb E_K|Y| .
\tag{4}
$$
No regularity or gauge invariance of $Y$ was used. Equivalently (4) bounds the essential supremum of the conditional expectation of the difference given the exterior of the selected links. For a one-dimensional character the difference is zero identically. The use of the pair representation is what leaves the singlet contribution unattenuated.

## 3. Simultaneous joining on a tiled disc

For the moment fix a rectangular array of $m$ faces in one coordinate plane. Each boundary is an edge-simple word and all are oriented consistently. The outer boundary is $C$. Internal edges have been replaced by simple paths, each with at least $n$ links, whose interiors are pairwise disjoint and avoid the outer boundary. The incidence of cells is unchanged. Put
$$
 P_K=d^{2(m-1)}\prod_{i=1}^m\chi(C_i).
$$

Merge the cells row by row, traversing every row from the same side. The filled portion at each stage is a disc. The next tile meets its boundary in one whole side or two consecutive sides. In the latter case use their concatenation as $S$. No unmerged face reads a link of $S$. Cancelling the reversed path leaves the boundary of the enlarged disc. The remaining numerical power of $d$ falls by two at each merge. Thus (4), the triangle inequality and $|\chi|\leq1$ give, for any $Y$ supported off all internal seams,
$$
 \left|\mathbb E_K\,Y(P_K-\chi(C))\right|
 \leq C_d m d^{2(m-1)}
       \exp\left(-\frac{c n}{1+\beta}\right)\mathbb E_K |Y| .
\tag{5}
$$
Here and below we take $\chi(C)$ to be the bare normalised character. We have subtracted one product from another inside the expectation. No bound of this size holds pointwise for the difference.

## 4. Paying for the outer divisor

Measure lengths in units of $u$. Take the outer rectangle to be a fixed native spatial square of side $a=L^{-q_0}$, or any fixed admissible coordinate rectangle with commensurable sides. Its level and representation are fixed. Write $h=L^{-K}$ and $\kappa_K$ for its W divisor. We only need
$$
 \log^+|\kappa_K|^{-1}\le C_C/h .
\tag{6}
$$
Indeed the step factors have bounded cost per traversal and corner, as in [I, lines 550–555](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L550) and [W, structure of normalisation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3533). The traversal counts sum geometrically from $O(1/h)$ and the fixed corner count costs at most $O(K)$. Alternatively take the fixed fine working stop in [P, Section 19.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2544). Each individual factor and its reciprocal are uniformly bounded there, the counts sum to $O(1/h)$, and the conversion to the prescribed divisor has a finite nonzero limit.

Choose $0<\nu<1/2$ and a tiling mesh $b=L^{-\lfloor\nu K\rfloor}\asymp h^\nu$. For all late cutoffs it divides both sides. There are $m=O_C(b^{-2})$ tiles. Replace each internal side, except near its ends, by an oscillating path in a narrow rectangle about its middle. In fine units let $s=b/h$. Keep the first and last quarters straight, up to integer rounding. On the middle half, alternate between height zero and height $\lfloor s/20\rfloor$ on successive columns, advancing by one fine edge at the end of each vertical run. Use an even number of runs and complete along the original line. Path interiors never self-intersect. The alteration boxes of perpendicular sides are disjoint by the quarter-side clearance, and those of parallel sides are disjoint by the height bound. The same construction with exchanged axes works for vertical sides. Consequently
$$
 \operatorname{diam}C_i\leq C b,\qquad
 n\geq c_1(b/h)^2 .
\tag{7}
$$
The internal paths can be extremely long in physical units. We do **not** require the individual tile words to obey W's fixed shape bounds. Only the outer contour uses a renormalisation theorem.

Let $Q_{K,D}$ be the sixteenth root of the fully reflected expectation on a fixed cube of side $2D$, as in [the local approximation lemma of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532). Place the square strictly inside one cell with a fixed margin, choosing $D$ a sufficiently large compatible length. Apply (5) to the difference in the original cell, with the fifteen other reflected differences as $Y$. These other words do not use any selected link. Bound each by $(1+d^{2(m-1)})/|\kappa_K|$ in absolute value. We get
$$
 Q_{K,D}\left(\frac{P_K-\chi(C)}{\kappa_K}\right)
 \leq \exp\left(C_1 h^{-1}+C_2 h^{-2\nu}
                  -\frac{c_2 h^{-2+2\nu}}{1+K}\right)
 \longrightarrow 0.
\tag{8}
$$
The fixed sixteenth root is absorbed into the constants. Both $2-2\nu>1$ and $2-2\nu>2\nu$ are needed here. This gives the result for a growing number of faces without relying on asymptotics for a fixed number of joins. The same bound with different constants holds for any fixed number of disjoint reflected copies, or when (5) is tested against a fixed list of divided spectator loops outside the tiling, by (6).

The usual pressure comparison and reflected cell inequality of [I, lines 740–745](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740) allow the same conclusion in the larger periodic cubes in the ordered limits. The inequality is applied to a cell function of the original links. Neither a separate continuum limit of the tile loops nor an expansion into admissible shorter Wilson lists is used. The bound also works directly in a fixed smaller cell containing the square, since the constant in (6) is fixed and shortening costs a fixed pressure factor.

## 5. The precise meaning for a double cone

Suppose a spatial square is assigned to a double cone with some room to spare in the sense of [I, equation (9.7)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1320). The flat filling can be kept in the same spatial ball. The calculation of (8) stays inside this filling. Its individual supports can be made arbitrarily small. There is no construction of this kind using only a thin ring when the filling is unavailable.

For fixed positive Euclidean buffers (8) allows replacement of the **whole** lattice insertion of the square in reflected matrix elements. For example against any fixed exterior list with support off the filling, (5)–(7) give the replacement directly. For an interval bracketed by test lists separated in time one can also use the transfer inequality for the central interval from [I, lines 1152–1167](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1152). Bound its normalised Schatten factor by a reflected cell root and shorten to a fixed cube. The two end factors stay bounded at fixed margins. Thus the tile product, with the single outer division, represents the same limiting buffered matrix elements.

Each tile can itself be written as a gauge-invariant polynomial of **group-valued plaquettes** transported to one base site in the tile. For a planar disc this follows by taking a tree on its vertices and using the remaining edge cycles, or by peeling the fine plaquettes and retaining the connectors. More explicitly, in a tree gauge on the disc the edges outside the tree correspond to the edges of a dual spanning tree including the exterior face. Peeling its leaves away from the exterior expresses each remaining edge by a face matrix and earlier edges. Undoing the gauge transports each face to the base site. Matrix inverses on $SU(N)$ are polynomial in the conjugate entries. For a general unitary realisation use the adjoint matrix on inverse edges. The transports of a matrix field can even be expanded in ordered lattice differences by writing a single covariant shift as $1+h D_\mu^+$ and using the corresponding backward shift. This is an exact finite expression, with orders and supports in lattice units that grow with $K$.

There are two distinct gaps to the continuum polynomial algebra.

1. These plaquette matrices, with arbitrarily many transports and powers depending on the cutoff, are not the fixed renormalised curvature jets of P. Equation (8) controls the combined observable only.
2. The individual factors share long arcs. Even if each were approximable separately at positive time margins, the reflected cell estimate does not commute with taking products of such overlapping approximations. One would need a replacement bound with the other incident tiles kept in the same expectation. The estimate in (4) was applied only to an **entire pair** of joined factors, with the remaining multiplier measurable on the other links.

Accordingly (8) is a result about ultraviolet joining on the actual Wilson measure. It gives neither $\mathcal W(O)\subseteq\mathcal P(O)$ nor a counterexample. See the [local criterion for the reverse inclusion](POLYNOMIAL_DOUBLE_CONE_CRITERION.md) and the [proposed proof of forward inclusion](POLYNOMIAL_DOUBLE_CONE_AFFILIATION.md).
