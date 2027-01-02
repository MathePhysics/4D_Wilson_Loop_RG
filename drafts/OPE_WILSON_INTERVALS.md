# A vacuum test for Wilson intervals in the OPE

We work in one periodic infinite-volume reflection representation. Put the reflection plane at $t=0$ and use the half $t>0$. Let $\mathcal H_{\rm poly}$ be the closed span of the vacuum and all separated polynomial lists in that half. Let $\Pi$ project onto this space. Let $\mathcal V$ be the closed span of single polynomial fields used in [the fixed-separation expansion](OPE_FIXED_SEPARATION.md#2-what-follows-just-from-orthogonality), with projection $P$. The identity is included. In general we know only $\mathcal V\subseteq\mathcal H_{\rm poly}$.

Fix a native Wilson list $L$ strictly inside $0<t<s$ with the hypotheses and numerical divisions of [the reflection construction](OPE_FIXED_SEPARATION.md#1-the-space-in-which-the-coefficients-are-measured). It can consist of several disjoint contours. We use the common limit of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141) and [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2523) including the detecting contours, with mixed reflected lists in the same class. Use compatible native cuts and translations first. For a spatial cut it suffices to have one native plane beyond the spatial extent of $L$. All the contours used on that cut are copies under coordinate reflections. Carry the numerical factors with them, conjugating under reflection.

## 1. Statement

**Proposition.** For the interval operator $A_s(L)$ the following conditions are equivalent.
$$
 [L]\in\mathcal H_{\rm poly}
 \quad\Longleftrightarrow\quad
 (1-\Pi)A_s(L)\Pi=0\;.
 \tag{1}
$$
Thus if the [four-point identity for polynomials](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) holds, then
$$
 \boxed{\quad
 \Delta_*(L)=0
 \quad\Longleftrightarrow\quad
 (1-P)A_s(L)P=0\; .\quad}
 \tag{2}
$$
In particular one need only test the Wilson list itself. There is no further condition on its products with later point fields. The proof of (1) is independent of that four-point identity and of the proposed estimates for shrinking clusters.

The implication from right to left in (1) follows on applying the operator to the vacuum. In the other direction two different reflections are useful. The time reflection gives the Hilbert space in (1). A spatial reflection gives analyticity while the points pass the time interval occupied by the loops.

## 2. Moving the points past a Wilson list

Fix the native spatial plane $x_1=c$ so that $L$ lies strictly in $x_1<c$. Write $\Theta_t$ and $\Theta_1$ for the two antilinear reflections. For a finite list of polynomial labels let $Y(\mathbf z)$ denote the insertion at the ordered tuple of distinct points $\mathbf z=(z_1,\ldots,z_m)$ in the open region
$$
 U=\{z\, |\, t(z)>0,\ x_1(z)>c\}\; .
$$
The vector $v(\mathbf z)=[L\,Y(\mathbf z)]$ is jointly real analytic on this configuration space, even when the point times lie inside the time range of $L$.

**Proof.** Form the scalar kernel in the original time reflection space. If $[\cdot]_1$ denotes the spatial reflection space on $x_1>c$, then
$$
 \begin{aligned}
 \langle v(\mathbf z),v(\mathbf z')\rangle
   &= S_*\big((\Theta_t L)L\,(\Theta_t Y(\mathbf z))Y(\mathbf z')\big)\\
   &=\left\langle
       [\Theta_1((\Theta_t L)L)]_1,\,
       [(\Theta_t Y(\mathbf z))Y(\mathbf z')]_1
     \right\rangle_1\; .
 \end{aligned}
 \tag{3}
$$
Indeed the time reflection preserves the two spatial halves. The list in the first spatial vector is fixed. Its norm involves only separated Wilson copies. Reflection positivity at the second cut follows by the coordinate permutation in the lattice reflection argument and passage to the common limit. The equality includes the tensor action on reflected stencils. A plane on the native mesh suffices, and point locations are reached by continuity.

The second spatial vector is a **pure polynomial** list. Its two groups cannot collide, because their time coordinates have opposite signs. In the spatial Gram kernel its reflected copy is separated by the spatial plane. Hence [P, Section 14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2059) and the [Hilbert-space Taylor argument](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) give joint analyticity in $(\mathbf z,\mathbf z')$. Pairing with the fixed first vector preserves this property. Applying the Hilbert-space argument to the resulting time kernel proves the assertion. $\square$

It is important in (3) to move the two groups **independently** before taking any derivatives. A bound for the simultaneous translation of a list and its mirror would only give information on the diagonal of the kernel. We use neither analytic changes of a contour nor analyticity of the mixed functions in the interior of a surrounding contour.

## 3. From the vacuum to arbitrary polynomial vectors

Suppose $[L]\in\mathcal H_{\rm poly}$. Positive time translation $T(b)=e^{-bH}$ preserves $\mathcal H_{\rm poly}$ and is self-adjoint on the ambient space, so it commutes with $\Pi$. It is injective by the spectral theorem. For $0<b<\min t(L)$ the earlier translate satisfies
$$
 T(b)[\tau_{-b}L]=[L]\;,\qquad
 T(b)(1-\Pi)[\tau_{-b}L]=0\; .
$$
Consequently $[\tau_{-b}L]\in\mathcal H_{\rm poly}$. Here $b$ can be fixed on the native mesh. The argument uses no bounded inverse for the heat operator.

First take the times in $Y(\mathbf z)$ strictly ordered between zero and $b$. Take successive single-field intervals covering this range, with strictly positive margins and gaps. The corresponding operators preserve $\mathcal H_{\rm poly}$ by composition on polynomial lists and boundedness, using [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417). Their product, with empty padding to width $b$, takes $[\tau_{-b}L]$ to $[Y(\mathbf z)L]$. This gluing identity follows by replacing each point by the separated detecting loops in its interval, using operator norm convergence and convergence of the mixed reflected moments at fixed separation. One can first take native positions and cuts, then use continuity. It follows that
$$
 (1-\Pi)v(\mathbf z)=0
$$
on a nonempty open set of configurations in $U$. The ordered configuration space in $U$ is connected. In four dimensions one can move each point along paths avoiding the other finitely many points. By Section 2 and analytic uniqueness the same identity holds on the whole space.

Take now all the times larger than $s$. By the interval rule we have proved
$$
 (1-\Pi)A_s(L)[Y(\mathbf w)]=0
 \tag{4}
$$
for arbitrary distinct positive-time points $\mathbf w$ with $x_1(w_i)>c$. Here $\mathbf z$ is the translate of $\mathbf w$ by $s$ in time. These polynomial vectors, with all finite lists of labels, span a dense subspace of $\mathcal H_{\rm poly}$. Indeed an orthogonal vector gives a real analytic scalar function of the positions of each pure polynomial list which vanishes on that open set. Continue it on the connected configuration space of the whole positive half, as in [the open-set argument](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#4-an-arbitrarily-small-open-set-of-point-tests-suffices). Boundedness of $A_s(L)$ proves (1). The empty list is immediate. Finally the four-point identity gives $\Pi=P$, so (2) follows. $\square$

## 4. What the OPE coefficients determine

The same proof applies to a finite linear combination of lists in one interval. Choose one spatial cut beyond them all and a common lower time buffer. In fact for either $R=\Pi$ or $R=1-\Pi$ one has
$$
 R[L]=0\quad\Longleftrightarrow\quad R A_s(L)\Pi=0\; .
 \tag{5}
$$
For the additional case $R=\Pi$, use that the adjoint of a polynomial interval is again a polynomial interval, by reflection of the limiting operators. Thus the earlier polynomial intervals also preserve $\ker\Pi$. Apply the proof of (4) with $R$.

Several consequences follow.

* Equality of two projected vacuum vectors $\Pi[L]$ and $\Pi[L']$ at the same interval width implies equality of the compressions $\Pi A_s(L)\Pi$ and $\Pi A_s(L')\Pi$. Under the four-point identity, equality of **all** the single-field coefficients in the OPE suffices for this. This is uniqueness on this class of intervals. Continuity of the inverse operation in the vacuum norm would be an additional assertion.
* If $\Delta_*(L)=0$, then $[L]\in\mathcal V\subseteq\mathcal H_{\rm poly}$. Already (1) gives preservation of $\mathcal H_{\rm poly}$. When the four-point identity holds, every ordered composition of such Wilson intervals, polynomial intervals and empty intervals gives a vector in $\mathcal V$. Against **any** admissible opposite list the absolutely convergent series then gives the full correlation. This follows from [the projection formula](OPE_FIXED_SEPARATION.md#2-what-follows-just-from-orthogonality). A geometric rate for this larger class has not been proved.
* For an adjoint-closed family, applying (1) also to the reflected intervals gives reduction of the polynomial space. Its orthogonal projection then commutes with the von Neumann algebra generated by those intervals.

One test per list still involves an infinite sum. Nothing here proves that the test is passed by a given nontrivial Wilson loop insertion. With tests on individual contours the composition assertion requires an ordering by time intervals. If several contours are interlaced they can be entered as one $L$, in which case the vacuum test is for that joint list. No slicing of a linked configuration or conclusion about double-cone algebras is implicit.
