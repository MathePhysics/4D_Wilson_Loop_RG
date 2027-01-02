# Convergence at fixed separation in the reflection space

We use the coefficients of [the OPE note, (5)–(6)](OPE_YM4.md#3-one-coefficient-system-for-every-truncation). There is a distinction between convergence of the series and equality of its sum to the prescribed correlation. For a fixed configuration we can prove both assertions when one side of a reflection contains a single polynomial field. This includes products of several Wilson loops on the other side. For general lists the series still converges, and we can express the possible error as the inner product of two orthogonal remainders.

The fixed-separation argument in Sections 1–4 uses reflection positivity, nondegeneracy, physical differentiation and independent-translation analyticity in [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex). It does not require the proposed mixed period estimate or any bound uniform in the truncation on RG norms. The additional flatness assertion in Section 5 uses that estimate.

## 1. The space in which the coefficients are measured

First work on the reference torus $T_0=2u$. Let $e$ be the chosen time coordinate and write $z=t e+\mathbf z$. Put
$$
 B=\{-u/2<t<u/2\},\qquad
 \vartheta(t,\mathbf z)=(u-t,\mathbf z)\pmod{2u}.
$$
The centre is zero. The reflected half is $\vartheta B$. We denote geometric reflection, its action on tensor labels, and conjugation of coefficients and characters together by $\Theta$. A list in either open half has positive margins. Its point positions are distinct, its native contours are admissible, simple and vertex-disjoint, and none of its points lies on a contour. We require the reflected mixed list to be in the classes of [P, Theorem 19.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2523) and [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L100) with the same numerical divisions as in the original measurement. In particular one can use the reference-divided small native loops of the OPE notes. Conjugate the actual numerical factors on reflection. We work in a joint construction for the finite representation list in use.

Write $S_*$ for the reference Schwinger functional. For lists supported in $B$ set
$$
 \langle [A],[B_1]\rangle_* = S_*((\Theta A)B_1).
 \tag{1}
$$
Products in a list are linearised over alternatives. Distinct alternatives on the same side need not be disjoint from one another, since they never enter the same expectation. We take the quotient by the zero norm and the Hilbert completion, denoted by $\mathcal H_*$. The inner product is linear in its second argument.

**The cut at half a lattice spacing.** Since $L$ is odd the plane $t=u/2$ runs between two time slices on each lattice. The reflection takes vertices to vertices, but a site-reflection assertion alone would not justify (1). Here is a direct check. Put $n=u/a=L^K$ for the lattice mesh $a$. There are $n$ consecutive time slices in $B$. Place each list strictly inside the slab of the first through last of them, for all sufficiently late $K$. With half the spatial action at each end let $G_K(A)$ be the transfer kernel through the $n-1$ occupied steps, with the insertion. Denote by $T$ the positive one-step Wilson transfer operator of [I, line 3569](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3569). There are two unused one-step gaps at the mirrors. Reflection reverses the occupied kernel and takes its adjoint. Integration over shared faces gives exactly
$$
 \frac{\operatorname{Tr}(G_K(A)^* T G_K(B_1) T)}{\operatorname{Tr}T^{2n}}
 =\frac{\langle T^{1/2}G_K(A)T^{1/2},
                  T^{1/2}G_K(B_1)T^{1/2}\rangle_{\rm HS}}
             {\operatorname{Tr}T^{2n}} .
 \tag{2}
$$
The kernels at fixed cutoff are Hilbert–Schmidt by boundedness on the compact link space with the finite numerical coefficients. The formula with empty lists gives one. Both the time links across the cuts and the retained gauge integrations belong to the two factors $T$. Consequently (1) is positive for every finite linear combination after passage to the limit. For native contours the placement of the reflected copy uses the same native grid. For ordinary fields use the literal reflected stencil. We do not multiply two coincident point fields on the same side.

The following also works in a chosen common infinite-volume limit. Use the half-space $t<u/2$ and the reflection $t\mapsto u-t$. Any fixed compact set of input lists fits on the same side of this and the distant mirror on sufficiently large tori. Use (2) with the number of slices in a half period of that torus and take the corresponding limits. In that case $S_*$ in (1) and **all the coefficient measurements below** mean this chosen limit. The basis must be orthonormalised anew. An orthonormal basis for the reference torus need not be orthonormal in that limit.

## 2. What follows just from orthogonality

For a label $A$ write $\psi_A(z)=[F_A(z)]$. Let
$$
 \mathcal V_D=\operatorname{span}\{\psi_A(0): A\in\mathscr P_D\},\qquad
 \mathcal V=\overline{\bigcup_D \mathcal V_D},\qquad
 P_D=\operatorname{proj}_{\mathcal V_D},\quad P=\operatorname{proj}_{\mathcal V}.
$$
Use the simultaneous filtered basis from P, including the identity. By [P, Proposition 13.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1788) and the midpoint argument in [the main note](OPE_YM4.md#3-one-coefficient-system-for-every-truncation), the form at separation $u$ is nondegenerate at each finite weight. The same midpoint argument in infinite volume uses the interval $(0,\infty)$. The proof of the projection identities would also work with null directions omitted.

Orthogonalise by increasing weight and put $v_i=\psi_{\Phi_i}(0)$ with $d_i$ the weight of the label. For a fixed list $X$ in $B$,
$$
 C_X^i=S_*((\Theta\Phi_i)(ue)X)=\langle v_i,[X]\rangle_*,
 \qquad P_D[X]=\sum_{d_i\leq D} C_X^i v_i .
 \tag{3}
$$
Here $(\Theta\Phi_i)(ue)$ means the reflection of the field at zero. On $T_0$ these are exactly the coefficients of (6) in the main note, in the same basis. No scale-dependent approximation occurs in (3).

For any list $Y$ in the opposite open half set $w=[\Theta Y]$. Then
$$
 \begin{aligned}
 \sum_i |C_X^i S_*(\Phi_i(0)Y)|
   &\le \|[X]\|_*\,\|w\|_*,\\
 S_*(XY)-\sum_i C_X^i S_*(\Phi_i(0)Y)
   &=\langle(1-P)w,(1-P)[X]\rangle_* .
 \end{aligned}
 \tag{4}
$$
Indeed $S_*(\Phi_i(0)Y)=\langle w,v_i\rangle_*$. Apply Bessel and Cauchy–Schwarz to the two coefficient sequences. The partial sums equal $\langle w,P_D[X]\rangle_*$ and $P_D$ tends strongly to $P$. Moreover,
$$
 \sum_{d_i>D} |C_X^i S_*(\Phi_i(0)Y)|
 \le \|(P-P_D)w\|_*\,\|(P-P_D)[X]\|_* .
 \tag{5}
$$
Thus the level-ordered series converges absolutely at fixed separation for **every** such pair of lists. Identifying its sum with the physical correlation requires control of the right side of (4).

## 3. Translates of a single field and a geometric tail

**Lemma.** For a fixed ordinary label $A$ of weight at most $d$ and every compact set $K\Subset B$ there are finite constants $C,c>0$ such that
$$
 \sup_{z\in K}\|(1-P_D)\psi_A(z)\|_*\leq C e^{-c(D-d)}
                  \qquad (D\ge d).
 \tag{6}
$$
In particular the span of the translated single fields has closure exactly $\mathcal V$. The constants may depend on $A$, the compact set, the reference geometry and the chosen limiting functions. The exponent is unrelated to the stable exponent of the marked RG.

**Proof.** Consider the kernel in real variables
$$
 k_A(z,z')=\langle\psi_A(z),\psi_A(z')\rangle_* .
$$
Both fields are ordinary points, one reflected. They stay separated on compact subsets of $B\times B$. By [P, Section 14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2059) this kernel is jointly real analytic there. The following argument needs this input only for a fixed pair of labels.

First the vector map has all derivatives. For a multi-index $\alpha$ take real finite differences, dividing by their step powers. The inner products of any two such quotients converge jointly as the steps tend to zero by applying the differences to the two independent kernel variables. Hence the quotients are Cauchy in Hilbert norm. The same computation gives continuity in the base point and the derivative identities by successive differences, with
$$
 \|\partial^\alpha\psi_A(z)\|_*^2
     =(\partial_1^\alpha\partial_2^\alpha k_A)(z,z).
$$
By [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) these vectors equal $\psi_{(D^{\rm phys})^\alpha A}(z)$. For this identification test against all $\psi_B(z')$. Differentiating the second argument of their separated correlation gives the required equality, and both vectors are in the closed span of translated single fields by construction. This avoids assuming differentiability of mixed contour correlations. Each physical derivative raises the filtration by at most one, so
$$
 \partial^\alpha\psi_A(0)\in\mathcal V_{d+|\alpha|}.
 \tag{7}
$$

On a compact patch the analytic scalar kernel has a bounded holomorphic continuation in two independent complex polydiscs about $(z,z)$, of common radius $r>0$ after a finite covering. Cauchy's bound and the squared norm formula give
$$
 \|\partial^\alpha\psi_A(z)\|_*\leq C\,\alpha!\,r^{-|\alpha|}.
$$
The Hilbert Taylor series converges on smaller polydiscs and agrees with the real vector map there by Taylor's formula on real segments and the derivative bound along the segment. For instance along a real displacement $v$ the order-$k$ coefficient norm is at most $C\sum_{|\alpha|=k}|v^\alpha|r^{-k}$, summable at $\|v\|_\infty<r$. The local extensions agree on overlaps along the real patch by uniqueness. Their norm bounds on a smaller common radius are uniform. The estimate uses no uniform bound on P's differentiation matrices as $|\alpha|$ grows.

For an explicit continuation of the error bound choose lifts of $z\in K$ to bounded spatial coordinates, and use the real segments $s z$ for $0\le s\le1$ from zero. On the torus use representatives with time in $(-u/2,u/2)$ and bounded spatial lifts. These segments lie in a common compact subset of the open half, after projection to the torus if necessary. The functions
$$
 f_{D,z}(s)=(1-P_D)\psi_A(s z)
$$
are holomorphic with norm at most a common $M$ on discs of radius $4h$ about every point of $[0,1]$ for some $0<h<1/4$, independent of $z,D$. At zero they vanish through degree $D-d$ by (7). The maximum principle on scalar pairings with unit vectors gives a bound $M\,4^{-(D-d+1)}$ on the disc of radius $h$.

If the bound on the $h$ disc at one centre is $M q$, $0\le q\le1$, the three-circles inequality at radii $h,2h,4h$ gives $M q^{1/2}$ on the $2h$ disc, by scalarisation. This contains the $h$ disc at the next centre at distance at most $h$. With $J=\lceil1/h\rceil$ steps the bound at $s=1$ is at most $M\,4^{-(D-d+1)2^{-J}}$. This proves (6). The inclusion in $\mathcal V$ follows by taking the limit, and the reverse inclusion of closed spans uses the fields at zero. $\square$

## 4. A fixed-separation OPE theorem

Let $X$ be any fixed list in $B$ as in Section 1, including an arbitrary permitted finite pattern of Wilson loops and points. Let $F_A(y)$ be one ordinary field in $\vartheta B$. For the coefficients and reflection basis in (3),
$$
 \boxed{\displaystyle
 S_*(X F_A(y))
    =\sum_i C_X^i S_*(\Phi_i(0)F_A(y)).}
 \tag{8}
$$
The sum is absolutely convergent. Uniformly over compact subsets of the opposite half the **absolute** tail through weights above $D\ge d$ satisfies
$$
 \sum_{d_i>D}|C_X^i S_*(\Phi_i(0)F_A(y))|
     \le C_{A,K}\,\|[X]\|_*\,e^{-c_{A,K}(D-d)} .
 \tag{9}
$$
Indeed $[\Theta F_A(y)]$ is the translate of a fixed reflected label of weight at most $d$ inside $B$. By (6) it lies in $\mathcal V$, so the residual in (4) vanishes. Use (5) for the tail. The constants depend on the exterior label and the compact set, while the entire dependence on the inner list is through its norm. Here $K$ denotes the compact set of reflected spectator positions, independently of the earlier lattice cutoff notation. One can interchange the roles of the two halves, and by linearity use a finite collection of single-field **alternatives**. A product of several separated fields on that side is a different vector.

In particular, for three separated polynomial fields with the first two on one side and the last on the other,
$$
 S_*(F_A(x_1)F_B(x_2)F_C(y))
  =\sum_i S_*((\Theta\Phi_i)(ue)F_A(x_1)F_B(x_2))
          S_*(\Phi_i(0)F_C(y)).
$$
The same formula holds with the product in the first factor replaced by a Wilson loop or any of the mixed input lists. The result goes beyond the tautological cancellation when the last point is exactly the dual measurement point. At $y=ue$ the tail is zero once $D\ge d$. At a general $y$ the sum uses translations to all grades. For $y$ sufficiently close to $ue$, the proof of (6) even gives a bound $C\|[X]\|_*(|y-ue|/r)^{D-d+1}$ after choosing a smaller fixed radius $r$ and compatible coordinate norm.

For a fixed ordinary field at a variable point in the **inner** half, (6) and (4) give the expansion against an arbitrary allowed exterior list $Y$. Thus the infinite re-expansion of a single translated field at the origin holds in the reflection norm. The finite Taylor coefficients at zero are the physical differentiation matrices of [the factorisation note, (6)](OPE_FACTORISATION.md#7-translating-the-output-centre). This result also proves analyticity in a moving single test point against an arbitrary fixed mixed list on the opposite side of the cut.

### Dependence on the choice of mirror

One may replace $u$ in the **displacement of the witness** by another fixed $s>0$, with $0<s<2u$ on the torus. Use $s/2-u<t<s/2$ there or $t<s/2$ on the infinite cover and repeat the construction with the corresponding inner product. Take $s$ on the native translation grid when Wilson placements require it. With mirrors at vertices one uses the ordinary site-reflection proof, and with mirrors between slices one uses (2). In particular for a fixed ordinary exterior point displaced from the centre, choose a signed coordinate direction with displacement $0<t(y)\le u$ on the torus, and a fixed native $0<s<2t(y)$ in that direction. A sufficiently small inner list then fits the resulting half, with that point in the other one. This gives an exact expansion for those positions **in the corresponding basis**.

The orthogonal projection depends on the reflection inner product. Changing the mirror, torus or state in (8) means changing both the basis and the coefficient witnesses. One cannot take the fixed $T_0$ coefficients and claim a convergent expansion in a different state on the strength of (8). By contrast the fixed-order OPE to prescribed accuracy can use the same finite projection in different observation volumes as in [the main note](OPE_YM4.md#7-differentiation-and-changing-the-reference-measurements). If one elects to normalise by an infinite-volume pairing, apply that comparison at each fixed truncation, keeping the original loop divisions. No uniform comparison of the two bases in $D$ is asserted.

## 5. The remaining term for general products

Define, for any of the allowed lists in $B$,
$$
 \Delta_*(X)=S_*((\Theta X)X)-\sum_i |C_X^i|^2
            =\|(1-P)[X]\|_*^2\geq0.
 \tag{10}
$$
At fixed geometry one can measure this number as a decreasing limit of nonnegative Gram residuals. For the error in (4),
$$
 \left|S_*(XY)-\sum_i C_X^i S_*(\Phi_i(0)Y)\right|
    \leq \sqrt{\Delta_*(X)\Delta_*(\Theta Y)}.
$$
Equality with the full correlation against every opposite list for a given $X$ is equivalent to $\Delta_*(X)=0$, since one may take $Y=\Theta X$. For $Y=\Theta X$ every term of the series is nonnegative. In particular, a signed cancellation among an infinite sequence of high-weight terms cannot repair a positive deficit in (10).

This criterion works for an inner Wilson list and for an inner product of point fields alike. It uses the span of **one** field at any point, including all its finite weights. This is a smaller candidate span than the space generated by arbitrary separated products of point fields in the global criterion of [the infinite-volume notes](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#3-the-interval-algebras-and-a-criterion-for-equality). Cyclicity for the latter does not by itself imply (10) vanishes.

### A bound which uses the RG argument

For the original reference-torus basis take a one-scale input $X_\rho$ with weight sum $\sigma$, strictly inside $B$. At every fixed $D$ the [proposed cell estimate (4)](OPE_YM4.md#2-statement-and-meaning-of-the-error) gives
$$
 \|(1-P_D)[X_\rho]\|_*
       \le C_{D,\epsilon}\rho^{D+1-\sigma-\epsilon}.
 \tag{11}
$$
Indeed the square on the left is the reflected full moment of the difference of the two alternatives, the original list and the projected combination. Put them in separated cells of fixed width at the two mirror positions. Both reflected cell bounds have the same estimate because the response coefficients are carried along with the exact reflected difference. Apply the mixed chessboard inequality before taking the cutoff limit and the square root. In another common state first change the finite calibration by testing the original error against that state's finitely many new dual tests. The difference of coefficient vectors in a fixed physical basis costs the same order by the bounded finite inverse and fixed positive margins. Its reflected norm does also. This last passage uses only fixed $D$.

Consequently for each $p>0$,
$$
 \sqrt{\Delta_*(X_\rho)}=O_p(\rho^p).
 \tag{12}
$$
Indeed $1-P$ removes at least as much in norm as $1-P_D$, and we choose $D$ once with $D+1-\sigma-\epsilon>p$. The argument does **not** send $D$ to infinity with $\rho$ fixed. The tail of the convergent series and the physical error are different quantities. Formula (12) bounds the possible residual by every power as the pattern shrinks. A flat function can be nonzero at every positive radius.

For two clusters in opposite halves, the missing term is the pairing of their two residuals. Under (11) it decays faster than any assigned power of either shrinking scale with the other held fixed, and admits the product of the two estimates if both shrink with fixed reflection margins. In the case of a cluster against a single field (8) gives zero for the missing term independently of (11).

### A test on open sets for point products

Fix $m$. The function $\mathbf x\mapsto [\prod_{j=1}^m F_{A_j}(x_j)]$ on the ordered configuration space of distinct points of $B$ is locally Hilbert analytic by the same argument as in Section 3, now applied to the reflected $2m$-point kernel of P. No differentiated-label identification is needed for this assertion. The configuration space is connected since the open half has dimension four and the points can be moved one at a time along paths avoiding finitely many others. Thus vanishing of (10) for a given label list on any nonempty open set would give vanishing everywhere for that list, by applying $1-P$ and analytic uniqueness. The assertion concerns an open set of **distinct** configurations. Smallness to every order on approaching its boundary is insufficient. For Wilson paths no such shape-analyticity claim has been used.

The unresolved fixed-distance question is now precise. It suffices to prove saturation of (10) for the desired lists, or to exhibit a positive lower bound for the deficit. This issue survives even if all the fixed-order RG estimates hold.

## 6. Reduction of the polynomial problem to a four-point identity

For the same infinite-volume problem [the single-filter criterion](OPE_FILTERED_PRODUCTS.md#6-relation-to-the-original-completeness-problem) uses a fixed family of common-time composites. Their vectors at one point span the polynomial cyclic space as the length varies. They need not be members of the ordinary single-field family used to define $P$ here.

Work now in a **single periodic infinite-volume limit**, with the basis measured in that limit. Translate and orient the time coordinate so the open half is $t>0$. Take the orthonormalisation point at time $u/2$ and denote the new reflection by $\Theta$ as before. We assume the common Wilson reconstruction of [I, Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141) with the detecting contours of [P, Theorem 20.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2631) and the interval approximation in [P, lines 3417–3421](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417). These inputs are only needed for the following reduction. The finite-volume trace pairing in (2) by itself would not give the required interval action.

Let $\mathcal H_{\rm poly}$ be the closure of all separated positive-time polynomial lists on the reflection space. We include the vacuum. This space is the polynomial cyclic space for the global interval algebra in [the infinite-volume argument](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#3-the-interval-algebras-and-a-criterion-for-equality). In the following three assertions use the fixed basis of (3) with the translated origin.

1. For every pair of ordinary field labels $A,B$ and distinct $x,y$ in the open half, the four-point identity
$$
 S_*((\Theta X)X)=
       \sum_i |S_*((\Theta\Phi_i)\,X)|^2,
 \qquad X=F_A(x)F_B(y)
 \tag{13}
$$
   holds. The witness on the right is at the reflection of the orthonormalisation point.
2. $\mathcal V=\mathcal H_{\rm poly}$.
3. The series in (4) gives the exact correlation whenever the inner list is any finite polynomial product and the exterior list is any admissible opposite list.

**Proposition.** These three assertions are equivalent. In (13) it suffices to take a countable basis of labels and distinct pairs of positions in a nonempty open set for each pair of basis labels. One can use a countable dense set of positions in that open set.

**Proof.** Equations (4) and (10) give $2\Rightarrow3\Rightarrow1$ by taking the exterior reflected copy in the last implication. Assume 1. Equation (10) gives $[F_A(x)F_B(y)]\in\mathcal V$. The qualification about labels follows by linearity of the vectors, and the one about positions by continuity and then analytic uniqueness as at the end of Section 5.

The bound (6) says exactly that translated single fields belong to $\mathcal V$. Consider an interval operator $A_s(F)$ for a single field in the interior of $0<t<s$. Take native positions and positive time buffers first. It is bounded by the norm-limit construction of P, Section 25.3. For a translated single $G$ at positive time, interval composition gives
$$
 A_s(F)[G]=[F\,\tau_{se} G]\in\mathcal V.
$$
Indeed both sides are obtained by approximating the two points by their shrinking contours at their separate positions, taking a common positive margin to the cut, and passing to the limit using the operator norm on the first and the reflected norm on the second. The displayed lists are separated in time. The same identity holds with the vacuum in place of $[G]$. Thus $A_s(F)$ maps a dense subspace of $\mathcal V$ into $\mathcal V$ and, by boundedness for **that fixed field and width**, leaves $\mathcal V$ invariant. For the empty interval, $T(s)$ just translates each single forward and leaves the same space invariant.

Every strictly time-ordered finite list is obtained from the vacuum by composing these bounded operators with positive buffers between the insertions. One may first do this for dense native positions with native choices of the cuts, and use continuity in the reflected norm for the general case. Equal-time points at distinct positions are obtained by small independent time displacements. Both the reflected and the original lists then have a common positive separation at the limiting configuration, so their Gram differences tend to zero. Hence every polynomial list belongs to $\mathcal V$, proving 2. $\square$

Thus to disprove exact identification on the polynomial space it would already suffice, and also be necessary, to find one pair with a strictly positive residual in (13). Its four-point norm is known from the ordinary Schwinger functions and the sum involves products of three-point coefficients. Positivity gives the inequality in the direction $\geq$ without further work. No estimate in this note sets the difference to zero for a general pair.

The [time-axis proof](OPE_PAIR_CRITERION.md) sharpens the test to **one fixed pair of distinct positions** for all labels. It gives a sufficient bound on the growth of the finite Gram remainders and a lower bound on short intervals for any nonzero missing term. The [example with a flat deficit](OPE_FLAT_DEFICIT.md) realises the latter scale for a restricted family of Wick polynomials.

A separate [energy identity and two-margin test](OPE_RESIDUAL_ENERGY.md) gives sufficient criteria for the deficit to vanish with the relative positions of the input held fixed. It applies also to Wilson lists translated as a whole.

### Adding Wilson intervals

Under (13) there is an exact [vacuum test for a native Wilson interval](OPE_WILSON_INTERVALS.md#1-statement). For every such $L$ in $0<t<s$,
$$
 \Delta_*(L)=0\quad\Longleftrightarrow\quad (1-P)A_s(L)P=0\; .
$$
A spatial reflection gives analyticity as a list of polynomial points passes the time range of $L$ at a spatial distance. This supplies the implication from the vacuum to arbitrary polynomial vectors. Even without (13) one has the same equivalence with $P$ replaced by the projection onto $\mathcal H_{\rm poly}$ and the test on the left replaced by $[L]\in\mathcal H_{\rm poly}$.

Thus, assuming (13), if every Wilson interval in a chosen family passes the vacuum test, all lists obtained by ordered composition of these intervals and polynomial intervals have zero deficit. For individual contours this covers successively time-separated contours. An interlaced configuration may require a test on the joint list. No identification of the full Wilson sector or of double-cone algebras follows here.

### Detecting a finite combination

The [probe argument](OPE_FINITE_SEPARATION.md) would give injectivity of the single-field projection on the algebraic span of finite polynomial products at distinct positions. It uses the additional RG estimates of [the simultaneous construction](OPE_POLYNOMIAL_PROBES.md#1-statement-and-inputs). The [successive recovery criterion](OPE_FINITE_SEPARATION.md#6-successive-recoveries-can-be-small) quantifies what is left to prove on the closed span.

### Shrinking the reflection margin

For a joint scaling of the pattern and the reflection margin, the [ultraviolet calculation](OPE_UV_PROJECTION.md) gives a vanishing **relative** deficit for arbitrary finite products in the stated class. It uses a separate [joint moment argument](OPE_UV_MOMENTS.md). The finite-order projections are taken at a point moving towards the mirror. The full single-field space is unchanged by that move. This result leaves (13) at fixed geometry open.

### Uniformity for compact separated polynomial lists

Even before knowing (13), the absolute series in (4) has a uniformly small tail when both polynomial lists range over compact sets of separated configurations in their respective open halves. Their vector images are compact by the Gram argument. On compact subsets strong convergence $P_D\to P$ is uniform, by finite nets and the norm bound one. Apply (5). The same proof works for any fixed number of derivatives on the two polynomial lists by the Hilbert analyticity above. This proves convergence to the projected kernel and its derivatives. Equality to the physical kernel for arbitrary polynomial lists is still the content of (13).

### Keeping several output positions

For an input of $m$ polynomial fields, the [expansion at $m$ fixed distinct points](OPE_SEVERAL_POINTS.md#1-fixed-output-positions) is exact with a geometric tail, including against mixed opposite lists. After the full single-field projection, the corresponding two-position expansion [resolves the deficit of a pair](OPE_SEVERAL_POINTS.md#2-resolving-the-single-field-deficit). In infinite volume one can [let the output spacing decrease with the truncation](OPE_SEVERAL_POINTS.md#3-a-bound-uniform-as-the-output-positions-come-together). These statements permit separated products as outputs and do not assume (13).
