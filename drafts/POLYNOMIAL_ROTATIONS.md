# Euclidean Covariance of the Polynomial Functions in Infinite Volume

We use the [comparison of two orientations](POLYNOMIAL_ORIENTATIONS.md) and the two-reflection argument of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L751). We show that a single finite linear change of the polynomial labels, respecting the dimension filtration, gives their ordinary tensor action under all orthogonal transformations of the infinite-volume functions. This choice concerns the finite parts of the renormalisation. The fixed-torus theorem requires only the signed coordinate permutations.

## O1 Symmetries of the Free Pairing

Let $C(z)(v,w)$ be the two-point function at $0,z$ on the free normal products of the physical labels $\mathscr P_D$, including the constant. This is the pairing calculated in [U3](POLYNOMIAL_UV_RANK.md). Write $\rho$ for the classical orthogonal action. A real invertible $S$ satisfying
$$
S^t C(z)S=C(z)\qquad(z\ne0)
$$
and commuting with the label action of one coordinate flip $Z$ commutes with every $\rho(g)$, $g\in O(4)$.

**Proof.** Let $e$ be the unit normal of $Z$. The form $C(e)\rho(Z)$ is strictly positive by U3, including the constant as a separate one-dimensional summand. For $s>0$ let $D_s$ act on weight $l$ by $s^l$. Homogeneity gives $C(se)=D_s^{-1}C(e)D_s^{-1}$. Consequently $D_s^{-1} S D_s$ is bounded for every $s>0$ in the same positive metric. Sending $s$ to zero and infinity shows $S$ preserves weights. Write $P_\mu$ for ordinary differentiation of a free polynomial field, of weight one higher. For inputs of weight below $D$, differentiating the identity of two-point functions in the first position and using nondegeneracy in the second gives $S P_\mu=P_\mu S$. We give the remaining step because different invariant colour tensors can occur with the same number and type of space-time indices.

Use conformal changes of coordinates **only for this free pairing**. If $\phi$ is a composition of translations, orthogonal maps, dilations and the inversion $I(x)=x/|x|^2$, write $T_{\phi,x}$ for the induced action on the jet label at $x$. It substitutes the pullback two-form into each leg, differentiates at $x$, and takes the normal product at $\phi(x)$. The action of a dilation at weight $l$ is $s^l$. These maps act on the filtered free jet algebra because closed and co-closed two-forms in dimension four are preserved by conformal pullback. Explicitly exterior differentiation commutes with pullback, and the Hodge star on two-forms commutes up to the constant orientation sign, since the two length factors cancel the volume factor. The action is triangular in weight at any point of regularity, with diagonal given by the linear conformal derivative. It respects the group composition law by the chain rule.

The free covariance is covariant under these substitutions. For inversion, its derivative is $|x|^{-2}R_x$ with $R_x=1-2xx^t/|x|^2$. In the formula $D(x-y)=(\pi^2|x-y|^4)^{-1}\Lambda^2 R_{x-y}$ of [the local product calculation](POLYNOMIAL_LOCAL_PRODUCTS.md) use
$$
|I x-I y|=\frac{|x-y|}{|x|\,|y|}\;,\qquad
R_{I x-I y}=R_x R_{x-y}R_y\;.
$$
The second identity follows by multiplying the three rank-one reflection matrices. This verifies the covariance of the two-form kernel. Differentiation and contraction between distinct points prove it for all the free normal products, including when the coordinate change has nonlinear terms. No self contraction occurs in this verification.

Define the pairing $H(v,w)$ between the origin and infinity using the inverted chart at infinity for the second insertion. To define this without a singular evaluation, use $\phi(x)=2(x+e)/|x+e|^2-e$. It sends zero to $e$, infinity to $-e$, and $\phi I=Z\phi$. Transform the two local charts by $\phi$ and $\phi I$ respectively at their origins. This gives exactly a reflected two-point form for $T_{\phi,0}v,T_{\phi,0}w$, so $H$ is positive definite by U3 and invertibility of the change of jets. Conformal covariance just verified gives independence of the regularising chart by composing two such choices at the finite points. Dilations at zero and infinity have opposite weights, so distinct weights are orthogonal in $H$. Orthogonal maps commute with inversion and preserve $H$.

Put $U_b=T_{I\tau_b I,0}$, with $\tau_b$ translation by $b$. The transformation fixes zero with derivative one and lowers weight in every nonconstant term of its dependence on $b$. Its infinitesimal generators $K_\mu$ lower weight by one, as seen by conjugating by dilations. The maps form a representation of the additive group, with $U_b=\exp(\sum b_\mu K_\mu)$. Translating a displaced first point back to zero changes the chart at infinity by $I\tau_{-b} I$. Differentiating at zero gives
$$
H(P_\mu v,w)=-H(v,K_\mu w)\;.
$$
Only grades within $0,\ldots,D$ are used. Thus the weight-$l$ space is the orthogonal sum of the span of derivatives of weight $l-1$ and the joint kernel of the $K_\mu$ in weight $l$. Call the latter subspace $\mathcal A_l$.

Applying $I\tau_{-I z}I$ to the two finite points gives
$$
C(z)(v,w)=H(U_{-I z}v,T_{I,z}w)\;.
$$
Indeed in the inverted chart of the second point the map is $\tau_{-I z}I$. For $v$ of weight $l$, the left side vanishes against all lower weights for every $z$ exactly when $v\in\mathcal A_l$. One direction follows by orthogonality. Conversely $T_{I,z}$ maps the lower filtered space onto itself, so $U_{-I z}v$ has no lower part for any $z$, which implies $K_\mu v=0$. This characterisation proves that $S$ preserves $\mathcal A_l$. On this subspace
$$
C(z)(v,w)=|z|^{-2l}H(v,\rho(R_z)w)\;.
$$
Consequently $S$ commutes there with the ratios $C(e)^{-1}C(z)$ on unit vectors, hence with $\rho(R_e R_z)$ and their products. These generate all proper rotations since every orthogonal map is a product of reflections, as is seen by sending one basis vector to its image at a time. It commutes also with $\rho(Z)$ by hypothesis. On the derivative summand the assertion follows by induction in weight from commutation with every $P_\mu$ and the ordinary transformation of a derivative. This proves the lemma. $\square$

## O2 The Real-Linear Comparison on the Cubes

For a chosen coordinate plane put $d$ equal to its first coordinate flip, $Q$ as in A1 and $E=Q^{-1}dQ$. Let
$$
R_E=J_Q^{-1}\rho(d)J_Q\;,\qquad R_g=\rho(g)
$$
for signed permutations $g$. The operator $R_E$ is an involution, fixes one and preserves the finite filtration by A3. For an insertion list $X$ let $E X$ denote the positions carried by $E$ with their labels acted on by $R_E$. We claim that every common periodic limit of our functions has
$$
S(EX)=S(X)\;. \tag{O1}
$$

Here we verify the use of I's two-reflection lemma, rather than identifying an inclined finite torus with an ordinary cube. Start with real lists on the dense native positions with sufficiently many powers of five in the two transverse numerators, for instance $5^5 u\mathbb Z[1/L]^2$. Use a common sufficiently fine grid for each finite list. All positions of $X,EX,dX,dEX$ lie in the common point grids on the two sides of (A5), since the matrices $Q,E,A^{-1}$ have fixed denominators dividing the corresponding powers of five. A common translation and all the finite displacements in the argument can be chosen in a subgrid clearing any additional powers for that **finite** comparison. In particular the choice of the multiple in [I, line 813](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L813) permits this for $R^j$ in the convolution there. The periods and replications are those of [I, lines 770–774](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L770), increasing the fixed power of five if needed. They preserve the common grids at all sufficiently large sizes. The widths of the cells can be chosen with strictly positive margins for the stencils at late cutoffs. Every product we compare is of disjoint lists or a linear combination of such products.

In an alternating copy with coordinate signs $g$, take $J_g$ of I, `eq:turned-mirrors` to send a point labelled $v$ to the point at $Qg x$ with label $J_Q\rho(g)v$, acting by products and real linearity. The maps commute with a perpendicular reflection $\zeta$ by A3. When the two plane signs agree, $g$ commutes with $Q$ and $J_Q$ commutes with $\rho(g)$. Then
$$
J_Q\rho(g) R_E=\rho(d)J_Q\rho(g)\;,\qquad QgE=dQg\;.
$$
For opposite signs use $gd$ in the same calculation. Thus [I, `eq:turned-mirrors`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L758) holds. The comparison of any fixed alternating product at fixed size is (A5), applied term by term. The unmarked pressure hypotheses, including the removal of the shift on the turned periods, are those of I, `sec:pressure-losses`. They concern the original masses. Uniform bounds for the required fixed products of real tests and their disjoint translates follow from the independent cell estimates of the all-insertion theorem on the cubes. On the required fixed compatible rectangles the bounds follow from A3 on the common terminal grid, choosing it finer for the finitely many positions if necessary. In this application the number of replicated cells is held fixed when taking the cutoff limit. We use the comparison cutoff subsequence of A3 because the ordinary cube limits along it are the original ones.

For explicitness let $B$ denote a real list and $B^E$ its proposed image. The conclusion of [I, `T:lem:plateau-decomp`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3744) gives $S=\lambda_0+\lambda_1$ on the finite tests, with
$$
\lambda_0(B)=\lambda_0(B^E)\;,\qquad
\lambda_1(dB)=\lambda_1(dB^E)\;,\qquad
|\lambda_i(G)|^2\leq S(G\,\zeta G)
$$
on the indicated positive side. In the last expression $\zeta$ includes its action on the tensor labels. The use of sign invariance and positivity here is legitimate for real combinations by the half-period reflection proof for (1). To apply the regularity part of the argument, which I states for translated combinations of Wilson words, use [D4](POLYNOMIAL_DERIVATIVES.md#d4-an-analyticity-estimate-for-independent-translations). It verifies the slab cuts, the terminal real bounds and the factorial difference estimate for the present microscopic polynomials. At each fixed size these are actual translates on the link lattice and the reflected partners are exact. Take the $\zeta$-even parts of the two lists and put $F=(1-d)(B-B^E)$. The odd and even reflection estimate of [I, lines 785–811](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L785) applies to $F$. Its bounds on reflected copies follow from chessboard and shortening for a whole cell with these real point tests. The fully reflected expectations at the one fixed comparison size are bounded by expanding into disjoint lists, using (4) of the quadratic proof in its all-degree cell version. All constants depend on the original cell and coefficients alone.

Using the convolutions $\mu$ in [I, lines 813–817](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L813), we have $d_*\mu=\mu$ and $\|E_*\mu-\mu\|_1\leq 2/(2n+1)$, with $n$ here the integer of that argument. The difference of the means of $B,B^E$ equals $\lambda_1((1-d)(Y-Y^E))$ for the smeared translates of I, line 819. Changing $E_*\mu$ to $\mu$ costs $C/(2n+1)$ by the reflection inequality, and the resulting odd test costs at most $C((n-1)^{-1}+(2m+1)^{-1})^{1/2}$ by the two-reflection bound, with $m$ its second integer. Letting both increase proves (O1) on the dense set. Continuity in point positions proves it everywhere, followed by complex linearity. No invariance under translations of a separate $\lambda_i$ is needed.

## O3 The Action Extends Continuously

The spatial transformations generated by the signed permutations and the six $E$ are dense in $O(4)$. In the chosen plane $dE$ is a rotation with cosine $-7/25$. The absolute value follows from the coefficients $3/5,4/5$. Its angle is an irrational multiple of $\pi$ because twice the cosine is rational but is not an integer, whereas a rational sum of a root of unity and its inverse must be an integer. Thus its powers are dense in the circle, by taking arbitrarily small nonzero steps modulo $2\pi$ using the pigeonhole principle. Plane rotations generate $SO(4)$ by elimination, and a coordinate flip supplies the other component.

For a word $w$ in the generators write $g_w$ for its physical matrix and $R_w$ for its proposed label matrix. By (A4) with the **same** $B_p$ for all planes,
$$
\operatorname{Tr}R_w=\operatorname{Tr}\rho(g_w)\;. \tag{O2}
$$
This argument uses only finite words and invariance of trace under similarity. It does not assume bounded condition numbers of the $B_p$ as $p\to\infty$.

We prove continuity without assuming in advance that a word representing the identity acts trivially. Choose a coordinate flip $\theta$, a displacement $a$ along its normal, and write $C_*(x)$ for the matrix of the interacting two-point functions in the limiting state, with the first point at zero. By [U5](POLYNOMIAL_UV_RANK.md#u5-nondegeneracy-at-fixed-physical-separation) one can take $a$ so $H=C_*(a)\rho(\theta)$ is strictly positive. Indeed its centred part is positive definite modulo constants and the constant has norm one. All matrices here are on the real finite label space. Use $\dagger$ for the adjoint in $H$. From the covariance already proved for the words we have
$$
R_w^\dagger
=\rho(\theta) C_*(a)^{-1} C_*(g_w^{-1}a) R_w^{-1}\rho(\theta)
=(1+o(1))R_{\theta w^{-1}\theta}
$$
as $g_w\to1$, where the small multiplier on the **left** tends to zero in its difference from identity, by continuity at $a$. Do not bound the inverse of $R_w$ here. Instead apply (O2) to $\theta w^{-1}\theta w$. In the $H$ metric, with $A_w$ the inverse of that left multiplier, we obtain
$$
\operatorname{Tr}\rho(\theta g_w^{-1}\theta g_w)
=\operatorname{Tr}(A_w R_w^\dagger R_w)
=\big(1+o(1)\big)\operatorname{Tr}(R_w^\dagger R_w)\;.
$$
The last error is bounded relatively by $\|A_w-1\|_H$ since $R_w^\dagger R_w$ is positive. Hence the squared Hilbert–Schmidt norm tends to the dimension. Equation (O2) for $w$ itself gives $\operatorname{Tr}R_w$ tending to the dimension. Subtract the two cross terms to conclude $\|R_w-1\|_{\rm HS}\to0$. In particular the label action of an identity word is the identity, by a constant sequence of words.

This gives a continuous representation of the dense subgroup. A neighbourhood of one has bounded image, and finitely many translates cover the subgroup by total boundedness of $O(4)$. The image and its inverse are bounded, so the representation extends by continuity to the full group. The covariance of the point functions follows by taking a sequence of words for each orthogonal motion. This argument used a common cutoff subsequence in A3 to identify the generators. It works for every subsequent periodic volume limit, with those same generators.

## O4 The Tensor Convention

On each finite filtration level the two real representations $R,\rho$ of the compact group $O(4)$ have equal characters by continuity and (O2). We recall why a real equivariant isomorphism follows. An invariant inner product is obtained by averaging, so both decompose orthogonally into irreducibles. For a real irreducible $W$ the Haar average on $\operatorname{Hom}_{\mathbb R}(W,V)$ projects onto the intertwining maps and has trace $\int\chi_W(g^{-1})\chi_V(g)\,dg$. Dividing this dimension by the dimension of the intertwining endomorphisms of $W$ counts its multiplicity, since a nonzero intertwiner of irreducibles is invertible. Thus the multiplicities agree. By A3 the lower spaces are invariant. Choose the intertwiners on successive invariant complements, starting with the identity on constants. This gives one compatible family of invertible matrices $U_D$ with $R(g)U_D=U_D\rho(g)$ at every level, each restricting to the previous choices. They commute with signed permutations, since those actions already agree.

Replacing the label $v$ in the physical prescription by $U_D v$ is a fixed finite mixing within the same and lower dimensions. It retains all separated limits and their nondegeneracy. The resulting infinite-volume functions have the classical tensor transformation law under the full Euclidean group. Positivity on lists strictly on one side of any affine mirror follows by moving the mirror and all entries together to a coordinate one. For the optional contact prescription use the Euclidean distances of [the contact note](POLYNOMIAL_CONTACT_TERMS.md) and apply the same change of basis by multilinearity. No claim about a unique choice of intertwiner, a unique infinite-volume state, or a Ward normalisation of the stress tensor is needed.
