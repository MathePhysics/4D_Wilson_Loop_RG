# An asymptotic OPE at a Wilson loop intersection

These are research notes following [the OPE manuscript](../Continuum%20Limit%20Drafts/OPE_YM4.tex). Theorem 1.1 there assumes disjoint simple contours. Neither applying it to the two lobes separately nor substituting an intersecting polygon into the definition of an admissible loop gives the product at an intersection.

The proposal here is to renormalise the **space of colour contractions** at a vertex. I give the algebra below, a proposed [extension of the open iteration](OPE_CROSSING_RG.md) and a [construction with intersecting loops as outputs](OPE_SELF_INTERSECTING_OUTPUT.md). The two extensions still need independent checking. They are separate from the published draft of the ordinary OPE.

## 1. Two different uses of a crossing

Consider two paths which run from a site $v$ back to $v$, with holonomies $A$ and $B$. Assume their interiors are simple, avoid $v$ and are disjoint. In the defining representation of $SU(N)$ write $\operatorname{tr}=N^{-1}\operatorname{Tr}$. The two contractions are
$$
 W_{\rm sep}=\operatorname{tr}(A)\operatorname{tr}(B)\;,\qquad
 W_{\rm join}=\operatorname{tr}(AB)\;.
 \tag{1}
$$
The first is a product with a common point. The second is the character of one self-intersecting word. They can be realised on the same four strands. For example take the boundaries of $[0,1]^2$ and $[-1,0]^2$ in one coordinate plane, based at the origin. Orient the first with outgoing ray $+e_1$ and final outward ray $+e_2$, and the second with outgoing ray $-e_2$ and final outward ray $-e_1$. The joined traversal goes straight through $v$ on both visits. In the separate traversal both turns occur there.

After identifying the incoming indices with duals, the invariant space is isomorphic to $\operatorname{End}_{SU(N)}(V\otimes V)$. The symmetric and alternating squares of $V$ are inequivalent irreducibles for $N\geq2$, also when the latter is trivial for $N=2$. The commutant thus has basis $1,P$, where $P$ exchanges the two factors. Applying these to $A\otimes B$ inside the trace gives (1) with the indicated different powers of $N$. For instance at $A=B=1$ both readings are one. At $B=A^{-1}$ and $\operatorname{tr}A=0$ they are zero and one. A traceless diagonal element exists by multiplying all the $N$th roots of unity by a common phase to make the determinant one. No single identity-background value distinguishes the two tensors.

A useful check on the normalisations comes from a Hermitian traceless basis $t^a$ with $\operatorname{Tr}(t^at^b)=\delta_{ab}/2$. Completeness with the identity matrix adjoined gives
$$
 \sum_a t^a_{ij}t^a_{kl}
    =\frac12\left(\delta_{il}\delta_{jk}-\frac1N\delta_{ij}\delta_{kl}\right)\;.
$$
Consequently
$$
 \begin{aligned}
 \sum_a\operatorname{tr}(At^a)\operatorname{tr}(Bt^a)
    &=\frac{W_{\rm join}-W_{\rm sep}}{2N}\;,\\
 \sum_a\operatorname{tr}(At^aBt^a)
    &=\frac{N}{2}W_{\rm sep}-\frac{1}{2N}W_{\rm join}\;.
 \end{aligned}
 \tag{2}
$$
The skew basis changes the sign of both two-generator insertions. For the Hermitian basis with $\operatorname{tr}(T^a T^b)=\delta_{ab}$ of the polynomial manuscript the right sides are multiplied by $2N$. These are colour identities only. A spatial exchange kernel can vanish in a given geometry. Equation (2) by itself determines neither a nonzero divergent coefficient nor the anomalous dimension.

The perturbative precedent for joint renormalisation at a crossing is [Brandt, Neri and Sato, Phys. Rev. D 24 (1981), 879](https://doi.org/10.1103/PhysRevD.24.879). A related calculation in a different geometry is [Berwein, Brambilla, Ghiglieri and Vairo, Renormalization of the cyclic Wilson loop](https://arxiv.org/abs/1212.4413), where the cyclic loop mixes with a pair of Polyakov lines. Neither result supplies a bound on the interacting lattice iteration below.

## 2. The geometric restriction

Subdivide a fixed native graph at all intersections and changes of direction. For the argument below the open segments have disjoint interiors, all outward rays at one site are distinct, and nonincident closed segments are separated after subdivision. The graph lies in a bounded lifted box and has no common segment traversed twice. A vertex has at most eight rays in four dimensions. For each edge we fix an orientation and an irreducible unitary representation, including the dual when reversing. We can leave an ordinary two-valent corner inside a chain of intervals. At the working stop choose at least five intervals between successive visits to branching sites, subdividing also simple components to have at least five intervals. All these are conditions on the fixed scaled template. Points stay away from the graph.

At a vertex $v$ use the outgoing orientation on its half-edges, transposing the index of an incoming edge to its dual. With $V_h$ the resulting representation space, set
$$
 E_{v,S}=\bigotimes_{h\in S}V_h\;,\qquad
 \mathcal I_v=\operatorname{Hom}_G(E_{v,H_v},\mathbb C)\;,
$$
where $H_v$ is the set of all incident half-edges. Keep the tensor of open edge transports uncontracted at $v$ until the end. Products join runs along an edge but never identify two different ends there. The unrenormalised observable is the contraction with a specified $\ell_v\in\mathcal I_v$ at each vertex. For fixed representations all final contractions are bounded in the projective norm, with a constant depending on the finite graph. If $\mathcal I_v=0$ this particular graph has no nonzero invariant contraction.

A common segment, if present in a *bare* word, can first be represented by a tensor product of transports along that segment, with duals for opposite orientations. Finite decomposition into irreducibles and the corresponding intertwiners gives a finite sum of graphs of the above type. This is an algebraic reduction at the cutoff. Choosing renormalisation after decomposition is an extra prescription. Separate perimeter divisions on the original coincident strands need not give that prescription.

### An exact case using just the simple-loop theorem

There is one class with repeated edges for which no new estimate is needed. Let $U$ be the holonomy of a single simple admissible contour $C$ in $SU(N)$ and let $\chi_+$ and $\chi_-$ be the normalised characters on the symmetric and alternating squares of the defining representation. Then
$$
 \begin{aligned}
   (\operatorname{tr} U)^2
     &=\frac{N+1}{2N}\chi_+(U)+\frac{N-1}{2N}\chi_-(U)\;,\\
   \operatorname{tr}(U^2)
     &=\frac{N+1}{2}\chi_+(U)-\frac{N-1}{2}\chi_-(U)\;.
 \end{aligned}
$$
These follow by taking traces of $U\otimes U$ against the identity and the exchange, respectively. For $N=2$ the second identity is $\operatorname{tr}(U^2)=\tfrac32\chi_{\rm adj}(U)-\tfrac12$. Define the renormalised insertions by these same combinations of the **individually** reference-divided simple characters, keeping a trivial component equal to one. At each fixed scale the continuum limits follow from P. With separated spectators their OPE coefficients are exactly the same linear combinations of the individual measured coefficients, with remainder $O_\epsilon(\rho^{D+1-\epsilon})$ by [Theorem 1.1](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L123). For a common point cluster include its weight sum as usual.

For any fixed number of traversals, the permutation of tensor factors with the prescribed cycles commutes with $U^{\otimes m}$. On each isotypic component it acts only on the multiplicity space. Taking its trace there, multiplying by the representation dimension and restoring the original normalised-trace factors gives the coefficients of a finite character sum. Thus every product of positive powers along this **same** contour has this version of the expansion. Opposite orientations can first be treated by duals. No assertion about multiplying separately renormalised, coincident traces is implicit in this choice. A transverse crossing is not reduced by this calculation, since $A$ and $B$ in (1) are independent words.

## 3. What has to change in the proofs

The implication in [I, lines 3242–3247](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3242) that a nonshort set of new intervals has old support length at least $cM$ is false if short means adjacent **in the word**. Two children next to $v$ on different visits can share an endpoint while their parents are far apart in that order. An old connected record of bounded length could then acquire the factor $M^2$ in the new norm with no compensating exponential. Also [I, line 3266](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3266) uses scalarity at the identity for a short run. A record ending on several rays is generally a matrix even at the identity.

Use the incidence of the subdivided graph instead. A nonempty set of intervals is short if they have a common end, including singletons. A set at a crossing may have four members and still be short. Use the numerical normalisation in the next section on **every subset** of the incident rays. This is needed even to estimate a single full selection. The integrated logarithm is formed before the final contraction.

## 4. An exact normalisation on the whole star

At an ordinary step let $b_h$ be the first new interval on ray $h$. Call their collection the star at $v$. Use the pure open history with no point marks. First perform the ordinary singleton divisions on all bins and the adjacent-pair divisions at two-valent sites. Omit all adjacencies across a branching vertex. On the retained field equal to one and with no failures, let $F_{v,S}$ be the moment for the selection of just the bins $b_h$, $h\in S$. Each bin means the full selection of its old children. With the outer ends identified in the flat frames this moment belongs to $\operatorname{End}_G E_{v,S}$ by constant gauge covariance. We use the actual summed moment, including its disconnected products. The empty and singleton values are the identity.

For the outgoing convention $U_{xy}\mapsto g_x U_{xy}g_y^{-1}$ act on the vertex indices by **left multiplication** by
$$
 R_{v,S}=F_{v,S}^{-1}\;.
 \tag{3}
$$
In the opposite convention transpose the action throughout. Invertibility near the identity is treated in the [open iteration](OPE_CROSSING_RG.md#3-the-two-sums-over-bins). For now suppose the matrices are invertible. If a selection contains the incident subset $S$, apply $R_{v,S}$ once, including when it also contains many other bins. This commutes with joining at the outer ends. Operations at distinct vertices act on distinct endpoint indices. For a final full selection this is exactly a change of the vertex covectors $\ell_v$ to $\ell_v R_{v,H_v}$. A new step acts to the left of the earlier matrix on the open tensor. Reversing the order of these factors is generally wrong.

In particular (3) makes every flat moment on the star the identity. Its logarithm is then zero there on sets of size at least two. Gauge covariance is preserved for variable fields since $R_{v,S}$ commutes with the diagonal $G$-action at $v$. For a single irreducible edge at a two-valent site with the usual contraction one may use the ordinary scalar rule directly.

### Connected corrections without assuming that matrices commute

If $T\subseteq S$, all operators on disjoint tensor factors are inserted in the fixed labelled order of $S$. Define
$$
 \Gamma_{v,S}=\sum_{\pi\in\operatorname{Part}(S)}
 (-1)^{|\pi|-1}(|\pi|-1)!\bigotimes_{B\in\pi} R_{v,B}\;,
 \qquad
 R_{v,S}=\sum_{\pi\in\operatorname{Part}(S)}
                         \bigotimes_{B\in\pi}\Gamma_{v,B}\;.
 \tag{4}
$$
The second equality is partition inversion. It uses only tensors on disjoint subsets. For two slots $\Gamma_{12}=R_{12}-1$. At four slots a partition into two pairs contributes a tensor product of the two pair corrections. Treating all corrections as independent pair multipliers would count that partition incorrectly. In the selection polynomial, insert disjoint hyperedges $B$ of size at least two carrying $\Gamma_{v,B}$, with uncovered endpoints receiving the identity. Sum over them. Equation (4) gives exactly (3). Two hyperedges meeting only in the physical point $v$ and using disjoint interval labels are compatible. As in I, connectedness in the logarithm of the selection is determined by bin incidence.

### The derivative needed for contraction

At the deterministic singleton reference denote a complete bin filling by $U_b$, with $U_b(1)=1$. Vary a single perturbing record whose projection is $Y$ and let $V_Y$ be the record with unused positions of the occupied bins filled. At identity the derivative of $F_{v,S}$ for $Y$ contained in the star and $|Y|\geq2$ is
$$
 \mathbf1_{\{Y\subseteq S\}} V_Y(1)\otimes 1_{S\setminus Y}\;.
$$
For a singleton the ordinary scalar correction has already cancelled it. By differentiating the inverse, the displayed variation enters $R_{v,S}$ with a minus sign. The recursion (4) now gives exactly one varied hyperedge at $Y$. In fact the derivative for $S=Y$ is $-V_Y(1)$, and for any strict superset it has already been accounted for by this one hyperedge with singleton complements. On an arbitrary field the resulting derivative of the **packed logarithm** is therefore
$$
 \begin{cases}
 V_Y-V_Y(1)\,U_Y,&Y\text{ on a branching star},\\
 V_Y-\tau_Y(V_Y(1))\,U_Y,&Y\text{ an ordinary short run},\\
 V_Y,&Y\text{ not short},
 \end{cases}
 \qquad U_Y=\bigotimes_{b\in Y}U_b\quad\text{on a star}.
 \tag{5}
$$
In the first line the matrix acts at the vertex ends. This is the derivative on covariant directions. On a larger coefficient ball replace its identity value by the Haar projection onto the commutant. In the second line we use the run convention and normalised trace of [I, lines 3329–3333](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3329). Extra unoccupied bins in a full selection cancel from the logarithm. In particular no larger slot set is created by the linear variation. The argument does not estimate the derivative by the norm of the product of all the divisors along a path.

## 5. Consequence if the graph iteration closes

Fix the common scalar block and representation list as in the companion calculation. For a graph scaled by $\rho=L^{-Q}$ normalise by the cover scalar and matrix multipliers through $q_*(Q)$, the first multiple of the straight step index $n$ at least $Q+c_*$, with $c_*$ fixed sufficiently large for the template. The selected tensor with final contraction $\ell$ defines the candidate insertion $\mathcal W_{\Gamma,\ell}(\rho)$. The stop is part of the scheme and does not depend on the output weight. This prescription is discussed in detail in [the cutoff and period argument](OPE_CROSSING_RG.md#5-returning-to-a-common-physical-insertion).

With this scheme one expects for $X_\rho$ consisting of the graph and separated ordinary fields of total weight $\sigma$, with the exterior list as in the ordinary theorem,
$$
 \begin{aligned}
 C^a_{\Gamma,\ell}(\rho)&=S_*\big((\Theta\Phi_a)(e)X_\rho(0)\big)\;,\\
 |C^a_{\Gamma,\ell}(\rho)|&\le C_\epsilon \rho^{d_a-\sigma-\epsilon}\;,\\
 \left|S(X_\rho Y)-\sum_{d_a\le D} C^a_{\Gamma,\ell}(\rho)S(\Phi_a(x)Y)\right|
   &\le C_\epsilon \rho^{D+1-\sigma-\epsilon}\;.
 \end{aligned}
 \tag{6}
$$
For a figure eight this is a column of two expansions, one for each **renormalised** contraction in (1). The graph has weight zero. Its identity coefficient need not be one and can vanish. No division by a vanishing trace is used. The step from the open estimates to (6) is given in [the final section of the RG calculation](OPE_CROSSING_RG.md#6-joining-the-graph-and-the-ope).

A product of separately divided loops at a common point without vertex renormalisation, or a limit of disjoint loops in which a separation tends to zero, is a different question. Neither follows from (6). In particular the bounds for fixed separated templates in the ordinary theorem are not uniform as the chord--arc constant tends to infinity.
