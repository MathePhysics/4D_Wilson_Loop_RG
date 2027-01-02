# Relative orientation close to the width of the gap

There is a scale distinction in [the transverse transport calculation](YM4_Relative_Frame.md). The products there use very many links even in the retained field. On a mesh just finer than the width of the aperture the corresponding group variables instead align across nearby columns. This calculation concerns the same sequence and the same prescribed sphere. Use the joint forward histories of the selected Wilson construction on the full period, at the fixed outer parameters of that calculation.

Write $a_i=uL^{-i}$ and $w=a_j(1+j)^{65}$ with $j$ large and reached. Choose a reached level $i<j$ with
$$
                      w/a_i\asymp(\log i)^2 .
$$
Such an index has $i=j-O(\log j)$ by the fixed step ratios. The lower constant can be any sufficiently large fixed number. The side observations $S$ are those of the [row comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Use also the raw inner portions $L_0$ of the two sides at radial distance at least $5w$ and time distance at most $w$, with the cubical convention of [the lift comparison (2)](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides).

Take a fixed spatial coordinate chart of the sphere on which one signed coordinate is transverse with normal component at least $1/2$ and choose a closed square strictly inside its two-dimensional parameter domain. At grid time zero take the parallel coordinate columns through the parameter grid. At each column take the two end sites nearest the intersections with the spheres of radii $R\pm 8w$. Let $U_x$ be the product of the actual $V_i$ links between them in increasing radial order, and write $n$ for the number of columns. Thus $n\asymp a_i^{-2}$. For adjacent columns $x,y$ join corresponding ends by fixed coordinate paths of bounded length. Denote their transports from $x$ to $y$ on the inner and outer sides by $A_{xy}^-,A_{xy}^+$. The bounded length follows from the fixed slope bound. The paths may be chosen as sides of the rectangular strip with short extensions along the columns at the ends. The resulting loop can be filled by at most $C w/a_i$ plaquettes.

There are transports $\widehat A^\pm$ generated jointly by the side data $L_0$ and auxiliary randomness with the following properties. Put $T=(S,L_0,\widehat A^-,\widehat A^+)$. Then
$$
 \begin{split}
     \|P_T f-P_Sf\|_2&=o(1),\\
 \sup_{x\sim y}\mathbb E\left\|
      U_x\widehat A^+_{xy} U_y^{-1}(\widehat A^-_{xy})^{-1}-1
                                      \right\|^2
        &\le C\epsilon_i,\qquad
          \epsilon_i=i^{-1/8}(\log i)^4.                            \tag{1}
 \end{split}
$$
Here $f$ is the physical prediction of a bounded upper packet. The first assertion also holds in the ordered norm for fixed physical columns. The second is a supremum of expectations, without a claim that all plaquettes of the surface are uniformly small. The group norm is the faithful chord distance. The same assertions hold for the transports projected to the centre quotient.

## The coarse two-point estimate

We detail the shrinking threshold used here. The [small-period and local-completion bounds](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect) give for each specified plaquette of $V_i$
$$
                     \mathbb E\|V_i(\partial p)-1\|^2\le C i^{-1/8}.
                                                                    \tag{2}
$$
In that argument take the same small cube with $b_i\asymp i^{1/64}$ sites per side up to fixed factors. In its passing part the classical penalty for a defect at least $i^{-1/16}$ is at least $cX_i i^{-1/8}\ge c' i^{1/8}$. The scalar comparison and Haar-volume allowance cost $O(b_i^4(1+\log i))=o(i^{1/8})$ in the exponent. The failure part still has its fixed threshold and costs at most $\exp(-cX_i)$ with the same volume allowance. This uses the lower action bound on passing fields from [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193). The local copying error is $O(e^{-c b_i})$, independent of the event threshold because the comparison gives equality on success. Shortening and the reflected calculation for one central position cost $e^{O(1+\log i)}$ and a sixteenth root as in the simultaneous sparsity proof. The resulting exceptional probability is smaller than every power of $i^{-1}$. Bounded diameter and the fixed selector density now give (2).

Tiling the strip and successively transporting the plaquette errors to a common frame gives a deterministic bound by the sum of their chord distances. Cauchy–Schwarz and (2) prove the second line of (1) for the actual end paths $A^\pm$.

## Using the observed side data for the comparison paths

Compute a local copy of every end link using the actual straight kernels, with a neighbourhood of radius $c w$ inside $L_0$ and independent completion. Use [the shared-proposal coupling](../../Working/YM4_History_RG.md#an-overlapping-cover-without-a-spatial-separation-hypothesis) at each noise position, including the same proposals in the true chain and in all copies needing that position. In particular the joint law of the copies given the microscopic configuration depends only on $L_0$. For a specified target, allocate margins $c' w L^{-(k-i)/2}$ at the steps producing the finer meshes $a_k$, including $k=i$, with the sum below the available radius. The mismatch bound is at most
$$
  C\sum_{k\ge i}(1+k)(1+w/a_k)^4
                    \exp[-c(w/a_i)L^{(k-i)/2}]
       \le C e^{-c'(\log i)^2}.
$$
This is the [weighted local comparison of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555), counting the sites of the local patch only. We use it for the bounded number of end links of one pair. A union bound over the entire surface at this error rate would be invalid. Joint gauge covariance can be enforced by independent site gauges on the microscopic input and undoing the induced gauges on all outputs, using the same frames in all computations. This preserves the agreement probabilities and the marginal of the true chain.

Since the copied paths use only $L_0$ and independent seeds, they add no information about $f$ after $S,L_0$ are specified. The centre exchange and short-interval comparison in the [side lift estimate](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides) therefore give the first line of (1). This uses no independence of the copied paths from $U_x$.

## Consequences for the joint law

Draw two independent copies $U^{(1)},U^{(2)}$ of the whole array conditional on $T$ and put $B_x=U_x^{(1)}(U_x^{(2)})^{-1}$. By the two copies of (1), with the same comparison paths,
$$
  \sup_{x\sim y}\mathbb E
     \|B_x-\widehat A^-_{xy} B_y(\widehat A^-_{xy})^{-1}\|^2
                 \le C\epsilon_i .                                 \tag{3}
$$
In particular along every deterministic path of $l$ parameter edges the corresponding bound is $C l^2\epsilon_i$ after transport. For $l=o(i^{1/16}/(\log i)^2)$ this vanishes. On the same increasing patches, a closed path constrains the relative element by conjugation with its inner return transport. This is a statement of covariant constancy in mean square on those patches. It does not assert that the relative element is the identity or that the patch radius stays positive in physical units.

There is also a quantitative difference from independent Haar frames. With $\lambda$ Haar probability and $d=\dim G$,
$$
 \mathbb E\,D_{\rm KL}(\mathcal L(U\mid T)\,\|\,\lambda^{\otimes n})
       \ \ge\ (n-1)\{(d/16)\log i-2d\log\log i-C\}.                \tag{4}
$$
Choose a spanning tree of the parameter square. At fixed side data replace the group variables by the root and the $n-1$ discrepancies of (1) on the tree. This is a product-Haar-preserving change of variables by successive elimination of leaves. Apply the relative entropy variational inequality to minus $1/\epsilon_i$ times the sum of the squared discrepancies, then average over $T$. Its first term is bounded below by $-C(n-1)$ by (1). For the normalisation use $\int e^{-\|g-1\|^2/\epsilon}\,d\lambda(g)\le C\epsilon^{d/2}$ by compactness and the regular identity chart. This proves (4). It works as well with a bi-invariant quotient distance on $G/Z(G)$. An upper bound of order $n(1+\log i)$ follows since, given the finer preparations and the end-path copies, each column still contains an independent last chord draw with density bounded by $C(1+i)^{d/2}$. Choose a private link deep in each column, disjoint from the final copied links. Conditional on all earlier randomness these final draws use independent seeds. Further mixing cannot increase the density bound.

Equation (4) measures the concentration of neighbouring orientations relative to the two side transports. It gives no positive lower bound for a covariance with a distant Wilson packet. In particular a common relative orientation can remain undetermined by (3) even when every displayed nearest-neighbour error is small. Nor does (4) determine the coefficient of a continuum surface action.

## The conditional action has a large curvature for single-column rotations

Let $p_T$ be the density of the full array relative to product Haar and $\mathcal I_T=-\log p_T$. For a unit Lie algebra element $b$, let $D_{x,b}$ act by left multiplication on the column $U_x$. The vector $b$ may be selected using $T$ and the metric is the faithful matrix metric. Then for a column with a neighbour,
$$
 \frac{c\,i^{1/8}}{(\log i)^4}
   \ \le\ \mathbb E D_{x,b}^2\mathcal I_T
    =\mathbb E |D_{x,b}\log p_T|^2
   \ \le\ \frac{C(1+i)}{(\log i)^2}.                              \tag{5}
$$
This is the Hessian averaged with the actual law. It is neither a uniform lower Hessian bound nor a bound on the response to a simultaneous global rotation.

Choose the local completions for the end paths with their final independent proposal streams indexed by the target link, as above. Conditional on the preparations of the last step and the random variables used for those copies, the true final draws at the deep column links are still independent chords. The copies use no such final position. Thus the density of $U$ is a mixture of smooth positive convolution densities and differentiation on the compact group and Haar integration by parts are legitimate at every cutoff.

For a neighbour $y$ put $Z=U_x\widehat A^+_{xy}U_y^{-1}(\widehat A^-_{xy})^{-1}$ and $q=\langle b,Z-1\rangle$ in the real matrix scalar product. By (1), $\mathbb E q^2\le C\epsilon_i$ while $\mathbb E D_{x,b}q=\mathbb E\langle b,b Z\rangle=1+O(\sqrt{\epsilon_i})$. Integrate by parts conditionally on $T$ and apply Cauchy–Schwarz after averaging to get the lower bound. The equality in (5) follows by the same integration by parts on the score. In a change of site frames $b$ transforms in the adjoint at the inner end. Equivalently sum the equality and inequalities over an orthonormal basis for an invariant scalar.

For the upper bound use $m_x\ge c(\log i)^2$ final links deep inside the column. Rotating the column on the left can be achieved at *any* such factor by rotating it on the left in the direction $\operatorname{Ad}_{P^{-1}}b$, where $P$ is the preceding partial product. This direction has unit length and does not depend on the varied factor. For a reversed factor use the corresponding opposite right variation. Integrating by parts at that factor shows that its directional log-density derivative projects onto the same column score given $(U,T)$. Average the $m_x$ score representatives before projecting. In path order they are orthogonal, since the direction uses just preceding factors and the new chord score has conditional mean zero. Each has second moment bounded by $C(1+i)$ by the chord log Hessian. Projection contracts the squared norm of their average, giving $C(1+i)/m_x$.

The lower estimate detects the dependence of the effective action on the orientation coordinates themselves. It does not assert that these coordinates have any correlation with the distant packets $F_\pm$. A term depending only on the side data and the orientation can affect the mixed source derivative only through the dependence of the conditional source means on that orientation.
