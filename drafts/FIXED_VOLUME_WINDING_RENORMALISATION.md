# Explicit line factors and the cost of a winding repair

**Follow-up.** [Charged tests on the untwisted cover](FIXED_VOLUME_CHARGED_TESTS.md) uses the same line arithmetic with a common local restriction. It derives the divided bounds for that choice of test. The limitations below refer to the minimum-length rule used here.

24 December 2026 · [Winding comparison (W3)](FIXED_VOLUME_WINDING_TEST.md) · [Wilson measure](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84)

## 1. Substitution in the inequality

Write $n=R/\varepsilon_K$, $\beta=g_0(K)^{-2}$, $N=R/a$, and keep $a,b,R$ and the replica count fixed when taking the cutoff limit. Use the same level $q$ and character for the two rectangle shapes. The [step factors](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3388) give [the exact logarithm](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3531)

$$
 \log\kappa_K^{(q)}(C)=
 \sum_v N_v^{(0)}(C)m_{v,K}
    +\sum_{c\in\mathcal K(C)}z_{v_c,w_c,K},
$$

$$
\begin{aligned}
 m_{v,K}&=\sum_{j=1}^{K-j_q} L^{-(j-1)}
       \left(\frac{\kappa_v^{(j)}}{\Pi_j}
                   +1_{\mathbf R}(j)\mu^{\mathbf R}_{j,v}\right),\\
 z_{v,w,K}&=\sum_{j=1}^{K-j_q}
       \left(\zeta^{(j)}_{v,w}+1_{\mathbf R}(j)\zeta^{\mathbf R}_{j,v,w}\right).
\end{aligned}
$$

Use moduli in the trace inequalities. Put $M_y=\operatorname{Re}(m_{+y,K}+m_{-y,K})$, and likewise $M_x$. Let $Z_\square$ be the real part of the sum over the four turns. Take

$$
 u=\exp\!\left(\frac{a M_y}{2\varepsilon_K}\right),\qquad
 v=\exp\!\left(\frac{b M_x}{2\varepsilon_K}+\frac{Z_\square}{2}\right).
$$

For a rectangle of sides $2pa,b$ the two long sides together give $2pa M_y/\varepsilon_K$. Its divisor is $u^{4p}v^2$. The shorter rectangle gives $u^{4s}v^2$. Reflection and conjugation leave the modulus unchanged. The winding pair has no corners and gives $u^{2N}=\exp(nM_y)$. Thus

$$
 \left(\frac{u^{4p}v^2}{u^{4s}v^2}\right)^{N/[2(p-s)]}
              =u^{2N}.
$$

Each of the $k'$ copies in either end norm $H_i$ of (W3) has two winding circuits, giving the candidate factor $u^{2Nk'}$. Their geometric mean to power $1/k'$ contributes exactly $u^{2N}$. So **all** line and turn factors cancel in the homogeneous part of (W3). For the inhomogeneous term one needs

$$
                      u^{-2N}\Pr(\mathrm{bad})=o(1).
 \tag{N1}
$$

The [coefficient bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3542) and [uniform amplitude bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3150) give $|M_y|\le C$ for fixed allowed data, by the geometric weights. It suffices to beat $e^{C n}$. The following argument uses the original Wilson action. It works for **any** numerical divisor with this bound.

## 2. A stronger good event

We change the auxiliary repair rule in (W3), keeping the original distribution of links. Use the [marks and cochains](FIXED_VOLUME_FLUX.md#1-lifting-the-plaquettes) with fixed threshold. The current $J$ is the dual one-cycle of $dz$ in four dimensions. Each edge of $J$ touches a marked plaquette. A marked plaquette can account for only boundedly many current edges. Use the lattice incidence graph, including dual cells and face grids at the cuts. All incidence distances below may be enlarged by a fixed constant. Degrees are bounded independently of $n$.

Choose constants $\eta,\delta>0$ in that order, both small. Require that every connected set of $t\ge\delta n$ cells has fewer than $\eta t$ marked plaquettes in its one-neighbourhood. For the fixed geometry of (W3), [the Wilson chessboard bound (M1)](FIXED_VOLUME_FLUX.md#2-uniform-sparsity-at-the-microscopic-scale) gives

$$
 \Pr(\mathrm{bad})
 \le C_l n^4\sum_{t\ge\delta n} C_1^t e^{-c_1\beta\eta t}
 \le C_l e^{-c_2\beta n}.
 \tag{N2}
$$

Indeed a doubled tree traversal counts the possible sets per root by a constant to the power $t$. The subsets of their bounded neighbourhoods cost another exponential. For fixed $l$ all counts of the torus allow the same cell tiling. As $\beta\to\infty$, the two exponential counting costs are absorbed. No union over field values is made.

Every current component on this event has fewer than $\delta n$ edges if $\eta$ is small enough. It fits in a contractible box. More will be needed: short components may be joined by choices of corrections on a three-dimensional face. Area bounds on a four-dimensional filling alone would lose a power of the component size.

## 3. Face correction by minimum length

Use all the $x$ and $y$ dividing faces needed for the two calculations. The number of face families is fixed, and parallel distinct cuts have separation at least $\gamma n$ for some $\gamma>0$. Choose $\delta$ small compared with $\gamma$. On a face $S$ let $F_S$ be a dual one-chain in that face with boundary dual to $d(z|_S)$, minimising the number of nonzero edges. Use fixed coordinate ordering to break ties lexicographically. The face reads only its own links. It is the **same** on the two incident intervals. If the data are infeasible, use the zero insertion convention.

For a connected component $C$ of $J$ meeting $S$, lift its small box and cut at $S$. Project the part on one side to $S$ along the normal. With the appropriate orientation, its boundary is exactly the signed list of crossings of $C$ through $S$. Indeed projection commutes with taking boundaries and kills the normal edges, with the cut endpoints identified with the dual vertices in $S$. Equivalently retain the vertices just on that side of the plane, take the subchain on internal edges and project its boundary. This works for any finite abelian coefficient group, including branching currents. The candidate has at most $|C|$ edges and lies in the **connected projection** of $C$, also of size at most $C_0|C|$. Sum these candidates to get a competitor $G_S$. These projections are only for the proof; the face rule itself has no access to $J$ off the face.

Group the supports of $J$, of the $F_S$, and of all connected projections just described. Connect each projection to its original component at a crossing by a bounded path. Use adjacency broad enough to join any cells appearing together in a coboundary, also after extending a face cochain by zero on other plaquettes. In a connected group $A$ one can replace $F_S$ by $G_S$ on just that group, since their boundaries agree separately there. Hence

$$
     \sum_S |F_S\cap A|\le\sum_S |G_S\cap A|
                 \le C_3 |J\cap A|,\qquad |A|\le C_4|J\cap A|.
$$

Here $|A|$ counts the union, with bounded connecting paths for adjacencies. Each $C$ meets at most one dividing plane per direction, and the same argument holds with any fixed list of cuts. Thus the constants can be fixed before $\eta,\delta$. A large group would contain at least $c|A|$ marks in its neighbourhood, contradicting the good event. This also works for the union of the graphs for **two** good fields: each individual group is included whole, and at least one of the two fields would have the forbidden mark count. Choose $\eta$ below the resulting fraction. Consequently every such group has diameter less than $\delta n$ up to a fixed metric factor.

## 4. Local dependence and joining the corrections

Although the minimum is defined on a whole face, its restriction to a specified region is determined on good configurations by the face data within $C_5\delta n$ of that region. To prove this compare two good completions. A component of the difference of their minimisers meeting the region stays inside the agreement neighbourhood by the two-field estimate. Its boundary vanishes there and it cannot have a boundary elsewhere. The two choices on this component can therefore be exchanged in either minimiser. A strict length improvement contradicts minimality, and in case of equal lengths the first differing edge contradicts the same lexicographic rule in one minimiser. For this argument the comparison uses the same direction and coordinates on the given face. No equivariance of a general minimum under an arbitrary permutation is needed.

In each time interval prescribe the two face cochains dual to $F_S$. Extend them by zero on all other plaquettes and denote the result by $f$. Then $dz-df$ is a relative three-cocycle, zero on the end faces. Its dual is a closed one-chain in the inner dual grid. In cell coordinates the missing normal edges through the end faces have zero coefficient, and at every dual vertex the boundary equation is $d(dz-df)=0$. Its support is in the grouped set up to a fixed enlargement. Fill each component by a dual two-chain in its bounding box intersected with the inner grid. The intersection is a product of intervals and hence contractible. Adding the corresponding primal two-cochain to $f$ gives the desired correction. Make the choices by the same local coordinate rule on each copy and use its reflection on the reversed intervals. On arbitrary fields outside the guarantee use the success test and a zero insertion on failure.

For comparing the glued $x$ and $y$ corrections, use the groups of Section 3 **before filling**. In each direction the sum of corrections assigned to one group has coboundary the same part of $dz$. This follows by linearity: the face prescriptions agree across each interface, and the residual dual chains split by group. Their difference is thus closed for each group separately and is supported in a box of diameter $O(\delta n)$. Fill its dual cycle in that box to get a primitive. Add these primitives **without joining their boxes**. Two boxes may overlap. Estimating the connectivity of the filled areas would lose the linear size estimate of Section 3.

For the two interior transition planes in the [buffered comparison](FIXED_VOLUME_WINDING_TEST.md#putting-the-boundary-terms-inside-time-intervals) choose $\delta$ small enough that the $O(\delta n)$ enlargements fit in the physical margins. The contributing groups and their primitives can be read inside the corresponding end intervals. Indeed the current, the connected projections of its components, the face minimisers and the groups meeting the plane are determined successively with a bounded number of such enlargements. The preceding two-completion argument applies to all face choices. For a literal bounded measurable function of only the retained links choose the first compatible completion of the **finite discrete** plaquette marks and centre cochains satisfying the good-set tests and the cocycle equations. The actual data provide one on the good event. The proof uses only those discrete data, so all such completions give the same required reading. Use zero if no completion exists. The lifted line transport itself is read on the given links.

Changing the repair in this manner leaves the closed periods unchanged with probability tending to one. Compare to a global correction filling each small component of $J$ separately. Its pieces and the interval pieces are assigned to the same groups as above. Their difference is closed per group and has zero periods. On the original fixed-radius good event of (M2) the global component filling agrees in cohomology with the previous construction. Hence the unmarked Fourier limit in (W2) is unchanged. This comparison does **not** assert that different repairs agree on an open ribbon.

## 5. The divided inequality

Use the new corrections in all kernels of (W3). With $d$ the representation dimension put

$$
   \widehat F=F/(u^{4p}v^2),\qquad
   \widehat H=H/(u^{4s}v^2)^k,\qquad
   \widehat H_i=H_i/u^{2Nk'}.
$$

Then

$$
 \left(\frac{\widehat F}{\widehat H^{1/k}}\right)^{N/[2(p-s)]}
 \le (\widehat H_1\widehat H_2)^{1/(2k')}
       C_x^{2(p-s)/N}
       + 2d^2 C_l\exp[-(c_2\beta-C)n].
 \tag{N3}
$$

Use the zero convention of (W1) if its denominator vanishes. The last term tends to zero at every fixed $l$ by the [bare-coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L94). This is a Wilson-measure estimate on the additive error for this choice of the auxiliary tests. The original fixed-radius estimate alone did not have this consequence.

**What is and is not supplied by the explicit coefficients.** The formula in Section 1 applies to characters of $G$ under the Paper's hypotheses. A representation of the universal cover with nontrivial character on $\Gamma$ does not descend to $G$. The inverse surface phase makes its ribbon observable independent of link-lift choices, but does not turn it into an ordinary loop character of $G$. The cancellation and error estimate in (N3) hold for any numerical factors with the displayed size control. Neither calculation proves that the chosen factors make these particular corrected observables uniformly bounded or nonvanishing. The minimum-length correction changes the open observables, so bounds for an earlier choice of correction cannot be transferred solely from equality of closed fluxes. To exclude a tie one still needs the short-rectangle lower estimate and the reflected-array upper estimates for the **same** repaired tests. I have not established those estimates.
