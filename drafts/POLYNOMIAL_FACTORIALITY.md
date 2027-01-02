# The Factoriality Manuscript and the Polynomial Vacuum Sector

Use [F, YM4_Factoriality.tex](YM4_Factoriality/YM4_Factoriality.tex#L82) with the proposition labelled `prop:measurement`. The references are to the local draft of 2 January 2027. We use its results as inputs to this investigation. A check of all of F's estimates is outside the argument below.

## 1. Scope of the comparison

Fix one of the **ergodic vacuum representations** of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L159) with the geometric allowance and the representations of [F, lines 94–104](YM4_Factoriality/YM4_Factoriality.tex#L94). Write $M(O)=\mathcal W(O)$ on the globally cyclic Wilson space $\mathcal H$. Use $N(O)=\mathcal P(O)$ for a covariant polynomial subnet there. The deductions about $N$ require that the polynomial graphs act on this space with $N(O)\subseteq M(O)$. They apply to any such subnet. The [affiliation argument](POLYNOMIAL_DOUBLE_CONE_AFFILIATION.md) was written for the periodic limit. Here is the passage to the selected space, with the same calibration.

### Transferring the point fields to each selected state

For every finite linear combination $X$ of Wilson lists strictly in $(0,s)$, [I, lines 1627–1632](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1627) gives
$$
       \|A_s^\xi(X)\|\le \|A_s(X)\|.
$$
Indeed compress $V^*A_s(X)^*A_s(X)V\le\|A_s(X)\|^2 V^*V$ to the invariant space, with $V$ an interval operator for an arbitrary positive-time test list combination. Evaluation at the chosen character preserves the inequality. These tests give a dense set in the selected reflection space. The estimate holds at every character. There is no passage from almost everywhere to everywhere by a choice of representatives.

Apply this contraction to differences of the calibrated approximants at each fixed margin, including differences between the original and several-contour approximants. Thus their interval limits agree in the selected state. Padding, adjoints and the power bound on the limiting polynomial field pass as well. Use the very same reference divisions and coefficients. No calibration in a new vacuum is involved. The single-contour bounds (4) and (5) in the affiliation note transfer by applying the contraction to rotated Euclidean lists at positive width and using the selected spectrum condition for real boosts. The estimate (2) there transfers by taking the norm limit of differences. The continuation and commutant proof in Sections 3–6 of that note now runs on the selected space, with its own commutant and its own Poincaré action. This last step is important since an interval norm contraction alone need not transfer an assertion about a commutant. The reconstruction below identifies the selected reflection space with its Wilson vacuum sector. This proves the extension of the affiliation argument without a new disintegration assumption. It does not assert nondegeneracy of every label separately in every state.

Let $N_{\rm glob}$ and $M_{\rm glob}$ be the von Neumann joins over bounded double cones, including all Poincaré transforms. Write
$$
 \mathcal H_N=\overline{N_{\rm glob}\Omega},\qquad
 e_N=[\mathcal H_N].
$$
Here and below brackets around a subspace denote the orthogonal projection. These are the **Minkowski graph algebras**, without adjoining heat operators.

[F's theorem](YM4_Factoriality/YM4_Factoriality.tex#L92) concerns $M(O)\cap M(O)'$. An operator testing the reverse inclusion belongs to $N(O)'$ and need not belong to $M(O)$ or commute with $M(O)$. Even $e_N$ commutes a priori only with the polynomial net and the spacetime action. The distinction already enters [F, line 1532](YM4_Factoriality/YM4_Factoriality.tex#L1532). When a measurement is inside the ball one uses commutation with its Wilson spectral projections. Outside one uses locality of an operator **in** $M(O)$. Neither step is available for a general element of $N(O)'$ from its definition. Factoriality by itself does not prove equality.

What helps here is the much stronger reconstruction in the proof of F.

## 2. Generation by arbitrarily fine measurements

For any $j_0$ take the time-zero spectral projections of the finite observations in [F, measurement proposition](YM4_Factoriality/YM4_Factoriality.tex#L1489), used for all fixed bounded rectangular spacetime targets and $j\geq j_0$. For observations at other Euclidean times take the corresponding time-zero multipliers. Denote this family by $\mathcal E_{j_0}$. Include spatial translates. Each member is a bounded projection in $M(D)$ for a cone of radius at most $C\rho_j$ with $\rho_j=j^{20000}a_j\to0$. One may just take one fixed increasing exhaustion by target boxes for the global arguments with enough rationally placed boxes to contain any compact positive-time packet with clearance. The sufficiently late indices can depend on the box. In particular in any statement about an upper bound on the radii we can discard a further finite initial part separately for each box.

Let $B$ be generated by all **real time** translates of these projections. Then
$$
                    \overline{B\Omega}=\mathcal H.                 \tag{1}
$$
Indeed the left side reduces the unitary time translations and hence the heat semigroup. It is invariant under all the indicated projections. Therefore it contains every column obtained by applying finitely many of them separated by arbitrary positive heats to $\Omega$, including an initial heat. Observations at the same time are multiplied as row functions.

Now take a bounded packet $F_+$ with positive clearance in a fixed target. At resolution $j$ the kernel of F gives a bounded table, the average of $F_+$ over the reconstructed links. At fixed $j$ this is a finite linear combination of products of the observation indicators. Its column belongs to the left side of (1) by the preceding paragraph. As in [F, lines 1503–1509](YM4_Factoriality/YM4_Factoriality.tex#L1503), the reflected pairing with any fixed bounded positive-clearance test converges to the pairing with $F_+$. The reflected test is exterior and the total variation error tends to zero. The table columns are bounded by one for $|F_+|\le1$. By [F's row lemma](YM4_Factoriality/YM4_Factoriality.tex#L1425) these tests are total. Weak closedness proves (1). No finite upper bound on the number of insertions is used. Any cofinal sequence of sufficiently fine resolutions works.

In particular the algebra generated by all $M(D)$ with radii below an arbitrary fixed positive threshold, including all transforms, has cyclic vacuum. The argument also identifies the globally cyclic Wilson space with the full reflection space of the selected state. In fact [F, line 1446](YM4_Factoriality/YM4_Factoriality.tex#L1446) puts every positive-time Wilson list in $\mathcal H_c$, and F's corollary gives $\mathcal H_c=\mathcal H$.

### A global algebra with a unique vacuum

For any time-invariant von Neumann algebra $A$ on this space for which $\Omega$ is cyclic, $A=B(\mathcal H)$. Here we use positivity of $H$ and $\ker H=\mathbb C\Omega$ in the ergodic representation. For $Y\in A'$ and $X\in A$, with inner product linear in its second entry,
$$
 \langle X^*\Omega,U(t)Y\Omega\rangle
   =\langle Y^*\Omega,U(-t)X\Omega\rangle .
$$
Indeed the translate of $Y$ commutes with $X$. The two Fourier supports intersect only at zero. Thus $Y\Omega$ is time invariant by cyclicity, and hence proportional to $\Omega$. Commutation and cyclicity make $Y$ scalar. This proves the assertion. It applies to $B$ and $M_{\rm glob}$. It also applies to $N_{\rm glob}$ if $\mathcal H_N=\mathcal H$. This argument must not be used unchanged in a periodic mixture.

## 3. A single-projection test and a strictness alternative

**Proposition.** The following statements are equivalent in the setting of Section 1.

1. $N_{\rm glob}=M_{\rm glob}$.
2. $\mathcal H_N=\mathcal H$.
3. At some cofinal set of resolutions sufficient for (1), **each individual** measurement outcome projection $E$ satisfies $E\Omega\in\mathcal H_N$.

In addition, equality on a single double cone implies all three statements. We do not infer local equality from global equality.

For 3, choose an open wedge spacelike separated from the assigned compact cone of $E$. The polynomial operators in that wedge applied to the vacuum span a dense subspace of $\mathcal H_N$. Indeed each bounded double cone has an open set of translates compactly contained in the wedge. Apply the [timelike-line uniqueness argument](POLYNOMIAL_DOUBLE_CONE_CRITERION.md#1-separation-by-the-vacuum) to the translated local columns. For any such wedge operator $D$,
$$
                     E D\Omega=D E\Omega\in\mathcal H_N .
$$
This uses relative locality and 3. Thus $\mathcal H_N$ reduces $E$ since $E$ is bounded and self-adjoint. It also reduces the spacetime action. Consequently (1) gives 2. The other implications among 1–3 follow from cyclicity and Section 2. If equality holds at one radius, covariance gives equality for all positions of that radius. Every sufficiently small measurement lies in one of those cones, so 3 follows.

Equivalently, define the real number
$$
 r(E)=\|E\Omega\|^2-
 \sup_{\substack{A\in N_{\rm glob}\\ A\Omega\ne0}}
       \frac{|\langle A\Omega,E\Omega\rangle|^2}{\|A\Omega\|^2}
     =\|(1-e_N)E\Omega\|^2.                                      \tag{2}
$$
It suffices to take finite linear combinations of arbitrary finite polynomial graph words by strong density. Global equality requires the vanishing of these individual residuals. No estimate of errors in a product of an increasing number of approximants is needed when membership is exact.

**Theorem on strictness.** If the polynomial sector is proper, in every tail of resolutions some measurement projection has $r(E)>0$. Such a projection can be found with arbitrarily small assigned radius by (1). It lies outside $N_{\rm glob}$. Covariance and invariance of $\mathcal H_N$ move a witness into every open double cone. Thus
$$
 \mathcal H_N\ne\mathcal H
   \quad\Longrightarrow\quad
 N(O)\subsetneq M(O)\quad\text{for every double cone }O.            \tag{3}
$$
This strengthens the conclusion about large cones in [the planar comparison](POLYNOMIAL_PLANAR_COMPARISON.md#4-the-comparison-on-the-same-space) under the extra input F. It is not a proof that the premise of (3) holds.

## 4. What the polynomial estimates must supply

For each fixed measurement, even membership of its heat-damped vacuum vector at one positive time suffices in 3, since $e_N$ commutes with $T_s$ and $T_s$ is injective. There is also a version with the unbounded **real reading** $Y$ in place of its outcome projections. It suffices to know $Y\in\mathcal H_N$ as a vector for every needed reading.

Indeed $M_Y$ is affiliated with the assigned $M(D)$ by [F, lines 1790–1794](YM4_Factoriality/YM4_Factoriality.tex#L1790). On the opposite polynomial wedge columns $M_YD\Omega=DY\in\mathcal H_N$. To see reduction, use operators with a small common spare time margin, still total by the open translation proof. Average them in real time by a compact Gevrey kernel $k$ supported in this margin with Fourier exponent greater than $12/13$. By the heat estimate of [F, lines 1457–1482](YM4_Factoriality/YM4_Factoriality.tex#L1457), $M_Y\widehat k(H)$ is bounded. Thus $M_Y\widehat k(H)$ sends $\mathcal H_N$ into itself by density. Let the kernels approach the identity on $T_s\mathcal H_N$ at fixed $s>0$. The same heat estimate gives convergence in graph norm. The union of the heat ranges is a core for $M_Y$ by F, and $e_N$ preserves it. Symmetry gives invariance of the orthogonal part of this core by pairing against $T_s\mathcal H_N$. Hence $e_N$ commutes with the self-adjoint multiplication operator and all its spectral projections. This proves 3.

A first step towards the missing estimate concerns the actual measurements of [F, lines 1822–1897](YM4_Factoriality/YM4_Factoriality.tex#L1822) and [1991–2031](YM4_Factoriality/YM4_Factoriality.tex#L1991). Their leading terms include inner products of spatially separated, transported curvature averages and higher invariant tensors in common frames. A polynomial of curvature jets at one point has no such transport built into it. The appearance of the same invariant tensors in P does not identify the corresponding random variables. Moreover, the [small-template estimates](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#6-a-growing-energy-window) bound errors as the scale changes. Even decay faster than every fixed power for a sequence of different readings would not give zero residual at a single fixed resolution. The probability kernel of F takes exact joint measurements as input. Its variation estimate controls the reconstruction from those measurements and does not estimate the effect of substituting polynomial columns for them.

F gives a generating family at arbitrarily small scales, the exact tests above, and the all-radii implication (3). The [selected-law estimate](POLYNOMIAL_SELECTED_MEASUREMENTS.md) allows passage to a fixed comparison cube for bounded observations on a shrinking support. The [two-square calculation](POLYNOMIAL_TWO_SQUARE_MEASUREMENTS.md) and [finite nonlinear extension](POLYNOMIAL_MEASUREMENT_FUNCTIONS.md#6-actual-time-zero-projections-for-fixed-decisions) give asymptotic real approximation for local Wilson projections representing fixed decisions on the averaged Gram data. The index of those projections changes with the error. I have not established the vanishing of (2) or a positive residual for a fixed measurement. The [local argument](POLYNOMIAL_FACTORIALITY_LOCAL.md) investigates generation in a specified double cone and gives a real approximation test for the measurement vectors. The [direct Section 13 comparison](POLYNOMIAL_FACTORIALITY_REPLACEMENT.md) gives an alternative sufficient estimate on the inputs of a single link and explains which parts of F can be used unchanged. The [uniform packet argument](POLYNOMIAL_UNIFORM_PACKETS.md) addresses the different limit of a shrinking target at positive scaled clearance.
