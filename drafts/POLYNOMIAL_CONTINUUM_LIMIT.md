# The Continuum Limit with Arbitrarily Many Quadratic Insertions

## 1. The Result

Use the hypotheses, bare measure, and trajectory of [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84), the effective densities and bounds of [C](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617) and [S](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L89) as used by W, and the straight scalar and marked construction and estimates of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1654). We use the statements and local estimates in these manuscripts as inputs. The additional arguments are [the rooted scalar induction](POLYNOMIAL_ROOTED_RG.md) and [physical matching](POLYNOMIAL_MATCHING.md). In particular none of the four inputs is assumed to give convergence for a shrinking loop.

Write $h_K=uL^{-K}$, $T_s=2uL^s$ with $s\geq0$, and use the real colour convention of C. Let $A$ be a real symmetric matrix on the six increasing two-form indices. Consider the dimension-four invariant

$$
Q_A(F)=\sum_{I,J}A_{IJ}\operatorname{tr}(F_I F_J)\;.
$$

This includes the action density, the pseudoscalar, and the components of the classical traceless quadratic tensor. With simple Lie algebra these span, as $A$ varies, all invariant polynomials quadratic in the undifferentiated curvature, by W, `lem:invariant-forms`. We denote the parameter space by $\mathcal V$. For the full space assume the fixed polygons of [M3](POLYNOMIAL_MATCHING.md#m3-a-finite-family-of-probes) are admissible, for which $\Lambda_*\geq4$ suffices. With only the square assumption $\Lambda_*\geq2$ the same theorem holds for all diagonal $A$, in particular the action density. Impose W's bound on $L$ for the chosen setting.

Use the section $J A$ of R2 at the microscopic site $x$, including the signed permutation average. Explicitly start with $P_I(x)$ the positively oriented based plaquette and $Y_I(x)=\Pi(P_I(x)-P_I(x)^{-1})/(2i)$ in C's notation. Apply the stencil $\sum A_{IJ}Y_I\cdot Y_J$, averaging its signed permutation images acting also inversely on $A$. Thus the dimensionful lattice polynomial is $h_K^{-4}J A$. This uses bounded group functions on every field, with the correct gauge transformation at the base site. It has symbol $Q_A$ by the smooth expansion of the [main note](RENORMALISED_POLYNOMIALS.md). The trace and the real orthogonal projection commute with the local gauge action.

**Theorem.** There exist real invertible linear mixing matrices $Z_K$ on the chosen space, fixed simultaneously for **every** correlation order, such that the fields

$$
\mathcal O_K(A,x)=h_K^{-4}\left(J(Z_K A)(x)-\mathbb E_{K,T_0} J(Z_K A)(0)\right) \tag{1}
$$

have the following properties. The matrices and the identity subtraction are independent of the observation volume and positions. They are given by the finite-lattice prescription [M6, (M14)](POLYNOMIAL_MATCHING.md#m6-eliminating-every-auxiliary-choice-from-the-prescription), with a single sufficiently fine reference level and a single physical reference separation. In particular they do not use any subsequential continuum calibration.

1. For **each integer $m\geq1$**, each choice of $A_1,\ldots,A_m$, and any distinct points $x_1,\ldots,x_m$ of the torus $T_s$, choose arbitrary lattice approximations $x_{i,K}\to x_i$. Along the full sequence of cutoffs the limit
   $$
   S^{(s)}_{A_1,\ldots,A_m}(x_1,\ldots,x_m)
   =\lim_{K\to\infty}\mathbb E_{K,T_s}\prod_{i=1}^m\mathcal O_K(A_i,x_{i,K}) \tag{2}
   $$
   exists, is independent of the approximations, and is continuous. Convergence is locally uniform off the partial diagonals in the sense of restriction to the corresponding lattice configurations.
2. Along **every common periodic volume subsequence** of I, `thm:infinite-volume`, these functions converge simultaneously at all orders to functions on distinct points of $\mathbb R^4$. The convergence is again locally uniform. Connected functions converge in both passages. The order is removal of the cutoff first, then volume.
3. The functions are multilinear, symmetric under reordering the labelled points, translation invariant, covariant under signed coordinate permutations, and reflection positive for lists of distinct points strictly on one side of a coordinate mirror, with the tensor action included. On the torus use the open half-period. The covariance at the reference separation averaged over the reflected coordinate directions is positive definite on the chosen parameter space, with a lower bound independent of $s$. In particular the resulting action-density field is nonconstant.
4. For any $\epsilon>0$ the norms of both $Z_K$ and its inverse are bounded by $C_\epsilon (u/h_K)^\epsilon$. This is a power bound and does not identify anomalous logarithms.

The existence assertion concerns an arbitrary number of separated insertions. It gives no prescription for the product of two fields at the same point. For higher polynomial degrees and arbitrary colours see the [general argument](POLYNOMIAL_ALL_INSERTIONS.md), with separate [contact terms](POLYNOMIAL_CONTACT_TERMS.md). A tensor Ward normalisation is not imposed here. [The scaling-limit normal products](POLYNOMIAL_LOCAL_PRODUCTS.md) have a different order of limits.

## 2. The Prescription Works at Every Cutoff beyond a Fixed One

First choose the block and rates of R3, use the finite starting families of R6 and M3, and fix the strength threshold of Lemma G. Then choose the separation exponent, reference level $p$, and $t=R h_p$ as in M5. These are fixed henceforth. For each $K$ the prescription is linear algebra on the finite matrix of reflected covariances between the elementary polynomials and $T_p(B)$ on $T_0$. The proof of (M13)–(M14) shows that the matrix is invertible for every sufficiently large $K$. Since the chosen elementary family is $J$, multiplying the coefficient matrix by $h_K^4$ gives $Z_K$ in (1). The finitely many early cutoffs can be assigned arbitrary invertible matrices. The spectral or renormalisation-group quantities in the intermediate matching computation do not appear in (1) or (M14).

We prove assertion 4 here. On a transverse family the scaled quadratic map at each ordinary step is $1+e+f S$, with $\|S\|\leq B_1$ and $\|e\|+\|f\|\leq C_M X_j^{-1/8}$ by R3 and R4. Thus the sum of the logarithms of its norm and inverse norm bounds through $k$ steps is at most a constant times $\sum X_j^{-1/8}$. The exceptional first step has fixed cost after the fourth-power rescaling by $(LM)^4$. By (M1) the ordinary sum is $o(K)$, since the grid indices are distinct and the summand bound tends to zero as $j\to\infty$. The unscaled quadratic map from $K$ to $f$ has the factor $(h_K/h_f)^4$. Matching to unit reading inverts this map. The remaining matrices in (M14) and their inverses have bounded norms at the fixed $p$, by M6. There are finitely many possible $f$ over the cutoff residues. Multiplication by $h_K^4$ therefore leaves a bound $C_p\exp(o(K))$ in both directions. This proves assertion 4.

## Section 3 Moving a Test inside Its Cell

We need a bound uniform in the relative position of a lattice centre. A convenient grid for the marked induction need not pass through every observation point. The next argument permits **a different aligned grid in each of the independent reflected bounds**. It does not shift a mark relative to another mark in the actual correlation.

Suppose a function $F$ is supported strictly inside a cell of side $b$ and is contained with a positive margin in an axis-parallel subcell of side $b'=b/L^l$ whose faces are lattice planes. Then

$$
\mathfrak n_{K,T,b}(F)\leq\mathfrak n_{K,T,b'}(F)\;, \tag{3}
$$

where the right side uses that chosen subcell as its original cell. To prove it shorten one cell direction at a time, allowing rectangular cells in the intermediate steps. In the chosen direction there are $p_1=T/b$ alternating slabs, each containing the same transverse array of $a$ copies after undoing parity. Let $H$ be its occupied kernel with half the boundary action at each end, and $U$ the empty one-layer positive transfer operator. The root defining the array is $(Z^{-1/p_1}\|H\|_{p_1})^{1/a}$ with the Schatten norm, as in [I, lines 1154–1160](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154). On both sides of the occupied subslab we have exact factors of $U$ by the margin. Thus $H=U^i H' U^j$, with $(i+j)h_K=b-b'$. For $p_2=T/b'$ trace Hölder gives

$$
\|H\|_{p_1}\leq Z^{(i+j)h_K/T}\|H'\|_{p_2}\;.
$$

Indeed $\|U^i\|_{T/(ih_K)}=Z^{ih_K/T}$ for $i>0$ and a zero-width factor is the identity. This uses $\operatorname{Tr} U^{T/h_K}=Z$, without normalising each measure separately. The exponent $p_2$ is even. Every transverse copy uses the same relative position in the direction being shortened. Taking the $1/a$ power gives precisely the bound for the shorter cell in that direction. Repeat in the other directions. This proves (3).

Fix $m$ and a positive lower bound $\delta$ on the maximum-norm distances of the centres, using the periodic metric where appropriate. Choose $b=uL^{j_b}<\min(\delta/4,u/4)$. Translate the cell grid through a lattice vector so that each centre has distance at least $b/(8m)$ from all cell faces. In one coordinate the forbidden choices have total length at most $b/4$ modulo $b$ before rounding, and rounding costs at most $2m h_K$ in excluded length. Choose the four shifts separately. Distinct centres are then in distinct cells. Use $b'=b/L^l<b/(32m)$ and choose a subcell about each centre so its relative coordinates are the nearest integer multiples of $b'/L$ to the midpoint. For sufficiently fine $K$ these are available lattice offsets. All probes of sufficiently fine measurement level and the elementary stencil fit with a fixed margin. By (3) each individual bound can now use the alignment in M2, with an independent common translation of its whole array.

## 4. The Estimate for Arbitrary Products

Write $q=p+ln$ for measurement levels as in M5. The next level means $q+n$, except that the last available loop is followed by the elementary family (1). For fixed $b'$ choose $j_*$ at or above the comparison grid $f$, sufficiently fine in each residue to make $b'/h_{j_*}$ a sufficiently large power of $L$ and the spacing and period assumptions of R5 valid. The difference $j_*-f$ is fixed in each residue. Take $q_*\geq p$ in the sequence so fine that closure always precedes $j_*$, that is, $q_*+c\geq j_*$, and the support margins above hold. We can increase $q_*$ by any fixed number of ordinary blocks.

A single $\Psi_{q_*}$ costs a fixed constant in (M5). For every subsequent matched difference $\delta_q$, including the last, (R4)–(R6) and (M5) give a cell bound $C_{b',p}\theta^{k_q}$, with $0<\theta<1$ and $k_q=k_p+(q-p)/n$. This uses $d_0=(j_*-f)/n$ in R5. We use the whole difference as a test **before** reflecting. Numerical constants cost their absolute values.

We spell out the passage through the physical matrices to avoid requiring any norm inequality for a change of the test. On the lattice write

$$
\Psi_q=\Psi_{q_*}+\sum_{q_*\leq l<q}\delta_l
$$

with the sum on the measurement sequence. Its terms have summable cell bounds as just proved. By M6, $\mathcal O_{q,K}$ is the matched mark applied to a bounded matrix plus a bounded constant. The physical difference is

$$
\mathcal O_{q+n,K}(A)-\mathcal O_{q,K}(A)
=\delta_q(B_{q+n}A)+\Psi_q((B_{q+n}-B_q)A)+c_{q,K}(A)\;,
$$

where $|c_{q,K}(A)|\leq C_p\theta^{k_q}\|A\|$. The identical formula holds at the last step with the elementary entry. Consequently every single field has an expansion whose **sum** of individual cell bounds is at most $C_{b',p}\|A\|$, and every increment has such a sum at most $C_{b',p}\theta^{k_q}\|A\|$.

Apply the mixed chessboard inequality of M2 to each term of a product using the separate subcell bounds. There are finitely many terms at each cutoff. The sum of the bounds factors over slots. In particular for any $m$ one may independently replace each entry $F_i$ by (1) or by any of the available physical fields with level $\geq q_*$, or by an increment at level $q_i$. If $J$ is the set of increment slots, then

$$
\left|\mathbb E_{K,T_s}\prod_{i=1}^m F_i(A_i,x_{i,K})\right|
\leq C_{m,\delta,p}^{\,m}\prod_{i=1}^m\|A_i\|\prod_{i\in J}\theta^{k_{q_i}}\;. \tag{4}
$$

All $m$ centres need only be mutually separated as above. The constants can depend on $m$ and the separation, and the threshold on $K$ may increase. **Nothing in (1) or (M14) changes with $m$.** Each application of the rooted induction for (4) needs only sixteen copies after shortening, irrespective of $m$. This is why the two-point calibration suffices for arbitrary orders.

Telescoping the product one slot at a time and summing the geometric series gives, for available $q\geq q_*$,

$$
\left|
\mathbb E_{K,T_s}\prod_i\mathcal O_K(A_i,x_{i,K})
-\mathbb E_{K,T_s}\prod_i\mathcal O_{q,K}(A_i,x_{i,K})
\right|
\leq C'_{m,\delta,p}\theta^{(q-p)/n}\prod_i\|A_i\|\;. \tag{5}
$$

The constants are uniform in the large period and in the cutoff residues. For (5) the individual number of available levels may depend on $K$. Only the first $q$ on the right is held fixed when removing the cutoff.

## 5. The Fixed-Resolution Limit Needed in (5)

For fixed $q$ the inverse matrix in (M14) for the family $V_q$ is a function of finitely many loop moments at volume $T_0$. Those moments converge on the full cutoff sequence. Here are the details concerning levels and placements.

First take all vertices in $\mathbb D^4$, $\mathbb D=u\mathbb Z[1/L]$, modulo the period. Use any common admissible level $q'$ sufficiently fine for the finitely many loops of a term in the expansion. Within a slot alternatives are **summed**, never required together. Different slots are disjoint. Divide both the numerator of the expectation of a product and each individual bare reference mean in (M8) by the corresponding W divisors at $q'$. The quotient is unchanged. The reference mean has a nonzero W limit at its original level by M4. The change to the finer level multiplies it by a number bounded away from zero and infinity at these fixed levels, by [I, `eq:step-factor-bound`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L550) and W, `eq:level-change`. W, `thm:main` gives existence at both levels, so the new limit is also nonzero. The same reasoning applies to the mixed $q,p$ calibration. The lower singular-value bound at fixed $q$ follows from (M10) with $q$ in place of $p$ and M6. At fixed $q$ the number of steps between closure and $f$ is bounded uniformly in $K$. Thus inversion is continuous here, with no extraction. This proves convergence on dense placements.

For general lattice translates of these same coordinate stencils we use the fixed-quotient equicontinuity argument of [I, lines 621–685](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L621). We detail its application. At fixed shapes and separated placements choose the straight terminal grid sufficiently fine for the desired quotient, W reference shapes, and all their short auxiliary polygons. Only finitely many classes and block ratios are needed. Work in any fixed compatible cutoff residue for these choices. In I, `eq:placed-word`, the quantity $A_{i,K}(C)$ for a translate by a microscopic lattice vector equals $A_{i,K}(C_0)$ exactly, by translating every reference polygon in `eq:short-polygons` and using Haar translation invariance of the reference expectations under lattice shifts. Thus on the translates in question the placed insertion is the original one divided by its W divisor. We may choose each oriented stencil member as its own representative for this translation argument.

The estimates of I, lines 663–679, apply on a compact window with positive separation. In their finite-grid approximation one first keeps sufficiently many of the last factors to make the earlier period errors small by the series $\sum_b C M^b e^{-cM^b}$. Restart sufficiently many further steps earlier so that the error for those retained factors and the divided product is small by `M:prop:wm-closed`. The divided short tests used in the ratios are bounded below by using a sufficiently fine fixed reference spacing as in I. The remaining approximants depend only on decisions on finitely many fixed grids. A common translation avoiding ties for the polygons and almost all auxiliary frames permits comparison of nearby placements. More explicitly, the excluded translation planes of I, lines 671–675, have measure zero for each frame. Fubini and a compact set of frames of measure $1-\epsilon$ give one translate and a neighbourhood with the same decisions on these frames. Choose that translate in $5\mathbb D^4$, hence a lattice translation at late cutoffs. On the excluded frames the uniform bounds on logarithmic ratios cost $O(\epsilon)$. The expectation and its reference normalisations are invariant under this translation. Use [I, `eq:rotation-source`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L683) to restore the bounded factor and divide by the convergent nonzero W reference means. This proves asymptotic equicontinuity. If necessary pass first to a residue subsequence as in I, line 621. Failure along the full sequence would persist on a subsequence with all the required residues fixed, contradicting the argument. Dense-placement convergence now supplies the unique continuous limit on the full sequence, including arbitrary lattice approximations.

For uniformity in growing volume use [I, `eq:fixed-cube-cell`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740) on differences of nearby lists. For sufficiently large $T_s$ they fit in a common fixed cell with a margin. The shortened reflected array on a fixed reference cube consists of finitely many separated lists, and its signed expansion tends to zero with the displacement by the preceding fixed-size estimate and cancellation. The pressure cost is bounded uniformly in the larger period. Finitely many smaller periods can be handled directly. Consequently on each compact separated set the fixed-$q$ limits converge locally uniformly along the **given** common subsequence of I, since on dense placements they are finite combinations of the prescribed native limits. This step requires no selection of a different subsequence for different correlation orders.

## 6. Conclusion and a Formula in Terms of the Manuscripts

Fix $m$ and a compact set off the diagonals. Make the right side of (5) small by choosing a **fixed** $q$, then remove the cutoff at that $q$ by Section 5. The uniform Cauchy criterion proves (2) and yields the explicit representation

$$
S^{(s)}_{A_1,\ldots,A_m}(x_1,\ldots,x_m)
=\lim_{l\to\infty}\lim_{K\to\infty}
\mathbb E_{K,T_s}\prod_{i=1}^m\mathcal O_{p+ln,K}(A_i,x_{i,K})\;. \tag{6}
$$

Every inner limit on the right is a finite linear combination of W functions with coefficients obtained from the same finite reference system. On general centres use their continuous translates. The approximation error is at most a constant times $\theta^l$. The uniformity in $s$ in (5) permits the common periodic volume limit by exactly the same Cauchy argument. It is also possible to replace levels independently in the different slots by summing their individual tails in (4).

For the connected function at any nonzero order the formula is

$$
S^{\rm conn}_{1,\ldots,m}
=\sum_{\mathcal P}(-1)^{|\mathcal P|-1}(|\mathcal P|-1)!
\prod_{B\in\mathcal P}S_B\;,
$$

with the sum over set partitions and $S_B$ the limit of the corresponding sublist. This polynomial identity commutes with both limits. Integration against smooth compactly supported tests on the separated domain follows by the uniform bound and convergence there, also for the lattice Riemann sums. The empty moment is one.

Permutation symmetry and translation invariance follow from the lattice integrals and approximation independence. For signed permutations use the equivariance of $J,V_q$ and the uniqueness in (M14). On a coordinate half-space or half-period use the actual reflected stencils, including the conjugation of coefficients. For any finite combination of distinct-point lists on the open side the matrices of reflected products are nonnegative at every sufficiently fine cutoff by Wilson reflection positivity. Products in each matrix entry have all their points distinct because the mirror separates the two lists. Entrywise limits preserve the inequality. Finally the positive lower covariance bound in M6 passes to (2) and then to the volume limit. This proves the theorem. $\square$

The all-order conclusion uses neither a uniform bound on the order of a Schwinger function nor a Gaussian factorisation of the interacting theory. The Gaussian calculation in M4 serves only to prove that one fixed finite calibration system distinguishes the quadratic fields.
