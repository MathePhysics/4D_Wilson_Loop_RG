# From Small Loops to the Interacting Local Fields

We continue [the colour and shape argument](SHRINKING_LOOPS_INVARIANTS.md) and [the calculation through closure](SHRINKING_LOOPS_GAUSSIAN.md). The target is now **fixed physical separation**. The number of subsequent integrations is unbounded. A Gaussian limit at a fixed number of loop lengths would not by itself suffice.

Write $D$ for the maximal weight and $s_D=\dim\mathscr P_D$ including one, with the conventions of [J1](POLYNOMIAL_JETS.md#j1-local-labels). Use the finite list selected in L4 and put $r_*$ equal to the largest number of switches. Fix $N_*\geq\max(D+1,r_*+1)$ also meeting Lemma F of [the general step](POLYNOMIAL_GENERAL_STEP.md). All changes of norm and the controls of J5 below are used for this comparison. They do not change the original action or prescribe any extra physical field. The Hamiltonian or the existence of unsmeared time-zero operators is not used.

## L10 Why One Must Match the Wick Coefficients

Use the logarithm of the source at a single isolated root. For a polynomial $P$ in the scaled linear tree coordinates put
$$
\mathcal Q P(a)= R_{\le D}\,\mathbb E_{\Sigma}P(\mathsf P\mathcal S a+\phi)\;,
$$
where $\phi$ has the covariance $\Sigma$ of L7 and $\mathsf P\mathcal S$ is the sampled tree map of J3. This is the finite reading defined before Proposition L. It is a polynomial identity between contractions, so no Gaussian measure on a space of infinite-norm potentials is required. In (U1) of [the scaled step](POLYNOMIAL_UV_RANK.md#u1-a-scaled-one-step-estimate) write $\mathcal L P(v)=\mathbb E_Z P(Bv+Z)$ for the leading map without the controls. Then
$$
\mathcal Q\mathcal L P=\mathcal D\mathcal Q P\;,\qquad
(\mathcal D p)_w=M^{-w}p_w\;. \tag{L11}
$$
In fact the summed covariance is exactly (L7), and (J3) gives the indicated power on every remaining leg. Higher weights do not feed into lower weights after this reading.

The leading scaled contribution of (G1) for a homogeneous controlling vector $u$ is
$$
\langle u(v),K_0 v\rangle-\operatorname{div}u(v)\;.
$$
Its $\mathcal Q$ reading is zero. To check the possible gauge term take $v=\mathcal S a+\phi$ before passage to tree coordinates, using a transverse Gaussian on the cover. The deterministic part is killed by $K_0$ by Lemma J. Contract $K_0\phi$ with $u$. Its covariance with $\phi$ is the orthogonal projection onto the transverse subspace. The complementary gradient projection makes no contribution because the leading homogeneous vector, expressed on the original links, depends on linear tree coordinates and is invariant under adding a gradient. More explicitly its derivative kills gradient inputs, so its trace after the transverse projection is its full divergence. Derivatives of the endpoint transports do not enter this homogeneous degree. This argument works coefficientwise against every polynomial direction, with finite supports before using exponential summation. Thus the divergence in the exact zero integral is essential to (L11).

Use coordinates consisting of $\mathcal Q P$ and the stable tensors $(1-J_l\pi_l)\widehat a_l$ of J4–J5, where $P=\sum \widehat a_l[v^{\otimes l}]$. This change is bounded and invertible. In decreasing order of $l$ the Wick reading adds to $\pi_l\widehat a_l$ only contractions of higher coefficients, which are bounded into the **finite-dimensional** target. On the kernel of $\mathcal Q$ the leading adjusted step is triangular in this same order, with controlled diagonal $L_l|_{F_l}+U_l$ of Proposition J. In particular it is unnecessary to bound a contraction from one full tensor space back to the same exponent of another full tensor space.

Choose $a_1=M^{-D-1/4}$ and $b_1=M^{D+1/8}$, as in [the derivative estimates](POLYNOMIAL_DERIVATIVES.md). Put $\theta=a_1 b_1<1$. On any last interval of $\lceil A_0\log q\rceil$ ordinary steps starting at $q$ and going towards coarser grids, use the fixed units $g=X_{K,q}^{-1/2}$. The bound on strength increments gives $x g^2=1+O(g^2\log q)$ there. The leading matrices satisfy (L11) at the common reference. Exponentially small truncation errors are included as in S2. The scaled norm uses the finite tensors and $g^{N_*}\|F\|_{\rm lev}$. The latter obeys (G3) with the same small coefficient, since $g^{N_*}\|a_l\|\leq\|\widehat a_l\|$. Choose decreasing weights in the triangular order of the stable tensors, then a small multiplier of the full level norm, exactly as in G3. For the leading matrix the physical row has **zero** dependence on the remaining coordinates. Hence an arbitrarily large fixed initial slope is permitted. One first bounds the finite physical-to-remainder source and chooses a slope ball invariant with strict slack using $a_1 b_1<1$. Then take $q$ large enough to absorb the errors $O(q^{-\eta})$ of U1 on that ball. This gives (G5)–(G6) in the scaled units with $\mathcal Q$ as physical reading. All norms on the fixed finite physical space are equivalent.

We specify the extension of U1 to the loop starting section to avoid assuming its transversality in the *unscaled* norm. At $q$ take $s_D$ real columns from (L2), their real and imaginary parts and one, which have independent limiting $\mathcal Q$ readings by Proposition L and L4. They have a bounded $\mathcal B$ norm and a uniformly bounded inverse reading matrix there. Their initial unscaled norm and per-period comparison loss are at most a fixed power of $q$, by L6 and R6. On the small auxiliary quotients of U1, of side comparable to $(\log q)^2$ in the grid of a step, the earlier discrepancies at that step cost $\exp(-c(\log q)^2+C_{A_0}\log q)$ in units of the scaled input. Indeed prior to the first step use the closure estimate of R6. Up to any subsequent step for which the scaled inverse estimates have already been established, normalising a scaled section at this step requires at most $b_1^{\lceil A_0\log q\rceil}$ in the preceding physical coordinates. Passing to unscaled norms loses at most $g^{-N_*}$. Apply (R5) through that interval and use the growing earlier period counts. All these prefactors are powers of $q$. The proof of U1 now applies to this very step. In particular its finite interpolation argument uses only the rooted norm and the single discrepancy estimate, with the same power loss. Induction proves the estimates on the whole interval without an a priori inverse bound beyond the step being reached. A second starting section is the finite polynomial $J_{\rm aux}$ of G5, multiplying an initial degree-$l$ direction by $g^{-l}$. The matrix of its $\mathcal Q$ readings is triangular with identity diagonal and bounded inverse, and the same induction applies.

## L11 Returning to the Ordinary Units

Take $k_0=\lceil A_0\log q\rceil$ and $q'=q-nk_0$. At $q'$ the two **normalised** sections of L10 differ in scaled norm by at most $C\theta^{k_0}$, by the last assertion of the slope calculation in G3. Use here and in the ordinary calculation the same unscaled linear controls, merely expressed in different units. In particular the propagated span of the polynomial section is the one obtained without using any rescaling.

Normalise that polynomial section by its ordinary $\pi$ reading at $q'$. It has bounded full unscaled norm by G3 and G5. Its scaled $\mathcal Q$ readings thus have bounded norm too. At those same $\mathcal Q$ readings take the loop section. Its distance from the polynomial section in the **unscaled** norm is at most
$$
C g^{-N_*}\theta^{k_0}=o(1)\;,
$$
by taking $A_0$ large at fixed $N_*$. Therefore the ordinary $\pi$ reading matrix of these loop columns differs from the identity by $o(1)$. Invert it and keep the resulting section. Its coefficients on the original alternatives cost at most $q^{C_D}$ in the dimensionless divided loops, since all losses on this interval are bounded by fixed powers of $g^{-1}$ and $b_1^{k_0}$. This proves transversality in the ordinary units. The initial slope at $q'$ may be taken in the slightly enlarged ball for the polynomial section in G3.

Fix a sufficiently fine comparison end $f$ with the same residue. Take $q'$ above $f$. Write $k=(q-f)/n$. Propagating the section from $q'$ to $f$ uses the ordinary inverse estimate $b_1$ per step. We obtain the following statement at each sufficiently late microscopic cutoff.

* In the span of one and the fixed finite list of loops at size $h_q$ one can prescribe **any** end reading at $f$.
* The sum of the absolute coefficients needed for a unit reading is at most $C q^{C_D} b_1^k$ in units of the loops divided by their cover factors at $q$.

The numerical powers can be large. Their only role is to be subexponential in $k$ apart from the displayed $b_1^k$. We have not sent $q$ and $K$ to infinity along a tuned diagonal.

The following conventions make this statement independent of the dividing numbers used in its proof. For each member $C$ of the finite list put
$$
W_{q,K}(C)=\frac{\chi_\pi(U(h_q C))}
{\mathbb E_{K,T_0}\chi_\pi(U(h_q C))}\;,\qquad T_0=2u\;.
$$
Use its real and imaginary parts as two columns, retaining just one constant. By (M7) of [the matching argument](POLYNOMIAL_MATCHING.md), the reference mean divided by the cover divisor at $q$ tends to one in the successive limits. This uses a fixed slot count. Hence this choice changes the preceding bound by a fixed factor. These ratios have continuum mixed moments at each fixed sufficiently large $q$ for separated placements. In the range of W this follows by cancelling the original W divisor, whose divided reference mean has a nonzero limit by M4. For other simple finite templates the same assertion with the reference division follows from [W1 of the mixed argument](POLYNOMIAL_WILSON_MIXED.md), **before** the comparison with W's line and corner factors. More explicitly, on each fixed compatible quotient the auxiliary divided values have full cutoff limits by restart and S5. The ratios of auxiliary divisors on two fixed periods have limits too. The tail of the difference of their logs before $l$ final steps costs $C_q\sum_{a\ge l} M^a e^{-c M^a\ell}$ by I, lines 3397–3405, where $\ell$ is the shorter terminal period in grid units. At each of the finitely many remaining steps approximate the two factors by a restart still further back, then use S5 at fixed grids. The reference divided mean is nonzero by the preceding bound and the period estimate. The same proof works after refining the closure to a common fixed grid. This argument requires the open estimates for the chosen representation and the stated separated geometry. It does not invoke W for a contour outside W's shape condition.

## L12 A Projection Estimate on the Original Probability

We state the estimate in a form allowing an arbitrary number of observations. Let $W_{q,K}$ now be the entire real column in L11, including one. Write $W_{q,K}(\lambda)$ for a linear combination with coefficient vector $\lambda$. Let $F_K(v)$ be the full physical polynomial column for weights through $D$, using the compatible finite choices in U5 of [the rank argument](POLYNOMIAL_UV_RANK.md). For a single level this can instead be the common-$D$ test basis, including all its lower components. The two columns differ by bounded matrices with bounded inverses at late cutoffs, by U5. A fixed invertible tensor convention of [O4](POLYNOMIAL_ROTATIONS.md#o4-the-tensor-convention) can equally be used.

Use the physical reading map at $f$ on this polynomial column, and denote it by $P_{K,f}$. It is bounded with bounded inverse. This is immediate for the original calibration by (E4) on its unit-reading section and boundedness of the exterior tests there. Here are details if a higher Taylor order, a finer comparison grid, or a different admissible set of estimates was chosen for L10. One may choose all comparison parameters including $N_*$ before the finite physical calibration. Alternatively, on the same scalar history take a common finer end $f$. Apply the new tests of E4 to the old calibrated column. Each such expectation is bounded by the time-buffer estimate of the all-insertion theorem with an exterior test of bounded supremum and the old aligned cell bounds. This bounds the numerical map into the new physical coordinates, using the new unit-reading section and its uniformly invertible test matrix. Apply the old tests to the newly normalised column for the reverse inequality. The same argument as U5 applies because both changes of basis act on the same microscopic span. This justifies the freedom in the estimates, including an increase of $N_*$. Take $f$ large enough for all the fixed mark supports. The earlier graph at $q$ then uses the common feedback in this comparison for the two spans.

Define the linear map $P_{q,K}$ from the loop column to the target polynomial coordinates by matching the **cover** readings at $f$ using $P_{K,f}^{-1}$. Before grid $q$ compute the isolated loop by open integration, without adding null terms. From $q$ on use the same linear comparison rule on both its closed mark and the polynomial. The finite-volume prescription for the actual lattice observables is unchanged, by (G1). We need the following two estimates, using the sum of the absolute values for $|\lambda|$.
$$
\begin{aligned}
& P_{q,K}\text{ has a right inverse of norm at most } C q^{C_D} b_1^k\;,\\
&\mathfrak n_{K,T,b}\big(W_{q,K}(\lambda)-F_K(P_{q,K}\lambda)\big)
\leq C_b a_1^k|\lambda|\;.
\end{aligned}\tag{L12}
$$
The second assertion holds in each fixed cell with a positive margin as in [Section 3 of the quadratic note](POLYNOMIAL_CONTINUUM_LIMIT.md#section-3-moving-a-test-inside-its-cell), for $q$ sufficiently large and late $K$, uniformly in $T=2uL^s$, $s\ge0$, with $T\ge2b$. Constant multiples of a norm bound also apply separately to a finite sum of real and imaginary parts. The first assertion is L11. We give the proof of the sharper exponent $a_1^k$ in the second. The distinction from $(a_1 b_1)^k$ is essential.

At the closure grid the actual loop per unit coefficient has bounded unscaled rooted norm by R6 and (M7). Decompose it relative to the graph of the **microscopic polynomial family at that grid**. Its initial error is at most $C|\lambda|$. After matching the end physical coordinate, the difference has zero end reading. At $d$ steps above the end the component perpendicular to the chosen section in the sense of $1-S\pi$ is bounded by $C a_1^{k-d}|\lambda|$. Solve the coordinate difference backwards from zero. Its norm is at most
$$
C|\lambda| a_1^{k-d}\sum_{l\ge0}(a_1 b_1)^l
\leq C'|\lambda| a_1^{k-d}\;,
$$
using (G5)–(G6). The aligned polynomial at $q$ is the difference between the original loop and this error. Its norm there is consequently bounded by $C|\lambda|$, even though the coefficient matrix in the opposite direction may be large. At still finer grids the polynomial uses its original inverse bound $b_1$ per step. The estimates fit the normalising units $C R^d a_1^k|\lambda|$ of R5 with any sufficiently large fixed $R$.

Place the **difference** inside each reflected cell. If $b$ requires a finer end than $f$, stop at a fixed grid $f+nd_0$ where all centres are retained and separations are large, using the preceding bound up to that grid. In evaluating the product, each slot before closure can use the polynomial or the loop, never their product in that cell. For a selection with both types in different cells, apply [W2 of the mixed argument](POLYNOMIAL_WILSON_MIXED.md) through $q$. In this use the path-to-point and path-to-path distances at grid $q$ are at least $c_b M^k$ for large $q$. The number of closing slots per path is bounded. Before closure the coefficient of any connected term joining different centres has the exponential of that distance by (A2) and the bin-packing argument there. On closing each bounded cycle these errors and the individual period discrepancies are bounded by $\exp(C_D(1+k)-c_b M^k)|\lambda|^{|J|}$ for the selected slot set $J$, with the fixed cell count absorbed into the constants. The individual factors for a loop are the same regardless of the other selections, so the alternating sum is the difference of the two singles in the marked logarithm at $q$. This use of multilinearity is in one source parameter per cell. The large pre-closure coefficients are covered by the just-proved polynomial bound at $q$ and its earlier inverse bound. The estimates also cover independent reflected control choices since the kernels are symmetric.

Apply R5 and G4 after this joining grid. At fixed terminal counts the integral divided by the actual unmarked mass is bounded in the indicated units. The root on the short array of sixteen copies gives $C_b a_1^k|\lambda|$, and shortening in (M4) bounds the original cell quantity by a further fixed factor. A subcell can be selected independently for each placement. This proves (L12). Note that $P_{q,K}$ is not a physical calibration matrix, and separate convergence of its entries will not be assumed.

## L13 Choosing the Coefficients with Fixed Continuum Tests

We now eliminate $P_{q,K}$, $X_{K,q}$, and all cutoff-dependent choices. Take fixed tests $Y_1,\ldots,Y_{s_D}$ on $T_0$, supported a fixed positive distance from zero. We may include the constant. Require the real matrix
$$
H_{ab}=\lim_{K\to\infty}
\mathbb E_{K,T_0}\big[Y_{a,K}\,F_K(e_b,0)\big]
$$
to be invertible, where $e_b$ is a basis of the full filtered label space. Reflected polynomial tests at the time chosen in U5 suffice, including one for the constant. Indeed the Schur complement of the constant is positive definite. Use a separation on the native grid. We show below that $Y$ can also be chosen to consist entirely of fixed loop tests. Put
$$
A_q(a,\alpha)=\lim_{K\to\infty}
\mathbb E_{K,T_0}\big[Y_{a,K}\,W_{q,K,\alpha}(0)\big]\;.
$$
The limits here exist by the mixed argument, or by the loop limits if $Y$ consists of loops. Use full moments, so the identity direction is included. The supports of $Y$ may be taken in one small ball away from the origin, with alternatives permitted. The cell bounds on $Y$ are finite. For a fixed loop test one can use the shortening to a fixed array and its separated Wilson bound. For a finite union of alternatives choose their common ball first.

Write $A_{q,K}$ and $H_K$ for these matrices before taking the limits. By (L12) and the mixed chessboard inequality in two separated cells,
$$
\|A_{q,K}-H_K P_{q,K}\|\leq C a_1^k\;. \tag{L13}
$$
The constants may depend on the tests. To see that $A_q$ has full row rank, multiply (L13) by a right inverse from (L12). The error is $O(q^{C_D}(a_1 b_1)^k)=o(1)$ while $H_K$ has bounded inverse. Thus for large $q$ the least of the $s_D$ singular values is at least $c q^{-C_D} b_1^{-k}$, also after $K\to\infty$.

For $v\in\mathscr P_D$ use the **numerical**, cutoff-independent vector
$$
\lambda_q(v)=A_q^t(A_q A_q^t)^{-1}H v\;. \tag{L14}
$$
It is bounded by $C q^{C_D} b_1^k |v|$. Substitution in (L13) and $A_q\lambda_q=Hv$ give
$$
\limsup_{K\to\infty}|P_{q,K}\lambda_q(v)-v|
\leq C a_1^k |\lambda_q(v)|\;.
$$
Here $q$ is held fixed in the cutoff limit. In particular no uniform modulus of convergence of $A_{q,K}$ in $q$ is used. The fixed physical polynomial column has bounded individual cell quantities at each fixed separation. Thus in any separated product the replacement of $F_K(v)$ by $W_{q,K}(\lambda_q(v))$ costs $C q^{C_D}(a_1 b_1)^k |v|$ in successive upper limits. More explicitly expand the latter insertion as $F_K(v)$ plus the matched difference in (L12) and the physical polynomial with parameter $P_{q,K}\lambda_q(v)-v$. Apply the mixed cell estimate to the finite expansion, using a subcell about each centre. This justifies the claim without requiring an estimate of a sum by the norm of a bare character. The error is uniform over all $T_s\geq T_0$ and compact separated sets once the level is sufficiently fine.

**Selecting tests made only of loops.** Start with the reflected polynomial tests above. By the full row rank of $A_{q_0}$ for one large fixed $q_0$ there is a selection of $s_D$ columns whose pairings with those tests form an invertible square matrix. Reflect and translate those columns instead to form new tests in the ball of the old witnesses. The reflection through the halfway plane is an involution of the physical law, so the new pairing matrix with the original polynomial column is the transpose of the previous square matrix. Take the displacement in the native group, with lattice reflections at late cutoffs. This gives the required invertible $H$. The coefficient formula (L14) for these $Y$ uses **only loop correlations** except for the fixed matrix specifying which previously normalised field is wanted. One may instead label the fields by their responses to these witnesses, in which case the fixed response vector is the prescribed label itself.

There is also a selection criterion using only loop data. For each candidate finite set of separated witnesses take $A_q$ as above. The condition
$$
\liminf_{q\to\infty} M^{(D+3/16)k}\sigma_{\min}(A_q)>0
$$
holds for the successful tests by the preceding lower bound. Conversely if $H$ is singular take a unit left null vector. At fixed $q$ the matrices $P_{q,K}$ are bounded uniformly in late $K$ by the rooted finite number of steps from $q$ to $f$ and the fixed inverse on the polynomial column. Equation (L13) gives $\sigma_{\min}(A_q)\leq C a_1^k$, contradicting the criterion. This is an existence and identification criterion, not a cutoff at which finitely many floating-point singular values certify the result.

The argument treats every finite degree with one finite menu of loop templates. A scalar constant in a linear combination can always be written as the character of the trivial representation. It is convenient to treat it as the empty Wilson list.

## L14 Two Ways of Avoiding a Circular Definition

**The finite-dimensional space from Wilson functions alone.** For the fixed collection of templates at weight bound $D$, choose fixed loop witnesses by the singular-value criterion of L13. This selects a test system without evaluating a point field. The criterion is nonempty by the existence proof there. For each column of $1_{s_D}$ use that column as the target in place of $H v$ in (L14). These $s_D$ limits form the dual basis to the chosen tests and span exactly the previously constructed local field space, including the identity. More precisely, write
$$
k=(q-f)/n\;,\qquad
|\lambda_q|\leq C M^{(D+3/16)k}\;.
$$
In this class a sequence of linear combinations of the template loops has a limit in all fixed separated products if and only if its $s_D$ reference responses have limits, where the test products are included in the assertion. Its limiting field is uniquely determined by those numbers. Indeed let $u_q=A_q\lambda_q$. In successive cutoff upper limits, (L12)–(L13) approximate this combination by $F_K(H^{-1}u_q)$ with error at most $C M^{-k/16}$ in the fixed cell bounds, since $a_1=M^{-D-1/4}$. The finite matrix comparison is made at each fixed $q$ before taking $q\to\infty$. If $u_q$ converges, the associated parameters stay bounded, so expansion in separate cells gives the assertion jointly at every order. Conversely the reference responses are themselves allowed separated correlations. All response vectors are realised by the minimum-norm inverses and their smaller growth bound from L13. The statement identifies the space in this class of **templates and growth**, without asserting a classification of arbitrary singular loop sequences. Apply it separately at each integer $D$ to identify the dimension filtration.

**Reproducing the original exterior convention directly.** One may want a named polynomial in a prescribed finite convention without first calculating any mixed moment of that polynomial. For the test choice (2) in [the all-insertion theorem](POLYNOMIAL_ALL_INSERTIONS.md) take the same exterior map $\mathcal C_{D,K}$, with its averaging, acting on the individual lattice loops. Its target vector for a homogeneous label $p$ is the prescribed $h_{f_D}^{-D}(p+L_D p)$, with $L_D=0$ in the unadjusted convention. In a different fixed tensor convention use linearity on the corresponding choices. Set
$$
A^{\rm ext}_q=\lim_{K\to\infty}\mathcal C_{D,K} W_{q,K}\;.
$$
These measurements involve only the original measure, the loops and the bounded exterior tests, with no polynomial at the central position.

To verify existence, fix $q$ large relative to $f_D$. The loop lies in the free central part of the reference period. Push the divided word to grid $q$. At that grid integrate its coefficient against the conditional exterior function obtained by the remaining fixed number of transitions to $f_D$. This function is uniformly bounded at fixed $f_D$ by the last chord bound in [E1](POLYNOMIAL_EXTERIOR_TESTS.md#e1-the-physical-conditional-functional). The unmarked normalising value has a positive lower bound there. The restart comparison for open lists at the fixed grid $q$ costs at most $C_{q,f_D}\rho^l$ for a restart $l$ steps earlier, by bounded terminal degree and the lower mass bound of [I, lines 3394–3405](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3394). At finite $l$ all the involved laws and kernels converge by S5, including the final prescribed chord values. For the reference division use the same period comparison as in L11 between the fixed small test cube and $T_0$. Both periods have sufficiently many bonds at $q$ when $q$ is large. Thus the stated limit exists.

Apply (L12) at this fixed reference period, using a subcell with $2b$ smaller than the period. The estimate for any fixed such period follows by the identical pressure telescoping of M2, starting at the smaller side. In particular a fixed negative period exponent costs just a finite number of additional pressure comparisons. The norm of an exterior functional on the error is bounded by the same right hand side times a constant. For each normal take the test in the opposite half-period, use its uniform Hilbert–Schmidt bound, and use the three remaining cell reflections and the empty buffers for the central slab as in the proof of (6) of the all-insertion theorem. Hence (L13) holds with these tests and the known target coordinates. The same minimum-norm formula with $A^{\rm ext}_q$ and the prescribed target recovers (2) directly. The scalar and exterior choices determine the finite normalisation, as they must. A specification of a basis is necessary since an invertible fixed mixing of fields leaves the underlying Wilson data unchanged.

## L15 A Different Earlier Choice of Auxiliary Block

For the preceding proof one may fix the detecting representation before the block size, exactly as for any fixed Wilson representation in [I, line 2418](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2418). This is possible because Lemma 1 chooses it using only the given group. We record how the conclusion about polynomial **correlations** applies also if a previously chosen block was designed only for the scalar proof.

Choose an admissible comparison construction for $\pi$ on the same original measure. For one old field of weight $\le D$ its fixed microscopic stencil coefficients cost at most $C L^{K(D+1/8)}$ by (3) of the all-insertion proof with the rates of [D1](POLYNOMIAL_DERIVATIVES.md). The comparison construction uses its own $M=L^n$ with the same bounds in physical mesh units. Apply its exterior test in one fixed normal direction to the old microscopic field. These responses are bounded, by the old aligned cell estimate with a margin and the transfer bound on the new exterior observations on the fixed test period. If the preliminary ratios use different residue conventions there are only finitely many microscopic stencils. The new test matrix for the new full column has uniformly bounded inverse. Subtract the combination of the new column with those same test values at the given cutoff. The difference satisfies precisely D1, since its coefficients have the same growth and its support is still a fixed stencil. It therefore tends to zero in separated products. Extract a common subsequence of the bounded numerical matrices for the countable filtered bases. The two sets of point functions on each fixed period already have **full** cutoff limits, so the resulting fixed change of labels identifies their moments at all orders. The nondegeneracy of the two bases makes the change invertible. This argument proves the same spanning assertion for an earlier choice without requiring numerical bare matrices from different constructions to be identical.

## L16 A Square Matrix with One Row per Physical Test

There is an economical version of L11–L14. Take the one layout of L4a and, for each of its $s_D-1$ chosen groups of switches, take the alternating difference of **undressed characters divided by the same reference number $m_{K,q}$** of L9a. Use the selected real or imaginary component and include the constant one. Write $V_{q,K}$ for this column of length $s_D$. At the continuum level, when the templates are native, the entry for a group of $r$ switches is the selected part of
$$
\frac{\sum_{\sigma\in\{0,1\}^r}(-1)^{r-|\sigma|}\,w(C_\sigma[q,x_q])}
     {W^{(0)}(C_0[q,0])}\;.
$$
Here $w$ carries W's own divisor, $C_0$ has every switch at zero, and the numerator changes only the prescribed group. This formula follows by exact equality of the divisors at every cutoff. All the contours occurring in it are mutually exclusive alternatives.

Multiply each nonconstant entry by $g^{-r}$ for the intermediate proof. Proposition L and L9a give an invertible limiting $\mathcal Q$ matrix on these very columns, by the selection in L4a. Repeat L10–L12 with these entries as the starting basis. Unscaling at the start costs at most $C q^{C_D}$, and the cost of a raw column is bounded by the sum of the fixed $2^r$ individual bounds. Therefore both estimates of (L12) hold for $V_{q,K}$ in place of the longer list. The right inverse is now an inverse. In the notation of L13 this gives a square $A_q$ and the coefficient vector becomes $A_q^{-1}H v$.

One may take the entire column of witnesses to be the reflected translate of $V_{q_0}$ at a sufficiently fine **fixed** $q_0$. Indeed the preceding lower bound first with reflected polynomial witnesses gives an invertible square pairing. Interchanging the two sides of the reflection transposes that matrix. With the loop witnesses now fixed all later $A_q$ for large $q$ are invertible. In particular the loop-only data determine a response basis with a single inverse of order $s_D$ at each measurement level. To take the arbitrary-order limit only this one-site matrix is required, irrespective of the number of other insertions.
