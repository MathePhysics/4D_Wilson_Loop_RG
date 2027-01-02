# Reusing the Measurement Coupling in Sections 12 and 13

Use [F, the factoriality manuscript](YM4_Factoriality/YM4_Factoriality.tex#L1796). Write $\mathcal H_N$ for the polynomial vacuum sector in a fixed ergodic Wilson space and $e_N$ for its projection. The goal is to prove that $e_N$ commutes with the time-zero multiplication algebra $\mathcal A$. By [F, the row lemma and the corollary on the physical space](YM4_Factoriality/YM4_Factoriality.tex#L1418), $\mathcal A$ has cyclic vector $\Omega=1$ and acts by multiplication on the whole space. Such commutation would give $e_N=1$ since $e_N\Omega=\Omega$.

The following argument keeps the calibrated Wilson calculation of F intact. Only the scalar inputs to the final measured computation are changed. The comparison uses the same microscopic configuration, before any stochastic reconstruction. No estimate of the norm of an expanding product of polynomial approximants occurs.

## 1. Where the scalar observations enter

| Part of F | Existing estimate used | Effect on the comparison |
| --- | --- | --- |
| [Two changes of path and frames](YM4_Factoriality/YM4_Factoriality.tex#L1883) | Gram inversions and polar factors give spatial frame data. Block estimates give time links and orthogonal links with error at most $b^{-1/4}$ off a negligible event. | Keep the old choices, even the discontinuous choices, whenever the perturbed scalar inputs agree. |
| [Lie algebra and component](YM4_Factoriality/YM4_Factoriality.tex#L1940) | After smoothing and estimating the normaliser, fixed invariant traces select the outer class. The resulting quotient links have error at most $j^{-1/5}$ off a negligible event. | Include every scalar supplying the component decisions. For a trivial outer group this part is absent. |
| [Ordinary transitions](YM4_Factoriality/YM4_Factoriality.tex#L2041) | For a jump $B\asymp i^\tau$ the error satisfies $e_{\rm next}\le B^{-1/4}e+O_D(i^{-D})$. | Choose the number of jumps in the original calculation before counting the inputs. |
| [Last noise](YM4_Factoriality/YM4_Factoriality.tex#L2066) | The two centres agree to $i^{-A-10}$ except with probability $i^{-2A-10}$. A common draw is possible with probability $1-i^{-A}$ there. | Use the original coupling, then enlarge the exceptional event to include changed inputs. |
| [Separated exceptions and exchange](YM4_Factoriality/YM4_Factoriality.tex#L2085) | The single-link probability on the calibration cube is amplified into a bound for every prescribed family of separated annuli. | The exchange only needs the enlarged flags, their locality and the implication that an unflagged observation copies the true quotient link. |

At a prescribed output index $i$ the preceding indices are $i+O(\log i)$, with the constant fixed by the desired one-link accuracy. For an output $e$ let $S_i(e)$ be the deterministic list of all scalar inputs it might consult. Include branch alternatives, paths of discrete comparisons, repeated score trials and the fixed enlargements in the local versions of F's transitions. Reuse a single input label whenever F reuses it. With all parameters now fixed there are constants $P,S$ such that
$$
         |S_i(e)|\le C i^P,\qquad
         \|\partial_x k_\alpha\|_1\le C i^S.                       \tag{1}
$$
Here $k_\alpha$ is the smooth noise density used for the scalar $\alpha$ in [F, line 2083](YM4_Factoriality/YM4_Factoriality.tex#L2083). Indeed the sites in a polynomial patch are polynomially numerous, with polynomially many trials and offsets at each site. The accumulated mesh ratio is polynomial. Count sites in the whole enlarged input patch once, rather than multiplying the branching counts through each step. Both powers may depend on $A$.

## 2. A replacement lemma for F

Take the unrounded scalar inputs $Y_\alpha$ of F in the units in which the smooth perturbations are added. Use F's perturbed calculation as the reference, taking its original error budget with spare powers. Let $Z_\alpha$ be other real scalar functions of the same microscopic sample at the designated times. They may include clipping and rounding. Require the same localisation and grid phases as in F's proof. Concretely, the combined input patches for one output and their private seeds must fit within the $O(i^{61})$ forward range in units of $a_i$ and the $i^{2500}$ reverse range after local sampling. Fixed factors are harmless with the spare margins there. Use local rules shared by translations of a cell, with separate independent seeds on disjoint inputs. A deterministic input has no seed.

On the calibration cube of side $2b a_i$, $b\asymp i^{400}$, define
$$
 d_\alpha=\mathbb E_{\rm cal}\left[
             \min\{1,\tfrac12\|k_\alpha'\|_1|Y_\alpha-Z_\alpha|\}
                              \right].
$$
The estimates below use upper limits in the cutoff if necessary, for each fixed $i$. Suppose
$$
                    \sup_e\sum_{\alpha\in S_i(e)}d_\alpha
                                  \le C i^{-A}.                     \tag{2}
$$
Then the measurement proposition of F holds with the new input list, provided it is available as a finite observation in the limit as in that proposition. Here $A$ only has to be chosen sufficiently large for the separated-exception step. A sufficient bound for (2) is
$$
           \sup_\alpha\|Y_\alpha-Z_\alpha\|_{L^1({\rm cal})}
                              \le C i^{-(A+P+S)} .                  \tag{3}
$$
One may replace (3) by agreement to $i^{-(A+P+S)}$ off events of probability $O(i^{-(A+P)})$. All counts in (1) and the required approximation in (3) are taken **after** fixing the original $A$. There is no requirement that one exponent work for every choice of jumps.

**Proof of the coupling.** Conditional on the microscopic input and all private variables defining the two lists, couple the two shifted densities $k_\alpha(x-Y_\alpha)$ and $k_\alpha(x-Z_\alpha)$ with their common part. Their probability of disagreement is their total variation distance in the convention half the first norm. Translation and integration of the derivative bound it by the integrand in $d_\alpha$. Draw independently for distinct scalar labels, once for each label on the entire array. This is essential when two links use the same reading. The coupling is implementable by first drawing the old perturbed input and then applying the conditional kernel to obtain the new one. The marginal law of the latter given the raw data is the product of the prescribed new shifts.

Keep the old latent coupling to the true reached history. To evaluate the new measured rule, use exactly the same **fresh-seed representation** of the old measured rule. In particular, a final noise coupled to the true field is first expressed in the measured frames as the draw of its stipulated law. One can disintegrate the seeds of a stochastic step given its input and observed output, using the product law of the individual draws. Equivalently, for the group-valued last step retain the actual displacement from the old measured centre, in the old measured coordinates, and use that displacement from the new measured centre. In F the measured displacements have their independent prescribed law given the microscopic input and the measured past. The new scalar coupling uses fresh seeds given the old scalars and raw data, independent of these displacements. Thus the measured noise sequence has the stipulated law for the new computation. No agreement of two posterior distributions of the true field has been assumed.

For the comparison with the true field use the **old** comparison rotations at every site even on altered inputs. The rotations used to express the new measured links in those frames must be chosen before the independent Haar site changes in [F, lines 2074–2078](YM4_Factoriality/YM4_Factoriality.tex#L2074). The latter absorb any such choice. Consequently the reported array has a law generated just from the new scalar list and the usual seeds, conditional on the microscopic input. The old latent data and all the flags remain unreported.

Set
$$
 B'_e=B_e\ \vee\
   \{\text{at least one perturbed input in }S_i(e)\text{ differs}\}.
$$
On $B'_e=0$ both computations use identical scalar values and identical measured seeds, so $D'_e=D_e=\pi V(e)$ in the common aligned description. This statement includes all the earlier nonlinear operations. There is no Lipschitz estimate across a discrete class decision. The single-link flag probability on the calibration cube is bounded by $C i^{-A}$ by (2). Add the old bad-plaquette flag as in F.

**Why the rest of the proof survives.** In the forward description the new flag is a local event of the original field and the coupled seeds. Disjoint enlarged patches use independent private variables conditional on that field. In the reverse description retain the same history and append the local kernels just defined. Total variation errors contract under this operation. Use the unchanged default convention that a failure of the copying identity sets the flag. A central site change of $V$ compensated by the inverse change in the auxiliary Haar frame leaves the microscopic history, both scalar lists and all the flags unchanged. These are precisely the locality, copying and symmetry properties used in [F, lines 2094–2104](YM4_Factoriality/YM4_Factoriality.tex#L2094).

For clarity take any $h$ specified separated candidate annuli of F. Each contains at most $C i^{20400}$ possible link and plaquette positions by enclosing it in a four-dimensional box of radius $i^{5100}$. After choosing one position in each, a fixed fraction $\theta h$ can be placed in the central parts of distinct calibration cells by averaging the grid origin. Apply F's mixed chessboard and pressure bound to these flags. The union cost is at most
$$
        (C i^{20400})^h
             \big[C i^{C_{\rm pr}}(C i^{-A})^{1/16}\big]^{\theta h}.
$$
For any fixed required $N_0$ it suffices to take $A/16>C_{\rm pr}+(20400+N_0+2)/\theta$. The constants of the geometry and pressure here precede the choice of $P,S$. The change to the reverse law costs a single $C e^{-c i^{60}}$ after the union. Thus we have F's bound $i^{-N_0 h}+C e^{-c i^{60}}$. In particular choose $N_0$ with slack for the factor $i^{2h}$ in the conditional redraw estimate.

The exchange [F, lines 2109–2132](YM4_Factoriality/YM4_Factoriality.tex#L2109) now uses $D',B'$ throughout. When imposing copying on all the affected positions, the observations there are again fixed by the reached array. The independent variables being redrawn include the scalar-coupling seeds, shared according to their original positions. They are part of the disjoint redraw regions, so the product disintegration and the bound $8i^{-2}$ on a recomputed failure are unchanged. The change of variables on a successful collar uses only the exact central symmetry and the reaching density. It leaves the same exponential error after all additions. Draw the target using the **new** conditional law of the reached links given $D'$ as in [F, lines 2134–2143](YM4_Factoriality/YM4_Factoriality.tex#L2134). This gives the asserted measurement estimate. In particular we never compare the two full displayed arrays by a union bound over all their positions. $\square$

## 3. The precise input needed from polynomials

Here is a sufficient assertion which would give global equality. For every sufficiently fine output level in a cofinal list, use $Z_\alpha$ satisfying (2), local as above. Take finite alphabets or continuity partitions after a further fine rounding within (2). Suppose their limiting time-zero outcome projections are row multipliers in local Wilson algebras and each such outcome $E$ satisfies
$$
                              E\Omega\in\mathcal H_N .              \tag{4}
$$
This is exact membership at the chosen levels. One can also start with a bounded local row multiplier whose vacuum column belongs to $\mathcal H_N$. Its spectral projections satisfy (4) by the same argument below. The finiteness, common time translations and passage from microscopic observations to the actual multiplication operators are the conditions used in F's corollary. If private seeds are used only after reading an outcome, integrate them out of the table. One must not turn an independent random variable into an additional physical degree of freedom.

Indeed each $E$ reduces $\mathcal H_N$. For every polynomial operator $D$ in a wedge spacelike separated from the localisation of $E$, one has $ED\Omega=DE\Omega\in\mathcal H_N$. These columns are total in $\mathcal H_N$ by [the wedge cyclicity argument](POLYNOMIAL_FACTORIALITY.md#3-a-single-projection-test-and-a-strictness-alternative). The same is true for the adjoint. The sector projection commutes with the heats by translation invariance. Thus it commutes with every finite table operator obtained from these multipliers and intervening heats.

One can now use either of two conclusions of F. The short proof is [F's corollary](YM4_Factoriality/YM4_Factoriality.tex#L1503) applied to the new measurements. The recovered bounded positive-clearance columns are weak limits of vectors in $\mathcal H_N$, hence belong to that closed subspace. Alternatively take any bounded raw row variable supported in a fixed spatial ball. Use the singleton-time reconstruction and the [compression argument](POLYNOMIAL_FACTORIALITY_LOCAL.md#1-compression-of-a-bounded-observation-on-the-raw-row). The resulting bounded table operators converge weakly to multiplication by its conditional expectation on $\mathcal F_0^c$. They all commute with $e_N$. These conditional expectations generate the continuous row algebra by the row density in F, or one may use the two-region tables converging to the bounded predictions in [F, lines 1513–1530](YM4_Factoriality/YM4_Factoriality.tex#L1513). Therefore $e_N$ commutes with $\mathcal A$ and $e_N=1$. The unique-vacuum argument in the first note gives equality of the global algebras.

## 4. What has and has not been substituted

For two actual time-zero multipliers $M_Y,M_Z$ on a common row law, the identity
$$
             \|(M_Y-M_Z)\Omega\|^2=\mathbb E|Y-Z|^2
$$
is exactly the right kind of estimate on that law. F needs the comparison on the calibration cube, with the appropriate localisation and shared microscopic inputs. In contrast, a real point-field approximation $A\Omega$ to $Y\Omega$ supplies a vector in the physical $L^2$ space. Multiplication by the function $A\Omega$ need not be $A$. Locality of $A$ does not assert locality of that multiplication operator on a microscopic row. Likewise bounded functional calculus of $A$ does not automatically preserve its vacuum-vector approximation to $Y$.

Even exact agreement on a separating vector needs a common ambient algebra for the usual uniqueness argument. For example take $\mathbb C^2\otimes\mathbb C^2$ in product order, $N=M_2\otimes1$ and $\Omega=(1,2,3,4)/\sqrt{30}$. The coefficient matrix has nonzero determinant, so $\Omega$ is cyclic and separating for $N$. The diagonal algebra is also cyclic on $\Omega$ and gives a multiplication representation with probabilities $|\Omega_i|^2$. Let $A$ exchange the two basis vectors of the first factor. Then $A\Omega=M_g\Omega$ for $g=(3,2,1/3,1/2)$, but $M_g\notin N$ and $M_g^2\Omega\ne A^2\Omega$. In the Wilson problem the [real-space membership test](POLYNOMIAL_FACTORIALITY_LOCAL.md#5-a-local-test-involving-only-real-vacuum-vectors) avoids this issue for a *known* local multiplier by using separation for the larger local algebra. It does not show that the multiplier constructed from an arbitrary column is local.

The [uniform packet estimate](POLYNOMIAL_UNIFORM_PACKETS.md) treats growing tables in a shrinking region at positive scaled clearance. It gives neither (2) with row variables satisfying (4) nor an estimate for a fixed physical region growing in scaled units. In particular an asymptotic estimate for bounded tables would not justify inserting a projection error on each of exponentially many sites. The comparison above locates the remaining task at the scalar inputs. The [raw row calculation](POLYNOMIAL_RAW_ROW_SUMS.md#7-a-lower-bound-for-replacing-fs-actual-inputs) gives an obstruction for scalar decisions based on finitely many smooth spatial sums of fixed microscopic stencils. The [marked estimate](POLYNOMIAL_BUFFERED_READINGS.md#4-what-the-estimate-gives-on-the-row-probability) gives arbitrary inverse-power accuracy for predictions at a positive time gap. For a [whole bounded table](POLYNOMIAL_TABLE_MARK.md), matching after the last chord integration gives a small absolute reflected error at gaps where even the centred signal is small. I have not proved (2) and (4) for the full polynomial algebra.
