# Proof Dependencies, Parameter Choices, and Checks

The result to check is [(1) of the general proof](POLYNOMIAL_ALL_INSERTIONS.md), with the field in (2). It covers **every invariant polynomial** of finite degree in the curvature and its ordered covariant derivatives, and products of **every finite order**. The proof uses the four manuscripts as mathematical inputs. The argument in these Markdown files is a research derivation. No independent referee or formal proof has checked it. The [finite checks](POLYNOMIAL_CHECKS.md) concern algebraic identities and sample inequalities only.

## 1. Source Boundary

The source files were read in the working directory, with the following SHA-256 prefixes.

| Name | Source | Prefix | Principal use |
|---|---|---|---|
| C | [Core](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617) | `b2e580000650` | The native effective densities, regular terms, elementary operations and the input estimates of W and S |
| S | [Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5537) | `f90db4af640e` | Comparison of the stopped real exponents with the two trivial constants removed, and [the stopping plaquette bound](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L89) |
| W | [Wilson Loops](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84) | `1bf5cbc5a99f` | The physical measure and tuning, [shared parameters](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3880), [summability](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4259), and the actual contour normalisations |
| I | [Infinite Volume](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1654) | `996397d8c7d1` | The straight and inclined kernels, [absolute integration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2928), [scalar iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3067), [pressure](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3477), and the comparison and reflection arguments |

The main proof uses the native construction to detect a scalar coordinate of the straight construction of I. The two block maps need not agree. The quantity compared between them is the log of a ratio of actual **unnormalised** Wilson integrals at the same cutoff and bare coupling. No identification of a stopped link of one map with the stopped link of the other is made.

## 2. Proof Order and Assumptions

### Fixed-Cutoff Formulae

Use Section 1 of [the main note](RENORMALISED_POLYNOMIALS.md) and [J1](POLYNOMIAL_JETS.md#j1-local-labels). The reduction on formal solutions is a choice of normal insertions modulo the Bianchi and field-equation identities. The latter have the exact finite Haar derivative representative (J1). Thus, for instance, a gauge-invariant polynomial divisible by the field equations is accounted for even when its separated normal insertion vanishes. This is a prescription for redundant operators. It is not the assertion that the naive microscopic product of two equation operators vanishes.

### The Common Unmarked Limit

Read [M1](POLYNOMIAL_MATCHING.md#m1-the-strength-at-a-fine-physical-grid) before [S1–S5](POLYNOMIAL_SCALAR_LIMIT.md). The needed accuracy is stronger than a bounded error in pressure. S1 uses a common terminal set on the two native grids. The $O(j^{-2})$ error is an oscillation bound in the cutoff for **each fixed $j$**, estimated as $j$ grows. S3 controls the change of the nonclassical action and the finite quotient corrections with changing strength. The derivative in S4 is taken at fixed lower lists and only then combined with those estimates. S5 gives total variation on any fixed sufficiently fine retained grid. This result does not follow by applying I's comparison at equal coefficients to two different cutoffs.

### One Mark and a Finite Family

Use [R1, R2 and R5](POLYNOMIAL_ROOTED_RG.md) for the anchored logarithm, actual failure coefficient and the discrepancy calculation. The fourth-power gain in R3 is the special quadratic argument. It is replaced for higher weights by [J2–J5](POLYNOMIAL_JETS.md), [G1–G5](POLYNOMIAL_GENERAL_STEP.md) and [E1–E4](POLYNOMIAL_EXTERIOR_TESTS.md). The elementary linear-span argument in E3 is used also at finite microscopic depth in G5. It involves only the polynomial Maxwell equation from J1. The numerical choices of exterior conditions in the rest of E3 come afterwards.

All estimates on a folded remainder are returned to the full real integrand on failure sets by the labelled substitution. Taking a ratio of marked to unmarked coefficients for a nonempty failure set would not have this property. The zero additions of G1 are actual final-noise derivatives. The logarithmic coefficient of a single source changes conditionally on the observed link. Only a full integral in which the differentiated links are free is unchanged. This explains the separation condition in each use of (G6).

### Passage to the Limit

Use [M2](POLYNOMIAL_MATCHING.md#m2-a-bound-after-shortening-the-periods) and [the independent subcell inequality](POLYNOMIAL_CONTINUUM_LIMIT.md#section-3-moving-a-test-inside-its-cell). No other conclusion of the quadratic proof, and no small-square limit, is needed for existence of the general limit. First on native centres replace the microscopic marks by marks measured on a common fixed retained grid. At that grid take the cutoff limit and then increase the retained index. A motion by a digit of the common lattice is estimated by a test normal to that motion, using a reference slab wider than half the reference period. The exterior fits in the opposite half-period. This permits the Hilbert–Schmidt bound for the exterior kernel. Summation over digits gives unrestricted positions. The independent reflected bounds are always for one cell content at a time. This is why the prescription for a single polynomial is fixed before the number of observations is specified.

### Recovery from Wilson Loops

[The shrinking-loop theorem](SHRINKING_LOOPS.md) depends on the general construction and the one-step bounds, not conversely. It uses one irreducible representation of the given group fixed before choosing the open block. [L15](SHRINKING_LOOPS_MATCHING.md#l15-a-different-earlier-choice-of-auxiliary-block) explains how to recover a previous finite prescription as well. [The algebraic part](SHRINKING_LOOPS_INVARIANTS.md) needs the contractions furnished by the Gaussian calculation in [L6–L9](SHRINKING_LOOPS_GAUSSIAN.md), since trace words without contractions are not assumed to span all invariants. The physical matching in [L10–L14](SHRINKING_LOOPS_MATCHING.md) combines the scaled and unscaled contraction arguments. The volume result is a consequence of the uniform approximation by native loop measurements.

### Further Conclusions

* [U1–U5](POLYNOMIAL_UV_RANK.md) tests nondegeneracy. The contraction of the ordinary unscaled jets is lower triangular in polynomial degree up to small errors. In the fluctuation units $g^l$ it is upper triangular up to small errors. Both are needed. The finite lower-weight choices in U5 use the already constructed systems at smaller weights. One can first prove the convergence argument with any fixed lower-weight target, then select the targets in increasing order.
* [D1–D4](POLYNOMIAL_DERIVATIVES.md) gives the regularity of the separated functions. The derivative of a whole field has coordinates in the next filtered space. Identifying a prescribed basis with a particular set of Ward identities is separate.
* [A1–A3](POLYNOMIAL_ORIENTATIONS.md) and [O1–O4](POLYNOMIAL_ROTATIONS.md) treat rotations of the point functions. O1 uses only the free pairing in U3 and the span in E3 and can be read before A2. The comparison cutoff subsequence identifies finite matrices acting on labels. The ordinary cutoff limit already exists on the full sequence. In O3 one needs positivity in addition to an identity of characters, since the condition numbers of the fine-scale changes of basis need not stay bounded.
* [T1–T3](POLYNOMIAL_MOVING_ROOTS.md) and [the mixed proof](POLYNOMIAL_WILSON_MIXED.md) add native Wilson insertions from a finite representation list fixed before the block choices. They are a separate extension. The common unmarked history can be chosen for those representations, all degree bounds, and all numbers of points.
* [The contact note](POLYNOMIAL_CONTACT_TERMS.md) gives a separate extension of products to colliding test supports. It also gives an order estimate in terms of the individual nearest-neighbour distances. The extension makes no assertion of uniqueness at collisions.
* [Quadratic matching](POLYNOMIAL_CONTINUUM_LIMIT.md), [the original fixed-square criterion](POLYNOMIAL_FIXED_SEPARATIONS.md), [translated squares](POLYNOMIAL_SMALL_SQUARES.md) and [the scaling-limit local products](POLYNOMIAL_LOCAL_PRODUCTS.md) allow direct checks against I's nontriviality constant. They are not used to classify the set of colour invariants in the general proof.

## 3. Quantifiers and Sizes

| Symbol here | Choice | Later dependence allowed |
|---|---|---|
| $L,u,\bar g$ | W's fixed lattice and renormalised parameters | Common to all observations |
| $M=L^n$ | A single large ratio from I, with the scalar and orientation choices and, when wanted, a finite set of Wilson representations | Fixed before the degree or order of any point measurement |
| $D$ | Maximum engineering dimension of one finite filtered space | May be increased without changing the common kernels |
| $N_*$ | Taylor order in Lemma F | Depends on $M,D$ and the support and radius choices |
| $\kappa$ | Positive exponent in the tree-coefficient norm | Chosen sufficiently small after $N_*$, before the finite controls |
| $f_D$ | Fixed sufficiently fine end used for calibration, with the required residue | After the finite feedback, ladder norms, and any extra shifted-root choices for that dimension |
| $K$ | Microscopic index | Tends to infinity after each fixed measurement and comparison grid has been specified |
| $q$ | Intermediate grid for the comparison of a finite list | Can depend on the positions, list, and desired error. It does not occur in the resulting definition (2). |
| $s$ | Volume index in $2uL^s$ | Fixed in the cutoff limit, then sent to infinity along a common subsequence |

To choose the parameters of Lemma F, one may formulate the compactness contradiction with **individual Taylor entries** before choosing any small exponential norm. If smallness failed for every finite family of such entries, enumerate the entries and take a sequence for which the first $i$ go to zero. The uniform support tails imply convergence in each fixed smaller exponent by finite truncation. This is precisely the contradiction in G2. Hence $N_*$ can precede $\kappa$. When the shifted-root proof is used, take the top remainder target there first, then the finite order and the smaller quotient exponent of T1, then the word length in T2. The finite-rank controls of the aligned and shifted estimates are calculation choices and need not be the same. Their physical equality at separated sites uses G1.

## 4. Critical Checks and Limits of the Argument

The most sensitive uses of the manuscripts are the extension of S's trivial-label estimate to a short physical period in S1, the common-index and parameter variations of the absolute integration in S2–S3, and the estimate on mixed charts in G2. For a referee the first relevant callers are respectively the absorption in S5, the use of fixed-grid total variation in Section 3 of the all-insertion theorem, and the small-coefficient estimate preceding (G5). Further checks specific to arbitrary degree are that every undamped mode invisible to the final-noise derivatives is represented in J5, and that the inverse in E4 is uniform in earlier depth. Dropping the tree change in J5, replacing a physical noise derivative by a derivative of a mask, or bounding the variation of a single analytic anchor in place of the sum would not justify those uses.

The numerical checks include the one-sided plane waves, the factorisation of the Hessian, and the angle used in the dense rotation subgroup. These are [finite reproducible tests](POLYNOMIAL_CHECKS.md). They do not verify the analytic implications listed above. The general theorem is relative to the local estimates and support identities of the manuscripts, and does not certify those manuscripts. There is no conclusion of volume uniqueness, a mass gap, uniqueness of contact terms, or a prescribed finite normalisation of the stress-energy tensor.
