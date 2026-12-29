# Wilson Loops through the Renormalisation Group

**UPDATE (pushed around 18:30, Dec 14, 2026)**: We now also have a construction that satisfies the Haag-Kastler axiomatic framework over Minkowski spacetime - the project obtained a non-standard construction satisfying the Wightman axioms over $\mathbb{R}^4$ earlier in the afternoon.

# Overview
Bałaban's renormalisation group construction gives a gauge-fixed lattice measure and a corresponding RG trajectory for Yang–Mills at every finite ultraviolet cutoff. However, the gauge transformations introduced at successive steps accumulate, and seem to hinder convergence of the resulting gauge-fixed fields as the cutoff is removed. 

Therefore, we seek the continuum theory through gauge-invariant observables. The natural candidates – Wilson loops and pointwise traces of powers of the field strength – present a second difficulty: in dimensions greater than two they are ultraviolet singular and cannot simply be treated as ordinary continuum random variables. 

Our programme addresses this problem for correlation functions of Wilson loops in four-dimensional Yang–Mills theory. We aim to identify within the RG the scalar contributions corresponding to the perimeter and corner renormalisations known from the physics literature, and to prove ultraviolet convergence after their extraction.

The [research outline](Research_Outline.pdf) and the [project announcement](Yang_Mills_Announcement.pdf) were written in full by Martin Peev and Akshunna S. Dogra. Our attempt, which began in earnest on 26/08/2026, has not made use of any progress made by concurrent attempts (Sec. 4, research outline). 

We have partially chosen this path so we could test whether expertise+LLM-driven research can compete with brute force LLM methods made possible by academically unviable sums of money (for us, O($100,000) - roughly what a postdoc costs per year). We of course welcome all types of support from external entities (indeed, we have applied for and/or received LLM compute research grants/awards/resources from both academic and corporate entities). The constraint is that support be of a type and come with terms consistent with academic norms for research/collaboration.

All other documents, unless explicitly mentioned otherwise, were generated in **full** by Claude and/or ChatGPT. First and foremost, this includes all potentially novel mathematical work. This work is public and open source (see licence) – not only are others “allowed” to comment/fork/contribute, it is encouraged. 

The only authority we have (in the project's infancy) is deciding who gets to be a maintainer while the Yang–Mills existence proof is being built. As more join, specially when we hopefully make a push towards the mass-gap, this will naturally be diluted too.

Nothing in this repository should be considered an academically rigorous, “publishable” mathematical paper, and we have yet to verify most of it directly.  Mathematical content that is “in the manuscript” has been most extensively checked with the help of LLMs, and it is **our judgment** that it is essentially correct. 

The ongoing work contained in the drafts is of varying status and annotated within the drafts. In parallel, LEAN certificates of this work are also being generated (people who wish to join may find this the easiest and most fertile ground to start with).


## Main Theorems

We believe that we have LLM-generated proofs of the following results.

### Finite volume

**Theorem (Continuum Limit of Renormalised Wilson Loops).** Let $G$ be a compact connected simple Lie group and fix a four-dimensional periodic torus admitted by Bałaban's construction. There is a threshold $\bar g_0>0$, such that for any physical coupling $\bar g \in (0,\bar g_0)$ at scale $u$ the following holds:

For any integer $n\geqslant 1$, let $C_1,\ldots,C_n$ be a fixed family of pairwise vertex-disjoint admissible oriented lattice loops, which may wind around the torus, with vertices on a common lattice of spacing $uL^{-q}$ for sufficiently large $q$. For each $i$, let $\chi_i$ be a normalised irreducible character of $G$.

At lattice spacing $\varepsilon_K = uL^{-K}$ with $K$ sufficiently large, we can choose the bare coupling $g_0(\varepsilon_K,\bar g)$ so that the running coupling at scale $u$ equals $\bar g$. For each loop $C_i$, there exists a sequence of multiplicative counterterms $\left(\kappa_{C_i}^{(K)} \right)_{K \in \mathbb{N}}$, such that the renormalised correlation function has a finite limit along the full sequence of ultraviolet cutoffs,

$$
F_K(C_1,\ldots,C_n)
\mathrel{:=}
\frac{\mathbb E_{\varepsilon_K}\left[\prod_{i=1}^{n}W_{\chi_i}(C_i)\right]}
{\prod_{i=1}^{n}\kappa_{C_i}^{(K)}}
\xrightarrow{K \to \infty}
\mathcal W_{\mathrm{ren}}(C_1,\ldots,C_n)\in\mathbb C
.
$$

The statement holds for every finite number of disjoint loops, and the family of limiting correlation functions is [nontrivial](WILSON_LOOPS_CONTINUUM_LIMIT.pdf#page=193). The manuscript also establishes [reflection positivity](WILSON_LOOPS_CONTINUUM_LIMIT.pdf#page=9) and [torus covariance](WILSON_LOOPS_CONTINUUM_LIMIT.pdf#page=9) under the conditions stated there. The RG parameters and the coupling threshold are uniform for loops with a given shape bound, independently of their lengths and number.

We also establish [non-Gaussianity](WILSON_LOOPS_CONTINUUM_LIMIT.pdf), in the sense that our correlation functions cannot be obtained from free, i.e. Abelian, Yang–Mills theory.

### Infinite volume and reconstruction

**Theorem (Infinite-Volume Limit of Renormalised Wilson Loops).** Let $G$, $\bar g$ and $u$ be as above. There exists a subsequence of torus sizes $T_{s_k}=2L^{s_k}u\to\infty$ such that, for every finite family $X=(C_1,\ldots,C_n)$ of pairwise disjoint admissible loops in $\mathbb R^4$,

$$
\mathcal W_{\mathrm{ren}}^{(s_k)}(C_1,\ldots,C_n)
\xrightarrow{k\to\infty}
\mathcal W^\infty(C_1,\ldots,C_n)\in\mathbb C.
$$

Each [infinite-volume limit](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L88-L102) $\mathcal W^\infty$ extends to disjoint rigid placements of the loops and satisfies the [Wilson-loop version of the Osterwalder–Schrader axioms](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L106-L147), except possibly clustering. Furthermore, each such limit is a probabilistic mixture of [ergodic states](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1568-L1593) $W_\xi$ satisfying the same axioms and such that for all $X$

$$
\mathcal W^\infty(X)=\int_\Xi \mathcal W_\xi(X) \mathrm{d}\rho(\xi) .
$$

In every ergodic state, connected correlations between Wilson loop ensembles decay

$$
\mathcal W_\xi(X\cup(Y+y))-\mathcal W_\xi(X)\mathcal W_\xi(Y) =O_{X,Y}\left(|y|^{-2}\right)
\quad (|y|\to\infty).
$$

**Theorem (Reconstruction of the Quantum Theory).** Every infinite-volume limit $\mathcal W^\infty$ admits a reconstruction on a Hilbert space $\mathcal H$ carrying a [positive-energy representation of the Poincaré group](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1106-L1134) with an invariant vacuum $\Omega$. The reconstructed Wilson loops satisfy a [version of the Wightman axioms with Gevrey smearing in time](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1272-L1315) and generate a [Haag–Kastler net](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L171-L179) on Minkowski space, [nontrivial in every double cone](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1327-L1329).

If the Wilson loop functional is ergodic, the [translation-invariant vacuum](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625-L1646) is unique up to a choice of phase.

## Progress of the Lean Formalisation

The [Lean proof of Theorem 1.5](LEAN/CoreLean/CoreLean/WilsonLoop/MainTheorem.lean#L84) is incomplete. The [axiom audit](LEAN/CoreLean/CoreLean/WilsonLoop/Axioms.lean#L24) records its dependence on `sorryAx`. The current Lean statement also leaves the perimeter and corner coefficients existential. The manuscript fixes them through the RG construction.

| Result | Lean verification |
|---|---|
| [Bałaban core](#bałaban-core) | Lean proves the background-field theorem and the unit-lattice estimates, with part (v) proved on the torus. For sufficiently large blocks, the RG step preserves the class of symmetric densities. With common coefficients it also preserves agreement on small domains across tori. |
| [One-loop coefficient and coupling flow](#one-loop-coefficient-and-coupling-flow) | The angular calculation and the infrared expansion of the lattice bubble are proved. The one-loop window still depends on estimates for the polarisation symbols. The coupling flow follows from hypotheses on the step coefficients. |
| [Renormalised Wilson loops](#wilson-loops-and-the-continuum-limit) | Lean derives the uniform bound and nonvanishing from estimates on the labelled terms at the stopping scale, and full-sequence convergence from the comparison of successive cutoffs. It remains to prove both sets of estimates in Lean for the same RG construction. |

## Current Manuscripts

- **Continuum-limit manuscript draft.** [PDF](WILSON_LOOPS_CONTINUUM_LIMIT.pdf) and [LaTeX source](Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex).
- **Subsequential Infinite-Volume Limits of the Wilson Loop Functions.** [PDF](INFINITE_VOLUME.pdf) and [LaTeX source](Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex).
- **Bałaban supplement.** [PDF](BALABAN_SUPPLEMENT.pdf) and [LaTeX source](Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex).
- **Bałaban core.** This draft presents Bałaban's RG results used in the continuum-limit manuscript, filling in proof details and repairing gaps in the original arguments. [PDF](Continuum%20Limit%20Drafts/BALABAN_CORE.pdf) and [LaTeX source](Continuum%20Limit%20Drafts/BALABAN_CORE.tex).

The [Lean formalisation](LEAN/) includes CoreLean and supporting libraries.


## Research Programme

The research programme, updated on 27 October 2026, describes the method, current limitations and proposed work towards iteration and an ultraviolet limit. Its milestones link directly to the current iteration, relative-weight and cutoff-comparison drafts.

- [Research programme PDF](Research_Outline.pdf)

## Continuation Drafts

The [lattice orientation draft](drafts/LATTICE_ORIENTATION.pdf) compares two lattice orientations.

The [rotation draft](drafts/rotation/) proposes a conditional proof of simultaneous Euclidean invariance for Wilson-loop correlations. The [audit](drafts/rotation/wilson_edition_audit.pdf) examines the cutoff recursion at revision `6731819`, before the current Supplement revised it.

The [drafts reading guide](drafts/README.md) lists the supporting notes.



## Detailed Breakdown of Lean Verification

**Proved** refers to the result as stated in the row. **Conditional** means that Lean proves the implication from the indicated estimates. **Partial** identifies which parts of the argument have been formalised. **Open** marks a missing proof.

### Bałaban Core

| Result | Status | Scope |
|---|---|---|
| Gauge covariance | **Proved** | [Curvature and current](LEAN/CoreLean/CoreLean/Hessian.lean) transform covariantly under gauge transformations with values in the stabiliser of the complexified Lie algebra, in particular in the gauge group itself. |
| Minimiser and background field | **Proved** | The [background-field theorem](LEAN/CoreLean/CoreLean/RetainedBackgroundField.lean#L57) and the [moved minimiser on a support](LEAN/CoreLean/CoreLean/RetainedSupportMovedMinimiserTheorem.lean) are proved under their stated hypotheses. |
| Unit-lattice covariance | **Proved** | The [core audit](LEAN/CoreLean/CoreLean/Audit/Core.lean) covers parts (i)–(iv). The [walk expansion in part (v)](LEAN/CoreLean/CoreLean/P3V3b.lean#L44) is proved on the torus. |
| Walks and local remainders | **Partial** | Lean proves [admissibility on the torus](LEAN/CoreLean/CoreLean/SA2l.lean#L32), [gauge invariance of the local remainder](LEAN/CoreLean/CoreLean/RemVgGauge.lean#L35) and the [walk expansions](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepWalksExistence.lean#L465) on wide Dirichlet domains. The walk families for the [resolvent](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepWalksUpstream.lean#L558), [inverse square root and logarithm](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepWalksUpstream.lean#L530-L544) can be restricted to smaller local domains. The [real version of a walk family](LEAN/CoreLean/CoreLean/WilsonLoop/Core/WalkTermFamily.lean#L317) remains to be proved in Lean. |
| Fluctuation integral | **Partial** | Lean proves the [polymer expansion and nonvanishing of the integral](LEAN/CoreLean/CoreLean/WilsonLoop/Core/FluctuationIntegralTheorem.lean#L363) for prescribed fluctuation data, the [activity estimates with and without a complex mean](LEAN/CoreLean/CoreLean/WilsonLoop/Core/ActivityTermConstants.lean#L434-L460) and the [change of variables for general labels](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepIdentityProof.lean#L543). The [small-field step on the torus](LEAN/CoreLean/CoreLean/SmallFieldStep.lean#L476) has a [block-size threshold](LEAN/CoreLean/CoreLean/SmallFieldStep.lean#L510) bounded by $C(1+\kappa+\log B_r)$ at $\gamma=\gamma_\kappa$. |
| Densities and the large-field operation | **Partial** | Lean verifies the [initial density](LEAN/CoreLean/CoreLean/WilsonLoop/Core/InitialDensity.lean#L186) and the [RG step for symmetric densities](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepDensityTheorem.lean#L227) for sufficiently large blocks. With common coefficients, the step [preserves agreement on small domains across tori](LEAN/CoreLean/CoreLean/WilsonLoop/Core/StepTori.lean#L146). The R-operation [preserves positivity](LEAN/CoreLean/CoreLean/WilsonLoop/Core/ROperationLift.lean#L522). The Lean proof of [preservation of total mass](LEAN/CoreLean/CoreLean/WilsonLoop/Core/ROperationLift.lean#L530) still depends on `sorryAx`. |

### One-Loop Coefficient and Coupling Flow

| Result | Status | Scope |
|---|---|---|
| Angular contribution to the one-loop coefficient | **Proved** | The [four-dimensional angular averages](LEAN/CoreLean/CoreLean/WilsonLoop/Core/AngularCoefficient.lean#L444) give the factor $11\kappa/(48\pi^2)$, with $\kappa$ the Killing-form constant. |
| One-loop window | **Partial** | Lean proves the [infrared expansion of the lattice bubble](LEAN/CoreLean/CoreLean/WilsonLoop/Core/InfraredLemma.lean#L441) and [reduces the window bound](LEAN/CoreLean/CoreLean/WilsonLoop/Core/OneLoopWindow.lean#L376) to estimates for the polarisation symbols. The [bare contribution](LEAN/CoreLean/CoreLean/WilsonLoop/Core/BarePolarisation.lean#L211) and [passage to infinite volume](LEAN/CoreLean/CoreLean/WilsonLoop/Core/WindowLimit.lean#L201) remain to be proved in Lean. |
| Choice of bare coupling | **Conditional** | Given [continuous coefficients with the required bounds and one-loop window](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/FlowData.lean#L79), Lean constructs the flow reaching the prescribed coupling at scale $u$ and proves the running-coupling bounds. |

### Wilson Loops and the Continuum Limit

| Result | Status | Scope |
|---|---|---|
| Lattice observables and loop geometry | **Proved** | The [observable of a finite ensemble](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/Observable.lean#L67) has modulus at most one. [Refinement preserves disjointness](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/EnsembleDistance.lean#L174). |
| Lattice symmetries and reflection positivity | **Proved** | Lean proves [translation and permutation invariance](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/Symmetries.lean#L77-L88) of the renormalised expectations and [reflection positivity](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/WilsonReflection.lean#L334) for the unrenormalised lattice observables. |
| Perimeter and corner renormalisation | **Partial** | Lean constructs the coefficients from [given reference gases](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/ReferenceGas.lean) and proves the [product formula for the step factors](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/StepFactor.lean#L356). Given the flat factorisation and remainder bounds, Lean [recovers the step factor from the conditional words](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/RecoveredStepFactor.lean#L509). The derivation of the gases and their bounds through the dressed-loop induction remains to be formalised. |
| Cutoff-uniform bound and nonvanishing | **Conditional** | Bounds on the [labelled terms and large-field weights](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/StoppingTerms.lean#L533) imply the [uniform bound](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/StoppingEstimates.lean#L331). The [lower bound on the leading term](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/StoppingTerms.lean#L436) gives [nonvanishing](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/StoppingEstimates.lean#L530) for small coupling under the stated diameter and length bounds. |
| Comparison of successive cutoffs | **Conditional** | The [comparison of labelled terms at two cutoffs](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/TwoRunTerms.lean#L653) gives the hypotheses of the [quotient estimate](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/PhysicalQuotient.lean#L568), which yields a summable bound on successive differences. |
| Full-sequence convergence for finite families of disjoint loops | **Conditional** | Lean [combines the coupling flow, uniform bound and cutoff comparison](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/Reduction.lean#L87) and [deduces convergence from summability](LEAN/CoreLean/CoreLean/WilsonLoop/Sanity/Limit.lean#L29). |
| RG construction for Theorem 1.5 | **Open** | [`exists_flowData_stoppingEstimates_of_window`](LEAN/CoreLean/CoreLean/WilsonLoop/Proof/Construction.lean#L243) requires one choice of flow and step coefficients satisfying both the stopping-scale and two-cutoff estimates. Its proof ends in `sorry`. |



## Licence

Original research material in this repository is licensed under [CC0-1.0](LICENSE). Third-party material retains its existing copyright and licence notices.

## Questions & Comments

adogra [at] mit.edu (Akshunna S. Dogra), martin.peev [at] maths.ox.ac.uk (Martin Peev)
