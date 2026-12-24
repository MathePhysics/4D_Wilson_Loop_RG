# Review of the Wilson first-gap draft

Scope: [the weak lift](FIXED_VOLUME_WILSON_LIFT.md), [the last ordinary steps](FIXED_VOLUME_WILSON_LAST_STEPS.md) and [the transfer consequence](FIXED_VOLUME_WILSON_GAP.md). This is a self-review against the local manuscripts. It uses their unmarked estimates as inputs.

## What the review changed

1. The weak-lift note pointed to the end of the ordinary action inequality for the frozen-variable margin. The required estimate is [the support estimate after substitution](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2519). I corrected the reference and recorded the threshold choices, including the entire checking neighbourhood of a rejected configuration. The argument needs a fixed microscopic component bound. It would not work as written with a checking radius diverging with the cutoff.
2. In the last-step comparison, the two terms in the cover subtraction must have identical truncation decisions on the part cancelled by the shortest-period argument. I specified a pairwise cancellation convention before the second size cutoff in [Section 3](FIXED_VOLUME_WILSON_LAST_STEPS.md#3-exact-agreement-of-what-is-left). Bounding the absolute norms of the two raw answers separately at every step would lose the small correction estimate.

## Checks

* **Global periods.** On a regular refinement the centre cochain satisfies $rz=da$. Restriction to a subdivision induces an isomorphism on the cohomology of the torus even if multiplication by $L$ on the centre is not invertible. One sums over the small cells of a **single** coarse cycle. There is no covering degree in this map. After cancelling the curvature obstruction one must still cancel the degree-one periods. The reverse pivot flow fixes the Haar Jacobian with no extra multiplicity.
* **Calculus.** The lifted scalar minimisation and its derivatives agree on the weak fibre. The faithful noise need not project to the original noise. The cancellation uses the noise Lie projection in the inverse map $J$ and the gradient of the scalar action in the same metric. The deterministic fibre identity alone would not establish the continued estimate (A3). The new argument also uses the uniform estimates at fixed masks and the unrestricted exterior Schur comparison.
* **Time matching.** After the reset, $m=O(1+\log\log n)$, so factors $B^m$ grow at most as a fixed power of $\log n$. The cut on the total determining size is $T=\lceil(\log n)^2\rceil$. Even the allowance $C_M T^2(1+K_c)^4$ is $o(n)$, and the exponential tail with the stated loss beats each inverse power of $n$. Spatial identifications are kept. No replacement of a finite quotient by the whole four-dimensional cover is justified for terms winding around space.
* **Trace.** The first two restricted half-period weights contribute $b_K^{2l_0}+c_K^{2l_0}$. The first tends to one by (E1) and (M6). The bound $100/81$ on the sum leaves $19/81$ for the second. The denominator in the energy bound is $l_0R$ since each half-period is $R/2$. This is a bound on the first gap within one sector.

## Status

I found no new error in the cochain or trace calculations. The two nontrivial extensions are the passage from scalar weak readings to the lifted, gated matrix readings on **all** permitted partial masks, and preservation of the spare determining-size estimate in the **subtracted** raw comparison. The notes give arguments for both; neither is a separately stated theorem in the source manuscript. The first is unnecessary in the original simply connected case. I would keep the result as a proof draft pending independent verification of those estimates. No comparison here excludes one vacuum in each of two distinct magnetic sectors.
