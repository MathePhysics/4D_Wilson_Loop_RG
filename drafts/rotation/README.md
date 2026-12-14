# Rotational invariance of Wilson-loop correlations in four dimensions

**Conditional research draft · 14 December 2026**

| Document | What to read | Source |
| --- | --- | --- |
| [Main edition](wilson_rotation.pdf) | Theorem and corollary on p. 3, assumptions on p. 4, proof on pp. 5–14, detailed Parts M and U on pp. 15–151 | [TeX](wilson_rotation.tex) |
| [Expanded edition](wilson_rotation_expanded.pdf) | The same proof followed by the eight technical notes, starting on p. 152 | [TeX entry point](wilson_rotation_expanded.tex) |
| [Audit](wilson_edition_audit.pdf) | The cutoff recursion on pp. 2–3, the common subsequence result on p. 4 and checks of the comparison on pp. 5–6 | [TeX](wilson_edition_audit.tex) |

## Scope

The proposed law applies the same orthogonal map and translation to all members of a finite, pairwise disjoint list. Each member is a placement of an admitted oriented coordinate polygon and retains its level and character. The construction removes the cutoff at fixed volume before extracting a limit along growing cubes. It specifies the normalisation at tilted placements and preserves the original one at native placements.

When both lists are native and jointly admissible with corresponding labels, the claim concerns the difference of the two fixed-volume cutoff limits along the full sequence of enlarging cubes. Uniqueness of the infinite-volume state, fixed-torus rotational symmetry, intersections and arbitrary smooth contours are outside its scope.

## What remains open

The proof takes the stated fixed-volume convergence and the transport of newly formed groups in [S 1391](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/6731819f85d2f25b8527b31b11c6b994302adf65/Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1391) as inputs.

The audit shows that the combined weight bound in [W 4327](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/6731819f85d2f25b8527b31b11c6b994302adf65/Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4327) fails with the weights defined in [S 3017](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/6731819f85d2f25b8527b31b11c6b994302adf65/Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L3017). Audit Lemma 2 proves a replacement summation bound. Applying it still requires a relative error estimate for uncollected terms and control of the coupling constants in W 4312. The audit also gives the weaker conclusion for limits taken along one common cutoff subsequence.

The [revised Supplement](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/31546c40a7b9aeb063a432ff040181118418bb40/Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5240-L5262) measures the delayed terms separately and uses a new [coupling smallness condition](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/31546c40a7b9aeb063a432ff040181118418bb40/Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5384-L5392). Its [symmetry statement](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/31546c40a7b9aeb063a432ff040181118418bb40/Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1340) covers translations preserving the partitions. The rotation argument still assumes the stronger transport assertion from revision `6731819`.

The manuscript and audit were generated with ChatGPT. The independent reviews were conducted by AI agents. The analytic estimates have not been independently certified. This edition clarifies the anchor error, weighted derivative estimate, transported rounding choices and limiting derivative discussed in the audit. It leaves the repository's underlying manuscripts unchanged.

## Build and check

From this directory, compile the three entry points with Tectonic. Alternatively, run XeLaTeX on each until the references stabilise. The expanded entry point includes the main source with the technical notes enabled. Edit the main source to update both editions.

```sh
tectonic wilson_rotation.tex
tectonic wilson_rotation_expanded.tex
tectonic wilson_edition_audit.tex
```

Run the 13 finite checks with Python 3.10 or later, NumPy and SciPy. The tests use assertions and fixed seeds. The exact reflection and slab calculations alone require only the standard library.

```sh
python3 checks/run.py
python3 checks/verify_return.py
```

The checks cover the finite identities, examples and numerical comparisons described in the text. They do not prove uniform nonlinear bounds or convergence.

## Source locations

The audit gives line numbers in the combined [TeX source](wilson_rotation.tex). In the manuscript, citations to earlier notes retain their local line numbers. Add the indicated offset to locate the corresponding line in the combined source. For example, R 484 is line 25641. The names below identify sections of the combined source.

| Part | Original source | Local lines | Add |
| --- | --- | ---: | ---: |
| M | wilson_repository.tex | 126–6383 | 720 |
| U | wilson_uniform.tex | 78–112 | 7046 |
| U | wilson_uniform.tex | 116–4387 | 7044 |
| T | wilson_so4.tex | 21–2877 | 11442 |
| V | wilson_rotations.tex | 21–1426 | 14323 |
| Check | wilson_check.tex | 21–50 | 15758 |
| Check | wilson_check.tex | 54–5468 | 15756 |
| J | wilson_restart.tex | 21–45 | 21233 |
| J | wilson_restart.tex | 49–3918 | 21231 |
| R | wilson_rough_induction.tex | 21–1854 | 25157 |
| F | wilson_full_transfer.tex | 21–2834 | 27026 |
| WM | wilson_weak_and_marked.tex | 21–2252 | 29863 |
| K | wilson_345.tex | 22–3438 | 32136 |

Part M fixes the normalisation. Part U takes precedence for the uniform estimates, selections and iteration. Earlier notes retain the hypotheses and open questions of their respective stages.

The repository line references in the main proof use revision [6731819](https://github.com/MathePhysics/4D_Wilson_Loop_RG/tree/6731819f85d2f25b8527b31b11c6b994302adf65). The earlier comparison identifies its two Core versions separately.

| Reference | Manuscript | Git blob |
| --- | --- | --- |
| W | Wilson loops | `25cf04fe3a94f369284f61650fbf5d841a063ce8` |
| S | Bałaban supplement | `48869fe01ad8de71e1f9e408b2a6cb4e107709bf` |
| C | Bałaban core | `e11c170a5c50af3f74dd395ebcb47afb1acbe0a2` |
| Earlier C | [Core at b93a9b9](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/b93a9b93c91a82d48953c6c2b0c52d9839b22887/Continuum%20Limit%20Drafts/BALABAN_CORE.tex) | `e9e663c8c59264497477278124519b00c1314dcb` |
