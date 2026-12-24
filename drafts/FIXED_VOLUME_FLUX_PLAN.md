# Magnetic sectors and the vacuum on the periodic cube

## Results of the attempt

**[Review](FIXED_VOLUME_WILSON_REVIEW.md) and [nonzero magnetic sectors](FIXED_VOLUME_MAGNETIC_COMPARISON.md).** The new calculation compares two histories in a common spatial flux. It gives a proposed gap above each sector minimum and a separate spectral representation for the temporal characters. Strict energy separation between the sectors is open.

The [winding test](FIXED_VOLUME_WINDING_TEST.md) attempts strict separation using two perpendicular transfers. The [explicit normalisation calculation](FIXED_VOLUME_WINDING_RENORMALISATION.md) treats the endpoint error with a minimum-length repair. The bounds on the corrected rectangle and reflected arrays remain to be established.

**[Wilson first-gap draft](FIXED_VOLUME_WILSON_GAP.md).** The new derivation uses the original weak equations on lifted charts and a summable reset of the finite corrections. See [the lift](FIXED_VOLUME_WILSON_LIFT.md) and [the two time grids](FIXED_VOLUME_WILSON_LAST_STEPS.md) for the arguments addressing the [earlier recheck](FIXED_VOLUME_RECHECK.md). The non-strict magnetic comparison is independent of these two arguments.

* [Magnetic projections](FIXED_VOLUME_FLUX.md) constructs the face labels, proves simultaneous conservation in probability, and compares sector restriction before and after removing the cutoff.
* [Energy comparison](FIXED_VOLUME_FLUX_ENERGIES.md) puts a ground state in the trivial sector and proves $E_0(m)\ge E_0(0)$. If the trivial vacuum is simple, all tied fluxes form $H^3$ for a subgroup $H$ of the covering kernel. The strict inequality is open.
* [Local states in tied sectors](FIXED_VOLUME_FLUX_TIES.md) compares ground multiplicities separately for each state on the local algebra. Every such state occurs at zero magnetic flux. If the trivial vacuum is simple, ties force the corresponding locally generated excitation spectra to agree as well.
* [Trivial-sector vacuum](FIXED_VOLUME_TRIVIAL_VACUUM.md) gives the resampling and two-sided response tests. The newer covering argument below tries to establish simplicity directly.
* [Changing a transverse length](FIXED_VOLUME_FLUX_LENGTHS.md) proves a midpoint inequality for a signed difference of two sector masses. Equal ground multiplicities would force matching low levels in a neighbourhood of the original size.

## Plan

Fix the class of groups, action and physical periods in [the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84). Work on a time face of the original four-torus. Use $\Gamma=\ker(\widetilde G\to G)$.

1. Assign a central two-cochain to the plaquettes using lifts of the links. Estimate its coboundary by the chessboard inequality. Prove that small clusters of its support can be filled locally.
2. Construct a flux from spatial links alone. Check that cochain repair in the four-dimensional cube agrees with repair on all three-dimensional slices, and that independent repairs on the two sides of a reflection agree after gluing.
3. Pass the slice labels through the cutoff limit. Check they really define orthogonal reducing projections of the transfer, without assuming that every label has positive limiting weight.
4. Compare the sectors by spatial reflection on two copies with common boundary data. Seek a strict comparison of the leading singular values. Track what the equality case would imply.
5. Within the trivial sector use the [opposite-face test](FIXED_VOLUME_VACUUM.md) to try to exclude two components with equal leading singular value. Keep this issue separate from comparison of sectors.

## Direct comparison through the covering group

The [filling argument](FIXED_VOLUME_COVER_FILLING.md) gives the deterministic box replacement for the simply connected cover. The [sector lift](FIXED_VOLUME_SECTOR_LIFT.md) keeps the defects, counts lifts and uses four-dimensional reflection to compare the zero-spatial-flux mass to the untwisted covering integral. A ratio strictly below two in (L7) would imply $g_0=1$ by integrality.

The [two-copy proof draft](FIXED_VOLUME_COVER_COMPARISON.md) obtains the required ratio subject to the stated extension of the first integration to the lifted local weights and matching along the time direction with the exact spatial identifications. The first extension is unnecessary for a simply connected original group. These proof dependencies should be checked before treating $g_0=1$ as unconditional. This route uses powers of the fixed-period transfer, equivalently contractions with multiple time periods at fixed spatial volume.

1. Extend the small-box filling estimate to every simply connected compact simple group. Replace quaternion normalisation by a matrix-valued elliptic estimate and gluing on a three-dimensional mesh.
2. Check exactly what action and multiplicity result from lifting a fixed magnetic class to the universal cover. Keep the local defect corrections of the periodic measure.
3. Test whether these data allow the previously proposed comparison by exchanging two time histories. For a nonzero magnetic class, check separately whether such an exchange with the trivial class respects the constraints.
