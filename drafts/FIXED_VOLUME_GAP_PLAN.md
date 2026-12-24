# A mass gap at fixed spatial volume

23 December 2026

Let $G$ be any compact connected simple gauge group in [the finite torus paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex). Fix all four periods at $R=2uL^{m_T}$ and the renormalised coupling. Cut the torus at two opposite time faces. Read the Hamiltonian gap from the ratio of the two largest distinct singular values of the half-period kernel. Use only shorter periods in auxiliary pressure bounds.

## Proposed proof

1. Normalise the ordinary Wilson transfer by its largest eigenvalue. Look for a bound on the trace at **one fixed physical time** independent of the cutoff. Start with the pressure loss in [the rectangular argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2378). Check whether two compatible cubes suffice so that small fixed boxes are covered too.
2. Order the transfer energies with multiplicities. Pass to a common subsequence and prove a uniform bound on the number below each fixed energy. Keep levels converging to zero. Check convergence of the heat traces and exclude loss of spectral weight at the time used to recover Wilson correlations.
3. Identify the resulting operators with the renormalised Wilson lists. Use the reflected norm on the original cube for an interval with positive margins. Prove convergence of separated words and recover the original periodic expectations.
4. Form the ground projection by spectral calculus on the half-period kernel. Derive a contraction after subtracting the entire zero-energy projection. Identify exactly when ordinary connected correlations obey this estimate.
5. Test nontriviality using the small loops of the construction. Distinguish a nonconstant thermal observable from a vector of positive energy in a ground state. Look for a direct comparison that proves the latter.

## Checks and stronger conclusions

- The eigenvalue one at each cutoff need not stay simple. Seek a criterion involving only unmarked traces, and check whether the paper supplies it.
- Distinguish the gap of one limit from a bound common to all cutoff subsequences. Check which spectral data follow from the original four-torus.
- Keep finite-time products inside their domains. Avoid a sharp time-zero field, a boost on the torus, or positivity improving in the limit without a proof.
- No claim about $R\to\infty$ is needed. The [large-volume audit](CONTINUUM_MASS_GAP_AUDIT.md) addresses a different estimate.

## Further test for the full group class

Study the cut kernel on the original torus. Determine the spectral statistic that would rule out a second level collapsing to zero. Keep this step separate from spectral isolation. Check what the finite-torus estimates actually bound for general $G$.

See the [proof attempt and its remaining hypotheses](FIXED_VOLUME_GAP.md).

## Removing the subsequence from the spectrum

See the [full-sequence proof](FIXED_VOLUME_CUTOFF_INDEPENDENCE.md) and [extension of the unmarked comparison](FIXED_VOLUME_RECTANGLES.md).

1. Take $p=m/L^b$ between $1/2$ and $1$. Compare the original cube with $(pR,R,R,R)$ using the same history. Both shapes are integer repetitions of a cube of side $D=R/L^b$.
2. Transfer the unmarked stopping argument to these shapes. Prove the cancellations that need permutations on the comparison cube. Verify separately which local pieces of the argument agree on the rectangle.
3. At a fixed sufficiently fine stop compare the masses divided by their respective trivial-label factors. Use the unmarked part of the two-cutoff estimate.
4. Restore the constants. Cancel all short flat readings by counting their lifts, including those of uncollected operation terms. Bound the remaining discrepancy uniformly in the cutoff, then let the stopping mesh go to zero.
5. Recover the spectrum with multiplicities from the short-time mass ratios. Distinguish uniqueness of the spectrum from convergence of arbitrary matrix elements and simplicity of the vacuum.
