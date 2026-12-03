# Proof of [WL] Theorem 1.5: decomposition

[WL] is `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`; statements are cited by
their LaTeX labels. The statement of the theorem is in the parent folder (`Statement.lean`,
`RGConstruction.lean`, `MainTheorem.lean`). This folder holds the proof as far as it is
formalised.

Build: `lake build CoreLean.WilsonLoop.Axioms CoreLean.WilsonLoop.Proof.Axioms`
(the folder `WilsonLoop` is not imported by `CoreLean.lean`).

## Where the proof stands

There is one `sorry`: `exists_parameters_flow` in `Construction.lean`. Everything else in this
folder is proved from the three standard axioms; `Axioms.lean` guards this.

```
boundAndLimit, nonvanishing, existentialBoundAndLimit      MainTheorem.lean
  └─ existsBalabanRG                                       MainTheorem.lean   (proved)
      └─ exists_rgConstruction                             Construction.lean  (proved)
          ├─ RGConstruction.boundAndLimit_of               Reduction.lean     (proved)
          ├─ Parameters.rgConstruction                     Parameters.lean    (defined)
          └─ exists_parameters_flow                        Construction.lean  (sorry)
```

`exists_parameters_flow` asks for running couplings and step coefficients such that the
`RGConstruction` which they form with the stopping index of `def:stopping-index` and the level
threshold of `eq:level-threshold` has four properties:

| Property | [WL] | Lean | Rests on |
|---|---|---|---|
| Coupling flow | `thm:coupling-flow` | `RGConstruction.CouplingFlow` | `prop:coefficients`, `thm:one-loop-window`; the step from these to the flow is `Tube.exists_history_flow` |
| Uniform bound | `thm:uniform-bound` | `RGConstruction.UniformBound` | `thm:stopping-identity`, `lem:term-bound`, `prop:large-field-weight`, stated together as `HasStoppingIdentity`; the step from them is `RGConstruction.uniformBound_of_stoppingIdentity` |
| Comparison of two cutoffs | `thm:cauchy` | `RGConstruction.CutoffComparison` | Sections 9-11 |
| Nonvanishing | `prop:nonvanishing` | `Nonvanishing` (`Statement.lean`) | Section 12.5 |

## Files

| File | [WL] | Content |
|---|---|---|
| `Reduction.lean` | proof of `thm:main` (end of Section 11.6) | The three properties above; `BoundAndLimit` from them, with `K₀ = j_q + 1` |
| `LevelThreshold.lean` | `eq:level-threshold`, `eq:level-threshold-consequence` | `q_♯`; it is nondecreasing in each argument and vanishes for small `ḡ` |
| `StoppingIndex.lean` | `def:stopping-index`, `lem:stopping-index` (first part), `lem:tube-cubes`(i), (ii) | Cube sizes `R^{[n]}` with `R^{[n]} ≤ R^{[n+1]} ≤ L R^{[n]}`, the stopping index `j_q`; `a_k ≥ L³ M R_{K'} L^{K'-k} ≥ L² M R_k`; existence, `j_q = q + q̄(j_q)`, `L^{j_q-q} = L³ M R^{[j_q+1]}`, `q ≤ j_q` |
| `Normalisation.lean` | `prop:normalisation-structure` | `κ ≠ 0`; `|log κ| ≤ P_q L^{K-q} M + |𝒦(C)| Z` for coefficients bounded by `M` and `Z` |
| `Parameters.lean` | `eq:stopping-coupling`, `eq:stopping-coupling-bound` | The constants which enter the statement; `γ_q ≤ γ_♯(c)` for `q ≥ q_♯(c, ḡ)` |
| `Tube.lean` | `def:tube`, `eq:tube-ratio-bound`, `eq:tube-mediant`, `lem:tube-couplings`, `lem:tube-thresholds`(i) | Tubes, histories, the bounds on the couplings of a history |
| `CouplingFlow.lean` | proof of `thm:coupling-flow` (Section 4.2) | For coefficients which are continuous on the histories and lie in the window: a history which is a flow and ends at `ḡ⁻²`, by the intermediate value theorem. The paper's projection onto `H_k` is replaced by a Tietze extension |
| `CouplingWindow.lean` | `eq:coupling-window` | `RGConstruction.CouplingFlow` holds if the inverse squares of the running couplings are histories of tubes which end at `ḡ⁻²` |
| `Adjacency.lean` | Section 2.5 | Periodicity of the corners and the segments of the lift; two lifts which agree at one site up to a period agree everywhere; integer points of a segment are sites |
| `Admissible.lean` | `def:admissible`, l.119, l.144 | `Λ(C) ≤ max(2, P(C)/2)` for every `Loop`, with the same bound on every finer lattice; an ensemble whose loops have at most `B` bonds is admissible for `Λ_* = max(2, B/2)` |
| `AxisIntervals.lean` | the claim in the proof of `lem:separation` | Two closed axis-parallel intervals with end points in `x_* + a ℤ^d` have a common point of this lattice or are at `ℓ^∞`-distance at least `a` |
| `BentPath.lean` | `lem:square-properties`(iii), second half; `lem:chord-arc`, the adjacent case | A site of a segment and a site of the next one are at `ℓ^∞`-distance `max(α, β)` for the distances `α`, `β` from the corner between them, so that the arc through the corner is at most twice the distance |
| `ChordArc.lean` | `lem:square-properties`(i), the sites; `lem:arcs-around-set`(i), (ii) in part; `lem:long-arcs` | If `Λ(C) ≤ Λ`, a set of sites of the loop of periodic diameter at most `D` has at most `2 Λ D + 1` elements, and lies in the arc of `2 Λ D` bonds around each of its sites, whose points are within `Λ D` of that site; two sites half the loop apart are at distance at least `P/(2Λ)` |
| `ChordArcBound.lean` | `lem:chord-arc`, the upper bound; `prop:loops-on-torus`(v) | `Λ(C) ≤ max(2, P(C)/(2 δ(C)))` for every `Loop`: two points lie on one segment of the unfolding, on two adjacent ones, or at distance at least `δ(C)` |
| `ChordBelowArc.lean` | `eq:chord-below-arc`, `prop:loops-on-torus`(iii), `lem:arcs-around-set`(iii) | The lift of a `Loop` is `1`-Lipschitz and returns after one turn translated by a period; `|x - y|_N ≤ d_C(x, y) ≤ P(C)/2`; `P(C)` is even if `n` is; `diam(C) ≤ P(C)/2` for a closed lift (`lem:corners`(iv)) |
| `CornerCount.lean` | `lem:chord-arc`, the corners; `lem:cubes-along-arc`, the straight pieces | `|𝒦(C)| s(C) ≤ P(C)`, for the corner indices and for the list `Loop.corners` of the statement; an arc of `m` bonds contains at most `m/s(C) + 1` corners |
| `CornerIsolation.lean` | `lem:corner-isolation`, `prop:loops-on-torus`(vi), for the unfolding; `lem:small-cubes`, the segments | A bond assigned to a corner is at distance at least `min(s(C)/2, δ(C))` from the points of the unfolding off the two segments at the corner; two points closer than `δ(C)` lie on one segment or on two adjacent ones |
| `Corners.lean` | `lem:corners`(i), (ii) | A `Loop` which does not wind has as many bonds of an orientation as of the opposite one; at every corner the incoming and the outgoing orientation are perpendicular |
| `Segments.lean` | `lem:separation`(i), the segments | If the corners of a `Loop` lie in `x_* + a ℤ⁴`, every segment has a multiple of `a` bonds and `s(C) ≥ a` |
| `FourCorners.lean` | `lem:corners`(iii), `prop:loops-on-torus`(ii) | A `Loop` with a corner has at least four corners, and `4 s(C) ≤ P(C)` |
| `LengthsAtStep.lean` | `lem:stopping-index`, second assertion | For a loop at level `q` on the lattice of the step `k ≤ K'`, with `a_k = L^{j_q-q} L^{K'-k}`: all of `eq:lengths-at-step`, and the distance `≥ a_k` between two loops of an ensemble |
| `Lift.lean` | Section 2.5 | The lift of a `Loop` to `ℤ⁴`: it lies over the loop, lifted sites which differ by a period have the same index modulo the perimeter, the points of a segment, a loop without corners has exactly `n` bonds, a segment has fewer than `n` bonds (`prop:loops-on-torus`(ii)), `s(C) ≥ a` |
| `Separation.lean` | `lem:separation`(i), the separation | If the corners of a `Loop` on the torus of side `n` lie in `x_* + a ℤ⁴` and `a` divides `n`: `δ(C) ≥ a` and `r(C) ≥ min(a/2, P(C)/8)`. For every loop: `1 ≤ δ(C) ≤ n` and `r(C) ≥ 3/8` |
| `Refine.lean` | l.102, `eq:lengths-at-step` | `Loop.refine`: a loop read on the lattice with `r` times as many sites per side is a loop (it visits no site twice), with `r` times as many bonds |
| `RefineLift.lean` | `lem:stopping-index`, `eq:lengths-at-step` | For a loop read on the lattice with `r` times as many sites per side: its corners lie in `r ℤ⁴`, `s ≥ r`, `δ ≥ r`, `r(C) ≥ min(r/2, r P/8)`, `P/r(C) ≤ max(2 P_q, 8)` |
| `Depth.lean` | `def:depth`(i), `lem:depth`(i), `eq:depth-n-zero-bound` | The number `N₀` of the depth of the `R`-operation: it exists, `L^{N₀-1} = R_{k-N₀+1}`, `N₀ ≥ 2`, it is nonincreasing in `k`, and `L^{N₀+1} ≤ 4 L² (L+1)² R_k²` |
| `EnsembleDistance.lean` | `lem:stopping-index` (last assertion), `lem:separation`(ii) | Two loops without a common site, read on the lattice with `r` times as many sites per side, are at `ℓ^∞`-distance at least `r` on the torus; the same for two loops of an ensemble |
| `ScaleSums.lean` | `lem:scale-sums`, `eq:corner-part-sum` | Both bounds; the sum of the corner parts of the remainders (`cor:remainder-sum`) |
| `StoppingIdentity.lean` | `thm:stopping-identity`, `lem:term-bound`, `prop:large-field-weight` as hypotheses | `HasStoppingIdentity`; `RGConstruction.UniformBound` for a construction whose expectations have such identities with bounds independent of `K` |
| `TubeCubes.lean` | `lem:tube-cubes`(iii) | `R_m ≤ L (1 + ĝ_n² b' (n-m))^{β₀} R_n` and `R_m ≤ (L+1) (n-m)^{β₀} R_n` |
| `UniformBound.lean` | proof of `thm:uniform-bound` | The bound for an abstract convex combination of terms |
| `Construction.lean` | `def:construction` | The open statement |

## Not yet formalised, in the order of the paper

* Section 2 (geometry of loops): `lem:separation`(ii) in the
  generality of two loops with corners in `x_* + a ℤ⁴` (`EnsembleDistance.lean` has the case of
  two loops read on a finer lattice, which is the one used); the lower bound `Λ(C) ≥ 2` of `lem:chord-arc` as a statement about the supremum (the
  definition `ChordArcLE` includes it); in `lem:arcs-around-set`(ii), the gaps and the
  uniqueness of the shortest arc; the counts of `lem:small-cubes`, the count of the cubes in `lem:cubes-along-arc`; in `lem:corner-isolation`, the sites
  of the bent path beyond the two segments; the count of the bonds in `lem:square-properties`(i) and its parts
  (ii), (iii).
* Section 3: `lem:tube-thresholds`(ii),
  `N'_k` and `N_k` of `def:depth`, the rest of `lem:depth`(ii), and (iii). `lem:stopping-index` is proved in `StoppingIndex.lean` and
  `LengthsAtStep.lean`.
* Section 4: the coefficients `β_{k+1} + β^c_{k+1}` of the construction with
  `prop:coefficients` and `thm:one-loop-window`. Given them, `Tube.ofFlow`,
  `Tube.exists_history_flow_of_oneLoop` and `RGConstruction.couplingFlow_of_histories` give
  `RGConstruction.CouplingFlow`.
* Everything which involves the densities of the core (`thm:densities`): CoreLean has no
  definition of the density after `k` steps, of the labelled terms, or of the `R`-operation, so
  that `thm:stopping-identity` and the statements after it cannot yet be stated in Lean.

## Notes

* Changes to the files of the statement: `../Lattice.lean` imports `Mathlib` (without it the
  folder `WilsonLoop` does not compile at upstream `7aa777c`), and `existsBalabanRG` in
  `../MainTheorem.lean` is proved from `exists_parameters_flow`.
* Where the Lean proofs differ from [WL]:
  * `CouplingFlow.lean` extends the coefficients from the closed set of histories by the Tietze
    theorem, in place of the Euclidean projection onto that set.
  * `HasStoppingIdentity` (`StoppingIdentity.lean`) takes a finite family of terms.
  * `lem:separation`(ii) is proved for two loops read on a finer lattice
    (`EnsembleDistance.lean`). For two loops without corners on a torus the hypothesis on the
    corners is empty, and the statement needs the loops to be given on a coarser lattice.
  * `Loop.torusDist_point_le_arcDist` (`eq:chord-below-arc`) is for arc lengths in `[0, P(C)]`.
  * `lem:arcs-around-set`(ii) is proved without the gaps and the uniqueness of the shortest arc.
  * The second inequality of `lem:tube-cubes`(iii) is derived from the first under the
    condition `b' ĝ_n² ≤ 1/L`, in place of the fifth condition of `eq:gamma-conditions`.
  * `lem:tube-couplings`(iii) is obtained from (ii) through the history `(u₀, …, u_K)`, with
    `b' + C_W` in the place of `b'`.
* `RGConstruction.CouplingFlow` includes the cutoff `K = 0`, and the results on the stopping
  index assume `0 < ḡ ≤ 1`, so that `Parameters` asks for `γ₀ ≤ 1`.
* On this machine four files of upstream outside this folder do not build with the pinned
  Mathlib (`ProblemCovariance`, `PolarisationWard`, `ClusterTreeGraph`, `SummationMeasure`:
  unknown constants); they are not used here.
