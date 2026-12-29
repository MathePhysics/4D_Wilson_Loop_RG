module

public import CoreLean.WilsonLoop.Core.FreeDataConstants
public import CoreLean.WilsonLoop.Core.SupportNumbersHessian

/-!
# Existence of the free-data constants

## Main statements

* `exists_isFreeDataConstants_isCriticalClosedConstants`: the constants of `prop:free-data`, with
  closed critical small fields.
* `free_data` gives the proposition by forgetting closedness.

## Implementation notes

The numbers are chosen in the order of the Core: `M₁`, `R₂`, `a^v_0` of `thm:minimiser` beyond the
thresholds of `lem:free-hessian` (`MinimiserConstants.orbitRegime`), then the block size `M_c` of
the minimal sequences, large in terms of them (`eq:layer-condition`), then `c₉` and `B₈`.  The
hypothesis `28 ≤ L` is that of the Core from `def:block-size` on.

The field, its critical set and the predicates on the constants are defined in
`FreeData`.  The proof is assembled in `FreeDataConstants`: with the numbers `s` of `thm:support`,
the least action near an outer field is a holomorphic function of the variation
(`SupportNumbers.exists_isFreeDataAction`, "The function"), whose second derivative on the fields of
the box is positive definite (`lem:free-hessian`), so that it has one critical point near the field
("The contraction"), and every small extension is a gauge transform of a field of this ball ("The
orbit", `CubeTestParams.IsFreeDataAction.freeDataProperty`).

## References

Core, `prop:free-data`, `lem:data-action`, `lem:box-gauges`, `lem:free-hessian`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **`prop:free-data` with closed critical small fields** (the closedness is implicit in the Core):
for the numbers `K` of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`) and
every large block size `M_c = L^{eMc}` of the minimal sequences, "large" in terms of `K`, there are
numbers `c₉`, `B₈` of `prop:free-data` (`MinimiserConstants.IsFreeDataConstants`) at which the
critical small fields form a closed set (`MinimiserConstants.IsCriticalClosedConstants`).  This
implies `free_data`, and the `c₉` of the later sections is to be taken from it.

The source is `lem:data-action`(i) (with `thm:minimiser` and `thm:background-field`): the data of
an `s`-small field are regular with the constant `s` (the averages of its straight extension, as
for `U^e` in the proof of `prop:free-data`), so that for `c₉` small `U_{n,Z}` is defined near it
and the least action is a holomorphic function `Φ` of the variation of the data; its derivative
is continuous, so that the critical points form a closed subset of the closed set of the `s`-small
fields.  The Core's `c₉` is chosen small enough for its proof of `prop:free-data`, and this asks
only more smallness of it; for large `s` the closedness need not hold
(`MinimiserConstants.IsCriticalClosedConstants`).

This closedness makes the background `V^r_Λ` of the box Borel
(`CubeTestParams.measurable_boxBackground_of_isClosed`, ledger #669); at the box `Λ_X` of a small
and old component, a region with `IsFreeDataRegion`, this is
`Label.IsSmallOld.isBoxWeightMeasurable` (`Core/TreatedBoxRegion.lean`). -/
theorem exists_isFreeDataConstants_isCriticalClosedConstants {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsCriticalClosedConstants hr hG eMc c₉ := by
  obtain ⟨s, -, hs⟩ := SupportNumbers.exists_forall_isHessianComparisonNumbers hL hr hG 0
  filter_upwards [MinimiserConstants.eventually_isMinimalOrbit,
    MinimiserConstants.eventually_holds s.thresholds] with K hk hK
  obtain ⟨c, hc⟩ := hs K hk hK
  filter_upwards [s.eventually_isFreeDataConstants hL hk hK (hc.mono fun _ h ↦ h.2)]
    with eMc ⟨B₈, h⟩
  obtain ⟨c₉, h₉⟩ := h.exists
  exact ⟨c₉, B₈, h₉⟩

/-- **`prop:free-data`** (Core, the minimiser with free data): for the numbers `K` of
`thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`) and every large block size
`M_c = L^{eMc}` of the minimal sequences, there are numbers `c₉ > 0` and `B₈ ≥ 1` of the proposition
(`MinimiserConstants.IsFreeDataConstants`).

The Core's numbers `c₉`, `B₈` depend on `L` and `G` only; here they may depend on `K` and `M_c`,
which the Core fixes as functions of `L` and `G`.  It follows from the stronger
`exists_isFreeDataConstants_isCriticalClosedConstants`. -/
theorem free_data {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∃ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ :=
  (exists_isFreeDataConstants_isCriticalClosedConstants hr hG hL).mono fun _ h ↦
    h.mono fun _ ⟨c₉, B₈, h, _⟩ ↦ ⟨c₉, B₈, h⟩

end WilsonLoop

end CoreLean
