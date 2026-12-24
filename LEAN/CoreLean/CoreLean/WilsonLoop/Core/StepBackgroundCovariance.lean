module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.StepUnitData

@[expose] public section

/-!
# The covariance of the background of a step

The background `U_{n+1}` of a step (`DomainSeq.stepBackgroundField`, `DomainSeq.stepBackground`:
the minimal configuration for the data `V` in the axial gauge, continued off the support by the
datum `V₀`) is covariant under the gauge transformations of the fine lattice which preserve the
axial gauge, at regular data (Core `lem:problem-covariance` with the uniqueness of
`thm:minimiser`(ii); `axialMinimiser_gauge`).  The constant gauge transformations preserve the
axial gauge (`DomainSeq.IsAxialGauge.gauge`), and for them the covariance holds at all data: off
the regular data both minimisers are the junk value `1`, which a constant transformation fixes.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundField_gauge`: `U(V^u) = U(V)^u` at regular data,
  for `u` preserving the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundField_gauge_const`,
  `DomainSeq.stepBackground_gauge_const`: `U(V^w) = U(V)^w` for constant `w`, at all data.

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core `lem:problem-covariance`, `lem:axial-representative`, `thm:minimiser`(ii), and the remark
  after `def:polarisation` ("the terms and the minimiser are covariant under constant gauge
  transformations").
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The background of a step is covariant** (Core, `lem:problem-covariance` with the uniqueness
of `thm:minimiser`(ii); `axialMinimiser_gauge`): for data `V` regular on `W` with the constant
`a^v_1` and a gauge transformation `u` of the fine lattice which preserves the axial gauge, the
minimal configuration of `V^u` in the axial gauge, continued off `W` by the datum `V₀^u`, is the
transform by `u` of that of `V`.  The hypotheses are those of `axialMinimiser_gauge`. -/
theorem stepBackgroundField_gauge
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) (u : Site S.size → G.carrier)
    (hu : ∀ F : GField G S.size, D.IsAxialGauge 𝔱 hr F → D.IsAxialGauge 𝔱 hr (F.gauge u)) :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v (V.gauge u) =
      (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V).gauge u := by
  rw [stepBackgroundField, stepBackgroundField,
    axialMinimiser_gauge hRM hWL hW H ha₁ hV u hu, Data.background_gauge,
    SupportField.extend_gauge]

/-- **The background of a step is covariant under the constant gauge transformations** (Core,
remark after `def:polarisation`: "the minimiser is covariant under constant gauge
transformations"), at all data: a constant transformation preserves the axial gauge
(`IsAxialGauge.gauge`), which gives the regular data (`stepBackgroundField_gauge`); the other
data are not regular after the transformation either (`isRegularData_gauge_iff`), and both
minimisers are the junk value `1`, which a constant transformation fixes. -/
theorem stepBackgroundField_gauge_const
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (V : Data G S) (w : G.carrier) :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v (V.gauge fun _ ↦ w) =
      (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V).gauge fun _ ↦ w := by
  by_cases hV : IsRegularData hr D W V a₁v
  · exact stepBackgroundField_gauge hRM hWL hW H ha₁ hV _
      fun _ hF ↦ hF.gauge fun _ _ _ ↦ rfl
  · have hV' : ¬IsRegularData hr D W (V.gauge fun _ ↦ w) a₁v :=
      (isRegularData_gauge_iff hr D W V _ a₁v).not.2 hV
    rw [stepBackgroundField, stepBackgroundField, axialMinimiser_of_not_isRegularData hV,
      axialMinimiser_of_not_isRegularData hV', Data.background_gauge,
      ← SupportField.extend_gauge]
    congr 1
    funext b
    simp [SupportField.gauge]

/-- **`U_{n+1}(V^w) = U_{n+1}(V)^w`** for a constant gauge transformation `w` with values in `G`,
at all data, as configurations of the torus (`stepBackgroundField_gauge_const` with `W = 𝕋`). -/
theorem stepBackground_gauge_const
    (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (V : Data G S) (w : G.carrier) :
    D.stepBackground hr hG 𝔱 a₀v a₁v (V.gauge fun _ ↦ w) =
      (D.stepBackground hr hG 𝔱 a₀v a₁v V).gauge fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  rw [stepBackground, stepBackground, stepBackgroundField_gauge_const hRM
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ H ha₁ V w]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
