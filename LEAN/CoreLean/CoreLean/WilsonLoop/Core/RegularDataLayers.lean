module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.MinimalOrbitGauge
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The problem of a sequence reads the data on the bonds of its layers

The regularity of data (`def:regular-data` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is a condition on the plaquettes of the layers of a
sequence of domains.  At a bond of such a plaquette with an end in `Ω_i` the datum is `V_i`, and the
bond is a bond of the layer `i`; at the others it is the average of `V_{i-1}` over the blocks of the
bond, which lie in `Ω_{i-1} \ Ω_i`, so it reads `V_{i-1}` on bonds of the layer `i - 1`.  So the
regularity, like the constraints `𝔙_W(V)`, reads the data on the bonds of the layers only.

With the uniqueness of the minimiser, data which agree with a gauge transform of `V` where the
problem reads them have a minimiser which is a gauge transform of that of `V`, for every gauge
transformation (it need not preserve the axial gauge, as in `axialMinimiser_gauge`).

## Main statements

* `CoreLean.WilsonLoop.Data.EqOnLayers.eqOnBondsIn_dataPlaqField`,
  `Data.EqOnLayers.isRegularData_iff`, `Data.EqOnLayers.isRegularData_iff_of_univ`: the regularity
  on a set reads the data on the bonds of the layers with both ends in it.
* `CoreLean.WilsonLoop.Data.EqOnLayers.axialMinimiser_eq`: data which agree there have the same
  minimiser in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.exists_axialMinimiser_eq_gauge`: the
  minimisers of two data, one of which agrees with a gauge transform of the other where the problem
  reads them.

## References

* Core, `def:regular-data` and the remark after it, `lem:average`(ii), `def:regular-fields`(ii),
  `lem:problem-covariance`, `thm:minimiser`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

namespace Data.EqOnLayers

/-- **The data on the plaquettes of the layers read the data on the bonds of the layers only**
(Core, `def:regular-data`, `def:support`(ii), the remark after `def:support`, with
`lem:average`(ii)): let `D` be a sequence of domains with `2L ≤ RM` and `W` a set with the collar of
the width `2 a₁` about `Ω₁` (`DomainSeq.HasCollar`: a support of `def:support` with `R₂ M₁ ≥ 2`, or
the torus).  If two data agree at the bonds of the layers with both ends in `W` (`Data.EqOnLayers`),
their data on the plaquettes of the layers with the corners in `W` agree.

It is `eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks` (`Core/LayerLocality.lean`) for such a
set (`DomainSeq.HasCollar.containsPlaquetteBlocks`). -/
theorem eqOnBondsIn_dataPlaqField (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) {j : ℕ} (hj : j ≤ S.k)
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D.layerPlaquettes j hj)
    (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W) :
    EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
      (dataPlaqField hr D V' j hj) :=
  h.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks hRM (hW.containsPlaquetteBlocks hRM)
    hj hp hpW

/-- **The regularity on a support reads the data on the bonds of the layers with both ends in it
only** (Core, `def:regular-data`, `def:support`(ii), the remark after `def:support`), for a set `W`
with the collar of the width `2 a₁` about `Ω₁` (`DomainSeq.HasCollar`), if `2L ≤ RM`: data which
agree at these bonds (`Data.EqOnLayers`) are regular on `W` with the same constants. -/
theorem isRegularData_iff (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) {ε₁ : ℝ} :
    IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr_on fun _ hj _ hp hpW ↦ h.eqOnBondsIn_dataPlaqField hRM hW hj hp hpW

/-- **The minimiser reads the data on the bonds of the layers only** (Core, `thm:minimiser`,
`def:regular-fields`(ii), `def:axial-gauge`): on a set `W` with the collar of the width `2 a₁` about
`Ω₁` (`DomainSeq.HasCollar`), data which agree at the bonds of the layers with both ends in `W` have
the same minimiser in the axial gauge.  No uniqueness of the minimiser is used. -/
theorem axialMinimiser_eq (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) (hG : G.LieInput)
    (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  h.axialMinimiser_eq_of_containsLayerBlocks (h.isRegularData_iff hRM hW)
    (hW.containsLayerBlocks hRM) hW.Ω_one_subset

/-- Data which agree on the bonds of all layers are regular on every set `W` with the same
constants (Core, `def:regular-data`), if `2L ≤ RM`: `W` need not contain the blocks which the
regularity on it reads. -/
theorem isRegularData_iff_of_univ (h : V.EqOnLayers D univ V') (hRM : 2 * S.L ≤ R * S.L ^ e)
    {ε₁ : ℝ} : IsRegularData hr D W V ε₁ ↔ IsRegularData hr D W V' ε₁ :=
  isRegularData_congr fun _ hi _ hp ↦
    h.eqOnBondsIn_dataPlaqField hRM DomainSeq.hasCollar_univ hi hp (subset_univ _)

omit [CompactSpace G.carrier] in
/-- Data which agree on the bonds of all layers agree on those of the layers in `W`. -/
theorem of_univ (h : V.EqOnLayers D univ V') (W : Finset (Site S.size)) : V.EqOnLayers D W V' :=
  ⟨fun j hj b hb _ _ ↦ h.layer j hj b hb (mem_univ _) (mem_univ _)⟩

end Data.EqOnLayers

/-- **The minimisers of two data, one of which agrees with a gauge transform of the other where the
problem reads them, are gauge transforms of each other** (Core, `lem:problem-covariance` with the
uniqueness of `thm:minimiser`(ii)), for every gauge transformation `u` and data regular with the
constant `a^v_1`.  If `u` preserves the axial gauge, the minimiser is transformed by `u` itself
(`DomainSeq.MinimiserUniquenessHyp.axialMinimiser_gauge`). -/
theorem DomainSeq.MinimiserUniquenessHyp.exists_axialMinimiser_eq_gauge [NeZero N] [NeZero R]
    {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) (hV : IsRegularData hr D W V a₁v)
    (hV' : IsRegularData hr D W V' a₁v) (u : Site S.size → G.carrier)
    (h : V'.EqOnProblem D W (V.gauge u)) :
    ∃ w : Site S.size → G.carrier,
      axialMinimiser hr D W hG 𝔱 a₀v a₁v V' = (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).gauge w :=
  H.minimalOrbit.exists_eq_gauge_of_isMinimal_gauge H.a₁v_nonneg le_rfl hV u
    (H.isMinimal_axialMinimiser 𝔱 hV)
    ((isMinimal_congr (fieldsWithData_congr h) _).1 (H.isMinimal_axialMinimiser 𝔱 hV'))

end WilsonLoop

end CoreLean

end
