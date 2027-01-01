module

public import CoreLean.GridCellBase
public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport

/-!
# The rows of a curve of data

A curve `𝖣_σ` of data near those of a centre `Z` gives the curve of its rows
`b(σ) = (1/i)log(𝖣_σ(𝖣^r)⁻¹)` on the bonds of the layers in a support.  If the curve of data is
differentiable at `σ = 0` with values in `G^c`, then the rows are differentiable with a derivative in
`𝔤^c`, and the data are `e^{ib(σ)}𝖣^r` (Core, `def:chain-pair`(ii), `lem:complex-minimisers`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_hasDerivAt_centredRows`: the curve of the rows.
* `CoreLean.WilsonLoop.ComplexData.toLayer_gauge_apply`: the transform of data on the bonds of the
  layers.

## References

* Core `def:chain-pair`(ii), `lem:complex-minimisers`, `lem:problem-covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages SequenceIndex RetainedVariational Filter GridMaps

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transform of data on the bonds of the layers** (Core, `lem:problem-covariance`): it is the
transform by the values of the gauge transformation at the ends of the bond. -/
theorem ComplexData.toLayer_gauge_apply (D : DomainSeq S e he R) (V : ComplexData N S)
    (u : Site S.size → (Mat)ˣ) (c : LBond D.toSeqDom) :
    (V.gauge u).toLayer D c = gaugeLayerData D.toSeqDom (V.toLayer D)
      (fun x ↦ u (x.cast D.size_eq_N0.symm)) c := by
  have hcrd (x : Site S.size) : crd D.toSeqDom 0 (S.emb x) = x.cast D.size_eq_N0 := by
    have h := D.ef_eq_emb (x.cast D.size_eq_N0)
    rw [Site.cast_cast, Site.cast_rfl] at h
    rw [← h]
    exact crd_ef0 _
  have h₁ : crd D.toSeqDom 0 c.1.2.1 =
      ((S.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0 :=
    (congrArg (crd D.toSeqDom 0) (D.emb_centre_lbondSite c)).symm.trans (hcrd _)
  have h₂ : crd D.toSeqDom 0 (D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2) =
      ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)).cast D.size_eq_N0 := by
    have h : S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
        D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 :=
      (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))
    exact (congrArg (crd D.toSeqDom 0) h).symm.trans (hcrd _)
  refine (congrFun (congrFun (ComplexData.gauge_apply_of_le V u c.2.1) c.1.2.2)
    (D.lbondSite c)).trans ?_
  change _ = u ((crd D.toSeqDom 0 c.1.2.1).cast D.size_eq_N0.symm) * V.toLayer D c *
    (u ((crd D.toSeqDom 0 (D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2)).cast D.size_eq_N0.symm))⁻¹
  rw [h₁, h₂, Site.cast_cast, Site.cast_cast, Site.cast_rfl, Site.cast_rfl]
  rfl

namespace DomainSeq

/-- **The rows of a curve of data near those of a centre** (Core, `def:chain-pair`(ii),
`lem:complex-minimisers`): there is `c > 0`, depending on `G` only, with the following property.  Let
the data `V_0` be a move of those of the centre by at most `ϑ ≤ c` on the bonds of the layers in `W`,
and let the curve `V_σ` be differentiable at `σ = 0` there, with values in `G^c` near `0`.  Then the
rows of `V_σ` are differentiable at `0` with a derivative in `𝔤^c`, they lie in `𝔤^c` near `0`, the
rows of `V_0` are at most `ϑ`, and near `0` the data, continued by those of the centre, are
`e^{ib(σ)}𝖣^r`. -/
theorem exists_hasDerivAt_centredRows (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R) (W : Finset (Site S.size)) (Z : MinimiserCentre G S) {ϑ : ℝ},
      0 ≤ ϑ → ϑ ≤ c → ∀ V : ℂ → ComplexData N S,
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
        (Z.data.toComplex i) ϑ (V 0 i)) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W,
        DifferentiableAt ℂ (fun σ ↦ (V σ i b.1 b.2 : Mat)) 0) →
      (∀ᶠ σ in 𝓝 (0 : ℂ), ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W,
        V σ i b.1 b.2 ∈ G.complexified) →
      D.centredRows W Z (V 0) ∈ rowPolydiscC G (LBond D.toSeqDom) ϑ ∧
      ∃ δ : LBond D.toSeqDom → Mat, (∀ c, δ c ∈ G.lieC) ∧
        HasDerivAt (fun σ ↦ D.centredRows W Z (V σ)) δ 0 ∧
        ∀ᶠ σ in 𝓝 (0 : ℂ), (∀ c, D.centredRows W Z (V σ) c ∈ G.lieC) ∧
          (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) (V σ)
            Z.data.toComplex).toLayer D =
            retainedBackgroundMovedData (Z.data.toLayer D) (D.centredRows W Z (V σ)) := by
  obtain ⟨r₀, hr₀, hr₀', hrow⟩ := exists_layerRows_one_mem_rowPolydiscC G
  refine ⟨min (r₀ / 4) (1 / 4), by positivity, min_le_right _ _, ?_⟩
  intro S e he R _ D W Z ϑ hϑ hϑc V hmove hdiff hmem
  have hϑ₁ : ϑ ≤ r₀ / 4 := hϑc.trans (min_le_left _ _)
  have hϑ₂ : ϑ ≤ 1 / 4 := hϑc.trans (min_le_right _ _)
  have hlog : ϑ < Real.log 2 := by linarith only [hϑ₂, Real.log_two_gt_d9]
  have hcx : G.carrier ≤ G.complexified := G.carrier_le_complexified
  refine ⟨centredRows_mem_rowPolydiscC hG hϑ hlog hmove, ?_⟩
  -- the data, continued by those of the centre
  obtain ⟨T, hT⟩ : ∃ T : ℂ → LBond D.toSeqDom → (Mat)ˣ, T = fun σ ↦ (ComplexData.piecewise
    (fun i hi ↦ S.bondsWithin i hi W) (V σ) Z.data.toComplex).toLayer D := ⟨_, rfl⟩
  have hin {c : LBond D.toSeqDom}
      (hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W) (σ : ℂ) :
      T σ c = V σ c.scale c.1.2.2 (D.lbondSite c) := by
    rw [hT]
    exact ComplexData.piecewise_apply_of_mem (b := (c.1.2.2, D.lbondSite c)) c.2.1 hc
  have hout {c : LBond D.toSeqDom}
      (hc : (c.1.2.2, D.lbondSite c) ∉ S.bondsWithin c.scale c.2.1 W) (σ : ℂ) :
      T σ c = Z.data.toLayer D c := by
    rw [hT]
    exact ComplexData.piecewise_apply_of_notMem (b := (c.1.2.2, D.lbondSite c)) c.2.1 hc
  have hTd (c : LBond D.toSeqDom) : DifferentiableAt ℂ (fun σ ↦ (T σ c : Mat)) 0 := by
    by_cases hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W
    · simp only [hin hc]
      exact hdiff c.scale c.2.1 (c.1.2.2, D.lbondSite c)
        (Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hc⟩)
    · simp only [hout hc]
      exact differentiableAt_const _
  have hT₀ (c : LBond D.toSeqDom) :
      ‖((T 0 c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * ϑ := by
    have h := (isMoveOn_piecewise_centre hG hϑ hmove _ c.2.1).norm_mul_inv_sub_one_le
      (hϑ₂.trans (by norm_num)) (D.mem_layerBonds_lbondSite c)
    rw [hT]
    exact h
  have hquot (c : LBond D.toSeqDom) : DifferentiableAt ℂ
      (fun σ ↦ ((T σ c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat)) 0 := by
    simp only [Units.val_mul]
    exact (hTd c).mul_const _
  -- near `0` the quotients are close to `1`, with values in `G^c`
  have hnear : ∀ᶠ σ in 𝓝 (0 : ℂ), ∀ c : LBond D.toSeqDom,
      ‖((T σ c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < r₀ := by
    refine eventually_all.2 fun c ↦ ?_
    have h : ContinuousAt (fun σ ↦ ‖((T σ c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat) - 1‖) 0 :=
      ((hquot c).continuousAt.sub continuousAt_const).norm
    exact h.eventually_lt_const ((hT₀ c).trans_lt (by linarith only [hϑ₁, hr₀]))
  have hrowsC : ∀ᶠ σ in 𝓝 (0 : ℂ), ∀ c, D.centredRows W Z (V σ) c ∈ G.lieC := by
    filter_upwards [hnear, hmem] with σ hσ hσ' c
    have h := (hrow (fun c ↦ T σ c * (Z.data.toLayer D c)⁻¹) r₀ hr₀.le le_rfl (fun c ↦ ?_)
      fun c ↦ (hσ c).le).1 c
    · have he : WilsonLoop.layerRows (fun c ↦ T σ c * (Z.data.toLayer D c)⁻¹) 1 c =
          D.centredRows W Z (V σ) c := by
        unfold centredRows WilsonLoop.layerRows
        rw [hT, Pi.one_apply, inv_one, mul_one]
      rwa [he] at h
    · refine (le_sup_left : G.complexified ≤ _) (G.complexified.mul_mem ?_
        (G.complexified.inv_mem (hcx (Z.data.toLayer_mem D c))))
      by_cases hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W
      · rw [hin hc]
        exact hσ' c.scale c.2.1 (c.1.2.2, D.lbondSite c)
          (Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hc⟩)
      · rw [hout hc]
        exact hcx (Z.data.toLayer_mem D c)
  have hone (c : LBond D.toSeqDom) :
      ‖((T 0 c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1 :=
    (hT₀ c).trans_lt (by linarith only [hϑ₂])
  -- the derivative
  have hd : DifferentiableAt ℂ (fun σ ↦ D.centredRows W Z (V σ)) 0 := by
    refine differentiableAt_pi.2 fun c ↦ ?_
    have h₁ : DifferentiableAt ℂ (fun σ ↦ LogM ((T σ c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat)) 0 :=
      DifferentiableAt.comp (g := LogM)
        (f := fun σ ↦ ((T σ c * (Z.data.toLayer D c)⁻¹ : (Mat)ˣ) : Mat)) (0 : ℂ)
        (analyticOnNhd_LogM _ (hone c)).differentiableAt (hquot c)
    have h₂ := h₁.const_smul (-Complex.I)
    refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)
    rw [hT]
    rfl
  refine ⟨deriv (fun σ ↦ D.centredRows W Z (V σ)) 0, fun c ↦ ?_, hd.hasDerivAt, ?_⟩
  · -- the space `𝔤^c` is closed
    have hclosed : IsClosed (G.lieC : Set Mat) :=
      Submodule.isClosed_of_finiteDimensional (G.lieCSubmodule hG)
    have h := (hasDerivAt_pi.1 hd.hasDerivAt c).tendsto_slope
    refine hclosed.mem_of_tendsto h ?_
    have hev : ∀ᶠ σ in 𝓝[≠] (0 : ℂ), ∀ c, D.centredRows W Z (V σ) c ∈ G.lieC :=
      hrowsC.filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with σ hσ
    rw [slope_def_module]
    exact (G.lieCSubmodule hG).smul_mem _
      ((G.lieCSubmodule hG).sub_mem (hσ c) (hrowsC.self_of_nhds c))
  · filter_upwards [hrowsC, hnear] with σ hσ hσ'
    refine ⟨hσ, funext fun c ↦ ?_⟩
    have h := expU_I_smul_layerRows_mul (V := T σ) (V₀ := Z.data.toLayer D) (c := c)
      ((hσ' c).trans_le (hr₀'.trans (by norm_num)))
    rw [hT] at h
    exact h.symm

end DomainSeq

end CoreLean.WilsonLoop
