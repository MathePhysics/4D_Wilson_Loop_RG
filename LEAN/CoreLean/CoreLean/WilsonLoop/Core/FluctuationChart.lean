import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.FluctuationCoordinates
import CoreLean.WilsonLoop.GaugeGroup.AdaptedChart
import CoreLean.WilsonLoop.Core.UnitAverageContinuity

/-!
# The coordinates of the fluctuation are a chart adapted to the averages

The proof of `thm:fluctuation-coordinates`(iii) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) changes variables from the gauge field `V_j` on `𝖻'` to
its averages `W` on `𝖼'` and the coordinates `B̃` on `𝖻'^*`.  The general change of variables is
`IsAdaptedChart.integral_eq` (`GaugeGroup/AdaptedChart.lean`), for any map `M` of the fields on
`β ≃ σ ⊕ κ` and coordinates `Ψ` adapted to it.  This file instantiates it on the unit lattice:
`β = 𝖻'`, `σ = 𝖻'^*`, `κ = 𝖼'` through the central bonds (`CoordinateSets.bondEquiv`), `M` the
averages on `𝖼'` completed by the fixed field (`glueAverage`), `Ψ = fluctCoord` on
`𝒲 × {‖B̃‖_∞ ≤ a_8}`, and the derivative `D z` of `M` in exponential charts the linear part
`L Q̃` of the averages at `z` (`def:unit-average`(i)), read on the functions with values in `𝔤`
(`averageChartDeriv`).

## Main definitions

* `CoreLean.WilsonLoop.glueAverage`: the averages `M(V)` on `𝖼'` of a gauge field `V` on `𝖻'`,
  completed by the fixed field.
* `CoreLean.WilsonLoop.averageChartDeriv`: `X ↦ (proj (L Q̃(z) X)(c))_c`, the derivative of
  `glueAverage` at `z` in the exponential charts centred at `z` and `M(z)`.

## Main statements

* `CoreLean.WilsonLoop.continuousAt_glueAverage`, `hasFDerivAt_glueAverage_chart`,
  `continuousAt_averageChartDeriv`: where the loops of the bonds of `𝖼'` lie strictly inside the
  ball of radius `r_G`, `M` is continuous, `averageChartDeriv` is its derivative in exponential
  charts and depends continuously on the field (`def:average`, `eq:average`,
  `def:unit-average`(i); cf. `lem:average-domain`(ii), more general: no bound on the plaquettes).
* `CoreLean.WilsonLoop.avgLoopsLtAt_glue_fluctCoord`: the loops of the bonds of `𝖼'` of
  `Ψ(W, B̃)` lie strictly inside the ball.
* `CoreLean.WilsonLoop.continuousOn_fluctCoord`: `Ψ` is continuous on `𝒲 × {‖B̃‖_∞ ≤ a_8}`.
* `CoreLean.WilsonLoop.kappaBlock_averageChartDeriv`, `det_kappaBlock_averageChartDeriv`: the
  block `∂_κ M(z)` of `averageChartDeriv z` on the central bonds is the direct sum of the real
  linear maps `L q_c` of `𝔤` formed at `z` (`unitQcLie`), and `det ∂_κ M(z) = ∏_c det(L q_c)`.
* `CoreLean.WilsonLoop.isRealUnitAverage_glue_fluctCoord`: at `Ψ(W, B̃)` the maps `L q_c` are
  invertible and real (`lem:unit-average-bond`(i), (iv)).
* `CoreLean.WilsonLoop.det_kappaBlock_averageChartDeriv_ne_zero`: `∂_κ M` is invertible on the
  image of `Ψ` (the step "`det(q + P) > 0`" of the proof of `thm:fluctuation-coordinates`(iii)).
* `CoreLean.WilsonLoop.isAdaptedChart_fluctCoord`: `Ψ` is a chart adapted to `M`.

## Implementation notes

* **The block on the central bonds.**  The Core computes the Jacobian at `V^ref_W`, in the charts
  centred at `V^ref_W(b₀(c))`, where the derivative is `q + P = q(I - q⁻¹K)⁻¹`
  (`eq:central-jacobian`).  Here the charts are centred at `Ψ(W, B̃)` (ledger #294): the derivative
  is `L q_c` of the configuration `e^{iB'}V^ref_W` itself.  That this configuration satisfies the
  hypothesis of `lem:unit-average-bond` (at twice the Core's radius, `IsNearTrivialWith.move`) is
  ours, after the remark before that lemma; then `lem:unit-average-bond`(i) makes `L q_c`
  invertible.  The identity between the Jacobian of the chart and `eq:jacobian` is
  `chartJacobian_eq_fluctJacobian`, in `Core/FluctuationJacobian.lean`; through
  `det_kappaBlock_averageChartDeriv` it is the identity `|det L q_c(Ψ)| = σ₀|det L q_c|/(σ(B'(b₀))
  det(I - q⁻¹K_c))` at each `c`, `eq:central-change`.
* **The continuity of `Ψ`** (`continuousOn_fluctCoord`) rests on the continuity in the
  configuration of `C`, `h` and the fixed point `D̃` (`Core/UnitAverageContinuity.lean`).
* **The derivative.**  The chart expression `X ↦ log_{M(z)} M(e^{iX} z)` is, near `X = 0`, the
  projection onto `𝔤` of `F(X)(c) = (1/i) log(M(e^{iX} z)(c) M(z)(c)⁻¹)` of `eq:unit-average`
  (`LieSpace.logChart_eq_proj_smul_logM`), whose derivative at `0` is `L Q̃` by definition
  (`unitQ`).  Upstream's proof on the multiscale lattices takes the same derivative
  (`CoreLean.RetainedUnit.CoordFamily.Dz`, `hasFDerivAt_Ehat`,
  `RetainedFluctuationJacobian.lean`).

## References

* Core, `thm:fluctuation-coordinates`(iii) and its proof, `def:average`, `eq:average`,
  `def:unit-average`(i), (ii), `lem:average-domain`(ii), `lem:unit-average-bond`(i), (iv),
  `eq:central-jacobian`, `eq:central-change`.
-/

open Function MeasureTheory Filter Topology Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open GaugeGroup

namespace WilsonLoop

/-! ### The averages of the fields on `𝖻'` and their derivative in exponential charts -/

section Averages

variable {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) {m : ℕ} {r : ℝ}
  (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * m)] (S : CoordinateSets L m) (F : GField G (L * m))

/-- **The averages on `𝖼'` of a gauge field on `𝖻'`, completed by the fixed field** (Core,
`thm:fluctuation-coordinates`(i), (iii)): `V ↦ M(V)`, the averages at the bonds of `𝖼'` of the gauge
field equal to `V` on `𝖻'` and to `F` elsewhere. -/
def glueAverage (V : S.fine → G.carrier) : S.coarse → G.carrier :=
  coarseAverage hr S (GField.glue S.fine V F)

theorem glueAverage_apply (V : S.fine → G.carrier) (c : S.coarse) :
    glueAverage hr S F V c = blockAverage G hr L (GField.glue S.fine V F) c.1.1 c.1.2 :=
  rfl

variable (r) in
/-- **The derivative of the averages in exponential charts** (Core, `def:unit-average`(i), the
proof of `thm:fluctuation-coordinates`(iii)): at a gauge field `z` on `𝖻'`, the real linear map
`X ↦ (proj (L Q̃ X)(c))_{c ∈ 𝖼'}` of the functions on `𝖻'` with values in `𝔤` (extended by zero),
`Q̃` being formed at `z` completed by the fixed field (`compressForms`).  Where the loops of the
bonds of `𝖼'` lie strictly inside the ball of radius `r_G`, it is the derivative at `0` of
`X ↦ log_{M(z)} M(e^{iX} z)` (`hasFDerivAt_glueAverage_chart`). -/
def averageChartDeriv (z : S.fine → G.carrier) :
    (S.fine → LieSpace hG) →L[ℝ] (S.coarse → LieSpace hG) :=
  LinearMap.toContinuousLinearMap (compressForms hG S.fine S.coarse
    (((L : ℂ) • unitQ r L (GField.glue S.fine z F).toConfig).toLinearMap.restrictScalars ℝ))

omit [CompactSpace G.carrier] in
theorem averageChartDeriv_apply (z : S.fine → G.carrier) (X : S.fine → LieSpace hG)
    (c : S.coarse) :
    averageChartDeriv hG r S F z X c = LieSpace.proj hG
      ((L : ℂ) • unitQ r L (GField.glue S.fine z F).toConfig (lieForm hG S.fine X) c.1.1 c.1.2) :=
  rfl

variable {hG S F}

variable {z : S.fine → G.carrier}

omit [CompactSpace G.carrier] in
/-- **The components of `averageChartDeriv` through `F`**: the component at `c ∈ 𝖼'` of
`averageChartDeriv z` is the projection onto `𝔤` of the derivative at `0` of `F(·)(c)`
(`eq:unit-average`, formed at `z` completed by the fixed field), on the forms extended by zero. -/
theorem proj_comp_averageChartDeriv (hL : 0 < L) (z : S.fine → G.carrier) (c : S.coarse) :
    (ContinuousLinearMap.proj c).comp (averageChartDeriv hG r S F z) =
      (LinearMap.toContinuousLinearMap (LieSpace.proj hG)).comp
        (((fderiv ℂ (fun B ↦ unitAvgLog r L (GField.glue S.fine z F).toConfig B c.1.1 c.1.2)
          0).restrictScalars ℝ).comp (LinearMap.toContinuousLinearMap (lieForm hG S.fine))) := by
  ext X : 1
  simp [averageChartDeriv_apply, unitQ_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.ne' : (L : ℂ) ≠ 0)]

omit [CompactSpace G.carrier] in
/-- **`L Q̃` depends continuously on the field** (Core, `def:average`, `eq:average`,
`def:unit-average`(i); cf. `lem:average-domain`(ii)): where the loops of the bonds of `𝖼'` of `z`
completed by the fixed field lie strictly inside the ball of radius `r ≤ 1`, `averageChartDeriv` is
continuous at `z`.  This is more general than the Core's statement, which assumes small plaquettes
(`lem:average-domain`): only the loops of the bonds of `𝖼'` are asked to lie in the ball.
The component at `c` is the projection onto `𝔤` of `D_B F(0)(c)`, which is continuous in the
configuration (`continuousAt_fderiv_unitAvgLog_apply`; upstream proves the same continuity on the
multiscale lattices, `CoreLean.RetainedUnit.CoordFamily.continuousAt_AcL`). -/
theorem continuousAt_averageChartDeriv (hL : Odd L) (hr₁ : r ≤ 1) {z : S.fine → G.carrier}
    (hz : ∀ c ∈ S.coarse, (GField.glue S.fine z F).toConfig.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (averageChartDeriv hG r S F) z := by
  have hV : Continuous fun z' : S.fine → G.carrier ↦ (GField.glue S.fine z' F).toConfig :=
    GField.continuous_toConfig.comp (GField.continuous_glue_left S.fine F)
  set π :=
    ContinuousLinearMap.piEquivL ℝ (S.fine → LieSpace hG) fun _ : S.coarse ↦ LieSpace hG
  have hD : averageChartDeriv hG r S F =
      fun z' ↦ π fun c ↦ (ContinuousLinearMap.proj c).comp (averageChartDeriv hG r S F z') := by
    funext z'
    ext X c
    rfl
  rw [hD]
  refine π.continuous.continuousAt.comp
    (continuousAt_pi.2 fun c ↦ ?_)
  simp only [proj_comp_averageChartDeriv hL.pos]
  refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_ continuousAt_const)
  exact (ContinuousLinearMap.restrictScalarsIsometry ℂ (Form1 N (L * m)) Mat ℝ
    ℝ).continuous.continuousAt.comp (f := fun z' ↦ fderiv ℂ
      (fun B ↦ unitAvgLog r L (GField.glue S.fine z' F).toConfig B c.1.1 c.1.2) 0)
    ((continuousAt_fderiv_unitAvgLog_apply hL hr₁ (hz c.1 c.2)).comp_of_eq hV.continuousAt rfl)

/-- **The averages are continuous where the loops lie strictly inside the ball** (Core,
`def:average`, `eq:average`; cf. `lem:average-domain`(ii)): if the loops of the bonds of `𝖼'` of `z`
completed by the fixed field lie strictly inside the ball of radius `r_G`, `M` is continuous at `z`,
the average taking the first branch of `eq:average` near `z`.  This is more general than the Core's
`lem:average-domain`(ii), which assumes small plaquettes. -/
theorem continuousAt_glueAverage (hL : Odd L) (hm : 2 ≤ m)
    (hz : ∀ c ∈ S.coarse, (GField.glue S.fine z F).toConfig.AvgLoopsLtAt r L c.1 c.2) :
    ContinuousAt (glueAverage hr S F) z := by
  refine continuousAt_pi.2 fun c ↦ ?_
  have hU : ∀ σ w, Continuous fun V : S.fine → G.carrier ↦
      (((GField.glue S.fine V F).toConfig σ w : GLN) : Mat) := fun σ w ↦
    Units.continuous_val.comp (continuous_subtype_val.comp
      ((continuous_apply w).comp
        ((continuous_apply σ).comp (GField.continuous_glue_left S.fine F))))
  have hev := Config.eventually_avgLoopsLtAt (fun σ w ↦ (hU σ w).continuousAt) (hz c.1 c.2)
  refine ContinuousOn.continuousAt ?_ hev
  exact continuousOn_blockAverage_apply hr hL hm c.1.1 c.1.2
    (fun σ w _ _ ↦ ((continuous_apply w).comp ((continuous_apply σ).comp
      (GField.continuous_glue_left S.fine F))).continuousOn)
    fun _ h ↦ h.avgLoopsAt

/-- **The derivative of the averages in exponential charts** (Core, `def:unit-average`(i), the
proof of `thm:fluctuation-coordinates`(iii)): if the loops of the bonds of `𝖼'` of `z` completed by
the fixed field lie strictly inside the ball of radius `r_G`, the derivative at `0` of
`X ↦ log_{M(z)} M(e^{iX} z)` is `averageChartDeriv z`.  Near `0` the chart expression is the
projection onto `𝔤` of `F(X)` (`eq:unit-average`), whose derivative at `0` is `L Q̃`. -/
theorem hasFDerivAt_glueAverage_chart (hL : Odd L) (hm : 2 ≤ m)
    (hz : ∀ c ∈ S.coarse, (GField.glue S.fine z F).toConfig.AvgLoopsLtAt r L c.1 c.2) :
    HasFDerivAt (fun X ↦ LieSpace.logChartAt hG (glueAverage hr S F z)
      (glueAverage hr S F (LieSpace.expChartAt z X))) (averageChartDeriv hG r S F z) 0 := by
  set V := (GField.glue S.fine z F).toConfig
  have hM := (continuousAt_glueAverage hr hL hm hz).comp_of_eq
    (LieSpace.continuous_expChartAt (hG := hG) z).continuousAt (LieSpace.expChartAt_zero z)
  rw [hasFDerivAt_pi']
  intro c
  -- `F(·)(c)` is holomorphic at `0`, with the derivative `L Q̃(·)(c)`
  have hd : DifferentiableAt ℂ (fun B ↦ unitAvgLog r L V B c.1.1 c.1.2) 0 := by
    refine (analyticOnNhd_unitAvgLog_apply_of_forall hL hr.lt_one.le (s := {0}) (hz c.1 c.2)
      ?_ 0 rfl).differentiableAt
    rintro B rfl
    simp only [AverageHolo.moveC_zero, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    exact ⟨hz c.1 c.2, one_pos⟩
  have hg : HasFDerivAt
      (fun X ↦ LieSpace.proj hG (unitAvgLog r L V (lieForm hG S.fine X) c.1.1 c.1.2))
      ((ContinuousLinearMap.proj c).comp (averageChartDeriv hG r S F z)) 0 := by
    set ι := LinearMap.toContinuousLinearMap (lieForm hG S.fine)
    have h1 : HasFDerivAt (fun B ↦ unitAvgLog r L V B c.1.1 c.1.2)
        ((fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1.1 c.1.2) 0).restrictScalars ℝ) (ι 0) := by
      rw [map_zero]
      exact hd.hasFDerivAt.restrictScalars ℝ
    rw [proj_comp_averageChartDeriv hL.pos]
    exact (LinearMap.toContinuousLinearMap (LieSpace.proj hG)).hasFDerivAt.comp 0
      (h1.comp 0 ι.hasFDerivAt)
  -- near `0`, the chart expression is the projection of `F(X)(c)`
  have hev : ∀ᶠ X in 𝓝 (0 : S.fine → LieSpace hG),
      ‖(((glueAverage hr S F (LieSpace.expChartAt z X) c * (glueAverage hr S F z c)⁻¹ :
        G.carrier) : GLN) : Mat) - 1‖ ≤ r := by
    have hcont : ContinuousAt (fun X ↦ (((glueAverage hr S F (LieSpace.expChartAt z X) c *
        (glueAverage hr S F z c)⁻¹ : G.carrier) : GLN) : Mat)) 0 :=
      Units.continuous_val.continuousAt.comp (continuous_subtype_val.continuousAt.comp
        (((continuous_apply c).continuousAt.comp hM).mul continuousAt_const))
    have h0 : (((glueAverage hr S F (LieSpace.expChartAt z (0 : S.fine → LieSpace hG)) c *
        (glueAverage hr S F z c)⁻¹ : G.carrier) : GLN) : Mat) = 1 := by
      simp [LieSpace.expChartAt_zero]
    filter_upwards [hcont.eventually (Metric.closedBall_mem_nhds _ hr.pos)] with X hX
    rwa [dist_eq_norm, h0] at hX
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hev] with X hX
  rw [LieSpace.logChartAt_apply, LieSpace.logChart_eq_proj_smul_logM hr hX]
  simp only [unitAvgLog, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, glueAverage_apply,
    coe_blockAverage_apply, GField.toConfig_glue_expChartAt, V]

/-! ### The block of `D z` on the central bonds -/

omit [CompactSpace G.carrier] in
/-- **`∂_κ M` is block diagonal** (Core, the proof of `thm:fluctuation-coordinates`(iii): "the
average on `c` depends on `z` through the value `z(b_0(c))` only"): at every gauge field `z` on
`𝖻'`, the component at `c ∈ 𝖼'` of the block of `averageChartDeriv z` on the central bonds, applied
to `ν`, is `L q_c ν(c)` compressed to `𝔤` (`unitQcLie`), `q_c` being formed at `z` completed by the
fixed field.  Of the central bonds, only `b_0(c)` enters the average of `c`
(`unitQ_single_unitCentralBond_of_ne`), for odd `L` and at least three blocks per side
(`m ≥ 3`). -/
theorem kappaBlock_averageChartDeriv_apply [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (z : S.fine → G.carrier) (ν : S.coarse → LieSpace hG) (c : S.coarse) :
    kappaBlock (S.bondEquiv hL) (averageChartDeriv hG r S F z) ν c =
      unitQcLie hG r L (GField.glue S.fine z F).toConfig c.1 (ν c) := by
  have e : lieForm hG S.fine (ContinuousLinearMap.piInr (S.bondEquiv hL) ℝ (LieSpace hG) ν) =
      ∑ c' : S.coarse, Form1.single (unitCentralBond L c'.1) (LieSpace.val (ν c')) :=
    lieForm_bondSplit_symm_zero S hL ν
  rw [kappaBlock_apply, averageChartDeriv_apply, e, map_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single c (fun c' _ hne ↦ unitQ_single_unitCentralBond_of_ne hL hm
      (fun h ↦ hne (Subtype.ext h)) _) (by simp)]
  rfl

omit [CompactSpace G.carrier] in
/-- **`∂_κ M` is block diagonal** (Core, the proof of `thm:fluctuation-coordinates`(iii)): the
block of `averageChartDeriv z` on the central bonds is the direct sum over `c ∈ 𝖼'` of the real
linear maps `L q_c` of `𝔤` (`unitQcLie`), at every gauge field `z` on `𝖻'`. -/
theorem kappaBlock_averageChartDeriv [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (z : S.fine → G.carrier) :
    kappaBlock (S.bondEquiv hL) (averageChartDeriv hG r S F z) =
      ContinuousLinearMap.pi fun c ↦ LinearMap.toContinuousLinearMap
        (unitQcLie hG r L (GField.glue S.fine z F).toConfig c.1) ∘L ContinuousLinearMap.proj c := by
  ext ν c : 2
  exact kappaBlock_averageChartDeriv_apply hL hm z ν c

omit [CompactSpace G.carrier] in
/-- **The determinant of `∂_κ M` is the product of those of the `L q_c`** (Core, the proof of
`thm:fluctuation-coordinates`(iii), the Jacobian of `κ_v` "the product over `c` of the factors
`eq:central-change`"): `det ∂_κ M(z) = ∏_{c ∈ 𝖼'} det(L q_c)`, the determinants being those of the
real linear maps of the functions on `𝖼'` with values in `𝔤` and of `𝔤`, `q_c` formed at `z`
completed by the fixed field.  At `z = Ψ(W, B̃)` these `q_c` are those of the recentred charts, not
the Core's `q_c` of `V^ref_W` (ledger #294). -/
theorem det_kappaBlock_averageChartDeriv [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (z : S.fine → G.carrier) :
    (kappaBlock (S.bondEquiv hL) (averageChartDeriv hG r S F z)).det =
      ∏ c : S.coarse, LinearMap.det (unitQcLie hG r L (GField.glue S.fine z F).toConfig c.1) := by
  rw [kappaBlock_averageChartDeriv hL hm, ContinuousLinearMap.det_pi]
  rfl

end Averages

/-! ### The coordinates of the fluctuation as an adapted chart -/

section Chart

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **The loops of `Ψ(W, B̃)` lie strictly inside the ball** (Core, the proof of
`thm:fluctuation-coordinates`): for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`, the loops of every bond of `𝖼'` of
`Ψ(W, B̃)` completed by the fixed field lie strictly inside the ball of radius `r_G`.  On the bonds
of the two blocks of the bond, the field is `e^{iB'} V^ref_W` (`toConfig_glue_apply_eq_moveC`),
with `‖B'‖_∞ ≤ a_7 < r_0`, and `lem:unit-average-bond` applies. -/
theorem avgLoopsLtAt_glue_fluctCoord (hL : Odd L) (hm : 2 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig.AvgLoopsLtAt r L c.1 c.2 := by
  have hS := hV.isCoordinateSetting W hW
  obtain ⟨u, A, h⟩ := hS.near c hc
  have hX := (hV.norm_lieForm_linearisedField_le hL hm ha₈' hW hB).trans_lt
    ((unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos).trans_lt
      (half_lt_self (unitRadius_pos hr.pos hL.pos)))
  refine (Config.avgLoopsLtAt_congr hL hm fun σ w hw hw' ↦
    hS.toConfig_glue_apply_eq_moveC (fun b ↦ fluctCoord_apply hG r L S _ B b) hc hw hw').2 ?_
  exact h.avgLoopsLtAt_moveC hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)
    ((blockNorm_le_norm c _).trans_lt hX)

/-- **`Ψ` is continuous** (Core, the proof of `thm:fluctuation-coordinates`(iii)):
`(W, B̃) ↦ Ψ(W, B̃)` is continuous on `𝒲 × {‖B̃‖_∞ ≤ a_8}`.  `W ↦ V^ref_W` is continuous on `𝒲`
by hypothesis, and so are `C_W B̃` (`continuousWithinAt_unitProj_apply`) and the linearising
transformation `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` (`continuousOn_unitLinearising`), where
`D̃_W` is the fixed point of a `1/2`-contraction which depends continuously on `W`, since
`‖C_W B̃‖_∞ ≤ a_7/2`.
Upstream proves the analogue on the multiscale lattices
(`CoreLean.RetainedUnit.CoordFamily.continuousOn_PsiG`). -/
theorem continuousOn_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ContinuousOn (uncurry fun W B ↦ fluctCoord hG r L S (Vref W) B)
      (𝒲 ×ˢ {B | ‖lieForm hG S.starBonds B‖ ≤ a₈}) := by
  set T := 𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈}
  intro q₀ hq₀
  -- `W ↦ V^ref_W` is continuous on `𝒲`
  have hVref : ContinuousWithinAt (fun q : (S.coarse → G.carrier) × _ ↦ Vref q.1) T q₀ :=
    (hV.continuousOn q₀.1 hq₀.1).comp continuousWithinAt_fst fun q hq ↦ hq.1
  have hVc : ContinuousWithinAt (fun q : (S.coarse → G.carrier) × _ ↦ (Vref q.1).toConfig) T q₀ :=
    GField.continuous_toConfig.continuousAt.comp_continuousWithinAt hVref
  -- `C_W B̃` is continuous, and lies in the ball of radius `a_7`
  have hlie : Continuous (lieForm hG S.starBonds) :=
    (lieForm hG S.starBonds).continuous_of_finiteDimensional
  have hC := continuousWithinAt_unitProj_apply hr hL (by omega) hVc
    (hV.isCoordinateSetting q₀.1 hq₀.1).near (hlie.comp continuous_snd).continuousWithinAt
  have hmaps : MapsTo (fun q : (S.coarse → G.carrier) × (S.starBonds → LieSpace hG) ↦
      ((Vref q.1).toConfig, unitProj r L (Vref q.1).toConfig S.coarse (lieForm hG S.starBonds q.2)))
      T {q | ∀ c ∈ S.coarse, (∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
        IsNearTrivialWith L G q.1 c (unitNearRadius r L) u A) ∧
          blockNorm L c q.2 ≤ unitFixedRadius r L} := fun q hq c hc ↦
    ⟨(hV.isCoordinateSetting q.1 hq.1).near c hc, (blockNorm_le_norm c _).trans
      (((hV.isCoordinateSetting q.1 hq.1).norm_unitProj_le_unitFixedRadius_div_two hr hL
        (by omega) ha₈' hq.2).trans (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le))⟩
  -- `B'_W(B̃)`, the linearising transformation of `C_W B̃`, is continuous
  have hB' : ContinuousWithinAt
      (fun q : (S.coarse → G.carrier) × _ ↦ linearisedForm hG r L S (Vref q.1).toConfig q.2) T q₀ :=
    ContinuousWithinAt.comp (x := q₀) (f := fun q : (S.coarse → G.carrier) × _ ↦
      ((Vref q.1).toConfig, unitProj r L (Vref q.1).toConfig S.coarse (lieForm hG S.starBonds q.2)))
      (continuousOn_unitLinearising hr hL (by omega) S.coarse _ (hmaps hq₀)) (hVc.prodMk hC) hmaps
  -- `Ψ(W, B̃)(b) = e^{iB'_W(B̃)(b)} V^ref_W(b)`
  refine continuousWithinAt_pi.2 fun b ↦ ?_
  have hX : ContinuousWithinAt
      (fun q : (S.coarse → G.carrier) × _ ↦ linearisedField hG r L S (Vref q.1).toConfig q.2 b)
      T q₀ :=
    (LinearMap.continuous_of_finiteDimensional (LieSpace.proj hG)).continuousAt
      |>.comp_continuousWithinAt <| (continuous_apply b.1.2).continuousAt.comp_continuousWithinAt
        ((continuous_apply b.1.1).continuousAt.comp_continuousWithinAt hB')
  exact (LieSpace.continuous_expChart.continuousAt.comp_continuousWithinAt hX).mul
    ((continuous_apply b.1.2).continuousAt.comp_continuousWithinAt
      ((continuous_apply b.1.1).continuousAt.comp_continuousWithinAt hVref))

/-- **The average at `Ψ(W, B̃)` is real and invertible on `𝖼'`** (Core, the proof of
`thm:fluctuation-coordinates`(iii), `lem:unit-average-bond`(i), (iv)): for `W ∈ 𝒲` and
`‖B̃‖_∞ ≤ a_8`, the maps `L q_c` formed at `Ψ(W, B̃)` completed by the fixed field are invertible
and real at the bonds of `𝖼'`.  On the bonds of `B^1(c)` this configuration is `e^{iB'}V^ref_W`
(`toConfig_glue_apply_eq_moveC`), with `‖B'‖_∞ ≤ a_7`, which satisfies the hypothesis of
`lem:unit-average-bond` with the gauge of `V^ref_W` and the radius
`(3/2)(a_7 + r_0²/(32 L³)) ≤ r_0²/(16 L³)` (`IsNearTrivialWith.move`); its form has values
in `𝔤`, the configuration being a gauge field.  Applying `lem:unit-average-bond` at
`e^{iB'}V^ref_W` is ours (the charts centred at `Ψ(W, B̃)`, ledger #294): the Core's proof of
(iii) does not, but the remark before `lem:unit-average-bond` says that its statements need of
the configuration only that it is, after a gauge transformation, a small complex field. -/
theorem isRealUnitAverage_glue_fluctCoord (hL : Odd L) (hm : 2 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    IsRealUnitAverage G r L (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig
      S.coarse := by
  have hS := hV.isCoordinateSetting W hW
  have hX := hV.norm_lieForm_linearisedField_le hL hm ha₈' hW hB
  have h3 := three_mul_unitFixedRadius_le_unitNearRadius (r := r) hL.pos
  have h32 := unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos
  have h1 := unitRadius_le_one (r := r) hL.pos
  have h64 := unitNearRadius_le_div_64 hr.pos hL.pos
  refine .of_isNearTrivialWith hG hr hL hm le_rfl fun c hc ↦ ?_
  obtain ⟨u, A, h⟩ := hS.near c hc
  have hXc := (blockNorm_le_norm c _).trans hX
  have h' := h.move (B := lieForm hG S.fine
    (linearisedField hG r L S (Vref W).toConfig B)) (by linarith)
  have h'' := (h'.congr_config fun σ w hw hw' ↦ hS.toConfig_glue_apply_eq_moveC
    (fun b ↦ fluctCoord_apply hG r L S _ B b) hc hw hw').mono
    (show 3 / 2 * (_ + unitNearRadius r L) ≤ 2 * unitNearRadius r L by linarith)
  exact ⟨u, _, h'', h''.valuedIn_lie hr (by linarith [hr.pos]) fun σ w _ _ ↦
    (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F σ w).2⟩

/-- **`∂_κ M` is invertible on the image of `Ψ`** (Core, the proof of
`thm:fluctuation-coordinates`(iii), `eq:central-jacobian`): at `z = Ψ(W, B̃)`, the block on the
central bonds of the derivative of the averages in exponential charts has a nonzero determinant.
Of the central bonds, the average at `c` reads only `b₀(c)`, so that the block is diagonal and its
determinant the product over `c ∈ 𝖼'` of the determinants of the real linear maps `L q_c` of `𝔤`
formed at `Ψ(W, B̃)` (`det_kappaBlock_averageChartDeriv`), which are invertible
(`isRealUnitAverage_glue_fluctCoord`).

The Core argues at `V^ref_W`, in the charts centred at `V^ref_W(b₀(c))`: the derivative there is
`q + P = q(I - q⁻¹K)⁻¹` with `det(q + P) > 0` (`eq:central-jacobian`).  The charts here are centred
at `Ψ(W, B̃)` (ledger #294), where the derivative is `L q_c` of the moved configuration itself;
its invertibility follows from `lem:unit-average-bond`(i) at that configuration, which by ours
`IsNearTrivialWith.move` satisfies the lemma's hypothesis at twice the Core's radius.  The sign of
the determinant is not needed here. -/
theorem det_kappaBlock_averageChartDeriv_ne_zero [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    (kappaBlock (S.bondEquiv hL)
      (averageChartDeriv hG r S F (fluctCoord hG r L S (Vref W) B))).det ≠ 0 := by
  rw [det_kappaBlock_averageChartDeriv hL hm]
  exact Finset.prod_ne_zero_iff.2 fun c _ ↦
    (isRealUnitAverage_glue_fluctCoord hL (by omega) hV ha₈' hW hB).det_unitQcLie_ne_zero hG c.2

/-- **The coordinates of the fluctuation are a chart adapted to the averages** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): on `𝒲 × {‖B̃‖_∞ ≤ a_8}`, `Ψ(W, B̃)` has the averages `W`
(part (i)), is the exponential chart `e^{iB̃} V^ref_W` on `𝖻'^*`, and the averages have the
derivative `averageChartDeriv` in exponential charts at the points of the image, with an invertible
block on the central bonds. -/
theorem isAdaptedChart_fluctCoord [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    IsAdaptedChart hG (S.bondEquiv hL) (glueAverage hr S F) 𝒲
      {B | ‖lieForm hG S.starBonds B‖ ≤ a₈} (fun W B ↦ fluctCoord hG r L S (Vref W) B)
      (averageChartDeriv hG r S F) where
  measurableSet_base := hV.measurableSet
  measurableSet_fiber :=
    (isClosed_le ((lieForm hG S.starBonds).continuous_of_finiteDimensional.norm)
      continuous_const).measurableSet
  fiber_subset B hB s _ := (norm_val_le_norm_lieForm B s).trans_lt
    ((hB : ‖lieForm hG S.starBonds B‖ ≤ a₈).trans_lt
      (lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha₈'))
  continuousOn := continuousOn_fluctCoord hL hm hV ha₈'
  apply_chart_eq W hW B hB := coarseAverage_glue_fluctCoord hL hm hV ha₈' hW hB
  apply_inl W _ B _ s := by
    rw [fluctCoord_apply_of_mem_starBonds _ B _ s.2, fluctCoord_apply_of_mem_starBonds _ 0 _ s.2,
      Pi.zero_apply, LieSpace.expChart_zero, one_mul]
    rfl
  continuousAt W hW B hB := continuousAt_glueAverage hr hL (by omega)
    fun _ hc ↦ avgLoopsLtAt_glue_fluctCoord hL (by omega) hV ha₈' hW hB hc
  hasFDerivAt W hW B hB := hasFDerivAt_glueAverage_chart hr hL (by omega)
    fun _ hc ↦ avgLoopsLtAt_glue_fluctCoord hL (by omega) hV ha₈' hW hB hc
  measurable_det := measurable_det_of_continuousOn hG (S.bondEquiv hL) <| by
    rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩
    exact (continuousAt_averageChartDeriv hL hr.lt_one.le
      fun _ hc ↦ avgLoopsLtAt_glue_fluctCoord hL (by omega) hV ha₈' hW hB hc).continuousWithinAt
  det_ne_zero W hW B hB := det_kappaBlock_averageChartDeriv_ne_zero hL hm hV ha₈' hW hB

end Chart

end WilsonLoop

end CoreLean
