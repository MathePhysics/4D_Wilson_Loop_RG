module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.Core.UnitChartLatticeSymm
public import CoreLean.WilsonLoop.Core.GaugeTreeBound
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityGroupLaw
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly

/-!
# The coordinates of the fluctuation and their Jacobian under the symmetries of the lattice

Core (`BALABAN_CORE.tex`), the proof of `prop:polarisation`(ii), with `lem:average`(iv), `lem:unit-average-bond`(iii), `prop:unit-linearising`,
`eq:fluctuation-coordinates`, `eq:jacobian`.  A symmetry `h` of the block lattice acts on the unit lattice as `k = h.scale L`.  The left side `F(V; B)` of
`eq:unit-average` is covariant for `B` near `0` (`unitAvgLog_pullback`).  Its nonlinear part `C̃(V; B)(c)` is analytic on the ball `‖B‖ < r_0`, so that the covariance
holds on the whole ball (`unitC_pullback_apply`).  Hence the fixed point `D̃` (`unitD_pullback`), the linearising transformation, the coordinates
`Ψ(W, B̃) = e^{iB'}V^ref` (`glue_fluctCoord_pullback`) and the Jacobian (`fluctJacobian_pullback`) are covariant, where `‖C_W B̃‖` is small.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The norms -/

namespace LatticeSymm

variable {G : GaugeGroup N} {n : ℕ} (h : LatticeSymm n)

/-- The weight of the pull-back at a bond preserves the norm, for a configuration with values in `G`. -/
theorem norm_formWeight {V : Config N n} (hV : LatticeKappa.IsGField G V) (b : Fin 4 × Site n) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖h.formWeight V b X‖ = ‖X‖ := by
  rw [formWeight_apply]
  split_ifs
  · rfl
  · rw [norm_neg, opNorm_Ad (G.carrier.inv_mem (hV _ _))]

/-- The pull-back of the forms does not increase the maximum of the norms. -/
theorem norm_formPullback_le [NeZero n] {V : Config N n} (hV : LatticeKappa.IsGField G V) (B : Form1 N n) : ‖h.formPullback V B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun x => by
    rw [h.formPullback_apply_eq_formWeight V B (μ, x), h.norm_formWeight hV]
    exact (norm_le_pi_norm (B _) _).trans (norm_le_pi_norm B _)

end LatticeSymm

/-! ### The nonlinear part of the average and the fixed point -/

variable {G : GaugeGroup N} {m L : ℕ} [NeZero m] [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)} {h : LatticeSymm m}

/-- **`C̃` is covariant on the whole ball `‖B‖ < r_0`**: the two sides are analytic there and agree near `0`. -/
theorem unitC_pullback_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hV : LatticeKappa.IsGField G V) (hF : h.IsUnitAvgLogCovariant r L V)
    {c : Fin 4 × Site m} {u u' : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A A' : Form1 N (L * m)}
    (hn : IsNearTrivialWith L G V (h.imageBond c) (unitNearRadius r L) u A)
    (hn' : IsNearTrivialWith L G (AverageHolo.act (h.scale L).bond V) c (unitNearRadius r L) u' A') {B : Form1 N (L * m)} (hB : ‖B‖ < unitRadius r L) :
    unitC r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) c.1 c.2 =
      h.formWeight (V.blockAverage r L) c (unitC r L V B (h.imageBond c).1 (h.imageBond c).2) := by
  have hρ := unitNearRadius_le_unitRadius_div_four hr.pos hL.pos
  have h1 : AnalyticOnNhd ℂ (fun B => unitC r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullbackCLE V B) c.1 c.2) (Metric.ball 0 (unitRadius r L)) :=
    (hn'.analyticOnNhd_unitC_apply hr hL hm hρ).comp (((h.scale L).formPullbackCLE V : Form1 N (L * m) →L[ℂ] Form1 N (L * m)).analyticOnNhd _) fun X hX =>
      ((blockNorm_le_norm c _).trans ((h.scale L).norm_formPullback_le hV X)).trans_lt (mem_ball_zero_iff.1 hX)
  have h2 : AnalyticOnNhd ℂ (fun B => h.formWeight (V.blockAverage r L) c (unitC r L V B (h.imageBond c).1 (h.imageBond c).2)) (Metric.ball 0 (unitRadius r L)) := fun X hX =>
    ((h.formWeight (V.blockAverage r L) c : Mat →L[ℂ] Mat).analyticAt _).comp
      (hn.analyticOnNhd_unitC_apply hr hL hm hρ X ((blockNorm_le_norm _ _).trans_lt (mem_ball_zero_iff.1 hX)))
  have h3 : (fun B => unitC r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullbackCLE V B) c.1 c.2) =ᶠ[𝓝 0]
      fun B => h.formWeight (V.blockAverage r L) c (unitC r L V B (h.imageBond c).1 (h.imageBond c).2) := by
    filter_upwards [unitC_pullback hF] with X hX
    rw [LatticeSymm.formPullbackCLE_apply, hX, h.formPullback_apply_eq_formWeight _ _ c]
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball 0 _).isPreconnected (Metric.mem_ball_self (unitRadius_pos hr.pos hL.pos)) h3 (mem_ball_zero_iff.2 hB)

/-- **The map `Φ_c` of the fixed point is covariant** on the balls of the radius `a_7`. -/
theorem unitFixedMap_pullback (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hV : LatticeKappa.IsGField G V) (hF : h.IsUnitAvgLogCovariant r L V)
    {c : Fin 4 × Site m} {u u' : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A A' : Form1 N (L * m)}
    (hn : IsNearTrivialWith L G V (h.imageBond c) (unitNearRadius r L) u A)
    (hn' : IsNearTrivialWith L G (AverageHolo.act (h.scale L).bond V) c (unitNearRadius r L) u' A') {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L)
    {z : Matrix (Fin N) (Fin N) ℂ} (hz : ‖z‖ ≤ unitFixedRadius r L) :
    unitFixedMap r L (AverageHolo.act (h.scale L).bond V) c ((h.scale L).formPullback V B) (h.formWeight (V.blockAverage r L) c z) =
      h.formWeight (V.blockAverage r L) c (unitFixedMap r L V (h.imageBond c) B z) := by
  have e : (h.scale L).formPullback V B - Form1.single (unitCentralBond L c)
      (Ring.inverse ((L : ℂ) • unitQc r L (AverageHolo.act (h.scale L).bond V) c) (h.formWeight (V.blockAverage r L) c z)) =
      (h.scale L).formPullback V (B - Form1.single (unitCentralBond L (h.imageBond c)) (Ring.inverse ((L : ℂ) • unitQc r L V (h.imageBond c)) z)) := by
    rw [map_sub, ← h.scale_imageBond_unitCentralBond hL, LatticeSymm.formPullback_single_imageBond, ringInverse_smul_unitQc_pullback hL hF,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have h0 := unitRadius_pos hr.pos hL.pos
  have h1 : unitRadius r L ≤ 1 := unitRadius_le_one hL.pos
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL.pos
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have h2 : ‖B - Form1.single (unitCentralBond L (h.imageBond c)) (Ring.inverse ((L : ℂ) • unitQc r L V (h.imageBond c)) z)‖ < unitRadius r L := by
    have h3 : unitFixedRadius r L * (L : ℝ) ^ 3 ≤ unitRadius r L / 192 := by
      have h4 : unitFixedRadius r L * (L : ℝ) ^ 3 = unitRadius r L ^ 2 / 192 / (L : ℝ) ^ 3 := by
        rw [unitFixedRadius]
        field_simp
      rw [h4]
      refine (div_le_self (by positivity) hL3).trans ?_
      rw [sq]
      have := mul_le_mul_of_nonneg_left h1 h0.le
      linarith only [this]
    have h5 : unitFixedRadius r L ≤ unitFixedRadius r L * (L : ℝ) ^ 3 := le_mul_of_one_le_right ((norm_nonneg z).trans hz) hL3
    have h6 := (norm_single_inverse_unitQc_le hr hL hm hn z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
    have h7 := norm_sub_le B (Form1.single (unitCentralBond L (h.imageBond c)) (Ring.inverse ((L : ℂ) • unitQc r L V (h.imageBond c)) z))
    linarith only [h3, h5, h6, h7, hB, h0]
  rw [unitFixedMap, e, unitC_pullback_apply hr hL hm hV hF hn hn' h2, unitFixedMap]

/-- **The fixed point `D̃` is covariant** for `‖B‖ ≤ a_7`. -/
theorem unitD_pullback (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hV : LatticeKappa.IsGField G V) (hF : h.IsUnitAvgLogCovariant r L V)
    {c : Fin 4 × Site m} {u u' : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A A' : Form1 N (L * m)}
    (hn : IsNearTrivialWith L G V (h.imageBond c) (unitNearRadius r L) u A)
    (hn' : IsNearTrivialWith L G (AverageHolo.act (h.scale L).bond V) c (unitNearRadius r L) u' A') {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L) :
    unitD r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) c.1 c.2 =
      h.formWeight (V.blockAverage r L) c (unitD r L V B (h.imageBond c).1 (h.imageBond c).2) := by
  obtain ⟨h1, h2⟩ := unitD_apply_spec_of_le hr hL hm hn ((blockNorm_le_norm _ B).trans hB)
  refine unitD_apply_eq_of_le hr hL hm hn' ((blockNorm_le_norm c _).trans (((h.scale L).norm_formPullback_le hV B).trans hB))
    ((h.norm_formWeight (hV.blockAverage hG hr) c _).le.trans h1) ?_
  rw [unitFixedMap_pullback hr hL hm hV hF hn hn' hB h1, ← h2]

section Setting

variable {S S' : CoordinateSets L m} {F F' : Config N (L * m)}

/-- **`h D̃` is covariant.** -/
theorem unitH_unitD_pullback (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hV : LatticeKappa.IsGField G V)
    (hF : h.IsUnitAvgLogCovariant r L V) (hS : IsCoordinateSetting G r S F V) (hS' : IsCoordinateSetting G r S' F' (AverageHolo.act (h.scale L).bond V))
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L) :
    unitH r L (AverageHolo.act (h.scale L).bond V) S'.coarse (unitD r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B)) =
      (h.scale L).formPullback V (unitH r L V S.coarse (unitD r L V B)) := by
  rw [← unitH_pullback hL hF hc]
  refine unitH_congr fun c hc' => ?_
  obtain ⟨u, A, hn⟩ := hS.near _ ((hc c).2 hc')
  obtain ⟨u', A', hn'⟩ := hS'.near c hc'
  rw [unitD_pullback hG hr hL hm hV hF hn hn' hB, h.formPullback_apply_eq_formWeight _ _ c]

end Setting

/-! ### The coordinates -/

section Coordinates

variable {hG : G.LieInput} {S S' : CoordinateSets L m} {F F' : Config N (L * m)} {W : GField G (L * m)}

/-- **The form `B'_W(B̃)` is covariant** where `‖C_W B̃‖ ≤ a_7`. -/
theorem linearisedForm_pullback (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hF : h.IsUnitAvgLogCovariant r L W.toConfig)
    (hS : IsCoordinateSetting G r S F W.toConfig) (hS' : IsCoordinateSetting G r S' F' ((h.scale L).pullback W).toConfig)
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) (hs : ∀ b, (h.scale L).imageBond b ∈ S.starBonds ↔ b ∈ S'.starBonds)
    {B : S.starBonds → LieSpace hG} (hB : ‖unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    linearisedForm hG r L S' ((h.scale L).pullback W).toConfig ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B) =
      (h.scale L).formPullback W.toConfig (linearisedForm hG r L S W.toConfig B) := by
  rw [linearisedForm, LatticeSymm.lieForm_lieFormPullback, GField.toConfig_pullback, unitProj_pullback hL hF hc, unitLinearising_apply,
    unitH_unitD_pullback hG hr hL hm (GField.isGField_toConfig W) hF hS hS' hc hB, ← map_sub]
  rfl

/-- **`B'_W(B̃)` as a function on the bonds with values in `𝔤` is covariant.** -/
theorem linearisedField_pullback (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hF : h.IsUnitAvgLogCovariant r L W.toConfig)
    (hS : IsCoordinateSetting G r S F W.toConfig) (hS' : IsCoordinateSetting G r S' F' ((h.scale L).pullback W).toConfig)
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) (hs : ∀ b, (h.scale L).imageBond b ∈ S.starBonds ↔ b ∈ S'.starBonds)
    (hf : ∀ b, (h.scale L).imageBond b ∈ S.fine ↔ b ∈ S'.fine)
    {B : S.starBonds → LieSpace hG} (hB : ‖unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    linearisedField hG r L S' ((h.scale L).pullback W).toConfig ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B) =
      (h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.fine S'.fine hf (linearisedField hG r L S W.toConfig B) := by
  funext b
  rw [linearisedField, linearisedForm_pullback hr hL hm hF hS hS' hc hs hB, LatticeSymm.formPullback_apply_eq_formWeight, LatticeSymm.lieFormPullback_apply,
    linearisedField, LatticeSymm.pullbackWeight_proj_eq_formWeight]
  rfl

/-- **The field `e^{iB'}V^ref` of a fluctuation is covariant**: at the pulled-back reference field and the pulled-back fluctuation it is the pull-back. -/
theorem glue_fluctCoord_pullback (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hF : h.IsUnitAvgLogCovariant r L W.toConfig)
    (hS : IsCoordinateSetting G r S F W.toConfig) (hS' : IsCoordinateSetting G r S' F' ((h.scale L).pullback W).toConfig)
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) (hs : ∀ b, (h.scale L).imageBond b ∈ S.starBonds ↔ b ∈ S'.starBonds)
    (hf : ∀ b, (h.scale L).imageBond b ∈ S.fine ↔ b ∈ S'.fine)
    {B : S.starBonds → LieSpace hG} (hB : ‖unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    GField.glue S'.fine (fluctCoord hG r L S' ((h.scale L).pullback W) ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B))
        ((h.scale L).pullback W) =
      (h.scale L).pullback (GField.glue S.fine (fluctCoord hG r L S W B) W) := by
  funext μ x
  have e := (h.scale L).pullback_apply (GField.glue S.fine (fluctCoord hG r L S W B) W) (μ, x)
  have e' := (h.scale L).pullback_apply W (μ, x)
  dsimp only at e e'
  rw [e]
  by_cases hb : (μ, x) ∈ S'.fine
  · have hb' := (hf (μ, x)).2 hb
    have e1 : GField.glue S.fine (fluctCoord hG r L S W B) W ((h.scale L).imageBond (μ, x)).1 ((h.scale L).imageBond (μ, x)).2 =
        fluctCoord hG r L S W B ⟨(h.scale L).imageBond (μ, x), hb'⟩ := GField.glue_of_mem hb'
    rw [GField.glue_of_mem hb, e1, fluctCoord_apply, fluctCoord_apply, linearisedField_pullback hr hL hm hF hS hS' hc hs hf hB,
      LatticeSymm.lieFormPullback_apply]
    dsimp only
    rw [e']
    unfold LatticeSymm.pullbackWeight
    split_ifs
    · rfl
    · change expChart (-adIsometry hG _ _) * _ = _
      rw [expChart_neg, expChart_adIsometry, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv]
      exact (congrArg (· * _) (mul_assoc _ _ _).symm).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_inv_cancel _)).trans (mul_one _)))
  · have hb' := mt (hf (μ, x)).1 hb
    have e1 : GField.glue S.fine (fluctCoord hG r L S W B) W ((h.scale L).imageBond (μ, x)).1 ((h.scale L).imageBond (μ, x)).2 =
        W ((h.scale L).imageBond (μ, x)).1 ((h.scale L).imageBond (μ, x)).2 := GField.glue_of_notMem hb'
    rw [GField.glue_of_notMem hb, e1, e']

end Coordinates

/-! ### The Jacobian -/

section Jacobian

variable {hG : G.LieInput} {S S' : CoordinateSets L m} {F F' : Config N (L * m)} {W : GField G (L * m)}

/-- The density of the Haar measure is invariant under the weights of the pull-back. -/
theorem haarDensity_pullbackWeight [CompactSpace G.carrier] {n : ℕ} (k : LatticeSymm n) {U : Config N n} (hU : LatticeKappa.IsGField G U) (b : Fin 4 × Site n)
    (X : LieSpace hG) : haarDensity hG (k.pullbackWeight hG hU b X) = haarDensity hG X := by
  unfold LatticeSymm.pullbackWeight
  split_ifs
  · rfl
  · have hneg : ∀ Y : LieSpace hG, haarDensity hG (-Y) = haarDensity hG Y := fun Y => by
      by_cases hY : Y ∈ chartBall hG
      · exact haarDensity_neg hG hY
      · have hY' : -Y ∉ chartBall hG := fun h' => hY (by
          rw [mem_chartBall] at h' ⊢
          rwa [map_neg, norm_neg] at h')
        rw [haarDensity_eq_zero_of_notMem hG hY, haarDensity_eq_zero_of_notMem hG hY']
    exact (hneg _).trans (haarDensity_adIsometry _ _)

/-- **The factor of the central bonds is invariant.** -/
theorem centralFactor_pullback (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hV : LatticeKappa.IsGField G V) (hF : h.IsUnitAvgLogCovariant r L V)
    {s s' : Finset (Fin 4 × Site m)} (hc : ∀ c, h.imageBond c ∈ s ↔ c ∈ s') :
    centralFactor hG r L (AverageHolo.act (h.scale L).bond V) s' = centralFactor hG r L V s := by
  refine Finset.prod_equiv h.bondPerm (fun c => (hc c).symm) fun c _ => congrArg _ ?_
  have h1 : unitQcLie hG r L (AverageHolo.act (h.scale L).bond V) c ∘ₗ (((h.scale L).pullbackWeight hG hV (unitCentralBond L c)).toLinearEquiv : LieSpace hG →ₗ[ℝ] LieSpace hG) =
      ((h.pullbackWeight hG (hV.blockAverage hG hr) c).toLinearEquiv : LieSpace hG →ₗ[ℝ] LieSpace hG) ∘ₗ unitQcLie hG r L V (h.imageBond c) :=
    LinearMap.ext fun X => by
      have h3 := unitQcLie_pullback hr hL hV hF hG c ((h.scale L).pullbackWeight hG hV (unitCentralBond L c) X)
      rw [LinearIsometryEquiv.symm_apply_apply] at h3
      exact h3
  have h2 := congrArg (fun f => |LinearMap.det f|) h1
  simpa only [LatticeSymm.bondPerm_apply, LinearMap.det_comp, abs_mul, LinearIsometryEquiv.abs_det_eq_one, one_mul, mul_one] using h2

/-- **The determinant of the linearising transformation is invariant** where `‖C_W B̃‖ < a_7`. -/
theorem linearisingDet_pullback (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hF : h.IsUnitAvgLogCovariant r L W.toConfig)
    (hS : IsCoordinateSetting G r S F W.toConfig) (hS' : IsCoordinateSetting G r S' F' ((h.scale L).pullback W).toConfig)
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) (hs : ∀ b, (h.scale L).imageBond b ∈ S.starBonds ↔ b ∈ S'.starBonds)
    (hf : ∀ b, (h.scale L).imageBond b ∈ S.fine ↔ b ∈ S'.fine)
    {B : S.starBonds → LieSpace hG} (hB : ‖unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B)‖ < unitFixedRadius r L) :
    linearisingDet hG r L S' ((h.scale L).pullback W).toConfig ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B) =
      linearisingDet hG r L S W.toConfig B := by
  have hW := GField.isGField_toConfig W
  obtain ⟨f, hfd⟩ : ∃ f : Form1 N (L * m) → Form1 N (L * m), f = fun B => unitH r L W.toConfig S.coarse (unitD r L W.toConfig B) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B) := ⟨_, rfl⟩
  have h1 : (fun X => unitH r L ((h.scale L).pullback W).toConfig S'.coarse (unitD r L ((h.scale L).pullback W).toConfig X)) =ᶠ[𝓝 ((h.scale L).formPullbackCLE W.toConfig B₀)]
      (h.scale L).formPullbackCLE W.toConfig ∘ f ∘ ((h.scale L).formPullbackCLE W.toConfig).symm := by
    have h2 : ∀ᶠ X in 𝓝 ((h.scale L).formPullbackCLE W.toConfig B₀), ‖((h.scale L).formPullbackCLE W.toConfig).symm X‖ < unitFixedRadius r L := by
      refine ((((h.scale L).formPullbackCLE W.toConfig).symm.continuous.norm).tendsto _).eventually_lt_const ?_
      rwa [ContinuousLinearEquiv.symm_apply_apply, hB₀]
    filter_upwards [h2] with X hX
    have h3 := unitH_unitD_pullback hG hr hL hm hW hF hS hS' hc hX.le
    rw [← LatticeSymm.formPullbackCLE_apply, ContinuousLinearEquiv.apply_symm_apply] at h3
    simpa only [Function.comp_apply, hfd] using! h3
  have hconj : compressForms hG S'.fine S'.fine ((fderiv ℂ ((h.scale L).formPullbackCLE W.toConfig ∘ f ∘ ((h.scale L).formPullbackCLE W.toConfig).symm)
      ((h.scale L).formPullbackCLE W.toConfig B₀)).toLinearMap.restrictScalars ℝ) =
      ((h.scale L).lieFormPullback hG hW S.fine S'.fine hf : (S.fine → LieSpace hG) →ₗ[ℝ] _) ∘ₗ compressForms hG S.fine S.fine
        ((fderiv ℂ f B₀).toLinearMap.restrictScalars ℝ) ∘ₗ (((h.scale L).lieFormPullback hG hW S.fine S'.fine hf).symm : (S'.fine → LieSpace hG) →ₗ[ℝ] _) := by
    refine LinearMap.ext fun X => ?_
    obtain ⟨X, rfl⟩ := ((h.scale L).lieFormPullback hG hW S.fine S'.fine hf).surjective X
    funext b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LatticeSymm.lieFormPullback_apply, compressForms_apply,
      LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, LatticeSymm.pullbackWeight_proj_eq_formWeight]
    rw [ContinuousLinearEquiv.fderiv_comp_comp_symm_apply, LatticeSymm.lieForm_lieFormPullback, ← LatticeSymm.formPullbackCLE_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, LatticeSymm.formPullbackCLE_apply, LatticeSymm.formPullback_apply_eq_formWeight]
    rfl
  have h4 : unitProj r L ((h.scale L).pullback W).toConfig S'.coarse (lieForm hG S'.starBonds ((h.scale L).lieFormPullback hG hW S.starBonds S'.starBonds hs B)) =
      (h.scale L).formPullbackCLE W.toConfig B₀ := by
    rw [LatticeSymm.lieForm_lieFormPullback, GField.toConfig_pullback, unitProj_pullback hL hF hc, hB₀, LatticeSymm.formPullbackCLE_apply]
  rw [linearisingDet, h4, h1.fderiv_eq, hconj, linearisingDet, ← hfd, ← hB₀]
  refine (congrArg LinearMap.det (LinearMap.ext fun X => ?_)).trans (LinearMap.det_conj (LinearMap.id - compressForms hG S.fine S.fine
    ((fderiv ℂ f B₀).toLinearMap.restrictScalars ℝ)) ((h.scale L).lieFormPullback hG hW S.fine S'.fine hf))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply]

/-- **The Jacobian `𝒥(W, B̃)` is invariant** where `‖C_W B̃‖ < a_7`. -/
theorem fluctJacobian_pullback [CompactSpace G.carrier] (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hF : h.IsUnitAvgLogCovariant r L W.toConfig)
    (hS : IsCoordinateSetting G r S F W.toConfig) (hS' : IsCoordinateSetting G r S' F' ((h.scale L).pullback W).toConfig)
    (hc : ∀ c, h.imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) (hs : ∀ b, (h.scale L).imageBond b ∈ S.starBonds ↔ b ∈ S'.starBonds)
    (hf : ∀ b, (h.scale L).imageBond b ∈ S.fine ↔ b ∈ S'.fine)
    {B : S.starBonds → LieSpace hG} (hB : ‖unitProj r L W.toConfig S.coarse (lieForm hG S.starBonds B)‖ < unitFixedRadius r L) :
    fluctJacobian hG r L S' ((h.scale L).pullback W).toConfig ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B) =
      fluctJacobian hG r L S W.toConfig B := by
  have h1 : S'.coarse.card = S.coarse.card := Finset.card_equiv h.bondPerm fun c => (hc c).symm
  have h2 : ∏ b, haarDensity hG (linearisedField hG r L S' ((h.scale L).pullback W).toConfig
      ((h.scale L).lieFormPullback hG (GField.isGField_toConfig W) S.starBonds S'.starBonds hs B) b) = ∏ b, haarDensity hG (linearisedField hG r L S W.toConfig B b) := by
    rw [linearisedField_pullback hr hL hm hF hS hS' hc hs hf hB.le]
    exact Fintype.prod_equiv ((h.scale L).bondPermOn S.fine S'.fine hf) _ _ fun b => haarDensity_pullbackWeight _ _ _ _
  rw [fluctJacobian, h1, h2, linearisingDet_pullback hr hL hm hF hS hS' hc hs hf hB, GField.toConfig_pullback,
    centralFactor_pullback hG hr hL (GField.isGField_toConfig W) hF hc, fluctJacobian]

end Jacobian

end CoreLean.WilsonLoop

end
