module

public import CoreLean.WilsonLoop.Core.CentralJacobian
public import CoreLean.WilsonLoop.Core.FluctuationChart
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityGroupLaw

/-!
# The Jacobian of the coordinates of the fluctuation

The change of variables `V_j = Ψ(W, B̃)` of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) carries the Haar measure of
`V_j` to `𝒥(W, B̃) dB̃ dW` (`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`), with the
Jacobian `eq:jacobian` built on the density `σ` of the Haar measure in exponential coordinates
(`lem:haar-density`, `GaugeGroup/HaarDensity.lean`).  The coordinates `Ψ` and parts (i), (ii) of the
theorem are in `Core/FluctuationCoordinates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.linearisingDet`: `det(I - h ∂D̃/∂B (C B̃))`, the determinant of a real
  linear map of the functions on `𝖻'` with values in `𝔤`.
* `CoreLean.WilsonLoop.fluctJacobian`: the Jacobian `𝒥(W, B̃)` (`eq:jacobian`), with the factors
  `centralFactor` (`Core/RealUnitAverage.lean`) and `linearisingDet`.

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.linearisingDet_eq_prod`: the determinant of the
  linearising transformation is `∏_{c ∈ 𝖼'} det(I - (L q_c)⁻¹ K_c)`.
* `CoreLean.WilsonLoop.IsReferenceFamily.unitQcLie_glue_fluctCoord_eq_comp`: `L q_c` at `Ψ(W, B̃)`
  is `(q + P) ∘ dζ/dX(0)`, through the averages read in the two charts of the central bond
  (`IsReferenceFamily.eventuallyEq_proj_unitAvgLog_comp_chartMul`).
* `CoreLean.WilsonLoop.IsReferenceFamily.abs_det_unitQcLie_glue_fluctCoord_mul`: the central bond
  of one coarse bond, `|det L q_c(Ψ)| σ(B'(b₀(c))) det(I - q⁻¹K_c) = σ₀ |det L q_c|`
  (`eq:central-change`).
* `CoreLean.WilsonLoop.chartJacobian_eq_fluctJacobian`: the Jacobian of the chart is `𝒥`.
* `CoreLean.WilsonLoop.integral_smul_eq_integral_fluctCoord`: `thm:fluctuation-coordinates`(iii),
  `eq:fluctuation-jacobian`, for functions with values in a real normed space, from the change of
  variables by the adapted chart `Ψ` (`isAdaptedChart_fluctCoord`, `Core/FluctuationChart.lean`);
  `integral_eq_integral_fluctCoord` is the case of bounded Borel functions with real values.
* `CoreLean.WilsonLoop.isChangeOfVariables_fluctCoord`: the same as a change of variables, an
  identity of measures.

## Implementation notes

* The determinants of `eq:jacobian`, "of real linear maps of `𝔤`", are those of the compressions
  (`compressForms`, `GaugeGroup.LieSpace.compress`) of the maps `L q_c` and `h ∂D̃/∂B`, which are
  their restrictions where they preserve `𝔤`.
* The chart of the change of variables is centred at `Ψ(W, B̃)` (ledger #294), so that `∂_κ M`
  has the blocks `L q_c` formed at `Ψ(W, B̃)`; the Core's `eq:central-change` uses the coordinate
  `ζ` with `V(b₀(c)) = e^{iζ} V^ref(b₀(c))`.  The two are related by `e^{iζ} = e^{iX} e^{iB'(b₀)}`
  (`GaugeGroup.LieSpace.chartMul`), whose Jacobian at `X = 0` is `σ₀ / σ(B'(b₀))` by the right
  invariance of the Haar measure (`haarDensity_mul_abs_det_fderiv_chartMul`).

## References

* Core, `lem:haar-density`, `thm:fluctuation-coordinates`(iii) and its proof,
  `eq:fluctuation-jacobian`, `eq:jacobian`, `eq:central-jacobian`, `eq:central-change`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

section Jacobian

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The determinant of the linearising transformation** (Core, `eq:jacobian`, the last factor):
`det(I - h_W ∂D̃_W/∂B (C_W B̃))`, the determinant of a real linear map of the functions on `𝖻'`
with values in `𝔤`.  `h_W ∂D̃_W/∂B` is the complex derivative of `B ↦ h_W D̃_W(B)`, which reads
`D̃_W(B)` on `𝖼'` only (`unitH_congr`), where it is holomorphic
(`IsCoordinateSetting.differentiableOn_unitD_apply`). -/
def linearisingDet (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : ℝ :=
  LinearMap.det (LinearMap.id - compressForms hG S.fine S.fine
    ((fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B))
      (unitProj r L V S.coarse (lieForm hG S.starBonds B))).toLinearMap.restrictScalars ℝ))

/-- **The Jacobian `𝒥(W, B̃)`** (Core, `eq:jacobian`), at the reference configuration
`V = V^ref_W`:

`𝒥 = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`,

the first product being `σ₀^{-#𝖼'}` times the factor of the central bonds (`centralFactor`), with
the determinants of the real linear maps `L q_c` of `𝔤` (`unitQcLie`), the last determinant that
of a real linear map of the functions on `𝖻'` with values in `𝔤` (`linearisingDet`).  The three
factors come from the elimination of the central bonds, from the density of the Haar measure, and
from the linearising transformation. -/
def fluctJacobian [CompactSpace G.carrier] (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) : ℝ :=
  (haarDensityZero hG ^ S.coarse.card)⁻¹ * centralFactor hG r L V S.coarse *
    (∏ b, haarDensity hG (linearisedField hG r L S V B b)) * linearisingDet hG r L S V B

end Jacobian

/-! ### The products over `𝖻'` and the determinant of the linearising transformation -/

/-- **A product over `𝖻'` splits into `𝖻'^*` and the central bonds** (Core, the proof of
`thm:fluctuation-coordinates`(iii)), through `𝖻' ≃ 𝖻'^* ⊕ 𝖼'` (`CoordinateSets.bondEquiv`). -/
theorem CoordinateSets.prod_fine_eq_prod_starBonds_mul_prod_coarse {m L : ℕ} [NeZero m]
    (S : CoordinateSets L m) (hL : Odd L)
    {M : Type*} [CommMonoid M] (f : S.fine → M) :
    ∏ b, f b = (∏ s, f (S.bondEquiv hL (.inl s))) * ∏ c, f (S.bondEquiv hL (.inr c)) :=
  (Fintype.prod_equiv (S.bondEquiv hL) _ f fun _ ↦ rfl).symm.trans (Fintype.prod_sum_type _)

section LinearisingDet

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} [NeZero m] {r : ℝ} {L : ℕ}
  [NeZero (L * m)] {S : CoordinateSets L m} {F V : Config N (L * m)}

/-- **The determinant of the linearising transformation is a product over `𝖼'`** (Core,
`thm:fluctuation-coordinates`(iii) and the proof, "the determinant of the linearising
transformation"): `det(I - h ∂D̃/∂B (C B̃)) = ∏_{c ∈ 𝖼'} det(I - (L q_c)⁻¹ K_c)`, where `C B̃` lies
in the ball `‖·‖_∞ < a_7` on which `D̃` is holomorphic.  The map `h ∂D̃/∂B (C B̃)` has its range
in the functions supported on the central bonds (`hasFDerivAt_unitH_unitD`), and its component
from the central bond of `c'` to that of `c` is `(L q_c)⁻¹ ∂_{b₀(c')} D̃(C B̃)(c)`, which vanishes
unless `c' = c` (`fderiv_unitD_apply_single_of_ne`); by Sylvester's identity
(`RetainedUnit.det_one_sub_comp_comm`) the determinant is that of the block diagonal map with the
blocks `(L q_c)⁻¹ K_c`. -/
theorem IsCoordinateSetting.linearisingDet_eq_prod (hV : IsCoordinateSetting G r S F V)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ < unitFixedRadius r L) :
    linearisingDet hG r L S V B = ∏ c : S.coarse,
      centralLinearisingDet hG r L V (unitProj r L V S.coarse (lieForm hG S.starBonds B)) c.1 := by
  classical
  set B₀ := unitProj r L V S.coarse (lieForm hG S.starBonds B)
  set qi : Fin 4 × Site m → Mat →L[ℂ] Mat := fun c ↦ Ring.inverse ((L : ℂ) • unitQc r L V c)
  set D' : Fin 4 × Site m → Form1 N (L * m) →L[ℂ] Mat :=
    fun c ↦ fderiv ℂ (fun B ↦ unitD r L V B c.1 c.2) B₀
  have hT := (hV.hasFDerivAt_unitH_unitD hr hL (by omega) hB).fderiv
  -- `h ∂D̃/∂B` is `ι ∘ A`, with `A` the components at the central bonds and `ι` their extension by
  -- zero
  set A : (S.fine → LieSpace hG) →ₗ[ℝ] (S.coarse → LieSpace hG) := LinearMap.pi fun c ↦
    LieSpace.proj hG ∘ₗ ((qi c.1 ∘L D' c.1).toLinearMap.restrictScalars ℝ) ∘ₗ lieForm hG S.fine
  set ι : (S.coarse → LieSpace hG) →ₗ[ℝ] (S.fine → LieSpace hG) :=
    (ContinuousLinearMap.piInr (S.bondEquiv hL) ℝ (LieSpace hG)).toLinearMap
  have h1 : compressForms hG S.fine S.fine
      ((fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B)) B₀).toLinearMap.restrictScalars
        ℝ) = ι ∘ₗ A := by
    refine LinearMap.ext fun X ↦ funext fun b ↦ ?_
    obtain ⟨x, rfl⟩ := (S.bondEquiv hL).surjective b
    have hTX : (fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B)) B₀) (lieForm hG S.fine X) =
        ∑ c ∈ S.coarse, Form1.single (unitCentralBond L c) (qi c (D' c (lieForm hG S.fine X))) := by
      rw [hT, sum_apply]
      rfl
    rw [compressForms_apply, LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, hTX,
      Finset.sum_apply, Finset.sum_apply, LinearMap.comp_apply]
    rcases x with s | c
    · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.piInr_apply_inl]
      simp only [CoordinateSets.bondEquiv_inl]
      rw [Finset.sum_eq_zero fun c hc ↦ Form1.single_apply_of_ne _ fun he ↦
        (CoordinateSets.mem_starBonds.1 s.2).2 c hc he.symm, map_zero]
    · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.piInr_apply_inr]
      rw [CoordinateSets.bondEquiv_inr, Finset.sum_eq_single c.1, Form1.single_apply_self]
      · rfl
      · exact fun c' _ hne ↦ Form1.single_apply_of_ne _ fun he ↦
          hne (unitCentralBond_injective hL he).symm
      · exact fun h ↦ absurd c.2 h
  -- `A ∘ ι` is block diagonal, with the blocks `(L q_c)⁻¹ K_c`
  have h2 : A ∘ₗ ι = LinearMap.pi fun c : S.coarse ↦ LieSpace.compress hG
      ((qi c.1 ∘L unitCentralDeriv r L V B₀ c.1).toLinearMap.restrictScalars ℝ) ∘ₗ
        LinearMap.proj c := by
    refine LinearMap.ext fun ν ↦ funext fun c ↦ ?_
    have e : lieForm hG S.fine (ι ν) =
        ∑ c' : S.coarse, Form1.single (unitCentralBond L c'.1) (LieSpace.val (ν c')) :=
      lieForm_piInr S hL ν
    change LieSpace.proj hG (qi c.1 (D' c.1 (lieForm hG S.fine (ι ν)))) = _
    rw [e, map_sum, map_sum, Finset.sum_eq_single c (fun c' _ hne ↦ by
      rw [fderiv_unitD_apply_single_of_ne hL hm (fun h ↦ hne (Subtype.ext h)), map_zero])
      (by simp)]
    rfl
  rw [linearisingDet, h1, ← Module.End.one_eq_id, RetainedUnit.det_one_sub_comp_comm, h2,
    RetainedUnit.det_one_sub_pi]
  rfl

end LinearisingDet

/-! ### `thm:fluctuation-coordinates`(iii) -/

section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

namespace IsReferenceFamily

/-- **`B'_W(B̃)` lies in the ball of the exponential chart** (Core, the proof of
`thm:fluctuation-coordinates`): for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`, every value of `B'_W(B̃)` on `𝖻'`
lies in the ball `‖X‖ < log 2` of `lem:haar-density`, since `‖B'_W(B̃)‖_∞ ≤ a_7 ≤ r_0/2 < log 2`. -/
theorem linearisedField_mem_chartBall (hL : Odd L) (hm : 2 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) (b : S.fine) :
    linearisedField hG r L S (Vref W).toConfig B b ∈ chartBall hG := by
  refine (mem_chartBall hG).2 ((norm_val_le_norm_lieForm _ b).trans_lt ?_)
  refine (hV.norm_lieForm_linearisedField_le hL hm ha₈' hW hB).trans_lt ?_
  have := unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos
  have := unitRadius_le_one (r := r) hL.pos
  linarith [Real.log_two_gt_d9]

/-- **The factor `det(I - (L q_c)⁻¹ K_c)` is positive** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "likewise `det(I - t q⁻¹K) ≠ 0` for `t ∈ [0, 1]`"): for
`W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`, at `B = C_W B̃`, for which `‖C_W B̃‖_∞ ≤ a_7/2`
(`IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two`), and every `c ∈ 𝖼'`
(`IsRealCoordinateSetting.centralLinearisingDet_pos`). -/
theorem centralLinearisingDet_pos [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) (c : S.coarse) :
    0 < centralLinearisingDet hG r L (Vref W).toConfig
      (unitProj r L (Vref W).toConfig S.coarse (lieForm hG S.starBonds B)) c.1 := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  exact hS.centralLinearisingDet_pos hr hL hG (by omega)
    (hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB)
    ((hS.isRealUnitAverage hG hr hL (by omega)).unitProj_apply_mem_lie hG (lieForm_apply_mem B)) c.2

/-- **The averages of `Ψ(W, B̃)` in the two charts of a central bond** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "the central bond of one coarse bond"; upstream's
`CoreLean.RetainedUnit.CoordFamily.unitLog_PsiG_delta`): for `W ∈ 𝒲`, `‖B̃‖_∞ ≤ a_8` and
`c ∈ 𝖼'`, with `B' = B'_W(B̃)` and `Y = B'(b₀(c))`, the average at `c` read in the chart
`ζ ↦ e^{iζ} Ψ(W, B̃)(b₀)` centred at `Ψ(W, B̃)` is, near `ζ = 0`, the average read in the Core's
chart `η ↦ e^{iη} V^ref(b₀)` composed with `ζ ↦ η = log(e^{iζ} e^{iY})` (`LieSpace.chartMul`).
The two configurations agree on the blocks of `c` (`toConfig_glue_apply_eq_moveC`), and their
averages `M(Ψ(W, B̃))(c) = M(V^ref_W)(c) = W(c)` (`thm:fluctuation-coordinates`(i)). -/
theorem eventuallyEq_proj_unitAvgLog_comp_chartMul [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) (c : S.coarse) :
    (fun ζ : LieSpace hG ↦ LieSpace.proj hG
      (unitAvgLog r L (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig
        (Form1.single (unitCentralBond L c.1) (LieSpace.val ζ)) c.1.1 c.1.2)) =ᶠ[𝓝 0]
      (fun η ↦ LieSpace.proj hG (unitAvgLog r L (Vref W).toConfig
        (linearisedForm hG r L S (Vref W).toConfig B + Form1.single (unitCentralBond L c.1)
          (LieSpace.val η -
            LieSpace.val (linearisedField hG r L S (Vref W).toConfig B (S.bondEquiv hL (.inr c)))))
        c.1.1 c.1.2)) ∘ LieSpace.chartMul hG
          (linearisedField hG r L S (Vref W).toConfig B (S.bondEquiv hL (.inr c))) := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  set V := (Vref W).toConfig
  set Vz := (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig
  set B' := linearisedForm hG r L S V B
  set X := linearisedField hG r L S V B
  set b₀ := unitCentralBond L c.1
  set Y := X (S.bondEquiv hL (.inr c))
  have hXB : lieForm hG S.fine X = B' := hS.lieForm_linearisedField hr hL (by omega)
    ((hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB).trans
      (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le))
  have hYv : LieSpace.val Y = B' b₀.1 b₀.2 := by
    rw [← hXB]
    exact (lieForm_apply_of_mem (μ := b₀.1) (x := b₀.2) X (S.bondEquiv hL (.inr c)).2).symm
  -- the averages of the two configurations at `c` are both `W(c)`
  have hM : Vz.blockAverage r L c.1.1 c.1.2 = V.blockAverage r L c.1.1 c.1.2 := by
    have h := congrArg
      (fun W : S.coarse → G.carrier ↦ ((W c : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      ((coarseAverage_glue_fluctCoord hL hm hV ha₈' hW hB).trans (hV.coarseAverage_eq W hW).symm)
    simpa only [coarseAverage, coe_blockAverage_apply] using h
  filter_upwards [eventually_expChart_chartMul
    (hV.linearisedField_mem_chartBall hL (by omega) ha₈' hW hB (S.bondEquiv hL (.inr c)))]
    with ζ hζ
  -- the two moved configurations agree on the blocks of `c`
  have hU : (AverageHolo.moveC Vz (Form1.single b₀ (LieSpace.val ζ))).blockAverage r L
      c.1.1 c.1.2 = (AverageHolo.moveC V (B' + Form1.single b₀
        (LieSpace.val (LieSpace.chartMul hG Y ζ) - LieSpace.val Y))).blockAverage r L
          c.1.1 c.1.2 := by
    refine Config.blockAverage_congr hL (by omega) fun σ w hw hw' ↦ ?_
    have hz := hS.toConfig_glue_apply_eq_moveC (fun b ↦ fluctCoord_apply hG r L S _ B b)
      c.2 hw hw'
    simp only [AverageHolo.moveC] at hz ⊢
    rw [show Vz σ w = expU (Complex.I • lieForm hG S.fine X σ w) * V σ w from hz, hXB,
      ← mul_assoc, Pi.add_apply, Pi.add_apply]
    congr 1
    by_cases hb : (σ, w) = b₀
    · have h1 : σ = b₀.1 := congrArg Prod.fst hb
      have h2 : w = b₀.2 := congrArg Prod.snd hb
      subst h1 h2
      rw [Form1.single_apply_self, Form1.single_apply_self, ← hYv, add_sub_cancel]
      have h := congrArg (fun x : G.carrier ↦ (x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) hζ
      simpa only [LieSpace.coe_expChart, Subgroup.coe_mul] using h.symm
    · rw [Form1.single_apply_of_ne _ hb, Form1.single_apply_of_ne _ hb, smul_zero, expU_zero,
        one_mul, add_zero]
  simp only [Function.comp_apply, unitAvgLog, hM, hU]

/-- **`L q_c` at `Ψ(W, B̃)` through the Core's chart** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "the central bond of one coarse bond"; upstream's
`CoreLean.RetainedUnit.CoordFamily.AcL_eq`): for `W ∈ 𝒲`, `‖B̃‖_∞ ≤ a_8` and `c ∈ 𝖼'`, with
`B' = B'_W(B̃)` and `Y = B'(b₀(c))`,

`L q_c(Ψ(W, B̃)) = (q + P) ∘ (d/dX log(e^{iX} e^{iY}))(0)`

on `𝔤`, with `q + P = D_B F(B')(c) ∘ δ_{b₀(c)}` formed at `V^ref_W` and compressed: the derivative
at `0` of the two sides of `eventuallyEq_proj_unitAvgLog_comp_chartMul`
(`hasFDerivAt_proj_unitAvgLog_single_zero`, `hasFDerivAt_proj_comp_add_single`,
`hasFDerivAt_chartMul`). -/
theorem unitQcLie_glue_fluctCoord_eq_comp [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) (c : S.coarse) :
    unitQcLie hG r L (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig c.1 =
      LieSpace.compress hG ((fderiv ℂ (fun B ↦ unitAvgLog r L (Vref W).toConfig B c.1.1 c.1.2)
          (linearisedForm hG r L S (Vref W).toConfig B) ∘L
            Form1.single (unitCentralBond L c.1)).toLinearMap.restrictScalars ℝ) ∘ₗ
        (fderiv ℝ (LieSpace.chartMul hG
          (linearisedField hG r L S (Vref W).toConfig B (S.bondEquiv hL (.inr c)))) 0 :
            LieSpace hG →ₗ[ℝ] LieSpace hG) := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  set Y := linearisedField hG r L S (Vref W).toConfig B (S.bondEquiv hL (.inr c))
  have hY := hV.linearisedField_mem_chartBall hL (by omega) ha₈' hW hB (S.bondEquiv hL (.inr c))
  have hf := hasFDerivAt_proj_unitAvgLog_single_zero (hG := hG) hL hr.lt_one.le
    (avgLoopsLtAt_glue_fluctCoord hL (by omega) hV ha₈' hW hB c.2)
  have hg := hasFDerivAt_proj_comp_add_single (hG := hG)
    (hS.differentiableAt_unitAvgLog_unitLinearising hr hL (by omega)
      ((hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB).trans_lt
        (half_lt_self (unitFixedRadius_pos hr.pos hL.pos))) c.2) (unitCentralBond L c.1) Y
  have hg' := (congrArg (HasFDerivAt _ _)
    (LieSpace.chartMul_zero (norm_val_lt_pi_of_mem_chartBall hY))).mpr hg
  have h := hf.unique ((hg'.comp 0 (differentiableAt_chartMul hY).hasFDerivAt).congr_of_eventuallyEq
    (hV.eventuallyEq_proj_unitAvgLog_comp_chartMul hL hm ha₈' hW hB c))
  exact congrArg (fun T : LieSpace hG →L[ℝ] LieSpace hG ↦ (T : LieSpace hG →ₗ[ℝ] LieSpace hG)) h

/-- **The central bond of one coarse bond** (Core, the proof of `thm:fluctuation-coordinates`(iii),
`eq:central-jacobian`, `eq:central-change`): for `W ∈ 𝒲`, `‖B̃‖_∞ ≤ a_8` and `c ∈ 𝖼'`,

`|det L q_c(Ψ(W, B̃))| σ(B'(b₀(c))) det(I - (L q_c)⁻¹ K_c) = σ₀ |det L q_c|`,

the map `L q_c` on the left formed at `Ψ(W, B̃)` completed by the fixed field, on the right at
`V^ref_W`, and `K_c` at `C_W B̃`.  By `unitQcLie_glue_fluctCoord_eq_comp`,
`L q_c(Ψ) = (q + P) ∘ dζ/dX(0)`, with `σ(B'(b₀)) |det dζ/dX(0)| = σ₀` (the right invariance of the
Haar measure, `haarDensity_mul_abs_det_fderiv_chartMul`) and `det(q + P) det(I - q⁻¹K) = det q`
(`eq:central-jacobian`, `IsRealCoordinateSetting.det_compress_mul_centralLinearisingDet`).  The
recentring of the chart at `Ψ(W, B̃)` is ours (ledger #294). -/
theorem abs_det_unitQcLie_glue_fluctCoord_mul [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) (c : S.coarse) :
    |LinearMap.det (unitQcLie hG r L
        (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F).toConfig c.1)| *
      haarDensity hG (linearisedField hG r L S (Vref W).toConfig B (S.bondEquiv hL (.inr c))) *
      centralLinearisingDet hG r L (Vref W).toConfig
        (unitProj r L (Vref W).toConfig S.coarse (lieForm hG S.starBonds B)) c.1 =
    |LinearMap.det (unitQcLie hG r L (Vref W).toConfig c.1)| * haarDensityZero hG := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  have hB₀ := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB
  have hdet := hS.det_compress_mul_centralLinearisingDet hr hL hG hm
    (hB₀.trans_lt (half_lt_self (unitFixedRadius_pos hr.pos hL.pos)))
    ((hS.isRealUnitAverage hG hr hL (by omega)).unitProj_apply_mem_lie hG (lieForm_apply_mem B)) c.2
  rw [hV.unitQcLie_glue_fluctCoord_eq_comp hL hm ha₈' hW hB c, LinearMap.det_comp, linearisedForm,
    ← hdet, abs_mul, abs_mul, abs_of_pos (hV.centralLinearisingDet_pos hL hm ha₈' hW hB c),
    ← haarDensity_mul_abs_det_fderiv_chartMul
      (hV.linearisedField_mem_chartBall hL (by omega) ha₈' hW hB (S.bondEquiv hL (.inr c)))]
  ring

end IsReferenceFamily

/-- **The Jacobian of the chart is `eq:jacobian`** (Core, the proof of
`thm:fluctuation-coordinates`(iii), "the central bond of one coarse bond", "the determinant of the
linearising transformation" and "(iii)"): on `𝒲 × {‖B̃‖_∞ ≤ a_8}`, the Jacobian
`∏_{b ∈ 𝖻'^*} σ(B̃(b)) / |det ∂_κ M(Ψ(W, B̃))|` of the change of variables by the adapted chart
(`chartJacobian`, `isAdaptedChart_fluctCoord`) is `𝒥(W, B̃)` (`fluctJacobian`).  Of the central
bonds, the average at `c` reads only `b₀(c)`, so that `∂_κ M(Ψ)` is block diagonal over `c ∈ 𝖼'`
(`det_kappaBlock_averageChartDeriv`: its blocks are the maps `L q_c` formed at `Ψ(W, B̃)`), with
the blocks `(q + P) D(-B'(b₀(c)), 0)`, where `σ(B'(b₀))|det D(-B'(b₀), 0)| = σ₀` and
`det(q + P) = det q / det(I - q⁻¹K)` (`eq:central-jacobian`, `eq:central-change`);
`h ∂D̃/∂B (C B̃)` is block diagonal with the blocks `q⁻¹K_c`; and `B'_W(B̃) = B̃` on `𝖻'^*`.  The
recentring of the charts at `Ψ(W, B̃)` and the factor `D(-B'(b₀), 0)` are ours and upstream's: the
Core's `eq:central-change` uses the charts centred at `V^ref(b₀(c))` (ledger #294).  Upstream
proves a sorry-free analogue on the multiscale lattices
(`CoreLean.RetainedUnit.CoordFamily.Jac_identity`, `det_Ac_relation`). -/
theorem chartJacobian_eq_fluctJacobian [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    chartJacobian hG (S.bondEquiv hL) (fun W B ↦ fluctCoord hG r L S (Vref W) B)
      (averageChartDeriv hG r S F) W B = fluctJacobian hG r L S (Vref W).toConfig B := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  set V := (Vref W).toConfig
  set z := fluctCoord hG r L S (Vref W) B
  set Y : S.coarse → LieSpace hG := fun c ↦ linearisedField hG r L S V B (S.bondEquiv hL (.inr c))
  set d : S.coarse → ℝ := fun c ↦
    centralLinearisingDet hG r L V (unitProj r L V S.coarse (lieForm hG S.starBonds B)) c.1
  set q : S.coarse → ℝ := fun c ↦ |LinearMap.det (unitQcLie hG r L V c.1)|
  set q' : S.coarse → ℝ := fun c ↦
    |LinearMap.det (unitQcLie hG r L (GField.glue S.fine z F).toConfig c.1)|
  set σ₀ := haarDensityZero hG
  have hσ₀ : 0 < σ₀ := haarDensityZero_pos hG
  -- the factors of one central bond
  have hrel : ∀ c, q' c * haarDensity hG (Y c) * d c = q c * σ₀ := fun c ↦
    hV.abs_det_unitQcLie_glue_fluctCoord_mul hL hm ha₈' hW hB c
  have hd : ∀ c, 0 < d c := fun c ↦ hV.centralLinearisingDet_pos hL hm ha₈' hW hB c
  have hY : ∀ c, 0 < haarDensity hG (Y c) := fun c ↦
    haarDensity_pos (hV.linearisedField_mem_chartBall hL (by omega) ha₈' hW hB _)
  have hq' : ∀ c, 0 < q' c := fun c ↦ abs_pos.2 <|
    (isRealUnitAverage_glue_fluctCoord hL (by omega) hV ha₈' hW hB).det_unitQcLie_ne_zero hG c.2
  have hq : ∀ c, q c ≠ 0 := fun c h ↦ by
    have := hrel c
    rw [h, zero_mul] at this
    exact (mul_pos (mul_pos (hq' c) (hY c)) (hd c)).ne' this
  have hq'' : ∀ c, q' c = q c * σ₀ / (haarDensity hG (Y c) * d c) := fun c ↦ by
    rw [eq_div_iff (mul_pos (hY c) (hd c)).ne', ← mul_assoc, hrel c]
  -- the three factors of `𝒥`
  have hstar : ∀ s, linearisedField hG r L S V B (S.bondEquiv hL (.inl s)) = B s := fun s ↦
    linearisedField_apply_of_mem_starBonds V B _ s.2
  have hlin := hS.linearisingDet_eq_prod hr hL hm (B := B) <|
    (hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB).trans_lt
      (half_lt_self (unitFixedRadius_pos hr.pos hL.pos))
  rw [chartJacobian, fluctJacobian, det_kappaBlock_averageChartDeriv hL hm, Finset.abs_prod,
    centralFactor, ← Finset.prod_coe_sort S.coarse,
    S.prod_fine_eq_prod_starBonds_mul_prod_coarse hL, hlin]
  simp only [hstar]
  -- fold the abbreviations
  change _ / ∏ c, q' c = (σ₀ ^ _)⁻¹ * (∏ c, (q c)⁻¹) * (_ * ∏ c, haarDensity hG (Y c)) * ∏ c, d c
  simp only [hq'']
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Finset.prod_inv_distrib]
  have h1 : ∏ c, q c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ hq c
  have h2 : ∏ c, haarDensity hG (Y c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ (hY c).ne'
  have h3 : ∏ c, d c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ (hd c).ne'
  field_simp

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**, for vector-valued functions:
for an integrable function `Φ` of the gauge fields on `𝖻'`, with values in a real normed space,
which vanishes outside the image of `Ψ`, and a bounded Borel function `f` of the gauge fields on
`𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{‖B̃‖_∞ ≤ a_8} 𝒥(W, B̃) Φ(Ψ(W, B̃)) dB̃ dW`,

with the product Haar measures on `𝖻'` and `𝖼'` and the product Lebesgue measure on the functions
on `𝖻'^*` with values in `𝔤`.  The Core takes `Φ` real, bounded and Borel, which gives the
integrability (`Integrable.of_bound`); this case is `integral_eq_integral_fluctCoord`.  The values
in a normed space are for the Lean form of `thm:step-identity`
(`HistoryTests.integral_labelTest_eq_sum_step`), which [WL], `prop:step-identity`, needs for the
complex dressed loop; the Core states the theorem for a scalar `Φ`.  No `CompleteSpace` is assumed,
as in Mathlib; for a space which is not complete both sides are `0`.  It is the change of variables
by the adapted chart `Ψ` (`isAdaptedChart_fluctCoord`, `IsAdaptedChart.integral_smul_eq`), whose
Jacobian is `𝒥` (`chartJacobian_eq_fluctJacobian`). -/
theorem integral_smul_eq_integral_fluctCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : Odd L) (hm : 3 ≤ m) (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) • Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W • ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈},
        fluctJacobian hG r L S (Vref W).toConfig B • Φ (fluctCoord hG r L S (Vref W) B)
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  have : NeZero m := ⟨by omega⟩
  have hΨ := isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈'
  change ∫ Vj, f (glueAverage hr S F Vj) • Φ Vj ∂(Measure.pi fun _ ↦ haar G) = _
  rw [hΨ.integral_smul_eq hf hfb hΦ fun V hV' ↦ hΦ0 V fun W hW B hB he ↦
    hV' ⟨(W, B), ⟨hW, hB⟩, he⟩]
  refine setIntegral_congr_fun hV.measurableSet fun W hW ↦ congrArg (f W • ·) ?_
  exact setIntegral_congr_fun hΨ.measurableSet_fiber fun B hB ↦
    congrArg (· • _) (chartJacobian_eq_fluctJacobian hL hm hV ha₈' hW hB)

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**: for a bounded Borel function
`Φ` of the gauge fields on `𝖻'`, with values in a real normed space, which vanishes outside the image
of `Ψ`, and a bounded Borel function `f` of the gauge fields on `𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{‖B̃‖_∞ ≤ a_8} Φ(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`.

It is `integral_smul_eq_integral_fluctCoord` for real functions. -/
theorem integral_eq_integral_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → ℝ} (hΦ : Measurable Φ) (hΦb : ∃ C, ∀ V, |Φ V| ≤ C)
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) * Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W * ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈},
        Φ (fluctCoord hG r L S (Vref W) B) * fluctJacobian hG r L S (Vref W).toConfig B
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨C, hC⟩ := hΦb
  simpa only [smul_eq_mul, mul_comm (fluctJacobian hG r L S _ _)] using
    integral_smul_eq_integral_fluctCoord hL hm hV ha₈'
      (.of_bound hΦ.aestronglyMeasurable C (.of_forall hC)) hΦ0 hf hfb

/-- On the domain `𝒲 × {‖B‖_∞ ≤ a_8}` the Jacobian of the adapted chart `Ψ` is `𝒥`
(`chartJacobian_eq_fluctJacobian`), as densities. -/
theorem ofReal_chartJacobian_ae_eq_fluctJacobian [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    (fun p ↦ ENNReal.ofReal (chartJacobian hG (S.bondEquiv hL)
        (fun W B ↦ fluctCoord hG r L S (Vref W) B) (averageChartDeriv hG r S F) p.1 p.2)) =ᵐ[
      ((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})]
      fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2) := by
  have hΨ := isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈'
  filter_upwards [ae_restrict_mem (hV.measurableSet.prod hΨ.measurableSet_fiber)] with p hp
  rw [chartJacobian_eq_fluctJacobian hL hm hV ha₈' hp.1 hp.2]

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, as a change of variables**: the
coordinates `(W, B̃) ↦ Ψ(W, B̃)` carry `𝒥(W, B̃) dB̃ dW` on `𝒲 × {‖B̃‖_∞ ≤ a_8}`, with the product
Haar measure on `𝖼'` and the product Lebesgue measure on the functions on `𝖻'^*` with values in
`𝔤`, to the product Haar measure on `𝖻'` restricted to the image of `Ψ`.  It is the measure form of
`integral_smul_eq_integral_fluctCoord`. -/
theorem isChangeOfVariables_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Measure.IsChangeOfVariables (fun p ↦ fluctCoord hG r L S (Vref p.1) p.2)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈}))
      (fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2))
      ((Measure.pi fun _ ↦ haar G).restrict ((fun p ↦ fluctCoord hG r L S (Vref p.1) p.2) ''
        𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})) :=
  have : NeZero m := ⟨by omega⟩
  (isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈').isChangeOfVariables.congr_density
    (ofReal_chartJacobian_ae_eq_fluctJacobian hL hm hV ha₈')

/-- The density `𝒥` of the change of variables `isChangeOfVariables_fluctCoord` is almost
everywhere measurable. -/
theorem aemeasurable_ofReal_fluctJacobian (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    AEMeasurable (fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2))
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})) :=
  have : NeZero m := ⟨by omega⟩
  (isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈').aemeasurable_chartJacobian.congr
    (ofReal_chartJacobian_ae_eq_fluctJacobian hL hm hV ha₈')

end Theorem

end WilsonLoop

end CoreLean
