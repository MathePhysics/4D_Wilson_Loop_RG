module

public import CoreLean.RemJac2
public import CoreLean.WilsonLoop.Core.LinearisingLink
public import CoreLean.WilsonLoop.Core.StepIdentityProof

@[expose] public section

/-!
# The Jacobian of the coordinates in the two layers

Core (`BALABAN_CORE.tex`) `eq:jacobian`, `def:fluctuation-remainder`: the logarithm of `𝒥(W, B̃)/𝒥(W, 0)` is the sum over `c ∈ 𝖼'` of
`log det(I - (L q_c)⁻¹ K_c)` and over `b ∈ 𝖻'` of `log det φ(ad_{B'(b)})`.

* `detLie_id_sub_eq`: the determinant on `𝔤^c` of `I - T`, for `T` which preserves `𝔤`, is the determinant of the compression.
* `exists_log_fluctJacobian_div`: the logarithm of the ratio of the Jacobians.
* `RetainedUnit.CoordSetting.log_centralLinearisingDet_eq`: the first summands are the functions `Jc` of a coordinate setting.
-/

open Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open GaugeGroup RetainedUnit

/-- **The determinant of `I - T` on `𝔤^c`** is that of its compression to `𝔤`, for a map `T` which preserves `𝔤`. -/
theorem detLie_id_sub_eq {G : GaugeGroup N} (hG : G.LieInput) {T : Mat →L[ℂ] Mat} (hT : Set.MapsTo T G.lie G.lie) :
    detLie hG (ContinuousLinearMap.id ℂ Mat - T) =
      ((LinearMap.det (LinearMap.id - LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ)) : ℝ) : ℂ) := by
  have hS : ∀ Z ∈ G.lie, (ContinuousLinearMap.id ℂ Mat - T) Z ∈ G.lie := fun Z hZ ↦ (lieSubmodule hG).sub_mem hZ (hT hZ)
  rw [detLie_lie hG _ hS, ← LinearMap.det_conj (LinearMap.id - LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ))
    (LieSpace.equivLieSub hG).toLinearEquiv]
  refine congrArg (fun f ↦ ((LinearMap.det f : ℝ) : ℂ)) (LinearMap.ext fun X ↦ Subtype.ext ?_)
  obtain ⟨Y, rfl⟩ := (LieSpace.equivLieSub hG).surjective X
  have h1 := LieSpace.val_compress_of_mapsTo (hG := hG) (T := T.toLinearMap.restrictScalars ℝ) hT Y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, Submodule.coe_sub, LieSpace.coe_equivLieSub_apply, h1]
  rfl

section Ratio

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The logarithm of the ratio of the Jacobians** (Core, `eq:jacobian`, `eq:fluctuation-remainder`): for `‖C B̃‖ ≤ a₇/2` and small `B'(B̃)`,
`log(𝒥(V, B̃)/𝒥(V, 0)) = Σ_c log det(I - (L q_c)⁻¹K_c) + Σ_b log det φ(ad_{B'(b)})`, with positive determinants. -/
theorem exists_log_fluctJacobian_div (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {L m : ℕ} [NeZero (L * m)] (_ : Odd L) (_ : 3 ≤ m) {S : CoordinateSets L m} {F V : GField G (L * m)}
      (_ : IsCoordinateSetting G r S F.toConfig V.toConfig) (_ : GField.glue S.fine (GField.restrict S.fine V) F = V)
      (B : S.starBonds → LieSpace hG)
      (_ : ‖unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L / 2)
      (_ : ∀ b, ‖LieSpace.val (linearisedField hG r L S V.toConfig B b)‖ < ρ),
      ((Real.log (fluctJacobian hG r L S V.toConfig B / fluctJacobian hG r L S V.toConfig 0) : ℝ) : ℂ) =
        ∑ c ∈ S.coarse, Complex.log
            (centralLinearisingDet hG r L V.toConfig (unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)) c : ℝ) +
          ∑ b, Complex.log (detC hG (LieSpace.val (linearisedField hG r L S V.toConfig B b))) := by
  obtain ⟨-, ρ, hρ, hdens⟩ := haarDensity_holomorphic hG G.isClosed_mats
  refine ⟨ρ, hρ, ?_⟩
  intro L m _ hL hm S F V hS hV B hB hb
  have : NeZero m := ⟨by omega⟩
  have hR := IsRealCoordinateSetting.of_gField hS
  have hσ := haarDensityZero_pos hG
  have hcf := (hR.isRealUnitAverage hG hr hL (by omega)).centralFactor_pos hG
  have hc : ∀ c ∈ S.coarse, 0 < centralLinearisingDet hG r L V.toConfig (unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)) c :=
    fun c hc ↦ hR.centralLinearisingDet_pos hr hL hG (by omega) hB
      ((hR.isRealUnitAverage hG hr hL (by omega)).unitProj_apply_mem_lie hG (lieForm_apply_mem B)) hc
  have hdens' : ∀ b, ∃ d : ℝ, 0 < d ∧ detC hG (LieSpace.val (linearisedField hG r L S V.toConfig B b)) = d ∧
      haarDensity hG (linearisedField hG r L S V.toConfig B b) = haarDensityZero hG * d := fun b ↦ by
    obtain ⟨d, h1, h2, h3⟩ := hdens (LieSpace.equivLieSub hG (linearisedField hG r L S V.toConfig B b)) (hb b)
    refine ⟨d, h1, h2, ?_⟩
    rw [haarDensityZero_def, haarDensity_eq_retainedUnit_haarDensity, haarDensity_eq_retainedUnit_haarDensity, map_zero]
    exact h3
  choose d hd hdC hdσ using hdens'
  have hcard : Fintype.card S.fine = S.starBonds.card + S.coarse.card := by
    have := Fintype.card_congr (S.bondEquiv hL)
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at this
    exact this.symm
  have hratio : fluctJacobian hG r L S V.toConfig B / fluctJacobian hG r L S V.toConfig 0 =
      (∏ c ∈ S.coarse, centralLinearisingDet hG r L V.toConfig (unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)) c) * ∏ b, d b := by
    rw [hS.fluctJacobian_zero hr hL hm, Fintype.card_coe, fluctJacobian, Finset.prod_congr rfl fun b _ ↦ hdσ b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, hcard, pow_add, hS.linearisingDet_eq_prod hr hL hm (hB.trans_lt (half_lt_self (unitFixedRadius_pos hr.pos hL.pos))),
      Finset.prod_coe_sort S.coarse fun c ↦
        centralLinearisingDet hG r L V.toConfig (unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)) c]
    field_simp
  rw [hratio, Real.log_mul (Finset.prod_pos hc).ne' (Finset.prod_pos fun b _ ↦ hd b).ne', Real.log_prod fun c hc' ↦ (hc c hc').ne',
    Real.log_prod fun b _ ↦ (hd b).ne', Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc' ↦ Complex.ofReal_log (hc c hc').le) (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [hdC b, Complex.ofReal_log (hd b).le]

end Ratio

end WilsonLoop

namespace RetainedUnit

open WilsonLoop Lattices SequenceIndex SequenceAverages MultiscaleAverages BlockPaths AverageHolo RelativeAverage

/-- The map `δ_{b₀}` at the central bond commutes with the identification of the lattices. -/
theorem cast_deltaB_bZero {n n' : ℕ} (e : n = n') (y : Site n) (μ : Fin 4) (h : ℕ) (Z : Mat) :
    Form1.cast e (deltaB (bZero y μ h) Z) = deltaB (bZero (y.cast e) μ h) Z := by
  subst e
  rfl

/-- The map `q_c` commutes with the identification of the lattices. -/
theorem qc_cast {n n' : ℕ} (e : n = n') (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    qc (V.cast e) (y.cast e) μ h = qc V y μ h := by
  subst e
  rfl

namespace CoordSetting

variable {S : SeqDom} {n : ℕ} {G : GaugeGroup N} {r : ℝ} (σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n)

/-- **The maps `(L q_c)⁻¹` of the two layers agree** at the coarse bonds. -/
theorem qinv_eq_inverse_unitQc (hr : G.IsLogRadius r) (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    σ.qinv c = Ring.inverse ((S.L : ℂ) • unitQc r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) c) := by
  obtain ⟨u, A, H⟩ := σ.exists_isNearTrivialWith hn hc
  have hV := H.avgLoopsLtAt hr S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1)) (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)
  rw [natCast_smul_unitQc_eq_smul_qc S.L_odd hV, scaleSite_eq_cast_up hn (S.nn_eq_L_mul hn), ← hS_eq_div_two, qc_cast]
  rfl

/-- **The maps `K_c` of the two layers agree** at the coarse bonds, for `‖B‖ < a₇`. -/
theorem Kc_eq_unitCentralDeriv (hr : G.IsLogRadius r) (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < unitFixedRadius r S.L) :
    Kc σ B c = unitCentralDeriv r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) (Form1.cast (S.nn_eq_L_mul hn) B) c := by
  obtain ⟨u, A, H⟩ := σ.exists_isNearTrivialWith hn hc
  set e := S.nn_eq_L_mul hn
  set V := σ.Vref.cast e
  have hδ : ∀ Y : Mat, Form1.cast e (B + deltaB (cb (hS S) S.mT S.k n c) Y) = Form1.cast e B + Form1.single (unitCentralBond S.L c) Y := fun Y ↦ by
    rw [← Form1.castₗ_apply, map_add, Form1.castₗ_apply, Form1.castₗ_apply, cast_deltaB_bZero, unitCentralBond_eq_bZero,
      scaleSite_eq_cast_up hn e, ← hS_eq_div_two, deltaB_eq_single]
  have hball : {B : Form1 N (S.L * nn (hS S) S.mT S.k (n + 1)) | blockNorm S.L c B < unitFixedRadius r S.L} ∈ nhds (Form1.cast e B) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((Form1.norm_cast e B).trans_lt hB)))
      fun X hX ↦ (blockNorm_le_norm c X).trans_lt (mem_ball_zero_iff.1 hX)
  have hd := ((differentiableOn_unitD_apply hr S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1)) H).differentiableAt hball).hasFDerivAt
  have h0 : Form1.cast e B + Form1.single (unitCentralBond S.L c) (0 : Mat) = Form1.cast e B := by rw [map_zero, add_zero]
  have hcomp := HasFDerivAt.comp (0 : Mat) (h0.symm ▸ hd) ((Form1.single (N := N) (unitCentralBond S.L c)).hasFDerivAt.const_add (Form1.cast e B))
  rw [h0] at hcomp
  refine (Filter.EventuallyEq.fderiv_eq ?_).trans hcomp.fderiv
  have hcont : Continuous fun Y : Mat ↦ B + deltaB (cb (hS S) S.mT S.k n c) Y := continuous_const.add (ContinuousLinearMap.continuous _)
  filter_upwards [hcont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (x := B + deltaB (cb (hS S) S.mT S.k n c) 0)
    (by rw [map_zero, add_zero]; exact mem_ball_zero_iff.2 hB))] with Y hY
  rw [σ.Dset_eq_unitD hr hn hc (mem_ball_zero_iff.1 hY).le, hδ]
  rfl

/-- **The factors of the linearising determinant are those of the setting** (Core, `eq:jacobian`, `eq:fluctuation-remainder`): for `‖B‖ < a₇` and a map
`(L q_c)⁻¹K_c` which preserves `𝔤`, `J_c(B)` is the logarithm of `det(I - (L q_c)⁻¹K_c)` on `𝔤`. -/
theorem log_centralLinearisingDet_eq (hr : G.IsLogRadius r) (hG : G.LieInput) (hn : n < S.k)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < unitFixedRadius r S.L)
    (hT : Set.MapsTo (Ring.inverse ((S.L : ℂ) • unitQc r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) c) ∘L
      unitCentralDeriv r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) (Form1.cast (S.nn_eq_L_mul hn) B) c) G.lie G.lie) :
    Complex.log (centralLinearisingDet hG r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) (Form1.cast (S.nn_eq_L_mul hn) B) c : ℝ) = Jc σ hG B c := by
  rw [Jc, σ.qinv_eq_inverse_unitQc hr hn hc, σ.Kc_eq_unitCentralDeriv hr hn hc hB, detLie_id_sub_eq hG hT]
  rfl

end CoordSetting

end RetainedUnit

end CoreLean
