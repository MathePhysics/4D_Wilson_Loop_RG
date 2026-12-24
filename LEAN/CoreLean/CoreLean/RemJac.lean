module

public import CoreLean.RetainedHaarHolo
public import CoreLean.RetainedCentralJacobian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

@[expose] public section

/-! # `lem:remainder-local`, RL5a: the determinants of the Jacobian at complex fields

The proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `J_c(A) = log det(I − (Lq_c)⁻¹K_c)` and
`J_b(A) = log(σ(B'(b))/σ₀)`, "holomorphic: … the logarithm of a determinant near `I` [is], and `σ` is, by
`lem:haar-density`". At complex fields the determinants are those of maps of `𝔤^c`, read in the complex coordinates
`coordC` of a real basis `vR` of `𝔤` (as `detC`, the holomorphic form of `σ/σ₀`): `detLie M = det(coordC_i(M vR_j))`.
* `detLie`, `detLie_id`: `detLie I = 1`;
* `analyticAt_detLie`: along a holomorphic family of maps `detLie` is holomorphic;
* `detLie_lie`: on maps preserving `𝔤` it is the real determinant on `𝔤` (`LinearMap.det` of `restrictLie`). -/

open Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The determinant of a map of `𝔤^c`** in the coordinates `coordC` of the real basis `vR` of `𝔤`. -/
def detLie (M : Mat →L[ℂ] Mat) : ℂ := (Matrix.of fun i j => coordC hG i (M (vR hG j))).det

/-- `detLie I = 1`. -/
theorem detLie_id : detLie hG (ContinuousLinearMap.id ℂ Mat) = 1 := by
  unfold detLie
  have : (Matrix.of fun i j => coordC hG i ((ContinuousLinearMap.id ℂ Mat) (vR hG j))) = 1 := by
    ext i j
    simp only [Matrix.of_apply, ContinuousLinearMap.id_apply, coordC_vR, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [this, Matrix.det_one]

/-- **`detLie` is holomorphic along a holomorphic family of maps.** -/
theorem analyticAt_detLie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : E → Mat →L[ℂ] Mat} {e : E}
    (hM : AnalyticAt ℂ M e) : AnalyticAt ℂ (fun x => detLie hG (M x)) e :=
  analyticAt_det_of (fun x => Matrix.of fun i j => coordC hG i (M x (vR hG j))) fun i j =>
    (analyticAt_linearMap (coordC hG i) _).comp
      ((ContinuousLinearMap.apply ℂ Mat (vR hG j)).analyticAt _ |>.comp hM)

/-- **On maps preserving `𝔤`, `detLie` is the real determinant on `𝔤`.** -/
theorem detLie_lie (M : Mat →L[ℂ] Mat) (hS : ∀ Z ∈ G.lie, M Z ∈ G.lie) :
    detLie hG M = ((LinearMap.det (restrictLie hG M hS) : ℝ) : ℂ) := by
  rw [← LinearMap.det_toMatrix (bR hG)]
  have h := Complex.ofRealHom.map_det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG M hS))
  rw [show ((Matrix.det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG M hS)) : ℝ) : ℂ) =
    Complex.ofRealHom (Matrix.det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG M hS))) from rfl, h]
  unfold detLie
  congr 1
  ext i j
  rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  show _ = (((bR hG).repr ((restrictLie hG M hS) ((bR hG) j)) i : ℝ) : ℂ)
  rw [← coordC_lie hG i]
  rfl

/-- The coordinate functional `coordC_i` as a continuous linear map. -/
def coordCL (i : Fin (Module.finrank ℝ ↥(lieSub hG))) : Mat →L[ℂ] ℂ := (coordC hG i).toContinuousLinearMap

/-- The bound of the entries of the matrix of `I − zT` for `‖zT‖ ≤ 1`. -/
def entryBound : ℝ := 2 * (∑ i, ‖coordCL hG i‖) * (∑ j, ‖vR hG j‖)

/-- The constant of `detLie_sub_one_le`: `d!(2c)^d + 1`. -/
def detK : ℝ := (Nat.factorial (Module.finrank ℝ ↥(lieSub hG)) : ℝ) * entryBound hG ^ Module.finrank ℝ ↥(lieSub hG) + 1

lemma entryBound_nonneg : 0 ≤ entryBound hG := by
  unfold entryBound
  have h1 : 0 ≤ ∑ i, ‖coordCL hG i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ j, ‖vR hG j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  positivity

lemma detK_pos : 0 < detK hG := by
  unfold detK
  have := entryBound_nonneg hG
  positivity

/-- **The entries of the matrix of `I − S` for `‖S‖ ≤ 1`.** -/
lemma entry_le (S : Mat →L[ℂ] Mat) (hS : ‖S‖ ≤ 1) (i j : Fin (Module.finrank ℝ ↥(lieSub hG))) :
    ‖coordC hG i ((ContinuousLinearMap.id ℂ Mat - S) (vR hG j))‖ ≤ entryBound hG := by
  have h1 : ‖coordC hG i ((ContinuousLinearMap.id ℂ Mat - S) (vR hG j))‖ ≤
      ‖coordCL hG i‖ * ‖(ContinuousLinearMap.id ℂ Mat - S) (vR hG j)‖ := (coordCL hG i).le_opNorm _
  have h2 : ‖(ContinuousLinearMap.id ℂ Mat - S) (vR hG j)‖ ≤ 2 * ‖vR hG j‖ := by
    calc ‖(ContinuousLinearMap.id ℂ Mat - S) (vR hG j)‖ ≤ ‖ContinuousLinearMap.id ℂ Mat - S‖ * ‖vR hG j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ‖vR hG j‖ := by
          gcongr
          calc ‖ContinuousLinearMap.id ℂ Mat - S‖ ≤ ‖ContinuousLinearMap.id ℂ Mat‖ + ‖S‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hS
            _ = 2 := by norm_num
  have hi : ‖coordCL hG i‖ ≤ ∑ i, ‖coordCL hG i‖ :=
    Finset.single_le_sum (f := fun i => ‖coordCL hG i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖vR hG j‖ ≤ ∑ j, ‖vR hG j‖ :=
    Finset.single_le_sum (f := fun j => ‖vR hG j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  unfold entryBound
  calc _ ≤ ‖coordCL hG i‖ * (2 * ‖vR hG j‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ (∑ i, ‖coordCL hG i‖) * (2 * ∑ j, ‖vR hG j‖) := by gcongr
    _ = _ := by ring

/-- **The determinant of `I − S` is bounded for `‖S‖ ≤ 1`.** -/
lemma norm_detLie_le (S : Mat →L[ℂ] Mat) (hS : ‖S‖ ≤ 1) :
    ‖detLie hG (ContinuousLinearMap.id ℂ Mat - S)‖ ≤ detK hG - 1 := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
    (A := Matrix.of fun i j => coordC hG i ((ContinuousLinearMap.id ℂ Mat - S) (vR hG j))) (x := entryBound hG)
    fun i j => entry_le hG S hS i j
  simp only [Fintype.card_fin, nsmul_eq_mul] at h
  unfold detK
  simpa [detLie] using h

/-- **`|detLie(I − T) − 1| ≤ K‖T‖`** for `‖T‖ ≤ 1/2`. -/
theorem detLie_sub_one_le (T : Mat →L[ℂ] Mat) (hT : ‖T‖ ≤ 1 / 2) :
    ‖detLie hG (ContinuousLinearMap.id ℂ Mat - T) - 1‖ ≤ detK hG * ‖T‖ := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [detLie_id]
  have hn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  set R := 1 / ‖T‖ with hR
  have hR2 : 2 ≤ R := by rw [hR, le_div_iff₀ hn]; linarith
  set g : ℂ → ℂ := fun z => detLie hG (ContinuousLinearMap.id ℂ Mat - z • T) with hg
  have hdiff : DifferentiableOn ℂ g (ball 0 R) := fun z _ =>
    (analyticAt_detLie hG (M := fun z : ℂ => ContinuousLinearMap.id ℂ Mat - z • T)
      (analyticAt_const.sub (analyticAt_id.smul analyticAt_const))).differentiableAt.differentiableWithinAt
  have hg0 : g 0 = 1 := by simp only [hg, zero_smul, sub_zero]; exact detLie_id hG
  have hmaps : Set.MapsTo g (ball 0 R) (closedBall (g 0) (detK hG)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hzT : ‖z • T‖ ≤ 1 := by
      rw [norm_smul]
      calc ‖z‖ * ‖T‖ ≤ R * ‖T‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
        _ = 1 := by rw [hR]; field_simp
    rw [mem_closedBall, dist_eq_norm, hg0]
    calc ‖g z - 1‖ ≤ ‖g z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (detK hG - 1) + 1 := add_le_add (norm_detLie_le hG _ hzT) (by rw [norm_one])
      _ = detK hG := by ring
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; linarith
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1
  rw [dist_zero_right, norm_one, mul_one, dist_eq_norm, hg0] at hS
  have e1 : g 1 = detLie hG (ContinuousLinearMap.id ℂ Mat - T) := by simp only [hg, one_smul]
  rw [e1] at hS
  refine hS.trans (le_of_eq ?_)
  rw [hR]
  field_simp

/-- **`|log detLie(I − T)| ≤ (3/2)K‖T‖`** for `‖T‖ ≤ 1/(2K)`. -/
theorem norm_log_detLie_le (T : Mat →L[ℂ] Mat) (hT : 2 * detK hG * ‖T‖ ≤ 1) :
    ‖Complex.log (detLie hG (ContinuousLinearMap.id ℂ Mat - T))‖ ≤ 3 / 2 * (detK hG * ‖T‖) := by
  have hK := detK_pos hG
  have hK1 : 1 ≤ detK hG := by
    unfold detK
    have := entryBound_nonneg hG
    have : 0 ≤ (Nat.factorial (Module.finrank ℝ ↥(lieSub hG)) : ℝ) * entryBound hG ^ Module.finrank ℝ ↥(lieSub hG) :=
      by positivity
    linarith
  have hT2 : ‖T‖ ≤ 1 / 2 := by
    have := norm_nonneg T
    nlinarith
  have hd := detLie_sub_one_le hG T hT2
  have hd2 : ‖detLie hG (ContinuousLinearMap.id ℂ Mat - T) - 1‖ ≤ 1 / 2 := by linarith
  have e : detLie hG (ContinuousLinearMap.id ℂ Mat - T) = 1 + (detLie hG (ContinuousLinearMap.id ℂ Mat - T) - 1) := by
    ring
  rw [e]
  exact (Complex.norm_log_one_add_half_le_self hd2).trans (by gcongr)

/-- `φ(ad_0) = I`. -/
lemma phiAd_zero : phiAd (0 : Mat) = ContinuousLinearMap.id ℂ Mat := by
  unfold phiAd
  have had : BakerCampbellHausdorff.ad ℂ (Complex.I • (0 : Mat)) = 0 := by
    ext X : 1
    simp [BakerCampbellHausdorff.ad]
  rw [had, neg_zero, expSubOneDiv_eq_ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_zero]
  simp [phiCoeff]
  rfl

/-- `detC(0) = 1`. -/
lemma detC_zero : detC hG (0 : Mat) = 1 := by
  unfold detC
  rw [phiAd_zero]
  have := detLie_id hG
  unfold detLie at this
  exact this

/-- **`|J_b| = |log detC(B'(b))| ≤ C‖B'(b)‖`** near `0` (the core's bound `C‖B'‖²` uses the evenness of `σ`; the proof
of `lem:remainder-local`(iii) needs the linear bound only, for `V_J`). -/
theorem norm_log_detC_le : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ X : Mat, ‖X‖ ≤ r →
    ‖Complex.log (detC hG X)‖ ≤ C * ‖X‖ := by
  have hd : DifferentiableAt ℂ (detC hG) 0 := (analyticAt_detC hG 0).differentiableAt
  obtain ⟨C, hC⟩ := hd.isBigO_sub.bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hball⟩ := hC
  set C' := max C 0 with hC'
  refine ⟨3 / 2 * C', min (ε / 2) (1 / (2 * (C' + 1))), by positivity, lt_min (by positivity) (by positivity),
    fun X hX => ?_⟩
  have hXε : dist X 0 < ε := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hX.trans (min_le_left _ _)) (by linarith)
  have h1 := hball hXε
  rw [detC_zero, sub_zero] at h1
  have h1' : ‖detC hG X - 1‖ ≤ C' * ‖X‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hX2 : ‖X‖ ≤ 1 / (2 * (C' + 1)) := hX.trans (min_le_right _ _)
  have hC0 : 0 ≤ C' := le_max_right _ _
  have h2 : C' * ‖X‖ ≤ 1 / 2 := by
    have : C' * ‖X‖ ≤ (C' + 1) * (1 / (2 * (C' + 1))) :=
      mul_le_mul (by linarith) hX2 (norm_nonneg _) (by linarith)
    rw [show (C' + 1) * (1 / (2 * (C' + 1))) = 1 / 2 by field_simp] at this
    exact this
  have e : detC hG X = 1 + (detC hG X - 1) := by ring
  rw [e]
  refine (Complex.norm_log_one_add_half_le_self (h1'.trans h2)).trans ?_
  have := mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

end RetainedUnit
end CoreLean
