module

public import CoreLean.RetainedHaarFormula
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# `lem:haar-density`: the holomorphic form of `σ` near `0`

BALABAN_CORE.tex (`5897e58756b5`), `lem:haar-density`, the last sentence: for small `X`, `σ(X) = σ₀ det φ(ad_X)`, the
restriction to `𝔤` of a holomorphic function on `𝔤^c`. Plan: `SECTION10_PLAN.md`, A4, (F6), (H8).

* `analyticAt_expSubOneDiv`: `expSubOneDiv` is the sum of the power series `Σ T^k/(k+1)!` of infinite radius;
  `analyticAt_phiAd`: `W ↦ φ(ad_W)` is holomorphic.
* `haarDensity_near_zero`: near `0`, `det φ(ad_X) > 0` on `𝔤` and `σ(X) = σ₀ det φ(ad_X)`.
* `linearIndependent_vR`, `coordC`: a real basis of `𝔤` is a complex basis of `𝔤^c`, with complex coordinates
  extended linearly to the matrices; `detC Z`: the determinant of `φ(ad_Z)` in these coordinates.
* `analyticAt_detC`, `detC_lie`: `detC` is holomorphic, and on `𝔤` it is the real determinant of `φ(ad_X)`.
* `haarDensity_holomorphic`: the last clause of `lem:haar-density`.
-/

open Matrix MeasureTheory Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Analytic

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

/-- The coefficients `1/(k+1)!`. -/
def phiCoeff (k : ℕ) : ℂ := ((Nat.factorial (k + 1) : ℕ) : ℂ)⁻¹

lemma expSubOneDiv_eq_ofScalarsSum (T : 𝔹) :
    BakerCampbellHausdorff.expSubOneDiv ℂ T = FormalMultilinearSeries.ofScalarsSum (E := 𝔹) phiCoeff T := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; rfl

lemma radius_phiSeries : (FormalMultilinearSeries.ofScalars 𝔹 phiCoeff).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto 𝔹 _ (Eventually.of_forall fun n => ?_) ?_
  · simp only [phiCoeff, ne_eq, inv_eq_zero, Nat.cast_eq_zero]; exact Nat.factorial_ne_zero _
  · have e : (fun n : ℕ => ‖phiCoeff n.succ‖ / ‖phiCoeff n‖) = fun n : ℕ => ((n : ℝ) + 2)⁻¹ := funext fun n => by
      simp only [phiCoeff, norm_inv, Complex.norm_natCast]
      rw [Nat.factorial_succ (n.succ), Nat.cast_mul]
      have h1 : ((Nat.factorial (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2 : ((n.succ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      field_simp
      push_cast; ring
    rw [e]
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; ring

/-- **`expSubOneDiv` is holomorphic.** -/
theorem analyticAt_expSubOneDiv (T : 𝔹) : AnalyticAt ℂ (BakerCampbellHausdorff.expSubOneDiv ℂ (𝔹 := 𝔹)) T := by
  have hr := (radius_phiSeries (𝔹 := 𝔹))
  have hp := (FormalMultilinearSeries.ofScalars 𝔹 phiCoeff).hasFPowerSeriesOnBall (by rw [hr]; exact WithTop.top_pos)
  have e : BakerCampbellHausdorff.expSubOneDiv ℂ (𝔹 := 𝔹) = (FormalMultilinearSeries.ofScalars 𝔹 phiCoeff).sum :=
    funext fun T => expSubOneDiv_eq_ofScalarsSum T
  rw [e]
  exact hp.analyticAt_of_mem (by rw [hr]; exact edist_lt_top _ _)

end Analytic

/-- In a Banach algebra, `x ↦ expSubOneDiv(-ad(cx))` is holomorphic. -/
theorem analyticAt_expSubOneDiv_negAd {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (c : ℂ)
    (a : 𝔸) : AnalyticAt ℂ (fun x : 𝔸 => BakerCampbellHausdorff.expSubOneDiv ℂ (-BakerCampbellHausdorff.ad ℂ (c • x)))
      a := by
  set L : 𝔸 →L[ℂ] (𝔸 →L[ℂ] 𝔸) := -(c • (ContinuousLinearMap.mul ℂ 𝔸 - (ContinuousLinearMap.mul ℂ 𝔸).flip))
  have e : (fun x : 𝔸 => BakerCampbellHausdorff.expSubOneDiv ℂ (-BakerCampbellHausdorff.ad ℂ (c • x))) =
      BakerCampbellHausdorff.expSubOneDiv ℂ ∘ L := funext fun x => by
    simp only [Function.comp_apply]
    congr 1
    ext1 y
    simp [L, BakerCampbellHausdorff.ad, BakerCampbellHausdorff.mulLeft, BakerCampbellHausdorff.mulRight]
    rw [smul_sub, neg_sub]
  rw [e]
  exact (analyticAt_expSubOneDiv (L a)).comp (L.analyticAt a)

/-- **`W ↦ φ(ad_W)` is holomorphic.** -/
theorem analyticAt_phiAd (W : Mat) : AnalyticAt ℂ phiAd W :=
  analyticAt_expSubOneDiv_negAd Complex.I W

section NearZero

variable {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) [CompactSpace G.carrier] [NeZero N]
include hG hGc

/-- **Near `0`, `det φ(ad_X) > 0` on `𝔤` and `σ(X) = σ₀ det φ(ad_X)`**: `det φ(ad_X) = 1/det ∂_ZΨ(X, 0)` and
`X ↦ ∂_ZΨ(X, 0)` is continuous with value `I` at `0`. -/
theorem haarDensity_near_zero :
    ∃ r > 0, ∀ X : ↥(lieSub hG), ‖(X : Mat)‖ < r →
      ∃ hS : ∀ Z ∈ G.lie, phiAd (X : Mat) Z ∈ G.lie,
        0 < LinearMap.det (restrictLie hG (phiAd (X : Mat)) hS) ∧
        haarDensity hG hGc X = haarDensity hG hGc 0 * LinearMap.det (restrictLie hG (phiAd (X : Mat)) hS) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  -- continuity of `X ↦ det ∂_ZΨ(X, 0)` at `0`
  have hdom : ∀ X : ↥(lieSub hG), ‖(X : Mat)‖ < Real.log 2 →
      (((X : Mat), ((0 : ↥(lieSub hG)) : Mat)) : Mat × Mat) ∈ psiDom (N := N) := fun X hX =>
    subset_psiDom (by show ‖(X : Mat)‖ + ‖((0 : ↥(lieSub hG)) : Mat)‖ < Real.log 2
                      rw [ZeroMemClass.coe_zero, norm_zero, add_zero]; exact hX)
  have hembP : Continuous fun p : ↥(lieSub hG) × ↥(lieSub hG) => (((p.1 : Mat), (p.2 : Mat)) : Mat × Mat) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hca : ContinuousAt (fun p : ↥(lieSub hG) × ↥(lieSub hG) => dPsi2 hG p.1 p.2) (0, 0) :=
    (continuousOn_dPsi2_dom hG).continuousAt ((isOpen_psiDom.preimage hembP).mem_nhds
      (hdom 0 (by rw [ZeroMemClass.coe_zero, norm_zero]; exact hl2)))
  have hemb : Continuous fun X : ↥(lieSub hG) => ((X, (0 : ↥(lieSub hG))) : ↥(lieSub hG) × ↥(lieSub hG)) :=
    continuous_id.prodMk continuous_const
  have hdc : ContinuousAt (fun X : ↥(lieSub hG) => (dPsi2 hG X 0).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (ContinuousAt.comp (g := fun p : ↥(lieSub hG) × ↥(lieSub hG) => dPsi2 hG p.1 p.2)
        (f := fun X : ↥(lieSub hG) => ((X, (0 : ↥(lieSub hG))) : ↥(lieSub hG) × ↥(lieSub hG))) (x := 0) hca
        hemb.continuousAt)
  have hd0 : (dPsi2 hG 0 0).det = 1 := by
    rw [show dPsi2 hG 0 0 = ContinuousLinearMap.id ℝ ↥(lieSub hG) from (expChart hG hGc).D_zero]
    show LinearMap.det (LinearMap.id : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) = 1
    exact LinearMap.det_id
  obtain ⟨ε, hε, hεd⟩ := Metric.continuousAt_iff.1 hdc (1 / 2) (by norm_num)
  refine ⟨min ε (Real.log 2), lt_min hε hl2, fun X hX => ?_⟩
  have hXl : ‖(X : Mat)‖ < Real.log 2 := lt_of_lt_of_le hX (min_le_right _ _)
  have hXε : dist X 0 < ε := by
    rw [dist_zero_right]; exact lt_of_lt_of_le hX (min_le_left _ _)
  have hDpos : 0 < (dPsi2 hG X 0).det := by
    have := hεd hXε
    rw [hd0, Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  obtain ⟨hS, hσ⟩ := haarDensity_formula hG hGc hXl
  refine ⟨hS, ?_, ?_⟩
  · -- `det φ(ad_X) det ∂_ZΨ(X, 0) = 1`
    have hcomp : restrictLie hG (phiAd (X : Mat)) hS ∘ₗ (dPsi2 hG X 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) = 1 := by
      refine LinearMap.ext fun Y => Subtype.ext ?_
      rw [LinearMap.comp_apply, restrictLie_apply, Module.End.one_apply]
      show phiAd (X : Mat) ((dPsi2 hG X 0 Y : ↥(lieSub hG)) : Mat) = (Y : Mat)
      rw [dPsi2_zero_val hG hGc hXl Y, phiAd_dPsi hXl]
    have hdet : LinearMap.det (restrictLie hG (phiAd (X : Mat)) hS) * (dPsi2 hG X 0).det = 1 := by
      rw [show (dPsi2 hG X 0).det = LinearMap.det (dPsi2 hG X 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) from rfl,
        ← LinearMap.det_comp, hcomp, map_one]
    by_contra hle
    push_neg at hle
    nlinarith
  · rw [hσ, abs_of_pos]
    have hcomp : restrictLie hG (phiAd (X : Mat)) hS ∘ₗ (dPsi2 hG X 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) = 1 := by
      refine LinearMap.ext fun Y => Subtype.ext ?_
      rw [LinearMap.comp_apply, restrictLie_apply, Module.End.one_apply]
      show phiAd (X : Mat) ((dPsi2 hG X 0 Y : ↥(lieSub hG)) : Mat) = (Y : Mat)
      rw [dPsi2_zero_val hG hGc hXl Y, phiAd_dPsi hXl]
    have hdet : LinearMap.det (restrictLie hG (phiAd (X : Mat)) hS) * (dPsi2 hG X 0).det = 1 := by
      rw [show (dPsi2 hG X 0).det = LinearMap.det (dPsi2 hG X 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) from rfl,
        ← LinearMap.det_comp, hcomp, map_one]
    by_contra hle
    push_neg at hle
    nlinarith

end NearZero

section Complexification

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- A real basis of `𝔤`. -/
def bR : Module.Basis (Fin (Module.finrank ℝ ↥(lieSub hG))) ℝ ↥(lieSub hG) := Module.finBasis ℝ ↥(lieSub hG)

/-- Its vectors as matrices. -/
def vR (i : Fin (Module.finrank ℝ ↥(lieSub hG))) : Mat := ((bR hG i : ↥(lieSub hG)) : Mat)

lemma vR_mem (i : Fin (Module.finrank ℝ ↥(lieSub hG))) : vR hG i ∈ G.lie := (bR hG i).2

/-- `𝔤 ∩ i𝔤 = 0`: `A + iB = 0` with `A, B ∈ 𝔤` forces `A = B = 0` (Hermitian and anti-Hermitian parts). -/
lemma lie_add_I_eq_zero {A B : Mat} (hA : A ∈ G.lie) (hB : B ∈ G.lie) (h : A + Complex.I • B = 0) :
    A = 0 ∧ B = 0 := by
  have hAh : Aᴴ = A := hA.1
  have hBh : Bᴴ = B := hB.1
  have h' : A - Complex.I • B = 0 := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAh, hBh, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_zero, neg_smul, ← sub_eq_add_neg] at this
  have hA0 : A = 0 := by
    have h2 : (2 : ℂ) • A = 0 := by rw [two_smul]; calc A + A = (A + Complex.I • B) + (A - Complex.I • B) := by abel
      _ = 0 := by rw [h, h', add_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨hA0, ?_⟩
  rw [hA0, zero_add] at h
  exact (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero

/-- A real basis of `𝔤` is complex linearly independent. -/
lemma linearIndependent_vR : LinearIndependent ℂ (vR hG) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set a : Fin _ → ℝ := fun j => (g j).re
  set b : Fin _ → ℝ := fun j => (g j).im
  have hsplit : ∑ j, g j • vR hG j = (∑ j, ((a j : ℝ) : ℂ) • vR hG j) + Complex.I • ∑ j, ((b j : ℝ) : ℂ) • vR hG j := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    simp only [a, b]
    rw [mul_comm]; exact (Complex.re_add_im (g j)).symm
  have hAm : ∑ j, ((a j : ℝ) : ℂ) • vR hG j ∈ G.lie :=
    (lieSub hG).sum_mem fun j _ => G.smul_mem_lie (vR_mem hG j) _
  have hBm : ∑ j, ((b j : ℝ) : ℂ) • vR hG j ∈ G.lie :=
    (lieSub hG).sum_mem fun j _ => G.smul_mem_lie (vR_mem hG j) _
  obtain ⟨hA0, hB0⟩ := lie_add_I_eq_zero hAm hBm (hsplit ▸ hg)
  -- real independence of the basis
  have hreal : ∀ c : Fin _ → ℝ, ∑ j, ((c j : ℝ) : ℂ) • vR hG j = 0 → ∀ j, c j = 0 := fun c hc => by
    have : ∑ j, c j • bR hG j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [Submodule.coe_smul, ← Complex.coe_smul]; exact hc
    exact (Fintype.linearIndependent_iff.1 (bR hG).linearIndependent) c this
  have ha := hreal a hA0 i
  have hb := hreal b hB0 i
  exact Complex.ext ha hb

/-- The complex span of `𝔤` in the matrices, `𝔤^c = 𝔤 + i𝔤`. -/
abbrev spanC : Submodule ℂ Mat := Submodule.span ℂ (Set.range (vR hG))

/-- A complex linear left inverse of the inclusion `𝔤^c → Mat`. -/
def projC : Mat →ₗ[ℂ] ↥(spanC hG) :=
  Classical.choose ((spanC hG).subtype.exists_leftInverse_of_injective (spanC hG).ker_subtype)

lemma projC_coe (x : ↥(spanC hG)) : projC hG (x : Mat) = x :=
  LinearMap.congr_fun
    (Classical.choose_spec ((spanC hG).subtype.exists_leftInverse_of_injective (spanC hG).ker_subtype)) x

/-- The complex coordinates along the basis `vR` of `𝔤^c`, extended linearly to the matrices. -/
def coordC (i : Fin (Module.finrank ℝ ↥(lieSub hG))) : Mat →ₗ[ℂ] ℂ :=
  Finsupp.lapply i ∘ₗ (linearIndependent_vR hG).repr ∘ₗ projC hG

lemma coordC_vR (i k : Fin (Module.finrank ℝ ↥(lieSub hG))) : coordC hG i (vR hG k) = if k = i then 1 else 0 := by
  show (linearIndependent_vR hG).repr (projC hG (vR hG k)) i = _
  have h : projC hG (vR hG k) = ⟨vR hG k, Submodule.subset_span (Set.mem_range_self k)⟩ :=
    projC_coe hG ⟨vR hG k, Submodule.subset_span (Set.mem_range_self k)⟩
  rw [h, (linearIndependent_vR hG).repr_eq_single k _ rfl, Finsupp.single_apply]

/-- On `𝔤`, the complex coordinates are the real coordinates in the basis `bR`. -/
lemma coordC_lie (i : Fin (Module.finrank ℝ ↥(lieSub hG))) (Y : ↥(lieSub hG)) :
    coordC hG i (Y : Mat) = (((bR hG).repr Y i : ℝ) : ℂ) := by
  have hY : (Y : Mat) = ∑ k, (((bR hG).repr Y k : ℝ) : ℂ) • vR hG k := by
    conv_lhs => rw [← (bR hG).sum_repr Y]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, ← Complex.coe_smul]; rfl
  rw [hY, map_sum]
  simp only [map_smul, coordC_vR, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end Complexification

section Holomorphic

/-- A linear functional on a finite-dimensional complex normed space is holomorphic. -/
lemma analyticAt_linearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E →ₗ[ℂ] ℂ) (a : E) : AnalyticAt ℂ f a :=
  (LinearMap.toContinuousLinearMap f).analyticAt a

/-- Evaluation of a holomorphic family of operators at a fixed vector is holomorphic. -/
lemma analyticAt_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {T : E → (F →L[ℂ] F)} {a : E} (hT : AnalyticAt ℂ T a) (v : F) :
    AnalyticAt ℂ (fun x => T x v) a :=
  ((ContinuousLinearMap.apply ℂ F v).analyticAt (T a)).comp hT

/-- The determinant of a matrix of holomorphic functions is holomorphic. -/
lemma analyticAt_det_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type*} [Fintype n]
    [DecidableEq n] (M : E → Matrix n n ℂ) {a : E} (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a) :
    AnalyticAt ℂ (fun x => (M x).det) a := by
  have e : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i := funext fun x => by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [e]
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- `det φ(ad_Z)` for `Z ∈ Mat`: the determinant of the matrix of `φ(ad_Z)` on the vectors `vR`, read in the
complex coordinates `coordC`. -/
def detC (Z : Mat) : ℂ := (Matrix.of fun i j => coordC hG i (phiAd Z (vR hG j))).det

/-- **`detC` is holomorphic on the matrices**, a fortiori on `𝔤^c`. -/
theorem analyticAt_detC (Z : Mat) : AnalyticAt ℂ (detC hG) Z :=
  analyticAt_det_of (fun Z => Matrix.of fun i j => coordC hG i (phiAd Z (vR hG j))) fun i j =>
    (analyticAt_linearMap (coordC hG i) _).comp (analyticAt_apply_const (analyticAt_phiAd Z) (vR hG j))

/-- **On `𝔤`, `detC` is the real determinant of `φ(ad_X)`.** -/
theorem detC_lie (X : ↥(lieSub hG)) (hS : ∀ Z ∈ G.lie, phiAd (X : Mat) Z ∈ G.lie) :
    detC hG X = ((LinearMap.det (restrictLie hG (phiAd (X : Mat)) hS) : ℝ) : ℂ) := by
  rw [← LinearMap.det_toMatrix (bR hG)]
  have h := Complex.ofRealHom.map_det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG (phiAd (X : Mat)) hS))
  rw [show ((Matrix.det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG (phiAd (X : Mat)) hS)) : ℝ) : ℂ) =
    Complex.ofRealHom (Matrix.det (LinearMap.toMatrix (bR hG) (bR hG) (restrictLie hG (phiAd (X : Mat)) hS)))
    from rfl, h]
  unfold detC
  congr 1
  ext i j
  rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  show _ = (((bR hG).repr ((restrictLie hG (phiAd (X : Mat)) hS) ((bR hG) j)) i : ℝ) : ℂ)
  rw [← coordC_lie hG i, restrictLie_apply]
  rfl

end Holomorphic

section HoloForm

variable {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) [CompactSpace G.carrier] [NeZero N]
include hG hGc

/-- **`lem:haar-density`, the last clause**: near `0`, `σ = σ₀ detC` on `𝔤`, where `detC` is holomorphic on the
matrices and on `𝔤` equals the real, positive determinant of `φ(ad_X)`. -/
theorem haarDensity_holomorphic :
    (∀ Z : Mat, AnalyticAt ℂ (detC hG) Z) ∧
    ∃ r > 0, ∀ X : ↥(lieSub hG), ‖(X : Mat)‖ < r →
      ∃ d : ℝ, 0 < d ∧ detC hG X = d ∧ haarDensity hG hGc X = haarDensity hG hGc 0 * d := by
  refine ⟨analyticAt_detC hG, ?_⟩
  obtain ⟨r, hr, hX⟩ := haarDensity_near_zero hG hGc
  refine ⟨r, hr, fun X hXr => ?_⟩
  obtain ⟨hS, hpos, hσ⟩ := hX X hXr
  exact ⟨_, hpos, detC_lie hG X hS, hσ⟩

end HoloForm

end RetainedUnit
end CoreLean

end
