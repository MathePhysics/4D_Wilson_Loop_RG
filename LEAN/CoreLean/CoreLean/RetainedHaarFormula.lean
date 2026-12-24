module

public import CoreLean.RetainedHaarChart

@[expose] public section

/-!
# `lem:haar-density`: the formula `σ = σ₀ |det φ(ad_X)|`

BALABAN_CORE.tex (`5897e58756b5`), `lem:haar-density`, `eq:haar-density`. Plan: `SECTION10_PLAN.md`, A4, (F6), (H8).

With `φ(ad_W) = Σ_k (-i ad_W)^k/(k+1)! = expSubOneDiv(-ad(iW))` (the library `BakerCampbellHausdorff`):

* `phiAd_dPsi`: `φ(ad_W) ∘ ∂_ZΨ(W, 0) = I` on the matrices, from `e^{iΨ(W, Z)} = e^{iW}e^{iZ}` and the derivative of
  `exp`, `D exp(Z) = e^Z expSubOneDiv(-ad Z)` (`BakerCampbellHausdorff.hasFDerivAt_exp`);
* both maps preserve `𝔤`; on `𝔤`, `det φ(ad_W) det ∂_ZΨ(W, 0) = 1`;
* `haarDensity_formula`: `σ(W) = σ₀ |det φ(ad_W)|` on the ball, from `σ(W)|det D(W, 0)| = σ₀`
  (`HaarChartDensity.ExpChart.density_mul_det`); `haarDensity_neg`: `σ` is even.
-/

open Matrix MeasureTheory Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `φ(ad_W) = Σ_k (-i ad_W)^k/(k+1)! = expSubOneDiv(-ad(iW))`. -/
def phiAd (W : Mat) : Mat →L[ℂ] Mat :=
  BakerCampbellHausdorff.expSubOneDiv ℂ (-BakerCampbellHausdorff.ad ℂ (Complex.I • W))

/-- `∂_ZΨ(W, 0)`, the complex derivative of `Z ↦ Ψ(W, Z)` at `0`. -/
def dPsiC (W : Mat) : Mat →L[ℂ] Mat := fderiv ℂ (psi W) 0

lemma hasFDerivAt_psiW {W : Mat} (hW : ‖W‖ < Real.log 2) : HasFDerivAt (psi W) (dPsiC W) 0 := by
  have hdom : ((W, (0 : Mat)) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
    show ‖W‖ + ‖(0 : Mat)‖ < Real.log 2; rw [norm_zero, add_zero]; exact hW
  have h1 := (analyticOnNhd_psi _ hdom).differentiableAt
  have h2 : DifferentiableAt ℂ (fun Z : Mat => ((W, Z) : Mat × Mat)) 0 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact (DifferentiableAt.comp (g := fun w : Mat × Mat => psi w.1 w.2) (f := fun Z : Mat => ((W, Z) : Mat × Mat))
    (0 : Mat) h1 h2).hasFDerivAt

/-- **`φ(ad_W) ∂_ZΨ(W, 0) = I`**. -/
theorem phiAd_dPsi {W : Mat} (hW : ‖W‖ < Real.log 2) (V : Mat) : phiAd W (dPsiC W V) = V := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set E := NormedSpace.exp (Complex.I • W)
  have hpsi0 : psi W 0 = W := psi_zero_right' hW
  -- along the line `h ↦ hV`: `e^{iΨ(W, hV)} = e^{iW}e^{ihV}` near `h = 0`
  have hev : (fun h : ℂ => NormedSpace.exp (Complex.I • psi W (h • V))) =ᶠ[𝓝 0]
      fun h => E * NormedSpace.exp (h • (Complex.I • V)) := by
    have hc : Continuous fun h : ℂ => ‖W‖ + ‖h • V‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show ‖W‖ + ‖(0 : ℂ) • V‖ < Real.log 2 by
      rw [zero_smul, norm_zero, add_zero]; exact hW))] with h hh
    rw [exp_I_psi hh, smul_comm]
  -- the derivative of the left side
  have hL : HasDerivAt (fun h : ℂ => NormedSpace.exp (Complex.I • psi W (h • V)))
      ((BakerCampbellHausdorff.mulLeft ℂ E * phiAd W) (Complex.I • dPsiC W V)) 0 := by
    have h1 := BakerCampbellHausdorff.hasFDerivAt_exp (𝕂 := ℂ) (Complex.I • psi W ((0 : ℂ) • V))
    have h2 : HasDerivAt (fun h : ℂ => Complex.I • psi W (h • V)) (Complex.I • dPsiC W V) 0 := by
      have h3 : HasDerivAt (fun h : ℂ => h • V) V 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const V
      have h4 : HasFDerivAt (psi W) (dPsiC W) ((0 : ℂ) • V) := by rw [zero_smul]; exact hasFDerivAt_psiW hW
      exact (h4.comp_hasDerivAt (0 : ℂ) h3).const_smul Complex.I
    have h5 := h1.comp_hasDerivAt (0 : ℂ) h2
    rw [zero_smul, hpsi0] at h5
    exact h5
  -- the derivative of the right side
  have hR : HasDerivAt (fun h : ℂ => E * NormedSpace.exp (h • (Complex.I • V))) (E * (Complex.I • V)) 0 := by
    have h5 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • V) (0 : ℂ)).const_mul E
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h5
    exact h5
  have hV0 := hL.unique (hR.congr_of_eventuallyEq hev)
  have hV : E * (Complex.I • phiAd W (dPsiC W V)) = E * (Complex.I • V) := by
    rw [← hV0, ContinuousLinearMap.mul_apply, BakerCampbellHausdorff.mulLeft_apply, map_smul]
  -- cancel `E` and `i`
  have hE : NormedSpace.exp (-(Complex.I • W)) * E = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Complex.I • W)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have h2 := congrArg (fun M => NormedSpace.exp (-(Complex.I • W)) * M) hV
  simp only [← mul_assoc, hE, one_mul] at h2
  have h3 := congrArg (fun M => (Complex.I)⁻¹ • M) h2
  simpa [smul_smul, Complex.I_ne_zero] using h3

section Real

variable {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
include hG hGc

/-- `∂_ZΨ(W, 0)` maps `𝔤` to itself (for `W ∈ 𝔤`): `Ψ(W, tV) ∈ 𝔤` for real small `t`. -/
lemma dPsiC_mem_lie {W : Mat} (hWg : W ∈ G.lie) (hW : ‖W‖ < Real.log 2) {V : Mat} (hV : V ∈ G.lie) :
    dPsiC W V ∈ G.lie := by
  have h3 : HasDerivAt (fun h : ℂ => h • V) V 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const V
  have h4 : HasFDerivAt (psi W) (dPsiC W) ((0 : ℂ) • V) := by rw [zero_smul]; exact hasFDerivAt_psiW hW
  refine hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie hGc) (h4.comp_hasDerivAt (0 : ℂ) h3) ?_
  have hc : Continuous fun t : ℝ => ‖W‖ + ‖((t : ℂ)) • V‖ := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show ‖W‖ + ‖(((0 : ℝ) : ℂ)) • V‖ < Real.log 2 by
    simp only [Complex.ofReal_zero, zero_smul, norm_zero, add_zero]; exact hW))] with t ht
  exact psi_mem_lie_ball hGc hWg (G.smul_mem_lie hV t) ht

/-- On `𝔤`, the derivative of the chart's group law at `(W, 0)` is `∂_ZΨ(W, 0)`. -/
lemma dPsi2_zero_val {W : ↥(lieSub hG)} (hW : ‖(W : Mat)‖ < Real.log 2) (V : ↥(lieSub hG)) :
    ((dPsi2 hG W 0 V : ↥(lieSub hG)) : Mat) = dPsiC (W : Mat) (V : Mat) := by
  have hdom : (((W : Mat), (0 : Mat)) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
    show ‖(W : Mat)‖ + ‖(0 : Mat)‖ < Real.log 2; rw [norm_zero, add_zero]; exact hW
  have hP : HasFDerivAt psiU (fderiv ℂ psiU ((W : Mat), (0 : Mat))) ((W : Mat), (0 : Mat)) :=
    (analyticOnNhd_psi _ hdom).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun Z : Mat => ((W : Mat), Z)) (ContinuousLinearMap.inr ℂ Mat Mat) (0 : Mat) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h1 : HasFDerivAt (psi (W : Mat)) ((fderiv ℂ psiU ((W : Mat), (0 : Mat))).comp
      (ContinuousLinearMap.inr ℂ Mat Mat)) 0 := hP.comp (0 : Mat) hin
  have he := h1.unique (hasFDerivAt_psiW hW)
  have hmem := dPsiC_mem_lie hG hGc W.2 hW V.2
  simp only [dPsi2, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Submodule.subtypeL_apply, ZeroMemClass.coe_zero]
  have he' : (fderiv ℂ psiU ((W : Mat), (0 : Mat))) ((ContinuousLinearMap.inr ℂ Mat Mat) (V : Mat)) =
      dPsiC (W : Mat) (V : Mat) := by rw [← he]; rfl
  rw [he']; exact projL_val hG hmem

/-- `φ(ad_W)` maps `𝔤` to itself: `∂_ZΨ(W, 0)` is injective on `𝔤` (left inverse `φ(ad_W)`), hence onto `𝔤`. -/
lemma phiAd_mem_lie {W : Mat} (hWg : W ∈ G.lie) (hW : ‖W‖ < Real.log 2) {V : Mat} (hV : V ∈ G.lie) :
    phiAd W V ∈ G.lie := by
  set T : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG) := restrictLie hG (dPsiC W) fun Z hZ => dPsiC_mem_lie hG hGc hWg hW hZ
  have hinj : Function.Injective T := fun a b hab => by
    have := congrArg (fun x : ↥(lieSub hG) => phiAd W (x : Mat)) hab
    simp only [T, restrictLie_apply, phiAd_dPsi hW] at this
    exact Subtype.ext this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨V, hV⟩
  have hw' : dPsiC W (w : Mat) = V := congrArg Subtype.val hw
  rw [← hw', phiAd_dPsi hW]; exact w.2

variable [CompactSpace G.carrier] [NeZero N]

/-- **`eq:haar-density`**: `σ(W) = σ₀ |det φ(ad_W)|` on the ball, the determinant being that of the real linear map
`φ(ad_W)` of `𝔤`. -/
theorem haarDensity_formula {W : ↥(lieSub hG)} (hW : ‖(W : Mat)‖ < Real.log 2) :
    ∃ hS : ∀ Z ∈ G.lie, phiAd (W : Mat) Z ∈ G.lie,
      haarDensity hG hGc W = haarDensity hG hGc 0 * |LinearMap.det (restrictLie hG (phiAd (W : Mat)) hS)| := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  have hS : ∀ Z ∈ G.lie, phiAd (W : Mat) Z ∈ G.lie := fun Z hZ => phiAd_mem_lie hG hGc W.2 hW hZ
  refine ⟨hS, ?_⟩
  set Sℝ := restrictLie hG (phiAd (W : Mat)) hS
  set Dℝ : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG) := (dPsi2 hG W 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG))
  have hcomp : Sℝ ∘ₗ Dℝ = 1 := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    rw [LinearMap.comp_apply, restrictLie_apply, Module.End.one_apply]
    show phiAd (W : Mat) ((dPsi2 hG W 0 X : ↥(lieSub hG)) : Mat) = (X : Mat)
    rw [dPsi2_zero_val hG hGc hW X, phiAd_dPsi hW]
  have hdet : LinearMap.det Sℝ * LinearMap.det Dℝ = 1 := by
    rw [← LinearMap.det_comp, hcomp, map_one]
  have hmul := (expChart hG hGc).density_mul_det (WilsonLoop.haar G) (volG hG) (W := W) hW
  have hD : ((expChart hG hGc).D W 0).det = LinearMap.det Dℝ := rfl
  rw [hD] at hmul
  have hDne : LinearMap.det Dℝ ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have habs : |LinearMap.det Sℝ| * |LinearMap.det Dℝ| = 1 := by rw [← abs_mul, hdet, abs_one]
  show (expChart hG hGc).density (WilsonLoop.haar G) (volG hG) W =
    (expChart hG hGc).density (WilsonLoop.haar G) (volG hG) 0 * |LinearMap.det Sℝ|
  rw [← hmul, mul_assoc, mul_comm |LinearMap.det Dℝ|, habs, mul_one]

/-- **`σ` is even.** -/
theorem haarDensity_neg {X : ↥(lieSub hG)} (hX : ‖(X : Mat)‖ < Real.log 2) :
    haarDensity hG hGc (-X) = haarDensity hG hGc X := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  exact (expChart hG hGc).density_neg (WilsonLoop.haar G) (volG hG) hX

end Real

section AdInv

/-- `ad(Ad_u A) = Ad_u ∘ ad A ∘ Ad_u⁻¹`. -/
lemma ad_Ad (u : GLN) (A : Mat) :
    BakerCampbellHausdorff.ad ℂ (Ad u A) =
      ((AdCLE u : Mat →L[ℂ] Mat) * BakerCampbellHausdorff.ad ℂ A) * ((AdCLE u).symm : Mat →L[ℂ] Mat) := by
  refine ContinuousLinearMap.ext fun V => ?_
  set a : Mat := (u : Mat)
  set b : Mat := ((u⁻¹ : GLN) : Mat)
  have hab : a * b = 1 := Units.mul_inv u
  have hba : b * a = 1 := Units.inv_mul u
  have hL : BakerCampbellHausdorff.ad ℂ (Ad u A) V = a * A * b * V - V * (a * A * b) := rfl
  have hR : (((AdCLE u : Mat →L[ℂ] Mat) * BakerCampbellHausdorff.ad ℂ A) * ((AdCLE u).symm : Mat →L[ℂ] Mat)) V =
      a * (A * (b * V * a) - (b * V * a) * A) * b := by
    show Ad u (BakerCampbellHausdorff.ad ℂ A (Ad u⁻¹ V)) = _
    simp only [Ad, inv_inv]; rfl
  rw [hL, hR, mul_sub, sub_mul]
  congr 1
  · simp only [mul_assoc, hab, mul_one]
  · simp only [← mul_assoc, hab, one_mul]

/-- The power series `expSubOneDiv` commutes with conjugation by an invertible element. -/
lemma expSubOneDiv_conj {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹] (P Q T : 𝔹)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    BakerCampbellHausdorff.expSubOneDiv ℂ (P * T * Q) = P * BakerCampbellHausdorff.expSubOneDiv ℂ T * Q := by
  have hpow : ∀ k : ℕ, (P * T * Q) ^ k = P * T ^ k * Q := fun k => by
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * T ^ k * Q * (P * T * Q) = P * T ^ k * (Q * P) * T * Q := by noncomm_ring
        _ = P * (T ^ k * T) * Q := by rw [hQP]; noncomm_ring
  have hs := (BakerCampbellHausdorff.hasSum_expSubOneDiv (𝕂 := ℂ) T)
  have h1 := (hs.mul_left P).mul_right Q
  have h2 : (fun k : ℕ => P * (((Nat.factorial (k + 1) : ℕ) : ℂ)⁻¹ • T ^ k) * Q) =
      fun k => (((Nat.factorial (k + 1) : ℕ) : ℂ)⁻¹ • (P * T * Q) ^ k) := funext fun k => by
    rw [hpow, mul_smul_comm, smul_mul_assoc]
  rw [h2] at h1
  exact (BakerCampbellHausdorff.hasSum_expSubOneDiv (𝕂 := ℂ) (P * T * Q)).unique h1

/-- `φ(ad_{Ad_u X}) = Ad_u ∘ φ(ad_X) ∘ Ad_u⁻¹`. -/
lemma phiAd_Ad (u : GLN) (X : Mat) :
    phiAd (Ad u X) = ((AdCLE u : Mat →L[ℂ] Mat) * phiAd X) * ((AdCLE u).symm : Mat →L[ℂ] Mat) := by
  have hPQ : (AdCLE u : Mat →L[ℂ] Mat) * ((AdCLE u).symm : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE u).apply_symm_apply V
  have hQP : ((AdCLE u).symm : Mat →L[ℂ] Mat) * (AdCLE u : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE u).symm_apply_apply V
  have hAd : Complex.I • Ad u X = Ad u (Complex.I • X) := by simp only [Ad, mul_smul_comm, smul_mul_assoc]
  have hneg : -BakerCampbellHausdorff.ad ℂ (Complex.I • Ad u X) =
      (AdCLE u : Mat →L[ℂ] Mat) * (-BakerCampbellHausdorff.ad ℂ (Complex.I • X)) *
        ((AdCLE u).symm : Mat →L[ℂ] Mat) := by
    rw [hAd, ad_Ad]
    refine ContinuousLinearMap.ext fun V => ?_
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, map_neg]
  unfold phiAd
  rw [hneg, expSubOneDiv_conj _ _ _ hPQ hQP]

variable {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
include hG hGc

omit hG hGc in
/-- `‖Ad_u X‖ ≤ ‖X‖` for `u ∈ G`. -/
lemma norm_Ad_G_le [NeZero N] {u : GLN} (hu : u ∈ G.carrier) (X : Mat) : ‖Ad u X‖ ≤ ‖X‖ := by
  have h1 : ‖(u : Mat)‖ = 1 := CStarRing.norm_of_mem_unitary (G.unitary u hu)
  have h2 : ‖((u⁻¹ : GLN) : Mat)‖ = 1 := CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hu))
  have := GroupMean.norm_Ad_le u X
  rw [h1, h2, one_mul, mul_one] at this
  exact this

variable [CompactSpace G.carrier] [NeZero N]

/-- On `𝔤`, `|det φ(ad_{Ad_u X})| = |det φ(ad_X)|`: the two maps are conjugate by `Ad_u`. -/
lemma det_phiAd_Ad {u : GLN} (hu : u ∈ G.carrier) {X : Mat} (hS1 : ∀ Z ∈ G.lie, phiAd (Ad u X) Z ∈ G.lie)
    (hS2 : ∀ Z ∈ G.lie, phiAd X Z ∈ G.lie) :
    LinearMap.det (restrictLie hG (phiAd (Ad u X)) hS1) = LinearMap.det (restrictLie hG (phiAd X) hS2) := by
  have h1 : ∀ Z ∈ G.lie, (AdCLE u : Mat →L[ℂ] Mat) Z ∈ G.lie := fun Z hZ => G.Ad_mem_lie hu hZ
  have h2 : ∀ Z ∈ G.lie, ((AdCLE u).symm : Mat →L[ℂ] Mat) Z ∈ G.lie := fun Z hZ =>
    G.Ad_mem_lie (G.carrier.inv_mem hu) hZ
  set e : ↥(lieSub hG) ≃ₗ[ℝ] ↥(lieSub hG) := LinearEquiv.ofLinear (restrictLie hG _ h1) (restrictLie hG _ h2)
    (LinearMap.ext fun Y => Subtype.ext ((AdCLE u).apply_symm_apply (Y : Mat)))
    (LinearMap.ext fun Y => Subtype.ext ((AdCLE u).symm_apply_apply (Y : Mat)))
  have hconj : restrictLie hG (phiAd (Ad u X)) hS1 =
      (e : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) ∘ₗ restrictLie hG (phiAd X) hS2 ∘ₗ
        (e.symm : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    rw [restrictLie_apply, phiAd_Ad]
    rfl
  rw [hconj, LinearMap.det_conj]

/-- **`σ` is invariant under `X ↦ Ad_u X`**, `u ∈ G`. -/
theorem haarDensity_Ad {u : GLN} (hu : u ∈ G.carrier) {X : ↥(lieSub hG)} (hX : ‖(X : Mat)‖ < Real.log 2) :
    haarDensity hG hGc ⟨Ad u X, G.Ad_mem_lie hu X.2⟩ = haarDensity hG hGc X := by
  have hX' : ‖Ad u (X : Mat)‖ < Real.log 2 := lt_of_le_of_lt (norm_Ad_G_le hu _) hX
  obtain ⟨hS1, h1⟩ := haarDensity_formula hG hGc (W := ⟨Ad u X, G.Ad_mem_lie hu X.2⟩) hX'
  obtain ⟨hS2, h2⟩ := haarDensity_formula hG hGc hX
  rw [h1, h2]
  rw [det_phiAd_Ad hG hGc hu hS1 hS2]

end AdInv

end RetainedUnit
end CoreLean

end
