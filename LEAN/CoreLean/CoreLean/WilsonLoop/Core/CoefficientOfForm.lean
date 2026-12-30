module

public import CoreLean.PolarisationKernel
public import CoreLean.WilsonLoop.Core.PolarisationDictionary

/-!
# The coefficient of a function of the real fields from the form of its complex extension

Core (`BALABAN_CORE.tex`), `def:polarisation`: let a function `F` of the unit fields of `T^{(j)}` with complex values be, near `0`, a holomorphic function `Φ` of the data of the chart, read at the real data, and let the second derivative of `Φ` at `0` have the coefficients `P` with respect to the trace. Then the kernel of `F` is `N P`, since the inner product of `𝔤` is that of the normalised trace,
and the coefficient `β(F)` is `N` times the second moment of the kernel of `P`. The lemma is used for a family of terms and for the action.

* `polarisation_eq_iteratedFDeriv_comp`: the second derivative at the real data.
* `polarisationCoeff_eq_mul`: the coefficients.
* `polarisationBeta_eq_mul`: the coefficient `β`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField Polarisation _root_.CoreLean.GaugeGroup

/-- **The polarisation of a holomorphic function read along a real linear map**, for a function with complex values. -/
theorem polarisation_eq_iteratedFDeriv_comp {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {F : V → ℂ} {Φ : E → ℂ} (ι : V →L[ℝ] E) (hΦ : ContDiffAt ℂ 2 Φ 0) (hF : ∀ᶠ B in 𝓝 0, F B = Φ (ι B)) (B₁ B₂ : V) :
    polarisation F B₁ B₂ = iteratedFDeriv ℂ 2 Φ 0 ![ι B₁, ι B₂] := by
  obtain ⟨u', hu'0, hΦu'⟩ := hΦ.contDiffOn le_rfl (by simp)
  obtain ⟨u, huu', hu, hu0⟩ := mem_nhds_iff.1 hu'0
  have hΦu : ContDiffOn ℝ 2 Φ u := (hΦu'.mono huu').restrict_scalars ℝ
  have hιu : IsOpen (ι ⁻¹' u) := hu.preimage ι.continuous
  have hι0 : ι 0 ∈ u := by simpa using hu0
  have hcomp : iteratedFDeriv ℝ 2 (fun B ↦ Φ (ι B)) 0 = (iteratedFDeriv ℝ 2 Φ 0).compContinuousLinearMap fun _ ↦ ι := by
    change iteratedFDeriv ℝ 2 (Φ ∘ ι) 0 = _
    rw [← iteratedFDerivWithin_of_isOpen 2 hιu (show (0 : V) ∈ ι ⁻¹' u from hι0), ι.iteratedFDerivWithin_comp_right hΦu hu.uniqueDiffOn hιu.uniqueDiffOn hι0 le_rfl, iteratedFDerivWithin_of_isOpen 2 hu hι0, map_zero]
  have hev : F =ᶠ[𝓝 0] fun B ↦ Φ (ι B) := hF
  rw [polarisation_eq_iteratedFDeriv, (hev.iteratedFDeriv ℝ 2).eq_of_nhds, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, ← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hΦ]
  rw [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars]
  congr 1
  ext i
  fin_cases i <;> rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ}

/-- **The coefficients of a function of the real fields** (Core `def:polarisation`(ii)): `N` times those of its complex extension with respect to the trace. -/
theorem polarisationCoeff_eq_mul [NeZero m] (hsimple : G.IsSimple) (hm : nn (hS S) S.mT S.k j = m) {F : (Fin 4 × Site m → LieSpace hG) → ℂ} {Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ} (hΦ : ContDiffAt ℂ 2 Φ 0) (hF : ∀ᶠ B in 𝓝 0, F B = Φ (zoneField S Q hj hm B)) {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂] = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) (b b' : Fin 4 × Site m) :
    polarisationCoeff F b b' = N * P (levelBondEquiv S Q hj hm b) (levelBondEquiv S Q hj hm b') := by
  classical
  have := GaugeGroup.IsSimple.nontrivial_lieSpace hsimple hG
  refine polarisationCoeff_eq_of_forall fun X Y ↦ ?_
  rw [polarisation_eq_iteratedFDeriv_comp (zoneField S Q hj hm) hΦ hF, hP, zoneField_single, zoneField_single, sum_sum_mul_trace_single, LieSpace.coe_toLieC, LieSpace.coe_toLieC, LieSpace.trace_val_mul_val, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- **The coefficient `β(F)` of a function of the real fields** (Core `def:polarisation`, `eq:coefficient`): `N` times the second moment of the kernel of its complex extension in the directions `0`, `1`. -/
theorem polarisationBeta_eq_mul [NeZero m] (hsimple : G.IsSimple) (hm : nn (hS S) S.mT S.k j = m) {F : (Fin 4 × Site m → LieSpace hG) → ℂ} {Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ} (hΦ : ContDiffAt ℂ 2 Φ 0) (hF : ∀ᶠ B in 𝓝 0, F B = Φ (zoneField S Q hj hm B)) {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂] = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) :
    polarisationBeta (d := 2) F = N * ∑ x, polK S Q hj P 0 1 x * ((nc x 0 : ℂ) * (nc x 1 : ℂ)) := by
  subst hm
  rw [polarisationBeta, polarisationMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [polarisationKernel, polarisationCoeff_eq_mul hsimple rfl hΦ hF hP, Complex.real_smul]
  change _ * (N * polK S Q hj P 0 1 x) = _
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
  change ((nc x 0 : ℂ) * (nc x 1 : ℂ)) * _ = _
  ring

end CoreLean.WilsonLoop

end
