module

public import CoreLean.RAF15
public import CoreLean.RetainedLandauOperatorsMinimiser

@[expose] public section

/-! # `prop:action-fluctuation`, RAF16a: `Q𝔊 = 0` and `⟨𝔊X, Q^*μ⟩ = 0`

The fluctuation covariance `𝔊` of a wide Dirichlet domain has vanishing averages: `Q𝔊 = 0` on the retained layer bonds
(the clause `covQ` of `RetainedCriticalSupportedOperatorAlgebra`), `𝔊` takes values in the range of the projection `P` (each
of its terms begins with `F₁ = cinv P T₁`), and `Q` maps that range into `𝔤^c`. A layer bond which is not retained has the
scale `0`, since the domain is wide, and the average of a form of the domain vanishes there. So `Q(𝔊X) = 0` and
`⟨𝔊X, Q^*μ⟩ = pairLB(μ, Q𝔊X) = 0`.
* `covariance_P`, `Q_covariance_zero`, `covariance_pair_Qstar`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- `𝔊` takes values in the range of `P`. -/
theorem covariance_P (hG : G.LieInput) (U : Cfg) (J X : Forms) :
    piF1 hG (S.ef ⁻¹' Ω) (retainedFluctuationCovariance hG Ω U J X) = retainedFluctuationCovariance hG Ω U J X := by
  have hF (Y : Forms) : piF1 hG (S.ef ⁻¹' Ω) (dirichletG1 hG Ω U J Y) = dirichletG1 hG Ω U J Y :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' Ω)) Y
  unfold retainedFluctuationCovariance
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [hF, hF]
  congr 1
  exact hF _

/-- **`Q(𝔊X) = 0`.** -/
theorem Q_covariance_zero (hG : G.LieInput) {U : Cfg}
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) (X : Forms) :
    Qseq S (fun _ => True) logM U (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X) = 0 := by
  classical
  funext c
  have hP : piF1 hG (S.ef ⁻¹' Ω) (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X) =
      retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X := covariance_P hG U (current (aC S) hG U) X
  by_cases hc : c ∈ retainedLayerBonds S Ω
  swap
  · exact retained_landau_Qseq_zero_off_layer hG Ω hRM hWide U _ hP c hc
  have h := congrFun (LinearMap.congr_fun hCQ X) c
  simp only [retainedFluctuationQ, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    retainedLayerExtendL, LinearMap.pi_apply, dif_pos hc, retainedLayerRestrictL, LinearMap.proj_apply] at h
  rw [hP] at h
  change piProj hG (Qseq S (fun _ => True) logM U (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X) c) = 0 at h
  rw [RelativeAverage.piProj_self hG (hQc _ hP ⟨c, hc⟩)] at h
  exact h

/-- **`⟨𝔊X, Q^*μ⟩ = 0`.** -/
theorem covariance_pair_Qstar (hG : G.LieInput) {U : Cfg}
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) (X : Forms) (μ : LBond S → Mat) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X)
      (QseqStar S (fun _ => True) logM U μ) = 0 := by
  rw [pairForm1_symm]
  change pairForm1 ((a0 S : ℝ) : ℂ) (QseqStar S (fun _ => True) logM U μ) _ = 0
  rw [QseqStar_spec, Q_covariance_zero hG hWide hRM hCQ hQc X, map_zero]

end

end CoreLean.WalkLocal
