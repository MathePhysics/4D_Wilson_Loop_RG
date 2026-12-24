module

public import CoreLean.RAF15

@[expose] public section

/-! # `prop:action-fluctuation`, RAF16a: `Q𝔊 = 0` and `⟨𝔊X, Q^*μ⟩ = 0`

The fluctuation covariance `𝔊` has vanishing averages: `Q𝔊 = 0` on the retained layer bonds (the algebraic clauses of
the fluctuation claims, as in `retained_critical_configurations_of_pair`), `𝔊` takes values in the range of the
projection `P` (each of its terms begins with `F₁ = cinv P T₁`), and `Q` maps that range into `𝔤^c`; on the torus the
retained layer bonds are all layer bonds, so `Q(𝔊X) = 0` and `⟨𝔊X, Q^*μ⟩ = pairLB(μ, Q𝔊X) = 0`.
* `covariance_Q_zero`, `covariance_P`, `Q_covariance_zero`, `covariance_pair_Qstar`. -/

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
local notation "Ω" => (Set.univ : Set Torus)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **`Q𝔊 = 0`** on the retained layer bonds. -/
theorem covariance_Q_zero (hG : G.LieInput) {U : Cfg} {B₁ δ₁ : ℝ}
    (hFl : RetainedFluctuationClaims hG Ω U 0 (current (aC S) hG U) B₁ δ₁) :
    retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0 := by
  have hMove := retained_critical_moved_zero U
  have hFlAlg := hFl.2.1
  dsimp only at hFlAlg
  rw [hMove] at hFlAlg
  have hAlg := hFlAlg rfl
  rw [hAlg.2.2.2.2.2.2.2.1, ← LinearMap.comp_assoc, hAlg.2.2.2.1, LinearMap.zero_comp]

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
theorem Q_covariance_zero (hG : G.LieInput) {U : Cfg} {B₁ δ₁ : ℝ}
    (hFl : RetainedFluctuationClaims hG Ω U 0 (current (aC S) hG U) B₁ δ₁)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) (X : Forms) :
    Qseq S (fun _ => True) logM U (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X) = 0 := by
  classical
  funext c
  have hc : c ∈ retainedLayerBonds S Ω := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have h := congrFun (LinearMap.congr_fun (covariance_Q_zero hG hFl) X) c
  have hP := covariance_P hG U (current (aC S) hG U) X
  simp only [retainedFluctuationQ, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    retainedLayerExtendL, LinearMap.pi_apply, dif_pos hc, retainedLayerRestrictL, LinearMap.proj_apply] at h
  rw [hP] at h
  change piProj hG (Qseq S (fun _ => True) logM U (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X) c) = 0 at h
  rw [RelativeAverage.piProj_self hG (hQc _ hP ⟨c, hc⟩)] at h
  exact h

/-- **`⟨𝔊X, Q^*μ⟩ = 0`.** -/
theorem covariance_pair_Qstar (hG : G.LieInput) {U : Cfg} {B₁ δ₁ : ℝ}
    (hFl : RetainedFluctuationClaims hG Ω U 0 (current (aC S) hG U) B₁ δ₁)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) (X : Forms) (μ : LBond S → Mat) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X)
      (QseqStar S (fun _ => True) logM U μ) = 0 := by
  rw [pairForm1_symm]
  change pairForm1 ((a0 S : ℝ) : ℂ) (QseqStar S (fun _ => True) logM U μ) _ = 0
  rw [QseqStar_spec, Q_covariance_zero hG hFl hQc X, map_zero]

end

end CoreLean.WalkLocal
