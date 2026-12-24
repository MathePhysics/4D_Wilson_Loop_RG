module

public import CoreLean.P3B10
public import CoreLean.LayerPairStatement

@[expose] public section

/-! # `lem:layer-pair`(i), P3B11: the deviation `B` of the moved configuration

In the notation of `SupportChart` (the sequence `Q` reblocked to `T`, the support `Y_f`): for `𝐔 = e^{ia₀A'}U` the
matrix `M^i(𝐔)(c)V₀(c)^{-1}` is `e^{iA(c)}` with `‖A(c)‖ ≤ K Lα₁` (`supported_deviation`); for `K Lα₁ < log 2` it has no
eigenvalue in `(-∞, 0]`, and `B(c) = (1/i) Log e^{iA(c)} = A(c)` (`principalLog_eq_LogM`, `LogM_exp`). So `B` is
defined and `‖B‖_∞ ≤ K Lα₁`.
* `supportDeviation_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- **The deviation is defined and small** (see the module documentation). -/
theorem supportDeviation_bound (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (hG : G.LieInput) (Q : SeqDom) (P : DerivedConstants hG Q.L)
      (hm : P.m₁ ≤ Q.mM) (Y : Set (Torus[Q])), hS Q = h →
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ (U : SupportedConfig T Yf N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T Yf → Mat) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (T.L : ℝ) * α₁ ≤ c → K * ((T.L : ℝ) * α₁) < Real.log 2 →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ Yf) μ ν x →
        hs ((plaq (supportedConfigValue T Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T Yf), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ Yf) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      SupportDeviationDefined hG Q P hm Y U (supportMove U A') ∧
        ‖supportDeviation hG Q P hm Y U (supportMove U A')‖ ≤ K * ((T.L : ℝ) * α₁) := by
  classical
  obtain ⟨c, K, hc, hK, hD⟩ := supported_deviation G hGc h hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro hG Q P hm Y hQh T Yf hcol hRM U hUG A' α₀ α₁ hα₀ hα₁ hαc hα₁c hlog hPl hA
  have hkey : ∀ cb ∈ retainedLayerBonds T (SeqDom.ef T '' Yf), ∃ A : Mat,
      supportDeviationMatrix hG Q P hm Y U (supportMove U A') cb = NormedSpace.exp (Complex.I • A) ∧
      ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
    intro cb hcb
    obtain ⟨A, hAeq, hAn⟩ := hD T hQh Yf hcol hRM U hUG A' α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA cb hcb
    refine ⟨A, ?_, hAn⟩
    unfold supportDeviationMatrix supportData
    rw [hAeq, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, expU_val]
  have hsmall (A : Mat) (hA : ‖A‖ ≤ K * ((T.L : ℝ) * α₁)) : ‖Complex.I • A‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hA.trans_lt hlog
  refine ⟨fun cb hcb => ?_, ?_⟩
  · obtain ⟨A, hAeq, hAn⟩ := hkey cb hcb
    rw [hAeq]
    exact principalLog_domain_of_norm_lt_one (norm_exp_sub_one_lt_one (hsmall A hAn))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    unfold supportDeviation
    split_ifs with hcb
    · obtain ⟨A, hAeq, hAn⟩ := hkey cb hcb
      rw [hAeq, principalLog_eq_LogM (norm_exp_sub_one_lt_one (hsmall A hAn)),
        LogM_exp (hsmall A hAn), smul_smul]
      have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [hII, one_smul]
      exact hAn
    · rw [norm_zero]
      positivity

end CoreLean.RetainedSmallField

end
