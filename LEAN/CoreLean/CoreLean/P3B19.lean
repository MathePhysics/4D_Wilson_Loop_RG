module

public import CoreLean.P3B18
public import CoreLean.P3B11

@[expose] public section

/-! # `lem:layer-pair`(i), P3B19: the deviation `B` with values in `𝔤^c`

`supportDeviation_bound` with `B(c) ∈ 𝔤^c` at every layer bond, for `A'` with values in `𝔤^c` and `α₁ > 0`
(`supported_deviation_lieC`; `B(c) = A(c)` on the layer bonds of the support and `0` elsewhere).
* `supportDeviation_bound_lieC`. -/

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

/-- **The deviation is defined, small, and in `𝔤^c`** (see the module documentation). -/
theorem supportDeviation_bound_lieC (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (Q : SeqDom) (P : DerivedConstants hG Q.L)
      (hm : P.m₁ ≤ Q.mM) (Y : Set (Torus[Q])), hS Q = h →
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM → 2 ≤ T.mT →
      ∀ (U : SupportedConfig T Yf N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T Yf → Mat), (∀ b, A' b ∈ G.lieC) → ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ →
      (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c → K * ((T.L : ℝ) * α₁) < Real.log 2 →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ Yf) μ ν x →
        hs ((plaq (supportedConfigValue T Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T Yf), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ Yf) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      SupportDeviationDefined hG Q P hm Y U (supportMove U A') ∧
        ‖supportDeviation hG Q P hm Y U (supportMove U A')‖ ≤ K * ((T.L : ℝ) * α₁) ∧
        ∀ c, supportDeviation hG Q P hm Y U (supportMove U A') c ∈ G.lieC := by
  classical
  obtain ⟨c, K, hc, hK, hD⟩ := supported_deviation_lieC G hG hGc h hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro Q P hm Y hQh T Yf hcol hRM hmT U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hlog hPl hA
  have hkey : ∀ cb ∈ retainedLayerBonds T (SeqDom.ef T '' Yf), ∃ A ∈ G.lieC,
      supportDeviationMatrix hG Q P hm Y U (supportMove U A') cb = NormedSpace.exp (Complex.I • A) ∧
      ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
    intro cb hcb
    obtain ⟨A, hAlie, hAeq, hAn⟩ :=
      hD T hQh Yf hcol hRM hmT U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA cb hcb
    refine ⟨A, hAlie, ?_, hAn⟩
    unfold supportDeviationMatrix supportData
    rw [hAeq, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, expU_val]
  have hsmall (A : Mat) (hA : ‖A‖ ≤ K * ((T.L : ℝ) * α₁)) : ‖Complex.I • A‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hA.trans_lt hlog
  have hval (cb : LBond T) (hcb : cb ∈ retainedLayerBonds T (SeqDom.ef T '' Yf)) :
      ∃ A ∈ G.lieC, supportDeviation hG Q P hm Y U (supportMove U A') cb = A ∧
        ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
    obtain ⟨A, hAlie, hAeq, hAn⟩ := hkey cb hcb
    refine ⟨A, hAlie, ?_, hAn⟩
    unfold supportDeviation
    rw [if_pos hcb, hAeq, principalLog_eq_LogM (norm_exp_sub_one_lt_one (hsmall A hAn)),
      LogM_exp (hsmall A hAn), smul_smul]
    have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hII, one_smul]
  refine ⟨fun cb hcb => ?_, ?_, fun cb => ?_⟩
  · obtain ⟨A, -, hAeq, hAn⟩ := hkey cb hcb
    rw [hAeq]
    exact principalLog_domain_of_norm_lt_one (norm_exp_sub_one_lt_one (hsmall A hAn))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    by_cases hcb : cb ∈ retainedLayerBonds T (SeqDom.ef T '' Yf)
    · obtain ⟨A, -, hB, hAn⟩ := hval cb hcb
      rw [hB]; exact hAn
    · unfold supportDeviation
      rw [if_neg hcb, norm_zero]
      positivity
  · by_cases hcb : cb ∈ retainedLayerBonds T (SeqDom.ef T '' Yf)
    · obtain ⟨A, hAlie, hB, -⟩ := hval cb hcb
      rw [hB]; exact hAlie
    · unfold supportDeviation
      rw [if_neg hcb]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem

end CoreLean.RetainedSmallField

end
