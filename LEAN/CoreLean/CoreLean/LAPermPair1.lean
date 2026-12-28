module

public import CoreLean.LP4w
public import CoreLean.LP5o
public import CoreLean.ChartLog
public import CoreLean.P3B29e

@[expose] public section

/-! # The critical configuration of a chart at a real pair

BALABAN_CORE.tex, proof of `lem:permuted-grid-maps`, *The pairs*: at a pair `(𝐔, 𝐉)` with values in `G` and `𝔤` the form
`A'` of a representative `𝐔 = e^{ia₀A'}U` takes values in `𝔤` (`e^{ia₀A'} = 𝐔U⁻¹ ∈ G` is near `id`, and its logarithm is
`ia₀A'`, `real_form`). So the deviation of the data is real, and the critical configuration of every chart takes values in
`G`, its form `𝓗(𝔟_B)` in `𝔤`, and it is regular with a constant `α` for which `L²α` is as small as one likes
(`layerPair_v_pair`, `chart_critical_real`): `pair_critical_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form of a small move between gauge fields is real.** -/
theorem real_form (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (X : Mat) (U V : Matˣ), 0 < a → a * ‖X‖ ≤ r → U ∈ G.carrier → V ∈ G.carrier →
      V = expU ((Complex.I * (a : ℂ)) • X) * U → X ∈ G.lie := by
  obtain ⟨r, hr, hr4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨r / 2, by positivity, ?_⟩
  intro a X U V ha hX hU hV hVU
  have hZ : ‖(Complex.I * (a : ℂ)) • X‖ ≤ r / 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]; exact hX
  have hW : expU ((Complex.I * (a : ℂ)) • X) ∈ G.carrier := by
    have h : expU ((Complex.I * (a : ℂ)) • X) = V * U⁻¹ := by rw [hVU, mul_inv_cancel_right]
    rw [h]; exact G.carrier.mul_mem hV (G.carrier.inv_mem hU)
  have h1 : ‖((expU ((Complex.I * (a : ℂ)) • X) : Matˣ) : Mat) - 1‖ ≤ r := by
    rw [expU_val]
    have := norm_exp_sub_one_le_two (x := (Complex.I * (a : ℂ)) • X) (by linarith only [hZ, hr4])
    linarith only [this, hZ]
  have hl2 : (1 / 8 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have h2 := (hlog _ hW r h1 le_rfl).1
  rw [expU_val, CoreLean.LogM_exp (by linarith only [hZ, hr4, hl2]), smul_smul] at h2
  have e : (1 / Complex.I) * (Complex.I * (a : ℂ)) = (a : ℂ) := by
    rw [one_div, inv_mul_cancel_left₀ Complex.I_ne_zero]
  rw [e] at h2
  have h3 := G.smul_mem_lie h2 a⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul] at h3

/-- **The critical configuration at a real pair** (see the module documentation). -/
theorem pair_critical_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cA →
    ∀ (U : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      ∀ V : SupportedConfig TY Yf N, V = supportMove U A' → (∀ b, V b ∈ G.carrier) →
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        (∀ μ x, d.critical μ x ∈ G.carrier) ∧ (∀ μ x, d.field μ x ∈ G.lie) ∧
        ∃ α : ℝ, 0 ≤ α ∧ ((TY.L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
          SupportedRegularField TY hG Yf (restrictSupport TY Yf d.critical) α := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨δ, hδ, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  obtain ⟨cA, K, hcA, hK, hPair⟩ := layerPair_v_pair G hG hGc hconn R₀ P₀ hP₀ (lt_min hcax hδ)
  obtain ⟨rdev, hrdev, hDevLie⟩ := supportDeviation_mem_lie G hGc
  obtain ⟨creal, hcreal, hDataReal⟩ := supported_data_real G hG hGc (hS R₀) hh
  obtain ⟨rf, hrf, hform⟩ := real_form G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min (min cA rf) (min (rdev / (K + 1)) creal), lt_min (lt_min hcA hrf) (lt_min (by positivity) hcreal), ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U A' hUG hA'l hPl hA'b V hVeq hVG d
  subst hVeq
  obtain ⟨hcol, hRM, hTh, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Y hY (layerSupport_self _ _)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨hα₀c, hα₁c⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsmall
  obtain ⟨-, dw, hdw, hBn, hBl, hOrb⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY _ (RetainedSmallField.layerSupport_self _ _) α₀ α₁ hα₀ hα₁
    (hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))) U A' hUG hA'l hPl hA'b
  -- the form is real
  have hA1 : α₁ ≤ (S.L : ℝ) * α₁ := le_mul_of_one_le_left hα₁.le hL1
  have hA'r : ∀ b, A' b ∈ G.lie := fun b => by
    refine hform (a0 S) (A' b) (U b) (supportMove U A' b) (a0_pos S) ?_ (hUG b) (hVG b) rfl
    have h0 := hA'b 0 (Nat.zero_le _) b (by
      have e : (Y ∩ S.Ω 0 : Set (Tor (ellT S.L S.mT))) = Y := by rw [S.Ω_zero, inter_univ]
      exact (congrArg (fun W => b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' W)) e).mpr b.property)
    have h1 : sp S.L S.k 0 = a0 S := by unfold sp a0; rw [pow_zero, one_mul]
    rw [h1] at h0
    linarith only [h0, hA1, hα₁c, (min_le_left (min cA rf) (min (rdev / (K + 1)) creal)).trans (min_le_right cA rf)]
  obtain ⟨hPlT, hAT⟩ := layerPair_hyps S n Q hn h27 hmc Y Y U A' α₀ α₁ hPl hA'b
  have hmT : 2 ≤ TY.mT := by change 2 ≤ S.mT; exact hmM2.trans S.mM_le
  have hTL' : ((TY.L : ℕ) : ℝ) = S.L := rfl
  have hcr := (min_le_right (min cA rf) (min (rdev / (K + 1)) creal)).trans (min_le_right _ _)
  have hcd := (min_le_right (min cA rf) (min (rdev / (K + 1)) creal)).trans (min_le_left _ _)
  have hVd := hDataReal TY hTh hmT Yf hcol hRM U hUG A' hA'l α₀ α₁ hα₀.le hα₁
    (by rw [hTL']; exact hα₀c.trans hcr) (by rw [hTL']; exact hα₁c.trans hcr) hPlT hAT hA'r
  -- the deviation is real and small
  have hKK : K * ((S.L : ℝ) * α₁) ≤ rdev := by
    have h1 : K * ((S.L : ℝ) * α₁) ≤ (K + 1) * (rdev / (K + 1)) :=
      (mul_le_mul_of_nonneg_left (hα₁c.trans hcd) hK).trans
        (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    rwa [mul_div_cancel₀ _ (by positivity : (K + 1 : ℝ) ≠ 0)] at h1
  have hBlie := hDevLie d.defined hVd d.data_mem (hBn.trans hKK)
  have hBw : ‖supportDeviation hG SY Q.P Q.m₁_le Y U (supportMove U A')‖ ≤ dw.ε₁ := by
    refine hBn.trans ?_
    rw [hdw]
    have h1 : 0 ≤ (S.L : ℝ) ^ 2 * α₀ := by positivity
    have h2 : 0 ≤ (S.L : ℝ) * α₁ := by positivity
    have h3 := mul_nonneg hK h2
    linarith only [h1, h2, h3]
  obtain ⟨α, hα, hαc, hO⟩ := hOrb _ hBw hBlie
  have hL1' : (1 : ℝ) ≤ ((TY.L : ℕ) : ℝ) := hL1
  have hαδ : α ≤ δ := (le_mul_of_one_le_left hα (one_le_pow₀ hL1')).trans (hαc.trans (min_le_right _ _))
  have hcov : ∀ (V₀ : LBond TY → Matˣ) (u : Site (SequenceAverages.N0 TY) → Matˣ), (∀ x, u x ∈ G.carrier) →
      ∀ X : SupportedConfig TY Yf N, X ∈ SupportedDataFibre TY Yf V₀ → SupportedRegularField TY hG Yf X α →
        SupportedCriticalField TY hG Yf X → SupportedCriticalField TY hG Yf (gaugeSupportedConfig TY Yf u X) :=
    fun V₀ u hu X hX hXr hXc => (hCov TY hSL hRM Yf hcol α hα hαδ V₀ u hu).2.2.1 X ⟨hX, hXr⟩ hXc
  obtain ⟨-, hreg, -⟩ := chart_critical_real hComplex d hBlie hO hcov
  obtain ⟨-, -, hAll⟩ := d.move
  have hField : ∀ μ x, d.field μ x ∈ G.lie :=
    ((hAll _ d.small (fun c => G.lie_subset_lieC (hBlie c))).2.2.2.2.2.2.2.2.1 hBlie).1
  refine ⟨fun μ x => ?_, hField, α, hα, hαc.trans (min_le_left _ _), hreg⟩
  have hU0 : supportedConfigValue TY Yf d.U₀ μ x ∈ G.carrier := by
    unfold supportedConfigValue
    split_ifs
    · exact d.minimal.2.1.1 _
    · exact G.carrier.one_mem
  unfold SupportChart.critical
  simp only [AverageHolo.moveC, Pi.smul_apply]
  exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hField _ _) _)) hU0

end CoreLean.RetainedSmallField
