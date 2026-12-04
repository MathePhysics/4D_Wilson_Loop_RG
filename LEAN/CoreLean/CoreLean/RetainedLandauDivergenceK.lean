import CoreLean.RetainedLandauDivergenceGauge
import CoreLean.RetainedLandauDivergenceCommutator

/-! The local commutator bound for the actual supported scalar gauge function. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
-- Insert the actual gauge response into the shared transported commutator bound.
/-- The clause (iii) estimate for the actual `i[K, λ]`. The same
statement applies to `i[ψ, λ]` by taking a singleton component index. -/
theorem retained_landau_gauge_commutator_bound {ι : Type*} [Finite ι]
    {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε β B₀ Bβ B'₀ B'β c γ : ℝ} (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (A J : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (K : ι → Scalars) (hK : landauLocalHolderNorm V (fun _ => 1) β (-2) K ≤ γ) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let lam := dirichletGaugeFunction S hG d A
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    landauLocalHolderNorm V w β (-2) (fun i x => Complex.I • brk (K i x) (lam x)) ≤
      10 * Θ * γ * landauFieldNorm V w A := by
  intro d lam EL Bg LR Θ
  let n := landauFieldNorm V w A
  let E := (S.L : ℝ)^3 * Real.exp ((r / 8) * (8 * S.L + 2))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hEL : 1 ≤ EL := by
    dsimp only [EL]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
      (Real.one_le_exp (by positivity))
  have hE : E ≤ EL := by
    dsimp only [E, EL]
    refine mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hPow : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL (by norm_num)
    have h : (S.L : ℝ) + 1 / 4 ≤ (S.L : ℝ)^4 := by
      nlinarith only [hL3, sq_nonneg ((S.L : ℝ) - 2), hPow]
    nlinarith only [mul_le_mul_of_nonneg_left h hr.le]
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have hN : 0 ≤ n := by
    have h := landauValue_sample_le w (-1) A 0 0
    refine ((mul_nonneg (mul_nonneg (hw.1 _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
        (le_max_left _ _)
  have hGauge := retained_landau_gauge_weighted_envelopes hG hr hProp hScale hRM hB₀ hc hSum
    w hw hTrans hV A J hA
  have hValue (x : Site (SequenceAverages.N0 S)) : landauSiteWeight w x * ‖lam x‖ ≤ Bg * LR * n :=
    (hGauge x).2.2.1
  have hGradient (b : Bool) (κ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      landauSiteWeight w x * vectorBlockSpacing S x * ‖physicalScalarDifference S V b κ lam x‖ ≤
        Bg * LR * n := (hGauge x).2.2.2.1 b κ
  have h := retained_landau_localHolder_commutator V (by positivity : 0 ≤ r / 8)
    hβ hβ₁ hγ (by positivity : 0 ≤ Bg * LR * n) hRM w hw hTrans K lam hK hValue hGradient
  refine h.trans ?_
  change 10 * E * γ * (Bg * LR * n) ≤ _
  have hELpow : EL ≤ EL^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hEL (by norm_num : 1 ≤ 3)
  have hConstants : E * (Bg * LR) ≤ Θ := by
    dsimp only [Θ]
    calc
      _ ≤ EL^3 * ((1 + Bg) * (1 + LR)) := mul_le_mul (hE.trans hELpow)
        (by nlinarith only [hBg, hLR]) (mul_nonneg hBg hLR) (by positivity)
      _ = _ := by ring
  calc
    _ = (10 * γ * n) * (E * (Bg * LR)) := by ring
    _ ≤ (10 * γ * n) * Θ := mul_le_mul_of_nonneg_left hConstants (by positivity)
    _ = _ := by dsimp only [n]; ring

end

end CoreLean.WalkLocal
