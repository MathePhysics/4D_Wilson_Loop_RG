import CoreLean.RetainedLandauDivergenceK
import CoreLean.RetainedLandauDivergencePsiResponses
import CoreLean.RetainedLandauDivergencePsiNorm

/-! The quantitative scalar part of the supported divergence-form vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Apply the scalar response bounds to the two weak sources before summing the vertex.
/-- The actual scalar vertex has the manuscript local Hölder estimate
once its weighted weak sources are bounded. The coefficient of the
divergence response comes from the physical source kernel and active-block count. -/
theorem retained_landau_psi_localHolder_of_weak_sources {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β ε B₀ Bβ B'₀ B'β c γ : ℝ} (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC) (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hψLie : ∀ x, ψ x ∈ G.lieC)
    (hψ : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ) :
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let lam := dirichletGaugeFunction S hG d A
    let k₀ := k0V (aC S) V A lam K ψ p
    let k₁ := kV (aC S) V A lam K ψ p
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Bph := ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp ((r / 8) * (16 * S.L))) *
      ((S.L : ℝ)^(4 : ℝ) * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2) * c)) / 4
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let n := landauFieldNorm V w A
    (∀ i x, k₁ i x ∈ G.lieC) →
    landauValueNorm w (-4) (fun (_ : Unit) => piF0 hG d.ΩD k₀) ≤ 3 * 400 * (Θ * γ) * n →
    landauValueNorm w (-3) k₁ ≤ 3 * 400 * (Θ * γ) * n →
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
      Cψ * (Θ * γ) * n := by
  intro J d lam k₀ k₁ EL Bg LR Θ Bph Cψ n hK₁ hSize₀ hSize₁
  let size (f : Scalars) := landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => f)
  let Gp₀ := Gp S hG d.inN d.log V 1 d.ΩD
  let P := PsD S hG d.inN d.log V 1 d.ΩD
  let bracket : Scalars := fun x => brk (ψ x) (lam x)
  let M := 3 * 400 * (Θ * γ) * n
  let k₀c := piF0 hG d.ΩD k₀
  have hEL : 0 ≤ EL := by dsimp only [EL]; positivity
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have hΘγ : 0 ≤ Θ * γ := by dsimp only [Θ]; positivity
  have hBph : 0 ≤ Bph := by dsimp only [Bph]; positivity
  have hN : 0 ≤ n := by
    have h := landauValue_sample_le w (-1) A 0 0
    exact ((mul_nonneg (mul_nonneg (hw.1 _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
      (le_max_left _ _)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hρ : 0 ≤ r / 8 := by positivity
  have hpiLie (v : Scalars) (x : Fine) : piF0 hG d.ΩD v x ∈ G.lieC := by
    by_cases hx : x ∈ d.ΩD
    · have he : piF0 hG d.ΩD v x = piProj hG (v x) := by simp [piF0, hx]
      rw [he]
      exact proj_mem hG _
    · have he : piF0 hG d.ΩD v x = 0 := by simp [piF0, hx]
      rw [he]
      exact (G.lieCSubmodule hG).zero_mem
  have hGpLie (v : Scalars) (x : Fine) : Gp₀ v x ∈ G.lieC := by
    have h := (Gp_supp S hG V 1 d.ΩD d.inN d.log v).1
    change piF0 hG d.ΩD (Gp₀ v) = Gp₀ v at h
    rw [← h]
    exact hpiLie (Gp₀ v) x
  have hPLocal (v : Scalars) (hv : ∀ x, v x ∈ G.lieC) :
      size (P v) ≤ 4 * EL * Bg * size v :=
    retained_landau_scalar_projection_localHolder hG hr hProp.projection w hw hScale hRM
      hβ hβ₁ hB₀ hc (landauLocalScalarNorm_nonneg V w (fun y => (hw.1 y).le) β (-2) v)
      hSum hTrans v hv (landauLocalScalarNorm_value_le V w (fun y => (hw.1 y).le) β (-2) v)
  have hLam (x : Fine) : lam x ∈ G.lieC := hGpLie (RsD S hG d.inN d.log V 1 d.ΩD (Ds1L (aC S) V A)) x
  have hBracketLie (x : Fine) : bracket x ∈ G.lieC :=
    GaugeGroup.commutator_mem_lieC hG (hψLie x) (hLam x)
  have hBracket : size bracket ≤ 10 * (Θ * γ) * n := by
    have h := retained_landau_gauge_commutator_bound hG hr hβ hβ₁ hγ hProp hScale hRM
      hB₀ hc hSum w hw hTrans hV A J hA (fun (_ : Unit) => ψ) hψ
    have hSpin : size (Complex.I • bracket) ≤ 10 * (Θ * γ) * n := h.trans_eq (by ring)
    have he := landauLocalScalarNorm_combo_le V w (fun y => (hw.1 y).le) β (-2)
      (-Complex.I) 0 (Complex.I • bracket) (0 : Scalars)
    change size ((-Complex.I) • (Complex.I • bracket) + (0 : ℂ) • (0 : Scalars)) ≤
      ‖-Complex.I‖ * size (Complex.I • bracket) + ‖(0 : ℂ)‖ * size (0 : Scalars) at he
    rw [zero_smul, add_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      norm_neg, Complex.norm_I, one_mul, norm_zero, zero_mul, add_zero] at he
    exact he.trans hSpin
  have hSum' (y : Bp S) : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr ?_).trans (hSum y)
    nlinarith only [mul_nonneg hr.le (dB_nonneg S y p)]
  have hValue := retained_landau_scalar_value_localHolder hG hProp.scalar w hw hρ hScale hRM
    hβ hβ₁ hB₀ hc hM hSum' hTrans k₀c (hpiLie k₀) hSize₀
  have hGpc : Gp₀ k₀c = Gp₀ k₀ := (Gp_supp S hG V 1 d.ΩD d.inN d.log k₀).2
  have hE : (S.L : ℝ)^3 * Real.exp ((r / 8) * (8 * S.L + 2)) ≤ EL := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    dsimp only [EL]
    refine mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hPow : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL (by norm_num)
    have hh : (S.L : ℝ) + 1 / 4 ≤ (S.L : ℝ)^4 := by
      nlinarith only [hL3, sq_nonneg ((S.L : ℝ) - 2), hPow]
    nlinarith only [mul_le_mul_of_nonneg_left hh hr.le]
  have hVal : size (Gp₀ k₀) ≤ 4 * EL * Bg * M := by
    rw [← hGpc]
    refine hValue.trans ?_
    change 3 * ((S.L : ℝ)^3 * Real.exp ((r / 8) * (8 * S.L + 2))) * (Bg * M) ≤ _
    have h₁ := mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 3 * (Bg * M))
    have h₂ : 3 * EL * (Bg * M) ≤ 4 * EL * Bg * M := by
      nlinarith only [mul_nonneg (mul_nonneg hEL hBg) hM]
    exact (le_of_eq (by ring)).trans (h₁.trans ((le_of_eq (by ring)).trans h₂))
  have hSrc : size (Gp₀ (Ds1L (aC S) V k₁)) ≤ 4 * (Bph * M) := by
    have h := retained_landau_scalar_divergence_localHolder hG hProp.scalar w hw hρ hScale hRM
      hβ hβ₁ le_rfl hBβ hc hM hSum' hTrans k₁ hK₁ hSize₁
    exact h.trans_eq (by dsimp only [Bph]; ring)
  have hPSum : size (P (Gp₀ k₀ + Gp₀ (Ds1L (aC S) V k₁))) ≤
      4 * EL * Bg * size (Gp₀ k₀ + Gp₀ (Ds1L (aC S) V k₁)) :=
    hPLocal _ fun x => (G.lieCSubmodule hG).add_mem (hGpLie k₀ x) (hGpLie (Ds1L (aC S) V k₁) x)
  exact landauDivergencePsi_localHolder_of_responses hG d K ψ p A w (fun y => (hw.1 y).le)
    hEL hBg hBph hΘγ hN hBracket (hPLocal bracket hBracketLie) hVal hSrc hPSum

end

end CoreLean.WalkLocal
