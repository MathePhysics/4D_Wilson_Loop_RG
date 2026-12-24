module

public import CoreLean.RetainedComplexCurrentProof
public import CoreLean.RetainedBackgroundHolomorphicIdentity
public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.RetainedCriticalKernel

@[expose] public section

/-! The actual current and its derivative along the background chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  LatticeKappa SFBounds PairConcrete RelativeAverage Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Lie[" hG "]" => lieCForms S hG

/-- A sample of the derivative of the holomorphic current has the
same weighted estimate as its difference quotients. -/
theorem retained_background_current_line_derivative (hG : G.LieInput) (U : Cfg)
    (Jhat : Lie[hG] → Forms) (A K : Lie[hG]) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {r C : ℝ} (hC : 0 ≤ C)
    (hA : landauFieldNorm U (fun _ => 1) A.val < r) (hJ : AnalyticAt ℂ Jhat A)
    (hLip : ∀ X : Lie[hG], landauFieldNorm U (fun _ => 1) X.val ≤ r →
      landauValueNorm w (-3) (Jhat X - Jhat A) ≤ C * landauFieldNorm U w (X.val - A.val)) :
    landauValueNorm w (-3) (fderiv ℂ Jhat A K) ≤ C * landauFieldNorm U w K.val := by
  let Γ (t : ℂ) : Lie[hG] := A + t • K
  have hΓ : HasDerivAt Γ K 0 := by
    simpa only [Γ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const K).const_add A
  have hΓ₀ : Γ 0 = A := by simp [Γ]
  have hN : Continuous (fun t : ℂ => landauFieldNorm U (fun _ => 1) (Γ t).val) :=
    (landauFieldNorm_one_continuous U).comp (continuous_subtype_val.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hNear : ∀ᶠ t : ℂ in 𝓝 0, landauFieldNorm U (fun _ => 1) (Γ t).val ≤ r := by
    apply Filter.Eventually.mono (hN.continuousAt.eventually_lt continuousAt_const ?_) fun _ ht => ht.le
    simpa only [hΓ₀] using hA
  have hC' : 0 ≤ C * landauFieldNorm U w K.val :=
    mul_nonneg hC (landauFieldNorm_nonneg U w (fun y => (hw y).le) _)
  apply landauValueNorm_le
  intro i x
  let c := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have hc : 0 ≤ c := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  let ev : Forms →L[ℂ] Mat := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine => Mat) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine → Mat) i)
  let D (t : ℂ) := (c : ℂ) • ev (Jhat (Γ t))
  have hJD : HasFDerivAt (fun X => ev (Jhat X)) (ev.comp (fderiv ℂ Jhat A)) A :=
    ev.hasFDerivAt.comp A hJ.differentiableAt.hasFDerivAt
  have hD : HasDerivAt D ((c : ℂ) • ev (fderiv ℂ Jhat A K)) 0 :=
    (hJD.comp_hasDerivAt_of_eq 0 hΓ hΓ₀.symm).const_smul (c : ℂ)
  have hNorm : ∀ᶠ t : ℂ in 𝓝 0, ‖D t - D 0‖ ≤
      (C * landauFieldNorm U w K.val) * ‖t - 0‖ := by
    filter_upwards [hNear] with t ht
    have hDiff : (Γ t).val - A.val = t • K.val := by
      change A.val + t • K.val - A.val = t • K.val
      exact add_sub_cancel_left A.val (t • K.val)
    have h :=
      (landauValue_sample_le w (-3) (Jhat (Γ t) - Jhat A) i x).trans (hLip (Γ t) ht)
    have h₁ := landauFieldNorm_smul_le U w t K.val
    dsimp only [D]
    rw [hΓ₀, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      ← map_sub, sub_zero]
    change c * ‖(Jhat (Γ t) - Jhat A) i x‖ ≤ _
    rw [hDiff] at h
    exact h.trans ((mul_le_mul_of_nonneg_left h₁ hC).trans_eq (by ring))
  have hb := norm_deriv_le_of_lip' hC' hNorm
  rw [hD.deriv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hb
  exact hb

end

end CoreLean.RetainedVariational
