module

public import CoreLean.RetainedCentralJacobian
public import CoreLean.RetainedSupportNearbyData
public import CoreLean.WilsonLoop.Core.ConstraintFieldNear

/-!
# The constraint field along a curve of data

Let `V` be data near regular data of the gauge group.  The linear map `δ ↦ dataDeriv V δ 0` is the
derivative at `V` of the constraint field against `V` in the logarithm of its first entry; it is the map
`𝔏_V` of the proof of `lem:collar-flow`.  Here `V` is complex.  The map is bounded at each bond by
the inverse spacing times the supremum of `δ` on the bonds which the constraint field reads; the
derivative of the constraint field along a curve `V_σ` with `∂_σV_σ = iYV` at `σ = 0` is `𝔏_V(Y)`; and it has
values in the Lie algebra along real curves at the averages of a regular gauge field.

## Main statements

* `CoreLean.RetainedVariational.exists_dataDeriv_at_move`: holomorphy and the bound at complex data.
* `CoreLean.RetainedVariational.hasDerivAt_constraintField_curve`: the derivative along a curve.
* `CoreLean.RetainedVariational.exists_deriv_constraintField_mem_lie`: real curves.

## References

* Core `eq:constraint-field`, `lem:collar-flow`, `eq:linear-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge LatticePaths
  MultiscaleAverages BlockPaths BlockHolonomies Metric Filter
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constraint field of the moves of `V₀` by two rows. -/
def constraintPair (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (q : (LBond S → Matrix (Fin N) (Fin N) ℂ) × (LBond S → Matrix (Fin N) (Fin N) ℂ)) :
    LBond S → Matrix (Fin N) (Fin N) ℂ :=
  constraintField S .mean (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2)

omit [NeZero N] in
theorem retainedBackgroundMovedData_zero (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    retainedBackgroundMovedData V₀ 0 = V₀ := by
  funext c
  simp only [retainedBackgroundMovedData, Pi.zero_apply, smul_zero, expU_zero, one_mul]

/-- The derivative of the constraint field of the moves of `V₀` along a curve of rows. -/
theorem hasDerivAt_constraintField_rows {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {B δ : LBond S → Matrix (Fin N) (Fin N) ℂ} (hV₀ : AnalyticAt ℂ (constraintPair V₀) (B, B))
    {b : ℂ → LBond S → Matrix (Fin N) (Fin N) ℂ} (hb : HasDerivAt b δ 0) (hb₀ : b 0 = B) :
    HasDerivAt (fun σ ↦ constraintField S .mean (retainedBackgroundMovedData V₀ (b σ))
      (retainedBackgroundMovedData V₀ B)) (dataDeriv V₀ δ B) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq (l := constraintPair V₀) (f := fun σ : ℂ ↦ (b σ, B)) (0 : ℂ)
    hV₀.differentiableAt.hasFDerivAt (hb.prodMk (hasDerivAt_const (0 : ℂ) B)) (by rw [hb₀])

/-- **The derivative of the constraint field along a curve of data** (Core, `lem:collar-flow`, the datum):
if `V_0 = V` and `∂_σV_σ(b) = iY(b)V(b)` at `σ = 0` on the bonds `b` which the constraint field reads at `c`,
then the constraint field of `V_σ` against `V` has the derivative `𝔏_V(Y)(c)` at `σ = 0`. -/
theorem hasDerivAt_constraintField_curve {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV₀ : AnalyticAt ℂ (constraintPair V₀) (0, 0)) {c : LBond S}
    {V : ℂ → LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {Y : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hV : ∀ b, criticalRegularConstraintUses S c b → V 0 b = V₀ b)
    (hY : ∀ b, criticalRegularConstraintUses S c b →
      HasDerivAt (fun σ ↦ (V σ b : Matrix (Fin N) (Fin N) ℂ))
        ((Complex.I • Y b) * (V₀ b : Matrix (Fin N) (Fin N) ℂ)) 0) :
    HasDerivAt (fun σ ↦ constraintField S .mean (V σ) V₀ c) (dataDeriv V₀ Y 0 c) 0 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℂ → LBond S → Mat, b = fun σ e ↦ if criticalRegularConstraintUses S c e then
      (-Complex.I) • LogM ((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat) else σ • Y e := ⟨_, rfl⟩
  have hratio (e : LBond S) (he : criticalRegularConstraintUses S c e) :
      HasDerivAt (fun σ ↦ ((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat)) (Complex.I • Y e) 0 := by
    have h₁ := (hY e he).mul_const (((V₀ e)⁻¹ : (Mat)ˣ) : Mat)
    rw [mul_assoc, Units.mul_inv, mul_one] at h₁
    simpa only [Units.val_mul] using h₁
  have hone (e : LBond S) (he : criticalRegularConstraintUses S c e) :
      ((V 0 e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat) = 1 := by rw [hV e he, mul_inv_cancel, Units.val_one]
  have hb₀ : b 0 = 0 := by
    rw [hb]; funext e
    by_cases he : criticalRegularConstraintUses S c e
    · simp only [ite_eq_left he, hone e he, LogM_one, smul_zero, Pi.zero_apply]
    · simp only [ite_eq_right he, zero_smul, Pi.zero_apply]
  have hbd : HasDerivAt b Y 0 := by
    refine hasDerivAt_pi.2 fun e ↦ ?_
    by_cases he : criticalRegularConstraintUses S c e
    · have h₁ : HasDerivAt (fun σ ↦ LogM ((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat)) (Complex.I • Y e) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (l := LogM (N := N)) (l' := ContinuousLinearMap.id ℂ Mat)
          (f := fun σ ↦ ((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat)) (0 : ℂ)
          RelativeAverage.hasFDerivAt_LogM_one (hratio e he) (hone e he).symm
      have h₂ := h₁.fun_const_smul (-Complex.I)
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h₂
      simpa only [hb, ite_eq_left he] using h₂
    · have h₁ := (hasDerivAt_id (0 : ℂ)).smul_const (Y e)
      rw [one_smul] at h₁
      simpa only [hb, ite_eq_right he, id_eq] using h₁
  have h₁ := hasDerivAt_pi.1 (hasDerivAt_constraintField_rows (V₀ := V₀) (B := 0) hV₀ hbd hb₀) c
  rw [retainedBackgroundMovedData_zero] at h₁
  refine h₁.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ σ in 𝓝 (0 : ℂ), ∀ e, criticalRegularConstraintUses S c e →
      ‖((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1 := by
    refine eventually_all.2 fun e ↦ ?_
    by_cases he : criticalRegularConstraintUses S c e
    · have h₂ : ContinuousAt (fun σ ↦ ‖((V σ e * (V₀ e)⁻¹ : (Mat)ˣ) : Mat) - 1‖) 0 :=
        ((hratio e he).continuousAt.sub continuousAt_const).norm
      refine (h₂.eventually (gt_mem_nhds ?_)).mono fun _ h₃ _ ↦ h₃
      simp only [hone e he, sub_self, norm_zero, zero_lt_one]
    · exact .of_forall fun _ h₃ ↦ absurd h₃ he
  filter_upwards [hnear] with σ hσ
  refine constraintField_congr_of_uses V₀ fun e he ↦ ?_
  have h₂ : expU (Complex.I • b σ e) = V σ e * (V₀ e)⁻¹ := Units.ext (by
    rw [expU_val, hb]
    simp only [ite_eq_left he, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact exp_LogM (hσ e he))
  rw [retainedBackgroundMovedData, h₂, inv_mul_cancel_right]

/-- **The linear map `𝔏` at complex data** (Core, `lem:collar-flow`, `eq:linear-maps`): at a small complex
move `V` of regular data of the gauge group the constraint field of two moves of `V` is holomorphic at zero, and
`|𝔏_V(δ)(c)| ≤ C b(c)⁻¹ m` if `|δ| ≤ m` on the bonds which the constraint field reads at `c`. -/
theorem exists_dataDeriv_at_move (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r C : ℝ, 0 < ε₀ ∧ 0 < r ∧ 0 < C ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B : LBond S → Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ r →
        AnalyticAt ℂ (constraintPair (retainedBackgroundMovedData V₀ B)) (0, 0) ∧
        ∀ (c : LBond S) (δ : LBond S → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
          (∀ b, criticalRegularConstraintUses S c b → ‖δ b‖ ≤ m) →
          ‖dataDeriv (retainedBackgroundMovedData V₀ B) δ 0 c‖ ≤ C * (c.ac⁻¹ * m) := by
  obtain ⟨ε₁, r₁, C₁, hε₁, hr₁, hC₁, hbound⟩ := exists_norm_dataDeriv_le (N := N) G hL
  obtain ⟨ε₂, r₂, hε₂, hr₂, hpair⟩ := exists_analyticAt_constraintField_pair (N := N) G hL
  refine ⟨min ε₁ ε₂, min (min r₁ r₂) (1 / 16), C₁ * 16, by positivity, by positivity, by positivity, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hB
  have hB₁ : ‖B‖ ≤ r₁ := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hB₂ : ‖B‖ ≤ r₂ := hB.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hB₃ : ‖B‖ ≤ 1 / 16 := hB.trans (min_le_right _ _)
  have hp : AnalyticAt ℂ (constraintPair V₀) (B, B) :=
    (hpair S hSL hRM W hW V₀ ε hε (hε'.trans (min_le_right _ _)) hV₀r hV₀ B hB₂).1
  -- the logarithm of a product of two small exponentials
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (LBond S → Mat) → LBond S → Mat, ψ = fun D b ↦
      (-Complex.I) • LogM ((expU (Complex.I • D b) * expU (Complex.I • B b) : (Mat)ˣ) : Mat) := ⟨_, rfl⟩
  have hexp (X : Mat) (hX : ‖X‖ ≤ 1 / 16) : ‖((expU (Complex.I • X) : (Mat)ˣ) : Mat) - 1‖ ≤ 1 / 8 := by
    have h₃ : ‖Complex.I • X‖ ≤ 1 / 16 := by rwa [norm_smul, Complex.norm_I, one_mul]
    exact (RetainedSmallField.norm_exp_sub_one_le_two (h₃.trans (by norm_num))).trans
      (by linarith only [h₃])
  have hprod (X : Mat) (hX : ‖X‖ ≤ 1 / 16) (b : LBond S) :
      ‖((expU (Complex.I • X) * expU (Complex.I • B b) : (Mat)ˣ) : Mat) - 1‖ ≤ 1 / 2 := by
    obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Mat, E₁ = ((expU (Complex.I • X) : (Mat)ˣ) : Mat) := ⟨_, rfl⟩
    obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Mat, E₂ = ((expU (Complex.I • B b) : (Mat)ˣ) : Mat) := ⟨_, rfl⟩
    have h₁ : ‖E₁ - 1‖ ≤ 1 / 8 := by rw [hE₁]; exact hexp X hX
    have h₂ : ‖E₂ - 1‖ ≤ 1 / 8 := by rw [hE₂]; exact hexp _ ((norm_le_pi_norm B b).trans hB₃)
    rw [Units.val_mul, ← hE₁, ← hE₂]
    have he : E₁ * E₂ - 1 = (E₁ - 1) * (E₂ - 1) + (E₁ - 1) + (E₂ - 1) := by noncomm_ring
    have h₃ := (norm_mul_le (E₁ - 1) (E₂ - 1)).trans
      (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num))
    rw [he]
    refine (norm_add₃_le).trans ?_
    linarith only [h₁, h₂, h₃]
  have hφan (X : Mat) (hX : ‖X‖ ≤ 1 / 16) (b : LBond S) : AnalyticAt ℂ (fun X' : Mat ↦
      (-Complex.I) • LogM ((expU (Complex.I • X') * expU (Complex.I • B b) : (Mat)ˣ) : Mat)) X := by
    refine AnalyticAt.fun_const_smul ((analyticOnNhd_LogM _
      ((hprod X hX b).trans_lt (by norm_num))).comp_of_eq ?_ rfl)
    simp only [Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp_of_eq (analyticAt_id.fun_const_smul (c := Complex.I))
      rfl).fun_mul analyticAt_const
  have hψan (D : LBond S → Mat) (hD : ‖D‖ ≤ 1 / 16) (b : LBond S) :
      AnalyticAt ℂ (fun D' ↦ ψ D' b) D := by
    rw [hψ]
    exact (hφan (D b) ((norm_le_pi_norm D b).trans hD) b).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Mat) b).analyticAt D) rfl
  have hψ₀ : ψ 0 = B := by
    rw [hψ]; funext b
    have h₁ : ‖Complex.I • B b‖ < Real.log 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]
      have := (norm_le_pi_norm B b).trans hB₃
      linarith only [this, Real.log_two_gt_d9]
    simp only [Pi.zero_apply, smul_zero, expU_zero, one_mul, expU_val, LogM_exp h₁, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  have hmoved (D : LBond S → Mat) (hD : ‖D‖ ≤ 1 / 16) :
      retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) D =
        retainedBackgroundMovedData V₀ (ψ D) := by
    funext b
    have h₁ : expU (Complex.I • ψ D b) = expU (Complex.I • D b) * expU (Complex.I • B b) :=
      Units.ext (by
        rw [expU_val, hψ]
        simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact exp_LogM ((hprod (D b) ((norm_le_pi_norm D b).trans hD) b).trans_lt (by norm_num)))
    simp only [retainedBackgroundMovedData, h₁, mul_assoc]
  have hzero : ‖(0 : LBond S → Mat)‖ ≤ 1 / 16 := by rw [norm_zero]; norm_num
  have hψ' : AnalyticAt ℂ ψ 0 := analyticAt_pi_iff.2 (hψan 0 hzero)
  have hball : ∀ᶠ D : LBond S → Mat in 𝓝 0, ‖D‖ ≤ 1 / 16 := by
    refine (continuous_norm.continuousAt.eventually (gt_mem_nhds ?_)).mono fun _ h₁ ↦ h₁.le
    change ‖(0 : LBond S → Mat)‖ < 1 / 16
    rw [norm_zero]; norm_num
  have hpair' : AnalyticAt ℂ (constraintPair (retainedBackgroundMovedData V₀ B)) (0, 0) := by
    have h₁ : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦
        constraintPair V₀ (ψ q.1, ψ q.2)) (0, 0) :=
      AnalyticAt.comp_of_eq (g := constraintPair V₀)
        (f := fun q : (LBond S → Mat) × (LBond S → Mat) ↦ (ψ q.1, ψ q.2)) hp
        ((hψ'.comp_of_eq analyticAt_fst rfl).prod (hψ'.comp_of_eq analyticAt_snd rfl))
        (by simp only [hψ₀])
    refine h₁.congr ?_
    have h₂ : ∀ᶠ q : (LBond S → Mat) × (LBond S → Mat) in 𝓝 (0, 0), ‖q.1‖ ≤ 1 / 16 ∧ ‖q.2‖ ≤ 1 / 16 :=
      ((continuous_fst.tendsto ((0 : LBond S → Mat), (0 : LBond S → Mat))).eventually hball).and
        ((continuous_snd.tendsto ((0 : LBond S → Mat), (0 : LBond S → Mat))).eventually hball)
    filter_upwards [h₂] with q hq
    simp only [constraintPair, hmoved q.1 hq.1, hmoved q.2 hq.2]
  refine ⟨hpair', fun c δ m hm hδ ↦ ?_⟩
  -- the derivative of the logarithm in the direction `δ`
  obtain ⟨η, hη⟩ : ∃ η : LBond S → Mat, η = fderiv ℂ ψ 0 δ := ⟨_, rfl⟩
  have hline : HasDerivAt (fun σ : ℂ ↦ σ • δ) δ 0 := by
    have h₁ := (hasDerivAt_id (0 : ℂ)).smul_const δ
    rw [one_smul] at h₁
    exact h₁
  have hηd : HasDerivAt (fun σ : ℂ ↦ ψ (σ • δ)) η 0 := by
    rw [hη]
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := ψ) (f := fun σ : ℂ ↦ σ • δ) (0 : ℂ)
      hψ'.differentiableAt.hasFDerivAt hline (zero_smul ℂ δ).symm
  have heq : dataDeriv (retainedBackgroundMovedData V₀ B) δ 0 = dataDeriv V₀ η B := by
    have h₁ := hasDerivAt_constraintField_rows (V₀ := retainedBackgroundMovedData V₀ B) (B := 0)
      (δ := δ) hpair' (b := fun σ : ℂ ↦ σ • δ) hline (zero_smul ℂ δ)
    have h₂ := hasDerivAt_constraintField_rows (V₀ := V₀) (B := B) (δ := η) hp
      (b := fun σ : ℂ ↦ ψ (σ • δ)) hηd (by rw [zero_smul, hψ₀])
    refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
    have h₃ : Tendsto (fun σ : ℂ ↦ σ • δ) (𝓝 0) (𝓝 0) := by
      have := hline.continuousAt.tendsto
      rwa [zero_smul] at this
    filter_upwards [h₃.eventually hball] with σ hσ
    rw [hmoved _ hσ, retainedBackgroundMovedData_zero]
  have hηm (b : LBond S) (hb : criticalRegularConstraintUses S c b) : ‖η b‖ ≤ 16 * m := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have ht₀ : 0 < t := lt_of_le_of_lt (by positivity) ht
    have hsz (σ : ℂ) (hσ : σ ∈ ball (0 : ℂ) (1 / t)) : ‖σ • δ b‖ ≤ 1 / 16 := by
      rw [norm_smul]
      have h₁ := mul_le_mul (mem_ball_zero_iff.1 hσ).le (hδ b hb) (norm_nonneg _) (by positivity)
      refine h₁.trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht₀]
      linarith only [ht]
    have hg : ∀ σ ∈ ball (0 : ℂ) (1 / t), DifferentiableAt ℂ (fun σ : ℂ ↦ ψ (σ • δ) b) σ := fun σ hσ ↦ by
      rw [hψ]
      exact ((hφan (σ • δ b) (hsz σ hσ) b).comp_of_eq (f := fun σ : ℂ ↦ σ • δ b)
        (analyticAt_id.smul analyticAt_const) rfl).differentiableAt
    have hgb : ∀ σ ∈ ball (0 : ℂ) (1 / t), ‖ψ (σ • δ) b‖ ≤ 1 := fun σ hσ ↦ by
      have h₁ := hprod (σ • δ b) (hsz σ hσ) b
      have h₂ := RegularAverages.norm_LogM_le h₁
      rw [hψ]
      simp only [norm_smul, norm_neg, Complex.norm_I, one_mul, Pi.smul_apply]
      linarith only [h₁, h₂]
    have h₃ := CauchyBanach.norm_deriv_le_of_ball (g := fun σ : ℂ ↦ ψ (σ • δ) b) (ρ := 1 / t) (M := 1)
      (by positivity) (fun σ hσ ↦ (hg σ hσ).differentiableWithinAt) hgb
    rw [(hasDerivAt_pi.1 hηd b).deriv, one_div_one_div] at h₃
    exact h₃
  rw [heq]
  refine (hbound S hSL hRM W hW V₀ ε hε (hε'.trans (min_le_left _ _)) hV₀r hV₀ B hB₁ c η (16 * m)
    (by positivity) hηm).trans_eq ?_
  ring

/-- **The constraint field of a real curve of data has a real derivative** (Core, `lem:collar-flow`, real
arguments): at the averages of a gauge field `U` with small plaquettes, along a curve of data which has
values in `G` at real parameters and starts at the averages of `U`, on the bonds which the constraint field
reads at `c`. -/
theorem exists_deriv_constraintField_mem_lie (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a → LatticeKappa.IsGField G U →
      LayerConstraintRowPlaquettes S U α → (∀ b, layerData S U b ∈ G.carrier) →
      ∀ (V : ℂ → LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : LBond S),
      (∀ b, criticalRegularConstraintUses S c b → V 0 b = layerData S U b) →
      (∀ b, criticalRegularConstraintUses S c b →
        ContinuousAt (fun σ ↦ (V σ b : Matrix (Fin N) (Fin N) ℂ)) 0) →
      (∀ᶠ t : ℝ in 𝓝 0, ∀ b, criticalRegularConstraintUses S c b → V t b ∈ G.carrier) →
      ∀ d : Matrix (Fin N) (Fin N) ℂ,
        HasDerivAt (fun σ ↦ constraintField S .mean (V σ) (layerData S U) c) d 0 → d ∈ G.lie := by
  classical
  obtain ⟨a, δ, ha, hδ, hchart⟩ := retained_nearby_critical_chart_of_row_plaquettes (N := N) G hGc h hh
  refine ⟨a, ha, ?_⟩
  intro S hSh hsize hRM U α hα hαa hU hP hUm V c hV₀ hVc hVm d hd
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ → LBond S → (Mat)ˣ, V' = fun (t : ℝ) (b : LBond S) ↦
    if criticalRegularConstraintUses S c b then V (t : ℂ) b else layerData S U b := ⟨_, rfl⟩
  refine RetainedUnit.hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie hGc) hd ?_
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ b, criticalRegularConstraintUses S c b →
      ‖((layerData S U b * (V t b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ δ := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hb : criticalRegularConstraintUses S c b
    · have h₁ : ContinuousAt (fun σ : ℂ ↦ Ring.inverse (V σ b : Mat)) 0 :=
        ContinuousAt.comp (g := Ring.inverse) (f := fun σ : ℂ ↦ (V σ b : Mat))
          (NormedRing.inverse_continuousAt (V 0 b)) (hVc b hb)
      have h₂ : ContinuousAt (fun σ : ℂ ↦
          ‖((layerData S U b * (V σ b)⁻¹ : (Mat)ˣ) : Mat) - 1‖) 0 := by
        refine ContinuousAt.norm (ContinuousAt.sub ?_ continuousAt_const)
        simp only [Ring.inverse_unit] at h₁
        simp only [Units.val_mul]
        exact continuousAt_const.mul h₁
      have h₃ : ∀ᶠ σ : ℂ in 𝓝 0, ‖((layerData S U b * (V σ b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < δ := by
        refine h₂.eventually (gt_mem_nhds ?_)
        change ‖((layerData S U b * (V 0 b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < δ
        rw [hV₀ b hb, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
        exact hδ
      have h₄ : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
        have := Complex.continuous_ofReal.tendsto 0
        rwa [Complex.ofReal_zero] at this
      exact (h₄.eventually h₃).mono fun _ h₅ _ ↦ h₅.le
    · exact .of_forall fun _ h₃ ↦ absurd h₃ hb
  filter_upwards [hnear, hVm] with t ht htm
  have h₁ := (hchart S hSh hsize hRM U (V' t) α δ hα hαa hδ.le le_rfl hU hP
    (fun b ↦ by
      rw [hV']
      by_cases hb : criticalRegularConstraintUses S c b
      · simp only [ite_eq_left hb]; exact htm b hb
      · simp only [ite_eq_right hb]; exact hUm b)
    (fun b ↦ by
      rw [hV']
      by_cases hb : criticalRegularConstraintUses S c b
      · simp only [ite_eq_left hb]; exact ht b hb
      · simp only [ite_eq_right hb, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
        exact hδ.le)).2.2.2.2.2 c
  rw [constraintField_congr_of_uses (V := V t) (V' := V' t) (layerData S U) fun b hb ↦ by
    simp only [hV', ite_eq_left hb]]
  exact h₁

end CoreLean.RetainedVariational
