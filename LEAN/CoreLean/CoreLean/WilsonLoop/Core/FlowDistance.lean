module

public import CoreLean.WilsonLoop.Core.FlowFormClose
public import CoreLean.WilsonLoop.Core.LinkSource

/-!
# The distance of the flow from the path of the data

The form `𝒮_s` with `W_s = e^{ia₀𝒮_s}e^{isa₀𝒜}W₀`: its relation to the form `𝔶_s` of `W_s` over `W₀`, and its change in a
step.  The sources `n^β_𝒜 + e'_E` at two sites differ by at most the factor `e^{½δd'}`, and with the factor `(b/a)^β`
by at most `L²e^{δd'}`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.majorant_le_mul_exp`
* `CoreLean.WilsonLoop.logForm_path_eq`
* `CoreLean.WilsonLoop.logForm_path_step`

## References

* Core `lem:collar-flow`, `eq:flow-majorant`, "(ii), the closeness".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

variable {N : ℕ} [NeZero N] {S : Scales}

/-! ### The forms of the products -/

omit [NeZero N] in
/-- The inverse of `e^{ia₀X}`. -/
private theorem expU_form_neg (X : Matrix (Fin N) (Fin N) ℂ) : expU ((Complex.I * (S.spacing 0 : ℂ)) • -X) =
    (expU ((Complex.I * (S.spacing 0 : ℂ)) • X))⁻¹ := by rw [CoreLean.expU_inv, smul_neg]

omit [NeZero N] in
/-- The form of a configuration over itself is zero. -/
theorem logForm_self_apply {U W : Config N S.size} {μ : Fin 4} {x : Site S.size} (h : W μ x = U μ x) :
    logForm U W μ x = 0 := by
  rw [logForm, h, mul_inv_cancel, Units.val_one, CoreLean.LogM_one, smul_zero, smul_zero]

/-- The form of the product of `e^{ia₀X}` and its inverse is zero. -/
theorem movedForm_neg_self {X : Form1 N S.size} {μ : Fin 4} {x : Site S.size} :
    movedForm (S.spacing 0) X (-X) μ x = 0 := by
  rw [movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, psi_neg_self, smul_zero]

/-- The conjugate of a field by a small field is at most twice as large. -/
theorem mul_norm_conjForm_le {A D : Form1 N S.size} {μ : Fin 4} {x : Site S.size}
    (hA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 32) :
    S.spacing 0 * ‖conjForm (S.spacing 0) A D μ x‖ ≤ 2 * (S.spacing 0 * ‖D μ x‖) := by
  have h₀ := S.spacing_pos 0
  have nsm (X : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • X‖ = S.spacing 0 * ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have h₁ := norm_Ad_expU_sub_self_le (N := N) (D μ x) (X := (S.spacing 0 : ℂ) • A μ x)
    (by rw [nsm]; linarith only [hA])
  rw [smul_smul, nsm] at h₁
  have h₂ := norm_le_norm_sub_add (Ad (expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) (D μ x)) (D μ x)
  have h₃ := mul_le_mul_of_nonneg_left hA (norm_nonneg (D μ x))
  have h₄ : ‖conjForm (S.spacing 0) A D μ x‖ ≤ 2 * ‖D μ x‖ := by
    change ‖Ad (expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) (D μ x)‖ ≤ _
    linarith only [h₁, h₂, h₃]
  have h₅ := mul_le_mul_of_nonneg_left h₄ h₀.le
  linarith only [h₅]

omit [NeZero N] in
/-- **The distance `𝒮` from the path** (Core, `lem:collar-flow`, (ii)): if `W = e^{ia₀y}V`, then `W = e^{ia₀𝒮}e^{ia₀K}V`
with the form `𝒮` of the product of `e^{ia₀y}` and `e^{-ia₀K}`. -/
theorem logForm_path_eq {V W : Config N S.size} {y K : Form1 N S.size} {μ : Fin 4} {x : Site S.size}
    (hy : S.spacing 0 * ‖y μ x‖ ≤ 1 / 256) (hK : S.spacing 0 * ‖K μ x‖ ≤ 1 / 256)
    (hW : W μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • y μ x) * V μ x) :
    logForm (expMul (S.spacing 0 : ℂ) K V) W μ x = movedForm (S.spacing 0) y (-K) μ x ∧
      W μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • logForm (expMul (S.spacing 0 : ℂ) K V) W μ x) *
        expMul (S.spacing 0 : ℂ) K V μ x := by
  have hK' : S.spacing 0 * ‖(-K) μ x‖ ≤ 1 / 256 := by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hK
  have h₁ : W μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) y (-K) μ x) *
      expMul (S.spacing 0 : ℂ) K V μ x := by
    rw [expU_movedForm (by linarith only [hy]) (by linarith only [hK']), Pi.neg_apply, Pi.neg_apply, expU_form_neg, hW,
      expMul, mul_assoc, inv_mul_cancel_left]
  have h₂ := mul_norm_movedForm_le (le_refl (S.spacing 0)) hy hK' le_rfl le_rfl
  have h₃ := logForm_eq_of_eq_expU_mul h₁ (by linarith only [h₂, Real.log_two_gt_d9])
  exact ⟨h₃, by rw [h₃]; exact h₁⟩

/-- **The distance from the path after a step** (Core, `lem:collar-flow`, (ii)): if `W' = e^{ia₀X}W` and
`W = e^{ia₀D}e^{isa₀H}V`, then the form of `W'` over `e^{i(s+h)a₀H}V` is that of the product of `e^{ia₀Z}`, for the form
`Z` of `e^{ia₀X}e^{-iha₀H}`, and of the conjugate of `e^{ia₀D}` by `e^{iha₀H}`. -/
theorem logForm_path_step {V W W' : Config N S.size} {X D H : Form1 N S.size} {s h : ℂ} {μ : Fin 4} {x : Site S.size}
    (hX : S.spacing 0 * ‖X μ x‖ ≤ 1 / 1024) (hD : S.spacing 0 * ‖D μ x‖ ≤ 1 / 1024)
    (hH : S.spacing 0 * ‖(h • H) μ x‖ ≤ 1 / 1024)
    (hW : W μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • D μ x) * expMul (S.spacing 0 : ℂ) (s • H) V μ x)
    (hW' : W' μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • X μ x) * W μ x) :
    logForm (expMul (S.spacing 0 : ℂ) ((s + h) • H) V) W' μ x =
      movedForm (S.spacing 0) (movedForm (S.spacing 0) X (-(h • H))) (conjForm (S.spacing 0) (h • H) D) μ x := by
  have hH' : S.spacing 0 * ‖(-(h • H)) μ x‖ ≤ 1 / 1024 := by
    rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hH
  have hZ := mul_norm_movedForm_le (le_refl (S.spacing 0)) hX hH' (by norm_num) (by norm_num)
  have hC := mul_norm_conjForm_le (A := h • H) (D := D) (μ := μ) (x := x) (by linarith only [hH])
  have hC' : S.spacing 0 * ‖conjForm (S.spacing 0) (h • H) D μ x‖ ≤ 1 / 256 := by linarith only [hC, hD]
  have hZ' : S.spacing 0 * ‖movedForm (S.spacing 0) X (-(h • H)) μ x‖ ≤ 1 / 256 := by linarith only [hZ]
  have h₁ : expMul (S.spacing 0 : ℂ) ((s + h) • H) V μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • (h • H) μ x) *
      expMul (S.spacing 0 : ℂ) (s • H) V μ x := by
    rw [expMul_add_smul, ← smul_smul]
    rfl
  refine logForm_eq_of_eq_expU_mul ?_ ?_
  · rw [expU_movedForm (by linarith only [hZ']) (by linarith only [hC']),
      expU_movedForm (by linarith only [hX]) (by linarith only [hH']), Pi.neg_apply, Pi.neg_apply, expU_form_neg, conjForm,
      ← Ad_smul, RelativeAverage.expU_Ad, h₁, hW', hW]
    group
  · have h₂ := mul_norm_movedForm_le (le_refl (S.spacing 0)) hZ' hC' le_rfl le_rfl
    linarith only [h₂, Real.log_two_gt_d9]

/-! ### The growth of the sources -/

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

omit [NeZero N] in
/-- **The sources at two sites** (Core, `eq:flow-holder-sources`): the suprema have the rate `½δ`. -/
theorem linkSource_le_mul_exp [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {δ β : ℝ} (hδ : 0 ≤ δ)
    (U : Config N S.size) (A : Form1 N S.size) (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S) (x z : Site S.size) :
    𝔖.linkSource δ β U A E z ≤ Real.exp (δ / 2 * 𝔖.D'.siteDist x z) * 𝔖.linkSource δ β U A E x := by
  have key (w : Site S.size) : Real.exp (-(δ / 2) * 𝔖.D'.siteDist z w) ≤
      Real.exp (δ / 2 * 𝔖.D'.siteDist x z) * Real.exp (-(δ / 2) * 𝔖.D'.siteDist x w) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₁ := mul_le_mul_of_nonneg_left (𝔖.D'.siteDist_triangle x z w) (by positivity : 0 ≤ δ / 2)
    linarith only [h₁]
  unfold linkSource
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine Real.sSup_le ?_ (mul_nonneg (Real.exp_pos _).le holderUnitNorm_nonneg)
    rintro _ ⟨w, hw, rfl⟩
    have h₁ : 0 ≤ unitNorm U A (𝔖.D.spacingAt w) w + 𝔖.unitHolder β U A w :=
      add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos w).le) unitHolder_nonneg
    have h₂ : Real.exp (-(δ / 2) * 𝔖.D'.siteDist x w) *
        (unitNorm U A (𝔖.D.spacingAt w) w + 𝔖.unitHolder β U A w) ≤ 𝔖.holderUnitNorm δ β U A x :=
      le_csSup ((𝔖.plusSites.finite_toSet.image _).bddAbove) (Set.mem_image_of_mem _ hw)
    have h₃ := mul_le_mul_of_nonneg_right (key w) h₁
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (δ / 2 * 𝔖.D'.siteDist x z)).le
    refine h₃.trans ?_
    rw [mul_assoc]
    exact h₄
  · refine (dataNorm_le_iff (mul_nonneg (Real.exp_pos _).le dataNorm_nonneg)).2 fun i hi b hb hbY ↦ ?_
    have h₂ := (dataNorm_le_iff (𝔖 := 𝔖) (δ := δ / 2) (E := E) (x := x) dataNorm_nonneg).1 le_rfl i hi b hb hbY
    have h₃ := mul_le_mul_of_nonneg_right (key ((S.cells i hi).centre b.2)) (norm_nonneg (E i b.1 b.2))
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (δ / 2 * 𝔖.D'.siteDist x z)).le
    refine h₃.trans ?_
    rw [mul_assoc]
    exact h₄

omit [NeZero N] in
/-- **The majorant at two sites** (Core, `eq:flow-majorant`), with a number `η ≥ 0` added. -/
theorem majorant_le_mul_exp [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {δ β η : ℝ} (hδ : 0 ≤ δ)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hη : 0 ≤ η) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (U : Config N S.size) (A : Form1 N S.size)
    (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S) (x z : Site S.size) :
    (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β * 𝔖.linkSource δ β U A E z + η ≤
      (S.L : ℝ) ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x z) *
        ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * 𝔖.linkSource δ β U A E x + η) := by
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hd := 𝔖.D'.siteDist_nonneg x z
  have hqx : 0 < 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := div_pos (𝔖.D'.spacingAt_pos x) (𝔖.D.spacingAt_pos x)
  have hqz : 0 < 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z := div_pos (𝔖.D'.spacingAt_pos z) (𝔖.D.spacingAt_pos z)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (S.L : ℝ) ^ 2 * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hT₁ : 1 ≤ T := by
    rw [hT]; exact one_le_mul_of_one_le_of_one_le hL₂ (Real.one_le_exp (by positivity))
  have h₁ : (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β ≤ T * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β := by
    have h₂ := Real.rpow_le_rpow hqz.le (𝔖.spacing_ratio_le hδ hlog hlog' x z) hβ
    rw [← hT, Real.mul_rpow (zero_le_one.trans hT₁) hqx.le] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqx.le β))
    exact (Real.rpow_le_rpow_of_exponent_le hT₁ hβ₁).trans_eq (Real.rpow_one T)
  have h₂ := 𝔖.linkSource_le_mul_exp (β := β) hδ U A E x z
  have h₃ := mul_le_mul h₁ h₂ linkSource_nonneg (by positivity)
  have hX : 0 ≤ (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * 𝔖.linkSource δ β U A E x :=
    mul_nonneg (Real.rpow_nonneg hqx.le β) linkSource_nonneg
  have h₄ : T * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) ≤ (S.L : ℝ) ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x z) := by
    rw [hT, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h₅ : 0 ≤ δ * 𝔖.D'.siteDist x z := mul_nonneg hδ hd
    linarith only [h₅]
  have h₅ := mul_le_mul_of_nonneg_right h₄ hX
  have h₆ : 1 ≤ (S.L : ℝ) ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x z) :=
    one_le_mul_of_one_le_of_one_le hL₂ (Real.one_le_exp (by positivity))
  have h₇ := mul_le_mul_of_nonneg_right h₆ hη
  linarith only [h₃, h₅, h₇]

end LocalisedSetting

end CoreLean.WilsonLoop

end

end
