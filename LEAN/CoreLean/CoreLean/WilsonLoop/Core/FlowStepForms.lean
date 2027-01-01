module

public import CoreLean.WilsonLoop.Core.FlowSteps
public import CoreLean.WilsonLoop.Core.AveragesNearCentre
public import CoreLean.WilsonLoop.Core.BaseCurrentUnit
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.Core.ProductLipschitz
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The two configurations of a step and their forms

The configuration `e^{isa₀𝒜}W₀` of the flow is the move of the reference field by the form of a product,
and the averages of a gauge transform of a minimiser are the transformed data (Core,
`lem:collar-flow`).

## Main statements

* `CoreLean.WilsonLoop.logForm_eq_of_eq_expU_mul`: the form of `e^{ia₀X}U` over `U` is `X`.
* `CoreLean.WilsonLoop.LocalisedSetting.logForm_expMul_move`: the form of `e^{isa₀𝒜}W₀`.
* `CoreLean.WilsonLoop.LocalisedSetting.cutConfig_eq_expMul`.
* `CoreLean.WilsonLoop.LocalisedSetting.complexAverages_eq_gauge_of_eq`.

## References

* Core `lem:collar-flow`, `lem:average`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The form over `U` of a configuration which is `e^{ia₀X}U` at a bond, with a small `X`, is `X` there. -/
theorem logForm_eq_of_eq_expU_mul {U W : Config N S.size} {μ : Fin 4} {x : Site S.size} {X : Mat}
    (h : W μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • X) * U μ x)
    (hX : S.spacing 0 * ‖X‖ < Real.log 2) : logForm U W μ x = X := by
  have hs : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (S.spacing_pos 0).ne'
  have hn : ‖(Complex.I * (S.spacing 0 : ℂ)) • X‖ < Real.log 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact hX
  rw [logForm, h, mul_inv_cancel_right, expU_val, LogM_exp hn, smul_smul, smul_smul]
  have h₁ : (S.spacing 0 : ℂ)⁻¹ * -Complex.I * (Complex.I * (S.spacing 0 : ℂ)) = 1 := by
    rw [mul_assoc, ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I, neg_neg, one_mul, inv_mul_cancel₀ hs]
  rw [h₁, one_smul]

namespace LocalisedSetting

/-- The cut-off configuration of a form is `e^{ia₀A}U` on the bonds of `Y'`. -/
theorem cutConfig_eq_expMul (𝔖 : LocalisedSetting he R he' R') (U : Config N S.size)
    (A : Form1 N S.size) :
    EqOnBondsIn 𝔖.Y (𝔖.cutConfig U A) (expMul (S.spacing 0 : ℂ) A U) := fun b hb ↦ by
  have h := mem_bondsIn.1 hb
  unfold cutConfig cutForm
  rw [expMul]
  simp only [ite_eq_left h, smul_smul]

/-- **The configuration `e^{isa₀𝒜}W₀` of the flow as a move of the reference field** (Core,
`lem:collar-flow`, `lem:link-product`): over a base with a form `𝐒₀` at most `q`, and with `|s| b‖𝒜‖ ≤ q` on
`Y'`, its form over `U` is that of the product `e^{isa₀𝒜}e^{ia₀𝐒₀}`; it is in `𝔤^c` and `b` times it is at
most `4q`. -/
theorem logForm_expMul_move [NeZero N] [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
    {hG : G.LieInput} {βd τ₀ δ m q : ℝ} {U : SupportField G 𝔖.X} {I : FlowArgument N S}
    (hbase : IsBaseRep 𝔖 hG βd τ₀ (U.extend 1).toConfig I.form I.config)
    (hsrc : 𝔖.IsFlowSource δ m U I.move I.exponent) (hq : q ≤ 1 / 256) (hτ : τ₀ ≤ q) {s : ℂ}
    (hs : ‖s‖ * m ≤ q) :
    EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig
        (logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config)))
      (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) ∧
    ∀ x ∈ 𝔖.Y, ∀ μ,
      logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) μ x ∈ G.lieC ∧
      𝔖.D'.spacingAt x *
        ‖logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) μ x‖ ≤
          4 * q := by
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hYX (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : (μ, x) ∈ bondsIn 𝔖.X :=
    innerBondsIn_subset_bondsIn _ (𝔖.mem_innerBondsIn_X hx μ)
  have hm (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
      𝔖.D'.spacingAt x * ‖(s • I.move) μ x‖ ≤ q := by
    have h := mul_le_mul_of_nonneg_left (hsrc.mul_norm_move_le hx μ) (norm_nonneg s)
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
    linarith only [h, hs]
  have hf (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt x * ‖I.form μ x‖ ≤ q :=
    ((mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hbase.unitNorm_le x hx))).trans hτ
  have hb₀ (x : Site S.size) : S.spacing 0 ≤ 𝔖.D'.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hsmall {B : Mat} {x : Site S.size} (h : 𝔖.D'.spacingAt x * ‖B‖ ≤ q) :
      S.spacing 0 * ‖B‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_right (hb₀ x) (norm_nonneg _)).trans h).trans_lt (by linarith only [hq])
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have key (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
      expMul (S.spacing 0 : ℂ) (s • I.move) I.config μ x =
        expU ((Complex.I * (S.spacing 0 : ℂ)) •
          movedForm (S.spacing 0) (s • I.move) I.form μ x) * (U.extend 1).toConfig μ x ∧
      logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) μ x =
        movedForm (S.spacing 0) (s • I.move) I.form μ x ∧
      𝔖.D'.spacingAt x * ‖movedForm (S.spacing 0) (s • I.move) I.form μ x‖ ≤ 4 * q := by
    have h₁ := hm x hx μ
    have h₂ := hf x hx μ
    have h₃ : expMul (S.spacing 0 : ℂ) (s • I.move) I.config μ x =
        expU ((Complex.I * (S.spacing 0 : ℂ)) •
          movedForm (S.spacing 0) (s • I.move) I.form μ x) * (U.extend 1).toConfig μ x := by
      change expU ((Complex.I * (S.spacing 0 : ℂ)) • (s • I.move) μ x) * I.config μ x = _
      rw [hbase.eq (μ, x) (hYX x hx μ), expU_movedForm (hsmall h₁) (hsmall h₂), mul_assoc]
      rfl
    have h₄ := mul_norm_movedForm_le (A := s • I.move) (A' := I.form) (μ := μ) (x := x)
      (hb₀ x) h₁ h₂ hq hq
    have h₅ : 𝔖.D'.spacingAt x * ‖movedForm (S.spacing 0) (s • I.move) I.form μ x‖ ≤ 4 * q := by
      linarith only [h₄]
    refine ⟨h₃, logForm_eq_of_eq_expU_mul h₃ ?_, h₅⟩
    exact ((mul_le_mul_of_nonneg_right (hb₀ x) (norm_nonneg _)).trans h₅).trans_lt
      (by linarith only [hq, hlog])
  refine ⟨fun b hb ↦ (𝔖.cutConfig_eq_expMul _ _ b hb).trans ?_, fun x hx μ ↦ ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := key b.2 (mem_bondsIn.1 hb).1 b.1
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • logForm _ _ b.1 b.2) * _ = _
    rw [h₂, h₁]
  · obtain ⟨-, h₂, h₃⟩ := key x hx μ
    rw [h₂]
    refine ⟨?_, h₃⟩
    have hn (B : Mat) : ‖((S.spacing 0 : ℝ) : ℂ) • B‖ = S.spacing 0 * ‖B‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    rw [movedForm_apply]
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ?_ ?_ ?_ ?_)
    · exact (G.lieCSubmodule hG).smul_mem _
        ((G.lieCSubmodule hG).smul_mem s (hsrc.move_mem (μ, x) (hYX x hx μ)))
    · exact (G.lieCSubmodule hG).smul_mem _ (hbase.form_mem (μ, x) (hYX x hx μ))
    · rw [hn]; exact hsmall (hm x hx μ)
    · rw [hn]; exact hsmall (hf x hx μ)

/-- **The averages of a transformed minimiser are the transformed data** (Core, `lem:average`(iii)): if
`U₁` has the averages `𝖣` on the bonds of the layers in `Y'` and `W = U₁^g` on `Y'`, then the averages of `W`
are `𝖣` transformed by the values of `g` at the points of the blocks. -/
theorem complexAverages_eq_gauge_of_eq [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
    (hcell : ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.bondCells hi b ⊆ 𝔖.Y) {U₁ W : Config N S.size} {V : ComplexData N S}
    {g : Site S.size → (Mat)ˣ}
    (hU₁ : ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.complexAverages U₁ i b.1 b.2 = V i b.1 b.2)
    (hW : EqOnBondsIn 𝔖.Y W (U₁.gauge g)) :
    ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.complexAverages W i b.1 b.2 = (V.gauge (𝔖.D'.cellGauge g)) i b.1 b.2 := by
  intro i hi b hb hbY
  have h₁ := (𝔖.D'.mem_layerBonds.1 hb).2
  have h₂ := hU₁ i hi b hb hbY
  rw [Scales.complexAverages_of_le _ hi] at h₂ ⊢
  rw [Scales.complexAverage_congr (b := b) fun d hd ↦ hW d (bondsIn_mono (hcell i hi b hb hbY) hd),
    Scales.complexAverage_gauge, ComplexData.gauge_apply_of_le _ _ hi]
  have e₁ := DomainSeq.cellGauge_centre_of_notMem g hi h₁.1
  have e₂ := DomainSeq.cellGauge_centre_of_notMem g hi h₁.2
  change g _ * S.complexAverage i hi U₁ b.1 b.2 * (g _)⁻¹ =
    𝔖.D'.cellGauge g _ * V i b.1 b.2 * (𝔖.D'.cellGauge g _)⁻¹
  rw [h₂]
  exact congrArg₂ (fun u v : (Mat)ˣ ↦ u * V i b.1 b.2 * v⁻¹) e₁.symm e₂.symm

end LocalisedSetting

end CoreLean.WilsonLoop
