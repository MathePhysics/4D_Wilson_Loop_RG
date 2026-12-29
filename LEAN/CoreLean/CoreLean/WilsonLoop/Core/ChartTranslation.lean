module

public import CoreLean.CubeSmallField
public import CoreLean.WilsonLoop.Core.ExponentSplitting
public import CoreLean.WilsonLoop.Core.FreeDataActionOnBonds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope

/-!
# A function in an exponential chart, about a moved base point

Let `Φ` be a function of the exponents `X` in the chart `X ↦ e^{iX} W` of the gauge fields near `W`.
About the moved field `e^{iA} W` the chart is `B ↦ e^{iB} e^{iA} W = e^{iΨ(B, A)} W`, with the
function `Ψ` of Core `lem:product` on each bond, and the increment of `Φ` in this chart is

  `B ↦ Φ(Ψ(B, A)) - Φ(A)`.

Core `prop:box-denominator`, "The extension", uses it for exponents `A` with values in `𝔤^c`, at
which there is no field `e^{iA} W` with values in `G`: the expansion of the exponent about the
background is continued in the outer field with the function `Φ` at one real base field.  This file
shows that the increment is holomorphic in `(A, B)` and that a bound of the derivative of `Φ` in the
direction of one bond gives one for the increment, as `Ψ` acts on each bond by itself.

## Main definitions

* `CoreLean.GaugeGroup.chartTranslation`: the exponent `Ψ(B, A)`, bond by bond.
* `CoreLean.GaugeGroup.chartIncrement`: `B ↦ Φ(Ψ(B, A)) - Φ(A)` for the fields `B` on a set of bonds
  with values in `𝔤^c`.

## Main statements

* `CoreLean.GaugeGroup.expU_chartTranslation`: `e^{iΨ(B, A)} = e^{iB} e^{iA}`.
* `CoreLean.GaugeGroup.analyticAt_chartIncrement`: the increment is holomorphic in `(A, B)`.
* `CoreLean.GaugeGroup.norm_fderiv_chartIncrement_single_le`: the bound of the gradient.
* `CoreLean.GaugeGroup.isExponentSplitting_chartIncrement`: two functions with small gradients form
  an `IsExponentSplitting` about every `A` at which the derivative of the first vanishes.
* `CoreLean.WilsonLoop.chartIncrement_toLieC`: at real fields it is the increment about `e^{iA} W`.

## Implementation notes

The constant `9` is that of upstream's Lipschitz bound `CubeSmallField.psi_lip9` of `Ψ` on the
matrices of norm at most `1/32`.

## References

* Core, `prop:box-denominator` ("The exponent", "The extension"), `lem:product`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace GaugeGroup

open RetainedVariational

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {ι : Type*}

/-- **The exponent of `e^{iB} e^{iA}`**, bond by bond: `Ψ(B, A)` with the function `Ψ` of Core
`lem:product`. -/
def chartTranslation (A B : ι → Mat) : ι → Mat := fun i ↦ psi (B i) (A i)

theorem chartTranslation_apply (A B : ι → Mat) (i : ι) :
    chartTranslation A B i = psi (B i) (A i) :=
  rfl

variable [Fintype ι] {A B : ι → Matrix (Fin N) (Fin N) ℂ} {a ρ r : ℝ}

private theorem norm_add_norm_lt (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) (i : ι) :
    ‖B i‖ + ‖A i‖ < 1 / 10 := by
  linarith [norm_le_pi_norm A i, norm_le_pi_norm B i]

/-- `e^{iΨ(B, A)} = e^{iB} e^{iA}`. -/
theorem expU_chartTranslation (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) (i : ι) :
    expU (Complex.I • chartTranslation A B i) =
      expU (Complex.I • B i) * expU (Complex.I • A i) := by
  refine Units.ext ?_
  rw [Units.val_mul, expU_val, expU_val, expU_val]
  exact exp_I_psi (by linarith [norm_add_norm_lt hA hB i, log_two_gt_eighth])

/-- `Ψ(0, A) = A`. -/
theorem chartTranslation_zero (hA : ‖A‖ ≤ 1 / 32) : chartTranslation A 0 = A :=
  funext fun i ↦ psi_zero_left (by linarith [norm_le_pi_norm A i])

theorem norm_chartTranslation_le (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) :
    ‖chartTranslation A B‖ ≤ 9 * ‖B‖ + ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (CubeSmallField.norm_psi_le9 ((norm_le_pi_norm B i).trans hB)
      ((norm_le_pi_norm A i).trans hA)).trans (by
        linarith [norm_le_pi_norm A i, norm_le_pi_norm B i])

/-- The exponent of the product of two fields with values in `G^c` has values in `𝔤^c`. -/
theorem chartTranslation_mem_rowPolydiscC (hG : G.LieInput) (hA : A ∈ rowPolydiscC G ι a)
    (hB : B ∈ rowPolydiscC G ι ρ) (ha : a ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + a ≤ r) :
    chartTranslation A B ∈ rowPolydiscC G ι r :=
  ⟨fun i ↦ psi_mem hG (hB.1 i) (hA.1 i)
    (norm_add_norm_lt (hA.2.trans ha) (hB.2.trans hρ) i),
    (norm_chartTranslation_le (hA.2.trans ha) (hB.2.trans hρ)).trans
      (by linarith [hA.2, hB.2])⟩

/-- The exponent of the product of two fields with values in `G` has values in `𝔤`. -/
theorem chartTranslation_mem_rowPolydisc (hG : IsClosed G.mats) (hA : A ∈ rowPolydisc G ι a)
    (hB : B ∈ rowPolydisc G ι ρ) (ha : a ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + a ≤ r) :
    chartTranslation A B ∈ rowPolydisc G ι r :=
  ⟨fun i ↦ RetainedUnit.psi_mem_lie_ball hG (hB.1 i) (hA.1 i)
    (by linarith [norm_add_norm_lt (hA.2.trans ha) (hB.2.trans hρ) i, log_two_gt_eighth]),
    (norm_chartTranslation_le (hA.2.trans ha) (hB.2.trans hρ)).trans
      (by linarith [hA.2, hB.2])⟩

/-- The exponent is holomorphic in both fields. -/
theorem analyticAt_chartTranslation (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) :
    AnalyticAt ℂ (fun p : (ι → Mat) × (ι → Mat) ↦ chartTranslation p.1 p.2) (A, B) := by
  refine analyticAt_pi_iff.2 fun i ↦ ?_
  have h₁ : AnalyticAt ℂ (fun p : (ι → Mat) × (ι → Mat) ↦ p.1 i) (A, B) :=
    analyticAt_pi_iff.1 analyticAt_fst i
  have h₂ : AnalyticAt ℂ (fun p : (ι → Mat) × (ι → Mat) ↦ p.2 i) (A, B) :=
    analyticAt_pi_iff.1 analyticAt_snd i
  exact AnalyticAt.comp (g := fun w : Mat × Mat ↦ psi w.1 w.2)
    (f := fun p : (ι → Mat) × (ι → Mat) ↦ (p.2 i, p.1 i))
    (analyticOnNhd_psi (B i, A i)
      (by simpa using (norm_add_norm_lt hA hB i).trans (by linarith [log_two_gt_eighth])))
    (h₂.prod h₁)

theorem differentiableAt_chartTranslation (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) :
    DifferentiableAt ℂ (chartTranslation A) B :=
  ((analyticAt_chartTranslation hA hB).comp (f := fun B' ↦ (A, B'))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

/-- The derivative of the exponent acts on each bond by itself. -/
private theorem fderiv_chartTranslation_apply (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32)
    (X : ι → Mat) (i : ι) :
    fderiv ℂ (chartTranslation A) B X i = fderiv ℂ (fun Y ↦ psi Y (A i)) (B i) (X i) ∧
      DifferentiableAt ℂ (fun Y ↦ psi Y (A i)) (B i) := by
  have hd : DifferentiableAt ℂ (fun Y ↦ psi Y (A i)) (B i) :=
    (AnalyticAt.comp (g := fun w : Mat × Mat ↦ psi w.1 w.2) (f := fun Y ↦ (Y, A i))
      (analyticOnNhd_psi (B i, A i)
        (by simpa using (norm_add_norm_lt hA hB i).trans (by linarith [log_two_gt_eighth])))
      (analyticAt_id.prod analyticAt_const)).differentiableAt
  refine ⟨?_, hd⟩
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ Mat) i
  have h₁ := p.hasFDerivAt.comp B (differentiableAt_chartTranslation hA hB).hasFDerivAt
  have h₂ := HasFDerivAt.comp B (f := p) (g := fun Y ↦ psi Y (A i)) hd.hasFDerivAt p.hasFDerivAt
  exact congrArg (· X) (h₁.unique h₂)

/-- The derivative of the exponent in the direction of the fields on one bond is on this bond. -/
theorem fderiv_chartTranslation_eq_zero (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ ≤ 1 / 32) {X : ι → Mat}
    {i : ι} (hX : X i = 0) : fderiv ℂ (chartTranslation A) B X i = 0 := by
  rw [(fderiv_chartTranslation_apply hA hB X i).1, hX, map_zero]

theorem norm_fderiv_chartTranslation_apply_le (hA : ‖A‖ ≤ 1 / 32) (hB : ‖B‖ < 1 / 32)
    (X : ι → Mat) (i : ι) : ‖fderiv ℂ (chartTranslation A) B X i‖ ≤ 9 * ‖X i‖ := by
  obtain ⟨h, hd⟩ := fderiv_chartTranslation_apply hA hB.le X i
  rw [h]
  refine ContinuousLinearMap.le_of_opNorm_le _ (hd.hasFDerivAt.le_of_lip' (by norm_num) ?_) _
  have hBi : ‖B i‖ < 1 / 32 := (norm_le_pi_norm B i).trans_lt hB
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hBi] with Y hY
  simpa using CubeSmallField.psi_lip9 hBi.le ((norm_le_pi_norm A i).trans hA) hY.le
    ((norm_le_pi_norm A i).trans hA)

theorem fderiv_chartTranslation_mem_lieC (hG : G.LieInput) (hA : ‖A‖ ≤ 1 / 32)
    (hB : ‖B‖ < 1 / 32) (hAC : ∀ i, A i ∈ G.lieC) (hBC : ∀ i, B i ∈ G.lieC) {X : ι → Mat}
    (hX : ∀ i, X i ∈ G.lieC) (i : ι) : fderiv ℂ (chartTranslation A) B X i ∈ G.lieC := by
  rw [(fderiv_chartTranslation_apply hA hB.le X i).1]
  refine fderiv_apply_mem_of_eventually_ofReal_smul_mem
    (S := (G.lieCSubmodule hG).restrictScalars ℝ) (Submodule.isClosed_of_finiteDimensional _) _ ?_
  have hBi : ‖B i‖ < 1 / 32 := (norm_le_pi_norm B i).trans_lt hB
  have hc : ContinuousAt (fun t : ℝ ↦ ‖B i + (t : ℂ) • X i‖) 0 := by fun_prop
  filter_upwards [hc.eventually_lt_const (by simpa using hBi)] with t ht
  exact psi_mem hG ((G.lieCSubmodule hG).add_mem (hBC i) ((G.lieCSubmodule hG).smul_mem _ (hX i)))
    (hAC i) (by linarith [norm_le_pi_norm A i])

/-! ### The increment of a function -/

variable (hG : G.LieInput) {s : Finset ι} {Φ : (ι → Matrix (Fin N) (Fin N) ℂ) → ℂ}

/-- **The increment of `Φ` about the moved base point**: `B ↦ Φ(Ψ(B, A)) - Φ(A)`, for the fields `B`
on the bonds of `s` with values in `𝔤^c` (Core `prop:box-denominator`, "The extension"). -/
def chartIncrement (s : Finset ι) (Φ : (ι → Mat) → ℂ) (A : ι → Mat) (B : ↥s → G.lieCSubmodule hG) :
    ℂ :=
  Φ (chartTranslation A (extendLieC hG s B)) - Φ A

variable {hG} {B : ↥s → G.lieCSubmodule hG}

theorem chartIncrement_zero (hA : ‖A‖ ≤ 1 / 32) : chartIncrement hG s Φ A 0 = 0 := by
  rw [chartIncrement, map_zero, chartTranslation_zero hA, sub_self]

section Holomorphic

variable (hΦ : AnalyticOnNhd ℂ Φ (rowPolydiscC G ι r)) (hA : A ∈ rowPolydiscC G ι a)
  (ha : a ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + a ≤ r) (hB : ‖B‖ ≤ ρ)
include hΦ hA ha hρ hr hB

/-- **The increment is holomorphic in the base point and the field.** -/
theorem analyticAt_chartIncrement :
    AnalyticAt ℂ (fun p : (ι → Mat) × (↥s → G.lieCSubmodule hG) ↦ chartIncrement hG s Φ p.1 p.2)
      (A, B) := by
  have hB' := extendLieC_mem_rowPolydiscC (s := s) hB
  have hρ₀ := (norm_nonneg B).trans hB
  have h : AnalyticAt ℂ (fun p : (ι → Mat) × (↥s → G.lieCSubmodule hG) ↦
      chartTranslation p.1 (extendLieC hG s p.2)) (A, B) :=
    AnalyticAt.comp (g := fun p : (ι → Mat) × (ι → Mat) ↦ chartTranslation p.1 p.2)
      (f := fun p : (ι → Mat) × (↥s → G.lieCSubmodule hG) ↦ (p.1, extendLieC hG s p.2))
      (analyticAt_chartTranslation (hA.2.trans ha) (hB'.2.trans hρ))
      (analyticAt_fst.prod (((extendLieC hG s).analyticAt _).comp analyticAt_snd))
  have h₀ : AnalyticAt ℂ (fun p : (ι → Mat) × (↥s → G.lieCSubmodule hG) ↦ Φ p.1) (A, B) :=
    AnalyticAt.comp_of_eq (hΦ A ⟨hA.1, hA.2.trans (by linarith)⟩) analyticAt_fst rfl
  exact (AnalyticAt.comp_of_eq (hΦ _ (chartTranslation_mem_rowPolydiscC hG hA hB' ha hρ hr))
    h rfl).sub h₀

theorem analyticAt_chartIncrement_right : AnalyticAt ℂ (chartIncrement hG s Φ A) B :=
  (analyticAt_chartIncrement hΦ hA ha hρ hr hB).comp (f := fun B' ↦ (A, B'))
    (analyticAt_const.prod analyticAt_id)

omit hρ hr hB in
/-- The derivative of the increment at `B = 0` is holomorphic in the base point. -/
theorem analyticAt_fderiv_chartIncrement_zero (hr₀ : a ≤ r) :
    AnalyticAt ℂ (fun A ↦ fderiv ℂ (chartIncrement hG s Φ A) 0) A := by
  let F (p : (ι → Mat) × (↥s → G.lieCSubmodule hG)) : ℂ := chartIncrement hG s Φ p.1 p.2
  have hF : AnalyticAt ℂ F (A, 0) :=
    analyticAt_chartIncrement (ρ := 0) hΦ hA ha (by norm_num) (by simpa using hr₀) norm_zero.le
  have hin : AnalyticAt ℂ (fun A' : ι → Mat ↦ (A', (0 : ↥s → G.lieCSubmodule hG))) A :=
    analyticAt_id.prod analyticAt_const
  let L := (ContinuousLinearMap.compL ℂ (↥s → G.lieCSubmodule hG)
    ((ι → Mat) × (↥s → G.lieCSubmodule hG)) ℂ).flip (ContinuousLinearMap.inr ℂ _ _)
  refine ((L.analyticAt _).comp (hF.fderiv.comp_of_eq hin rfl)).congr ?_
  filter_upwards [hin.continuousAt.eventually hF.eventually_analyticAt] with A' hA'
  exact (hA'.differentiableAt.hasFDerivAt.comp (0 : ↥s → G.lieCSubmodule hG)
    (hasFDerivAt_prodMk_right A' 0)).fderiv.symm

/-- **The gradient of the increment**: if the derivative of `Φ` at `X` in the direction of the
fields on the bond `b` is at most `C (α + ‖X‖)`, that of the increment about `A` at `B` is at most
`81 C (α + a + ‖B‖)`. -/
theorem norm_fderiv_chartIncrement_single_le [DecidableEq ι] {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (b : ↥s) (hρ' : ρ < 1 / 32)
    (h : ∀ X ∈ rowPolydiscC G ι r, ∀ Y : ι → Mat, (∀ b', Y b' ∈ G.lieC) →
      (∀ b' ≠ b.1, Y b' = 0) → ‖fderiv ℂ Φ X Y‖ ≤ C * (α + ‖X‖) * ‖Y b‖)
    (w : G.lieCSubmodule hG) :
    ‖fderiv ℂ (chartIncrement hG s Φ A) B (Pi.single b w)‖ ≤ 81 * C * (α + a + ‖B‖) * ‖w‖ := by
  have hB' := extendLieC_mem_rowPolydiscC (s := s) hB
  have hX := chartTranslation_mem_rowPolydiscC hG hA hB' ha hρ hr
  have hA₁ := hA.2.trans ha
  have ha₀ := (norm_nonneg A).trans hA.2
  have hB₁ := hB'.2.trans_lt hρ'
  have hd := (hΦ _ hX).differentiableAt.hasFDerivAt.comp _
    (differentiableAt_chartTranslation hA₁ hB₁.le).hasFDerivAt
  change ‖fderiv ℂ (fun B ↦ Φ (chartTranslation A (extendLieC hG s B)) - Φ A) B _‖ ≤ _
  rw [fderiv_sub_const]
  refine norm_fderiv_comp_extendLieC_single_le_of_forall
    (Φ := fun Y ↦ Φ (chartTranslation A Y)) hd.differentiableAt b (fun Y hY hYb ↦ ?_) w
  rw [show fderiv ℂ (fun Y ↦ Φ (chartTranslation A Y)) (extendLieC hG s B) = _ from hd.fderiv,
    ContinuousLinearMap.comp_apply]
  refine (h _ hX _ (fderiv_chartTranslation_mem_lieC hG hA₁ hB₁ hA.1 hB'.1 hY)
    fun b' hb' ↦ fderiv_chartTranslation_eq_zero hA₁ hB₁.le (hYb b' hb')).trans ?_
  have h₁ : ‖chartTranslation A (extendLieC hG s B)‖ ≤ 9 * ‖B‖ + a :=
    (norm_chartTranslation_le hA₁ hB₁.le).trans (by linarith [norm_extendLieC_le B, hA.2])
  calc C * (α + ‖chartTranslation A (extendLieC hG s B)‖) * _
      ≤ C * (9 * (α + a + ‖B‖)) * (9 * ‖Y b‖) := by
        gcongr
        · linarith
        · exact norm_fderiv_chartTranslation_apply_le hA₁ hB₁ Y b
    _ = 81 * C * (α + a + ‖B‖) * ‖Y b‖ := by ring

end Holomorphic

/-- The increment is holomorphic in `(x, B)` along a base point `A = E(x)` which is holomorphic in
`x`. -/
theorem differentiableOn_chartIncrement_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : F → ι → Mat} {D : Set F} (hΦ : AnalyticOnNhd ℂ Φ (rowPolydiscC G ι r))
    (hE : ∀ x ∈ D, DifferentiableAt ℂ E x) (hED : ∀ x ∈ D, E x ∈ rowPolydiscC G ι a)
    (ha : a ≤ 1 / 32) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + a ≤ r) :
    DifferentiableOn ℂ (Function.uncurry fun x ↦ chartIncrement hG s Φ (E x))
      (D ×ˢ Metric.ball 0 ρ) := by
  rintro ⟨x, B⟩ ⟨hx, hB⟩
  exact ((analyticAt_chartIncrement hΦ (hED x hx) ha hρ hr
    (mem_ball_zero_iff.1 hB).le).differentiableAt.comp
      (f := fun p : F × (↥s → G.lieCSubmodule hG) ↦ (E p.1, p.2)) (x, B)
      (((hE x hx).comp (x, B) differentiableAt_fst).prodMk
        differentiableAt_snd)).differentiableWithinAt

/-- **The splitting of the exponent about a moved base point** (Core `prop:box-denominator`, "The
exponent" and "The extension"): let `Φ` and `Ψ` be holomorphic on the polydiscs of radius `r` and
`r'`, with derivatives of size `α + ‖X‖` and `α' + ‖X‖` in the direction of the fields on one bond
of `s`, that of `Ψ` with the factor `κ`.  About an exponent `A` with `‖A‖ ≤ a` at which the
derivative of the increment of `Φ` vanishes, the increments form an `IsExponentSplitting` on the
polydisc of radius `ρ`, with the size `max α α' + a`. -/
theorem isExponentSplitting_chartIncrement [DecidableEq ι] {Ψ : (ι → Mat) → ℂ}
    {r' α α' C_G C₀ κ : ℝ}
    (hΦ : AnalyticOnNhd ℂ Φ (rowPolydiscC G ι r)) (hΨ : AnalyticOnNhd ℂ Ψ (rowPolydiscC G ι r'))
    (hA : A ∈ rowPolydiscC G ι a) (ha : a ≤ 1 / 32) (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 32)
    (hr : 9 * ρ + a ≤ r) (hr' : 9 * ρ + a ≤ r') (hα : 0 ≤ α) (hC_G : 0 ≤ C_G)
    (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hdΦ : ∀ X ∈ rowPolydiscC G ι r, ∀ b ∈ s, ∀ Y : ι → Mat, (∀ b', Y b' ∈ G.lieC) →
      (∀ b' ≠ b, Y b' = 0) → ‖fderiv ℂ Φ X Y‖ ≤ C_G * (α + ‖X‖) * ‖Y b‖)
    (hdΨ : ∀ X ∈ rowPolydiscC G ι r', ∀ b ∈ s, ∀ Y : ι → Mat, (∀ b', Y b' ∈ G.lieC) →
      (∀ b' ≠ b, Y b' = 0) → ‖fderiv ℂ Ψ X Y‖ ≤ C₀ * (α' + ‖X‖) * κ * ‖Y b‖)
    (h₀ : fderiv ℂ (chartIncrement hG s Φ A) 0 = 0) :
    WilsonLoop.IsExponentSplitting (chartIncrement hG s Φ A) (chartIncrement hG s Ψ A) ρ
      (max α α' + a) (81 * C_G) (81 * C₀) κ where
  radius_pos := hρ₀
  size_nonneg := add_nonneg (hα.trans (le_max_left _ _)) ((norm_nonneg A).trans hA.2)
  left_nonneg := by positivity
  right_nonneg := by positivity
  factor_nonneg := hκ
  analytic_left _ hB := analyticAt_chartIncrement_right hΦ hA ha hρ.le hr
    (mem_closedBall_zero_iff.1 hB)
  analytic_right _ hB := analyticAt_chartIncrement_right hΨ hA ha hρ.le hr'
    (mem_closedBall_zero_iff.1 hB)
  apply_zero_left := chartIncrement_zero (hA.2.trans ha)
  apply_zero_right := chartIncrement_zero (hA.2.trans ha)
  norm_fderiv_left_le _ hB b w := norm_fderiv_chartIncrement_single_le hΦ hA ha hρ.le hr hB hC_G
    (hα.trans (le_max_left α α')) b hρ (fun X hX Y hY hYb ↦ (hdΦ X hX b b.2 Y hY hYb).trans
      (by gcongr; exact le_max_left _ _)) w
  norm_fderiv_right_le _ hB b w := (norm_fderiv_chartIncrement_single_le hΨ hA ha hρ.le hr' hB
    (mul_nonneg hC₀ hκ) (hα.trans (le_max_left α α')) b hρ (fun X hX Y hY hYb ↦ by
      rw [mul_right_comm C₀ κ]
      exact (hdΨ X hX b b.2 Y hY hYb).trans (by gcongr; exact le_max_right _ _)) w).trans_eq
        (by ring)
  fderiv_left_zero := h₀

end GaugeGroup

namespace WilsonLoop

open GaugeGroup RetainedVariational

/-- **The increment at real fields**: let `Φ(X) = f(e^{iX} W) - f(W)` at the `X` with values in `𝔤`
and `‖X‖ ≤ r`, and `W' = e^{iA} W` with `A` with values in `𝔤`.  Then the increment about `A` at the
`B` on `s` with values in `𝔤` is that of `f` about `W'`, `f(e^{iB} W') - f(W')`. -/
theorem chartIncrement_toLieC {hG : G.LieInput} (hGc : IsClosed G.mats) {n : ℕ} [NeZero n]
    {s : Finset (Fin 4 × Site n)} {f : GField G n → ℂ} {W W' : GField G n} {a ρ r : ℝ}
    {Φ : (Fin 4 × Site n → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (h : ∀ X ∈ rowPolydisc G _ r, ∀ V : GField G n,
      (∀ b, (V b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • X b) * W b.1 b.2) →
        Φ X = f V - f W)
    {A : Fin 4 × Site n → Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ rowPolydisc G _ a)
    (hW' : ∀ b, (W' b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      expU (Complex.I • A b) * W b.1 b.2)
    (ha : a ≤ 1 / 32) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + a ≤ r)
    {B : ↥s → LieSpace hG} (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ ρ) :
    chartIncrement hG s Φ A (fun b ↦ LieSpace.toLieC hG (B b)) =
      f (expField hG W' (Function.extend Subtype.val B 0)) - f W' := by
  have hB' := extendLieC_toLieC_mem_rowPolydisc hρ₀ hB
  rw [chartIncrement, h _ (chartTranslation_mem_rowPolydisc hGc hA hB' ha hρ hr)
      (expField hG W' (Function.extend Subtype.val B 0)) fun b ↦ ?_,
    h A ⟨hA.1, hA.2.trans (by linarith)⟩ W' hW', sub_sub_sub_cancel_right]
  rw [coe_expField_extend, hW', expU_chartTranslation (hA.2.trans ha) (hB'.2.trans hρ), mul_assoc]

end WilsonLoop

end CoreLean
