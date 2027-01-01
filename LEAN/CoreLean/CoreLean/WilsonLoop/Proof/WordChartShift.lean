module

public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.StepLocalisationChart
import CoreLean.WilsonLoop.Core.ScalesShift
import CoreLean.WilsonLoop.Core.SmoothPairSpace
import CoreLean.WilsonLoop.Core.TranslatedPlaquetteTests
import CoreLean.WilsonLoop.Proof.WordGradientHolder

/-!
# The five shift bounds for the field of a full localisation chart

## Main statements

* `HolderBoundOn.of_exponent_le` lowers the Hölder exponent without changing the bound.
* `isShiftOfSize_inv_spacing_smul` gives the five numbers from three bounds in step units.
* `StepLocalisationChart.holderBoundOn_gradU_field` bounds the gradient in step units.
* `StepLocalisationChart.isLocalisationField_toLocalisationField`: the field of the chart is a
  field of the localisation expansion.
* `StepLocalisationChart.exists_isLocalisationField_with_shift` keeps the real identification
  at one and the five bounds for the same field on the full torus.

## Implementation notes

The chart uses spacing `a = sp D.T.L D.T.k n` and the step uses `r = C.spacing n`.
In both systems the fine spacing divided by the layer spacing is `L⁻ⁿ`.
In these common units the gradient of the chart field is `a²` times the gradient
of the solution increment. Returning to physical units divides the gradient by `r²`.

## References

* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`, `eq:localised-h-size`,
  `lem:word-expansion`.
* Core `lem:step-field`(i)–(ii), `eq:shift-domain`, `eq:holder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Finset Transports

variable {N m n : ℕ}

/-- Rescaling a field and the inverse spacing together scales the covariant gradient
quadratically (Core `eq:forward-difference`, [WL] `eq:localised-h-size`). -/
theorem Transports.gradU_inv_mul_spacing_smul (a z : ℂ) (U : Config N m) (A : Form1 N m) :
    gradU (z⁻¹ * a) U (z • A) = z ^ 2 • gradU a U A := by
  rw [← WilsonLoop.gradULinearMap_apply, map_smul, WilsonLoop.gradULinearMap_apply, sq, mul_smul]
  congr 1
  funext i
  rw [gradU, Dfw_mul_spacing, inv_inv]
  rfl

namespace WilsonLoop

/-- The ratios tested in Core `eq:holder` belong to `(0, 1]`. A bound at any real exponent
therefore holds at every smaller exponent, with the same constant and cells. -/
theorem HolderBoundOn.of_exponent_le {U : Config N m} {X T : Finset (Site m)} {s : ℕ}
    {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N m} {c β β' : ℝ}
    (h : HolderBoundOn U X T s cell f c β) (hβ : β' ≤ β) :
    HolderBoundOn U X T s cell f c β' := by
  intro i x y γ hx hy hγ h₀ hd hX
  have ht := h i x y γ hx hy hγ h₀ hd hX
  have hs : (0 : ℝ) < s := by exact_mod_cast h₀.trans_le hd
  have hr : 0 < (Blocks.d1 x y : ℝ) / s := div_pos (by exact_mod_cast h₀) hs
  have hc := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ht) (Real.rpow_pos_of_pos hr β)
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr ((div_le_one hs).2 (by exact_mod_cast hd)) hβ) hc)

/-- The fine spacing in units of the layer, as a scalar on complex forms
(Core `eq:spacings`, [WL] `eq:localised-h-size`). -/
theorem spacing_zero_mul_inv (S : Scales) (n : ℕ) :
    (S.spacing 0 : ℂ) * (S.spacing n : ℂ)⁻¹ = ((S.L : ℂ) ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, ← Complex.ofReal_div, S.spacing_zero_div_spacing,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Convert the three bounds in step units to the five numbers of Core `eq:shift-domain`
with zero second field, as in [WL] `eq:localised-h-size`. -/
theorem isShiftOfSize_inv_spacing_smul {S : Scales} {U : Config N S.size}
    {A : Form1 N S.size} {β ρ : ℝ} (hA : ‖A‖ ≤ ρ)
    (hK : ∀ μ ν x, ‖Dfw ((S.L : ℂ) ^ n)⁻¹ U ν (A μ) x‖ ≤ ρ)
    (hH : HolderBoundOn U univ univ (S.L ^ n) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (gradU ((S.L : ℂ) ^ n)⁻¹ U A) ρ β) :
    IsShiftOfSize S U univ n β ρ ((S.spacing n : ℂ)⁻¹ • A) 0 := by
  have hr := S.spacing_pos n
  have hρ := (norm_nonneg _).trans hA
  have hgrad := gradU_inv_mul_spacing_smul ((S.L : ℂ) ^ n)⁻¹ (S.spacing n : ℂ)⁻¹ U A
  have he : (S.spacing n : ℂ) * ((S.L : ℂ) ^ n)⁻¹ = S.spacing 0 := by
    rw [← spacing_zero_mul_inv, mul_left_comm,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), mul_one]
  rw [inv_inv, he] at hgrad
  have hz : ‖((S.spacing n : ℂ)⁻¹) ^ 2‖ = (S.spacing n ^ 2)⁻¹ := by
    rw [norm_pow, norm_inv, Complex.norm_of_nonneg hr.le, inv_pow]
  refine ⟨?_, { K_le := ?_, K_holder := ?_, ψ_le := ?_, ψ_holder := ?_, p_le := ?_ }⟩
  · intro b _
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_of_nonneg hr.le,
      mul_inv_cancel_left₀ hr.ne']
    exact (norm_le_pi_norm (A b.1) b.2).trans ((norm_le_pi_norm A b.1).trans hA)
  · intro x _ μ ν _
    change S.spacing n ^ 2 * ‖gradU _ U _ (μ, ν) x‖ ≤ ρ
    rw [hgrad, Pi.smul_apply, Pi.smul_apply, norm_smul, hz,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]
    exact hK ν μ x
  · have hh := hH.smul ((S.spacing n : ℂ)⁻¹ ^ 2)
    rw [← hgrad, hz, ← div_eq_inv_mul] at hh
    exact hh
  · intro x _ _
    simpa using hρ
  · exact HolderBoundOn.zero (div_nonneg hρ (sq_nonneg _))
  · intro b _ _
    simpa using hρ

namespace StepLocalisationChart

open Lattices SequenceAverages WalkFamilies Cubes CubeGrid

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {H : HistoryTests C G} {e R : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep e R σ} {hG : G.LieInput}
  {κ ε CH : ℝ} (D : StepLocalisationChart S hG κ)
  {s : (C.pi n hk.le).Idx → ℂ} {B : Form1 N (C.cellNum n)}

local notation "Φ" => Quad.move (S := D.T) D.U D.v
local notation "a" => sp D.T.L D.T.k n

/-- Transfer a gradient bound in Core `lem:step-field`(ii) to the step grid. The form
is multiplied by the layer spacing and the gradient by its square. -/
private theorem holderBoundOn_gradU_cast {A : Form1 N (SequenceAverages.N0 D.T)} {M β : ℝ}
    (h : HolderBoundOn (Φ).U univ univ (D.T.L ^ n)
      (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2) (gradU (PairConcrete.aC D.T) (Φ).U A)
      (M / a ^ 2) β) :
    HolderBoundOn S.background.toConfig univ univ (C.L ^ n)
      (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (gradU ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig (Form1.cast D.size_eq.symm ((a : ℂ) • A)))
      M β := by
  have ha := Lattices.sp_pos (k := D.T.k) D.T.Lpos n
  have hη : ((C.L : ℂ) ^ n)⁻¹ = (a : ℂ)⁻¹ * PairConcrete.aC D.T := by
    rw [← D.L_eq, sp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      mul_inv, mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (a0_pos D.T).ne'), mul_one]
  have hh := (h.smul ((a : ℂ) ^ 2)).cast D.size_eq.symm
  rw [norm_pow, Complex.norm_of_nonneg ha.le, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'),
    ← gradU_inv_mul_spacing_smul, ← hη, D.config, Config.cast_cast, Config.cast_rfl,
    Site.map_castEquiv_univ, show D.T.L ^ n = C.L ^ n by rw [D.L_eq]] at hh
  have heq : gradU ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig
      (Form1.cast D.size_eq.symm ((a : ℂ) • A)) = fun i x ↦
        gradU ((C.L : ℂ) ^ n)⁻¹ (S.background.toConfig.cast D.size_eq)
          ((a : ℂ) • A) i (x.cast D.size_eq) := by
    funext i x
    rw [gradU, gradU, ← Dfw_cast D.size_eq, Form1.cast_cast, Form1.cast_rfl]
  rw [heq]
  exact hh

variable (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
  (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
    Real.exp (112 * κ) * Real.sqrt N ≤ CH)

include hradius hbound in
/-- [WL] `eq:localised-h-bound` on the full torus, on the open parameter and field balls.
The input radius and constant are assumed here as in Core `lem:step-field`(i) with the
matrix projection factor `√N`. The gradient quotient is bounded by `2 CH ‖B‖` in step
units at every exponent at most the chart exponent. -/
theorem holderBoundOn_gradU_field (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) {β : ℝ}
    (hβ : β ≤ D.β) :
    HolderBoundOn S.background.toConfig univ univ (C.L ^ n)
      (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (gradU ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig (D.field s B)) (2 * (CH * ‖B‖)) β := by
  have hV : (Φ).U.IsGaugeField := by
    rw [D.config, ← GField.toConfig_cast]
    exact GField.isGaugeField_toConfig _
  refine (D.holderBoundOn_gradU_cast (A :=
    (D.solution D.cells s B).val - (D.solution D.cells s 0).val)
    (β := D.β) (M := 2 * (CH * ‖B‖)) ?_).of_exponent_le hβ
  refine holderBoundOn_Dfw_of_yNorm_le D.full.sc_eq hV ?_
  intro y
  have hy := D.yNorm_increment_le hradius hs hB y
  rw [D.full.sc_eq, Nat.sub_self, Nat.zero_sub, pow_zero, mul_one] at hy
  exact hy.trans (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg B)))

/-- The field of a full chart has the properties (b), (c) of [WL] `sec:localisation-expansion`.
The radius and constant comparisons of `eq:localised-h-bound` (including `√N` for matrices) and
the real identification (a′) on its own ball are assumed here. -/
theorem isLocalisationField_toLocalisationField (hκ : 0 < κ) (hε : 0 < ε)
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
    (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
      Real.exp (112 * κ) * Real.sqrt N ≤ CH)
    {εᵣ : ℝ} (hmove : D.RealisesBlockField εᵣ) :
    S.IsLocalisationField (Real.exp κ) ε εᵣ CH
      (D.toLocalisationField hκ hε hradius CH (D.normConst_nonneg hbound)
        fun _ _ hs hB ↦ D.norm_field_le hradius hbound hs hB) where
  paramRadius_eq := rfl
  fieldRadius_eq := rfl
  normConst_eq := rfl
  isLocal := D.isLocal_toLocalisationField
  toFun_eq_of_eqOn_stepBonds s _ _ _ _ h := D.field_eq_of_eqOn s fun d hd ↦ h d.1 d.2 hd
  norm_Dfw_le _ _ hp := D.norm_Dfw_field_le hradius hbound (mem_ball_zero_iff.1 hp.1)
    (mem_ball_zero_iff.1 hp.2)
  exists_move_eq_smul := hmove

/-- [WL] `eq:localised-h-size` for the field of this full chart. The radius and constant
comparisons of `eq:localised-h-bound` (including `√N` for matrices) and the real
identification (a′) of `sec:localisation-expansion` on its own ball are assumed here.
On the open analytic balls take any upper bound `b` on the input norm, as assumed
before `eq:localised-h-size`, and any exponent at most the chart exponent. The five
bounds in Core `eq:shift-domain` hold on the full torus with `ψ' = 0`. -/
theorem exists_isLocalisationField_with_shift (hκ : 0 < κ) (hε : 0 < ε)
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
    (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
      Real.exp (112 * κ) * Real.sqrt N ≤ CH)
    {εᵣ : ℝ} (hmove : D.RealisesBlockField εᵣ) :
    ∃ F, S.IsLocalisationField (Real.exp κ) ε εᵣ CH F ∧
      (∀ s B, F s B = D.field s B) ∧
      ∀ B : Form1 N (C.cellNum n), ‖B‖ < ε → ∀ b : ℝ, ‖B‖ ≤ b →
      ∀ s ∈ Metric.ball 0 (Real.exp κ),
        (C.spacing 0 : ℂ) • ((C.spacing n : ℂ)⁻¹ • F s B) =
          ((C.L : ℂ) ^ n)⁻¹ • F s B ∧
        ∀ β : ℝ, β ≤ D.β → IsShiftOfSize C.toScales S.background.toConfig univ n β (5 * CH * b)
          ((C.spacing n : ℂ)⁻¹ • F s B) 0 := by
  have hCH := D.normConst_nonneg hbound
  refine ⟨_, D.isLocalisationField_toLocalisationField hκ hε hradius hbound hmove,
    fun _ _ ↦ rfl, ?_⟩
  intro B hB b hb s hs
  refine ⟨by rw [smul_smul, spacing_zero_mul_inv], ?_⟩
  intro β hβ
  have hs' := mem_ball_zero_iff.mp hs
  have h₀ := mul_nonneg hCH (norm_nonneg B)
  have h₂ : 2 * (CH * ‖B‖) ≤ 5 * CH * b := by
    rw [mul_assoc 5]
    exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hb hCH) h₀ (by norm_num)
  have h₁ := (le_mul_of_one_le_left h₀ one_le_two).trans h₂
  exact isShiftOfSize_inv_spacing_smul
    ((D.norm_field_le hradius hbound hs' hB).trans h₁)
    (fun μ ν x ↦ (D.norm_Dfw_field_le hradius hbound hs' hB μ ν x).trans h₁)
    ((D.holderBoundOn_gradU_field hradius hbound hs' hB hβ).mono_const h₂)

end StepLocalisationChart

end WilsonLoop

end CoreLean
