module

public import CoreLean.StepKP
public import CoreLean.StepActSpace

@[expose] public section

/-! # `cor:step-kp` at the step

BALABAN_CORE.tex, `cor:step-kp`: "In the setting of Theorem `thm:fluctuation-integral`, suppose moreover that
`C₁₁ε^f ⩽ e^{-5κ}`. Then `κ ⩾ κ_vac`, and the activities `𝖧(Z)` of the theorem satisfy `eq:vacuum-activity-bound` at the new
background and, for `Z ⊂ Λ`, at the pairs of the space of (ii)". The numbers are those of `StepKP.lean`.
* `FluctStep.step_kp`. -/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies
namespace FluctStep

open Lattices SeqDom RetainedUnit RetainedSmallField Contracted Contracted.Grid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **`cor:step-kp`** (see the module documentation). -/
theorem step_kp (h5 : X.C₁₁ * 𝔫.εf ≤ Real.exp (-(5 * κ))) : 2 ^ 9 * (1 + 16 * Real.log 2) ≤ κ ∧
    (∀ Z, (scaleGrid 𝒢.S (n + 1)).Conn Z →
      ‖X.H 𝒱 Z‖ ≤ Real.exp (-(5 * κ)) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅))) ∧
    ∀ Z (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) (q : PairOn (N := N) 𝒢.S (X.gs Z)),
      ‖X.Hp 𝒱 hZ hZc q‖ ≤ Real.exp (-(5 * κ)) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  have hκ0 : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
  have e : 1 + (1 / 10 : ℝ) = 11 / 10 := by norm_num
  have key : ∀ {H : ℝ} (Z), H ≤ X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) →
      H ≤ Real.exp (-(5 * κ)) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := fun Z h =>
    StepKP.kp_bound (δL := 1 / 10) hκ0 (by norm_num) (Contracted.Grid.d_nonneg _ _) (by rw [e]; exact h) h5
  refine ⟨StepKP.kappa_vac_le.trans ((kappa_le X.hκ).2), fun Z hZ => key Z (X.background_iii 𝒱 hZ),
    fun Z hZ hZc q => key Z (X.Hp_le 𝒱 hZ hZc q)⟩

end FluctStep
end WalkFamilies
end CoreLean
