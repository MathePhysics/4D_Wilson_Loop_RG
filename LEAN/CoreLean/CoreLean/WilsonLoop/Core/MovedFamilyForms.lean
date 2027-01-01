module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.MovedFamilies
import CoreLean.HessianExpansion
import CoreLean.LAStepTop
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.CurvatureIncrement
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.MovedFamilyInterface

/-!
# The forms of the moved pairs

The forms `𝔰^m` of Supplement `eq:moved-forms` differ from the forms `𝔰` of the base by the
increment of the Core step "the second entry" (`K' = D_V B` and the current `p'`) and by the
nonlinear curvature increment `(Θ, 0, -D*_UΘ)`. Their difference has the five numbers at most
`C'₂₂ρ`, with `C'₂₂ = C₂₂ + 2⁹√N` (`movedFormsConstant`).

The estimates of the Core are stated for the pair of the restrictions to `Y`, whose configurations
are extended by `1` and whose fields are extended by `0`. The five numbers read their data on `Y`
only (`DivergenceFormsOn.congr_on`), so they hold for the configurations of the torus.

## Main statements

* `PairConditions.mono_plaq`: the conditions (i)–(iii) of a pair grow with `α₀`.
* `PairConditions.divergenceFormsOn_D1`: the increment `J(e^{ia₀B}𝐔) - J(𝐔)` of the second entry
  has the forms `(D_𝐔 B, 0, p')`, with the five numbers at most `C₂₂ρ`.
* `BaseForms.hasCurvatureMoveBound_of_pairConditions`: the five numbers of `𝔰^m - 𝔰` are at
  most `C'₂₂ρ` when the base satisfies the conditions (i)–(iii) with the second entry `0`.

## References

Supplement `lem:moved-families`, `eq:moved-forms`. Core `prop:space-stability` (the second
entry), `def:pair-space`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace RetainedSmallField

variable [NeZero N] {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ}
  {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S Y}
  {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ}

/-- **The conditions (i)–(iii) of a pair grow with `α₀`**, the bound of the plaquettes and of
the gauges of the boxes (Core `def:pair-space`). -/
theorem PairConditions.mono_plaq (h : PairConditions Q j Y α₀ α₁ γ₀ q U A') {α₀' : ℝ}
    (hα : α₀ ≤ α₀') : PairConditions Q j Y α₀' α₁ γ₀ q U A' :=
  { h with
    real_plaq := fun μ ν x hne hP ↦ (h.real_plaq μ ν x hne hP).trans
      (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
    real_boxes := fun b hb ↦ (h.real_boxes b hb).mono
      (boxBound_mono S j b (mul_le_mul_of_nonneg_left hα (zero_le_one.trans Q.one_le_Br)))
    plaq_bound := fun μ ν x hne hP ↦ (h.plaq_bound μ ν x hne hP).trans
      (mul_le_mul_of_nonneg_right hα (sq_nonneg _)) }

/-- **The increment of the second entry, with the two-form `D_𝐔 B`** (Core `prop:space-stability`,
"The second entry", for `ψ' = 0`): for a pair with the conditions (i)–(iii) and the second entry of
the size `0`, with the configuration `𝐔` and the real part `U`, and a field `B` with values in
`𝔤^c` whose three numbers are at most `ρ`, the current `J(e^{ia₀B}𝐔) - J(𝐔)` has the forms
`(D_𝐔 B, 0, p')`, `p' = J(e^{ia₀B}𝐔) - J(𝐔) - D^*_U D_𝐔 B`, with the five numbers at most
`C₂₂ρ`. -/
theorem PairConditions.divergenceFormsOn_D1 (hq : PairConditions Q j Y α₀ α₁ 0 q U A')
    (hComplex : G.carrier ≤ G.complexified) (hjk : j ≤ S.k)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) {B : Form1 N (SequenceAverages.N0 S)}
    (hBm : ∀ μ x, B μ x ∈ G.lieC)
    (hB : FieldBounds S Y j (supportedConfigValue S (fineSet S Y) U) Q.βd ρ B) :
    DivergenceFormsOn S hG Q.βd Y (supportedConfigValue S (fineSet S Y) U) j
      (spaceStabilityC22 N * ρ)
      (current (aC S) hG (expMul (aC S) B (pairConfig S q)) - current (aC S) hG (pairConfig S q))
      (D1 (aC S) (pairConfig S q) B) 0
      (current (aC S) hG (expMul (aC S) B (pairConfig S q)) -
        current (aC S) hG (pairConfig S q) -
        Ds2 (aC S) (supportedConfigValue S (fineSet S Y) U) (D1 (aC S) (pairConfig S q) B)) := by
  -- The bound of the plaquettes may be taken nonnegative.
  have hq' := hq.mono_plaq (le_max_left α₀ 0)
  have hsm' : Real.sqrt N * max α₀ 0 ≤ 1 / 512 := by
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
    exact max_le hsm (by norm_num)
  have hV := pairConfig_complexified S hG hComplex hq
  have hU (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      supportedConfigValue S (fineSet S Y) U μ x ∈ G.complexified :=
    hComplex (supportedConfigValue_isGField S G _ U hq.real_mem μ x)
  have hK := D1_mem (aC S) hG hV hBm
  have hC : 3 * ρ ≤ spaceStabilityC22 N * ρ :=
    mul_le_mul_of_nonneg_right (by linarith only [ten_le_spaceStabilityC22 (N := N)]) hρ
  have hC₀ : 0 ≤ spaceStabilityC22 N * ρ := mul_nonneg spaceStabilityC22_pos.le hρ
  have hKs := Kprime_sup S hG hq B hB.sup hB.grad hα₁
  have hp₀ : sp S.L S.k j ^ 3 * supInteriorOn S Y (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Lattices.sp_pos S.Lpos j).le 3)
      ((supOn_le_iff le_rfl).2 fun _ _ ↦ norm_zero.le)
  have hp := pprime_sup S hG hComplex hq' 0 hp₀ B hBm 0 hB.sup hB.grad
    (by rwa [sup0On_zero, mul_zero]) hKs (le_max_right _ _) hsm' hα₁ hρs
  have hpe : pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S Y) U) 0 B 0 =
      current (aC S) hG (expMul (aC S) B (pairConfig S q)) - current (aC S) hG (pairConfig S q) -
        Ds2 (aC S) (supportedConfigValue S (fineSet S Y) U) (D1 (aC S) (pairConfig S q) B) := by
    funext μ x
    simp only [pMoved, Fcur, D0_zero, Pi.zero_apply, Pi.sub_apply]
    abel
  rw [hpe] at hp
  exact
    { K_mem := fun μ ν x _ _ ↦ hK μ ν x
      ψ_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      p_mem := fun μ x _ ↦ (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
        (current_mem (aC S) hG (expMul_mem (aC S) hG hV hBm) μ x) (current_mem (aC S) hG hV μ x))
        (Ds2_mem (aC S) hG hU hK μ x)
      eq := fun μ x _ ↦ by
        simp only [D0_zero, Pi.zero_apply, Pi.sub_apply]
        abel
      K_sup := hKs.trans hC
      K_holder := (Kprime_holder S hG hjk hq' B hB.sup hB.grad hB.holder (le_max_right _ _) hsm'
        hα₁).trans hC
      ψ_sup := by rwa [sup0On_zero, mul_zero]
      ψ_holder := by rwa [holder0On_zero, mul_zero]
      p_sup := hp.trans (by
        rw [zero_add]
        refine mul_le_mul_of_nonneg_right ?_ hρ
        unfold spaceStabilityC22
        linarith only [Nat.cast_nonneg (α := ℝ) N])
      K_skew := fun μ ν x _ _ ↦ congrFun (D1_antisymm (aC S) _ B μ ν) x }

end RetainedSmallField

namespace WilsonLoop

section Increments

variable {S : SeqDom} (hG : G.LieInput) (F : BaseForms N S)
  (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S))

/-- The first form of `𝔰^m - 𝔰` is the increment of the curvature (Supplement
`eq:moved-forms`). -/
theorem BaseForms.curvatureMove_K_sub : (F.curvatureMove hG U B).K - F.K =
    curv (aC S) hG (expMul (aC S) B (F.cfg U)) - curv (aC S) hG (F.cfg U) :=
  add_sub_cancel_left _ _

/-- The form `ψ` does not change in Supplement `eq:moved-forms`. -/
theorem BaseForms.curvatureMove_ψ_sub : (F.curvatureMove hG U B).ψ - F.ψ = 0 :=
  sub_self _

/-- The last form of `𝔰^m - 𝔰` is the increment of the current without the divergence of the
increment of the curvature at the real base (Supplement `eq:moved-forms`). -/
theorem BaseForms.curvatureMove_p_sub : (F.curvatureMove hG U B).p - F.p =
    current (aC S) hG (expMul (aC S) B (F.cfg U)) - current (aC S) hG (F.cfg U) -
      Ds2 (aC S) U (curv (aC S) hG (expMul (aC S) B (F.cfg U)) - curv (aC S) hG (F.cfg U)) := by
  simp only [curvatureMove]
  abel

end Increments

/-- **The five numbers of `𝔰^m - 𝔰` are at most `C'₂₂ρ`** (Supplement `lem:moved-families`,
second step), from the conditions (i)–(iii) of the base with the second entry `0`, for the
exponent `Q.βd` (apply it to `Q.withExponent β_b` for the real points). -/
theorem BaseForms.hasCurvatureMoveBound_of_pairConditions [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {S : SeqDom} (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ}
    (hjk : j ≤ S.k) {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} (F : BaseForms N S)
    (U : Config N (SequenceAverages.N0 S))
    (hq : PairConditions Q j Y α₀ α₁ 0 (restrictPair S Y (F.cfg U) 0)
      (restrictSupport S (fineSet S Y) U) (restrictForm S Y F.A))
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) (B : Form1 N (SequenceAverages.N0 S))
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds S Y j U Q.βd ρ B) :
    F.HasCurvatureMoveBound hG Y j U Q.βd ρ B := by
  -- The Core works with the restrictions to `Y`, extended by `1` and by `0`.
  set q := restrictPair S Y (F.cfg U) 0
  set U' := supportedConfigValue S (fineSet S Y) (restrictSupport S (fineSet S Y) U)
  set B' := formValue S Y (restrictForm S Y B)
  have hU (μ x) (hx : x ∈ bondsOf (fineSet S Y) μ) : U' μ x = U μ x :=
    support_config_value_on S _ U μ x hx
  have hV (μ x) (hx : x ∈ bondsOf (fineSet S Y) μ) : F.cfg U μ x = pairConfig S q μ x :=
    (support_config_value_on S _ (F.cfg U) μ x hx).symm
  have hB' (μ x) (hx : x ∈ bondsOf (fineSet S Y) μ) : B' μ x = B μ x :=
    formValue_on S (restrictForm S Y B) (μ := μ) (x := x) hx
  have hW (μ x) (hx : x ∈ bondsOf (fineSet S Y) μ) :
      expMul (aC S) B (F.cfg U) μ x = expMul (aC S) B' (pairConfig S q) μ x := by
    simp only [expMul, hV μ x hx, hB' μ x hx]
  have hBm' (μ x) : B' μ x ∈ G.lieC := by
    by_cases hx : x ∈ bondsOf (fineSet S Y) μ
    · exact hB' μ x hx ▸ hBm μ x hx
    · have h₀ : B' μ x = 0 := dite_eq_right hx
      exact h₀ ▸ (G.lieCSubmodule hG).zero_mem
  have hBB := hB.congr_on hjk hU hB'
  have hρ₁ : 48 * ρ ≤ 1 := by
    have h₁ : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := N))
    linarith only [hρs, hρ, mul_le_mul_of_nonneg_right h₁ hρ]
  -- The full current difference as `(D_V B, 0, p')` (only the two-form `D_V B` is linearised)
  -- and the nonlinear part `(Θ, 0, -D*_UΘ)`.
  have h := (hq.divergenceFormsOn_D1 G.carrier_le_complexified hjk hsm hα₁ hρ hρs hBm' hBB).add
    (curvatureIncrement_bound hG hjk hq hsm hα₁ ⟨Q.βd_pos, Q.βd_lt_one⟩ hρ₁
      B' (fun μ x _ ↦ hBm' μ x) hBB)
  rw [← add_mul] at h
  -- The increments of the forms are read on `Y`.
  have hJ (μ x) (hI : IsInteriorBond S (fineSet S Y) μ x) :
      (current (aC S) hG (expMul (aC S) B (F.cfg U)) - current (aC S) hG (F.cfg U)) μ x =
        (current (aC S) hG (expMul (aC S) B' (pairConfig S q)) -
          current (aC S) hG (pairConfig S q)) μ x :=
    congrArg₂ (· - ·)
      (RetainedUnit.current_eq_of_interior S hG (fun ν y h₀ h₁ ↦ hW ν y ⟨h₀, h₁⟩) hI)
      (RetainedUnit.current_eq_of_interior S hG (fun ν y h₀ h₁ ↦ hV ν y ⟨h₀, h₁⟩) hI)
  have hK (μ ν x) (hP : PlaqIn (fineSet S Y) μ ν x) :
      (curv (aC S) hG (expMul (aC S) B (F.cfg U)) - curv (aC S) hG (F.cfg U)) μ ν x =
        (curv (aC S) hG (expMul (aC S) B' (pairConfig S q)) -
          curv (aC S) hG (pairConfig S q)) μ ν x :=
    congrArg₂ (· - ·) (curv_congr_in _ hG hW hP) (curv_congr_in _ hG hV hP)
  have hU' (μ x) (hx : x ∈ bondsOf (fineSet S Y) μ) : U μ x = U' μ x := (hU μ x hx).symm
  refine h.congr_on hjk hU' (fun μ x hI ↦ ?_) (fun μ ν x _ hP ↦ ?_) (fun x _ ↦ ?_) fun μ x hI ↦ ?_
  · rw [F.second_curvatureMove hG, add_sub_cancel_left, add_zero, hJ μ x hI]
  · rw [F.curvatureMove_K_sub hG, hK μ ν x hP, add_sub_cancel]
  · rw [F.curvatureMove_ψ_sub hG, add_zero]
  · rw [F.curvatureMove_p_sub hG, ← sub_eq_add_neg,
      Ds2_sub _ _ _ (D1 (aC S) (pairConfig S q) B'), sub_sub_sub_cancel_right]
    exact congrArg₂ (· - ·) (hJ μ x hI) (Ds2_congr_interior hU' (fun κ ν y _ ↦ hK κ ν y) hI)

end WilsonLoop

end CoreLean
