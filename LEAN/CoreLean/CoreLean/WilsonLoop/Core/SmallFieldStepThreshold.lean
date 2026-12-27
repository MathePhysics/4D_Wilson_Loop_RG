module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.BlockSizeGrowth
public import CoreLean.WilsonLoop.Core.FluctuationStepThreshold
public import CoreLean.WilsonLoop.Core.SmallFieldStepValues
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The block size of the small-field step — Core `thm:small-field-step`, the number `M''(κ, B_r)`

Core `thm:small-field-step` holds for every power `M ≥ M''(κ, B_r)` of `L`, and the proof defines
`M''(κ, B_r)` ("The numbers", `BALABAN_CORE.tex` l. 12599) as the least power of `L` with three
explicit conditions: (a) `M ≥ M'(κ)`, the least power of `L` with `M ≥ 4 / c_A`,
`δ_I M ≥ 2¹⁷ (4κ + 1)` and `C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴` (the proof of
`thm:fluctuation-integral`, l. 12361); (b) `M ≥ M_*(2¹⁰ κ)` (`def:block-size`, `eq:block-size`)
and `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀`, where `ᾱ₀ ≥ c M⁻⁶` with `log c⁻¹ ≤ C (1 + log B_r + log γ⁻¹)`;
(c) `δ_I M ≥ 2¹⁷ (23κ/20 + 3)`.  Every condition is a lower bound of `M` which is at most linear in
`κ`, `log B_r` and `log γ⁻¹`, so `M''(κ, B_r) ≤ C (1 + κ + log B_r + log γ⁻¹)`, with `C` chosen
before `κ`.  [WL] (`app:conditions`, stage 3) uses this growth: the block size is "the first
admissible power of `L` above the lower bounds", and the rate `κ ≈ ½ log m` grows with it.

The Core's statement of the theorem gives `M''(κ, B_r)` existentially; only its proof defines it.
Upstream's statement (`WalkFamilies.small_field_step`) follows it: the threshold of the block size
is a number `m₀` which exists after `κ`, `γ` and `B_r`, with no bound; upstream's proof builds
`m₀` from the three conditions, but the number `M'(κ)` of `WalkFamilies.exists_fluctStep` and the
threshold of `WalkFamilies.step_numbers` come from statements which hide them in the same way
(upstream issue MathePhysics#69).  This file proves the quantitative theorem with the conclusions
of upstream's statement (`WalkFamilies.SmallFieldStepAt`): upstream's proof, in the form
`WalkFamilies.small_field_step_of_fluctStepsExist` with the three conditions on the block size
exposed, applied to `fluctStepsExist_affine` (the number `M'(κ) ≤ K (1 + κ)`), with the bounds
`BlockSizeData.Mstar_le_affine` of `M_*(2¹⁰ κ)`, `SmallFieldStepNumbers.exists_mul_exp_le_ᾱ₀` and
`SmallFieldStepNumbers.posLog_inv_cᾱ_le` of the condition `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀`.

## Main statements

* `small_field_step_threshold`: upstream's `small_field_step`, with the threshold
  `L^{m_M} ≥ C (1 + κ + log B_r + log⁺ γ⁻¹)` of the block size for a number `C` chosen before `κ`.

## Implementation notes

* **`log⁺ γ⁻¹`.**  Upstream lets `γ` be any number in `(0, min {γ₀, c_rl e^{-2¹⁷ κ}}]`, where the
  Core fixes `γ_κ`; the threshold depends on `γ` through `log γ⁻¹`, and through `log⁺ γ⁻¹` for
  `γ₀ > 1`.  For the Core's `γ_κ`, `log γ_κ⁻¹ = 2¹⁷ κ + O(1)`.
* **`γ ≤ 1`.**  The number `γ₀` which the proof takes from `WalkFamilies.FluctStepsExist` is at
  most `1` (as in upstream's proof of `exists_fluctStep`, which chooses `min γ_U 1`), so that the
  numbers of the values (`SmallFieldStepNumbers`, with `γ_κ ≤ 1`) bound `ᾱ₀` below.

## References

* Core `thm:small-field-step` and its proof ("The numbers"), `thm:fluctuation-integral` and its
  proof ("The numbers"), `def:block-size`, `eq:block-size`; [WL] `app:conditions`, stage 3.
-/

@[expose] public section

open Real
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover JacReal

variable {N : ℕ} [NeZero N]

/-- `1 + c ≤ (1 + u)(1 + k + l + p)` for `c ≤ u + l + p` and `u, l, p, k ≥ 0`: a sum of
logarithms below a constant times the threshold variable. -/
private theorem one_add_le_one_add_mul {c u l p k : ℝ} (h : c ≤ u + l + p) (hu : 0 ≤ u)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (hk : 0 ≤ k) : 1 + c ≤ (1 + u) * (1 + k + l + p) := by
  nlinarith [mul_nonneg hu hk, mul_nonneg hu hl, mul_nonneg hu hp]

/-- **Core `thm:small-field-step` with the threshold `M''(κ, B_r)` of the block size**: upstream's
`WalkFamilies.small_field_step`, in which the threshold of the block size is not an existential
number after `κ`, `γ` and `B_r` but `L^{m_M} ≥ C (1 + κ + log B_r + log⁺ γ⁻¹)`, for a number `C`
chosen with `q`, after the numbers `ν` of the walks and before `κ`.  The other numbers and the
conclusions (`SmallFieldStepAt`) are those of upstream's statement.

The Core defines `M''(κ, B_r)` as the least power of `L` with three conditions ("The numbers" of
the proof, `BALABAN_CORE.tex` l. 12599), each at most linear in `κ`, `log B_r` and `log γ⁻¹`:
`M ≥ M'(κ)` (proof of `thm:fluctuation-integral`, l. 12361: `M ≥ 4 / c_A`,
`δ_I M ≥ 2¹⁷ (4κ + 1)` and `c_A M - 4 log M ≥ 128 κ + O(1)`); `M ≥ M_*(2¹⁰ κ)`
(`eq:block-size`, `BlockSizeData.Mstar_le_affine`) and `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀`, where
`ᾱ₀ ≥ c M⁻⁶` with `c` a multiple of `min {γ, 1} / B_r` (`SmallFieldStepNumbers.div_pow_le_ᾱ₀`,
`SmallFieldStepNumbers.posLog_inv_cᾱ_le`); and
`δ_I M ≥ 2¹⁷ (23κ / 20 + 3)`.  Upstream's proof of `small_field_step` takes `m₀` from these
conditions (`step_numbers`, `ν.block.Mstar (2¹⁰ κ)` and the number `M'` of `exists_fluctStep`,
with two numbers chosen before `κ`), but the statements of `exists_fluctStep` and `step_numbers`
give their thresholds as existential numbers (upstream issue MathePhysics#69).  The proof is
upstream's (`small_field_step_of_fluctStepsExist`) with the thresholds exposed: `M'(κ) ≤ K (1 + κ)`
(`fluctStepsExist_affine`), and the bounds above of the other two conditions. -/
theorem small_field_step_threshold (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG)
    (R₀ : SeqDom) (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers)
    (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (cJ : ℝ) (hcJ : 0 < cJ) :
    ∃ (F : ActNums) (rM cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ),
      0 < rM ∧ 0 < F.cGam' ∧ F.cGam ≤ cJ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧
      1 ≤ B₃ ∧ 0 < εBF ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
    ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw →
      ν.block.rates.δM ≤ δ₁ → P₀.ϱ ≤ ν.layer.ϱb →
    ∃ (q : ℕ) (CM : ℝ), ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) → ∀ Br : ℝ, 1 ≤ Br → ∀ mM : ℕ,
      CM * (1 + κ + Real.log Br + log⁺ γ⁻¹) ≤ (R₀.L : ℝ) ^ mM →
      SmallFieldStepAt hG R₀ P₀ ρ ν F rM cA CA a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs q κ γ Br mM := by
  obtain ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, C₂₀, δ₆, RW₀, m₃, h₁, h₂, h₃, h₄, h₅,
    h₆, h₇, h₈, h₉, h₁₀, h₁₁, hC₂₀, hδ₆, h₁₂, H⟩ := small_field_step_of_fluctStepsExist G hG hGc
    hconn hsimple R₀ h49 P₀ hP₀ hh hPG ρ βd hβb cJ hcJ fun c hc ↦ fluctStepsExist_affine G hG hGc
      hconn hsimple R₀ h49 P₀ hP₀ hh hPG ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb c hc
  -- the condition `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀` holds for `M ≥ K_α (1 + log⁺ c_ᾱ⁻¹)`
  obtain ⟨Kα, hKα, Hα⟩ := SmallFieldStepNumbers.exists_mul_exp_le_ᾱ₀ C₂₀ (half_pos hδ₆)
  refine ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, fun RW hRW ↦ ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw ↦ ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, d₁, d₂, d₃, d₄, d₅, hγ₀1, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, γ₀, d₁, d₂, d₃, d₄, d₅, fun ν n₁ n₂ n₃ n₄ hδM hϱ ↦ ?_⟩
  obtain ⟨q, Θ, ⟨KM, hKM⟩, H⟩ := H ν n₁ n₂ n₃ n₄ hδM hϱ
  -- the numbers of the values of the theorem at `γ ≤ 1` and `B_r`
  let Nγ (γ Br : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hBr : 1 ≤ Br) : SmallFieldStepNumbers :=
    { CA := CA, cΓ' := F.cGam', γ := γ, cΓloc := cΓ, cloc' := cs, a₆ := a₆, b := b * C₁₈,
      C₁₈ := C₁₈, Br := Br, d := 1, CD := 0, CA_nonneg := h₅, cΓ'_pos := h₂, γ_pos := hγ,
      γ_le_one := hγ1, cΓloc_pos := d₃, cloc'_pos := d₄, a₆_pos := h₆, b_pos := mul_pos h₇ h₈,
      C₁₈_pos := h₈, one_le_Br := hBr, d_pos := one_pos, CD_nonneg := le_rfl }
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by omega)
  have hL0 : (0 : ℝ) < R₀.L := one_pos.trans hL1
  set U := (Nγ 1 1 one_pos le_rfl le_rfl).cᾱUnit R₀.L with hU
  set A := (R₀.L : ℝ) * (max 1 (ν.block.threshold 0) + 2 ^ 24 / ν.block.rates.δM) with hA
  have hδM := ν.block.rates.δM_pos
  have hA0 : 0 ≤ A := by positivity
  refine ⟨q, max (max KM A) (max (Kα * (1 + log⁺ U⁻¹)) ((R₀.L : ℝ) ^ m₃)),
    fun κ hκ γ hγ hγ₀ hγl Br hBr mM hM ↦ ?_⟩
  set CM := max (max KM A) (max (Kα * (1 + log⁺ U⁻¹)) ((R₀.L : ℝ) ^ m₃)) with hCM
  have hκ0 : 0 ≤ κ := (by unfold kappaL; positivity : (0 : ℝ) ≤ kappaL).trans hκ
  have hl := Real.log_nonneg hBr
  have hp : 0 ≤ log⁺ γ⁻¹ := posLog_nonneg
  have hCM0 : 0 ≤ CM := hA0.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hX : 1 + κ ≤ 1 + κ + Real.log Br + log⁺ γ⁻¹ := by linarith
  have h1κ : CM * (1 + κ) ≤ (R₀.L : ℝ) ^ mM := (mul_le_mul_of_nonneg_left hX hCM0).trans hM
  have hγ1 : γ ≤ 1 := hγ₀.trans hγ₀1
  refine H κ hκ γ hγ hγ₀ hγl Br hBr mM ?_ ?_ ?_ ?_
  · -- `M ≥ M'(κ)`, where `M'(κ) ≤ K_M (1 + κ)`
    exact (hKM κ hκ0 γ).trans ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_left _ _)) (by linarith)).trans h1κ)
  · -- `M ≥ M_*(2¹⁰ κ)`
    have h := ν.block.Mstar_le_affine (by positivity : (0 : ℝ) ≤ 2 ^ 10 * κ)
    rw [n₂] at h
    refine h.trans (le_trans ?_ ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_max_left _ _)) (by linarith)).trans h1κ))
    rw [hA, mul_assoc]
    gcongr
    have : 2 ^ 14 * (2 ^ 10 * κ) / ν.block.rates.δM = 2 ^ 24 / ν.block.rates.δM * κ := by ring
    rw [this]
    nlinarith [le_max_left 1 (ν.block.threshold 0), (by positivity : 0 ≤ 2 ^ 24 / ν.block.rates.δM)]
  · -- `C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀`, with `log⁺ c_ᾱ⁻¹ ≤ log⁺ c_ᾱ|_{γ = B_r = 1}⁻¹ + log B_r + log⁺ γ⁻¹`
    have hc := (Nγ γ Br hγ hγ1 hBr).posLog_inv_cᾱ_le hL0
    -- `c_ᾱ|_{γ = B_r = 1}` does not depend on `γ` and `B_r`
    rw [show (Nγ γ Br hγ hγ1 hBr).cᾱUnit R₀.L = U from rfl] at hc
    have hu : 0 ≤ log⁺ U⁻¹ := posLog_nonneg
    have h := Hα (Nγ γ Br hγ hγ1 hBr) hL0 (M := (R₀.L : ℝ) ^ mM) (le_trans ?_ hM)
    · refine h.trans_eq ?_
      have e : (Nγ γ Br hγ hγ1 hBr).ᾱ₀ R₀.L ((R₀.L : ℝ) ^ mM) = stepα₀ (stepα₁ (gamF CA R₀.L
          ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆
          (b * C₁₈ / C₁₈)) C₁₈ ((R₀.L : ℝ) ^ mM) Br := rfl
      rw [e, mul_div_cancel_right₀ b h₈.ne']
    · calc Kα * (1 + log⁺ ((Nγ γ Br hγ hγ1 hBr).cᾱ R₀.L)⁻¹)
          ≤ Kα * (1 + log⁺ U⁻¹) * (1 + κ + Real.log Br + log⁺ γ⁻¹) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hKα)
            exact one_add_le_one_add_mul hc hu hl hp hκ0
        _ ≤ CM * (1 + κ + Real.log Br + log⁺ γ⁻¹) := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
  · -- `m_M ≥ m₃`
    refine (pow_le_pow_iff_right₀ hL1).1 ?_
    refine le_trans ?_ hM
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hCM0 (by linarith))

end CoreLean.WilsonLoop
