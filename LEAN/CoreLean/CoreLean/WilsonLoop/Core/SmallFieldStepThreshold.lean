module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.BlockSizeGrowth
public import CoreLean.WilsonLoop.Core.FluctuationConstants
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
(upstream issue MathePhysics#69).  This file states the quantitative theorem with the conclusions
of upstream's statement.

## Main definitions

* `SmallFieldStepAt`: the conclusions of upstream's `WalkFamilies.small_field_step` at one block
  size `M = L^{m_M}`, for the numbers chosen before it.

## Main statements

* `small_field_step_threshold`: upstream's `small_field_step`, with the threshold
  `L^{m_M} ≥ C (1 + κ + log B_r + log⁺ γ⁻¹)` of the block size for a number `C` chosen before `κ`.
  It is a `sorry`: its proof is upstream's proof with the threshold exposed in
  `exists_fluctStep` and `small_field_step`.

## Implementation notes

* **`log⁺ γ⁻¹`.**  Upstream lets `γ` be any number in `(0, min {γ₀, c_rl e^{-2¹⁷ κ}}]`, where the
  Core fixes `γ_κ`; the threshold depends on `γ` through `log γ⁻¹`, and through `log⁺ γ⁻¹` for
  `γ₀ > 1`.  For the Core's `γ_κ`, `log γ_κ⁻¹ = 2¹⁷ κ + O(1)`.
* The definition `SmallFieldStepAt` is the part of upstream's statement after `∀ m_M ≥ m₀`, so
  that `small_field_step` gives `∃ m₀, ∀ m_M ≥ m₀, SmallFieldStepAt … m_M` by definition.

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

/-- **The conclusions of Core `thm:small-field-step` at the block size `M = L^{m_M}`**, as
upstream's `WalkFamilies.small_field_step` states them after `∀ m_M ≥ m₀`, for the numbers chosen
before the block size: for the radii `ᾱ₁ = ½ min {γ^f(M), a₆, b}`,
`ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`, the bound `E₀` and `c_loc = c_s min {ᾱ₀, γ, c_Γ} / M²` there
are numbers `C₁₀` and `ε^f_0` such that for every `ε^f ≤ ε^f_0` and all `k`, `n` there are numbers
`𝔫` of a step and potentials `𝒱` with which every setting is a step (`FluctStep`) for the thresholds
of the theorem, and the conclusions of the theorem hold on the torus (`StepTheorem`).  Upstream's
number `b` is the quotient `b / C₁₈` of the Core. -/
def SmallFieldStepAt {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (ρ : RefNumbers) (ν : SettingNumbers) (F : ActNums)
    (rM cA CA a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs : ℝ) (q : ℕ) (κ γ Br : ℝ) (mM : ℕ) : Prop :=
  ∀ α₀ α₁ E₀ cloc : ℝ,
    α₁ = stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ
      (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b →
    α₀ = stepα₀ α₁ C₁₈ ((R₀.L : ℝ) ^ mM) Br → E₀ = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ →
    cloc = cs * min α₀ (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
  ∃ C₁₀ εf₀ : ℝ, 0 < C₁₀ ∧ 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → ∀ k n : ℕ,
  ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
    𝔫.γ = γ ∧ 𝔫.εf = εf ∧ 𝔫.F = F ∧ 𝔫.rM = rM ∧ 𝔫.cA = cA ∧ 𝔫.C₁₀ = C₁₀ ∧ 𝔫.q = q ∧
    (∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞), X.SpaceRadii Br α₀ α₁ ∧ ∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = E₀) ∧
    (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM)
      (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
      IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) 𝔫.εf,
      c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * εf ≤
        PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
      Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ εf →
      ∃ X : FluctStep 𝔫 𝒢 𝒞, X.cut = cut) ∧
    ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM)
      (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (X : FluctStep 𝔫 𝒢 𝒞), 𝒢.IsTorus → 𝒢.Q.Br = Br →
      𝒢.D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) → StepTheorem X 𝒱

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
give their thresholds as existential numbers, so the bound is not derivable from them; the proof
is upstream's with these thresholds exposed (upstream issue MathePhysics#69). -/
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
  -- The proof is upstream's proof of `small_field_step` with the threshold `m₀` bounded: the
  -- conditions on `M` from `step_numbers` (`C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀` for
  -- `M ≥ K (1 + log⁺ c_ᾱ⁻¹)`: `exists_mul_exp_le_ᾱ₀`, with `ᾱ₀ ≥ c_ᾱ M⁻⁶` and
  -- `log⁺ c_ᾱ⁻¹ ≤ K' + log B_r + log⁺ γ⁻¹`: `posLog_inv_cᾱ_le`), `M_*(2¹⁰ κ)` (`Mstar_le_affine`)
  -- and the number `M'(κ)` of `exists_fluctStep`, whose part depending on `κ` is that of
  -- `exists_blockThr` (`exists_blockThr_affine`).  Missing: `exists_fluctStep` and
  -- `small_field_step` with these thresholds exposed.
  have _ := @small_field_step
  have _ := @RetainedSmallField.BlockSizeData.Mstar_le_affine
  have _ := @SmallFieldStepNumbers.div_pow_le_ᾱ₀
  have _ := @SmallFieldStepNumbers.exists_mul_exp_le_ᾱ₀
  have _ := @SmallFieldStepNumbers.posLog_inv_cᾱ_le
  have _ := @exists_blockThr_affine
  sorry

end CoreLean.WilsonLoop
