/-
`lem:near-cancellation` of BALABAN_CORE.tex (`caba3218c234`, line 8863): the relevant part of a function of slowly
varying data. The setting and the hypotheses (a), (b), (c) are those of `RetainedNearSetting.lean`.
-/
import CoreLean.RetainedNearSetting

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

universe u v

/-- The conclusion `eq:near-cancellation` of `lem:near-cancellation` with the number `C_nc`, for the rate `δ`. -/
def NearCancellationBound (δ Cnc : ℝ) : Prop :=
  ∀ {N : ℕ} (G : GaugeGroup N) (hG : G.LieInput) (q : P) (R h r CΦ Φ0 ϑ α α' β : ℝ) {Ed : Type u} [Fintype Ed]
    [DecidableEq Ed] (Γ : NCGraph q R Ed) {ι : Type v} [Fintype ι] (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ)
    (Φx : ι → ℝ), 2 ≤ R → 0 < h → h ≤ 1 → 0 < r → r ≤ 1 → 1 ≤ CΦ → 0 < Φ0 → 0 ≤ ϑ →
    NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 0 < α → α ≤ 1 → 0 < α' → α' ≤ 1 → 0 < β → β ≤ 1 →
    2 ^ 12 * R * h * α ≤ r → ∀ B δB : V hG Ed, DataBounds Γ h α β B → DataBounds Γ h α' β δB →
    (∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) →
    ‖fderiv ℂ (Wsum Wf) B δB‖ ≤
      Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64)))

/-- **`lem:near-cancellation`**: for every `δ ∈ (0, 1]` there is a number `C_nc` such that, in the setting of the
lemma, with its hypotheses (a), (b), (c), with `R ≥ 2`, `h ∈ (0, 1]`, `r ∈ (0, 1]`, `C_Φ ≥ 1`, `Φ⁰ > 0`, `ϑ ≥ 0`,
`α, α', β ∈ (0, 1]` with `2¹²Rhα ≤ r`, and for functions `B`, `δB` on the edges which vanish outside the bonds of
`Q`, `δB` also at the bonds whose first end is not in `Q₂`, and satisfy `eq:near-cancellation-data` with `α` and `α'`,
`|D𝔚(B)[δB]| ≤ C_nc(1 + C_Φ/r)⁴Φ⁰R⁴h²αα'(h^{2+β} + R(ϑ + e^{-δR/64}))`. The number `C_nc` depends on `δ` only. -/
theorem retained_near_cancellation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cnc : ℝ, NearCancellationBound.{u, v} δ Cnc := by
  sorry

end RetainedNear
end CoreLean

end
