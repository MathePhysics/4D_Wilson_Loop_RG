/-
`lem:jet-cancellation` of BALABAN_CORE.tex (`caba3218c234`, line 8988): the terms of the orders two to four at data of
any size, with the number `C_nc` of `lem:near-cancellation`.
-/
import CoreLean.RetainedNearCancellation

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

universe u v

/-- `p_{k+1} = (1/k!)D^{k+1}𝔚(0)[δB, B, …, B]`, with `k` arguments `B`. -/
def pTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (W : E → ℂ) (B δB : E) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ (k + 1) W 0 (Fin.cons δB fun _ : Fin k => B)

/-- The conclusions `eq:jet-cancellation` and `eq:jet-remainder` of `lem:jet-cancellation` with the number `C_nc`. -/
def JetCancellationBound (δ Cnc : ℝ) : Prop :=
  ∀ {N : ℕ} (G : GaugeGroup N) (hG : G.LieInput) (q : P) (R h r CΦ Φ0 ϑ α α' β : ℝ) {Ed : Type u} [Fintype Ed]
    [DecidableEq Ed] (Γ : NCGraph q R Ed) {ι : Type v} [Fintype ι] (Xs : ι → Set P) (Wf : ι → V hG Ed → ℂ)
    (Φx : ι → ℝ), 2 ≤ R → 0 < h → h ≤ 1 → 0 < r → r ≤ 1 → 1 ≤ CΦ → 0 < Φ0 → 0 ≤ ϑ →
    NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 0 < α → α ≤ 1 → 0 < α' → α' ≤ 1 → 0 < β → β ≤ 1 →
    ∀ B δB : V hG Ed, DataBounds Γ h α β B → DataBounds Γ h α' β δB →
    (∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) →
    ‖pTerm (Wsum Wf) B δB 1 + pTerm (Wsum Wf) B δB 2 + pTerm (Wsum Wf) B δB 3‖ ≤
      41 * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) *
        (Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64))) +
          CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') ∧
    (h * α ≤ r / 2 → ‖fderiv ℂ (Wsum Wf) B δB - (pTerm (Wsum Wf) B δB 1 + pTerm (Wsum Wf) B δB 2 +
      pTerm (Wsum Wf) B δB 3)‖ ≤ 2 ^ 13 * (CΦ / r) * Φ0 * R ^ 4 * h * α' * (h * α / r) ^ 4)

/-- **`lem:jet-cancellation`**, with the number `C_nc` of `lem:near-cancellation`: for every `δ ∈ (0, 1]` there is a
number `C_nc` for which `eq:near-cancellation` holds under the hypotheses of `lem:near-cancellation`, and for which,
without the condition `2¹²Rhα ≤ r`, `|p₂ + p₃ + p₄|` satisfies `eq:jet-cancellation` and, if `hα ≤ r/2`, the
remainder satisfies `eq:jet-remainder`. -/
theorem retained_jet_cancellation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cnc : ℝ, NearCancellationBound.{u, v} δ Cnc ∧ JetCancellationBound.{u, v} δ Cnc := by
  sorry

end RetainedNear
end CoreLean

end
