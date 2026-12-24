module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! # `thm:unit-lattice`(i): the conclusion of the proof (A6, step 7 of `SECTION10_PLAN.md`)

The arithmetic which combines `eq:unit-circulations` (with `θ = 1/8`), `eq:unit-poincare`, `eq:unit-pairs`, and the
bound of the term of the current into the positivity `⟨B, Δ^{(n)}B⟩ ≥ (γ'/32)‖B‖²`. The analytic inputs are the
hypotheses; the smallness conditions on `ε` are explicit. -/

namespace CoreLean
namespace UnitLatticeArith

/-- **The conclusion of the proof of `thm:unit-lattice`(i).** With `X = ‖D_UA'‖²`, `a = ‖a⁻¹A'‖²`, `b = ‖B‖²`,
`P = Σ_{p'}|(∂_VB)(p')|²`, `Gs = 𝐆^{(2)}(B)`, `Q = ⟨A', (Δ(U) − Δ^{(2)})A'⟩ ≤ T₁(B)`, and the term of the current `cur`:
- `eq:unit-circulations` with `θ = 1/8`: `P ≤ (81/64)X + K₁ε²a`;
- `eq:unit-poincare`: `a ≤ 2C_G(X + b)` and `Q ≥ X − K₃εa`;
- `eq:unit-pairs`: `(γ' − K₄ε)b ≤ 8(P + Gs)`;
- the current: `|cur| ≤ K₆εb`.
Then `T₁ + cur + Gs ≥ (γ'/32)b` under the explicit smallness conditions. -/
theorem unit_positivity_conclusion {X a b P Gs Q T₁ cur γ' ε K₁ K₃ K₄ K₆ CG : ℝ}
    (hX : 0 ≤ X) (hb : 0 ≤ b) (hP : 0 ≤ P) (hGs : 0 ≤ Gs) (hε : 0 ≤ ε) (hCG : 0 ≤ CG)
    (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hcirc : P ≤ (81 / 64) * X + K₁ * ε ^ 2 * a) (hpoinc : a ≤ 2 * CG * (X + b)) (hlow : X - K₃ * ε * a ≤ Q)
    (hpairs : (γ' - K₄ * ε) * b ≤ 8 * (P + Gs)) (hcur : |cur| ≤ K₆ * ε * b) (hT : Q ≤ T₁)
    (hs1 : 2 * K₁ * CG * ε ^ 2 ≤ 1 / 16) (hs3 : 2 * K₃ * CG * ε ≤ 1 / 4)
    (hs : K₄ * ε / 16 + 2 * K₁ * CG * ε ^ 2 + 2 * K₃ * CG * ε + K₆ * ε ≤ γ' / 32) :
    γ' / 32 * b ≤ T₁ + cur + Gs := by
  set δ₁ := 2 * K₁ * CG * ε ^ 2 with hδ₁
  set δ₃ := 2 * K₃ * CG * ε with hδ₃
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hδ₃0 : 0 ≤ δ₃ := by positivity
  -- `P ≤ (85/64)X + δ₁b`
  have hP' : P ≤ (85 / 64) * X + δ₁ * b := by
    have h1 : K₁ * ε ^ 2 * a ≤ K₁ * ε ^ 2 * (2 * CG * (X + b)) :=
      mul_le_mul_of_nonneg_left hpoinc (by positivity)
    have h2 : K₁ * ε ^ 2 * (2 * CG * (X + b)) = δ₁ * X + δ₁ * b := by rw [hδ₁]; ring
    have h3 : δ₁ * X ≤ (1 / 16) * X := mul_le_mul_of_nonneg_right hs1 hX
    linarith
  -- `Q ≥ (3/4)X − δ₃b`
  have hQ : (3 / 4) * X - δ₃ * b ≤ Q := by
    have h1 : K₃ * ε * a ≤ K₃ * ε * (2 * CG * (X + b)) := mul_le_mul_of_nonneg_left hpoinc (by positivity)
    have h2 : K₃ * ε * (2 * CG * (X + b)) = δ₃ * X + δ₃ * b := by rw [hδ₃]; ring
    have h3 : δ₃ * X ≤ (1 / 4) * X := mul_le_mul_of_nonneg_right hs3 hX
    linarith
  -- `Q ≥ P/2 − (δ₁ + δ₃)b`
  have hQP : P / 2 - (δ₁ + δ₃) * b ≤ Q := by
    have : (3 / 4) * X ≥ (3 / 4) * (64 / 85) * (P - δ₁ * b) := by nlinarith
    nlinarith [hb, hδ₁0, hP]
  -- the current
  have hcur' : -(K₆ * ε * b) ≤ cur := by linarith [neg_abs_le cur]
  have hfin : (γ' - K₄ * ε) * b / 16 - (δ₁ + δ₃ + K₆ * ε) * b ≤ T₁ + cur + Gs := by nlinarith
  have hcoef : γ' / 32 * b ≤ (γ' - K₄ * ε) * b / 16 - (δ₁ + δ₃ + K₆ * ε) * b := by
    have : γ' / 32 ≤ (γ' - K₄ * ε) / 16 - (δ₁ + δ₃ + K₆ * ε) := by linarith
    nlinarith
  linarith

/-- **The conclusion of the proof of `thm:unit-lattice`(i) at `A = H₁B`** (F563): with `X = ‖D_UA‖²`, `a = ‖a⁻¹A‖²`,
`b = ‖B‖²`, `P = Σ_{p'}|(∂_VB)(p')|²/2`, `Gs = 𝐆^{(2)}(B)`, the first term `T₁`, and the term of the current `cur`:
- `eq:unit-circulations` with `θ = 1/8`: `P ≤ (81/64)X + K₁ε²a`;
- the bound of Poincaré for `G₁`: `a ≤ C_G(T₁ + b)`;
- the energy: `X − K₃εa ≤ T₁`;
- `eq:unit-pairs`: `(γ' − K₄ε)b ≤ 8(P + Gs)`;
- the current: `|cur| ≤ K₆εb`.
Then `T₁ + cur + Gs ≥ (γ'/32)b` under the explicit smallness conditions. -/
theorem unit_positivity_conclusion_G1 {X a b P Gs T₁ cur γ' ε K₁ K₃ K₄ K₆ CG : ℝ}
    (hb : 0 ≤ b) (hGs : 0 ≤ Gs) (hε : 0 ≤ ε) (hCG : 0 ≤ CG) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hK₆ : 0 ≤ K₆)
    (hcirc : P ≤ (81 / 64) * X + K₁ * ε ^ 2 * a) (hpoinc : a ≤ CG * (T₁ + b)) (hlow : X - K₃ * ε * a ≤ T₁)
    (hpairs : (γ' - K₄ * ε) * b ≤ 8 * (P + Gs)) (hcur : |cur| ≤ K₆ * ε * b)
    (hs0 : CG * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) ≤ 1 / 2)
    (hs : K₄ * ε / 16 + CG * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) / 2 + K₆ * ε ≤ γ' / 32) :
    γ' / 32 * b ≤ T₁ + cur + Gs := by
  set δ := (81 / 64) * K₃ * ε + K₁ * ε ^ 2 with hδ
  set η := CG * δ with hη
  have hδ0 : 0 ≤ δ := by positivity
  have hη0 : 0 ≤ η := by positivity
  -- `P ≤ (81/64 + η)T₁ + ηb`
  have hP1 : P ≤ (81 / 64) * T₁ + δ * a := by
    have : (81 / 64) * X ≤ (81 / 64) * (T₁ + K₃ * ε * a) := by linarith
    have e : δ * a = 81 / 64 * (K₃ * ε * a) + K₁ * ε ^ 2 * a := by rw [hδ]; ring
    linarith
  have hδa : δ * a ≤ η * (T₁ + b) := by
    have := mul_le_mul_of_nonneg_left hpoinc hδ0
    calc δ * a ≤ δ * (CG * (T₁ + b)) := this
      _ = η * (T₁ + b) := by rw [hη]; ring
  have hP2 : P ≤ (81 / 64 + η) * T₁ + η * b := by
    have e : (81 / 64 + η) * T₁ + η * b = 81 / 64 * T₁ + η * (T₁ + b) := by ring
    linarith
  have hpair2 : (γ' - K₄ * ε - 8 * η) * b ≤ 8 * ((81 / 64 + η) * T₁ + Gs) := by
    have e : (γ' - K₄ * ε - 8 * η) * b = (γ' - K₄ * ε) * b - 8 * (η * b) := by ring
    linarith
  have hγ0 : 0 ≤ γ' - K₄ * ε - 8 * η := by
    have h1 : 0 ≤ K₆ * ε := by positivity
    have h2 : 0 ≤ K₄ * ε := by positivity
    have hs' : K₄ * ε / 16 + η / 2 + K₆ * ε ≤ γ' / 32 := by rw [hη]; exact hs
    linarith
  have hLHS : 0 ≤ (γ' - K₄ * ε - 8 * η) * b := mul_nonneg hγ0 hb
  have hTG : (γ' - K₄ * ε - 8 * η) * b / 16 ≤ T₁ + Gs := by
    rcases le_or_gt 0 T₁ with hT | hT
    · have h1 := mul_le_mul_of_nonneg_right hs0 hT
      have : (81 / 64 + η) * T₁ ≤ 2 * T₁ := by
        have e : (81 / 64 + η) * T₁ = 81 / 64 * T₁ + η * T₁ := by ring
        rw [e]; linarith
      linarith
    · have h1 : 0 ≤ (17 / 64 + η) * (-T₁) := mul_nonneg (by linarith) (by linarith)
      have : (81 / 64 + η) * T₁ ≤ T₁ := by
        have e : (81 / 64 + η) * T₁ = T₁ - (17 / 64 + η) * (-T₁) := by ring
        rw [e]; linarith
      linarith
  have hcur' : -(K₆ * ε * b) ≤ cur := by linarith [neg_abs_le cur]
  have hcoef : γ' / 32 * b ≤ (γ' - K₄ * ε - 8 * η) * b / 16 - K₆ * ε * b := by
    have hs' : K₄ * ε / 16 + η / 2 + K₆ * ε ≤ γ' / 32 := by rw [hη]; exact hs
    have : γ' / 32 ≤ (γ' - K₄ * ε - 8 * η) / 16 - K₆ * ε := by linarith
    have h2 := mul_le_mul_of_nonneg_right this hb
    have e : ((γ' - K₄ * ε - 8 * η) / 16 - K₆ * ε) * b = (γ' - K₄ * ε - 8 * η) * b / 16 - K₆ * ε * b := by ring
    linarith
  linarith

end UnitLatticeArith
end CoreLean
