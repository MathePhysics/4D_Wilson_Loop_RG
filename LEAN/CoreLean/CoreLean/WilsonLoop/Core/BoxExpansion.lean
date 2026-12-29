module

public import CoreLean.WilsonLoop.Core.BoxChartDefined
public import CoreLean.WilsonLoop.Core.ExponentIntegral

/-!
# The expansion of the exponent of the box

Core `prop:box-denominator`: "The exponent" ends with the splitting `F = Φ - Φ_{1-ζ}` of the
increment of the weighted action, the bounds of the two functions, and the two bounds of
`H₂ = D²F(0)`.  "The integral" uses nothing else.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxExpansion`: the conclusions of "The exponent" for the box.

## Main statements

* `CoreLean.WilsonLoop.Label.IsBoxExpansion.boxChartIntegral_pos_and_abs_log_le`: the integral of
  the box is positive, with the bound of its logarithm, where such an expansion exists and the
  errors are small.

## References

* Core, `prop:box-denominator` ("The exponent", "The integral").
-/

@[expose] public section

open Finset Module
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {n : ℕ} {C : CubeSystem}

/-- **The expansion of the exponent of the box** (Core `prop:box-denominator`, "The exponent"), as
functions `Φ` and `Ψ` (the Core's `Φ_{1-ζ}`) of the fields with values in `𝔤^c` on the free bonds:
they satisfy the hypotheses of `IsExponentSplitting`, the increment of the action with the weight
`ζ_X` at `e^{iB} V^r_Λ` is `Φ(B) - Ψ(B)` for real `B` in the polydisc of radius `r`, and
`H₂ = Re D²(Φ - Ψ)(0)` lies between `κ₂ ‖δ‖₂²` and `C_H ‖δ‖₂²` on real fields.  The Core has
`α = 10 B₃ B₈ M⁶ ε_n`, `κ = e^{-3δ₂ M R_n}` and `κ₂ = (8ℓ⁵)⁻¹`, `ℓ = 1600 M`. -/
structure IsBoxExpansion (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : GField G (C.cellNum n)) (r α C_G C₀ κ κ₂ C_H : ℝ)
    (Φ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ) : Prop
    extends IsExponentSplitting Φ Ψ r α C_G C₀ κ where
  /-- `F(B) = A(ζ_X, U_{n,X}(e^{iB} V^r_Λ)) - A(ζ_X, U^r_0)` at real `B`. -/
  ofReal_boxWeightAction_sub : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
    (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
    ((ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG V B) -
        ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) =
      Φ (fun b ↦ LieSpace.toLieC hG (B b)) - Ψ fun b ↦ LieSpace.toLieC hG (B b)
  /-- `H₂(δ, δ) ≥ κ₂ ‖δ‖₂²`. -/
  le_secondOrderForm : ∀ δ, κ₂ * ∑ b, ‖δ b‖ ^ 2 ≤
    secondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG) δ
  /-- `H₂(δ, δ) ≤ C_H ‖δ‖₂²`. -/
  secondOrderForm_le : ∀ δ, secondOrderForm (fun B ↦ Φ B - Ψ B) (LieSpace.toLieC hG) δ ≤
    C_H * ∑ b, ‖δ b‖ ^ 2

/-- **The integral of the box** (Core `prop:box-denominator`, "The integral"), where the exponent
has an expansion.  Let `c = M₀ ε_n` be the radius of the cut-offs and `g = g_n`.  If the three terms
of `η_E` add up to at most `1/4`, the last being the bound `η` of the Haar densities, and the
Gaussian mass outside the plateau of the cut-offs is at most `1/2`, then `𝒥 > 0` and
`|log 𝒥| ≤ ½ d D (log 2π + max{|log κ₂|, |log C_H|}) + 1`, with `D` free bonds and `d = dim 𝔤`. -/
theorem IsBoxExpansion.boxChartIntegral_pos_and_abs_log_le [NeZero N] {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {s : ℝ} {V Ve : GField G (C.cellNum n)} {r α C_G C₀ κ κ₂ C_H : ℝ}
    {Φ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}
    (h : ℓ.IsBoxExpansion P X 𝔫 R s V r α C_G C₀ κ κ₂ C_H Φ Ψ)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    {ε B₈ : ℝ} (H : 𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) V Ve ε s B₈)
    {c g : ℝ} (hc' : c = P.M₀ * (𝔫.ε n).toReal) (hg' : g = 𝔫.g n) (hc : 0 < c) (hg : 0 < g)
    (hκs : 0 < 𝔫.κs) (hκs' : 𝔫.κs ≤ 1)
    (hsmall : B₈ * (C.M : ℝ) ^ 6 * ε + 4 * ((1 + 𝔫.κs) * c) ≤ s)
    (hC : C₀ * κ ≤ C_G) (hr : α + r ≤ 1) (hκ₂ : 0 < κ₂) (hcr : 4 * c ≤ r)
    (hlog : 2 * c < Real.log 2) {η : ℝ}
    (hσ : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ 2 * c) →
      |∑ b, Real.log (haarDensity hG (B b) / haarDensityZero hG)| ≤ η)
    (hη : 2 * C₀ * α * κ * #(ℓ.boxFreeBonds P X R) * (c / g) / g +
      32 * C_G * #(ℓ.boxFreeBonds P X R) * c ^ 3 / (g ^ 2 * r ^ 2) + η ≤ 1 / 4)
    (htail : 2 * (finrank ℝ (LieSpace hG) : ℝ) * #(ℓ.boxFreeBonds P X R) *
      Real.exp (-(κ₂ * (c / g) ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) ≤ 1 / 2) :
    0 < ℓ.boxChartIntegral P X 𝔫 R s hG V ∧
      |Real.log (ℓ.boxChartIntegral P X 𝔫 R s hG V)| ≤
        1 / 2 * (finrank ℝ (LieSpace hG) : ℝ) * #(ℓ.boxFreeBonds P X R) *
          (Real.log (2 * Real.pi) + max |Real.log κ₂| |Real.log C_H|) + 1 := by
  subst hc' hg'
  rw [← Fintype.card_coe] at hη htail ⊢
  exact h.integral_pos_and_abs_log_le hC hr h.ofReal_boxWeightAction_sub hκ₂ h.le_secondOrderForm
    h.secondOrderForm_le hκs hκs' hg hc hcr hlog hσ hη htail
    (boxChartIntegral_eq_integral hV H hκs (pos_of_mul_pos_right hc P.M₀_pos.le) hsmall)

end CoreLean.WilsonLoop.Label
