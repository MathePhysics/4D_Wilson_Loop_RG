module

public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation

/-!
# The derivative of a minimiser in the complex directions

The formula for the derivative of the minimiser `c(B) = (e^{iΦ(B)}U)^w` in the direction `δ` of the
rows is linear over `ℂ` in `δ`.  So it holds for `δ` with values in `𝔤^c` if it holds for `δ` with
values in `𝔤`, and it gives the derivative along each curve of rows (Core, `lem:complex-minimisers`,
`eq:flow-derivative`).

## Main definitions

* `CoreLean.RetainedVariational.configDeriv`: the formula `i a₀(H₁𝔡 - D_cκ)c`.

## Main statements

* `CoreLean.RetainedVariational.configDeriv_add_smul`: it is linear in `𝔡`.
* `CoreLean.RetainedVariational.IsContinuedAt.hasDerivAt_gaugedConfig`: the derivative along a curve.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} (hG : G.LieInput)
  (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
  (X : Form1 N (SequenceAverages.N0 S))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derivative of the minimiser** `c = (e^{iX}U)^w` for the derivative `𝔡` of the constraint
field of the data: `i a₀(H₁𝔡 - D_cκ)c` (Core, `eq:flow-derivative`). -/
def configDeriv (d : LBond S → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : Matrix (Fin N) (Fin N) ℂ :=
  (Complex.I * aC S) • (gaugedLift hG Ω U X d μ x -
    D0 (aC S) (gaugedConfig S U X) (gaugedKappa hG Ω U X d) μ x) *
    (gaugedConfig S U X μ x : Matrix (Fin N) (Fin N) ℂ)

theorem movedLift_add_smul (c : ℂ) (d₁ d₂ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    movedLift hG Ω U X (d₁ + c • d₂) = movedLift hG Ω U X d₁ + c • movedLift hG Ω U X d₂ := by
  have h : (fun b ↦ Ad (SFCov.uC S (gaugedTransform S U X) b)⁻¹ ((d₁ + c • d₂) b)) =
      (fun b ↦ Ad (SFCov.uC S (gaugedTransform S U X) b)⁻¹ (d₁ b)) +
        c • fun b ↦ Ad (SFCov.uC S (gaugedTransform S U X) b)⁻¹ (d₂ b) := by
    funext b
    simp only [Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
  unfold movedLift
  rw [h, map_add, map_smul]

theorem gaugedLift_add_smul (c : ℂ) (d₁ d₂ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    gaugedLift hG Ω U X (d₁ + c • d₂) = gaugedLift hG Ω U X d₁ + c • gaugedLift hG Ω U X d₂ := by
  funext μ x
  simp only [gaugedLift, movedLift_add_smul, AdF1, Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]

theorem gaugedKappa_add_smul (c : ℂ) (d₁ d₂ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    gaugedKappa hG Ω U X (d₁ + c • d₂) = gaugedKappa hG Ω U X d₁ + c • gaugedKappa hG Ω U X d₂ := by
  funext x
  simp only [gaugedKappa, movedLift_add_smul, moveGaugeDeriv, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_add, Ad_add, Ad_smul, smul_comm c (-Complex.I)]

/-- **The formula is linear in the derivative of the constraint field.** -/
theorem configDeriv_add_smul (c : ℂ) (d₁ d₂ : LBond S → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    configDeriv hG Ω U X (d₁ + c • d₂) μ x =
      configDeriv hG Ω U X d₁ μ x + c • configDeriv hG Ω U X d₂ μ x := by
  have hD : D0 (aC S) (gaugedConfig S U X) (gaugedKappa hG Ω U X (d₁ + c • d₂)) μ x =
      D0 (aC S) (gaugedConfig S U X) (gaugedKappa hG Ω U X d₁) μ x +
        c • D0 (aC S) (gaugedConfig S U X) (gaugedKappa hG Ω U X d₂) μ x := by
    simp only [D0, Dfw, gaugedKappa_add_smul, Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
    module
  simp only [configDeriv, gaugedLift_add_smul, hD, Pi.add_apply, Pi.smul_apply]
  rw [← smul_mul_assoc, ← add_mul]
  congr 1
  module

theorem dataDeriv_add_smul (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : ℂ)
    (δ₁ δ₂ B : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    dataDeriv V₀ (δ₁ + c • δ₂) B = dataDeriv V₀ δ₁ B + c • dataDeriv V₀ δ₂ B := by
  have h : ((δ₁ + c • δ₂, 0) : (LBond S → Mat) × (LBond S → Mat)) =
      (δ₁, 0) + c • (δ₂, 0) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  unfold dataDeriv
  rw [h, map_add, map_smul]

variable {hG Ω U} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ}

/-- **The derivative of the minimiser along a curve of rows** with a derivative in `𝔤^c`, from the
formula in the directions with values in `𝔤` (Core, `eq:flow-derivative`). -/
theorem IsContinuedAt.hasDerivAt_gaugedConfig (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)}
    (hreal : ∀ δ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, δ c ∈ G.lie) →
      fderiv ℂ (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B δ =
        configDeriv hG Ω U (Φ B) (dataDeriv V₀ δ B) μ x)
    {b : ℂ → LBond S → Matrix (Fin N) (Fin N) ℂ} {δ : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hb₀ : b 0 = B) (hb : HasDerivAt b δ 0) (hδ : ∀ c, δ c ∈ G.lieC) :
    HasDerivAt (fun σ ↦ (gaugedConfig S U (Φ (b σ)) μ x : Matrix (Fin N) (Fin N) ℂ))
      (configDeriv hG Ω U (Φ B) (dataDeriv V₀ δ B) μ x) 0 := by
  choose δ₁ hδ₁ δ₂ hδ₂ hδe using hδ
  have hδ' : δ = δ₁ + Complex.I • δ₂ := funext hδe
  have hderiv : fderiv ℂ (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B δ =
      configDeriv hG Ω U (Φ B) (dataDeriv V₀ δ B) μ x := by
    rw [hδ', map_add, map_smul, hreal δ₁ hδ₁, hreal δ₂ hδ₂, dataDeriv_add_smul, configDeriv_add_smul]
  have h₁ : HasFDerivAt (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ))
      (fderiv ℂ (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B) (b 0) := by
    rw [hb₀]
    exact (h.analyticAt_config hSize μ x).differentiableAt.hasFDerivAt
  rw [← hderiv]
  exact h₁.comp_hasDerivAt 0 hb

end CoreLean.RetainedVariational
