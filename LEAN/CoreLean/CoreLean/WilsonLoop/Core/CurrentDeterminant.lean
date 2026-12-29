module

public import CoreLean.WilsonLoop.Core.BlochNormalisation
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Pairing
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The determinant of a step with an independent current

Supplement `S-prop:current-terms`, step (b): for a fine `1`-form `j`, `Δ^{(k)}(U, j)` is the form
`S-eq:step-form` with `G_1⁻¹` replaced by `h + DRD^* + 𝖺Q^*Q + X(U, j)` and `J` by `j`
(`stepUnitForm`), and

`𝓕(U, j) = -½ log det(𝒫^* Δ^{(k)}(U, j) 𝒫) + ½ log det(𝒫^* Δ^{(k)}(U, 0) 𝒫)`,

with `𝒫 = C` the map of Core `def:unit-average`(iii), on each Bloch coset `𝒪 ≠ ℤp`.  Step (c)
writes `∂_j 𝓕(U, 0)[j] = ⟨j, Θ(U)⟩` and `𝓕_{jj} = ∂_j² 𝓕(1, 0)`.

This file defines, at the data `d` of the form of the unit lattice:

* `Γ(U, j) = C^* Δ^{(k)}(U, j) C`, the operator `starGammaOf` of the form of the step
  (`stepGamma`), which is `starGamma` at `j = J(U)` where the inverses exist
  (`PairConcrete.Data.LandauInvertible`, `stepUnitForm_current_eq_unitForm`);
* `𝓕_𝒪(U, j)` on the block of a coset, for a real current `j` with values in `𝔤` (`currentLogDet`),
  and along a space `C` of currents (`currentLogDetOn`) its gradient `Θ_𝒪(U)` at `j = 0` for the
  source's pairing `⟨·, ·⟩` (`currentGradient`) and its second derivative `𝓕_{jj}` at `j = 0`
  (`currentHessian`);
* `log Z_𝒪[Δ^{(k)}(U, j)]`, the normalisation of the form of the step with the current `j`
  restricted to the coset (`stepBlochLogNormalisation`);

and proves that the restriction of `log Z` to a coset is that of the normalisation of the form at
`j = 0` plus `𝓕_𝒪(U, J(U))` (`blochLogNormalisation_eq_add_currentLogDet`), the first half of
`S-eq:current-term-determinant`.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.stepGamma hG d j`: `Γ(U, j) = C^* Δ^{(k)}(U, j) C`.
* `CoreLean.WilsonLoop.UnitFormData.currentLogDet hG d hS φ ψ₀ O j`: `𝓕_𝒪(U, j)`.
* `CoreLean.WilsonLoop.UnitFormData.currentLogDetOn hG d hS φ ψ₀ O C`: `𝓕_𝒪(U, ·)` on `C`.
* `CoreLean.WilsonLoop.UnitFormData.currentGradient`, `UnitFormData.currentHessian`: `Θ_𝒪(U)` and
  `∂_j² 𝓕_𝒪(U, 0)` along `C`, which is `𝓕_{jj}` at `U = 1`.
* `CoreLean.WilsonLoop.UnitFormData.stepBlochLogNormalisation hG d hS φ ψ₀ O j`:
  `log Z_𝒪[Δ^{(k)}(U, j)]`.

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.stepGamma_current`: `Γ(U, J(U)) = Γ` (step (a)), where the
  inverses exist (`PairConcrete.Data.LandauInvertible`, `stepUnitForm_current_eq_unitForm`).
* `CoreLean.WilsonLoop.UnitFormData.currentLogDet_zero`: `𝓕_𝒪(U, 0) = 0`.
* `CoreLean.WilsonLoop.UnitFormData.re_pairForm1_currentGradient`:
  `⟨j, Θ_𝒪(U)⟩ = ∂_j 𝓕_𝒪(U, 0)[j]` for `j ∈ C`, and `gradient_currentLogDetOn`: the `ℓ²` gradient
  is `η⁴ Θ`.
* `CoreLean.WilsonLoop.UnitFormData.stepBlochLogNormalisation_eq_add_currentLogDet`:
  `log Z_𝒪[Δ^{(k)}(U, j)] = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, j)` where both forms are positive
  definite on the block.
* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation_eq_add_currentLogDet`:
  `log Z_𝒪(U) = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, J(U))`.

## Implementation notes

* **`Θ` and `𝓕_{jj}` are taken along a space of currents.**  `𝓕_𝒪` is analytic on the currents
  invariant under `T_p` (`S-prop:current-terms`(c), "on `X_𝒪`"), for the corrected form of the step
  (`stepUnitForm`, whose current term keeps `H₁` at `(U, J(U))`; with the source's `H₁(U, j)` it
  is not, a tentative source error): off them the block of `ℤp` of the gauge parameter, of order
  `1/t`, enters.  So the gradient and the second
  derivative are those of the restriction to a submodule `C`, which the use site takes to be the
  invariant currents (`ZeroCouplingSetting.invariantLevelCurrents`).
* **The current is real.**  The source's `j` is a fine `1`-form with values in `𝔤`; here it is an
  element of the `ℓ²` space of such forms (`LieSpace.L2`), read as one of upstream's `1`-forms by
  `LieSpace.valForm1L2`, so that `𝓕_{jj}` is a second derivative.  The source's pairing
  `⟨j, j'⟩ = Σ η⁴ tr j j'` (`ConcretePairing.pairForm1` at `η = a₀`) is `η⁴` times the `ℓ²`
  scalar product, so that `Θ` is `η⁻⁴` times the `ℓ²` gradient (`gradient_currentLogDetOn`).
* **The determinants are those of the blocks.**  `𝓕_𝒪` is defined with the determinants of the
  blocks `Γ_𝒪` (`Representation.blochBlockMap`, compressions), as `blochLogNormalisation` is with
  their Gaussian integrals; wherever the forms are positive definite on the block the two agree
  (`Representation.IsBlochPosDef`, `Representation.log_blochGaussianIntegral_eq_of_isBlochPosDef`),
  without any invariance under `T_p`.  The calculus of the coset sums of `log det`
  (`Representation.hasDerivAt_deriv_sum_log_det_blochBlockMap`) applies to it.
* **`K(U, j)` is symmetric.**  `Δ^{(k)}(U, j)` is built with the symmetric operator of the form of
  `S-eq:hessian-difference` (`PairConcrete.Data.hessianDifference`).  At `j = J(U)` this is the
  source's `K` (`stepGamma_current`, where the inverses exist: `PairConcrete.Data.LandauInvertible`,
  `stepUnitForm_current_eq_unitForm`), so `𝓕_𝒪(U, J(U))` does not depend on the choice; `Θ` and
  `𝓕_{jj}` are those of the corrected form (`stepUnitForm`): `Θ(U)` reads `H₁(U, J(U))`, `Θ₁` gains
  the term of `∂_j H₁[𝐇(1) A₁]`, and `𝓕_{jj}` lacks the contribution of the quadratic part
  `-2 ⟨∂_j H₁[j] h C̃^{(2)}(B'), j⟩` of `Δ(1, j)`; the antisymmetric part of the source's form is
  `⟨D(i[φ_{A'}, φ_A]), j⟩`
  (`PairConcrete.Data.hessianDifferenceForm_apply_sub_apply_swap`).  At `U = 1` it vanishes on
  the currents `𝐇(1) A₁` (`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`, in
  `Core/HessianDifferenceOne.lean`), among which the leg `j₁` of step (c) along which the source
  evaluates `𝓕_{jj}` (`ZeroCouplingSetting.eventually_windowCurrentLeg_eq_hessLin`).

## References

* Supplement `S-prop:current-terms` (steps (a)–(c)), `S-eq:step-form`, `S-eq:g-one-inverse`,
  `S-eq:current-term-determinant`.
* Core `def:unit-average`(iii), `def:unit-form`(iii), `def:unit-walks`(iii).
-/

@[expose] public section

open LinearMap (BilinForm)
open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-! ### `Γ(U, j)` -/

/-- **`Γ(U, j) = C^* Δ^{(k)}(U, j) C`** (Supplement `S-prop:current-terms`(b): the operator
`𝒫^* Δ^{(k)}(U, j) 𝒫`, `𝒫 = C`), the operator `starGammaOf` of the form of the step with the
current `j` (`stepUnitForm`). -/
def stepGamma (j : Form1 N (SequenceAverages.N0 d.S)) :
    Module.End ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :=
  d.starGammaOf hG (stepUnitForm hG d j)

variable {hG d}

/-- **`Γ(U, J(U)) = Γ`** (Supplement `S-prop:current-terms`(b): "by (a),
`Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`"), at a configuration in `G^c` whose current is `J(U)`, where the
inverses of Core `def:landau-operators`(iv) exist (`PairConcrete.Data.LandauInvertible`,
`stepUnitForm_current_eq_unitForm`);
`stepUnitForm_current` is the identity of the forms without this hypothesis, with the inverses
taken block by block. -/
theorem stepGamma_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (PairConcrete.aC d.S) hG d.U)
    (hL : d.pair.LandauInvertible hG) :
    d.stepGamma hG d.J = d.starGamma hG := by
  rw [stepGamma, stepUnitForm_current_eq_unitForm hU hJ hL, starGamma]

/-- `Γ(U, j)` is symmetric, for every current `j`: it is the operator of a quadratic form. -/
theorem isSymmetric_stepGamma (j : Form1 N (SequenceAverages.N0 d.S)) :
    (d.stepGamma hG j).IsSymmetric :=
  isSymmetric_starGammaOf _

/-! ### `𝓕_𝒪(U, j)`, `Θ_𝒪(U)` and `𝓕_{jj}` -/

variable (hG d)
variable [NeZero m] (hS : d.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

/-- **`𝓕_𝒪(U, j)`** (Supplement `S-prop:current-terms`(b)): the difference of log-determinants
`-½ log det Γ(U, j)_𝒪 + ½ log det Γ(U, 0)_𝒪`, with the blocks of `Γ(U, j)` (`stepGamma`) on the
real Bloch block `O` of the translations acting through `φ`, for a real current `j` with values
in `𝔤` (read as one of upstream's `1`-forms by `LieSpace.valForm1L2`).

It is the source's `𝓕` only where the data and the current are invariant under the translations
`T_p = ker ψ₀`, so that `Γ(U, j)` commutes with them and its determinant is the product of those
of its blocks (`Representation.IsKerIntertwining.det_eq_prod_det_blochBlockMap`); the blocks are
compressions, so that the definition is total. -/
def currentLogDet (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))) : ℝ :=
  -(2 : ℝ)⁻¹ *
    (Real.log (LinearMap.det (blochBlockMap (d.sets.starRep hS φ (LieSpace hG))
        (d.sets.starRep hS φ (LieSpace hG)) ψ₀
        (d.stepGamma hG (LieSpace.valForm1L2 hG _ j)) O)) -
      Real.log (LinearMap.det (blochBlockMap (d.sets.starRep hS φ (LieSpace hG))
        (d.sets.starRep hS φ (LieSpace hG)) ψ₀ (d.stepGamma hG 0) O)))

variable (C : Submodule ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))))

/-- **`𝓕_𝒪(U, j)` on a space `C` of currents**: the restriction of `currentLogDet` to `C`. -/
def currentLogDetOn (j : C) : ℝ :=
  d.currentLogDet hG hS φ ψ₀ O j

/-- **`Θ_𝒪(U)`** (Supplement `S-prop:current-terms`(c): `∂_j 𝓕(U, 0)[j] = ⟨j, Θ(U)⟩`) along a
space `C` of currents: the gradient of `j ↦ 𝓕_𝒪(U, j)` on `C` at `j = 0` for the source's pairing
`⟨j, j'⟩ = Σ η⁴ tr j j'` (`re_pairForm1_currentGradient`), that is `η⁻⁴` times the `ℓ²` gradient
(`gradient_currentLogDetOn`), with `η = a₀`.  The source takes it along the currents invariant
under `T_p`, the space on which `𝓕_𝒪` is analytic. -/
def currentGradient : C :=
  (SequenceAverages.a0 d.S ^ 4)⁻¹ • gradient (d.currentLogDetOn hG hS φ ψ₀ O C) 0

/-- **The second derivative `∂_j² 𝓕_𝒪(U, 0)`** along a space `C` of currents (Supplement
`S-prop:current-terms`(c): at `U = 1` it is `𝓕_{jj} = ∂_j² 𝓕(1, 0)`), as a bilinear form. -/
def currentHessian : C →L[ℝ] C →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (d.currentLogDetOn hG hS φ ψ₀ O C)) 0

/-- **`log Z_𝒪[Δ^{(k)}(U, j)]`** (Supplement `S-prop:current-terms`(b), the normalisation of the
form of the step with the current `j`, restricted to the coset): `blochLogNormalisation` with
`Γ(U, j)` (`stepGamma`) in place of `Γ`,
`-log |det (L q)_𝒪| + log ∫_{X_𝒪} e^{-⟨B̃, Γ(U, j)_𝒪 B̃⟩/2} dB̃`.  At `j = J(U)` it is
`blochLogNormalisation` where the inverses exist
(`blochLogNormalisation_eq_stepBlochLogNormalisation`);
at `j = 0` it is the source's `log ∫ δ(Q̃B') e^{-⟨B', Δ^{(k)}(U, 0) B'⟩/2} dB'` on the coset. -/
def stepBlochLogNormalisation (j : Form1 N (SequenceAverages.N0 d.S)) : ℝ :=
  -Real.log |LinearMap.det (blochBlockMap (d.sets.coarseRep hS φ (LieSpace hG))
      (d.sets.coarseRep hS φ (LieSpace hG)) ψ₀ (d.centralMap hG) O)| +
    Real.log ((d.sets.starRep hS φ (LieSpace hG)).blochGaussianIntegral ψ₀ (d.stepGamma hG j) O)

variable {hG d hS φ ψ₀ O C}

/-- **`𝓕_𝒪(U, 0) = 0`** (Supplement `S-eq:current-term-determinant`). -/
@[simp]
theorem currentLogDet_zero : d.currentLogDet hG hS φ ψ₀ O 0 = 0 := by
  simp [currentLogDet]

/-- `𝓕_𝒪(U, 0) = 0` on every space of currents. -/
@[simp]
theorem currentLogDetOn_zero : d.currentLogDetOn hG hS φ ψ₀ O C 0 = 0 :=
  currentLogDet_zero

/-- **The `ℓ²` gradient of `𝓕_𝒪(U, ·)` on `C` at `0` is `η⁴ Θ_𝒪(U)`.** -/
theorem gradient_currentLogDetOn :
    gradient (d.currentLogDetOn hG hS φ ψ₀ O C) 0 =
      SequenceAverages.a0 d.S ^ 4 • d.currentGradient hG hS φ ψ₀ O C := by
  rw [currentGradient, smul_inv_smul₀ (pow_ne_zero _ (SequenceAverages.a0_pos _).ne')]

/-- **`⟨j, Θ_𝒪(U)⟩ = ∂_j 𝓕_𝒪(U, 0)[j]`** (Supplement `S-prop:current-terms`(c)) for `j ∈ C`, with
the source's pairing `⟨j, j'⟩ = Σ η⁴ tr j j'`, where `j ↦ 𝓕_𝒪(U, j)` is differentiable on `C` at
`0`. -/
theorem re_pairForm1_currentGradient
    (h : DifferentiableAt ℝ (d.currentLogDetOn hG hS φ ψ₀ O C) 0) (j : C) :
    (ConcretePairing.pairForm1 (PairConcrete.aC d.S) (LieSpace.valForm1L2 hG _ j)
        (LieSpace.valForm1L2 hG (SequenceAverages.N0 d.S) (d.currentGradient hG hS φ ψ₀ O C))).re =
      fderiv ℝ (d.currentLogDetOn hG hS φ ψ₀ O C) 0 j := by
  rw [LieSpace.re_pairForm1_valForm1L2, ← Submodule.coe_inner, ← real_inner_smul_right,
    ← gradient_currentLogDetOn, real_inner_comm]
  exact h.hasGradientAt.hasFDerivAt.fderiv ▸ rfl

/-- **`log Z_𝒪` is the normalisation of the form of the step at the current `J(U)`** (Supplement
`S-prop:current-terms`(b): "by (a), `Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`"), at a configuration in `G^c`
whose current is `J(U)`, where the inverses of Core `def:landau-operators`(iv) exist
(`PairConcrete.Data.LandauInvertible`, `stepGamma_current`). -/
theorem blochLogNormalisation_eq_stepBlochLogNormalisation
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) (hJ : d.J = current (PairConcrete.aC d.S) hG d.U)
    (hL : d.pair.LandauInvertible hG) :
    d.blochLogNormalisation hG hS φ ψ₀ O = d.stepBlochLogNormalisation hG hS φ ψ₀ O d.J := by
  rw [blochLogNormalisation, stepBlochLogNormalisation, stepGamma_current hU hJ hL]

/-- **The normalisation of the form of the step at a current is that at `0` plus `𝓕_𝒪`**
(Supplement `S-prop:current-terms`(b)): for a real current `j`, read as the `1`-form `j'`, where
the forms of `Γ(U, j')` and `Γ(U, 0)` are positive definite on the block of the coset,
`log Z_𝒪[Δ^{(k)}(U, j)] = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, j)`.  Each Gaussian integral is
`(2π)^{dim X_𝒪 / 2} det(Γ_𝒪)^{-1/2}`
(`Representation.log_blochGaussianIntegral_eq_of_isBlochPosDef`); neither the data nor the current
need be invariant under `T_p`. -/
theorem stepBlochLogNormalisation_eq_add_currentLogDet {j' : Form1 N (SequenceAverages.N0 d.S)}
    {j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))}
    (hj : LieSpace.valForm1L2 hG _ j = j')
    (hΓ : (d.sets.starRep hS φ (LieSpace hG)).IsBlochPosDef ψ₀ (d.stepGamma hG j') O)
    (hΓ₀ : (d.sets.starRep hS φ (LieSpace hG)).IsBlochPosDef ψ₀ (d.stepGamma hG 0) O) :
    d.stepBlochLogNormalisation hG hS φ ψ₀ O j' =
      d.stepBlochLogNormalisation hG hS φ ψ₀ O 0 + d.currentLogDet hG hS φ ψ₀ O j := by
  subst hj
  rw [stepBlochLogNormalisation, stepBlochLogNormalisation, currentLogDet,
    log_blochGaussianIntegral_eq_of_isBlochPosDef (isSymmetric_stepGamma _) hΓ,
    log_blochGaussianIntegral_eq_of_isBlochPosDef (isSymmetric_stepGamma _) hΓ₀]
  ring

/-- **The restriction of `log Z` to a coset, with the determinant of the current** (Supplement
`S-prop:current-terms`(b), the first half of `S-eq:current-term-determinant`): at a configuration
in `G^c` whose current is `J(U)`, where the inverses of Core `def:landau-operators`(iv) exist
(`PairConcrete.Data.LandauInvertible`), for the real current `j` of `J(U)`, and where the forms
of `Γ` and `Γ(U, 0)` are positive definite on the block of the coset,
`log Z_𝒪(U) = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, J(U))`: the normalisation of the form at `j = 0`
restricted to the coset (`stepBlochLogNormalisation`), plus `𝓕_𝒪(U, J(U))`.  The data need not be
invariant under `T_p`: on each block the Gaussian integrals read only the blocks of the forms. -/
theorem blochLogNormalisation_eq_add_currentLogDet (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (PairConcrete.aC d.S) hG d.U)
    (hL : d.pair.LandauInvertible hG)
    {j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))}
    (hj : LieSpace.valForm1L2 hG _ j = d.J)
    (hΓ : (d.sets.starRep hS φ (LieSpace hG)).IsBlochPosDef ψ₀ (d.starGamma hG) O)
    (hΓ₀ : (d.sets.starRep hS φ (LieSpace hG)).IsBlochPosDef ψ₀ (d.stepGamma hG 0) O) :
    d.blochLogNormalisation hG hS φ ψ₀ O =
      d.stepBlochLogNormalisation hG hS φ ψ₀ O 0 + d.currentLogDet hG hS φ ψ₀ O j := by
  rw [blochLogNormalisation_eq_stepBlochLogNormalisation hU hJ hL]
  refine stepBlochLogNormalisation_eq_add_currentLogDet hj (fun v hv hv0 ↦ ?_) hΓ₀
  rw [stepGamma_current hU hJ hL]
  exact hΓ v hv hv0

end UnitFormData

end WilsonLoop

end CoreLean
