import CoreLean.WilsonLoop.Core.BlochNormalisation
import CoreLean.WilsonLoop.Core.StepForm
import CoreLean.WilsonLoop.GaugeGroup.LieL2
import Mathlib.Analysis.Calculus.Gradient.Basic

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
  (`stepGamma`), which is `starGamma` at `j = J(U)`;
* `𝓕_𝒪(U, j)` on the block of a coset, for a real current `j` with values in `𝔤` (`currentLogDet`),
  its gradient `Θ_𝒪(U)` at `j = 0` for the source's pairing `⟨·, ·⟩` (`currentGradient`) and its
  second derivative `𝓕_{jj}` at `j = 0` (`currentHessian`);

and proves that the restriction of `log Z` to a coset is that of the normalisation of the form at
`j = 0` plus `𝓕_𝒪(U, J(U))` (`blochLogNormalisation_eq_add_currentLogDet`), the first half of
`S-eq:current-term-determinant`.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.stepGamma hG d j`: `Γ(U, j) = C^* Δ^{(k)}(U, j) C`.
* `CoreLean.WilsonLoop.UnitFormData.currentLogDet hG d hS φ ψ₀ O j`: `𝓕_𝒪(U, j)`.
* `CoreLean.WilsonLoop.UnitFormData.currentGradient`, `UnitFormData.currentHessian`: `Θ_𝒪(U)` and
  `∂_j² 𝓕_𝒪(U, 0)`, which is `𝓕_{jj}` at `U = 1`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.re_pairForm1_valForm1L2`: on the `𝔤`-valued currents, the real
  part of the pairing `⟨j, j'⟩` at the spacing `a` is `a⁴` times their `ℓ²` scalar product.
* `CoreLean.WilsonLoop.UnitFormData.stepGamma_current`: `Γ(U, J(U)) = Γ` (step (a)).
* `CoreLean.WilsonLoop.UnitFormData.currentLogDet_zero`: `𝓕_𝒪(U, 0) = 0`.
* `CoreLean.WilsonLoop.UnitFormData.re_pairForm1_currentGradient`:
  `⟨j, Θ_𝒪(U)⟩ = ∂_j 𝓕_𝒪(U, 0)[j]`, and `gradient_currentLogDet`: the `ℓ²` gradient is `η⁴ Θ`.
* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation_eq_add_currentLogDet`:
  `log Z_𝒪(U) = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, J(U))`.

## Implementation notes

* **The current is real.**  The source's `j` is a fine `1`-form with values in `𝔤`; here it is an
  element of the `ℓ²` space of such forms (`LieSpace.L2`), read as one of upstream's `1`-forms by
  `LieSpace.valForm1L2`, so that `𝓕_{jj}` is a second derivative.  The source's pairing
  `⟨j, j'⟩ = Σ η⁴ tr j j'` (`ConcretePairing.pairForm1` at `η = a₀`) is `η⁴` times the `ℓ²`
  scalar product, so that `Θ` is `η⁻⁴` times the `ℓ²` gradient (`gradient_currentLogDet`).
* **The determinants are those of the blocks.**  `𝓕_𝒪` is defined with the determinants of the
  blocks `Γ_𝒪` (`Representation.blochBlockMap`, compressions), as `blochLogNormalisation` is with
  their Gaussian integrals; at data invariant under `T_p` and positive forms the two agree
  (`Representation.IsKerIntertwining.log_blochGaussianIntegral_eq`).  The calculus of the coset
  sums of `log det` (`Representation.hasDerivAt_deriv_sum_log_det_blochBlockMap`) applies to it.
* **`K(U, j)` is symmetric.**  `Δ^{(k)}(U, j)` is built with the symmetric operator of the form of
  `S-eq:hessian-difference` (`PairConcrete.Data.hessianDifference`).  At `j = J(U)` this is the
  source's `K` (`stepGamma_current`), so `𝓕_𝒪(U, J(U))` and `Θ` do not depend on the choice; the
  antisymmetric part of the source's form is `⟨D(i[φ_{A'}, φ_A]), j⟩`
  (`PairConcrete.Data.hessianDifferenceForm_apply_sub_apply_swap`).  Informally it vanishes on the
  currents `j` with `D^T j = 0`, among which the leg `j₁ = Q^T Δ B` of step (c) along which the
  source evaluates `𝓕_{jj}`; this is not proved here.

## References

* Supplement `S-prop:current-terms` (steps (a)–(c)), `S-eq:step-form`, `S-eq:g-one-inverse`,
  `S-eq:current-term-determinant`.
* Core `def:unit-average`(iii), `def:unit-form`(iii), `def:unit-walks`(iii).
-/

open LinearMap (BilinForm)
open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### The source's pairing of the currents -/

/-- **The pairing at the spacing `a` is `a⁴` times the pairing at the spacing `1`.** -/
theorem pair1_eq_pow_mul_pair1_one {n : ℕ} [NeZero n] (a : ℂ) (A A' : Form1 N n) :
    pair1 a A A' = a ^ 4 * pair1 1 A A' := by
  simp only [pair1, pair0, one_pow, one_mul, Finset.mul_sum]

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The source's pairing of `𝔤`-valued `1`-forms is `a⁴` times their `ℓ²` scalar product**:
`Re ⟨j, j'⟩ = a⁴ ⟪j, j'⟫` for the pairing `ConcretePairing.pairForm1` at a real spacing `a`. -/
theorem re_pairForm1_valForm1L2 (a : ℝ) (f f' : L2 hG (Fin 4 × Site n)) :
    (ConcretePairing.pairForm1 (a : ℂ) (valForm1L2 hG n f) (valForm1L2 hG n f')).re =
      a ^ 4 * inner ℝ f f' := by
  rw [ConcretePairing.pairForm1_apply, pair1_eq_pow_mul_pair1_one, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, ← inner_projForm1L2, projForm1L2_valForm1L2]

end GaugeGroup.LieSpace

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
`Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`"), at a configuration in `G^c` whose current is `J(U)`. -/
theorem stepGamma_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (PairConcrete.aC d.S) hG d.U) : d.stepGamma hG d.J = d.starGamma hG := by
  rw [stepGamma, stepUnitForm_current hU hJ, starGamma]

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

/-- **`Θ_𝒪(U)`** (Supplement `S-prop:current-terms`(c): `∂_j 𝓕(U, 0)[j] = ⟨j, Θ(U)⟩`): the
gradient of `j ↦ 𝓕_𝒪(U, j)` at `j = 0` for the source's pairing `⟨j, j'⟩ = Σ η⁴ tr j j'`
(`re_pairForm1_currentGradient`), that is `η⁻⁴` times the `ℓ²` gradient
(`gradient_currentLogDet`), with `η = a₀`. -/
def currentGradient : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S)) :=
  (SequenceAverages.a0 d.S ^ 4)⁻¹ • gradient (d.currentLogDet hG hS φ ψ₀ O) 0

/-- **The second derivative `∂_j² 𝓕_𝒪(U, 0)`** (Supplement `S-prop:current-terms`(c): at `U = 1`
it is `𝓕_{jj} = ∂_j² 𝓕(1, 0)`), as a bilinear form of the currents. -/
def currentHessian :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S)) →L[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S)) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (d.currentLogDet hG hS φ ψ₀ O)) 0

variable {hG d hS φ ψ₀ O}

/-- **`𝓕_𝒪(U, 0) = 0`** (Supplement `S-eq:current-term-determinant`). -/
@[simp]
theorem currentLogDet_zero : d.currentLogDet hG hS φ ψ₀ O 0 = 0 := by
  simp [currentLogDet]

/-- **The `ℓ²` gradient of `𝓕_𝒪(U, ·)` at `0` is `η⁴ Θ_𝒪(U)`.** -/
theorem gradient_currentLogDet :
    gradient (d.currentLogDet hG hS φ ψ₀ O) 0 =
      SequenceAverages.a0 d.S ^ 4 • d.currentGradient hG hS φ ψ₀ O := by
  rw [currentGradient, smul_inv_smul₀ (pow_ne_zero _ (SequenceAverages.a0_pos _).ne')]

/-- **`⟨j, Θ_𝒪(U)⟩ = ∂_j 𝓕_𝒪(U, 0)[j]`** (Supplement `S-prop:current-terms`(c)), with the source's
pairing `⟨j, j'⟩ = Σ η⁴ tr j j'`, where `j ↦ 𝓕_𝒪(U, j)` is differentiable at `0`. -/
theorem re_pairForm1_currentGradient (h : DifferentiableAt ℝ (d.currentLogDet hG hS φ ψ₀ O) 0)
    (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))) :
    (ConcretePairing.pairForm1 (PairConcrete.aC d.S) (LieSpace.valForm1L2 hG _ j)
        (LieSpace.valForm1L2 hG _ (d.currentGradient hG hS φ ψ₀ O))).re =
      fderiv ℝ (d.currentLogDet hG hS φ ψ₀ O) 0 j := by
  rw [LieSpace.re_pairForm1_valForm1L2, ← real_inner_smul_right, ← gradient_currentLogDet,
    real_inner_comm]
  exact h.hasGradientAt.hasFDerivAt.fderiv ▸ rfl

/-- **The restriction of `log Z` to a coset, with the determinant of the current** (Supplement
`S-prop:current-terms`(b), the first half of `S-eq:current-term-determinant`): at a configuration
in `G^c` whose current is `J(U)`, for the real current `j` of `J(U)`, and where the forms of
`Γ(U, J(U))` and `Γ(U, 0)` are positive definite and the operators commute with `T_p`,
`log Z_𝒪(U) = -log |det (L q)_𝒪| + log ∫_{X_𝒪} e^{-⟨B̃, Γ(U, 0)_𝒪 B̃⟩/2} dB̃ + 𝓕_𝒪(U, J(U))`:
the normalisation of the form at `j = 0` restricted to the coset, plus `𝓕_𝒪(U, J(U))`. -/
theorem blochLogNormalisation_eq_add_currentLogDet (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (PairConcrete.aC d.S) hG d.U)
    {j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))}
    (hj : LieSpace.valForm1L2 hG _ j = d.J)
    (hf : (d.sets.starRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.starRep hS φ (LieSpace hG))
      ψ₀ (d.starGamma hG)) (hΓ : (unitRealForm hG d d.sets.starBonds).PosDef)
    (hf₀ : (d.sets.starRep hS φ (LieSpace hG)).IsKerIntertwining
      (d.sets.starRep hS φ (LieSpace hG)) ψ₀ (d.stepGamma hG 0))
    (hΓ₀ : (lieQuadForm hG (stepUnitForm hG d 0) d.proj d.sets.starBonds).PosDef)
    (hO : O ∈ Finset.univ.image ψ₀.blochPair) :
    d.blochLogNormalisation hG hS φ ψ₀ O =
      -Real.log |LinearMap.det (blochBlockMap (d.sets.coarseRep hS φ (LieSpace hG))
          (d.sets.coarseRep hS φ (LieSpace hG)) ψ₀ (d.centralMap hG) O)| +
        Real.log ((d.sets.starRep hS φ (LieSpace hG)).blochGaussianIntegral ψ₀
          (d.stepGamma hG 0) O) +
        d.currentLogDet hG hS φ ψ₀ O j := by
  rw [blochLogNormalisation, currentLogDet, hj, stepGamma_current hU hJ,
    hf.log_blochGaussianIntegral_eq (isPositive_starGamma hΓ) (isUnit_starGamma hΓ) hO,
    hf₀.log_blochGaussianIntegral_eq (isPositive_starGammaOf hΓ₀) (isUnit_starGammaOf hΓ₀) hO]
  ring

end UnitFormData

end WilsonLoop

end CoreLean
