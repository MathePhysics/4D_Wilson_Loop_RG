module

public import Mathlib.MeasureTheory.Integral.Prod
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section

/-!
# Complex Gaussian integrals of block-diagonal forms, and linear changes of variables

For complex forms `Q₁` on `E₁` and `Q₂` on `E₂` (`ProbabilityTheory.complexGaussianIntegral`), the
block-diagonal form `Q₁ ⊕ Q₂` on `E₁ × E₂` defines the product of the two complex Gaussian
"measures": its root is the product of the roots, and the integral of a bilinear combination
`J(f₁(x₁), f₂(x₂))` is `J` of the two integrals,

`∫ J(f₁(x₁), f₂(x₂)) dν_{Q₁ ⊕ Q₂}(x) = J(∫ f₁ dν_{Q₁}, ∫ f₂ dν_{Q₂})`.

This is the step of the proof of the Core's `lem:fluctuation-identity`(iii)
(`Continuum Limit Drafts/BALABAN_CORE.tex`) in which `Q(s)` is the direct sum of the operators of
the linked classes and `ν_{Q(s)}` the product of their measures.  The Core's spaces are spaces of
functions on a disjoint union of sets of bonds, which a linear equivalence identifies with the
product (`ContinuousLinearEquiv.piSumSplit`); the change of variables along a linear equivalence
is the second topic of this file.

## Main definitions

* `ContinuousLinearMap.blockDiagonal Q₁ Q₂`: the block-diagonal form
  `((x₁, x₂), (y₁, y₂)) ↦ Q₁(x₁, y₁) + Q₂(x₂, y₂)` on `E₁ × E₂`.

## Main statements

* `ContinuousLinearMap.apply_prod_eq_blocks`: **a form on a product is the sum of its four blocks**
  `Q(ιᵢ ·, ιⱼ ·)`; `ContinuousLinearMap.IsSymmForm.apply_prod_self`: on the diagonal, for a
  symmetric form, `Q(x, x) = Q₁₁(x₁, x₁) + 2 Q₁₂(x₁, x₂) + Q₂₂(x₂, x₂)`;
  `QuadraticMap.complexForm_apply_prod_self`: the same for the complex form of a real quadratic
  form, with the blocks `(Γ ∘ inl)^c`, `Γ^c(inl ·, inr ·)` and `(Γ ∘ inr)^c`.
* `ContinuousLinearMap.blockDiagonal_bilinearComp_inl`, `…_inr`, `…_inl_inr`, `…_inr_inl`: the
  blocks of `Q₁ ⊕ Q₂`; `ContinuousLinearMap.eq_blockDiagonal_iff`: **a form on a product is the
  block-diagonal form of its diagonal blocks iff its off-diagonal blocks vanish**.
* `ContinuousLinearMap.isSymmForm_blockDiagonal_iff`, `isRePosDef_blockDiagonal_iff`,
  `ProbabilityTheory.blockDiagonal_mem_complexGaussianForms_iff`: `Q₁ ⊕ Q₂ ∈ 𝒬` iff `Q₁, Q₂ ∈ 𝒬`;
  `ProbabilityTheory.bilinearComp_equiv_mem_complexGaussianForms_iff`: `𝒬` is invariant under a
  linear equivalence.
* `ContinuousLinearMap.complexDualMap_blockDiagonal`, `complexDualMap_blockDiagonal_eq_comp`,
  `isInvertible_complexDualMap_blockDiagonal_iff`: `Q₁ ⊕ Q₂` is invertible iff `Q₁` and `Q₂` are;
  `complexInvForm_blockDiagonal_of_isInvertible`, `complexInvForm_blockDiagonal`: the inverse
  form of `Q₁ ⊕ Q₂` at `w₁ ⊕ w₂` is the sum of the inverse forms.
* `ProbabilityTheory.complexGaussianRoot_blockDiagonal`: **the root of `Q₁ ⊕ Q₂` for the product
  measure is the product of the roots**, with no hypothesis on the forms.
* `ProbabilityTheory.complexGaussianIntegral_blockDiagonal_bilin`, `…_smul`: **Fubini's theorem for
  complex Gaussians**; `ProbabilityTheory.ComplexGaussianIntegrable.blockDiagonal_bilin`,
  `…_smul`: the product integrand is integrable, so that the theorem can be iterated.
* `ContinuousLinearMap.complexDualMap_bilinearComp`, `complexDualMap_bilinearComp_equiv`,
  `complexInvForm_bilinearComp_equiv`, `ProbabilityTheory.complexGaussianRoot_map_equiv`,
  `complexGaussianIntegral_map_equiv`, `complexGaussianIntegrable_map_equiv_iff`,
  `MeasureTheory.MeasurePreserving.complexGaussianRoot_comp`,
  `MeasurePreserving.complexGaussianIntegral_comp`,
  `MeasurePreserving.complexGaussianIntegrable_comp_iff`: the dual map, the inverse form, the
  root, the integral and the integrability under a linear change of variables.

## Implementation notes

* The root is the inverse of `∫ e^{-Q(A, A)/2} dμ(A)` (`complexGaussianRoot`), so that its product
  formula is Fubini's theorem for the density, `MeasureTheory.integral_prod_mul`; it needs neither
  the uniqueness of the continuous root on `𝒬` nor any hypothesis on the forms.
* `blockDiagonal` is the bilinear counterpart of `QuadraticMap.prod`; Mathlib writes it inline as
  `B₁.compl₁₂ fst fst + B₂.compl₁₂ snd snd` in `QuadraticMap.polarBilin_prod`.  The name follows
  `Matrix.blockDiagonal` (`Matrix.blockDiag` extracts the blocks); `ContinuousLinearMap.prod` is
  the map `x ↦ (f x, g x)`.
* The blocks of a form `Q` on `E₁ × E₂` are not given names: the block `Qᵢⱼ` is
  `Q.bilinearComp ιᵢ ιⱼ` with `ι₁ = inl`, `ι₂ = inr`, which `simp` evaluates through
  `bilinearComp_apply`, and which the statements of the Core's blocks (`Γ₁₁`, `Γ₁₂`) use as such.

## References

* Core, `lem:fluctuation-identity`(iii), `lem:complex-gaussian`.
-/

open MeasureTheory Complex

noncomputable section

namespace ContinuousLinearMap

/-! ### The block-diagonal form -/

section BlockDiagonal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] (Q₁ : E₁ →L[𝕜] E₁ →L[𝕜] F) (Q₂ : E₂ →L[𝕜] E₂ →L[𝕜] F)

/-- **The block-diagonal form** `Q₁ ⊕ Q₂` on `E₁ × E₂`,
`((x₁, x₂), (y₁, y₂)) ↦ Q₁(x₁, y₁) + Q₂(x₂, y₂)`: the bilinear counterpart of `QuadraticMap.prod`
(see `QuadraticMap.polarBilin_prod`). -/
def blockDiagonal : E₁ × E₂ →L[𝕜] E₁ × E₂ →L[𝕜] F :=
  Q₁.bilinearComp (fst 𝕜 E₁ E₂) (fst 𝕜 E₁ E₂) + Q₂.bilinearComp (snd 𝕜 E₁ E₂) (snd 𝕜 E₁ E₂)

@[simp]
theorem blockDiagonal_apply (x y : E₁ × E₂) :
    Q₁.blockDiagonal Q₂ x y = Q₁ x.1 y.1 + Q₂ x.2 y.2 :=
  rfl

/-- The block of `Q₁ ⊕ Q₂` on the first factor is `Q₁`. -/
@[simp]
theorem blockDiagonal_bilinearComp_inl :
    (Q₁.blockDiagonal Q₂).bilinearComp (inl 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂) = Q₁ := by
  ext
  simp

/-- The block of `Q₁ ⊕ Q₂` on the second factor is `Q₂`. -/
@[simp]
theorem blockDiagonal_bilinearComp_inr :
    (Q₁.blockDiagonal Q₂).bilinearComp (inr 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂) = Q₂ := by
  ext
  simp

/-- The off-diagonal block `E₁ × E₂` of `Q₁ ⊕ Q₂` vanishes. -/
@[simp]
theorem blockDiagonal_bilinearComp_inl_inr :
    (Q₁.blockDiagonal Q₂).bilinearComp (inl 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂) = 0 := by
  ext
  simp

/-- The off-diagonal block `E₂ × E₁` of `Q₁ ⊕ Q₂` vanishes. -/
@[simp]
theorem blockDiagonal_bilinearComp_inr_inl :
    (Q₁.blockDiagonal Q₂).bilinearComp (inr 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂) = 0 := by
  ext
  simp

/-- **A form on a product is the sum of its four blocks**:
`Q(x, y) = Q₁₁(x₁, y₁) + Q₁₂(x₁, y₂) + Q₂₁(x₂, y₁) + Q₂₂(x₂, y₂)`, with the blocks
`Qᵢⱼ = Q(ιᵢ ·, ιⱼ ·)` along the inclusions `ι₁ = inl`, `ι₂ = inr` of the factors. -/
theorem apply_prod_eq_blocks (Q : E₁ × E₂ →L[𝕜] E₁ × E₂ →L[𝕜] F) (x y : E₁ × E₂) :
    Q x y = Q.bilinearComp (inl 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂) x.1 y.1 +
      Q.bilinearComp (inl 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂) x.1 y.2 +
      Q.bilinearComp (inr 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂) x.2 y.1 +
      Q.bilinearComp (inr 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂) x.2 y.2 := by
  conv_lhs => rw [← Prod.fst_add_snd x, ← Prod.fst_add_snd y]
  simp only [map_add, add_apply, bilinearComp_apply, inl_apply, inr_apply]
  abel

/-- **A form on a product is block-diagonal iff its off-diagonal blocks vanish**: `Q` is the
block-diagonal form of its blocks `Q(inl ·, inl ·)` and `Q(inr ·, inr ·)` iff
`Q(inl ·, inr ·) = 0` and `Q(inr ·, inl ·) = 0`. -/
theorem eq_blockDiagonal_iff {Q : E₁ × E₂ →L[𝕜] E₁ × E₂ →L[𝕜] F} :
    Q = (Q.bilinearComp (inl 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂)).blockDiagonal
        (Q.bilinearComp (inr 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂)) ↔
      Q.bilinearComp (inl 𝕜 E₁ E₂) (inr 𝕜 E₁ E₂) = 0 ∧
        Q.bilinearComp (inr 𝕜 E₁ E₂) (inl 𝕜 E₁ E₂) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [h]
    simp
  · refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
    rw [apply_prod_eq_blocks, h₁, h₂, apply_prod_eq_blocks (blockDiagonal _ _)]
    simp

end BlockDiagonal

section Real

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Q₁ ⊕ Q₂` is symmetric iff `Q₁` and `Q₂` are. -/
theorem isSymmForm_blockDiagonal_iff {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] F} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] F} :
    (Q₁.blockDiagonal Q₂).IsSymmForm ↔ Q₁.IsSymmForm ∧ Q₂.IsSymmForm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ by simpa using h (x, 0) (y, 0), fun x y ↦ by
    simpa using h (0, x) (0, y)⟩, fun h x y ↦ by simp [h.1 x.1, h.2 x.2]⟩

/-- `Q₁ ⊕ Q₂` has positive definite real part iff `Q₁` and `Q₂` have. -/
theorem isRePosDef_blockDiagonal_iff {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} :
    (Q₁.blockDiagonal Q₂).IsRePosDef ↔ Q₁.IsRePosDef ∧ Q₂.IsRePosDef := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ by simpa using h (x, 0) (by simp [hx]), fun x hx ↦ by
    simpa using h (0, x) (by simp [hx])⟩, fun h x hx ↦ ?_⟩
  rw [blockDiagonal_apply, Complex.add_re]
  rcases eq_or_ne x.1 0 with h₁ | h₁
  · have h₂ : x.2 ≠ 0 := fun h₂ ↦ hx (Prod.ext h₁ h₂)
    linarith [h.1.re_nonneg x.1, h.2 x.2 h₂]
  · linarith [h.1 x.1 h₁, h.2.re_nonneg x.2]

/-- **A symmetric form on a product on the diagonal**:
`Q(x, x) = Q₁₁(x₁, x₁) + 2 Q₁₂(x₁, x₂) + Q₂₂(x₂, x₂)`, the two off-diagonal blocks being
transposes of each other: the display `⟨A, ΓA⟩ = ⟨A₁, Γ₁₁A₁⟩ + 2⟨A₁, Γ₁₂A₂⟩ + ⟨A₂, Γ₂₂A₂⟩` of the
proof of the Core's `lem:gaussian-conditioning`. -/
theorem IsSymmForm.apply_prod_self {Q : E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] F} (hQ : Q.IsSymmForm)
    (x : E₁ × E₂) :
    Q x x = Q.bilinearComp (inl ℝ E₁ E₂) (inl ℝ E₁ E₂) x.1 x.1 +
      2 • Q.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂) x.1 x.2 +
      Q.bilinearComp (inr ℝ E₁ E₂) (inr ℝ E₁ E₂) x.2 x.2 := by
  rw [apply_prod_eq_blocks, bilinearComp_apply Q _ _ x.2, hQ (inr ℝ E₁ E₂ x.2),
    ← bilinearComp_apply, two_nsmul]
  abel

/-- **`Q^c(·, w)` of a block-diagonal form** is the sum of the two blocks: for
`w = (w₁, w₂) ∈ (E₁ × E₂)^c`, `(Q₁ ⊕ Q₂)^c(·, w) = Q₁^c(·, w|E₁) ⊕ Q₂^c(·, w|E₂)`. -/
theorem complexDualMap_blockDiagonal (Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ) (Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ)
    (w : (E₁ × E₂) × (E₁ × E₂)) :
    (Q₁.blockDiagonal Q₂).complexDualMap w =
      (Q₁.complexDualMap (w.1.1, w.2.1)).coprod (Q₂.complexDualMap (w.1.2, w.2.2)) := by
  ext x <;> simp

/-- **The dual map of a block-diagonal form** is the product of the dual maps, between the
identifications `(E₁ × E₂)^c ≃ E₁^c × E₂^c` (`ContinuousLinearEquiv.prodProdProdComm`) and
`(E₁ × E₂)^* ≃ E₁^* × E₂^*` (`ContinuousLinearMap.coprodEquivL`). -/
theorem complexDualMap_blockDiagonal_eq_comp (Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ)
    (Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ) :
    (Q₁.blockDiagonal Q₂).complexDualMap =
      (coprodEquivL ℝ : _ ≃L[ℝ] (E₁ × E₂ →L[ℝ] ℂ)).toContinuousLinearMap ∘L
        (Q₁.complexDualMap.prodMap Q₂.complexDualMap) ∘L
          (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₁ E₂).toContinuousLinearMap := by
  ext w x <;> simp

/-- **A block-diagonal form is invertible iff its blocks are**: `(Q₁ ⊕ Q₂)^c` is invertible iff
`Q₁^c` and `Q₂^c` are.  A fact of linear algebra, not stated in the Core: it carries the
invertibility of `lem:complex-gaussian`(i) between `Q(s)` and its blocks, where
`lem:fluctuation-identity`(iii) writes `Q(s)` as a direct sum. -/
@[simp]
theorem isInvertible_complexDualMap_blockDiagonal_iff {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} :
    (Q₁.blockDiagonal Q₂).complexDualMap.IsInvertible ↔
      Q₁.complexDualMap.IsInvertible ∧ Q₂.complexDualMap.IsInvertible := by
  simp [complexDualMap_blockDiagonal_eq_comp]

/-- **A block-diagonal form is invertible if its blocks are**: a fact of linear algebra, not
stated in the Core, which carries the invertibility of `lem:complex-gaussian`(i) from the blocks to
`Q(s)`, where `lem:fluctuation-identity`(iii) writes `Q(s)` as a direct sum. -/
theorem isInvertible_complexDualMap_blockDiagonal {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (h₁ : Q₁.complexDualMap.IsInvertible)
    (h₂ : Q₂.complexDualMap.IsInvertible) :
    (Q₁.blockDiagonal Q₂).complexDualMap.IsInvertible :=
  isInvertible_complexDualMap_blockDiagonal_iff.2 ⟨h₁, h₂⟩

/-- **The inverse form of a block-diagonal form is the sum of the inverse forms**:
`⟨w₁ ⊕ w₂, (Q₁ ⊕ Q₂)⁻¹(w₁ ⊕ w₂)⟩ = ⟨w₁, Q₁⁻¹w₁⟩ + ⟨w₂, Q₂⁻¹w₂⟩` for invertible `Q₁`, `Q₂`
(the Core's `lem:complex-gaussian`(i), in the proof of `lem:fluctuation-identity`(iii)). -/
theorem complexInvForm_blockDiagonal_of_isInvertible {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (h₁ : Q₁.complexDualMap.IsInvertible)
    (h₂ : Q₂.complexDualMap.IsInvertible) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) :
    (Q₁.blockDiagonal Q₂).complexInvForm (w₁.coprod w₂) =
      Q₁.complexInvForm w₁ + Q₂.complexInvForm w₂ := by
  set u₁ := Q₁.complexDualMap.inverse w₁
  set u₂ := Q₂.complexDualMap.inverse w₂
  have hu₁ : Q₁.complexDualMap u₁ = w₁ := h₁.self_apply_inverse w₁
  have hu₂ : Q₂.complexDualMap u₂ = w₂ := h₂.self_apply_inverse w₂
  have hu : (Q₁.blockDiagonal Q₂).complexDualMap ((u₁.1, u₂.1), (u₁.2, u₂.2)) =
      w₁.coprod w₂ := by
    rw [complexDualMap_blockDiagonal, hu₁, hu₂]
  rw [complexInvForm_eq_of_isInvertible (isInvertible_complexDualMap_blockDiagonal h₁ h₂) hu,
    complexInvForm_eq_of_isInvertible h₁ hu₁, complexInvForm_eq_of_isInvertible h₂ hu₂]
  simp only [coprod_apply]
  ring

/-- **The inverse form of a block-diagonal form is the sum of the inverse forms**:
`⟨w₁ ⊕ w₂, (Q₁ ⊕ Q₂)⁻¹(w₁ ⊕ w₂)⟩ = ⟨w₁, Q₁⁻¹w₁⟩ + ⟨w₂, Q₂⁻¹w₂⟩` for `Q₁`, `Q₂` in `𝒬`. -/
theorem complexInvForm_blockDiagonal [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (hs₁ : Q₁.IsSymmForm)
    (hp₁ : Q₁.IsRePosDef) (hs₂ : Q₂.IsSymmForm) (hp₂ : Q₂.IsRePosDef) (w₁ : E₁ →L[ℝ] ℂ)
    (w₂ : E₂ →L[ℝ] ℂ) :
    (Q₁.blockDiagonal Q₂).complexInvForm (w₁.coprod w₂) =
      Q₁.complexInvForm w₁ + Q₂.complexInvForm w₂ :=
  complexInvForm_blockDiagonal_of_isInvertible (isInvertible_complexDualMap hs₁ hp₁)
    (isInvertible_complexDualMap hs₂ hp₂) w₁ w₂

end Real

/-! ### Linear changes of variables of the forms -/

section Equiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- **The dual map of a pulled-back form**: `(Q ∘ f)^c(·, u) = Q^c(·, (f u₁, f u₂)) ∘ f` for any
linear map `f`. -/
theorem complexDualMap_bilinearComp (f : E →L[ℝ] E') (Q : E' →L[ℝ] E' →L[ℝ] ℂ) (u : E × E) :
    (Q.bilinearComp f f).complexDualMap u = Q.complexDualMap (f u.1, f u.2) ∘L f := by
  ext x
  simp

/-- **The dual map under a linear equivalence**: `(Q ∘ e)^c = e^* ∘ Q^c ∘ (e × e)`, with `e^*` the
pull-back `w ↦ w ∘ e` of the functionals. -/
theorem complexDualMap_bilinearComp_equiv (e : E ≃L[ℝ] E') (Q : E' →L[ℝ] E' →L[ℝ] ℂ) :
    (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap).complexDualMap =
      (e.symm.arrowCongr (.refl ℝ ℂ)).toContinuousLinearMap ∘L Q.complexDualMap ∘L
        (e.prodCongr e).toContinuousLinearMap := by
  ext u x <;> simp

/-- **The inverse form is invariant under a linear change of variables**: for `e : E ≃ E'`,
`⟨w ∘ e, (Q ∘ e)⁻¹(w ∘ e)⟩ = ⟨w, Q⁻¹w⟩`.  No hypothesis on `Q`: both sides are `0` when `Q` is not
invertible. -/
theorem complexInvForm_bilinearComp_equiv (e : E ≃L[ℝ] E') (Q : E' →L[ℝ] E' →L[ℝ] ℂ)
    (w : E' →L[ℝ] ℂ) :
    (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap).complexInvForm
        (w ∘L e.toContinuousLinearMap) = Q.complexInvForm w := by
  have hw : (e.symm.arrowCongr (.refl ℝ ℂ)).symm (w ∘L e.toContinuousLinearMap) = w := by
    ext
    simp
  rw [complexInvForm, complexInvForm, complexDualMap_bilinearComp_equiv,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  simp only [ContinuousLinearEquiv.coe_coe, coe_comp, Function.comp_apply, hw]
  simp

end Equiv

end ContinuousLinearMap

/-! ### The blocks of a real quadratic form on a product -/

namespace QuadraticMap

open ContinuousLinearMap

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **The complex form of a real quadratic form on a product, by blocks**, on the diagonal:
`Γ^c(A, A) = Γ₁₁(A₁, A₁) + 2 Γ₁₂(A₁, A₂) + Γ₂₂(A₂, A₂)`, with the blocks `Γ₁₁ = (Γ ∘ inl)^c`,
`Γ₁₂ = Γ^c(inl ·, inr ·)` and `Γ₂₂ = (Γ ∘ inr)^c`: the display
`⟨A, ΓA⟩ = ⟨A₁, Γ₁₁A₁⟩ + 2⟨A₁, Γ₁₂A₂⟩ + ⟨A₂, Γ₂₂A₂⟩` of the proof of the Core's
`lem:gaussian-conditioning`, which splits the Gaussian density `e^{-⟨A, ΓA⟩/2}`. -/
theorem complexForm_apply_prod_self (Γ : QuadraticForm ℝ (E₁ × E₂)) (x : E₁) (y : E₂) :
    Γ.complexForm (x, y) (x, y) = (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm x x +
      2 * Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂) x y +
      (Γ.comp (LinearMap.inr ℝ E₁ E₂)).complexForm y y := by
  rw [Γ.isSymmForm_complexForm.apply_prod_self, Γ.complexForm_bilinearComp,
    Γ.complexForm_bilinearComp, coe_inl, coe_inr, two_nsmul, two_mul]

end QuadraticMap

namespace ProbabilityTheory

open ContinuousLinearMap

/-- **`Q₁ ⊕ Q₂ ∈ 𝒬` iff `Q₁ ∈ 𝒬` and `Q₂ ∈ 𝒬`.** -/
theorem blockDiagonal_mem_complexGaussianForms_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} :
    Q₁.blockDiagonal Q₂ ∈ complexGaussianForms (E₁ × E₂) ↔
      Q₁ ∈ complexGaussianForms E₁ ∧ Q₂ ∈ complexGaussianForms E₂ := by
  simp only [mem_complexGaussianForms, isSymmForm_blockDiagonal_iff, isRePosDef_blockDiagonal_iff]
  tauto

/-- **`𝒬` is invariant under a linear equivalence**: `Q ∘ e ∈ 𝒬` iff `Q ∈ 𝒬`. -/
theorem bilinearComp_equiv_mem_complexGaussianForms_iff {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E')
    {Q : E' →L[ℝ] E' →L[ℝ] ℂ} :
    Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap ∈ complexGaussianForms E ↔
      Q ∈ complexGaussianForms E' := by
  refine ⟨fun h ↦ ?_, fun h ↦ bilinearComp_mem_complexGaussianForms h e.injective⟩
  have he : (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap).bilinearComp
      e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap = Q := by
    ext
    simp
  exact he ▸ bilinearComp_mem_complexGaussianForms h e.symm.injective

section Density

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] (Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ) (Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ)

/-- The Gaussian density of `Q₁ ⊕ Q₂` is the product of the two densities. -/
theorem cexp_neg_blockDiagonal_apply_self_div_two (x : E₁ × E₂) :
    cexp (-Q₁.blockDiagonal Q₂ x x / 2) = cexp (-Q₁ x.1 x.1 / 2) * cexp (-Q₂ x.2 x.2 / 2) := by
  rw [← Complex.exp_add, blockDiagonal_apply]
  congr 1
  ring

/-- The density of `Q₁ ⊕ Q₂` times a bilinear combination is the bilinear combination of the
densities times the factors. -/
theorem cexp_neg_blockDiagonal_div_two_smul_bilin {F₁ F₂ F : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (J : F₁ →L[ℂ] F₂ →L[ℂ] F) (x : E₁ × E₂) (a : F₁) (b : F₂) :
    cexp (-Q₁.blockDiagonal Q₂ x x / 2) • J a b =
      J (cexp (-Q₁ x.1 x.1 / 2) • a) (cexp (-Q₂ x.2 x.2 / 2) • b) := by
  rw [cexp_neg_blockDiagonal_apply_self_div_two, map_smul, map_smul, smul_apply, smul_smul,
    mul_comm]

/-- The tilt `e^{-(w₁ ⊕ w₂)(x)}` of a bilinear combination is the bilinear combination of the
tilted factors. -/
theorem cexp_neg_coprod_smul_bilin {F₁ F₂ F : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J : F₁ →L[ℂ] F₂ →L[ℂ] F) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) (x : E₁ × E₂) (a : F₁)
    (b : F₂) :
    cexp (-(w₁.coprod w₂) x) • J a b = J (cexp (-w₁ x.1) • a) (cexp (-w₂ x.2) • b) := by
  rw [map_smul, map_smul, smul_apply, smul_smul, ← Complex.exp_add, coprod_apply, neg_add,
    add_comm]

end Density

/-! ### Products of complex Gaussian measures -/

section Prod

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] (μ₁ : Measure E₁)
  (μ₂ : Measure E₂) [SFinite μ₁] [SFinite μ₂] {F₁ F₂ F : Type*} [NormedAddCommGroup F₁]
  [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The root of a block-diagonal form is the product of the roots**,
`det((Q₁ ⊕ Q₂)/2π)^{1/2} = det(Q₁/2π)^{1/2} det(Q₂/2π)^{1/2}`, for the product measure: Fubini's
theorem for the Gaussian density.  No hypothesis on the forms. -/
theorem complexGaussianRoot_blockDiagonal (Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ)
    (Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ) :
    complexGaussianRoot (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) =
      complexGaussianRoot μ₁ Q₁ * complexGaussianRoot μ₂ Q₂ := by
  rw [complexGaussianRoot, complexGaussianRoot, complexGaussianRoot, ← mul_inv,
    ← integral_prod_mul]
  simp_rw [cexp_neg_blockDiagonal_apply_self_div_two]

/-- **Fubini's theorem for complex Gaussians**, for a product of a scalar and a vector function:
`∫ f₁(x₁) f₂(x₂) dν_{Q₁ ⊕ Q₂}(x) = (∫ f₁ dν_{Q₁}) (∫ f₂ dν_{Q₂})`.  No hypothesis: both sides
vanish when a factor is not integrable against its density, as in `integral_prod_smul`. -/
theorem complexGaussianIntegral_blockDiagonal_smul (Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ)
    (Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ) (f₁ : E₁ → ℂ) (f₂ : E₂ → F) :
    complexGaussianIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (fun x ↦ f₁ x.1 • f₂ x.2) =
      complexGaussianIntegral μ₁ Q₁ f₁ • complexGaussianIntegral μ₂ Q₂ f₂ := by
  have key : ∫ x, cexp (-Q₁.blockDiagonal Q₂ x x / 2) • (f₁ x.1 • f₂ x.2) ∂μ₁.prod μ₂ =
      (∫ x, cexp (-Q₁ x x / 2) • f₁ x ∂μ₁) • ∫ y, cexp (-Q₂ y y / 2) • f₂ y ∂μ₂ := by
    rw [← integral_prod_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [cexp_neg_blockDiagonal_apply_self_div_two, smul_eq_mul, smul_smul]
    congr 1
    ring
  rw [complexGaussianIntegral, key, complexGaussianRoot_blockDiagonal, complexGaussianIntegral,
    complexGaussianIntegral]
  simp only [smul_eq_mul, smul_smul]
  congr 1
  ring

omit [SFinite μ₁] [SFinite μ₂] in
variable {μ₁ μ₂} in
/-- **A bilinear combination of functions integrable against `ν_{Q₁}` and `ν_{Q₂}` is integrable
against `ν_{Q₁ ⊕ Q₂}`**, for a continuous bilinear `J`: the hypothesis of
`complexGaussianIntegral_blockDiagonal_bilin` for the next factor of a product. -/
theorem ComplexGaussianIntegrable.blockDiagonal_bilin (J : F₁ →L[ℂ] F₂ →L[ℂ] F)
    {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (hf₁ : ComplexGaussianIntegrable μ₁ Q₁ f₁) (hf₂ : ComplexGaussianIntegrable μ₂ Q₂ f₂) :
    ComplexGaussianIntegrable (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (fun x ↦ J (f₁ x.1) (f₂ x.2)) := by
  simp_rw [complexGaussianIntegrable_iff, cexp_neg_blockDiagonal_div_two_smul_bilin]
  exact hf₁.integrable.op_fst_snd (by fun_prop) ⟨‖J‖, J.le_opNorm₂⟩ hf₂.integrable

omit [SFinite μ₁] [SFinite μ₂] in
variable {μ₁ μ₂} in
/-- A product `f₁(x₁) f₂(x₂)` of functions integrable against `ν_{Q₁}` and `ν_{Q₂}` is integrable
against `ν_{Q₁ ⊕ Q₂}`. -/
theorem ComplexGaussianIntegrable.blockDiagonal_smul {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} {f₁ : E₁ → ℂ} {f₂ : E₂ → F}
    (hf₁ : ComplexGaussianIntegrable μ₁ Q₁ f₁) (hf₂ : ComplexGaussianIntegrable μ₂ Q₂ f₂) :
    ComplexGaussianIntegrable (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (fun x ↦ f₁ x.1 • f₂ x.2) :=
  hf₁.blockDiagonal_bilin (lsmul ℂ ℂ) hf₂

variable [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F]

/-- **Fubini's theorem for complex Gaussians** (the proof of the Core's
`lem:fluctuation-identity`(iii): "`Q(s)` is the direct sum of the corresponding operators and
`ν_{Q(s)}` the product of their measures"): for a continuous bilinear `J` and functions `f₁`,
`f₂` integrable against the Gaussian densities,
`∫ J(f₁(x₁), f₂(x₂)) dν_{Q₁ ⊕ Q₂}(x) = J(∫ f₁ dν_{Q₁}, ∫ f₂ dν_{Q₂})`. -/
theorem complexGaussianIntegral_blockDiagonal_bilin (J : F₁ →L[ℂ] F₂ →L[ℂ] F)
    {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (hf₁ : ComplexGaussianIntegrable μ₁ Q₁ f₁) (hf₂ : ComplexGaussianIntegrable μ₂ Q₂ f₂) :
    complexGaussianIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (fun x ↦ J (f₁ x.1) (f₂ x.2)) =
      J (complexGaussianIntegral μ₁ Q₁ f₁) (complexGaussianIntegral μ₂ Q₂ f₂) := by
  simp only [complexGaussianIntegral, complexGaussianRoot_blockDiagonal, map_smul, smul_apply,
    smul_smul]
  rw [← integral_prod_bilin J hf₁.integrable hf₂.integrable, mul_comm (complexGaussianRoot μ₂ Q₂)]
  exact congrArg _ (integral_congr_ae (.of_forall fun x ↦
    cexp_neg_blockDiagonal_div_two_smul_bilin Q₁ Q₂ J x _ _))

end Prod

/-! ### Linear changes of variables -/

section Equiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  (μ : Measure E) (e : E ≃L[ℝ] E') {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The root under a linear change of variables**: the root of `Q` for the image measure `e_* μ`
is the root of `Q ∘ e` for `μ`. -/
theorem complexGaussianRoot_map_equiv (Q : E' →L[ℝ] E' →L[ℝ] ℂ) :
    complexGaussianRoot (μ.map e) Q =
      complexGaussianRoot μ (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [complexGaussianRoot, he.integral_map]
  rfl

/-- **The integral under a linear change of variables**: `∫ f dν_Q` for the image measure `e_* μ`
is `∫ f ∘ e dν_{Q ∘ e}` for `μ`. -/
theorem complexGaussianIntegral_map_equiv (Q : E' →L[ℝ] E' →L[ℝ] ℂ) (f : E' → F) :
    complexGaussianIntegral (μ.map e) Q f =
      complexGaussianIntegral μ (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (f ∘ e) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [complexGaussianIntegral, complexGaussianRoot_map_equiv, he.integral_map]
  rfl

/-- **Integrability against `ν_Q` under a linear change of variables**: `f` is integrable against
`ν_Q` for the image measure `e_* μ` iff `f ∘ e` is integrable against `ν_{Q ∘ e}` for `μ`. -/
theorem complexGaussianIntegrable_map_equiv_iff {Q : E' →L[ℝ] E' →L[ℝ] ℂ} {f : E' → F} :
    ComplexGaussianIntegrable (μ.map e) Q f ↔
      ComplexGaussianIntegrable μ
        (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) (f ∘ e) :=
  e.toHomeomorph.measurableEmbedding.integrable_map_iff

end Equiv

end ProbabilityTheory

namespace MeasureTheory.MeasurePreserving

open ProbabilityTheory

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {μ : Measure E} {ν : Measure E'} {e : E ≃L[ℝ] E'} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The root along a measure-preserving linear equivalence** `e : (E, μ) → (E', ν)`: the root of
`Q ∘ e` for `μ` is the root of `Q` for `ν` (as `MeasurePreserving.integral_comp`). -/
theorem complexGaussianRoot_comp (he : MeasurePreserving e μ ν) (Q : E' →L[ℝ] E' →L[ℝ] ℂ) :
    complexGaussianRoot μ (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) =
      complexGaussianRoot ν Q := by
  rw [← he.map_eq, complexGaussianRoot_map_equiv]

/-- **The integral along a measure-preserving linear equivalence** `e : (E, μ) → (E', ν)`:
`∫ f ∘ e dν_{Q ∘ e}` for `μ` is `∫ f dν_Q` for `ν` (as `MeasurePreserving.integral_comp`).  With
the splitting `ContinuousLinearEquiv.piSumSplit` of the functions on a disjoint union it carries
`ν_Q` to the product space, where `complexGaussianIntegral_blockDiagonal_bilin` applies. -/
theorem complexGaussianIntegral_comp (he : MeasurePreserving e μ ν) (Q : E' →L[ℝ] E' →L[ℝ] ℂ)
    (f : E' → F) :
    complexGaussianIntegral μ (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (f ∘ e) = complexGaussianIntegral ν Q f := by
  rw [← he.map_eq, complexGaussianIntegral_map_equiv]

/-- **Integrability against `ν_Q` along a measure-preserving linear equivalence**
`e : (E, μ) → (E', ν)`: `f ∘ e` is integrable against `ν_{Q ∘ e}` for `μ` iff `f` is integrable
against `ν_Q` for `ν`. -/
theorem complexGaussianIntegrable_comp_iff (he : MeasurePreserving e μ ν)
    {Q : E' →L[ℝ] E' →L[ℝ] ℂ} {f : E' → F} :
    ComplexGaussianIntegrable μ (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (f ∘ e) ↔ ComplexGaussianIntegrable ν Q f := by
  rw [← he.map_eq, complexGaussianIntegrable_map_equiv_iff]

end MeasureTheory.MeasurePreserving
