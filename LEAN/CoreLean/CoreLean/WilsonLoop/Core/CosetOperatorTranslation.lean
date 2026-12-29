module

public import CoreLean.WilsonLoop.Core.CosetFeynmanGauge
public import CoreLean.WilsonLoop.Core.TranslationCovariance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CompressionIsometry

/-!
# The operators of the levels and of the cosets are covariant under all the translations

Supplement `S-sec:symbols`, "Cosets" and "Symbols": the operators of the levels at a
configuration `U` (the covariant derivative `D_U`, the Hessian `𝐇 = Δ(U)` and its gauge invariant
part `h(U)`) are covariant under the translations of the torus (`IsTranslationCovariant`),
`D_{θ_{-t} U} = θ_t D_U θ_t⁻¹` for every `t` and every `U` (Core `def:differences`,
`def:hessian`: `D0L_translate`, `hessLin_translate`), and so are the operators of the cosets built
from them (`cosetGhostOperator`, `cosetFeynmanOperator`, `cosetFeynmanGaugeOperator`,
`cosetSchurHessian`, `cosetFeynmanGaugeFactor`).

## Main statements

* `isTranslationCovariant_covariantDerivative`, `isTranslationCovariant_levelHessian`: `D_U` and
  `𝐇 = Δ(U)` are covariant.
* `isTranslationCovariant_gaugeInvariantHessian`: `h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` is covariant.
* `isTranslationCovariant_cosetGhostOperator`, `isTranslationCovariant_cosetFeynmanOperator`,
  `isTranslationCovariant_cosetFeynmanGaugeOperator`, `isTranslationCovariant_cosetSchurHessian`,
  `isTranslationCovariant_cosetFeynmanGaugeFactor`: so are the operators of the cosets.

## References

* Core `def:differences`, `def:hessian`; Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Function LinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {H : Type*} [AddCommGroup H]

/-! ### The operators of the levels and of the cosets -/

section Operators

variable (hG) (φ : H →+ Site n)

/-- **The covariant derivative is covariant under all the translations** (Core
`def:differences`; `D0L_translate`): `D_{θ_{-t} U} = θ_t D_U θ_t⁻¹`. -/
theorem isTranslationCovariant_covariantDerivative (a : ℂ) :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (bondTranslationRep φ hG)
      (covariantDerivative hG a (n := n)) :=
  ⟨fun g U ↦ eq_linHom_apply_iff.2 <| compressForm01L2_comp_siteTranslationRep φ φ g fun l ↦ by
    have hl : (fun x ↦ l (φ g.toAdd + x)) = fun x ↦ l (x - -φ g.toAdd) :=
      funext fun x ↦ by rw [sub_neg_eq_add, add_comm]
    change SequenceOperators.D0L a _ _ = fun μ x ↦ SequenceOperators.D0L a U l μ _
    rw [hl, D0L_translate]
    funext μ x
    rw [translateForm_apply, sub_neg_eq_add, add_comm]⟩

variable [NeZero n] [Fintype H] (ψ₀ : AddChar H ℂ)

/-- **The ghost operator of the cosets `Dᵀ D + P₀` is covariant under all the translations**:
`D` is covariant, and `P₀` commutes with the translations. -/
theorem isTranslationCovariant_cosetGhostOperator :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (siteTranslationRep φ hG)
      (cosetGhostOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp hD).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The projection of the cosets `Π̃ = D (Dᵀ D + P₀)⁻¹ Dᵀ` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetRangeProj :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetRangeProj hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  hD.comp ((isTranslationCovariant_cosetGhostOperator hG φ ψ₀).ringInverse.comp
    (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- `1 - Π̃` is covariant under all the translations. -/
theorem isTranslationCovariant_one_sub_cosetRangeProj :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      fun U : Config N n ↦ 1 - cosetRangeProj hG φ ψ₀ U :=
  (IsTranslationCovariant.one φ _).sub (isTranslationCovariant_cosetRangeProj hG φ ψ₀)

variable [NeZero N]

omit [Fintype H] in
/-- **The Hessian is covariant under all the translations** (Core `def:hessian`;
`hessLin_translate`): `Δ(θ_{-t} U) = θ_t Δ(U) θ_t⁻¹`. -/
theorem isTranslationCovariant_levelHessian :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (levelHessian hG (n := n)) :=
  ⟨fun g U ↦ eq_linHom_apply_iff.2 <| compressForm1L2_comp_bondTranslationRep φ φ g fun B ↦ by
    have hB : (fun μ x ↦ B μ (φ g.toAdd + x)) = translateForm (-φ g.toAdd) B :=
      funext fun μ ↦ funext fun x ↦ by rw [translateForm_apply, sub_neg_eq_add, add_comm]
    change hessLin 1 hG one_ne_zero _ _ = fun μ x ↦ hessLin 1 hG one_ne_zero U B μ _
    rw [hB, hessLin_translate]
    funext μ x
    rw [translateForm_apply, sub_neg_eq_add, add_comm]⟩

omit [Fintype H] in
/-- **The gauge invariant part of the Hessian `h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` is covariant under
all the translations** (`gaugeInvariantHessian`): the translations are isometries which carry
`Δ(U)` to `Δ(θ_{-t} U)` and the range of `D_U` onto that of `D_{θ_{-t} U}`
(`projCompress_orthogonal_range_map_apply`). -/
theorem isTranslationCovariant_gaugeInvariantHessian :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (gaugeInvariantHessian hG (n := n)) := by
  refine ⟨fun g U ↦ eq_linHom_apply_iff.2 (LinearMap.ext fun f ↦ ?_)⟩
  have hH := LinearMap.congr_fun (eq_linHom_apply_iff.1
    ((isTranslationCovariant_levelHessian hG φ).apply_translate g U))
  have hD := eq_linHom_apply_iff.1
    ((isTranslationCovariant_covariantDerivative hG φ 1).apply_translate g U)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gaugeInvariantHessian, gaugeInvariantHessian]
  exact projCompress_orthogonal_range_map_apply (isUnitary_bondTranslationRep.linearIsometryEquiv g)
    (fun f ↦ (hH f).symm)
    ((isUnitary_siteTranslationRep (φ := φ)).linearIsometryEquiv g).toLinearEquiv hD f

/-- **The Feynman operator of the cosets `(1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` is covariant under
all the translations.** -/
theorem isTranslationCovariant_cosetFeynmanOperator :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetFeynmanOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  have hP := isTranslationCovariant_one_sub_cosetRangeProj hG φ ψ₀
  (((hP.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp
    ((isTranslationCovariant_levelHessian hG φ).comp hP)).add
    (hD.comp (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Feynman gauge operator of the cosets `𝐇 + D Dᵀ + Q₀` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetFeynmanGaugeOperator :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetFeynmanGaugeOperator hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  ((isTranslationCovariant_levelHessian hG φ).add
    (hD.comp (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Schur Hessian of the cosets `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇` is covariant under all the
translations.** -/
theorem isTranslationCovariant_cosetSchurHessian :
    IsTranslationCovariant φ (bondTranslationRep φ hG) (bondTranslationRep φ hG)
      (cosetSchurHessian hG φ ψ₀ (n := n)) :=
  have hH := isTranslationCovariant_levelHessian hG φ
  have hP := isTranslationCovariant_one_sub_cosetRangeProj hG φ ψ₀
  hH.sub (hH.comp (hP.comp ((isTranslationCovariant_cosetFeynmanOperator hG φ ψ₀).ringInverse.comp
    ((hP.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp hH))))

/-- **The factor `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` of the Feynman gauge determinant on the `0`-forms is
covariant under all the translations.** -/
theorem isTranslationCovariant_cosetFeynmanGaugeFactor :
    IsTranslationCovariant φ (siteTranslationRep φ hG) (siteTranslationRep φ hG)
      (cosetFeynmanGaugeFactor hG φ ψ₀ (n := n)) :=
  have hD := isTranslationCovariant_covariantDerivative hG φ 1
  have hΓ := (isTranslationCovariant_cosetGhostOperator hG φ ψ₀).ringInverse
  (IsTranslationCovariant.one φ _).add (hΓ.comp (hΓ.comp
    ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp
      ((isTranslationCovariant_cosetSchurHessian hG φ ψ₀).comp hD))))

end Operators

end CoreLean.WilsonLoop
