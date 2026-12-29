module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPosDef
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The covariance of an average and its inverse, on complexifications

Let `V`, `V'` be complexifications of finite-dimensional real inner product spaces `E`, `E'`
(`RealForm`), with the adjoint `T^*` for the extended inner products (`RealForm.adjoint`).  For a
complex operator `Δ` of `V` and a complex linear map `Q : V → V'` this file defines the covariance
of the average `Q Δ⁻¹ Q^*` (`RealForm.averageCovariance`) and its inverse `(Q Δ⁻¹ Q^*)⁻¹`
(`RealForm.blockFormInverse`), the operators `LinearMap.averageCovariance` and
`LinearMap.blockFormInverse` for the extended inner products
(`RealForm.toWithInner_conj_blockFormInverse`), and proves that

* the complex extensions of the operators of `E`, `E'` are the operators of the extensions
  (`RealForm.extend_averageCovariance`, `RealForm.extend_blockFormInverse`);
* for `Δ` positive definite and `Q` onto they are positive definite
  (`RealForm.IsPosDef.averageCovariance`, `RealForm.IsPosDef.blockFormInverse`);
* they depend continuously on `Δ` and `Q` where the inverses are taken at units
  (`ContinuousOn.realFormAverageCovariance`, `ContinuousOn.realFormBlockFormInverse`).

"Covariance" is meant in the sense of probability, as for `LinearMap.averageCovariance`; it is not
the covariance of the averages under gauge transformations.

On the complexified fields of a cell they are the symbols of the operators of the tori, functions
of the momentum: "inverses, projections, and Schur complements are taken fibrewise" (Supplement
`S-sec:symbols`, "Symbols").

## Main definitions

* `RealForm.averageCovariance`, `RealForm.blockFormInverse`.

## References

* Core (`BALABAN_CORE.tex`) `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`
  ("Symbols"), `S-eq:two-brackets`.
-/

@[expose] public section

open Function

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

section Defs

variable (e : RealForm E V) (e' : RealForm E' V')

/-- **The covariance of an average on a complexification** `Q Δ⁻¹ Q^*` (Core `eq:unit-form`,
`Q G_1 Q^*`; Supplement `S-eq:two-brackets`), with the adjoint for the extended inner products:
the operator `LinearMap.averageCovariance` there
(`RealForm.toWithInner_conj_averageCovariance`). -/
def averageCovariance (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') : Module.End ℂ V' :=
  Q ∘ₗ Ring.inverse Δ ∘ₗ e.adjoint e' Q

/-- **The inverse of the covariance of an average on a complexification** `(Q Δ⁻¹ Q^*)⁻¹`
(`RealForm.averageCovariance`), the inverse `(Q G_1 Q^*)⁻¹` in the first term `(Q G_1 Q^*)⁻¹ - 𝖺`
of Core `eq:unit-form`: the operator `LinearMap.blockFormInverse` for the extended inner products
(`RealForm.toWithInner_conj_blockFormInverse`). -/
def blockFormInverse (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') : Module.End ℂ V' :=
  Ring.inverse (e.averageCovariance e' Δ Q)

/-! ### The operators of the inner product spaces -/

/-- **The covariance of the average transported to the inner product spaces is the abstract one**
of the transported maps. -/
theorem toWithInner_conj_averageCovariance (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') :
    e'.toWithInner.conj (e.averageCovariance e' Δ Q) =
      (e.toWithInner.conj Δ).averageCovariance (e.toWithInner.arrowCongr e'.toWithInner Q) := by
  rw [LinearMap.averageCovariance, linearMap_adjoint_arrowCongr, LinearEquiv.ringInverse_conj]
  rfl

/-- **`(Q Δ⁻¹ Q^*)⁻¹` transported to the inner product spaces is the abstract operator** of the
transported maps (`LinearEquiv.ringInverse_conj`). -/
theorem toWithInner_conj_blockFormInverse (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') :
    e'.toWithInner.conj (e.blockFormInverse e' Δ Q) =
      (e.toWithInner.conj Δ).blockFormInverse (e.toWithInner.arrowCongr e'.toWithInner Q) := by
  rw [LinearMap.blockFormInverse, ← toWithInner_conj_averageCovariance,
    LinearEquiv.ringInverse_conj]
  rfl

/-! ### The complex extensions of the operators of real inner product spaces -/

/-- **The extension of the covariance of the average is that of the extensions** (Supplement
`S-sec:symbols`, "Symbols"; `RealForm.extend_ringInverse`). -/
theorem extend_averageCovariance (Δ : Module.End ℝ E) (Q : E →ₗ[ℝ] E') :
    e'.extend (LinearMap.averageCovariance Δ Q) =
      e.averageCovariance e' (e.extend Δ) (e.extendHom e' Q) := by
  rw [LinearMap.averageCovariance, extend_comp_comp_adjoint e, extend_ringInverse,
    averageCovariance]

/-- **The extension of `(Q Δ⁻¹ Q^*)⁻¹` is that of the extensions** (Core `eq:unit-form`;
`RealForm.extend_averageCovariance`, `RealForm.extend_ringInverse`). -/
theorem extend_blockFormInverse (Δ : Module.End ℝ E) (Q : E →ₗ[ℝ] E') :
    e'.extend (LinearMap.blockFormInverse Δ Q) =
      e.blockFormInverse e' (e.extend Δ) (e.extendHom e' Q) := by
  rw [LinearMap.blockFormInverse, extend_ringInverse, extend_averageCovariance e, blockFormInverse]

end Defs

/-! ### Positivity -/

section PosDef

variable {e : RealForm E V} {e' : RealForm E' V'} {Δ : Module.End ℂ V} {Q : V →ₗ[ℂ] V'}

/-- **The covariance of the average is positive definite** for `Δ` positive definite and `Q` onto
(`RealForm.IsPosDef.ringInverse`, `RealForm.IsPosDef.comp_comp_adjoint`). -/
theorem IsPosDef.averageCovariance (hΔ : e.IsPosDef Δ) (hQ : Surjective Q) :
    e'.IsPosDef (e.averageCovariance e' Δ Q) :=
  have := e.finiteDimensional_complex
  hΔ.ringInverse.comp_comp_adjoint hQ

/-- **`(Q Δ⁻¹ Q^*)⁻¹` is positive definite** for `Δ` positive definite and `Q` onto
(`RealForm.IsPosDef.averageCovariance`). -/
theorem IsPosDef.blockFormInverse (hΔ : e.IsPosDef Δ) (hQ : Surjective Q) :
    e'.IsPosDef (e.blockFormInverse e' Δ Q) :=
  have := e'.finiteDimensional_complex
  (hΔ.averageCovariance hQ).ringInverse

/-- **If `Q Δ⁻¹ Q^*` is invertible, so is `Δ`**, on a nontrivial space: at a non-invertible `Δ` the
inverse `Ring.inverse Δ` is `0`, and so is `Q Δ⁻¹ Q^*`. -/
theorem isUnit_of_isUnit_averageCovariance [Nontrivial V']
    (h : IsUnit (e.averageCovariance e' Δ Q)) : IsUnit Δ := by
  by_contra hΔ
  rw [averageCovariance, Ring.inverse_non_unit _ hΔ, LinearMap.zero_comp, LinearMap.comp_zero] at h
  exact not_isUnit_zero h

end PosDef

/-! ### Continuity -/

section Continuity

open scoped LinearMap.ModuleTopology

variable {e : RealForm E V} {e' : RealForm E' V'} {T : Type*} [TopologicalSpace T]
  {Δ : T → Module.End ℂ V} {Q : T → V →ₗ[ℂ] V'} {s : Set T}

/-- **The covariance of the average depends continuously on `Δ` and `Q`** on a set where `Δ` is
invertible, in the module topologies of the spaces of linear maps: the adjoint is continuous
(`RealForm.continuous_adjoint`), and so is `Ring.inverse` at the units
(`ContinuousOn.moduleEnd_ringInverse`). -/
theorem _root_.ContinuousOn.realFormAverageCovariance (hΔc : ContinuousOn Δ s)
    (hQ : ContinuousOn Q s) (hΔ : ∀ t ∈ s, IsUnit (Δ t)) :
    ContinuousOn (fun t ↦ e.averageCovariance e' (Δ t) (Q t)) s :=
  have := e.finiteDimensional_complex
  have := e'.finiteDimensional_complex
  hQ.linearMap_comp ((hΔc.moduleEnd_ringInverse hΔ).linearMap_comp
    ((continuous_adjoint e e').comp_continuousOn hQ))

/-- **`(Q Δ⁻¹ Q^*)⁻¹` depends continuously on `Δ` and `Q`** on a set where `Q Δ⁻¹ Q^*` is invertible
(`ContinuousOn.realFormAverageCovariance`); then so is `Δ`, unless `V'` is trivial
(`RealForm.isUnit_of_isUnit_averageCovariance`).  It is for `Δ` positive definite and `Q` onto
(`RealForm.IsPosDef.averageCovariance`). -/
theorem _root_.ContinuousOn.realFormBlockFormInverse (hΔc : ContinuousOn Δ s)
    (hQ : ContinuousOn Q s) (hM : ∀ t ∈ s, IsUnit (e.averageCovariance e' (Δ t) (Q t))) :
    ContinuousOn (fun t ↦ e.blockFormInverse e' (Δ t) (Q t)) s := by
  have := e'.finiteDimensional_complex
  rcases subsingleton_or_nontrivial V' with _ | _
  · exact (continuousOn_const (c := 0)).congr fun _ _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  · exact (hΔc.realFormAverageCovariance hQ fun t ht ↦
      isUnit_of_isUnit_averageCovariance (hM t ht)).moduleEnd_ringInverse hM

/-- **The covariance of the average depends continuously on `Δ` and `Q`** where `Δ` is invertible
everywhere (`ContinuousOn.realFormAverageCovariance`). -/
theorem _root_.Continuous.realFormAverageCovariance (hΔc : Continuous Δ) (hQ : Continuous Q)
    (hΔ : ∀ t, IsUnit (Δ t)) : Continuous fun t ↦ e.averageCovariance e' (Δ t) (Q t) :=
  continuousOn_univ.1 (hΔc.continuousOn.realFormAverageCovariance hQ.continuousOn fun t _ ↦ hΔ t)

/-- **`(Q Δ⁻¹ Q^*)⁻¹` depends continuously on `Δ` and `Q`** where `Q Δ⁻¹ Q^*` is invertible
everywhere (`ContinuousOn.realFormBlockFormInverse`). -/
theorem _root_.Continuous.realFormBlockFormInverse (hΔc : Continuous Δ) (hQ : Continuous Q)
    (hM : ∀ t, IsUnit (e.averageCovariance e' (Δ t) (Q t))) :
    Continuous fun t ↦ e.blockFormInverse e' (Δ t) (Q t) :=
  continuousOn_univ.1 (hΔc.continuousOn.realFormBlockFormInverse hQ.continuousOn fun t _ ↦ hM t)

end Continuity

end RealForm
