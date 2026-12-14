import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TwistedIntertwining

/-!
# Real linear maps of fields at the complex fields `w ⊗ X`

Let `L` be a real linear map of the fields `β → E`, `E` a real vector space, into a complex
vector space `M`.  At a complex field `w ⊗ X`, `w : β → ℂ` the complex coefficients and `X ∈ E`,
the complex linear extension of `L` is `Σ_b w(b) L(X 𝟙_b)` (`LinearMap.fieldExtend`): the plane
waves `B = e_ν e^{ip·y} T_a` at which the one-loop integrands of Supplement `S-sec:symbols`,
"Symbols", are read are such fields, with `w` a plane wave and `X = T_a`.  The same holds for a
bilinear map, `Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})` (`LinearMap.fieldExtend₂`).

If `L` is covariant under translations of `β`, `L(τ_g x) = π(g) L(x)` for a complex
representation `π` of the translations on `M`, then so is its extension in `w`
(`LinearMap.fieldExtend_translation`), and it carries the isotypic components of the coefficients
to those of `π` (`LinearMap.fieldExtend_mem_isotypic`): at a plane wave `w` of the character `ψ`
the extension lies in the isotypic component of `ψ`.  For `π` the conjugation of operators, these
are the `ψ`-twisted maps (`Representation.mem_isotypic_linHom_iff`): the first order term of a
covariant family of operators, at a plane wave of momentum `p`, moves the quasi-momenta by `p`.
The conjugation by a real representation `ρ` is carried to the conjugation by its
complexification `σ` (`RealForm.IsComplexification.extend_linHom_apply`).

## Main definitions

* `LinearMap.fieldExtend L X w`: `Σ_b w(b) L(X 𝟙_b)`, complex linear in `w`.
* `LinearMap.fieldExtend₂ L X w w'`: `Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})`.
* `RealForm.extendCLM`: the complex extension `S ↦ S̃` of the continuous real operators, as a
  real linear map.

## Main statements

* `Representation.translation_single`: `τ_g (X 𝟙_b) = X 𝟙_{-g + b}`.
* `LinearMap.fieldExtend_translation`, `LinearMap.fieldExtend₂_translation`: the extensions of
  covariant maps are covariant in the coefficients.
* `LinearMap.fieldExtend_mem_isotypic`, `LinearMap.fieldExtend₂_mem_isotypic`: so they carry
  the isotypic components of `ψ` (and `ψ'`) to that of `ψ` (of `ψ + ψ'`).
* `RealForm.IsComplexification.extend_linHom_apply`: `(ρ(g) S ρ(g)⁻¹)~ = σ(g) S̃ σ(g)⁻¹`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Finset

namespace Representation

variable {k V G X : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommGroup G]
  [AddAction G X] [DecidableEq X]

/-- **The translate of a field supported at one point**: `τ_g (v 𝟙_x) = v 𝟙_{-g + x}`. -/
theorem translation_single (g : Multiplicative G) (x : X) (v : V) :
    translation k V G X g (Pi.single x v) = Pi.single (-Multiplicative.toAdd g +ᵥ x) v := by
  funext y
  simp only [translation_apply, Pi.single_apply, eq_neg_vadd_iff]

end Representation

namespace LinearMap

variable {β E M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup M] [Module ℝ M] [Module ℂ M]

/-- **A real linear map of the fields at the complex fields `w ⊗ X`**: `Σ_b w(b) L(X 𝟙_b)`, the
complex linear extension of `L` read at the field `b ↦ w(b) X`, complex linear in the
coefficients `w`. -/
def fieldExtend (L : (β → E) →ₗ[ℝ] M) (X : E) : (β → ℂ) →ₗ[ℂ] M where
  toFun w := ∑ b, w b • L (Pi.single b X)
  map_add' w w' := by simp [add_smul, sum_add_distrib]
  map_smul' c w := by simp [smul_sum, mul_smul]

theorem fieldExtend_apply (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    fieldExtend L X w = ∑ b, w b • L (Pi.single b X) :=
  rfl

/-- **A real bilinear map of the fields at the complex fields `w ⊗ X`, `w' ⊗ X`**:
`Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})`. -/
def fieldExtend₂ (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M) (X : E) (w w' : β → ℂ) : M :=
  ∑ b, ∑ b', (w b * w' b') • L (Pi.single b X) (Pi.single b' X)

/-- `fieldExtend₂` is `fieldExtend` in each variable. -/
theorem fieldExtend₂_eq_fieldExtend (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M) (X : E)
    (w w' : β → ℂ) :
    fieldExtend₂ L X w w' = ∑ b, w b • fieldExtend (L (Pi.single b X)) X w' := by
  simp only [fieldExtend₂, fieldExtend_apply, smul_sum, mul_smul]

section Translation

variable {H : Type*} [AddCommGroup H] [AddAction H β] {π : Representation ℂ (Multiplicative H) M}

/-- **The extension of a covariant map is covariant in the coefficients**: if
`L(τ_g x) = π(g) L(x)`, then `π(g) L̃(w ⊗ X) = L̃(τ_g w ⊗ X)`. -/
theorem fieldExtend_translation {L : (β → E) →ₗ[ℝ] M}
    (hL : ∀ g x, L (Representation.translation ℝ E H β g x) = π g (L x)) (X : E)
    (g : Multiplicative H) (w : β → ℂ) :
    π g (fieldExtend L X w) = fieldExtend L X (Representation.translation ℂ ℂ H β g w) := by
  simp only [fieldExtend_apply, map_sum, map_smul, ← hL, Representation.translation_single,
    Representation.translation_apply]
  exact (Fintype.sum_equiv (AddAction.toPerm (Multiplicative.toAdd g)) _ _
    fun b ↦ by simp only [AddAction.toPerm_apply]; rw [neg_vadd_vadd]).symm

/-- **The extension of a covariant map carries the plane waves of `ψ` into the isotypic component
of `ψ`**. -/
theorem fieldExtend_mem_isotypic {L : (β → E) →ₗ[ℝ] M}
    (hL : ∀ g x, L (Representation.translation ℝ E H β g x) = π g (L x)) (X : E)
    {ψ : AddChar H ℂ} {w : β → ℂ} (hw : w ∈ (Representation.translation ℂ ℂ H β).isotypic ψ) :
    fieldExtend L X w ∈ π.isotypic ψ := fun h ↦ by
  rw [fieldExtend_translation hL, hw h, map_smul]

/-- **The extension of a covariant bilinear map is covariant in the coefficients**: if
`L(τ_g x, τ_g y) = π(g) L(x, y)`, then `π(g) L̃(w ⊗ X, w' ⊗ X) = L̃(τ_g w ⊗ X, τ_g w' ⊗ X)`. -/
theorem fieldExtend₂_translation {L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M}
    (hL : ∀ g x y, L (Representation.translation ℝ E H β g x)
      (Representation.translation ℝ E H β g y) = π g (L x y)) (X : E) (g : Multiplicative H)
    (w w' : β → ℂ) :
    π g (fieldExtend₂ L X w w') = fieldExtend₂ L X (Representation.translation ℂ ℂ H β g w)
      (Representation.translation ℂ ℂ H β g w') := by
  simp only [fieldExtend₂, map_sum, map_smul, ← hL, Representation.translation_single,
    Representation.translation_apply]
  refine (Fintype.sum_equiv (AddAction.toPerm (Multiplicative.toAdd g)) _ _ fun b ↦ ?_).symm
  refine Fintype.sum_equiv (AddAction.toPerm (Multiplicative.toAdd g)) _ _ fun b' ↦ ?_
  simp only [AddAction.toPerm_apply]
  rw [neg_vadd_vadd, neg_vadd_vadd]

/-- **The extension of a covariant bilinear map carries the plane waves of `ψ` and `ψ'` into the
isotypic component of `ψ + ψ'`**. -/
theorem fieldExtend₂_mem_isotypic {L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M}
    (hL : ∀ g x y, L (Representation.translation ℝ E H β g x)
      (Representation.translation ℝ E H β g y) = π g (L x y)) (X : E) {ψ ψ' : AddChar H ℂ}
    {w w' : β → ℂ} (hw : w ∈ (Representation.translation ℂ ℂ H β).isotypic ψ)
    (hw' : w' ∈ (Representation.translation ℂ ℂ H β).isotypic ψ') :
    fieldExtend₂ L X w w' ∈ π.isotypic (ψ + ψ') := fun h ↦ by
  rw [fieldExtend₂_translation hL, hw h, hw' h]
  simp only [fieldExtend₂, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul, AddChar.coe_add,
    Pi.mul_apply]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ ?_
  ring_nf

end Translation

end LinearMap

namespace RealForm

variable {G E V : Type*} [Group G] [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
  {e : RealForm E V} {ρ : Representation ℝ G E} {σ : Representation ℂ G V}

/-- **The complex extension carries the conjugation by `ρ` to the conjugation by its
complexification `σ`**: `(ρ(g) S ρ(g)⁻¹)~ = σ(g) S̃ σ(g)⁻¹`. -/
theorem IsComplexification.extend_linHom_apply (h : e.IsComplexification ρ σ) (g : G)
    (S : E →ₗ[ℝ] E) : e.extend (ρ.linHom ρ g S) = σ.linHom σ g (e.extend S) := by
  rw [Representation.linHom_apply, Representation.linHom_apply, e.extend_comp, e.extend_comp,
    isComplexification_iff_extend.1 h, isComplexification_iff_extend.1 h]

section Continuous

variable {E' V' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [AddCommGroup V']
  [Module ℂ V']

/-- **The complex extension of the continuous real operators** `S ↦ S̃` (`RealForm.extend`), as a
real linear map: the form in which the derivatives of a family of continuous operators are
extended to the complex fields (`LinearMap.fieldExtend`). -/
noncomputable def extendCLM (e : RealForm E' V') : (E' →L[ℝ] E') →ₗ[ℝ] (V' →ₗ[ℂ] V') :=
  e.extendAlgHom.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ

@[simp]
theorem extendCLM_apply (e : RealForm E' V') (S : E' →L[ℝ] E') :
    e.extendCLM S = e.extend (S : E' →ₗ[ℝ] E') :=
  rfl

end Continuous

end RealForm
