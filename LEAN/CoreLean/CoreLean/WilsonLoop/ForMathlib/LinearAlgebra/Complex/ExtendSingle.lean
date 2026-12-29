module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# Real linear maps of fields at the complex fields `w ⊗ X`

Let `L` be a real linear map of the fields `β → E`, `E` a real vector space and `β` finite, into
a complex vector space `M`.  Its complex linear extension to the complex fields, read at a field
`w ⊗ X : b ↦ w(b) X` with complex coefficients `w : β → ℂ` and a fixed `X ∈ E`, is the linear
combination `Σ_b w(b) L(X 𝟙_b)` of the values of `L` at the fields supported at one point
(`LinearMap.extendSingle`, `RealForm.extendLinear_pi_smul_incl`).  At real coefficients it is
`L` itself (`LinearMap.extendSingle_ofReal`).  The same holds for a real bilinear map,
`Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})` (`LinearMap.extendSingle₂`).

The plane waves `B = e_ν e^{ip·y} T_a` at which the one-loop integrands of Supplement
`S-sec:symbols`, "Symbols", are read are such fields, with `w` a plane wave and `X = T_a`.

## Main definitions

* `LinearMap.extendSingle L X`: `w ↦ Σ_b w(b) L(X 𝟙_b)`, complex linear in `w`
  (`Fintype.linearCombination`).
* `LinearMap.extendSingle₂ L X w w'`: `Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})`.
* `RealForm.extendContinuousAlgHom`: the complex extension `S ↦ S̃` of the continuous real
  operators, as a homomorphism of real algebras.

## Main statements

* `RealForm.extendLinear_pi_smul_incl`: `extendSingle L X w` is the complex linear extension of
  `L` at the complex field `w ⊗ X`.
* `LinearMap.extendSingle_ofReal`, `LinearMap.extendSingle₂_ofReal`: at real coefficients the
  extensions are `L`.
* `LinearMap.extendSingle_re_im`: `L̃(w ⊗ X) = L(Re w ⊗ X) + i L(Im w ⊗ X)`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Finset

namespace LinearMap

variable {β E M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup M] [Module ℝ M] [Module ℂ M]

/-- **A real linear map of the fields at the complex fields `w ⊗ X`**: `Σ_b w(b) L(X 𝟙_b)`, the
linear combination of the values of `L` at the fields `X 𝟙_b` supported at one point, complex
linear in the coefficients `w`.  It is the complex linear extension of `L` read at the field
`b ↦ w(b) X` (`RealForm.extendLinear_pi_smul_incl`). -/
noncomputable def extendSingle (L : (β → E) →ₗ[ℝ] M) (X : E) : (β → ℂ) →ₗ[ℂ] M :=
  Fintype.linearCombination ℂ fun b ↦ L (Pi.single b X)

theorem extendSingle_apply (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    L.extendSingle X w = ∑ b, w b • L (Pi.single b X) :=
  rfl

/-- **At real coefficients the extension is `L`**: `L̃(r ⊗ X) = L(b ↦ r(b) X)`. -/
theorem extendSingle_ofReal [IsScalarTower ℝ ℂ M] (L : (β → E) →ₗ[ℝ] M) (X : E) (r : β → ℝ) :
    L.extendSingle X (fun b ↦ (r b : ℂ)) = L fun b ↦ r b • X := by
  have h : (fun b ↦ r b • X) = ∑ b, r b • Pi.single b X := by
    ext b'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, extendSingle_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul]
  exact algebraMap_smul ℂ (r b) _

/-- **The extension at a complex field**: `L̃(w ⊗ X) = L(Re w ⊗ X) + i L(Im w ⊗ X)`. -/
theorem extendSingle_re_im [IsScalarTower ℝ ℂ M] (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    L.extendSingle X w =
      L (fun b ↦ (w b).re • X) + Complex.I • L (fun b ↦ (w b).im • X) := by
  rw [← extendSingle_ofReal, ← extendSingle_ofReal, ← map_smul, ← map_add]
  congr 1
  funext b
  simp [mul_comm Complex.I]

/-- **A real bilinear map of the fields at the complex fields `w ⊗ X`, `w' ⊗ X`**:
`Σ_{b, b'} w(b) w'(b') L(X 𝟙_b, X 𝟙_{b'})`. -/
def extendSingle₂ (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M) (X : E) (w w' : β → ℂ) : M :=
  ∑ b, ∑ b', (w b * w' b') • L (Pi.single b X) (Pi.single b' X)

/-- `extendSingle₂` is `extendSingle` in each variable. -/
theorem extendSingle₂_eq_extendSingle (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M) (X : E)
    (w w' : β → ℂ) :
    extendSingle₂ L X w w' = ∑ b, w b • (L (Pi.single b X)).extendSingle X w' := by
  simp only [extendSingle₂, extendSingle_apply, smul_sum, mul_smul]

/-- **At real coefficients the bilinear extension is `L`**. -/
theorem extendSingle₂_ofReal [IsScalarTower ℝ ℂ M] (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M) (X : E)
    (r r' : β → ℝ) :
    extendSingle₂ L X (fun b ↦ (r b : ℂ)) (fun b ↦ (r' b : ℂ)) =
      L (fun b ↦ r b • X) fun b ↦ r' b • X := by
  rw [extendSingle₂_eq_extendSingle]
  simp_rw [extendSingle_ofReal]
  exact extendSingle_ofReal (L.flip fun b ↦ r' b • X) X r

/-! ### Maps of the fields read at slots -/

section FunLeft

variable {J N : Type*} [Fintype J] [DecidableEq J] [AddCommMonoid N] [Module ℂ N]

/-- **An additive map of the fields read at the slots `σ`**, at the fields `X 𝟙_b`:
`Σ_b c(b) f(X 𝟙_b ∘ σ) = Σ_j c(σ j) f(X 𝟙_j)`, the field `X 𝟙_b ∘ σ` being `X` at the slots `j`
with `σ j = b`. -/
theorem sum_smul_apply_funLeft_single (f : (J → E) →+ N) (σ : J → β) (X : E) (c : β → ℂ) :
    ∑ b, c b • f (funLeft ℝ E σ (Pi.single b X)) = ∑ j, c (σ j) • f (Pi.single j X) := by
  have h (b : β) : funLeft ℝ E σ (Pi.single b X) = ∑ j, if σ j = b then Pi.single j X else 0 := by
    ext j'
    simp only [funLeft_apply, Finset.sum_apply, Pi.single_apply, apply_ite (fun g : J → E ↦ g j'),
      Pi.zero_apply]
    rw [sum_eq_single j' (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    simp
  simp only [h, map_sum, apply_ite f, map_zero, smul_sum, smul_ite, smul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by simp

/-- **The extension of a map of the fields read at the slots `σ`**: for `L` on the fields on `J`
and `σ : J → β`, the extension of `h ↦ L (h ∘ σ)` at `w ⊗ X` is that of `L` at `(w ∘ σ) ⊗ X`. -/
theorem extendSingle_comp_funLeft (L : (J → E) →ₗ[ℝ] M) (σ : J → β) (X : E) (w : β → ℂ) :
    (L ∘ₗ funLeft ℝ E σ).extendSingle X w = L.extendSingle X (w ∘ σ) :=
  sum_smul_apply_funLeft_single L.toAddMonoidHom σ X w

/-- **The bilinear extension of a map of the fields read at the slots `σ`**: the extension of
`(h, h') ↦ L (h ∘ σ) (h' ∘ σ)` at `w ⊗ X`, `w' ⊗ X` is that of `L` at `(w ∘ σ) ⊗ X`,
`(w' ∘ σ) ⊗ X`. -/
theorem extendSingle₂_compl₁₂_funLeft (L : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] M) (σ : J → β) (X : E)
    (w w' : β → ℂ) :
    extendSingle₂ (L.compl₁₂ (funLeft ℝ E σ) (funLeft ℝ E σ)) X w w' =
      extendSingle₂ L X (w ∘ σ) (w' ∘ σ) := by
  let f : (J → E) →+ M :=
    { toFun h := ∑ j', w' (σ j') • L h (Pi.single j' X)
      map_zero' := by simp
      map_add' h h' := by simp [smul_add, sum_add_distrib] }
  unfold extendSingle₂
  simp only [mul_smul, ← smul_sum, compl₁₂_apply]
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (sum_smul_apply_funLeft_single f σ X w)
  exact congrArg (w b • ·) (sum_smul_apply_funLeft_single (L _).toAddMonoidHom σ X w')

end FunLeft

end LinearMap

namespace RealForm

section Pi

variable {β E V M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- **`extendSingle` is the complex linear extension at the fields `w ⊗ X`**: for a real form `E`
of `V`, the extension `L̃` of `L` to the complex fields `β → V` (`RealForm.pi`,
`RealForm.extendLinear`) at the field `b ↦ w(b) X` is `Σ_b w(b) L(X 𝟙_b)`. -/
theorem extendLinear_pi_smul_incl (e : RealForm E V) (L : (β → E) →ₗ[ℝ] M) (X : E)
    (w : β → ℂ) :
    (pi fun _ : β ↦ e).extendLinear L (fun b ↦ w b • e.incl X) = L.extendSingle X w := by
  have h : (fun b ↦ w b • e.incl X) = ∑ b, w b • (pi fun _ : β ↦ e).incl (Pi.single b X) := by
    ext b'
    simp [Finset.sum_apply, Pi.single_apply, apply_ite e.incl]
  rw [h, map_sum, LinearMap.extendSingle_apply]
  simp only [map_smul, extendLinear_incl]

end Pi

section Continuous

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **The complex extension of the continuous real operators** `S ↦ S̃` (`RealForm.extend`), as a
homomorphism of real algebras: the form in which the derivatives of a family of continuous
operators are extended to the complex fields (`LinearMap.extendSingle`). -/
noncomputable def extendContinuousAlgHom (e : RealForm E V) :
    (E →L[ℝ] E) →ₐ[ℝ] Module.End ℂ V :=
  e.extendAlgHom.comp { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ ↦ rfl }

@[simp]
theorem extendContinuousAlgHom_apply (e : RealForm E V) (S : E →L[ℝ] E) :
    e.extendContinuousAlgHom S = e.extend (S : E →ₗ[ℝ] E) :=
  rfl

end Continuous

end RealForm
