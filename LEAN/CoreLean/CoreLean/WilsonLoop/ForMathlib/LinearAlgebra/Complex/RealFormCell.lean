module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The operators on the functions on a finite set, in the `ℓ²` norm of a real form

Let `E` be a real form of `V` (`RealForm E V`), with an inner product. The functions on a finite set
`D` with values in `V` are identified with the Hilbert space `ℓ²(D, V)`, where `V` has the extended
inner product of `E` (`RealForm.cellEquiv`), and the operators between two such spaces with the
continuous linear maps of the Hilbert spaces (`RealForm.cellL`). This respects composites, inverses
and adjoints, where the adjoint of an operator on the functions is that of the extended inner
products (`RealForm.adjoint`). The Bloch symbols of the operators on a lattice act on the functions
on a cell; in this norm their bounds do not depend on the number of the points of the cell.

## Main definitions

* `RealForm.cellEquiv e D`: the identification of `D → V` with `ℓ²(D, V)`.
* `RealForm.valueL e e'`, `RealForm.cellL e e'`: the linear equivalences of the maps of the values
  and of the operators on the functions; `RealForm.valueL₂ e e' e''` for the bilinear maps of the
  values.

## Main statements

* `RealForm.inner_cellEquiv`: the inner product is the extended one.
* `RealForm.cellL_comp`, `RealForm.cellL_id`, `RealForm.cellL_ringInverse`,
  `RealForm.adjoint_cellL`.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace RealForm

variable {E E' E'' V V' V'' D D' D'' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup E'']
  [InnerProductSpace ℝ E''] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] (e : RealForm E V) (e' : RealForm E' V')
  (e'' : RealForm E'' V'')

/-- **The functions on `D` with values in `V` as the Hilbert space `ℓ²(D, V)`**, for the extended
inner product of the real form `E` of `V`. -/
def cellEquiv (D : Type*) : (D → V) ≃ₗ[ℂ] PiLp 2 fun _ : D ↦ e.WithInner :=
  (LinearEquiv.piCongrRight fun _ ↦ e.toWithInner) ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

@[simp]
theorem cellEquiv_apply (v : D → V) (d : D) : e.cellEquiv D v d = e.toWithInner (v d) :=
  rfl

@[simp]
theorem cellEquiv_symm_apply (f : PiLp 2 fun _ : D ↦ e.WithInner) (d : D) :
    (e.cellEquiv D).symm f d = e.toWithInner.symm (f d) :=
  rfl

/-- **The inner product of `ℓ²(D, V)`** is the extension of that of `ℓ²(D, E)`. -/
theorem inner_cellEquiv [Fintype D] (v w : D → V) : ⟪e.cellEquiv D v, e.cellEquiv D w⟫_ℂ =
    (RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E)) w v := by
  rw [sesqExtend_piLp_inner, PiLp.inner_apply, LinearMap.piSum_apply]
  rfl

theorem norm_sq_cellEquiv [Fintype D] (v : D → V) : ‖e.cellEquiv D v‖ ^ 2 =
    ((RealForm.piLp (fun _ : D ↦ e) 2).sesqExtend (innerₗ (PiLp 2 fun _ : D ↦ E)) v v).re := by
  rw [← inner_cellEquiv, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]

/-- **A linear map between the complexifications as a continuous linear map** of the two copies with
their inner products. -/
def valueL [FiniteDimensional ℝ E] : (V →ₗ[ℂ] V') ≃ₗ[ℂ] (e.WithInner →L[ℂ] e'.WithInner) :=
  e.toWithInner.arrowCongr e'.toWithInner ≪≫ₗ LinearMap.toContinuousLinearMap

@[simp]
theorem valueL_apply [FiniteDimensional ℝ E] (T : V →ₗ[ℂ] V') (x : e.WithInner) :
    e.valueL e' T x = e'.toWithInner (T (e.toWithInner.symm x)) :=
  rfl

@[simp]
theorem valueL_id [FiniteDimensional ℝ E] :
    e.valueL e (LinearMap.id : V →ₗ[ℂ] V) = .id ℂ e.WithInner :=
  rfl

/-- The norm of a real multiple of the identity of the values. -/
theorem norm_valueL_smul_id_le [FiniteDimensional ℝ E] (c : ℝ) :
    ‖e.valueL e (c • (LinearMap.id : V →ₗ[ℂ] V))‖ ≤ |c| := by
  rw [← Complex.coe_smul, map_smul, valueL_id, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le

/-- **A bilinear map of the complexifications as a bounded one**, for their inner products. -/
def valueL₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') :
    e.WithInner →L[ℂ] e'.WithInner →L[ℂ] e''.WithInner :=
  LinearMap.toContinuousLinearMap
    ((e'.valueL e'').toLinearMap ∘ₗ B ∘ₗ e.toWithInner.symm.toLinearMap)

@[simp]
theorem valueL₂_apply_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (x : e.WithInner) (y : e'.WithInner) :
    e.valueL₂ e' e'' B x y = e''.toWithInner (B (e.toWithInner.symm x) (e'.toWithInner.symm y)) :=
  rfl

variable [FiniteDimensional ℝ E] [Fintype D] [Fintype D']

/-- **The operators between the functions on two finite sets as continuous linear maps of the
Hilbert spaces `ℓ²(D, V)`, `ℓ²(D', V')`**. -/
def cellL : ((D → V) →ₗ[ℂ] (D' → V')) ≃ₗ[ℂ]
    (PiLp 2 (fun _ : D ↦ e.WithInner) →L[ℂ] PiLp 2 fun _ : D' ↦ e'.WithInner) :=
  (e.cellEquiv D).arrowCongr (e'.cellEquiv D') ≪≫ₗ LinearMap.toContinuousLinearMap

@[simp]
theorem cellL_apply (T : (D → V) →ₗ[ℂ] (D' → V')) (f : PiLp 2 fun _ : D ↦ e.WithInner) :
    e.cellL e' T f = e'.cellEquiv D' (T ((e.cellEquiv D).symm f)) :=
  rfl

theorem cellL_comp [FiniteDimensional ℝ E'] [Fintype D''] (S : (D' → V') →ₗ[ℂ] (D'' → V''))
    (T : (D → V) →ₗ[ℂ] (D' → V')) :
    e.cellL e'' (S ∘ₗ T) = e'.cellL e'' S ∘L e.cellL e' T := by
  ext1 f
  simp

@[simp]
theorem cellL_id : e.cellL e (LinearMap.id : (D → V) →ₗ[ℂ] D → V) = .id ℂ _ := by
  ext1 f
  simp

/-- **The identification respects inverses.** -/
theorem cellL_ringInverse (T : Module.End ℂ (D → V)) :
    e.cellL e (Ring.inverse T) = Ring.inverse (e.cellL e T) := by
  have h := (e.cellEquiv D).ringInverse_conj T
  have h' := LinearMap.toContinuousLinearMap_ringInverse ((e.cellEquiv D).conj T)
  exact (congrArg LinearMap.toContinuousLinearMap h.symm).trans h'

theorem isUnit_cellL_iff {T : Module.End ℂ (D → V)} : IsUnit (e.cellL e T) ↔ IsUnit T := by
  rw [← LinearEquiv.isUnit_conj_iff (e.cellEquiv D)]
  exact isUnit_map_iff (Module.End.toContinuousLinearMap _) _

/-- **The identification respects adjoints**, that of an operator on the functions being the adjoint
for the extended inner products. -/
theorem adjoint_cellL [FiniteDimensional ℝ E'] (T : (D → V) →ₗ[ℂ] (D' → V')) :
    ContinuousLinearMap.adjoint (e.cellL e' T) =
      e'.cellL e ((RealForm.piLp (fun _ : D ↦ e) 2).adjoint
        (RealForm.piLp (fun _ : D' ↦ e') 2) T) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  obtain ⟨w, rfl⟩ := (e'.cellEquiv D').surjective g
  obtain ⟨v, rfl⟩ := (e.cellEquiv D).surjective f
  rw [cellL_apply, cellL_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    inner_cellEquiv, inner_cellEquiv]
  exact ((RealForm.piLp (fun _ : D ↦ e) 2).isAdjointPair_adjoint _ T v w).symm

end RealForm
