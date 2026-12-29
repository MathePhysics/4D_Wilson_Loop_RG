module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsContinuous
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix

/-!
# Finite-dimensional representations from compact intertwiners

If a group element acts nontrivially on the range of a compact intertwiner `T`
between unitary representations, it acts nontrivially on a finite-dimensional
subrepresentation of the domain. This gives the spectral step of Peter–Weyl
point separation.

## Main statements

* `Representation.IsIntertwiningMap.exists_finiteDimensional_subrepresentation`
* `Representation.IsUnitary.toUnitaryGroup` and `Representation.IsUnitary.toUnitaryGroup_eq_one_iff`

## Implementation notes

We apply the compact spectral theorem to `T† ∘L T`. Its zero eigenspace is the kernel
of `T`. All its other eigenspaces are finite-dimensional and invariant under the action.

The restriction to an eigenspace generalises the construction in `eigenSubrep` and
`finiteDimensional_eigenSubrep` of `Libraries/PeterWeyl` (`PeterWeyl.InvariantSubspaces`)
from right translations to arbitrary unitary representations. The two restriction lemmas
adapt `IsContinuousUnitary.subrepresentation` of `PeterWeyl.Basic`.
-/

@[expose] public section

open Matrix Module
open scoped InnerProductSpace

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- A proper closed subspace containing the kernel of a compact symmetric operator
misses a vector with nonzero eigenvalue. -/
theorem IsCompactOperator.exists_mem_eigenspace_notMem [CompleteSpace V]
    {S : V →L[𝕜] V} (hS : IsCompactOperator S) (hs : S.IsSymmetric)
    {K : Submodule 𝕜 V} (hK : IsClosed (K : Set V)) (hne : K ≠ ⊤) (hker : S.ker ≤ K) :
    ∃ c ≠ 0, ∃ v ∈ End.eigenspace S.toLinearMap c, v ∉ K := by
  by_contra! h
  have hle : (⨆ c, End.eigenspace S.toLinearMap c) ≤ K := by
    refine iSup_le fun c ↦ ?_
    by_cases hc : c = 0
    · rw [hc, End.eigenspace_zero]
      exact hker
    · exact fun v hv ↦ h c hc v hv
  have hd := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hS hs
  have : CompleteSpace K := hK.completeSpace_coe
  apply hne
  rw [← Submodule.orthogonal_eq_bot_iff]
  exact eq_bot_iff.mpr ((Submodule.orthogonal_le hle).trans hd.le)

namespace Representation

variable {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- Restriction to a subrepresentation preserves continuity. -/
theorem IsContinuous.subrepresentation {k M U : Type*} [CommSemiring k] [Monoid M]
    [AddCommMonoid U] [Module k U] [TopologicalSpace M] [TopologicalSpace U]
    {π : Representation k M U} (hπ : π.IsContinuous) (P : Subrepresentation π) :
    P.toRepresentation.IsContinuous where
  continuous_apply v := continuous_induced_rng.2 (hπ.continuous_apply v.val)

/-- Restriction to a subrepresentation preserves unitarity. -/
theorem IsUnitary.subrepresentation (hρ : ρ.IsUnitary) (P : Subrepresentation ρ) :
    P.toRepresentation.IsUnitary :=
  fun g v w ↦ hρ g v.val w.val

section UnitaryGroup

variable [TopologicalSpace G] [FiniteDimensional 𝕜 V]

/-- The continuous homomorphism into the unitary group in the standard orthonormal basis.
This is the matrix realisation used for Peter–Weyl point separation. -/
noncomputable def IsUnitary.toUnitaryGroup (hρ : ρ.IsUnitary) (hc : ρ.IsContinuous) :
    G →ₜ* unitaryGroup (Fin (finrank 𝕜 V)) 𝕜 := by
  let b := stdOrthonormalBasis 𝕜 V
  let A := LinearMap.toMatrixOrthonormal b
  have hu (g : G) : A (ρ g) ∈ unitary _ := by
    rw [mem_unitaryGroup_iff', ← map_star, ← map_mul, LinearMap.star_eq_adjoint, hρ.adjoint_eq,
      ← map_mul, inv_mul_cancel, map_one, map_one]
  have hA : Continuous fun g ↦ A (ρ g) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [A, LinearMap.toMatrixOrthonormal_apply_apply]
    exact continuous_const.inner (hc.continuous_apply _)
  exact
    { toFun g := ⟨A (ρ g), hu g⟩
      map_one' := Subtype.ext (by change A (ρ 1) = 1; rw [map_one, map_one])
      map_mul' g h := Subtype.ext (by
        change A (ρ (g * h)) = A (ρ g) * A (ρ h)
        rw [map_mul, map_mul])
      continuous_toFun := hA.subtype_mk _ }

/-- The matrix realisation of a unitary representation has the same kernel. -/
@[simp]
theorem IsUnitary.toUnitaryGroup_eq_one_iff (hρ : ρ.IsUnitary) (hc : ρ.IsContinuous) (g : G) :
    hρ.toUnitaryGroup hc g = 1 ↔ ρ g = 1 := by
  let A := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis 𝕜 V)
  rw [Subtype.ext_iff]
  change A (ρ g) = 1 ↔ ρ g = 1
  rw [← map_one A]
  exact A.injective.eq_iff

/-- A finite-dimensional continuous unitary representation admits a matrix realisation
with the same kernel. -/
theorem IsUnitary.exists_unitary_eq_one_iff (hρ : ρ.IsUnitary) (hc : ρ.IsContinuous) :
    ∃ τ : G →ₜ* unitaryGroup (Fin (finrank 𝕜 V)) 𝕜, ∀ g, τ g = 1 ↔ ρ g = 1 :=
  ⟨hρ.toUnitaryGroup hc, hρ.toUnitaryGroup_eq_one_iff hc⟩

end UnitaryGroup

variable [CompleteSpace V] [CompleteSpace W] {T : V →L[𝕜] W}

/-- The adjoint of a continuous intertwiner between unitary representations on
Hilbert spaces intertwines the representations in the other direction. -/
theorem IsIntertwiningMap.adjoint_clm (hT : ρ.IsIntertwiningMap σ T.toLinearMap)
    (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap ρ T.adjoint.toLinearMap := by
  constructor
  intro g w
  apply ext_inner_right 𝕜
  intro v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left,
    hσ.inner_apply_left, hρ.inner_apply_left]
  exact congrArg (inner 𝕜 w) (hT.isIntertwining g⁻¹ v).symm

/-- If a group element acts nontrivially on the range of a compact intertwiner
between unitary representations, it acts nontrivially on a finite-dimensional
subrepresentation of the domain. -/
theorem IsIntertwiningMap.exists_finiteDimensional_subrepresentation
    (hT : ρ.IsIntertwiningMap σ T.toLinearMap) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (hcomp : IsCompactOperator T) {g : G} (hg : ∃ v, σ g (T v) ≠ T v) :
    ∃ P : Subrepresentation ρ, FiniteDimensional 𝕜 P.toSubmodule ∧ P.toRepresentation g ≠ 1 := by
  let S := T.adjoint ∘L T
  have hS : ρ.IsIntertwiningMap ρ S.toLinearMap := (hT.adjoint_clm hρ hσ).comp hT
  have hSc : IsCompactOperator S := hcomp.clm_comp T.adjoint
  let K := LinearMap.ker ((σ g - 1) ∘ₗ T.toLinearMap)
  have hK (v : V) : v ∈ K ↔ σ g (T v) = T v := by simp [K, sub_eq_zero]
  have hclosed : IsClosed (K : Set V) := by
    have h := (AddMonoidHomClass.isometry_iff_norm (σ g)).mpr (hσ.norm_map g)
    rw [show (K : Set V) = {v | σ g (T v) = T v} from Set.ext hK]
    exact isClosed_eq (h.continuous.comp T.continuous) T.continuous
  have hne : K ≠ ⊤ := by
    obtain ⟨v, hv⟩ := hg
    exact fun h ↦ hv ((hK v).mp (h.symm ▸ Submodule.mem_top))
  have hker : S.ker ≤ K := by
    rw [show S.ker = T.ker from T.ker_adjoint_comp_self]
    intro v hv
    rw [hK, show T v = 0 from hv, map_zero]
  obtain ⟨c, hc, v, hv, hv'⟩ := hSc.exists_mem_eigenspace_notMem
    T.isPositive_adjoint_comp_self.isSymmetric hclosed hne hker
  let P : Subrepresentation ρ :=
    { toSubmodule := End.eigenspace S.toLinearMap c
      apply_mem_toSubmodule a w hw := by
        rw [End.mem_eigenspace_iff] at hw ⊢
        rw [hS.isIntertwining, hw, map_smul] }
  refine ⟨P, ContinuousLinearMap.finite_dimensional_eigenspace hSc c hc, fun h ↦ hv' ?_⟩
  have hgv : ρ g v = v :=
    congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hv⟩)
  rw [hK]
  exact (hT.isIntertwining g v).symm.trans (congrArg T hgv)

end Representation
