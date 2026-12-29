module

public import Mathlib.RepresentationTheory.Invariants
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Basic

/-!
# The kernel of the averaging map of a finite group

For a representation `ρ` of a finite group `G` whose order is invertible in `k`, Mathlib's
averaging map `ρ.averageMap = |G|⁻¹ ∑_g ρ g` is a projection onto the invariants
(`Representation.isProj_averageMap`).  Its kernel, the vectors whose orbit sums to `0`
(`Representation.mem_ker_averageMap_iff`), is the complement of the invariants
(`Representation.isCompl_invariants_ker_averageMap`).  For the translations `T_p = ker ψ₀` of a
torus, the Bloch blocks of the cosets `𝒪 ≠ ℤp` lie in it (Supplement `S-sec:symbols`, "Cosets").

A linear map invariant under `ρ` vanishes on the kernel
(`Representation.map_eq_zero_of_mem_ker_averageMap`), so that an invariant bilinear form pairs an
invariant vector with a vector of the kernel to `0`, and two invariant bilinear forms which agree
on the kernel agree as soon as one of their arguments lies in it
(`Representation.bilin_apply_eq_of_eqOn_ker_averageMap`).  Intertwining maps commute with the
averaging maps, hence map the kernels into each other
(`Representation.IsIntertwiningMap.map_mem_ker_averageMap`).

## Main definitions

* `Representation.toLinearEquiv ρ g`: `ρ g` as a linear equivalence, with inverse `ρ g⁻¹`.

## Main statements

* `Representation.averageMap_apply`: `ρ.averageMap v = ⅟|G| • ∑_g ρ g v`.
* `Representation.mem_ker_averageMap_iff`, `Representation.sub_averageMap_mem_ker_averageMap`,
  `Representation.isCompl_invariants_ker_averageMap`: the kernel of the averaging map.
* `Representation.IsIntertwiningMap.map_averageMap`,
  `Representation.IsIntertwiningMap.map_mem_ker_averageMap`: intertwining maps.
* `Representation.map_averageMap_of_forall`, `Representation.map_eq_zero_of_mem_ker_averageMap`:
  invariant linear maps.
* `Representation.bilin_apply_eq_zero_of_mem_ker_averageMap`,
  `Representation.bilin_apply_eq_of_eqOn_ker_averageMap`: invariant bilinear maps.

## Implementation notes

Mathlib candidates, next to `Representation.isProj_averageMap` in
`Mathlib/RepresentationTheory/Invariants.lean`.
-/

@[expose] public section

namespace Representation

variable {k G V W M : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]

/-- **The operator `ρ g` of a representation as a linear equivalence**, with inverse `ρ g⁻¹`. -/
def toLinearEquiv (ρ : Representation k G V) (g : G) : V ≃ₗ[k] V :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv k V (ρ.asGroupHom g)

@[simp]
theorem toLinearEquiv_apply (ρ : Representation k G V) (g : G) (v : V) :
    ρ.toLinearEquiv g v = ρ g v :=
  rfl

@[simp]
theorem toLinearEquiv_symm_apply (ρ : Representation k G V) (g : G) (v : V) :
    (ρ.toLinearEquiv g).symm v = ρ g⁻¹ v :=
  rfl

@[simp]
theorem coe_toLinearEquiv (ρ : Representation k G V) (g : G) :
    (ρ.toLinearEquiv g : V →ₗ[k] V) = ρ g :=
  rfl

variable [Fintype G] [Invertible (Fintype.card G : k)] (ρ : Representation k G V)
  (σ : Representation k G W)

/-- **The averaging map averages the orbit**: `ρ.averageMap v = ⅟|G| • ∑_g ρ g v`. -/
theorem averageMap_apply (v : V) :
    ρ.averageMap v = ⅟(Fintype.card G : k) • ∑ g, ρ g v := by
  simp [averageMap, GroupAlgebra.average, map_sum]

/-- **The kernel of the averaging map consists of the vectors whose orbit sums to `0`.** -/
theorem mem_ker_averageMap_iff {v : V} : v ∈ LinearMap.ker ρ.averageMap ↔ ∑ g, ρ g v = 0 := by
  rw [LinearMap.mem_ker, averageMap_apply, (isUnit_of_invertible _).smul_eq_zero]

/-- The averaging map is idempotent. -/
@[simp]
theorem averageMap_averageMap (v : V) : ρ.averageMap (ρ.averageMap v) = ρ.averageMap v :=
  ρ.averageMap_id _ (ρ.averageMap_invariant v)

/-- **A vector minus its average lies in the kernel of the averaging map.** -/
theorem sub_averageMap_mem_ker_averageMap (v : V) :
    v - ρ.averageMap v ∈ LinearMap.ker ρ.averageMap := by
  rw [LinearMap.mem_ker, map_sub, averageMap_averageMap, sub_self]

/-- **The invariants and the kernel of the averaging map are complementary.** -/
theorem isCompl_invariants_ker_averageMap :
    IsCompl ρ.invariants (LinearMap.ker ρ.averageMap) :=
  ρ.isProj_averageMap.isCompl

variable {ρ σ}

/-- **An intertwining map commutes with the averaging maps** (`IsIntertwiningMap.comp_asAlgebraHom`
for the average of the group). -/
theorem IsIntertwiningMap.map_averageMap {f : V →ₗ[k] W} (hf : ρ.IsIntertwiningMap σ f)
    (v : V) : f (ρ.averageMap v) = σ.averageMap (f v) :=
  LinearMap.congr_fun (hf.comp_asAlgebraHom (GroupAlgebra.average k G)) v

/-- **An intertwining map maps the kernel of the averaging map into that of the target.** -/
theorem IsIntertwiningMap.map_mem_ker_averageMap {f : V →ₗ[k] W} (hf : ρ.IsIntertwiningMap σ f)
    {v : V} (hv : v ∈ LinearMap.ker ρ.averageMap) : f v ∈ LinearMap.ker σ.averageMap := by
  rw [LinearMap.mem_ker, ← hf.map_averageMap, LinearMap.mem_ker.1 hv, map_zero]

variable (ρ)

/-- **An invariant linear map does not see the averaging**: `f (ρ.averageMap v) = f v` when
`f ∘ ρ g = f` for all `g`; `f` intertwines `ρ` with the trivial representation, whose averaging
map is the identity. -/
theorem map_averageMap_of_forall {f : V →ₗ[k] W} (hf : ∀ g v, f (ρ g v) = f v) (v : V) :
    f (ρ.averageMap v) = f v := by
  rw [IsIntertwiningMap.map_averageMap (σ := trivial k G W) ⟨fun g v ↦ hf g v⟩,
    averageMap_id _ _ fun _ ↦ by simp]

/-- **An invariant linear map vanishes on the kernel of the averaging map**:
`f v = f (ρ.averageMap v) = 0`. -/
theorem map_eq_zero_of_mem_ker_averageMap {f : V →ₗ[k] W} (hf : ∀ g v, f (ρ g v) = f v)
    {v : V} (hv : v ∈ LinearMap.ker ρ.averageMap) : f v = 0 := by
  rw [← ρ.map_averageMap_of_forall hf, LinearMap.mem_ker.1 hv, map_zero]

/-- **An invariant bilinear map pairs an invariant vector with a vector of the kernel of the
averaging map to `0`** (`map_eq_zero_of_mem_ker_averageMap` for `β u`). -/
theorem bilin_apply_eq_zero_of_mem_ker_averageMap {β : V →ₗ[k] V →ₗ[k] M}
    (hβ : ∀ g u v, β (ρ g u) (ρ g v) = β u v) {u w : V} (hu : u ∈ ρ.invariants)
    (hw : w ∈ LinearMap.ker ρ.averageMap) : β u w = 0 :=
  ρ.map_eq_zero_of_mem_ker_averageMap (f := β u) (fun g v ↦ by rw [← hβ g u v, hu g]) hw

/-- **Two invariant bilinear maps which agree on the kernel of the averaging map agree on
`V × ker`**: a vector is its average, which is invariant, plus a vector of the kernel
(`sub_averageMap_mem_ker_averageMap`), and an invariant bilinear map pairs an invariant vector
with a vector of the kernel to `0` (`bilin_apply_eq_zero_of_mem_ker_averageMap`). -/
theorem bilin_apply_eq_of_eqOn_ker_averageMap {β β' : V →ₗ[k] V →ₗ[k] M}
    (hβ : ∀ g u v, β (ρ g u) (ρ g v) = β u v) (hβ' : ∀ g u v, β' (ρ g u) (ρ g v) = β' u v)
    (heq : ∀ u ∈ LinearMap.ker ρ.averageMap, ∀ w ∈ LinearMap.ker ρ.averageMap, β u w = β' u w)
    (u : V) {w : V} (hw : w ∈ LinearMap.ker ρ.averageMap) : β u w = β' u w := by
  have ha := ρ.averageMap_invariant u
  rw [← sub_add_cancel u (ρ.averageMap u), map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, heq _ (ρ.sub_averageMap_mem_ker_averageMap u) w hw,
    ρ.bilin_apply_eq_zero_of_mem_ker_averageMap hβ ha hw,
    ρ.bilin_apply_eq_zero_of_mem_ker_averageMap hβ' ha hw]

/-- `bilin_apply_eq_of_eqOn_ker_averageMap` with the vector of the kernel on the left. -/
theorem bilin_apply_eq_of_eqOn_ker_averageMap' {β β' : V →ₗ[k] V →ₗ[k] M}
    (hβ : ∀ g u v, β (ρ g u) (ρ g v) = β u v) (hβ' : ∀ g u v, β' (ρ g u) (ρ g v) = β' u v)
    (heq : ∀ u ∈ LinearMap.ker ρ.averageMap, ∀ w ∈ LinearMap.ker ρ.averageMap, β u w = β' u w)
    {w : V} (hw : w ∈ LinearMap.ker ρ.averageMap) (u : V) : β w u = β' w u :=
  ρ.bilin_apply_eq_of_eqOn_ker_averageMap (β := β.flip) (β' := β'.flip) (fun g u v ↦ hβ g v u)
    (fun g u v ↦ hβ' g v u) (fun u hu w hw ↦ heq w hw u hu) u hw

end Representation
