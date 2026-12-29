module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# A graph over a complement parametrises a kernel

Let `π : V → S` and `f : S → V` with `π f = 1`, so that `f` is a graph over `S`, and let
`M : V → W` vanish on the range of `f`.  Then `f` parametrises the kernel of `M`,
`range f = ker M` (equivalently `Function.Exact f M`, `LinearMap.exact_iff`), exactly when the
kernels of `π` and of `M` are disjoint (`LinearMap.range_eq_ker_iff_disjoint`): an `x` with
`M x = 0` differs from `f (π x)` by an element of both kernels.  No dimension count is needed.

This is how the parametrisation `𝒫` of a linear constraint `M` by the variables of a complement
of the solved variables (Core `def:unit-average`(iii): the star bonds, the solved variables being
the central bonds, on which `M` is the invertible map `L q`) is shown to cover all the solutions:
the kernels are disjoint when the kernel of `π` lies in the range of a map `k` after which `M` is
injective (`LinearMap.range_eq_ker_of_injective_comp`), and the kernel of `π` lies in the range of
`k` when `ι π + k κ = 1` for some `ι`, `κ`, for instance for an orthogonal splitting
`ι ιᵀ + k kᵀ = 1` (`LinearMap.ker_le_range_of_add_comp_eq_id`).

## Main statements

* `LinearMap.ker_le_range_of_add_comp_eq_id`: `ker π ≤ range k` when `ι π + k κ = 1`.
* `LinearMap.range_eq_ker_iff_disjoint`: `range f = ker M ↔ Disjoint (ker π) (ker M)`.
* `LinearMap.range_eq_ker_of_injective_comp`: `range f = ker M` when `ker π ≤ range k` and `M k`
  is injective.
-/

@[expose] public section

open Function

namespace LinearMap

section Semiring

variable {R S C V : Type*} [Semiring R] [AddCommMonoid S] [Module R S] [AddCommMonoid C]
  [Module R C] [AddCommMonoid V] [Module R V]

/-- **A splitting `ι π + k κ = 1` puts the kernel of `π` in the range of `k`**: `x = k (κ x)` when
`π x = 0`. -/
theorem ker_le_range_of_add_comp_eq_id {ι : S →ₗ[R] V} {π : V →ₗ[R] S} {k : C →ₗ[R] V}
    {κ : V →ₗ[R] C} (h : ι ∘ₗ π + k ∘ₗ κ = id) : ker π ≤ range k := fun x hx ↦
  ⟨κ x, by simpa [mem_ker.1 hx] using LinearMap.congr_fun h x⟩

end Semiring

section Ring

variable {R S C V W : Type*} [Ring R] [AddCommGroup S] [Module R S] [AddCommGroup C] [Module R C]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **A graph parametrises the kernel exactly when the kernels are disjoint**: if `π f = 1` and
`M f = 0`, then `range f = ker M` if and only if `ker π` and `ker M` are disjoint. -/
theorem range_eq_ker_iff_disjoint {f : S →ₗ[R] V} {π : V →ₗ[R] S} {M : V →ₗ[R] W}
    (hπ : π ∘ₗ f = id) (hM : M ∘ₗ f = 0) : range f = ker M ↔ Disjoint (ker π) (ker M) := by
  have hπf (s : S) : π (f s) = s := LinearMap.congr_fun hπ s
  refine ⟨fun h ↦ Submodule.disjoint_def.2 fun x hx hxM ↦ ?_,
    fun h ↦ le_antisymm (range_le_ker_iff.2 hM) fun x hx ↦ ⟨π x, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := h ▸ hxM
    rw [mem_ker, hπf] at hx
    rw [hx, map_zero]
  · have hz : x - f (π x) ∈ ker π := by rw [mem_ker, map_sub, hπf, sub_self]
    have hzM : x - f (π x) ∈ ker M := by
      rw [mem_ker, map_sub, mem_ker.1 hx, ← comp_apply, hM, LinearMap.zero_apply, sub_zero]
    exact (sub_eq_zero.1 (Submodule.disjoint_def.1 h _ hz hzM)).symm

/-- **A graph over a complement of the solved variables parametrises the kernel**: if
`π f = 1`, `M f = 0`, the kernel of `π` lies in the range of `k` and `M k` is injective, then
`range f = ker M` (`range_eq_ker_iff_disjoint`). -/
theorem range_eq_ker_of_injective_comp {f : S →ₗ[R] V} {π : V →ₗ[R] S} {M : V →ₗ[R] W}
    {k : C →ₗ[R] V} (hπ : π ∘ₗ f = id) (hM : M ∘ₗ f = 0) (hk : ker π ≤ range k)
    (hMk : Injective (M ∘ₗ k)) : range f = ker M := by
  refine (range_eq_ker_iff_disjoint hπ hM).2 (Submodule.disjoint_def.2 fun x hx hxM ↦ ?_)
  obtain ⟨c, rfl⟩ := hk hx
  have hc : c = 0 := hMk (by rw [comp_apply, mem_ker.1 hxM, map_zero])
  rw [hc, map_zero]

end Ring

end LinearMap
