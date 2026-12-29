module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockIsometry

/-!
# Kernels of the blocks of maps which commute with the translations

For a map `f` which commutes with the translations `T_p = ker ψ₀`, the block of `f` on a real
Bloch block is its restriction (`IsKerIntertwining.coe_blochBlockMap_apply`), so its kernel is the
part of the block in the kernel of `f` (`IsKerIntertwining.mem_ker_blochBlockMap_iff`).  The
inverse of an equivalence which commutes with `T_p` commutes with `T_p`
(`IsKerIntertwining.symm`), and the block of an isometry which commutes with `T_p` and carries the
kernel of `f` onto that of `f'` carries the kernels of the blocks onto each other
(`map_ker_blochBlockMap_blochBlockIsometry`).

## Main statements

* `Representation.IsKerIntertwining.symm`: the inverse of an intertwining equivalence.
* `Representation.IsKerIntertwining.blochBlockMap_apply_eq_zero_iff`,
  `Representation.IsKerIntertwining.mem_ker_blochBlockMap_iff`: the kernel of a block.
* `Representation.map_ker_blochBlockMap_blochBlockIsometry`: the kernels of the blocks of two maps
  whose kernels correspond under an intertwining isometry.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms` (step (b)).
-/

@[expose] public section

noncomputable section

namespace Representation

section Symm

variable {k G V W : Type*} [CommSemiring k] [AddCommGroup G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] {ρ : Representation k (Multiplicative G) V}
  {σ : Representation k (Multiplicative G) W} {ψ₀ : AddChar G ℂ}

/-- **The inverse of an equivalence which commutes with `T_p` commutes with `T_p`.** -/
theorem IsKerIntertwining.symm {e : V ≃ₗ[k] W} (he : ρ.IsKerIntertwining σ ψ₀ (e : V →ₗ[k] W)) :
    σ.IsKerIntertwining ρ ψ₀ (e.symm : W →ₗ[k] V) := ⟨fun g w ↦ by
  obtain ⟨v, rfl⟩ := e.surjective w
  have h := he.isIntertwining g v
  simp only [LinearEquiv.coe_coe] at h ⊢
  rw [← h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩

end Symm

variable {H V W V' W' : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ρ' : Representation ℝ (Multiplicative H) V'} {σ' : Representation ℝ (Multiplicative H) W'}
  {ψ₀ : AddChar H ℂ} {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}

/-- **The block of a map which commutes with `T_p` vanishes exactly on the kernel of the map.** -/
theorem IsKerIntertwining.blochBlockMap_apply_eq_zero_iff {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (v : ρ.blochBlock ψ₀ j) :
    blochBlockMap ρ σ ψ₀ f j v = 0 ↔ (v : V) ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker, ← hf.coe_blochBlockMap_apply, Submodule.coe_eq_zero]

/-- **The kernel of the block of a map which commutes with `T_p`** is the part of the block in
the kernel of the map. -/
theorem IsKerIntertwining.mem_ker_blochBlockMap_iff {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (v : ρ.blochBlock ψ₀ j) :
    v ∈ LinearMap.ker (blochBlockMap ρ σ ψ₀ f j) ↔ (v : V) ∈ LinearMap.ker f :=
  LinearMap.mem_ker.trans (hf.blochBlockMap_apply_eq_zero_iff v)

/-- **An isometry which commutes with `T_p` and matches the kernels of two maps matches the
kernels of their blocks**: if `f' (e v) = 0 ↔ f v = 0`, the block of `e` carries the kernel of
the block of `f` onto that of `f'`. -/
theorem map_ker_blochBlockMap_blochBlockIsometry {e : V ≃ₗᵢ[ℝ] V'}
    (he : ρ.IsKerIntertwining ρ' ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] V')) {f : V →ₗ[ℝ] W}
    {f' : V' →ₗ[ℝ] W'} (hf : ρ.IsKerIntertwining σ ψ₀ f) (hf' : ρ'.IsKerIntertwining σ' ψ₀ f')
    (hK : ∀ v, f' (e v) = 0 ↔ f v = 0) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (LinearMap.ker (blochBlockMap ρ σ ψ₀ f j)).map
        ((blochBlockIsometry e he j).toLinearEquiv : ρ.blochBlock ψ₀ j →ₗ[ℝ] ρ'.blochBlock ψ₀ j) =
      LinearMap.ker (blochBlockMap ρ' σ' ψ₀ f' j) := by
  ext x
  simp only [Submodule.mem_map, hf.mem_ker_blochBlockMap_iff, hf'.mem_ker_blochBlockMap_iff,
    LinearMap.mem_ker, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [coe_blochBlockIsometry_apply, hK]
  · intro hx
    refine ⟨(blochBlockIsometry e he j).symm x, ?_, LinearIsometryEquiv.apply_symm_apply _ x⟩
    rwa [← hK, ← coe_blochBlockIsometry_apply e he, LinearIsometryEquiv.apply_symm_apply]

end Representation

end
