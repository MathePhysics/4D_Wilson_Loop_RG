module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An orthonormal basis with a prescribed vector in the kernel

`LinearMap.exists_orthonormalBasis_apply_eq_zero` chooses an orthonormal basis whose vector
at a prescribed index lies in the kernel of a linear map. The rank bound gives a nonzero
kernel vector, which we normalize and extend to a basis.
-/

@[expose] public section

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A map of rank less than the dimension of its source kills a prescribed member of some
orthonormal basis. -/
theorem LinearMap.exists_orthonormalBasis_apply_eq_zero [FiniteDimensional 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Fintype ι] (A : E →ₗ[𝕜] F) (i : ι)
    (hd : Module.finrank 𝕜 E = Fintype.card ι) (hA : A.rank < Fintype.card ι) :
    ∃ b : OrthonormalBasis ι 𝕜 E, A (b i) = 0 := by
  have hk : LinearMap.ker A ≠ ⊥ := by
    intro h
    have hlt := Module.finrank_lt_of_rank_lt hA
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h), hd] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let y := (‖x‖⁻¹ : 𝕜) • x
  have ho : Orthonormal 𝕜 (({i} : Set ι).domRestrict fun _ ↦ y) :=
    orthonormal_subsingleton_iff.mpr fun _ ↦ norm_smul_inv_norm hx0
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hd
  refine ⟨b, ?_⟩
  rw [hb i (Set.mem_singleton i)]
  exact LinearMap.mem_ker.mp ((LinearMap.ker A).smul_mem _ hx)
