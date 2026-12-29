module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.ExtendByZeroSplitting
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Reindex

/-!
# Orthogonal splittings of the `𝔤`-valued `ℓ²` functions by extensions by zero

Along an injective map `f : κ → ι` of the index types, the extension by zero
`LieSpace.extendL2 f` of the `𝔤`-valued `ℓ²` functions is an isometric embedding: the pull-back
`LieSpace.funLeftL2 f`, its transpose (`LieSpace.adjoint_extendL2`), is a left inverse
(`LieSpace.funLeftL2_comp_extendL2`).  Two maps with complementary images split the functions on
`ι`, orthogonally for injective maps, `ext_f ext_fᵀ + ext_g ext_gᵀ = 1`
(`LieSpace.extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2`).  Both are the identities of the
functions (`LinearMap.funLeft_comp_extendByZero`,
`LinearMap.extendByZero_comp_funLeft_add_extendByZero_comp_funLeft`) read on `ℓ²`.

On the bonds of the unit lattice of a step these are the star bonds `𝖻'^*` and the central bonds
`b_0(𝖼')` (Core `def:coordinate-setting` and the remark after it), the splitting `ι ⊕ k` of the
plain parametrisation of Supplement `S-prop:current-terms`(b).

## Main statements

* `LieSpace.funLeftL2_comp_extendL2`, `LieSpace.adjoint_extendL2_comp_extendL2`: the extension by
  zero along an injective map is an isometric embedding, `ext_fᵀ ext_f = 1`;
  `LieSpace.norm_extendL2`.
* `LieSpace.extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2`: the splitting along two maps
  with complementary images.
-/

@[expose] public section

open Function

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι κ κ' : Type*}

/-- **The pull-back is a left inverse of the extension by zero along an injective map**
(`LinearMap.funLeft_comp_extendByZero`). -/
theorem funLeftL2_comp_extendL2 {f : κ → ι} (hf : f.Injective) :
    funLeftL2 hG f ∘ₗ extendL2 hG f = LinearMap.id :=
  LinearMap.ext fun g ↦ WithLp.ofLp_injective 2 <|
    LinearMap.congr_fun (LinearMap.funLeft_comp_extendByZero ℝ (LieSpace hG) hf) g.ofLp

/-- **The extension by zero along an injective map is an isometric embedding**:
`ext_fᵀ ext_f = 1` (`adjoint_extendL2`, `funLeftL2_comp_extendL2`). -/
theorem adjoint_extendL2_comp_extendL2 [Fintype ι] [Fintype κ] {f : κ → ι} (hf : f.Injective) :
    (extendL2 hG f).adjoint ∘ₗ extendL2 hG f = LinearMap.id := by
  rw [adjoint_extendL2 hf, funLeftL2_comp_extendL2 hG hf]

/-- **The extension by zero along an injective map preserves the norms.** -/
theorem norm_extendL2 [Fintype ι] [Fintype κ] {f : κ → ι} (hf : f.Injective) (g : L2 hG κ) :
    ‖extendL2 hG f g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    adjoint_extendL2_comp_extendL2 hG hf, LinearMap.id_apply]

/-- **Two maps with complementary images split the `ℓ²` functions**:
`ext_f ∘ funLeft f + ext_g ∘ funLeft g = 1`.  For injective maps the pull-backs are the transposes
(`adjoint_extendL2`), so that the splitting is orthogonal, `ext_f ext_fᵀ + ext_g ext_gᵀ = 1`. -/
theorem extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2 {f : κ → ι} {g : κ' → ι}
    (h : IsCompl (Set.range f) (Set.range g)) :
    extendL2 hG f ∘ₗ funLeftL2 hG f + extendL2 hG g ∘ₗ funLeftL2 hG g = LinearMap.id :=
  LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| LinearMap.congr_fun
    (LinearMap.extendByZero_comp_funLeft_add_extendByZero_comp_funLeft ℝ (LieSpace hG) h)
      x.ofLp

end CoreLean.GaugeGroup.LieSpace
