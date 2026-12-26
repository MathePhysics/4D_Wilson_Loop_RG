module

public import CoreLean.WilsonLoop.GaugeGroup.LieL2
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLpFunLeft
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pull-backs and extensions by zero of the `𝔤`-valued `ℓ²` functions

Along a map `f : κ → ι` of the index types, the `𝔤`-valued `ℓ²` functions pull back,
`g ↦ g ∘ f` (`LieSpace.funLeftL2`), and along an injective map they extend by zero
(`LieSpace.extendL2`, `Function.ExtendByZero.linearMap`).  For an injective `f` the two are
adjoint (`LieSpace.adjoint_extendL2`): the extension by zero of the functions on a set `T` of
bonds is the map from the fields on `T` to the `1`-forms, and its transpose is the restriction to
`T`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.funLeftL2 hG f`: the pull-back `g ↦ g ∘ f`; along
  `Prod.snd : Fin 4 × Site n → Site n` it reads a `0`-form at the base points of the bonds.
* `CoreLean.GaugeGroup.LieSpace.extendL2 hG f`: the extension by zero along `f`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.adjoint_extendL2`: the transpose of the extension by zero along an
  injective map is the pull-back.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι κ : Type*}

/-- **The pull-back of the `𝔤`-valued `ℓ²` functions along a map** `f : κ → ι`: `g ↦ g ∘ f`.  Along
`Prod.snd : Fin 4 × Site n → Site n` it reads a `0`-form at the base points of the bonds. -/
def funLeftL2 (f : κ → ι) : L2 hG ι →ₗ[ℝ] L2 hG κ :=
  (PiLp.funLeftL ℝ (LieSpace hG) f).toLinearMap

/-- **The extension by zero of the `𝔤`-valued `ℓ²` functions along a map** `f : κ → ι`:
`g ↦ extend f g 0` (`Function.ExtendByZero.linearMap`).  Along the inclusion of a set of bonds it
is the map from the fields on the set to the `1`-forms. -/
def extendL2 (f : κ → ι) : L2 hG κ →ₗ[ℝ] L2 hG ι :=
  (WithLp.linearEquiv 2 ℝ (ι → LieSpace hG)).symm.toLinearMap ∘ₗ
    Function.ExtendByZero.linearMap ℝ (LieSpace hG) f ∘ₗ
      (WithLp.linearEquiv 2 ℝ (κ → LieSpace hG)).toLinearMap

variable {hG}

@[simp]
theorem ofLp_funLeftL2_apply (f : κ → ι) (g : L2 hG ι) (k : κ) :
    (funLeftL2 hG f g).ofLp k = g.ofLp (f k) :=
  rfl

@[simp]
theorem ofLp_extendL2_apply (f : κ → ι) (g : L2 hG κ) (i : ι) :
    (extendL2 hG f g).ofLp i = Function.extend f g.ofLp 0 i :=
  rfl

/-- The extension by zero along an injective map at a point of the image. -/
theorem ofLp_extendL2_apply_self {f : κ → ι} (hf : f.Injective) (g : L2 hG κ) (k : κ) :
    (extendL2 hG f g).ofLp (f k) = g.ofLp k :=
  hf.extend_apply _ _ k

/-- **The transpose of the extension by zero along an injective map is the pull-back**:
`⟨extend f g, h⟩ = ⟨g, h ∘ f⟩`. -/
theorem adjoint_extendL2 [Fintype ι] [Fintype κ] {f : κ → ι} (hf : f.Injective) :
    (extendL2 hG f).adjoint = funLeftL2 hG f := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun h g ↦ ?_).symm
  simp only [PiLp.inner_apply, ofLp_funLeftL2_apply, ofLp_extendL2_apply]
  refine Fintype.sum_of_injective f hf _ _ (fun i hi ↦ ?_) fun k ↦ by rw [hf.extend_apply]
  rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hi ⟨k, hk⟩, Pi.zero_apply, inner_zero_right]

end CoreLean.GaugeGroup.LieSpace
