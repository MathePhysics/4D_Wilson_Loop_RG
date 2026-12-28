module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ContinuousLinearEquiv
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

/-!
# The derivatives of a covariant family of operators

Let `τ`, `ρ` and `σ` be representations of a group on finite-dimensional normed spaces `E`, `V`
and `W`, and `A : E → (V →L W)` a family of maps covariant near a point `x₀`:
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` for `x` near `x₀`.  Then its first and second derivatives are
covariant: `DA(τ_g x₀)[τ_g x] = σ(g) DA(x₀)[x] ρ(g)⁻¹`, and the same for `D²A`
(`Representation.fderiv_apply_of_covariant`, `Representation.fderiv_fderiv_apply_of_covariant`).
No differentiability is needed: these are the covariance of the derivatives of maps intertwined on
germs (`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`), for the operators
`τ_g` and the conjugation `S ↦ σ(g) S ρ(g)⁻¹` as continuous linear equivalences
(`Representation.toContinuousLinearEquiv`).  At `x₀ = 0` it is the covariance of the first and
second order terms of a covariant family, as used for the one-loop integrands of Supplement
`S-sec:symbols`.

## Main definitions

* `Representation.IsCovariantNear τ ρ σ A x₀`: `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` for every `g` and
  every `x` near `x₀`.

## Main statements

* `Representation.fderiv_apply_of_covariant`: the first derivative is covariant.
* `Representation.fderiv_fderiv_apply_of_covariant`: the second derivative is covariant.
* `Representation.IsCovariantNear.comp`, `Representation.IsCovariantNear.add`,
  `Representation.IsCovariantNear.neg`, `Representation.IsCovariantNear.sub`,
  `Representation.IsCovariantNear.const_smul`, `Representation.IsCovariantNear.add_const`: the
  composites, sums, differences and multiples of covariant families, and their sums with
  intertwining maps, are covariant.
* `Representation.IsCovariantNear.congr_of_eventuallyEq`, `Representation.IsCovariantNear.congr`:
  covariance near `0` depends only on the germ at `0`.
* `Representation.IsCovariantNear.isIntertwiningMap_apply_zero`: the value at `0` of a family
  covariant near `0` commutes with the representations.
* `Representation.IsCovariantNear.adjoint`: the transposes of a covariant family are covariant,
  for unitary representations.
-/

@[expose] public section

open scoped Topology

namespace Representation

variable {𝕜 G E V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] {τ : Representation 𝕜 G E} {ρ : Representation 𝕜 G V}
  {σ : Representation 𝕜 G W} {A : E → V →L[𝕜] W} {g : G} {x₀ : E}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
variable (τ ρ σ A x₀) in
/-- **A family of maps covariant near `x₀`**: `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` for every `g` and every
`x` near `x₀`, the germ at `x₀` of the covariance of the families of the operators of the cosets
under the translations (`τ` the translations of the fields). -/
def IsCovariantNear : Prop :=
  ∀ g, ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] W) = ρ.linHom σ g (A x)

/-- A family covariant near `x₀`, `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹`, is `A ∘ τ_g = c_g ∘ A` near `x₀`
for the conjugation `c_g : S ↦ σ(g) S ρ(g)⁻¹` as a continuous linear equivalence. -/
theorem comp_toContinuousLinearEquiv_eventuallyEq
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] W) = ρ.linHom σ g (A x)) :
    A ∘ τ.toContinuousLinearEquiv g =ᶠ[𝓝 x₀]
      (ρ.toContinuousLinearEquiv g).arrowCongr (σ.toContinuousLinearEquiv g) ∘ A :=
  hA.mono fun x hx ↦ ContinuousLinearMap.coe_injective <| by
    rw [Function.comp_apply, Function.comp_apply, toContinuousLinearEquiv_apply, hx]
    ext v
    simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

/-- **The first derivative of a covariant family is covariant**: if
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near `x₀`, then `DA(τ_g x₀)[τ_g x] = σ(g) DA(x₀)[x] ρ(g)⁻¹`.  No
differentiability is needed. -/
theorem fderiv_apply_of_covariant
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] W) = ρ.linHom σ g (A x)) (x : E) :
    (fderiv 𝕜 A (τ g x₀) (τ g x) : V →ₗ[𝕜] W) = ρ.linHom σ g (fderiv 𝕜 A x₀ x) := by
  have h := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _
    (comp_toContinuousLinearEquiv_eventuallyEq hA) x
  rw [toContinuousLinearEquiv_apply, toContinuousLinearEquiv_apply] at h
  rw [h]
  ext v
  simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

/-- **The second derivative of a covariant family is covariant**: if
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near `x₀`, then
`D²A(τ_g x₀)[τ_g x, τ_g y] = σ(g) D²A(x₀)[x, y] ρ(g)⁻¹`.  No differentiability is needed. -/
theorem fderiv_fderiv_apply_of_covariant
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] W) = ρ.linHom σ g (A x)) (x y : E) :
    (fderiv 𝕜 (fderiv 𝕜 A) (τ g x₀) (τ g x) (τ g y) : V →ₗ[𝕜] W) =
      ρ.linHom σ g (fderiv 𝕜 (fderiv 𝕜 A) x₀ x y) := by
  have h := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp _ _
    (comp_toContinuousLinearEquiv_eventuallyEq hA) x y
  rw [toContinuousLinearEquiv_apply, toContinuousLinearEquiv_apply,
    toContinuousLinearEquiv_apply] at h
  rw [h]
  ext v
  simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The composites of covariant families are covariant**: if `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` and
`Γ(τ_g x) = π(g) Γ(x) σ(g)⁻¹` near `x₀`, then `(Γ A)(τ_g x) = π(g) (Γ A)(x) ρ(g)⁻¹` near `x₀`
(`Representation.linHom_comp`). -/
theorem IsCovariantNear.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    {π : Representation 𝕜 G U} {Γ : E → W →L[𝕜] U} (hΓ : τ.IsCovariantNear σ π Γ x₀)
    (hA : τ.IsCovariantNear ρ σ A x₀) :
    τ.IsCovariantNear ρ π (fun x ↦ (Γ x).comp (A x)) x₀ := fun g ↦ by
  filter_upwards [hΓ g, hA g] with x hΓx hAx
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, hΓx, hAx,
    linHom_comp]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **A covariant family plus a map which commutes with the representations is covariant**:
`σ(g) C ρ(g)⁻¹ = C` for an intertwining map `C`. -/
theorem IsCovariantNear.add_const (hA : τ.IsCovariantNear ρ σ A x₀) {C : V →L[𝕜] W}
    (hC : ρ.IsIntertwiningMap σ (C : V →ₗ[𝕜] W)) :
    τ.IsCovariantNear ρ σ (fun x ↦ A x + C) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add, hx, map_add]
  congr 1
  ext v
  have h := hC.isIntertwining g (ρ g⁻¹ v)
  simp only [ContinuousLinearMap.coe_coe] at h
  simp [linHom_apply, ← h, ← mul_apply_eq_comp, ← map_mul]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The sums of covariant families are covariant**: the conjugation `S ↦ σ(g) S ρ(g)⁻¹` is
linear. -/
theorem IsCovariantNear.add {B : E → V →L[𝕜] W} (hA : τ.IsCovariantNear ρ σ A x₀)
    (hB : τ.IsCovariantNear ρ σ B x₀) : τ.IsCovariantNear ρ σ (fun x ↦ A x + B x) x₀ :=
  fun g ↦ by
    filter_upwards [hA g, hB g] with x hAx hBx
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add, hAx, hBx,
      map_add]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The negatives of covariant families are covariant.** -/
theorem IsCovariantNear.neg (hA : τ.IsCovariantNear ρ σ A x₀) :
    τ.IsCovariantNear ρ σ (fun x ↦ -A x) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_neg, hx, map_neg]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The differences of covariant families are covariant.** -/
theorem IsCovariantNear.sub {B : E → V →L[𝕜] W} (hA : τ.IsCovariantNear ρ σ A x₀)
    (hB : τ.IsCovariantNear ρ σ B x₀) : τ.IsCovariantNear ρ σ (fun x ↦ A x - B x) x₀ := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The multiples of covariant families are covariant.** -/
theorem IsCovariantNear.const_smul (hA : τ.IsCovariantNear ρ σ A x₀) (r : 𝕜) :
    τ.IsCovariantNear ρ σ (fun x ↦ r • A x) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, hx, map_smul]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **Covariance near `0` depends only on the germ at `0`**: the representation `τ` fixes `0`, so
when it is continuous at `0`, `B(τ_g x) = A(τ_g x)` for `x` near `0` when `B = A` near `0`.  On a
finite-dimensional `E` the continuity is automatic (`LinearMap.continuous_of_finiteDimensional`). -/
theorem IsCovariantNear.congr_of_eventuallyEq {B : E → V →L[𝕜] W} (hA : τ.IsCovariantNear ρ σ A 0)
    (hτ : ∀ g, ContinuousAt (τ g) 0) (h : B =ᶠ[𝓝 0] A) : τ.IsCovariantNear ρ σ B 0 := fun g ↦ by
  have hτ : Filter.Tendsto (τ g) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (hτ g).tendsto
  filter_upwards [hA g, h, hτ.eventually h] with x hx hBA hτBA
  rw [hτBA, hx, hBA]

omit [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- **The covariance near `0` is a property of the germ at `0`**, on a finite-dimensional space,
where the representation `τ` is continuous (`IsCovariantNear.congr_of_eventuallyEq`). -/
theorem IsCovariantNear.congr (hA : τ.IsCovariantNear ρ σ A 0) {B : E → V →L[𝕜] W}
    (h : B =ᶠ[𝓝 0] A) : τ.IsCovariantNear ρ σ B 0 :=
  hA.congr_of_eventuallyEq (fun g ↦ (τ g).continuous_of_finiteDimensional.continuousAt) h

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 W] in
/-- **The value at `0` of a family covariant near `0` commutes with the representations**: the
representation `τ` fixes `0`, so `A(0) = σ(g) A(0) ρ(g)⁻¹`. -/
theorem IsCovariantNear.isIntertwiningMap_apply_zero (hA : τ.IsCovariantNear ρ σ A 0) :
    ρ.IsIntertwiningMap σ (A 0 : V →ₗ[𝕜] W) := by
  refine (isIntertwiningMap_iff _ _ _).2 fun g v ↦ ?_
  have h := LinearMap.congr_fun ((hA g).self_of_nhds) (ρ g v)
  rw [map_zero, linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← mul_apply_eq_comp,
    ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
  exact h

/-- **The transposes of a family covariant near `x₀` are covariant near `x₀`**, for unitary
representations: `(σ(g) A ρ(g)⁻¹)ᵀ = ρ(g) Aᵀ σ(g)⁻¹`
(`Representation.IsUnitary.adjoint_linHom_apply`). -/
theorem IsCovariantNear.adjoint {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {τ : Representation ℝ G E} {ρ : Representation ℝ G V} {σ : Representation ℝ G W}
    {A : E → V →L[ℝ] W} {x₀ : E} (hA : τ.IsCovariantNear ρ σ A x₀) (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) :
    τ.IsCovariantNear σ ρ (fun x ↦ ContinuousLinearMap.adjoint (A x)) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.adjoint_toLinearMap, hx,
    hρ.adjoint_linHom_apply hσ]

end Representation
