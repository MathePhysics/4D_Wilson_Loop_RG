module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The derivatives of the inverses of a family of continuous linear maps

For a family `A : X → (E →L F)` of continuous linear maps between Banach spaces, invertible at
`x`, the inverses `y ↦ A(y)⁻¹` (`ContinuousLinearMap.inverse`) are as smooth at `x` as `A`
(`ContDiffAt.clm_inverse`), and their first two derivatives are those of the expansion of the
inverse: with `a = A(x)`,
* `D(A⁻¹)(x)[u] = -a⁻¹ DA(x)[u] a⁻¹` (`fderiv_clm_inverse_apply`);
* `D²(A⁻¹)(x)[u, v] = a⁻¹ DA[u] a⁻¹ DA[v] a⁻¹ + a⁻¹ DA[v] a⁻¹ DA[u] a⁻¹ - a⁻¹ D²A[u, v] a⁻¹`
  (`fderiv_fderiv_clm_inverse_apply`).

Both follow from the Leibniz rules (`fderiv_clm_comp`, `fderiv_fderiv_clm_comp_apply`) for
`A⁻¹ A = 1`, which holds near `x` since the invertible maps form an open set.  Mathlib has the
derivative of `Ring.inverse` at a unit (`hasFDerivAt_ringInverse`) and the smoothness of the
inversion of continuous linear maps (`contDiffAt_map_inverse`), but not these formulas for
families.

The inverses of a covariant family are covariant (`Representation.IsCovariantNear.inverse`).

## Main statements

* `ContDiffAt.clm_inverse`: the inverses of a family of class `Cⁿ` are of class `Cⁿ`.
* `HasFDerivAt.clm_inverse`, `fderiv_clm_inverse_apply`, `fderiv_fderiv_clm_inverse_apply`: their
  first two derivatives.
* `Representation.IsCovariantNear.inverse`: the inverses of a covariant family are covariant.

## References

* Supplement `S-prop:bare-polarisation`, Step 2: the vertices of the inverses
  `S_D = (Dᵀ D)⁻²`, `h_⊥⁻¹` of the factor of the Feynman gauge determinant.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {A : X → E →L[𝕜] F} {x : X}

/-- **The inverses of a family of class `Cⁿ` are of class `Cⁿ`** at a point where the family is
invertible (`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`). -/
theorem ContDiffAt.clm_inverse {n : WithTop ℕ∞} (hA : ContDiffAt 𝕜 n A x)
    (hx : (A x).IsInvertible) : ContDiffAt 𝕜 n (fun y ↦ (A y).inverse) x :=
  hx.contDiffAt_map_inverse.comp x hA

omit [NormedSpace 𝕜 X] in
/-- **A family invertible at `x` and continuous there is invertible near `x`**, with
`A(y)⁻¹ A(y) = 1`: the invertible maps form an open set
(`ContinuousLinearMap.IsInvertible.eventually_nhds`). -/
theorem ContinuousAt.eventually_inverse_comp_self (hA : ContinuousAt A x)
    (hx : (A x).IsInvertible) : (fun y ↦ (A y).inverse ∘L A y) =ᶠ[𝓝 x] fun _ ↦ .id 𝕜 E :=
  (hA.eventually hx.eventually_nhds).mono fun _ hy ↦ hy.inverse_comp_self

/-- **The derivative of the inverses of a family**: `D(A⁻¹)(x)[u] = -a⁻¹ DA(x)[u] a⁻¹` for
`a = A(x)` invertible, from the Leibniz rule for `A⁻¹ A = 1` near `x`. -/
theorem fderiv_clm_inverse_apply (hA : DifferentiableAt 𝕜 A x) (hx : (A x).IsInvertible) (u : X) :
    fderiv 𝕜 (fun y ↦ (A y).inverse) x u =
      -((A x).inverse ∘L fderiv 𝕜 A x u ∘L (A x).inverse) := by
  have hB : DifferentiableAt 𝕜 (fun y ↦ (A y).inverse) x :=
    (hx.contDiffAt_map_inverse (n := 1).differentiableAt one_ne_zero).comp x hA
  have h := congr($((hA.continuousAt.eventually_inverse_comp_self hx).fderiv_eq (𝕜 := 𝕜)) u)
  rw [fderiv_clm_comp hB hA, fderiv_fun_const] at h
  simp only [add_apply, coe_comp, Function.comp_apply, compL_apply, flip_apply,
    Pi.zero_apply, zero_apply] at h
  calc fderiv 𝕜 (fun y ↦ (A y).inverse) x u
      = fderiv 𝕜 (fun y ↦ (A y).inverse) x u ∘L (A x ∘L (A x).inverse) := by
        rw [hx.self_comp_inverse, comp_id]
    _ = (fderiv 𝕜 (fun y ↦ (A y).inverse) x u ∘L A x) ∘L (A x).inverse := rfl
    _ = _ := by rw [eq_neg_of_add_eq_zero_right h, neg_comp, comp_assoc]

/-- **The derivative of the inverses of a family**: if `A` has the derivative `A'` at `x` and
`a = A(x)` is invertible, then `y ↦ A(y)⁻¹` has the derivative `u ↦ -a⁻¹ A'[u] a⁻¹` at `x`
(`fderiv_clm_inverse_apply`). -/
theorem HasFDerivAt.clm_inverse {A' : X →L[𝕜] E →L[𝕜] F} (hA : HasFDerivAt A A' x)
    (hx : (A x).IsInvertible) :
    HasFDerivAt (fun y ↦ (A y).inverse)
      (-((compL 𝕜 F F E (A x).inverse).comp (((compL 𝕜 F E F).flip (A x).inverse).comp A'))) x := by
  have hB : DifferentiableAt 𝕜 (fun y ↦ (A y).inverse) x :=
    ((hx.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).comp x hA.differentiableAt
  refine hB.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [fderiv_clm_inverse_apply hA.differentiableAt hx, hA.fderiv]
  rfl

/-- **The second derivative of the inverses of a family**: for `A` of class `C²` at `x` with
`a = A(x)` invertible,
`D²(A⁻¹)(x)[u, v] = a⁻¹ DA[u] a⁻¹ DA[v] a⁻¹ + a⁻¹ DA[v] a⁻¹ DA[u] a⁻¹ - a⁻¹ D²A[u, v] a⁻¹`,
from the second-order Leibniz rule (`fderiv_fderiv_clm_comp_apply`) for `A⁻¹ A = 1` near `x`. -/
theorem fderiv_fderiv_clm_inverse_apply (hA : ContDiffAt 𝕜 2 A x) (hx : (A x).IsInvertible)
    (u v : X) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ (A y).inverse) x u v =
      (A x).inverse ∘L fderiv 𝕜 A x u ∘L (A x).inverse ∘L fderiv 𝕜 A x v ∘L (A x).inverse +
        (A x).inverse ∘L fderiv 𝕜 A x v ∘L (A x).inverse ∘L fderiv 𝕜 A x u ∘L (A x).inverse -
        (A x).inverse ∘L fderiv 𝕜 (fderiv 𝕜 A) x u v ∘L (A x).inverse := by
  have hA₁ := hA.differentiableAt (by simp)
  have h := fderiv_fderiv_clm_comp_apply (hA.clm_inverse hx) hA u v
  rw [((hA.continuousAt.eventually_inverse_comp_self hx).fderiv (𝕜 := 𝕜)).fderiv_eq,
    fderiv_fun_const, Pi.zero_def, fderiv_fun_const] at h
  simp only [Pi.zero_apply, zero_apply, fderiv_clm_inverse_apply hA₁ hx] at h
  set b := (A x).inverse
  have h' := congr($h ∘L b)
  simp only [zero_comp, add_comp, comp_assoc, add_assoc] at h'
  calc fderiv 𝕜 (fderiv 𝕜 fun y ↦ (A y).inverse) x u v
      = fderiv 𝕜 (fderiv 𝕜 fun y ↦ (A y).inverse) x u v ∘L (A x ∘L b) := by
        rw [hx.self_comp_inverse, comp_id]
    _ = _ := by
        rw [eq_neg_of_add_eq_zero_left h'.symm]
        simp only [neg_comp, comp_assoc, neg_add, neg_neg]
        abel

namespace Representation

variable {G : Type*} [CompleteSpace 𝕜] [Group G] [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 F] {τ : Representation 𝕜 G X} {ρ : Representation 𝕜 G E}
  {σ : Representation 𝕜 G F} {x₀ : X}

omit [CompleteSpace E] [FiniteDimensional 𝕜 X] in
/-- **The inverses of a covariant family are covariant**: if `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near
`x₀`, then `A(τ_g x)⁻¹ = ρ(g) A(x)⁻¹ σ(g)⁻¹` near `x₀`, whether or not `A(x)` is invertible
(`ContinuousLinearMap.inverse_equiv_comp`, `ContinuousLinearMap.inverse_comp_equiv`). -/
theorem IsCovariantNear.inverse (hA : τ.IsCovariantNear ρ σ A x₀) :
    τ.IsCovariantNear σ ρ (fun x ↦ (A x).inverse) x₀ := fun g ↦ by
  filter_upwards [hA g] with x hx
  have h : A (τ g x) = (σ.toContinuousLinearEquiv g : F →L[𝕜] F) ∘L A x ∘L
      ((ρ.toContinuousLinearEquiv g).symm : E →L[𝕜] E) := by
    ext v
    simpa [linHom_apply] using congr($hx v)
  rw [h, inverse_equiv_comp, inverse_comp_equiv]
  ext v
  simp [linHom_apply]

end Representation
