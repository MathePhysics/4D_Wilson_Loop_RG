module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates

/-!
# Cauchy estimates in the norm of the supremum

The estimates of `RealCauchyEstimates` for a map `f` with values in the functions `ι → E` on a
finite type, with values in a real inner product space `E`.  The tests are the scalar products
`f ↦ ⟪u, f i⟫`, `‖u‖ ≤ 1`, which norm the functions in the norm of the supremum
(`isNormingFamily_inner_eval`), so that the bounds do not depend on the number of the indices.  The
map itself takes its values in the Hilbert sum `PiLp 2`, the space of the fields in which the
operators act; its derivatives are bounded value by value.

## Main statements

* `isNormingFamily_inner_eval`: the tests are a norming family.
* `norm_fderiv_apply_le_of_forall_inner`: `‖(Df(x) v) i‖ ≤ (M / ρ) ‖v‖`.
* `norm_fderiv_fderiv_apply_le_of_forall_inner`: `‖(D²f(x)[v, w]) i‖ ≤ (4M / ρ²) ‖v‖ ‖w‖`.
-/

@[expose] public section

open Metric

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The values `f ↦ ⟪u, f i⟫`, `‖u‖ ≤ 1`, as complex numbers, norm the functions on a finite type
in the norm of the supremum. -/
theorem isNormingFamily_inner_eval [Nonempty ι] :
    IsNormingFamily fun p : ι × closedBall (0 : E) 1 ↦
      Complex.ofRealCLM.comp ((innerSL ℝ (p.2 : E)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) p.1)) := by
  intro f C h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC : 0 ≤ C := (norm_nonneg _).trans (h (i₀, ⟨0, by simp⟩))
  refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦
    (isNormingFamily_innerSL (𝕜 := ℝ) (E := E)).norm_le fun u ↦ ?_
  simpa using h (i, u)

omit [Fintype ι] in
/-- **Cauchy's estimate of the first derivative in the norm of the supremum**: if the scalar
products of the values of `f` along the lines `x + t v`, `‖v‖ ≤ 1`, have holomorphic extensions
with the bound `M` on the disc of the radius `ρ`, then the values of `Df(x) v` are at most
`(M / ρ) ‖v‖`. -/
theorem norm_fderiv_apply_le_of_forall_inner [Finite ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → PiLp 2 fun _ : ι ↦ E} {x : X}
    {ρ M : ℝ} (hρ : 0 < ρ)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∀ (i : ι) (u : E), ‖u‖ ≤ 1 → HasBoundedHolomorphicExtension
      (fun t : ℝ ↦ ((inner ℝ u ((f (x + t • v)).ofLp i) : ℝ) : ℂ)) 0 ρ M) (v : X) (i : ι) :
    ‖(fderiv ℝ f x v).ofLp i‖ ≤ M / ρ * ‖v‖ := by
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  let e : (PiLp 2 fun _ : ι ↦ E) ≃L[ℝ] (ι → E) := PiLp.continuousLinearEquiv 2 ℝ _
  have hf : fderiv ℝ (e ∘ f) x v = (fderiv ℝ f x v).ofLp := by
    rw [e.comp_fderiv]
    rfl
  rw [← hf]
  exact (norm_le_pi_norm _ i).trans <| (fderiv ℝ (e ∘ f) x).le_of_opNorm_le
    (norm_fderiv_le_of_hasBoundedHolomorphicExtension isNormingFamily_inner_eval hρ fun v hv p ↦
      h v hv p.1 p.2 (mem_closedBall_zero_iff.1 p.2.2)) v

/-- **Cauchy's estimate of the second derivative in the norm of the supremum**
(`norm_fderiv_apply_le_of_forall_inner`): the values of `D²f(x)[v, w]` are at most
`(4M / ρ²) ‖v‖ ‖w‖`. -/
theorem norm_fderiv_fderiv_apply_le_of_forall_inner {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → PiLp 2 fun _ : ι ↦ E} {x : X} {ρ M : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hρ : 0 < ρ)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∀ (i : ι) (u : E), ‖u‖ ≤ 1 → HasBoundedHolomorphicExtension
      (fun t : ℝ ↦ ((inner ℝ u ((f (x + t • v)).ofLp i) : ℝ) : ℂ)) 0 ρ M) (v w : X) (i : ι) :
    ‖(fderiv ℝ (fderiv ℝ f) x v w).ofLp i‖ ≤ 4 * M / ρ ^ 2 * ‖v‖ * ‖w‖ := by
  have : Nonempty ι := ⟨i⟩
  let e : (PiLp 2 fun _ : ι ↦ E) ≃L[ℝ] (ι → E) := PiLp.continuousLinearEquiv 2 ℝ _
  have hf' : fderiv ℝ (fderiv ℝ (e ∘ f)) x v w = (fderiv ℝ (fderiv ℝ f) x v w).ofLp := by
    have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    rw [show fderiv ℝ (e ∘ f) = ContinuousLinearMap.compL ℝ X _ _ (e : _ →L[ℝ] ι → E) ∘ fderiv ℝ f
        from funext fun y ↦ e.comp_fderiv,
      ((ContinuousLinearMap.compL ℝ X _ _ (e : _ →L[ℝ] ι → E)).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv]
    rfl
  rw [← hf']
  exact (norm_le_pi_norm _ i).trans <| (fderiv ℝ (fderiv ℝ (e ∘ f)) x).le_of_opNorm₂_le_of_le
    (norm_fderiv_fderiv_le_of_hasBoundedHolomorphicExtension isNormingFamily_inner_eval
      (e.contDiff.contDiffAt.comp x hf) hρ fun v hv p ↦
        h v hv p.1 p.2 (mem_closedBall_zero_iff.1 p.2.2)) le_rfl le_rfl
