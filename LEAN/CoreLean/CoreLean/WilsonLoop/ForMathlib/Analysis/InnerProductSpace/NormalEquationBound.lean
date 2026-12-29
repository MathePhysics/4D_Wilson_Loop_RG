module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner

/-!
# Bounds of the solutions of a normal equation

For a linear map `T` of finite-dimensional inner product spaces and a solution `u` of
`T^*T u = w` with `‖u‖ ≤ c ‖T u‖`, the energy identity `‖T u‖² = ⟪u, w⟫` gives `‖T u‖ ≤ c ‖w‖` and
`‖u‖ ≤ c² ‖w‖`.  If `w = T^* a`, then `T u` is the orthogonal projection of `a` onto the range of
`T`, so `‖a - T u‖ ≤ ‖a‖`.

## Main statements

* `LinearMap.norm_apply_le_of_adjoint_apply_eq`, `LinearMap.norm_sub_apply_le_of_adjoint_apply_eq`,
  `LinearMap.norm_adjoint_apply_le`.
* `RealForm.norm_toWithInner_apply_le_of_adjoint_apply_eq`,
  `RealForm.norm_toWithInner_sub_apply_le_of_adjoint_apply_eq`,
  `RealForm.norm_toWithInner_adjoint_apply_le`: the same on the complexifications of real inner
  product spaces.
-/

@[expose] public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {T : E →ₗ[𝕜] F}

/-- **The energy bound of a solution of the normal equation** `T^*T u = w`: if `‖u‖ ≤ c ‖T u‖`,
then `‖T u‖ ≤ c ‖w‖`. -/
theorem norm_apply_le_of_adjoint_apply_eq {u w : E} (h : T.adjoint (T u) = w) {c : ℝ}
    (hu : ‖u‖ ≤ c * ‖T u‖) : ‖T u‖ ≤ c * ‖w‖ := by
  rcases (norm_nonneg (T u)).eq_or_lt with h₀ | h₀
  · have hu₀ : u = 0 := norm_le_zero_iff.1 (by simpa [← h₀] using hu)
    rw [← h, hu₀]
    simp
  · have hE : ‖T u‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
      rw [← h, @norm_sq_eq_re_inner 𝕜, ← adjoint_inner_right]
      exact re_inner_le_norm _ _
    refine le_of_mul_le_mul_left (?_ : ‖T u‖ * ‖T u‖ ≤ ‖T u‖ * (c * ‖w‖)) h₀
    calc ‖T u‖ * ‖T u‖ = ‖T u‖ ^ 2 := (sq _).symm
      _ ≤ c * ‖T u‖ * ‖w‖ := hE.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      _ = _ := by ring

/-- **The remainder of a projection**: if `T^*T u = T^* a`, then `‖a - T u‖ ≤ ‖a‖`. -/
theorem norm_sub_apply_le_of_adjoint_apply_eq {u : E} {a : F}
    (h : T.adjoint (T u) = T.adjoint a) : ‖a - T u‖ ≤ ‖a‖ := by
  have h₀ : inner 𝕜 (T u) (a - T u) = 0 := by
    rw [← adjoint_inner_right, map_sub, h, sub_self, inner_zero_right]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₀
  rw [add_sub_cancel] at hp
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2
    (hp ▸ le_add_of_nonneg_left (mul_self_nonneg _))

/-- **A bound of a linear map bounds its adjoint.** -/
theorem norm_adjoint_apply_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ v, ‖T v‖ ≤ δ * ‖v‖) (w : F) :
    ‖T.adjoint w‖ ≤ δ * ‖w‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have h := (toContinuousLinearMap T).opNorm_le_bound hδ₀ hδ
  rw [← ContinuousLinearMap.adjoint.norm_map] at h
  exact (ContinuousLinearMap.adjoint (toContinuousLinearMap T)).le_of_opNorm_le h w

end LinearMap

namespace RealForm

variable {E V F W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [AddCommGroup W] [Module ℂ W] (e : RealForm E V) (f : RealForm F W)
  {T : V →ₗ[ℂ] W}

/-- `LinearMap.norm_apply_le_of_adjoint_apply_eq` on complexifications. -/
theorem norm_toWithInner_apply_le_of_adjoint_apply_eq {u w : V} (h : e.adjoint f T (T u) = w)
    {c : ℝ} (hu : ‖e.toWithInner u‖ ≤ c * ‖f.toWithInner (T u)‖) :
    ‖f.toWithInner (T u)‖ ≤ c * ‖e.toWithInner w‖ :=
  LinearMap.norm_apply_le_of_adjoint_apply_eq (T := e.toWithInner.arrowCongr f.toWithInner T)
    (u := e.toWithInner u) (w := e.toWithInner w)
    (by rw [linearMap_adjoint_arrowCongr, ← h]; rfl) hu

/-- `LinearMap.norm_sub_apply_le_of_adjoint_apply_eq` on complexifications. -/
theorem norm_toWithInner_sub_apply_le_of_adjoint_apply_eq {u : V} {a : W}
    (h : e.adjoint f T (T u) = e.adjoint f T a) :
    ‖f.toWithInner (a - T u)‖ ≤ ‖f.toWithInner a‖ :=
  LinearMap.norm_sub_apply_le_of_adjoint_apply_eq (T := e.toWithInner.arrowCongr f.toWithInner T)
    (u := e.toWithInner u) (a := f.toWithInner a)
    (by rw [linearMap_adjoint_arrowCongr]; exact congrArg e.toWithInner h)

/-- `LinearMap.norm_adjoint_apply_le` on complexifications. -/
theorem norm_toWithInner_adjoint_apply_le {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ v, ‖f.toWithInner (T v)‖ ≤ δ * ‖e.toWithInner v‖) (w : W) :
    ‖e.toWithInner (e.adjoint f T w)‖ ≤ δ * ‖f.toWithInner w‖ := by
  have h := LinearMap.norm_adjoint_apply_le (T := e.toWithInner.arrowCongr f.toWithInner T) hδ₀
    (fun v ↦ hδ (e.toWithInner.symm v)) (f.toWithInner w)
  rw [linearMap_adjoint_arrowCongr] at h
  exact h

end RealForm
