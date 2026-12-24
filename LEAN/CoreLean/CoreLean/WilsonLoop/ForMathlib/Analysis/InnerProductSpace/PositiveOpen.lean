module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.OpenConditions

@[expose] public section

/-!
# Positivity of a form on a subspace is an open condition

On a real inner product space `E`, the operators `T` whose form `⟪x, T x⟫` is positive on the
nonzero vectors of a finite-dimensional subspace `S` form an open set
(`ContinuousLinearMap.isOpen_setOf_forall_inner_apply_pos`): the form is positive on the unit
sphere of `S`, which is compact.

The application is to an operator `H` which is positive *transversally* to the range of a map
`D : F → E`, as the Hessian is transversally to the gauge directions.  For `x`
orthogonal to the range of `D`, `D^* x = 0`, so that `⟪x, H x⟫ = ⟪x, (H + D D^*) x⟫`
(`LinearMap.inner_add_comp_adjoint_apply`); and if `H₀` is positive, `H₀ + D₀ D₀^*` is positive
definite on the orthogonal complement of `ker H₀ ⊓ ker D₀^*`
(`LinearMap.IsPositive.inner_add_comp_adjoint_apply_pos`).  So positivity of `H` on `(ran D)ᗮ`,
away from the common kernel of `H₀` and `D₀^*`, persists for `(H, D)` near `(H₀, D₀)`
(`LinearMap.eventually_inner_apply_pos_of_tendsto`, for families converging pointwise, as the
open conditions of `OpenConditions.lean`).

## Main statements

* `ContinuousLinearMap.isOpen_setOf_forall_inner_apply_pos`: the operators whose form is
  positive on a finite-dimensional subspace form an open set.
* `LinearMap.inner_add_comp_adjoint_apply`: `⟪x, (H + D D^*) x⟫ = ⟪x, H x⟫ + ‖D^* x‖²`.
* `LinearMap.IsPositive.inner_add_comp_adjoint_apply_pos`: `H₀ + D₀ D₀^*` is positive definite
  on `(ker H₀ ⊓ ker D₀^*)ᗮ` for a positive `H₀`.
* `LinearMap.eventually_inner_apply_pos_of_tendsto`: **positivity transversally to the range is
  an open condition**.
-/

open Filter Topology LinearMap
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The operators whose form is positive on a finite-dimensional subspace form an open set**:
if `⟪x, T₀ x⟫ > 0` for the nonzero `x ∈ S`, the same holds for `T` near `T₀`, since the form is
continuous in `(T, x)` and positive on the unit sphere of `S`, which is compact. -/
theorem ContinuousLinearMap.isOpen_setOf_forall_inner_apply_pos (S : Submodule ℝ E)
    [FiniteDimensional ℝ S] : IsOpen {T : E →L[ℝ] E | ∀ x ∈ S, x ≠ 0 → 0 < ⟪x, T x⟫} := by
  rw [isOpen_iff_mem_nhds]
  intro T₀ hT₀
  have hcont : Continuous fun p : (E →L[ℝ] E) × S ↦ ⟪(p.2 : E), p.1 p.2⟫ :=
    (continuous_subtype_val.comp continuous_snd).inner
      (continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd))
  have hev : ∀ᶠ T in 𝓝 T₀, ∀ y ∈ Metric.sphere (0 : S) 1, 0 < ⟪(y : E), T y⟫ :=
    (isCompact_sphere (0 : S) 1).eventually_forall_of_forall_eventually fun y hy ↦
      hcont.continuousAt.eventually (lt_mem_nhds (show 0 < ⟪(y : E), T₀ y⟫ from
        hT₀ y y.2 (by simpa using ne_zero_of_mem_unit_sphere ⟨y, hy⟩)))
  filter_upwards [hev] with T hT x hx hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h := hT (‖x‖⁻¹ • ⟨x, hx⟩) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn.ne')
  rw [Submodule.coe_smul, map_smul, inner_smul_left, inner_smul_right] at h
  simp only [conj_trivial] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_pos.2 hn).le) (inv_pos.2 hn).le

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace LinearMap

/-- **The form of `H + D D^*`**: `⟪x, (H + D D^*) x⟫ = ⟪x, H x⟫ + ‖D^* x‖²`. -/
theorem inner_add_comp_adjoint_apply (H : E →ₗ[ℝ] E) (D : F →ₗ[ℝ] E) (x : E) :
    ⟪x, (H + D ∘ₗ D.adjoint) x⟫ = ⟪x, H x⟫ + ‖D.adjoint x‖ ^ 2 := by
  rw [LinearMap.add_apply, inner_add_right, comp_apply, ← adjoint_inner_left D,
    real_inner_self_eq_norm_sq]

/-- **`H₀ + D₀ D₀^*` is positive definite transversally to the common kernel** of a positive
`H₀` and of `D₀^*`: for `x ≠ 0` orthogonal to `ker H₀ ⊓ ker D₀^*`, `⟪x, (H₀ + D₀ D₀^*) x⟫ > 0`.
Both terms of `⟪x, H₀ x⟫ + ‖D₀^* x‖²` are nonnegative, and if both vanish then `H₀ x = 0`
(`IsPositive.apply_eq_zero_of_inner_self_eq_zero`) and `D₀^* x = 0`. -/
theorem IsPositive.inner_add_comp_adjoint_apply_pos {H₀ : E →ₗ[ℝ] E} (hH₀ : H₀.IsPositive)
    (D₀ : F →ₗ[ℝ] E) {x : E} (hx : x ∈ (ker H₀ ⊓ ker D₀.adjoint)ᗮ) (hx0 : x ≠ 0) :
    0 < ⟪x, (H₀ + D₀ ∘ₗ D₀.adjoint) x⟫ := by
  rw [inner_add_comp_adjoint_apply]
  have h1 := hH₀.inner_nonneg_right x
  refine lt_of_le_of_ne (by positivity) fun h ↦ hx0 ?_
  have hH : ⟪x, H₀ x⟫ = 0 := by nlinarith [sq_nonneg ‖D₀.adjoint x‖]
  have hD : D₀.adjoint x = 0 := by
    rw [hH, zero_add, eq_comm, sq_eq_zero_iff, norm_eq_zero] at h
    exact h
  have hk : x ∈ ker H₀ ⊓ ker D₀.adjoint :=
    ⟨mem_ker.2 (hH₀.apply_eq_zero_of_inner_self_eq_zero hH), mem_ker.2 hD⟩
  exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) x hk hx

/-- **Positivity transversally to the range is an open condition**: let `H i → H₀` and
`D i → D₀` pointwise, with `H₀` positive.  Then for `i` near the limit, `⟪x, H i x⟫ > 0` for
every `x ≠ 0` orthogonal to the range of `D i` and to the common kernel of `H₀` and `D₀^*`.  The
operators `H i + D i D i^*` tend to `H₀ + D₀ D₀^*` (in the operator norm, the spaces being
finite-dimensional), which is positive definite on `(ker H₀ ⊓ ker D₀^*)ᗮ`, and their form is that
of `H i` on `(ran D i)ᗮ`. -/
theorem eventually_inner_apply_pos_of_tendsto {ι : Type*} {l : Filter ι} {H : ι → E →ₗ[ℝ] E}
    {H₀ : E →ₗ[ℝ] E} {D : ι → F →ₗ[ℝ] E} {D₀ : F →ₗ[ℝ] E}
    (hH : ∀ e, Tendsto (fun i ↦ H i e) l (𝓝 (H₀ e)))
    (hD : ∀ f, Tendsto (fun i ↦ D i f) l (𝓝 (D₀ f))) (hH₀ : H₀.IsPositive) :
    ∀ᶠ i in l, ∀ x ∈ (ker H₀ ⊓ ker D₀.adjoint)ᗮ, x ∈ (range (D i))ᗮ → x ≠ 0 →
      0 < ⟪x, H i x⟫ := by
  -- the operators `H i + D i D i^*` as continuous linear maps, and their limit
  have hcomp : ∀ (T : E →ₗ[ℝ] E) (S : F →ₗ[ℝ] E), toContinuousLinearMap (T + S ∘ₗ S.adjoint) =
      toContinuousLinearMap T + (toContinuousLinearMap S).comp
        (ContinuousLinearMap.adjoint (toContinuousLinearMap S)) := fun T S ↦
    ContinuousLinearMap.coe_injective <| by
      rw [map_add, ← adjoint_toContinuousLinearMap]
      rfl
  have hM : Tendsto (fun i ↦ toContinuousLinearMap (H i + D i ∘ₗ (D i).adjoint)) l
      (𝓝 (toContinuousLinearMap (H₀ + D₀ ∘ₗ D₀.adjoint))) := by
    simp only [hcomp]
    replace hH := tendsto_toContinuousLinearMap hH
    replace hD := tendsto_toContinuousLinearMap hD
    have hA : Tendsto (fun i ↦ ContinuousLinearMap.adjoint (toContinuousLinearMap (D i))) l
        (𝓝 (ContinuousLinearMap.adjoint (toContinuousLinearMap D₀))) :=
      (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hD
    exact hH.add (((ContinuousLinearMap.compL ℝ E F E).continuous₂.tendsto (_, _)).comp
      (hD.prodMk_nhds hA))
  filter_upwards [hM.eventually ((ContinuousLinearMap.isOpen_setOf_forall_inner_apply_pos
    (ker H₀ ⊓ ker D₀.adjoint)ᗮ).mem_nhds
      fun x hx hx0 ↦ hH₀.inner_add_comp_adjoint_apply_pos D₀ hx hx0)] with i hi x hx hxD hx0
  have hDx : (D i).adjoint x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), adjoint_inner_left]
    exact (Submodule.mem_orthogonal' _ _).1 hxD _ (mem_range_self _ _)
  have h := hi x hx hx0
  rwa [coe_toContinuousLinearMap', inner_add_comp_adjoint_apply, hDx, norm_zero,
    sq, mul_zero, add_zero] at h

end LinearMap
