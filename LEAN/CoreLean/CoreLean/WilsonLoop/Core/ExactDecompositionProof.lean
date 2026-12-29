module

public import CoreLean.WilsonLoop.Core.ExactDecomposition
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurDeterminant
public import Mathlib.Algebra.Order.Star.Real

/-!
# The proof of the exact decomposition

Supplement `S-prop:exact-decomposition` (`BALABAN_SUPPLEMENT.tex` §2.1): in the setting
`S-eq:linear-setting` (`CoreLean.WilsonLoop.IsLinearGaugeSetting`), the logarithm of the one-loop
factor of an average is `log Z_k[h] = F_k - F_0`, the difference of the functionals of the levels
`k` and `0` (`Core/ExactDecomposition.lean`); and its consequences over the steps,
`S-cor:one-step`.

## Main definitions

* `CoreLean.WilsonLoop.gaugeFixedForm D h Q P D̄`: the gauge-fixed form
  `T = h + Qᵀ D̄ D̄ᵀ Q + D_0 D_0ᵀ` of our proof of `S-prop:exact-decomposition`.

## Main statements

* `CoreLean.WilsonLoop.IsLinearGaugeSetting.exists_orthogonalGauge`: **the orthogonal gauge for
  the residual gauge directions**, every field has a point of its gauge orbit with prescribed
  restriction to the coarse sites which is orthogonal to `D(Y_0)`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.det_gaugeFixedForm_eq_fibre`,
  `IsLinearGaugeSetting.det_gaugeFixedForm_eq_orbit`,
  `IsLinearGaugeSetting.det_compress_range_gaugeFixedForm`: `det T` computed over the fibres of
  `Q` and along the gauge orbits.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_eq_log_det`: `log Z_k[h]` through
  the determinants of `D_0ᵀ D_0`, `Q Qᵀ` and of `h` on `ker Q ⊓ D(Y_0)ᗮ`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor`: **the exact decomposition**
  (`S-prop:exact-decomposition`), `log Z_k[h] = F_k - F_0`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_step`, `sum_log_oneLoopFactor`:
  **one step** (`S-cor:one-step`), `log Z^{(k)}[h] = F_{k+1} - F_k` and
  `Σ_{j<k} log Z^{(j)}[h] = log Z_k[h]`.

## Implementation notes

The proof differs from the source's.  The source completes `h` to `Δ_F = h + D Dᵀ` and compares
the constrained determinants through the inverses `S = Q Δ_F⁻¹ Qᵀ` and `R = P (Dᵀ D)⁻¹ Pᵀ` and a
rank-perturbation identity.  We complete `h` instead to the gauge-fixed form
`T = h + Qᵀ D̄ D̄ᵀ Q + D_0 D_0ᵀ` (`gaugeFixedForm`), which is adapted to both fibrations at once,
and compute `det T` twice with the Schur determinant formula along a surjection
(`LinearMap.IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast`, Gaussian integration in
stages): over the fibres of `Q`, where the compression of `T` to `ker Q` is `h_F` and the minimum
over a fibre is `𝒟_k = Δ_k + D̄_k D̄_kᵀ`; and along the orbits of `D`, where the minimum over an
orbit is `h` and the gauge block is `(D_0ᵀ D_0)²(D̄ᵀ D̄)²/(Dᵀ D)`.  The minima are attained in the
orthogonal gauge for the residual gauge directions (`IsLinearGaugeSetting.exists_orthogonalGauge`),
the splitting `ker Q = W ⊕ D(Y_0)` of the source's proof.  No inverse appears.

## References

* Supplement `S-sec:exact-decomposition`: `S-eq:linear-setting` and the paragraph after it (`Y_0`,
  `D_0`, `W`), `S-prop:exact-decomposition` and its proof, `S-cor:one-step`.
-/

@[expose] public section

open Function LinearMap Module Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]

/-! ### The gauge-fixed form -/

/-- **The gauge-fixed form of the exact decomposition**:
`T = h + Qᵀ D̄ D̄ᵀ Q + D_0 D_0ᵀ`, with `D_0 = D|_{ker P}` the residual gauge action
(`residualGauge`), whose form is
`⟪A, h A⟫ + ‖D̄ᵀ Q A‖² + ‖D_0ᵀ A‖²` (`inner_gaugeFixedForm_self`).  The coarse gauge directions are
fixed in a Feynman gauge (`‖D̄ᵀ Q A‖²`) and the residual ones in the fibres of `Q` by
`‖D_0ᵀ A‖²`.  Integrating its Gaussian first over the fibres of `Q` and then over the gauge
orbits computes `det T` in two ways, which is our proof of the exact decomposition
(`IsLinearGaugeSetting.log_oneLoopFactor`); the source's proof uses `Δ_F = h + D Dᵀ` instead. -/
def gaugeFixedForm (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar)
    (Dbar : Ybar →ₗ[ℝ] Z) : X →ₗ[ℝ] X :=
  h + (Dbar.adjoint ∘ₗ Q).adjoint ∘ₗ (Dbar.adjoint ∘ₗ Q) +
    residualGauge D P ∘ₗ (residualGauge D P).adjoint

/-- The bilinear form of the gauge-fixed form:
`⟪A', T A⟫ = ⟪A', h A⟫ + ⟪D̄ᵀ Q A', D̄ᵀ Q A⟫ + ⟪D_0ᵀ A', D_0ᵀ A⟫`. -/
theorem inner_gaugeFixedForm (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar)
    (Dbar : Ybar →ₗ[ℝ] Z) (A' A : X) :
    ⟪A', gaugeFixedForm D h Q P Dbar A⟫ = ⟪A', h A⟫ + ⟪Dbar.adjoint (Q A'), Dbar.adjoint (Q A)⟫ +
      ⟪(residualGauge D P).adjoint A', (residualGauge D P).adjoint A⟫ := by
  have h₁ : ⟪A', ((Dbar.adjoint ∘ₗ Q).adjoint ∘ₗ (Dbar.adjoint ∘ₗ Q)) A⟫ =
      ⟪Dbar.adjoint (Q A'), Dbar.adjoint (Q A)⟫ := by
    rw [LinearMap.comp_apply, adjoint_inner_right]
    simp only [LinearMap.comp_apply]
  have h₂ : ⟪A', (residualGauge D P ∘ₗ (residualGauge D P).adjoint) A⟫ =
      ⟪(residualGauge D P).adjoint A', (residualGauge D P).adjoint A⟫ := by
    rw [LinearMap.comp_apply, ← adjoint_inner_left]
  rw [gaugeFixedForm, LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right,
    h₁, h₂]

/-- The quadratic form of the gauge-fixed form: `⟪A, T A⟫ = ⟪A, h A⟫ + ‖D̄ᵀ Q A‖² + ‖D_0ᵀ A‖²`. -/
theorem inner_gaugeFixedForm_self (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z)
    (P : Y →ₗ[ℝ] Ybar) (Dbar : Ybar →ₗ[ℝ] Z) (A : X) :
    ⟪A, gaugeFixedForm D h Q P Dbar A⟫ =
      ⟪A, h A⟫ + ‖Dbar.adjoint (Q A)‖ ^ 2 + ‖(residualGauge D P).adjoint A‖ ^ 2 := by
  rw [inner_gaugeFixedForm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The gauge-fixed form of a nonnegative `h` is nonnegative. -/
theorem isPositive_gaugeFixedForm {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} (hh : h.IsPositive)
    (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar) (Dbar : Ybar →ₗ[ℝ] Z) :
    (gaugeFixedForm D h Q P Dbar).IsPositive :=
  (hh.add (isPositive_adjoint_comp_self _)).add (isPositive_self_comp_adjoint _)

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z}

/-! ### The two computations of the determinant of the gauge-fixed form -/

omit [FiniteDimensional ℝ Z] in
/-- **The orthogonal gauge for the residual gauge directions** (Supplement `S-eq:linear-setting`,
the paragraph after it, which defines `Y_0 = ker P`, `D_0 = D|_{Y_0}` and `W = ker Q ⊖ D(Y_0)`,
and the splitting `ker Q = W ⊕ D(Y_0)` in the proof of `S-prop:exact-decomposition`): every field
`A` can be moved along its gauge orbit by a `D ω` with prescribed restriction `P ω = ȳ` to the
coarse sites, such that `A + D ω` is orthogonal to the residual gauge directions `D(Y_0)`,
`D_0ᵀ (A + D ω) = 0`.  The residual part of `ω` solves the normal equations of `D_0`
(`LinearMap.exists_adjoint_apply_add_apply_eq_zero`).  For `A ∈ ker Q` and `ȳ = 0`, `A + D ω` is
the component in `W` of `A`. -/
theorem exists_orthogonalGauge (hS : IsLinearGaugeSetting D h Q P Dbar) (A : X) (y : Ybar) :
    ∃ ω, P ω = y ∧ (residualGauge D P).adjoint (A + D ω) = 0 := by
  obtain ⟨ω₀, hω₀⟩ :=
    (residualGauge D P).exists_adjoint_apply_add_apply_eq_zero (A + D (P.adjoint y))
  refine ⟨P.adjoint y + ω₀, ?_, ?_⟩
  · rw [map_add, show P (P.adjoint y) = y from LinearMap.congr_fun hS.P_comp_adjoint y,
      mem_ker.1 ω₀.2, add_zero]
  · rw [map_add D, ← add_assoc]
    exact hω₀

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- The gauge directions do not change the form `⟪A, h A⟫`, since `h D = 0`
(`LinearMap.IsSymmetric.inner_add_apply_add_of_apply_eq_zero`). -/
theorem inner_add_apply (hS : IsLinearGaugeSetting D h Q P Dbar) (A : X) (ω : Y) :
    ⟪A + D ω, h (A + D ω)⟫ = ⟪A, h A⟫ :=
  hS.isPositive_h.isSymmetric.inner_add_apply_add_of_apply_eq_zero
    (LinearMap.congr_fun hS.h_comp_D ω) A

/-- **The first stage of the Gaussian integral, over the fibres of `Q`**: the minimum of the
gauge-fixed form on the fibre `Q A = z` is `⟪z, (Δ_k + D̄ D̄ᵀ) z⟫`, the form `𝒟_k` of the level on
the whole space (`S-lem:full-space-form`).  A minimiser of `⟪z, Δ_k z⟫` moved along its gauge
orbit into the fibre and into the orthogonal gauge for the residual gauge directions
(`exists_orthogonalGauge`) attains it. -/
theorem isLeast_inner_gaugeFixedForm_fibre (hS : IsLinearGaugeSetting D h Q P Dbar) (z : Z) :
    IsLeast ((fun A ↦ ⟪A, gaugeFixedForm D h Q P Dbar A⟫) '' {A | Q A = z})
      ⟪z, (levelForm h Q Dbar + Dbar ∘ₗ Dbar.adjoint) z⟫ := by
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hS.isPositive_h hS.surjective_Q
  have hval : ⟪z, (levelForm h Q Dbar + Dbar ∘ₗ Dbar.adjoint) z⟫ =
      ⟪z, levelForm h Q Dbar z⟫ + ‖Dbar.adjoint z‖ ^ 2 := by
    rw [LinearMap.add_apply, inner_add_right, LinearMap.comp_apply,
      (adjoint_inner_left Dbar (Dbar.adjoint z) z).symm, real_inner_self_eq_norm_sq]
  rw [hval]
  refine ⟨?_, ?_⟩
  · obtain ⟨A₀, ⟨y, hy⟩, hA₀⟩ := (hΔ.isLeast z).1
    obtain ⟨ω, hω, hω₀⟩ := hS.exists_orthogonalGauge A₀ (-y)
    have hQ : Q (A₀ + D ω) = z := by
      rw [map_add, ← LinearMap.comp_apply Q D, hS.Q_comp_D, LinearMap.comp_apply, hω, map_neg,
        hy]
      abel
    refine ⟨A₀ + D ω, hQ, ?_⟩
    simp only at hA₀ ⊢
    rw [inner_gaugeFixedForm_self, hω₀, hQ, hS.inner_add_apply, hA₀, norm_zero]
    ring
  · rintro _ ⟨A, hA, rfl⟩
    have hle := (hΔ.isLeast z).2 ⟨A, ⟨0, by simp [show Q A = z from hA]⟩, rfl⟩
    simp only at hle ⊢
    rw [inner_gaugeFixedForm_self, show Q A = z from hA]
    nlinarith [sq_nonneg ‖(residualGauge D P).adjoint A‖]

/-- **The compression of the gauge-fixed form to the kernel of the average**:
`det (T|_{ker Q}) = det(D_0ᵀ D_0) det(h|_W)`, `W = ker Q ⊖ D(Y_0)`, because the coarse term of `T`
vanishes on `ker Q`, and `h + D_0 D_0ᵀ` is `D_0 D_0ᵀ` on `D(Y_0) ⊆ ker Q` and `h` on its
complement `W` (`LinearMap.IsSymmetric.det_compress_add_comp_adjoint`); this is `h_F` and
`det h_F = det(h|_W) det(D_0ᵀ D_0)` of the source's proof. -/
theorem det_compress_ker_gaugeFixedForm (hS : IsLinearGaugeSetting D h Q P Dbar) :
    LinearMap.det ((gaugeFixedForm D h Q P Dbar).compress (ker Q)) =
      LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P)) *
        LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ)) := by
  set D₀ := residualGauge D P
  have hT : (gaugeFixedForm D h Q P Dbar).compress (ker Q) =
      (h + D₀ ∘ₗ D₀.adjoint).compress (ker Q) := by
    refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    rw [inner_compress, inner_compress, inner_gaugeFixedForm, mem_ker.1 x.2, mem_ker.1 y.2,
      map_zero, inner_zero_left, add_zero, LinearMap.add_apply, inner_add_right,
      LinearMap.comp_apply, (adjoint_inner_left D₀ _ (y : X)).symm]
  have hD₀K (ω : ker P) : D₀ ω ∈ ker Q := by
    have := LinearMap.congr_fun hS.Q_comp_D ω
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_ker.1 ω.2, map_zero] at this
    exact this
  have hD₀ : h ∘ₗ D₀ = 0 := LinearMap.ext fun ω ↦ LinearMap.congr_fun hS.h_comp_D (ω : Y)
  rw [hT, hS.isPositive_h.isSymmetric.det_compress_add_comp_adjoint
    hS.injective_residualGauge hD₀ (by rintro _ ⟨ω, rfl⟩; exact hD₀K ω),
    adjoint_comp_self_residualGauge, range_residualGauge]

/-- **The gauge-fixed form integrated over the fibres of `Q`**:
`det T = det(Q Qᵀ) det(D_0ᵀ D_0) det(h|_W) det 𝒟_k` (`LinearMap.IsPositive.
det_eq_det_compress_ker_mul_det_of_isLeast` with `isLeast_inner_gaugeFixedForm_fibre` and
`det_compress_ker_gaugeFixedForm`). -/
theorem det_gaugeFixedForm_eq_fibre (hS : IsLinearGaugeSetting D h Q P Dbar) :
    LinearMap.det (gaugeFixedForm D h Q P Dbar) = LinearMap.det (Q ∘ₗ Q.adjoint) *
      (LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P)) *
        LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ))) *
      LinearMap.det (levelForm h Q Dbar + Dbar ∘ₗ Dbar.adjoint) := by
  rw [← hS.det_compress_ker_gaugeFixedForm]
  exact (isPositive_gaugeFixedForm hS.isPositive_h Q P Dbar
    ).det_eq_det_compress_ker_mul_det_of_isLeast hS.surjective_Q
      ((isPositive_levelForm hS.isPositive_h hS.surjective_Q).isSymmetric.add
        (isSymmetric_self_comp_adjoint Dbar)) hS.isLeast_inner_gaugeFixedForm_fibre

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- **The form `h` is positive definite on `W = ker Q ⊖ D(Y_0)`**: a field of `ker Q` on which the
form vanishes is a gauge direction `D ω` with `D̄ P ω = Q D ω = 0`, hence a residual one. -/
theorem inner_pos_of_mem_ker_inf_orthogonal (hS : IsLinearGaugeSetting D h Q P Dbar) {x : X}
    (hx : x ∈ ker Q ⊓ ((ker P).map D)ᗮ) (hx0 : x ≠ 0) : 0 < ⟪x, h x⟫ := by
  refine (hS.isPositive_h.inner_nonneg_right x).lt_of_ne fun h0 ↦ hx0 ?_
  obtain ⟨ω, rfl⟩ := hS.mem_range_D_of_inner_eq_zero h0.symm
  have hPω : P ω = 0 := hS.injective_Dbar (by
    rw [map_zero, ← LinearMap.comp_apply Dbar P, ← hS.Q_comp_D, LinearMap.comp_apply]
    exact hx.1)
  exact inner_self_eq_zero.1 (hx.2 _ ⟨ω, hPω, rfl⟩)

/-- **The second stage of the Gaussian integral, along the gauge orbits**: the minimum of the
gauge-fixed form on the coset `v + ran D` of `v ⊥ ran D` is `⟪v, h v⟫`, attained at the point of
the orbit in the Feynman gauge for `D̄ᵀ Q` and the orthogonal gauge for the residual gauge
directions (`exists_orthogonalGauge`). -/
theorem isLeast_inner_gaugeFixedForm_orbit (hS : IsLinearGaugeSetting D h Q P Dbar)
    (v : (range D)ᗮ) :
    IsLeast ((fun A ↦ ⟪A, gaugeFixedForm D h Q P Dbar A⟫) '' {A | A - (v : X) ∈ range D})
      ⟪v, h.compress (range D)ᗮ v⟫ := by
  rw [inner_compress]
  refine ⟨?_, ?_⟩
  · obtain ⟨yb, hyb⟩ := Dbar.exists_adjoint_apply_add_apply_eq_zero (Q v)
    obtain ⟨ω, hω, hω₀⟩ := hS.exists_orthogonalGauge (v : X) yb
    refine ⟨v + D ω, by simp, ?_⟩
    have hQ : Dbar.adjoint (Q (v + D ω)) = 0 := by
      rw [map_add, ← LinearMap.comp_apply Q D, hS.Q_comp_D, LinearMap.comp_apply, hω]
      exact hyb
    simp only
    rw [inner_gaugeFixedForm_self, hω₀, hQ, hS.inner_add_apply]
    simp
  · rintro _ ⟨A, ⟨ω, hω⟩, rfl⟩
    have hA' : A = v + D ω := by rw [hω]; abel
    simp only
    rw [inner_gaugeFixedForm_self, hA', hS.inner_add_apply]
    nlinarith [sq_nonneg ‖Dbar.adjoint (Q (v + D ω))‖,
      sq_nonneg ‖(residualGauge D P).adjoint (v + D ω)‖]

/-- **The gauge-fixed form integrated along the gauge orbits**:
`det T = det (T|_{ran D}) det_⊥ h` (the Schur determinant formula for `X = ran D ⊕ (ran D)^⊥`,
`LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast`, with
`isLeast_inner_gaugeFixedForm_orbit`). -/
theorem det_gaugeFixedForm_eq_orbit (hS : IsLinearGaugeSetting D h Q P Dbar) :
    LinearMap.det (gaugeFixedForm D h Q P Dbar) =
      LinearMap.det ((gaugeFixedForm D h Q P Dbar).compress (range D)) *
        LinearMap.det (h.compress (range D)ᗮ) :=
  (isPositive_gaugeFixedForm hS.isPositive_h Q P Dbar).det_eq_det_compress_mul_det_of_isLeast
    (range D) (hS.isPositive_h.compress _).isSymmetric hS.isLeast_inner_gaugeFixedForm_orbit

/-- **The gauge-fixed form on the gauge directions**:
`det(Dᵀ D) det(T|_{ran D}) = det(D_0ᵀ D_0)² det(D̄ᵀ D̄)²`.  Read on `Y` through `D`, the form is
`H = Dᵀ T D`, `⟪ω, H ω⟫ = ‖D̄ᵀ D̄ P ω‖² + ‖D_0ᵀ D ω‖²`; integrated over the fibres of `P`
(`LinearMap.IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast`, with `P Pᵀ = 1`), its
compression to `ker P` is `(D_0ᵀ D_0)²` and its minimum over the fibre of `ȳ` is `‖D̄ᵀ D̄ ȳ‖²`,
attained in the orthogonal gauge for the residual gauge directions.  This replaces the ghost
determinant `S-eq:ghost-schur` of the source. -/
theorem det_compress_range_gaugeFixedForm (hS : IsLinearGaugeSetting D h Q P Dbar) :
    LinearMap.det (D.adjoint ∘ₗ D) *
        LinearMap.det ((gaugeFixedForm D h Q P Dbar).compress (range D)) =
      LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P)) ^ 2 *
        LinearMap.det (Dbar.adjoint ∘ₗ Dbar) ^ 2 := by
  set T := gaugeFixedForm D h Q P Dbar
  set G₀ := (D.adjoint ∘ₗ D).compress (ker P)
  set G := Dbar.adjoint ∘ₗ Dbar
  set H := D.adjoint ∘ₗ T ∘ₗ D
  -- `H` is the compression of `T` to `ran D`, read on `Y` through `D`
  have hdetH : LinearMap.det H =
      LinearMap.det (D.adjoint ∘ₗ D) * LinearMap.det (T.compress (range D)) :=
    det_adjoint_comp_comp_of_injective T hS.injective_D
  -- the form of `H`
  have hH (y' y : Y) : ⟪y', H y⟫ = ⟪G (P y'), G (P y)⟫ +
      ⟪(residualGauge D P).adjoint (D y'), (residualGauge D P).adjoint (D y)⟫ := by
    have hQD (y : Y) : Dbar.adjoint (Q (D y)) = G (P y) := by
      rw [← LinearMap.comp_apply Q D, hS.Q_comp_D]
      rfl
    have hDy : h (D y) = 0 := LinearMap.congr_fun hS.h_comp_D y
    rw [show H y = D.adjoint (T (D y)) from rfl, adjoint_inner_right, inner_gaugeFixedForm, hDy,
      hQD, hQD, inner_zero_right, zero_add]
  have hGsymm : G.IsSymmetric := isSymmetric_adjoint_comp_self Dbar
  have hcomp : H.compress (ker P) = G₀ ∘ₗ G₀ := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun y' ↦ ?_
    have hD₀ (ω : ker P) : (residualGauge D P).adjoint (D ω) = G₀ ω := by
      change _ = (D.adjoint ∘ₗ D).compress (ker P) ω
      rw [← adjoint_comp_self_residualGauge]
      rfl
    rw [inner_compress, hH, mem_ker.1 y.2, mem_ker.1 y'.2, map_zero, inner_zero_left, zero_add,
      hD₀, hD₀, LinearMap.comp_apply, ((isSymmetric_adjoint_comp_self D).compress _) y']
  have hmin (yb : Ybar) :
      IsLeast ((fun y ↦ ⟪y, H y⟫) '' {y | P y = yb}) ⟪yb, (G ∘ₗ G) yb⟫ := by
    rw [LinearMap.comp_apply, ← hGsymm]
    refine ⟨?_, ?_⟩
    · obtain ⟨ω, hω, hω₀⟩ := hS.exists_orthogonalGauge 0 yb
      rw [zero_add] at hω₀
      refine ⟨ω, hω, ?_⟩
      simp only
      rw [hH, hω, hω₀, inner_zero_left, add_zero]
    · rintro _ ⟨y, hy, rfl⟩
      simp only
      rw [hH, show P y = yb from hy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖(residualGauge D P).adjoint (D y)‖]
  have hP := ((isPositive_gaugeFixedForm hS.isPositive_h Q P Dbar).adjoint_conj D
    ).det_eq_det_compress_ker_mul_det_of_isLeast hS.surjective_P
      (fun x y ↦ by change ⟪G (G x), y⟫ = ⟪x, G (G y)⟫; rw [hGsymm, hGsymm]) hmin
  rw [hS.P_comp_adjoint, det_id, one_mul, hcomp, det_comp, det_comp] at hP
  rw [← hdetH]
  exact hP.trans (by ring)

/-! ### The factors of the one-loop factor -/

omit [FiniteDimensional ℝ Z] in
/-- **`det(D_0ᵀ D_0) > 0`**: the residual gauge action is injective. -/
theorem det_compress_adjoint_comp_self_ker_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P)) := by
  rw [← adjoint_comp_self_residualGauge]
  exact det_adjoint_comp_self_pos hS.injective_residualGauge

omit [FiniteDimensional ℝ Z] in
/-- **`det(h|_W) > 0`**: the form `h` is positive definite on `W = ker Q ⊖ D(Y_0)`
(`inner_pos_of_mem_ker_inf_orthogonal`). -/
theorem det_compress_ker_inf_orthogonal_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ)) :=
  (hS.isPositive_h.compress _).det_pos (isUnit_of_forall_inner_self_pos fun x hx ↦ by
    rw [inner_compress]
    exact hS.inner_pos_of_mem_ker_inf_orthogonal x.2 fun h0 ↦ hx (Subtype.ext h0))

/-- **The logarithm of the one-loop factor** in the setting, where its three determinants are
positive: `log Z_k[h] = ½ (log det(D_0ᵀ D_0) - log det(Q Qᵀ) - log det(h|_W))`. -/
theorem log_oneLoopFactor_eq_log_det (hS : IsLinearGaugeSetting D h Q P Dbar) :
    Real.log (oneLoopFactor D h Q P) =
      (Real.log (LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P))) -
        Real.log (LinearMap.det (Q ∘ₗ Q.adjoint)) -
        Real.log (LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ)))) / 2 := by
  have hg := hS.det_compress_adjoint_comp_self_ker_pos
  have ha := det_self_comp_adjoint_pos hS.surjective_Q
  have hw := hS.det_compress_ker_inf_orthogonal_pos
  rw [oneLoopFactor, Real.log_div (Real.sqrt_pos.2 hg).ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt hg.le, Real.log_sqrt ha.le,
    Real.log_sqrt hw.le]
  ring

/-- **The exact decomposition** (Supplement `S-prop:exact-decomposition`): in the setting
`S-eq:linear-setting`, `log Z_k[h] = F_k - F_0`, with the one-loop factor `Z_k[h]`
(`oneLoopFactor`), the functional `F_k` of the level of the average `Q` and the functional `F_0` of
the level `0` (`Q_0 = 1`, `D̄_0 = D`).

The determinant of the gauge-fixed form `T` (`gaugeFixedForm`) is
`det(Q Qᵀ) det(D_0ᵀ D_0) det(h|_W) det 𝒟_k` (`det_gaugeFixedForm_eq_fibre`) and
`det(D_0ᵀ D_0)² det(D̄ᵀ D̄)² det_⊥ h / det(Dᵀ D)` (`det_gaugeFixedForm_eq_orbit`,
`det_compress_range_gaugeFixedForm`); with `F_k = ½ log det 𝒟_k - log det(D̄ᵀ D̄)`
(`levelFunctional_eq`) this is the claim.  The proof differs from the source's, which uses
`Δ_F = h + D Dᵀ` and the inverses `S`, `R`. -/
theorem log_oneLoopFactor (hS : IsLinearGaugeSetting D h Q P Dbar) :
    Real.log (oneLoopFactor D h Q P) =
      levelFunctional h Q Dbar - levelFunctional h LinearMap.id D := by
  set g := LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P))
  set a := LinearMap.det (Q ∘ₗ Q.adjoint)
  set w := LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ))
  set c := LinearMap.det (levelForm h Q Dbar + Dbar ∘ₗ Dbar.adjoint)
  set b := LinearMap.det (Dbar.adjoint ∘ₗ Dbar)
  set v := LinearMap.det (h.compress (range D)ᗮ)
  set d := LinearMap.det (D.adjoint ∘ₗ D)
  have hg : 0 < g := hS.det_compress_adjoint_comp_self_ker_pos
  have ha : 0 < a := det_self_comp_adjoint_pos hS.surjective_Q
  have hb : 0 < b := det_adjoint_comp_self_pos hS.injective_Dbar
  have hd : 0 < d := det_adjoint_comp_self_pos hS.injective_D
  have hv : 0 < v := (hS.isPositive_h.compress _).det_pos
    (isUnit_of_forall_inner_self_pos fun x hx ↦ by
      rw [inner_compress]
      exact hS.inner_pos x x.2 fun h0 ↦ hx (Subtype.ext h0))
  have hw : 0 < w := hS.det_compress_ker_inf_orthogonal_pos
  -- `d det T` computed through the fibres of `Q` and along the gauge orbits
  have key : g * (a * w * c * d) = g * (g * b ^ 2 * v) := by
    have := congrArg (d * ·) hS.det_gaugeFixedForm_eq_fibre
    rw [hS.det_gaugeFixedForm_eq_orbit, ← mul_assoc, hS.det_compress_range_gaugeFixedForm] at this
    linear_combination this.symm
  replace key := mul_left_cancel₀ hg.ne' key
  have hc : 0 < c := by
    have : 0 < a * w * d * c := by rw [show a * w * d * c = a * w * c * d by ring, key]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hlog := congrArg Real.log key
  rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) hc.ne',
    Real.log_mul ha.ne' hw.ne', Real.log_mul (by positivity) hv.ne',
    Real.log_mul hg.ne' (by positivity), Real.log_pow] at hlog
  rw [hS.log_oneLoopFactor_eq_log_det, hS.levelFunctional_eq,
    levelFunctional_id hS.isPositive_h.isSymmetric hS.h_comp_D]
  push_cast at hlog
  linarith

/-! ### One step -/

variable {Z' Ybar' : Type*}
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Ybar'] [InnerProductSpace ℝ Ybar'] [FiniteDimensional ℝ Ybar']
  {Qs : Z →ₗ[ℝ] Z'} {Ps : Ybar →ₗ[ℝ] Ybar'} {Dbar' : Ybar' →ₗ[ℝ] Z'}

/-- **One step** (Supplement `S-cor:one-step`): `log Z^{(k)}[h] = F_{k+1} - F_k`, with the one-loop
factor `Z^{(k)}[h]` of the step `(Z_k, Δ_k, Ȳ_k, D̄_k, Q̃, P̃, D̄_{k+1})`: the exact decomposition
of the step (`isLinearGaugeSetting_levelForm`), whose functionals of the levels `0` and `1` are
`F_k` (`levelForm_id`) and `F_{k+1}` (`levelForm_levelForm`). -/
theorem log_oneLoopFactor_step (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hS' : IsLinearGaugeSetting D h (Qs ∘ₗ Q) (Ps ∘ₗ P) Dbar') :
    Real.log (oneLoopFactor Dbar (levelForm h Q Dbar) Qs Ps) =
      levelFunctional h (Qs ∘ₗ Q) Dbar' - levelFunctional h Q Dbar := by
  have hstep := hS.isLinearGaugeSetting_levelForm hS'
  rw [hstep.log_oneLoopFactor, levelFunctional, levelFunctional, levelFunctional,
    levelFunctional, hS.levelForm_levelForm hS',
    levelForm_id hstep.isPositive_h.isSymmetric hS.levelForm_comp_Dbar]

end IsLinearGaugeSetting

/-! ### The sum over the steps -/

section Sum

variable {Zs Ys : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
  [∀ j, FiniteDimensional ℝ (Zs j)]
  [∀ j, NormedAddCommGroup (Ys j)] [∀ j, InnerProductSpace ℝ (Ys j)]
  [∀ j, FiniteDimensional ℝ (Ys j)]

/-- **The sum over the steps** (Supplement `S-cor:one-step`): for the levels `Z j`, `Ȳ j` with the
averages `Q̃ j`, the restrictions `P̃ j` and the coarse gauge actions `D̄ j` (`D̄ 0 = D`), if every
`j`-fold average with `j ≤ k` is a setting, then `Σ_{j<k} log Z^{(j)}[h] = log Z_k[h]`, with the
one-loop factor `Z^{(j)}[h]` of the step `j` (`IsLinearGaugeSetting.log_oneLoopFactor_step`):
the sum telescopes to `F_k - F_0` (`IsLinearGaugeSetting.log_oneLoopFactor`). -/
theorem sum_log_oneLoopFactor (h : Zs 0 →ₗ[ℝ] Zs 0) (Dbar : ∀ j, Ys j →ₗ[ℝ] Zs j)
    (Qs : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)) (Ps : ∀ j, Ys j →ₗ[ℝ] Ys (j + 1)) (k : ℕ)
    (hS : ∀ j ≤ k, IsLinearGaugeSetting (Dbar 0) h (seqComp Qs j) (seqComp Ps j) (Dbar j)) :
    ∑ j ∈ Finset.range k,
        Real.log (oneLoopFactor (Dbar j) (levelForm h (seqComp Qs j) (Dbar j)) (Qs j) (Ps j)) =
      Real.log (oneLoopFactor (Dbar 0) h (seqComp Qs k) (seqComp Ps k)) := by
  have hsum := Finset.sum_range_sub (fun j ↦ levelFunctional h (seqComp Qs j) (Dbar j)) k
  rw [seqComp_zero] at hsum
  rw [(hS k le_rfl).log_oneLoopFactor, ← hsum]
  exact Finset.sum_congr rfl fun j hj ↦
    (hS j (Finset.mem_range.1 hj).le).log_oneLoopFactor_step (hS (j + 1) (Finset.mem_range.1 hj))

end Sum

end CoreLean.WilsonLoop
