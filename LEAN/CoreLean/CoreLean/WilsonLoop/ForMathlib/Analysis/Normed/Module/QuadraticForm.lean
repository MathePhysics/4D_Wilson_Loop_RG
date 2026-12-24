module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.ProperSpace
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# Quadratic forms on finite-dimensional normed spaces: continuity, coercivity, inverse form

* `QuadraticMap.associatedCLM Q`: the polar form `Q(x, y)` of a quadratic form on a
  finite-dimensional normed space over a complete field (in which `2` is invertible), as a
  continuous bilinear map; `QuadraticMap.continuous_of_finiteDimensional`: `Q` is continuous.
* `QuadraticMap.associatedInv Q`: for `Q` with a nondegenerate polar form, the inverse
  `ℓ ↦ Q⁻¹ℓ` of the polar map `x ↦ Q(x, ·)`, a continuous linear map from the dual
  (`associated_associatedInv`, `associatedInv_eq_iff`).
* `QuadraticMap.invBilinDual Q`: **the inverse form** `⟨ℓ, Q⁻¹ℓ'⟩ = ℓ(Q⁻¹ℓ')` on the dual, a
  continuous bilinear form; it is symmetric (`invBilinDual_comm`), `⟨Q(v, ·), Q⁻¹Q(w, ·)⟩ = Q(v, w)`
  (`invBilinDual_associatedCLM`), and positive definite with `Q`
  (`PosDef.invBilinDual_apply_self_pos`, `PosDef.isPosSemidef_toBilinForm_invBilinDual`).  For `Q`
  positive definite it is the covariance of the Gaussian measure `e^{-Q/2} dx / Z`
  (`ProbabilityTheory.covarianceBilinDual_gaussianOfForm`, in
  `CoreLean/WilsonLoop/Core/GaussianConditioning.lean`).  The shift of the Schur complement
  (`QuadraticForm.schurShift`, `ForMathlib/LinearAlgebra/QuadraticForm/SchurComplement.lean`) is
  built from the same inverse, `LinearMap.BilinForm.toDual`, in the algebraic setting.
* `QuadraticMap.PosDef.exists_mul_norm_sq_le`: a positive definite real quadratic form on a
  finite-dimensional normed space is coercive, `c ‖x‖² ≤ Q x` for some `c > 0`.
* `Matrix.abs_dotProduct_mulVec_le`: `|y ⬝ᵥ A *ᵥ y| ≤ (Σ_{ij} |A_{ij}|) ‖y‖²`.
* `QuadraticMap.PosDef.eventually_nhds`: positive definiteness is an open condition on a family of
  forms on a finite-dimensional space whose values depend continuously on the parameter.

The coercivity is the bound behind the integrability of `e^{-Q/2}`
(`ProbabilityTheory.integrable_exp_neg_half_of_posDef`); upstream proves it privately for
bilinear forms (`CoreLean.WalkLocal`, `RetainedFluctuationPropagatorGaussian.lean`).

A Mathlib candidate, for `Mathlib/Analysis/Normed/Module/FiniteDimension.lean` or a new file on
quadratic forms on normed spaces.
-/

open Metric Filter Matrix
open scoped Topology

/-- **A quadratic form of a real matrix is bounded by the sum of the absolute values of its
entries**: `|y ⬝ᵥ A *ᵥ y| ≤ (Σ_{ij} |A_{ij}|) ‖y‖²`, with the sup norm on `ι → ℝ`. -/
theorem Matrix.abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    |y ⬝ᵥ (A *ᵥ y)| ≤ (∑ i, ∑ j, |A i j|) * ‖y‖ ^ 2 := by
  have hy : ∀ i, |y i| ≤ ‖y‖ := fun i ↦ (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y i)
  calc |y ⬝ᵥ (A *ᵥ y)| ≤ ∑ i, |y i| * ∑ j, |A i j| * |y j| := by
        simp only [dotProduct, mulVec]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ ≤ ∑ i, ‖y‖ * ∑ j, |A i j| * ‖y‖ := by
        gcongr with i _ j _
        · exact Finset.sum_nonneg fun _ _ ↦ by positivity
        · exact hy _
        · exact hy _
    _ = (∑ i, ∑ j, |A i j|) * ‖y‖ ^ 2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring

namespace QuadraticMap

section Polar

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Invertible (2 : 𝕜)]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **The polar form of a quadratic form as a continuous bilinear map**: `(x, y) ↦ Q(x, y)`, the
bilinear form `QuadraticMap.associated Q`, continuous in finite dimension. -/
noncomputable def associatedCLM (Q : QuadraticForm 𝕜 E) : E →L[𝕜] E →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ associated Q)

@[simp]
theorem associatedCLM_apply (Q : QuadraticForm 𝕜 E) (x y : E) :
    Q.associatedCLM x y = associated Q x y :=
  rfl

theorem associatedCLM_apply_self (Q : QuadraticForm 𝕜 E) (x : E) : Q.associatedCLM x x = Q x :=
  associated_eq_self_apply 𝕜 Q x

/-- **A quadratic form on a finite-dimensional normed space is continuous**: it is
`x ↦ B x x` for its polar form `B`, a continuous bilinear map (`associatedCLM`). -/
theorem continuous_of_finiteDimensional (Q : QuadraticForm 𝕜 E) : Continuous Q := by
  have h : ⇑Q = fun x ↦ Q.associatedCLM x x := funext fun x ↦ (associatedCLM_apply_self Q x).symm
  rw [h]
  exact Q.associatedCLM.continuous.clm_apply continuous_id

open scoped Classical in
/-- **The inverse of the polar map** `x ↦ Q(x, ·)` of a quadratic form with a nondegenerate polar
form, as a continuous linear map from the dual: the vector `Q⁻¹ℓ` with `Q(Q⁻¹ℓ, x) = ℓ x` for all
`x` (`associated_associatedInv`).  It is the zero map when the polar form of `Q` is degenerate
(a junk value). -/
noncomputable def associatedInv (Q : QuadraticForm 𝕜 E) : StrongDual 𝕜 E →L[𝕜] E :=
  if h : (associated Q).Nondegenerate then
    LinearMap.toContinuousLinearMap
      ((LinearMap.BilinForm.toDual (associated Q) h).symm.toLinearMap ∘ₗ
        ContinuousLinearMap.coeLM 𝕜)
  else 0

variable {Q : QuadraticForm 𝕜 E}

/-- **The defining property of `Q⁻¹ℓ`**: `Q(Q⁻¹ℓ, x) = ℓ x`. -/
theorem associated_associatedInv (h : (associated Q).Nondegenerate) (ℓ : StrongDual 𝕜 E) (x : E) :
    associated Q (Q.associatedInv ℓ) x = ℓ x := by
  rw [associatedInv, dite_eq_left h, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.BilinForm.apply_toDual_symm_apply,
    ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe]

/-- `Q⁻¹ℓ` is the only vector with its defining property. -/
theorem associatedInv_eq_iff (h : (associated Q).Nondegenerate) {ℓ : StrongDual 𝕜 E} {w : E} :
    Q.associatedInv ℓ = w ↔ ∀ x, associated Q w x = ℓ x := by
  refine ⟨fun hw x ↦ hw ▸ associated_associatedInv h ℓ x, fun hw ↦ ?_⟩
  refine sub_eq_zero.1 (h.1 _ fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, associated_associatedInv h, hw, sub_self]

/-- `Q⁻¹` inverts the polar map: `Q⁻¹ Q(w, ·) = w`. -/
theorem associatedInv_associatedCLM (h : (associated Q).Nondegenerate) (w : E) :
    Q.associatedInv (Q.associatedCLM w) = w :=
  (associatedInv_eq_iff h).2 fun _ ↦ rfl

theorem associatedInv_of_not_nondegenerate (h : ¬(associated Q).Nondegenerate) :
    Q.associatedInv = 0 :=
  dite_eq_right h

variable (Q) in
/-- **The inverse form of `Q` on the dual**, `(ℓ, ℓ') ↦ ⟨ℓ, Q⁻¹ℓ'⟩ = ℓ(Q⁻¹ℓ')`
(`invBilinDual_apply`), a continuous bilinear form on the dual.  For a positive definite real
form `Q` it is the covariance of the Gaussian measure `e^{-Q/2} dx / Z`
(`ProbabilityTheory.covarianceBilinDual_gaussianOfForm`).  It is `0` when the polar form of `Q`
is degenerate. -/
noncomputable def invBilinDual : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.apply 𝕜 𝕜 ∘L Q.associatedInv).flip

@[simp]
theorem invBilinDual_apply (ℓ ℓ' : StrongDual 𝕜 E) :
    Q.invBilinDual ℓ ℓ' = ℓ (Q.associatedInv ℓ') :=
  rfl

/-- `⟨ℓ, Q⁻¹ℓ'⟩ = Q(Q⁻¹ℓ, Q⁻¹ℓ')`. -/
theorem invBilinDual_eq_associated (h : (associated Q).Nondegenerate) (ℓ ℓ' : StrongDual 𝕜 E) :
    Q.invBilinDual ℓ ℓ' = associated Q (Q.associatedInv ℓ) (Q.associatedInv ℓ') := by
  rw [invBilinDual_apply, associated_associatedInv h]

/-- **The inverse form is symmetric.** -/
theorem invBilinDual_comm (ℓ ℓ' : StrongDual 𝕜 E) : Q.invBilinDual ℓ ℓ' = Q.invBilinDual ℓ' ℓ := by
  by_cases h : (associated Q).Nondegenerate
  · rw [invBilinDual_eq_associated h, invBilinDual_eq_associated h, associated_isSymm 𝕜 Q]
  · simp [associatedInv_of_not_nondegenerate h]

theorem isSymm_toBilinForm_invBilinDual : Q.invBilinDual.toBilinForm.IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 invBilinDual_comm

/-- `⟨ℓ, Q⁻¹ℓ⟩ = Q(Q⁻¹ℓ)`. -/
theorem invBilinDual_apply_self (h : (associated Q).Nondegenerate) (ℓ : StrongDual 𝕜 E) :
    Q.invBilinDual ℓ ℓ = Q (Q.associatedInv ℓ) := by
  rw [invBilinDual_eq_associated h, associated_eq_self_apply]

/-- **The inverse form at the polar map**: `⟨Q(v, ·), Q⁻¹ Q(w, ·)⟩ = Q(v, w)`. -/
theorem invBilinDual_associatedCLM (h : (associated Q).Nondegenerate) (v w : E) :
    Q.invBilinDual (Q.associatedCLM v) (Q.associatedCLM w) = associated Q v w := by
  rw [invBilinDual_apply, associatedInv_associatedCLM h, associatedCLM_apply]

end Polar

section PosDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : QuadraticForm ℝ E}

/-- **The inverse form of a positive definite form is positive definite.** -/
theorem PosDef.invBilinDual_apply_self_pos (hQ : Q.PosDef) {ℓ : StrongDual ℝ E} (hℓ : ℓ ≠ 0) :
    0 < Q.invBilinDual ℓ ℓ := by
  have h := hQ.nondegenerate_associated
  rw [invBilinDual_apply_self h]
  refine hQ _ fun h0 ↦ hℓ (ContinuousLinearMap.ext fun x ↦ ?_)
  rw [← associated_associatedInv h, h0, map_zero, LinearMap.zero_apply, zero_apply]

theorem PosDef.isPosSemidef_toBilinForm_invBilinDual (hQ : Q.PosDef) :
    Q.invBilinDual.toBilinForm.IsPosSemidef :=
  LinearMap.BilinForm.isPosSemidef_def.2 ⟨isSymm_toBilinForm_invBilinDual, ⟨fun ℓ ↦ by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp
    · exact (hQ.invBilinDual_apply_self_pos hℓ).le⟩⟩

end PosDef

/-- **A positive definite quadratic form on a finite-dimensional real normed space is
coercive**: `c ‖x‖² ≤ Q x` for some `c > 0` (the minimum of `Q` on the unit sphere). -/
theorem PosDef.exists_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ Q x := by
  have hunit {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases hs : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs
      (continuous_of_finiteDimensional Q).continuousOn
    have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    refine ⟨Q u, hQ u hu0, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hl : Q u ≤ Q (‖x‖⁻¹ • x) := hm (hunit hx)
    rw [QuadraticMap.map_smul, smul_eq_mul] at hl
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    calc Q u * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * ‖x‖⁻¹ * Q x * ‖x‖ ^ 2 := by gcongr
      _ = Q x := by field_simp
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    obtain rfl : x = 0 := by_contra fun hx ↦ hs ⟨_, hunit hx⟩
    simp

/-- **Positive definiteness is an open condition**: for real quadratic forms `Q t` on a
finite-dimensional normed space whose values `Q t x` are continuous in `t` at `t₀`, if `Q t₀` is
positive definite then so is `Q t` for `t` near `t₀`.  In the coordinates `c` of a basis,
`|Q t x - Q t₀ x| = |c ⬝ (M_t - M_{t₀}) c| ≤ (Σ_{ij} |M_t - M_{t₀}|_{ij}) ‖c‖²`, the matrices `M_t`
of the polar forms being continuous at `t₀`, and `Q t₀` is coercive
(`QuadraticMap.PosDef.exists_mul_norm_sq_le`). -/
theorem PosDef.eventually_nhds {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : X → QuadraticForm ℝ E} {t₀ : X}
    (hQ : ∀ x, ContinuousAt (fun t ↦ Q t x) t₀) (h : (Q t₀).PosDef) :
    ∀ᶠ t in 𝓝 t₀, (Q t).PosDef := by
  obtain ⟨c, hc, hcQ⟩ := h.exists_mul_norm_sq_le
  set b := Module.finBasis ℝ E
  set M : X → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t ↦ LinearMap.BilinForm.toMatrix b (associated (Q t))
  set K := ‖(b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ)‖
  -- the sum `Σ_{ij} |M_t - M_{t₀}|_{ij}` tends to `0`
  have hS : Tendsto (fun t ↦ ∑ i, ∑ j, |M t i j - M t₀ i j|) (𝓝 t₀) (𝓝 0) := by
    have hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := fun i j ↦ by
      simp only [M, LinearMap.BilinForm.toMatrix_apply, associated_apply]
      exact continuousAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))
    have := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      ((hM i j).sub (continuousAt_const (y := M t₀ i j))).abs
    simpa using this
  filter_upwards [hS.eventually (gt_mem_nhds (div_pos hc (by positivity : (0 : ℝ) < K ^ 2 + 1)))]
    with t ht x hx
  set y := b.equivFun x
  have hy : ‖y‖ ≤ K * ‖x‖ :=
    (b.equivFunL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ).le_opNorm x
  have hd := Matrix.abs_dotProduct_mulVec_le (M t - M t₀) y
  simp only [Matrix.sub_apply] at hd
  have hdiff : Q t x - Q t₀ x = y ⬝ᵥ ((M t - M t₀) *ᵥ y) := by
    rw [QuadraticForm.apply_eq_dotProduct_toMatrix (Q t) b,
      QuadraticForm.apply_eq_dotProduct_toMatrix (Q t₀) b, sub_mulVec, dotProduct_sub]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hS0 : 0 ≤ ∑ i, ∑ j, |M t i j - M t₀ i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy2 : ‖y‖ ^ 2 ≤ K ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hlt : (∑ i, ∑ j, |M t i j - M t₀ i j|) * ‖y‖ ^ 2 < c * ‖x‖ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at ht
    calc (∑ i, ∑ j, |M t i j - M t₀ i j|) * ‖y‖ ^ 2
        ≤ (∑ i, ∑ j, |M t i j - M t₀ i j|) * (K ^ 2 * ‖x‖ ^ 2) := by gcongr
      _ ≤ (∑ i, ∑ j, |M t i j - M t₀ i j|) * ((K ^ 2 + 1) * ‖x‖ ^ 2) := by gcongr; linarith
      _ < c * ‖x‖ ^ 2 := by rw [← mul_assoc]; gcongr
  have := hcQ x
  have := neg_abs_le (Q t x - Q t₀ x)
  rw [hdiff] at this
  linarith [hd]

end QuadraticMap
