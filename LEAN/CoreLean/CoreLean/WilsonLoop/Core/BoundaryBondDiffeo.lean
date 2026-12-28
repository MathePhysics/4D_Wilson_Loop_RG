module

public import CoreLean.WilsonLoop.Core.BoundaryBondDerivative
public import CoreLean.WilsonLoop.Core.BoundaryBondMapDerivative
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.DiffeomorphOn
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# The map of a bond is a diffeomorphism — `prop:boundary-change`(ii)

The change of variables `Ψ_{n+1}` of a step (`def:boundary-field`(iv), `boundaryChange`) acts on
the variable of a bond `b` by `ψ_b(X) = g⁻¹ Ψ(g X, -ω_b(X) H(b))` (`boundaryBondMap`).  Following
the Core's proof of `prop:boundary-change`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`), this
file shows that `ψ_b` is a `C^∞` diffeomorphism of `{g ‖X‖ < 1/64} ∩ ψ_b⁻¹{g ‖X‖ < 1/160}` onto
the ball `{g ‖X‖ < 1/160}` when `‖H(b)‖` is small against `ϑ`:

* `ψ_b` is `C^∞` there, since `ω_b` is (`contDiff_boundaryWeight`) and `Ψ` is holomorphic;
* its derivative is within `1/2` of the identity in the operator norm
  (`norm_val_fderiv_boundaryBondMap_sub_le`), so that, read on `𝔤 ⊆ M_N(ℂ)` with the operator norm
  (`LieSpace.equivLieSub`), it approximates the identity on the convex ball `g ‖X‖ < 1/64`: it is
  injective there, its derivative is invertible, and its image contains the ball
  `g ‖X‖ < 1/160`, by the quantitative inverse function theorem of Mathlib
  (`ApproximatesLinearOn.surjOn_closedBall_id`).

The product over the bonds is `exists_isDiffeomorphOn_boundaryChange`
(`Core/BoundaryChangeDomain.lean`).

## Main statements

* `contDiffAt_boundaryShift`, `contDiffAt_boundaryBondMap_of_lt_log_two`: `ψ` and `ψ_b` are `C^n`
  where `|g| ‖X‖ + ‖H‖ < log 2` (upstream's `contDiffAt_boundaryBondMap`,
  `Core/BoundaryBondDerivative.lean`, is the version for `g > 0`, `g ‖X‖ < 1/64` and
  `‖H b‖ ≤ 1/64` at the bonds of `Sb`).
* `norm_equivLieSub_comp_fderiv_boundaryBondMap_sub_le`: the derivative of `ψ_b` near the identity,
  in the operator norm of `↥(RetainedUnit.lieSub hG)`.
* `mul_norm_val_boundaryBondMap_zero_le`: `g ‖ψ_b(0)‖ ≤ ‖H(b)‖`.
* `isDiffeomorphOn_boundaryBondMap`: `ψ_b` is a `C^∞` diffeomorphism onto the ball, for
  `(18 + 11 M) ‖H(b)‖ ≤ ϑ ≤ 1/64` with `M` a bound of `|φ₁'|`.

## Implementation notes

* **The norm.**  The bounds of the Core are in the operator norm of the matrices, which is not the
  norm of the Euclidean space `LieSpace hG`.  The map is read through
  `e = LieSpace.equivLieSub hG : LieSpace hG ≃L[ℝ] ↥(RetainedUnit.lieSub hG)`, the same space with
  the operator norm, as `e ∘ ψ_b ∘ e⁻¹`; balls and injectivity go back through `e`.
* **The radii.**  The Core takes the image of the ball of radius `1/(128 g)` about `ψ_b(0)`.  Here
  the closed ball of radius `ε = (1/80 + 2 ‖H(b)‖)/g` about `0` is mapped onto a set containing
  the closed ball of radius `ε/2` about `ψ_b(0)`, which contains `g ‖X‖ < 1/160` since
  `g ‖ψ_b(0)‖ ≤ ‖H(b)‖`; `ε < 1/(64 g)` asks `‖H(b)‖ < 1/640`, which follows from
  `K ‖H(b)‖ ≤ ϑ ≤ 1/64` once `K > 10`.  The derivative asks `(8 + 11 M) ‖H(b)‖ ≤ ϑ` for `c ≤ 1/2`,
  whence the constant `18 + 11 M`.

## References

* Core, `prop:boundary-change`(ii) and its proof, `def:boundary-field`(iv), `lem:product`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

open scoped Matrix.Norms.L2Operator ContDiff NNReal

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-! ### Smoothness -/

/-- **`ψ` at a smooth weight is smooth** (Core, the proof of `prop:boundary-change`(ii)): for a
weight `w` which is `C^n` at `X`, the map `X' ↦ g⁻¹ Ψ(g X', -w(X') H)` is `C^n` at `X` when
`|g| ‖X‖ + |w(X)| ‖H‖ < log 2`, where `Ψ` is holomorphic (`CoreLean.contDiffAt_uncurry_psi`). -/
theorem contDiffAt_boundaryShift {n : WithTop ℕ∞} {w : LieSpace hG → ℝ} {g : ℝ}
    {H X : LieSpace hG} (hw : ContDiffAt ℝ n w X)
    (h : |g| * ‖val X‖ + |w X| * ‖val H‖ < Real.log 2) :
    ContDiffAt ℝ n (fun X' ↦ boundaryShift hG g (w X') H X') X := by
  have h1 : ContDiffAt ℝ n (fun X' : LieSpace hG ↦ g • val X') X :=
    ((valL (hG := hG)).contDiff.const_smul g).contDiffAt
  have h2 : ContDiffAt ℝ n (fun X' ↦ -(w X' • val H)) X :=
    (hw.smul (contDiffAt_const (c := val H))).neg
  have hΦ := h1.prodMk h2
  have hP := contDiffAt_uncurry_psi (n := n) (q := (g • val X, -(w X • val H)))
    (by simpa [norm_smul] using h)
  have h' := (contDiffAt_const (c := g⁻¹)).smul
    ((projL hG).contDiff.contDiffAt.comp X (hP.comp X hΦ))
  exact h'

/-- **`ψ_b` is `C^∞` on the ball** (Core, the proof of `prop:boundary-change`(ii)), where
`|g| ‖X‖ + ‖H(b)‖ < log 2`. -/
theorem contDiffAt_boundaryBondMap_of_lt_log_two {n : ℕ∞} {g ϑ : ℝ} {Sb Tb : Set β}
    {H : β → LieSpace hG} {b : β} {X : LieSpace hG}
    (h : |g| * ‖val X‖ + ‖val (H b)‖ < Real.log 2) :
    ContDiffAt ℝ n (boundaryBondMap g ϑ Sb Tb H b) X := by
  by_cases hb : b ∈ Sb
  swap
  · rw [show boundaryBondMap g ϑ Sb Tb H b = id from funext (boundaryBondMap_of_notMem hb)]
    exact contDiffAt_id
  rw [show boundaryBondMap g ϑ Sb Tb H b = fun X' ↦
    boundaryShift hG g (boundaryWeight g ϑ Tb b X') (H b) X' from
      funext (boundaryBondMap_of_mem hb)]
  refine contDiffAt_boundaryShift (contDiff_boundaryWeight g ϑ Tb b).contDiffAt (h.trans_le' ?_)
  have hw := abs_le.2 ⟨by linarith [boundaryWeight_nonneg g ϑ Tb b X],
    boundaryWeight_le_one g ϑ Tb b X⟩
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) hw

/-! ### The derivative in the operator norm -/

/-- **The derivative of `ψ_b` near the identity, in the operator norm** (Core, the proof of
`prop:boundary-change`(ii)): read through `e = equivLieSub hG`, which carries `𝔤` to the subspace
`↥(RetainedUnit.lieSub hG)` of `M_N(ℂ)` with the operator norm,
`‖e ∘ Dψ_b(X) ∘ e⁻¹ - 1‖ ≤ (4 + (11/2) M) ‖H(b)‖/ϑ` for `g ‖X‖ < 1/64` and `‖H(b)‖ ≤ ϑ ≤ 1/64`
(`norm_val_fderiv_boundaryBondMap_sub_le`). -/
theorem norm_equivLieSub_comp_fderiv_boundaryBondMap_sub_le {M : ℝ}
    (hM : ∀ t, |deriv boundaryCutoff t| ≤ M) {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}
    {b : β} {X : LieSpace hG} (hg : 0 < g) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 64)
    (hH : ‖val (H b)‖ ≤ ϑ) (hX : g * ‖val X‖ < 1 / 64) :
    ‖(equivLieSub hG : LieSpace hG →L[ℝ] RetainedUnit.lieSub hG) ∘L
        fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X ∘L
        ((equivLieSub hG).symm : RetainedUnit.lieSub hG →L[ℝ] LieSpace hG) -
      .id ℝ (RetainedUnit.lieSub hG)‖ ≤ (4 + 11 / 2 * M) * ‖val (H b)‖ / ϑ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  obtain ⟨Y, rfl⟩ := (equivLieSub hG).surjective z
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply, ← map_sub,
    norm_equivLieSub_apply, norm_equivLieSub_apply]
  exact norm_val_fderiv_boundaryBondMap_sub_le hM hg hϑ hϑ' hH hX Y

/-! ### The map of a bond is a diffeomorphism -/

/-- **The image of `0` under `ψ_b`** is small: `g ‖ψ_b(0)‖ ≤ ‖H(b)‖` for `g > 0` and
`‖H(b)‖ ≤ 1/32` (`norm_val_boundaryShift_sub_le` at `0`). -/
theorem mul_norm_val_boundaryBondMap_zero_le {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}
    {b : β} (hg : 0 < g) (hH : ‖val (H b)‖ ≤ 1 / 32) :
    g * ‖val (boundaryBondMap g ϑ Sb Tb H b 0)‖ ≤ ‖val (H b)‖ := by
  by_cases hb : b ∈ Sb
  · have h := norm_val_boundaryShift_sub_le hg (boundaryWeight_nonneg g ϑ Tb b (0 : LieSpace hG))
      (boundaryWeight_le_one g ϑ Tb b 0) (X := 0) (by simp) hH
    simpa [boundaryBondMap_of_mem hb] using h
  · simp [boundaryBondMap_of_notMem hb]

/-- **`ψ_b` is a `C^∞` diffeomorphism** (Core, the proof of `prop:boundary-change`(ii), bond by
bond): for a bound `M` of `|φ₁'|`, `g > 0`, `0 < ϑ ≤ 1/64` and `(18 + 11 M) ‖H(b)‖ ≤ ϑ` if
`b ∈ 𝖲`, the map `ψ_b` of a bond is a `C^∞` diffeomorphism of the set of the `X` with
`g ‖X‖ < 1/64` and `g ‖ψ_b(X)‖ < 1/160` onto the ball `g ‖X‖ < 1/160`.  Off `𝖲` it is the identity.

Read in the operator norm through `e = equivLieSub hG`, `φ = e ∘ ψ_b ∘ e⁻¹` has a derivative
within `c = (4 + (11/2) M) ‖H(b)‖/ϑ ≤ 1/2` of the identity on the convex ball `‖y‖ < 1/(64 g)`
(`norm_equivLieSub_comp_fderiv_boundaryBondMap_sub_le`), so that it is a diffeomorphism onto any
open subset of the image of the ball (`IsDiffeomorphOn.of_norm_fderiv_sub_id_le_of_subset`).  The
image contains the ball `‖y‖ < 1/(160 g)`: `φ` approximates the identity, so that it maps the closed
ball of radius `ε = (1/80 + 2 ‖H(b)‖)/g` about `0` onto a set containing the closed ball of radius
`ε/2` about `φ(0)` (`ApproximatesLinearOn.surjOn_closedBall_id`), and `g ‖φ(0)‖ ≤ ‖H(b)‖`;
`ε < 1/(64 g)` since `‖H(b)‖ < 1/640`. -/
theorem isDiffeomorphOn_boundaryBondMap {M : ℝ} (hM : ∀ t, |deriv boundaryCutoff t| ≤ M)
    {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} (hg : 0 < g) (hϑ : 0 < ϑ)
    (hϑ' : ϑ ≤ 1 / 64) (hH : b ∈ Sb → (18 + 11 * M) * ‖val (H b)‖ ≤ ϑ) :
    IsDiffeomorphOn ℝ ∞ (boundaryBondMap g ϑ Sb Tb H b)
      ({X | g * ‖val X‖ < 1 / 64} ∩
        boundaryBondMap g ϑ Sb Tb H b ⁻¹' {X | g * ‖val X‖ < 1 / 160})
      {X | g * ‖val X‖ < 1 / 160} := by
  have hcont : Continuous fun X : LieSpace hG ↦ g * ‖val X‖ :=
    continuous_const.mul (continuous_norm.comp continuous_val)
  have hT : IsOpen {X : LieSpace hG | g * ‖val X‖ < 1 / 160} := isOpen_lt hcont continuous_const
  by_cases hb : b ∈ Sb
  swap
  · -- Off `𝖲`, `ψ_b` is the identity.
    have hsub : {X : LieSpace hG | g * ‖val X‖ < 1 / 160} ⊆ {X | g * ‖val X‖ < 1 / 64} :=
      fun X (hX : g * ‖val X‖ < 1 / 160) ↦ show g * ‖val X‖ < 1 / 64 by linarith
    rw [show boundaryBondMap g ϑ Sb Tb H b = id from funext (boundaryBondMap_of_notMem hb),
      preimage_id, inter_eq_right.2 hsub]
    exact IsDiffeomorphOn.id hT
  have hH := hH hb
  set ψ := boundaryBondMap g ϑ Sb Tb H b with hψ
  set e := equivLieSub hG with he
  set D : Set (LieSpace hG) := {X | g * ‖val X‖ < 1 / 64} with hD
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hH0 := norm_nonneg (val (H b))
  set c := (4 + 11 / 2 * M) * ‖val (H b)‖ / ϑ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, div_le_iff₀ hϑ]
    nlinarith
  have hHϑ : ‖val (H b)‖ ≤ ϑ := by nlinarith
  have hH' : 640 * ‖val (H b)‖ < 1 := by nlinarith
  have hlog : ∀ X ∈ D, |g| * ‖val X‖ + ‖val (H b)‖ < Real.log 2 := fun X hX ↦ by
    rw [abs_of_pos hg]
    linarith [Real.log_two_gt_d9, hX.out]
  -- The radii: `‖y‖ < r / g` is `g ‖y‖ < r`.
  have hr : ∀ {r v : ℝ}, v < r / g ↔ g * v < r := fun {r v} ↦ by rw [lt_div_iff₀ hg, mul_comm]
  have hball : ∀ y, y ∈ ball (0 : RetainedUnit.lieSub hG) ((1 / 64) / g) ↔ e.symm y ∈ D := by
    intro y
    rw [mem_ball_zero_iff, hr, hD, mem_ofPred_eq, ← norm_equivLieSub_apply, ← he,
      e.apply_symm_apply]
  -- The map of the bond in the operator norm.
  set φ : RetainedUnit.lieSub hG → RetainedUnit.lieSub hG := e ∘ ψ ∘ e.symm with hφ
  have hψc : ContDiffOn ℝ ∞ ψ D := fun X hX ↦
    (contDiffAt_boundaryBondMap_of_lt_log_two (n := ⊤) (hlog X hX)).contDiffWithinAt
  have hφc : ContDiffOn ℝ ∞ φ (ball 0 ((1 / 64) / g)) :=
    e.contDiff.comp_contDiffOn
      (hψc.comp e.symm.contDiff.contDiffOn fun y hy ↦ (hball y).1 hy)
  have hder : ∀ y ∈ ball (0 : RetainedUnit.lieSub hG) ((1 / 64) / g),
      ‖fderiv ℝ φ y - .id ℝ _‖ ≤ c := fun y hy ↦ by
    rw [hφ, e.comp_fderiv, e.symm.comp_right_fderiv]
    exact norm_equivLieSub_comp_fderiv_boundaryBondMap_sub_le hM hg hϑ hϑ' hHϑ ((hball y).1 hy)
  -- The image of the ball contains the ball `‖y‖ < 1/(160 g)`.
  have hsurj : ball (0 : RetainedUnit.lieSub hG) ((1 / 160) / g) ⊆
      φ '' ball 0 ((1 / 64) / g) := by
    have happrox : ApproximatesLinearOn φ (.id ℝ _) (ball 0 ((1 / 64) / g)) c.toNNReal :=
      (convex_ball _ _).approximatesLinearOn_of_norm_fderiv_sub_le
        (fun y hy ↦ (hφc.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
        fun y hy ↦ (hder y hy).trans (Real.le_coe_toNNReal c)
    set ε := (1 / 80 + 2 * ‖val (H b)‖) / g with hε
    have hεD : closedBall (0 : RetainedUnit.lieSub hG) ε ⊆ ball 0 ((1 / 64) / g) :=
      closedBall_subset_ball (by
        rw [hε, div_lt_div_iff_of_pos_right hg]
        linarith)
    have hφ0 : g * ‖φ 0‖ ≤ ‖val (H b)‖ := by
      rw [hφ, Function.comp_apply, Function.comp_apply, map_zero, he, norm_equivLieSub_apply]
      exact mul_norm_val_boundaryBondMap_zero_le hg (by linarith)
    intro z hz
    rw [mem_ball_zero_iff, hr] at hz
    have hmem : z ∈ closedBall (φ 0) ((1 - c.toNNReal) * ε) := by
      rw [mem_closedBall, dist_eq_norm, Real.coe_toNNReal _ hc0]
      refine (norm_sub_le _ _).trans ?_
      have : ‖z‖ + ‖φ 0‖ ≤ (1 - c) * ε := by
        rw [hε, ← mul_div_assoc, le_div_iff₀ hg]
        nlinarith
      linarith
    obtain ⟨x, hx, rfl⟩ := happrox.surjOn_closedBall_id (le_of_lt (by positivity)) hεD hmem
    exact ⟨x, hεD hx, rfl⟩
  -- Back through `e`.
  have h := (IsDiffeomorphOn.of_norm_fderiv_sub_id_le_of_subset isOpen_ball (convex_ball _ _) hφc
    (by linarith) hder isOpen_ball hsurj).continuousLinearEquiv_comp_comp e e.symm
  convert h using 1
  · funext X
    simp only [hφ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  · ext X
    simp only [hD, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_ball_zero_iff, hφ,
      Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, norm_equivLieSub_apply, he, hr]
  · ext X
    rw [ContinuousLinearEquiv.image_symm_eq_preimage, mem_preimage, mem_ball_zero_iff, he,
      norm_equivLieSub_apply, hr, mem_ofPred_eq]

end WilsonLoop

end CoreLean
