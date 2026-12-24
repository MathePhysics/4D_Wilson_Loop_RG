module

public import CoreLean.WilsonLoop.Core.ExactDecompositionProof
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PositiveOpen

@[expose] public section

/-!
# The functional of a level in closed form

Supplement `S-prop:exact-decomposition` (`BALABAN_SUPPLEMENT.tex` §2.1), the end of the proof: in
the setting `S-eq:linear-setting` (`CoreLean.WilsonLoop.IsLinearGaugeSetting`), the functional of
the level of the average `Q`, defined through the form of the level by a minimum
(`levelFunctional`, `S-eq:level-functional`), is the second bracket of `S-eq:two-brackets`,

`F_k = -½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)`,  `S = Q Δ_F⁻¹ Qᵀ`,  `Δ_F = h + D Dᵀ`,

and the functional of the level `0` is the first bracket, `F_0 = ½ log det Δ_F - log det(Dᵀ D)`
(`S-eq:feynman-determinant`).  The right sides are compositions of linear maps, inverses and
determinants, with no minimum and no projection, so that they are smooth (indeed real-analytic)
functions of the operators where these are invertible: this is the form of `F_k` to which calculus
applies (Supplement `S-sec:symbols`, "Cosets").

## Main definitions

* `CoreLean.WilsonLoop.feynmanForm D h`: the form `Δ_F = h + D Dᵀ` in the Feynman gauge.
* `CoreLean.WilsonLoop.feynmanAverageCovariance D h Q`: `S = Q Δ_F⁻¹ Qᵀ`, the covariance of the
  average `Q A` of the Gaussian field `A` with covariance `Δ_F⁻¹`.
* `CoreLean.WilsonLoop.feynmanLevelFunctional D h Q D̄`: the second bracket of
  `S-eq:two-brackets`, `-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)`.

## Main statements

* `CoreLean.WilsonLoop.levelForm_zero_eq_ringInverse`: the form of a level without gauge
  directions of a positive definite `T` is `(Q T⁻¹ Qᵀ)⁻¹` (the constrained minimum,
  `LinearMap.IsPositive.isLeast_inner_comp_ringInverse_comp_adjoint`).
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_feynmanForm`: the form of a level does not
  change when `h` is completed to `Δ_F` (`S-eq:schur-level` and the sentence after it).
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_ringInverse_feynmanAverageCovariance`:
  `Δ_k` is the form of the level `0` of `S⁻¹` with the gauge directions `ran D̄` (the Schur
  complement `S-eq:schur-level` of the block of `S⁻¹` on `ran D̄`).
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.det_ringInverse_feynmanAverageCovariance_mul`: the
  block determinant `det S⁻¹ det(D̄ᵀ D̄) = det(D̄ᵀ S⁻¹ D̄) det_⊥ Δ_k`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelFunctional_eq_feynmanLevelFunctional`: **the
  closed form** `F_k = -½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)` (`S-eq:two-brackets`, second bracket).
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelFunctional_id_eq`: `F_0 = ½ log det Δ_F -
  log det(Dᵀ D)` (`S-eq:two-brackets`, first bracket, by `S-eq:feynman-determinant`), and
  `CoreLean.WilsonLoop.levelFunctional_id_eq_of_det_ne_zero`: the same off the setting, wherever
  `D` is injective, `h` symmetric with `h D = 0` and `det Δ_F ≠ 0`.

## Implementation notes

The inverses are `Ring.inverse` (`x⁻¹ʳ`) in `Module.End ℝ _`.  The proof follows the end of the
source's proof of `S-prop:exact-decomposition`: `⟪z, S⁻¹ z⟫ = min {⟪A, Δ_F A⟫ | Q A = z}`; with
respect to `Z = ran D̄ ⊕ (ran D̄)^⊥`, `det S⁻¹` is the determinant of the block on `ran D̄`, which
is `det(D̄ᵀ S⁻¹ D̄) / det(D̄ᵀ D̄)`, times that of the Schur complement, which is the form `Δ_k` of
the level on `(ran D̄)^⊥`.  Our proof of `S-prop:exact-decomposition` itself
(`Core/ExactDecompositionProof.lean`) does not use `S`.

## References

* Supplement `S-sec:exact-decomposition`: `S-eq:linear-setting`, `S-def:level-functionals`,
  `S-prop:exact-decomposition` and its proof (`S-eq:feynman-determinant`, `S-eq:two-brackets`,
  `S-eq:schur-level`).
-/

open Function LinearMap Module Submodule
open scoped RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]

/-! ### The form in the Feynman gauge and the covariance of the average -/

/-- **The form in the Feynman gauge** `Δ_F = h + D Dᵀ` (Supplement, the proof of
`S-prop:exact-decomposition`): the form `⟪A, h A⟫ + ‖Dᵀ A‖²` (`inner_feynmanForm_self`), the
gauge directions `ran D` fixed by `‖Dᵀ A‖²`. -/
def feynmanForm (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) : X →ₗ[ℝ] X :=
  h + D ∘ₗ D.adjoint

/-- **The covariance of the average in the Feynman gauge** `S = Q Δ_F⁻¹ Qᵀ` (Supplement, the proof
of `S-prop:exact-decomposition`): the covariance of `Q A` for the Gaussian field `A` with
covariance `Δ_F⁻¹` (`feynmanForm`).  Its inverse is the form of the minima of `Δ_F` on the fibres
of `Q` (`IsLinearGaugeSetting.isLeast_inner_feynmanAverageCovariance`).  It is not the covariance
of the average of `S-eq:covariance-of-average`, which is the identity `Q D = D̄ P`, nor the
covariance of the averages of `Core/AverageCovariance.lean`. -/
def feynmanAverageCovariance (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) : Z →ₗ[ℝ] Z :=
  Q ∘ₗ (feynmanForm D h)⁻¹ʳ ∘ₗ Q.adjoint

/-- **The functional of a level in the Feynman gauge** (Supplement `S-eq:two-brackets`, the second
bracket): `-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)`, with the covariance of the average
`S = Q (h + D Dᵀ)⁻¹ Qᵀ` (`feynmanAverageCovariance`).  In the setting `S-eq:linear-setting` it
is the functional `F_k` of the level
(`IsLinearGaugeSetting.levelFunctional_eq_feynmanLevelFunctional`). -/
def feynmanLevelFunctional (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z)
    (Dbar : Ybar →ₗ[ℝ] Z) : ℝ :=
  -Real.log (LinearMap.det (feynmanAverageCovariance D h Q)) / 2 -
    Real.log (LinearMap.det (Dbar.adjoint ∘ₗ (feynmanAverageCovariance D h Q)⁻¹ʳ ∘ₗ Dbar)) / 2

/-- The form of `Δ_F`: `⟪A, Δ_F A⟫ = ⟪A, h A⟫ + ‖Dᵀ A‖²`. -/
theorem inner_feynmanForm_self (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (A : X) :
    ⟪A, feynmanForm D h A⟫ = ⟪A, h A⟫ + ‖D.adjoint A‖ ^ 2 :=
  inner_add_comp_adjoint_apply h D A

/-- `Δ_F` is positive for `h` positive. -/
theorem isPositive_feynmanForm {h : X →ₗ[ℝ] X} (hh : h.IsPositive) (D : Y →ₗ[ℝ] X) :
    (feynmanForm D h).IsPositive :=
  hh.add (isPositive_self_comp_adjoint D)

omit [FiniteDimensional ℝ Ybar] in
/-- **The form of a level without gauge directions** of a positive definite `T` is
`(Q T⁻¹ Qᵀ)⁻¹`: `⟪z, (Q T⁻¹ Qᵀ)⁻¹ z⟫ = min {⟪A, T A⟫ | Q A = z}`
(`LinearMap.IsPositive.isLeast_inner_comp_ringInverse_comp_adjoint`), for `Q` onto. -/
theorem levelForm_zero_eq_ringInverse {T : X →ₗ[ℝ] X} (hT : T.IsPositive) (hTu : IsUnit T)
    {Q : X →ₗ[ℝ] Z} (hQ : Surjective Q) :
    levelForm T Q (0 : Ybar →ₗ[ℝ] Z) = (Q ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint)⁻¹ʳ := by
  refine IsLevelForm.levelForm_eq ⟨(hT.ringInverse.conj_adjoint Q).ringInverse.isSymmetric,
    fun z ↦ ?_⟩
  have hset : {A | Q A - z ∈ range (0 : Ybar →ₗ[ℝ] Z)} = {A | Q A = z} := by
    ext A
    simp [sub_eq_zero]
  rw [levelFormValues, hset]
  exact hT.isLeast_inner_comp_ringInverse_comp_adjoint hTu hQ z

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] in
/-- **The functional of the level `0` in closed form, off the setting** (Supplement
`S-eq:two-brackets`, the first bracket, by `S-eq:feynman-determinant`): for `h` symmetric with
`h D = 0` and `D` injective, `F_0 = ½ log det Δ_F - log det(Dᵀ D)` as soon as `det Δ_F ≠ 0`,
since `det Δ_F = det(Dᵀ D) det_⊥ h` (`LinearMap.IsSymmetric.det_add_comp_adjoint`).  No
positivity of `h` is asked, so that the identity holds on a neighbourhood of a point of the
setting `S-eq:linear-setting`, where the determinants stay nonzero. -/
theorem levelFunctional_id_eq_of_det_ne_zero {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X}
    (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0) (hinj : Injective D)
    (hdet : LinearMap.det (feynmanForm D h) ≠ 0) :
    levelFunctional h LinearMap.id D =
      Real.log (LinearMap.det (feynmanForm D h)) / 2 -
        Real.log (LinearMap.det (D.adjoint ∘ₗ D)) := by
  have hd : 0 < LinearMap.det (D.adjoint ∘ₗ D) := det_adjoint_comp_self_pos hinj
  have e : LinearMap.det (feynmanForm D h) =
      LinearMap.det (D.adjoint ∘ₗ D) * LinearMap.det (h.compress (range D)ᗮ) :=
    hh.det_add_comp_adjoint hinj hD
  rw [e] at hdet ⊢
  rw [levelFunctional_id hh hD, Real.log_mul hd.ne' (right_ne_zero_of_mul hdet)]
  ring

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z}

omit [FiniteDimensional ℝ Z] in
/-- **`Δ_F` is invertible** (Supplement, the proof of `S-prop:exact-decomposition`): it is `D Dᵀ`
on `ran D`, positive there because `D` is injective, and `h` on `(ran D)^⊥`, positive there by
hypothesis.  A field with `⟪A, h A⟫ = 0` is a gauge direction `D ω`, and `Dᵀ D ω = 0` forces
`D ω = 0`. -/
theorem isUnit_feynmanForm (hS : IsLinearGaugeSetting D h Q P Dbar) : IsUnit (feynmanForm D h) :=
  isUnit_of_forall_inner_self_pos fun A hA ↦ by
    rw [inner_feynmanForm_self]
    rcases (hS.isPositive_h.inner_nonneg_right A).lt_or_eq with hpos | h0
    · exact add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
    · refine add_pos_of_nonneg_of_pos h0.le (pow_pos (norm_pos_iff.2 fun hDA ↦ hA ?_) 2)
      obtain ⟨ω, rfl⟩ := hS.mem_range_D_of_inner_eq_zero h0.symm
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_right, hDA, inner_zero_right]

/-- **The covariance of the average is invertible**: `S = Q Δ_F⁻¹ Qᵀ` with `Δ_F` positive definite
and `Q` onto (`LinearMap.IsPositive.isUnit_comp_ringInverse_comp_adjoint`). -/
theorem isUnit_feynmanAverageCovariance (hS : IsLinearGaugeSetting D h Q P Dbar) :
    IsUnit (feynmanAverageCovariance D h Q) :=
  (isPositive_feynmanForm hS.isPositive_h D).isUnit_comp_ringInverse_comp_adjoint
    hS.isUnit_feynmanForm hS.surjective_Q

/-- **The inverse of the covariance of the average is the form of the minima of `Δ_F` on the fibres
of `Q`** (Supplement, the proof of `S-prop:exact-decomposition`: "`⟪z, M z⟫ = min {⟪A, Δ_F A⟫ |
Q A = z}`", `M = S⁻¹`). -/
theorem isLeast_inner_feynmanAverageCovariance (hS : IsLinearGaugeSetting D h Q P Dbar) (z : Z) :
    IsLeast ((fun A ↦ ⟪A, feynmanForm D h A⟫) '' {A | Q A = z})
      ⟪z, (feynmanAverageCovariance D h Q)⁻¹ʳ z⟫ :=
  (isPositive_feynmanForm hS.isPositive_h D).isLeast_inner_comp_ringInverse_comp_adjoint
    hS.isUnit_feynmanForm hS.surjective_Q z

/-- **The form of a level does not change when `h` is completed to `Δ_F = h + D Dᵀ`** (Supplement
`S-eq:schur-level` and the sentence after it): the set `{A | Q A ∈ z + ran D̄}` is invariant under
`A ↦ A + D ω`, because `Q D ω = D̄ P ω`; this does not change `⟪A, h A⟫`, and the `ω` of the normal
equations makes `Dᵀ (A + D ω) = 0` (`LinearMap.exists_adjoint_apply_add_apply_eq_zero`). -/
theorem levelForm_feynmanForm (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelForm (feynmanForm D h) Q Dbar = levelForm h Q Dbar := by
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hS.isPositive_h hS.surjective_Q
  refine IsLevelForm.levelForm_eq ⟨hΔ.isSymmetric, fun z ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨A, hA, hAz⟩ := (hΔ.isLeast z).1
    obtain ⟨ω, hω⟩ := D.exists_adjoint_apply_add_apply_eq_zero A
    refine ⟨A + D ω, ?_, ?_⟩
    · have hQ : Q (A + D ω) - z = (Q A - z) + Dbar (P ω) := by
        rw [map_add, ← LinearMap.comp_apply Q D, hS.Q_comp_D, LinearMap.comp_apply]
        abel
      change Q (A + D ω) - z ∈ range Dbar
      rw [hQ]
      exact add_mem hA (mem_range_self _ _)
    · simp only at hAz ⊢
      rw [inner_feynmanForm_self, hω, norm_zero, hS.inner_add_apply, hAz]
      ring
  · rintro _ ⟨A, hA, rfl⟩
    have hle := (hΔ.isLeast z).2 ⟨A, hA, rfl⟩
    simp only at hle ⊢
    rw [inner_feynmanForm_self]
    linarith [sq_nonneg ‖D.adjoint A‖]

/-- **The form of the level is the Schur complement of the block of `S⁻¹` on `ran D̄`**
(Supplement `S-eq:schur-level`): `Δ_k` is the form of the level `0` of `S⁻¹` with the gauge
directions `ran D̄`, `⟪z, Δ_k z⟫ = min {⟪z', S⁻¹ z'⟫ | z' ∈ z + ran D̄}`.  The form of the level
without gauge directions of `Δ_F` is `S⁻¹` (`levelForm_zero_eq_ringInverse`); minimising it over
`z + ran D̄` is minimising `Δ_F` over `Q A ∈ z + ran D̄` (`levelForm_levelForm`), which gives `Δ_k`
(`levelForm_feynmanForm`). -/
theorem levelForm_ringInverse_feynmanAverageCovariance (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelForm (feynmanAverageCovariance D h Q)⁻¹ʳ LinearMap.id Dbar = levelForm h Q Dbar := by
  have hF := isPositive_feynmanForm hS.isPositive_h D
  rw [feynmanAverageCovariance,
    ← levelForm_zero_eq_ringInverse (Ybar := Ybar) hF hS.isUnit_feynmanForm hS.surjective_Q,
    _root_.CoreLean.WilsonLoop.levelForm_levelForm (Ps := 0) hF hS.surjective_Q surjective_id
      (by rw [LinearMap.comp_zero, LinearMap.comp_zero]),
    LinearMap.id_comp, hS.levelForm_feynmanForm]

/-- `S⁻¹` is positive definite. -/
theorem inner_ringInverse_feynmanAverageCovariance_pos (hS : IsLinearGaugeSetting D h Q P Dbar)
    {z : Z} (hz : z ≠ 0) : 0 < ⟪z, (feynmanAverageCovariance D h Q)⁻¹ʳ z⟫ :=
  ((isPositive_feynmanForm hS.isPositive_h D).ringInverse.conj_adjoint Q).ringInverse
    |>.inner_self_pos_of_isUnit hS.isUnit_feynmanAverageCovariance.ringInverse hz

/-- **The block determinant of `S⁻¹`** (Supplement, the proof of `S-prop:exact-decomposition`):
with respect to `Z = ran D̄ ⊕ (ran D̄)^⊥`, `det S⁻¹` is the determinant of the block on `ran D̄`,
which is `det(D̄ᵀ S⁻¹ D̄) / det(D̄ᵀ D̄)` (`LinearMap.det_adjoint_comp_comp_of_injective`), times
that of the Schur complement, the form `Δ_k` of the level on `(ran D̄)^⊥`
(`LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast`,
`levelForm_ringInverse_feynmanAverageCovariance`). -/
theorem det_ringInverse_feynmanAverageCovariance_mul (hS : IsLinearGaugeSetting D h Q P Dbar) :
    LinearMap.det (feynmanAverageCovariance D h Q)⁻¹ʳ * LinearMap.det (Dbar.adjoint ∘ₗ Dbar) =
      LinearMap.det (Dbar.adjoint ∘ₗ (feynmanAverageCovariance D h Q)⁻¹ʳ ∘ₗ Dbar) *
        LinearMap.det ((levelForm h Q Dbar).compress (range Dbar)ᗮ) := by
  set M := (feynmanAverageCovariance D h Q)⁻¹ʳ
  have hM : M.IsPositive :=
    ((isPositive_feynmanForm hS.isPositive_h D).ringInverse.conj_adjoint Q).ringInverse
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) (Q := LinearMap.id) hM surjective_id
  rw [hS.levelForm_ringInverse_feynmanAverageCovariance] at hΔ
  have hdet := hM.det_eq_det_compress_mul_det_of_isLeast (range Dbar)
    (hΔ.isSymmetric.compress _) fun w ↦ by
      rw [inner_compress]
      exact hΔ.isLeast w
  rw [hdet, det_adjoint_comp_comp_of_injective M hS.injective_Dbar]
  ring

/-- **`det_⊥ Δ_k > 0`**: the form of the level is positive definite on `(ran D̄)^⊥`. -/
theorem det_compress_orthogonal_range_levelForm_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < LinearMap.det ((levelForm h Q Dbar).compress (range Dbar)ᗮ) :=
  ((isPositive_levelForm hS.isPositive_h hS.surjective_Q).compress _).det_pos
    (isUnit_of_forall_inner_self_pos fun z hz ↦ by
      rw [inner_compress]
      exact hS.inner_levelForm_pos z z.2 fun h0 ↦ hz (Subtype.ext h0))

/-- **`det S > 0`**: the covariance of the average `S = Q Δ_F⁻¹ Qᵀ` is positive and invertible. -/
theorem det_feynmanAverageCovariance_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < LinearMap.det (feynmanAverageCovariance D h Q) :=
  ((isPositive_feynmanForm hS.isPositive_h D).ringInverse.conj_adjoint Q).det_pos
    hS.isUnit_feynmanAverageCovariance

/-- **`det(D̄ᵀ S⁻¹ D̄) > 0`**: by the block determinant
(`det_ringInverse_feynmanAverageCovariance_mul`), it is `det S⁻¹ det(D̄ᵀ D̄)` divided by the
determinant of the form of the level on `(ran D̄)^⊥`, all three positive. -/
theorem det_adjoint_comp_ringInverse_feynmanAverageCovariance_comp_pos
    (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < LinearMap.det (Dbar.adjoint ∘ₗ (feynmanAverageCovariance D h Q)⁻¹ʳ ∘ₗ Dbar) := by
  have hN := hS.det_compress_orthogonal_range_levelForm_pos
  have hpos : 0 < (LinearMap.det (feynmanAverageCovariance D h Q))⁻¹ *
      LinearMap.det (Dbar.adjoint ∘ₗ Dbar) :=
    mul_pos (inv_pos.2 hS.det_feynmanAverageCovariance_pos)
      (det_adjoint_comp_self_pos hS.injective_Dbar)
  rw [← det_ringInverse, hS.det_ringInverse_feynmanAverageCovariance_mul] at hpos
  exact pos_of_mul_pos_left hpos hN.le

/-- **The functional of a level in closed form** (Supplement `S-eq:two-brackets`, the second
bracket, and the sentence after it): in the setting `S-eq:linear-setting`,

`F_k = -½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)`,  `S = Q (h + D Dᵀ)⁻¹ Qᵀ`,

from `F_k = ½ log det_⊥ Δ_k - ½ log det(D̄ᵀ D̄)` (`levelFunctional`), the block determinant
`det_ringInverse_feynmanAverageCovariance_mul` and `det S⁻¹ = (det S)⁻¹`
(`LinearMap.det_ringInverse`). -/
theorem levelFunctional_eq_feynmanLevelFunctional (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelFunctional h Q Dbar = feynmanLevelFunctional D h Q Dbar := by
  have hSpos := hS.det_feynmanAverageCovariance_pos
  have hG : 0 < LinearMap.det (Dbar.adjoint ∘ₗ Dbar) := det_adjoint_comp_self_pos hS.injective_Dbar
  have hN := hS.det_compress_orthogonal_range_levelForm_pos
  have hB := hS.det_adjoint_comp_ringInverse_feynmanAverageCovariance_comp_pos
  have hlog := congrArg Real.log hS.det_ringInverse_feynmanAverageCovariance_mul
  rw [det_ringInverse, Real.log_mul (inv_pos.2 hSpos).ne' hG.ne', Real.log_inv,
    Real.log_mul hB.ne' hN.ne'] at hlog
  rw [levelFunctional, feynmanLevelFunctional]
  linarith

omit [FiniteDimensional ℝ Z] in
/-- **The functional of the level `0` in closed form** (Supplement `S-eq:two-brackets`, the first
bracket, by `S-eq:feynman-determinant`): `F_0 = ½ log det Δ_F - log det(Dᵀ D)`, with
`Δ_F = h + D Dᵀ`, since `det Δ_F = det(Dᵀ D) det_⊥ h`
(`LinearMap.IsSymmetric.det_add_comp_adjoint`). -/
theorem levelFunctional_id_eq (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelFunctional h LinearMap.id D =
      Real.log (LinearMap.det (feynmanForm D h)) / 2 -
        Real.log (LinearMap.det (D.adjoint ∘ₗ D)) :=
  levelFunctional_id_eq_of_det_ne_zero hS.isPositive_h.isSymmetric hS.h_comp_D hS.injective_D
    ((isPositive_feynmanForm hS.isPositive_h D).det_pos hS.isUnit_feynmanForm).ne'

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
