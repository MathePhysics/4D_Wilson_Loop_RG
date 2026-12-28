module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Spectrum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.TransverseDeterminant

/-!
# The Schur complement regularised by an operator

For an operator `M` of an inner product space `E`, a map `D : V → E` and an operator `P` of `V`,
the *regularised Schur complement* is

`M_{D,P} = M - M D (Dᵀ M D + P)⁻¹ Dᵀ M`

(`LinearMap.regularisedSchurComplement`), with `Ring.inverse`.  For `P = 0` and `D` injective it is
the Schur complement of the compression `M|_{ran D}` (`LinearMap.schurComplement`;
`LinearMap.regularisedSchurComplement_zero`); the regularisation `P` keeps it defined where `D` is
not injective, as on the coset `ℤp` of a Bloch decomposition (Supplement `S-sec:symbols`,
"Cosets"), and for `M = 1` it is the regularised projection `1 - D (Dᵀ D + P)⁻¹ Dᵀ` onto the
orthogonal complement of the range of `D`.

Over `ℝ`, for symmetric `M` and `P` with `Γ = Dᵀ M D + P` invertible, its quadratic form is a sum
of two terms (`LinearMap.inner_regularisedSchurComplement_apply_self`):

`⟪g, M_{D,P} g⟫ = ⟪g - D h, M (g - D h)⟫ + ⟪h, P h⟫`,  `h = Γ⁻¹ Dᵀ M g`,

so it is positive when `M` and `P` are (`LinearMap.IsPositive.regularisedSchurComplement`), and
for `M` positive definite a vector `g` with `⟪g, M_{D,P} g⟫ = 0` lies in the range of `D`
(`LinearMap.mem_range_of_inner_regularisedSchurComplement_apply_self_eq_zero`).  An operator
`(1 - Q) X (1 - Q) + Q` with `X` positive and `Q = D c Dᵀ`, `c` positive definite, is invertible
where no nonzero vector of the kernel of `Dᵀ` is isotropic for `X`
(`LinearMap.IsPositive.isUnit_comp_comp_add_comp_comp_adjoint`).  These are the operators of the
representative `S-eq:top-split` of the functional of the top level at `U = 1`
(`Core/LevelTopSplit.lean`).

## Main definitions

* `LinearMap.regularisedSchurComplement M D P`: `M - M D (Dᵀ M D + P)⁻¹ Dᵀ M`.

## Main statements

* `LinearMap.regularisedSchurComplement_zero`: for `D` injective and `P = 0`, the Schur complement
  of `M|_{ran D}`.
* `LinearMap.inner_regularisedSchurComplement_apply_self`: its quadratic form.
* `LinearMap.IsPositive.regularisedSchurComplement`: it is positive for `M`, `P` positive.
* `LinearMap.IsPositive.isUnit_comp_comp_add_comp_comp_adjoint`: `(1 - Q) X (1 - Q) + Q` is
  invertible.

## Implementation notes

A Mathlib candidate, with `SchurComplementOperator.lean`, for
`Mathlib/Analysis/InnerProductSpace/Positive.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:top-level` (a),
  `S-eq:top-split`.
-/

@[expose] public section

open Function Module Submodule
open scoped InnerProductSpace Ring

namespace LinearMap

section RCLike

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The Schur complement of `M|_{ran D}` regularised by `P`**:
`M - M D (Dᵀ M D + P)⁻¹ Dᵀ M`, with `Ring.inverse`.  For `D` injective and `P = 0` it is the Schur
complement `M.schurComplement (range D)` (`regularisedSchurComplement_zero`); for `M = 1` it is the
regularised projection `1 - D (Dᵀ D + P)⁻¹ Dᵀ`. -/
noncomputable def regularisedSchurComplement (M : E →ₗ[𝕜] E) (D : V →ₗ[𝕜] E) (P : V →ₗ[𝕜] V) :
    E →ₗ[𝕜] E :=
  M - M ∘ₗ D ∘ₗ Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) ∘ₗ D.adjoint ∘ₗ M

theorem regularisedSchurComplement_apply (M : E →ₗ[𝕜] E) (D : V →ₗ[𝕜] E) (P : V →ₗ[𝕜] V)
    (g : E) : regularisedSchurComplement M D P g =
      M g - M (D (Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g)))) :=
  rfl

/-- **Without regularisation, on the range of an injective map**, the regularised Schur complement
is the Schur complement of `M|_{ran D}` (`schurComplement_range_of_injective`). -/
theorem regularisedSchurComplement_zero (M : E →ₗ[𝕜] E) {D : V →ₗ[𝕜] E} (hD : Injective D) :
    regularisedSchurComplement M D 0 = M.schurComplement (range D) := by
  rw [regularisedSchurComplement, add_zero, schurComplement_range_of_injective M hD]

/-- **The Schur complement of the identity on `K` is the projection onto `Kᗮ`**:
`1 - ι_K ι_Kᵀ = P_{Kᗮ}`. -/
theorem schurComplement_one (K : Submodule 𝕜 E) :
    (1 : E →ₗ[𝕜] E).schurComplement K = (Kᗮ.starProjection : E →ₗ[𝕜] E) := by
  have hc : (1 : E →ₗ[𝕜] E).compress K = 1 := by
    ext x
    simp [compress_apply]
  ext x
  rw [schurComplement_apply, hc, Ring.inverse_one]
  change x - ((K.subtype.adjoint x : K) : E) = Kᗮ.starProjection x
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_apply,
    Submodule.adjoint_subtype]
  rfl

/-- **The regularised Schur complement of the identity** is the regularised projection
`1 - D (Dᵀ D + P)⁻¹ Dᵀ`. -/
theorem regularisedSchurComplement_one (D : V →ₗ[𝕜] E) (P : V →ₗ[𝕜] V) :
    regularisedSchurComplement 1 D P = 1 - D ∘ₗ Ring.inverse (D.adjoint ∘ₗ D + P) ∘ₗ D.adjoint :=
  rfl

/-- **The regularised projection of an injective map without regularisation** is the orthogonal
projection onto the orthogonal complement of its range. -/
theorem regularisedSchurComplement_one_zero {D : V →ₗ[𝕜] E} (hD : Injective D) :
    regularisedSchurComplement 1 D 0 = ((range D)ᗮ.starProjection : E →ₗ[𝕜] E) := by
  rw [regularisedSchurComplement_zero 1 hD, schurComplement_one]

end RCLike

section Real

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : E →ₗ[ℝ] E} {D : V →ₗ[ℝ] E} {P : V →ₗ[ℝ] V}

/-- **The regularised Schur complement of symmetric operators is symmetric**: `M D Γ⁻¹ Dᵀ M` is
the congruence of the symmetric `Γ⁻¹` by `M D` (`LinearMap.IsSymmetric.ringInverse`). -/
theorem IsSymmetric.regularisedSchurComplement (hM : M.IsSymmetric) (hP : P.IsSymmetric) :
    (regularisedSchurComplement M D P).IsSymmetric := by
  have hΓ : (D.adjoint ∘ₗ M ∘ₗ D + P).IsSymmetric := by
    have h := (hM.conj_adjoint D.adjoint).add hP
    rwa [adjoint_adjoint] at h
  have h := hΓ.ringInverse.conj_adjoint (M ∘ₗ D)
  rw [adjoint_comp, hM.adjoint_eq] at h
  refine hM.sub ?_
  simpa only [LinearMap.comp_assoc] using h

/-- **The quadratic form of the regularised Schur complement**: for a symmetric `M` with
`Γ = Dᵀ M D + P` invertible, `⟪g, M_{D,P} g⟫ = ⟪g - D h, M (g - D h)⟫ + ⟪h, P h⟫` with
`h = Γ⁻¹ Dᵀ M g`.  Both sides are `⟪g, M g⟫ - ⟪h, Γ h⟫`. -/
theorem inner_regularisedSchurComplement_apply_self (hM : M.IsSymmetric)
    (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P)) (g : E) :
    ⟪g, regularisedSchurComplement M D P g⟫_ℝ =
      ⟪g - D (Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g))),
          M (g - D (Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g))))⟫_ℝ +
        ⟪Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g)),
          P (Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g)))⟫_ℝ := by
  set Γ := D.adjoint ∘ₗ M ∘ₗ D + P
  set h := Ring.inverse Γ (D.adjoint (M g))
  have hΓh : Γ h = D.adjoint (M g) := by
    simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel Γ hu) (D.adjoint (M g))
  have h1 : ⟪h, Γ h⟫_ℝ = ⟪D h, M (D h)⟫_ℝ + ⟪h, P h⟫_ℝ := by
    simp [Γ, inner_add_right, ← adjoint_inner_right]
  have h2 : ⟪h, Γ h⟫_ℝ = ⟪g, M (D h)⟫_ℝ := by
    rw [hΓh, adjoint_inner_right, real_inner_comm, ← hM]
  have h3 : ⟪D h, M g⟫_ℝ = ⟪g, M (D h)⟫_ℝ := by
    rw [real_inner_comm, ← hM, real_inner_comm]
  rw [regularisedSchurComplement_apply, inner_sub_right]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  linarith

/-- **The regularised Schur complement of positive operators is positive**
(`inner_regularisedSchurComplement_apply_self`; where `Dᵀ M D + P` is not invertible it is
`M`). -/
theorem IsPositive.regularisedSchurComplement (hM : M.IsPositive) (hP : P.IsPositive) :
    (regularisedSchurComplement M D P).IsPositive := by
  refine ⟨hM.isSymmetric.regularisedSchurComplement hP.isSymmetric, fun g ↦ ?_⟩
  rw [RCLike.re_to_real, real_inner_comm]
  by_cases hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P)
  · rw [inner_regularisedSchurComplement_apply_self hM.isSymmetric hu]
    exact add_nonneg (hM.inner_nonneg_right _) (hP.inner_nonneg_right _)
  · rw [regularisedSchurComplement_apply, Ring.inverse_non_unit _ hu]
    simpa using hM.inner_nonneg_right g

/-- **The isotropic vectors of the regularised Schur complement lie in the range of `D`**, for
`M` positive definite and `P` positive with `Dᵀ M D + P` invertible: if `⟪g, M_{D,P} g⟫ = 0`,
then `g = D h` (`inner_regularisedSchurComplement_apply_self`). -/
theorem mem_range_of_inner_regularisedSchurComplement_apply_self_eq_zero (hM : M.IsPositive)
    (hMu : IsUnit M) (hP : P.IsPositive) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P)) {g : E}
    (hg : ⟪g, regularisedSchurComplement M D P g⟫_ℝ = 0) : g ∈ range D := by
  rw [inner_regularisedSchurComplement_apply_self hM.isSymmetric hu] at hg
  set h := Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D + P) (D.adjoint (M g))
  have h0 : ⟪g - D h, M (g - D h)⟫_ℝ = 0 :=
    le_antisymm (by linarith [hP.inner_nonneg_right h]) (hM.inner_nonneg_right _)
  by_contra hne
  refine (hM.inner_self_pos_of_isUnit hMu ?_).ne' h0
  rw [sub_ne_zero]
  exact fun hgD ↦ hne (hgD ▸ mem_range_self D h)

/-- **The isotropic vectors of the regularised Schur complement in the kernel of `Dᵀ` vanish**,
for `M` positive definite and `P` positive with `Dᵀ M D + P` invertible: such a vector lies in
the range of `D` (`mem_range_of_inner_regularisedSchurComplement_apply_self_eq_zero`), which is
orthogonal to the kernel of `Dᵀ`. -/
theorem eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero (hM : M.IsPositive)
    (hMu : IsUnit M) (hP : P.IsPositive) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P)) {g : E}
    (hg : D.adjoint g = 0) (h0 : ⟪g, regularisedSchurComplement M D P g⟫_ℝ = 0) : g = 0 := by
  obtain ⟨h, rfl⟩ := mem_range_of_inner_regularisedSchurComplement_apply_self_eq_zero hM hMu hP
    hu h0
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_right, hg, inner_zero_right]

/-- **The isotropic vectors of the regularised projection `1 - D (Dᵀ D + P)⁻¹ Dᵀ` in the kernel of
`Dᵀ` vanish**, for `P` positive with `Dᵀ D + P` invertible
(`eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero` for `M = 1`). -/
theorem eq_zero_of_inner_regularisedSchurComplement_one_apply_self_eq_zero (hP : P.IsPositive)
    (hu : IsUnit (D.adjoint ∘ₗ D + P)) {g : E} (hg : D.adjoint g = 0)
    (h0 : ⟪g, regularisedSchurComplement 1 D P g⟫_ℝ = 0) : g = 0 :=
  eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero isPositive_one isUnit_one hP hu
    hg h0

/-- **`(1 - Q) X (1 - Q) + Q` is invertible**, for `X` positive and `Q = D c Dᵀ` with `c` positive
definite, where no nonzero vector of the kernel of `Dᵀ` is isotropic for `X`:
`⟪f, ((1 - Q) X (1 - Q) + Q) f⟫ = ⟪(1 - Q) f, X (1 - Q) f⟫ + ⟪Dᵀ f, c Dᵀ f⟫`, and if both terms
vanish then `Dᵀ f = 0`, so `Q f = 0` and `⟪f, X f⟫ = 0`.  With `X` the form of a level and
`1 - Q` the regularised projection onto the transverse fields, these are the operators of the
representative `S-eq:top-split` at `U = 1`. -/
theorem IsPositive.isUnit_comp_comp_add_comp_comp_adjoint {X : E →ₗ[ℝ] E} (hX : X.IsPositive)
    {c : V →ₗ[ℝ] V} (hc : c.IsPositive) (hcu : IsUnit c)
    (hXD : ∀ g, D.adjoint g = 0 → ⟪g, X g⟫_ℝ = 0 → g = 0) :
    IsUnit ((1 - D ∘ₗ c ∘ₗ D.adjoint) ∘ₗ X ∘ₗ (1 - D ∘ₗ c ∘ₗ D.adjoint) +
      D ∘ₗ c ∘ₗ D.adjoint) := by
  set Q := D ∘ₗ c ∘ₗ D.adjoint
  have hQ : (1 - Q).IsSymmetric := IsSymmetric.sub (fun _ _ ↦ rfl) (hc.isSymmetric.conj_adjoint D)
  refine isUnit_of_forall_inner_self_pos fun f hf ↦ ?_
  have h : ⟪f, ((1 - Q) ∘ₗ X ∘ₗ (1 - Q) + Q : E →ₗ[ℝ] E) f⟫_ℝ =
      ⟪(1 - Q) f, X ((1 - Q) f)⟫_ℝ + ⟪D.adjoint f, c (D.adjoint f)⟫_ℝ := by
    rw [LinearMap.add_apply, inner_add_right, LinearMap.comp_apply, LinearMap.comp_apply, ← hQ]
    change _ + ⟪f, D (c (D.adjoint f))⟫_ℝ = _
    rw [← adjoint_inner_left D]
  rw [h]
  have ha := hX.inner_nonneg_right ((1 - Q) f)
  have hb := hc.inner_nonneg_right (D.adjoint f)
  refine (add_nonneg ha hb).lt_of_ne fun h0 ↦ hf ?_
  have hD : D.adjoint f = 0 := by
    by_contra hne
    exact (hc.inner_self_pos_of_isUnit hcu hne).ne' (by linarith)
  have hQf : (1 - Q) f = f := by
    simp [Q, hD]
  refine hXD f hD ?_
  rw [← hQf]
  linarith

end Real

end LinearMap
