module

public import CoreLean.WilsonLoop.Core.ConditionedTerm
public import CoreLean.WilsonLoop.Core.GaussianConditioningPi

/-!
# The operators of the background and the conditioned integral — `lem:fluctuation-identity`(i)

At `s = (1, …, 1)` the operators of the conditioning are those of the background (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:fluctuation-identity`(i), from
`lem:walk-expansion-parameters`(iii)): `Q(1)` is the restriction of `Γ` to the fields on `S₀` and
the source is `v(X) = 1_{S₀} Γ 1_{S₁} T X`.  These are the data of `lem:gaussian-conditioning` for
the fields on `S₀` and on `S₁`
(`ProbabilityTheory.integral_comp_restrict_gaussianOfForm_eq_integral_stdGaussian`,
`Core/GaussianConditioningPi.lean`), so that the conditioned integral `f` of
`def:fluctuation-activities`(iv) is the integral against the Gaussian measure `μ_𝖢`.

## Main definitions

* `ConditioningOperators.IsBackgroundAt`: the operators are those of the background: `Γ(s)` and
  `Γ₀(s)` pair real fields through the polar form of a quadratic form `Γ` on the real fields, and
  `T(s)` maps them to real fields through a map `Tr` with `Tr Trᵀ = Γ⁻¹`
  (`lem:walk-expansion-parameters`(iii) at `s = (1, …, 1)`).

## Main statements

* `ConditioningOperators.IsBackgroundAt.gammaForm_eq_complexForm`, `IsBackgroundAt.condForm_eq`,
  `IsBackgroundAt.source_ofLp_eq`: at the background `Γ₀(1)` and `Q(1)` are the restriction of
  `Γ` to the fields on `S₀`, and the source is `v(X) = 1_{S₀} Γ 1_{S₁} Tr X`.
* `ConditioningOperators.IsBackgroundAt.condIntegral_eq_integral`: **at the background the
  conditioned integral is the Gaussian integral**, `f[Φ] = ∫ Φ(A|_{S₀}) dμ_C(A)`, for every bounded
  measurable `Φ` of the fields on `S₀` (the Core, the proof of `lem:fluctuation-identity`(i));
  `IsBackgroundAt.condIntegral_mk_zero_eq_integral`: with a real mean `μ₀`,
  `f[Φ] = ∫ Φ(A|_{S₀} - μ₀) dμ_C(A)`.
* `FibrePairing.restrictBonds_fieldIncl`, `FibrePairing.fieldPairing_restrictBonds`: the projection
  `1_{S'}` on the real fields, and against a real field which vanishes off `S'`.

## Implementation notes

* **The background** is a named Prop (`IsBackgroundAt`) on the operators at `s = (1, …, 1)`,
  owed by the walk families of a step (`lem:background-admissible`, `lem:walk-expansion-parameters`
  (iii), `lem:real-walk-families`(ii)).  It pairs the complex values through the pairing of the
  fibre directly, and the Prop does not ask the pairing to be the inner product of `F`.  The
  Core's operators meet it only when it is: `T(1) = Γ^{-1/2}` is formed with the pairing
  `⟨A, A'⟩ = Σ_b tr A(b) A'(b)` (`invSqrt_fieldIncl`), while `Tr Trᵀ = Γ⁻¹` (`norm_comp_sq`) and
  `μ₀` are formed with the inner product of `F`; so the discharge of `IsBackgroundAt` by the walk
  families needs `c.pair (c.incl a) (c.incl b) = ⟪a, b⟫` for all `a b : F`.
* The conditioning identity holds for any positive definite `Γ` and any square root `Tr` of its
  inverse, so that other quadruples than the background (the case (b) of `lem:activity-term`, the
  mean integral of `prop:mean-integral`) can identify their own forms and sources with its data,
  as `IsBackgroundAt.condForm_eq` and `IsBackgroundAt.source_ofLp_eq` do here.

## References

* Core, `lem:fluctuation-identity`(i) and its proof, `lem:gaussian-conditioning`,
  `def:fluctuation-activities`(iii),(iv), `def:data-mean`(ii), `lem:walk-expansion-parameters`(iii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The projections `1_{S'}` and the pairing -/

namespace FibrePairing

variable {T F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] (c : FibrePairing F W)

/-- **`1_{S'}` of a real field is the real field `1_{S'} A`**: the projection `restrictBonds` on
the functions on `S'` commutes with the inclusion of the real fields. -/
theorem restrictBonds_fieldIncl (S' : Finset T) (A : T → F) :
    restrictBonds ℂ W S' (c.fieldIncl A) = c.fieldIncl (restrictBonds ℝ F S' A) := by
  classical
  ext b
  by_cases hb : b ∈ S' <;> simp [hb]

variable [Fintype T]

/-- **The pairing with a real field which vanishes off `S'` reads the functions on `S'` only**:
`⟨A, 1_{S'} μ⟩ = ⟨A, μ⟩`. -/
theorem fieldPairing_restrictBonds {S' : Finset T} {A : T → F} (hA : ∀ b ∉ S', A b = 0)
    (μ : T → W) : c.fieldPairing A (restrictBonds ℂ W S' μ) = c.fieldPairing A μ := by
  classical
  simp only [fieldPairing_apply, restrictBonds_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ S' <;> simp [hb, hA]

end FibrePairing

/-! ### The operators of the background -/

namespace ConditioningOperators

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The operators of the background** (Core, the proof of `lem:fluctuation-identity`(i), from
`lem:walk-expansion-parameters`(iii) at `s = (1, …, 1)`): for a quadratic form `Γ` on the real
fields (the Core's `Γ`, with `𝖢 = Γ⁻¹`), the bonds `S₀` and a real linear map `Tr` from the
Euclidean fields (the Core's `T = Γ^{-1/2}` on the real fields),

* `Γ(s)` is `Γ` on the real fields: `⟨A, Γ(s) Y⟩ = Γ(A, Y)`, the polar form of `Γ`;
* `Γ₀(s)` is the restriction of `Γ` to the fields on `S₀`;
* `T(s)` maps the real fields to the real fields as `Tr` does, and `Tr Trᵀ = Γ⁻¹`, in the form of
  `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian`.

The Prop does not ask the pairing `c` to be the inner product of `F`, but the Core's operators
meet it only when `c.pair (c.incl a) (c.incl b) = ⟪a, b⟫`: `T(1) = Γ^{-1/2}` is formed with the
pairing (`invSqrt_fieldIncl`), `Tr Trᵀ = Γ⁻¹` with the inner product of `F` (`norm_comp_sq`). -/
structure IsBackgroundAt (O : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)
    (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) : Prop where
  /-- `Γ(s) = Γ` on the real fields. -/
  fieldPairing_gamma : ∀ A Y : T → F,
    c.fieldPairing A (O.gamma (c.fieldIncl Y)) = (QuadraticMap.associated Γ A Y : ℂ)
  /-- `Γ₀(s)` is the restriction of `Γ` to the fields on `S₀`. -/
  gammaForm_eq : ∀ A A' : S₀ → F,
    O.gammaForm c S₀ A A' = (QuadraticMap.associated Γ (extendByZero ℝ F (↑) A)
      (extendByZero ℝ F (↑) A') : ℂ)
  /-- `T(s)` maps the real fields to the real fields as `Tr` does. -/
  invSqrt_fieldIncl : ∀ X, O.invSqrt (c.fieldIncl (WithLp.ofLp X)) = c.fieldIncl (Tr X)
  /-- `Tr Trᵀ = Γ⁻¹`. -/
  norm_comp_sq : ∀ ℓ : StrongDual ℝ (T → F), ‖ℓ ∘L Tr‖ ^ 2 = Γ.invBilinDual ℓ ℓ

namespace IsBackgroundAt

variable {O : ConditioningOperators T W} {c : FibrePairing F W} {S₀ : Finset T}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

omit [DecidableEq T] in
/-- **At the background `Γ₀(s)` is the restriction of `Γ` to the fields on `S₀`**,
`⟨A, Γ₀(s) A'⟩ = (Γ ∘ ι)^c(A, A')`, `ι` the extension by zero. -/
theorem gammaForm_eq_complexForm (hO : O.IsBackgroundAt c S₀ Γ Tr) :
    O.gammaForm c S₀ =
      (Γ.comp (extendByZero ℝ F ((↑) : S₀ → T) : (S₀ → F) →ₗ[ℝ] T → F)).complexForm := by
  ext A A'
  rw [hO.gammaForm_eq, QuadraticMap.complexForm_apply, QuadraticMap.associated_comp]
  rfl

omit [DecidableEq T] in
/-- **At the background `Q(s)` is the restriction of `Γ` to the fields on `S₀`**,
`Q(s) = Γ₀₀ = (Γ ∘ ι)^c`, `ι` the extension by zero (Core, the proof of
`lem:fluctuation-identity`(i): `Q(s) = Γ₀(s) = Γ_{S₀}`). -/
theorem condForm_eq (hO : O.IsBackgroundAt c S₀ Γ Tr) :
    O.condForm c S₀ =
      (Γ.comp (extendByZero ℝ F ((↑) : S₀ → T) : (S₀ → F) →ₗ[ℝ] T → F)).complexForm := by
  rw [condForm, hO.gammaForm_eq_complexForm, (QuadraticMap.isSymmForm_complexForm _).symmPart_eq]

/-- **At the background the source is `v(X) = 1_{S₀} Γ 1_{S₁} T X`** read through `Γ`: the
functional `A ↦ Γ(ι A, 1_{S₁} Tr X)` on the fields on `S₀`, `1_{S₁} Y = S₀ᶜ.piecewise Y 0` (Core,
the proof of `lem:fluctuation-identity`(i): `Γ₁₂(TX)₂ = 1_{S₀}Γ1_{S₁}TX = v((1, …, 1); X)`). -/
theorem source_ofLp_eq (hO : O.IsBackgroundAt c S₀ Γ Tr) (X : PiLp 2 fun _ : T ↦ F) :
    O.source c S₀ (WithLp.ofLp X) =
      Γ.complexForm.flip (S₀ᶜ.piecewise (Tr X) 0) ∘L extendByZero ℝ F (↑) := by
  ext A
  rw [source_apply, sourceVec_apply, c.fieldPairing_restrictBonds, hO.invSqrt_fieldIncl,
    c.restrictBonds_fieldIncl, restrictBonds_eq_piecewise, hO.fieldPairing_gamma]
  · rfl
  · exact fun b hb ↦ by simp [hb]

variable [MeasurableSpace F] [BorelSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G]

/-- **At the background the conditioned integral is the Gaussian integral** (Core, the proof of
`lem:fluctuation-identity`(i), by `lem:gaussian-conditioning`): for the operators of the
background of a positive definite form `Γ` and a bounded a.e. strongly measurable `Φ` of the
fields on `S₀`, `f[Φ] = ∫ 𝖦(X) dμ₀(X) = ∫ Φ(A|_{S₀}) dμ_C(A)`, `μ_C` the Gaussian measure of
covariance `C = Γ⁻¹`. -/
theorem condIntegral_eq_integral (hO : O.IsBackgroundAt c S₀ Γ Tr) (hΓ : Γ.PosDef)
    {Φ : (S₀ → F) → G} (hΦm : AEStronglyMeasurable Φ volume) {B : ℝ} (hΦB : ∀ x, ‖Φ x‖ ≤ B) :
    O.condIntegral c S₀ 0 Φ = ∫ A, Φ (S₀.restrict A) ∂gaussianOfForm Γ := by
  rw [integral_comp_restrict_gaussianOfForm_eq_integral_stdGaussian S₀ volume hΓ hO.norm_comp_sq
    hΦm hΦB, condIntegral_def]
  simp_rw [condTerm_zero, hO.condForm_eq, hO.source_ofLp_eq]

/-- **At the background, with a real mean `μ₀`, the conditioned integral is the Gaussian integral
of the translate** (Core, the proofs of `lem:data-mean`(ii) and `lem:fluctuation-identity`(i)):
`f[Φ] = ∫ Φ(A|_{S₀} - μ₀) dμ_C(A)` for the mean `ã₀ = μ₀ + i0` (`def:data-mean`(ii)). -/
theorem condIntegral_mk_zero_eq_integral (hO : O.IsBackgroundAt c S₀ Γ Tr) (hΓ : Γ.PosDef)
    (μ : S₀ → F) {Φ : (S₀ → F) → G} (hΦm : AEStronglyMeasurable Φ volume) {B : ℝ}
    (hΦB : ∀ x, ‖Φ x‖ ≤ B) :
    O.condIntegral c S₀ (μ, 0) Φ = ∫ A, Φ (S₀.restrict A - μ) ∂gaussianOfForm Γ := by
  have hι : Function.Injective
      (extendByZero ℝ F ((↑) : S₀ → T) : (S₀ → F) →ₗ[ℝ] T → F) :=
    Function.extend_injective Subtype.val_injective (0 : T → F)
  have hQ : O.condForm c S₀ ∈ complexGaussianForms (S₀ → F) := by
    rw [hO.condForm_eq]
    exact (hΓ.comp_of_injective hι).complexForm_mem_complexGaussianForms
  have h : ∀ X, O.condTerm c S₀ (μ, 0) Φ X = O.condTerm c S₀ 0 (fun A ↦ Φ (A - μ)) X :=
    fun X ↦ O.condTerm_mean c S₀ hQ (μ, 0) Φ X
  simp_rw [condIntegral_def, h, ← condIntegral_def]
  exact hO.condIntegral_eq_integral hΓ
    (hΦm.comp_measurePreserving (measurePreserving_sub_right volume μ)) fun x ↦ hΦB _

end IsBackgroundAt

end ConditioningOperators

end CoreLean.WilsonLoop
