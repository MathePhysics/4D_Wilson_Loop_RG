module

public import CoreLean.WilsonLoop.Core.BoundaryChangeProp
public import CoreLean.WilsonLoop.Core.ChangeTerms
public import CoreLean.WilsonLoop.Core.StepTermIntegrand

@[expose] public section

/-! # The exponent of a term after the step

Core, `lem:step-term`, `eq:step-exponent`, "The outer weight" and "The inner integral": the Gaussian weight of the outer field and the Jacobian of the change of
variables are the product of the weights of the components at the outer variable and an exponential (`lem:change-terms`(iii)); with the inner integral in the form
of an exponential (`prop:inner-background`) the integrand of the new term is the product of these weights, the tests, and the exponential of `𝒩`.

* `HistoryTests.BoundaryChangeStep.outerVariable`: the outer variable extended by zero.
* `HistoryTests.BoundaryChangeStep.outerTests`: the outer factor of a region without the Jacobian.
* `HistoryTests.BoundaryChangeStep.changeExponent`: the exponent `𝔕(A^out) + 𝔚(A', 𝐇) + ∑_b 𝗃_b(A'(b), 𝐇(b))`.
* `exists_outerFactor_mul_exp_eq`: the outer weight.
* `exists_outerFactor_smul_eq`: the term of a region with its exponent, at an outer variable. -/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The outer variable of a step, extended by zero to the bonds of the step. -/
abbrev outerVariable (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : S.unitBonds → LieSpace S.P.hG :=
  extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout

/-- **The outer factor of a region without the Jacobian**: the tests of the outer variable and the condition on the outer field. -/
def outerTests (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  S.regionChangeWeight t t' (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ (C.fluctOnBonds n hk _ Aout) *
    (fluctDomain S.P.hG S.g r).indicator 1 (S.outerField Λ Aout)

theorem regionOuterFactor_eq (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionOuterFactor Λ t t' X R r Aout = |(fderiv ℝ S.change (S.outerVariable Λ Aout)).det| * S.outerTests Λ t t' X R r Aout := by
  unfold regionOuterFactor outerTests
  rw [mul_assoc]

/-- The form of the outer weight on the fields on all the bonds of the step (`unitOuterForm`); at a field extended by zero it is `S.outerForm Λ`. -/
def totalOuterForm [NeZero N] : QuadraticForm ℝ (S.unitBonds → LieSpace S.P.hG) := unitOuterForm S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ)

/-- The outer form at the outer field is the form at the image of the outer variable. -/
theorem outerForm_outerField [NeZero N] {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.outerForm Λ (S.outerField Λ Aout) = S.totalOuterForm Λ (S.change (S.outerVariable Λ Aout)) := by
  have h : ∀ A, S.outerForm Λ A = S.totalOuterForm Λ (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) := fun A => by
    unfold totalOuterForm
    rw [outerForm_apply]
  exact (h _).trans (congrArg (S.totalOuterForm Λ) (S.change_extendFluct_outer hΛ Aout).symm)

/-- **The terms of the exponent which the change of variables creates** (Core, `eq:step-exponent`): `𝔕(A^out) + 𝔚(A', 𝐇^{(n)}) + ∑_b 𝗃_b(A'(b), 𝐇^{(n)}(b))`,
for the forms `𝔨` of the components of a partition `c` of the bonds. -/
def changeExponent [NeZero N] {κ : Type} [Fintype κ] (c : S.unitBonds → κ) (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace S.P.hG))
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  weightRemainder c (S.totalOuterForm Λ) 𝔨 (S.change (S.outerVariable Λ Aout)) +
    weightChange c 𝔨 (S.outerVariable Λ Aout) (S.change (S.outerVariable Λ Aout)) +
      ∑ b, boundaryJacobianTerm S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
        (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) b
          (S.outerVariable Λ Aout b)

/-- The weights of the components at the outer variable. -/
def componentWeights {κ : Type} [Fintype κ] (c : S.unitBonds → κ) (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace S.P.hG))
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  ∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict (S.outerVariable Λ Aout)))

end HistoryTests.BoundaryChangeStep

open HistoryTests

/-- **The outer weight** (Core, the proof of `lem:step-term`, "The outer weight"; `lem:change-terms`(iii)): there is an absolute constant `K` such that at a step
with `0 < ϑ_n ≤ 1/64` and `K‖𝐇^{(n)}(b)‖ ≤ ϑ_n` on `𝖲`, and at an outer variable in `𝒜'_out`, the outer factor times the Gaussian weight of the outer field is
the product of the tests, of the weights of the components at the outer variable, and of the exponential of `changeExponent`. -/
theorem exists_outerFactor_mul_exp_eq :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ}
      {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx}
      (_ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {κ : Type} [Fintype κ] (c : S.unitBonds → κ)
      (𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace S.P.hG)) (_ : 0 < S.g) (_ : 0 < (H.ϑ n).toReal) (_ : (H.ϑ n).toReal ≤ 1 / 64)
      (_ : ∀ b ∈ S.boundaryBonds, K * ‖val (S.boundaryField b)‖ ≤ (H.ϑ n).toReal) (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ)
      {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (_ : Aout ∈ S.outerPreDomain Λ),
      S.regionOuterFactor Λ t t' X R r Aout * Real.exp (-S.outerForm Λ (S.outerField Λ Aout) / 2) =
        S.outerTests Λ t t' X R r Aout * S.componentWeights Λ c 𝔨 Aout * Real.exp (S.changeExponent Λ c 𝔨 Aout) := by
  obtain ⟨K, hK, h⟩ := exists_exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq.{0, 0}
  refine ⟨K, hK, ?_⟩
  intro N _ G _ C H eM₁ R₂ n ℓ hk σ S Λ hΛ κ _ c 𝔨 hg hϑ hϑ1 hH t t' X R r Aout hA
  have hch : S.change = boundaryChange S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
    (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) := rfl
  have h1 : ∀ Ψ : (S.unitBonds → LieSpace S.P.hG) → S.unitBonds → LieSpace S.P.hG,
      Ψ = boundaryChange S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
        (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) →
      Real.exp (-2⁻¹ * S.totalOuterForm Λ (Ψ (S.outerVariable Λ Aout))) *
          |(fderiv ℝ Ψ (S.outerVariable Λ Aout)).det| =
        (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict (S.outerVariable Λ Aout)))) *
          Real.exp (weightRemainder c (S.totalOuterForm Λ) 𝔨 (Ψ (S.outerVariable Λ Aout)) +
            weightChange c 𝔨 (S.outerVariable Λ Aout) (Ψ (S.outerVariable Λ Aout)) +
              ∑ b, boundaryJacobianTerm S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
                (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) b
                  (S.outerVariable Λ Aout b)) := by
    rintro _ rfl
    exact (h c (S.totalOuterForm Λ) 𝔨 hg hϑ hϑ1
    (Sb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds) (Tb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region))
    (H := fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) (A := S.outerVariable Λ Aout) (fun b hb => hH _ hb)
    (fun b => hA.1 b)).2
  have h3 : Real.exp (-2⁻¹ * S.totalOuterForm Λ (S.change (S.outerVariable Λ Aout))) *
      |(fderiv ℝ S.change (S.outerVariable Λ Aout)).det| = S.componentWeights Λ c 𝔨 Aout * Real.exp (S.changeExponent Λ c 𝔨 Aout) :=
    h1 S.change hch
  rw [S.regionOuterFactor_eq, S.outerForm_outerField hΛ, show ∀ q : ℝ, -q / 2 = -2⁻¹ * q from fun q => by ring, mul_right_comm, mul_comm |_|, h3]
  ring

/-- **The term of a region with its exponent** at an outer variable (Core, `eq:step-term` and `eq:step-exponent`): where the inner integral is the exponential of
`𝒥` (`prop:inner-background`), the function under the integral over the outer variable of the term of a region (`regionInnerTerm`) is the product of the tests,
of the weights of the components at the outer variable, and of the exponential of
`𝒲(U_{n+1}) − E + 𝒥 + 𝔕(A^out) + 𝔚(A', 𝐇^{(n)}) + ∑_b 𝗃_b(A'(b), 𝐇^{(n)}(b))`. -/
theorem exists_outerFactor_smul_eq :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ}
      {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} (t' : ℝ≥0∞)
      {Λ : Finset (C.r (n + 1) hk).Idx} (_ : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R) {t : CoreTerm C G n}
      {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
      {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier} {κ : Type} [Fintype κ]
      (c₀ : (T.fibreStep (.ofCascade Ω R Λ) w Vout).unitBonds → κ)
      (𝔨 : ∀ X, QuadraticForm ℝ (c₀ ⁻¹' {X} → LieSpace (T.fibreStep (.ofCascade Ω R Λ) w Vout).P.hG))
      (_ : 0 < (T.fibreStep (.ofCascade Ω R Λ) w Vout).g) (_ : 0 < (H.ϑ n).toReal) (_ : (H.ϑ n).toReal ≤ 1 / 64)
      (_ : ∀ b ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).boundaryBonds,
        K₁ * ‖val ((T.fibreStep (.ofCascade Ω R Λ) w Vout).boundaryField b)‖ ≤ (H.ϑ n).toReal)
      {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG} (_ : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ)
      {𝒥 : ℂ}
      (_ : (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerTests Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout ≠ 0 →
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).innerIntegral Λ (H.ϑ n) ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerExponent t c D x)
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) = Complex.exp 𝒥),
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
          ((T.zetaTestWeight (.ofCascade Ω R Λ) w Vout ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ 0
              ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) : ℂ) *
            Complex.exp (t.exponentAt c D x (T.fibreStep (.ofCascade Ω R Λ) w Vout).background) *
            Complex.exp (-((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerForm Λ ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) : ℂ) / 2) *
            (T.fibreStep (.ofCascade Ω R Λ) w Vout).innerIntegral Λ (H.ϑ n) ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerExponent t c D x)
              ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) =
        ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerTests Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout *
            (T.fibreStep (.ofCascade Ω R Λ) w Vout).componentWeights Λ c₀ 𝔨 Aout *
          T.zetaTestWeight (.ofCascade Ω R Λ) w Vout ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ 0
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout))) •
          Complex.exp (t.exponentAt c D x (T.fibreStep (.ofCascade Ω R Λ) w Vout).background + 𝒥 +
            (T.fibreStep (.ofCascade Ω R Λ) w Vout).changeExponent Λ c₀ 𝔨 Aout) := by
  obtain ⟨K₁, hK₁, h⟩ := exists_outerFactor_mul_exp_eq
  refine ⟨K₁, hK₁, ?_⟩
  intro N _ G _ C H r L O K hr hG eMc n ℓ hk T Ω R t' Λ hΛ t c D x w Vout κ _ c₀ 𝔨 hg hϑ hϑ1 hH Aout hA 𝒥 h𝒥
  have h1 := h (T.fibreStep (.ofCascade Ω R Λ) w Vout) hΛ c₀ 𝔨 hg hϑ hϑ1 hH (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) hA
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout with hS
  set τ := S.outerTests Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout with hτ
  rcases eq_or_ne τ 0 with h0 | h0
  · have h2 : S.regionOuterFactor Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout = 0 := by
      rw [S.regionOuterFactor_eq, ← hτ, h0, mul_zero]
    rw [h2, h0, zero_mul, zero_mul, zero_smul, zero_smul]
  · rw [h𝒥 h0]
    have h2 := congrArg (fun q : ℝ => (q : ℂ)) h1
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] at h2
    rw [Complex.real_smul, Complex.real_smul, Complex.exp_add, Complex.exp_add]
    push_cast
    linear_combination (T.zetaTestWeight (.ofCascade Ω R Λ) w Vout ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ 0
      (S.outerField Λ Aout)) : ℂ) * Complex.exp (t.exponentAt c D x S.background) * Complex.exp 𝒥 * h2

end WilsonLoop

end CoreLean

end
