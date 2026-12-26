module

public import CoreLean.WilsonLoop.Core.GaussianConditioning
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero

/-!
# The conditioned term of a fluctuation integral — `def:fluctuation-activities`(iii),(iv),
`eq:conditioned-term`

For a nonempty union `Z₀` of cubes, the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`) conditions the fluctuation field on the bonds `S₀` of `Z₀` on its
values on the other bonds `S₁ = S \ S₀`, with operators with parameters in the place of the
covariance:

* (iii) `Γ(s)`, `T(s)` on the functions on `S` and `Γ₀(s)` on the functions on `S₀`, and `Q(s)`,
  the symmetric part of `Γ₀(s)` for the pairing `⟨A, A'⟩ = Σ_b tr A(b) A'(b)`;
* (iv) `v(s; X) = 1_{S₀} Γ(s) 1_{S₁} T(s) X`, the conditioned term
  `𝖦(X)(s) = e^{-½⟨v, Q(s)⁻¹v⟩} ∫ e^{-⟨A, v⟩} 𝖥(A) dν_{Q(s)}(A)` (`eq:conditioned-term`), and
  `f(s) = ∫ 𝖦(X)(s) dμ₀(X)`.

This file forms them at one point `s`, for **any** complex linear operators `Γ`, `T`, `Γ₀` on the
complex functions on the bonds (`ConditioningOperators`) and any integrand; the Core's operators,
the real versions of walk families (`Core/StepWalks.lean`), are one instance, and the activities
(`Core/ConditionedActivities.lean`) take the operators as a function of `(Z₀, s)`.

## Main definitions

* `FibrePairing F W`: the real linear map `𝔤 → 𝔤^c` and the complex bilinear form `tr` on `𝔤^c`;
  `FibrePairing.pair`: the pairing `tr X Z` of `𝔤` with `𝔤^c`; `FibrePairing.fieldIncl`,
  `FibrePairing.fieldPairing`: the same on the fields.
* `restrictBonds R W S'`: the projection `1_{S'}` on the functions on the bonds.
* `ConditioningOperators T W`: the operators `Γ`, `T`, `Γ₀`, with the topology of the operator
  norms.
* `ConditioningOperators.condForm`: `Q`, the symmetric part (`ContinuousLinearMap.symmPart`) of
  the form `⟨A, Γ₀ A'⟩` on the real fields on `S₀`.
* `ConditioningOperators.sourceVec`, `ConditioningOperators.source`: `v(X)` and `A ↦ ⟨A, v(X)⟩`.
* `ConditioningOperators.condTerm`: `𝖦(X)`, with a mean (`def:data-mean`(ii)).
* `ConditioningOperators.condIntegral`: `f = ∫ 𝖦(X) dμ₀(X)`.

## Main statements

* `restrictBonds_apply_of_mem`, `restrictBonds_congr`: `1_{S'} μ` agrees with `μ` on `S'` and reads
  `μ` there only; `norm_restrictBonds_le`, `restrictBonds_mem_ball`: `‖1_{S'} μ‖ ≤ ‖μ‖` in the
  supremum norm, so `1_{S'}` maps each ball about `0` into itself.
* `ConditioningOperators.isEmbedding_prodMk`, `tendsto_iff`, `continuous_gamma`,
  `continuous_invSqrt`, `continuous_gammaZero`: convergence is that of the three operators.
* `ConditioningOperators.isSymmForm_condForm`, `condForm_apply_self`: `Q` is symmetric, and
  `⟨A, Q A⟩ = ⟨A, Γ₀ A⟩`.
* `ConditioningOperators.condTerm_mean`, `condIntegral_mean`: **a real part `μ₀` of the mean is a
  translation of the integration variable** (the step of the proof of `lem:data-mean`(ii)).
* `ConditioningOperators.condTerm_smul`, `condTerm_add`: `𝖦` is linear in the integrand.

## Implementation notes

* **The complex functions** on the bonds are `T → W`, `W` a complex normed space (the Core's
  `𝔤^c`), into which the real fields `T → F` map pointwise by a real linear map
  `FibrePairing.incl`.  The pairing of a real field with a complex one is
  `Σ_b FibrePairing.pair (A b) (μ b)`, with `pair X Z = form (incl X) Z` for the complex bilinear
  form `FibrePairing.form` on `W` (the Core's `tr`): a field of the structure, not a hypothesis,
  since over a pairing which is only real bilinear `lem:activity-term` is false (an antilinear
  pairing makes `Q(s)` antiholomorphic).  The link of `pair ∘ incl` with the inner product of `F`
  (the Euclidean structure of `μ₀` and of the Lebesgue measure) is not a field: the identity of
  `f(Z₀; 1)` with the conditioned integral (`lem:fluctuation-identity`(i)) is proved without it,
  and it is carried by `IsBackgroundAt.norm_comp_sq`, to be met where `IsBackgroundAt` is
  discharged.
* **The forms and the sources are functionals on the real fields on `S₀`**, as the complex
  Gaussian integrals of `ForMathlib/Probability/ComplexGaussian.lean` take them; the fields on
  `S₀` enter the operators through the extension by zero (`ContinuousLinearMap.extendByZero`).
  A complex mean `ã₀ = μ₀ + i ν₀` on `S₀` gives the functional `Q ã₀ = Q^c(·, (μ₀, ν₀))`
  (`ContinuousLinearMap.complexDualMap`).
* **`Γ₀` acts on all the functions on the bonds**; only its form on the functions on `S₀` enters
  `Q`.
* **The integrals.**  `ν_Q` is `ProbabilityTheory.complexGaussianIntegral` for the Lebesgue
  measure `volume` of `S₀ → F` (it does not depend on the Haar measure), and
  `ProbabilityTheory.complexGaussianTiltedIntegral` is `𝖦` as it stands.  `μ₀` is the standard
  Gaussian measure of the Euclidean structure `Σ_b ‖X(b)‖²` of the functions on `S`, `stdGaussian`
  of `PiLp 2`.
* **Junk values.**  The Core forms `𝖦` only where `Q ∈ 𝒬` (`lem:activity-term` proves
  `Re Q(s) ≥ γ_f/4` on its polydisc).  The definitions here are total, with the junk values of
  `complexGaussianTiltedIntegral` off `𝒬` (the inverse form `0` where `Q` is not invertible, the
  root `0` where `e^{-Q/2}` is not integrable); every identity which needs `Q ∈ 𝒬` assumes it.

## References

* Core, `def:fluctuation-activities`(iii),(iv), `eq:conditioned-term`, `def:data-mean`(ii),
  `lem:data-mean`(ii), `lem:complex-gaussian`, `lem:gaussian-conditioning`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The complex values of the fields -/

/-- **The complex values of the fields and their pairing** (Core,
`def:fluctuation-activities`(iii)): a real linear map `incl : F → W` of the values of the real
fields into the values of the complex ones (the Core's `𝔤 ⊂ 𝔤^c`), and a complex bilinear form
`form` on the complex values (the Core's `tr` on `𝔤^c`).  The pairing of a real value with a
complex one is `pair X Z = form (incl X) Z` (`FibrePairing.pair`, the Core's `tr X Z`, `X ∈ 𝔤`,
`Z ∈ 𝔤^c`); it is complex linear in `Z`, and complex linear in the complex extension
`incl μ + i incl μ'` of the real value, which the terms with a mean use. -/
@[ext]
structure FibrePairing (F W : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- The real values in the complex ones, `𝔤 ⊂ 𝔤^c`. -/
  incl : F →L[ℝ] W
  /-- The complex bilinear form `tr Z Z'` on `𝔤^c`. -/
  form : W →L[ℂ] W →L[ℂ] ℂ

namespace FibrePairing

variable {T F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (c : FibrePairing F W)

/-- **The pairing `tr X Z` of a real value `X ∈ 𝔤` with a complex one `Z ∈ 𝔤^c`**:
`form (incl X) Z`, real bilinear. -/
def pair : F →L[ℝ] W →L[ℝ] ℂ :=
  (restrictScalarsL ℂ W ℂ ℝ ℝ).comp ((c.form.restrictScalars ℝ).comp c.incl)

@[simp]
theorem pair_apply (X : F) (Z : W) : c.pair X Z = c.form (c.incl X) Z :=
  rfl

/-- The pairing is complex linear in the complex value. -/
theorem pair_smul (X : F) (z : ℂ) (Z : W) : c.pair X (z • Z) = z * c.pair X Z := by
  simp

/-- **The real fields as complex functions**: `A ↦ (b ↦ incl (A b))`. -/
def fieldIncl : (T → F) →L[ℝ] (T → W) :=
  ContinuousLinearMap.piMap fun _ ↦ c.incl

@[simp]
theorem fieldIncl_apply (A : T → F) (b : T) : c.fieldIncl A b = c.incl (A b) :=
  rfl

variable [Fintype T]

/-- **The pairing of a real field with a complex one**, `⟨A, μ⟩ = Σ_b tr A(b) μ(b)` (Core,
`def:fluctuation-activities`(iii)). -/
def fieldPairing : (T → F) →L[ℝ] (T → W) →L[ℝ] ℂ :=
  ∑ b : T, c.pair.bilinearComp (ContinuousLinearMap.proj (R := ℝ) b)
    (ContinuousLinearMap.proj (R := ℝ) b)

@[simp]
theorem fieldPairing_apply (A : T → F) (μ : T → W) :
    c.fieldPairing A μ = ∑ b, c.pair (A b) (μ b) := by
  simp [fieldPairing]

end FibrePairing

/-! ### The restriction to a set of bonds -/

section RestrictBonds

variable {T : Type*} (R W : Type*) [Semiring R] [AddCommMonoid W] [Module R W]
  [TopologicalSpace W]

/-- **The projection `1_{S'}` on the functions on a set `S'` of bonds**, `R`-linear: the
restriction to `S'` followed by the extension by zero; it keeps the values on `S'` and sets the
others to zero.  The complex functions on the bonds take it over `ℂ`, the real fields over `ℝ`. -/
noncomputable def restrictBonds (S' : Finset T) : (T → W) →L[R] (T → W) :=
  (extendByZero R W ((↑) : S' → T)).comp (funLeft R W ((↑) : S' → T))

variable {R W} [DecidableEq T]

@[simp]
theorem restrictBonds_apply (S' : Finset T) (μ : T → W) (b : T) :
    restrictBonds R W S' μ b = if b ∈ S' then μ b else 0 := by
  simp [restrictBonds, dite_eq_ite]

/-- `1_{S'} μ` is the piecewise function equal to `μ` on `S'` and to `0` off `S'`. -/
theorem restrictBonds_eq_piecewise (S' : Finset T) (μ : T → W) :
    restrictBonds R W S' μ = S'.piecewise μ 0 := by
  ext b
  simp [Finset.piecewise]

omit [DecidableEq T] in
/-- `1_{S'} μ` agrees with `μ` on `S'`. -/
theorem restrictBonds_apply_of_mem {S' : Finset T} {b : T} (hb : b ∈ S') (μ : T → W) :
    restrictBonds R W S' μ b = μ b := by
  classical
  simp [hb]

omit [DecidableEq T] in
/-- `1_{S'} μ` reads `μ` on `S'` only. -/
theorem restrictBonds_congr {S' : Finset T} {μ μ' : T → W} (h : ∀ b ∈ S', μ b = μ' b) :
    restrictBonds R W S' μ = restrictBonds R W S' μ' := by
  classical
  ext b
  by_cases hb : b ∈ S' <;> simp [hb, h]

end RestrictBonds

section RestrictBondsNorm

variable {T : Type*} {R W : Type*} [Semiring R] [SeminormedAddCommGroup W] [Module R W]

/-- **`‖(1_{S'} μ)(b)‖ ≤ ‖μ(b)‖`** at every bond. -/
theorem norm_restrictBonds_apply_le (S' : Finset T) (μ : T → W) (b : T) :
    ‖restrictBonds R W S' μ b‖ ≤ ‖μ b‖ := by
  classical
  rw [restrictBonds_apply]
  split_ifs <;> simp

variable [Fintype T]

/-- **`‖1_{S'} μ‖ ≤ ‖μ‖`** in the supremum norm. -/
theorem norm_restrictBonds_le (S' : Finset T) (μ : T → W) :
    ‖restrictBonds R W S' μ‖ ≤ ‖μ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg μ)).2 fun b ↦
    (norm_restrictBonds_apply_le S' μ b).trans (norm_le_pi_norm μ b)

/-- `1_{S'}` maps the ball of radius `ρ` about `0` of the supremum norm into itself. -/
theorem restrictBonds_mem_ball (S' : Finset T) {μ : T → W} {ρ : ℝ}
    (hμ : μ ∈ Metric.ball 0 ρ) : restrictBonds R W S' μ ∈ Metric.ball 0 ρ := by
  rw [mem_ball_zero_iff] at hμ ⊢
  exact (norm_restrictBonds_le S' μ).trans_lt hμ

end RestrictBondsNorm

/-! ### The operators at one point and the conditioned term -/

/-- **The operators of the conditioning at one point** (Core, `def:fluctuation-activities`(iii)):
complex linear operators on the complex functions `T → W` on the bonds of `S`: `Γ` (the Core's
`Γ(s)`, from the union of the families of `lem:unit-form-walks`(i) and `lem:unit-second-entry`(ii)
for `S`), `T` (`T(s)`, the family of `lem:square-root-walks` for `S`, the operator with parameters
of `StepWalks.invSqrt`) and `Γ₀` (`Γ₀(s)`, the union of the same two families for `S₀`).  The
Core's `Γ₀(s)` acts on the functions on `S₀`; here it acts on all the functions on the bonds, and
only its form on the functions on `S₀` enters. -/
@[ext]
structure ConditioningOperators (T W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- `Γ(s)` on the functions on `S`. -/
  gamma : (T → W) →L[ℂ] (T → W)
  /-- `T(s)` on the functions on `S`, with parameters an expansion of `Γ^{-1/2}`. -/
  invSqrt : (T → W) →L[ℂ] (T → W)
  /-- `Γ₀(s)`, on the functions on `S₀`. -/
  gammaZero : (T → W) →L[ℂ] (T → W)

namespace ConditioningOperators

/-! The topology of the operators. -/

section Topology

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The topology of the operators of the conditioning: that of `(Γ, T, Γ₀)` in the operator
norms. -/
instance : TopologicalSpace (ConditioningOperators T W) :=
  .induced (fun O ↦ (O.gamma, O.invSqrt, O.gammaZero)) inferInstance

/-- The map `O ↦ (Γ, T, Γ₀)` is an embedding. -/
theorem isEmbedding_prodMk : IsEmbedding fun O : ConditioningOperators T W ↦
    (O.gamma, O.invSqrt, O.gammaZero) :=
  ⟨⟨rfl⟩, fun O O' h ↦ by simpa [ConditioningOperators.ext_iff] using h⟩

instance : T2Space (ConditioningOperators T W) :=
  isEmbedding_prodMk.t2Space

/-- Operators of the conditioning converge iff `Γ`, `T` and `Γ₀` do. -/
theorem tendsto_iff {X : Type*} {l : Filter X} {O : X → ConditioningOperators T W}
    {O₀ : ConditioningOperators T W} :
    Tendsto O l (𝓝 O₀) ↔ Tendsto (fun x ↦ (O x).gamma) l (𝓝 O₀.gamma) ∧
      Tendsto (fun x ↦ (O x).invSqrt) l (𝓝 O₀.invSqrt) ∧
        Tendsto (fun x ↦ (O x).gammaZero) l (𝓝 O₀.gammaZero) := by
  rw [isEmbedding_prodMk.tendsto_nhds_iff, Prod.tendsto_iff, Prod.tendsto_iff]
  rfl

/-- `Γ` is continuous in the operators. -/
@[fun_prop]
theorem continuous_gamma : Continuous fun O : ConditioningOperators T W ↦ O.gamma :=
  isEmbedding_prodMk.continuous.fst

/-- `T` is continuous in the operators. -/
@[fun_prop]
theorem continuous_invSqrt : Continuous fun O : ConditioningOperators T W ↦ O.invSqrt :=
  isEmbedding_prodMk.continuous.snd.fst

/-- `Γ₀` is continuous in the operators. -/
@[fun_prop]
theorem continuous_gammaZero : Continuous fun O : ConditioningOperators T W ↦ O.gammaZero :=
  isEmbedding_prodMk.continuous.snd.snd

end Topology

variable {T F W : Type*} [Fintype T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (O : ConditioningOperators T W) (c : FibrePairing F W)
  (S₀ : Finset T)

/-- **The form `⟨A, Γ₀ A'⟩`** on the real fields on `S₀` (Core, `def:fluctuation-activities`(iii)),
with the complex values of `Γ₀ A'` paired with the real values of `A`. -/
def gammaForm : (S₀ → F) →L[ℝ] (S₀ → F) →L[ℝ] ℂ :=
  c.fieldPairing.bilinearComp (extendByZero ℝ F (↑))
    ((O.gammaZero.restrictScalars ℝ).comp (c.fieldIncl.comp (extendByZero ℝ F (↑))))

theorem gammaForm_apply (A A' : S₀ → F) :
    O.gammaForm c S₀ A A' = c.fieldPairing (extendByZero ℝ F (↑) A)
      (O.gammaZero (c.fieldIncl (extendByZero ℝ F (↑) A'))) :=
  rfl

/-- **`Q(s)`** (Core, `def:fluctuation-activities`(iii)): the symmetric part of `Γ₀(s)` for the
pairing, `⟨A, Q A'⟩ = ½(⟨A, Γ₀ A'⟩ + ⟨A', Γ₀ A⟩)`, a complex form on the real fields on `S₀`; the
Gaussian measure `ν_{Q(s)}` of `eq:conditioned-term` is formed with it. -/
def condForm : (S₀ → F) →L[ℝ] (S₀ → F) →L[ℝ] ℂ :=
  (O.gammaForm c S₀).symmPart

theorem condForm_apply (A A' : S₀ → F) :
    O.condForm c S₀ A A' = (2⁻¹ : ℝ) • (O.gammaForm c S₀ A A' + O.gammaForm c S₀ A' A) :=
  symmPart_apply _ A A'

/-- `Q(s)` is symmetric. -/
theorem isSymmForm_condForm : (O.condForm c S₀).IsSymmForm :=
  isSymmForm_symmPart _

/-- On the diagonal `Q(s)` is `Γ₀(s)`: `⟨A, Q A⟩ = ⟨A, Γ₀ A⟩`. -/
@[simp]
theorem condForm_apply_self (A : S₀ → F) : O.condForm c S₀ A A = O.gammaForm c S₀ A A :=
  symmPart_apply_self _ A

variable [DecidableEq T]

/-- **`v(s; X) = 1_{S₀} Γ(s) 1_{S₁} T(s) X`** (Core, `def:fluctuation-activities`(iv)), for a real
field `X` on `S`, `S₁ = S \ S₀`. -/
def sourceVec : (T → F) →L[ℝ] (T → W) :=
  (((restrictBonds ℂ W S₀).comp (O.gamma.comp ((restrictBonds ℂ W S₀ᶜ).comp
    O.invSqrt))).restrictScalars ℝ).comp c.fieldIncl

theorem sourceVec_apply (X : T → F) :
    O.sourceVec c S₀ X =
      restrictBonds ℂ W S₀ (O.gamma (restrictBonds ℂ W S₀ᶜ (O.invSqrt (c.fieldIncl X)))) :=
  rfl

/-- **The source `A ↦ ⟨A, v(s; X)⟩`** of `eq:conditioned-term`, a complex functional on the real
fields on `S₀`, linear in `X`. -/
def source : (T → F) →L[ℝ] (S₀ → F) →L[ℝ] ℂ :=
  (c.fieldPairing.bilinearComp (extendByZero ℝ F (↑)) (O.sourceVec c S₀)).flip

theorem source_apply (X : T → F) (A : S₀ → F) :
    O.source c S₀ X A = c.fieldPairing (extendByZero ℝ F (↑) A) (O.sourceVec c S₀ X) :=
  rfl

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **`𝖦(X)`** (Core, `eq:conditioned-term`), with a mean: for a complex mean `ã₀ = μ₀ + i ν₀` on
`S₀`, given as the pair `(μ₀, ν₀)` of its real and imaginary parts, and an integrand `Φ` of the
real fields on `S₀`,
`e^{-½⟨v', Q⁻¹v'⟩} ∫ e^{-⟨A, v'⟩} Φ(A) dν_Q(A)`, `v' = v(X) + Q ã₀` (`def:data-mean`(ii)); without
a mean, `ã₀ = 0`, it is the Core's `𝖦`.  Off `𝒬` it takes the junk values of
`complexGaussianTiltedIntegral`. -/
def condTerm (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) : E' :=
  complexGaussianTiltedIntegral volume (O.condForm c S₀)
    (O.source c S₀ X + (O.condForm c S₀).complexDualMap a) Φ

theorem condTerm_def (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ a Φ X =
      complexGaussianTiltedIntegral volume (O.condForm c S₀)
        (O.source c S₀ X + (O.condForm c S₀).complexDualMap a) Φ :=
  rfl

@[simp]
theorem condTerm_zero (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ 0 Φ X = complexGaussianTiltedIntegral volume (O.condForm c S₀)
      (O.source c S₀ X) Φ := by
  simp [condTerm]

/-- `𝖦` is linear in the integrand: `𝖦[z • Φ] = z • 𝖦[Φ]`. -/
theorem condTerm_smul (a : (S₀ → F) × (S₀ → F)) (z : ℂ) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ a (fun A ↦ z • Φ A) X = z • O.condTerm c S₀ a Φ X :=
  complexGaussianTiltedIntegral_smul _ _ _ z Φ

/-- `𝖦` is additive in the integrand, for integrands integrable against the tilted density. -/
theorem condTerm_add {a : (S₀ → F) × (S₀ → F)} {Φ Φ' : (S₀ → F) → E'} {X : T → F}
    (hΦ : ComplexGaussianIntegrable volume (O.condForm c S₀) fun A ↦
      Complex.exp (-(O.source c S₀ X + (O.condForm c S₀).complexDualMap a) A) • Φ A)
    (hΦ' : ComplexGaussianIntegrable volume (O.condForm c S₀) fun A ↦
      Complex.exp (-(O.source c S₀ X + (O.condForm c S₀).complexDualMap a) A) • Φ' A) :
    O.condTerm c S₀ a (fun A ↦ Φ A + Φ' A) X =
      O.condTerm c S₀ a Φ X + O.condTerm c S₀ a Φ' X :=
  complexGaussianTiltedIntegral_add hΦ hΦ'

/-- **The real part of the mean is a translation of the integration variable** (Core, the proof of
`lem:data-mean`(ii)): where `Q ∈ 𝒬`, `𝖦` with the mean `μ₀ + i ν₀` is `𝖦` with the mean `i ν₀` of
the integrand translated by `μ₀`, `A ↦ Φ(A - μ₀)`. -/
theorem condTerm_mean (hQ : O.condForm c S₀ ∈ complexGaussianForms (S₀ → F))
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ a Φ X = O.condTerm c S₀ (0, a.2) (fun A ↦ Φ (A - a.1)) X := by
  have e : (O.condForm c S₀).complexDualMap a =
      (O.condForm c S₀).complexDualMap (0, a.2) + (O.condForm c S₀).flip a.1 := by
    ext A
    simp only [complexDualMap_apply, add_apply, flip_apply, map_zero]
    ring
  rw [condTerm_def, e, ← add_assoc, complexGaussianTiltedIntegral_add_flip volume hQ,
    condTerm_def]

/-- **`f = ∫ 𝖦(X) dμ₀(X)`** (Core, `def:fluctuation-activities`(iv)), with a mean: the integral of
the conditioned term against the standard Gaussian measure `μ₀` of the functions on `S` with the
Euclidean structure `Σ_b ‖X(b)‖²` (`stdGaussian` of `PiLp 2`). -/
def condIntegral (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') : E' :=
  ∫ X, O.condTerm c S₀ a Φ (WithLp.ofLp X) ∂stdGaussian (PiLp 2 fun _ : T ↦ F)

theorem condIntegral_def (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ a Φ =
      ∫ X, O.condTerm c S₀ a Φ (WithLp.ofLp X) ∂stdGaussian (PiLp 2 fun _ : T ↦ F) :=
  rfl

/-- `f` is linear in the integrand: `f[z • Φ] = z • f[Φ]`. -/
theorem condIntegral_smul (a : (S₀ → F) × (S₀ → F)) (z : ℂ) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ a (fun A ↦ z • Φ A) = z • O.condIntegral c S₀ a Φ := by
  simp_rw [condIntegral_def, condTerm_smul, integral_smul]

/-- **The integrals of `f` converge** (Core, `lem:activity-term`: "`f_{𝐃,P}(s)` is defined"): for
every `X` the integrand of the conditioned term `𝖦(X)` is integrable, and `X ↦ 𝖦(X)` is integrable
against `μ₀`. -/
def IsCondIntegrable (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') : Prop :=
  (∀ X : T → F, ComplexGaussianIntegrable volume (O.condForm c S₀) fun A ↦
      Complex.exp (-(O.source c S₀ X + (O.condForm c S₀).complexDualMap a) A) • Φ A) ∧
    Integrable (fun X ↦ O.condTerm c S₀ a Φ (WithLp.ofLp X)) (stdGaussian (PiLp 2 fun _ : T ↦ F))

variable {O c S₀}

/-- `𝖦` reads the operators through the form `Q` and the source `X ↦ ⟨·, v(X)⟩` only. -/
theorem condTerm_congr {O' : ConditioningOperators T W}
    (hQ : O.condForm c S₀ = O'.condForm c S₀) (hv : O.source c S₀ = O'.source c S₀)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ a Φ X = O'.condTerm c S₀ a Φ X := by
  rw [condTerm_def, condTerm_def, hQ, hv]

/-- **`f` reads the operators through the form `Q` and the source only** (Core, the proof of
`lem:fluctuation-identity`(ii): "`f(Z₀; s)` depends on `s` through the terms of `Γ₀(s)` with
entries in `S₀`, of `Γ(s)` with outputs in `S₀`, and of `T(s)` which are linked to these"). -/
theorem condIntegral_congr {O' : ConditioningOperators T W}
    (hQ : O.condForm c S₀ = O'.condForm c S₀) (hv : O.source c S₀ = O'.source c S₀)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ a Φ = O'.condIntegral c S₀ a Φ := by
  simp_rw [condIntegral_def, condTerm_congr hQ hv]

/-- `𝖦` of the zero integrand vanishes. -/
@[simp]
theorem condTerm_zero_right (a : (S₀ → F) × (S₀ → F)) (X : T → F) :
    O.condTerm c S₀ a (fun _ ↦ (0 : E')) X = 0 := by
  simpa using O.condTerm_smul c S₀ a 0 (fun _ ↦ (0 : E')) X

/-- **`𝖦` of a finite sum of integrands** is the sum of the `𝖦`s, for integrands integrable
against the tilted density. -/
theorem condTerm_finsetSum {α : Type*} {a : (S₀ → F) × (S₀ → F)} (t : Finset α)
    {Φ : α → (S₀ → F) → E'} {X : T → F}
    (h : ∀ i ∈ t, ComplexGaussianIntegrable volume (O.condForm c S₀) fun A ↦
      Complex.exp (-(O.source c S₀ X + (O.condForm c S₀).complexDualMap a) A) • Φ i A) :
    O.condTerm c S₀ a (fun A ↦ ∑ i ∈ t, Φ i A) X = ∑ i ∈ t, O.condTerm c S₀ a (Φ i) X :=
  complexGaussianTiltedIntegral_finsetSum t h

/-- The integrals of `f` for a sum of two integrands converge if those of the two do. -/
theorem IsCondIntegrable.add {a : (S₀ → F) × (S₀ → F)} {Φ Φ' : (S₀ → F) → E'}
    (h : O.IsCondIntegrable c S₀ a Φ) (h' : O.IsCondIntegrable c S₀ a Φ') :
    O.IsCondIntegrable c S₀ a fun A ↦ Φ A + Φ' A := by
  refine ⟨fun X ↦ ((h.1 X).add (h'.1 X)).congr (.of_forall fun A ↦ by simp [smul_add]),
    (h.2.add h'.2).congr (.of_forall fun X ↦ ?_)⟩
  simp [O.condTerm_add c S₀ (h.1 _) (h'.1 _)]

/-- The integrals of `f` for the zero integrand converge. -/
theorem isCondIntegrable_zero (a : (S₀ → F) × (S₀ → F)) :
    O.IsCondIntegrable c S₀ a fun _ ↦ (0 : E') :=
  ⟨fun X ↦ by simp, by simp⟩

/-- The integrals of `f` for a finite sum of integrands converge if those of the terms do. -/
theorem IsCondIntegrable.finsetSum {α : Type*} {a : (S₀ → F) × (S₀ → F)} (t : Finset α)
    {Φ : α → (S₀ → F) → E'} (h : ∀ i ∈ t, O.IsCondIntegrable c S₀ a (Φ i)) :
    O.IsCondIntegrable c S₀ a fun A ↦ ∑ i ∈ t, Φ i A :=
  ⟨fun X ↦ (complexGaussianIntegrable_finsetSum t fun i hi ↦ (h i hi).1 X).congr
      (.of_forall fun A ↦ by simp [Finset.smul_sum]),
    (integrable_finsetSum t fun i hi ↦ (h i hi).2).congr
      (.of_forall fun X ↦ (condTerm_finsetSum t fun i hi ↦ (h i hi).1 _).symm)⟩

/-- `f` is additive in the integrand where its integrals converge. -/
theorem condIntegral_add {a : (S₀ → F) × (S₀ → F)} {Φ Φ' : (S₀ → F) → E'}
    (h : O.IsCondIntegrable c S₀ a Φ) (h' : O.IsCondIntegrable c S₀ a Φ') :
    O.condIntegral c S₀ a (fun A ↦ Φ A + Φ' A) =
      O.condIntegral c S₀ a Φ + O.condIntegral c S₀ a Φ' := by
  simp_rw [condIntegral_def, O.condTerm_add c S₀ (h.1 _) (h'.1 _)]
  exact integral_add h.2 h'.2

/-- **`f` of a finite sum of integrands** is the sum of the `f`s where their integrals converge. -/
theorem condIntegral_finsetSum {α : Type*} {a : (S₀ → F) × (S₀ → F)} (t : Finset α)
    {Φ : α → (S₀ → F) → E'} (h : ∀ i ∈ t, O.IsCondIntegrable c S₀ a (Φ i)) :
    O.condIntegral c S₀ a (fun A ↦ ∑ i ∈ t, Φ i A) = ∑ i ∈ t, O.condIntegral c S₀ a (Φ i) := by
  simp_rw [condIntegral_def, condTerm_finsetSum t fun i hi ↦ (h i hi).1 _]
  exact integral_finsetSum t fun i hi ↦ (h i hi).2

section ContinuousLinearMap

variable [CompleteSpace E'] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  [CompleteSpace E''] {a : (S₀ → F) × (S₀ → F)} {Φ : (S₀ → F) → E'}

/-- **`𝖦` commutes with continuous linear maps** (`eq:conditioned-term`; used in
`lem:fluctuation-identity`(iii)): `𝖦[L ∘ Φ] = L 𝖦[Φ]`, for an integrand integrable against the
tilted density. -/
theorem condTerm_comp_comm (L : E' →L[ℂ] E'') {X : T → F}
    (hΦ : ComplexGaussianIntegrable volume (O.condForm c S₀) fun A ↦
      Complex.exp (-(O.source c S₀ X + (O.condForm c S₀).complexDualMap a) A) • Φ A) :
    O.condTerm c S₀ a (fun A ↦ L (Φ A)) X = L (O.condTerm c S₀ a Φ X) :=
  L.complexGaussianTiltedIntegral_comp_comm hΦ

/-- **`f` commutes with continuous linear maps** (`def:fluctuation-activities`(iv); used in
`lem:fluctuation-identity`(iii)): `f[L ∘ Φ] = L f[Φ]` where the integrals of `f[Φ]` converge. -/
theorem condIntegral_comp_comm (L : E' →L[ℂ] E'') (h : O.IsCondIntegrable c S₀ a Φ) :
    O.condIntegral c S₀ a (fun A ↦ L (Φ A)) = L (O.condIntegral c S₀ a Φ) := by
  simp_rw [condIntegral_def, condTerm_comp_comm L (h.1 _)]
  exact L.integral_comp_comm h.2

/-- The integrals of `f` (`def:fluctuation-activities`(iv), `lem:activity-term`) for a continuous
linear map of the integrand converge if those of `f` for the integrand do. -/
theorem IsCondIntegrable.continuousLinearMap_comp (L : E' →L[ℂ] E'')
    (h : O.IsCondIntegrable c S₀ a Φ) : O.IsCondIntegrable c S₀ a fun A ↦ L (Φ A) :=
  ⟨fun X ↦ (L.complexGaussianIntegrable_comp (h.1 X)).congr (.of_forall fun _ ↦ map_smul L _ _),
    (L.integrable_comp h.2).congr (.of_forall fun _ ↦ (condTerm_comp_comm L (h.1 _)).symm)⟩

end ContinuousLinearMap

variable (O c S₀)

/-- **The real part of the mean is a translation**, for `f` (`condTerm_mean`). -/
theorem condIntegral_mean (hQ : O.condForm c S₀ ∈ complexGaussianForms (S₀ → F))
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ a Φ = O.condIntegral c S₀ (0, a.2) (fun A ↦ Φ (A - a.1)) := by
  simp_rw [condIntegral_def, O.condTerm_mean c S₀ hQ a]

end ConditioningOperators

end CoreLean.WilsonLoop
