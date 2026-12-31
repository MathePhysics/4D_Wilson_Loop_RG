module

public import CoreLean.WilsonLoop.Core.ConditionedActivities
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTiltedSmul

/-!
# Activities at the scaled endpoint of the interpolated data

## Main definitions

* `FluctuationData.scaled` reads the cut-offs, potentials and marks at `A / x`.
* `ConditioningOperators.IsScaled` compares two sets of operators through the form
  and source they induce on the integrated bonds. `ConditioningOperators.scaled`
  gives one realisation of this relation.

## Main statements

* `ConditioningOperators.IsScaled.condTerm_eq` identifies the conditioned terms
  at each fixed outer field, including the contribution of a complex mean.
* `FluctuationData.paramTerm_scaled_eq` identifies the two functions of the union
  and the parameters, before taking coefficients.
* `FluctuationData.activity_scaled_eq` identifies the activities of the scaled data
  with the original activities, so the polymer logarithm has the same input.

## Implementation notes

The scale can be any nonzero real number. Both real components of the mean scale by
`x`, so the entire tilt scales by `x⁻¹`. The cut-offs are evaluated on real fields only.
No bounds on the data or choice of walk families enter the identity.

## References

* Supplement, `def:interpolated-data` and the argument before `lem:interpolated-activities`.
* Core, `def:fluctuation-activities`, `eq:mayer-resummed`, `eq:conditioned-term`,
  `def:data-mean`(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

namespace ConditioningOperators

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A realisation of the scaled operators of Supplement `def:interpolated-data`.
The two factors in the source acquire the scalars `x⁻²` and `x`. -/
@[simps]
def scaled (O : ConditioningOperators T W) (x : ℝ) : ConditioningOperators T W where
  gamma := x⁻¹ ^ 2 • O.gamma
  invSqrt := x • O.invSqrt
  gammaZero := x⁻¹ ^ 2 • O.gammaZero

@[simp]
theorem scaled_one (O : ConditioningOperators T W) : O.scaled 1 = O := by
  simp [scaled]

variable {F : Type*} [Fintype T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (O : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)

/-- Scaling `Γ₀` scales its symmetric form by `x⁻²` (Supplement `def:interpolated-data`,
Core `def:fluctuation-activities`(iii)). -/
theorem condForm_scaled (x : ℝ) :
    (O.scaled x).condForm c S₀ = x⁻¹ ^ 2 • O.condForm c S₀ := by
  refine ContinuousLinearMap.ext fun A ↦ ContinuousLinearMap.ext fun B ↦ ?_
  simp only [smul_apply, condForm_apply, gammaForm_apply, scaled_gammaZero, map_smul]
  rw [← smul_add, smul_comm]

variable [DecidableEq T]

/-- The two scalars in `1_{S₀} Γ 1_{S₁} T` combine to `x⁻¹` (Supplement
`def:interpolated-data`, Core `eq:conditioned-term`). -/
theorem source_scaled {x : ℝ} (hx : x ≠ 0) :
    (O.scaled x).source c S₀ = x⁻¹ • O.source c S₀ := by
  refine ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun A ↦ ?_
  simp only [smul_apply, source_apply, sourceVec_apply, scaled_gamma, scaled_invSqrt,
    ContinuousLinearMap.map_smul_of_tower]
  rw [smul_smul, sq, inv_mul_cancel_right₀ hx]

/-- The relations on `Q` and the paired source `B X` used at the scaled endpoint
(Supplement `def:interpolated-data`). There is no condition on their factorisations. -/
structure IsScaled (O' : ConditioningOperators T W) (x : ℝ) : Prop where
  /-- The form in the Gaussian density. -/
  condForm_eq : O'.condForm c S₀ = x⁻¹ ^ 2 • O.condForm c S₀
  /-- The linear functional in the tilt, as a function of the outer field. -/
  source_eq : O'.source c S₀ = x⁻¹ • O.source c S₀

/-- The scaled operators realise both relations of Supplement `def:interpolated-data`. -/
theorem isScaled_scaled {x : ℝ} (hx : x ≠ 0) : O.IsScaled c S₀ (O.scaled x) x :=
  ⟨O.condForm_scaled c S₀ x, O.source_scaled c S₀ hx⟩

variable {O c S₀} {O' : ConditioningOperators T W} {x : ℝ}

/-- The entire source of Core `eq:conditioned-term` scales by `x⁻¹` when the mean
is multiplied by `x` (Supplement `def:interpolated-data`, version with a mean). -/
theorem IsScaled.source_add_complexDualMap (h : O.IsScaled c S₀ O' x) (hx : x ≠ 0)
    (a : (S₀ → F) × (S₀ → F)) (X : T → F) :
    O'.source c S₀ X + (O'.condForm c S₀).complexDualMap (x • a) =
      x⁻¹ • (O.source c S₀ X + (O.condForm c S₀).complexDualMap a) := by
  rw [h.source_eq, h.condForm_eq, complexDualMap_real_smul, smul_apply, smul_apply,
    map_smul, smul_smul, sq, inv_mul_cancel_right₀ hx, smul_add]

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- Substituting `A = A' / x` leaves Core `eq:conditioned-term` unchanged for each
outer field `X` (Supplement `def:interpolated-data`). -/
theorem IsScaled.condTerm_eq (h : O.IsScaled c S₀ O' x) (hx : x ≠ 0)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O'.condTerm c S₀ (x • a) (fun A ↦ Φ (x⁻¹ • A)) X = O.condTerm c S₀ a Φ X := by
  rw [condTerm_def, h.source_add_complexDualMap hx, h.condForm_eq, condTerm_def,
    complexGaussianTiltedIntegral_dilation volume hx]

/-- The outer standard Gaussian is unchanged by the substitution of Supplement
`def:interpolated-data` in Core `def:fluctuation-activities`(iv). -/
theorem IsScaled.condIntegral_eq (h : O.IsScaled c S₀ O' x) (hx : x ≠ 0)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O'.condIntegral c S₀ (x • a) (fun A ↦ Φ (x⁻¹ • A)) = O.condIntegral c S₀ a Φ := by
  simp only [condIntegral_def, h.condTerm_eq hx]

end ConditioningOperators

/-- Scaling commutes with restricting both parts of the mean to the integrated
bonds and extending the integration variable by zero (Supplement
`def:interpolated-data`, Core `def:fluctuation-activities`(iv)). This comparison
of arbitrary integrands needs the operator identities only at `(Z₀, s)`. -/
theorem paramIntegral_scaled_eq {T F W Q Q' ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [DecidableEq Q] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    {O O' : Finset Q → (Q' → ℂ) → ConditioningOperators T W} {x : ℝ} (hx : x ≠ 0)
    (a : (T → F) × (T → F)) (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ)
    (h : (O Z₀ s).IsScaled c (K.bondsIn Z₀) (O' Z₀ s) x) :
    paramIntegral K c O' (x • a) Z₀ (fun A ↦ Φ (x⁻¹ • A)) s =
      paramIntegral K c O a Z₀ Φ s := by
  rw [paramIntegral_def, paramIntegral_def, ← h.condIntegral_eq hx]
  simp only [map_smul]
  rfl

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} (D : FluctuationData T F P ι 𝔊 E)

/-- The scaled data of run B in Supplement `def:interpolated-data`. All functions
read the field in the original units, with the same sets of marked bonds. -/
@[simps]
def scaled [SMul ℝ F] (x : ℝ) : FluctuationData T F P ι 𝔊 E where
  cutoff b X := D.cutoff b (x⁻¹ • X)
  potential y l A := D.potential y l (x⁻¹ • A)
  markedBonds := D.markedBonds
  marked G l A := D.marked G l (x⁻¹ • A)

@[simp]
theorem scaled_one [MulAction ℝ F] : D.scaled 1 = D := by
  simp [scaled]

variable [Fintype T] [Fintype 𝔊] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

section Mayer

variable [SMul ℝ F] {Q : Type*} [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E')

/-- Every summand of Core `eq:mayer-resummed` reads the scaled field, including
both products of cut-offs (Supplement `def:interpolated-data`). -/
theorem pairTerm_scaled (x : ℝ) (l : P) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.scaled x).pairTerm K m l 𝒟 B A = D.pairTerm K m l 𝒟 B (x⁻¹ • A) := by
  simp only [pairTerm_def, cutoffFactor, mayerTerm_eq_prod, scaled_cutoff, scaled_potential,
    scaled_marked, Pi.smul_apply]

/-- The resummed integrand of the scaled data is `A ↦ 𝖥(Z₀; A / x)` (Supplement
`def:interpolated-data`, Core `eq:mayer-resummed`). -/
theorem resummedTerm_scaled [Fintype ι] [DecidableEq T] (x : ℝ) (l : P) (Z₀ : Finset Q) :
    (D.scaled x).resummedTerm K m l Z₀ = fun A ↦ D.resummedTerm K m l Z₀ (x⁻¹ • A) := by
  funext A
  rw [resummedTerm_eq_pairSum, resummedTerm_eq_pairSum, FluctuationGeometry.pairSum_apply,
    FluctuationGeometry.pairSum_apply]
  exact FluctuationGeometry.pairSum_congr fun 𝒟 B _ _ ↦ D.pairTerm_scaled K m x l 𝒟 B A

end Mayer

variable [DecidableEq T] [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {x : ℝ}

section Parameters

variable {Q Q' : Type*} [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  {O O' : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W}

/-- The functions `f(Z₀; s)` agree for all unions and parameters (Supplement
`def:interpolated-data`, Core `def:fluctuation-activities`(iv)). It suffices to
compare the induced form and source at the given data parameter. -/
theorem paramTerm_scaled_eq (hx : x ≠ 0) (l : P) (a : (T → F) × (T → F))
    (h : ∀ Z₀ s, (O l Z₀ s).IsScaled c (K.bondsIn Z₀) (O' l Z₀ s) x) :
    (D.scaled x).paramTerm K m c O' l (x • a) = D.paramTerm K m c O l a := by
  funext Z₀ s
  rw [paramTerm_def, paramTerm_def, resummedTerm_scaled]
  exact paramIntegral_scaled_eq K c hx a Z₀ _ s (h Z₀ s)

end Parameters

section Activities

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} (K : FluctuationGeometry T ι 𝔊 g.Idx)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  {O O' : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}

/-- The activities agree for any operators inducing the scaled form and source
(Supplement `def:interpolated-data`, Core `def:fluctuation-activities`(v)). -/
theorem activity_scaled_eq_of_isScaled (hx : x ≠ 0) (l : P) (a : (T → F) × (T → F))
    (h : ∀ Z₀ s, (O l Z₀ s).IsScaled c (K.bondsIn Z₀) (O' l Z₀ s) x) :
    activity g G ((D.scaled x).paramTerm K m c O' l (x • a)) =
      activity g G (D.paramTerm K m c O l a) := by
  rw [D.paramTerm_scaled_eq K m c hx l a h]

/-- The scaled endpoint gives exactly the activities of run B (Supplement
`def:interpolated-data`), with mean `x • a` for the scaled data and `a` for the
original data. Taking `a = 0` gives the version without a mean. -/
theorem activity_scaled_eq (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    (hx : x ≠ 0) (l : P) (a : (T → F) × (T → F)) :
    activity g G ((D.scaled x).paramTerm K m c
      (fun p Z₀ s ↦ (O p Z₀ s).scaled x) l (x • a)) =
      activity g G (D.paramTerm K m c O l a) := by
  apply D.activity_scaled_eq_of_isScaled K m c hx l a
  exact fun Z₀ s ↦ (O l Z₀ s).isScaled_scaled c (K.bondsIn Z₀) hx

end Activities

end FluctuationData

end CoreLean.WilsonLoop
