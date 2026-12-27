module

public import CoreLean.WilsonLoop.Core.MarkedPolymerSum
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianNeg

/-!
# The parity of the activities — `lem:activity-parameters`(i)

The Core's `lem:activity-parameters`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`): let
`ι : 𝓛 → 𝓛` be a map and `ε_G` numbers such that `χ_b(-X) = χ_b(X)`,
`𝐕(Y; ιλ, -A) = 𝐕(Y; λ, A)` and `𝒳_G(ιλ, -A) = ε_G 𝒳_G(λ, A)`.  Then
`𝖧_{𝔊'}(Z; ιλ) = Π_{G ∈ 𝔊'} ε_G 𝖧_{𝔊'}(Z; λ)` for every `𝔊' ⊆ 𝔊` and every union `Z`, and
`𝖨(ιλ) = Π_{G ∈ 𝔊} ε_G 𝖨(λ)`, at the background and at a quadruple of the case (b) whose forms
do not depend on `λ`.

The proof is the Core's: the measures `ν_{Q(s)}` and `μ₀` are even, the source `v(s; X)` is odd in
`X`, and the integrand `𝖥(Z₀; ·)` at `ιλ` and `-A` is `Π_G ε_G` times that at `λ` and `A`; the
substitution `A ↦ -A`, `X ↦ -X` gives `f(Z₀; s; ιλ) = Π_G ε_G f(Z₀; s; λ)`, and the activities,
coefficients of these functions and sums of them, follow.

## Main definitions

* `FluctuationData.IsEvenCutoffs`: the cut-offs are even, `χ_b(-X) = χ_b(X)`.
* `FluctuationData.IsParityCompatible D λ λ' ε`: the hypotheses of `lem:activity-parameters`(i) at
  a pair of parameters `(λ, λ')`, the Core's `λ' = ιλ`, and numbers `ε_G`.

## Main statements

* `ParamExp.coeff_const_smul`, `activity_const_smul`, `activity_add`: the coefficients and the
  activity are linear in the family `f(Z₀; ·)` (the scalar multiples without holomorphy);
  `activity_add_of_eqOn`, for families with `f = f₁ + f₂` on the boxes of the coefficients only.
* `ConditioningOperators.condTerm_neg_comp_neg`,
  `ConditioningOperators.condIntegral_neg_comp_neg`, `paramIntegral_neg_comp_neg`: the conditioned
  term and `f(Z₀; s)` are unchanged when the integrand and the mean are reflected.
* `FluctuationData.IsParityCompatible.resummedTerm_neg`: `𝖥(Z₀; λ', -A) = Π_G ε_G 𝖥(Z₀; λ, A)`.
* `FluctuationData.IsParityCompatible.integral_eq_smul`: `𝖨(λ') = Π_G ε_G 𝖨(λ)`.
* `FluctuationData.IsParityCompatible.paramTerm_eq_smul`,
  `FluctuationData.IsParityCompatible.activity_paramTerm_eq_smul`,
  `FluctuationData.IsParityCompatible.activity_restrictParamTerm_eq_smul`,
  `FluctuationData.activity_restrictParamTerm_comp_eq_smul`,
  `FluctuationData.IsParityCompatible.activity_activityRestrict_paramTerm_eq_smul` (the case (b)):
  **`lem:activity-parameters`(i)**, `f(Z₀; s; λ') = Π_G ε_G f(Z₀; s; λ)` and
  `𝖧_{𝔊'}(Z; λ') = Π_{G ∈ 𝔊'} ε_G 𝖧_{𝔊'}(Z; λ)`; the last in the Core's form, for a map `ι` of
  the parameters, at every `λ ∈ 𝓛`, without a mean.

## Implementation notes

* **The hypotheses at a pair of parameters.**  The Core's map `ι : 𝓛 → 𝓛` enters only through the
  pairs `(λ, ιλ)`, `λ ∈ 𝓛`, and the statements are made at one pair `(λ, λ')`
  (`IsParityCompatible D λ λ' ε`); the Core's hypotheses are
  `∀ λ ∈ 𝓛, IsParityCompatible D λ (ιλ) ε` (`activity_restrictParamTerm_comp_eq_smul`).  The
  identities are asked at every field, the data being total functions of the field; the Core asks
  them where `𝐕` and `𝒳_G` are defined.
* **More general than the Core.**  The numbers `ε_G` are any complex numbers (the Core:
  `ε_G ∈ {1, -1}`); the operators are any family with `O(λ') = O(λ)` (the Core: operators which
  do not depend on `λ`, at the background or at a quadruple of the case (b) whose forms do not
  depend on `λ`); and a mean `ã` is allowed, which the reflection takes to `-ã` (the Core's
  activities have `ã = 0 = -ã`).
* **The sub-families `𝔊' ⊆ 𝔊`** are the data with the marks of `𝔊'`
  (`FluctuationData.restrictParamTerm`), which satisfy the hypotheses with the numbers `ε_G`,
  `G ∈ 𝔊'` (`IsParityCompatible.comapMarks`).
* Upstream's `CoreLean.ActivitySymmetry` states the same steps for abstract iterated integrals
  (`activity_sign`, `prod_sign`, `deriv_sign`, `sum_sign`); here they are proved on the objects of
  `def:fluctuation-activities`, through `integral_neg_eq_self`,
  `ContinuousMultilinearMap.map_smul_univ` and `fderiv_const_smul_field`.

## References

* Core, `lem:activity-parameters`(i) and its proof, `def:fluctuation-activities`,
  `eq:conditioned-term`, `eq:mayer-resummed`, `eq:data-integral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset

noncomputable section

namespace CoreLean

/-! ### The coefficients are linear without holomorphy -/

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Finite ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- A partial derivative commutes with a scalar multiple, without differentiability. -/
theorem pd_const_smul (a : ι) (c : ℂ) (g : (ι → ℂ) → E) : pd a (c • g) = c • pd a g := by
  funext s
  have := Fintype.ofFinite ι
  simp only [pd, fderiv_const_smul_field, smul_apply, Pi.smul_apply]

/-- The derivatives in the variables of `σ` commute with a scalar multiple. -/
theorem Dσ_const_smul (l : List ι) (σ : Finset ι) (c : ℂ) (g : (ι → ℂ) → E) :
    Dσ l σ (c • g) = c • Dσ l σ g := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    simp only [Dσ]
    split_ifs
    · rw [pd_const_smul, ih]
    · exact ih g

/-- **The coefficient `f_σ` is homogeneous**, `(c f)_σ = c f_σ`, for every function `f` (the
holomorphic version is `coeff_smul`). -/
theorem coeff_const_smul (σ : Finset ι) (c : ℂ) (f : (ι → ℂ) → E) (s : ι → ℂ) :
    coeff σ (c • f) s = c • coeff σ f s := by
  simp only [coeff, Dσ_const_smul, Pi.smul_apply, integral_smul]

end ParamExp

namespace WilsonLoop

/-! ### The activity is linear in the family of terms -/

section Activity

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- The term `𝖧(Z, Z₀)` is homogeneous in the family `f(Z₀; ·)`. -/
theorem activityTerm_const_smul (c : ℂ) (f : Finset g.Idx → (G.Idx → ℂ) → E')
    (Z : Finset G.Idx) (Z₀ : Finset g.Idx) :
    activityTerm g G (c • f) Z Z₀ = c • activityTerm g G f Z Z₀ :=
  ParamExp.coeff_const_smul _ c (f Z₀) 0

/-- **The activity `𝖧(Z)` is homogeneous** in the family `f(Z₀; ·)`. -/
theorem activity_const_smul (c : ℂ) (f : Finset g.Idx → (G.Idx → ℂ) → E') (Z : Finset G.Idx) :
    activity g G (c • f) Z = c • activity g G f Z := by
  simp only [activity_def, activityTerm_const_smul, smul_sum]

variable {g G} [CompleteSpace E']

/-- **The activity `𝖧(Z)` is additive** in the family `f(Z₀; ·)`, for families holomorphic near
the unit boxes of the pairs `(Z, Z₀)`, at the parameters `0` on the centres. -/
theorem activity_add {f f' : Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx}
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf' : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f' Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G (f + f') Z = activity g G f Z + activity g G f' Z := by
  simp only [activity_def, ← sum_add_distrib]
  refine sum_congr rfl fun Z₀ hZ₀ ↦ ?_
  have h := mem_activityPairs.1 hZ₀
  exact ParamExp.coeff_add (hf Z₀ h) (hf' Z₀ h)

/-- **The activity is additive** in families `f(Z₀; ·)` analytic near the unit boxes of the pairs
`(Z, Z₀)` (at the parameters `0` on the centres) where `f = f₁ + f₂` on these boxes. -/
theorem activity_add_of_eqOn {f f₁ f₂ : Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx}
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf₁ : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f₁ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf₂ : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f₂ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ →
      Set.EqOn (f Z₀) (f₁ Z₀ + f₂ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G f Z = activity g G f₁ Z + activity g G f₂ Z := by
  rw [← activity_add hf₁ hf₂]
  exact activity_congr_of_eqOn hf (fun Z₀ hZ₀ ↦ (hf₁ Z₀ hZ₀).add (hf₂ Z₀ hZ₀)) h

end Activity

/-! ### The reflection of the conditioned term -/

namespace ConditioningOperators

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (O : ConditioningOperators T W) (c : FibrePairing F W)
  (S₀ : Finset T) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **`𝖦` is unchanged under the reflection** of the field `X`, of the mean and of the integrand
(Core, the proof of `lem:activity-parameters`(i)): the source `v(s; X)` is odd in `X`, and the
complex Gaussian `ν_{Q(s)}` is even. -/
theorem condTerm_neg_comp_neg (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ (-a) (fun A ↦ Φ (-A)) (-X) = O.condTerm c S₀ a Φ X := by
  rw [condTerm_def, condTerm_def, map_neg, map_neg, ← neg_add,
    complexGaussianTiltedIntegral_neg_comp_neg]

/-- **`f = ∫ 𝖦 dμ₀` is unchanged under the reflection** of the mean and of the integrand (Core,
the proof of `lem:activity-parameters`(i)): `𝖦` at `-X` is unchanged (`condTerm_neg_comp_neg`),
and the standard Gaussian `μ₀` is even. -/
theorem condIntegral_neg_comp_neg (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ (-a) (fun A ↦ Φ (-A)) = O.condIntegral c S₀ a Φ := by
  rw [condIntegral_def, condIntegral_def,
    ← integral_neg_eq_self (fun X ↦ O.condTerm c S₀ (-a) (fun A ↦ Φ (-A)) (WithLp.ofLp X))]
  simp only [WithLp.ofLp_neg, condTerm_neg_comp_neg]

end ConditioningOperators

section ParamIntegral

variable {T F W Q Q' ι 𝔊 : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
  (O : Finset Q → (Q' → ℂ) → ConditioningOperators T W) (a : (T → F) × (T → F))
  (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ)

/-- `f(Z₀; s)` is homogeneous in the integrand. -/
theorem paramIntegral_smul (z : ℂ) :
    paramIntegral K c O a Z₀ (fun A ↦ z • Φ A) s = z • paramIntegral K c O a Z₀ Φ s :=
  (O Z₀ s).condIntegral_smul c _ _ z _

/-- **`f(Z₀; s)` is unchanged under the reflection** of the mean and of the integrand (Core, the
proof of `lem:activity-parameters`(i)). -/
theorem paramIntegral_neg_comp_neg :
    paramIntegral K c O (-a) Z₀ (fun A ↦ Φ (-A)) s = paramIntegral K c O a Z₀ Φ s := by
  rw [paramIntegral_def, paramIntegral_def,
    ← (O Z₀ s).condIntegral_neg_comp_neg c _
      (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)]
  congr 1
  ext
  simp

end ParamIntegral

/-! ### The hypotheses of `lem:activity-parameters`(i) -/

namespace FluctuationData

section Hypotheses

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [Neg F] (D : FluctuationData T F P ι 𝔊 E)

/-- **The cut-offs are even** (Core, `lem:activity-parameters`(i), `lem:odd-factors`):
`χ_b(-X) = χ_b(X)` for every bond `b` (`Function.Even`). -/
def IsEvenCutoffs : Prop :=
  ∀ b, (D.cutoff b).Even

/-- An even cut-off takes the same value at `X` and `-X`. -/
theorem IsEvenCutoffs.cutoff_neg {D : FluctuationData T F P ι 𝔊 E} (h : D.IsEvenCutoffs) (b : T)
    (X : F) : D.cutoff b (-X) = D.cutoff b X :=
  h b X

variable [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]

/-- **The hypotheses of `lem:activity-parameters`(i) at a pair `(λ, λ')` of parameters**, the
Core's `λ' = ιλ`, with numbers `ε_G`: the cut-offs are even, `𝐕(Y; λ', -A) = 𝐕(Y; λ, A)` and
`𝒳_G(λ', -A) = ε_G 𝒳_G(λ, A)` for all `Y`, `G` and `A`.  The Core's hypotheses for a map
`ι : 𝓛 → 𝓛` are `∀ λ ∈ 𝓛, D.IsParityCompatible λ (ι λ) ε`.  The Core's `ε_G ∈ {1, -1}`; here they
are any complex numbers.  The identities are asked at every field `A`, the data being total
functions of the field; the Core's are asked where `𝐕` and `𝒳_G` are defined, below the
threshold. -/
structure IsParityCompatible (l l' : P) (ε : 𝔊 → ℂ) : Prop where
  /-- The cut-offs are even. -/
  isEvenCutoffs : D.IsEvenCutoffs
  /-- `𝐕(Y; λ', -A) = 𝐕(Y; λ, A)`. -/
  potential_neg : ∀ y A, D.potential y l' (-A) = D.potential y l A
  /-- `𝒳_G(λ', -A) = ε_G 𝒳_G(λ, A)`. -/
  marked_neg : ∀ G A, D.marked G l' (-A) = ε G • D.marked G l A

variable {D} {l l' : P} {ε : 𝔊 → ℂ}

/-- **The data with the marks of a sub-family** satisfy the hypotheses of
`lem:activity-parameters`(i) with the numbers of their marks. -/
theorem IsParityCompatible.comapMarks (h : D.IsParityCompatible l l' ε) {𝔊' : Type*}
    (f : 𝔊' → 𝔊) : (D.comapMarks f).IsParityCompatible l l' (ε ∘ f) :=
  ⟨h.isEvenCutoffs, h.potential_neg, fun G ↦ h.marked_neg (f G)⟩

/-- `𝖬_𝐃(λ', -A) = 𝖬_𝐃(λ, A)`. -/
theorem IsParityCompatible.mayerTerm_neg (h : D.IsParityCompatible l l' ε) (𝒟 : Finset ι)
    (A : T → F) : D.mayerTerm l' 𝒟 (-A) = D.mayerTerm l 𝒟 A := by
  simp only [mayerTerm_eq_prod, h.potential_neg]

/-- The product of the marked factors changes by `Π_G ε_G`:
`m (𝒳_G(λ', -A))_G = Π_G ε_G m (𝒳_G(λ, A))_G`. -/
theorem IsParityCompatible.map_marked_neg [Fintype 𝔊] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (h : D.IsParityCompatible l l' ε) (m : ContinuousMultilinearMap ℂ E E')
    (A : T → F) :
    (m fun G ↦ D.marked G l' (-A)) = (∏ G, ε G) • m fun G ↦ D.marked G l A := by
  simp only [h.marked_neg, m.map_smul_univ]

section Resummed

variable {Q : Type*} [Fintype T] [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')

omit [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] in
/-- The factor of the cut-offs of a pair is even, for even cut-offs. -/
theorem IsEvenCutoffs.cutoffFactor_neg (h : D.IsEvenCutoffs) (𝒟 : Finset ι) (B : Finset T)
    (A : T → F) : D.cutoffFactor K 𝒟 B (-A) = D.cutoffFactor K 𝒟 B A := by
  simp only [cutoffFactor, Pi.neg_apply, h.cutoff_neg]

omit [Fintype T] in
/-- **The integrand with an even factor `𝔠`** changes by `Π_G ε_G`:
`𝔠(-A) 𝖬_𝐃(λ', -A) 𝒳(λ', -A) = Π_G ε_G 𝔠(A) 𝖬_𝐃(λ, A) 𝒳(λ, A)`. -/
theorem IsParityCompatible.factorTerm_neg (h : D.IsParityCompatible l l' ε)
    {𝔠 : (T → F) → ℂ} (h𝔠 : 𝔠.Even) (𝒟 : Finset ι) (A : T → F) :
    D.factorTerm m l' 𝔠 𝒟 (-A) = (∏ G, ε G) • D.factorTerm m l 𝔠 𝒟 A := by
  rw [factorTerm_def, factorTerm_def, h𝔠, h.mayerTerm_neg, h.map_marked_neg, smul_comm]

/-- The term of a pair `(𝐃, P)` changes by `Π_G ε_G`. -/
theorem IsParityCompatible.pairTerm_neg (h : D.IsParityCompatible l l' ε) (𝒟 : Finset ι)
    (B : Finset T) (A : T → F) :
    D.pairTerm K m l' 𝒟 B (-A) = (∏ G, ε G) • D.pairTerm K m l 𝒟 B A :=
  h.factorTerm_neg m (fun A ↦ by rw [h.isEvenCutoffs.cutoffFactor_neg]) 𝒟 A

/-- **`𝖥(Z₀; λ', -A) = Π_G ε_G 𝖥(Z₀; λ, A)`** (Core, the proof of `lem:activity-parameters`(i):
"every factor of a term of `eq:mayer-resummed` other than `𝒳` is a function of the values
`χ_b(±A(b))` and `𝐕(Y; ·)`, which agree, and `𝒳` changes by `Π_G ε_G`"). -/
theorem IsParityCompatible.resummedTerm_neg [Fintype ι] [DecidableEq T]
    (h : D.IsParityCompatible l l' ε) (Z₀ : Finset Q) (A : T → F) :
    D.resummedTerm K m l' Z₀ (-A) = (∏ G, ε G) • D.resummedTerm K m l Z₀ A := by
  simp only [resummedTerm, FluctuationGeometry.pairSum_def, smul_sum]
  exact sum_congr rfl fun p _ ↦ h.pairTerm_neg K m p.1 p.2 A

end Resummed

end Hypotheses

/-! ### The parity of the integral, of `f(Z₀; s)` and of the activities -/

section Integral

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup F] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  {D : FluctuationData T F P ι 𝔊 E} {l l' : P} {ε : 𝔊 → ℂ} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')

/-- **The integrand of `eq:data-integral` changes by `Π_G ε_G`** under `λ ↦ λ'`, `A ↦ -A`. -/
theorem IsParityCompatible.integrand_neg (h : D.IsParityCompatible l l' ε) (A : T → F) :
    D.integrand m l' (-A) = (∏ G, ε G) • D.integrand m l A := by
  simp only [integrand_apply, h.map_marked_neg, Pi.neg_apply, h.isEvenCutoffs.cutoff_neg,
    h.potential_neg, smul_comm _ (∏ G, ε G)]

/-- **The integral of the integrand changes by `Π_G ε_G`** under `λ ↦ λ'`, against every measure
invariant under `A ↦ -A`. -/
theorem IsParityCompatible.integral_integrand_eq_smul [MeasurableSpace F] [BorelSpace F]
    (h : D.IsParityCompatible l l' ε) (μ : Measure (T → F)) [μ.IsNegInvariant] :
    ∫ A, D.integrand m l' A ∂μ = (∏ G, ε G) • ∫ A, D.integrand m l A ∂μ := by
  rw [← integral_neg_eq_self, ← integral_smul]
  simp only [h.integrand_neg]

/-- **`𝖨(λ') = Π_G ε_G 𝖨(λ)`** (Core, `lem:activity-parameters`(i): `𝖨(ιλ) = Π_G ε_G 𝖨(λ)`): the
fluctuation integral changes by `Π_G ε_G`, the Gaussian measure `μ_Q` being even. -/
theorem IsParityCompatible.integral_eq_smul [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (h : D.IsParityCompatible l l' ε) (Q : QuadraticForm ℝ (T → F)) :
    D.integral m Q l' = (∏ G, ε G) • D.integral m Q l :=
  h.integral_integrand_eq_smul m _

end Integral

section ParamTerm

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  {D : FluctuationData T F P ι 𝔊 E} {l l' : P} {ε : 𝔊 → ℂ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (K : FluctuationGeometry T ι 𝔊 Q) (m : ContinuousMultilinearMap ℂ E E')
  (c : FibrePairing F W) {O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W}

/-- **`f(Z₀; s; λ') = Π_G ε_G f(Z₀; s; λ)`** (Core, the proof of `lem:activity-parameters`(i)),
for operators with `O(λ') = O(λ)` (the Core's operators do not depend on `λ`), with the mean
reflected (the Core's has no mean). -/
theorem IsParityCompatible.paramTerm_eq_smul (h : D.IsParityCompatible l l' ε) (hO : O l' = O l)
    (a : (T → F) × (T → F)) :
    D.paramTerm K m c O l' (-a) = (∏ G, ε G) • D.paramTerm K m c O l a := by
  funext Z₀ s
  have hΦ : D.resummedTerm K m l' Z₀ = fun A ↦ (∏ G, ε G) • D.resummedTerm K m l Z₀ (-A) := by
    funext A
    rw [← h.resummedTerm_neg, neg_neg]
  simp only [Pi.smul_apply, paramTerm_def, hO, hΦ, paramIntegral_smul, paramIntegral_neg_comp_neg]

end ParamTerm

section Activity

variable {T F P ι 𝔊 W : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] {D : FluctuationData T F P ι 𝔊 E} {l l' : P} {ε : 𝔊 → ℂ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}

/-- **`lem:activity-parameters`(i)**: `𝖧(Z; λ') = Π_G ε_G 𝖧(Z; λ)` for every union `Z` of cubes
of `π_{n+1}`, for operators with `O(λ') = O(λ)`, with the mean reflected. -/
theorem IsParityCompatible.activity_paramTerm_eq_smul [Fintype 𝔊]
    (m : ContinuousMultilinearMap ℂ E E') (h : D.IsParityCompatible l l' ε) (hO : O l' = O l)
    (a : (T → F) × (T → F)) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l' (-a)) Z =
      (∏ i, ε i) • activity g G (D.paramTerm K m c O l a) Z := by
  rw [h.paramTerm_eq_smul K m c hO, activity_const_smul]

/-- **`lem:activity-parameters`(i) in the case (b)**: `𝖧(Z; λ') = Π_G ε_G 𝖧(Z; λ)` for the
activity formed at a quadruple of the case (b) for `Z` (of `f(Z₀; ·)` restricted to `Z`,
`activityRestrict`), for operators with `O(λ') = O(λ)`, with the mean reflected. -/
theorem IsParityCompatible.activity_activityRestrict_paramTerm_eq_smul [Fintype 𝔊]
    (m : ContinuousMultilinearMap ℂ E E') (h : D.IsParityCompatible l l' ε) (hO : O l' = O l)
    (a : (T → F) × (T → F)) (Z : Finset G.Idx) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l' (-a))) Z =
      (∏ i, ε i) • activity g G (activityRestrict g G Z (D.paramTerm K m c O l a)) Z := by
  rw [h.paramTerm_eq_smul K m c hO, activityRestrict_smul, activity_const_smul]

/-- **`lem:activity-parameters`(i)**, for every sub-family `𝔊'` of the marks:
`𝖧_{𝔊'}(Z; λ') = Π_{G ∈ 𝔊'} ε_G 𝖧_{𝔊'}(Z; λ)` for any product `f` of the marked factors of `𝔊'`
and every union `Z` of cubes of `π_{n+1}`, for operators with `O(λ') = O(λ)`, with the mean
reflected. -/
theorem IsParityCompatible.activity_restrictParamTerm_eq_smul (S : Set 𝔊) [Fintype S]
    (f : ContinuousMultilinearMap ℂ (fun x : S ↦ E x) E') (h : D.IsParityCompatible l l' ε)
    (hO : O l' = O l) (a : (T → F) × (T → F)) (Z : Finset G.Idx) :
    activity g G (D.restrictParamTerm K S f c O l' (-a)) Z =
      (∏ i : S, ε i) • activity g G (D.restrictParamTerm K S f c O l a) Z :=
  (h.comapMarks Subtype.val).activity_paramTerm_eq_smul (K.restrictMarks S) c f hO a Z

/-- **`lem:activity-parameters`(i)**, the Core's statement: for a map `ι` of the parameters with
the hypotheses at every `λ ∈ 𝓛` and operators which do not depend on `λ`,
`𝖧_{𝔊'}(Z; ιλ) = Π_{G ∈ 𝔊'} ε_G 𝖧_{𝔊'}(Z; λ)` for every sub-family `𝔊'` of the marks, any
product `f` of its marked factors, every union `Z` of cubes of `π_{n+1}` and every `λ ∈ 𝓛`. -/
theorem activity_restrictParamTerm_comp_eq_smul {𝓛 : Set P} {ι' : P → P}
    (h : ∀ l ∈ 𝓛, D.IsParityCompatible l (ι' l) ε) (O₀ : Finset g.Idx → (G.Idx → ℂ) →
      ConditioningOperators T W) (S : Set 𝔊) [Fintype S]
    (f : ContinuousMultilinearMap ℂ (fun x : S ↦ E x) E') {l : P} (hl : l ∈ 𝓛)
    (Z : Finset G.Idx) :
    activity g G (D.restrictParamTerm K S f c (fun _ ↦ O₀) (ι' l) 0) Z =
      (∏ i : S, ε i) • activity g G (D.restrictParamTerm K S f c (fun _ ↦ O₀) l 0) Z := by
  simpa using (h l hl).activity_restrictParamTerm_eq_smul K c S f (O := fun _ ↦ O₀) rfl 0 Z

end Activity

end FluctuationData

end WilsonLoop

end CoreLean
