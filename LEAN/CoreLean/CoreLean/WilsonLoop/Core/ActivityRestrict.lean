module

public import CoreLean.WilsonLoop.Core.ActivitySumFactors
public import CoreLean.WilsonLoop.Core.FluctuationIdentity
public import CoreLean.WilsonLoop.Core.ParameterCoefficientProd

@[expose] public section

/-!
# The activities of the case (b) — `lem:activity-term`(b), `lem:activity-sum`(i)–(iii)(b)

In the case (b) of `lem:activity-term` and of `lem:activity-sum` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`), the quadruple, and with it the operators and the terms
`f_{𝐃,P}`, are given for one polymer `Z` of `π_{n+1}`: for a nonempty union `Z₀` of cubes of `π_n`
with `Z'₀ ⊆ Z` the terms are defined and holomorphic for `s ∈ ℂ^σ`, `σ = Z \ Z'₀`, extended by zero
to `σ₀`, and the activity `𝖧(Z)` reads them there only.

The coefficient `f_σ` of Lean (`ParamExp.coeff`) is formed from `fderiv`, which reads a function on
a neighbourhood of the box of `σ`, not on the slice `ℂ^σ`.  So the activity of a family known on
the slices only is formed from the family **restricted to `Z`**: the function `f(Z₀; ·)` of a pair
`(Z, Z₀)` precomposed with `s ↦ (Z \ Z'₀).piecewise s 0`, which forgets the parameters outside
`σ` (the Core's "`s ∈ ℂ^σ` extended by zero"), and `0` at the other unions `Z₀`, which `𝖧(Z)` does
not read (`activityRestrict`, and `FluctuationGeometry.restrictTerms` for the terms of the pairs
`(𝐃, P)`).  The restricted family lives on the polydisc of all the parameters outside the centre,
where the summation of `lem:activity-sum` (`IsBoundedActivityTermFamily`) applies unchanged; and
for a family holomorphic on that polydisc (the case (a)) the restriction does not change the
activity (`activity_activityRestrict`, `ActivityConditions.activity_pairSum_restrictTerms`).

## Main definitions

* `activityRestrict`: a family `f(Z₀; ·)` read on the parameters of a polymer `Z`;
  `activityRestrictLinearMap`, the restriction as a linear map (`activityRestrict_add`,
  `activityRestrict_smul`, …, from `activityRestrict_comp_of_zero` and
  `activityRestrict_comp_of_zero₂`); `activityRestrict_eq_indicator`, the restriction as an
  indicator function (`Set.indicator`).
* `FluctuationGeometry.restrictTerms`: the same for the terms `f̃_{𝐃,P}` of the pairs.
* `IsActivityTermFamilyOn`, `IsBoundedActivityTermFamilyOn`: **the families of terms of the case
  (b)**: for the pairs `(𝐃, P)` whose union is that of an activity pair of `Z`, holomorphic in
  `(s, λ)` and bounded on the polydisc of the parameters of `Z \ Z'₀`.
* `IsActivityOperatorsOn`: the operators of a quadruple of the case (b) for `Z`; the background
  bounds give them (`IsBackgroundActivityOperators.isActivityOperatorsOn`).

## Main statements

* `activity_activityRestrict`: the restriction does not change the activity of a family analytic
  on the boxes of the coefficients.
* `FluctuationGeometry.pairSum_restrictTerms`: the sum over the pairs of `Z₀` of the restricted
  terms is the restriction of their sum.
* `IsActivityTermFamilyOn.restrictTerms`, `IsBoundedActivityTermFamilyOn.restrictTerms`: **a family
  of the case (b), restricted to `Z`, is a family of terms of `lem:activity-sum`**, with the same
  bound.
* `IsActivityTermFamily.isActivityTermFamilyOn`: a family of the case (a) is one of the case (b);
  `ActivityConditions.activity_pairSum_restrictTerms`: its restriction has the same activity.
* `FluctuationData.isBoundedActivityTermFamilyOn_of_isFactorTermBoundedOn`,
  `FluctuationData.activity_activityRestrict_paramTerm_eq_of_isFactorTermBoundedOn`: for terms with
  a mean `a(λ)` holomorphic and bounded on the polydiscs of the case (b), the family of the terms is
  one of the case (b), and the activity with the mean in the case (b) is that of the sum of its
  restricted terms; the forms at the mean `0` below, and those with a mean of
  `Core/MeanIntegral.lean`, are their cases.
* `FluctuationData.eqOn_activityRestrict_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn`,
  `FluctuationData.analyticOnNhd_activityRestrict_paramTerm_of_isFactorTermBoundedOn`: for such
  terms `f(Z₀; ·)` with the mean, restricted to `Z`, is the sum of its restricted terms on the
  polydisc at an activity pair, and analytic there.
* `IsActivityTermConstants.isBoundedActivityTermFamilyOn_factorParamTerm`: **`lem:activity-term`
  in the case (b)**: with the bounds of the operators of the activity pairs of `Z` on the
  polydiscs of `Z \ Z'₀`, the terms `f_{𝐃,P,𝔠}` form a family of the case (b).
* `IsActivityTermConstants.differentiableOn_activityRestrict_paramTerm`: **`lem:activity-term`(b),
  summed over the pairs** (the proof of `lem:activity-sum`, "The terms"): `f(Z₀; ·)` restricted to
  `Z` is holomorphic on the polydisc of all the parameters outside the centre.  It extends
  `lem:fluctuation-identity`(i), which the Core states at the background only;
  `analyticOnNhd_activityRestrict_paramTerm` is its form at a fixed `λ`.
* `IsActivityTermConstants.activity_activityRestrict_paramTerm_eq_activity`: at the background the
  restriction does not change the activity `𝖧(Z)`.
* `IsActivitySetting.norm_activity_pairSum_restrictTerms_le`: **`lem:activity-sum`(iii) in the case
  (b)**, and `_sharp`, (iv) for it;
  `IsActivityTermConstants.norm_activity_activityRestrict_paramTermOfFactors_le`: **(ii) in the
  case (b)**; `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le`: **(i) in
  the case (b)**, with `activity_activityRestrict_paramTerm_eq`, `𝖧(Z) = 𝖧_𝔠(Z)` for the factors of
  the cut-offs; the holomorphy in `λ` of the three activities.

## Implementation notes

* **`lem:fluctuation-identity` is stated at the background only**; it has no case (b).  For the case
  (b) the activity reads only the coefficient of `σ = Z \ Z'₀` at the activity pairs of `Z`, for
  which every component of `Z'₀ ∪ σ = Z` contains one of `Z'₀` by the definition of the pairs
  (`IsActivityPair`), and the restricted family vanishes at the other unions `Z₀`; so no analogue
  of `lem:fluctuation-identity`(ii) is needed.
* **The operators** of the case (b) are the named Prop `IsActivityOperatorsOn`: the bounds of the
  walk expansions (`IsActivityOperators`) at the activity pairs of `Z`, with `σ = Z \ Z'₀`, owed by
  the walk families of a step at the quadruples of the case (b).

## References

* Core, `lem:activity-term` (the case (b)), `lem:activity-sum` (the case (b); the proof, "The
  terms"), `lem:fluctuation-identity`(i), `def:fluctuation-activities`(v),
  `lem:parameter-expansion`.
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The restriction of a family to the parameters of a polymer -/

section Restrict

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {E' : Type*} [Zero E']

/-- **A family `f(Z₀; ·)` read on the parameters of a polymer `Z`** (Core, the case (b) of
`lem:activity-term` and `lem:activity-sum`: the terms are given for `s ∈ ℂ^σ`, `σ = Z \ Z'₀`,
extended by zero): at a union `Z₀` of an activity pair `(Z, Z₀)` (`IsActivityPair`), the function
`s ↦ f(Z₀; (Z \ Z'₀).piecewise s 0)`, which forgets the parameters outside `Z \ Z'₀`, and `0` at the
other unions `Z₀`.  Its activity `activity g G (activityRestrict g G Z f) Z` is the Core's `𝖧(Z)` of
the case (b), for families `f(Z₀; ·)` known on the slices `ℂ^σ` only; for families analytic on the
boxes of the coefficients it is the activity of `f` (`activity_activityRestrict`). -/
def activityRestrict (Z : Finset G.Idx) (f : Finset g.Idx → (G.Idx → ℂ) → E') :
    Finset g.Idx → (G.Idx → ℂ) → E' := fun Z₀ s ↦
  if IsActivityPair g G Z Z₀ then f Z₀ ((Z \ CubeGrid.activityCentre g G Z₀).piecewise s 0)
  else 0

variable {g G} {Z : Finset G.Idx} {f : Finset g.Idx → (G.Idx → ℂ) → E'} {Z₀ : Finset g.Idx}

theorem activityRestrict_of_isActivityPair (h : IsActivityPair g G Z Z₀) (s : G.Idx → ℂ) :
    activityRestrict g G Z f Z₀ s = f Z₀ ((Z \ CubeGrid.activityCentre g G Z₀).piecewise s 0) :=
  ite_eq_left h

theorem activityRestrict_of_not_isActivityPair (h : ¬IsActivityPair g G Z Z₀) :
    activityRestrict g G Z f Z₀ = 0 :=
  funext fun _ ↦ ite_eq_right h

/-- **The restriction is an indicator function**: that of the unions `Z₀` of the activity pairs
of `Z`, of `Z₀ ↦ f(Z₀; (Z \ Z'₀).piecewise · 0)`; the lemmas below are those of
`Set.indicator` (`Set.indicator_comp_of_zero`, `Set.indicator_add`, …), with weaker hypotheses on
the values. -/
theorem activityRestrict_eq_indicator (f : Finset g.Idx → (G.Idx → ℂ) → E') :
    activityRestrict g G Z f = {Z₀ | IsActivityPair g G Z Z₀}.indicator
      fun Z₀ s ↦ f Z₀ ((Z \ CubeGrid.activityCentre g G Z₀).piecewise s 0) := by
  funext Z₀
  by_cases h : IsActivityPair g G Z Z₀
  · rw [Set.indicator_of_mem (s := {Z₀ | IsActivityPair g G Z Z₀}) h]
    exact funext (activityRestrict_of_isActivityPair h)
  · rw [Set.indicator_of_notMem (s := {Z₀ | IsActivityPair g G Z Z₀}) h,
      activityRestrict_of_not_isActivityPair h]

/-- **The restriction commutes with a map `φ` with `φ 0 = 0`**, applied to the values. -/
theorem activityRestrict_comp_of_zero {E₁ E₂ : Type*} [Zero E₁] [Zero E₂] (φ : E₁ → E₂)
    (hφ : φ 0 = 0) (f : Finset g.Idx → (G.Idx → ℂ) → E₁) :
    activityRestrict g G Z (fun Z₀ s ↦ φ (f Z₀ s)) =
      fun Z₀ s ↦ φ (activityRestrict g G Z f Z₀ s) := by
  funext Z₀ s
  by_cases h : IsActivityPair g G Z Z₀
  · simp only [activityRestrict_of_isActivityPair h]
  · simp only [activityRestrict_of_not_isActivityPair h, Pi.zero_apply, hφ]

/-- **The restriction commutes with a map `φ` of two values with `φ 0 0 = 0`.** -/
theorem activityRestrict_comp_of_zero₂ {E₁ E₂ E₃ : Type*} [Zero E₁] [Zero E₂] [Zero E₃]
    (φ : E₁ → E₂ → E₃) (hφ : φ 0 0 = 0) (f : Finset g.Idx → (G.Idx → ℂ) → E₁)
    (f' : Finset g.Idx → (G.Idx → ℂ) → E₂) :
    activityRestrict g G Z (fun Z₀ s ↦ φ (f Z₀ s) (f' Z₀ s)) =
      fun Z₀ s ↦ φ (activityRestrict g G Z f Z₀ s) (activityRestrict g G Z f' Z₀ s) := by
  funext Z₀ s
  by_cases h : IsActivityPair g G Z Z₀
  · simp only [activityRestrict_of_isActivityPair h]
  · simp only [activityRestrict_of_not_isActivityPair h, Pi.zero_apply, hφ]

/-- **The restriction commutes with scalar multiplication.** -/
theorem activityRestrict_smul {R : Type*} [SMulZeroClass R E'] (c : R)
    (f : Finset g.Idx → (G.Idx → ℂ) → E') :
    activityRestrict g G Z (c • f) = c • activityRestrict g G Z f :=
  activityRestrict_comp_of_zero (c • ·) (smul_zero c) f

end Restrict

/-! ### The restriction is linear -/

section RestrictLinear

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z : Finset G.Idx} {E₁ : Type*}

@[simp]
theorem activityRestrict_zero [Zero E₁] :
    activityRestrict g G Z (0 : Finset g.Idx → (G.Idx → ℂ) → E₁) = 0 :=
  activityRestrict_comp_of_zero (fun _ : E₁ ↦ (0 : E₁)) rfl 0

theorem activityRestrict_add [AddZeroClass E₁] (f f' : Finset g.Idx → (G.Idx → ℂ) → E₁) :
    activityRestrict g G Z (f + f') = activityRestrict g G Z f + activityRestrict g G Z f' :=
  activityRestrict_comp_of_zero₂ (· + ·) (add_zero 0) f f'

theorem activityRestrict_neg [NegZeroClass E₁] (f : Finset g.Idx → (G.Idx → ℂ) → E₁) :
    activityRestrict g G Z (-f) = -activityRestrict g G Z f :=
  activityRestrict_comp_of_zero (-·) neg_zero f

theorem activityRestrict_sub [SubNegZeroMonoid E₁] (f f' : Finset g.Idx → (G.Idx → ℂ) → E₁) :
    activityRestrict g G Z (f - f') = activityRestrict g G Z f - activityRestrict g G Z f' :=
  activityRestrict_comp_of_zero₂ (· - ·) (sub_zero 0) f f'

variable (g G) in
/-- **The restriction to `Z` as a linear map** of the families `f(Z₀; ·)`. -/
@[simps]
def activityRestrictLinearMap (R : Type*) [Semiring R] [AddCommMonoid E₁] [Module R E₁]
    (Z : Finset G.Idx) :
    (Finset g.Idx → (G.Idx → ℂ) → E₁) →ₗ[R] Finset g.Idx → (G.Idx → ℂ) → E₁ where
  toFun := activityRestrict g G Z
  map_add' := activityRestrict_add
  map_smul' := activityRestrict_smul

end RestrictLinear

section RestrictActivity

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {Z : Finset G.Idx} {f : Finset g.Idx → (G.Idx → ℂ) → E'} {Z₀ : Finset g.Idx}

/-- **The term `𝖧(Z, Z₀)` of the restricted family** is the coefficient of `σ = Z \ Z'₀` of
`s ↦ f(Z₀; σ.piecewise s 0)`. -/
theorem activityTerm_activityRestrict (h : IsActivityPair g G Z Z₀) :
    activityTerm g G (activityRestrict g G Z f) Z Z₀ =
      ParamExp.coeff (Z \ CubeGrid.activityCentre g G Z₀)
        (fun s ↦ f Z₀ ((Z \ CubeGrid.activityCentre g G Z₀).piecewise s 0)) 0 := by
  rw [activityTerm_def]
  exact congrArg (ParamExp.coeff _ · 0) (funext (activityRestrict_of_isActivityPair h))

variable [CompleteSpace E']

/-- For `f(Z₀; ·)` analytic on the box of the coefficient of `Z \ Z'₀`, the restriction does not
change the term `𝖧(Z, Z₀)`. -/
theorem activityTerm_activityRestrict_of_analyticOnNhd (h : IsActivityPair g G Z Z₀)
    (hf : AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activityTerm g G (activityRestrict g G Z f) Z Z₀ = activityTerm g G f Z Z₀ := by
  rw [activityTerm_activityRestrict h, activityTerm_def, ParamExp.coeff_comp_piecewise hf]

/-- **The restriction does not change the activity** of a family analytic on the boxes of the
coefficients of its activity pairs (the case (a) of `lem:activity-term`, where the terms are
holomorphic on the polydisc of all the parameters outside the centre). -/
theorem activity_activityRestrict
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G (activityRestrict g G Z f) Z = activity g G f Z :=
  activity_congr fun Z₀ h ↦ activityTerm_activityRestrict_of_analyticOnNhd h (hf Z₀ h)

end RestrictActivity

/-! ### The holomorphy and the bounds of a restricted family -/

/-- **Forgetting the parameters outside `σ` maps the polydisc of all the parameters outside the
centre into the polydisc of `σ`.** -/
theorem CubeGrid.mapsTo_piecewise_activityPolydisc_compl {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (R : ℝ) :
    Set.MapsTo (fun s : G.Idx → ℂ ↦ σ.piecewise s 0)
      (activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R) (activityPolydisc g G Z₀ σ R) :=
  fun s hs Δ hΔ ↦
    ⟨fun hσ ↦ by simpa [hσ] using (hs Δ hΔ).1 (Finset.mem_compl.2 hΔ), fun hσ ↦ by simp [hσ]⟩

section RestrictBounds

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {P E' : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Z : Finset G.Idx}
  {Z₀ : Finset g.Idx} {κ₁ : ℝ} {𝓛 : Set P} {F : P → Finset g.Idx → (G.Idx → ℂ) → E'}

/-- **A restricted family is holomorphic on the polydisc of all the parameters outside the
centre** if, at an activity pair `(Z, Z₀)`, `f(Z₀; ·)` is holomorphic in `(s, λ)` on the polydisc
of the parameters of `Z \ Z'₀`. -/
theorem differentiableOn_activityRestrict
    (hF : IsActivityPair g G Z Z₀ → DifferentiableOn ℂ (fun x ↦ F x.2 Z₀ x.1)
      (CubeGrid.activityDomain g G Z₀ (Z \ CubeGrid.activityCentre g G Z₀) κ₁ 𝓛)) :
    DifferentiableOn ℂ (fun x ↦ activityRestrict g G Z (F x.2) Z₀ x.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛) := by
  by_cases h : IsActivityPair g G Z Z₀
  · set σ := Z \ CubeGrid.activityCentre g G Z₀
    have hp : Differentiable ℂ fun x : (G.Idx → ℂ) × P ↦ (σ.piecewise x.1 0, x.2) :=
      fun x ↦ ((analyticAt_id.finsetPiecewise analyticAt_const).differentiableAt.comp x
        differentiableAt_fst).prodMk differentiableAt_snd
    have hmaps : Set.MapsTo (fun x : (G.Idx → ℂ) × P ↦ (σ.piecewise x.1 0, x.2))
        (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛)
        (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) := fun x hx ↦
      ⟨CubeGrid.mapsTo_piecewise_activityPolydisc_compl Z₀ σ _ hx.1, hx.2⟩
    exact ((hF h).comp hp.differentiableOn hmaps).congr fun x _ ↦
      activityRestrict_of_isActivityPair h x.1
  · simp only [activityRestrict_of_not_isActivityPair h, Pi.zero_apply]
    exact differentiableOn_const 0

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℂ E'] in
/-- **A restricted family is bounded on the polydisc of all the parameters outside the centre** by
every `C ≥ 0` which bounds `f(Z₀; ·)`, at an activity pair `(Z, Z₀)`, on the polydisc of the
parameters of `Z \ Z'₀`. -/
theorem norm_activityRestrict_le {C : ℝ} (hC : 0 ≤ C)
    (hF : IsActivityPair g G Z Z₀ → ∀ x ∈ CubeGrid.activityDomain g G Z₀
      (Z \ CubeGrid.activityCentre g G Z₀) κ₁ 𝓛, ‖F x.2 Z₀ x.1‖ ≤ C)
    {x : (G.Idx → ℂ) × P}
    (hx : x ∈ CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛) :
    ‖activityRestrict g G Z (F x.2) Z₀ x.1‖ ≤ C := by
  by_cases h : IsActivityPair g G Z Z₀
  · rw [activityRestrict_of_isActivityPair h]
    exact hF h (_, x.2)
      ⟨CubeGrid.mapsTo_piecewise_activityPolydisc_compl Z₀ _ _ hx.1, hx.2⟩
  · simpa [activityRestrict_of_not_isActivityPair h] using hC

end RestrictBounds

/-! ### The terms of the pairs restricted to a polymer -/

namespace FluctuationGeometry

section Restrict

variable {T ι 𝔊 P E' : Type*} [Fintype 𝔊] [Zero E'] {n : ℕ} [NeZero n]
  (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx)

/-- **The terms `f̃_{𝐃,P}` of the case (b), read on the parameters of a polymer `Z`** (Core, the
case (b) of `lem:activity-term` and `lem:activity-sum`(iii)): the term of a pair `(𝐃, P)`
restricted to `Z` at its union `Z₀ = Z₀(𝐃, P)` (`activityRestrict`):
`s ↦ f̃_{𝐃,P}((Z \ Z'₀).piecewise s 0)` if `(Z, Z₀)` is an activity pair, and `0` otherwise.

This is the Lean meaning of the Core's activity `H̃(Z)` of the case (b), whose terms are given on
the parameters of `Z` only: the coefficients `f_σ` (`ParamExp.coeff`, formed from `fderiv`) read a
function near the box of `σ`, not on the slice `ℂ^σ` on which the Core's terms are known.  The
restricted terms live on the polydisc of all the parameters outside `Z'₀`, where the summation of
`lem:activity-sum` applies (`IsBoundedActivityTermFamilyOn.restrictTerms`); for terms holomorphic
there (the case (a)) the restriction does not change the activity
(`ActivityConditions.activity_pairSum_restrictTerms`). -/
def restrictTerms (Z : Finset G.Idx) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') :
    P → Finset ι → Finset T → (G.Idx → ℂ) → E' :=
  fun l 𝒟 B ↦ activityRestrict g G Z (fun _ ↦ f l 𝒟 B) (K.pairUnion 𝒟 B)

theorem restrictTerms_def (Z : Finset G.Idx) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E')
    (l : P) (𝒟 : Finset ι) (B : Finset T) :
    K.restrictTerms g G Z f l 𝒟 B = activityRestrict g G Z (fun _ ↦ f l 𝒟 B) (K.pairUnion 𝒟 B) :=
  rfl

end Restrict

variable {T ι 𝔊 P E' : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [AddCommMonoid E'] {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}

/-- **The sum over the pairs of the restricted terms is the restriction of the sum**:
`Σ_{Z₀(𝐃, P) = Z₀} f̃_{𝐃,P}` restricted to `Z`. -/
theorem pairSum_restrictTerms (Z : Finset G.Idx)
    (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') (l : P) :
    K.pairSum (K.restrictTerms g G Z f l) = activityRestrict g G Z (K.pairSum (f l)) := by
  funext Z₀ s
  rw [pairSum_apply]
  by_cases h : IsActivityPair g G Z Z₀
  · rw [activityRestrict_of_isActivityPair h, pairSum_apply]
    refine pairSum_congr fun 𝒟 B _ hZ ↦ ?_
    subst hZ
    exact activityRestrict_of_isActivityPair h s
  · rw [activityRestrict_of_not_isActivityPair h, Pi.zero_apply]
    refine pairSum_eq_zero fun 𝒟 B _ hZ ↦ ?_
    subst hZ
    rw [restrictTerms_def, activityRestrict_of_not_isActivityPair h, Pi.zero_apply]

end FluctuationGeometry

/-! ### The families of terms of the case (b) -/

section TermFamilyOn

variable {T ι 𝔊 P E' : Type*} [Fintype T] [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]

/-- **A family of terms of the case (b) for a polymer `Z`** (Core, `lem:activity-sum`(iii) in the
case (b): functions `f̃_{𝐃,P}` "on the same polydiscs, holomorphic in `(s, λ)`", the polydiscs of
the case (b) of `lem:activity-term`): for every pair `(𝐃, P)` whose union `Z₀ = Z₀(𝐃, P)` is that
of an activity pair `(Z, Z₀)`, the term `(s, λ) ↦ f̃_{𝐃,P}(λ)(s)` is holomorphic on the polydisc
`|s(Δ)| < e^{κ₁+1}` of the parameters `Δ` of `Z \ Z'₀` (the others outside `Z'₀` vanishing), times
`𝓛`.  Restricted to `Z` it is a family of terms of `lem:activity-sum`
(`IsActivityTermFamilyOn.restrictTerms`). -/
structure IsActivityTermFamilyOn (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (κ₁ : ℝ) (𝓛 : Set P) (Z : Finset G.Idx) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') :
    Prop where
  /-- The term of every pair of an activity pair of `Z` is holomorphic in `(s, λ)` on the
  domain of the parameters of `Z \ Z'₀`. -/
  differentiableOn : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
    DifferentiableOn ℂ (fun x ↦ f x.2 𝒟 B x.1) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛)

/-- **A family of terms of the case (b) for a polymer `Z`, bounded by `C`** (Core,
`lem:activity-sum`(iii) in the case (b), with `C 𝐃 P` the bound `e^{θ #(Z₀)}` times the right side
of `eq:activity-term-general`): `IsActivityTermFamilyOn`, and `‖f̃_{𝐃,P}(λ)(s)‖ ≤ C 𝐃 P` on the
domain of the parameters of `Z \ Z'₀` of every pair of an activity pair of `Z`. -/
structure IsBoundedActivityTermFamilyOn (g G : CubeGrid n)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (κ₁ : ℝ) (𝓛 : Set P) (Z : Finset G.Idx)
    (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') (C : Finset ι → Finset T → ℝ) : Prop
    extends IsActivityTermFamilyOn g G K κ₁ 𝓛 Z f where
  /-- The term of every pair of an activity pair of `Z` is bounded by `C` on the domain of the
  parameters of `Z \ Z'₀`. -/
  norm_le : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
    ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛, ‖f x.2 𝒟 B x.1‖ ≤ C 𝒟 B

variable {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ₁ : ℝ} {𝓛 : Set P}
  {Z : Finset G.Idx} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {C : Finset ι → Finset T → ℝ}

/-- **A family of the case (a) is one of the case (b)**, for every polymer `Z`: the polydisc of
the parameters of `Z \ Z'₀` lies in that of all the parameters outside `Z'₀`. -/
theorem IsActivityTermFamily.isActivityTermFamilyOn (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (Z : Finset G.Idx) : IsActivityTermFamilyOn g G K κ₁ 𝓛 Z f where
  differentiableOn 𝒟 B hB h := (hf.differentiableOn 𝒟 B hB h.nonempty).mono
    (CubeGrid.activityDomain_subset_compl _ _ κ₁ 𝓛)

/-- **A bounded family of the case (a) is one of the case (b)**, for every polymer `Z`. -/
theorem IsBoundedActivityTermFamily.isBoundedActivityTermFamilyOn
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) (Z : Finset G.Idx) :
    IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f C where
  toIsActivityTermFamilyOn := hf.toIsActivityTermFamily.isActivityTermFamilyOn Z
  norm_le 𝒟 B hB h x hx := hf.norm_le 𝒟 B hB h.nonempty x
    (CubeGrid.activityDomain_subset_compl _ _ κ₁ 𝓛 hx)

/-- A family of the case (b) bounded by `C` is bounded by every `C'` which is larger at the pairs
of the activity pairs of `Z`. -/
theorem IsBoundedActivityTermFamilyOn.mono_bound
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f C) {C' : Finset ι → Finset T → ℝ}
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) → C 𝒟 B ≤ C' 𝒟 B) :
    IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f C' where
  toIsActivityTermFamilyOn := hf.toIsActivityTermFamilyOn
  norm_le 𝒟 B hB hp x hx := (hf.norm_le 𝒟 B hB hp x hx).trans (h 𝒟 B hB hp)

/-- The bound of a family of the case (b) is nonnegative at the pairs of the activity pairs of `Z`,
for nonempty `𝓛`: it bounds the norm of the term at `s = 0`. -/
theorem IsBoundedActivityTermFamilyOn.nonneg (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f C)
    {l : P} (hl : l ∈ 𝓛) {𝒟 : Finset ι} {B : Finset T} (hB : B ⊆ K.outerBonds 𝒟)
    (hp : IsActivityPair g G Z (K.pairUnion 𝒟 B)) : 0 ≤ C 𝒟 B :=
  (norm_nonneg _).trans (hf.norm_le 𝒟 B hB hp (0, l) ⟨by simp [Real.exp_pos], hl⟩)

/-- **A family of the case (b), restricted to `Z`, is a family of terms of `lem:activity-sum`**
(Core, the case (b) of `lem:activity-sum`(iii)): the restricted terms
(`FluctuationGeometry.restrictTerms`) are holomorphic on the polydisc of all the parameters outside
the centre. -/
theorem IsActivityTermFamilyOn.restrictTerms (hf : IsActivityTermFamilyOn g G K κ₁ 𝓛 Z f) :
    IsActivityTermFamily g G K κ₁ 𝓛 (K.restrictTerms g G Z f) where
  differentiableOn 𝒟 B hB _ :=
    differentiableOn_activityRestrict (F := fun l _ ↦ f l 𝒟 B) (hf.differentiableOn 𝒟 B hB)

/-- **A bounded family of the case (b), restricted to `Z`, is a bounded family of terms of
`lem:activity-sum`** with the same bound `C ≥ 0` (Core, the case (b) of `lem:activity-sum`(iii)):
the summation of `lem:activity-sum` (`IsActivitySetting.norm_activity_pairSum_le` and its
variants) applies to it, and bounds the Core's `H̃(Z)` of the case (b),
`activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z`. -/
theorem IsBoundedActivityTermFamilyOn.restrictTerms
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f C)
    (hC : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty → 0 ≤ C 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (K.restrictTerms g G Z f) C where
  toIsActivityTermFamily := hf.toIsActivityTermFamilyOn.restrictTerms
  norm_le 𝒟 B hB hZ₀ _ hx :=
    norm_activityRestrict_le (F := fun l _ ↦ f l 𝒟 B) (hC 𝒟 B hB hZ₀) (hf.norm_le 𝒟 B hB) hx

/-- **A family of the case (b) bounded by `e^{θ #(Z₀)}` times the right side of
`eq:activity-term-general`, restricted to `Z`, is a bounded family of terms of
`lem:activity-sum`**, with any numbers `K'_𝔠 ≥ 0` which are at least `K_𝔠` at the pairs of the
activity pairs of `Z` (Core, the case (b) of `lem:activity-sum`(iii) and of
`lem:marked-activity`): `H̃(Z)` does not read the numbers of the other pairs, where the restricted
terms vanish. -/
theorem IsBoundedActivityTermFamilyOn.restrictTerms_activityTermBound
    {θ κ E₀ εV M Xsup cA : ℝ} {K𝔠 K𝔠' : Finset ι → Finset T → ℝ}
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV)
    (hK𝔠' : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → 0 ≤ K𝔠' 𝒟 B)
    (hle : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      K𝔠 𝒟 B ≤ K𝔠' 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (K.restrictTerms g G Z f)
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠' cA) :=
  (hf.mono_bound fun 𝒟 B hB hp ↦ FluctuationGeometry.activityTermBound_mono hX hcA hE₀ hεV
    (hle 𝒟 B hB hp)).restrictTerms fun 𝒟 B hB _ ↦
      FluctuationGeometry.activityTermBound_nonneg hX (hK𝔠' 𝒟 B hB) hcA hE₀ hεV

end TermFamilyOn

/-! ### The operators and the terms with a mean in the case (b) -/

section Operators

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F W ι 𝔊 P : Type*} [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The operators of a quadruple of the case (b) for a polymer `Z`** (Core, `lem:activity-term`,
the case (b)): for every activity pair `(Z, Z₀)` the operators of `Z₀` satisfy the bounds of the
walk expansions (`IsActivityOperators`) on the polydisc `|s(Δ)| < e^{κ₁+1}` of the parameters `Δ`
of `σ = Z \ Z'₀`, times `𝓛`.  The walk families of a step owe it at the quadruples of the case (b);
the bounds of the operators of the background give it for every polymer
(`IsBackgroundActivityOperators.isActivityOperatorsOn`). -/
def IsActivityOperatorsOn (c : FibrePairing F W) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (Z : Finset G.Idx) (κ₁ : ℝ)
    (𝓛 : Set P) (γ η CB : ℝ) : Prop :=
  ∀ Z₀, IsActivityPair g G Z Z₀ →
    IsActivityOperators c K O Z₀ (Z \ CubeGrid.activityCentre g G Z₀) κ₁ 𝓛 γ η CB

variable {c : FibrePairing F W} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z : Finset G.Idx} {κ₁ : ℝ}
  {𝓛 : Set P} {γ η CB : ℝ}

/-- The operators of the case (b) satisfy their bounds on a smaller set of parameters `λ`. -/
theorem IsActivityOperatorsOn.mono (h : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB)
    {𝓛' : Set P} (h𝓛 : 𝓛' ⊆ 𝓛) : IsActivityOperatorsOn c K O Z κ₁ 𝓛' γ η CB :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).mono h𝓛

/-- The operators of the case (b) satisfy their bounds with a smaller `γ` and larger `η`, `C_B`. -/
theorem IsActivityOperatorsOn.mono_consts (h : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB)
    {γ' η' CB' : ℝ} (hγ : γ' ≤ γ) (hη : η ≤ η') (hCB : CB ≤ CB') :
    IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ' η' CB' :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).mono_consts hγ hη hCB

/-- **The operators of the case (b) at parameters pulled back along a holomorphic map**
`φ : P' → P` which maps `𝓛'` into `𝓛`. -/
theorem IsActivityOperatorsOn.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P']
    {𝓛' : Set P'} (h : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB) {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsActivityOperatorsOn c K (fun l ↦ O (φ l)) Z κ₁ 𝓛' γ η CB :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).comp hφ hmaps

/-- **The operators of the background are operators of the case (b) for every polymer `Z`**: the
polydisc of the parameters of `Z \ Z'₀` lies in that of all the parameters outside `Z'₀`. -/
theorem IsBackgroundActivityOperators.isActivityOperatorsOn
    (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB) (Z : Finset G.Idx) :
    IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB := fun Z₀ hZ₀ ↦
  (h Z₀ hZ₀.nonempty).of_compl _

/-- **The bounds of the operators of the background do not read the marks**: they hold for the
geometry with the marks `f G'` (`FluctuationGeometry.comapMarks`). -/
theorem IsBackgroundActivityOperators.comapMarks {𝔊' : Type*}
    (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB) (f : 𝔊' → 𝔊) :
    IsBackgroundActivityOperators c (K.comapMarks f) O κ₁ 𝓛 γ η CB :=
  h

/-- **The bounds of the operators of the case (b) do not read the marks**: they hold for the
geometry with the marks `f G'` (`FluctuationGeometry.comapMarks`). -/
theorem IsActivityOperatorsOn.comapMarks {𝔊' : Type*}
    (h : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB) (f : 𝔊' → 𝔊) :
    IsActivityOperatorsOn c (K.comapMarks f) O Z κ₁ 𝓛 γ η CB :=
  h

end Operators

namespace FluctuationData

variable {T F P ι 𝔊 W E' : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {κ₁ : ℝ} {𝓛 : Set P}
  {a : P → (T → F) × (T → F)} {Z : Finset G.Idx} {C : Finset ι → Finset T → ℝ}

omit [Fintype ι] in
/-- **The terms `f_{𝐃,P,𝔠_{𝐃,P}}` with a mean `a(λ)` form a bounded family of the case (b)** for a
polymer `Z` (Core, `lem:activity-term` and `lem:data-mean`(iii) in the case (b)) when the term of
every pair of an activity pair of `Z` is holomorphic and bounded by `C 𝐃 P` on the domain of the
parameters of `Z \ Z'₀` (`IsFactorTermBoundedOn`). -/
theorem isBoundedActivityTermFamilyOn_of_isFactorTermBoundedOn
    {𝔠 : Finset ι → Finset T → (T → F) → ℂ}
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      D.IsFactorTermBoundedOn K m c O a (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)
        (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛) (C 𝒟 B)) :
    IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z
      (fun l 𝒟 B ↦ D.factorParamTerm K m c O l (a l) (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) C where
  differentiableOn 𝒟 B hB hp := (h 𝒟 B hB hp).differentiableOn
  norm_le 𝒟 B hB hp x hx := (h 𝒟 B hB hp).norm_le x.1 x.2 hx

section FactorTermBoundedOn

variable
  (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
    D.IsFactorTermBoundedOn K m c O a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟
      (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛) (C 𝒟 B))
  {Z₀ : Finset g.Idx} {l : P}
include h

/-- **`f(Z₀; ·)` with a mean `a(λ)`, restricted to `Z`, is the sum of its restricted terms on the
polydisc** (Core, the proof of `lem:activity-sum`(i) in the case (b), and `lem:data-mean`(iii)):
at an activity pair `(Z, Z₀)`, where the terms with the mean are holomorphic and bounded on the
polydiscs of the parameters of `Z \ Z'₀`, their integrals converge at the parameters forgotten
outside `Z \ Z'₀`, so that `f(Z₀; ·)` restricted to `Z` is there that with the factors of the
cut-offs (`paramTerm_eq_paramTermOfFactors_cutoffFactor`). -/
theorem eqOn_activityRestrict_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn
    (hZ₀ : IsActivityPair g G Z Z₀) (hl : l ∈ 𝓛) :
    Set.EqOn (activityRestrict g G Z (D.paramTerm K m c O l (a l)) Z₀)
      (activityRestrict g G Z (D.paramTermOfFactors K m c O l (a l)
        (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ))) Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
  fun s hs ↦ by
    rw [activityRestrict_of_isActivityPair hZ₀, activityRestrict_of_isActivityPair hZ₀]
    refine D.paramTerm_eq_paramTermOfFactors_cutoffFactor K m c O l (a l) Z₀ _ fun 𝒟 B hB hZ ↦ ?_
    subst hZ
    exact (h 𝒟 B hB hZ₀).isCondIntegrable _ l
      ⟨CubeGrid.mapsTo_piecewise_activityPolydisc_compl _ _ _ hs, hl⟩

variable [CompleteSpace E']

/-- **`f(Z₀; ·)` with a mean `a(λ)`, restricted to `Z`, is analytic on the polydisc** of all the
parameters outside the centre, at an activity pair `(Z, Z₀)` and every `λ ∈ 𝓛`, where the terms
with the mean are holomorphic and bounded on the polydiscs of the parameters of `Z \ Z'₀`: it is
there the sum of its restricted terms
(`eqOn_activityRestrict_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn`), a family of
`lem:activity-sum` (`IsActivityTermFamilyOn.restrictTerms`). -/
theorem analyticOnNhd_activityRestrict_paramTerm_of_isFactorTermBoundedOn
    (hZ₀ : IsActivityPair g G Z Z₀) (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (activityRestrict g G Z (D.paramTerm K m c O l (a l)) Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) := by
  have hf := (isBoundedActivityTermFamilyOn_of_isFactorTermBoundedOn h
    ).toIsActivityTermFamilyOn.restrictTerms.analyticOnNhd_pairSum hZ₀.nonempty hl
  rw [FluctuationGeometry.pairSum_restrictTerms] at hf
  exact hf.congr (CubeGrid.isOpen_activityPolydisc_compl Z₀ _)
    (eqOn_activityRestrict_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn h hZ₀ hl).symm

end FactorTermBoundedOn

/-- **The activity `𝖧(Z)` with a mean in the case (b) is `𝖧_𝔠(Z)` for the factors of the
cut-offs** (Core, the proof of `lem:activity-sum`(i) in the case (b), and `lem:data-mean`(iii) for
the activities with a mean): where the terms `f_{𝐃,P}` with the mean `a(λ)` of the pairs of the
activity pairs of `Z` are holomorphic and bounded on the polydiscs of the parameters of `Z \ Z'₀`,
`f(Z₀; ·)` restricted to `Z` is the sum of its restricted terms on the polydisc of all the
parameters outside the centre (`paramTerm_eq_sum_pairParamTerm`), so that the two have the same
coefficients. -/
theorem activity_activityRestrict_paramTerm_eq_of_isFactorTermBoundedOn [CompleteSpace E']
    (hκ₁ : -1 < κ₁)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      D.IsFactorTermBoundedOn K m c O a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟
        (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)) κ₁ 𝓛) (C 𝒟 B))
    {l : P} (hl : l ∈ 𝓛) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z =
      activity g G (activityRestrict g G Z
        (D.paramTermOfFactors K m c O l (a l) fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ))) Z :=
  activity_congr_of_eqOn_activityPolydisc hκ₁
    (fun _ hZ₀ ↦ analyticOnNhd_activityRestrict_paramTerm_of_isFactorTermBoundedOn h hZ₀ hl)
    fun _ hZ₀ ↦ eqOn_activityRestrict_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn h hZ₀ hl

end FluctuationData

/-! ### The case (a) -/

section CaseA

variable {T ι 𝔊 P E' : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {κ κ₁ δI M εV cA CA : ℝ} {𝓛 : Set P} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}

/-- **In the case (a) the restriction to `Z` does not change the activity** (Core,
`lem:activity-sum`, the two cases): for a family of terms holomorphic on the polydisc of all the
parameters outside the centre, the activity `H̃(Z)` formed from the terms restricted to `Z` is the
activity formed from the terms. -/
theorem ActivityConditions.activity_pairSum_restrictTerms
    (h : ActivityConditions κ κ₁ δI M εV cA CA) (hf : IsActivityTermFamily g G K κ₁ 𝓛 f) {l : P}
    (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z = activity g G (K.pairSum (f l)) Z := by
  rw [FluctuationGeometry.pairSum_restrictTerms]
  exact activity_activityRestrict fun Z₀ hZ₀ ↦ (hf.analyticOnNhd_pairSum hZ₀.nonempty hl).mono
    (h.unitBox_subset_activityPolydisc_compl _ _)

end CaseA

/-! ### `lem:activity-sum`(iii) in the case (b) -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA θ : ℝ} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {K𝔠 : Finset ι → Finset T → ℝ} {Z : Finset G.Idx}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- **`lem:activity-sum`(iii) in the case (b), the holomorphy** (Core): for a family of terms of
the case (b) for `Z`, the activity `H̃(Z)` of the terms restricted to `Z` is holomorphic in
`λ ∈ 𝓛`. -/
theorem differentiableOn_activity_pairSum_restrictTerms
    (hf : IsActivityTermFamilyOn g G K κ₁ 𝓛 Z f) :
    DifferentiableOn ℂ (fun l ↦ activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z) 𝓛 :=
  hS.differentiableOn_activity_pairSum hf.restrictTerms Z

/-- **The summation of `lem:activity-sum` in the case (b)**, at any rate data: for a family of
terms of the case (b) for a polymer `Z`, bounded at the pairs of the activity pairs of `Z` by
`e^{θ #(Z₀)}` times the right side of `eq:activity-term-general`, the activity `H̃(Z)` of the terms
restricted to `Z` satisfies the bound of `IsActivitySetting.norm_activity_pairSum_le_of_rate`:
the restricted family is bounded with the numbers `K w^{#P} Π(𝐃)` of the hypothesis
(`IsBoundedActivityTermFamilyOn.restrictTerms_activityTermBound`). -/
theorem norm_activity_pairSum_restrictTerms_le_of_rate [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant β
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(ρ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hA hr hθ₀ hθ₁
    (hf.restrictTerms_activityTermBound (hS.Xsup_nonneg hl) hS.cA_pos.le hS.E₀_pos.le
      hS.εV_pos.le (fun _ _ _ ↦ FluctuationGeometry.activityPairWeight_nonneg
        hA.isGridGeometry.size_nonneg hKc hw) fun 𝒟 B hB _ ↦ hK𝔠 𝒟 B hB)
    hKc (fun _ _ _ ↦ le_rfl) hw hε hZ hl

/-- **`lem:activity-sum`(iii) in the case (b)**, `eq:activity-sum-mean` (Core): in the setting of
`lem:activity-term`, without marked factors, in the setting of `lem:activity-sum`, let `θ ∈ [0, 1]`
and let `f̃_{𝐃,P}` be functions given for a polymer `Z` of `π_{n+1}`, holomorphic in `(s, λ)` on the
polydiscs of the parameters of `Z \ Z'₀` and bounded there by `e^{θ #(Z₀)}` times the right side of
`eq:activity-term-general` (`IsBoundedActivityTermFamilyOn`), with numbers
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`, `K ≥ 0`, `w ≥ 0`.  If
`2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, the function `H̃(Z)` formed from them (the activity of the terms
restricted to `Z`, `FluctuationGeometry.restrictTerms`) satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-11/10 κ d_{n+1}(Z)}`; the Core's
`‖𝒳‖_sup = X_sup = 1`. -/
theorem norm_activity_pairSum_restrictTerms_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_restrictTerms_le_of_rate hA (.of_ten_kappa2_le hA.ten_kappa2_le) hθ₀
    hθ₁ hf hKc hK𝔠 hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (iii) in the case (b)** (Core, "A higher rate"):
`norm_activity_pairSum_restrictTerms_le` with `ε^♯_H` (the bond exponent `393`) in the hypothesis
and in the bound, and the rate `5/4 κ`. -/
theorem norm_activity_pairSum_restrictTerms_le_sharp [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_restrictTerms_le_of_rate hA
    (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hf hKc hK𝔠 hw hε hZ hl

end IsActivitySetting

/-! ### `lem:activity-term` and `lem:activity-sum`(i), (ii) in the case (b) -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z : Finset G.Idx}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hc hS hO

/-- **`lem:activity-term` in the case (b), for the family of the terms `f_{𝐃,P,𝔠_{𝐃,P}}`** (Core):
in the setting of the lemma, with the bounds of the walk expansions for the activity pairs
`(Z, Z₀)` of a polymer `Z` on the polydiscs of the parameters of `σ = Z \ Z'₀` only, the terms
`f_{𝐃,P,𝔠_{𝐃,P}}` form a family of terms of the case (b) for `Z`, bounded by the right side of
`eq:activity-term-general`. -/
theorem isBoundedActivityTermFamilyOn_factorParamTerm
    {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {K𝔠 : Finset ι → Finset T → ℝ}
    (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B)) :
    IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z
      (fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B))
      fun 𝒟 B ↦ activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA :=
  FluctuationData.isBoundedActivityTermFamilyOn_of_isFactorTermBoundedOn (a := 0) fun 𝒟 B hB h ↦
    hc.bound hS hB rfl h.nonempty sdiff_disjoint (hO _ h) (h𝔠 𝒟 B hB)

/-- **`lem:activity-term`(b), summed over the pairs** (Core, the proof of `lem:activity-sum`, "The
terms": "`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`"): in the setting of `lem:activity-term`,
with the bounds of the walk expansions for the activity pairs `(Z, Z₀)` of a polymer `Z` on the
polydiscs of the parameters of `Z \ Z'₀` only, `f(Z₀; ·)` restricted to `Z` (`activityRestrict`) is
holomorphic on the polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters outside the centre, jointly
in `(s, λ)`, for every `Z₀`.  At an activity pair it is `differentiableOn_paramTerm_of_disjoint`
for `σ = Z \ Z'₀`; elsewhere the restriction vanishes.  It extends `lem:fluctuation-identity`(i),
first part, which the Core states at the background only. -/
theorem differentiableOn_activityRestrict_paramTerm (Z₀ : Finset g.Idx) :
    DifferentiableOn ℂ (fun p ↦ activityRestrict g G Z (D.paramTerm K m c O p.2 0) Z₀ p.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛) :=
  differentiableOn_activityRestrict (F := fun l ↦ D.paramTerm K m c O l 0) fun h ↦
    hc.differentiableOn_paramTerm_of_disjoint hS h.nonempty sdiff_disjoint (hO _ h)

variable [CompleteSpace E'] {l : P}

/-- **`f(Z₀; ·)` restricted to `Z` is analytic on every box of parameters at `0`** in the case
(b), at every `λ ∈ 𝓛` (Core, `lem:activity-term`(b), and `lem:fluctuation-identity`(i), first part,
which the Core states at the background only): the counterpart of `analyticOnNhd_paramTerm` for
the operators of the activity pairs of `Z`, from `differentiableOn_activityRestrict_paramTerm`. -/
theorem analyticOnNhd_activityRestrict_paramTerm (hl : l ∈ 𝓛) (Z₀ : Finset g.Idx)
    (σ : Finset G.Idx) :
    AnalyticOnNhd ℂ (activityRestrict g G Z (D.paramTerm K m c O l 0) Z₀)
      (ParamExp.unitBox σ 0) :=
  hS.analyticOnNhd_of_differentiableOn_activityDomain
    (F := fun l ↦ activityRestrict g G Z (D.paramTerm K m c O l 0) Z₀)
    (hc.differentiableOn_activityRestrict_paramTerm hS hO Z₀) hl σ

omit hO in
/-- **At the background the restriction to `Z` does not change the activity** (Core,
`lem:activity-sum`, the two cases): the operators of the background are operators of the case (b)
for every polymer `Z` (`IsBackgroundActivityOperators.isActivityOperatorsOn`), and `f(Z₀; ·)` is
analytic on the boxes of the coefficients (`analyticOnNhd_paramTerm`), so that
`activity_activityRestrict` applies. -/
theorem activity_activityRestrict_paramTerm_eq_activity
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hl : l ∈ 𝓛) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z =
      activity g G (D.paramTerm K m c O l 0) Z :=
  activity_activityRestrict fun _ h ↦
    hc.analyticOnNhd_paramTerm hS h.nonempty (hO _ h.nonempty) hl _

omit hc hS hO [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)] [CompleteSpace E'] in
/-- **The activity with the factors `𝔠_{𝐃,P}` in the case (b) is that of the restricted terms**:
`f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` (`FluctuationData.paramTermOfFactors`) is the sum of the
terms `f_{𝐃,P,𝔠_{𝐃,P}}` over the pairs, so its restriction to `Z` is the sum of the restricted
terms (`FluctuationGeometry.pairSum_restrictTerms`). -/
theorem _root_.CoreLean.WilsonLoop.FluctuationData.activityRestrict_paramTermOfFactors
    (𝔠 : Finset ι → Finset T → (T → F) → ℂ) :
    activityRestrict g G Z (D.paramTermOfFactors K m c O l 0 𝔠) =
      K.pairSum (K.restrictTerms g G Z
        (fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) l) :=
  (FluctuationGeometry.pairSum_restrictTerms (K := K) Z
    (fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) l).symm

section Factors

variable {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {K𝔠 : Finset ι → Finset T → ℝ}
  (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B))
include h𝔠

/-- **`lem:activity-sum`(ii) in the case (b), the holomorphy** (Core): with the bounds of the
operators at the activity pairs of `Z` only, the activity `𝖧_𝔠(Z)` of the case (b) is holomorphic
in `λ ∈ 𝓛`. -/
theorem differentiableOn_activity_activityRestrict_paramTermOfFactors :
    DifferentiableOn ℂ
      (fun l ↦ activity g G (activityRestrict g G Z (D.paramTermOfFactors K m c O l 0 𝔠)) Z) 𝓛 := by
  simp only [FluctuationData.activityRestrict_paramTermOfFactors]
  exact hS.differentiableOn_activity_pairSum_restrictTerms
    (hc.isBoundedActivityTermFamilyOn_factorParamTerm hS hO h𝔠).toIsActivityTermFamilyOn

/-- **`lem:activity-sum`(ii) in the case (b)** (Core): in the setting of `lem:activity-term`,
without marked factors, in the setting of `lem:activity-sum`, with the bounds of the walk
expansions for the activity pairs `(Z, Z₀)` of a polymer `Z` on the polydiscs of the parameters of
`Z \ Z'₀` only, and factors `𝔠_{𝐃,P}` as in the last statement of `lem:activity-term` with
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` for a `w ≥ 0` with `2⁹ ε_H(w) ≤ 1`, the activity
`𝖧_𝔠(Z)` of the case (b) (of `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}`, restricted to `Z`) satisfies
`|𝖧_𝔠(Z)| ≤ 2¹¹ X_sup K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`.  As in the case (a)
(`norm_activity_paramTermOfFactors_le`), `K` is any real and `K ≥ 0` follows from `𝔠_{∅,∅}`. -/
theorem norm_activity_activityRestrict_paramTermOfFactors_le [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTermOfFactors K m c O l 0 𝔠)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) := by
  have hKc : 0 ≤ Kc := (h𝔠 ∅ ∅ (empty_subset _)).nonneg.trans
    ((hK𝔠 ∅ ∅ (empty_subset _)).trans_eq FluctuationGeometry.activityPairWeight_empty)
  have h := hS.norm_activity_pairSum_restrictTerms_le hA le_rfl zero_le_one
    ((hc.isBoundedActivityTermFamilyOn_factorParamTerm hS hO h𝔠).mono_bound fun 𝒟 B _ _ ↦
      FluctuationGeometry.activityTermBound_zero.ge)
    hKc hK𝔠 hw (by simpa using hε) hZ hl
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rwa [FluctuationData.activityRestrict_paramTermOfFactors]

end Factors

/-- **`𝖧(Z) = 𝖧_𝔠(Z)` for the factors of the cut-offs, in the case (b)** (Core, the proof of
`lem:activity-sum`(i)): the mean `0` of
`FluctuationData.activity_activityRestrict_paramTerm_eq_of_isFactorTermBoundedOn`. -/
theorem activity_activityRestrict_paramTerm_eq (hl : l ∈ 𝓛) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z =
      activity g G (activityRestrict g G Z
        (D.paramTermOfFactors K m c O l 0 fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ))) Z :=
  FluctuationData.activity_activityRestrict_paramTerm_eq_of_isFactorTermBoundedOn (a := 0)
    (by linarith [hS.one_le_κ₁]) (fun 𝒟 B hB h ↦ hc.bound hS hB rfl h.nonempty sdiff_disjoint
      (hO _ h) (hS.isActivityFactor_cutoffFactor 𝒟 B)) hl

/-- **`lem:activity-sum`(i) in the case (b), the holomorphy** (Core): with the bounds of the
operators at the activity pairs of `Z` only, the activity `𝖧(Z)` of the case (b) is holomorphic in
`λ ∈ 𝓛`. -/
theorem differentiableOn_activity_activityRestrict_paramTerm :
    DifferentiableOn ℂ
      (fun l ↦ activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z) 𝓛 :=
  (hc.differentiableOn_activity_activityRestrict_paramTermOfFactors hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B)).congr
    fun _ hl ↦ hc.activity_activityRestrict_paramTerm_eq hS hO hl

/-- **`lem:activity-sum`(i) in the case (b)** (Core): in the setting of `lem:activity-term`,
without marked factors, in the setting of `lem:activity-sum`, with the bounds of the walk
expansions for the activity pairs `(Z, Z₀)` of a polymer `Z` on the polydiscs of the parameters of
`Z \ Z'₀` only, if `2⁹ ε_H ≤ 1` for `ε_H = ε_H(e^{-½γ₂r²})`, the activity `𝖧(Z)` of the case (b)
(of `f(Z₀; ·)` restricted to `Z`) satisfies `|𝖧(Z)| ≤ 2¹¹ X_sup ε_H e^{-11/10 κ d_{n+1}(Z)}`
(`eq:activity-sum`).  It is (ii) in the case (b) for the factors of the cut-offs, with `K = 1`. -/
theorem norm_activity_activityRestrict_paramTerm_le [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(11 / 10 * κ * G.linSize Z)) := by
  have h := hc.norm_activity_activityRestrict_paramTermOfFactors_le hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hA
    (fun 𝒟 B _ ↦ FluctuationGeometry.pow_card_le_activityPairWeight hA.isGridGeometry.size_nonneg
      cutoffWeight_pos.le)
    cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_activityRestrict_paramTerm_eq hS hO hl] at h

end IsActivityTermConstants

end CoreLean.WilsonLoop
