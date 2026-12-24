module

public import CoreLean.WilsonLoop.Core.ActivitySum
public import CoreLean.WilsonLoop.Core.ActivityFactorisation

@[expose] public section

/-!
# `lem:activity-sum` for the terms of `lem:activity-term`

`lem:activity-sum` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) in its parts (i) and (ii),
and (iv) for them: the activities formed from the terms `f_{𝐃,P,𝔠}` of `lem:activity-term`.  They
are the cases `θ = 0`, `f̃_{𝐃,P} = f_{𝐃,P,𝔠_{𝐃,P}}` of the summation of `Core/ActivitySum.lean`
(`IsActivitySetting.norm_activity_pairSum_le_of_rate`), the holomorphy and the bound of the terms
being those of `lem:activity-term` (`IsActivityTermConstants.isFactorTermBoundedOn_factor`): they
form a bounded family of terms
(`IsActivityTermConstants.isBoundedActivityTermFamily_factorParamTerm`).

## Main definitions

* `FluctuationData.paramTermOfFactors`: `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}`, the sum of the terms
  `f_{𝐃,P,𝔠_{𝐃,P}}` over the pairs; its activity is the Core's `𝖧_𝔠(Z)`;
  `FluctuationData.paramTerm_eq_paramTermOfFactors_cutoffFactor`: with the factors of the cut-offs
  it is `f(Z₀; s)` where the integrals of the terms converge.

## Main statements

* `FluctuationData.isBoundedActivityTermFamily_of_isFactorTermBoundedOn`,
  `FluctuationData.activity_paramTerm_eq_of_isFactorTermBoundedOn`: for terms with a mean `a(λ)`
  which are holomorphic and bounded on the domains of `lem:activity-term`
  (`FluctuationData.IsFactorTermBoundedOn`), the family of the terms is bounded, and the activity
  of `f(Z₀; ·)` with the mean is that of the sum of its terms `f_{𝐃,P}`; the forms at the mean `0`
  below, and those with a mean of `Core/MeanActivityTerm.lean`, are their cases.
* `FluctuationData.eqOn_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn`,
  `FluctuationData.analyticOnNhd_paramTerm_of_isFactorTermBoundedOn`: for such terms `f(Z₀; ·)`
  with the mean is the sum of its terms on the polydisc, and analytic there.
* `IsActivityTermConstants.norm_activity_paramTermOfFactors_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTermOfFactors`:
  **`lem:activity-sum`(ii)**; `IsActivityTermConstants.norm_activity_paramTermOfFactors_le_sharp`:
  (iv) for (ii).
* `IsActivityTermConstants.norm_activity_paramTerm_le`,
  `IsActivityTermConstants.differentiableOn_activity_paramTerm`: **`lem:activity-sum`(i)**,
  `eq:activity-sum`; `IsActivityTermConstants.norm_activity_paramTerm_le_sharp`: (iv) for (i).

## Implementation notes

* **`H_𝔠`.**  `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of the terms `f_{𝐃,P,𝔠}`
  (`paramTermOfFactors`), each of which is defined by `lem:activity-term`, as the Core's proof
  describes it ("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`"); the integral of the sum is the
  same where the integrals converge.  A factor `𝔠_{𝐃,P}` stands in the place of the signed factor
  `(-1)^{#P} Π χ_b Π (1 - χ_b)` of `eq:mayer-resummed` (`FluctuationData.cutoffFactor`), where the
  Core's stands in the place of `Π χ_b Π (1 - χ_b)`; the two are equivalent, `IsActivityFactor`
  being invariant under `𝔠 ↦ -𝔠`.
* **`K`.**  The Core takes `K > 0`; here `K ≥ 0` follows from the factor `𝔠_{∅,∅}`, and `K` is any
  real.

## References

* Core, `lem:activity-sum`, `eq:activity-sum`, `eq:activity-sum-constant`, `lem:activity-term`,
  `eq:activity-term-general`, `eq:mayer-resummed`.
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The functions `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` -/

namespace FluctuationData

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] (D : FluctuationData T F P ι 𝔊 E) {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] [Fintype ι] [Fintype 𝔊]
  (K : FluctuationGeometry T ι 𝔊 Q) (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **`f(Z₀; s)` with the factors `𝔠_{𝐃,P}`** (Core, `lem:activity-sum`(ii)): the sum of the terms
`f_{𝐃,P,𝔠_{𝐃,P}}(s)` of `lem:activity-term` over the pairs with `Z₀(𝐃, P) = Z₀`
(`FluctuationGeometry.pairSum`).  Its activity `activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z`
is the Core's `𝖧_𝔠(Z)`, the activity with the factors `𝔠_{𝐃,P}` in the place of the cut-offs of
`eq:mayer-resummed`; for the cut-offs it is the sum of the terms `f_{𝐃,P}`
(`paramTermOfFactors_cutoffFactor`), which is `f(Z₀; s)` where the integrals converge
(`paramTerm_eq_sum_pairParamTerm`).

The sum of the term integrals is the Core's own description in the proof of `lem:activity-sum`
("`f(Z₀; ·)` is the sum of the functions `f_{𝐃,P}`").  The sign: `𝔠_{𝐃,P}` stands in the place of
the signed factor `(-1)^{#P} Π_{b ⊆ Y₀(𝐃)} χ_b Π_{b ∈ P}(1 - χ_b)` (`cutoffFactor`), where the
Core's `𝔠_{𝐃,P}` stands in the place of `Π χ_b Π (1 - χ_b)`, the sign `(-1)^{#P}` kept; this is
equivalent, since `IsActivityFactor` is invariant under `𝔠 ↦ -𝔠`. -/
def paramTermOfFactors (l : P) (a : (T → F) × (T → F)) (𝔠 : Finset ι → Finset T → (T → F) → ℂ) :
    Finset Q → (Q' → ℂ) → E' :=
  K.pairSum fun 𝒟 B ↦ D.factorParamTerm K m c O l a (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)

/-- **`f(Z₀; ·)` with the factors of the cut-offs is the sum of the terms `f_{𝐃,P}`** over the
pairs of `Z₀`: the term `f_{𝐃,P}` is `f_{𝐃,P,𝔠}` for the factor `𝔠` of the cut-offs of the pair. -/
theorem paramTermOfFactors_cutoffFactor (l : P) (a : (T → F) × (T → F)) :
    D.paramTermOfFactors K m c O l a (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) =
      K.pairSum (D.pairParamTerm K m c O l a) :=
  rfl

/-- **`f(Z₀; s)` is `f(Z₀; s)` with the factors of the cut-offs** where the integrals of the terms
`f_{𝐃,P}(s)` of the pairs of `Z₀` converge: both are the sum of these terms
(`paramTerm_eq_sum_pairParamTerm`; Core, the proof of `lem:activity-sum`(i)). -/
theorem paramTerm_eq_paramTermOfFactors_cutoffFactor (l : P) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (s : Q' → ℂ)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ →
      (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
        (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
        fun A ↦ D.pairTerm K m l 𝒟 B (ContinuousLinearMap.extendByZero ℝ F (↑) A)) :
    D.paramTerm K m c O l a Z₀ s =
      D.paramTermOfFactors K m c O l a (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z₀ s := by
  rw [D.paramTerm_eq_sum_pairParamTerm K m c O l a Z₀ s h, paramTermOfFactors_cutoffFactor,
    FluctuationGeometry.pairSum_apply]

end FluctuationData

/-- **The number `K_𝔠` of a factor `𝔠` is nonnegative**: it bounds `|𝔠(0)|`. -/
theorem FluctuationGeometry.IsActivityFactor.nonneg {T F ι 𝔊 Q : Type*} [Fintype T] [Fintype 𝔊]
    [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    {K : FluctuationGeometry T ι 𝔊 Q} {ν : Seminorm ℝ F} {𝒟 : Finset ι} {Z₀ : Finset Q}
    {t γ K𝔠 : ℝ} {𝔠 : (T → F) → ℂ} (h : K.IsActivityFactor ν 𝒟 Z₀ t γ K𝔠 𝔠) : 0 ≤ K𝔠 :=
  (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h.norm_le 0))

/-! ### The terms with a mean, from the bounds of the terms -/

namespace FluctuationData

variable {T F P ι 𝔊 W E' : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {κ₁ : ℝ} {𝓛 : Set P}
  {a : P → (T → F) × (T → F)}

omit [Fintype ι] in
/-- **The terms `f_{𝐃,P,𝔠_{𝐃,P}}` with a mean `a(λ)` form a bounded family of terms** (Core, the
proof of `lem:activity-sum`, and `lem:data-mean`(iii) for the terms with a mean) when every term
of a pair with `Z₀(𝐃, P)` nonempty is holomorphic and bounded by `C 𝐃 P` on the domain of
`lem:activity-term` (`IsFactorTermBoundedOn`). -/
theorem isBoundedActivityTermFamily_of_isFactorTermBoundedOn
    {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {C : Finset ι → Finset T → ℝ}
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      D.IsFactorTermBoundedOn K m c O a (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)
        (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛) (C 𝒟 B)) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛
      (fun l 𝒟 B ↦ D.factorParamTerm K m c O l (a l) (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) C where
  differentiableOn 𝒟 B hB hZ₀ := (h 𝒟 B hB hZ₀).differentiableOn
  norm_le 𝒟 B hB hZ₀ x hx := (h 𝒟 B hB hZ₀).norm_le x.1 x.2 hx

section FactorTermBoundedOn

variable {C : Finset ι → Finset T → ℝ}
  (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    D.IsFactorTermBoundedOn K m c O a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟
      (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛) (C 𝒟 B))
  {Z₀ : Finset g.Idx} {l : P}
include h

/-- **`f(Z₀; ·)` with a mean `a(λ)` is the sum of its terms `f_{𝐃,P}` on the polydisc** (Core, the
proof of `lem:activity-sum`(i), and `lem:data-mean`(iii) for the terms with a mean): where the
terms with the mean are holomorphic and bounded on the domains of `lem:activity-term`
(`IsFactorTermBoundedOn`), their integrals converge, so that `f(Z₀; ·)` is the sum over the pairs
of its terms, which is `f(Z₀; ·)` with the factors of the cut-offs
(`paramTerm_eq_paramTermOfFactors_cutoffFactor`). -/
theorem eqOn_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn (hZ₀ : Z₀.Nonempty)
    (hl : l ∈ 𝓛) :
    Set.EqOn (D.paramTerm K m c O l (a l) Z₀)
      (D.paramTermOfFactors K m c O l (a l) (fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
  fun s hs ↦ D.paramTerm_eq_paramTermOfFactors_cutoffFactor K m c O l (a l) Z₀ s
    fun 𝒟 B hB hZ ↦ by subst hZ; exact (h 𝒟 B hB hZ₀).isCondIntegrable s l ⟨hs, hl⟩

variable [CompleteSpace E']

/-- **`f(Z₀; ·)` with a mean `a(λ)` is analytic on the polydisc** of all the parameters outside the
centre, at every `λ ∈ 𝓛`, where the terms with the mean are holomorphic and bounded on the domains
of `lem:activity-term`: it is there the sum of its terms
(`eqOn_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn`), which is analytic
(`IsActivityTermFamily.analyticOnNhd_pairSum`). -/
theorem analyticOnNhd_paramTerm_of_isFactorTermBoundedOn (hZ₀ : Z₀.Nonempty) (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (D.paramTerm K m c O l (a l) Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
  ((isBoundedActivityTermFamily_of_isFactorTermBoundedOn h).analyticOnNhd_pairSum hZ₀ hl).congr
    (CubeGrid.isOpen_activityPolydisc_compl Z₀ _)
    (eqOn_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn h hZ₀ hl).symm

end FactorTermBoundedOn

/-- **The activity `𝖧(Z)` with a mean is `𝖧_𝔠(Z)` for the factors of the cut-offs** (Core, the
proof of `lem:activity-sum`(i), and `lem:data-mean`(iii) for the activities with a mean): where the
terms `f_{𝐃,P}` with the mean `a(λ)` are holomorphic and bounded on the domains of
`lem:activity-term` (`IsFactorTermBoundedOn`), `f(Z₀; ·)` with the mean is the sum of its terms on
the polydisc (`paramTerm_eq_sum_pairParamTerm`), so that the two have the same coefficients. -/
theorem activity_paramTerm_eq_of_isFactorTermBoundedOn [CompleteSpace E']
    {C : Finset ι → Finset T → ℝ} (hκ₁ : -1 < κ₁)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
      D.IsFactorTermBoundedOn K m c O a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟
        (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
          (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛) (C 𝒟 B))
    {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l (a l)) Z =
      activity g G
        (D.paramTermOfFactors K m c O l (a l) fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z :=
  activity_congr_of_eqOn_activityPolydisc hκ₁
    (fun _ hZ₀ ↦ analyticOnNhd_paramTerm_of_isFactorTermBoundedOn h hZ₀.nonempty hl)
    fun _ hZ₀ ↦ eqOn_paramTerm_paramTermOfFactors_of_isFactorTermBoundedOn h hZ₀.nonempty hl

end FluctuationData

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {𝒟 : Finset ι} {B : Finset T} {𝔠 : (T → F) → ℂ} {K𝔠 : ℝ}

section Term

variable (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hB : B ⊆ K.outerBonds 𝒟)
  (hZ₀ : (K.pairUnion 𝒟 B).Nonempty)
  (hO : IsActivityOperators c K O (K.pairUnion 𝒟 B)
    (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛 γf (cA / M ^ 4) CB)
  (h𝔠 : K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) K𝔠 𝔠)

include hc hS hB hZ₀ hO h𝔠

/-- `lem:activity-term`: the term `f_{𝐃,P,𝔠}` is holomorphic on the polydisc of all the
parameters outside the centre, at every `λ ∈ 𝓛`. -/
theorem analyticOnNhd_factorParamTerm (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
      (CubeGrid.activityPolydisc g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ (Real.exp (κ₁ + 1))) :=
  CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
    (hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠).differentiableOn hl

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`):
`f_{𝐃,P,𝔠}` is holomorphic in `(s, λ)` by `lem:activity-term`. -/
theorem differentiableOn_coeff_factorParamTerm (σ : Finset G.Idx) :
    DifferentiableOn ℂ
      (fun l ↦ ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0) 𝓛 :=
  hS.differentiableOn_coeff_of_differentiableOn
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B))
    (hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠).differentiableOn σ

/-- **The coefficient of a term** (Core, the proof of `lem:activity-sum`, "The terms"):
`lem:parameter-expansion` on the polydisc `|s(Δ)| < e^{κ₁+1}` of `lem:activity-term` bounds the
coefficient `f_σ` of `f_{𝐃,P,𝔠}` by the right side of `eq:activity-term-general` times
`e^{-κ₁ #σ}` (the Core: `e^{-(κ₁ - 1)#σ}`). -/
theorem norm_coeff_factorParamTerm_le (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ‖ParamExp.coeff σ (D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) 0‖ ≤
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup K𝔠 cA * Real.exp (-(κ₁ * #σ)) :=
  have hb := hc.bound hS hB rfl hZ₀ disjoint_compl_left hO h𝔠
  hS.norm_coeff_le_of_differentiableOn
    (F := fun l ↦ D.factorParamTerm K m c O l 0 𝔠 𝒟 (K.pairUnion 𝒟 B)) hb.differentiableOn
    (fun x hx ↦ hb.norm_le x.1 x.2 hx) hl σ

end Term

/-! ### The activity with the factors `𝔠_{𝐃,P}` -/

section Activity

variable {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {K𝔠 : Finset ι → Finset T → ℝ}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
  (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B))

include hc hS hO h𝔠

omit [CompleteSpace E'] in
/-- `lem:activity-term` for the terms `f_{𝐃,P,𝔠_{𝐃,P}}`: they are defined, holomorphic in
`(s, λ)` on the domains of the lemma, and bounded there by the right side of
`eq:activity-term-general`. -/
theorem isFactorTermBoundedOn_factor (𝒟 : Finset ι) (B : Finset T) (hB : B ⊆ K.outerBonds 𝒟)
    (hZ₀ : (K.pairUnion 𝒟 B).Nonempty) :
    D.IsFactorTermBoundedOn K m c O 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
        (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛)
      (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA) :=
  hc.bound hS hB rfl hZ₀ disjoint_compl_left (hO _ hZ₀) (h𝔠 _ _ hB)

omit [CompleteSpace E'] in
/-- **`lem:activity-term` for the family of the terms `f_{𝐃,P,𝔠_{𝐃,P}}`**: they form a family of
terms on the domains of the lemma, bounded by the right side of `eq:activity-term-general`. -/
theorem isBoundedActivityTermFamily_factorParamTerm :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛
      (fun l 𝒟 B ↦ D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B))
      fun 𝒟 B ↦ activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (K𝔠 𝒟 B) cA :=
  FluctuationData.isBoundedActivityTermFamily_of_isFactorTermBoundedOn
    (hc.isFactorTermBoundedOn_factor hS hO h𝔠)

/-- **The coefficient of `f(Z₀; ·)` with the factors `𝔠_{𝐃,P}` is the sum of those of its terms**
(Core, the proof of `lem:activity-sum`, "The terms"): each term is holomorphic on the polydisc by
`lem:activity-term`. -/
theorem coeff_paramTermOfFactors {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) (hl : l ∈ 𝓛)
    (σ : Finset G.Idx) :
    ParamExp.coeff σ (D.paramTermOfFactors K m c O l 0 𝔠 Z₀) 0 =
      K.pairSum (fun 𝒟 B ↦
        ParamExp.coeff σ (D.factorParamTerm K m c O l 0 (𝔠 𝒟 B) 𝒟 (K.pairUnion 𝒟 B)) 0) Z₀ :=
  hS.coeff_pairSum (hc.isBoundedActivityTermFamily_factorParamTerm hS hO h𝔠).toIsActivityTermFamily
    hZ₀ hl σ

/-- **`lem:activity-sum`(ii), the holomorphy** (Core): in the setting of `lem:activity-term`, with
factors `𝔠_{𝐃,P}` as in its last statement, not depending on `λ`, the activity `𝖧_𝔠(Z)` is
holomorphic in `λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_paramTermOfFactors (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z) 𝓛 :=
  hS.differentiableOn_activity_pairSum
    (hc.isBoundedActivityTermFamily_factorParamTerm hS hO h𝔠).toIsActivityTermFamily Z

/-- **`lem:activity-sum`(ii), at any rate data** (Core; (iv) for (ii)): the case `θ = 0` and
`f̃_{𝐃,P} = f_{𝐃,P,𝔠_{𝐃,P}}` of `IsActivitySetting.norm_activity_pairSum_le_of_rate`; `K ≥ 0`
follows from the factor `𝔠_{∅,∅}`. -/
theorem norm_activity_paramTermOfFactors_le_of_rate [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(ρ * G.linSize Z)) := by
  have hKc : 0 ≤ Kc := (h𝔠 ∅ ∅ (empty_subset _)).nonneg.trans
    ((hK𝔠 ∅ ∅ (empty_subset _)).trans_eq FluctuationGeometry.activityPairWeight_empty)
  have h := hS.norm_activity_pairSum_le_of_rate hA hr le_rfl zero_le_one
    ((hc.isBoundedActivityTermFamily_factorParamTerm hS hO h𝔠).mono_bound fun 𝒟 B _ _ ↦
      FluctuationGeometry.activityTermBound_zero.ge)
    hKc hK𝔠 hw (by simpa using hε) hZ hl
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  exact h

/-- **`lem:activity-sum`(ii)** (Core): in the setting of `lem:activity-term`, without marked
factors, in the setting of `lem:activity-sum` (a cube geometry of the grid `g` (`π_n`), nested in
the grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`), let `𝔠_{𝐃,P}` be
factors as in the last statement of `lem:activity-term`, not depending on `λ`, with
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` for a `w ≥ 0` with `2⁹ ε_H(w) ≤ 1`.  Then for
every polymer `Z` of `π_{n+1}`, `|𝖧_𝔠(Z)| ≤ 2¹¹ X_sup K ε_H(w) e^{-11/10 κ d_{n+1}(Z)}`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  The Core takes `K > 0` and `w ∈ (0, 1]`; here `K` is any real and `w ≥ 0`.
The values lie in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTermOfFactors_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTermOfFactors_le_of_rate hS hO h𝔠 hA
    (.of_ten_kappa2_le hA.ten_kappa2_le) hK𝔠 hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (ii)** (Core, "A higher rate"):
`norm_activity_paramTermOfFactors_le` with `ε^♯_H(w)` (the bond exponent `393`) in the hypothesis
and in the bound, and the rate `5/4 κ`. -/
theorem norm_activity_paramTermOfFactors_le_sharp [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTermOfFactors_le_of_rate hS hO h𝔠 hA
    (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hK𝔠 hw hε hZ hl

end Activity

/-! ### `lem:activity-sum`(i): the activity of the cut-offs -/

section Cutoff

variable (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)

include hc hS hO

/-- **The activity `𝖧(Z)` is `𝖧_𝔠(Z)` for the factors of the cut-offs** (Core, the proof of
`lem:activity-sum`(i)): on the polydisc of the parameters `f(Z₀; ·)` is the sum of its terms
`f_{𝐃,P}` (`paramTerm_eq_sum_pairParamTerm`), and both sides are holomorphic there; the mean `0`
of `FluctuationData.activity_paramTerm_eq_of_isFactorTermBoundedOn`. -/
theorem activity_paramTerm_eq (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l 0) Z =
      activity g G
        (D.paramTermOfFactors K m c O l 0 fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) Z :=
  FluctuationData.activity_paramTerm_eq_of_isFactorTermBoundedOn (a := 0)
    (by linarith [hS.one_le_κ₁])
    (hc.isFactorTermBoundedOn_factor hS hO fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hl Z

/-- **`lem:activity-sum`(i), the holomorphy** (Core): in the setting of `lem:activity-term`, the
activity `𝖧(Z)` of `def:fluctuation-activities`(v) is holomorphic in `λ ∈ 𝓛`. -/
theorem differentiableOn_activity_paramTerm (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (D.paramTerm K m c O l 0) Z) 𝓛 :=
  (hc.differentiableOn_activity_paramTermOfFactors hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) Z).congr
    fun _ hl ↦ hc.activity_paramTerm_eq hS hO hl Z

/-- **`lem:activity-sum`(i), at any rate data** (Core; (iv) for (i)): (ii) for the factors of the
cut-offs, with `K = 1` and `w = e^{-½γ₂r²}`. -/
theorem norm_activity_paramTerm_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hε : 2 ^ 9 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(ρ * G.linSize Z)) := by
  have h := hc.norm_activity_paramTermOfFactors_le_of_rate hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hA hr
    (fun 𝒟 B _ ↦ FluctuationGeometry.pow_card_le_activityPairWeight hA.isGridGeometry.size_nonneg
      cutoffWeight_pos.le)
    cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_paramTerm_eq hS hO hl] at h

/-- **`lem:activity-sum`(i)** (Core): in the setting of `lem:activity-term`, without marked
factors, in the setting of `lem:activity-sum` (a cube geometry of the grid `g` (`π_n`), nested in
the grid `G` (`π_{n+1}`) of ratio `L ≥ 49`, with `κ ≥ 10κ₂` and `κ₁ = 4κ`), if `2⁹ ε_H ≤ 1` for
`ε_H = ε_H(e^{-½γ₂r²})`, `γ₂ = c_A M⁻⁴`, `r = t/2`, then for every polymer `Z` of `π_{n+1}`
`|𝖧(Z)| ≤ 2¹¹ X_sup ε_H e^{-11/10 κ d_{n+1}(Z)}`, which is `eq:activity-sum`; the Core's
`‖𝒳‖_sup = X_sup = 1`.  It is (ii) for the factors of the cut-offs, with `K = 1`.  The values lie
in a complete space `E'` (`[CompleteSpace E']`). -/
theorem norm_activity_paramTerm_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 9 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.of_ten_kappa2_le hA.ten_kappa2_le) hε hZ hl

/-- **`lem:activity-sum`(iv) for (i)** (Core, "A higher rate"): `norm_activity_paramTerm_le` with
`ε^♯_H = ε^♯_H(e^{-½γ₂r²})` (the bond exponent `393`) in the hypothesis and in the bound, and the
rate `5/4 κ`. -/
theorem norm_activity_paramTerm_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 9 * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      2 ^ 11 * Xsup * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (cutoffWeight cA M t) * Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hε hZ hl

end Cutoff

end IsActivityTermConstants

end CoreLean.WilsonLoop
