module

public import CoreLean.WilsonLoop.Core.ActivityAnalytic
public import CoreLean.WilsonLoop.Core.ActivitySumBounds
public import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy

@[expose] public section

/-!
# The bound of the activities — `lem:activity-sum`

The activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`(v)) is the sum, over the nonempty unions `Z₀` of cubes of `π_n` with
`Z'₀ ⊆ Z` and over the pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₀`, of the coefficients `f_σ` of the terms
`f_{𝐃,P}` for the cubes `σ` of `Z \ Z'₀`.  `lem:activity-sum` bounds it: for data without marked
factors, `L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ` and `2⁹ ε_H ≤ 1`, `𝖧(Z)` is holomorphic in `λ` and
`|𝖧(Z)| ≤ 2¹¹ ε_H e^{-11/10 κ d_{n+1}(Z)}` (`eq:activity-sum`); (ii) allows factors `𝔠_{𝐃,P}` in
the place of the cut-offs, (iii) terms with an extra factor `e^{θ #(Z₀)}`, (iv) the rate `5/4 κ`.

The Core's proof uses of the terms `f_{𝐃,P}` their holomorphy and the bound
`eq:activity-term-general` only.  It is formalised once, in this file, for any family `f̃_{𝐃,P}` of
functions holomorphic on the domains of `lem:activity-term` and bounded there by `e^{θ #(Z₀)}`
times the right side of `eq:activity-term-general`, at any rate data (`IsActivitySumRate`):
`IsActivitySetting.norm_activity_pairSum_le_of_rate`.  Its cases are the part (iii) of the lemma,
at the rate `11/10 κ`, and its part (iv) for (iii), at the rate `5/4 κ`, here, and the parts (i),
(ii) and (iv) for them in `Core/ActivitySumFactors.lean`.  The setting of the lemma and the
bounds on real numbers of the summation (the numbers `K_𝔠`, the terms against `e^{τ d}`, the sums
of products of weights, the weight `W`) are in `Core/ActivitySumBounds.lean`.

## Main definitions

* `IsActivityTermFamily`, `IsBoundedActivityTermFamily`: **the families `f̃_{𝐃,P}` of (iii)**:
  holomorphic in `(s, λ)` on the domains of `lem:activity-term`, and bounded there; their API
  `mono` (in `𝓛`), `mono_bound`, `zero`, `add`, `analyticOnNhd_pairSum`.

## Main statements

* `ActivityConditions.norm_coeff_le_of_differentiableOn`: the bound of the coefficient of a term
  holomorphic on the domain of `lem:activity-term` (`lem:parameter-expansion`; "The terms").
* `ActivityConditions.norm_activity_pairSum_le_sum`: **"The terms"**, `eq:activity-sum-terms`:
  `‖H̃(Z)‖` is at most the sum over the pairs `(𝐃, P)` of the activity pairs of `Z` of the bounds
  of the terms times `e^{-κ₁ #σ}`.
* `ActivityConditions.norm_activity_pairSum_le_mul_exp_weight`,
  `ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight`: **"The sum"**: if each
  term times `e^{-κ₁ #σ}` is at most `X Π w(Y) Π w_P`, then `‖H̃(Z)‖ ≤ X e^W`, and `≤ X W e^W`
  without marked factors; the skeleton of the proofs of `lem:activity-sum` and of
  `lem:marked-activity`.
* `IsActivitySetting.norm_activity_pairSum_le_of_rate`,
  `IsActivitySetting.differentiableOn_activity_pairSum`: **the summation of `lem:activity-sum`**,
  for any family `f̃_{𝐃,P}` and any rate data.
* `IsActivitySetting.norm_activity_pairSum_le`: **`lem:activity-sum`(iii)**,
  `eq:activity-sum-mean`; `IsActivitySetting.norm_activity_pairSum_le_sharp`: (iv) for (iii).

## Implementation notes

* **The setting** is that of `lem:activity-term` (`IsActivitySetting`, with the operators
  `IsActivityOperators` on the polydisc of all the parameters outside the centre, for every `Z₀`,
  as in `Core/FluctuationIdentity.lean`), on a cube geometry of a grid (`IsGridGeometry`) nested in
  a grid of ratio `L ≥ 49` (`IsActivitySumSetting`).  The operators are abstract; the data and the
  operators are those given at the quadruple `q` of the Core.  In the case (a) (the background
  quadruple) they are given for every `Z₀` and every parameter.  In the case (b) the Core gives
  them for the polymer `Z` only, on the parameters of `Z`: the hypothesis is reached by
  precomposing the operators with the restriction of the parameters to the cubes of `Z`, and by
  filling the sets `Z₀` that are not those of activity pairs of `Z` with operators that satisfy the
  bounds (for example those of the case (a)); `𝖧(Z)` only sees the sets `Z₀` with `Z'₀ ⊆ Z` and the
  parameters on `Z`.  For the terms the restriction is `activityRestrict` / `restrictTerms`
  (`Core/ActivityRestrict.lean`), where the case-(b) forms of (i), (ii) and (iii) are stated, with
  `hO` on the activity pairs of `Z` and `σ = Z \ Z'₀`; those of (iv) are not yet stated.
* **The terms** are indexed by the pairs: `f̃ : P → Finset ι → Finset T → (G.Idx → ℂ) → E'`, and
  `f(Z₀; ·)` is their sum over `FluctuationGeometry.pairsOf Z₀` (`FluctuationGeometry.pairSum`).
  The summation asks of them `IsBoundedActivityTermFamily`: every term `f̃_{𝐃,P}` holomorphic and
  bounded on the polydisc of all the parameters outside `Z'₀`, for every pair, before `Z` is
  chosen, the scope of the operators in (i), (ii) (`hO`).  In the Core's case (b) the terms are
  given on the parameters of the polymer `Z` only; the hypotheses are reached as for the operators
  (see the note on the setting above and the docstring of `IsActivityTermFamily`), by
  `IsBoundedActivityTermFamilyOn.restrictTerms` (`Core/ActivityRestrict.lean`).
* **The numbers `K_𝔠`.**  (iii) asks of the terms the bound `eq:activity-term-general` with numbers
  `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`; the Core asks them of factors `𝔠_{𝐃,P}` as in
  (ii), but only the numbers enter.  `K ≥ 0` is a hypothesis of the summation: without the pair
  `(∅, ∅)` the activity can vanish while the bound is negative.
* **`eq:domain-sum`** enters at the rate `ρ_D - 2⁹θ` of the weights of the domains, at least `κ_c`
  (`IsActivitySumRate.kappaC_le_sub`).  `IsActivitySetting` asks it at the rate `κ` only; on a grid
  it holds at every rate `≥ κ_c` by `lem:cube-count`, the domains being distinct
  (`IsGridGeometry.isDomainSummable`).
* **`[CompleteSpace E']`** is used for the analyticity of the holomorphic functions of finitely many
  parameters (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`); without marked factors `𝒳` is
  a constant of `E'`, and the Core's values lie in `ℂ` or in finite-dimensional spaces.
* **The marked factors.**  Without marked factors, `𝒳` is the constant `m()` of `E'`, bounded by
  `X_sup` (`IsActivitySetting.norm_marked_le`); the Core's `‖𝒳‖_sup = 1`.  The bounds carry the
  factor `X_sup`.
* **Sharper intermediates.**  The coefficient of a term is bounded by `e^{-κ₁ #σ}` (the Core:
  `e^{-(κ₁ - 1)#σ}`), and `#(Z₀ \ Y₀) ≤ 2 #P` (the Core: `32 #P`); the statements keep the Core's
  constants.  In (iv) the coefficient bound `e^{-κ₁ #σ}` gives the condition `3τ ≤ 4κ` where the
  Core uses `3τ ≤ 4κ - 1`.

## References

* Core, `lem:activity-sum`, `eq:activity-sum-constant`, `eq:activity-sum-conditions`,
  `eq:activity-sum`, `eq:activity-sum-mean`, `eq:activity-sum-terms`, `eq:activity-sum-counts`,
  `eq:activity-sum-geometry`, `lem:activity-term`, `eq:activity-term-general`,
  `lem:parameter-expansion`, `lem:cube-count`, `eq:domain-sum`, `def:fluctuation-activities`(v);
  the consumers `prop:mean-integral`(i),(v).
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The families of terms of `lem:activity-sum` -/

section TermFamily

variable {T ι 𝔊 P E' : Type*} [Fintype T] [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]

/-- **A family of terms on the domains of `lem:activity-term`** (Core, `lem:activity-sum`(iii):
functions `f̃_{𝐃,P}` "on the same polydiscs, holomorphic in `(s, λ)`"; `lem:activity-term` gives
this of the terms `f_{𝐃,P,𝔠}`): for every pair `(𝐃, P)` with `Z₀ = Z₀(𝐃, P)` nonempty, the term
`(s, λ) ↦ f̃_{𝐃,P}(λ)(s)` is holomorphic on the polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters
`Δ` outside the centre `Z'₀`, times `𝓛`.  The function `H̃(Z)` of `lem:activity-sum` is
`activity g G (K.pairSum (f l)) Z`.

**The scope.**  The domain is the polydisc of all the parameters outside `Z'₀`, for every pair,
before a polymer `Z` is chosen.  In the Core's case (b) of `lem:activity-term` the terms are given
for one polymer `Z`, on its parameters only (`IsActivityTermFamilyOn`,
`Core/ActivityRestrict.lean`); that case is reached by precomposing the terms with the restriction
of the parameters to the cubes of `Z`, and by putting `0` at the pairs whose union `Z₀` is not that
of a pair `(Z, Z₀)` (`IsActivityPair`): `FluctuationGeometry.restrictTerms`, a family of this kind
by `IsActivityTermFamilyOn.restrictTerms`.  `H̃(Z)` sees only those pairs and the parameters on
`Z`. -/
structure IsActivityTermFamily (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) (κ₁ : ℝ)
    (𝓛 : Set P) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E') : Prop where
  /-- The term of every pair with `Z₀` nonempty is holomorphic in `(s, λ)` on the domain. -/
  differentiableOn : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    DifferentiableOn ℂ (fun x ↦ f x.2 𝒟 B x.1) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛)

/-- **A family of terms on the domains of `lem:activity-term`, bounded by `C`** (Core,
`lem:activity-sum`(iii): "holomorphic in `(s, λ)` and bounded by `e^{θ #(Z₀)}` times the right side
of `eq:activity-term-general`", with `C 𝐃 P` that number; `lem:activity-term` gives it of the
terms `f_{𝐃,P,𝔠}` with `θ = 0`): `IsActivityTermFamily`, and `‖f̃_{𝐃,P}(λ)(s)‖ ≤ C 𝐃 P` on the
domain of every pair with `Z₀` nonempty.  The scope of the domains is that of
`IsActivityTermFamily`. -/
structure IsBoundedActivityTermFamily (g G : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (κ₁ : ℝ) (𝓛 : Set P) (f : P → Finset ι → Finset T → (G.Idx → ℂ) → E')
    (C : Finset ι → Finset T → ℝ) : Prop extends IsActivityTermFamily g G K κ₁ 𝓛 f where
  /-- The term of every pair with `Z₀` nonempty is bounded by `C` on the domain. -/
  norm_le : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty →
    ∀ x ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B)
      (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B))ᶜ κ₁ 𝓛, ‖f x.2 𝒟 B x.1‖ ≤ C 𝒟 B

variable {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ₁ : ℝ} {𝓛 𝓛' : Set P}
  {f f' : P → Finset ι → Finset T → (G.Idx → ℂ) → E'} {C C' : Finset ι → Finset T → ℝ}

namespace IsActivityTermFamily

/-- A family of terms on the domains of `𝓛` is one on the domains of every `𝓛' ⊆ 𝓛`. -/
theorem mono (hf : IsActivityTermFamily g G K κ₁ 𝓛 f) (h : 𝓛' ⊆ 𝓛) :
    IsActivityTermFamily g G K κ₁ 𝓛' f where
  differentiableOn 𝒟 B hB hZ₀ := (hf.differentiableOn 𝒟 B hB hZ₀).mono (Set.prod_mono le_rfl h)

variable (g G K κ₁ 𝓛) in
/-- The terms `0` form a family of terms. -/
theorem zero :
    IsActivityTermFamily g G K κ₁ 𝓛 (0 : P → Finset ι → Finset T → (G.Idx → ℂ) → E') where
  differentiableOn _ _ _ _ := differentiableOn_const 0

/-- The sums `f̃_{𝐃,P} + f̃'_{𝐃,P}` of two families of terms form a family of terms. -/
theorem add (hf : IsActivityTermFamily g G K κ₁ 𝓛 f) (hf' : IsActivityTermFamily g G K κ₁ 𝓛 f') :
    IsActivityTermFamily g G K κ₁ 𝓛 (f + f') where
  differentiableOn 𝒟 B hB hZ₀ :=
    (hf.differentiableOn 𝒟 B hB hZ₀).add (hf'.differentiableOn 𝒟 B hB hZ₀)

end IsActivityTermFamily

namespace IsBoundedActivityTermFamily

/-- A family bounded by `C` is bounded by every larger `C'`. -/
theorem mono_bound (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty → C 𝒟 B ≤ C' 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C' where
  toIsActivityTermFamily := hf.toIsActivityTermFamily
  norm_le 𝒟 B hB hZ₀ x hx := (hf.norm_le 𝒟 B hB hZ₀ x hx).trans (h 𝒟 B hB hZ₀)

/-- A family bounded by `C` on the domains of `𝓛` is one on the domains of every `𝓛' ⊆ 𝓛`. -/
theorem mono (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) (h : 𝓛' ⊆ 𝓛) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛' f C where
  toIsActivityTermFamily := hf.toIsActivityTermFamily.mono h
  norm_le 𝒟 B hB hZ₀ x hx := hf.norm_le 𝒟 B hB hZ₀ x (Set.prod_mono le_rfl h hx)

variable (g G K κ₁ 𝓛) in
/-- The terms `0` form a family of terms bounded by every `C ≥ 0`. -/
theorem zero (hC : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → (K.pairUnion 𝒟 B).Nonempty → 0 ≤ C 𝒟 B) :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (0 : P → Finset ι → Finset T → (G.Idx → ℂ) → E') C where
  toIsActivityTermFamily := .zero g G K κ₁ 𝓛
  norm_le 𝒟 B hB hZ₀ _ _ := by simpa using hC 𝒟 B hB hZ₀

/-- The sums of two families of terms bounded by `C` and by `C'` form a family bounded by
`C + C'`. -/
theorem add (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C)
    (hf' : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f' C') :
    IsBoundedActivityTermFamily g G K κ₁ 𝓛 (f + f') (C + C') where
  toIsActivityTermFamily := hf.toIsActivityTermFamily.add hf'.toIsActivityTermFamily
  norm_le 𝒟 B hB hZ₀ x hx :=
    (norm_add_le _ _).trans (add_le_add (hf.norm_le 𝒟 B hB hZ₀ x hx) (hf'.norm_le 𝒟 B hB hZ₀ x hx))

end IsBoundedActivityTermFamily

end TermFamily

/-! ### The coefficient of a term holomorphic on the domain of `lem:activity-term` -/

section Coefficient

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {P E' : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {Z₀ : Finset g.Idx} {κ₁ : ℝ} {𝓛 : Set P} {F : P → (G.Idx → ℂ) → E'}

/-- **The sum over the pairs of a family of terms is analytic** on the polydisc of all the
parameters outside the centre, at every `λ ∈ 𝓛`, for every nonempty `Z₀`. -/
theorem IsActivityTermFamily.analyticOnNhd_pairSum {T ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
    [Fintype ι] [Fintype 𝔊] {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'} (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (hZ₀ : Z₀.Nonempty) {l : P} (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (K.pairSum (f l) Z₀) (CubeGrid.activityPolydisc g G Z₀
      (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) := by
  refine FluctuationGeometry.pairSum_induction (AnalyticOnNhd ℂ · _)
    (fun _ _ ↦ AnalyticOnNhd.add) analyticOnNhd_const fun 𝒟 B hB hZ ↦ ?_
  subst hZ
  exact CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀) hl

variable {κ δI M εV cA CA : ℝ} (h : ActivityConditions κ κ₁ δI M εV cA CA)
  (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
    (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
include h hF

/-- **The coefficient of a term is holomorphic in `λ`** (Core, the proof of `lem:activity-sum`,
"Holomorphy"): for a function `F` holomorphic in `(s, λ)` on the domain of `lem:activity-term`,
the coefficient `F_σ` is holomorphic in `λ ∈ 𝓛`. -/
theorem ActivityConditions.differentiableOn_coeff_of_differentiableOn (σ : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ ParamExp.coeff σ (F l) 0) 𝓛 := by
  exact ParamExp.differentiableOn_coeff
    (fun _ hl ↦ h.analyticOnNhd_of_differentiableOn_activityDomain hF hl σ)
    fun _ hq ↦ hF.curry_right_prod (h.unitBox_subset_activityPolydisc_compl Z₀ σ hq)

/-- **The coefficient of a term** (Core, the proof of `lem:activity-sum`, "The terms"):
`lem:parameter-expansion` on the polydisc `|s(Δ)| < e^{κ₁+1}` of `lem:activity-term` bounds the
coefficient `F_σ` of a function `F` holomorphic in `(s, λ)` on the domain of the lemma and bounded
there by `C` by `C e^{-κ₁ #σ}` (the Core: `e^{-(κ₁ - 1)#σ}`). -/
theorem ActivityConditions.norm_coeff_le_of_differentiableOn {C : ℝ}
    (hb : ∀ x ∈ CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛,
      ‖F x.2 x.1‖ ≤ C) {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ‖ParamExp.coeff σ (F l) 0‖ ≤ C * Real.exp (-(κ₁ * #σ)) := by
  have hball := CubeGrid.ball_subset_activityPolydisc_compl (g := g) (G := G) Z₀
    (Real.exp (κ₁ + 1))
  have hc := ParamExp.norm_coeff_le_of_ball σ (by linarith [h.one_le_κ₁] : (1 : ℝ) ≤ κ₁ + 1)
    ((CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain hF hl).mono hball)
    (fun p hp ↦ hb (p, l) ⟨hball hp, hl⟩) (Metric.mem_ball_self (Real.exp_pos _))
  rwa [add_sub_cancel_right, neg_mul] at hc

omit hF

variable {T ι 𝔊 : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}

/-- **The coefficient of `Σ_{Z₀(𝐃, P) = Z₀} f_{𝐃,P}` is the sum of those of its terms** (Core, the
proof of `lem:activity-sum`, "The terms"), for terms holomorphic in `(s, λ)` on the domains of
`lem:activity-term`. -/
theorem ActivityConditions.coeff_pairSum (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (hZ₀ : Z₀.Nonempty) {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    ParamExp.coeff σ (K.pairSum (f l) Z₀) 0 =
      K.pairSum (fun 𝒟 B ↦ ParamExp.coeff σ (f l 𝒟 B) 0) Z₀ := by
  rw [FluctuationGeometry.pairSum_def, FluctuationGeometry.pairSum_def,
    ParamExp.coeff_sum _ (FluctuationGeometry.forall_mem_pairsOf.2 fun 𝒟 B hB hZ ↦ ?_)]
  subst hZ
  exact (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀) hl).mono (h.unitBox_subset_activityPolydisc_compl _ σ)

/-- **"The terms" of `lem:activity-sum`**, `eq:activity-sum-terms` (Core, the proof): for a family
of terms `f̃_{𝐃,P}` holomorphic on the domains of `lem:activity-term` and bounded there by
`C 𝐃 P`, `‖H̃(Z)‖ ≤ Σ C 𝐃 P e^{-κ₁ #σ}` over the pairs `(𝐃, P)` whose union `Z₀ = Z₀(𝐃, P)` is that
of a pair `(Z, Z₀)`, `σ` the cubes of `Z \ Z'₀`: `lem:parameter-expansion` for each term
(`norm_coeff_le_of_differentiableOn`; the Core: `e^{-(κ₁ - 1)#σ}`), and the regrouping of the
sums over the `Z₀` and over their pairs (`FluctuationGeometry.sum_pairSum`). -/
theorem ActivityConditions.norm_activity_pairSum_le_sum {C : Finset ι → Finset T → ℝ}
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      ∑ p ∈ K.pairs with K.pairUnion p.1 p.2 ∈ activityPairs g G Z, C p.1 p.2 *
        Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion p.1 p.2)))) := by
  rw [← FluctuationGeometry.sum_pairSum (fun 𝒟 B ↦ C 𝒟 B *
    Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))))]
  refine norm_activity_le.trans (sum_le_sum fun Z₀ hZ₀ ↦ ?_)
  have hZ₀' : Z₀.Nonempty := (mem_activityPairs.1 hZ₀).nonempty
  rw [activityTerm_def, h.coeff_pairSum hf.toIsActivityTermFamily hZ₀' hl]
  refine (FluctuationGeometry.norm_pairSum_le _ _).trans
    (FluctuationGeometry.pairSum_le_pairSum fun 𝒟 B hB hZ ↦ ?_)
  subst hZ
  exact h.norm_coeff_le_of_differentiableOn (F := fun l ↦ f l 𝒟 B)
    (hf.differentiableOn _ _ hB hZ₀') (hf.norm_le _ _ hB hZ₀') hl _

variable {wY : ι → ℝ} {wP : T → ℝ} {X : ℝ} {C : Finset ι → Finset T → ℝ}

/-- **"The sum", the products of the weights** (Core, the proofs of `lem:activity-sum` and of
`lem:marked-activity`): if the bound `C(𝐃, P)` of each term of a family, times the factor
`e^{-κ₁ #σ}` of `lem:parameter-expansion`, is at most `X Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P(b)` for the
pairs `(Z, Z₀(𝐃, P))`, then `‖H̃(Z)‖` is at most `X` times the sum of these products over those
pairs. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_sum_prod
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      X * ∑ p ∈ K.pairs with K.pairUnion p.1 p.2 ∈ activityPairs g G Z,
        (∏ y ∈ p.1, wY y) * ∏ b ∈ p.2, wP b := by
  rw [mul_sum]
  refine (h.norm_activity_pairSum_le_sum hf hl Z).trans (sum_le_sum fun p hp ↦ ?_)
  obtain ⟨hB, hpair⟩ := mem_filter.1 hp
  exact hb p.1 p.2 (FluctuationGeometry.mem_pairs.1 hB) (mem_activityPairs.1 hpair)

/-- **"The sum" of `lem:marked-activity`** (Core, the proof): if the bound `C(𝐃, P)` of each term
of a family, times the factor `e^{-κ₁ #σ}` of `lem:parameter-expansion`, is at most
`X Π_{Y ∈ 𝐃} w(Y) Π_{b ∈ P} w_P(b)` for the pairs `(Z, Z₀(𝐃, P))`, with nonnegative weights, then
`‖H̃(Z)‖ ≤ X e^W`, `W` the sum of the weights `w(Y)` of the domains `Y ⊆ Z` and `w_P(b)` of the
bonds with both ends in `Z` (`FluctuationGeometry.domainBondWeight`): the sum over the pairs,
`(∅, ∅)` included, is at most `Π(1 + w(Y)) Π(1 + w_P) ≤ e^W`. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_exp_weight
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hX : 0 ≤ X) (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤ X * Real.exp (K.domainBondWeight g G wY wP Z) :=
  (h.norm_activity_pairSum_le_mul_sum_prod hf hl Z hb).trans <| mul_le_mul_of_nonneg_left
    (sum_prod_mul_prod_le_exp hwY hwP fun _ hp ↦
      (mem_activityPairs.1 (mem_filter.1 hp).2).subset_domains_and_bondsIn) hX

/-- **"The sum" of `lem:activity-sum`** (Core, the proof): as
`norm_activity_pairSum_le_mul_exp_weight`, without marked factors, so that the pair `(∅, ∅)`, with
`Z₀(∅, ∅) = ∅`, is not one of the sum: `‖H̃(Z)‖ ≤ X W e^W`. -/
theorem ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight [IsEmpty 𝔊]
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f C) {l : P} (hl : l ∈ 𝓛) (Z : Finset G.Idx)
    (hX : 0 ≤ X) (hwY : ∀ y, 0 ≤ wY y) (hwP : ∀ b, 0 ≤ wP b)
    (hb : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      C 𝒟 B * Real.exp (-(κ₁ * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))) ≤
        X * ((∏ y ∈ 𝒟, wY y) * ∏ b ∈ B, wP b)) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      X * (K.domainBondWeight g G wY wP Z * Real.exp (K.domainBondWeight g G wY wP Z)) := by
  refine (h.norm_activity_pairSum_le_mul_sum_prod hf hl Z hb).trans <| mul_le_mul_of_nonneg_left
    (sum_prod_mul_prod_le_mul_exp hwY hwP (fun _ hp ↦
      (mem_activityPairs.1 (mem_filter.1 hp).2).subset_domains_and_bondsIn) fun h0 ↦ ?_) hX
  obtain ⟨q, hq⟩ := (mem_activityPairs.1 (mem_filter.1 h0).2).nonempty
  simp at hq

end Coefficient

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- `X_sup ≥ 0`: it bounds the norm of the marked factors at the field `0`, which lies below the
threshold `t > 0`. -/
theorem Xsup_nonneg {l : P} (hl : l ∈ 𝓛) : 0 ≤ Xsup :=
  (norm_nonneg _).trans (hS.norm_marked_le l hl 0 fun _ _ _ ↦ by simpa using hS.t_pos)

end IsActivitySetting

/-! ### The summation of `lem:activity-sum` -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA θ : ℝ} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {K𝔠 : Finset ι → Finset T → ℝ}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- **`lem:activity-sum`, the holomorphy, for a family of terms** (Core, the proof, "Holomorphy",
and (iii)): for functions `f̃_{𝐃,P}` holomorphic in `(s, λ)` on the domains of `lem:activity-term`,
the function `H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` is holomorphic in
`λ ∈ 𝓛`, for every union `Z` of cubes of `π_{n+1}`. -/
theorem differentiableOn_activity_pairSum (hf : IsActivityTermFamily g G K κ₁ 𝓛 f)
    (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l ↦ activity g G (K.pairSum (f l)) Z) 𝓛 := by
  simp only [activity_def, activityTerm_def]
  refine DifferentiableOn.fun_sum fun Z₀ hZ₀ ↦ ?_
  have hZ₀' : Z₀.Nonempty := (mem_activityPairs.1 hZ₀).nonempty
  have h : DifferentiableOn ℂ (K.pairSum (fun 𝒟 B l ↦
      ParamExp.coeff (Z \ CubeGrid.activityCentre g G Z₀) (f l 𝒟 B) 0) Z₀) 𝓛 :=
    FluctuationGeometry.pairSum_induction (DifferentiableOn ℂ · 𝓛)
      (fun _ _ ↦ DifferentiableOn.add) (differentiableOn_const 0) fun 𝒟 B hB hZ ↦ by
        subst hZ
        exact hS.differentiableOn_coeff_of_differentiableOn (F := fun l ↦ f l 𝒟 B)
          (hf.differentiableOn _ _ hB hZ₀') _
  refine h.congr fun l hl ↦ ?_
  rw [FluctuationGeometry.pairSum_apply]
  exact hS.coeff_pairSum hf hZ₀' hl _

/-- **The summation of `lem:activity-sum`** (Core, the proof of (ii), and its parts "(iii)" and
"(iv)"): in the setting of `lem:activity-term`, without marked factors, in the setting of
`lem:activity-sum` (`IsActivitySumSetting`), at rate data `(ρ, β, ρ_D)` (`IsActivitySumRate`), let
`θ ∈ [0, 1]` and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of
`lem:activity-term` and bounded there by `e^{θ #(Z₀)}` times the right side of
`eq:activity-term-general` (`IsBoundedActivityTermFamily`) with numbers
`K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))` (`FluctuationGeometry.activityPairWeight`),
`K ≥ 0`, `w ≥ 0`.  If `2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, with `ε_H` at the bond exponent `β`, the
function `H̃(Z)` formed from them as `𝖧(Z)` is formed from `f(Z₀; ·)` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-ρ d_{n+1}(Z)}` for every polymer `Z` of
`π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  Its cases are `lem:activity-sum`(i)–(iv).  The
proof is the Core's: each term against `e^{τ d}` (`exp_mul_activityBound_mul_exp_le`), "The terms"
and the sum over the pairs
(`ActivityConditions.norm_activity_pairSum_le_mul_weight_mul_exp_weight`),
`W ≤ e^{2⁹θ} ε_H(e^{32θ}w) #(Z)` (`sum_activityDomainWeight_add_le`), and the arithmetic. -/
theorem norm_activity_pairSum_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant β
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(ρ * G.linSize Z)) := by
  classical
  -- the numbers
  have hK := hA.isGridGeometry
  have hX : 0 ≤ Xsup := hS.Xsup_nonneg hl
  have hw' : 0 ≤ Real.exp (32 * θ) * w := by positivity
  -- the weights of the domains; the bonds have the weight `w_P = e^{βκ + 32 + 32θ} w`
  set wY : ι → ℝ := fun y ↦ Real.exp (2 ^ 9 * θ) *
    activityDomainWeight M κ E₀ εV cA (ρD - 2 ^ 9 * θ) (K.size y)
  have hwY : ∀ y, 0 ≤ wY y := fun y ↦
    mul_nonneg (Real.exp_pos _).le (activityDomainWeight_nonneg hS.εV_pos.le hS.cA_pos.le _ _)
  -- "The sum": each term against `e^{τ d}`, and the sum over the pairs
  have h := hS.norm_activity_pairSum_le_mul_weight_mul_exp_weight hf hl Z
    (X := Xsup * Kc * Real.exp (-((ρ + 2) * G.linSize Z))) (by positivity) hwY
    (fun _ ↦ activityBondWeight_nonneg hw') fun 𝒟 B hB hpair ↦
      (mul_le_mul_of_nonneg_right (FluctuationGeometry.activityTermBound_mono hX hS.cA_pos.le
        hS.E₀_pos.le hS.εV_pos.le (hK𝔠 _ _ hB)) (Real.exp_pos _).le).trans
        (exp_mul_activityBound_mul_exp_le hA hZ hpair.activityCentre_subset hr hS.E₀_pos
          hS.εV_pos hS.M_pos hS.cA_pos hX hKc hw hθ₀)
  -- `W ≤ e^{2⁹θ} ε_H(e^{32θ}w) #(Z)`, by `eq:domain-sum`
  have hW := sum_activityDomainWeight_add_le (a := Real.exp (2 ^ 9 * θ)) (β := β) (M := M)
    (κ := κ) (E₀ := E₀) (Real.one_le_exp (by positivity))
    (hK.isDomainSummable (hr.kappaC_le_sub hθ₁)) hK.domainCubes_nonempty hS.isBondBounded
    hA.side_dvd Z hS.εV_pos.le hS.cA_pos.le hw'
  refine activitySum_le_of_le_mul_exp (CubeGrid.linSize_nonneg Z) (mul_nonneg hX hKc)
    (mul_nonneg (Real.exp_pos _).le (activitySumConstant_nonneg hS.εV_pos.le hS.cA_pos.le hw'))
    (FluctuationGeometry.domainBondWeight_nonneg hwY (fun _ ↦ activityBondWeight_nonneg hw') Z)
    hW
    (CubeGrid.card_le_two_pow_nine_mul G hZ) hε ?_
  simpa only [mul_assoc] using h

/-- **`lem:activity-sum`(iii)**, `eq:activity-sum-mean` (Core): in the setting of
`lem:activity-term`, without marked factors, in the setting of `lem:activity-sum`, let `θ ∈ [0, 1]`
and let `f̃_{𝐃,P}` be functions holomorphic in `(s, λ)` on the domains of `lem:activity-term` and
bounded there by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general`
(`IsBoundedActivityTermFamily`) with numbers `K_𝔠 ≤ K w^{#P} Π_{Y ∈ 𝐃}(1 + 2¹²M⁴(1 + d_n(Y)))`
(`FluctuationGeometry.activityPairWeight`), `K ≥ 0`, `w ≥ 0`.  If
`2⁹ e^{2⁹θ} ε_H(e^{32θ}w) ≤ 1`, the function `H̃(Z)` formed from them as `𝖧_𝔠(Z)` is formed from
the terms `f_{𝐃,P,𝔠}` satisfies
`|H̃(Z)| ≤ 2¹¹ X_sup K e^{2⁹θ} ε_H(e^{32θ}w) e^{-11/10 κ d_{n+1}(Z)}`
for every polymer `Z` of `π_{n+1}`; the Core's `‖𝒳‖_sup = X_sup = 1`.  It is holomorphic in `λ`
(`differentiableOn_activity_pairSum`).  The Core asks the numbers `K_𝔠` of factors `𝔠_{𝐃,P}` as
in (ii), and `K > 0`, `w ∈ (0, 1]`; only the numbers enter, and `K ≥ 0`, `w ≥ 0` suffice.  It is
the form in which `prop:mean-integral`(i) bounds the activities with a mean, with
`K_𝔠 = w^{#P}`, `K = 1` (`FluctuationGeometry.pow_card_le_activityPairWeight`). -/
theorem norm_activity_pairSum_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hA (.of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hf hKc hK𝔠
    hw hε hZ hl

/-- **`lem:activity-sum`(iv) for (iii)** (Core, "A higher rate"): `norm_activity_pairSum_le` with
`ε^♯_H`, the number `eq:activity-sum-constant` with `e^{393κ + 32}` in the place of
`e^{377κ + 32}`, in the hypothesis and in the bound, and with the rate `5/4 κ` in the place of
`11/10 κ`.  `prop:mean-integral`(v) uses it. -/
theorem norm_activity_pairSum_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamily g G K κ₁ 𝓛 f (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ K.activityPairWeight M Kc w 𝒟 B) (hw : 0 ≤ w)
    (hε : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (f l)) Z‖ ≤
      2 ^ 11 * (Xsup * Kc) * (Real.exp (2 ^ 9 * θ) * activitySumConstant 393
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Real.exp (32 * θ) * w)) *
        Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hS.norm_activity_pairSum_le_of_rate hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ₀ hθ₁ hf
    hKc hK𝔠 hw hε hZ hl

end IsActivitySetting

end CoreLean.WilsonLoop
