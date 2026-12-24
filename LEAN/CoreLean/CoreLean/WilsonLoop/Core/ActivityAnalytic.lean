module

public import CoreLean.WilsonLoop.Core.ActivityTerm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Curry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

@[expose] public section

/-!
# Functions holomorphic on the domain of `lem:activity-term` are analytic

The terms of `lem:activity-term` and `lem:activity-sum` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are holomorphic in `(s, λ)` on the domain
`|s(Δ)| < e^{κ₁+1}`, `Δ ∉ Z'₀`, times `𝓛` (`CubeGrid.activityDomain`), and their coefficients
`f_σ` (`ParamExp.coeff`) read them near the unit boxes of the parameters.  A function holomorphic
on that domain is analytic in `s` on the polydisc, the parameters being finitely many
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`), hence on the boxes, which lie in the
polydisc for `κ₁ > -1`.  For the same reason the activity `𝖧(Z)` reads families analytic on the
polydiscs there only.

## Main statements

* `CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain`: analytic on the polydisc.
* `CubeGrid.analyticOnNhd_unitBox_of_differentiableOn_activityDomain`: analytic on every box, for
  `κ₁ > -1`; `ActivityConditions.analyticOnNhd_of_differentiableOn_activityDomain` is its form
  under the conditions of `lem:activity-term`.
* `activity_congr_of_eqOn_activityPolydisc`: for `κ₁ > -1`, two families equal on the polydiscs,
  where one of them is analytic, have the same activity `𝖧(Z)`.

## References

* Core, `lem:activity-term`, `lem:activity-sum` (the proof, "The terms" and "Holomorphy"),
  `lem:parameter-expansion`, `def:fluctuation-activities`(v).
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {P E' : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {Z₀ : Finset g.Idx} {κ₁ : ℝ} {𝓛 : Set P} {F : P → (G.Idx → ℂ) → E'}

/-- **A function holomorphic in `(s, λ)` on the domain of `lem:activity-term` is analytic in `s`**
on the polydisc of all the parameters outside the centre, at every `λ ∈ 𝓛`. -/
theorem CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain
    (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
    {l : P} (hl : l ∈ 𝓛) :
    AnalyticOnNhd ℂ (F l)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))) :=
  (hF.curry_left_prod hl).analyticOnNhd_of_finiteDimensional
    (CubeGrid.isOpen_activityPolydisc_compl _ _)

/-- **A function holomorphic in `(s, λ)` on the domain of `lem:activity-term` is analytic in `s`
on every box of parameters at `0`**, at every `λ ∈ 𝓛`, for `κ₁ > -1`: the boxes lie in the polydisc
of all the parameters outside the centre, of radius `e^{κ₁+1} > 1`. -/
theorem CubeGrid.analyticOnNhd_unitBox_of_differentiableOn_activityDomain (hκ₁ : -1 < κ₁)
    (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
    {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    AnalyticOnNhd ℂ (F l) (ParamExp.unitBox σ 0) :=
  (CubeGrid.analyticOnNhd_of_differentiableOn_activityDomain hF hl).mono
    (CubeGrid.unitBox_subset_activityPolydisc_compl_of_neg_one_lt Z₀ σ hκ₁)

/-- **A function holomorphic in `(s, λ)` on the domain of `lem:activity-term` is analytic in `s`
on every box of parameters at `0`**, at every `λ ∈ 𝓛`, under the conditions of the lemma
(`CubeGrid.analyticOnNhd_unitBox_of_differentiableOn_activityDomain`, `κ₁ ≥ 1`). -/
theorem ActivityConditions.analyticOnNhd_of_differentiableOn_activityDomain {κ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA)
    (hF : DifferentiableOn ℂ (fun x ↦ F x.2 x.1)
      (CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛))
    {l : P} (hl : l ∈ 𝓛) (σ : Finset G.Idx) : AnalyticOnNhd ℂ (F l) (ParamExp.unitBox σ 0) :=
  CubeGrid.analyticOnNhd_unitBox_of_differentiableOn_activityDomain
    (by linarith [h.one_le_κ₁]) hF hl σ

/-- **The activity reads the families on the polydiscs of `lem:activity-term`** (Core,
`def:fluctuation-activities`(v), from `lem:parameter-expansion`): for `κ₁ > -1`, if, at every pair
`(Z, Z₀)`, `f(Z₀; ·)` is analytic on the polydisc `|s(Δ)| < e^{κ₁+1}`, `Δ ∉ Z'₀`, and
`f'(Z₀; ·) = f(Z₀; ·)` there, then `f` and `f'` have the same activity `𝖧(Z)`: the polydisc is open
and contains the boxes (`activity_congr_of_eqOn_of_isOpen`). -/
theorem activity_congr_of_eqOn_activityPolydisc (hκ₁ : -1 < κ₁)
    {f f' : Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx}
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ → AnalyticOnNhd ℂ (f Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1))))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ → Set.EqOn (f Z₀) (f' Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1)))) :
    activity g G f Z = activity g G f' Z :=
  activity_congr_of_eqOn_of_isOpen (fun Z₀ _ ↦ CubeGrid.isOpen_activityPolydisc_compl Z₀ _)
    (fun Z₀ _ ↦ CubeGrid.unitBox_subset_activityPolydisc_compl_of_neg_one_lt Z₀ _ hκ₁) hf h

end CoreLean.WilsonLoop
