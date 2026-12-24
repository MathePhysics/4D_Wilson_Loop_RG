module

public import CoreLean.WilsonLoop.Core.ActivityVanishing
public import CoreLean.WilsonLoop.Core.BackgroundOperators

@[expose] public section

/-!
# The polymer representation of the fluctuation integral — `lem:fluctuation-identity`(iv)

The Core's `lem:fluctuation-identity`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`): at the
background, the fluctuation integral `𝖨` of `eq:data-integral` is the sum of the activities
`𝖧(Z)` over the nonempty unions `Z` of cubes of `π_{n+1}`, plus `1` when `𝔊 = ∅`; for `𝔊 = ∅`
this is the polymer sum `eq:fluctuation-polymers`,
`𝖨 = 1 + Σ_{m ≥ 1} (1/m!) Σ_{(Z_1, …, Z_m)} Π_{i<j} ζ(Z_i, Z_j) Π_i 𝖧(Z_i)`, over the polymers
`Z_i` which meet `Λ`.

The proof follows the Core's.  `𝖨 = Σ_{Z₀} f(Z₀; (1, …, 1))` by the Mayer step and
`lem:fluctuation-identity`(i); the parameter expansion `eq:parameter-expansion` and (ii) give
`f(Z₀; (1, …, 1)) = Σ_Z 𝖧(Z, Z₀)` for `Z₀ ≠ ∅`, the sum over the pairs `(Z, Z₀)`; exchanging the
finite sums gives `𝖨 = ∫ 𝖥(∅) dμ_𝖢 + Σ_Z 𝖧(Z)`.  Without marks, (iii) writes `𝖧(Z)` as the product
over the components of `Z` and makes it vanish unless every component meets `Λ`, and the sum over
the unions `Z` becomes the polymer sum (`Cubes.sum_prod_components_eq_polymerSum`).

## Main statements

* `apply_piecewise_eq_sum_activityTerm`: `f(Z₀; s) = Σ_Z 𝖧(Z, Z₀)` at the parameters `1` outside
  the centre and `0` on it, for any family `f` holomorphic on a polydisc of a radius `r > 1` whose
  coefficients vanish as in `lem:fluctuation-identity`(ii); `apply_one_eq_sum_activityTerm` at
  `s = (1, …, 1)` for a family which does not read the parameters of the centre.
* `sum_sum_activityTerm_eq_sum_activity`: `Σ_{Z₀} Σ_Z 𝖧(Z, Z₀) = Σ_Z 𝖧(Z)`.
* `IsActivityTermConstants.integral_eq_integral_empty_add_sum_activity`:
  **`lem:fluctuation-identity`(iv)**, first part, for any marks: `𝖨 = ∫ 𝖥(∅) dμ_𝖢 + Σ_Z 𝖧(Z)`.
* `IsActivityTermConstants.integral_eq_one_add_sum_activity`: the Core's form without marks,
  `𝖨 = 1 + Σ_Z 𝖧(Z)`; `IsActivityTermConstants.integral_eq_sum_activity_of_markedUnion_ne_empty`:
  `𝖨 = Σ_Z 𝖧(Z)` when some set `D_G` is nonempty.
* `IsActivityTermConstants.integral_eq_sum_prod_components`: without marks,
  `𝖨 = Σ_Z Π_C 𝖧(C)`, the product over the components `C` of `Z`.
* `IsActivityTermConstants.integral_eq_polymerSum`: **`eq:fluctuation-polymers`**, the polymer sum
  over the polymers which meet `Λ` (`Cubes.polymersMeeting`); `integral_eq_polymerSum_domains`
  over all the polymers, and `integral_eq_sum_sequences` in the Core's form, the sum over
  sequences with the weights `1/m!`.

## Implementation notes

* **The constant term** is `∫ 𝖥(∅) dμ_𝖢` for any marks, where the Core has "plus `1` when
  `𝔊 = ∅`": it is `𝒳_∅ = m()` without marks (`1` for the Core's `m`), and `0` when some set `D_G`
  is nonempty (`FluctuationData.integral_resummedTerm_empty_of_isEmpty`,
  `FluctuationData.integral_resummedTerm_empty_eq_zero`).  For a proper geometry the sets `D_G` are
  nonempty, so that `D^# = ∅` only without marks
  (`FluctuationGeometry.IsProper.markedUnion_eq_empty_iff`).
* **The sums run over all the unions `Z`**: `𝖧(∅) = 0` (`activity_empty`), so this is the Core's
  sum over the nonempty unions.
* **The hypotheses on the operators** are the obligations of the walk families of a step: the
  bounds of the walk expansions (`IsBackgroundActivityOperators`), the background at
  `s = (1, …, 1)` (`ConditioningOperators.IsBackgroundAt`), the locality in the parameters
  (`IsParamLocal`) and, for the factorisation, the locality of the linked classes
  (`IsClassLocal`): the bounds and the background for the nonempty `Z₀`, for which the Core forms
  the operators; the locality for all the unions.  The bounds are asked on all of `𝓛`, the others
  at the `λ` of the statement: `IsBackgroundExpansionOperatorsAt` for the expansion, and
  `IsBackgroundOperatorsAt` for the forms without marks which use the factorisation.
* **Universes.**  `IsActivityTermConstants.{u}` puts the target space `E'` of the activities and
  the types of the setting in one universe `u`.  The polymer sum has values in `ℂ : Type`
  (`Cubes.polymerSum`, upstream's `Cluster.Xi`), so the three forms with `Cubes.polymerSum` are
  stated in `Type`; the other statements are universe-polymorphic.
* `lem:fluctuation-identity`(i), second part, is `FluctuationData.paramTerm_one_eq_integral`.

## Not in this file

* The marked regrouping `eq:marked-polymer-sum` (the sum over the pairs `(𝔐, 𝒵)` of marked
  polymers and polymers).

## References

* Core, `lem:fluctuation-identity`(iv) and its proof, `eq:fluctuation-polymers`,
  `eq:marked-polymer-sum`, `def:fluctuation-activities`(v), `lem:parameter-expansion`,
  `thm:polymer-logarithm` (`eq:polymer-sum`).
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The expansion of a term in the activities -/

section Expansion

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E']

variable (g G) in
/-- **The exchange of the sums** (Core, the proof of `lem:fluctuation-identity`(iv): "exchanging
the finite sums"): the sum over the unions `Z₀` of the terms `𝖧(Z, Z₀)` of their pairs is the sum
of the activities `𝖧(Z)` over the unions `Z`. -/
theorem sum_sum_activityTerm_eq_sum_activity (f : Finset g.Idx → (G.Idx → ℂ) → E') :
    ∑ Z₀ : Finset g.Idx, ∑ Z with IsActivityPair g G Z Z₀, activityTerm g G f Z Z₀ =
      ∑ Z : Finset G.Idx, activity g G f Z := by
  simp_rw [activity_def, activityPairs]
  exact sum_comm' (by simp)

variable [CompleteSpace E']

/-- **The expansion of `f(Z₀; ·)` in the terms `𝖧(Z, Z₀)`** (Core, the proof of
`lem:fluctuation-identity`(iv): "by `lem:parameter-expansion` and (ii),
`f(Z₀; (1, …, 1)) = Σ_Z 𝖧(Z, Z₀)` for `Z₀ ≠ ∅`, the sum over the unions `Z ⊃ Z'₀` of cubes of
`π_{n+1}` every component of which contains a component of `Z'₀`, the term of `σ` being
`𝖧(Z'₀ ∪ ⋃σ, Z₀)`"), for any family `f`: if `f(Z₀; ·)` is holomorphic on the polydisc of a radius
`r > 1` of the parameters outside the centre `Z'₀`, and its coefficients `f_σ`, `σ` outside `Z'₀`,
vanish unless every component of `Z'₀ ∪ σ` contains one of `Z'₀` (`lem:fluctuation-identity`(ii),
`coeff_paramIntegral_eq_zero`), then `f(Z₀; s)` at the parameters `1` outside `Z'₀` and `0` on
`Z'₀` is the sum of the terms `𝖧(Z, Z₀)` of the pairs `(Z, Z₀)`.  The parameters of the centre are
put at `0`, as in `activityTerm`; `apply_one_eq_sum_activityTerm` puts them at `1`. -/
theorem apply_piecewise_eq_sum_activityTerm {f : Finset g.Idx → (G.Idx → ℂ) → E'}
    {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) {r : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ (f Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ r))
    (h0 : ∀ σ : Finset G.Idx, Disjoint σ (CubeGrid.activityCentre g G Z₀) →
      ¬Cubes.ComponentsMeet (CubeGrid.activityCentre g G Z₀ ∪ σ)
        (CubeGrid.activityCentre g G Z₀) → ParamExp.coeff σ (f Z₀) 0 = 0) :
    f Z₀ ((CubeGrid.activityCentre g G Z₀)ᶜ.piecewise 1 0) =
      ∑ Z with IsActivityPair g G Z Z₀, activityTerm g G f Z Z₀ := by
  set Z' := CubeGrid.activityCentre g G Z₀
  have ha : AnalyticOnNhd ℂ (f Z₀) (Metric.ball 0 r) :=
    (hf.analyticOnNhd_of_finiteDimensional (CubeGrid.isOpen_activityPolydisc_compl Z₀ r)).mono
      (CubeGrid.ball_subset_activityPolydisc_compl Z₀ r)
  rw [ParamExp.expansion_coeff_of_ball Z'ᶜ hr (f Z₀) ha 0 (Metric.mem_ball_self (by linarith)),
    piecewise_same, ← sum_filter_of_ne (p := fun σ ↦ Cubes.ComponentsMeet (Z' ∪ σ) Z')
      fun σ hσ hne ↦ by_contra fun h ↦ hne (h0 σ (subset_compl_iff_disjoint_right.1
        (mem_powerset.1 hσ)) h)]
  refine sum_nbij' (fun σ ↦ Z' ∪ σ) (fun Z ↦ Z \ Z') (fun σ hσ ↦ ?_) (fun Z hZ ↦ ?_)
    (fun σ hσ ↦ ?_) (fun Z hZ ↦ ?_) fun σ hσ ↦ ?_
  · rw [mem_filter, mem_powerset] at hσ
    simpa using (⟨hZ₀, subset_union_left, hσ.2⟩ : IsActivityPair g G (Z' ∪ σ) Z₀)
  · have hZ : IsActivityPair g G Z Z₀ := by simpa using hZ
    rw [mem_filter, mem_powerset, union_sdiff_of_subset hZ.activityCentre_subset]
    exact ⟨fun x hx ↦ mem_compl.2 (mem_sdiff.1 hx).2, hZ.componentsMeet⟩
  · rw [mem_filter, mem_powerset] at hσ
    exact union_sdiff_cancel_left (subset_compl_iff_disjoint_right.1 hσ.1).symm
  · exact union_sdiff_of_subset (by simpa using hZ : IsActivityPair g G Z Z₀).activityCentre_subset
  · rw [mem_filter, mem_powerset] at hσ
    rw [activityTerm_def, union_sdiff_cancel_left (subset_compl_iff_disjoint_right.1 hσ.1).symm]

/-- **`f(Z₀; (1, …, 1)) = Σ_Z 𝖧(Z, Z₀)`** (Core, the proof of `lem:fluctuation-identity`(iv)), for
a family `f(Z₀; ·)` which depends on the parameters outside the centre `Z'₀` only (the operators
of the Core have none on `Z'₀`, `IsCentreIndependent`), under the hypotheses of
`apply_piecewise_eq_sum_activityTerm`. -/
theorem apply_one_eq_sum_activityTerm {f : Finset g.Idx → (G.Idx → ℂ) → E'}
    {Z₀ : Finset g.Idx} (hZ₀ : Z₀.Nonempty) {r : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ (f Z₀)
      (CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ r))
    (h0 : ∀ σ : Finset G.Idx, Disjoint σ (CubeGrid.activityCentre g G Z₀) →
      ¬Cubes.ComponentsMeet (CubeGrid.activityCentre g G Z₀ ∪ σ)
        (CubeGrid.activityCentre g G Z₀) → ParamExp.coeff σ (f Z₀) 0 = 0)
    (hcent : DependsOn (f Z₀) ↑(CubeGrid.activityCentre g G Z₀)ᶜ) :
    f Z₀ 1 = ∑ Z with IsActivityPair g G Z Z₀, activityTerm g G f Z Z₀ := by
  rw [← apply_piecewise_eq_sum_activityTerm hZ₀ hr hf h0]
  exact hcent fun Δ hΔ ↦ (piecewise_eq_of_mem _ _ _ (mem_coe.1 hΔ)).symm

end Expansion

/-! ### The constant term `∫ 𝖥(∅) dμ_𝖢` -/

namespace FluctuationData

variable {T F P ι 𝔊 Q : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [DecidableEq Q] [MeasurableSpace F] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (D : FluctuationData T F P ι 𝔊 E) {K : FluctuationGeometry T ι 𝔊 Q}
  (m : ContinuousMultilinearMap ℂ E E') (l : P) (μ : Measure (T → F))

/-- **`∫ 𝖥(∅) dμ = 𝒳_∅ = m()` without marks** (Core, `def:fluctuation-activities`(ii): "if
`𝔊 = ∅`, […] `𝖥(∅; A) = 1`"), for a proper geometry and a probability measure: `𝖥(∅) = m()` at
every field (`resummedTerm_empty`). -/
theorem integral_resummedTerm_empty_of_isEmpty [IsEmpty 𝔊] [CompleteSpace E']
    [IsProbabilityMeasure μ] (hK : K.IsProper) :
    ∫ A, D.resummedTerm K m l ∅ A ∂μ = m isEmptyElim := by
  have h : ∀ A, D.resummedTerm K m l ∅ A = m isEmptyElim := fun A ↦ by
    rw [D.resummedTerm_empty K m hK l, Subsingleton.elim (fun G ↦ D.marked G l A)]
  simp_rw [h, integral_const, probReal_univ, one_smul]

/-- **`∫ 𝖥(∅) dμ = 0` if a set `D_G` is nonempty**: every set `Z₀(𝐃, P)` contains `D^#`
(`resummedTerm_eq_zero_of_not_subset`). -/
theorem integral_resummedTerm_empty_eq_zero (hM : K.markedUnion univ ≠ ∅) :
    ∫ A, D.resummedTerm K m l ∅ A ∂μ = 0 := by
  simp_rw [D.resummedTerm_eq_zero_of_not_subset K m l (mt subset_empty.1 hM), integral_zero]

end FluctuationData

/-! ### `lem:fluctuation-identity`(iv) -/

namespace IsActivityTermConstants

section Setting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

section AnyMarks

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {m : ContinuousMultilinearMap ℂ E E'}

/-- **`lem:fluctuation-identity`(iv)**, first part, for any marks (Core: "`𝖨` is the sum of
`𝖧(Z)` over the nonempty unions `Z` of cubes of `π_{n+1}`, plus `1` when `𝔊 = ∅`"): in the
setting of `lem:activity-term`, with the bounds of the walk expansions on the polydiscs of all the
parameters outside the centres of the nonempty `Z₀` (`IsActivityOperators`), operators which do
not read the parameters of the centre nor, through `f(Z₀; ·)`, those of a component without a
cube of the centre (`IsParamLocal`), and which are those of the background at `s = (1, …, 1)` for
a positive definite form `Γ` (`ConditioningOperators.IsBackgroundAt`), the fluctuation integral
against `μ_𝖢 = gaussianOfForm Γ` is `𝖨 = ∫ 𝖥(∅) dμ_𝖢 + Σ_Z 𝖧(Z)`, for `λ ∈ 𝓛`.

The constant `∫ 𝖥(∅) dμ_𝖢` is the Core's `1` without marks (`integral_eq_one_add_sum_activity`)
and `0` when a set `D_G` is nonempty (`integral_eq_sum_activity_of_markedUnion_ne_empty`); the sum
runs over all the unions `Z`, `𝖧(∅)` being `0` (`activity_empty`).  The operator hypotheses are
obligations of the walk families of a step (`IsBackgroundExpansionOperatorsAt`).  The proof uses
`FluctuationData.paramTerm_one_eq_integral` (`lem:fluctuation-identity`(i), second part). -/
theorem integral_eq_integral_empty_add_sum_activity
    (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) :
    D.integral m Γ l = ∫ A, D.resummedTerm K m l ∅ A ∂gaussianOfForm Γ +
      ∑ Z : Finset G.Idx, activity g G (D.paramTerm K m c O l 0) Z := by
  classical
  rw [hS.isData.integral_eq_sum_integral_resummedTerm m hS.isMarkedOn hl hΓ,
    ← add_sum_erase _ _ (mem_univ ∅), ← sum_sum_activityTerm_eq_sum_activity,
    ← add_sum_erase _ _ (mem_univ ∅),
    sum_eq_zero (s := {Z | IsActivityPair g G Z ∅}) fun Z hZ ↦
      absurd (mem_filter.1 hZ).2.nonempty (by simp), zero_add]
  refine congrArg _ (sum_congr rfl fun Z₀ hZ₀ ↦ ?_)
  have hne : Z₀.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hZ₀)
  rw [← FluctuationData.paramTerm_one_eq_integral m K c O hS.isData hS.isMarkedOn hl hΓ
    (hO.isBackgroundAt Z₀ hne)]
  refine apply_one_eq_sum_activityTerm hne hS.one_lt_exp
    (hc.differentiableOn_paramTerm_of_mem hS hne (hO.isBackgroundActivityOperators Z₀ hne) hl)
    (fun σ _ h ↦ hc.coeff_paramTerm_eq_zero hS hne (hO.isBackgroundActivityOperators Z₀ hne)
      hO.isParamLocal.componentLocal hl h)
    fun s s' h ↦ ?_
  rw [FluctuationData.paramTerm_def, FluctuationData.paramTerm_def,
    paramIntegral_congr_of_isCentreIndependent g G hO.isParamLocal.centreIndependent K c 0 Z₀ _
      fun Δ hΔ ↦ h Δ (mem_coe.2 (mem_compl.2 hΔ))]

/-- **`𝖨 = Σ_Z 𝖧(Z)` when a set `D_G` is nonempty** (Core, `lem:fluctuation-identity`(iv): "`𝖨` is
the sum of `𝖧(Z)` over the nonempty unions `Z`", the `1` being there only when `𝔊 = ∅`), under the
hypotheses of `integral_eq_integral_empty_add_sum_activity`. -/
theorem integral_eq_sum_activity_of_markedUnion_ne_empty
    (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) (hM : K.markedUnion univ ≠ ∅) :
    D.integral m Γ l = ∑ Z : Finset G.Idx, activity g G (D.paramTerm K m c O l 0) Z := by
  rw [hc.integral_eq_integral_empty_add_sum_activity hS hO hl hΓ,
    D.integral_resummedTerm_empty_eq_zero m l _ hM, zero_add]

end AnyMarks

section NoMarks

variable [IsEmpty 𝔊]

/-- **`lem:fluctuation-identity`(iv) without marks, the Core's form** (Core: "`𝖨` is the sum of
`𝖧(Z)` over the nonempty unions `Z` of cubes of `π_{n+1}`, plus `1` when `𝔊 = ∅`"):
`𝖨 = 1 + Σ_Z 𝖧(Z)`, for a proper geometry, values in a complete normed `ℂ`-algebra (`ℂ` for the
Core) and the empty product `m = 1`, under the hypotheses of
`integral_eq_integral_empty_add_sum_activity`. -/
theorem integral_eq_one_add_sum_activity {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {m : ContinuousMultilinearMap ℂ E 𝔸}
    (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hK : K.IsProper)
    (hm : ∀ x, m x = 1)
    (hO : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) :
    D.integral m Γ l = 1 + ∑ Z : Finset G.Idx, activity g G (D.paramTerm K m c O l 0) Z := by
  have := isProbabilityMeasure_gaussianOfForm hΓ
  rw [hc.integral_eq_integral_empty_add_sum_activity hS hO hl hΓ,
    D.integral_resummedTerm_empty_of_isEmpty m l _ hK, hm]

/-- **`𝖨 = Σ_Z Π_C 𝖧(C)` without marks** (Core, the proof of `lem:fluctuation-identity`(iv) for
`𝔊 = ∅`): the fluctuation integral is the sum over all the unions `Z` of cubes of `π_{n+1}` of the
products of the activities of the components of `Z`, the empty union giving the term `1`, with
values in a complete normed commutative `ℂ`-algebra (`ℂ` for the Core), by
`integral_eq_one_add_sum_activity` and the factorisation `activity_eq_prod_components`
(`lem:fluctuation-identity`(iii)).  It takes the hypotheses of both, the four on the operators
together (`IsBackgroundOperators`). -/
theorem integral_eq_sum_prod_components {𝔸 : Type u} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {m : ContinuousMultilinearMap ℂ E 𝔸}
    (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) :
    D.integral m Γ l = ∑ Z : Finset G.Idx,
      ∏ C ∈ Cubes.components Z, activity g G (D.paramTerm K m c O l 0) C := by
  classical
  rw [hc.integral_eq_one_add_sum_activity hS hK hm hO.toIsBackgroundExpansionOperatorsAt hl hΓ,
    ← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ (mem_univ ∅), activity_empty, zero_add,
    Cubes.components_empty, prod_empty]
  refine congrArg _ (sum_congr rfl fun Z hZ ↦ ?_)
  exact hc.activity_eq_prod_components hγ hS hg hK hKc hm hO.isBackgroundActivityOperators
    hO.isClassLocal hl (nonempty_iff_ne_empty.2 (ne_of_mem_erase hZ))

end NoMarks

end Setting

/-! ### Without marks: `eq:fluctuation-polymers` -/

section PolymerSum

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E ℂ} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ} {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {l : P} {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}

/-- **`eq:fluctuation-polymers` over all the polymers**: without marks, `𝖨` is the polymer sum
`Ξ` (`Cubes.polymerSum`) of the activities on the set `Cubes.domains` of all the polymers (the
connected unions of cubes of `π_{n+1}`), under the hypotheses of
`integral_eq_sum_prod_components`.  The Core's sum runs over the polymers which meet `Λ`
(`integral_eq_polymerSum`); the activities of the others vanish. -/
theorem integral_eq_polymerSum_domains (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef) :
    D.integral m Γ l = Cubes.polymerSum (Cubes.domains G.num)
      fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1 := by
  rw [← Cubes.sum_prod_components_eq_polymerSum _ fun Z ↦ Cubes.mem_domains.1,
    hc.integral_eq_sum_prod_components hγ hS hg hK hKc hm hO hl hΓ]
  exact (sum_filter_of_ne fun Z _ _ C hC ↦
    Cubes.mem_domains.2 (Cubes.isConn_of_mem_components hC)).symm

/-- **`eq:fluctuation-polymers`** (Core, `lem:fluctuation-identity`(iv) for `𝔊 = ∅`): without
marks, `𝖨` is the polymer sum `Ξ` (`Cubes.polymerSum`, the sum over the pairwise compatible sets
of polymers) of the activities on the set of the polymers of `π_{n+1}` which meet `Λ`
(`Cubes.polymersMeeting`), for a union `Λ` of cubes of `π_{n+1}` which the cover of every domain
and of the ends of every bond meets (`def:fluctuation-data`), under the hypotheses of
`integral_eq_sum_prod_components`.  A union with a
component which misses `Λ` has the activity `0`
(`FluctuationData.activity_paramTerm_eq_zero_of_disjoint`).  The Core's sum over sequences with
the weights `1/m!` is `integral_eq_sum_sequences`. -/
theorem integral_eq_polymerSum (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef)
    {Λ : Finset G.Idx} (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) :
    D.integral m Γ l = Cubes.polymerSum (Cubes.polymersMeeting Λ)
      fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1 := by
  rw [← Cubes.sum_prod_components_eq_polymerSum _ fun Z ↦ Cubes.isConn_of_mem_polymersMeeting,
    hc.integral_eq_sum_prod_components hγ hS hg hK hKc hm hO hl hΓ]
  refine (sum_filter_of_ne fun Z _ hZ C hC ↦ Cubes.mem_polymersMeeting.2
    ⟨Cubes.isConn_of_mem_components hC, fun hCΛ ↦ hZ ?_⟩).symm
  rw [← hc.activity_eq_prod_components hγ hS hg hK hKc hm hO.isBackgroundActivityOperators
    hO.isClassLocal hl
    (nonempty_of_ne_empty fun h ↦ by simp [h, Cubes.components_empty] at hC)]
  refine D.activity_paramTerm_eq_zero_of_disjoint K m c O l 0 hg hKc hY hB isEmptyElim ?_ hCΛ
  rwa [Cubes.parts_linkedClasses_of_isEmpty]

/-- **`eq:fluctuation-polymers`, the Core's form**: without marks,
`𝖨 = Σ_{k ≤ |P|} (1/k!) Σ_{(Z_1, …, Z_k) ∈ P^k} Π_{i<j} ζ(Z_i, Z_j) Π_i 𝖧(Z_i)` over the set `P`
of the polymers which meet `Λ` (the term `k = 0` is the Core's `1`; the terms with `k > |P|`
vanish), under the hypotheses of `integral_eq_polymerSum`. -/
theorem integral_eq_sum_sequences (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l) (hl : l ∈ 𝓛)
    (hΓ : Γ.PosDef)
    {Λ : Finset G.Idx} (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) :
    D.integral m Γ l = ∑ k ∈ range (Fintype.card (Cubes.polymersMeeting Λ) + 1),
      ((k.factorial : ℂ))⁻¹ * TreeGraph.En (inc := PolymerGrid.incP (Cubes.polymersMeeting Λ))
        (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) k := by
  rw [hc.integral_eq_polymerSum hγ hS hg hK hKc hm hO hl hΓ hY hB,
    Cubes.polymerSum_eq_sum_sequences _ Cubes.empty_notMem_polymersMeeting]

end PolymerSum

end IsActivityTermConstants

end CoreLean.WilsonLoop
