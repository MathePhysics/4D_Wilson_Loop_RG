module

public import CoreLean.WilsonLoop.Core.TorusOldActionBound
public import CoreLean.WilsonLoop.Lattice.ActionAnalytic

/-!
# The old action of a torus is analytic along chains of data

The exponent of the fluctuation integral of the step `n → n + 1` on a torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:localised-action`) contains the old terms
`E(U_n(A)) - E(U_{n+1})`; the analyticity of the step functional in the data
(`thm:small-field-step`(i): the old families are families of regular terms, analytic in the pairs,
`def:regular-terms`; `thm:fluctuation-integral`(ii)) needs them analytic in the data and the
fluctuation.  The old action of the Lean (`torusOldAction`) is the sum of the step functionals of
the earlier levels at the averages of the configuration,
`E_j(U) = Σ_{i < j} (F_{i+1}(M^{i+1} U) - β_{i+1} A(U))`, each `F_{i+1}` the logarithm of a
Gaussian normalisation and of a fluctuation integral whose exponent reads `E_i` again.  So its
analyticity is an induction on the levels, as its measurability (`IsOldActionMeasurableChain`,
`Core/TorusOldActionMeasurable.lean`), along sets of configurations `𝒰_j` and of data `𝒲_j` which
the averages, the backgrounds and the moved minimisers map into each other
(`IsOldActionAnalyticChain`), and at whose points the objects of the steps are analytic.

Analyticity on the gauge fields is read along analytic families (`GField.AnalyticFamilyAt`): a
function `F` of the fields is analytic at the points of a set when `p ↦ F(U(p))` is real analytic
at `p₀` for every family `U` analytic at `p₀` with `U(p₀)` in the set.

## Main definitions

* `IsOldActionAnalyticChain`: sets `𝒰_j` of configurations and `𝒲_j` of data of the levels
  `j ≤ n` such that the averages map `𝒰_{j+1}` into `𝒲_{j+1}` analytically, the backgrounds and
  the moved minimisers of the data of `𝒲_{j+1}` lie in `𝒰_j` and are analytic in the data and the
  fluctuation, and the remainder, the form `Γ` and the Gaussian normalisation of the step are
  analytic in the data, `Γ` positive definite and the average real.

## Main statements

* `IsOldActionAnalyticChain.analyticAt_torusLevelFunctional`: the step functional of the level
  `j + 1` is analytic along the analytic families through the data of `𝒲_{j+1}`, when the old
  action `E_j` is analytic along those through the configurations of `𝒰_j`.
* `IsOldActionAnalyticChain.analyticAt_torusOldAction`: **the old action of every level `j ≤ n` is
  analytic along the analytic families through the configurations of `𝒰_j`** (Core
  `thm:small-field-step`(i) at the earlier steps, `def:regular-terms`).

## Implementation notes

* **Configurations and data.**  The measurable chain asks the averages of the configurations of
  the levels `1, …, j` to lie in the sets of data (`torusAveragesIn`).  The analyticity of the
  averages along a family also needs the configuration at `p₀` to have small loops at the levels
  below (upstream's `analyticAt_Mpow_inBall_apply`), which its averages do not record; so the
  chain carries sets `𝒰_j` of configurations as well, decreasing in `j`, at which the averages are
  analytic (`analyticFamilyAt_fieldAverage`).  For the tori of the chain they are the regular
  configurations of the levels `≥ j`.
* **The integral.**  The fluctuation integral is analytic in the data by
  `analyticAt_fluctIntegral`: its cut-off is supported in the compact set
  `g ‖A(b)‖ ≤ t` (`isCompact_fluctDomain`), its exponent is jointly analytic at the points of that
  set, and `Γ` is analytic in the data and positive definite.  It is positive, its integrand being
  integrable (`integrable_fluctIntegrand_of_continuousOn`).
* **Universes.**  The families are taken over real normed spaces of one universe `u`; the
  induction reads the moved minimisers over `E × TorusFluct`, of the universe of `E`.

## References

* Core `thm:small-field-step`(i), (iii), `thm:fluctuation-integral`(ii), `def:regular-terms`,
  `def:old-terms`, `eq:localised-action`, `eq:step-torus-identity`, `thm:background-field`(iii),
  `thm:fluctuation-coordinates`, `lem:average-domain`(ii).
-/

@[expose] public section

universe u

open MeasureTheory ProbabilityTheory Set Function

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ}

/-! ### Chains of data for the analyticity of the old action -/

variable (hr hG S e he R a₀v a₁v) in
/-- **A chain of configurations and data for the analyticity of the old action** up to the level
`n` of a torus (Core, `thm:small-field-step`(i), `def:regular-terms`, `thm:background-field`(iii),
`thm:fluctuation-coordinates`): sets `𝒰_j` of configurations of the fine lattice, decreasing in
`j`, and `𝒲_j` of data of the levels, such that for every step `j → j + 1` with `j + 1 ≤ n`:

* the average `M^{j+1}` maps `𝒰_{j+1}` into `𝒲_{j+1}` and is analytic along the analytic families
  through the configurations of `𝒰_{j+1}` (`lem:average-domain`(ii));
* the background `U_{j+1}(W)` of a datum `W ∈ 𝒲_{j+1}` and the moved minimisers `U_j(A)` of the
  fluctuations with `g_j ‖A(b)‖ ≤ t_j` lie in `𝒰_j`;
* along every analytic family of data through a point of `𝒲_{j+1}`, the background is an analytic
  family (`thm:background-field`(iii)), and the moved minimiser (`thm:background-field`(iii),
  `thm:fluctuation-coordinates`) and the remainder of the fluctuation (`eq:fluctuation-weight`,
  `def:fluctuation-remainder`) are jointly analytic in the parameter and the fluctuation at the
  fluctuations with `g_j ‖A(b)‖ ≤ t_j`;
* along such families the form `Γ` of the step (`thm:unit-lattice`(iii)) and the Gaussian
  normalisation `Z^{(j)}(U_{j+1})` are analytic, and at the data of `𝒲_{j+1}` the average of the
  step is real and `Γ` positive definite.

These are the properties which the induction on the levels reads
(`IsOldActionAnalyticChain.analyticAt_torusOldAction`).  The families are taken over the real
normed spaces of the universe `u`. -/
structure IsOldActionAnalyticChain (n : ℕ) (hnk : n ≤ S.k) (g t : ℕ → ℝ)
    (𝒰 : ℕ → Set (GField G S.size)) (𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))) : Prop where
  /-- The sets of configurations decrease with the level. -/
  succ_subset {j : ℕ} (hj : j + 1 ≤ n) : 𝒰 (j + 1) ⊆ 𝒰 j
  /-- The averages of the configurations of `𝒰_{j+1}` are data of `𝒲_{j+1}`. -/
  fieldAverage_mem {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    fieldAverage S hr (j + 1) (hj.trans hnk) U ∈ 𝒲 (j + 1)
  /-- The averages are analytic along the analytic families through `𝒰_{j+1}`. -/
  analyticFamilyAt_fieldAverage {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → GField G S.size} {p₀ : E} (hU : GField.AnalyticFamilyAt U p₀)
    (hU₀ : U p₀ ∈ 𝒰 (j + 1)) :
    GField.AnalyticFamilyAt (fun p ↦ fieldAverage S hr (j + 1) (hj.trans hnk) (U p)) p₀
  /-- The background of a datum of `𝒲_{j+1}` lies in `𝒰_j`. -/
  torusBackground_mem {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) : torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W ∈ 𝒰 j
  /-- The moved minimisers of a datum of `𝒲_{j+1}` lie in `𝒰_j`. -/
  movedMinimiser_mem {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) {A : TorusFluct hG S e he R j (hj.trans hnk)}
    (hA : A ∈ fluctDomain hG (g j) (t j)) :
    torusBackground hr hG S e he R a₀v a₁v j ((Nat.le_succ j).trans (hj.trans hnk))
      (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) W A) ∈ 𝒰 j
  /-- The background is analytic along the analytic families of data through `𝒲_{j+1}`. -/
  analyticFamilyAt_torusBackground {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1)) :
    GField.AnalyticFamilyAt
      (fun p ↦ torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) (W p)) p₀
  /-- The moved minimiser is jointly analytic in the data and the fluctuation. -/
  analyticFamilyAt_movedMinimiser {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    {A : TorusFluct hG S e he R j (hj.trans hnk)} (hA : A ∈ fluctDomain hG (g j) (t j)) :
    GField.AnalyticFamilyAt (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusBackground hr hG S e he R a₀v a₁v j ((Nat.le_succ j).trans (hj.trans hnk))
        (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (W q.1) q.2)) (p₀, A)
  /-- The remainder of the fluctuation is jointly analytic in the data and the fluctuation. -/
  analyticAt_torusRemainder {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    {A : TorusFluct hG S e he R j (hj.trans hnk)} (hA : A ∈ fluctDomain hG (g j) (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusRemainder hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (W q.1) q.2) (p₀, A)
  /-- The form `Γ` of the step is analytic in the data. -/
  analyticAt_torusGaussForm {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    (x : TorusFluct hG S e he R j (hj.trans hnk)) :
    AnalyticAt ℝ (fun p ↦ torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk) (W p) x) p₀
  /-- The Gaussian normalisation of the step is analytic in the data. -/
  analyticAt_gaussianNormalisation {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1)) :
    AnalyticAt ℝ (fun p ↦ gaussianNormalisation hG S e he R r j (hj.trans hnk)
      (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) (W p)).toConfig) p₀
  /-- The average of the step at the background is real and invertible. -/
  isRealUnitAverage {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) :
    IsRealUnitAverage G r S.L (torusUnitData hG S e he R r j (hj.trans hnk)
        (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W).toConfig).config
      (torusStepSets S e he R j (hj.trans hnk)).coarse
  /-- The form `Γ` of the step is positive definite at the data of `𝒲_{j+1}`. -/
  posDef_torusGaussForm {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) : (torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk) W).PosDef

namespace IsOldActionAnalyticChain

variable {n : ℕ} {hnk : n ≤ S.k} {g β t : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
  {𝒰 : ℕ → Set (GField G S.size)} {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}
  (h𝒲 : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk g t 𝒰 𝒲)
include h𝒲

/-- **The Gaussian normalisation of the step is positive at the data of the chain** (Core,
`eq:gaussian-normalisation`): the average is real and `Γ` positive definite
(`gaussianNormalisation_pos_of_posDef`). -/
theorem gaussianNormalisation_pos {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) :
    0 < gaussianNormalisation hG S e he R r j (hj.trans hnk)
      (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W).toConfig :=
  gaussianNormalisation_pos_of_posDef (h𝒲.isRealUnitAverage hj hW) (h𝒲.posDef_torusGaussForm hj hW)

/-- **The exponent of the fluctuation integral is jointly analytic along the analytic families of
data of the chain** (Core, `eq:localised-action`), when the old action `E_j` is analytic along the
analytic families through the configurations of `𝒰_j`: the exponent
`𝐏^{(j)}(g; A) + E_j(U_j(A)) - E_j(U_{j+1})` is the remainder
(`analyticAt_torusRemainder`) and the old action at the moved minimiser and at the background,
analytic families with values in `𝒰_j`. -/
theorem analyticAt_torusExponent {j : ℕ} (hj : j + 1 ≤ n)
    (hE : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size}
      {p₀ : E}, GField.AnalyticFamilyAt U p₀ → U p₀ ∈ 𝒰 j →
        AnalyticAt ℝ (fun p ↦ torusOldAction hr hG S e he R a₀v a₁v g β χ j (U p)) p₀)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))}
    {p₀ : E} (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    {A : TorusFluct hG S e he R j (hj.trans hnk)} (hA : A ∈ fluctDomain hG (g j) (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (W q.1) q.2) (p₀, A) := by
  have hmov := hE (h𝒲.analyticFamilyAt_movedMinimiser hj hW hW₀ hA)
    (h𝒲.movedMinimiser_mem hj hW₀ hA)
  have hbg := hE ((h𝒲.analyticFamilyAt_torusBackground hj hW hW₀).comp_fst A)
    (h𝒲.torusBackground_mem hj hW₀)
  simp only [torusExponent_eq]
  exact ((h𝒲.analyticAt_torusRemainder hj hW hW₀ hA).add hmov).sub hbg

/-- **The step functional of the level `j + 1` is analytic along the analytic families of data
through `𝒲_{j+1}`** (Core, `thm:small-field-step`(i), `thm:fluctuation-integral`(ii)), when the
old action `E_j` is analytic along the analytic families through `𝒰_j`, for a coupling `g_j > 0`
and a cut-off `χ_j` of the threshold `t_j`: the step functional is
`log Z^{(j)}(U_{j+1}) + log ∫ χ_j(A) e^{X(W, A)} dμ_{Γ_W}(A)`; the normalisation is analytic and
positive (`analyticAt_gaussianNormalisation`, `gaussianNormalisation_pos`), and the integral is
analytic (`analyticAt_fluctIntegral`: the cut-off is supported in the compact set
`g_j ‖A(b)‖ ≤ t_j`, the exponent is jointly analytic there, `analyticAt_torusExponent`) and
positive (`torusFluctIntegral_pos`, `integrable_fluctIntegrand_of_continuousOn`). -/
theorem analyticAt_torusLevelFunctional {j : ℕ} (hj : j + 1 ≤ n)
    (hE : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size}
      {p₀ : E}, GField.AnalyticFamilyAt U p₀ → U p₀ ∈ 𝒰 j →
        AnalyticAt ℝ (fun p ↦ torusOldAction hr hG S e he R a₀v a₁v g β χ j (U p)) p₀)
    (hg : 0 < g j) (hχ : IsStepCutoff (χ j) (t j))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → GField G (S.cellNum (j + 1))}
    {p₀ : E} (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1)) :
    AnalyticAt ℝ (fun p ↦ torusLevelFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) g β χ
      (W p)) p₀ := by
  set hjk := hj.trans hnk
  have hX (A : TorusFluct hG S e he R j hjk) (hA : A ∈ fluctDomain hG (g j) (t j)) :=
    h𝒲.analyticAt_torusExponent hj hE hW hW₀ hA
  -- the fluctuation integral is analytic in the parameter
  have hI : AnalyticAt ℝ (fun p ↦ torusFluctIntegral hr hG S e he R a₀v a₁v j hjk (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (W p)) p₀ :=
    analyticAt_fluctIntegral hχ hg (h𝒲.analyticAt_torusGaussForm hj hW hW₀)
      (h𝒲.posDef_torusGaussForm hj hW₀) hX
  -- and positive at `p₀`, its exponent being continuous on the set `g_j ‖A(b)‖ ≤ t_j`
  have hcont : ContinuousOn (torusExponent hr hG S e he R a₀v a₁v j hjk (g j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (W p₀)) (fluctDomain hG (g j) (t j)) :=
    fun A hA ↦
      ((hX A hA).continuousAt.comp' (Continuous.prodMk_right p₀).continuousAt).continuousWithinAt
  have hIpos : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v j hjk (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (W p₀) :=
    torusFluctIntegral_pos (h𝒲.posDef_torusGaussForm hj hW₀) hχ hg.le
      (integrable_fluctIntegrand_of_continuousOn hχ hg hcont)
  have hZ := (analyticAt_log (h𝒲.gaussianNormalisation_pos hj hW₀)).comp_of_eq
    (h𝒲.analyticAt_gaussianNormalisation hj hW hW₀) rfl
  exact (hZ.add ((analyticAt_log hIpos).comp_of_eq hI rfl)).congr (.of_forall fun _ ↦ rfl)

/-- **The old action of every level is analytic along the analytic families through the
configurations of the chain** (Core, `thm:small-field-step`(i) at the earlier steps,
`def:regular-terms`), for couplings `g_j > 0` and cut-offs `χ_j` of the thresholds `t_j`: by
induction on the levels, `E_{j+1}(U) = E_j(U) + F_{j+1}(M^{j+1} U) - β_{j+1} A(U)`
(`torusOldAction_succ`), with the average analytic along the family
(`analyticFamilyAt_fieldAverage`), `F_{j+1}` analytic along the analytic families through
`𝒲_{j+1}` (`analyticAt_torusLevelFunctional`), and the Wilson action analytic
(`Config.AnalyticFamilyAt.analyticAt_re_action`). -/
theorem analyticAt_torusOldAction (hg : ∀ j < n, 0 < g j)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) :
    ∀ j ≤ n, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size}
      {p₀ : E}, GField.AnalyticFamilyAt U p₀ → U p₀ ∈ 𝒰 j →
        AnalyticAt ℝ (fun p ↦ torusOldAction hr hG S e he R a₀v a₁v g β χ j (U p)) p₀ := by
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ _ ↦ analyticAt_const
  | succ j ih =>
    intro hj E _ _ U p₀ hU hU₀
    have hjk : j + 1 ≤ S.k := hj.trans hnk
    have hF := h𝒲.analyticAt_torusLevelFunctional hj (ih (by omega)) (hg j (by omega))
      (hχ j (by omega)) (h𝒲.analyticFamilyAt_fieldAverage hj hU hU₀) (h𝒲.fieldAverage_mem hj hU₀)
    have hE := ih (by omega) hU (h𝒲.succ_subset hj hU₀)
    have hA := (analyticAt_const (v := β (j + 1))).mul
      (Config.AnalyticFamilyAt.analyticAt_re_action hU)
    refine ((hE.add hF).sub hA).congr (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [torusOldAction_succ hr hG S e he R a₀v a₁v g β χ hjk]

end IsOldActionAnalyticChain

end Torus

end CoreLean.WilsonLoop
