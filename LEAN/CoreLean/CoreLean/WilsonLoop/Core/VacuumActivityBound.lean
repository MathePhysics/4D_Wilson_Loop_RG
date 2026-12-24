module

public import CoreLean.StepKP
public import CoreLean.WilsonLoop.Core.ActivitySumFactors
public import CoreLean.WilsonLoop.Core.MarkedExpansion

@[expose] public section

/-!
# The activities of `lem:activity-sum` satisfy the vacuum bound — the mechanism of `cor:step-kp`

The Core's `cor:step-kp` (`Continuum Limit Drafts/BALABAN_CORE.tex`) states that, under the
stronger smallness `C₁₁ ε^f ≤ e^{-5κ}`, the activities of `thm:fluctuation-integral` satisfy the
vacuum bound `eq:vacuum-activity-bound`, `|𝖧(Z)| ≤ e^{-5κ} e^{-κ d_{n+1}(Z)}`, and
`κ ≥ κ_vac`, so that `lem:fluctuation-kp` and `lem:marked-expansion` apply.  Its proof: the
bound (iii) of the theorem, `|𝖧(Z)| ≤ C₁₁ ε^f e^{-(1 + δ_L) κ d}`, gives the vacuum bound, and
`κ ≥ 10 κ₂ ≥ κ_vac`.

This file formalises that mechanism for the activities which `lem:activity-sum`(i) bounds, at the
background quadruple: for data without marked factors, `|𝖧(Z)| ≤ 2¹¹ ε_H e^{-11/10 κ d_{n+1}(Z)}`
(`eq:activity-sum`), so that `2¹¹ ε_H ≤ e^{-5κ}` gives `eq:vacuum-activity-bound`.  For the data
with marked factors of `lem:marked-expansion`, this applies to the data without them, so that
`𝖨_∅ ≠ 0` and `eq:marked-expansion` hold under the hypotheses of `lem:activity-sum`(i) and
`2¹¹ ε_H ≤ e^{-5κ}`, with no separate vacuum-bound hypothesis.

## Main statements

* `PolymerGrid.kappaVac_le_of_ten_kappa2_le`, `IsActivitySumSetting.kappaVac_le`: `κ ≥ 10 κ₂`
  gives `κ ≥ κ_vac` (upstream's `CoreLean.StepKP.kappa_vac_le`).
* `IsActivitySumSetting.comapMarks`: the setting of `lem:activity-sum` does not read the marks.
* `IsActivityTermConstants.isActivityBounded_activity_paramTerm_of_rate`: `lem:activity-sum`(i),
  at any rate data, as a bound `CubeGrid.IsActivityBounded` of the family of the activities of
  connected polymers.
* `IsActivityTermConstants.isVacuumBounded_vacuumActivity_of_rate`, and its cases
  `isVacuumBounded_vacuumActivity` (the rate `11/10 κ`, (i)) and
  `isVacuumBounded_vacuumActivity_sharp` (the rate `5/4 κ`, (iv)): **the activities
  `𝖧_∅` satisfy `eq:vacuum-activity-bound`** when `2¹¹ ε_H ≤ e^{-5κ}`.
* `IsFluctuationIdentitySetting.vacuumIntegral_ne_zero_of_activitySum`,
  `IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_of_activitySum`:
  **`lem:marked-expansion` applies**: `𝖨_∅ ≠ 0` and `eq:marked-expansion`.

## Implementation notes

* **The mechanism in the place of the corollary.**  The literal `cor:step-kp` is about the
  activities of `thm:fluctuation-integral`.  The statements here are about the activities of
  `lem:activity-sum`(i) at the background quadruple, which (iii) of the theorem bounds in turn.
  Since `ε_H ≤ C_H ε^f` (`eq:step-activity-constant`) and `C₁₁ ≥ 2¹¹ C_H` (the definition of
  `C₁₁` in the proof of `thm:fluctuation-integral`), `2¹¹ ε_H ≤ C₁₁ ε^f`, so that the condition
  `2¹¹ ε_H ≤ e^{-5κ}` is implied by the Core's `C₁₁ ε^f ≤ e^{-5κ}`: the corollary in the Core's
  form, with `C₁₁ ε^f ≤ e^{-5κ}`, and at the operators of the case (b), is in
  `Core/FluctuationIntegralTheorem.lean`
  (`IsFluctuationIntegralSetting.isVacuumBounded_vacuumActivity`,
  `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_exp`).
* **`2⁹ ε_H ≤ 1`**, the hypothesis `eq:activity-sum-conditions` of `lem:activity-sum`(i), follows
  from `2¹¹ ε_H ≤ e^{-5κ} ≤ 1`, and is not asked separately.
* **`X_sup = 1`.**  The data without marked factors have the empty product `1` of marked factors
  (`IsActivitySetting.restrictMarks_empty`), so that the Core's `‖𝒳‖_sup = 1`.

## References

* Core, `cor:step-kp` and its proof, `eq:vacuum-activity-bound`, `lem:fluctuation-kp`,
  `lem:marked-expansion`, `lem:activity-sum`(i), (iv), `eq:activity-sum`,
  `eq:activity-sum-conditions`, `eq:step-activity-constant`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-! ### `κ ≥ 10 κ₂` gives `κ ≥ κ_vac` -/

/-- `κ_vac ≤ 10 κ₂` (Core, the proof of `cor:step-kp`: `10κ₂ = 2⁹ · 20(3 log 2 + 1) ≥
2⁹(1 + 16 log 2) = κ_vac`), upstream's `CoreLean.StepKP.kappa_vac_le`. -/
theorem PolymerGrid.kappaVac_le_ten_kappa2 : kappaVac ≤ 10 * kappa2 :=
  _root_.CoreLean.StepKP.kappa_vac_le

/-- **`κ ≥ 10 κ₂` gives `κ ≥ κ_vac`** (Core, the proof of `cor:step-kp`). -/
theorem PolymerGrid.kappaVac_le_of_ten_kappa2_le {κ : ℝ} (hκ : 10 * kappa2 ≤ κ) : kappaVac ≤ κ :=
  PolymerGrid.kappaVac_le_ten_kappa2.trans hκ

namespace IsActivitySumSetting

variable {T ι 𝔊 𝔊' : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ}

/-- **In the setting of `lem:activity-sum`, `κ ≥ κ_vac`** (Core, `cor:step-kp`), from
`κ ≥ 10 κ₂`. -/
theorem kappaVac_le (hA : IsActivitySumSetting g G K κ κ₁) : kappaVac ≤ κ :=
  PolymerGrid.kappaVac_le_of_ten_kappa2_le hA.ten_kappa2_le

/-- **The setting of `lem:activity-sum` does not read the marks**: it holds for the geometry with
the marks `f G'`. -/
theorem comapMarks (hA : IsActivitySumSetting g G K κ κ₁) (f : 𝔊' → 𝔊) :
    IsActivitySumSetting g G (K.comapMarks f) κ κ₁ where
  isGridGeometry := hA.isGridGeometry.comapMarks f
  side_dvd := hA.side_dvd
  le_ratio := hA.le_ratio
  ten_kappa2_le := hA.ten_kappa2_le
  κ₁_eq := hA.κ₁_eq

end IsActivitySumSetting

/-! ### The activities of `lem:activity-sum`(i) satisfy the vacuum bound -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {ρ β ρD : ℝ}

/-- **`lem:activity-sum`(i) as a bound of a family of activities** (Core, at any rate data; (iv)
for (i)): in the setting of `norm_activity_paramTerm_le_of_rate`, with complex values, the
activities `𝖧(Z)` of the data without marked factors on any set `𝒫` of connected unions of cubes
of `π_{n+1}` satisfy `|𝖧(Z)| ≤ 2¹¹ X_sup ε_H e^{-ρ d_{n+1}(Z)}`, the form
`CubeGrid.IsActivityBounded` of the hypotheses of `thm:polymer-logarithm` and
`eq:vacuum-activity-bound`. -/
theorem isActivityBounded_activity_paramTerm_of_rate [IsEmpty 𝔊]
    {m : ContinuousMultilinearMap ℂ E ℂ} (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁) (hr : IsActivitySumRate κ ρ β ρD)
    (hε : 2 ^ 9 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hl : l ∈ 𝓛) {Ps : Finset (Finset G.Idx)} (hPs : ∀ Z ∈ Ps, Cubes.IsConn Z) :
    G.IsActivityBounded (2 ^ 11 * Xsup * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ
      E₀ εV cA (cutoffWeight cA M t)) ρ
      fun Z : Ps ↦ activity g G (D.paramTerm K m c O l 0) Z := fun Z ↦ by
  rw [neg_mul]
  exact hc.norm_activity_paramTerm_le_of_rate hS hO hA hr hε (hPs _ Z.2) hl

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {m : ContinuousMultilinearMap ℂ E E'}

/-- **The activities `𝖧_∅` of `lem:activity-sum`(i) satisfy the vacuum bound** (Core, the proof
of `cor:step-kp`, at any rate data): in the setting of `lem:activity-term` and of
`lem:activity-sum`, at the background quadruple, if the rate `ρ` of the data is at least `κ` and
`2¹¹ ε_H ≤ e^{-5κ}`, then the activities `𝖧_∅(Z)` of the data without marked factors on any set
`𝒫` of connected unions of cubes of `π_{n+1}` satisfy `eq:vacuum-activity-bound`,
`|𝖧_∅(Z)| ≤ e^{-5κ} e^{-κ d_{n+1}(Z)}`.  The hypothesis `2⁹ ε_H ≤ 1` of `lem:activity-sum`(i)
follows from `2¹¹ ε_H ≤ e^{-5κ} ≤ 1`.  The Core's `C₁₁ ε^f ≤ e^{-5κ}` implies `2¹¹ ε_H ≤ e^{-5κ}`,
by `ε_H ≤ C_H ε^f` (`eq:step-activity-constant`) and `C₁₁ ≥ 2¹¹ C_H` (the definition of `C₁₁` in
the proof of `thm:fluctuation-integral`). -/
theorem isVacuumBounded_vacuumActivity_of_rate
    (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁) (hr : IsActivitySumRate κ ρ β ρD) (hρ : κ ≤ ρ)
    (hε : 2 ^ 11 * activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ))
    (hl : l ∈ 𝓛) {Ps : Finset (Finset G.Idx)} (hPs : ∀ Z ∈ Ps, Cubes.IsConn Z) :
    G.IsVacuumBounded κ fun Z : Ps ↦ D.vacuumActivity g G K c O l 0 Z := by
  set εH := activitySumConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (cutoffWeight cA M t)
  have hexp : Real.exp (-5 * κ) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [hr.kappa_nonneg])
  have hε₉ : 2 ^ 9 * εH ≤ 1 := by rcases le_total εH 0 with h | h <;> linarith
  have h := hc.isActivityBounded_activity_paramTerm_of_rate hS.restrictMarks_empty hO
    (hA.comapMarks _) hr hε₉ hl hPs
  rw [mul_one] at h
  exact CubeGrid.isVacuumBounded_of_norm_le h hε hρ

/-- **The activities `𝖧_∅` satisfy the vacuum bound** (Core, `cor:step-kp` for the activities of
`lem:activity-sum`(i)): in the setting of `lem:activity-term` and of `lem:activity-sum`, at the
background quadruple, if `2¹¹ ε_H ≤ e^{-5κ}` for `ε_H = ε_H(e^{-½γ₂r²})`
(`eq:activity-sum-constant`), then the activities `𝖧_∅(Z)` of the data without marked factors on
any set of connected unions of cubes of `π_{n+1}` satisfy `eq:vacuum-activity-bound` with the
rate `κ`: `eq:activity-sum` has the rate `11/10 κ ≥ κ`.  The Core's `C₁₁ ε^f ≤ e^{-5κ}` implies
the hypothesis, by `ε_H ≤ C_H ε^f` (`eq:step-activity-constant`) and `C₁₁ ≥ 2¹¹ C_H` (the
definition of `C₁₁` in the proof of `thm:fluctuation-integral`). -/
theorem isVacuumBounded_vacuumActivity
    (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 11 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ))
    (hl : l ∈ 𝓛) {Ps : Finset (Finset G.Idx)} (hPs : ∀ Z ∈ Ps, Cubes.IsConn Z) :
    G.IsVacuumBounded κ fun Z : Ps ↦ D.vacuumActivity g G K c O l 0 Z :=
  have hr := IsActivitySumRate.of_ten_kappa2_le hA.ten_kappa2_le
  hc.isVacuumBounded_vacuumActivity_of_rate hS hO hA hr
    (by linarith [hr.kappa_nonneg]) hε hl hPs

/-- **The activities `𝖧_∅` satisfy the vacuum bound, at the higher rate** (Core, `cor:step-kp`
for the activities of `lem:activity-sum`(iv) for (i)): `isVacuumBounded_vacuumActivity`
with `ε^♯_H` (the bond exponent `393`) in the place of `ε_H`; the rate `5/4 κ ≥ κ`.  For
`κ, w ≥ 0` its hypothesis implies the one with `β = 377` (`activitySumConstant` increases in `β`),
so that it is dominated by `isVacuumBounded_vacuumActivity` for the vacuum bound; it is
kept as the literal reading of (iv). -/
theorem isVacuumBounded_vacuumActivity_sharp
    (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 11 * activitySumConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ))
    (hl : l ∈ 𝓛) {Ps : Finset (Finset G.Idx)} (hPs : ∀ Z ∈ Ps, Cubes.IsConn Z) :
    G.IsVacuumBounded κ fun Z : Ps ↦ D.vacuumActivity g G K c O l 0 Z :=
  have hr := IsActivitySumRate.sharp_of_ten_kappa2_le hA.ten_kappa2_le
  hc.isVacuumBounded_vacuumActivity_of_rate hS hO hA hr
    (by linarith [hr.kappa_nonneg]) hε hl hPs

end IsActivityTermConstants

/-! ### `lem:marked-expansion` applies -/

namespace IsFluctuationIdentitySetting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {m : ContinuousMultilinearMap ℂ E E'}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

/-- **`𝖨_∅ ≠ 0` in the setting of `lem:activity-sum`(i)** (Core, `cor:step-kp`:
"`lem:marked-expansion` applies"): in the setting of `lem:fluctuation-identity` and of
`lem:activity-sum`, if `2¹¹ ε_H ≤ e^{-5κ}`, the fluctuation integral `𝖨_∅` of the data without
marked factors does not vanish (`vacuumIntegral_ne_zero`): the activities `𝖧_∅` satisfy
`eq:vacuum-activity-bound` (`IsActivityTermConstants.isVacuumBounded_vacuumActivity`) and
`κ ≥ κ_vac`. -/
theorem vacuumIntegral_ne_zero_of_activitySum
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 11 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ)) :
    D.vacuumIntegral Γ l ≠ 0 :=
  h.vacuumIntegral_ne_zero hA.kappaVac_le
    (h.isActivityTermConstants.isVacuumBounded_vacuumActivity h.toIsActivitySetting
      h.isBackgroundActivityOperators hA hε h.param_mem
      fun _ ↦ Cubes.isConn_of_mem_polymersMeeting)

open scoped Classical in
/-- **`eq:marked-expansion` in the setting of `lem:activity-sum`(i)** (Core, `cor:step-kp`:
"`lem:marked-expansion` applies to the data with marked factors added"): in the setting of
`lem:fluctuation-identity` and of `lem:activity-sum`, for data with marked factors, if
`2¹¹ ε_H ≤ e^{-5κ}`, then `𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧(⋃ 𝔐)`
(`inv_vacuumIntegral_smul_integral_eq_sum`), with `Ψ(M)` and `Q(𝔐)` formed from the clusters of
the polymers which meet `Λ` with the activities `𝖧_∅` of the data without marked factors. -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_of_activitySum [CompleteSpace E'] [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 2 ^ 11 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ)) :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        (Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 *
            ∏ M ∈ 𝔐, Complex.exp (-Psi (Cubes.polymersMeeting Λ)
              (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M)) •
          activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) :=
  h.inv_vacuumIntegral_smul_integral_eq_sum hA.kappaVac_le
    (h.isActivityTermConstants.isVacuumBounded_vacuumActivity h.toIsActivitySetting
      h.isBackgroundActivityOperators hA hε h.param_mem
      fun _ ↦ Cubes.isConn_of_mem_polymersMeeting)

end IsFluctuationIdentitySetting

end CoreLean.WilsonLoop
