module

public import CoreLean.WilsonLoop.Core.MeanActivityTerm

/-!
# The fluctuation integral with a mean — `prop:mean-integral`(i), (ii), (v)

The expectations of a step are fluctuation integrals around a complex mean `ã` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:data-mean`).  `prop:mean-integral` bounds their
activities `𝖧^ã(Z)` as `lem:activity-sum` bounds those of the data, with the number
`ε^m_H = e^{2⁹θ} ε'_H(e^{32θ} e^{-2/9 γ₂ t²})`, `θ = C_m η_m² M⁴`, of `eq:mean-integral-constant`
(i), and, at the background and a real mean, writes the logarithm of the quotient
`eq:data-mean-integral` as the sum of the terms `𝖤^ã(X)` of `thm:polymer-logarithm` (ii); (v) does
the same at the higher rate `5/4 κ`.

## Main definitions

* `meanActivityConstant`: the number `ε^m_H` of `eq:mean-integral-constant`, with the bond exponent
  `β = 377` (`ε_H`) or `β = 393` (`ε^♯_H`, (v)).

## Main statements

* `IsMeanTermConstants.norm_activity_paramTerm_le`: **`prop:mean-integral`(i)**,
  `eq:mean-integral-activity`, at the background: `|𝖧^ã(Z)| ≤ 2¹¹ ε^m_H e^{-11/10 κ d_{n+1}(Z)}`;
  the holomorphy in `λ` is `IsMeanTermConstants.differentiableOn_activity_paramTerm`.
* `IsMeanTermConstants.norm_activity_activityRestrict_paramTerm_le`,
  `IsMeanTermConstants.differentiableOn_activity_activityRestrict_paramTerm`: **(i) at a
  quadruple of the case (b)** for the polymer `Z` (`IsActivityOperatorsOn`).
* `IsMeanTermConstants.mean_integral_logarithm`: **`prop:mean-integral`(ii)**,
  `eq:mean-integral-logarithm`: at the background and a real mean, the quotient
  `eq:data-mean-integral` is the polymer sum `Ξ(𝖧^ã)` of the activities with the mean
  (`lem:data-mean`(ii)) and does not vanish, its logarithm along `t ↦ Ξ(t𝖧^ã)` is `Σ_X 𝖤^ã(X)`,
  and `|𝖤^ã(X)| ≤ 2¹¹ C₇ ε^m_H e^{-κ d_{n+1}(X)}`.
* `IsMeanTermConstants.activity_activityRestrict_paramTerm_eq_activity`: at the background the
  activity with a mean formed from the terms restricted to `Z` (the case (b)) is the activity.
* `IsMeanTermConstants.norm_activity_paramTerm_le_sharp`,
  `IsMeanTermConstants.norm_activity_activityRestrict_paramTerm_le_sharp`,
  `IsMeanTermConstants.mean_integral_logarithm_sharp`: **(v)**, the same with `ε^{m♯}_H` and the
  rates `5/4 κ` and `5/4 κ - κ₂`.

## Implementation notes

* **The proofs are the Core's.**  (i) is the summation of `lem:activity-sum`(iii)
  (`IsActivitySetting.norm_activity_pairSum_le_of_rate`) for the data shifted by `Re ã(λ)`, applied
  to the terms with the mean of `lem:data-mean`(iii)
  (`IsMeanTermConstants.isBoundedActivityTermFamily_pairParamTerm`) with `K_𝔠 = w^{#P}`, `K = 1`,
  `w = e^{-½γ₂(2/3 t)²} = e^{-2/9 γ₂ t²}`; (ii) is `thm:polymer-logarithm`
  (`CubeGrid.polymer_logarithm`) at the rate `κ' = 11/10 κ`, on the polymer sum of
  `lem:data-mean`(ii).  Each is proved once at any rate data (`IsActivitySumRate`, the `_of_rate`
  forms), and (i), (ii) and (v) are its cases.
* **`X_sup`.**  The Core's data without marked factors have `𝒳 = 1`; the bounds carry the number
  `X_sup ≥ ‖m()‖` of the setting (`IsActivitySetting.norm_marked_le`), which is `1` for the Core's
  `m = 1`, and the hypothesis of (ii) is `2¹¹ X_sup ε^m_H ≤ c₇ e^{-33/10 κ}`.
* **`ε'_V`.**  The constants of the setting of the shifted data (`IsMeanActivitySetting`) are the
  Core's `(κ, E₀, ε'_V)`; `lem:data-mean`(i) (`FluctuationData.IsMeanData.isData_shift`) gives
  `ε'_V = (1 + 2¹¹M⁸t²) ε_V`.
* **The operators.**  (i) asks the bounds of the walk expansions only, for the nonempty `Z₀` at the
  background (`IsBackgroundActivityOperators`) and at the activity pairs of `Z` in the case (b)
  (`IsActivityOperatorsOn`); (ii) asks the four obligations of the walk families at the background
  at the `λ` of the statement (`IsBackgroundOperatorsAt`), which the polymer representation
  `eq:fluctuation-polymers` of the shifted data uses.
* **Elsewhere:** `prop:mean-integral`(iii), (iv) are in `Core/MeanIntegralPotentials.lean`.
* **The numbers** `c_A`, `C_A`, `C_m` have the properties of `lem:activity-term` and
  `lem:data-mean`(iii) (`IsMeanTermConstants`); they exist by `exists_isMeanTermConstants`
  (`Core/ActivityTermConstants.lean`).

## References

* Core, `prop:mean-integral`, `eq:mean-integral-constant`, `eq:mean-integral-activity`,
  `eq:mean-integral-logarithm`, `lem:data-mean`, `eq:data-mean-integral`, `lem:activity-sum`,
  `eq:activity-sum-constant`, `thm:polymer-logarithm`.
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The number `ε^m_H` -/

/-- **`ε^m_H`** (Core, `eq:mean-integral-constant`):
`ε^m_H = e^{2⁹θ} ε'_H(e^{32θ} e^{-2/9 γ₂ t²})`, where `ε'_H(w)` is `eq:activity-sum-constant`
formed with `ε'_V` (`activitySumConstant`, at the bond exponent `β = 377`; `β = 393` gives the
number `ε^{m♯}_H` of `prop:mean-integral`(v)), `γ₂ = c_A M⁻⁴`, and
`e^{-2/9 γ₂ t²} = e^{-½γ₂r²}` with `r = 2/3 t`, the number `r` of `lem:activity-term` at the
threshold `4/3 t` (`cutoffWeight_four_thirds_mul`).  The Core's `θ` is `C_m η_m² M⁴`. -/
def meanActivityConstant (β L M κ E₀ εV cA θ t : ℝ) : ℝ :=
  Real.exp (2 ^ 9 * θ) *
    activitySumConstant β L M κ E₀ εV cA (Real.exp (32 * θ) * cutoffWeight cA M (4 / 3 * t))

/-- **`e^{-½γ₂r²}` at the threshold `4/3 t` is `e^{-2/9 γ₂ t²}`**, `γ₂ = c_A M⁻⁴` (Core, the proof
of `prop:mean-integral`(i)). -/
theorem cutoffWeight_four_thirds_mul (cA M t : ℝ) :
    cutoffWeight cA M (4 / 3 * t) = Real.exp (-(2 / 9 * (cA / M ^ 4) * t ^ 2)) := by
  rw [cutoffWeight]
  congr 1
  ring

/-- `ε^m_H ≥ 0` for `ε_V, c_A ≥ 0`. -/
theorem meanActivityConstant_nonneg {β L M κ E₀ εV cA θ t : ℝ} (hεV : 0 ≤ εV) (hcA : 0 ≤ cA) :
    0 ≤ meanActivityConstant β L M κ E₀ εV cA θ t :=
  mul_nonneg (Real.exp_pos _).le
    (activitySumConstant_nonneg hεV hcA (mul_nonneg (Real.exp_pos _).le cutoffWeight_pos.le))

/-- **The rate `11/10 κ - κ₂` is at least `κ`** for `κ ≥ 10κ₂` (Core, the proof of
`prop:mean-integral`(ii)): `e^{-(11/10 κ - κ₂) d} ≤ e^{-κ d}` for `d ≥ 0`. -/
theorem exp_neg_eleven_tenths_sub_kappa2_mul_le {κ d : ℝ} (hκ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hd : 0 ≤ d) : Real.exp (-(11 / 10 * κ - PolymerGrid.kappa2) * d) ≤ Real.exp (-(κ * d)) :=
  Real.exp_le_exp.2 (by nlinarith [PolymerGrid.kappa2_nonneg])

/-- `X_sup ε^m_H ≥ 0` in the setting of `lem:data-mean`(iii), without marked factors. -/
theorem IsMeanActivitySetting.Xsup_mul_meanActivityConstant_nonneg {T F P ι 𝔊 E' Q W : Type*}
    {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊] [IsEmpty 𝔊] [DecidableEq Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup P]
    [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
    [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup W] [NormedSpace ℂ W] {K : FluctuationGeometry T ι 𝔊 Q}
    {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {c : FibrePairing F W}
    {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν : ℝ}
    {a : P → (T → F) × (T → F)}
    (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a) {l : P}
    (hl : l ∈ 𝓛) (β L θ : ℝ) : 0 ≤ Xsup * meanActivityConstant β L M κ E₀ εV cA θ t :=
  have hS' := hS.isActivitySetting hl
  mul_nonneg (hS'.Xsup_nonneg hl) (meanActivityConstant_nonneg hS'.εV_pos.le hS'.cA_pos.le)

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]

namespace IsMeanTermConstants

/-- `θ = C_m η_m² M⁴ ≥ 0`. -/
theorem mul_sq_mul_pow_nonneg {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
    (hc : IsMeanTermConstants.{u} c γf CB Cν cA CA Cm) (ηm M : ℝ) : 0 ≤ Cm * ηm ^ 2 * M ^ 4 := by
  have := hc.Cm_nonneg
  positivity

/-! ### `prop:mean-integral`(i) -/

section Activity

variable {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup ηm : ℝ} {a : P → (T → F) × (T → F)}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
  (hc : IsMeanTermConstants.{u} c γf CB Cν cA CA Cm)
  (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
include hc hS

section Background

variable (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hO

/-- **`prop:mean-integral`(i) at the background, at any rate data** (Core, the proof of (i), and of
(v) for (i)): in the setting of `lem:data-mean`(iii), without marked factors, in the setting of
`lem:activity-sum`, with `θ = C_m η_m² M⁴ ≤ 1` and `2⁹ ε^m_H ≤ 1` (`ε^m_H` at the bond exponent
`β`), the activity with the mean satisfies
`|𝖧^ã(Z)| ≤ 2¹¹ X_sup ε^m_H e^{-ρ d_{n+1}(Z)}` for every polymer `Z` of `π_{n+1}`.  It is
`lem:activity-sum`(iii) for the data shifted by `Re ã(λ)`, with the terms of `lem:data-mean`(iii),
`K_𝔠 = w^{#P}`, `K = 1`. -/
theorem norm_activity_paramTerm_le_of_rate [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l (a l)) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(ρ * G.linSize Z)) := by
  have h := (hS.isActivitySetting hl).norm_activity_pairSum_le_of_rate hA hr
    (hc.mul_sq_mul_pow_nonneg _ _) hθ (hc.isBoundedActivityTermFamily_pairParamTerm hS hO)
    zero_le_one (fun 𝒟 B _ ↦ FluctuationGeometry.pow_card_le_activityPairWeight
      hA.isGridGeometry.size_nonneg cutoffWeight_pos.le) cutoffWeight_pos.le hε hZ hl
  rw [mul_one] at h
  rw [hc.activity_paramTerm_eq hS hO hl]
  exact h

/-- **`prop:mean-integral`(i)**, `eq:mean-integral-activity` (Core), at the background: for
`L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ` (`IsActivitySumSetting`), in the setting of `lem:activity-term`
and `lem:data-mean`(iii) (`IsMeanActivitySetting`, with the constants `(κ, E₀, ε'_V)` and the
threshold `4/3 t` for the shifted data), without marked factors, if `θ = C_m η_m² M⁴ ≤ 1` and
`2⁹ ε^m_H ≤ 1`, the activity `𝖧^ã(Z)` with the mean satisfies
`|𝖧^ã(Z)| ≤ 2¹¹ X_sup ε^m_H e^{-11/10 κ d_{n+1}(Z)}` for every polymer `Z` of `π_{n+1}`; the
Core's `X_sup = 1`.  It is holomorphic in `λ` (`differentiableOn_activity_paramTerm`). -/
theorem norm_activity_paramTerm_le [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l (a l)) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.of_ten_kappa2_le hA.ten_kappa2_le) hθ hε hZ hl

/-- **`prop:mean-integral`(v) for (i)** (Core, "A higher rate"), at the background:
`norm_activity_paramTerm_le` with `ε^{m♯}_H` (the bond exponent `393`) in the hypothesis and in the
bound, and the rate `5/4 κ`. -/
theorem norm_activity_paramTerm_le_sharp [IsEmpty 𝔊] (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l (a l)) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_paramTerm_le_of_rate hS hO hA (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ hε
    hZ hl

end Background

/-! ### `prop:mean-integral`(i) in the case (b) -/

section CaseB

variable (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hO

omit [CompleteSpace E'] in
/-- **The terms `f_{𝐃,P}` with a mean form a family of the case (b)** for the polymer `Z` (Core,
`lem:data-mean`(iii) at a quadruple of the case (b), and the proof of `prop:mean-integral`(i)),
with `θ = C_m η_m² M⁴` and the factors `K_𝔠 = w^{#P}`, `w = e^{-½γ₂r²}`, `r = 2/3 t`, of the
cut-offs of the shifted data. -/
theorem isBoundedActivityTermFamilyOn_pairParamTerm :
    IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z (fun l ↦ D.pairParamTerm K m c O l (a l))
      (K.activityTermBound (Cm * ηm ^ 2 * M ^ 4) κ E₀ εV M Xsup
        (fun _ B ↦ cutoffWeight cA M (4 / 3 * t) ^ #B) cA) :=
  FluctuationData.isBoundedActivityTermFamilyOn_of_isFactorTermBoundedOn
    (𝔠 := fun 𝒟 B A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) fun _ _ hB hp ↦
      hc.isFactorTermBoundedOn_pair hS hB hp.nonempty sdiff_disjoint (hO _ hp)

/-- **The activity `𝖧^ã(Z)` with a mean in the case (b) is the activity of the sum of its
restricted terms** (Core, the proof of `lem:activity-sum`(i) in the case (b), for the activities
with a mean). -/
theorem activity_activityRestrict_paramTerm_eq (hl : l ∈ 𝓛) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z =
      activity g G (K.pairSum
        (K.restrictTerms g G Z (fun l ↦ D.pairParamTerm K m c O l (a l)) l)) Z := by
  rw [FluctuationGeometry.pairSum_restrictTerms]
  exact FluctuationData.activity_activityRestrict_paramTerm_eq_of_isFactorTermBoundedOn
    (by linarith [(hS.isActivitySetting hl).one_le_κ₁]) (fun _ _ hB hp ↦
      hc.isFactorTermBoundedOn_pair hS hB hp.nonempty sdiff_disjoint (hO _ hp)) hl

/-- **`prop:mean-integral`(i) in the case (b), the holomorphy** (Core): the activity `𝖧^ã(Z)` with a
mean, formed at a quadruple of the case (b) for `Z`, is holomorphic in `λ ∈ 𝓛`. -/
theorem differentiableOn_activity_activityRestrict_paramTerm :
    DifferentiableOn ℂ
      (fun l ↦ activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z) 𝓛 := by
  rcases 𝓛.eq_empty_or_nonempty with h𝓛 | ⟨l₀, hl₀⟩
  · exact h𝓛 ▸ differentiableOn_empty
  exact ((hS.isActivitySetting hl₀).differentiableOn_activity_pairSum_restrictTerms
    (hc.isBoundedActivityTermFamilyOn_pairParamTerm hS hO).toIsActivityTermFamilyOn).congr
    fun l hl ↦ hc.activity_activityRestrict_paramTerm_eq hS hO hl

/-- **`prop:mean-integral`(i) in the case (b), at any rate data** (Core): the bound of
`norm_activity_paramTerm_le_of_rate` for the activity with a mean formed at a quadruple of the case
(b) for the polymer `Z`. -/
theorem norm_activity_activityRestrict_paramTerm_le_of_rate [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(ρ * G.linSize Z)) := by
  have h := (hS.isActivitySetting hl).norm_activity_pairSum_restrictTerms_le_of_rate hA hr
    (hc.mul_sq_mul_pow_nonneg _ _) hθ (hc.isBoundedActivityTermFamilyOn_pairParamTerm hS hO)
    zero_le_one (fun 𝒟 B _ ↦ FluctuationGeometry.pow_card_le_activityPairWeight
      hA.isGridGeometry.size_nonneg cutoffWeight_pos.le) cutoffWeight_pos.le hε hZ hl
  rw [mul_one] at h
  rw [hc.activity_activityRestrict_paramTerm_eq hS hO hl]
  exact h

/-- **`prop:mean-integral`(i) in the case (b)**, `eq:mean-integral-activity` (Core): the bound of
`norm_activity_paramTerm_le` for the activity with a mean formed at a quadruple of the case (b) for
the polymer `Z` (`IsActivityOperatorsOn`). -/
theorem norm_activity_activityRestrict_paramTerm_le [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  hc.norm_activity_activityRestrict_paramTerm_le_of_rate hS hO hA
    (.of_ten_kappa2_le hA.ten_kappa2_le) hθ hε hZ hl

/-- **`prop:mean-integral`(v) for (i) in the case (b)** (Core): `ε^{m♯}_H` and the rate `5/4 κ`. -/
theorem norm_activity_activityRestrict_paramTerm_le_sharp [IsEmpty 𝔊]
    (hA : IsActivitySumSetting g G K κ κ₁) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hZ : Cubes.IsConn Z) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(5 / 4 * κ * G.linSize Z)) :=
  hc.norm_activity_activityRestrict_paramTerm_le_of_rate hS hO hA
    (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) hθ hε hZ hl

end CaseB

section BackgroundRestrict

variable (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hO

/-- **At the background the restriction to `Z` does not change the activity with a mean** (Core,
`lem:activity-sum`, the two cases): `f(Z₀; ·)` with the mean `ã(λ)` is analytic on the boxes of the
coefficients (`analyticOnNhd_paramTerm`), so that `activity_activityRestrict` applies, as for the
activity without a mean
(`IsActivityTermConstants.activity_activityRestrict_paramTerm_eq_activity`). -/
theorem activity_activityRestrict_paramTerm_eq_activity (hl : l ∈ 𝓛) :
    activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z =
      activity g G (D.paramTerm K m c O l (a l)) Z :=
  activity_activityRestrict fun _ h ↦ hc.analyticOnNhd_paramTerm hS hO h.nonempty hl _

end BackgroundRestrict

end Activity

/-! ### `prop:mean-integral`(ii) -/

section Logarithm

variable {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E ℂ} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup ηm : ℝ} {a : P → (T → F) × (T → F)}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}
  (hc : IsMeanTermConstants.{0} c γf CB Cν cA CA Cm) (hγ : 0 < γf)
  (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
  (hA : IsActivitySumSetting g G K κ κ₁) (hK : K.IsProper)
  (hm : ∀ x, m x = 1) (hO : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l)
  (hΓ : Γ.PosDef) (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
  (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) (hl : l ∈ 𝓛) (hre : (a l).2 = 0)
include hc hγ hS hA hK hm hO hΓ hY hB hl hre

open scoped Classical in
/-- **`prop:mean-integral`(ii), at any rate data** (Core, the proof of (ii), and of (v) for (ii)):
at the background and a real mean `ã(λ)` (`Im ã(λ) = 0`), under the hypotheses of
`norm_activity_paramTerm_le_of_rate` at the rate `ρ ≥ κ₂`, if `2¹¹ X_sup ε^m_H ≤ c₇ e^{-3ρ}`,
the quotient `eq:data-mean-integral` is the polymer sum `Ξ(𝖧^ã)` of the activities with the mean
of the polymers which meet `Λ` (`lem:data-mean`(ii), `integral_shift_eq_polymerSum`), `Ξ(𝖧^ã) ≠ 0`,
the continuous logarithm `L` of `t ↦ Ξ(t𝖧^ã)` on `[0, 1]` with `L(0) = 0` has
`L(1) = Σ_X 𝖤^ã(X)` over the connected unions `X` of cubes of `π_{n+1}`, and
`|𝖤^ã(X)| ≤ C₇ 2¹¹ X_sup ε^m_H e^{-(ρ - κ₂) d_{n+1}(X)}` (`CubeGrid.polymer_logarithm`). -/
theorem mean_integral_logarithm_of_rate {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hρ : PolymerGrid.kappa2 ≤ ρ) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-3 * ρ)) :
    (∫ A, Real.exp (-Γ A / 2))⁻¹ • ∫ A, Real.exp (-Γ (A + (a l).1) / 2) • D.integrand m l A =
        Cubes.polymerSum (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
      Cubes.polymerSum (Cubes.polymersMeeting Λ)
        (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L s) = Cubes.polymerSum (Cubes.polymersMeeting Λ)
          fun Z ↦ (s : ℂ) * activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X) ∧
      ∀ X, ‖Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
        PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ
          E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) *
          Real.exp (-(ρ - PolymerGrid.kappa2) * G.linSize X) := by
  have hS' := hS.isActivitySetting hl
  have hε0 := hS.Xsup_mul_meanActivityConstant_nonneg hl β ((G.side / g.side : ℕ) : ℝ)
    (Cm * ηm ^ 2 * M ^ 4)
  obtain ⟨hne, hL, -, -, hbd⟩ := CubeGrid.polymer_logarithm (Cubes.polymersMeeting Λ)
    (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) hρ
    (by rw [mul_assoc]; exact mul_nonneg (by norm_num) hε0) hε'
    (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) fun Z ↦ by
      rw [neg_mul]
      exact hc.norm_activity_paramTerm_le_of_rate hS hO.isBackgroundActivityOperators hA hr hθ hε
        (Cubes.isConn_of_mem_polymersMeeting Z.2) hl
  refine ⟨?_, hne, hL, hbd⟩
  have ha : a l = ((a l).1, 0) := Prod.ext rfl hre
  rw [hc.integral_shift_eq_polymerSum hγ hS' hA.side_dvd hK hA.isGridGeometry.toIsConnected hm hO hl
    hΓ hY hB, ← ha]

open scoped Classical in
/-- **`prop:mean-integral`(ii)**, `eq:mean-integral-logarithm` (Core): in the setting of (i), at the
background and a real mean `ã(λ)`, if `2⁹ ε^m_H ≤ 1` and `2¹¹ X_sup ε^m_H ≤ c₇ e^{-33/10 κ}`, the
quotient `eq:data-mean-integral` is the polymer sum `Ξ(𝖧^ã)` of the activities with the mean of
the polymers which meet `Λ` and does not vanish; its logarithm `L`, continued from `0` along the
multiples `t𝖧^ã`, `t ∈ [0, 1]`, of the activities, is `L(1) = Σ_X 𝖤^ã(X)`, the sum over the
connected unions `X` of cubes of `π_{n+1}` of the functions `eq:polymer-logarithm` of the
activities; and `|𝖤^ã(X)| ≤ 2¹¹ C₇ X_sup ε^m_H e^{-κ d_{n+1}(X)}`.  The Core's `X_sup = 1`. -/
theorem mean_integral_logarithm (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) :
    (∫ A, Real.exp (-Γ A / 2))⁻¹ • ∫ A, Real.exp (-Γ (A + (a l).1) / 2) • D.integrand m l A =
        Cubes.polymerSum (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
      Cubes.polymerSum (Cubes.polymersMeeting Λ)
        (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L s) = Cubes.polymerSum (Cubes.polymersMeeting Λ)
          fun Z ↦ (s : ℂ) * activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X) ∧
      ∀ X, ‖Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
        2 ^ 11 * PolymerGrid.C7 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M
          κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(κ * G.linSize X)) := by
  have hκ := hA.ten_kappa2_le
  have h2 := PolymerGrid.kappa2_nonneg
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.mean_integral_logarithm_of_rate hγ hS hA hK hm hO hΓ hY hB hl
    hre (.of_ten_kappa2_le hκ) (by linarith) hθ hε
    (hε'.trans_eq (by congr 2; ring))
  have hC : 0 ≤ PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
      ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) := by
    rw [mul_assoc (2 ^ 11)]
    exact mul_nonneg PolymerGrid.C7_pos.le (mul_nonneg (by norm_num)
      (hS.Xsup_mul_meanActivityConstant_nonneg hl _ _ _))
  refine ⟨h₁, h₂, h₃, fun X ↦ (h₄ X).trans ?_⟩
  calc _ ≤ PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) *
        Real.exp (-(κ * G.linSize X)) := mul_le_mul_of_nonneg_left
          (exp_neg_eleven_tenths_sub_kappa2_mul_le hκ (CubeGrid.linSize_nonneg X)) hC
    _ = _ := by ring

open scoped Classical in
/-- **`prop:mean-integral`(v) for (ii)** (Core, "A higher rate"): `mean_integral_logarithm` with
`ε^{m♯}_H` (the bond exponent `393`) in the place of `ε^m_H`: if `2⁹ ε^{m♯}_H ≤ 1` and
`2¹¹ X_sup ε^{m♯}_H ≤ c₇ e^{-15/4 κ}`, the quotient is the polymer sum and does not vanish, its
logarithm is `Σ_X 𝖤^ã(X)`, and `|𝖤^ã(X)| ≤ 2¹¹ C₇ X_sup ε^{m♯}_H e^{-(5/4 κ - κ₂) d_{n+1}(X)}`,
the rate `5/4 κ - κ₂ ≥ 23/20 κ` in the place of `κ`. -/
theorem mean_integral_logarithm_sharp (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) :
    (∫ A, Real.exp (-Γ A / 2))⁻¹ • ∫ A, Real.exp (-Γ (A + (a l).1) / 2) • D.integrand m l A =
        Cubes.polymerSum (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
      Cubes.polymerSum (Cubes.polymersMeeting Λ)
        (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L s) = Cubes.polymerSum (Cubes.polymersMeeting Λ)
          fun Z ↦ (s : ℂ) * activity g G (D.paramTerm K m c O l (a l)) Z.1) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X) ∧
      ∀ X, ‖Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
        2 ^ 11 * PolymerGrid.C7 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M
          κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t *
          Real.exp (-((5 / 4 * κ - PolymerGrid.kappa2) * G.linSize X)) := by
  have hκ := hA.ten_kappa2_le
  have h2 := PolymerGrid.kappa2_nonneg
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.mean_integral_logarithm_of_rate hγ hS hA hK hm hO hΓ hY hB hl
    hre (.sharp_of_ten_kappa2_le hκ) (by linarith) hθ hε (hε'.trans_eq (by congr 2; ring))
  exact ⟨h₁, h₂, h₃, fun X ↦ (h₄ X).trans_eq (by rw [neg_mul]; ring)⟩

end Logarithm

end IsMeanTermConstants

end CoreLean.WilsonLoop
