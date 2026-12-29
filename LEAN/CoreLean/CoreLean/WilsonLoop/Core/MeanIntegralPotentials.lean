module

public import CoreLean.WilsonLoop.Core.FurtherPotentials
public import CoreLean.WilsonLoop.Core.MeanIntegral

/-!
# The fluctuation integral with a mean on a union of polymers, and further potentials —
`prop:mean-integral`(iii), (iv)

`prop:mean-integral` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the activities
`𝖧^ã(Z)` with a mean (i) and writes the logarithm of the fluctuation integral as `Σ_X 𝖤^ã(X)` (ii)
(`Core/MeanIntegral.lean`).  This file proves its parts (iii) and (iv), and their forms (v) at the
higher rate:

* (iii) for activities formed at quadruples of the case (b) of `lem:activity-term`, one for each
  polymer `Z`, the terms `𝖤^ã(X)` of `eq:polymer-logarithm` are holomorphic in `λ` with the bound
  of `eq:mean-integral-logarithm`;
* (iv) adding to the potentials further potentials `𝐖` with `|𝐖| ≤ E₀ ε_W e^{-4/5 κ d_n(Y)}`
  changes the terms by `|𝖤^ã_{𝐕+𝐖}(X) - 𝖤^ã_𝐕(X)| ≤ 2¹³ C₇ ε^m_H (ε_W/ε'_V) e^{-κ d_{n+1}(X)}`
  (`eq:mean-integral-difference`).

## Main statements

* `IsMeanTermConstants.mean_integral_logarithm_restrict`: **`prop:mean-integral`(iii)**; and
  `_sharp`, (v) for (iii).
* `IsMeanTermConstants.norm_polymerLog_restrict_addPotential_sub_le`: **`prop:mean-integral`(iv)
  for the terms of (iii)**, `eq:mean-integral-difference`; and `_sharp`, (v) for it.
* `IsMeanTermConstants.norm_polymerLog_addPotential_sub_le`: **`prop:mean-integral`(iv) for the
  terms of (ii)**, at the background; and `_sharp`.
* `IsMeanTermConstants.activity_activityRestrict_paramTerm_eq_activity`: at the background, the
  activity with a mean formed from the terms restricted to `Z` is the activity.

## Implementation notes

* **The proofs are the Core's.**  (iii) is `prop:mean-integral`(i) in the case (b)
  (`IsMeanTermConstants.norm_activity_activityRestrict_paramTerm_le_of_rate`), uniform in `λ`, and
  the last statement of `thm:polymer-logarithm` (`CubeGrid.polymer_logarithm_holomorphic`).  (iv)
  forms the data `𝐕 + s𝐖` with the parameters `(λ, s)`, `|s| < ρ = ε'_V/(2ε_W)`
  (`FluctuationData.addSmulPotential`), which are in the setting of the proposition with `ε'_V`
  (`IsMeanActivitySetting.addSmulPotential`); their terms `𝖤(X)` are holomorphic in `s` and bounded
  by `B = 2¹¹ C₇ ε^m_H e^{-κ d(X)}`, and the lemma of Schwarz
  (`CubeGrid.norm_polymerLog_sub_le_of_ball`) gives `2B/ρ` at `s = 1`.  For `ρ = 1` the point
  `s = 1` is on the boundary of the disc; the data `𝐕 + 𝐖` are in the setting by themselves
  (`IsMeanActivitySetting.addPotential`), which bounds the difference by `2B = 2B/ρ` there.
* **(iv) at the background** is (iv) for the terms of (iii) with the operators of the background
  at every polymer: at the background the restriction to `Z` does not change the activities
  (`activity_activityRestrict_paramTerm_eq_activity`).
* **The sets of polymers.**  The Core's (iii) takes the polymers `Z ⊂ X` of a connected union `X`,
  (ii) the polymers which meet `Λ`; the statements here take any finite set `𝔓` of polymers, with
  a quadruple of the case (b) for each (operators `O Z`), at which the data and the mean are given.
* **`X_sup`.**  As in `Core/MeanIntegral.lean`, the bounds carry the bound `X_sup` of the marked
  factors (the Core's is `1`), and the hypothesis of (ii) is `2¹¹ X_sup ε^m_H ≤ c₇ e^{-33/10 κ}`.
* **The hypothesis of (iv)** that the shifted data have the constants `(κ, E₀, ½ε'_V)` is asked
  for every real `μ` with `ν(μ(b)) ≤ t/3`, at the threshold `4/3 t`; the further potentials are
  asked to be holomorphic and bounded below `5/3 t` (`DomainGeometry.IsFurtherPotential`), where
  the Core's `𝐖` are given.

## References

* Core, `prop:mean-integral`(iii)–(v), `eq:mean-integral-logarithm`,
  `eq:mean-integral-difference`, `thm:polymer-logarithm`, `lem:activity-term` (the case (b)).
-/

@[expose] public section

open Metric

noncomputable section

namespace CoreLean.WilsonLoop

namespace IsMeanTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E ℂ} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup ηm : ℝ} {a : P → (T → F) × (T → F)} {𝔓 : Finset (Finset G.Idx)}
  (hc : IsMeanTermConstants.{0} c γf CB Cν cA CA Cm)
  (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
  (hA : IsActivitySumSetting g G K κ κ₁) (hP : ∀ Z ∈ 𝔓, Cubes.IsConn Z)

/-! ### `prop:mean-integral`(iii) -/

section CaseB

variable {O : Finset G.Idx → P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  (hO : ∀ Z ∈ 𝔓, IsActivityOperatorsOn c K (O Z) Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hc hS hA hP hO

/-- **`prop:mean-integral`(iii), at any rate data** (Core, the proof of (iii), and of (v) for
(iii)): for a finite set `𝔓` of polymers and for each `Z ∈ 𝔓` a quadruple of the case (b) for `Z`
(the operators `O Z`, `IsActivityOperatorsOn`) at which the data and the mean are given, under
the hypotheses of `prop:mean-integral`(i) at the rate `ρ ≥ κ₂` and if
`2¹¹ X_sup ε^m_H ≤ c₇ e^{-3ρ}`, the functions `𝖤^ã(X)` of `eq:polymer-logarithm` of the
activities `𝖧^ã(Z)`, `Z ∈ 𝔓`, formed at these quadruples are holomorphic in `λ ∈ 𝓛`, and
`|𝖤^ã(X)| ≤ C₇ 2¹¹ X_sup ε^m_H e^{-(ρ - κ₂) d_{n+1}(X)}`. -/
theorem mean_integral_logarithm_restrict_of_rate {ρ β ρD : ℝ} (hr : IsActivitySumRate κ ρ β ρD)
    (hρ : PolymerGrid.kappa2 ≤ ρ) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-3 * ρ)) :
    (∀ X, DifferentiableOn ℂ (fun l ↦ Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
        (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X) 𝓛) ∧
      ∀ l ∈ 𝓛, ∀ X, ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
        PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ
          E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) *
          Real.exp (-(ρ - PolymerGrid.kappa2) * G.linSize X) := by
  rcases 𝓛.eq_empty_or_nonempty with h𝓛 | ⟨l₀, hl₀⟩
  · subst h𝓛
    exact ⟨fun _ ↦ differentiableOn_empty, fun _ hl ↦ absurd hl (Set.notMem_empty _)⟩
  have hε0 : 0 ≤ 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t := by
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) (hS.Xsup_mul_meanActivityConstant_nonneg hl₀ _ _ _)
  have hH : ∀ l ∈ 𝓛, ∀ Z : 𝔓, ‖activity g G
      (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1‖ ≤
      2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
        (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-ρ * G.linSize Z.1) := fun l hl Z ↦ by
    rw [neg_mul]
    exact hc.norm_activity_activityRestrict_paramTerm_le_of_rate hS (hO _ Z.2) hA hr hθ hε
      (hP _ Z.2) hl
  exact ⟨(CubeGrid.polymer_logarithm_holomorphic 𝔓 hP hρ hε0 hε' hS.isOpen _
      (fun Z ↦ hc.differentiableOn_activity_activityRestrict_paramTerm hS (hO _ Z.2)) hH).1,
    fun l hl ↦ (CubeGrid.polymer_logarithm 𝔓 hP hρ hε0 hε' _ (hH l hl)).2.2.2.2⟩

/-- **`prop:mean-integral`(iii)** (Core): let `𝔓` be a finite set of polymers (the Core's: the
polymers `Z ⊂ X` of a connected union `X` of cubes of `π_{n+1}`) and for each `Z ∈ 𝔓` let a
quadruple of the case (b) for `Z` be given (the operators `O Z`: the restriction to `Z` of a
quadruple on `X`), at which the data and the mean, which may be complex, are given.  Under the
hypotheses of `prop:mean-integral`(i) and the condition `2¹¹ X_sup ε^m_H ≤ c₇ e^{-33/10 κ}` of
(ii), the functions `𝖤^ã(X)` of `eq:polymer-logarithm` of the activities `𝖧^ã(Z)`, `Z ∈ 𝔓`,
formed at these quadruples are holomorphic in `λ` and satisfy the bound of
`eq:mean-integral-logarithm`, `|𝖤^ã(X)| ≤ 2¹¹ C₇ X_sup ε^m_H e^{-κ d_{n+1}(X)}`; the Core's
`X_sup = 1`. -/
theorem mean_integral_logarithm_restrict (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) :
    (∀ X, DifferentiableOn ℂ (fun l ↦ Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
        (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X) 𝓛) ∧
      ∀ l ∈ 𝓛, ∀ X, ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
        2 ^ 11 * PolymerGrid.C7 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M
          κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * Real.exp (-(κ * G.linSize X)) := by
  have hκ := hA.ten_kappa2_le
  obtain ⟨h₁, h₂⟩ := hc.mean_integral_logarithm_restrict_of_rate hS hA hP hO
    (.of_ten_kappa2_le hκ) (by linarith [PolymerGrid.kappa2_nonneg]) hθ hε
    (hε'.trans_eq (by congr 2; ring))
  refine ⟨h₁, fun l hl X ↦ (h₂ l hl X).trans ?_⟩
  have hC : 0 ≤ PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
      ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) := by
    rw [mul_assoc (2 ^ 11)]
    exact mul_nonneg PolymerGrid.C7_pos.le (mul_nonneg (by norm_num)
      (hS.Xsup_mul_meanActivityConstant_nonneg hl _ _ _))
  calc _ ≤ PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t) *
        Real.exp (-(κ * G.linSize X)) := mul_le_mul_of_nonneg_left
          (exp_neg_eleven_tenths_sub_kappa2_mul_le hκ (CubeGrid.linSize_nonneg X)) hC
    _ = _ := by ring

/-- **`prop:mean-integral`(v) for (iii)** (Core, "A higher rate"):
`mean_integral_logarithm_restrict` with `ε^{m♯}_H` (the bond exponent `393`) in the place of
`ε^m_H`: if `2⁹ ε^{m♯}_H ≤ 1` and `2¹¹ X_sup ε^{m♯}_H ≤ c₇ e^{-15/4 κ}`, the `𝖤^ã(X)` are
holomorphic in `λ` and `|𝖤^ã(X)| ≤ 2¹¹ C₇ X_sup ε^{m♯}_H e^{-(5/4 κ - κ₂) d_{n+1}(X)}`. -/
theorem mean_integral_logarithm_restrict_sharp (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) :
    (∀ X, DifferentiableOn ℂ (fun l ↦ Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
        (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X) 𝓛) ∧
      ∀ l ∈ 𝓛, ∀ X, ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
        2 ^ 11 * PolymerGrid.C7 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M
          κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t *
          Real.exp (-((5 / 4 * κ - PolymerGrid.kappa2) * G.linSize X)) := by
  have hκ := hA.ten_kappa2_le
  obtain ⟨h₁, h₂⟩ := hc.mean_integral_logarithm_restrict_of_rate hS hA hP hO
    (.sharp_of_ten_kappa2_le hκ) (by linarith [PolymerGrid.kappa2_nonneg]) hθ hε
    (hε'.trans_eq (by congr 2; ring))
  exact ⟨h₁, fun l hl X ↦ (h₂ l hl X).trans_eq (by rw [neg_mul]; ring)⟩

/-! ### `prop:mean-integral`(iv) for the terms of (iii) -/

variable {Wp : ι → P → (T → F) → ℂ} {εW : ℝ}
  (hD : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
    (D.shift μ).IsData K.toDomainGeometry ν 𝓛 κ E₀ (εV / 2) (4 / 3 * t))
  (hW : K.toDomainGeometry.IsFurtherPotential ν 𝓛 κ E₀ εW (5 / 3 * t) Wp) (hεW : 0 < εW)
  (hεW' : εW ≤ εV / 2)
include hD hW hεW hεW'

/-- **`prop:mean-integral`(iv) for the terms of (iii), at any rate data** (Core, the proof of
(iv), and of (v) for (iv)): if the data shifted by every real `μ` with `ν(μ(b)) ≤ t/3` have the
constants `(κ, E₀, ½ε'_V)`, and `𝐖` are further potentials with `0 < ε_W ≤ ½ε'_V`, then under the
hypotheses of `mean_integral_logarithm_restrict_of_rate` the terms `𝖤^ã(X)` of the data with the
potentials `𝐕 + 𝐖` and `𝐕` satisfy
`|𝖤^ã_{𝐕+𝐖}(X) - 𝖤^ã_𝐕(X)| ≤ 4 C₇ 2¹¹ X_sup ε^m_H (ε_W/ε'_V) e^{-(ρ - κ₂) d_{n+1}(X)}`: the lemma
of Schwarz in `s ∈ {|s| < ε'_V/(2ε_W)}` for the data `𝐕 + s𝐖`. -/
theorem norm_polymerLog_restrict_addPotential_sub_le_of_rate {ρ β ρD : ℝ}
    (hr : IsActivitySumRate κ ρ β ρD) (hρ : PolymerGrid.kappa2 ≤ ρ)
    (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-3 * ρ)) {l : P} (hl : l ∈ 𝓛)
    (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (activityRestrict g G Z.1
          ((D.addPotential Wp).paramTerm K m c (O Z.1) l (a l))) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
      4 * (PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ)
        M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t)) * (εW / εV) *
        Real.exp (-(ρ - PolymerGrid.kappa2) * G.linSize X) := by
  have hS' := hS.isActivitySetting hl
  have hεV := hS'.εV_pos
  -- the data `𝐕 + s𝐖` on the disc `|s| < r`, `r = ε'_V/(2ε_W) ≥ 1`
  set r := εV / (2 * εW) with hr_def
  have hr1 : 1 ≤ r := by rw [hr_def, le_div_iff₀ (by positivity)]; linarith
  have hSL := hS.addSmulPotential hD hW hεW.le (by positivity : 0 ≤ r)
    (by rw [hr_def]; field_simp; ring)
  have hOL : ∀ Z ∈ 𝔓, IsActivityOperatorsOn c K (fun p : P × ℂ ↦ O Z p.1) Z κ₁
      (𝓛 ×ˢ ball 0 r) γf (cA / M ^ 4) CB := fun Z hZ ↦
    (hO Z hZ).comp differentiableOn_fst fun _ hp ↦ hp.1
  -- the data `𝐕 + 𝐖`, in the setting with the same `ε'_V`
  have hSW := hS.addPotential hD (hW.mono hS'.E₀_pos.le hεW') (by linarith) (add_halves εV)
  have hmaps : Set.MapsTo (fun s : ℂ ↦ (l, s)) (ball 0 r) (𝓛 ×ˢ ball 0 r) := fun _ hs ↦ ⟨hl, hs⟩
  have hε0 : 0 ≤ 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t := by
    rw [mul_assoc]
    exact mul_nonneg (by norm_num) (hS.Xsup_mul_meanActivityConstant_nonneg hl _ _ _)
  have h := CubeGrid.norm_polymerLog_sub_le_of_ball 𝔓 hP hρ hε0 hε'
    (fun s Z ↦ activity g G (activityRestrict g G Z.1 ((D.addSmulPotential Wp).paramTerm K m c
      (fun p ↦ O Z.1 p.1) (l, s) (a l))) Z.1)
    (fun Z ↦ (hc.differentiableOn_activity_activityRestrict_paramTerm hSL (hOL _ Z.2)).comp
      ((differentiableOn_const l).prodMk differentiableOn_id) hmaps)
    (fun s hs Z ↦ by
      rw [neg_mul]
      exact hc.norm_activity_activityRestrict_paramTerm_le_of_rate hSL (hOL _ Z.2) hA hr hθ hε
        (hP _ Z.2) (hmaps hs))
    (z := 1) (by simpa using hr1)
    (fun Z ↦ by
      rw [neg_mul, FluctuationData.paramTerm_addSmulPotential_one]
      exact hc.norm_activity_activityRestrict_paramTerm_le_of_rate hSW (hO _ Z.2) hA hr hθ hε
        (hP _ Z.2) hl) X
  simp only [FluctuationData.paramTerm_addSmulPotential_one,
    FluctuationData.paramTerm_addSmulPotential_zero, norm_one, mul_one] at h
  refine h.trans_eq ?_
  rw [hr_def]
  field_simp
  ring

/-- **`prop:mean-integral`(iv) for the terms of (iii)**, `eq:mean-integral-difference` (Core): if
the data shifted by every real `μ` with `ν(μ(b)) ≤ t/3` have the constants `(κ, E₀, ½ε'_V)`, and `𝐖`
are further potentials (`DomainGeometry.IsFurtherPotential`, below `5/3 t`) with
`0 < ε_W ≤ ½ε'_V`, then under the hypotheses of `mean_integral_logarithm_restrict` the terms
`𝖤^ã(X)` formed at the quadruples of the case (b) of the data with the potentials `𝐕 + 𝐖` and `𝐕`
satisfy `|𝖤^ã_{𝐕+𝐖}(X) - 𝖤^ã_𝐕(X)| ≤ 2¹³ C₇ X_sup ε^m_H (ε_W/ε'_V) e^{-κ d_{n+1}(X)}`; the Core's
`X_sup = 1`.  The data `𝐕 + 𝐖` are in the setting of the proposition with the same `ε'_V`
(`IsMeanActivitySetting.addPotential`). -/
theorem norm_polymerLog_restrict_addPotential_sub_le (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : P}
    (hl : l ∈ 𝓛) (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (activityRestrict g G Z.1
          ((D.addPotential Wp).paramTerm K m c (O Z.1) l (a l))) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
      2 ^ 13 * PolymerGrid.C7 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
        E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * (εW / εV) * Real.exp (-(κ * G.linSize X)) := by
  have hκ := hA.ten_kappa2_le
  refine (hc.norm_polymerLog_restrict_addPotential_sub_le_of_rate hS hA hP hO hD hW hεW hεW'
    (.of_ten_kappa2_le hκ) (by linarith [PolymerGrid.kappa2_nonneg]) hθ hε
    (hε'.trans_eq (by congr 2; ring)) hl X).trans ?_
  have hC : 0 ≤ 4 * (PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
      ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t)) * (εW / εV) := by
    rw [mul_assoc (2 ^ 11)]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg PolymerGrid.C7_pos.le (mul_nonneg
      (by norm_num) (hS.Xsup_mul_meanActivityConstant_nonneg hl _ _ _))))
      (div_nonneg hεW.le (hS.isActivitySetting hl).εV_pos.le)
  calc _ ≤ 4 * (PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant 377
        ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t)) * (εW / εV) *
        Real.exp (-(κ * G.linSize X)) := mul_le_mul_of_nonneg_left
          (exp_neg_eleven_tenths_sub_kappa2_mul_le hκ (CubeGrid.linSize_nonneg X)) hC
    _ = _ := by ring

/-- **`prop:mean-integral`(v) for (iv), the terms of (iii)** (Core, "A higher rate"):
`norm_polymerLog_restrict_addPotential_sub_le` with `ε^{m♯}_H` (the bond exponent `393`) in the
place of `ε^m_H` and the rate `5/4 κ - κ₂` in the place of `κ`, under `2⁹ ε^{m♯}_H ≤ 1` and
`2¹¹ X_sup ε^{m♯}_H ≤ c₇ e^{-15/4 κ}`. -/
theorem norm_polymerLog_restrict_addPotential_sub_le_sharp (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) {l : P}
    (hl : l ∈ 𝓛) (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (activityRestrict g G Z.1
          ((D.addPotential Wp).paramTerm K m c (O Z.1) l (a l))) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G
          (activityRestrict g G Z.1 (D.paramTerm K m c (O Z.1) l (a l))) Z.1) X‖ ≤
      2 ^ 13 * PolymerGrid.C7 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
        E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * (εW / εV) *
        Real.exp (-((5 / 4 * κ - PolymerGrid.kappa2) * G.linSize X)) :=
  (hc.norm_polymerLog_restrict_addPotential_sub_le_of_rate hS hA hP hO hD hW hεW hεW'
    (.sharp_of_ten_kappa2_le hA.ten_kappa2_le) (by linarith [PolymerGrid.kappa2_nonneg,
      hA.ten_kappa2_le]) hθ hε (hε'.trans_eq (by congr 2; ring)) hl X).trans_eq
    (by rw [neg_mul]; ring)

end CaseB

/-! ### `prop:mean-integral`(iv) for the terms of (ii) -/

section Background

variable {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
  {Wp : ι → P → (T → F) → ℂ} {εW : ℝ}
  (hD : ∀ μ : T → F, (∀ b, ν (μ b) ≤ t / 3) →
    (D.shift μ).IsData K.toDomainGeometry ν 𝓛 κ E₀ (εV / 2) (4 / 3 * t))
  (hW : K.toDomainGeometry.IsFurtherPotential ν 𝓛 κ E₀ εW (5 / 3 * t) Wp) (hεW : 0 < εW)
  (hεW' : εW ≤ εV / 2)
include hc hS hA hP hO hD hW hεW hεW'

/-- **`prop:mean-integral`(iv) for the terms of (ii), at any rate data** (Core, the proof of (iv),
and of (v) for (iv)): at the background, the bound of
`norm_polymerLog_restrict_addPotential_sub_le_of_rate` for the terms `𝖤^ã(X)` of the activities
`𝖧^ã(Z)`, `Z ∈ 𝔓`, of the data with the potentials `𝐕 + 𝐖` and `𝐕` (the Core's `𝔓`: the polymers
which meet `Λ`).  At the background the restriction to `Z` does not change the activities
(`activity_activityRestrict_paramTerm_eq_activity`), so this is the case (b) with the operators of
the background at every polymer. -/
theorem norm_polymerLog_addPotential_sub_le_of_rate {ρ β ρD : ℝ}
    (hr : IsActivitySumRate κ ρ β ρD) (hρ : PolymerGrid.kappa2 ≤ ρ)
    (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-3 * ρ)) {l : P} (hl : l ∈ 𝓛)
    (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓
          (fun Z ↦ activity g G ((D.addPotential Wp).paramTerm K m c O l (a l)) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
      4 * (PolymerGrid.C7 * (2 ^ 11 * Xsup * meanActivityConstant β ((G.side / g.side : ℕ) : ℝ)
        M κ E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t)) * (εW / εV) *
        Real.exp (-(ρ - PolymerGrid.kappa2) * G.linSize X) := by
  have hSW := hS.addPotential hD (hW.mono (hS.isActivitySetting hl).E₀_pos.le hεW')
    (by linarith) (add_halves εV)
  have h := hc.norm_polymerLog_restrict_addPotential_sub_le_of_rate hS hA hP (O := fun _ ↦ O)
    (fun Z _ ↦ hO.isActivityOperatorsOn Z) hD hW hεW hεW' hr hρ hθ hε hε' hl X
  simp only [hc.activity_activityRestrict_paramTerm_eq_activity hS hO hl,
    hc.activity_activityRestrict_paramTerm_eq_activity hSW hO hl] at h
  exact h

/-- **`prop:mean-integral`(iv) for the terms of (ii)**, `eq:mean-integral-difference` (Core): at
the background, if the data shifted by every real `μ` with `ν(μ(b)) ≤ t/3` have the constants
`(κ, E₀, ½ε'_V)`, and `𝐖` are further potentials (`DomainGeometry.IsFurtherPotential`, below
`5/3 t`) with `0 < ε_W ≤ ½ε'_V`, then under the hypotheses of `prop:mean-integral`(i) and
`2¹¹ X_sup ε^m_H ≤ c₇ e^{-33/10 κ}` the terms `𝖤^ã(X)` of the activities `𝖧^ã(Z)`, `Z ∈ 𝔓`, of
the data with the potentials `𝐕 + 𝐖` and `𝐕` satisfy
`|𝖤^ã_{𝐕+𝐖}(X) - 𝖤^ã_𝐕(X)| ≤ 2¹³ C₇ X_sup ε^m_H (ε_W/ε'_V) e^{-κ d_{n+1}(X)}`, for every finite set
`𝔓` of polymers (the Core's: the polymers which meet `Λ`, as in (ii)); the Core's `X_sup = 1`. -/
theorem norm_polymerLog_addPotential_sub_le (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : P}
    (hl : l ∈ 𝓛) (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓
          (fun Z ↦ activity g G ((D.addPotential Wp).paramTerm K m c O l (a l)) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
      2 ^ 13 * PolymerGrid.C7 * Xsup * meanActivityConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ
        E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * (εW / εV) * Real.exp (-(κ * G.linSize X)) := by
  have hSW := hS.addPotential hD (hW.mono (hS.isActivitySetting hl).E₀_pos.le hεW')
    (by linarith) (add_halves εV)
  have h := hc.norm_polymerLog_restrict_addPotential_sub_le hS hA hP (O := fun _ ↦ O)
    (fun Z _ ↦ hO.isActivityOperatorsOn Z) hD hW hεW hεW' hθ hε hε' hl X
  simp only [hc.activity_activityRestrict_paramTerm_eq_activity hS hO hl,
    hc.activity_activityRestrict_paramTerm_eq_activity hSW hO hl] at h
  exact h

/-- **`prop:mean-integral`(v) for (iv), the terms of (ii)** (Core, "A higher rate"):
`norm_polymerLog_addPotential_sub_le` with `ε^{m♯}_H` (the bond exponent `393`) in the place of
`ε^m_H` and the rate `5/4 κ - κ₂` in the place of `κ`, under `2⁹ ε^{m♯}_H ≤ 1` and
`2¹¹ X_sup ε^{m♯}_H ≤ c₇ e^{-15/4 κ}`. -/
theorem norm_polymerLog_addPotential_sub_le_sharp (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 2 ^ 9 * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ 1)
    (hε' : 2 ^ 11 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (Cm * ηm ^ 2 * M ^ 4) t ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) {l : P}
    (hl : l ∈ 𝓛) (X : Finset G.Idx) :
    ‖Cubes.polymerLog 𝔓
          (fun Z ↦ activity g G ((D.addPotential Wp).paramTerm K m c O l (a l)) Z.1) X -
        Cubes.polymerLog 𝔓 (fun Z ↦ activity g G (D.paramTerm K m c O l (a l)) Z.1) X‖ ≤
      2 ^ 13 * PolymerGrid.C7 * Xsup * meanActivityConstant 393 ((G.side / g.side : ℕ) : ℝ) M κ
        E₀ εV cA (Cm * ηm ^ 2 * M ^ 4) t * (εW / εV) *
        Real.exp (-((5 / 4 * κ - PolymerGrid.kappa2) * G.linSize X)) := by
  have hSW := hS.addPotential hD (hW.mono (hS.isActivitySetting hl).E₀_pos.le hεW')
    (by linarith) (add_halves εV)
  have h := hc.norm_polymerLog_restrict_addPotential_sub_le_sharp hS hA hP (O := fun _ ↦ O)
    (fun Z _ ↦ hO.isActivityOperatorsOn Z) hD hW hεW hεW' hθ hε hε' hl X
  simp only [hc.activity_activityRestrict_paramTerm_eq_activity hS hO hl,
    hc.activity_activityRestrict_paramTerm_eq_activity hSW hO hl] at h
  exact h

end Background

end IsMeanTermConstants

end CoreLean.WilsonLoop
