module

public import CoreLean.WilsonLoop.Core.BoxDenominatorIntegral
public import CoreLean.WilsonLoop.Core.BoxExpansionExists
public import CoreLean.WilsonLoop.Core.BoxSlice
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityLog

/-!
# The denominator of the operation: `prop:box-denominator` and the density of the box

The normalisation `𝒩^r_X` of the measures of the box is, by `prop:box-denominator` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:box-denominator`),
`log 𝒩^r_X = -A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) - I`,
with a function `I` of the outer field which is bounded by `C₁₄ M⁵`: a Gaussian integral in the
variables `V_n (V^r_Λ)⁻¹` on the bonds of the box off the gauge tree.  With it the densities of
`ν̄^r_X` and `ν^r_X` with respect to the Haar measures take the explicit form `eq:box-density` of
`lem:r-term`.

`Core.BoxDenominatorDefs` defines `I` by this equation (`Label.boxRemainder`). The equation and
the exponential form of the density hold wherever `𝒩^r_X ≠ 0`, and the content of the proposition is
the positivity of `𝒩^r_X` and the bound of `I` (`box_denominator`, reduced to `box_chart_integral`).

## Main definitions

* `CoreLean.WilsonLoop.Label.boxDensityCutoff`: `k^r_X`, the product of the cut-offs of the weight,
  read in the gauge in which the field equals `1` on `G_r`.
* `CoreLean.WilsonLoop.Label.boxExpDensity`: the exponential form `eq:box-density` of the density.

## Main statements

* `CoreLean.WilsonLoop.Label.boxWeightAction_smul`: the action `A(ζ_X, U_{n,X}(V))` is gauge
  invariant.
* `CoreLean.WilsonLoop.Label.boxDensity_glue_eq_boxExpDensity`: `boxDensity` in the form
  `eq:box-density`, where `𝒩^r_X ≠ 0`; the measures are in `Core/RTerm.lean`.
* `CoreLean.WilsonLoop.MinimiserConstants.isBoxDenominatorConstants_of_boxChartIntegral`
  reduces the proposition to positivity and a logarithmic bound on the rescaled integral.
* `CoreLean.WilsonLoop.box_chart_integral`: the estimate of the integral, from the expansion of the
  exponent (`MinimiserConstants.eventually_exists_box_expansion`).
* `CoreLean.WilsonLoop.box_denominator`: `prop:box-denominator`, the positivity of `𝒩^r_X` and the
  bound of `I^r_X`, by the preceding reduction.

## Implementation notes

* **`I^r_X` by the equation.**  `log_boxNormaliser_eq` holds by the definition of `boxRemainder` and
  says nothing on its size.  Where `𝒩^r_X = 0` the logarithm is the junk value `0`, and the
  statements on the densities assume `𝒩^r_X ≠ 0`, as `lem:r-term` does.
* **The holomorphic extension** of `I` to the averages of the pairs of `𝔘^c_n(X; α_{0,n}, α_{1,n})`,
  with `|Im I| ≤ π/3`, the last clause of `prop:box-denominator`, is `box_denominator_extension` in
  `Core/BoxDenominatorExtension.lean`.  `eq:box-density` does not use it.
* **Where `V^r_Λ` does not exist** (`CubeTestParams.HasBoxBackground` fails) `w^r_X = 0`, so that
  `𝒩^r_X = 0` (`Label.hasBoxBackground_of_boxNormaliser_ne_zero`), and `boxBackgroundAt` is its junk
  value, the field itself.  `log_boxNormaliser_eq` holds there too, but it is the formula of the
  Core only where `V^r_Λ` exists.
* **The choice of `γ₀`.** Once `M`, `M₀` and `a` are fixed, take the minimum of the bound `γ`
  for the integral estimate, the bound `δ` from `AdmissibleConstants.exists_box_chart_radius`
  at the chart radius `r_G`, and `AdmissibleConstants.boxCouplingBound` for `L`, `M` and `c₁₀`.
  Then the cut-offs lie in the chart and `R_n ≥ 7` and `eq:box-smallness` hold at every order
  by `lem:last-tests-conditions`.

## References

* Core, `prop:box-denominator`, `eq:box-denominator`, `lem:r-term`, `eq:box-density`,
  `def:box-weight`, `prop:box-background`, `lem:last-tests-conditions`, `lem:haar-density`,
  `def:admissible`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

section Remainder

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The product `k^r_X` of the cut-offs** (Core, `eq:box-density`): the product of the cut-offs
`χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (`boxWeightCutoff`), read in the gauge in which the
field equals `1` on `G_r` (`boxGauge`), and `0` where the weight is not defined there, as in
`eq:box-weight` (`boxWeightCutoffOn`). -/
def boxDensityCutoff (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeightCutoffOn P X 𝔫 R s (ℓ.boxGauge P X R V • V)

/-- **The exponential form `eq:box-density` of the density** (Core, `lem:r-term`) at the outer field
`V` and the field `W` (`W = V` off the bonds with an end in `Λ_X`):
`k^r_X exp(-A(ζ_X, U_{n,X}(W))/g_n² + A(ζ_X, U^r_0)/g_n²
  + #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) + I^r_X)`,
with `U^r_0 = U_{n,X}(V^r_Λ)` and `I^r_X` at `V`. -/
def boxExpDensity (hG : G.LieInput) (V W : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxDensityCutoff P X 𝔫 R s W * Real.exp (
    -ℓ.boxWeightAction X 𝔫 W / 𝔫.g n ^ 2
      + ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
      + ℓ.boxGaussianLog P X 𝔫 R hG
      + ℓ.boxRemainder P X 𝔫 R s hG V)

variable {ℓ P X 𝔫 R s}

/-- `k^r_X ≥ 0`. -/
theorem boxDensityCutoff_nonneg (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxDensityCutoff P X 𝔫 R s V :=
  (boxWeightCutoffOn_mem_Icc _).1

/-- `k^r_X ≤ 1`. -/
theorem boxDensityCutoff_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxDensityCutoff P X 𝔫 R s V ≤ 1 :=
  (boxWeightCutoffOn_mem_Icc _).2

/-- The weight in the gauge of `G_r` is `k^r_X exp(-A(ζ_X, U_{n,X})/g_n²)`. -/
theorem boxWeight_boxGauge_smul (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s (ℓ.boxGauge P X R V • V) = ℓ.boxDensityCutoff P X 𝔫 R s V *
      Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxGauge P X R V • V) / 𝔫.g n ^ 2) :=
  rfl

end Remainder

/-! ### The gauge invariance of the action of the weight -/

section Setting

variable {ℓ} [NeZero N] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G}

/-- **The action `A(ζ_X, U_{n,X}(V))` of the weight is gauge invariant** in `V` (Core,
`lem:action`(ii) with `lem:problem-covariance`), in the setting of `thm:minimiser`: `ζ_X` vanishes
at the plaquettes not in `X`, and at those in `X` the plaquettes of `U_{n,X}` are gauge
invariant. -/
theorem boxWeightAction_smul {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)) :
    ℓ.boxWeightAction X 𝔫 (u • V) = ℓ.boxWeightAction X 𝔫 V := by
  have H := hS.minimiserHyp_freeSeq ℓ.ord_le ((C.pi n ℓ.ord_le).isUnion_unionSites X)
  have key (p : Site C.size × Fin 4 × Fin 4) : ℓ.boxActionWeight X p * (1 / 2 * (plaqDev
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (u • V)).extend 1) p : ℝ) ^ 2) =
      ℓ.boxActionWeight X p * (1 / 2 * (plaqDev
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          V).extend 1) p : ℝ) ^ 2) := by
    by_cases hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X
    · rw [CubeTestParams.plaqDev_freeMinimiser_smul H.toMinimiserUniquenessHyp u V hp]
    · obtain ⟨c, hc, hcX⟩ := not_subset.1 hp
      rw [boxActionWeight_eq_zero_of_dinf_le hc hcX
          (by simp only [Blocks.dinf_self, Nat.cast_zero]; positivity),
        zero_mul, zero_mul]
  simp only [boxWeightAction_eq, key]

/-- **The density `w^r_X(V^{u_V})/𝒩^r_X` in the exponential form** `eq:box-density` (Core,
`lem:r-term`), where `𝒩^r_X ≠ 0`, in the setting of `thm:minimiser`: `𝒩^r_X` is written by
`eq:box-denominator` (`log_boxNormaliser_eq`), and the action is read at the field itself, being
gauge invariant (`boxWeightAction_smul`). -/
theorem boxDensity_glue_eq_boxExpDensity {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)} (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V) =
      ℓ.boxExpDensity P X 𝔫 R s hG V (GField.glue _ v V) := by
  rw [boxDensity, boxNormaliser_glue, boxWeight_boxGauge_smul, boxWeightAction_smul hS,
    boxExpDensity, mul_div_assoc, toReal_boxNormaliser_eq_exp hG hN, ← Real.exp_sub]
  congr 2
  ring

end Setting

end Label

/-! ### `prop:box-denominator` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ}

/-- **Reduction of `prop:box-denominator` to the rescaled integral in its full regime.**
Shrink the coupling bound for the integral estimate to ensure both the existence
of the background and coverage of the cut-offs by the chart. -/
theorem isBoxDenominatorConstants_of_boxChartIntegral
    {c₉ B₈ c₁₀ C₁₄ Cd : ℝ} {Mmin : ℕ} {ρmin : ℕ → ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hJ : K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
      0 < ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V ∧
        |Real.log (ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V)| ≤
          Cd * (S.M : ℝ) ^ 5) :
    K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin := by
  constructor
  intro M hM M₀ hM₀ a ha
  obtain ⟨γ, hγ, hbound⟩ := hJ M hM M₀ hM₀ a ha
  obtain ⟨rG, hrG, hcover⟩ := hr.exists_chart_radius hG
  obtain ⟨δ, hδ, hchart⟩ := a.exists_box_chart_radius hM₀ hrG
  refine ⟨min γ (min δ (a.boxCouplingBound L M c₁₀)),
    lt_min hγ (lt_min hδ (a.boxCouplingBound_pos _ _ _)), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM hP h R
  have hbg := h.hasBoxBackground hb (by
    rw [show S.L = L from h.minimiserSetting.L_eq, hSM]
    exact (min_le_right _ _).trans (min_le_right _ _)) R
  have hρ := hchart h.isAdmissible h.κs_le
    (h.ref_le.trans ((min_le_right _ _).trans (min_le_left _ _))) n ℓ.ord_le
  rw [← hP] at hρ
  exact (h.boxDenominatorProperty_iff hbg (hcover.coversLogBall.mono hρ) _).mpr
    (hbound S ĝ 𝔫 n ℓ P X V hSM hP (h.mono (min_le_left _ _)) R)

end MinimiserConstants

/-- **The integral of Core `prop:box-denominator`**. The rescaled integral `𝒥₀`, before
“The exponent”, is positive and satisfies `|log 𝒥₀| ≤ Cd M⁵`, for the numbers `K` of `thm:minimiser`
beyond some thresholds and `M_c` large in terms of `K`.

This is the Core's reformulation `I = -log 𝒥`, equivalent to the real conclusion of the
proposition by `Label.DenominatorHyp.boxDenominatorProperty_iff`. In either direction,
after fixing `M`, `M₀` and the admissibility constants, decrease the coupling bound to
ensure the background exists and the chart covers the cut-offs. This leaves `Cd`,
`Mmin` and `ρmin` unchanged. -/
theorem box_chart_integral {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.HoldsInDenominatorRegime hr hG eMc Mmin ρmin fun S 𝔫 _ ℓ P X V R ↦
          0 < ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V ∧
            |Real.log (ℓ.boxChartIntegral P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V)| ≤
              Cd * (S.M : ℝ) ^ 5 := by
  filter_upwards [MinimiserConstants.eventually_exists_box_expansion hr hG hL,
    MinimiserConstants.eventually_isMinimalOrbit] with K hE hK
  filter_upwards [hE, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hE hMc c₉ B₈ hc
  obtain ⟨E, hE⟩ := hE c₉ B₈ hc
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  obtain ⟨Cσ, hCσ, rσ, hrσ, hσ⟩ := exists_abs_sum_log_haarDensity_div_le hG
  obtain ⟨Mmin, ρmin, hMmin, hnum⟩ := E.exists_integralConditions (NeZero.pos N)
    (Module.finrank ℝ (GaugeGroup.LieSpace hG)) hCσ.le hrσ
  have hB₈ : 0 < B₈ := one_pos.trans_le hc.one_le
  refine ⟨1, Mmin, ρmin, fun M hM M₀ hM₀ a ha ↦ ?_⟩
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hMmin.trans_le hM
  obtain ⟨γ₁, hγ₁, h₁⟩ := hE M M.zero_le M₀ hM₀ a (ha.imp_right fun h ↦
    ⟨h.1, (mul_pos hM₀ a.A₀_pos).le⟩)
  obtain ⟨γ₂, hγ₂, h₂⟩ := hnum M hM M₀ hM₀ a ha
  obtain ⟨γ₃, hγ₃, h₃⟩ := a.exists_box_plaquette_bound M hB₈.le hM₀
    (mul_pos hc.pos (pow_pos (inv_pos.2 hM') 10))
  let γ₄ := min (a.boxCouplingBound L M c₁₀) (a.boxCouplingBound L M (c₉ / (5 * B₈)))
  have hγ₄ : 0 < γ₄ := lt_min (a.boxCouplingBound_pos _ _ _) (a.boxCouplingBound_pos _ _ _)
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM hP h R
  obtain ⟨⟨hg₁, hg₂⟩, hg₃, hg₄⟩ := le_min_iff.1 h.ref_le |>.imp le_min_iff.1 le_min_iff.1
  obtain ⟨hg₅, hg₆⟩ := le_min_iff.1 hg₄
  obtain ⟨Φ, Ψ, hΦ⟩ := h₁ S ĝ 𝔫 n ℓ P X V hSM hP
    (h.mono ((min_le_left _ _).trans (min_le_left _ _))) R
  have hD := hSM ▸ h.isSmallOld.card_boxFreeBonds_le R
  have hn := h₂ h.isAdmissible hSM h.κs_le hg₂ n ℓ.ord_le _ hD
  have hp := h₃ h.isAdmissible hSM h.κs_le hg₃ n ℓ.ord_le
  have hSL : S.L = L := h.minimiserSetting.L_eq
  subst hSL hSM hP
  have hs := h.isAdmissible.box_smallness hb.pos hg₅ ℓ.ord_le
  obtain ⟨Ve, he, hVe⟩ := (h.box_background_of_isBoxSmall hb hs).1
  have hf := h.freeDataProperty_of_isBoxSmall hc (h.isAdmissible.box_smallness
    (div_pos hc.pos (by positivity)) hg₆ ℓ.ord_le) he hVe
  have hε := S.ε_pos n ℓ.ord_le
  have hM₁ : 1 ≤ 1600 * (S.M : ℝ) := by
    have : (1 : ℝ) ≤ S.M := by exact_mod_cast hMmin.trans_le hM
    linarith
  have hbound := hΦ.boxChartIntegral_pos_and_abs_log_le
    (h.hasBoxBackground_of_isBoxSmall hb hs R) hf
    (c := P.M₀ * S.ε n) (by rw [h.ε_eq, ENNReal.toReal_ofReal hε.le]) h.g_eq.symm
    (mul_pos hM₀ hε) (h.isAdmissible.coupling_pos ℓ.ord_le) (h.κs_eq ▸ S.κs_pos)
    (h.κs_eq ▸ h.κs_le.trans (by norm_num)) (by rw [h.κs_eq]; exact hp)
    (E.C₀_mul_exp_le _ _) hn.size_add_radius_le (by positivity) hn.four_mul_cutoff_le
    hn.two_mul_cutoff_lt
    (fun B hB ↦ (hσ hn.cutoff_le B hB).trans_eq (by rw [Fintype.card_coe])) hn.error_le hn.tail_le
  exact ⟨hbound.1, hbound.2.trans (by rw [one_mul]; exact hn.cost_le)⟩

/-- **`prop:box-denominator`** (Core, the denominator): the positivity of `𝒩^r_X` and the bound
`‖I‖ ≤ C₁₄ M⁵` of the function `I` of `eq:box-denominator` (`Label.log_boxNormaliser_eq`).  Let `K`
be numbers of `thm:minimiser` beyond some thresholds (`MinimiserConstants.orbitRegime`), `M_c` a
block size of the minimal sequences which is large in terms of `K`, and `c₉`, `B₈` numbers of
`prop:free-data` for them.  There are numbers of the proposition
(`MinimiserConstants.IsBoxDenominatorConstants`).

The Core has one number `C₁₄` for this bound and for `prop:box-general`; its bounds there increase
with `C₁₄`, so the larger of the two serves both.  The holomorphic extension of `I`, the last clause
of the proposition, is `box_denominator_extension`, with the same number. -/
theorem box_denominator {r : ℝ} [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ (Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ),
        K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin := by
  -- The remainder in `eq:box-denominator` depends only on the outer field.
  have _ := @Label.DenominatorHyp.boxRemainder_glue
  filter_upwards [box_chart_integral hr hG hL, MinimiserConstants.eventually_isMinimalOrbit]
    with K hJ hK
  filter_upwards [hJ, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc hJ hMc c₉ B₈ hc
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc hc
  obtain ⟨Cd, Mmin, ρmin, hJ⟩ := hJ c₉ B₈ hc
  exact ⟨Cd, Mmin, ρmin, MinimiserConstants.isBoxDenominatorConstants_of_boxChartIntegral hb hJ⟩

end WilsonLoop

end CoreLean
