module

public import CoreLean.WilsonLoop.Proof.RunBackgroundPair

/-!
# The Cauchy radius of the step along the runs — [WL] `eq:cauchy-constants`

The Schwarz estimate of [WL] `prop:new-deviation` is made on the disc of radius
`c_an min(α_{0,n}, α_{1,n}) = min(3/4, c_F/(2 c_G)) 𝖺_n`, with the radius `𝖺_n` of the step
(`stepRadius`, `eq:step-radius`), the constant `c_F` of `eq:space-of-step` and the constant `c_G`
of `eq:complex-curvature`.  This file proves the inequalities which the estimate asks of this
radius, uniformly along the runs for small `γ`, and puts the background with its current in
`𝒮_n(U_n)` on every set of sites, in particular on the dependence set of an insertion.

## Main statements

* `cauchyFactor_mul_stepRadius`: the radius is `c_an min(α₀, α₁)` with `c_an` of
  `eq:cauchy-constants`.
* `cauchyRadius_pos`, `cauchyRadius_le`, `two_mul_mul_cauchyRadius_le`,
  `ten_mul_cauchyRadius_le`: its bounds against `𝖺`, and against the curvature bound `c_F 𝖺`.
* `PreCouplingConstants.eventually_stepRadius_le`: the radii `𝖺_n` of all tube settings, histories
  and orders are at most a fixed `δ > 0` for small `γ`.
* `PreCouplingConstants.eventually_ofCurrent_mem_stepNbhd`: the background pair lies in `𝒮_n(U_n)`
  on every set of sites.
* `PreCouplingConstants.eventually_mem_of_stepNbhd_subset`: the background pair and the trivial
  pair lie in every domain which contains the sets `𝒮_n(U)` about them.
* `PreCouplingConstants.eventually_cauchyRadius_and_mem_stepNbhd`: all these for the same `γ`.

## Implementation notes

* **The constant `c_G`.**  [WL] takes `c_G ≥ 1` with the properties (N1)–(N3).  The bound
  `10 R ≤ c_F 𝖺` needs `c_G ≥ 5`; the properties persist when `c_G` grows, so that `c_G` may be
  chosen with `c_G ≥ 5` before the construction.  For a general `c_G > 0` the bound is
  `2 c_G R ≤ c_F 𝖺` (`two_mul_mul_cauchyRadius_le`), the one used in [WL].
* **The cap `δ`** is any positive number fixed before `γ`, for the conditions
  `eq:background-gauge-conditions` of the minimiser: their right sides are constants.

## References

* [WL] `eq:step-radius`, `eq:space-of-step`, `eq:cauchy-constants`, `prop:new-deviation`,
  `eq:complex-curvature`, `sec:carried-complex`(b), `app:constants`.
-/

@[expose] public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The radius `min(3/4, c_F/(2 c_G)) 𝖺` -/

section Radius

variable {cf cF cG a : ℝ}

/-- **The Cauchy radius in terms of `c_an`** ([WL] `eq:cauchy-constants`):
`min(3/4, c_F/(2 c_G)) 𝖺 = c_an min(α₀, α₁)` with `c_an = ½ c_𝖿 min(3/4, c_F/(2 c_G))`. -/
theorem cauchyFactor_mul_stepRadius (cf cF cG α₀ α₁ : ℝ) :
    min (3 / 4) (cF / (2 * cG)) * stepRadius cf α₀ α₁ =
      cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ := by
  unfold stepRadius
  ring

/-- The Cauchy radius `min(3/4, c_F/(2 c_G)) 𝖺` is positive ([WL] `eq:cauchy-constants`). -/
theorem cauchyRadius_pos (hcF : 0 < cF) (hcG : 0 < cG) (ha : 0 < a) :
    0 < min (3 / 4) (cF / (2 * cG)) * a :=
  mul_pos (lt_min (by norm_num) (by positivity)) ha

/-- The Cauchy radius is at most the radius `𝖺` of the step ([WL] `eq:cauchy-constants`). -/
theorem cauchyRadius_le (ha : 0 ≤ a) : min (3 / 4) (cF / (2 * cG)) * a ≤ a :=
  mul_le_of_le_one_left ha ((min_le_left _ _).trans (by norm_num))

/-- **The curvature on the disc of the Cauchy radius** ([WL] `prop:new-deviation`, its proof):
`2 c_G R ≤ c_F 𝖺` for `R = min(3/4, c_F/(2 c_G)) 𝖺`. -/
theorem two_mul_mul_cauchyRadius_le (hcG : 0 < cG) (ha : 0 ≤ a) :
    2 * cG * (min (3 / 4) (cF / (2 * cG)) * a) ≤ cF * a := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ha
  rw [← le_div_iff₀' (by positivity)]
  exact min_le_right _ _

/-- For `c_G ≥ 5` the Cauchy radius satisfies `10 R ≤ c_F 𝖺` ([WL] `eq:cauchy-constants`). -/
theorem ten_mul_cauchyRadius_le (hcF : 0 < cF) (hcG : 5 ≤ cG) (ha : 0 < a) :
    10 * (min (3 / 4) (cF / (2 * cG)) * a) ≤ cF * a := by
  have hcG' : 0 < cG := by linarith
  refine le_trans ?_ (two_mul_mul_cauchyRadius_le hcG' ha.le)
  exact mul_le_mul_of_nonneg_right (by linarith) (cauchyRadius_pos hcF hcG' ha).le

end Radius

/-! ### Uniformity along the runs -/

namespace PreCouplingConstants

variable {L : ℕ} {cf cF δ : ℝ}

/-- **The radii of the steps are small for small `γ`** ([WL] `eq:step-radius`, `app:constants`,
stage 6): for `c_𝖿 ≥ 0` and `δ > 0` fixed before `γ`, `𝖺_n ≤ δ` for all tube settings of the
constants `C` at `γ`, all histories `x` and all orders `n`. -/
theorem eventually_stepRadius_le (C : PreCouplingConstants L) (hcf : 0 ≤ cf) (hδ : 0 < δ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (x : ℕ → ℝ) (n : ℕ),
      stepRadius cf ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) ≤ δ := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), cf / 2 * t ≤ δ :=
    (continuous_const_mul (cf / 2)).continuousAt.eventually (ge_mem_nhds (by simpa using hδ))
  filter_upwards [ParameterConstants.TubeSetting.eventually_couplingThreshold_ref
    C.Cα₀ C.q₀ hsmall] with γ h hγ S x n
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
    (h (C.toParameterConstants γ hγ) le_rfl S n)

variable {N : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The background with its current lies in `𝒮_n(U_n)` on every set of sites** ([WL]
`sec:carried-complex`(b), `eq:space-of-step`): the restriction to `X` of the pair on the torus
(`ParameterConstants.ChainRunSetting.exists_ofCurrent_mem_stepNbhd`), for small `γ` uniformly in
the run, the field and `X`.  In `prop:new-deviation` `X` is the dependence set of the insertion. -/
theorem eventually_ofCurrent_mem_stepNbhd (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (hcf : 0 < cf) (hcF : 0 < cF)
    (β : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields → ∀ (hG : G.LieInput) (X : Finset (Site Z.scales.size)),
        PairOn.ofCurrent (Z.scales.spacing 0) hG X z.backgroundConfig ∈
          stepNbhd G Z.scales β cF z.n
            (stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
              ((Z.setting.parameterSystem Z.run.x).α₁ z.n))
            z.backgroundConfig X := by
  filter_upwards [ParameterConstants.ChainRunSetting.exists_ofCurrent_mem_stepNbhd
    C hC P eMc O Hc hcf hcF β] with γ h hγ Z z hz hG X
  exact PairOn.restrict_mem_stepNbhd (h hγ Z z hz hG) (subset_univ X)

/-- **Both base points of the Schwarz estimates lie in a domain which contains the sets `𝒮_n(U)`
about them** ([WL] `def:dressed-loop`(iii), `prop:new-deviation`): for small `γ`, a set `D` of pairs
on `X` which contains `𝒮_n(1)|_X` contains the trivial pair, and on a term without large-field
regions one which contains `𝒮_n(U_n)|_X` contains the background with its current. -/
theorem eventually_mem_of_stepNbhd_subset (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (hcf : 0 < cf) (hcF : 0 < cF)
    (β : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField)
      (a : ℝ),
      a = stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
        ((Z.setting.parameterSystem Z.run.x).α₁ z.n) →
      ∀ (X : Finset (Site Z.scales.size)) (D : Set (PairOn N X)),
        (stepNbhd G Z.scales β cF z.n a 1 X ⊆ D → PairOn.trivial ∈ D) ∧
        (z.term.label.NoLargeFields → ∀ hG : G.LieInput,
          stepNbhd G Z.scales β cF z.n a z.backgroundConfig X ⊆ D →
            PairOn.ofCurrent (Z.scales.spacing 0) hG X z.backgroundConfig ∈ D) := by
  filter_upwards [C.eventually_ofCurrent_mem_stepNbhd hC P eMc O Hc hcf hcF β]
    with γ hmem hγ Z z a ha X D
  have ha₀ : 0 < a := ha ▸ stepRadius_pos hcf
    ((Z.setting.parameterSystem Z.run.x).α₀_pos z.n z.n_le)
    ((Z.setting.parameterSystem Z.run.x).α₁_pos z.n z.n_le)
  exact ⟨fun h ↦ h (trivial_mem_stepNbhd ha₀ hcF), fun hz hG h ↦ h (ha ▸ hmem hγ Z z hz hG X)⟩

/-- **The Cauchy radius and the background pair, uniformly along the runs** ([WL]
`eq:cauchy-constants`, `prop:new-deviation`, `sec:carried-complex`(b)): for constants
`c_𝖿, c_F, δ > 0`, `c_G ≥ 5` and `β` fixed before `γ`, for all small `γ`, at every field of the
support of a term of a chain run of the constants `C` at `γ`, the radius
`R = min(3/4, c_F/(2 c_G)) 𝖺` with `𝖺 = 𝖺_n` (`eq:step-radius`) satisfies

`0 < R ≤ 𝖺`, `R ≤ 1/512`, `10 R ≤ c_F 𝖺` and `R ≤ δ`,

and on a term without large-field regions the background with its current lies in `𝒮_n(U_n)` on
every set `X` of sites (`eq:space-of-step`).  The bounds of `R` hold on all terms.  The cap `δ`
serves the conditions `eq:background-gauge-conditions` of the minimiser. -/
theorem eventually_cauchyRadius_and_mem_stepNbhd (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (cf cF cG β δ : ℝ)
    (hC : C.toConstructionExponents.IsStageZero) (hcf : 0 < cf) (hcF : 0 < cF) (hcG : 5 ≤ cG)
    (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField)
      (a R : ℝ),
      a = stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
        ((Z.setting.parameterSystem Z.run.x).α₁ z.n) →
      R = min (3 / 4) (cF / (2 * cG)) * a →
      0 < R ∧ R ≤ a ∧ R ≤ 1 / 512 ∧ 10 * R ≤ cF * a ∧ R ≤ δ ∧
        (z.term.label.NoLargeFields → ∀ (hG : G.LieInput) (X : Finset (Site Z.scales.size)),
          PairOn.ofCurrent (Z.scales.spacing 0) hG X z.backgroundConfig ∈
            stepNbhd G Z.scales β cF z.n a z.backgroundConfig X) := by
  filter_upwards [C.eventually_stepRadius_le hcf.le (lt_min (by norm_num : (0 : ℝ) < 1 / 512) hδ),
    C.eventually_ofCurrent_mem_stepNbhd hC P eMc O Hc hcf hcF β] with γ hsmall hmem hγ Z z a R ha hR
  have ha₀ : 0 < a := ha ▸ stepRadius_pos hcf
    ((Z.setting.parameterSystem Z.run.x).α₀_pos z.n z.n_le)
    ((Z.setting.parameterSystem Z.run.x).α₁_pos z.n z.n_le)
  have haδ : a ≤ min (1 / 512) δ := ha ▸ hsmall hγ Z.setting Z.run.x z.n
  have hRa : R ≤ a := hR ▸ cauchyRadius_le ha₀.le
  exact ⟨hR ▸ cauchyRadius_pos hcF (by linarith) ha₀, hRa,
    hRa.trans (haδ.trans (min_le_left _ _)), hR ▸ ten_mul_cauchyRadius_le hcF hcG ha₀,
    hRa.trans (haδ.trans (min_le_right _ _)), fun hz hG X ↦ ha ▸ hmem hγ Z z hz hG X⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
