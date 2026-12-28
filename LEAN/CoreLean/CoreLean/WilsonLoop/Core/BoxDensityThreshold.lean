module

public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.WLRegime

/-!
# The couplings at which the densities of the boxes are bounded — `prop:box-denominator`

By `prop:box-denominator` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) the normalisation
`𝒩^r_X` of the law of a box is positive and its density `w^r_X/𝒩^r_X` is bounded for couplings below
a number `γ₀`, which depends on the constants of the system, on the block size `M` and on `M₀`, and
not on the system, its order or the term.  This file names that property of a number `γ₀`, so that
it can be a clause on the numbers of a run, and derives it from the proposition.

The constants of an admissible system contain the bound `γ` of the couplings, which is chosen after
`γ₀`.  Since `γ` enters `def:admissible` only as a bound of the couplings, a number `γ₀` for some
`γ` serves for every smaller one.

## Main definitions

* `AdmissibleConstants.withGamma`: the constants with another bound `γ` of the couplings.
* `MinimiserConstants.IsBoxDensityThreshold`: below `γ₀` the normalisations of the boxes of an
  operation are positive and their densities have a common bound.
* `MinimiserConstants.HasBoxDensityThresholds`: there is such a number for every choice of the other
  constants, at given numbers of `thm:minimiser` and a block size `M_c`.

## Main statements

* `MinimiserConstants.eventually_hasBoxDensityThresholds`: so it is for the numbers of
  `thm:minimiser` beyond some thresholds and every large `M_c`, a corollary of `box_denominator`;
  `ZeroCouplingSetting.exists_eventually_hasBoxDensityThresholds`: at the settings of [WL].
* `MinimiserConstants.IsBoxDensityThreshold.withGamma`: it serves for every smaller `γ`.

## References

* Core, `prop:box-denominator`, `lem:r-term`, `eq:box-density`, `def:admissible`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The constants of an admissible system with another bound `γ` of the couplings** (Core,
`def:admissible`). -/
@[simps]
def AdmissibleConstants.withGamma (a : AdmissibleConstants) (γ : ℝ) (hγ : 0 < γ) :
    AdmissibleConstants :=
  { a with
    γ := γ
    γ_pos := hγ }

/-- The number `γ` enters Core `def:admissible` only as a bound of the reference couplings: a system
which is admissible for some `γ` is admissible for every other bound of its couplings. -/
theorem ParameterSystem.IsAdmissible.withGamma {a : AdmissibleConstants} {P : ParameterSystem}
    {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ) {γ : ℝ} (hγ : 0 < γ) (hle : ĝ P.k ≤ γ) :
    P.IsAdmissible (a.withGamma γ hγ) ĝ :=
  { h with ref_k_le_gamma := hle }

variable {r : ℝ} {L : ℕ}

/-- **Below the coupling `γ₀` the normalisations of the boxes of an operation are positive and their
densities bounded** (Core, `prop:box-denominator`, `lem:r-term`, `eq:box-density`), at the block
size `M`, the number `M₀` of the cut-off functions of the boxes and the smallness `s` of the box
measures: in the setting of the proposition (`Label.DenominatorNumbers`), for every system with the
constants `a` whose reference couplings are at most `γ₀`, every label, every isometry of every box
and every set `𝒳` of small and old components, the densities of their boxes have a common bound
(`Label.HasBoxDensityBound`), and `𝒩^r_X ≠ 0` at the fields at which the tests of the proposition do
not vanish (`Label.IsBoxTested`; "`𝒩^r_X > 0`", the hypothesis of `lem:r-integrals`).  The bound may
depend on the system, on the label and on `𝒳`; the number `γ₀` does not. -/
def MinimiserConstants.IsBoxDensityThreshold (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (M : ℕ) (M₀ s γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
    (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)), S.M = M → P.M₀ = M₀ →
    Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n →
    (∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X) →
      (∃ k, ℓ.HasBoxDensityBound P 𝔫 R s 𝒳 k) ∧
        ∀ X ∈ 𝒳, ∀ V, ℓ.IsBoxTested P X 𝔫 V → ℓ.boxNormaliser P X 𝔫 (R X) s V ≠ 0

/-- **The number `γ₀` serves for every smaller bound `γ` of the couplings**, although the regime of
the proposition names `γ` among the constants on which `γ₀` depends: the systems for a smaller `γ`
are systems for the larger one (`ParameterSystem.IsAdmissible.withGamma`). -/
theorem MinimiserConstants.IsBoxDensityThreshold.withGamma {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {a : AdmissibleConstants} {M : ℕ}
    {M₀ s γ₀ : ℝ} (h : K.IsBoxDensityThreshold hr hG eMc a M M₀ s γ₀) {γ : ℝ} (hγ : 0 < γ)
    (hle : γ ≤ a.γ) : K.IsBoxDensityThreshold hr hG eMc (a.withGamma γ hγ) M M₀ s γ₀ :=
  fun S ĝ 𝔫 n ℓ P R 𝒳 hM hM₀ hn h𝒳 ↦ h S ĝ 𝔫 n ℓ P R 𝒳 hM hM₀
    { hn with
      isAdmissible := hn.isAdmissible.withGamma a.γ_pos
        (hn.isAdmissible.ref_k_le_gamma.trans hle) } h𝒳

/-- **There are couplings below which the normalisations of the boxes are positive and their
densities bounded, for every choice of the other constants** (Core, `prop:box-denominator`,
`lem:r-term`, `eq:box-density`), at the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}`: for all numbers `c₉`, `B₈` of `prop:free-data` at which the critical small fields
form a closed set there are numbers `Mmin`, `ρmin` such that for every block size `M ≥ Mmin`, every
`M₀ > 0` and all constants `a` in the regime of the proposition some `γ₀ > 0` is a threshold for the
smallness `s = c₉ M^{-10}` (`IsBoxDensityThreshold`).  It holds for `K` beyond some thresholds and
every large `M_c` (`eventually_hasBoxDensityThresholds`). -/
def MinimiserConstants.HasBoxDensityThresholds (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) : Prop :=
  ∀ c₉ B₈ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsCriticalClosedConstants hr hG eMc c₉ →
    ∃ (Mmin : ℕ) (ρmin : ℕ → ℝ), ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
        K.IsBoxDensityThreshold hr hG eMc a M M₀ (c₉ * (M : ℝ)⁻¹ ^ 10) γ₀

/-- **The normalisations of the boxes of an operation are positive and their densities have a common
bound at small couplings** (Core, `prop:box-denominator`, `lem:r-term`, `eq:box-density`; a
corollary of `box_denominator`), for the numbers `K` of `thm:minimiser` beyond some thresholds
(`MinimiserConstants.orbitRegime`) and every block size `M_c` which is large in terms of `K`: the
positivity is that of the proposition, and the bound the largest of the numbers of
`exists_box_density_of_isFreeDataConstants` for the small and old components in `𝒳`.  The numbers
`Mmin`, `ρmin`, `γ₀` are those of the regime of the proposition
(`MinimiserConstants.HoldsInDenominatorRegime`). -/
theorem MinimiserConstants.eventually_hasBoxDensityThresholds [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, K.HasBoxDensityThresholds hr hG eMc := by
  filter_upwards [exists_box_density_of_isFreeDataConstants hr hG hL] with K h
  filter_upwards [h] with eMc h c₉ B₈ hc hcrit
  obtain ⟨Cd, Mmin, ρmin, h⟩ := h c₉ B₈ hc hcrit
  refine ⟨Mmin, ρmin, fun M hM M₀ hM₀ a ha ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h⟩ := h M hM M₀ hM₀ a ha
  refine ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P R 𝒳 hSM hP h𝔫 h𝒳 ↦ ?_⟩
  subst hSM
  have hd (X) (hX : X ∈ 𝒳) (V) (hV : ℓ.IsBoxTested P X 𝔫 V) :=
    (h S ĝ 𝔫 n ℓ P X V rfl hP
      { toDenominatorNumbers := h𝔫, toIsBoxTested := hV, isSmallOld := h𝒳 X hX }
        (R X)).toBoxDenominatorProperty
  obtain ⟨k, hk⟩ := (𝒳.image fun X ↦
    ℓ.boxDensityBound P X 𝔫 (R X) hG (Cd * (S.M : ℝ) ^ 5)).exists_le
  exact ⟨⟨k, fun X hX V hV ↦ (hd X hX V hV).boxDensity_le.trans (hk _ (mem_image_of_mem _ hX))⟩,
    fun X hX V hV ↦ (hd X hX V hV).boxNormaliser_ne_zero⟩

/-- **The thresholds of the densities of the boxes exist at the settings of the construction**
([WL] `app:constants`, stages 2 and 6; Core `prop:box-denominator`) for every block size `M_c`
beyond a function `f` of the log radius and the numbers of `thm:minimiser`. -/
theorem ZeroCouplingSetting.exists_eventually_hasBoxDensityThresholds (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc := by
  by_cases hL : 28 ≤ L
  · exact exists_eventually_of_orbitRegime fun _ hr ↦
      MinimiserConstants.eventually_hasBoxDensityThresholds hr _ hL
  · exact ⟨0, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩

end WilsonLoop

end CoreLean
