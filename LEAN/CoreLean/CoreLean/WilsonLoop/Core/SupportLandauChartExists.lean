module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.SupportLandauChart
public import CoreLean.WilsonLoop.Core.SupportedMinimiserFamily

/-!
# The chart of the moved minimiser on a support exists

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for upstream's
sequences: at a minimal configuration on a support the moved minimiser of upstream is a chart
`IsSupportLandauChart`, with one radius `a₅` of uniqueness and one constant for all sequences.

## Main statements

* `CoreLean.RetainedVariational.exists_innerLandauChart_of_grid`: on the grid of `thm:support` the
  background field of an inner domain is its only small Landau critical field, with a uniform `a₅`.
* `CoreLean.RetainedVariational.exists_isSupportLandauChart`: the charts exist, for every cutoff
  `a ≤ a^v_0` of the minimal configurations.

## Implementation notes

Upstream's `RetainedSupportInnerCovariance` has these properties of the inner chart with a radius
`a₅` which may depend on the sequence.  The uniqueness does not depend on the choice of the
reconstruction, so we take it from the critical configurations on the same grid
(`RetainedSupportedCriticalBackgroundOnGrid`), where `a₅` is one number.

## References

* Core, `lem:support-moved-minimiser`, `thm:support`, `thm:critical`(ii), `lem:nested-dirichlet`,
  `thm:minimiser`(i), (ii).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet SFBounds LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The property persists at smaller radii. -/
theorem IsInnerLandauChart.mono (hG : G.LieInput) (a₅ : ℝ) (T Ω U V₀ D F₀) {r r' : ℝ} (hr : r' ≤ r)
    (h : IsInnerLandauChart hG a₅ T Ω U V₀ D F₀ r) : IsInnerLandauChart hG a₅ T Ω U V₀ D F₀ r' :=
  ⟨fun B hB ↦ h.1 B (hB.trans_le hr), h.2⟩

/-- **The Landau critical fields of upstream's conclusion are unique** (Core, `thm:critical`(ii)):
two Landau critical fields for the same rows with norms at most `a₅` are equal. -/
theorem LandauCriticalFieldOn.eq_of_conclusion {S : SeqDom} {Ω : Set (Tor (ellT S.L S.mT))}
    {V₀ : LBond S → Matˣ} {U : Config N (SequenceAverages.N0 S)} {D F₀ F₁} {α a₅ B₅ : ℝ}
    {B : LBond S → Mat} {A A' : Form1 N (SequenceAverages.N0 S)}
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α a₅ B₅)
    (h : LandauCriticalFieldOn S hG Ω V₀ U B A) (h' : LandauCriticalFieldOn S hG Ω V₀ U B A')
    (hA : landauFieldNorm U (fun _ ↦ 1) A ≤ a₅) (hA' : landauFieldNorm U (fun _ ↦ 1) A' ≤ a₅) :
    A = A' :=
  (h.eq_retainedSupportedComparisonSolution hd hA).trans
    (h'.eq_retainedSupportedComparisonSolution hd hA').symm

/-- **The background field of an inner domain is its only small Landau critical field** (Core,
`thm:critical`(ii), `thm:support`), on the grid of the critical configurations. -/
theorem exists_innerLandauChart_of_grid {L m₁ R₁ : ℕ} {βb : ℝ} (hR₁ : 2 * L ≤ R₁)
    (hcritical : RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ (β := βb))
    (hmoved : RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb) :
    ∃ a₅ : ℝ, 0 < a₅ ∧ RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb
      (IsInnerLandauChart hG a₅) := by
  obtain ⟨P, ρ', c, BBox', θ, Bd, c₅, κ, κ', a₄, a₅, B₅, t', -, -, hc, -, -, -, -, -, -, -, -, -,
    ha₅, -, -, hbg⟩ := hcritical
  obtain ⟨a, ε₀, r, t, δ, B₆, B₆', ϱ, δMax, ha, hε₀, hr, ht, hδ, hδMax, hB₆, hB₆', hmv⟩ :=
    hmoved.toCovariance
  let q := retainedPlaquetteCoefficient L R₁ BBox'
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  let α := min a (min c (a₅ / (((L : ℝ) ^ m₁ + 1) * q)))
  have hα : 0 < α := lt_min ha (lt_min hc (by positivity))
  have hα₅ : ((L : ℝ) ^ m₁ + 1) * (q * α) ≤ a₅ := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a₅, ha₅, α, ε₀, r, t, δ, B₆, B₆', max ϱ ρ', δMax, hα, hε₀, hr, ht, hδ, hδMax, hB₆, hB₆',
    ?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hW hΩ hΩW hWc hΩc hgrid hWZ hZ U V₀ ε hε hε' hU hB
    hV₀ hV₀r V Wf hVdata hVr hcrit
  have hsep : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  obtain ⟨D, F, hchart, hphase, hrows, -⟩ := hmv S hSL hSM hSR ((le_max_left _ _).trans hSep) hTor
    hLarge W Ω Z hW hΩ hΩW hWc hΩc hgrid hWZ hZ U V₀ ε hε hε' hU
    (plaquette_base_bounds_mono hG Z U (min_le_left _ _) hB) hV₀ hV₀r hVdata hVr hcrit
  obtain ⟨_, _, _, -, hconcl, -⟩ := (hbg S hSL hSM ((le_max_right _ _).trans hSep) hTor hLarge Ω hΩ
    hΩc hgrid Z hZ U α hα.le ((min_le_right _ _).trans (min_le_left _ _)) (fun i x _ ↦ hU i x) hB
    hα₅).reconstructions
  refine ⟨D, F, hchart, fun B hB hBl ↦ ?_, fun B A A' hA hA' ↦ hA.eq_of_conclusion hconcl hA'⟩
  obtain ⟨hpi, hL, hl, hcr⟩ := hphase B hB hBl
  exact ⟨hpi, hl, hL, (retained_support_critical_iff S hG _ hΩc hsep _).1 hcr, hrows B hB hBl⟩

/-- The inner domain of the torus is the torus. -/
theorem retainedSupportInner_univ (S : SeqDom) (m R₁ : ℕ) :
    retainedSupportInner S m R₁ univ = univ :=
  eq_univ_of_forall fun x ↦
    let ⟨c, hc, hx⟩ := cells_cover (mul_pos (pow_pos (Nat.cast_pos.2 S.Lpos) m) (a0_pos S)) x
    mem_iUnion₂.2 ⟨c, ⟨hc, subset_univ _, fun _ _ y hy ↦ (hy (mem_univ y)).elim⟩, hx⟩

/-- **The moved minimiser for another cutoff** (Core `thm:minimiser`(i), (ii)) on a smaller
polydisc, where the minimal configurations of the moved data for the first cutoff are minimal for
the second. -/
theorem RetainedSupportMovedMinimiserAt.of_cutoff {S : SeqDom}
    {W : Set (Site (SequenceAverages.N0 S))} {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
    {U : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → Matˣ} {D F₀} {r r' a a' C : ℝ}
    (h : RetainedSupportMovedMinimiserAt (S := S) hG W Ω hΩ U V₀ D F₀ r a C) (hr : r' ≤ r)
    (ha : ∀ B : LBond S → Mat, ‖B‖ < r' → (∀ c, B c ∈ G.lie) → ∀ X,
      SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B) X →
        SupportedMinimalField S hG W a' (retainedBackgroundMovedData V₀ B) X) :
    RetainedSupportMovedMinimiserAt (S := S) hG W Ω hΩ U V₀ D F₀ r' a' C := by
  refine ⟨h.1, h.2.1, fun B hB hBl ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h.2.2 B (hB.trans_le hr) hBl
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun hBr ↦
    ⟨(h₉ hBr).1, (h₉ hBr).2.1, (h₉ hBr).2.2.1, ha B hB hBr _ (h₉ hBr).2.2.2⟩, h₁₀⟩

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The charts of the moved minimiser exist** (Core, `lem:support-moved-minimiser`,
`thm:support`): there are numbers which depend on `G` and `L` only, among them the constant `C` of
`eq:support-moved-bounds` and the radius `a₅` of uniqueness, such that for every cutoff `a ≤ a₀` of
the minimal configurations there are a constant `ε₁` of regularity and a radius `r` with the
following property.  On every support `W`, at every minimal configuration in the class `𝔘_W(a)` of
data regular with `ε₁`, the moved minimiser on the polydisc `‖B‖_∞ < r` is a chart
`IsSupportLandauChart` with the constants `C` and `a₅`.  A support which contains all the sites is
to be the torus. -/
theorem exists_isSupportLandauChart (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m₁ R₁ R₂ : ℕ) (ϱ a₀ C a₅ : ℝ), 2 ≤ m₁ ∧ 0 < a₀ ∧ 0 ≤ C ∧ 0 < a₅ ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ ε₁ > 0, ∃ r > 0, ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
        S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
        (S.ef ⁻¹' W = univ → W = univ) →
      let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
      let Ω : Set (Tor (ellT T.L T.mT)) := retainedSupportInner S m₁ R₁ W
      let Wf := T.ef ⁻¹' W
      ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N), (∀ c, V₀ c ∈ G.carrier) →
        SupportedRegularData T Wf V₀ ε₁ → SupportedMinimalField T hG Wf a V₀ U₀ →
        ∃ hΩ D F₀,
          IsSupportLandauChart T hG W Ω hΩ V₀ (supportedConfigValue T Wf U₀) D F₀ r a C a₅ := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  swap
  · exact ⟨2, 0, 0, 0, 1, 0, 1, le_rfl, one_pos, le_rfl, one_pos, fun _ _ _ ↦
      ⟨1, one_pos, 1, one_pos, fun S hS ↦ (hR ⟨S, hS⟩).elim⟩⟩
  obtain ⟨R, rfl⟩ := hR
  have hGc := G.isClosed_mats
  have hconn := G.isConnected_carrier
  obtain ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, -, hm₂, hR₁, hR₁₂, hgeom, haV0, haV1, hB₃, -,
    -, -, hcritical, h⟩ := exists_retainedVariationalProblemOnSupportAt_with_grid R hG hGc hconn
      (βb := 3 / 4) (by norm_num) (by norm_num) 2
  obtain ⟨a₅, ha₅, hgrid⟩ := exists_innerLandauChart_of_grid (by omega) hcritical
    (retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
      R hG hGc hconn hm₂ hR₁ hcritical)
  obtain ⟨Cd, Cd', δMax, hCd, hCd', aC₀, r₀, C, B₆, B₆', δ, ϱ, haC, -, hr₀, hB₆, -, hB₆C, -, -,
    H⟩ := h.exists_closedChart_of_grid hGc hconn hL hm₂ hR₁₂ hgeom haV0 haV1 hB₃ _
      (IsInnerLandauChart.mono hG a₅) hgrid
  obtain ⟨c, hc, hRsD⟩ := exists_RsD_eq_of_fieldBounds hG hGc hconn hL
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hR₂ : 2 * R.L ≤ R₂ := by omega
  refine ⟨m₁, R₁, R₂, ϱ, min aV0 (c / (R.L : ℝ) ^ 2), C, a₅, hm₂, lt_min haV0 (by positivity),
    hB₆.trans hB₆C, ha₅, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨ε₂, hε₂, Hcut⟩ := h.exists_cutoff_radius hL hR₂ (one_pos.trans_le hB₃) haV1 ha
    (ha₀.trans (min_le_left _ _))
  have hCd₀ : 0 < Cd' := by linarith
  have hCd₁ : 1 ≤ Cd' := by linarith
  let ε₁ := min aC₀ ε₂ / Cd'
  have hε₁ : 0 < ε₁ := div_pos (lt_min haC hε₂) hCd₀
  have he : Cd' * ε₁ = min aC₀ ε₂ := mul_div_cancel₀ _ hCd₀.ne'
  have hle : ε₁ ≤ ε₂ := (le_mul_of_one_le_left hε₁.le hCd₁).trans (he.le.trans (min_le_right _ _))
  refine ⟨ε₁, hε₁, min (Cd * ε₁) (Real.log 2), lt_min (by positivity) (Real.log_pos one_lt_two), ?_⟩
  intro S hSL hm hM hS27 hϱ hw W hW huniv T Ω Wf V₀ U₀ hV hreg hmin
  have hmono {V : LBond T → Matˣ} {ε : ℝ} (hε : ε ≤ ε₂) (h : SupportedRegularData T Wf V ε) :
      SupportedRegularData T Wf V ε₂ := fun j μ ν x hp hc ↦ (h j μ ν x hp hc).trans hε
  have hcut {V : LBond T → Matˣ} {ε : ℝ} (hε : ε ≤ ε₂) (hV : ∀ c, V c ∈ G.carrier)
      (h : SupportedRegularData T Wf V ε) := (Hcut S hSL hm hM hw W hW V hV (hmono hε h)).1
  obtain ⟨hlt, hΩ, D, F₀, hmoved, hinner, hQ, hdata⟩ := H S hSL hm hM hS27 hϱ hw W hW ε₁ hε₁.le
    (he.le.trans (min_le_left _ _)) V₀ U₀ hV hreg ((hcut hle hV hreg U₀).1 hmin)
  have hΩW : Ω ⊆ W := retained_support_inner_subset S m₁ R₁ W
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hTL : T.L = R.L := hSL
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    (by omega : 2 * T.L ≤ T.R).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hr : min (Cd * ε₁) (Real.log 2) ≤ r₀ := (min_le_left _ _).trans hlt.le
  refine ⟨hΩ, D, F₀,
    { subset := hΩW
      two_le_mM := hm₂
      two_mul_L_le := hRM
      isGField := supportedConfigValue_isGField T G Wf U₀ hmin.2.1.1
      rsD_eq := ?_
      moved := hmoved.of_cutoff hr fun B hB hBl X hX ↦ ?_
      inner := fun B hB ↦ ?_
      landau := hQ.mono _ _ _ _ _ _ _ _ hr
      nonneg := hB₆.trans hB₆C
      le_log_two := min_le_right _ _ }⟩
  · refine hRsD T hTL hm₂ hRM Ω W hΩW hΩ (fun hu ↦ ?_) _
      (supportedConfigValue_isGField T G Wf U₀ hmin.2.1.1) a ha.le ?_ hmin.2.1.2
    · have hu' : W = univ := huniv hu
      subst hu'
      rw [show Ω = univ from retainedSupportInner_univ S m₁ R₁, preimage_univ]
    · exact (le_div_iff₀' (by positivity)).1 (ha₀.trans (min_le_right _ _))
  · obtain ⟨hV', hreg'⟩ := hdata B (hB.le.trans (min_le_left _ _)) hBl
    exact (hcut (he.le.trans (min_le_right _ _)) hV' hreg' X).2 hX
  · obtain ⟨-, hpi, hLa, hn, -⟩ := hinner.2 B hB.1 (hB.2.trans hr)
    exact ⟨hpi, hLa, hn.trans (mul_le_mul_of_nonneg_right hB₆C (norm_nonneg B))⟩

end CoreLean.RetainedVariational
