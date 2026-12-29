module

public import CoreLean.WilsonLoop.Core.FreeDataExistence
public import CoreLean.WilsonLoop.Core.LabelDataReal
public import CoreLean.WilsonLoop.Core.SummationNumbers
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison

/-!
# The numbers of the Wilson terms of a treated component

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) in the form
`HasSupportMovedMinimiser.exists_wilsonTerms` has hypotheses on the numbers `K` of `thm:minimiser`,
`Kd` of `thm:background-field`, `M_c`, those of `prop:free-data` and `prop:box-general`, and `Q` of
`lem:two-minimisers`(ii).  Here they are shown to hold together, for all `K` and `M_c` beyond
thresholds; and the hypotheses on the fields hold at the trivial fields.

## Main statements

In the namespace `CoreLean.WilsonLoop`:

* `MinimiserConstants.TwoMinimisersComparison.of_Cd'_le`: `lem:two-minimisers`(ii) reads `Kd` only
  through `C'_d`, and a larger `C'_d` makes it weaker.
* `MinimiserConstants.eventually_exists_wilsonTermsNumbers`: the numbers exist.
* `Label.IsSmallOld.isRealFields_one_one`: the trivial fields are `IsRealFields`.

## Implementation notes

* `lem:two-minimisers`(ii) and `lem:support-moved-minimiser` are both about the numbers `Kd`, and
  each has its own existence theorem.  `lem:support-moved-minimiser` holds for all `Kd` with a large
  `C'_d`, and so both hold for a common `Kd`.

## References

* Core, `prop:wilson-terms`, `lem:two-minimisers`, `lem:support-moved-minimiser`, `prop:free-data`,
  `prop:box-general`, `lem:summation`, `lem:label-data-real`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

variable [NeZero N] {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- `ε_⋆` decreases in `C'_d`. -/
theorem εStar_le_εStar {Kd Kd' : BackgroundFieldNumbers} (h : Kd.Cd' ≤ Kd'.Cd') (eMc : ℕ) :
    K.εStar Kd' eMc ≤ K.εStar Kd eMc := by
  have := K.a₁v_pos
  have := Kd.Cd'_pos
  have : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  unfold εStar
  gcongr

/-- **`lem:two-minimisers`(ii) at a larger `C'_d`**: it reads the numbers `Kd` only through the
bound `ε_⋆` of the data, which decreases in `C'_d`. -/
theorem TwoMinimisersComparison.of_Cd'_le {eMc : ℕ} {Kd Kd' : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hle : Kd.Cd' ≤ Kd'.Cd') : K.TwoMinimisersComparison hr hG eMc Kd' Q :=
  fun _ _ _ _ _ _ _ W hD heMc hR _ _ _ _ hU₁ hU₂ hV₁ ↦
    h W hD heMc hR hU₁ hU₂ (hV₁.mono (εStar_le_εStar hle eMc))

variable [ConnectedSpace G.carrier]

/-- **The hypotheses of `prop:wilson-terms` on the numbers hold together** (Core, "Let the constants
of the construction be chosen"): for a compact connected group and the numbers `K` of
`thm:minimiser` beyond some thresholds there are numbers `Kd` of `lem:support-moved-minimiser`, and
for every block size `M_c = L^{eMc}` beyond a bound numbers of `prop:free-data` and
`prop:box-general` and numbers `Q`, with which `lem:two-minimisers`(ii) holds at the same `Kd`, and
whose rate `δ₂` satisfies the condition of `lem:summation` on the block size. -/
theorem eventually_exists_wilsonTermsNumbers (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧ ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in Filter.atTop,
        L * K.R₂ * K.M₁ ≤ L ^ eMc ∧ ∃ (c₉ B₈ c₁₀ C₁₄ : ℝ) (Q : LocalisedBackgroundConstants),
          K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧
          K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ ∧
          K.TwoMinimisersComparison hr hG eMc Kd Q ∧
          summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc := by
  obtain ⟨B₀, hbg⟩ := eventually_hasSupportMovedMinimiser (G := G) hr hG (by omega : 3 ≤ L)
  filter_upwards [eventually_isMinimalOrbit, hbg, eventually_exists_twoMinimisersComparison hr hG,
    exists_isFreeDataConstants_isCriticalClosedConstants hr hG hL]
    with K hK hbg ⟨Kd₁, δ₂, htwo⟩ hfree
  obtain ⟨c, hc⟩ := hbg 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ := BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0)
    one_pos (max c Kd₁.Cd')
  refine ⟨hK, Kd, hc Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le ((le_max_left _ _).trans h₃), ?_⟩
  filter_upwards [htwo, hfree, K.eventually_le_blockSize (L * K.R₂ * K.M₁),
    eventually_summationR1_le_mul_pow (by omega : 2 ≤ L) (1 / 2) (δ₂ / 2)
      (by norm_num : (0 : ℝ) < 27)]
    with eMc ⟨Q, hQ, _, _, htwo⟩ ⟨c₉, B₈, hfree, _⟩ hMc hsum
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ K.L_pos)).trans hMc
  obtain ⟨c₁₀, C₁₄, hbox⟩ := box_general hr hG K hK eMc hMc' hfree
  exact ⟨hMc, c₉, B₈, c₁₀, C₁₄, Q, hfree, hbox, htwo.of_Cd'_le ((le_max_right _ _).trans h₃),
    hQ ▸ hsum⟩

end MinimiserConstants

/-- **The trivial fields have the bounds of `lem:label-data-real`** (`IsRealFields`), for every
small and old component and every `ε ≥ 0`: the hypotheses of the lemma, and of `prop:wilson-terms`,
on the fields can be met. -/
theorem Label.IsSmallOld.isRealFields_one_one {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {ε : ℝ}
    (hε : 0 ≤ ε) : hX.IsRealFields hL 𝔫 ε 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  hX.isRealFields_one_of_isRegularData hL 𝔫 hε <| by
    rw [show ℓ.boxHalfData P X (1 : Data G C.toScales) = 1 from Data.piecewise_self _]
    exact (isRegularData_one _ _ _).mono P.aStar_pos.le

end CoreLean.WilsonLoop
