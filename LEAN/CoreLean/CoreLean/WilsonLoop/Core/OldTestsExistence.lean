module

public import CoreLean.WilsonLoop.Core.ComparisonRate
public import CoreLean.WilsonLoop.Core.OldTestsNewBackground
public import CoreLean.WilsonLoop.Core.OldTestsPlaquettes
public import CoreLean.WilsonLoop.Core.OldTestsTransports

/-!
# `lem:old-tests`: the numbers exist

Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`; the conclusion
`OldTestsConstants.Holds`, `Core/OldTestsHolds.lean`) is proved here from its five parts
(`OldTestsConstants.holds_iff`; `Core/OldTestsParts.lean`), each of which holds at all small
numbers for every block size `M_c` beyond a bound, so that they hold together: the first statement
of (i) (`Core/OldTestsPlaquettes.lean` for `n = 0`, `Core/OldTestsComparison.lean` for `n ≥ 1`), the
second one (`Core/OldTestsTransports.lean`), the first assertion of (ii)
(`Core/OldTestsNewData.lean`), its other two assertions, from the first one and the second statement
of (i) (`Core/OldTestsNewBackground.lean`), and the first claim of (iii)
(`Core/OldTestsReference.lean`).

All small numbers are then numbers of the lemma (`MinimiserConstants.IsOldTestsConstants`), with
the choice of `c₈` in its proof (`MinimiserConstants.IsC₈Choice`): `10 B₃ L² c₈ ≤ a^v_1` and
`3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of `lem:localised-background`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_plaquetteTestsHold`: the first
  statement of (i), from its cases `n = 0` (`Core/OldTestsPlaquettes.lean`) and `n ≥ 1`
  (`Core/OldTestsComparison.lean`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_transportsHold`
  (`Core/OldTestsTransports.lean`): the second statement of (i).
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_newDataRegular`
  (`Core/OldTestsNewData.lean`): the first assertion of (ii).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_newBackgroundHolds`: the other
  two assertions of (ii) (`Core/OldTestsNewBackground.lean`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_oldTestsHolds_of_comparesAt`,
  `IsMinimalOrbit.eventually_oldTestsHolds`, `IsMinimalOrbit.exists_oldTestsHolds`:
  `lem:old-tests`, from its parts.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_isC₈Choice`: the Core's choice
  of `c₈`.
* `CoreLean.WilsonLoop.exists_isTorusBackgroundField_isOldTestsConstants`: the numbers of the lemma
  at the rate `δ₂` of numbers of `thm:background-field`, for all numbers `K` of `thm:minimiser` at
  once; `exists_isTorusBackgroundField_exists_isOldTestsConstants`: numbers of the lemma with that
  rate; `exists_forall_isOldTestsConstants`: a rate `δ_c` at or below which all small numbers are
  numbers of the lemma, for all `K` at once;
  `IsMinimalOrbit.eventually_isOldTestsConstants_of_comparesAt`,
  `IsMinimalOrbit.eventually_isOldTestsConstants`, `IsMinimalOrbit.exists_isOldTestsConstants`: the
  numbers of the lemma, with this choice.

## Implementation notes

* **The form of the parts.**  Each part is stated for every large block size `M_c = L^{eMc}` at all
  small numbers `O` (a small `c₈`, a large `C₁₂`): the Core takes "`c₈` so small and `C₁₂` so large
  that the inequalities which are used hold".  In Lean this is
  `∀ᶠ eMc in atTop, ∀ᶠ O in OldTestsConstants.atSmall, …`, so that the parts are combined by the
  calculus of filters.  The rate `δ₂` is not chosen in the proof: the parts which read it hold for
  every rate at most that of numbers `Q` at which `prop:comparison` holds
  (`∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂, …`), and
  these numbers can be taken at the rate of `thm:background-field`, for all `K` at once
  (`exists_isTorusBackgroundField_comparesAt`).  This is the Core's single rate.  The lemma and its
  numbers are also stated at all small numbers in the order of `OldTestsConstants` (`atBot`, a small
  rate; `eventually_oldTestsHolds`, `eventually_isOldTestsConstants`), and with the bound on `eMc`
  and the numbers themselves, as their users take them (`exists_oldTestsHolds`,
  `exists_isOldTestsConstants`).
* **The tested cubes**, which the proofs of (i) and (ii) share, are in
  `Core/OldTestsTestedCube.lean`.
* **The transport rule** of the tests is one of the Core's, `ax` or `m` (`def:transports`,
  `HistoryTests.UsesAxialOrMeanTransports`): a hypothesis of the lemma and of the two statements of
  (i).  The other parts do not state it: (iii) and the last two assertions of (ii) have the rule
  `m` among their hypotheses (`OldTestsParams.usesMeanTransports`), and the first assertion of (ii)
  holds for every rule, as its proof uses no property of the rule.

## References

* Core, `lem:old-tests` with its proofs of (i) and of (ii), (iii), and the choice of `c₈` in them;
  `lem:localised-background`, `eq:a-star`, `prop:comparison`, `thm:background-field`.
-/

@[expose] public section

open Filter

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### The parts -/

/-- **`lem:old-tests`(i), first statement** (Core): for a compact connected group `G`, numbers `K`
at which `thm:minimiser` holds and numbers `Q` at which `prop:comparison` holds at the block size
and the width of `K` (`ComparisonConstants.ComparesAt`), for every large block size
`M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`, a large `C₁₂`) with a rate at most that of
`Q`, for the tests of every cube system with the numbers `K` and `M_c` and one of the Core's
transport rules, `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, where the tests of the
step pass (`OldTestsConstants.PlaquetteTestsHold`): the case `n = 0`
(`eventually_plaquetteTest_zero_le`, which holds for every rule and every rate) and the case
`n ≥ 1` (`eventually_plaquetteTest_le_of_ne_zero`). -/
theorem IsMinimalOrbit.eventually_plaquetteTestsHold [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports → O.PlaquetteTestsHold H := by
  filter_upwards [hK.eventually_plaquetteTest_zero_le,
    hK.eventually_plaquetteTest_le_of_ne_zero hQ] with eMc h₀ h₁
  filter_upwards [OldTestsConstants.atSmallLE_le_atSmall h₀, h₁] with O h₀ h₁ C H hU h𝔱
  refine ⟨fun n hk ℓ σ Vn hnum hT c hc ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact h₀ C H hU hk ℓ σ Vn hnum hT c hc
  · exact h₁ C H hU h𝔱 n hn hk ℓ σ Vn hnum hT c hc

/-- **`lem:old-tests`(ii), second and third assertions** (Core): for a compact connected group `G`,
numbers `K` at which `thm:minimiser` holds and numbers `Q` at which `prop:comparison` holds at the
block size and the width of `K`, for every large block size `M_c = L^{eMc}`, at all small numbers
`O` (a small `c₈`, a large `C₁₂`) with a rate at most that of `Q`, for the tests of every cube
system with the numbers `K` and `M_c`, the minimal configuration `U_{n+1}` of the new data of a step
has `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`, where the tests of the step pass and the
data of the label are regular (`OldTestsConstants.NewBackgroundHolds`).

The Core proves them from the first assertion of (ii)
(`MinimiserConstants.eventually_newDataRegular`) and the bound of
the transports of (i) (`eventually_transportsHold`): the step is
`eventually_newBackgroundHolds_of_newDataRegular`, at the numbers at which the three hold. -/
theorem IsMinimalOrbit.eventually_newBackgroundHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
          O.NewBackgroundHolds H K.eM₁ K.R₂ K.B₃ := by
  filter_upwards [K.eventually_newDataRegular hr hG, hK.eventually_transportsHold,
    hK.eventually_newBackgroundHolds_of_newDataRegular hQ] with eMc h₁ h₂ h₃
  filter_upwards [OldTestsConstants.atSmallLE_le_atSmall h₁,
    OldTestsConstants.atSmallLE_le_atSmall h₂, h₃] with O h₁ h₂ h₃ C H hU
  -- at the steps in question the rule of the tests is `m`
  exact .of_usesMeanTransports fun h𝔱 ↦
    h₃ C H hU (h₁ C H hU) (h₂ C H hU h𝔱.usesAxialOrMeanTransports)

/-! ### The lemma -/

/-- **`lem:old-tests`, at all small numbers with the rate of `prop:comparison`** (Core): for a
compact connected group `G`, numbers `K` at which `thm:minimiser` holds and numbers `Q` at which
`prop:comparison` holds at the block size and the width of `K` (`ComparisonConstants.ComparesAt`),
for every large block size `M_c = L^{eMc}`, the conclusion of the lemma holds at all small numbers
`O` (a small `c₈`, a large `C₁₂`) with a rate `δ₂` at most that of `Q`, for the tests of every cube
system with the numbers `K` and `M_c` whose transport rule is `ax` or `m` (`def:transports`).

The conclusion is the conjunction of its parts (`OldTestsConstants.holds_iff`): the two statements
of (i) (`eventually_plaquetteTestsHold`, `eventually_transportsHold`), the first assertion of (ii)
(`MinimiserConstants.eventually_newDataRegular`), its other two assertions
(`eventually_newBackgroundHolds`, from the first one and the second statement of (i)), and the first
claim of (iii) (`eventually_referenceFieldHolds`, by `lem:localised-background`(iii) with
`Y = □'^{∼4}`).  All of them hold at the same small numbers: "`c₈` so small and `C₁₂` so large that
the inequalities which are used hold"; the rate is not chosen in the proof, only bounded by that of
`prop:comparison`, which is the rate of `thm:background-field`
(`exists_isTorusBackgroundField_isOldTestsConstants`). -/
theorem IsMinimalOrbit.eventually_oldTestsHolds_of_comparesAt [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports → O.Holds H K.eM₁ K.R₂ K.B₃ := by
  filter_upwards [hK.eventually_plaquetteTestsHold hQ, hK.eventually_transportsHold,
    K.eventually_newDataRegular hr hG, hK.eventually_newBackgroundHolds hQ,
    hK.eventually_referenceFieldHolds hQ] with eMc h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁, OldTestsConstants.atSmallLE_le_atSmall h₂,
    OldTestsConstants.atSmallLE_le_atSmall h₃, h₄,
    OldTestsConstants.atSmallLE_mono (by linarith [Q.δ₂_pos]) h₅] with O h₁ h₂ h₃ h₄ h₅ C H hU h𝔱
  exact OldTestsConstants.holds_iff.2 ⟨h₁ C H hU h𝔱, h₂ C H hU h𝔱, h₃ C H hU, h₄ C H hU, h₅ C H hU⟩

/-- **`lem:old-tests`, at all small numbers** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, the conclusion of
the lemma holds at all small numbers `O` (a small `c₈`, a small rate `δ₂`, a large `C₁₂`) for the
tests of every cube system with the numbers `K` and `M_c` whose transport rule is `ax` or `m`
(`def:transports`): `eventually_oldTestsHolds_of_comparesAt` at numbers of `prop:comparison`
(`MinimiserConstants.hasRestrictionComparison`). -/
theorem IsMinimalOrbit.eventually_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports → O.Holds H K.eM₁ K.R₂ K.B₃ :=
  let ⟨Q, hQ⟩ := K.hasRestrictionComparison hG hr
  (hK.eventually_oldTestsHolds_of_comparesAt hQ).mono fun _ h ↦
    OldTestsConstants.atBot_le_atSmallLE Q.δ₂_pos h

/-- **`lem:old-tests`** (Core): for a compact connected group `G` and numbers `K` of
`thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), there are, for
every block size `M_c = L^{eMc}` of the minimal sequences of the cubes beyond a bound, numbers
`c₈ > 0`, `C₁₂ ≥ 0` and the rate `δ₂ > 0` at which the conclusion of the lemma holds for the tests
of every cube system with the numbers `K` and `M_c` and the rule `ax` or `m`: it holds at all small
numbers (`eventually_oldTestsHolds`).  The numbers depend on `G`, `r_G`, `L`, `K` and `M_c` only.

The numbers `a^v_0`, `a^v_1` of the tests are those of `K`: the "smaller `a^v_1` if necessary" of
`thm:background-field` is absorbed by the choice of `c₈`.  If the proof needs a smaller `a^v_1` in
the tests, the statement must change. -/
theorem IsMinimalOrbit.exists_oldTestsHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O : OldTestsConstants,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports → O.Holds H K.eM₁ K.R₂ K.B₃ :=
  eventually_atTop.1 (hK.eventually_oldTestsHolds.mono fun _ h ↦ h.exists)

/-! ### The numbers with the Core's choice of `c₈` -/

/-- **The Core's choice of `c₈` in the proof of `lem:old-tests`** holds at all small numbers, at any
rate, for every large block size `M_c = L^{eMc}` (`MinimiserConstants.IsC₈Choice`):
`10 B₃ L² c₈ ≤ a^v_1`, and `3 L² c₈ ≤ a_∘` for the threshold `a_∘` of numbers of
`lem:localised-background` (`exists_isLocalisedBackgroundConstants`). -/
theorem IsMinimalOrbit.eventually_isC₈Choice [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall, K.IsC₈Choice hr hG eMc O := by
  obtain ⟨Q, e₀, h₀⟩ := hK.exists_isLocalisedBackgroundConstants
  filter_upwards [eventually_ge_atTop e₀] with eMc he₀
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (10 * K.B₃ * L ^ 2) K.a₁v_pos,
    OldTestsConstants.eventually_mul_c₈_le (3 * L ^ 2) Q.aCirc_pos] with O hB hQc
  exact ⟨hB, Q, h₀ eMc he₀, hQc⟩

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`, at the rate of
`prop:comparison`** (Core): for numbers `Q` at which `prop:comparison` holds at the block size and
the width of `K`, for every large block size `M_c = L^{eMc}`, all small numbers `O` with a rate at
most that of `Q` are numbers of the lemma (`MinimiserConstants.IsOldTestsConstants`), by
`eventually_isC₈Choice` and `eventually_oldTestsHolds_of_comparesAt`. -/
theorem IsMinimalOrbit.eventually_isOldTestsConstants_of_comparesAt [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Q.δ₂,
      K.IsOldTestsConstants hr hG eMc O := by
  filter_upwards [hK.eventually_isC₈Choice, hK.eventually_oldTestsHolds_of_comparesAt hQ]
    with eMc h₁ h₂
  filter_upwards [OldTestsConstants.atSmallLE_le_atSmall h₁, h₂] with O h₁ h₂
  exact ⟨h₁, h₂⟩

end MinimiserConstants

variable (L) in
/-- **The numbers of `lem:old-tests` at the rate of `thm:background-field`** (Core, `lem:old-tests`,
whose rate `δ₂` is that of `thm:background-field`, with the Core's choice of `c₈`): for a compact
connected group, `β_d ∈ (0, 1)` and `δ_max > 0`, there are numbers `Kd` of `thm:background-field`
with a rate `δ₂ ≤ δ_max` and a block size `M'_c` for which the theorem holds on the torus
(`BackgroundFieldNumbers.IsTorusBackgroundField`), such that for all numbers `K` at which
`thm:minimiser` holds, for every large block size `M_c = L^{eMc}`, all small numbers `O` (a small
`c₈`, a large `C₁₂`) with a rate at most `δ₂` are numbers of the lemma
(`MinimiserConstants.IsOldTestsConstants`); in particular there are such numbers with the rate `δ₂`
(`OldTestsConstants.exists_δ₂_eq_of_atSmallLE`).  The rate does not depend on `K` or `M_c`: it is
that of numbers of `prop:comparison` for all `K` at once
(`exists_isTorusBackgroundField_comparesAt`, `eventually_isOldTestsConstants_of_comparesAt`). -/
theorem exists_isTorusBackgroundField_isOldTestsConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {βd δMax : ℝ} (hβd : 0 < βd) (hβd' : βd < 1)
    (hδMax : 0 < δMax) :
    ∃ (Kd : BackgroundFieldNumbers) (Mc : ℕ), Kd.δ₂ ≤ δMax ∧
      Kd.IsTorusBackgroundField hG L ((1 + βd) / 2) Mc ∧
      ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
        ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE Kd.δ₂,
          K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨Kd, Mc, hδ, hKd, Q, -, hQδ, hQ⟩ :=
    exists_isTorusBackgroundField_comparesAt L hr hG hβd hβd' hδMax
  exact ⟨Kd, Mc, hδ, hKd, fun K hK ↦ hQδ ▸ hK.eventually_isOldTestsConstants_of_comparesAt (hQ K)⟩

variable (L) in
/-- **The numbers of `lem:old-tests` at the rate of `thm:background-field`, given numbers**
(Core, `lem:old-tests` with the rate `δ₂` of `thm:background-field`): for a compact connected
group, `β_d ∈ (0, 1)` and `δ_max > 0`, there are numbers `Kd` of `thm:background-field` with a
rate `δ₂ ≤ δ_max` and a block size `M'_c` for which the theorem holds on the torus, such that for
all numbers `K` at which `thm:minimiser` holds and every large block size `M_c = L^{eMc}` there
are numbers `O` of the lemma (`MinimiserConstants.IsOldTestsConstants`) with the rate `δ₂` of
`Kd`.  It is `exists_isTorusBackgroundField_isOldTestsConstants` at the numbers
`OldTestsConstants.exists_δ₂_eq_of_atSmallLE`. -/
theorem exists_isTorusBackgroundField_exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {βd δMax : ℝ} (hβd : 0 < βd) (hβd' : βd < 1)
    (hδMax : 0 < δMax) :
    ∃ (Kd : BackgroundFieldNumbers) (Mc : ℕ), Kd.δ₂ ≤ δMax ∧
      Kd.IsTorusBackgroundField hG L ((1 + βd) / 2) Mc ∧
      ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc, eMc₀ ≤ eMc →
        ∃ O : OldTestsConstants, O.δ₂ = Kd.δ₂ ∧ K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨Kd, Mc, hδ, hKd, h⟩ :=
    exists_isTorusBackgroundField_isOldTestsConstants L hr hG hβd hβd' hδMax
  exact ⟨Kd, Mc, hδ, hKd, fun K hK ↦ eventually_atTop.1 ((h K hK).mono fun _ h ↦
    OldTestsConstants.exists_δ₂_eq_of_atSmallLE Kd.δ₂_pos h)⟩

variable (L) in
/-- **A rate of `lem:old-tests` for all numbers of `thm:minimiser`** (Core, `lem:old-tests`, whose
rate is that of `prop:comparison`): for a compact connected group there is a rate `δ_c > 0` such
that for all numbers `K` at which `thm:minimiser` holds and every large block size
`M_c = L^{eMc}`, all small numbers `O` with a rate at most `δ_c` are numbers of the lemma
(`MinimiserConstants.IsOldTestsConstants`).  A caller with a rate `δ` of its own takes numbers at
the rate `min(δ, δ_c)` (`OldTestsConstants.exists_δ₂_eq_of_atSmallLE`).  The rate `δ_c` is that of
numbers of `prop:comparison` for all `K` at once (`exists_comparesAt_δ₂_eq`). -/
theorem exists_forall_isOldTestsConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ δc > (0 : ℝ), ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
      ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE δc,
        K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨δc, hδc, h⟩ := exists_comparesAt_δ₂_eq L hr hG
  obtain ⟨Q, hQδ, hQ⟩ := h δc hδc le_rfl
  exact ⟨δc, hδc, fun K hK ↦ hQδ ▸ hK.eventually_isOldTestsConstants_of_comparesAt (hQ K)⟩

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The numbers of `lem:old-tests` with the Core's choice of `c₈`** (Core): for every large block
size `M_c = L^{eMc}`, all small numbers `O` are numbers of the lemma
(`MinimiserConstants.IsOldTestsConstants`): those with a rate at most that of numbers of
`prop:comparison` for all `K` (`exists_forall_isOldTestsConstants`). -/
theorem IsMinimalOrbit.eventually_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O : OldTestsConstants in atBot, K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨δc, hδc, h⟩ := exists_forall_isOldTestsConstants L hr hG
  exact (h K hK).mono fun _ h ↦ OldTestsConstants.atBot_le_atSmallLE hδc h

/-- **The numbers of `lem:old-tests` exist, with the Core's choice of `c₈`** (Core, `lem:old-tests`
and the choice of `c₈` in its proof): for a compact connected group `G` and numbers `K` at which
`thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound, numbers of
the lemma (`MinimiserConstants.IsOldTestsConstants`): the conclusion of the lemma holds, and `c₈`
is so small that `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of
`lem:localised-background`, below which the localised data of the steps are regular
(`IsLocalisedBackgroundConstants.mixedDataRegular`).  All small numbers are such numbers
(`eventually_isOldTestsConstants`); there are such numbers at the rate of numbers of
`thm:background-field` (`exists_isTorusBackgroundField_exists_isOldTestsConstants`). -/
theorem IsMinimalOrbit.exists_isOldTestsConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O :=
  eventually_atTop.1 (hK.eventually_isOldTestsConstants.mono fun _ h ↦ h.exists)

end MinimiserConstants

end WilsonLoop

end CoreLean
