module

public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# The numbers of the minimiser theorem beyond thresholds

The Core chooses the numbers of `thm:minimiser` after those of the propagators, of the Landau
operators and of the theorems on a support: `M₁` and `R₂` large, then `a^v_0` small. A result which
needs this order holds for the numbers beyond some thresholds, and is stated here as an eventual
property in a filter.

## Main definitions

* `MinimiserConstants.beyondThresholds`: the numbers beyond all thresholds
  (`MinimiserThresholds`).
* `MinimiserConstants.orbitRegime`: those among them at which the conclusion of `thm:minimiser`
  holds.

## Main statements

* `MinimiserConstants.eventually_orbitRegime_iff`: what an eventual property says.
* `MinimiserConstants.orbitRegime_neBot`: there are such numbers, by `exists_isMinimalOrbit`.
* `MinimiserConstants.eventually_le_blockSize`: the block size `M_c = L^{eMc}` is eventually beyond
  a bound, which may depend on `K`.

## Implementation notes

In `∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in atTop, …` the numbers are chosen in the order of the
Core: `M₁`, `R₂`, `a^v_0`, then the block size `M_c` of the minimal sequences
(`eq:layer-condition`), then the numbers of the statement. The settings of [WL] with these numbers
are those of `ZeroCouplingSetting.minimiserThresholds`, which is the preimage of
`beyondThresholds` (`ZeroCouplingSetting.minimiserThresholds_eq_comap`).

## References

Core, `thm:minimiser`, `cor:propagators`, `eq:layer-condition`, `sec:constants`;
[WL] `app:constants`, stage 2.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace MinimiserConstants

variable {r : ℝ}

variable (G L r) in
/-- **The numbers of `thm:minimiser` beyond thresholds** (Core, the proof of `thm:minimiser`,
"Constants"), for a log radius `r`: `eM₁` and `R₂` large and then `a^v_0` small depending on
them. -/
def beyondThresholds : Filter (MinimiserConstants G r L) :=
  ⨅ T : MinimiserThresholds, 𝓟 {K | T.Holds K}

variable (G L r) in
/-- The basis of `beyondThresholds`: the numbers beyond one choice of thresholds. -/
theorem hasBasis_beyondThresholds :
    (beyondThresholds G L r).HasBasis (fun _ : MinimiserThresholds ↦ True)
      fun T ↦ {K | T.Holds K} :=
  hasBasis_iInf_principal fun T T' ↦ ⟨T ⊔ T',
    fun _ h ↦ (MinimiserThresholds.holds_sup.1 h).1,
    fun _ h ↦ (MinimiserThresholds.holds_sup.1 h).2⟩

variable (L) in
/-- **The numbers beyond thresholds at which the conclusion of `thm:minimiser` holds** (Core
`thm:minimiser`). The results of the Core after this theorem are about these numbers. -/
def orbitRegime (hr : G.IsLogRadius r) (hG : G.LieInput) : Filter (MinimiserConstants G r L) :=
  beyondThresholds G L r ⊓ 𝓟 {K | K.IsMinimalOrbit hr hG}

variable {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- A property holds eventually in `orbitRegime` iff for some thresholds it holds at all numbers
beyond them at which the conclusion of `thm:minimiser` holds. -/
theorem eventually_orbitRegime_iff {Q : MinimiserConstants G r L → Prop} :
    (∀ᶠ K in orbitRegime L hr hG, Q K) ↔
      ∃ T : MinimiserThresholds, ∀ K, T.Holds K → K.IsMinimalOrbit hr hG → Q K := by
  rw [orbitRegime, eventually_inf_principal, (hasBasis_beyondThresholds G L r).eventually_iff]
  simp

/-- The conclusion of `thm:minimiser` holds at the numbers of the regime. -/
theorem eventually_isMinimalOrbit : ∀ᶠ K in orbitRegime L hr hG, K.IsMinimalOrbit hr hG :=
  eventually_orbitRegime_iff.2 ⟨default, fun _ _ h ↦ h⟩

/-- **The numbers are eventually beyond given thresholds** (Core `thm:minimiser`, "Constants"). -/
theorem eventually_holds (T : MinimiserThresholds) : ∀ᶠ K in orbitRegime L hr hG, T.Holds K :=
  eventually_orbitRegime_iff.2 ⟨T, fun _ h _ ↦ h⟩

/-- **There are numbers of `thm:minimiser` beyond all thresholds** (`exists_isMinimalOrbit`). -/
theorem orbitRegime_neBot [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 3 ≤ L) : (orbitRegime L hr hG).NeBot :=
  ((hasBasis_beyondThresholds G L r).inf_principal _).neBot_iff.2 fun {T} _ ↦
    exists_isMinimalOrbit hr hG hL T

/-- **The block size `M_c = L^{eMc}` is eventually beyond a bound** (Core `eq:layer-condition`). -/
theorem eventually_le_blockSize (K : MinimiserConstants G r L) (B : ℕ) :
    ∀ᶠ eMc : ℕ in atTop, B ≤ L ^ eMc :=
  (eventually_ge_atTop B).mono fun _ h ↦ h.trans (Nat.lt_pow_self K.one_lt_L).le

end MinimiserConstants

end CoreLean.WilsonLoop
