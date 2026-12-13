import CoreLean.CoverInfinite
import CoreLean.WilsonLoop.Core.RegularTermsPolarisation
import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The functionals of the levels are given by regular terms

The functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level `j + 1` on a torus of the
chain (`ZeroCouplingSetting.levelFunction`) is, up to a constant, the sum `Σ_z 𝐄^{(j+1)}_0(U, z)`
of the family of order zero of the step `j + 1` at `U = U_{j+1}(e^{iB})` ([WL]
`lem:zero-coupling-family`, `eq:zero-coupling-family`), and that family is a family of regular
terms at the scale `j + 1` with the constants of Core `thm:small-field-step` (Supplement
`S-lem:zero-order-family`).  The families of two tori of the chain agree on the domains which are
small in the smaller torus ([WL] `lem:infinite-volume`(ii)).  In upstream's language: the
functionals of the levels are given by regular terms (`RegularTermsPresentation`), and along the
chain they form a chain of covers with families agreeing on the small domains
(`RegularTermsChain`), the hypotheses of upstream's `Cover.infinite_volume_coefficient`.  Both are
stated here, sorried, as two separate theorems: the first gives Core `prop:polarisation`(i), (iii),
(iv) for the levels (`Core/RegularTermsPolarisation.lean`, `Core/LevelPolarisation.lean`), the
second is for the rate of the coefficients at zero coupling (`Core/ZeroCouplingLimit.lean`).

## Main definitions

* `RegularTermsChain`: a sequence of functions given by regular terms on a chain of tori, each
  covering the previous one `L` times per side (`Cover.IsCover … 1`: the exponent `m_T` of the side
  goes up by one), the first of side at least `32 M a_j`, with families agreeing on the small
  domains.

## Main statements

* `ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction` (sorried): there are a
  sequence of domains `R₀` of side `L` and good derived constants `P₀` such that, in the regime,
  the functional of every level of every torus which admits the step is given by regular terms with
  one set of constants `α₀`, `α₁`, `E₀`, `κ ≥ κ₁ + 2⁷`.
* `ZeroCouplingSetting.exists_regularTermsChain_levelFunction` (sorried): the same along the chain
  `𝕋_m, 𝕋_{m+1}, …`, with the agreement of the families on the small domains.

## Implementation notes

* **What the two sorries assert beyond the cited labels.**  The natural language speaks of the
  minimiser of the step and of the families of the Core; the statements speak of our
  `levelFunction` and of upstream's `polPhi`, `PairSetting`, `ZoneChart`.  So they also assert:
  - that our minimiser of the level (`levelMinimiser`, through `levelFunction`) agrees near `0`
    with upstream's chart `zoneE` at the trivial pair (Core `thm:background-field`(iii)), on the
    fields identified by `zoneField`.  (A PR in progress identifies `levelMinimiser` with upstream's
    `retained_background_field` `W`.)
  - that the hypotheses of upstream's `PairSetting` and `prop_polarisation` hold together on the
    tori of the chain, at one `P₀` fixed before the regime: `SameNumbers P₀`, `ϱ ≤ ϱ_b`, the block
    size `2(27 + L)L^{m_c} ≤ L^e`, `β_d ≤ β_b`.  Upstream has no existence theorem for
    `PairSetting`.
* `R₀` and `P₀` are chosen before the setting of the chain, as in the source (the constants of
  Core `thm:minimiser` and `def:derived-minimiser` depend on `L` and `G` only): upstream's rate `δ`
  depends on `(G, R₀, P₀)` only, so it is uniform in the settings.  The constants of the family
  are chosen after the setting; they are those of Core `thm:small-field-step` for the step, and only
  their existence, uniform over the tori and the levels, is used downstream.
* `κ ≥ κ₁ + 2⁷` is the hypothesis of Core `lem:polarisation-covering` and
  `cor:infinite-volume-coefficient`; the family has `κ ≥ 2¹⁵` by Core `thm:small-field-step`.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `thm:small-field-step`, `thm:background-field`(iii),
  `prop:polarisation`, `lem:polarisation-covering`, `cor:infinite-volume-coefficient`.
-/

open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (hG : G.LieInput) in
open Classical in
/-- **A chain of functions given by regular terms** (the hypotheses of upstream's
`Cover.infinite_volume_coefficient`, Core `cor:infinite-volume-coefficient`): functions `f i` given
by regular terms at the scale `j` (`RegularTermsPresentation`) on tori `𝕋_i`, each covering the
previous one `L` times per side (`IsCover … 1`), with `32 M a_j ≤ ℓ_{𝕋_0}`, and with families which
agree on the domains `X'` of
`𝕋_{i+1}` small in `𝕋_i`: `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering map `π` and the
pair `q'` pulled back from `q` ([WL] `lem:infinite-volume`(ii)). -/
structure RegularTermsChain (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (m₀ : ℕ)
    (α₀ α₁ E₀ κ : ℝ) (j : ℕ) {c : ℕ → ℕ}
    (f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ) where
  /-- The function `f i` is given by regular terms. -/
  rep : ∀ i, RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j (f i)
  /-- Each torus covers the previous one `L` times per side. -/
  isCover : ∀ i, IsCover (rep i).S (rep (i + 1)).S 1
  /-- The first torus has the side at least `32 M a_j`. -/
  thirtyTwo_le : 32 * ((rep 0).S.L : ℝ) ^ (rep 0).S.mM * sp (rep 0).S.L (rep 0).S.k j ≤
    ellT (rep 0).S.L (rep 0).S.mT
  /-- The families agree on the small domains. -/
  agree : ∀ i, ∀ X' : Set (Tor (ellT (rep (i + 1)).S.L (rep (i + 1)).S.mT)),
    IsLocDomain (rep (i + 1)).S j X' →
    SmallIn (ellT (rep (i + 1)).S.L (rep (i + 1)).S.mT) (ellT (rep i).S.L (rep i).S.mT) X' →
    IsLocDomain (rep i).S j (torCovT (coverMul (isCover i)) '' X') ∧
    ∀ z' ∈ (rep (i + 1)).S.TL j ∩ X',
    ∀ q ∈ pairSpace₂ (rep i).Q j (torCovT (coverMul (isCover i)) '' X') α₀ α₁,
      pullPair (isCover i) X' q ∈ pairSpace₂ (rep (i + 1)).Q j X' α₀ α₁ →
      (rep (i + 1)).terms.E X' (pullPair (isCover i) X' q) z' =
        (rep i).terms.E (torCovT (coverMul (isCover i)) '' X') q
          (torCovT (coverMul (isCover i)) z')

variable [CompactSpace G.carrier] {L : ℕ}

/-- **Along the chain, the functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`, and [WL]
`lem:infinite-volume`(ii) for the agreement): there are a sequence of domains `R₀` of side `L`
and good derived constants `P₀` such that in the regime there are constants `α₀, α₁, E₀ > 0`,
`κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, for which, on every torus `𝕋_m` of the chain which admits
the step `n + 1` and at every level `j + 1 ≤ n + 1`, the functionals of the level on
`𝕋_m, 𝕋_{m+1}, …` form a chain of functions given by regular terms at the scale `j + 1` with these
constants, in settings of `prop_polarisation` with the numbers `P₀` and the block size `L^e`
(`RegularTermsChain`).  Beyond the cited labels it asserts that our minimiser of the level agrees
near `0` with upstream's chart `zoneE` at the trivial pair (Core `thm:background-field`(iii)), and
that upstream's `PairSetting` hypotheses hold together on the tori of the chain at the one `P₀`
(see the module documentation).  It is the input of the rate of the coefficients at zero coupling,
through upstream's `Cover.infinite_volume_coefficient`. -/
theorem ZeroCouplingSetting.exists_regularTermsChain_levelFunction [ConnectedSpace G.carrier] :
    ∃ (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L), R₀.L = L ∧ P₀.Good ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L,
        ∃ α₀ α₁ E₀ κ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
          ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1)
              fun i ↦ P.levelFunction n (m + i) j) := by
  sorry

/-- **The functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`): there are a sequence of
domains `R₀` of side `L` and good derived constants `P₀` such that in the regime there are constants
`α₀, α₁, E₀ > 0`, `κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, for which, on every torus of the chain
which admits the step `n + 1`, the functional of every level `j + 1 ≤ n + 1` is, near `0` and up to
a constant, upstream's `Φ` of a family of regular terms at the scale `j + 1` with these constants,
in a setting of `prop_polarisation` with the numbers `P₀` and the block size `L^e`
(`RegularTermsPresentation`).  Beyond the cited labels it asserts that our minimiser of the level
agrees near `0` with upstream's chart `zoneE` at the trivial pair (Core
`thm:background-field`(iii)), and that upstream's `PairSetting` hypotheses hold on the torus at
the one `P₀` (see the module documentation).  It is the first term of the chain of
`exists_regularTermsChain_levelFunction` (`RegularTermsChain.rep`), stated separately so that
Core `prop:polarisation` for the levels does not rest on the agreement of the families along the
chain. -/
theorem ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction
    [ConnectedSpace G.carrier] :
    ∃ (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L), R₀.L = L ∧ P₀.Good ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L,
        ∃ α₀ α₁ E₀ κ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
          ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            Nonempty (RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ
              (j + 1) (P.levelFunction n m j)) := by
  sorry

end CoreLean.WilsonLoop
