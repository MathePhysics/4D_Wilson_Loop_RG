module

public import CoreLean.WilsonLoop.Core.CollectedFamily

/-!
# Families of terms which are invariant at the real pairs — Core `def:regular-terms`(ii), (v), (vi)

The gauge invariance and the two covariance clauses of Core `def:regular-terms`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) on a family `𝔘` of sets of pairs, at the real pairs
only.  The covariance of the kernel of a cell (Core `lem:cell-energy`) needs no more of a family
than this, so that it applies to the families of `def:regular-terms` and of `def:derived-terms`.

## Main definitions

* `RegularFamily.IsInvariant E G 𝔘`: the clauses at the real pairs of `𝔘`.

## Main statements

* `RegularFamily.IsRegular.isInvariant`: a family of regular terms is invariant on its spaces.
* `RegularFamily.IsInvariant.add`, `RegularFamily.IsInvariant.smul`: sums and multiples.

## References

* Core `def:regular-terms`, `def:derived-terms`, `lem:cell-energy`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RegularFamily

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {E E' : RegularFamily N π c}
  {𝔘 𝔘' : PairSets N π}

/-- **The invariance of a family of terms at the real pairs of the sets `𝔘`** (Core
`def:regular-terms`(ii), (v), (vi)): the terms are invariant under the gauge transformations with
values in `G`, and covariant under the translations of the grid and the permutations of the
coordinates. -/
structure IsInvariant (E : RegularFamily N π c) (G : GaugeGroup N) (𝔘 : PairSets N π) :
    Prop where
  /-- (ii) Gauge invariance at the real pairs. -/
  gauge_invariant : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
    q.IsReal G → ∀ w : Site n → Matˣ, (∀ x, w x ∈ G.carrier) → E X (q.gauge w) z = E X q z
  /-- (v) Covariance under the translations of the grid. -/
  translationCovariant : E.TranslationCovariant 𝔘
  /-- (vi) Covariance under the permutations of the coordinates, at the real pairs. -/
  permutationCovariant : E.PermutationCovariant G 𝔘

/-- A family of regular terms is invariant on its spaces. -/
theorem IsRegular.isInvariant {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) : E.IsInvariant G 𝔘 where
  gauge_invariant X hX z hz q hq _ := hE.gauge_invariant X hX z hz q hq
  translationCovariant := hE.translationCovariant
  permutationCovariant := hE.permutationCovariant

namespace IsInvariant

/-- The invariance on the sets `𝔘` is the one on smaller sets. -/
theorem mono (h : E.IsInvariant G 𝔘) (h𝔘 : ∀ X, 𝔘' X ⊆ 𝔘 X) : E.IsInvariant G 𝔘' where
  gauge_invariant X hX z hz q hq := h.gauge_invariant X hX z hz q (h𝔘 X hq)
  translationCovariant := h.translationCovariant.mono h𝔘
  permutationCovariant := h.permutationCovariant.mono h𝔘

/-- The sum of two invariant families. -/
theorem add (h : E.IsInvariant G 𝔘) (h' : E'.IsInvariant G 𝔘) : (E + E').IsInvariant G 𝔘 where
  gauge_invariant X hX z hz q hq hqr w hw := congrArg₂ (· + ·)
    (h.gauge_invariant X hX z hz q hq hqr w hw) (h'.gauge_invariant X hX z hz q hq hqr w hw)
  translationCovariant X hX hXs u z hz z' hz' q hq hq' := congrArg₂ (· + ·)
    (h.translationCovariant X hX hXs u z hz z' hz' q hq hq')
    (h'.translationCovariant X hX hXs u z hz z' hz' q hq hq')
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' := congrArg₂ (· + ·)
    (h.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')
    (h'.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')

/-- A multiple of an invariant family. -/
theorem smul (h : E.IsInvariant G 𝔘) (r : ℂ) : (r • E).IsInvariant G 𝔘 where
  gauge_invariant X hX z hz q hq hqr w hw :=
    congrArg (r • ·) (h.gauge_invariant X hX z hz q hq hqr w hw)
  translationCovariant X hX hXs u z hz z' hz' q hq hq' :=
    congrArg (r • ·) (h.translationCovariant X hX hXs u z hz z' hz' q hq hq')
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' :=
    congrArg (r • ·) (h.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')

end IsInvariant

end RegularFamily

end WilsonLoop

end CoreLean
