module

public import CoreLean.WilsonLoop.FixedVolumeGap.BoxDecomposition
public import CoreLean.WilsonLoop.FixedVolumeGap.FluxInvariance
public import CoreLean.WilsonLoop.FixedVolumeGap.Sheet

/-!
# The flux class is unique on the sparse event

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, `lem:sparse`, `lem:correction`,
fv:237–276): if every box of a fixed radius contains few marked plaquettes ("the sparse event",
whose probability tends to `1` by `lem:sparse`), two flux cocycles of a field differ by a sum of
cocycles supported in boxes around the clusters of marks, which are coboundaries there (the
lattice Poincaré lemma); so all the flux cocycles of the field have the same periods, and the
flux class is unique.

## Main definitions

* `CoreLean.WilsonLoop.TorusField.marks δ U`: the marked plaquettes `(μ, ν, x)`, `μ < ν`.
* `CoreLean.WilsonLoop.TorusField.IsSparse δ R k U`: every box of radius `R` contains fewer than
  `k` marked plaquettes.

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.isBoxCocycleSum_sub_of_isSparse` (`sorry`, [FV]
  `lem:correction`): on the sparse event two flux cocycles of a field for one lift differ by a sum
  of box cocycles.
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_subsingleton_of_isSparse`: on the sparse event
  the flux class is unique (for `d ≥ 3`).

## Implementation notes

[FV] uses two forms of the sparse event: no box of the radius `D` contains `k_*` marks (fv:237,
used in the proof of `lem:correction`, fv:248), and the product `𝓔` over the tiles of a grid of
side `B` (fv:239, used for the reflections).  The first is `IsSparse`; it is implied by the second
for `B` larger than twice the radius.  The radius `R` of the sparse event is chosen after the range
`D` of the flux cocycles and the bound `k` on the marks, as in [FV] ("choose `D` larger than all
required ranges", fv:248).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace TorusField

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

/-- **The marked plaquettes** `p_{μν}(x)`, `μ < ν`, `s(U(∂p)) ≥ δ` ([FV] §4, fv:226). -/
def marks (δ : ℝ) (U : TorusField G n) : Set (Fin d × Fin d × TorusSite n) :=
  {p | p.1 < p.2.1 ∧ U.IsMarked δ p.1 p.2.1 p.2.2}

theorem mem_marks {δ : ℝ} {U : TorusField G n} {p : Fin d × Fin d × TorusSite n} :
    p ∈ U.marks δ ↔ p.1 < p.2.1 ∧ U.IsMarked δ p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- **The sparse event** ([FV] §4, fv:237): every box of radius `R` (the sites within `R` of a
site `y` in each periodic coordinate, `TorusSite.IsWithin`) contains fewer than `k` marked
plaquettes, counted by their base points. -/
def IsSparse (δ : ℝ) (R k : ℕ) (U : TorusField G n) : Prop :=
  ∀ y : TorusSite n, {p ∈ U.marks δ | TorusSite.IsWithin R p.2.2 y}.ncard < k

/-- The sparse event is monotone: in the bound on the number of marks and in the radius. -/
theorem IsSparse.mono {δ : ℝ} {R R' k k' : ℕ} {U : TorusField G n} [∀ i, NeZero (n i)]
    (h : U.IsSparse δ R k) (hR : R' ≤ R) (hk : k ≤ k') : U.IsSparse δ R' k' := fun y ↦ by
  refine lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((h y).trans_le hk)
  rintro p ⟨hp, hpy⟩
  exact ⟨hp, hpy.mono hR⟩

/-- **The marks are gauge invariant**. -/
@[simp]
theorem marks_gauge {δ : ℝ} (U : TorusField G n) (u : TorusSite n → G.carrier) :
    (U.gauge u).marks δ = U.marks δ := by
  ext p
  simp [marks]

/-- **The sparse event is gauge invariant**. -/
@[simp]
theorem isSparse_gauge {δ : ℝ} {R k : ℕ} (U : TorusField G n) (u : TorusSite n → G.carrier) :
    (U.gauge u).IsSparse δ R k ↔ U.IsSparse δ R k := by
  simp [IsSparse]

/-- **A field without marks is sparse** for every radius, as soon as `k ≥ 1`. -/
theorem isSparse_of_marks_eq_empty {δ : ℝ} {R k : ℕ} {U : TorusField G n}
    (h : U.marks δ = ∅) (hk : 0 < k) : U.IsSparse δ R k := fun y ↦ by
  simpa [h] using hk

end TorusField

end WilsonLoop

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {d : ℕ}

/-- **On the sparse event two flux cocycles differ by a sum of box cocycles** ([FV] §4,
`lem:correction`, fv:244–260): for small thresholds `δ`, every range `D` and bound `k`, there is
a radius `R` such that, on every periodic lattice with sides larger than `R` and for every field
on which no box of radius `R` contains `k` marks, two flux cocycles `w`, `w'` of the field for one
lift agree on the plaquettes far from the marks, and their difference is a sum of `2`-cocycles,
each supported in a box which does not wrap around the torus.

The argument of [FV]: for small `δ` the translates `γ V_δ`, `γ ∈ Γ`, of the sheet are disjoint,
so `w = w'` on the plaquettes farther than `D` from the marks; on the sparse event the marks fall
into clusters of fewer than `k` marks, linked at the distance `s = 2D + 3` and of diameter at most
`(k - 1) s` ("a graph on the marks with edges of length at most `s` has components of size at
most `k` when `(k + 1) s < D`"); the neighbourhoods of distinct clusters are at distance at least
`2`, so that the restriction of `w - w'` to each is a cocycle, supported in a box of side about
`(k - 1) s + 2 D + 1 < R`.  Not yet proved. -/
theorem isBoxCocycleSum_sub_of_isSparse :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ D k : ℕ, ∃ R : ℕ,
      ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)], (∀ i, R < n i) →
      ∀ (U : TorusField G n), U.IsSparse δ R k → ∀ Ũ : TorusField c.cover n, c.IsLift Ũ U →
      ∀ w w' : TorusCochain c.Γ n, c.IsFluxCocycle δ D U Ũ w → c.IsFluxCocycle δ D U Ũ w' →
        TorusCochain.IsBoxCocycleSum 2 (w - w') := by
  -- the two halves: flux cocycles for one lift agree away from the marks, and a cocycle
  -- supported near a sparse set of sites is a sum of box cocycles
  have _ := @exists_isFluxCocycle_eq
  have _ := @TorusCochain.IsCocycle.isBoxCocycleSum_of_support_near.{0}
  sorry

/-- **The flux class is unique on the sparse event** ([FV] §4, fv:264, fv:276: "the periods
agree for all choices on the common sparse event"), in dimension `d ≥ 3`: for small thresholds
`δ`, every range `D` and bound `k`, there is a radius `R` such that, on every periodic lattice
with sides larger than `R`, a field on which no box of radius `R` contains `k` marks has at most
one flux class.  The flux classes are read from one lift (`fluxClasses_eq_of_isLift`), two flux
cocycles for it differ by a sum of box cocycles (`isBoxCocycleSum_sub_of_isSparse`), and such a
sum has zero periods (`TorusCochain.IsBoxCocycleSum.periods_eq_zero`). -/
theorem fluxClasses_subsingleton_of_isSparse (hd : 2 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ D k : ℕ, ∃ R : ℕ,
      ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)], (∀ i, R < n i) →
      ∀ (U : TorusField G n), U.IsSparse δ R k → (c.fluxClasses δ D U).Subsingleton := by
  obtain ⟨δ₀, hδ₀, h⟩ := c.isBoxCocycleSum_sub_of_isSparse (d := d)
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ D k ↦ ?_⟩
  obtain ⟨R, hR⟩ := h δ hδ hδδ₀ D k
  refine ⟨R, fun n _ hn U hU ↦ ?_⟩
  obtain ⟨Ũ, hŨ⟩ := c.exists_isLift U
  rw [c.fluxClasses_eq_of_isLift hŨ]
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  have := (hR n hn U hU Ũ hŨ w w' hw hw').periods_eq_zero hd
  rwa [map_sub, sub_eq_zero] at this

end GaugeGroup.UniversalCover

end CoreLean
