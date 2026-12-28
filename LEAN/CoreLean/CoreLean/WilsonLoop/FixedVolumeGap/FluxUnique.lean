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
flux class is unique.  The proof has two halves: for small `δ` two flux cocycles for one lift
agree away from the marks (`UniversalCover.exists_isFluxCocycle_eq`, the translates of the sheet
are disjoint), and a cocycle supported near a sparse set of sites is a sum of box cocycles
(`TorusCochain.IsCocycle.isBoxCocycleSum_of_support_near`, by clustering).

## Main definitions

* `CoreLean.WilsonLoop.TorusField.marks δ U`: the marked plaquettes `(μ, ν, x)`, `μ < ν`.
* `CoreLean.WilsonLoop.TorusField.IsSparse δ R k U`: every box of radius `R` contains fewer than
  `k` marked plaquettes.
* `CoreLean.WilsonLoop.TorusField.markSites δ U`: the base points of the marked plaquettes.

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.isBoxCocycleSum_sub_of_isSparse` ([FV] `lem:correction`):
  on the sparse event two flux cocycles of a field for one lift differ by a sum of box
  cocycles.
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_subsingleton_of_isSparse`: on the sparse event
  the flux class is unique (for `d ≥ 3`).

## Implementation notes

[FV] uses two forms of the sparse event: no box of the radius `D` contains `k_*` marks (fv:237,
used in the proof of `lem:correction`, fv:248), and the product `𝓔` over the tiles of a grid of
side `B` (fv:239, used for the reflections).  The first is `IsSparse`; it is implied by the second
with the bound `k = 2^d k_*`, for `B` larger than twice the radius (a box of radius `R` meets at
most `2^d` tiles).  The radius `R` of the sparse event ([FV]'s `D`) is chosen after the range `D`
of the flux cocycles ([FV]'s `r`) and the bound `k` on the marks, as in [FV] ("choose `D` larger
than all required ranges", fv:248).  `IsSparse` counts with `Set.ncard`, which is `0` on infinite
sets; it is used on lattices with positive sides only (`NeZero`), where the sets are finite.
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

variable [∀ i, NeZero (n i)] {δ : ℝ} {U : TorusField G n}

open scoped Classical in
/-- **The marked sites**: the base points of the marked plaquettes `p_{μν}(x)`, `μ < ν`. -/
def markSites (δ : ℝ) (U : TorusField G n) : Finset (TorusSite n) :=
  {x | ∃ μ ν, μ < ν ∧ U.IsMarked δ μ ν x}

theorem mem_markSites {x : TorusSite n} :
    x ∈ U.markSites δ ↔ ∃ μ ν, μ < ν ∧ U.IsMarked δ μ ν x := by
  classical
  simp [markSites]

/-- A site is near a mark iff it is within `D` of a marked site. -/
theorem isNearMark_iff {D : ℕ} {x : TorusSite n} :
    U.IsNearMark δ D x ↔ ∃ y ∈ U.markSites δ, TorusSite.IsWithin D x y := by
  simp only [IsNearMark, mem_markSites]
  exact ⟨fun ⟨μ, ν, y, hμν, hm, hy⟩ ↦ ⟨y, ⟨μ, ν, hμν, hm⟩, hy⟩,
    fun ⟨y, ⟨μ, ν, hμν, hm⟩, hy⟩ ↦ ⟨μ, ν, y, hμν, hm, hy⟩⟩

open Finset in
/-- **On the sparse event every box contains few marked sites**: fewer than `k` within `R` of
each site, each marked site being the base point of a marked plaquette. -/
theorem IsSparse.card_filter_markSites_lt {R k : ℕ} (h : U.IsSparse δ R k) (y : TorusSite n) :
    #{x ∈ U.markSites δ | TorusSite.IsWithin R x y} < k := by
  classical
  refine lt_of_le_of_lt ?_ (h y)
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (t := (fun p ↦ p.2.2) ''
    {p ∈ U.marks δ | TorusSite.IsWithin R p.2.2 y}) (fun x hx ↦ ?_) (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))
  rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_markSites] at hx
  obtain ⟨⟨μ, ν, hμν, hm⟩, hxy⟩ := hx
  exact ⟨(μ, ν, x), ⟨⟨hμν, hm⟩, hxy⟩, rfl⟩

end TorusField

end WilsonLoop

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {d : ℕ}

/-- **On the sparse event two flux cocycles differ by a sum of box cocycles** ([FV] §4,
`lem:correction`, fv:244–260, fv:257): for small thresholds `δ`, every range `D` and bound `k`,
there is a radius `R` such that, on every periodic lattice with sides larger than `R` and for
every field on which no box of radius `R` contains `k` marks, the difference of two flux cocycles
`w`, `w'` of the field for one lift is a sum of `2`-cocycles, each supported in a box which does
not wrap around the torus.

The argument of [FV]: for small `δ` the translates `γ V_δ`, `γ ∈ Γ`, of the sheet are disjoint,
so `w = w'` on the plaquettes farther than `D` from the marks (`exists_isFluxCocycle_eq`); on the
sparse event the marked sites fall into clusters of fewer than `k` sites at the scale
`s = 2D + 2`, of diameter at most `(k - 2) s` ("a graph on the marks with edges of length at most
`s` has components of size at most `k` when `(k + 1) s < R`", fv:248, with [FV]'s box radius `D`
written `R` here); the neighbourhoods of distinct clusters are more than `2` apart, so that the
restriction of `w - w'` to each is a cocycle, supported in a box of side `2r + 1`,
`r = (k - 2) s + D` (`TorusCochain.IsCocycle.isBoxCocycleSum_of_support_near`).  The radius is
`R = max ((k - 1) s) (2r + 2)`. -/
theorem isBoxCocycleSum_sub_of_isSparse :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ D k : ℕ, ∃ R : ℕ,
      ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)], (∀ i, R < n i) →
      ∀ (U : TorusField G n), U.IsSparse δ R k → ∀ Ũ : TorusField c.cover n, c.IsLift Ũ U →
      ∀ w w' : TorusCochain c.Γ n, c.IsFluxCocycle δ D U Ũ w → c.IsFluxCocycle δ D U Ũ w' →
        TorusCochain.IsBoxCocycleSum 2 (w - w') := by
  obtain ⟨δ₀, hδ₀, heq⟩ := c.exists_isFluxCocycle_eq
  refine ⟨δ₀, hδ₀, fun δ _ hδ D k ↦ ?_⟩
  refine ⟨max ((k - 1) * (2 * D + 2)) (2 * ((k - 2) * (2 * D + 2) + D) + 2),
    fun n _ hn U hU Ũ _ w w' hw hw' ↦ ?_⟩
  refine (hw.1.sub hw'.1).isBoxCocycleSum_of_support_near (M := U.markSites δ) ?_
    hU.card_filter_markSites_lt (le_max_left _ _) fun i ↦ (le_max_right _ _).trans_lt (hn i)
  -- the difference lives near the marks
  intro S x hS hx
  obtain ⟨μ, ν, hμν, rfl⟩ : ∃ μ ν, μ < ν ∧ S = {μ, ν} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS
    rcases hab.lt_or_gt with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, Finset.pair_comm a b⟩
  by_contra hfar
  exact hx (sub_eq_zero.2 (heq δ hδ D U Ũ w w' hw hw' μ ν x hμν
    fun hnear ↦ hfar (TorusField.isNearMark_iff.1 hnear)))

/-- **The flux class is unique on the sparse event** ([FV] §4, fv:264, fv:276: "the periods
agree for all choices on the common sparse event"), in dimension `d ≥ 3`: for small thresholds
`δ`, every range `D` and bound `k`, there is a radius `R` such that, on every periodic lattice
with sides larger than `R`, a field on which no box of radius `R` contains `k` marks has at most
one flux class.  The flux classes are read from one lift (`fluxClasses_eq_of_isLift`), two flux
cocycles for it differ by a sum of box cocycles (`isBoxCocycleSum_sub_of_isSparse`), which does
not change the periods (`TorusCochain.IsBoxCocycleSum.periods_eq`). -/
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
  exact (hR n hn U hU Ũ hŨ w w' hw hw').periods_eq hd

end GaugeGroup.UniversalCover

end CoreLean
