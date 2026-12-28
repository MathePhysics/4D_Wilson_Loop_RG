module

public import CoreLean.WilsonLoop.FixedVolumeGap.Cochain
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorMul
public import CoreLean.WilsonLoop.GaugeGroup.UniversalCover

/-!
# The magnetic flux of a lattice gauge field, and the magnetic projections

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:222–304) labels a gauge field `U` on
the spatial torus by its magnetic flux, the class of `U` in `H²(𝕋³; Γ) ≅ Γ³`, where
`Γ = ker (π : G̃ → G)` is the kernel of the universal covering.  Lift the bond variables to `G̃`;
on a plaquette `p` far from the identity of `G` ("marked", `s(U(∂p)) ≥ δ`) the lifted plaquette
product is arbitrary, and on the other plaquettes it lies on a sheet `z_p V_δ` over the
neighbourhood `{s < δ}` of `1`, for a unique `z_p ∈ Γ` (the element of `Γ` nearest to it, for
small `δ`).  The flux of `U` is read from the periods of a `Γ`-valued `2`-cocycle which equals `z`
away from the marks: [FV] writes it `z - c_b`, with a local correction `c_b` near the marks
(`lem:correction`, `eq:face`).

## The flux classes

This file defines the flux classes of `U` at the threshold `δ` and the range `D`
(`UniversalCover.fluxClasses`): the periods of the `2`-cocycles `w` with values in `Γ` such that,
for some lift `Ũ` of `U`, every plaquette whose base point is farther than `D` from all marked
plaquettes has its lifted product on the sheet `w_p V_δ`, `V_δ` the connected component of `1` in
`π⁻¹{s < δ}` (`UniversalCover.IsFluxCocycle`).  These are the periods of `z - c` for the
corrections `c` supported within `D` of the marks.  Changing the lift changes `w` by a
coboundary, whose periods vanish (`TorusCochain.period_coboundary`).  Two such cocycles differ near
the marks only; [FV] (`lem:correction`, fv:244–260, fv:257) asserts that on its sparse event
(marks in bounded clusters) their difference is a coboundary, so that the class is unique there.
The algebraic half is proved: a difference which is a sum of cocycles supported in boxes not
wrapping around the torus does not change the periods (`TorusCochain.periods_eq_of_sub_eq_sum`,
by the lattice Poincaré lemma `TorusCochain.exists_coboundary_eq_of_isCocycle`); the splitting of
the difference into such cocycles on the sparse event is
`UniversalCover.isBoxCocycleSum_sub_of_isSparse` (`sorry`), and the uniqueness of the class there
is `UniversalCover.fluxClasses_subsingleton_of_isSparse`.  A *flux
labelling* (`FluxLabelling`) is any measurable choice of a flux class where one exists, and
arbitrary (measurable) elsewhere ("any fixed default where the local construction fails",
fv:276); its fibres give the magnetic projections `P_{m,K}` (`FluxLabelling.projection`), the
multiplications by the indicators of the fibres.  Flux labellings exist
(`FluxLabelling.nonempty`, `sorry`).

## Main definitions

* `CoreLean.WilsonLoop.TorusField.IsMarked`, `CoreLean.WilsonLoop.TorusField.IsNearMark`: the
  marked plaquettes `s(U(∂p)) ≥ δ` and the sites within `D` of one.
* `CoreLean.GaugeGroup.UniversalCover.IsLift`, `CoreLean.GaugeGroup.UniversalCover.sheet`: lifts of
  fields to `G̃`, and the sheet `V_δ`.
* `CoreLean.GaugeGroup.UniversalCover.IsFluxCocycle`,
  `CoreLean.GaugeGroup.UniversalCover.fluxClasses`: the flux cocycles and the flux classes.
* `CoreLean.WilsonLoop.FluxLabelling`: a flux labelling; `FluxLabelling.projection`: the magnetic
  projection `P_{m,K}`.

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.zero_mem_fluxClasses_one`: the trivial field has the flux
  class `0`.
* `CoreLean.WilsonLoop.FluxLabelling.nonempty` (`sorry`): flux labellings exist.
* `CoreLean.WilsonLoop.FluxLabelling.isStarProjection_projection`,
  `CoreLean.WilsonLoop.FluxLabelling.finsum_projection`: the magnetic projections are orthogonal
  projections, and they sum to the identity.

## Implementation notes

[FV] reads `z_p` as the element of `Γ` nearest to the lifted product in a bi-invariant metric, on
every plaquette, and makes definite choices of the corrections (orderings of `Γ` at the vertices,
grid faces).  According to [FV] (`lem:correction`, fv:276–277: "the periods agree for all choices
on the common sparse event"), its face label agrees with the flux class here on its accepted event
`𝓔 = 1`, whose probability tends to `1` (`lem:sparse`), so that the limiting projections are the
same; this is [FV]'s claim, recorded in the deviation ledger, not a Lean statement.  Here no choice
is made: the statement of the main theorem holds for every flux labelling.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

namespace TorusField

/-- **A marked plaquette** ([FV] §4, fv:226): `s(U(∂p)) ≥ δ` for the plaquette `p = p_{μν}(x)`. -/
def IsMarked (δ : ℝ) (U : TorusField G n) (μ ν : Fin d) (x : TorusSite n) : Prop :=
  δ ≤ wilsonTerm (U.plaq μ ν x)

/-- **The site `x` is within `D` of a marked plaquette** `p_{μν}(y)`, `μ < ν`. -/
def IsNearMark (δ : ℝ) (D : ℕ) (U : TorusField G n) (x : TorusSite n) : Prop :=
  ∃ μ ν y, μ < ν ∧ U.IsMarked δ μ ν y ∧ TorusSite.IsWithin D x y

end TorusField

end WilsonLoop

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {d : ℕ} {n : Fin d → ℕ}

/-- **A lift of a gauge field to the cover**: `π(Ũ(b)) = U(b)` on every positive bond `b`
([FV] §4, fv:226: one lift per positive bond, its inverse on the reverse bond). -/
def IsLift (Ũ : TorusField c.cover n) (U : TorusField G n) : Prop :=
  ∀ μ x, c.proj (Ũ μ x) = U μ x

/-- The plaquettes of a lift lie over the plaquettes of the field. -/
theorem IsLift.proj_plaq {Ũ : TorusField c.cover n} {U : TorusField G n} (h : c.IsLift Ũ U)
    (μ ν : Fin d) (x : TorusSite n) : c.proj (Ũ.plaq μ ν x) = U.plaq μ ν x := by
  simp [TorusField.plaq, h μ, h ν]

/-- **The sheet `V_δ` over `{s < δ}`**: the connected component of `1` in `π⁻¹{g | s(g) < δ}`.
For small `δ` the set `{s < δ}` is a connected, evenly covered neighbourhood of `1`, and its
preimage is the disjoint union of the translates `γ V_δ`, `γ ∈ Γ`. -/
def sheet (δ : ℝ) : Set c.cover.carrier :=
  connectedComponentIn (c.proj ⁻¹' {g | wilsonTerm g < δ}) 1

/-- **A flux cocycle** of the field `U` with the lift `Ũ` at the threshold `δ` and the range `D`
([FV] §4, `lem:correction`): a `Γ`-valued `2`-cocycle `w` such that every plaquette
`p = p_{μν}(x)`, `μ < ν`, whose base point is farther than `D` from all marked plaquettes has its
lifted product on the sheet `w_p V_δ`.  Away from the marks `w = z`, so `w = z - c` with a
correction `c` supported within `D` of the marks. -/
def IsFluxCocycle (δ : ℝ) (D : ℕ) (U : TorusField G n) (Ũ : TorusField c.cover n)
    (w : TorusCochain c.Γ n) : Prop :=
  TorusCochain.IsCocycle 2 w ∧ ∀ μ ν x, μ < ν → ¬ U.IsNearMark δ D x →
    (c.ι (w {μ, ν} x))⁻¹ * Ũ.plaq μ ν x ∈ c.sheet δ

variable [∀ i, NeZero (n i)]

/-- **The flux classes** of the field `U` at the threshold `δ` and the range `D` ([FV] §4, the face
label `m`): the periods `(m_{μν})_{μ < ν}` of the flux cocycles of `U` for its lifts. -/
def fluxClasses (δ : ℝ) (D : ℕ) (U : TorusField G n) : Set (CoordinatePlane d → c.Γ) :=
  {m | ∃ Ũ, c.IsLift Ũ U ∧ ∃ w, c.IsFluxCocycle δ D U Ũ w ∧ TorusCochain.periods w = m}

/-- **The trivial field has the flux class `0`**, for every `δ > 0`. -/
theorem zero_mem_fluxClasses_one [NeZero N] {δ : ℝ} (hδ : 0 < δ) (D : ℕ) :
    (0 : CoordinatePlane d → c.Γ) ∈ c.fluxClasses δ D (1 : TorusField G n) := by
  have hs : wilsonTerm (1 : G.carrier) = 0 := by
    simp [wilsonTerm, ntr, Matrix.trace_one, NeZero.ne N]
  refine ⟨1, fun μ x ↦ map_one c.proj, 0, ⟨fun S _ ↦ by simp, fun μ ν x _ _ ↦ ?_⟩, map_zero _⟩
  have h1 : (c.ι ((0 : TorusCochain c.Γ n) {μ, ν} x))⁻¹ * TorusField.plaq 1 μ ν x = 1 := by
    simp [TorusField.plaq]
  rw [h1, sheet]
  exact mem_connectedComponentIn (by simp [hs, hδ])

end GaugeGroup.UniversalCover

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ}

/-- **A flux labelling** at the threshold `δ` and the range `D` ([FV] §4, fv:276): a labelling of
the gauge fields on the periodic lattice with sides `n` by `Γ`-valued labels of the coordinate
planes, with measurable fibres, which takes a flux class of `U` (`UniversalCover.fluxClasses`)
whenever `U` has one.  Where `U` has none, the label is an arbitrary default ([FV]: "with any
fixed default where the local construction fails"). -/
structure FluxLabelling (c : G.UniversalCover) (δ : ℝ) (D : ℕ) (n : Fin d → ℕ)
    [∀ i, NeZero (n i)] where
  /-- The label `m(U)`. -/
  toFun : TorusField G n → CoordinatePlane d → c.Γ
  /-- The fibres of the labelling are measurable. -/
  measurableSet_preimage : ∀ m, MeasurableSet (toFun ⁻¹' {m})
  /-- The label is a flux class whenever there is one. -/
  mem_fluxClasses : ∀ U, (c.fluxClasses δ D U).Nonempty → toFun U ∈ c.fluxClasses δ D U

namespace FluxLabelling

variable {c : G.UniversalCover} {δ : ℝ} {D : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]

instance : CoeFun (FluxLabelling c δ D n) fun _ ↦ TorusField G n → CoordinatePlane d → c.Γ :=
  ⟨toFun⟩

variable (c δ D n) in
/-- **Flux labellings exist** ([FV] §4, fv:276), so that the statements quantified over them are
not vacuous.  For a fixed cocycle `w` the set of lifts `Ũ` for which `w` is a flux cocycle is
Borel: it is a finite intersection of the open conditions on the sheet and the closed conditions
of nearness to a mark.  Its image under the covering `Ũ ↦ π ∘ Ũ`, finite-to-one with finitely many
Borel sections, is Borel; so each `{U | m ∈ c.fluxClasses δ D U}` is Borel, and taking the first
such `m` in a fixed order of the finite set `Γ^{planes}` (and `0` where there is none) gives a flux
labelling.  Descriptive set theory of the covering; not yet proved. -/
theorem nonempty : Nonempty (FluxLabelling c δ D n) := by
  sorry

variable [CompactSpace G.carrier]

/-- **The magnetic projection** `P_{m,K}` ([FV] §4, fv:276): the multiplication by the indicator
of the fields with the label `m`, on `L²` of the fields. -/
def projection (ℓ : FluxLabelling c δ D n) (m : CoordinatePlane d → c.Γ) :
    Lp ℂ 2 (torusHaar G n) →L[ℂ] Lp ℂ 2 (torusHaar G n) :=
  Lp.indicatorL ℂ ℂ 2 (torusHaar G n) (ℓ.measurableSet_preimage m)

/-- The magnetic projections are orthogonal projections. -/
theorem isStarProjection_projection (ℓ : FluxLabelling c δ D n) (m : CoordinatePlane d → c.Γ) :
    IsStarProjection (ℓ.projection m) :=
  Lp.isStarProjection_indicatorL _

/-- **The magnetic projections sum to the identity** ([FV] §4, fv:276–285): the fibres of the
labelling are a finite measurable partition of the fields. -/
theorem finsum_projection (ℓ : FluxLabelling c δ D n) : ∑ᶠ m, ℓ.projection m = 1 := by
  have := Fintype.ofFinite (CoordinatePlane d → c.Γ)
  rw [finsum_eq_sum_of_fintype]
  refine Lp.sum_indicatorL _ (fun m m' hmm' ↦ Set.disjoint_left.2 fun U hU hU' ↦ hmm' ?_) ?_
  · exact hU.symm.trans hU'
  · exact Set.eq_univ_of_forall fun U ↦ Set.mem_iUnion.2 ⟨ℓ U, rfl⟩

end FluxLabelling

end WilsonLoop

end CoreLean
