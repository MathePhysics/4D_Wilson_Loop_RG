module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.WordExpansionStep

@[expose] public section

/-!
# The expansion of the word of a family with insertions at the step

[WL] `lem:word-expansion` for every family `𝔅` of arcs, with the insertions of its members.  In
[WL] (`def:dressed-loop`(iii)) the insertion `Y_W` of a member is a function of the pair
`(𝐔, 𝐉)` on its dependence set `X^+_W`, covariant under the gauge transformations
(`eq:covariance-law`, `IsCovariantInsertion`), and the word of the step `k` at the configuration
of integration is evaluated with the insertions at the pairs `(U, J(U))` of that configuration.
"The expansion of a word" ([WL] `sec:localisation-expansion`) observes that, by the covariance of
its factors, the word is gauge invariant, so that it is the word at `e^{iη𝐇(1, B')}U_{k+1}` and its
pairs, a gauge transform of the minimal configuration at the block field (Core
`thm:background-field`(iii)); in the parameters `s` the configuration becomes
`e^{iη𝐇(s, B')}U_{k+1}` and the insertions are taken at its pairs, the *moved pairs*
(`LocalisationField.movedPair`).  This file proves the expansion `Σ_𝔜 w(𝔅, 𝔜)` of the word in
that form, for a local field (`IsArcFamily.word_eq_sum_of_move_eq_smul`) and at the step
(`HistoryTests.BoundaryChangeStep.IsLocalisationField.word_blockBackground_eq_sum` and its forms at
the configuration of integration).

## Main definitions

* `CoreLean.WilsonLoop.LocalisationField.movedPair`: the pair `(𝐔_s, J(𝐔_s))|_X` of the moved
  configuration `𝐔_s = e^{iη𝐇(s, B')}U` and its current.
* `CoreLean.WilsonLoop.LocalisationField.AnalyticOnMovedPairs`: the moved pairs on a polydisc lie
  in the domain of an insertion, along which it is analytic (the consequence of
  `def:dressed-loop`(iii) and `eq:expansion-condition` which `lem:word-expansion` uses);
  `CoreLean.WilsonLoop.CovariantInsertionFamily.AnalyticOnMovedPairs`: the same for the insertion
  of every member of a family (`CovariantInsertionFamily`).
* `CoreLean.WilsonLoop.CovariantInsertionFamily.atMovedPairs`: the insertions of a family at the
  moved pairs; `CoreLean.WilsonLoop.CovariantInsertionFamily.nbhd`: the neighbourhoods
  `siteNbhd X_W 1` of the dependence sets, the sets of the insertions in the expansion.

## Main statements

* `CoreLean.WilsonLoop.PairOn.ofCurrent_congr`: the pair of a configuration on `X` reads the
  configuration within the distance `1` of `X` only (`current_congr_of_eqOnBondsIn`).
* `CoreLean.WilsonLoop.LocalisationField.IsLocal.dependsOnTouching_movedPair`,
  `CoreLean.WilsonLoop.LocalisationField.IsLocal.dependsOnTouching_movedPair_meeting`: at a local
  field the moved pair on `X` reads the components touching the cubes which meet `siteNbhd X 1`.
* `CoreLean.WilsonLoop.IsArcFamily.word_eq_sum_of_move_eq_smul`: [WL] `lem:word-expansion` for a
  family with covariant insertions, at a gauge field of which the moved field is a gauge
  transform, and `CoreLean.WilsonLoop.CovariantInsertionFamily.word_eq_sum_of_move_eq_smul`: the
  same for the insertions of a family on gauge invariant domains;
  `CoreLean.WilsonLoop.IsArcFamily.prod_ntrL_hol_eq_sum_of_move_eq_smul`: its case `𝔅 = ∅`, with
  the zero insertions `0` (`CovariantInsertionFamily.instZero`), through
  `CoreLean.WilsonLoop.IsArcFamily.prod_ntrL_hol_eq_sum_of_word_eq_sum`, by which every statement
  for `𝔅 = ∅` is derived;
  `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_movedPair_empty`: the term of `𝔜 = ∅`
  is the word at `U` and its pairs.
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.word_blockBackground_eq_sum`,
  `IsLocalisationField.word_oldBackground_eq_sum`,
  `IsLocalisationField.word_oldBackground_eq_sum_of_mem_fluctDomain`,
  `CoreLean.WilsonLoop.LocalisationNumbers.IsCoordinateThreshold.word_oldBackground_eq_sum`,
  `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum`:
  [WL] `lem:word-expansion` at the step `n`, at the minimal configuration at the block field and
  at the configuration of integration, in the settings of the localisation expansion and of
  `thm:step-identity`.  The statements for `𝔅 = ∅` are in `Core/StepLocalisationWords.lean`.

## Implementation notes

* **The range.**  The components which touch a member are those which meet the neighbourhood
  `siteNbhd X_W 1` of its dependence set (`IsLocal.dependsOnTouching_movedPair_meeting`): the
  current on the bonds of `X^+_W` reads the move on the bonds within the distance `1` of
  `X^+_W`.  [WL] asks the interior of the component to meet `X^+_W`; with `X^+_W` itself the
  expansion can fail, the enlargement by one is needed (tentative: noted at the source).
* **The analyticity** of the insertions along the moved pairs is a hypothesis,
  `LocalisationField.AnalyticOnMovedPairs`: in [WL] it follows from the holomorphy of `Y_W` on
  the space of the step on `X^+_W` (`def:dressed-loop`(iii), `eq:production-space`) and from
  `eq:expansion-condition`, by which the moved pairs lie in that space for `|s(Δ)| ≤ e^{κ₁}`.
  The analytic clause follows from the holomorphy of the insertions, in either sense of the Core,
  by the constructors of `Core/MovedPairAnalytic.lean`
  (`LocalisationField.AnalyticOnMovedPairs.of_holomorphicAlong`, `.of_holomorphicOn`, and their
  family forms), which prove that the moved pairs are analytic.  Only the membership of the moved
  pairs in the domains ([WL] l.1527, `CovariantInsertionFamily.MovedPairsMemDomains`) remains a
  debt: the space of the step (Core `def:evaluation-pairs`) is not formalised.
* **The domains.**  The insertions are covariant on sets `D_W` of pairs (`IsCovariantInsertion`);
  at the step these sets are gauge invariant (`PairOn.IsGaugeInvariant`), as [WL]'s `𝒟_W`, so
  that the pairs of the minimal configuration lie in `D_W` with the moved pair at `s = 1`
  (`AnalyticOnMovedPairs.ofCurrent_mem_of_move_eq_smul`).  The statements at the step take the
  insertions as one `CovariantInsertionFamily`; the general
  `IsArcFamily.word_eq_sum_of_move_eq_smul` takes them loose, with covariant insertions on any
  sets `D_W` containing the pairs of `V`.
* **The locality of the tensors `Y_G`**, the last sentence of `lem:word-expansion`, is not stated
  for the insertions; it is an open debt (for the transports alone,
  `IsArcFamily.groupTensor_moveTransport_congr_right`).
* **The spacing** `a` of the current is a parameter: [WL] takes the insertions at the
  configuration and its current "both in fine units".

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`, `def:dressed-loop`(iii)
  (`eq:production-space`, `eq:covariance-law`); Section `sec:localisation-expansion`: (a)–(c),
  "The expansion of a word", `lem:word-expansion`, `eq:word-expansion`, `eq:expansion-condition`.
* The Core (`BALABAN_CORE.tex`): `def:current`, `eq:current-covariance`, `thm:background-field`,
  `prop:action-fluctuation`.
-/

open Finset Metric PiTensorProduct SimpleGraph

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-! ### The pair of a configuration reads the configuration near its set -/

section Current

variable [NeZero n]

/-- **The current at an inner bond reads the configuration on the bonds of the set only**: if two
configurations agree on the bonds of `D` (`EqOnBondsIn`), their currents agree at the bonds of `D`
all of whose plaquettes lie in `D` (`innerBondsIn`, Core `def:support`(i)), since the current
`J(U)(μ, x)` reads the plaquettes `p_{νμ}(x)`, `p_{νμ}(x - e_ν)` and the bonds `(ν, x - e_ν)`
(`current_congr`). -/
theorem current_congr_of_eqOnBondsIn (a : ℂ) (hG : G.LieInput) {D : Finset (Site n)}
    {U U' : Config N n} (h : EqOnBondsIn D U U') {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    current a hG U b.1 b.2 = current a hG U' b.1 b.2 := by
  refine current_congr a hG fun ν hν ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
  obtain ⟨hx, hxν, -, -⟩ := plaqCorners_subset_iff.1 h₂
  exact ⟨plaq_congr_of_bondsIn h h₁, plaq_congr_of_bondsIn h h₂,
    h (ν, b.2 - unit n ν) (mem_bondsIn.2 ⟨hx, hxν⟩)⟩

/-- The corners of a plaquette `p_{νμ}(y)`, `ν ≠ μ`, with a corner in `X`, lie within the
`ℓ^∞`-distance `1` of `X` (`touch_of_corners`). -/
theorem plaqCorners_subset_siteNbhd {X : Finset (Site n)} {x y : Site n} {μ ν : Fin 4}
    (hνμ : ν ≠ μ) (hx : x ∈ X) (hxy : x ∈ plaqCorners y ν μ) : plaqCorners y ν μ ⊆ siteNbhd X 1 :=
  fun z hz ↦ mem_siteNbhd.2 ⟨x, hx, Blocks.dinf_le_iff.2 <| Cubes.near_iff.1 <|
    touch_of_corners hνμ (by simpa [plaqCorners] using hz) (by simpa [plaqCorners] using hxy)⟩

/-- **The bonds at the sites of `X` are inner bonds of the neighbourhood of radius `1` of `X`**:
the plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)` have the corner `x`. -/
theorem mk_mem_innerBondsIn_siteNbhd {X : Finset (Site n)} {x : Site n} (hx : x ∈ X) (μ : Fin 4) :
    (μ, x) ∈ innerBondsIn (siteNbhd X 1) :=
  mem_innerBondsIn.2 fun _ hν ↦
    ⟨plaqCorners_subset_siteNbhd hν hx (mem_plaqCorners_self _ _ _),
      plaqCorners_subset_siteNbhd hν hx (by simp [plaqCorners])⟩

/-- **The pair of a configuration on `X` reads the configuration within the distance `1` of `X`
only** (Core `def:current`: the current at a bond reads the plaquettes which contain it): if two
configurations agree on the bonds of the neighbourhood `siteNbhd X 1`, their pairs
`(U|_X, J(U)|_X)` agree. -/
theorem PairOn.ofCurrent_congr (a : ℂ) (hG : G.LieInput) {X : Finset (Site n)}
    {U U' : Config N n} (h : EqOnBondsIn (siteNbhd X 1) U U') :
    PairOn.ofCurrent a hG X U = PairOn.ofCurrent a hG X U' := by
  ext b : 2
  · exact h b.1 (bondsIn_mono (subset_siteNbhd X 1) b.2)
  · exact current_congr_of_eqOnBondsIn a hG h
      (mk_mem_innerBondsIn_siteNbhd (mem_bondsIn.1 b.2).1 b.1.1)

end Current

/-- The cube of a site of `S` meets `S`. -/
theorem CubeGrid.cubeOf_mem_meeting [NeZero n] {g : CubeGrid n} {S : Finset (Site n)}
    {x : Site n} (hx : x ∈ S) : g.cubeOf x ∈ g.meeting S :=
  mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩

/-! ### The moved pairs -/

namespace LocalisationField

variable [NeZero n] {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] (H : LocalisationField G n m ι)
  (a : ℂ) (hG : G.LieInput) (η : ℂ) (U : GField G n)
  (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ)

/-- **The moved pair on `X`** ([WL] `def:dressed-loop`(iii) and `sec:localisation-expansion`,
"The expansion of a word": `Φ_𝔅(s)` is the word at `e^{iη𝐇(s, B')}U_{k+1}` "with its current"):
the pair `(𝐔, J(𝐔))|_X` of the configuration `𝐔 = e^{iη𝐇(s, B')}U`
(`AverageHolo.moveC`) and of its current at the spacing `a`, on the bonds of `X`.  The insertion
of a member `W` is evaluated at the moved pairs on its dependence set `X^+_W`. -/
noncomputable def movedPair (X : Finset (Site n)) (s : ι → ℂ) : PairOn N X :=
  PairOn.ofCurrent a hG X (AverageHolo.moveC U.toConfig (η • H s B'))

variable {B'}

/-- **At the parameters `0` the moved pair is the pair of `U`** ([WL] (a): `𝐇(0, B') = 0`). -/
theorem movedPair_zero_left (hB' : ‖B'‖ < H.fieldRadius) (X : Finset (Site n)) :
    H.movedPair a hG η U B' X 0 = PairOn.ofCurrent a hG X U.toConfig := by
  rw [movedPair, H.toFun_zero_left B' hB', smul_zero, AverageHolo.moveC_zero]

/-- **Where the move has values in `𝔤`, the moved pair is the pair of the moved gauge field**
([WL] (a′): at `s = 1` the configuration `e^{iη𝐇(1, B')}U_{k+1}` is a gauge field). -/
theorem movedPair_eq_move {s : ι → ℂ} (hmem : ∀ μ x, (η • H s B') μ x ∈ G.lie)
    (X : Finset (Site n)) :
    H.movedPair a hG η U B' X s = PairOn.ofCurrent a hG X (U.move (η • H s B') hmem).toConfig :=
  rfl

variable (B') {X : Finset (Site n)}

/-- **An insertion analytic along the moved pairs** ([WL] `def:dressed-loop`(iii) and the
hypothesis `eq:expansion-condition` of `lem:word-expansion`): for the polydisc `‖s‖ < r` of the
parameters, the moved pairs on `X` lie in the set `D` of pairs on which the insertion `Y` is
defined, and `s ↦ Y(𝐔_s, J(𝐔_s))` is analytic there.

In [WL] this is derived: `Y_W` is defined and holomorphic on the space of the step on `X^+_W`
(`def:dressed-loop`(iii), `eq:production-space`), and under `eq:expansion-condition` the moved
pair is a point of that space for `|s(Δ)| ≤ e^{κ₁}`.  The analytic clause follows from the
holomorphy of the insertion by the constructors of `Core/MovedPairAnalytic.lean`
(`AnalyticOnMovedPairs.of_holomorphicAlong`, `.of_holomorphicAlong_univ`, `.of_holomorphicOn`),
which take the clause `mapsTo` as a hypothesis: the membership of the moved pairs in the domain
([WL] l.1527) remains a debt, the space of the step (Core `def:evaluation-pairs`) not being
formalised. -/
structure AnalyticOnMovedPairs (r : ℝ) (D : Set (PairOn N X)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Y : PairOn N X → E) : Prop where
  /-- The moved pairs on the polydisc lie in the domain of the insertion. -/
  mapsTo : Set.MapsTo (H.movedPair a hG η U B' X) (ball 0 r) D
  /-- The insertion at the moved pairs is analytic on the polydisc. -/
  analyticOnNhd : AnalyticOnNhd ℂ (fun s ↦ Y (H.movedPair a hG η U B' X s)) (ball 0 r)

variable {H a hG η U B'}

/-- On a polydisc of a radius `r > 1` the moved pair at `s = 1` lies in the domain. -/
theorem AnalyticOnMovedPairs.movedPair_one_mem {r : ℝ} {D : Set (PairOn N X)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Y : PairOn N X → E}
    (hY : H.AnalyticOnMovedPairs a hG η U B' r D Y) (hr : 1 < r) :
    H.movedPair a hG η U B' X 1 ∈ D :=
  hY.mapsTo <| mem_ball_zero_iff.2 <| (pi_norm_const_le (1 : ℂ)).trans_lt (by simpa using hr)

/-- **The pair of a gauge field of which the moved field is a gauge transform lies in a gauge
invariant domain** ([WL] `sec:localisation-expansion`, "The expansion of a word"): if the moved
field `e^{iη𝐇(1, B')}U` is a gauge transform `u • V` and the moved pairs on a polydisc of a radius
`r > 1` lie in a gauge invariant set `D`, then so does the pair of `V`. -/
theorem AnalyticOnMovedPairs.ofCurrent_mem_of_move_eq_smul {r : ℝ} {D : Set (PairOn N X)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Y : PairOn N X → E}
    (hY : H.AnalyticOnMovedPairs a hG η U B' r D Y) (hr : 1 < r) (hD : PairOn.IsGaugeInvariant G D)
    (hmem : ∀ μ x, (η • H 1 B') μ x ∈ G.lie) {V : GField G n} {u : GaugeTransform G.carrier n}
    (hV : U.move (η • H 1 B') hmem = u • V) : PairOn.ofCurrent a hG X V.toConfig ∈ D := by
  have h₁ := hY.movedPair_one_mem hr
  rwa [H.movedPair_eq_move a hG η U hmem, hV, PairOn.ofCurrent_toConfig_smul,
    hD.smul_mem_iff] at h₁

variable (a hG η U) [DecidableEq ι] {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι}
  {Δ' : Fin 4 → Site m → ι}

/-- **At a local field the moved pair on `X` is local** ([WL] `sec:localisation-expansion`, the
remark after `eq:parameter-expansion`, for the insertion of a member: it "has its value at
`U_{k+1}` unless the interior of a component meets" its dependence set): at a field
`‖B'‖ < ε`, if the cubes `Δ` of the positive bonds with initial site within the distance `1` of
`X` lie in `D`, the moved pair on `X` depends on the parameters of the components touching `D`
only.  The pair reads the moved configuration on the bonds of `X` and its current there, which
reads the configuration within the distance `1` of `X` (`PairOn.ofCurrent_congr`); at each such
bond the move reads the component of its cube only (`IsLocal.dependsOnTouching`).

For a grid with the cube of the initial site, `D` is the set of the cubes which meet the
neighbourhood `siteNbhd X 1` (`IsLocal.dependsOnTouching_movedPair_meeting`): the dependence set
`X^+_W` enlarged by one, not `X^+_W` itself as in [WL]. -/
theorem IsLocal.dependsOnTouching_movedPair (hH : H.IsLocal Γ Δ Δ') (hB' : ‖B'‖ < H.fieldRadius)
    {X : Finset (Site n)} {D : Finset ι} (hD : ∀ μ y, y ∈ siteNbhd X 1 → Δ μ y ∈ D) :
    ParamExp.DependsOnTouching Γ D (H.movedPair a hG η U B' X) := by
  intro S p hp
  refine PairOn.ofCurrent_congr a hG fun b hb ↦ ?_
  have := (hH.dependsOnTouching hB' b.1 b.2).mono
    (singleton_subset_iff.2 (hD _ _ (mem_bondsIn.1 hb).1)) S p hp
  simp only [AverageHolo.moveC, Pi.smul_apply, this]

/-- **At a local field of a grid the moved pair on `X` reads the components touching the cubes
which meet `siteNbhd X 1`** ([WL] `sec:localisation-expansion`, the remark after
`eq:parameter-expansion`), for the locality with the cube of the initial site of each bond
(`IsLocal.dependsOnTouching_movedPair`).

This departs from [WL], where a component touches a member if its interior meets `X^+_W`: the
pair on `X^+_W` holds the current, which at a bond of `X^+_W` reads the configuration on the
bonds within the distance `1` of it, and so the move on the cubes which meet the neighbourhood of
radius `1` of `X^+_W`.  A component which misses `X^+_W` but comes within the distance `1` of it
can change the insertion.  The enlargement is harmless in [WL]'s estimates (`8M + 1` is less than
the side of the cubes).  That [WL]'s relation is too small is a suspected error of the source,
tentative until the estimates which use it are formalised. -/
theorem IsLocal.dependsOnTouching_movedPair_meeting {g : CubeGrid n}
    {H : LocalisationField G n m g.Idx} {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) (fun _ x ↦ g.cubeOf x) Δ')
    (hB' : ‖B'‖ < H.fieldRadius) (X : Finset (Site n)) :
    ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (siteNbhd X 1))
      (H.movedPair a hG η U B' X) :=
  hH.dependsOnTouching_movedPair a hG η U hB' fun _ _ hy ↦ CubeGrid.cubeOf_mem_meeting hy

end LocalisationField

/-! ### The insertions of a family at the moved pairs -/

namespace CovariantInsertionFamily

section Moved

variable [NeZero n] {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {𝕜 : Type*}
  [NontriviallyNormedField 𝕜] {κ : Type*} {γ : κ → List (Bond n)} {𝒜 : κ → Type*}
  [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ}
  {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (ℐ : CovariantInsertionFamily 𝕜 γ ρ ints 𝔅)

/-- **The neighbourhoods of the dependence sets**: the sites `siteNbhd X_W 1` within the distance
`1` of the dependence set of each group, which the moved pair on `X_W` reads
(`LocalisationField.IsLocal.dependsOnTouching_movedPair_meeting`); the cubes which meet them are
those of the insertion of `W` in the expansion of the word. -/
def nbhd : Q → Finset (Site n) :=
  fun W ↦ siteNbhd (ℐ.X W) 1

@[simp]
theorem nbhd_apply (W : Q) : ℐ.nbhd W = siteNbhd (ℐ.X W) 1 :=
  rfl

/-- **The insertions at the moved pairs** ([WL] `sec:localisation-expansion`, "The expansion of a
word": the factors of `Φ_𝔅(s)` are evaluated at `e^{iη𝐇(s, B')}U` with its current): at the
parameters `s`, the insertion of each member `W ∈ 𝔅` at the moved pair on `X_W`
(`LocalisationField.movedPair`). -/
noncomputable def atMovedPairs (H : LocalisationField G n m ι) (a : ℂ) (hG : G.LieInput) (η : ℂ)
    (U : GField G n) (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) :
    (ι → ℂ) → ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1 :=
  fun s W ↦ ℐ.Y W (H.movedPair a hG η U B' (ℐ.X W) s)

@[simp]
theorem atMovedPairs_apply (H : LocalisationField G n m ι) (a : ℂ) (hG : G.LieInput) (η : ℂ)
    (U : GField G n) (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) (s : ι → ℂ) (W : 𝔅) :
    ℐ.atMovedPairs H a hG η U B' s W = ℐ.Y W (H.movedPair a hG η U B' (ℐ.X W) s) :=
  rfl

end Moved

/-! ### Families of insertions analytic along the moved pairs -/

variable [NeZero n] {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {κ : Type*}
  {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)] {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ} {Q : Type*}
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 𝔅' : Finset Q}
  {ℐ : CovariantInsertionFamily ℂ γ ρ ints 𝔅} {H : LocalisationField G n m ι} {a : ℂ}
  {hG : G.LieInput} {η : ℂ} {U : GField G n} {B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}
  {r : ℝ}

/-- **The insertions of a family analytic along the moved pairs** ([WL] `def:dressed-loop`(iii)
and the hypothesis `eq:expansion-condition` of `lem:word-expansion`): the insertion of every
member is analytic along the moved pairs on its dependence set, on the polydisc `‖s‖ < r`
(`LocalisationField.AnalyticOnMovedPairs`, `analyticOnMovedPairs_iff`).  It follows from the
holomorphy of the insertions and the membership of the moved pairs in their domains
(`CovariantInsertionFamily.AnalyticOnMovedPairs.of_holomorphicAlong`, `.of_holomorphicOn` in
`Core/MovedPairAnalytic.lean`); that membership (`CovariantInsertionFamily.MovedPairsMemDomains`,
[WL] l.1527) remains a debt. -/
def AnalyticOnMovedPairs (ℐ : CovariantInsertionFamily ℂ γ ρ ints 𝔅)
    (H : LocalisationField G n m ι) (a : ℂ) (hG : G.LieInput) (η : ℂ) (U : GField G n)
    (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) : Prop :=
  ∀ W ∈ 𝔅, H.AnalyticOnMovedPairs a hG η U B' r (ℐ.D W) (ℐ.Y W)

theorem analyticOnMovedPairs_iff :
    ℐ.AnalyticOnMovedPairs H a hG η U B' r ↔
      ∀ W ∈ 𝔅, H.AnalyticOnMovedPairs a hG η U B' r (ℐ.D W) (ℐ.Y W) :=
  Iff.rfl

/-- The zero insertions are analytic along the moved pairs. -/
theorem analyticOnMovedPairs_zero :
    (0 : CovariantInsertionFamily ℂ γ ρ ints 𝔅).AnalyticOnMovedPairs H a hG η U B' r :=
  analyticOnMovedPairs_iff.2 fun _ _ ↦
    ⟨fun _ _ ↦ Set.mem_univ _, by simpa using analyticOnNhd_const⟩

/-- The insertions of a subfamily are analytic along the moved pairs if those of the family are. -/
theorem AnalyticOnMovedPairs.mono (hℐ : ℐ.AnalyticOnMovedPairs H a hG η U B' r) (h : 𝔅' ⊆ 𝔅) :
    (ℐ.mono h).AnalyticOnMovedPairs H a hG η U B' r :=
  analyticOnMovedPairs_iff.2 fun W hW ↦ analyticOnMovedPairs_iff.1 hℐ W (h hW)

end CovariantInsertionFamily

/-! ### The expansion of the word of a family with covariant insertions -/

section Expansion

open CyclicArc

variable [NeZero n] {m : ℕ} [NeZero m] (hG : G.LieInput) (g : CubeGrid n)
  {H : LocalisationField G n m g.Idx} (η : ℂ) (U : GField G n)
  {B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) {γ : κ → List (Bond n)} {Q : Type*} [DecidableEq Q]
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (bc : Bond n → Finset g.Idx) (dep : Q → Finset (Site n)) {Δ : Fin 4 → Site n → g.Idx}
  {Δ' : Fin 4 → Site m → g.Idx}

/-- **[WL] `lem:word-expansion` for a family with insertions, at a gauge transform of the moved
field** ([WL] `sec:localisation-expansion`, "The expansion of a word", `eq:word-expansion`): let
`𝐇` be a local field and `‖B'‖ < ε` a field at which the move `η𝐇(1, B')` has values in `𝔤` and
the moved field `e^{iη𝐇(1, B')}U` is a gauge transform `u • V` of a gauge field `V` (at the step
`k`, `V` the minimal configuration at the block field and `U = U_{k+1}`, (a′)).  Let `𝔅` be a
family of arcs of closed loops `γ_c`, with class functions `τ_c` (the normalised traces) and the
insertions `Y_W` of its members, functions of the pairs on sets `X_W` (the dependence sets
`X^+_W`) covariant on sets `D_W` of pairs ([WL] `def:dressed-loop`(iii), `eq:covariance-law`),
analytic along the moved pairs on a polydisc of a radius `r > 1`
(`LocalisationField.AnalyticOnMovedPairs`, owed to `eq:expansion-condition`), with the pairs of
`V` in `D_W`.  Then the word of `𝔅` at the transports `π_c(V(b))` and the insertions
`Y_W(V|_{X_W}, J(V)|_{X_W})` is `Σ_𝔜 w(𝔅, 𝔜)`: the sum over the active families `𝔜` of
components (`CubeGrid.activeFamilies`) of the terms formed with the transports
`π_c(e^{iη𝐇(s, B')}U(b))` and the insertions `Y_W` at the moved pairs
(`LocalisationField.movedPair`).  The sets `dep W` of cubes of the insertions are any sets whose
cubes `g.meeting (dep W)` contain the cubes `Δ` of the bonds within the distance `1` of `X_W`
(for the cube of the initial site, `dep W = siteNbhd X_W 1`,
`IsLocal.dependsOnTouching_movedPair_meeting`).

The word is gauge invariant, by the covariance of the insertions
(`IsArcFamily.word_ofCurrent_smul`), so that it is the word at the moved field and its pairs, at
`s = 1`, which `IsArcFamily.word_moveTransport_one_eq_sum` expands.

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` depends on the
fluctuation field and on `U_{k+1}` only on the components of `G`, along its pieces and on the
dependence sets of `𝔅(G)`) is not stated here, and is an open debt; for the transports alone it
is `IsArcFamily.groupTensor_moveTransport_congr_right`. -/
theorem IsArcFamily.word_eq_sum_of_move_eq_smul
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily] (h : IsArcFamily ints 𝔅)
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hB' : ‖B'‖ < H.fieldRadius)
    (hbc : ∀ b, Δ b.posCoord.1 b.posCoord.2 ∈ bc b) {x : κ → Site n}
    (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ} (hτ : ∀ c, IsClassFunction (τ c)) (a : ℂ)
    {X : Q → Finset (Site n)} {D : ∀ W, Set (PairOn N (X W))}
    {Y : ∀ W, PairOn N (X W) → ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (hY : ∀ W ∈ 𝔅, IsCovariantInsertion ℂ γ (fun c ↦ (π c).toGL) (ints W) (D W) (Y W))
    (hdep : ∀ W ∈ 𝔅, ∀ μ y, y ∈ siteNbhd (X W) 1 → Δ μ y ∈ g.meeting (dep W)) {r : ℝ}
    (hr : 1 < r) (hYa : ∀ W ∈ 𝔅, H.AnalyticOnMovedPairs a hG η U B' r (D W) (Y W))
    {V : GField G n} {u : GaugeTransform G.carrier n} (hmem : ∀ μ x, (η • H 1 B') μ x ∈ G.lie)
    (hV : U.move (η • H 1 B') hmem = u • V)
    (hVD : ∀ W ∈ 𝔅, PairOn.ofCurrent a hG (X W) V.toConfig ∈ D W) :
    h.word τ (fun c b ↦ (π c (V.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (fun W ↦ Y W (PairOn.ofCurrent a hG (X W) V.toConfig)) =
      ∑ 𝔜 ∈ g.activeFamilies ints 𝔅 bc dep,
        h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π)
          (fun s W ↦ Y W (H.movedPair a hG η U B' (X W) s)) 𝔜 := by
  have hmove (W : Q) : H.movedPair a hG η U B' (X W) 1 =
      PairOn.ofCurrent a hG (X W) (u • V).toConfig := by
    rw [H.movedPair_eq_move a hG η U hmem, hV]
  have hword := h.word_ofCurrent_smul hγ hτ hY a hG u hVD fun W hW ↦
    hmove W ▸ (hYa W hW).movedPair_one_mem hr
  simp only [UnitaryRep.coe_toGL] at hword
  rw [← hword, ← h.word_moveTransport_one_eq_sum hG g η U π bc dep hH hB' hbc τ
    (fun W ↦ (hH.dependsOnTouching_movedPair a hG η U hB' (hdep W W.2)).comp_left (Y W))
    hr fun W ↦ (hYa W W.2).analyticOnNhd]
  refine congrArg₂ (fun u Y ↦ h.word τ u Y) ?_ ?_
  · funext c b
    rw [H.moveTransport_eq_move hG η U π hmem, hV]
  · funext W
    rw [hmove]

/-- **[WL] `lem:word-expansion` for a family with its insertions, at a gauge transform of the
moved field** ([WL] `sec:localisation-expansion`, "The expansion of a word", `eq:word-expansion`):
`IsArcFamily.word_eq_sum_of_move_eq_smul` for the insertions `ℐ` of the family
(`CovariantInsertionFamily`), on gauge invariant domains `D_W` as [WL]'s `𝒟_W`.  The pairs of `V`
lie in the domains, since the moved pairs at `s = 1` do and `V` is a gauge transform of the moved
field (`LocalisationField.AnalyticOnMovedPairs.ofCurrent_mem_of_move_eq_smul`).

The locality clause of the last sentence of `lem:word-expansion` is not stated here, and is an
open debt. -/
theorem CovariantInsertionFamily.word_eq_sum_of_move_eq_smul
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily] (h : IsArcFamily ints 𝔅)
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hB' : ‖B'‖ < H.fieldRadius)
    (hbc : ∀ b, Δ b.posCoord.1 b.posCoord.2 ∈ bc b) {x : κ → Site n}
    (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ} (hτ : ∀ c, IsClassFunction (τ c)) (a : ℂ)
    (ℐ : CovariantInsertionFamily ℂ γ (fun c ↦ (π c).toGL) ints 𝔅)
    (hdep : ∀ W ∈ 𝔅, ∀ μ y, y ∈ ℐ.nbhd W → Δ μ y ∈ g.meeting (dep W)) {r : ℝ}
    (hr : 1 < r) (hYa : ℐ.AnalyticOnMovedPairs H a hG η U B' r) {V : GField G n}
    {u : GaugeTransform G.carrier n} (hmem : ∀ μ x, (η • H 1 B') μ x ∈ G.lie)
    (hV : U.move (η • H 1 B') hmem = u • V) :
    h.word τ (fun c b ↦ (π c (V.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG V.toConfig) =
      ∑ 𝔜 ∈ g.activeFamilies ints 𝔅 bc dep,
        h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π)
          (ℐ.atMovedPairs H a hG η U B') 𝔜 :=
  have hYa := CovariantInsertionFamily.analyticOnMovedPairs_iff.1 hYa
  h.word_eq_sum_of_move_eq_smul hG g η U π bc dep hH hB' hbc hγ hτ a ℐ.isCovariant hdep hr hYa
    hmem hV fun W hW ↦
      (hYa W hW).ofCurrent_mem_of_move_eq_smul hr (ℐ.isGaugeInvariant W hW) hmem hV

/-- **The term of `𝔜 = ∅` is the word at `U` and its pairs** ([WL] `lem:word-expansion`: "the
term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`"): with the insertions at the moved pairs, the term
of no component is the word at the transports `π_c(U(b))` and the insertions at the pairs
`(U, J(U))` on the sets `X_W` (`IsArcFamily.expansionTerm_moveTransport_empty`,
`LocalisationField.movedPair_zero_left`). -/
theorem IsArcFamily.expansionTerm_movedPair_empty (h : IsArcFamily ints 𝔅)
    (hB' : ‖B'‖ < H.fieldRadius) (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (a : ℂ)
    {X : Q → Finset (Site n)}
    (Y : ∀ W, PairOn N (X W) → ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h.expansionTerm g bc dep τ (H.moveTransport hG η U B' π)
        (fun s W ↦ Y W (H.movedPair a hG η U B' (X W) s)) ∅ =
      h.word τ (fun c b ↦ (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        fun W ↦ Y W (PairOn.ofCurrent a hG (X W) U.toConfig) := by
  rw [h.expansionTerm_moveTransport_empty hG g η U π bc dep hB']
  simp only [H.movedPair_zero_left a hG η U hB']

/-- **The expansion of the word of the empty family is the expansion of the product of the leading
words**: an expansion `Σ_𝔜 w(∅, 𝔜)` of the word of the empty family at the transports `π_c(V(b))`
of a gauge field, with any insertions and dependence sets and the normalised traces, is the
expansion of the product `Π_c ntr π_c(V(γ_c))` of the leading words, with no dependence sets and no
insertions (`IsArcFamily.word_empty`, `CubeGrid.activeFamilies_congr`,
`IsArcFamily.expansionTerm_empty_family`).  The statements for `𝔅 = ∅` are derived from those for
every family through it. -/
theorem IsArcFamily.prod_ntrL_hol_eq_sum_of_word_eq_sum
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (h : IsArcFamily ints (∅ : Finset Q)) {V : GField G n}
    {Y₀ : ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    {u : (g.Idx → ℂ) → ∀ c, Bond n → Matrix (Fin (d c)) (Fin (d c)) ℂ}
    {Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (hw : h.word (fun _ ↦ ntrL) (fun c b ↦ (π c (V.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)) Y₀ =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ bc dep, h.expansionTerm g bc dep (fun _ ↦ ntrL) u Y 𝔜) :
    ∏ c, ntrL (π c (V.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ bc (fun _ ↦ ∅),
        h.expansionTerm g bc (fun _ ↦ ∅) (fun _ ↦ ntrL) u (fun _ W ↦ isEmptyElim W) 𝔜 := by
  rw [h.word_empty] at hw
  simp only [UnitaryRep.coe_apply_hol]
  rw [hw, g.activeFamilies_congr bc dep (dep' := fun _ ↦ ∅) (by simp)]
  exact sum_congr rfl fun 𝔜 _ ↦ h.expansionTerm_empty_family g bc dep _ _ u _ _ 𝔜

/-- **[WL] `lem:word-expansion` for the empty family at a gauge transform of the moved field**
([WL] `sec:localisation-expansion`, (a′) and `eq:word-expansion` with `𝔅 = ∅`): if the moved
field `e^{iη𝐇(1, B')}U` is a gauge transform `u • V` of a gauge field `V` (at the step `k`, `V` the
minimal configuration at the block field `e^{iB'}V^{(k)}` and `U = U_{k+1}`), the product
`Π_c ntr π_c(V(γ_c))` of the leading words of closed loops `γ_c` at `V` is `Σ_𝔜 w(∅, 𝔜)`.  This is
`CovariantInsertionFamily.word_eq_sum_of_move_eq_smul` for the empty family with the zero
insertions `0` (`CovariantInsertionFamily.instZero`, `IsArcFamily.word_empty`). -/
theorem IsArcFamily.prod_ntrL_hol_eq_sum_of_move_eq_smul
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (h : IsArcFamily ints (∅ : Finset Q)) (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ')
    (hB' : ‖B'‖ < H.fieldRadius) (hbc : ∀ b, Δ b.posCoord.1 b.posCoord.2 ∈ bc b)
    {x : κ → Site n} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c)) {V : GField G n}
    {u : GaugeTransform G.carrier n} (hmem : ∀ μ x, (η • H 1 B') μ x ∈ G.lie)
    (hV : U.move (η • H 1 B') hmem = u • V) :
    ∏ c, ntrL (π c (V.hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ g.activeFamilies ints ∅ bc (fun _ ↦ ∅),
        h.expansionTerm g bc (fun _ ↦ ∅) (fun _ ↦ ntrL) (H.moveTransport hG η U B' π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum g π bc (fun _ ↦ ∅) <|
    (0 : CovariantInsertionFamily ℂ γ _ ints ∅).word_eq_sum_of_move_eq_smul hG g η U π bc
      (fun _ ↦ ∅) h hH hB' hbc hγ (fun _ ↦ isClassFunction_ntrL) 0 (by simp) one_lt_two
      CovariantInsertionFamily.analyticOnMovedPairs_zero hmem hV

end Expansion

/-! ### The expansion of the word of a family at the step -/

namespace HistoryTests.BoundaryChangeStep

open Cubes CubeGrid GaugeGroup CyclicArc

variable {C : CubeSystem} [CompactSpace G.carrier] {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {R ε CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}
  (hG : G.LieInput) [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
  {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
  {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (h : IsArcFamily ints 𝔅) {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ}
  (hτ : ∀ c, IsClassFunction (τ c)) (a : ℂ)
  (ℐ : CovariantInsertionFamily ℂ γ (fun c ↦ (π c).toGL) ints 𝔅) {r : ℝ} (hr : 1 < r)

include hγ hτ hr

/-- **[WL] `lem:word-expansion` at the step `n`, for a family with insertions** ([WL]
`sec:localisation-expansion`, "The expansion of a word", `eq:word-expansion`): for a field `𝐇`
of the localisation expansion of the step (`IsLocalisationField`), a family `𝔅` of arcs of closed
loops `γ_c` of the fine lattice with representations `π_c` and class functions `τ_c`, insertions
`Y_W` of the pairs on the sets `X_W` (the dependence sets `X^+_W`) covariant on gauge invariant
sets `D_W` of pairs (`CovariantInsertionFamily`; [WL] `def:dressed-loop`(iii),
`eq:production-space`, `eq:covariance-law`), and a field `B'` with values in `𝔤`, `‖B'‖ < ε`, at
which the insertions are analytic along the moved pairs on a polydisc of a radius `r > 1`
(`CovariantInsertionFamily.AnalyticOnMovedPairs`, owed to `eq:expansion-condition`): the word of
`𝔅` at the minimal configuration `U` at the block field `e^{iB'}V^{(n)}`, with the insertions at
the pairs `(U, J(U))` on the sets `X_W` (`CovariantInsertionFamily.atPairs`), is
`Σ_𝔜 w(𝔅, 𝔜)`.  The sum runs over the families `𝔜` of connected, pairwise separated unions of
cubes of `π_n` each of which contains the initial site of the positive bond carrying a fine bond
of a loop or meets the neighbourhood `siteNbhd X_W 1` of a member (`CubeGrid.activeFamilies`;
[WL]'s range, with `X^+_W` enlarged by one, `IsLocal.dependsOnTouching_movedPair_meeting`); the
terms are formed with the transports `π_c(e^{iη𝐇(s, B')}U_{n+1}(b))`, `η = L^{-n}`, and the
insertions at the moved pairs (`LocalisationField.movedPair`).  (a′) identifies `U` with
`e^{iη𝐇(1, B')}U_{n+1}` up to a gauge transformation, and
`CovariantInsertionFamily.word_eq_sum_of_move_eq_smul` applies.  Its term of `𝔜 = ∅` is the word
at `U_{n+1}` and its pairs (`IsArcFamily.expansionTerm_moveTransport_empty`,
`LocalisationField.movedPair_zero_left`).

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` reads the
fluctuation field and `U_{k+1}` only on the components of `G`, its pieces and the dependence sets
of `𝔅(G)`) is not stated here, and is an open debt. -/
theorem IsLocalisationField.word_blockBackground_eq_sum (hF : S.IsLocalisationField R ε CH F)
    (B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (hB'ε : ‖B'‖ < ε)
    (hYa : ℐ.AnalyticOnMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background B' r) :
    h.word τ (fun c b ↦ (π c ((S.blockBackground B' hB').val b) :
          Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG (S.blockBackground B' hB').toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background B' π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background B') 𝔜 := by
  obtain ⟨hmem, u, hu⟩ := hF.exists_move_eq_smul B' hB' hB'ε
  exact ℐ.word_eq_sum_of_move_eq_smul hG _ _ S.background π _ _ h hF.isLocal
    (hF.fieldRadius_eq ▸ hB'ε) (fun _ ↦ mem_singleton_self _) hγ hτ a
    (fun _ _ _ _ hy ↦ cubeOf_mem_meeting hy) hr hYa hmem hu

/-- **[WL] `lem:word-expansion` at the configuration of integration, for a family with
insertions** ([WL] `sec:localisation-expansion`, "The expansion of a word"): as
`IsLocalisationField.word_blockBackground_eq_sum`, at the configuration of integration `U_n(A)`
(`oldBackground`) of a fluctuation `A` of the step whose field `B'(A)` (`moveField`) has
`‖B'(A)‖ < ε`, with the insertions at its pairs: the configuration of integration is the minimal
configuration at the block field of `B'(A)` (`oldBackground_eq_blockBackground`).

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` reads the
fluctuation field and `U_{k+1}` only on the components of `G`, its pieces and the dependence sets
of `𝔅(G)`) is not stated here, and is an open debt. -/
theorem IsLocalisationField.word_oldBackground_eq_sum (hF : S.IsLocalisationField R ε CH F)
    (A : S.unitBonds → GaugeGroup.LieSpace S.P.hG) (hA : ‖S.moveField A‖ < ε)
    (hYa : ℐ.AnalyticOnMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) r) :
    h.word τ (fun c b ↦ (π c ((S.oldBackground A).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG (S.oldBackground A).toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ
          (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A)) 𝔜 := by
  rw [S.oldBackground_eq_blockBackground A]
  exact hF.word_blockBackground_eq_sum hG π hγ h hτ a ℐ hr _ (S.moveField_mem_lie A) hA hYa

/-- **[WL] `lem:word-expansion` at the configuration of integration, for a family with
insertions, on the fluctuations with `g_n‖A‖_∞ ≤ a'`** ([WL] `sec:localisation-expansion`): for a
step in the coordinate setting at `a_8` (`IsCoordinateStep`), `g_n ≥ 0`, `0 ≤ a' ≤ a_8` with
`(7/6)(1 + 2L³C_ul)a' < ε` and a fluctuation `A` with `g_n‖A‖_∞ ≤ a'`, the bound
`‖B'(A)‖_∞ ≤ (7/6)(1 + 2L³C_ul)a'` (`norm_moveField_le`) gives the hypothesis of
`IsLocalisationField.word_oldBackground_eq_sum`.

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` reads the
fluctuation field and `U_{k+1}` only on the components of `G`, its pieces and the dependence sets
of `𝔅(G)`) is not stated here, and is an open debt. -/
theorem IsLocalisationField.word_oldBackground_eq_sum_of_mem_fluctDomain
    (hF : S.IsLocalisationField R ε CH F) {ε' a' a₈ : ℝ} (hS : S.IsCoordinateStep ε' a₈)
    (hg : 0 ≤ S.g) (ha : 0 ≤ a') (haa₈ : a' ≤ a₈)
    (haε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a' < ε)
    {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG} (hA : A ∈ fluctDomain S.P.hG S.g a')
    (hYa : ℐ.AnalyticOnMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) r) :
    h.word τ (fun c b ↦ (π c ((S.oldBackground A).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG (S.oldBackground A).toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ
          (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A)) 𝔜 :=
  hF.word_oldBackground_eq_sum hG π hγ h hτ a ℐ hr A
    ((S.norm_moveField_le hS hg ha haa₈ hA).trans_lt haε) hYa

end HistoryTests.BoundaryChangeStep

/-! ### The expansion of the word of a family in the settings of the step -/

section Settings

open Cubes CubeGrid GaugeGroup CyclicArc

variable {C : CubeSystem} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {R ε CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}
  [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
  {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
  {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (h : IsArcFamily ints 𝔅) {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ}
  (hτ : ∀ c, IsClassFunction (τ c)) (a : ℂ)
  (ℐ : CovariantInsertionFamily ℂ γ (fun c ↦ (π c).toGL) ints 𝔅) {ρ : ℝ} (hρ : 1 < ρ)

include hγ hτ hρ

/-- **[WL] `lem:word-expansion` at the configuration of integration, for a family with
insertions, in the setting of the localisation expansion** ([WL] `sec:localisation-expansion`,
"The expansion of a word"; Core `thm:fluctuation-coordinates`): at any step of the order `n` in the
setting of the localisation expansion with numbers `P` whose threshold gives the coordinate
setting, for a field `𝐇` of the localisation expansion of the step, `g_n ≥ 0`, a number
`a' ≥ 0` with `(2 + 4L³C_ul)a' ≤ a_7` and `(7/6)(1 + 2L³C_ul)a' < ε`, and a fluctuation `A` with
`g_n‖A‖_∞ ≤ a'`, the word of a family `𝔅` with covariant insertions at the configuration of
integration and its pairs is `Σ_𝔜 w(𝔅, 𝔜)`
(`IsLocalisationField.word_oldBackground_eq_sum_of_mem_fluctDomain`).

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` reads the
fluctuation field and `U_{k+1}` only on the components of `G`, its pieces and the dependence sets
of `𝔅(G)`) is not stated here, and is an open debt. -/
theorem LocalisationNumbers.IsCoordinateThreshold.word_oldBackground_eq_sum
    {P : LocalisationNumbers G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {K : MinimiserConstants G r L} {eMc : ℕ} {σ : ℓ.StepChoice hk}
    {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {κ₁ ε₁ : ℝ} {e₀ R₀ : ℕ}
    (hP : P.IsCoordinateThreshold hr hG e₀ R₀) (hKe : e₀ ≤ K.eM₁) (hKR : R₀ ≤ K.R₂)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁)
    (hF : S.IsLocalisationField R ε CH F) {a' : ℝ} (hg : 0 ≤ S.g) (ha : 0 ≤ a')
    (ha₇ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a' ≤
      unitFixedRadius H.cubeTest.r C.L)
    (haε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a' < ε)
    {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG} (hA : A ∈ fluctDomain S.P.hG S.g a')
    (hYa : ℐ.AnalyticOnMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) ρ) :
    h.word τ (fun c b ↦ (π c ((S.oldBackground A).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG (S.oldBackground A).toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ
          (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A)) 𝔜 :=
  hF.word_oldBackground_eq_sum_of_mem_fluctDomain hG π hγ h hτ a ℐ hρ
    (hP.isCoordinateStep_div hKe hKR hS ha₇) hg ha le_rfl haε hA hYa

/-- **[WL] `lem:word-expansion` at the configuration of integration, for a family with
insertions, in the setting of `thm:step-identity`** ([WL] `sec:localisation-expansion`; Core, the
proof of `lem:step-term`): at the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` (`fibreStep`), for
a field `𝐇` of the localisation expansion of that step and a fluctuation `A` of the domain
`g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n` of the integral over `A`, the word of a family `𝔅` with covariant
insertions at the configuration of integration and its pairs is `Σ_𝔜 w(𝔅, 𝔜)`, if
`(7/6)(1 + 2L³C_ul)(π/2)C₁₂ε_n < ε`
(`IsLocalisationField.word_oldBackground_eq_sum_of_mem_fluctDomain`, with
`StepIdentitySetting.isCoordinateStep_fibreStep`).

The locality clause of the last sentence of `lem:word-expansion` (each `Y_G` reads the
fluctuation field and `U_{k+1}` only on the components of `G`, its pieces and the dependence sets
of `𝔅(G)`) is not stated here, and is an open debt. -/
theorem HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum
    {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (hF : (T.fibreStep σ w Vout).IsLocalisationField R ε CH F)
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < ε)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hYa : ℐ.AnalyticOnMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
      ((T.fibreStep σ w Vout).moveField A) ρ) :
    h.word τ (fun c b ↦ (π c (((T.fibreStep σ w Vout).oldBackground A).val b) :
          Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG ((T.fibreStep σ w Vout).oldBackground A).toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ
          (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A) π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A)) 𝔜 :=
  have hS := T.isCoordinateStep_fibreStep hw
  hF.word_oldBackground_eq_sum_of_mem_fluctDomain hG π hγ h hτ a ℐ hρ
    ⟨hS.isStepReferenceFamily, hS.mem_stepRegularSet, T.hyp.mul_stepRadius_le⟩ T.hyp.g_pos.le
    (H.stepRadius_nonneg O n) le_rfl hε hA hYa

end Settings

end CoreLean.WilsonLoop
