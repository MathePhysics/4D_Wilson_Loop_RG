module

public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.TorusBackgroundSetting

/-!
# The minimal configurations of two settings on regular data

The minimal configuration of a torus sequence for regular data (Core `thm:minimiser`) is formed
with the numbers `a^v_0`, `a^v_1`, `B₃` of the theorem, the block size and the separation of the
sequence, and a log radius `r_G`, which enters through the averages and the mean transports.  For
two sets `K`, `K'` of such numbers, possibly of two log radii, and data regular with a constant `ε`
small for both (`MinimiserConstants.IsCommonBound`), the two minimal configurations lie in one
gauge orbit, and for the mean rules of the two radii they are equal.  The germ form of the
equality at the trivial data, `eventuallyEq_torus_stepBackgroundField`
(`Core/TorusMinimiserSetting.lean`), is derived from it: data close to `1` are regular with every
positive constant (`DomainSeq.eventually_isRegularData_torus_ofLayer_one`).  The germ form of the
gauge equivalence, `eventually_torus_stepBackgroundField_gauge`
(`Core/TorusBackgroundSetting.lean`), is proved there separately.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsCommonBound`: `ε` is a regularity bound for both
  sets of numbers, small enough for each minimiser to be admissible in the other problem.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.axialMinimiser_of_isRegularData`: for data regular with `ε`,
  the minimiser is minimal and lies in `𝔘(B₃ ε)` (Core `thm:minimiser`(i)), on every sequence.
* `torus_stepBackgroundField_gauge_of_isRegularData`: on the torus, the backgrounds of two settings
  at the same data regular with a common bound are gauge equivalent (`thm:minimiser`(ii)).
* `torus_stepBackgroundField_eq_of_isRegularData`: for the mean rules of the two radii they are
  equal (`lem:axial-representative`).
* `DomainSeq.eventually_isRegularData_torus_ofLayer_one`: data of the torus close to the trivial
  data are regular with a given positive constant.
* `DomainSeq.MeanChains.isAxialGauge_mean_congr`: on the common domain of the averages and of the
  mean transports of two log radii, the axial gauges of the two mean rules are the same.

## Implementation notes

These are the quantitative forms of the germ statements of `Core/TorusBackgroundSetting.lean` and
`Core/TorusMinimiserSetting.lean`: the step functional of a level reads the old action at the
minimal configurations `U_n(A)` of fluctuations `A` of size `O(ϑ_n)`, which are not in a given
neighbourhood of the trivial field.  They are used to show that the coefficients `β_j` of [WL]
`eq:beta-definition` do not depend on the setting, which strengthens [WL]
`lem:infinite-volume`(iv).

## References

* Core `thm:minimiser`(i), (ii), `def:minimal`, `def:axial-gauge`, `lem:axial-representative`.
* [WL] `eq:beta-definition`, `lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {L : ℕ} {r r' : ℝ} {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'}
  {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}

/-! ### Two sequences with the same domains -/

omit [NeZero N] in
/-- **The conditions of `FitsBlock` do not read the domains**: they concern the scales, the block
size and the separation only, so a sequence fits the numbers when another one with the same block
size and separation does. -/
theorem DomainSeq.FitsBlock.congr_domainSeq {D : DomainSeq S e he R} {L₀ eM₁ R₂ : ℕ}
    (h : D.FitsBlock L₀ eM₁ R₂) (D' : DomainSeq S e he R) : D'.FitsBlock L₀ eM₁ R₂ :=
  ⟨h.L_eq, h.eM₁_le, h.R₂_mul_le, h.ten_mul_lt⟩

omit [NeZero N] in
/-- **Regular data of the torus sequence do not depend on the setting** (Core `def:regular-data`):
on the whole torus the regularity reads the plaquettes of the last layer only
(`DomainSeq.torus_isRegularData_univ_iff`), not the radius, the block size or the separation. -/
theorem DomainSeq.isRegularData_torus_univ_congr [NeZero R] [NeZero R'] {p : ℕ} {hp : p ≤ S.k}
    {V : Data G S} {ε : ℝ} :
    IsRegularData hr (DomainSeq.torus S e he R p hp) univ V ε ↔
      IsRegularData hr' (DomainSeq.torus S e' he' R' p hp) univ V ε := by
  rw [DomainSeq.torus_isRegularData_univ_iff, DomainSeq.torus_isRegularData_univ_iff]

variable (hr) in
omit [NeZero N] in
/-- **Data of the torus near the trivial data are regular with a given positive constant** (Core
`def:regular-data`): the trivial data are regular with the constant `0`
(`isRegularData_one`), and the regularity of the layer data is stable under small changes
(`DomainSeq.eventually_isRegularData_torus_ofLayer`). -/
theorem DomainSeq.eventually_isRegularData_torus_ofLayer_one [NeZero R] {p : ℕ} {hp : p ≤ S.k}
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W : GField G (S.cellNum p) in 𝓝 1,
      IsRegularData hr (DomainSeq.torus S e he R p hp) univ (Data.ofLayer p W) ε := by
  apply DomainSeq.eventually_isRegularData_torus_ofLayer hr continuousAt_id _ hε
  rw [id_eq, Data.ofLayer_one]
  exact isRegularData_one hr _ _

/-! ### A common regularity bound of two sets of numbers -/

namespace MinimiserConstants

variable (K K') in
/-- **A common regularity bound of two sets of numbers of `thm:minimiser`** (Core
`thm:minimiser`(i), `def:minimal`), possibly of two log radii: data regular with `ε` are regular
for both theorems (`ε ≤ a^v_1`, `ε ≤ a'^v_1`), and the minimiser of each set, which lies in
`𝔘(B₃ ε)`, lies in the set `𝔘(a^v_0)` in which the other one is minimal
(`B₃ ε ≤ a'^v_0`, `B'₃ ε ≤ a^v_0`). -/
structure IsCommonBound (ε : ℝ) : Prop where
  /-- Data regular with `ε` are regular for the first theorem: `ε ≤ a^v_1`. -/
  le_a₁v : ε ≤ K.a₁v
  /-- Data regular with `ε` are regular for the second theorem: `ε ≤ a'^v_1`. -/
  le_a₁v' : ε ≤ K'.a₁v
  /-- `𝔘(B₃ ε) ⊆ 𝔘(a'^v_0)`: the first minimiser is admissible in the second problem. -/
  B₃_mul_le : K.B₃ * ε ≤ K'.a₀v
  /-- `𝔘(B'₃ ε) ⊆ 𝔘(a^v_0)`: the second minimiser is admissible in the first problem. -/
  B₃_mul_le' : K'.B₃ * ε ≤ K.a₀v

namespace IsCommonBound

variable {ε ε' : ℝ}

/-- A common bound is common to the two sets in either order. -/
theorem symm (h : K.IsCommonBound K' ε) : K'.IsCommonBound K ε :=
  ⟨h.le_a₁v', h.le_a₁v, h.B₃_mul_le', h.B₃_mul_le⟩

/-- A smaller number is a common bound. -/
theorem mono (h : K.IsCommonBound K' ε) (hε : ε' ≤ ε) : K.IsCommonBound K' ε' :=
  ⟨hε.trans h.le_a₁v, hε.trans h.le_a₁v',
    (mul_le_mul_of_nonneg_left hε K.B₃_nonneg).trans h.B₃_mul_le,
    (mul_le_mul_of_nonneg_left hε K'.B₃_nonneg).trans h.B₃_mul_le'⟩

/-- The minimiser of the first set, in `𝔘(B₃ ε)`, lies in its own `𝔘(a^v_0)` as well:
`B₃ ε ≤ B₃ a^v_1 ≤ 2 B₃ a^v_1 ≤ a^v_0`. -/
theorem B₃_mul_le_self (h : K.IsCommonBound K' ε) : K.B₃ * ε ≤ K.a₀v := by
  have hB := K.one_le_B₃
  have ha := K.a₁v_pos
  nlinarith [h.le_a₁v, K.two_mul_B₃_mul_a₁v_le]

end IsCommonBound

variable (K K') in
/-- **Two sets of numbers of `thm:minimiser` have a positive common bound.** -/
theorem exists_isCommonBound : ∃ ε > 0, K.IsCommonBound K' ε :=
  ⟨min (min K.a₁v K'.a₁v) (min (K'.a₀v / K.B₃) (K.a₀v / K'.B₃)),
    lt_min (lt_min K.a₁v_pos K'.a₁v_pos)
      (lt_min (div_pos K'.a₀v_pos K.B₃_pos) (div_pos K.a₀v_pos K'.B₃_pos)),
    { le_a₁v := (min_le_left _ _).trans (min_le_left _ _)
      le_a₁v' := (min_le_left _ _).trans (min_le_right _ _)
      B₃_mul_le := (le_div_iff₀' K.B₃_pos).1 ((min_le_right _ _).trans (min_le_left _ _))
      B₃_mul_le' := (le_div_iff₀' K'.B₃_pos).1 ((min_le_right _ _).trans (min_le_right _ _)) }⟩

/-- **The minimiser for data regular with `ε` is minimal and lies in `𝔘(α)` for `B₃ ε ≤ α`**
(Core `thm:minimiser`(i)), on every sequence which fits the numbers, at which the conclusion of
the theorem holds; the data need not be close to the trivial data. -/
theorem IsMinimalOrbit.axialMinimiser_of_isRegularData [NeZero R] (H : K.IsMinimalOrbit hr hG)
    {D : DomainSeq S e he R} (hK : K.Fits D) (𝔱 : TransportRule G S) {α ε : ℝ}
    (hε : ε ≤ K.a₁v) (hα : K.B₃ * ε ≤ α) {V : Data G S} (hV : IsRegularData hr D univ V ε) :
    IsMinimal hr D univ hG K.a₀v V (axialMinimiser hr D univ hG 𝔱 K.a₀v K.a₁v V) ∧
      axialMinimiser hr D univ hG 𝔱 K.a₀v K.a₁v V ∈ regularFields D univ hG α := by
  have hM := H.minimalOrbit_univ hK
  exact ⟨isMinimal_axialMinimiser hK.two_mul_L_le DomainSeq.containsLayerBlocks_univ
      DomainSeq.containsΩOneBonds_univ hM K.a₁v_pos.le (hV.mono hε),
    regularFields_mono hα (axialMinimiser_mem_regularFields hK.two_mul_L_le
      DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ hM hV.nonneg hε hV)⟩

end MinimiserConstants

open MinimiserConstants

/-! ### The backgrounds of two settings on the torus -/

variable [NeZero R] [NeZero R'] {p : ℕ} {hp : p ≤ S.k}

/-- **On the torus, the backgrounds of two settings at the same regular data are gauge
equivalent** (Core `thm:minimiser`(ii)): for data regular with a common bound of the two sets of
numbers, each minimiser is admissible in the other problem (`Fits.mem_torus_constraintSet`), where
the action is the same, so both are minimal for the first problem and lie in one orbit. -/
theorem torus_stepBackgroundField_gauge_of_isRegularData (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr' hG) (hK : K.Fits (DomainSeq.torus S e he R p hp))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp)) (𝔱 𝔱' : TransportRule G S) {ε : ℝ}
    (hε : K.IsCommonBound K' ε) {V : Data G S}
    (hV : IsRegularData hr (DomainSeq.torus S e he R p hp) univ V ε) :
    ∃ u ∈ (DomainSeq.torus S e he R p hp).detGauges G,
      stepBackgroundField hr' (DomainSeq.torus S e' he' R' p hp) univ hG 𝔱' K'.a₀v K'.a₁v V =
        (stepBackgroundField hr (DomainSeq.torus S e he R p hp) univ hG 𝔱
          K.a₀v K.a₁v V).gauge u := by
  have hV' : IsRegularData hr' (DomainSeq.torus S e' he' R' p hp) univ V ε :=
    DomainSeq.isRegularData_torus_univ_congr.1 hV
  obtain ⟨hU, hreg⟩ := H.axialMinimiser_of_isRegularData hK 𝔱 hε.le_a₁v hε.B₃_mul_le hV
  obtain ⟨hU', hreg'⟩ := H'.axialMinimiser_of_isRegularData hK' 𝔱' hε.le_a₁v' hε.B₃_mul_le' hV'
  have hmem := hK.mem_torus_constraintSet hK' hr' hU.1 hreg
  have hmem' := hK'.mem_torus_constraintSet hK hr hU'.1 hreg'
  have hle := isMinOn_iff.1 hU'.2 _ hmem
  have hm := (H.minimalOrbit_univ hK).isMinimal_orbit _ _ K.a₁v_pos.le le_rfl
    (hV.mono hε.le_a₁v) _ _ hU
    ⟨hmem', isMinOn_iff.2 fun X hX ↦ hle.trans (isMinOn_iff.1 hU.2 X hX)⟩
  obtain ⟨u, hu, hu'⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hm
  refine ⟨u, hu, ?_⟩
  dsimp only [stepBackgroundField]
  rw [hu']
  exact DomainSeq.containsΩOneBonds_univ.extend_gauge hu _ _

omit [NeZero N] [NeZero R'] in
/-- **The axial gauges of the mean rules of two log radii agree** where the averages and the
transports along the chains are defined for both (Core `def:axial-gauge`): both are the axial
equations of the holomorphic averages, which do not contain the radius. -/
theorem DomainSeq.MeanChains.isAxialGauge_mean_congr {D : DomainSeq S e he R}
    {F : GField G S.size} (h : D.MeanChains hr F) (h' : D.MeanChains hr' F) :
    D.IsAxialGauge (TransportRule.mean S hr hG) hr F ↔
      D.IsAxialGauge (TransportRule.mean S hr' hG) hr' F :=
  h.isAxialGauge_iff_axialOnBlock.trans h'.isAxialGauge_iff_axialOnBlock.symm

/-- **On the torus, the backgrounds of two settings at the same regular data are equal** (Core
`thm:minimiser`(i), (ii), `lem:axial-representative`), for the mean rules of the two log radii:
they are gauge equivalent (`torus_stepBackgroundField_gauge_of_isRegularData`), both regular
enough for the two mean rules to agree on them, and an orbit of `𝒢_𝐁` has one field in the axial
gauge. -/
theorem torus_stepBackgroundField_eq_of_isRegularData (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr' hG) (hK : K.Fits (DomainSeq.torus S e he R p hp))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp)) {ε : ℝ} (hε : K.IsCommonBound K' ε)
    {V : Data G S} (hV : IsRegularData hr (DomainSeq.torus S e he R p hp) univ V ε) :
    stepBackgroundField hr (DomainSeq.torus S e he R p hp) univ hG (TransportRule.mean S hr hG)
        K.a₀v K.a₁v V =
      stepBackgroundField hr' (DomainSeq.torus S e' he' R' p hp) univ hG
        (TransportRule.mean S hr' hG) K'.a₀v K'.a₁v V := by
  let D := DomainSeq.torus S e he R p hp
  have hV' : IsRegularData hr' (DomainSeq.torus S e' he' R' p hp) univ V ε :=
    DomainSeq.isRegularData_torus_univ_congr.1 hV
  obtain ⟨u, hu, hgauge⟩ := torus_stepBackgroundField_gauge_of_isRegularData H H' hK hK'
    (TransportRule.mean S hr hG) (TransportRule.mean S hr' hG) hε hV
  -- the second minimiser is in `𝔘(B'₃ ε)`, on the first sequence too, whose domains are the same
  have hreg : SupportField.restrict univ (stepBackgroundField hr'
      (DomainSeq.torus S e' he' R' p hp) univ hG (TransportRule.mean S hr' hG) K'.a₀v K'.a₁v V) ∈
      regularFields D univ hG (K'.B₃ * ε) := by
    rw [stepBackgroundField, SupportField.restrict_extend]
    exact (H'.axialMinimiser_of_isRegularData hK' _ hε.le_a₁v' le_rfl hV').2
  have h0 : 0 ≤ K'.B₃ * ε := mul_nonneg (zero_le_one.trans K'.one_le_B₃) hV.nonneg
  have hax := isAxialGaugeOn_axialMinimiser (𝔱 := TransportRule.mean S hr hG) hK.two_mul_L_le
    DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ (H.minimalOrbit_univ hK)
    K.a₁v_pos.le (hV.mono hε.le_a₁v)
  have hax' := (isAxialGaugeOn_axialMinimiser (𝔱 := TransportRule.mean S hr' hG)
    hK'.two_mul_L_le DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ
    (H'.minimalOrbit_univ hK') K'.a₁v_pos.le (hV'.mono hε.le_a₁v')).of_Ω_subset (D' := D)
      fun _ ↦ subset_rfl
  have hc := D.meanChains_of_restrict_mem_regularFields (hr := hr) (subset_univ _) h0
    (hε.B₃_mul_le'.trans hK.a₀v_le_regAvgSmallConst) hreg
  have hc' := D.meanChains_of_restrict_mem_regularFields (hr := hr') (subset_univ _) h0
    (hε.symm.B₃_mul_le_self.trans hK'.a₀v_le_regAvgSmallConst) hreg
  have hax'' := (hc.isAxialGauge_mean_congr hc').2 hax'
  rw [hgauge] at hax'' ⊢
  exact (DomainSeq.gauge_eq_self_of_isAxialGauge hu hax hax'').symm

end CoreLean.WilsonLoop
