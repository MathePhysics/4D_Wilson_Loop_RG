module

public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.StepIdentity
public import CoreLean.WilsonLoop.Core.StepOuterFactors
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality

/-!
# The field `eq:step-field` near a union `Λ`, and the factors of the step which do not see it

In `thm:step-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the factors
`ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` stand before the integral over `A`; in
`def:step-operation` they stand under the integral over the outer variable `A'`, outside the inner
integral, as functions of the outer data.  They are functions of the field `V_n` of
`eq:step-field`, `exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` on `𝖻(Ω_{n+1})`, which depends on `A`.
This file shows that they do not depend on the inner fluctuation `A^in`: it changes the field only
at the bonds which meet the union `Λ` of cubes of `𝗋_{n+1}`, and the factors read the field away
from them, for `Λ ⊆ Ω^{∼-1}_{n+1}`.

## Main statements

* `HistoryTests.stepField_apply_congr_of_notMem_bondsMeeting`: fluctuations which agree off the
  bonds within a union `Y` of cells of `T^{(n+1)}` give fields `eq:step-field` which agree off the
  bonds meeting `Y` (from `HistoryTests.stepField_apply_congr`,
  `Core/StepMoveFieldLocality.lean`, at the complement of `Y`);
  `HistoryTests.stepField_innerOuterFluct_apply_of_notMem`: so `A^in + A^out` and `A^out` give
  fields which agree off the bonds meeting `Λ`, for every union `Λ`.
* `CubeTestParams.cubeReferenceField_apply_congr`, `CubeTestParams.deviationTest_congr`: the
  reference field and the deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` read the field
  within `□'^{∼4}` only.
* `HistoryTests.zetaTerm_congr`, `HistoryTests.stepZeta_congr`: `ζ(Ω^c_{n+1})` reads `V_n` off the
  bonds meeting `Ω^{∼-1}_{n+1}` only (`χ_n(X \ Ω^∼_{n+1})` reads it off the bonds meeting
  `Ω_{n+1}` only: `HistoryTests.regionTest_sdiff_unionSites_enlarge_congr`,
  `Core/CubeTestLocality.lean`).
* `HistoryTests.stepZeta_stepField_innerOuterFluct`: `ζ(Ω^c_{n+1})` at the field `eq:step-field`
  does not depend on `A^in`, for `Λ ⊆ Ω^{∼-1}_{n+1}`;
  `HistoryTests.regionTest_sdiff_unionSites_enlarge_stepField`: `χ_n(X \ Ω^∼_{n+1})` at the field
  is its value at `V^{out}_n`, for every `A`;
  `HistoryTests.stepFieldWeight_stepField_innerOuterFluct`: the weight `stepFieldWeight` of the step
  is the product of these two factors, which do not depend on `A^in`, and of the weight of the gauge
  fixing in `Γ_{n+1}`, which stays under the integral over `A^in`.

## Implementation notes

* **The hypothesis on `Λ`.**  The Core's `Λ_{n+1}` lies in the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the
  cascade (`CubeSystem.cascadeRegion_subset_cascadeStart`); the factor `ζ` needs only
  `Λ ⊆ Ω^{∼-1}_{n+1}`, and the field and `χ_n(Ω_n \ Ω^∼_{n+1})` need no hypothesis.
* **What `ζ` reads.**  `ζ(Ω^c_{n+1})` is not a function of `V^{out}_n` alone: the deviation tests
  of the cubes `□'` of `𝗌_{n+1}` outside `Ω_{n+1}` next to it read `V_n` on `(□'^{∼2})^*`, which
  reaches up to two cubes of `𝗆_{n+1}` into `Ω_{n+1} \ Ω^{∼-1}_{n+1}`, where
  `V_n = e^{i g_n A(b)} V^{(n)}_W(b)` depends on the outer fluctuation.  The average `M(V_n)` adds
  no dependence on `A`: at the field `eq:step-field` it is `W` on `𝖼(Ω_{n+1})`
  (`stepAverage_stepField`).  So `ζ` is a function of the outer data, as `def:step-operation` has
  it, and not of `(W, V^{out}_n)` alone, as the placement before the integral over `A` in
  `eq:step-identity` suggests.
* **Homes.**  `softTerm_congr` and the read sets of the deviation test belong next to their
  definitions (`Proof/SoftTestFunction.lean`, `Core/DeviationTest.lean`); they are here to spare
  the many dependents of those files a rebuild.  The locality of `C`, of the linearising
  transformation and of the coordinates is in `Core/UnitAverageLocality.lean`.

## References

* Core, `thm:step-identity`, `eq:step-field`, `def:step-operation`, `def:step-weights`(i),
  `def:step-regions`(iii), `eq:fluctuation-coordinates`, `def:unit-average`,
  `prop:unit-linearising`, `def:soft-test`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

namespace Scales

variable {S : Scales}

/-! ### Agreement on bonds away from a set -/

/-- **Fields which agree off the bonds meeting a union `Y` of cells of `T^{(n+1)}` agree on the
block of a point of `T^{(n)}` whose point of `T^{(n+1)}` lies outside `Y`** (`Scales.EqOnBlock`):
the block of a point outside `Y` is a cell outside `Y`. -/
theorem eqOnBlock_of_forall_notMem_bondsMeeting {n : ℕ} {hn : n + 1 ≤ S.k}
    {Y : Finset (Site S.size)} (hY : (S.cells (n + 1) hn).IsUnion Y) {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∉ Y)
    {α : Type*} {U U' : Fin 4 → Site (S.cellNum n) → α}
    (h : ∀ b ∉ S.bondsMeeting n (by omega) Y, U b.1 b.2 = U' b.1 b.2) :
    S.EqOnBlock hn z U U' := fun b hb ↦ by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  refine h b (mem_bondsMeeting.not.2 (not_or.2 ⟨fun h' ↦ hz ?_, fun h' ↦ hz ?_⟩))
  · convert (hY.centre_mem_iff_centre_parent_mem hdvd _).1 h' using 2
    exact (mem_children.1 h₁).symm
  · convert (hY.centre_mem_iff_centre_parent_mem hdvd _).1 h' using 2
    exact (mem_children.1 h₂).symm

end Scales

/-! ### The deviation test of a cube reads the field on `□'^{∼4}` only -/

/-- **The bonds `(□'^{∼2})^*` of the deviation test of a cube `□'` of `𝗌_{n+1}` lie within
`□'^{∼4}`**: a bond of `T^{(n)}` with an end in `□'^{∼2}` has its other end within `a_n` of it, and
`□'^{∼2}` is two cubes of `𝗆_{n+1}` away from the complement of `□'^{∼4}`
(`distGE_unionSites_enlargeIter`). -/
theorem deviationBonds_subset_bondsWithin {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    (c : (C.s (n + 1) hk).Idx) :
    deviationBonds n hk c ⊆ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 4) := by
  refine (C.stepStarBonds_subset _ _ _).trans (Scales.bondsMeeting_subset_bondsWithin hk.le
    (cubeSupport_mono C (n + 1) hk c (by norm_num))
    (distGE_unionSites_enlargeIter (C.m (n + 1) hk) _ 2 2) ?_)
  rw [C.m_side]
  have : 0 < C.M₂ * C.R (n + 1) := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  calc C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
    _ ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ this
    _ ≤ 2 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) := Nat.le_mul_of_pos_left _ two_pos

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}

/-- **The reference field `V^{(n)}_{□'}` of a cube `□'` of `𝗌_{n+1}` reads the field `V_{n+1}` on
the bonds of `T^{(n+1)}` within `□'^{∼4}` only, at the bonds of `T^{(n)}` within `□'^{∼4}`** (Core,
`def:step-regions`(iii), `def:cube-minimiser`(ii)): the minimiser of the cube reads the data on
its support only (`Data.EqOnBondsUpTo.axialMinimiser_eq`), the data read `V_{n+1}` there only
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`), and the average `M^n` of the minimiser continued by the
datum does not see the continuation within the support
(`SupportField.fieldAverage_extend_apply_eq`). -/
theorem cubeReferenceField_apply_congr {V V' : GField G (C.cellNum (n + 1))}
    (h : EqOnBondsIn (n := C.cellNum (n + 1))
      ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4)) V V')
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 4)) :
    P.cubeReferenceField 𝔱 n hk c V b.1 b.2 = P.cubeReferenceField 𝔱 n hk c V' b.1 b.2 := by
  have hZ := isUnion_cubeSupport C (n + 1) hk c 4
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [cubeReferenceField_eq_fieldAverage, cubeReferenceField_eq_fieldAverage,
    Data.EqOnBondsUpTo.axialMinimiser_eq (D := cubeSeq C P.eMc P.M₁ P.heMc (n + 1) hk c)
      (h.eqOnBondsUpTo_cubeData P.hr hZ) hk hZ minimalSeq_Ω_one_subset
      (cubeSeq_Ω_succ C _ _ _ _ _ c)]
  exact SupportField.fieldAverage_extend_apply_eq P.hr hk hZ _ _ _ n.le_succ b.1 b.2 hb₁ hb₂

/-- **The deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` reads the field `V_n` on the
bonds of `T^{(n)}` within `□'^{∼4}` only** (Core, `def:step-regions`(iii), `eq:deviation-test`): it
reads `V_n` on `(□'^{∼2})^*` (`deviationBonds_subset_bondsWithin`), and the average `M(V_n)` on the
bonds of `T^{(n+1)}` within `□'^{∼4}` (`stepAverage_apply_congr`) through the plaquette test of the
cube (`CubeTestParams.test_congr`) and the reference field (`cubeReferenceField_apply_congr`). -/
theorem deviationTest_congr {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n hk.le).pointsIn (cubeSupport C (n + 1) hk c 4)) V V') :
    P.deviationTest 𝔱 n hk c V = P.deviationTest 𝔱 n hk c V' := by
  have hZ := isUnion_cubeSupport C (n + 1) hk c 4
  have hM : EqOnBondsIn (n := C.cellNum (n + 1))
      ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk c 4))
      (stepAverage C.toScales P.hr n hk V) (stepAverage C.toScales P.hr n hk V') := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact stepAverage_apply_congr P.hr hk hZ le_rfl (mem_pointsIn.1 h₁) (mem_pointsIn.1 h₂)
      (eqOnBondsIn_toConfig_iff.2 h)
  have hdev := deviationBonds_subset_bondsWithin (hk := hk) c
  unfold deviationTest
  rw [P.test_congr hM]
  split_ifs
  · rfl
  refine bondsDeviation_congr (fun b hb ↦ h b ?_) fun b hb ↦
    P.cubeReferenceField_apply_congr 𝔱 hM (hdev hb)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hdev hb)
  exact mem_bondsIn.2 ⟨mem_pointsIn.2 h₁, mem_pointsIn.2 h₂⟩

end CubeTestParams

/-! ### The soft terms -/

/-- **A soft term reads the tests of the cubes of `s ∪ P` only.**  Belongs next to `softTerm`
(`Proof/SoftTestFunction.lean`). -/
theorem softTerm_congr {ι : Type*} [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞} {f f' : ι → ℝ≥0∞}
    {s P : Finset ι} (h : ∀ i ∈ s ∪ P, f i = f' i) : softTerm κ t f s P = softTerm κ t f' s P := by
  unfold softTerm
  congr 1
  · exact prod_congr rfl fun i hi ↦ by rw [h i (mem_union_left _ (mem_sdiff.1 hi).1)]
  · exact prod_congr rfl fun i hi ↦ by rw [h i (mem_union_right _ hi)]

/-! ### The factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **A term of `ζ(Ω^c_{n+1})` reads `V_n` off the bonds meeting `Ω^{∼-1}_{n+1}` only** (Core,
`def:step-weights`(i)): its deviation tests are those of the cubes `□'` of `𝗌_{n+1}` outside
`Ω_{n+1}`, whose sets `□'^{∼4}` lie in the cubes of `𝗋_{n+1}` touching that of `□'`, none in
`Ω^{∼-1}_{n+1}` (`CubeTestParams.deviationTest_congr`); its gauge fixing is that of the points of
`T^{(n+1)}` outside `Ω_{n+1}`, whose blocks lie outside `Ω_{n+1}`
(`TransportRule.axialCutoff_congr`, `TransportRule.gaugeFixingFunction_congr`). -/
theorem zetaTerm_congr (P Q : Finset (C.s (n + 1) hk).Idx) {V V' : GField G (C.cellNum n)}
    (h : V' ∈ GField.extensions (C.stepBonds hk (shrink 1 Ω)) V)
    (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V' W = H.zetaTerm ℓ hk g Ω P Q V W := by
  have hdev (c) (hc : c ∉ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) :
      H.deviation n hk c V' = H.deviation n hk c V := by
    refine H.cubeTest.deviationTest_congr H.𝔱 (Scales.eqOnBondsIn_pointsIn_of_disjoint
      (CubeSystem.disjoint_cubeSupport_unionSites le_rfl hk c ?_ ?_) h)
    · rw [cubeOf_centre_eq_parent (C.s_side_dvd_r hk)]
      exact fun h' ↦ hc (mem_refine.2 ((enlargeIter_subset_iff (k := 1)).2 subset_rfl h'))
    · have := C.three_le_L
      nlinarith
  have htr (z) (hz : z ∈ C.offCentrePoints n hk (ℓ.gaugePointsOff hk P Ω)) :
      H.𝔱.transport n hk V' z = H.𝔱.transport n hk V z := by
    refine H.𝔱.transport_congr n hk V' V z
      (Scales.eqOnBlock_of_forall_notMem_bondsMeeting
        ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) (fun h' ↦ ?_) h)
    have hy := (mem_filter.1 (Scales.mem_offCentrePoints.1 hz).1).2
    exact hy (unionSites_mono (shrink_subset _ _) h')
  simp only [zetaTerm]
  rw [softTerm_congr (f' := fun c ↦ H.deviation n hk c V) fun c hc ↦ hdev c ?_,
    H.𝔱.axialCutoff_congr _ _ htr, H.𝔱.gaugeFixingFunction_congr _ htr]
  rcases mem_union.1 hc with hc | hc <;> exact (mem_sdiff.1 hc).2

/-- **`ζ(Ω^c_{n+1})` reads `V_n` off the bonds meeting `Ω^{∼-1}_{n+1}` only** (Core,
`def:step-weights`(i); `zetaTerm_congr`): two fields of `T^{(n)}` which agree at the bonds with no
end in `Ω^{∼-1}_{n+1}` have the same weight, at every field of `T^{(n+1)}`. -/
theorem stepZeta_congr {V V' : GField G (C.cellNum n)}
    (h : V' ∈ GField.extensions (C.stepBonds hk (shrink 1 Ω)) V)
    (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω V' W = H.stepZeta ℓ hk g Ω V W :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ H.zetaTerm_congr ℓ hk g Ω _ _ h W

end HistoryTests

/-! ### The locality of the field `eq:step-field` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {W : Finset (Site C.size)} {V : Data G C.toScales} {g : ℝ} {Vo : GField G (C.cellNum n)}

section Region

variable {Ω : ℓ.newRegions hk} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}

/-- **The field `eq:step-field` near a union of cells** (Core, `eq:step-field`,
`eq:fluctuation-coordinates`): if two fluctuations `A`, `A'` on `𝖻^*(Ω_{n+1})` agree at the bonds
which do not have both ends in a union `Y` of cells of `T^{(n+1)}`, the fields
`exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` and the same at `A'` agree at every bond with no end in
`Y`: these are the bonds within the complement of `Y`, a union of cells, at whose bonds the two
fluctuations agree (`stepField_apply_congr`). -/
theorem stepField_apply_congr_of_notMem_bondsMeeting {Y : Finset (Site C.size)}
    (hY : (C.cells (n + 1) hk).IsUnion Y) {A A' : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (h : ∀ b (hb : b ∈ ℓ.regionUnitBonds Ω), (C.unitBond n hk).symm b ∉ C.bondsWithin n hk.le Y →
      A ⟨b, hb⟩ = A' ⟨b, hb⟩)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ C.bondsMeeting n hk.le Y) :
    H.stepField ℓ hLR Ω W V g A w Vo b.1 b.2 = H.stepField ℓ hLR Ω W V g A' w Vo b.1 b.2 := by
  refine H.stepField_apply_congr hY.compl (fun b' hb' hY' ↦ h b' hb' fun hw ↦ ?_)
    (fun _ _ ↦ rfl) (Scales.mem_bondsWithin_compl.2 hb)
  exact Scales.mem_bondsWithin_compl.1 hY' (C.bondsWithin_subset_bondsMeeting Y hw)

/-- **`χ_n(X \ Ω^∼_{n+1})` at the field `eq:step-field` is its value at `V^{out}_n`** (Core,
`thm:step-identity`, where it stands before the integral over `A`): the field is `V^{out}_n` off
`𝖻(Ω_{n+1})` (`stepField_mem_extensions`), and the test reads it there only
(`regionTest_sdiff_unionSites_enlarge_congr`).  So it depends neither on `A` nor on `W`. -/
theorem regionTest_sdiff_unionSites_enlarge_stepField (X : Finset (Site C.size))
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω))
        (H.stepField ℓ hLR Ω W V g A w Vo) =
      H.regionTest n hk.le (X \ (C.r (n + 1) hk).unionSites (enlarge Ω)) Vo :=
  H.regionTest_sdiff_unionSites_enlarge_congr hk Ω X (H.stepField_mem_extensions g A)

end Region

/-! ### The inner fluctuation -/

section Inner

variable (σ : ℓ.StepChoice hk) {w : (ℓ.stepCoordinateSets hLR σ.region).coarse → G.carrier}
  {Λ : Finset (C.r (n + 1) hk).Idx} (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG)
  (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG)

/-- **The inner fluctuation changes the field `eq:step-field` near `Λ` only** (Core,
`def:step-operation`, `eq:step-field`): at `A = A^in + A^out` and at `A = A^out` the fields agree at
every bond with no end in the union `Λ` of cubes of `𝗋_{n+1}`; the two fluctuations differ at the
inner bonds `𝖻^*(Λ)` only (`stepField_apply_congr_of_notMem_bondsMeeting`).  No hypothesis on
`Λ`. -/
theorem stepField_innerOuterFluct_apply_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.stepBonds hk Λ) :
    H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo b.1 b.2 =
      H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo b.1 b.2 := by
  refine H.stepField_apply_congr_of_notMem_bondsMeeting
    ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) (fun b' hb' hΛ ↦ ?_) hb
  have hin : b' ∉ σ.innerBonds Λ := fun hin ↦ hΛ (Scales.mem_unitStarBondsIn.1
    (by rwa [Equiv.apply_symm_apply])).2
  rw [Label.StepChoice.innerOuterFluct_zero_left, Label.StepChoice.innerOuterFluct, Pi.add_apply,
    extendFluct_apply_of_notMem _ _ hin, zero_add]

/-- **`ζ(Ω^c_{n+1})` at the field `eq:step-field` does not depend on the inner fluctuation**
(Core, `def:step-operation`, where it stands under the integral over `A'`, outside the inner
integral), for a union `Λ ⊆ Ω^{∼-1}_{n+1}` of cubes of `𝗋_{n+1}`: the weight reads the field off
the bonds meeting `Ω^{∼-1}_{n+1}` only (`stepZeta_congr`), where the inner fluctuation does not
change it (`stepField_innerOuterFluct_apply_of_notMem`).  The Core's `Λ_{n+1}` lies in
`Ω^{∼-2}_{n+1}`. -/
theorem stepZeta_stepField_innerOuterFluct (hΛ : Λ ⊆ shrink 1 σ.region.1) (g' : ℝ)
    (W' : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g' σ.region
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo) W' =
      H.stepZeta ℓ hk g' σ.region
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo) W' :=
  H.stepZeta_congr ℓ hk g' _ (fun _ hb ↦ H.stepField_innerOuterFluct_apply_of_notMem σ Ain Aout
    fun hbΛ ↦ hb (CubeSystem.stepBonds_mono hΛ hbΛ)) W'

/-- **The weight `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` at the field
`eq:step-field`** (Core, `thm:step-identity` for the weight, `def:step-operation`), for a union
`Λ ⊆ Ω^{∼-1}_{n+1}` of cubes of `𝗋_{n+1}`: the product of `ζ(Ω^c_{n+1})` at `A = A^out`, which
does not depend on the inner fluctuation (`stepZeta_stepField_innerOuterFluct`), of
`χ_n(Ω_n \ Ω^∼_{n+1})` at `V^{out}_n` (`regionTest_sdiff_unionSites_enlarge_stepField`), and of
the weight of the gauge fixing at the points `Γ_{n+1}` of `T^{(n+1)}` in `Ω_{n+1}`, which is read
in all of `Γ_{n+1}` and stays under the integral over `A^in`. -/
theorem stepFieldWeight_stepField_innerOuterFluct (hΛ : Λ ⊆ shrink 1 σ.region.1) (g' : ℝ)
    (W' : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ σ.region g'
        (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w Vo) W' =
      H.stepZeta ℓ hk g' σ.region
          (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) w Vo) W' *
        H.regionTest n hk.le
          (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge σ.region.1)) Vo *
        Real.exp (-(1 / g' ^ 2) * H.𝔱.gaugeFixingFunction n hk
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region))
          (H.stepField ℓ hLR σ.region W V g (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) w
            Vo)) := by
  rw [stepFieldWeight, H.stepZeta_stepField_innerOuterFluct σ Ain Aout hΛ,
    regionTest_sdiff_unionSites_enlarge_stepField]

end Inner

end HistoryTests

end WilsonLoop

end CoreLean
