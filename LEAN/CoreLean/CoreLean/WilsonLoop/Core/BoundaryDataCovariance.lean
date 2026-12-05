import CoreLean.WilsonLoop.Core.BoundaryField
import CoreLean.WilsonLoop.Core.LocalAverages
import CoreLean.WilsonLoop.Core.Locality
import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The locality of the data of the plaquettes and the covariance of the mixed data

The proof of `lem:boundary-covariance`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
compares the data of the localised minimiser at a configuration `𝐔^w` with the transform of the
data at `𝐔` by the gauge transformation `ŵ = w ∘ c` (`DomainSeq.stepCentre`), which is constant on
the blocks of the order `n + 1` in `Ω_{n+1}` and on those of the order `n` elsewhere.  The two
agree on the bonds which do not cross the boundary of `Ω_{n+1}` and on all the bonds of the
lattices `T^{(i)}`, `i ≥ n + 1`, but not on every bond; so the comparison of the regularity of the
two data (`IsRegularData`) needs the locality of what that predicate reads.  This file provides
both halves, for a general sequence of domains:

* the locality of the data on the plaquettes of the layers (`dataPlaqField`, `def:regular-data`),
  from those of the deviation of a plaquette (`plaqDev_congr`) and of the average `M` of a step
  (`stepAverage_apply_congr`, `lem:average`(ii));
* the covariance of the mixed data of `def:boundary-field`(i) under `ŵ`, bond by bond.

## Main statements

* `CoreLean.WilsonLoop.dataPlaqField_succ_apply_congr_of_notMem`: the locality of the data on the
  plaquettes of the layers at a bond with no end in `Ω_{j+1}`.
* `CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply_of_mem_bondsMeeting`,
  `.boundaryData_gauge_apply_of_notMem_bondsMeeting`: the mixed data of the transformed fields at
  a single bond.
* `CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply`: at a bond which does not cross the
  boundary of `Ω_{n+1}`, the mixed data of the transformed fields are the transform of the mixed
  data by `ŵ`; `DomainSeq.boundaryData_gauge_of_succ_le`: the same on every bond of the lattices
  `T^{(i)}`, `i ≥ n + 1`.
* `CoreLean.WilsonLoop.DomainSeq.isAxialGauge_gauge_stepCentre`: `ŵ` preserves the axial gauge of
  the localised sequence.

## References

* Core, `lem:average`(ii), (iii), `def:regular-data`, `def:boundary-field`(i),
  `lem:chain-transport`(iii), the proof of `lem:boundary-covariance`(i).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The locality of the average and of the data of the plaquettes -/

section Locality

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} (hr : G.IsLogRadius r)

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The locality of the data on the plaquettes of the layers** (Core, `def:regular-data`,
`lem:average`(ii)): at a bond of `T^{(j+1)}` with no end in `Ω_{j+1}`, whose ends are centres in a
union `W` of cells of `T^{(j+1)}`, the datum `M(V_j)` reads the data `V_j` only on the bonds of
the points of `T^{(j)}` in `W`. -/
theorem dataPlaqField_succ_apply_congr_of_notMem {V V' : Data G S} {j : ℕ} (hj : j + 1 ≤ S.k)
    {W : Finset (Site S.size)} (hW : (S.cells (j + 1) hj).IsUnion W)
    {b : Fin 4 × Site (S.cellNum (j + 1))}
    (hb : ¬ ((S.cells (j + 1) hj).centre b.2 ∈ D.Ω (j + 1) ∨
      (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (j + 1)))
    (hbW : (S.cells (j + 1) hj).centre b.2 ∈ W)
    (hbW' : (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ W)
    (hV : EqOnBondsIn ((S.cells j (by omega)).pointsIn W) (V j).toConfig (V' j).toConfig) :
    dataPlaqField hr D V (j + 1) hj b.1 b.2 = dataPlaqField hr D V' (j + 1) hj b.1 b.2 := by
  rw [dataPlaqField_succ_apply_of_not_mem hr D V hj hb,
    dataPlaqField_succ_apply_of_not_mem hr D V' hj hb]
  exact stepAverage_apply_congr hr hj hW le_rfl hbW hbW' hV

end Locality

/-! ### The covariance of the mixed data -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {n : ℕ} {hn : n + 1 ≤ S.k}

omit [CompactSpace G.carrier] in
variable (D) in
/-- The point `c(z)` of the proof of `lem:boundary-covariance`(i) is the point itself at the
centres of the cells of the scales `i ≥ n + 1`, which are centres of cells of the scales `n` and
`n + 1`. -/
theorem stepCentre_centre_of_succ_le {i : ℕ} (hi : i ≤ S.k) (h : n + 1 ≤ i)
    (c : (S.cells i hi).Idx) :
    D.stepCentre n hn ((S.cells i hi).centre c) = (S.cells i hi).centre c := by
  by_cases hz : (S.cells i hi).centre c ∈ D.Ω (n + 1)
  · rw [stepCentre_of_mem hz, Scales.centre_cubeOf_centre _ _ h]
  · rw [stepCentre_of_notMem hz, Scales.centre_cubeOf_centre _ _ (by omega)]

/-- **The mixed data of the transformed fields at a bond meeting `Ω_{n+1}`** (`lem:average`(iii)):
if the fields `V_{n+1}` and `V_n` are transformed by a gauge transformation `w` of the fine lattice
at the centres of their cells, the datum at a bond of `T^{(i)}` with an end in `Ω_{n+1}` is
conjugated by the values of `w` at the centres of the cells of the scale `n + 1` of its ends. -/
theorem boundaryData_gauge_apply_of_mem_bondsMeeting (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k)
    {μ : Fin 4} {y : Site (S.cellNum i)} (hm : (μ, y) ∈ S.bondsMeeting i hi (D.Ω (n + 1))) :
    D.boundaryData P n hn (V'.gauge fun y ↦ w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y ↦ w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) i μ y =
      w ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf ((S.cells i hi).centre y))) *
        D.boundaryData P n hn V' Vn i μ y *
        (w ((S.cells (n + 1) hn).centre
          ((S.cells (n + 1) hn).cubeOf ((S.cells i hi).centre (y + unit _ μ)))))⁻¹ := by
  rw [boundaryData_of_mem hi hm, straightExt_gauge, fieldAverage_gauge, boundaryData_of_mem hi hm]
  rfl

/-- **The mixed data of the transformed fields at a bond off `Ω_{n+1}`** (`lem:average`(iii)):
the datum at a bond of `T^{(i)}` with no end in `Ω_{n+1}` is conjugated by the values of `w` at the
centres of the cells of the scale `n` of its ends. -/
theorem boundaryData_gauge_apply_of_notMem_bondsMeeting (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k)
    {μ : Fin 4} {y : Site (S.cellNum i)} (hm : (μ, y) ∉ S.bondsMeeting i hi (D.Ω (n + 1))) :
    D.boundaryData P n hn (V'.gauge fun y ↦ w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y ↦ w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) i μ y =
      w ((S.cells n (Nat.le_of_succ_le hn)).centre
          ((S.cells n (Nat.le_of_succ_le hn)).cubeOf ((S.cells i hi).centre y))) *
        D.boundaryData P n hn V' Vn i μ y *
        (w ((S.cells n (Nat.le_of_succ_le hn)).centre
          ((S.cells n (Nat.le_of_succ_le hn)).cubeOf
            ((S.cells i hi).centre (y + unit _ μ)))))⁻¹ := by
  rw [boundaryData_of_notMem hi hm, straightExt_gauge, fieldAverage_gauge,
    boundaryData_of_notMem hi hm]
  rfl

/-- **The mixed data are covariant at the bonds which do not cross the boundary of `Ω_{n+1}`**
(Core, the proof of `lem:boundary-covariance`(i), with `lem:chain-transport`(iii) and
`lem:average`(iii)): if the fields `V_{n+1}` and `V_n` are transformed by a gauge transformation
`w` of the fine lattice at the centres of their cells, then at a bond of `T^{(i)}` whose ends are
both in `Ω_{n+1}` or both outside it, the datum is transformed by `ŵ = w ∘ c`
(`DomainSeq.stepCentre`). -/
theorem boundaryData_gauge_apply (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n))
    (w : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)}
    (hy : (S.cells i hi).centre y ∈ D.Ω (n + 1) ↔
      (S.cells i hi).centre (y + unit _ μ) ∈ D.Ω (n + 1)) :
    D.boundaryData P n hn (V'.gauge fun y ↦ w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y ↦ w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) i μ y =
      (D.boundaryData P n hn V' Vn).gauge (fun z ↦ w (D.stepCentre n hn z)) i μ y := by
  rw [Data.gauge_apply_of_le _ _ hi]
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi (D.Ω (n + 1))
  · have h2 : (S.cells i hi).centre y ∈ D.Ω (n + 1) ∧
        (S.cells i hi).centre (y + unit _ μ) ∈ D.Ω (n + 1) := by
      rcases Scales.mem_bondsMeeting.1 hm with h | h
      · exact ⟨h, hy.1 h⟩
      · exact ⟨hy.2 h, h⟩
    rw [boundaryData_gauge_apply_of_mem_bondsMeeting V' Vn w hi hm, GField.gauge]
    exact congrArg₂ (fun a b ↦ w a * _ * (w b)⁻¹) (stepCentre_of_mem h2.1).symm
      (stepCentre_of_mem h2.2).symm
  · have h2 : (S.cells i hi).centre y ∉ D.Ω (n + 1) ∧
        (S.cells i hi).centre (y + unit _ μ) ∉ D.Ω (n + 1) := by
      simpa only [Scales.mem_bondsMeeting, not_or] using hm
    rw [boundaryData_gauge_apply_of_notMem_bondsMeeting V' Vn w hi hm, GField.gauge]
    exact congrArg₂ (fun a b ↦ w a * _ * (w b)⁻¹) (stepCentre_of_notMem h2.1).symm
      (stepCentre_of_notMem h2.2).symm

/-- **The mixed data are covariant on the lattices `T^{(i)}`, `i ≥ n + 1`**: there the points of
the bonds are their own points `c(z)`, and the transforms of `V_{n+1}` and `V_n` by `w` at the
centres of their cells are those by `ŵ = w ∘ c` (`DomainSeq.stepCentre`). -/
theorem boundaryData_gauge_of_succ_le (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k)
    (h : n + 1 ≤ i) :
    D.boundaryData P n hn (V'.gauge fun y ↦ w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y ↦ w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) i =
      (D.boundaryData P n hn V' Vn).gauge (fun z ↦ w (D.stepCentre n hn z)) i := by
  funext μ y
  rw [Data.gauge_apply_of_le _ _ hi, GField.gauge]
  have hc : ∀ m (hm : m ≤ n + 1) (z : Site (S.cellNum i)),
      (S.cells m (by omega)).centre ((S.cells m (by omega)).cubeOf ((S.cells i hi).centre z)) =
        D.stepCentre n hn ((S.cells i hi).centre z) := fun m hm z ↦
    (Scales.centre_cubeOf_centre _ _ (by omega) _).trans
      (stepCentre_centre_of_succ_le D hi h _).symm
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi (D.Ω (n + 1))
  · rw [boundaryData_gauge_apply_of_mem_bondsMeeting V' Vn w hi hm]
    exact congrArg₂ (fun a b ↦ w a * _ * (w b)⁻¹) (hc _ le_rfl _) (hc _ le_rfl _)
  · rw [boundaryData_gauge_apply_of_notMem_bondsMeeting V' Vn w hi hm]
    exact congrArg₂ (fun a b ↦ w a * _ * (w b)⁻¹) (hc _ (by omega) _) (hc _ (by omega) _)

/-- **The background of the mixed data is covariant at the fine bonds which do not cross the
boundary of `Ω_{n+1}`**: `boundaryData_gauge_apply` on the lattice `T^{(0)}`. -/
theorem background_boundaryData_gauge_apply (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) {μ : Fin 4} {x : Site S.size}
    (hx : x ∈ D.Ω (n + 1) ↔ x + unit _ μ ∈ D.Ω (n + 1)) :
    (D.boundaryData P n hn (V'.gauge fun y ↦ w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y ↦ w ((S.cells n (Nat.le_of_succ_le hn)).centre y))).background μ x =
      ((D.boundaryData P n hn V' Vn).gauge fun z ↦ w (D.stepCentre n hn z)).background μ x := by
  rw [Data.background_apply, Data.background_apply]
  refine boundaryData_gauge_apply V' Vn w (Nat.zero_le _) ?_
  have e : (S.cells 0 (Nat.zero_le _)).centre
      (x.cast S.cellNum_zero.symm + unit (S.cellNum 0) μ) = x + unit _ μ := by
    rw [← Site.cast_add_unit]
    exact Scales.centre_cells_zero_cast S _
  have e0 := Scales.centre_cells_zero_cast S x
  exact (iff_of_eq (congrArg (· ∈ D.Ω (n + 1)) e0)).trans
    (hx.trans (iff_of_eq (congrArg (· ∈ D.Ω (n + 1)) e.symm)))

variable (D) in
/-- **`ŵ = w ∘ c` preserves the axial gauge** (Core, the proof of `lem:boundary-covariance`(i):
"the transform by `ŵ` of a configuration in the axial gauge is in the axial gauge, because `ŵ` is
constant on the blocks of the points of the determining set"): for a sequence of domains `D'`
whose domain `Ω'_{n+1}` lies in `Ω_{n+1}` and whose domains above the order `n + 1` are empty
(the localised sequence of a step), the transform of a field in the axial gauge of `D'` by
`ŵ = w ∘ c` (`DomainSeq.stepCentre`) is in the axial gauge of `D'`, for every rule `𝔱`.

By `DomainSeq.IsAxialGauge.gauge` it suffices that, at a point `x` of the scale `j(x) > m`, `ŵ`
take the same value at the centres of the cells of the scales `m + 1` and `m` of `x`; both lie in
the cell of the scale `n + 1` of `x`, so on the side of `x` of the boundary of `Ω_{n+1}`, and `c`
maps them to the same point (the centre of the cell of the scale `n + 1` of `x` if `x ∈ Ω_{n+1}`,
and the centre of its cell of the scale `n` otherwise, when `m < n`). -/
theorem isAxialGauge_gauge_stepCentre {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} (hΩ : D'.Ω (n + 1) ⊆ D.Ω (n + 1)) (hΩ' : D'.Ω (n + 2) = ∅)
    {r : ℝ} {𝔱 : TransportRule G S} {hr : G.IsLogRadius r} {F : GField G S.size}
    (hF : D'.IsAxialGauge 𝔱 hr F) (w : Site S.size → G.carrier) :
    D'.IsAxialGauge 𝔱 hr (F.gauge fun z ↦ w (D.stepCentre n hn z)) := by
  refine hF.gauge fun x m hm ↦ congrArg w ?_
  have hm1 : x ∈ D'.Ω (m + 1) := (D'.mem_toDomSeq_Ω).1 ((D'.toDomSeq.mem_iff x (m + 1)).2 hm)
  have hmn : m ≤ n := by
    by_contra h
    have h' := D'.Ω_anti (show n + 2 ≤ m + 1 by omega) hm1
    rw [hΩ'] at h'
    exact Finset.notMem_empty _ h'
  have hU : (S.cells (n + 1) hn).IsUnion (D.Ω (n + 1)) := D.isUnion_cells hn
  have hmem : ∀ j (hj : j ≤ n + 1), (S.cells j (by omega)).centre
      ((S.cells j (by omega)).cubeOf x) ∈ D.Ω (n + 1) ↔ x ∈ D.Ω (n + 1) := fun j hj ↦ by
    rw [hU.mem_iff_centre, Scales.cubeOf_centre_cubeOf _ _ hj, ← hU.mem_iff_centre]
  by_cases hx : x ∈ D.Ω (n + 1)
  · rw [stepCentre_of_mem ((hmem _ (by omega)).2 hx), stepCentre_of_mem ((hmem _ (by omega)).2 hx),
      Scales.cubeOf_centre_cubeOf _ _ (by omega), Scales.cubeOf_centre_cubeOf _ _ (by omega)]
  · have hmn' : m + 1 ≤ n := by
      by_contra h
      obtain rfl : m = n := by omega
      exact hx (hΩ hm1)
    rw [stepCentre_of_notMem (mt (hmem _ (by omega)).1 hx),
      stepCentre_of_notMem (mt (hmem _ (by omega)).1 hx),
      Scales.cubeOf_centre_cubeOf _ _ hmn', Scales.cubeOf_centre_cubeOf _ _ (by omega)]

end DomainSeq

end WilsonLoop

end CoreLean

end
