module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.LocalAverages
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Core.VariationalCovariance

@[expose] public section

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
* the covariance of the mixed data of `def:boundary-field`(i) under `ŵ`, bond by bond, and the
  reduction of the covariance of the boundary field `𝐇^{(n)}` (`eq:covariant-boundary-field`) to
  that of the localised minimiser.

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
* `CoreLean.WilsonLoop.DomainSeq.localisedMinimiser_gauge`: the localised minimiser is covariant
  for data which agree with a gauge transform where the problem reads them.
* `CoreLean.WilsonLoop.DomainSeq.localisedField_gauge`, `DomainSeq.covariantBoundaryField_gauge`:
  the covariance of `V^{(n)}_𝖸` and of `𝐇^{(n)}` follow from that of the localised minimiser.

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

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
  exact (iff_of_eq (congrArg (· ∈ D.Ω (n + 1)) (S.centre_cells_zero_cast x))).trans <| hx.trans
    (iff_of_eq (congrArg (· ∈ D.Ω (n + 1)) (S.centre_cells_zero_cast_add_unit x μ))).symm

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

/-! ### The covariance of the boundary field from that of the localised minimiser -/

variable {Y : Finset (Site S.size)}

/-- **The localised minimiser is covariant** (Core, the proof of `lem:boundary-covariance`(i), with
`lem:problem-covariance` and the uniqueness of `thm:minimiser`(ii)): under the hypotheses of
`thm:minimiser` on the support `Y` of the localised sequence (those of `eq_axialMinimiser`) and
`0 ≤ a^v_0 ≤ c₂` (under which the localised minimiser is the axial minimiser,
`localisedMinimiser_eq_axialMinimiser`), if the mixed data at the fields `V'_{n+1}`, `V_n` are
regular with the constant `a^v_1`, the mixed data at `V''_{n+1}`, `V''_n` are regular too and agree
where the problem on `Y` reads them (`Data.EqOnProblem`) with the transform of the former by a gauge
transformation `u` of `T^{(0)}` which preserves the axial gauge of the localised sequence, then the
localised minimiser at `V''_{n+1}`, `V''_n` is the transform by `u` of that at `V'_{n+1}`,
`V_n`. -/
theorem localisedMinimiser_gauge [NeZero N]
    (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L)
    {V' V'' : GField G (S.cellNum (n + 1))} {Vn Vn' : GField G (S.cellNum n)}
    (hV : IsRegularData P.hr (D.boundarySeq P Y n hn) Y (D.boundaryData P n hn V' Vn) P.a₁v)
    (u : Site S.size → G.carrier)
    (hu : ∀ F : GField G S.size, (D.boundarySeq P Y n hn).IsAxialGauge P.𝔱 P.hr F →
      (D.boundarySeq P Y n hn).IsAxialGauge P.𝔱 P.hr (F.gauge u))
    (hV'' : IsRegularData P.hr (D.boundarySeq P Y n hn) Y (D.boundaryData P n hn V'' Vn') P.a₁v)
    (h : (D.boundaryData P n hn V'' Vn').EqOnProblem (D.boundarySeq P Y n hn) Y
      ((D.boundaryData P n hn V' Vn).gauge u)) :
    D.localisedMinimiser P Y n hn V'' Vn' = (D.localisedMinimiser P Y n hn V' Vn).gauge u := by
  rw [localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc,
    localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc,
    axialMinimiser_congr (iff_of_true hV'' ((isRegularData_gauge_iff _ _ _ _ _ _).2 hV)) h]
  exact axialMinimiser_gauge hRM hWL hW hM ha₁ hV u hu

/-- **The field `V^{(n)}_𝖸 = M^n(U_𝖸)` is covariant when the localised minimiser is** (Core, the
proof of `lem:boundary-covariance`(i)): if the localised minimiser at the fields `V''_{n+1}`,
`V''_n` is the transform by a gauge transformation `u` of `T^{(0)}` of that at `V'_{n+1}`, `V_n`,
and the data `V''₀` of the layer `0` agree with the transform of the data `V'₀` off the bonds of
`Y` (where the minimiser is continued by them), then `M^n(U_𝖸)` is transformed by `u` at the
centres of the cells of the scale `n` (`lem:average`(iii), `fieldAverage_gauge`). -/
theorem localisedField_gauge {V' V'' : GField G (S.cellNum (n + 1))}
    {Vn Vn' : GField G (S.cellNum n)} (u : Site S.size → G.carrier)
    (hU : D.localisedMinimiser P Y n hn V'' Vn' = (D.localisedMinimiser P Y n hn V' Vn).gauge u)
    (hB : ∀ b ∉ bondsIn Y, (D.boundaryData P n hn V'' Vn').background b.1 b.2 =
      ((D.boundaryData P n hn V' Vn).gauge u).background b.1 b.2) :
    D.localisedField P Y n hn V'' Vn' =
      (D.localisedField P Y n hn V' Vn).gauge
        fun y ↦ u ((S.cells n (Nat.le_of_succ_le hn)).centre y) := by
  rw [localisedField, localisedField, hU, SupportField.extend_congr_background hB,
    Data.background_gauge, SupportField.extend_gauge, fieldAverage_gauge]

/-- **`𝐇^{(n)}` is covariant when `V^{(n)}_𝖸` is** (Core, the end of the proof of
`lem:boundary-covariance`(i)): if the field `V^{(n)}_𝖸(𝐔^w)` is the transform of `V^{(n)}_𝖸(𝐔)`
by `ŵ = w ∘ c` (`DomainSeq.stepCentre`) at the centres of the cells of the scale `n`, then at every
bond `b` of `T^{(n)}`, `𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)`.  The transports `τ_x` are
transformed by `ŵ` on the left and by `w` on the right (`stepTransport_gauge`), `M^n(𝐔)` by `w`
(`fieldAverage_gauge`), and the algebra is `boundaryValue_gauge`. -/
theorem covariantBoundaryField_gauge (F : GField G S.size) (w : Site S.size → G.carrier)
    (h : D.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn (F.gauge w))
        (fieldAverage S P.hr n (Nat.le_of_succ_le hn) (F.gauge w)) =
      (D.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F)
        (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).gauge
          fun y ↦ w (D.stepCentre n hn ((S.cells n (Nat.le_of_succ_le hn)).centre y)))
    (b : Fin 4 × Site (S.cellNum n)) :
    D.covariantBoundaryField P Y n hn (F.gauge w) b =
      Ad (w ((S.cells n (Nat.le_of_succ_le hn)).centre b.2) : (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (D.covariantBoundaryField P Y n hn F b) := by
  rw [covariantBoundaryField, covariantBoundaryField, h, fieldAverage_gauge]
  simp only [stepTransport_gauge (hn := hn) F w b.2,
    stepTransport_gauge (hn := hn) F w (b.2 + unit _ b.1), GField.gauge, Subgroup.coe_mul,
    Subgroup.coe_inv]
  exact boundaryValue_gauge _ _ _ _ _ _ _ _

end DomainSeq

end WilsonLoop

end CoreLean

end
