module

public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The averages of the stages under a gauge transformation of the fine lattice

The average `θ̄_j = ∫_{𝒢_j} (𝗀_jψ_j)(V^u) du` of a stage of the operation `𝐑` (Core,
`def:r-operation`(i)) is invariant under a gauge transformation `w` of `T^{(0)}` which has the same
value at the points of `T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j`, except where the
stage fixes the gauge itself, that is, in `W_j^{∼5}`.  On the blocks of the points of `𝖯_j` the
transformation is absorbed by the integration over `𝒢_j`.

The Core proves the invariance under the groups `𝒢_i` of the stages (`lem:r-decomposition`).  The
statement here holds for the gauge transformations which the steps of the renormalisation group
integrate over: the step `j + 1` fixes the gauge at the points of `T^{(j+1)}` in
`W_j^{∼8} \ W_j^{∼5}` (`lem:preparatory-geometry`(iii)), so a gauge transformation of the fields of
a term has one value on the blocks there.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageGaugeAverage_gauge`: `θ̄_j(V^w) = θ̄_j(V)`.

## The argument

For `u ∈ 𝒢_j` put `u'(y) = w(c_{j+1}(y))⁻¹ u(y) w(y)`, `y ∈ 𝖯'_j`, with `c_{j+1}(y)` the centre of
the block of `y` (`stageGaugeShift`).  The map `u ↦ u'` preserves the Haar measure, and
`ũ w = k ũ'` with a transformation `k` which on the block of a point of `𝖯_j` has the value of `w`
at its centre at all the points of `T^{(j)}`, and equals `w` there elsewhere.  So `k` leaves
`𝗀_jψ_j` invariant (`stageWeight_gauge`).

## References

* Core, `def:r-operation`(i), `lem:r-decomposition`, `lem:stage-invariance`,
  `lem:preparatory-geometry`.
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

section Shift

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} {hj : j < n}

/-- The value of `ũ` at a point of `T^{(j)}` in `𝖯'_j`. -/
theorem stageBlockGauge_centre_coe (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (y : ℓ.stageGaugeSites P X j hj) :
    ℓ.stageBlockGauge P X j hj u ((C.cells j (hj.trans_le ℓ.ord_le).le).centre y.1) = u y :=
  (CubeGrid.blockConst_centre _ _ _).trans (Scales.extendOne_apply_coe u y)

/-- `ũ` is `1` at the points of `T^{(j)}` outside `𝖯'_j`. -/
theorem stageBlockGauge_centre_of_notMem_sites (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    {z : Site (C.cellNum j)} (hz : z ∉ ℓ.stageGaugeSites P X j hj) :
    ℓ.stageBlockGauge P X j hj u ((C.cells j (hj.trans_le ℓ.ord_le).le).centre z) = 1 :=
  (CubeGrid.blockConst_centre _ _ _).trans
    (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hz (ha ▸ a.2))

variable (ℓ P X hj) in
/-- **The change of variables `u'(y) = w(c_{j+1}(y))⁻¹ u(y) w(y)` of `𝒢_j`** of a gauge
transformation `w` of `T^{(0)}`, with `c_{j+1}(y)` the centre of the block of `y ∈ 𝖯'_j`. -/
def stageGaugeShift (w : Site C.size → G.carrier) (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageGaugeSites P X j hj → G.carrier :=
  (fun y ↦ (w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
      (C.blockCentre j (hj.trans_le ℓ.ord_le) y.1)))⁻¹) * u *
    fun y ↦ w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre y.1)

/-- The change of variables `u ↦ u'` preserves the Haar measure of `𝒢_j`, in integrals. -/
theorem integral_stageGaugeShift [CompactSpace G.carrier] (w : Site C.size → G.carrier)
    (f : (ℓ.stageGaugeSites P X j hj → G.carrier) → ℝ) :
    ∫ u, f (ℓ.stageGaugeShift P X hj w u) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ u, f u ∂(Measure.pi fun _ ↦ haar G) :=
  (integral_mul_left_eq_self (fun u ↦ f (u * _)) _).trans (integral_mul_right_eq_self f _)

/-- **`ũ w = k ũ'` for a gauge transformation `w` of `T^{(0)}`**, with `u'` the image of `u ∈ 𝒢_j`
under the change of variables `stageGaugeShift`, where `k` equals `w` on `Ω_{j+1}` and has the same
value at the points of `T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j`, if `w` has for the
blocks in `D_j \ W_j^{∼5}`: at the points of `𝖯'_j` the value of `k` is that of `w` at the centre of
the block, and at the other points of `T^{(j)}` it is that of `w`. -/
theorem exists_stageBlockGauge_mul_eq (hX : ℓ.IsSmallOld P X) (w : Site C.size → G.carrier)
    (hD : ∀ x ∈ ℓ.stageDomain P X j, x ∉ ℓ.oldNbhd X j 5 →
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
          ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
          ((C.cells j (hj.trans_le ℓ.ord_le).le).cubeOf x)))
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ∃ k : Site C.size → G.carrier,
      ℓ.stageBlockGauge P X j hj u * w =
          k * ℓ.stageBlockGauge P X j hj (ℓ.stageGaugeShift P X hj w u) ∧
        (∀ x ∈ ℓ.Ω (j + 1), k x = w x) ∧
        ∀ x ∈ ℓ.stageDomain P X j,
          k ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
              ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) =
            k ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
              ((C.cells j (hj.trans_le ℓ.ord_le).le).cubeOf x)) := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  refine ⟨ℓ.stageBlockGauge P X j hj u * w *
    (ℓ.stageBlockGauge P X j hj (ℓ.stageGaugeShift P X hj w u))⁻¹, (inv_mul_cancel_right _ _).symm,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [stageBlockGauge_eq_one_of_mem_Ω _ hx]
  simp only [Pi.mul_apply, Pi.inv_apply]
  have h0 (v : ℓ.stageGaugeSites P X j hj → G.carrier) :
      ℓ.stageBlockGauge P X j hj v
        ((C.cells (j + 1) hk).centre ((C.cells (j + 1) hk).cubeOf x)) = 1 :=
    stageBlockGauge_centre_of_lt v j.lt_succ_self hk _
  rw [h0, h0, one_mul, inv_one, mul_one]
  -- the centre of the block of `x` is that of the point of `T^{(j)}` of `x`
  have hc := C.centre_blockCentre_cubeOf hk x
  by_cases hz : (C.cells j (Nat.le_of_succ_le hk)).cubeOf x ∈ ℓ.stageGaugeSites P X j hj
  · have h1 := stageBlockGauge_centre_coe u ⟨_, hz⟩
    have h2 := stageBlockGauge_centre_coe (ℓ.stageGaugeShift P X hj w u) ⟨_, hz⟩
    dsimp only at h1 h2
    rw [h1, h2, ← hc]
    simp only [stageGaugeShift, Pi.mul_apply]
    group
  rw [stageBlockGauge_centre_of_notMem_sites _ hz, stageBlockGauge_centre_of_notMem_sites _ hz,
    one_mul, inv_one, mul_one]
  by_cases hx5 : x ∈ ℓ.oldNbhd X j 5
  swap
  · exact hD x hx hx5
  -- in `D_j ∩ W_j^{∼5}` a point outside `𝖯'_j` is the centre of its block
  have hz' := not_and_not_right.1 (mt Scales.mem_offCentrePoints.2 hz)
  rw [← hc, hz']
  rw [CubeGrid.parent_cubeOf (Scales.cells_side_dvd_cells _ _ j.le_succ), stageGaugePoints,
    CubeGrid.mem_pointsIn]
  exact (((((hX.isUnion_stageDomain hj).of_dvd (C.cells_side_dvd_pi _)).inter
    ((isUnion_oldNbhd hj 5).of_dvd (C.cells_side_dvd_r _))).mem_iff_centre x).1
      (mem_inter.2 ⟨hx, hx5⟩))

end Shift

namespace IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {w : Site C.size → G.carrier} {l : ℕ} {B₃ : ℝ}

/-- **`θ̄_j` is invariant** (Core, `def:r-operation`(i), `lem:r-decomposition`), `j = h + l`, as a
function of `V^{(l)}` at a fixed outer variable, under a gauge transformation `w` of `T^{(0)}` which
is constant on the blocks of the points of `T^{(n)}` in `X ∩ Ω_n` and has the same value at the
points of `T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j \ W_j^{∼5}`: the points of
`T^{(j+1)}` in `D_j ∩ W_j^{∼5}` are those of `𝖯_j`, where the average over `𝒢_j` absorbs `w`. -/
theorem stageGaugeAverage_gauge
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (hD : ∀ x ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + l),
      x ∉ ℓ.oldNbhd X (P.oldOrder n + l) 5 →
      w ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
          ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).cubeOf x)))
    (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    hX.stageGaugeAverage hL 𝔫 l hl (W.gauge w) A = hX.stageGaugeAverage hL 𝔫 l hl W A := by
  rw [stageGaugeAverage, stageGaugeAverage, ← integral_stageGaugeShift w fun u ↦
    hX.stageWeight hL 𝔫 l hl
      (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + l) hl u W) A]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  obtain ⟨k, he, hkΩ, hkD⟩ := exists_stageBlockGauge_mul_eq (hj := hl) hX w hD u
  dsimp only
  have e : ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + l) hl u (W.gauge w) =
      (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + l) hl
        (ℓ.stageGaugeShift P.toOperationParams X hl w u) W).gauge k := by
    rw [stageGaugeTransform, stageGaugeTransform, Data.gauge_gauge, Data.gauge_gauge, he]
  rw [e]
  refine stageWeight_gauge H' hl (fun x hxX hx ↦ ?_) hkD _ A
  have hsub : ℓ.Ω n ⊆ ℓ.Ω (P.oldOrder n + l + 1) := ℓ.toDomainSeq.Ω_anti hl
  have hc := ((ℓ.toDomainSeq.isUnion_cells ℓ.ord_le).mem_iff_centre x).1 hx
  rw [hkΩ x (hsub hx), hkΩ _ (hsub hc), hw x hxX hx]

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
