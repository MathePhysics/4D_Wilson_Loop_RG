module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.LayerCongr
public import CoreLean.WilsonLoop.Core.RegionCells

/-!
# The blocks of a plaquette, and the plaquettes of the data of two sequences

A plaquette `p'` of the data of a layer `Γ_j` (`def:regular-data` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the domains `Ω_j`, `Ω_{j+1}` at its corners, the
data of the scale `j` on its bonds, and those of the scale `j - 1` in the blocks `B^j` of its
corners.  So two sequences of domains with the same points among the corners, and two data which
agree in the blocks, have the same plaquette there.  This is how the proofs of `prop:chain-regular`
and `prop:history-regular` of the Core compare the data of two sequences of domains.

## Main statements

* `CoreLean.WilsonLoop.Scales.dinf_le_two_mul_of_mem_plaqCells`: the points of the blocks of the
  corners of a plaquette (`Scales.plaqCells`) are within `2 a_j` of each other.
* `CoreLean.WilsonLoop.dataPlaqField_apply_congr_of_iff`: the data on a plaquette are the same for
  two sequences with the same domain at its corners.
* `CoreLean.WilsonLoop.dataPlaqField_apply_congr_of_eqOn_bondCells`: the datum of a bond on the
  plaquettes of a layer reads the data in the blocks of the bond.
* `CoreLean.WilsonLoop.IsRegularData.plaqDev_le_of_eqOn_plaqCells`: the bound of a plaquette of one
  sequence and its data by the regularity of the data of another.

## References

* Core, `def:regular-data`, `lem:average`(ii), the proofs of `prop:chain-regular` ("The four sets of
  data") and `prop:history-regular`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The blocks of a plaquette -/

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {p : Site (S.cellNum j) × Fin 4 × Fin 4}

/-- The centre of the block of a corner lies in the blocks of the plaquette. -/
theorem centre_mem_plaqCells {y : Site (S.cellNum j)} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) :
    (S.cells j hj).centre y ∈ S.plaqCells hj p :=
  mem_plaqCells.2 <| (CubeGrid.cubeOf_centre (g := S.cells j hj) y).symm ▸ hy

/-- The block of a point of the blocks of a plaquette is the block of a corner. -/
theorem centre_cubeOf_mem_plaqCornerSites {x : Site S.size} (hx : x ∈ S.plaqCells hj p) :
    (S.cells j hj).centre ((S.cells j hj).cubeOf x) ∈ DomainSeq.plaqCornerSites j hj p :=
  DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_plaqCells.1 hx)

open Blocks in
/-- **The points of the blocks of a plaquette are within `2 a_j` of each other.** -/
theorem dinf_le_two_mul_of_mem_plaqCells (hp : p.2.1 ≠ p.2.2) {x x' : Site S.size}
    (hx : x ∈ S.plaqCells hj p) (hx' : x' ∈ S.plaqCells hj p) :
    dinf x x' ≤ 2 * S.L ^ j := by
  have h₁ : dinf x ((S.cells j hj).centre ((S.cells j hj).cubeOf x')) ≤
      (S.L ^ j - 1) / 2 + S.L ^ j :=
    (CubeGrid.dinf_centre_le (r := 1) (Cubes.near_iff.1 (DomainSeq.touch_of_mem_plaqCornerSites hp
      (centre_cubeOf_mem_plaqCornerSites hx) (centre_cubeOf_mem_plaqCornerSites hx')))).trans_eq
        (by rw [mul_one]; rfl)
  have h₂ : dinf x' ((S.cells j hj).centre ((S.cells j hj).cubeOf x')) ≤ (S.L ^ j - 1) / 2 :=
    mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf x'))
  have h₃ := dinf_triangle x ((S.cells j hj).centre ((S.cells j hj).cubeOf x')) x'
  rw [dinf_comm] at h₂
  omega

end Scales

/-! ### Two sequences of domains -/

section TwoSequences

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {V V' : Data G S} {j : ℕ} {hj : j ≤ S.k}
  {p : Site (S.cellNum j) × Fin 4 × Fin 4}

variable (hr) in
/-- **The data on the plaquettes of a layer read the domains at the ends of the bond only**: two
sequences whose domains of order `j` contain an end of `b` together give the same datum
`dataPlaqField` at `b`. -/
theorem dataPlaqField_apply_congr_of_iff (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)}
    (h : (S.cells j hj).centre b.2 ∈ D'.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D'.Ω j ↔
      (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j) :
    dataPlaqField hr D' V j hj b.1 b.2 = dataPlaqField hr D V j hj b.1 b.2 := by
  cases j with
  | zero => rfl
  | succ i =>
    by_cases hc : (S.cells (i + 1) hj).centre b.2 ∈ D.Ω (i + 1) ∨
        (S.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem hr D' V hj (h.2 hc), dataPlaqField_apply_of_mem hr D V hj hc]
    · rw [dataPlaqField_succ_apply_of_not_mem hr D' V hj (mt h.1 hc),
        dataPlaqField_succ_apply_of_not_mem hr D V hj hc]

/-- **The datum of a bond on the plaquettes of a layer reads the data in the blocks of the bond**
(Core, `def:regular-data`, `lem:average`(ii)): the datum at the bond itself if one of its ends lies
in `Ω_j`, and otherwise the data of the scale `j - 1` in the blocks of its ends. -/
theorem dataPlaqField_apply_congr_of_eqOn_bondCells {b : Fin 4 × Site (S.cellNum j)}
    (h : (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j →
      V j b.1 b.2 = V' j b.1 b.2)
    (hV : ∀ i (hi : i ≤ S.k), i < j → ∀ c ∈ S.bondsWithin i hi (S.bondCells hj b),
      V i c.1 c.2 = V' i c.1 c.2) :
    dataPlaqField hr D V j hj b.1 b.2 = dataPlaqField hr D V' j hj b.1 b.2 := by
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hbΩ, dataPlaqField_apply_of_mem hr D V' hj hbΩ, h hbΩ]
  · cases j with
    | zero => simp [D.Ω_zero] at hbΩ
    | succ i =>
      refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hbΩ
        (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b)
        (eqOnBondsIn_toConfig_iff.2 fun c hc ↦ hV i (by omega) i.lt_succ_self c ?_)
      obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
      exact Scales.mem_bondsWithin.2 ⟨CubeGrid.mem_pointsIn.1 h₁, CubeGrid.mem_pointsIn.1 h₂⟩

/-- **The data on a plaquette of a layer read the data in its blocks** (Core, `def:regular-data`,
`lem:average`(ii)), of the scale `j` and of the scale `j - 1`. -/
theorem eqOnBondsIn_dataPlaqField_of_eqOn_plaqCells
    (hV : ∀ i (hi : i ≤ S.k), i ≤ j → ∀ b ∈ S.bondsWithin i hi (S.plaqCells hj p),
      V i b.1 b.2 = V' i b.1 b.2) :
    EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D V j hj)
      (dataPlaqField hr D V' j hj) := fun b hb ↦ by
  have hc₁ := Scales.centre_mem_plaqCells (hj := hj) (mem_bondsIn.1 hb).1
  have hc₂ := Scales.centre_mem_plaqCells (hj := hj) (mem_bondsIn.1 hb).2
  exact dataPlaqField_apply_congr_of_eqOn_bondCells
    (fun _ ↦ hV j hj le_rfl b (Scales.mem_bondsWithin.2 ⟨hc₁, hc₂⟩)) fun i hi hij c hc ↦
      hV i hi hij.le c (Scales.bondsWithin_mono
        (S.bondCells_subset hj (S.isUnion_plaqCells hj p) hc₁ hc₂) hc)

/-- **A plaquette of the data of one sequence is bounded by the regularity of the data of another**
(Core, the proof of `prop:chain-regular`, "The four sets of data"): let `p'` be a plaquette of the
data of the layer `j` of the sequence `D`, let `D'` have the same points as `D` among its corners,
in the sense of `DomainSeq.mem_layerPlaquettes_of_iff`, and let the data `V` and `V'` agree in its
blocks.  If `V'` is regular for `D'` on a set `W` which contains the corners, with the constant `a`,
then `p'` is at most `a`. -/
theorem IsRegularData.plaqDev_le_of_eqOn_plaqCells {W : Finset (Site S.size)} {a : ℝ}
    (h : IsRegularData hr D' W V' a) (hp : p ∈ D.layerPlaquettes j hj)
    (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W)
    (hΩ : ∀ x ∈ DomainSeq.plaqCornerSites j hj p, x ∈ D.Ω j ↔ x ∈ D'.Ω j)
    (hΩ' : ∀ x ∈ DomainSeq.plaqCornerSites j hj p, x ∈ D'.Ω (j + 1) → x ∈ D.Ω (j + 1))
    (hV : ∀ i (hi : i ≤ S.k), i ≤ j → ∀ b ∈ S.bondsWithin i hi (S.plaqCells hj p),
      V i b.1 b.2 = V' i b.1 b.2) :
    (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ a := by
  refine le_of_eq_of_le (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)))
    (h j hj p (DomainSeq.mem_layerPlaquettes_of_iff hp hΩ hΩ') hpW)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  exact (eqOnBondsIn_dataPlaqField_of_eqOn_plaqCells hV b hb).trans <|
    dataPlaqField_apply_congr_of_iff hr V' hj <| or_congr
      (hΩ _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁))
      (hΩ _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂))

end TwoSequences

end CoreLean.WilsonLoop
