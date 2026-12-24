module

public import CoreLean.LACentres
public import CoreLean.DetSetup
public import CoreLean.SeqDomFine
public import CoreLean.NearCubeGeom
public import CoreLean.LP4b
public import CoreLean.GridDG3
public import CoreLean.LAEnl2Geom

@[expose] public section

/-! # A union of cubes of `π_n` lies in the union of its hat cells

BALABAN_CORE.tex, `def:constituents`: for a union `S` of cubes, `Ŝ` is the union of the cubes of `π_n` whose interiors
meet `S`; for `S` itself a union of cubes of `π_n`, `S ⊂ Ŝ`. In the Lean form the hat cells of a set are the points of
the grid of `π_n` whose cubes contain the image of a fine site of the set (`hatCells`). Every point of the grid is the
image of a fine site, the grid being a sublattice of the lattice of the fine sites (`range_emb`); so the cube of a
point of the grid in a union `X` of such cubes has its own centre as a site of `X` in it, and lies in the union of the
hat cells (`cubeUnion_sub_centre_hat`).
* `cubeUnion_sub_centre_hat`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **A union of cubes of `π_n` lies in the union of its hat cells** (see the module documentation). -/
theorem cubeUnion_sub_centre_hat (hmn : S.mM + n ≤ (TT).mT + (TT).k) {X : Set (Tor (ellT (TT).L (TT).mT))}
    (hX : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM n) X) :
    X ⊆ centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) := by
  obtain ⟨Cs, hCs, rfl⟩ := hX
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hcL : c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := hCs hc
  -- the point `c` of the grid is the image of a fine site
  have hcT : c ∈ T (TT).L (TT).k (TT).mT 0 := fun ν => by
    obtain ⟨r, hr⟩ := hcL ν
    refine ⟨r * ((TT).L ^ (S.mM + n) : ℕ), ?_⟩
    rw [hr, piSide_eq]
    unfold sp
    push_cast
    ring_nf
  rw [← range_emb (N := SequenceAverages.N0 (TT)) (TT).Lpos (SequenceAverages.N0_eq (TT))] at hcT
  obtain ⟨x, hx⟩ := hcT
  have hcc : c ∈ cell (piSide (S := TT) S.mM n) c :=
    mem_cell.2 (by rw [sub_self, norm_zero]; exact div_nonneg (piSide_pos S.mM n).le (by norm_num))
  refine mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hcL, x, ?_, ?_⟩, hyc⟩
  · show (TT).ef x ∈ RetainedSmallField.cubesOf (TT) (piSide (S := TT) S.mM n) Cs
    rw [show (TT).ef x = c from hx]
    exact mem_iUnion₂.2 ⟨c, hc, hcc⟩
  · rw [show (TT).ef x = c from hx]
    exact hcc

/-- **`□₀ ⊂ Y^{∼−2}`** for a step cube whose hat cells lie in a union `Y₀` with `Y₀^{∼2} = Y` (`def:constituents`(iii),
the fourth term of `eq:potential-pair`). -/
theorem cube0_sub_tildeNeg (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn : n ≤ S.k) (k : Fin 4 → Fin (StepCubes.stepQ S n))
    (Y₀ : Finset (Tor (ellT (TT).L (TT).mT))) (hY₀ : Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hsub : hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k) ⊆ Y₀) :
    RetainedSmallField.cube0 S n k ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2
      (centreYc S n mw hmw' hC (enl2Cells S n mw hmw' hC hmn Y₀)) := by
  have hY : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n)
      (RetainedSmallField.stepCube S n k) := by
    obtain ⟨y, hy, e⟩ := RetainedSmallField.isScaleCube_stepCube S n k
    rw [e]
    exact RetainedSmallField.isCubeUnion_scaleCube S (RetainedSmallField.gridSide_pos S S.mM n) y hy
  have h0 := RetainedSmallField.isCubeUnion_tildeIter S hY 5
  rw [GridMaps.gridSide_eq_piSide] at h0
  have hcube : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM n) (RetainedSmallField.cube0 S n k) := h0
  refine (cubeUnion_sub_centre_hat S n mw hmw' hC hmn hcube).trans ?_
  have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k)) ⊆
      centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hsub hc, hxc⟩
  exact hmono.trans (centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀)

end RetainedUnit
end CoreLean
