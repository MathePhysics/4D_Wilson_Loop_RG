module

public import CoreLean.RetainedMinimalSequence
public import CoreLean.LAGoodCubes
public import CoreLean.LAHatCube

@[expose] public section

/-! # A union of cubes of `π_j`, `j ⩽ n`, lies in the union of its hat cells

BALABAN_CORE.tex, `def:constituents`: `X ⊂ X̂` for the domain `X ∈ 𝐃_j` of a term, `j ⩽ n`. A cube of `π_j` centred at
`c'` lies in the cube of `π_n` which contains `c'`, the side of `π_n` being the odd multiple `L^{n−j}` of that of `π_j`
(`cell_sub_cell_of_mem`); the centre `c'` is the image of a fine site of `X` (`range_emb`), so that cube of `π_n` is a
hat cell of `X` (`cubeUnion_sub_centre_hat_le`). For `j = n` this is `cubeUnion_sub_centre_hat`.
`cube0_sub_tildeNeg_le`: for a cube of `π_m`, `m ⩽ n`, whose hat cells lie in a union `Y₀` with `Y₀^{∼2} = Y`,
`□₀ ⊂ □̂₀ ⊂ Y₀ ⊂ Y^{∼−2}` (`def:constituents`(iii) for the cubes of all the sets `𝒢_l`, the fourth term at the pairs of
`prop:localised-action`(vi)); for `m = n` this is `cube0_sub_tildeNeg`.
* `cubeUnion_sub_centre_hat_le`, `cube0_sub_tildeNeg_le`. -/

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

/-- **A union of cubes of `π_j`, `j ⩽ n`, lies in the union of its hat cells** (see the module documentation). -/
theorem cubeUnion_sub_centre_hat_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n)
    {X : Set (Tor (ellT (TT).L (TT).mT))} (hX : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X) :
    X ⊆ centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) := by
  obtain ⟨Cs, hCs, rfl⟩ := hX
  intro y hy
  obtain ⟨c', hc', hyc'⟩ := mem_iUnion₂.1 hy
  have hc'L : c' ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) := hCs hc'
  have hs : 0 < piSide (S := TT) S.mM j := piSide_pos S.mM j
  have hmj : S.mM + j ≤ (TT).mT + (TT).k := by omega
  -- the sides: `ℓ = Ms_j`, `s_n = L^{n−j}s_j`
  have hp : ellT (TT).L (TT).mT = ((2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) : ℕ) : ℝ) *
      piSide (S := TT) S.mM j := by
    rw [← GridMaps.gridSide_eq_piSide (S := TT)]
    exact RetainedSmallField.ellT_eq_gridSide (TT) hmj
  have hM : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) := by have := (TT).Lpos; positivity
  have hPn : piSide (S := TT) S.mM n = (((TT).L ^ (n - j) : ℕ) : ℝ) * piSide (S := TT) S.mM j := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    have e : S.mM + n = (n - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hodd : Odd ((TT).L ^ (n - j)) := (TT).L_odd.pow
  -- the cube of `π_n` containing `c'`
  obtain ⟨c, hcL, hc'c⟩ := cells_cover (piSide_pos (S := TT) S.mM n) c'
  have hcLj : c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) := lat_subset hPn hcL
  have hsub : cell (piSide (S := TT) S.mM j) c' ⊆ cell (piSide (S := TT) S.mM n) c := by
    rw [hPn] at hc'c ⊢
    exact GridMaps.cell_sub_cell_of_mem hs hM hp hodd hc'L hcLj hc'c
  -- `c'` is the image of a fine site of `X`
  have hcT : c' ∈ T (TT).L (TT).k (TT).mT 0 := fun ν => by
    obtain ⟨r, hr⟩ := hc'L ν
    refine ⟨r * ((TT).L ^ (S.mM + j) : ℕ), ?_⟩
    rw [hr, piSide_eq]
    unfold sp
    push_cast
    ring_nf
  rw [← range_emb (N := SequenceAverages.N0 (TT)) (TT).Lpos (SequenceAverages.N0_eq (TT))] at hcT
  obtain ⟨x, hx⟩ := hcT
  have hcc : c' ∈ cell (piSide (S := TT) S.mM j) c' :=
    mem_cell.2 (by rw [sub_self, norm_zero]; exact div_nonneg hs.le (by norm_num))
  refine mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hcL, x, ?_, ?_⟩, hsub hyc'⟩
  · show (TT).ef x ∈ RetainedSmallField.cubesOf (TT) (piSide (S := TT) S.mM j) Cs
    rw [show (TT).ef x = c' from hx]
    exact mem_iUnion₂.2 ⟨c', hc', hcc⟩
  · rw [show (TT).ef x = c' from hx]
    exact hc'c

/-- **`□₀ ⊂ Y^{∼−2}` for a step cube of any level `m ⩽ n`** whose hat cells lie in a union `Y₀` with `Y₀^{∼2} = Y` (see
the module documentation). -/
theorem cube0_sub_tildeNeg_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) {m : ℕ} (hm : m ≤ n)
    (k : Fin 4 → Fin (StepCubes.stepQ S m)) (Y₀ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hY₀ : Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hsub : hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k) ⊆ Y₀) :
    RetainedSmallField.cube0 S m k ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2
      (centreYc S n mw hmw' hC (enl2Cells S n mw hmw' hC hmn Y₀)) := by
  have hY : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) m)
      (RetainedSmallField.stepCube S m k) := by
    obtain ⟨y, hy, e⟩ := RetainedSmallField.isScaleCube_stepCube S m k
    rw [e]
    exact RetainedSmallField.isCubeUnion_scaleCube S (RetainedSmallField.gridSide_pos S S.mM m) y hy
  have h0 := RetainedSmallField.isCubeUnion_tildeIter S hY 5
  rw [GridMaps.gridSide_eq_piSide] at h0
  have hcube : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM m) (RetainedSmallField.cube0 S m k) := h0
  refine (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hm hcube).trans ?_
  have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k)) ⊆
      centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hsub hc, hxc⟩
  exact hmono.trans (centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀)

end RetainedUnit
end CoreLean
