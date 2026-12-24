module

public import CoreLean.LAField
public import CoreLean.DetSetup

@[expose] public section

/-! # The centres of the constituents

`def:constituents`: "for a union `S` of cubes of `π^1_0` let `Ŝ` be the union of the cubes of `π_n` whose interiors meet
`S`". The sites of `T^{(0)}` do not lie on the boundaries of the cubes of `π_n` (`L` odd), and the interior of a cube of
`π_n` meets a union of cubes of `π^1_0` exactly when it contains a site of it; so the centre is formed from the cubes of
`π_n` which contain the image of a site in `S` (`hatCells`). Every such image lies in the centre (`ef_mem_centreYc_hat`,
`cells_cover`), which is what the locality of the constituents uses.
* `hatCells`, `hatCells_sub`, `ef_mem_centreYc_hat`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

section Centres

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The cells of the centre `Ŝ`**: the cubes of `π_n` which contain the image of a site in `Xs`. -/
def hatCells (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Xs : Set (Tor (ellT (TT).L (TT).mT))) :
    Finset (Tor (ellT (TT).L (TT).mT)) :=
  (lat_piSide_finite (S := TT) hmn).toFinset.filter
    (fun c => ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs ∧ (TT).ef x ∈ cell (piSide (S := TT) S.mM n) c)

open Classical in
theorem hatCells_sub (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Xs : Set (Tor (ellT (TT).L (TT).mT))) :
    hatCells S n mw hmw' hC hmn Xs ⊆ (lat_piSide_finite (S := TT) hmn).toFinset :=
  Finset.filter_subset _ _

/-- **The images of the sites of `Xs` lie in the centre `X̂`.** -/
theorem ef_mem_centreYc_hat (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Xs : Set (Tor (ellT (TT).L (TT).mT)))
    (x : Site (SequenceAverages.N0 (TT))) (hx : (TT).ef x ∈ Xs) :
    (TT).ef x ∈ centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn Xs) := by
  classical
  obtain ⟨y, hy, hxy⟩ := cells_cover (piSide_pos (S := TT) S.mM n) ((TT).ef x)
  refine Set.mem_iUnion₂.2 ⟨y, ?_, hxy⟩
  exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hy, x, hx, hxy⟩

end Centres

end RetainedUnit
end CoreLean
