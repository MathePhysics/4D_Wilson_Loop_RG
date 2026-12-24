/-
The scale of the sites of the box of a positive bond of a layer (BALABAN_CORE.tex, `lem:layer-bonds`: the box of a bond
of `Γ_j` lies in `Ω_{j-1}`), on the fine model: a site `x` of `X_c = Δ^j(y) ∪ Δ^j(y + a_je_μ)` for `c = (j, y, μ) ∈ QB`
has `j ≤ j(x) + 1` (`box_scale_low`, for the second block through the translation `mem_Blk_add`).

* `Xc_scale`.
-/
module

public import CoreLean.WalkConstrLocal
public import CoreLean.SFIMSBounds
public import CoreLean.SFTwoLayersFine

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks

variable (S : SeqDom) {N : ℕ}

local notation "NF" => SequenceAverages.N0 S

/-- **The sites of the box of a bond of `Γ_j` have the scale at least `j - 1`.** -/
theorem Xc_scale (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {j : ℕ} {y : Site NF} {μ : Fin 4}
    (hq : (j, y, μ) ∈ QB S) {x : Site NF} (hx : x ∈ Xc S j y μ) : j ≤ (S.toDomSeq).sc x + 1 := by
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  rcases Finset.mem_union.1 hx with h | h
  · have := PartitionUnity.box_scale_low S hRM hq h (t := 0) (Nat.zero_le _)
    simpa using this
  · set v : Site NF := ((S.L ^ j : ℕ) : ZMod NF) • CoreLean.unit NF μ with hv
    have hlv : InLat S.L j (-v) := fun ν => by
      obtain ⟨r, hr⟩ := inLat_unit S j μ ν
      refine ⟨-r, ?_⟩
      rw [Pi.neg_apply, show v ν = _ from hr]
      push_cast; ring
    have h' := mem_Blk_add S hjk (inLat_ynext S hlat μ) hlv h
    have hyn : ynext S j y μ + -v = y := by simp [ynext, hv]
    rw [hyn] at h'
    have := PartitionUnity.box_scale_low S hRM hq h' (t := S.L ^ j) le_rfl
    rwa [show x + -v + ((S.L ^ j : ℕ) : ZMod NF) • CoreLean.unit NF μ = x by rw [hv]; abel] at this

end SFBounds
end CoreLean

end
