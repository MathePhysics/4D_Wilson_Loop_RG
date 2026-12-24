module

public import CoreLean.GD1
public import CoreLean.SBW65

@[expose] public section

/-! # `lem:g-walks`: the block inverse on sources, and `D_κπ = πD_κ`

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971): the products contain the family `𝒞` of
the block inverse of `lem:scalar-block-inverse-walks`, a family of data (`pointDataKind`). The products are formed with
`sourceKind` (`SBW45`), so the terms are followed by the restriction `P_𝐁` to the points of `𝐁`. The block inverse
`blockSiteInverse` takes its values at the points of `𝐁` (it is carried to the sites by `extB`), so `P_𝐁C = C` and the
expansion is unchanged. On functions vanishing off `𝐁` the block norm of sources is that of data (`src_eq_pt`), so the
terms `P_𝐁K_ι` form a family of sources with the same constants. Lastly, the forward difference commutes with `π` at a
configuration in `G^c` (`Dfw_comm_pi`).
* `blockSiteInverse_off`, `PB_comp_Cinv`, `famC_src`, `expC_src`, `DdL_pi_comm`, `DdL_eq_diffSel`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks SequenceOperators
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- **The block inverse vanishes off `𝐁`.** -/
lemma blockSiteInverse_off [NeZero N] (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine}
    (hx : x ∉ detB S.toDomSeq) : blockSiteInverse hG S DD U f x = 0 := by
  show extB S _ x = 0
  simp only [extB, dif_neg hx]

/-- **`P_𝐁C = C`.** -/
lemma PB_comp_Cinv (U : Config N (SequenceAverages.N0 S)) :
    (PB S N).comp (LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD U)) =
      LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD U) := by
  ext f x
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, PB_apply, LinearMap.coe_toContinuousLinearMap']
  by_cases hx : x ∈ detB S.toDomSeq
  · rw [if_pos hx]
  · rw [if_neg hx, blockSiteInverse_off hG U f hx]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}

omit hG in
/-- **A family of data, followed by `P_𝐁`, is a family of sources**, on `𝔔_w(c_w)` for `c_w ≤ c_w'` and at a rate
`δ' ≤ δ`. -/
theorem famC_src {K : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {cw cw' δ' : ℝ}
    (h : IsWalkFamily G (pointDataKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw')
      B p δ ω b K) (hcw : cw ≤ cw') (hδ : δ' ≤ δ) :
    IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) B p δ' ω b
      (fun ι Φ => (PB S N).comp (K ι Φ)) := by
  have hPv : ∀ g : Fine → Mat, ∀ x, x ∉ detB S.toDomSeq → PB S N g x = 0 := fun g x hx => by
    simp [PB_apply, hx]
  have h1 := h.comp_left (κ₃ := sourceKind (N := N) (S := S)) (PB S N) (c := 1) zero_le_one
    (fun U g y => by
      refine le_of_eq ?_
      rw [one_mul, src_eq_pt U (hPv g) y]
      simp [pointDataKind, PB_apply, y.2])
    sourceKind_nonneg
    (fun u _ g => by
      funext x
      simp only [PB_apply, pointDataKind, sourceKind]
      by_cases h1 : x ∈ detB S.toDomSeq
      · simp [h1]
      · simp [h1, Ad])
  simp only [one_mul] at h1
  exact (h1.src_in.mono (Qw_mono G hcw)).mono_rate sourceKind_nonneg hδ

/-- **The expansion of the block inverse, followed by `P_𝐁`.** -/
lemma expC_src {K : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {Φ : Quad S N}
    (h : IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD Φ.U))) :
    IsWalkExpansion (fun ι Φ => (PB S N).comp (K ι Φ)) Φ
      (LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD Φ.U)) := by
  have := h.comp_left (PB S N)
  rwa [PB_comp_Cinv] at this

omit [NeZero N] in
/-- **`D_κπ = πD_κ`** at a configuration in `G^c`. -/
lemma DdL_pi_comm [NeZero N] (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (κ : Fin 4) :
    DdL true U κ * (piF0 hG Set.univ : Module.End ℂ (Fine → Mat)) =
      (piF0 hG Set.univ : Module.End ℂ (Fine → Mat)) * DdL true U κ := by
  refine LinearMap.ext fun g => funext fun x => ?_
  show Dd true U κ (piF0 hG Set.univ g) x = piF0 hG Set.univ (Dd true U κ g) x
  simp only [Dd, if_true]
  rw [Dfw_comm_pi S hG U hU κ g x]
  simp [piF0]

omit [NeZero N] in
/-- **`D_κ` is the selector `some (false, κ)` of `lem:sup-walks`.** -/
lemma DdL_eq_diffSel (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) :
    DdL true U κ = diffSel U (some (false, κ)) := by
  refine LinearMap.ext fun g => funext fun x => ?_
  rfl

end WalkFamilies
end CoreLean

end
