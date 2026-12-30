module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterData

/-!
# The common sequence of the second and the third configuration

Core, `lem:third-sequence`: the refinement of the sequence of the label on `Y₁ ∖ 𝒲₂` has its domains in those of the sequence of the label localised to `Y₁`, and in those of the outer part of the cut sequence localised to a domain `Y₂ ⊇ Y₁`.  These are
the sequences of the third and of the second configuration of the chain.  On its support `Y₁ ∩ (𝒴 ∩ W⁺)`, which lies in the supports of both, the two configurations are therefore minimisers of one sequence.

* `Label.AreSmallOld.commonSeqOn`: the refinement as a sequence;
* `Label.AreSmallOld.commonSeqOn_Ω_subset_labelSeqOn`, `Label.AreSmallOld.commonSeqOn_Ω_subset_outerSeqOn`: the two inclusions;
* `BoundaryParams.IsOfMinimiser.exists_support_commonSeqOn`: the support.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {Y Y' : Finset (Site C.size)}

/-- **The refinement of the sequence of the label on `Y ∖ 𝒲₂`** (Core, `eq:third-sequence`), the sequence of `thirdSetting`. -/
def commonSeqOn (Y : Finset (Site C.size)) : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  (h𝒳.thirdSetting 𝔟 hL Y).D'

/-- The domains of the refinement lie in those of the sequence of the label localised to `Y`. -/
theorem commonSeqOn_Ω_subset_labelSeqOn (i : ℕ) : (h𝒳.commonSeqOn 𝔟 hL Y).Ω i ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω i :=
  DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun j ↦ cutΩ_subset j) subset_rfl i

/-- The domains of the refinement lie in those of the outer part of the cut sequence localised to a larger domain. -/
theorem commonSeqOn_Ω_subset_outerSeqOn (hY : Y ⊆ Y') (i : ℕ) : (h𝒳.commonSeqOn 𝔟 hL Y).Ω i ⊆ (h𝒳.outerSeqOn 𝔟 hL Y').Ω i := by
  refine DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun j ↦ ?_) hY i
  change cutΩ _ _ _ _ _ _ _ j ⊆ cutΩ _ _ _ _ _ _ _ j
  unfold cutΩ
  split_ifs
  · exact inter_subset_inter_right (h𝒳.Ω_subset_chainOldΩ j)
  · exact h𝒳.Ω_subset_chainOldΩ j

end Label.AreSmallOld

/-- **The support of the refinement** (Core, `lem:third-sequence`, `def:support`): the part of `Y` in `𝒴 ∩ W⁺`, that is `(Y ∩ W⁺) ∖ 𝒲₂`. -/
theorem BoundaryParams.IsOfMinimiser.exists_support_commonSeqOn [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    ∃ W : (h𝒳.commonSeqOn 𝔟 hL Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := by
  obtain ⟨W, hW⟩ := h.exists_support_outerSeqOn h𝒳 hL hY
  exact ⟨W.ofΩOneSubset (h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔟 hL subset_rfl 1), hW⟩

end CoreLean.WilsonLoop

end
