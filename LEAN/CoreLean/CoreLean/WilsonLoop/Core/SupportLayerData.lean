module

public import CoreLean.BlockFormDirichletTest
public import CoreLean.RetainedNestedDirichlet
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportedFibreBridge

/-!
# The configuration and the averages of a gauge field on a support of upstream

A support `W` of a sequence of domains (`def:support` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is, for upstream's sequence `D.toSeqDom`, the Dirichlet
domain `S.toTorus W`.  This file translates the hypotheses of upstream's theorems on a support: two
fields which agree off the bonds of `W`, and the data `layerData` of the averages of a field with
small plaquettes on `W`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toConfig_cast_eq_of_not_bondOf`: fields which agree off the bonds
  of `W` agree, as configurations of upstream, off the bonds of the support.
* `CoreLean.WilsonLoop.DomainSeq.layerData_eq_toLayer_averages_of_mem_regularFields`: the averages
  of a regular field are upstream's data of the layers.

## References

* Core, `def:support`, `thm:support`, `def:average`, `prop:regular-averages`(ii).
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds SequenceOperators

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

namespace DomainSeq

variable [NeZero R]

/-- Gauge fields which agree off the bonds of `W` agree, as configurations of upstream, off the
bonds of the support. -/
theorem toConfig_cast_eq_of_not_bondOf (D : DomainSeq S e he R) {W : Finset (Site S.size)}
    {U U₀ : GField G S.size} (hoff : ∀ b, b ∉ bondsIn W → U b.1 b.2 = U₀ b.1 b.2) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 D.toSeqDom))
    (h : ¬SupportCont.BondOf (D.toSeqDom.ef ⁻¹' S.toTorus W) μ x) :
    U.toConfig.cast D.size_eq_N0 μ x = U₀.toConfig.cast D.size_eq_N0 μ x := by
  rw [D.ef_preimage_toTorus] at h
  rw [← GField.toConfig_cast, ← GField.toConfig_cast]
  refine congrArg Subtype.val ?_
  rw [GField.cast_apply_eq, GField.cast_apply_eq]
  refine hoff (μ, x.cast D.size_eq_N0.symm) fun hb ↦ h ?_
  rw [mem_bondsIn, ← Finset.mem_coe, ← Finset.mem_coe] at hb
  refine ⟨Site.mem_image_cast.2 hb.1, Site.mem_image_cast.2 ?_⟩
  rw [Site.cast_add, Site.cast_unit]
  exact hb.2

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a regular field are upstream's data of the layers** (Core, `def:average`,
`prop:regular-averages`(ii)), at every bond of the layers: at the bonds with both ends in the
support `W` the field lies in the domain of the averages (`DomainSeq.layerData_toLBond`), and the
other ones have the scale `0`, where the average is the field.  On the torus this is
`DomainSeq.layerData_eq_toLayer_averages`, for a field in the domain of the averages. -/
theorem layerData_eq_toLayer_averages_of_mem_regularFields (hr : G.IsLogRadius r)
    (hG : G.LieInput) {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hΩ : D.toSeqDom.IsWide (S.toTorus W)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) {α : ℝ}
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {U : GField G S.size}
    (hU : SupportField.restrict W U ∈ regularFields D W hG α) :
    layerData D.toSeqDom (U.toConfig.cast D.size_eq_N0) = (Data.averages hr U).toLayer D := by
  funext c
  by_cases h : c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W)
  · have hB := containsLayerBlocks_of_supportCollar hRM hW
    have hdom : U ∈ layerAvgDomain hr D W := by
      simpa only [SupportField.extend_restrict] using
        hB.extend_mem_layerAvgDomain hr hRM hG hα hc hU U
    replace h := (mem_retainedLayerBonds_ef_image_preimage_iff (S := D.toSeqDom)).2 h
    rw [D.ef_preimage_toTorus] at h
    obtain ⟨⟨j, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
    rw [DomainSeq.layerBondEquiv_apply] at h ⊢
    obtain ⟨hb₁, hb₂⟩ := (DomainSeq.toLBond_mem_retainedLayerBonds_iff _ b hb).1 h
    rw [← GField.toConfig_cast, DomainSeq.layerData_toLBond hr hdom _ hb hb₁ hb₂,
      Data.toLayer_toLBond, Data.averages_apply_of_le hr _ (Fin.is_le j)]
  · have h0 : c.scale = 0 := by
      by_contra h0
      exact h (retained_of_scale_pos _ _ hRM (retained_nested_wide_margin _ hΩ) c
        (Nat.pos_of_ne_zero h0))
    rw [support_layerData_zero _ _ c h0]
    obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
    rw [DomainSeq.layerBondEquiv_apply] at h0 ⊢
    obtain rfl : j = 0 := h0
    rw [Data.toLayer_toLBond, Data.averages_apply_of_le hr _ (Nat.zero_le _),
      S.fieldAverage_zero_apply hr (Nat.zero_le _) S.cellNum_zero]
    have h2 : BlockFormDirichlet.LayerBump.initialFine D.toSeqDom (D.toLBond (Nat.zero_le _) b hb) =
        (b.2.cast S.cellNum_zero).cast D.size_eq_N0 := by
      rw [Site.cast_cast]
      exact D.crd_emb_centre (Nat.zero_le _) b.2
    rw [h2]
    exact Config.cast_apply_cast _ _ _ _

end DomainSeq

end CoreLean.WilsonLoop
