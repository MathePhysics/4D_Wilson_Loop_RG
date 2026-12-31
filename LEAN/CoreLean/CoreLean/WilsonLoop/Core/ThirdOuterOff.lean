module

public import CoreLean.WilsonLoop.Core.ThirdConfigDomains
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains

/-!
# The data of the second and the third link off the treated components

Core, the proof of `prop:third-configuration`, "Bonds of the same layer of the sequence of the label", case (1): on a bond of a layer of the common sequence which is a bond of the same layer of the label, and which has an end off `X^{∼-1}` for every
treated component `X`, the data of the second and of the third link are the average of the argument `𝐔`.  So the second and the third configuration have the same average there.

* `Label.AreSmallOld.mem_layerBonds_of_mem_commonSeqOn`: such a bond is a bond of the layers of both links;
* `Label.AreSmallOld.linkData_eq_complexAverages`: **the data of both links**.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y₁ Y₂ : Finset (Site C.size)} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **A bond of the common sequence and of the label off the components is a bond of the layers of both links** (Core, the proof of `prop:third-configuration`): it is a bond of the layer `i` of the sequence of the label localised to `Y₁`, of the outer
part of the cut sequence, and of the latter localised to `Y₂ ⊇ Y₁`, and it has no end in `Λ_𝒳`. -/
theorem mem_layerBonds_of_mem_commonSeqOn (hY : Y₁ ⊆ Y₂) (hYX : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (hb : b ∈ (h𝒳.commonSeqOn 𝔟 hL Y₁).layerBonds i hi)
    (hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (hbX : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) :
    b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi ∧ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi ∧ b ∈ (h𝒳.outerSeqOn 𝔟 hL Y₂).layerBonds i hi ∧ b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := by
  obtain ⟨hold, -, hbox, -⟩ := h𝒳.mem_layerBonds_of_notMem_componentInterior hL hYX hbℓ (Scales.bondsWithin_mono (fun x hx ↦ mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union_left _ (ℓ.linkSupport_subset_supportPlus (mem_inter.1 (mem_inter.1 hx).2).2)⟩) hbW) hbX
  obtain ⟨h₀, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hbℓ
  obtain ⟨-, h₃, h₄⟩ := (DomainSeq.mem_layerBonds _).1 hold
  have hout (j) : outerSeq[h𝒳, hL, 𝔟].Ω j ⊆ (h𝒳.chainOldSeq hL).Ω j := cutΩ_subset j
  have hloc (Y) (j) : (h𝒳.outerSeqOn 𝔟 hL Y).Ω j ⊆ outerSeq[h𝒳, hL, 𝔟].Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hlab (j) : (ℓ.labelSeqOn 𝔟 Y₁).Ω j ⊆ ℓ.toDomainSeq.Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hcom := h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔟 hL hY i
  have hcom' := h𝒳.commonSeqOn_Ω_subset_labelSeqOn 𝔟 hL (Y := Y₁) i
  exact ⟨(DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (hcom' ·) (hcom' ·), fun h ↦ h₁ (hlab _ h), fun h ↦ h₂ (hlab _ h)⟩,
    (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (fun h ↦ hloc _ _ (hcom h)) (fun h ↦ hloc _ _ (hcom h)), fun h ↦ h₃ (hout _ h), fun h ↦ h₄ (hout _ h)⟩,
    (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (hcom ·) (hcom ·), fun h ↦ h₃ (hout _ (hloc _ _ h)), fun h ↦ h₄ (hout _ (hloc _ _ h))⟩, hbox⟩

/-- **The data of both links off the components** (Core, the proof of `prop:third-configuration`, case (1)): on a bond as in `mem_layerBonds_of_mem_commonSeqOn` the data of the second link and of the third link are the average of the argument. -/
theorem linkData_eq_complexAverages (hY : Y₁ ⊆ Y₂) (hYX : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (hb : b ∈ (h𝒳.commonSeqOn 𝔟 hL Y₁).layerBonds i hi)
    (hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (hbX : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) {Z : ℓ.ChainCentre G}
    {A : ℓ.ChainArguments N} {H₁ H₂ : Form1 N C.size} {U₁ U₂ : Config N C.size} :
    outerSeq[h𝒳, hL, 𝔟].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) H₂ U₂ i b.1 b.2 = C.complexAverages A.config i b.1 b.2 ∧
      ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H₁ U₁ i b.1 b.2 = C.complexAverages A.config i b.1 b.2 := by
  obtain ⟨-, hout, -, hbox⟩ := mem_layerBonds_of_mem_commonSeqOn hY hYX hb hbℓ hbW hbX
  refine ⟨?_, ?_⟩
  · rw [DomainSeq.linkData_of_mem hi hout, pairCutData, ComplexData.piecewise_apply_of_notMem hi, ComplexData.piecewise_apply_of_notMem hi]
    · exact fun h ↦ hbox (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion (mem_chainCutTrivialBonds.1 h).2.1)
    · exact fun h ↦ hbox (mem_chainBoxBonds.1 h).2
  · rw [DomainSeq.linkData_of_mem hi hbℓ]
    refine gluedLabelData_of_notMem (fun h ↦ ?_) hbX
    have hend {x : Site C.size} (hx : x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (hx' : x ∈ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) : False := by
      obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx'
      exact mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1 (mem_chainNbhd.2 ⟨X, (mem_componentsIn.1 hX).1, oldNbhd_mono (by norm_num) hxX⟩)
    exact (Scales.mem_bondsMeeting.1 h).elim (hend (Scales.mem_bondsWithin.1 hbW).1) (hend (Scales.mem_bondsWithin.1 hbW).2)

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
