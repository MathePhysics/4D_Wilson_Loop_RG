module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.PlainChainFar

/-!
# The centre of the plain chain

Core, `def:plain-chain`: the regular data of the plain chain are those of its own configurations at the pair of the base, formed without the data of the components. Each of its three configurations at the centre is the minimal configuration, in the axial gauge, of the data of its link, and the data of a link read the configuration of the link before it.

* `Label.AreSmallOld.plainChainCentre`: the centre of the plain chain over the base of a given centre.
* `Label.AreSmallOld.isCentreAt_plainFirst`, `isCentreAt_plainSecond`, `isCentreAt_plainThird`: it is the centre of each of the three links.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) (Kd : BackgroundFieldNumbers) (ε : ℝ) (Y : ℓ.ChainDomains) (Z : ℓ.ChainCentre G)

/-- The first configuration of the plain chain at its centre: the minimal configuration of the averages of the base. -/
def plainField₃ : GField G C.size :=
  (axialMinimiser 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)) ((C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
    ((h𝒳.chainNewSeq hL).realLinkData 𝔟.hr (Data.averages 𝔟.hr Z.base) Z.base)).extend 1

/-- The second configuration of the plain chain at its centre: the outer averages are those of the first. -/
def plainField₂ : GField G C.size :=
  (axialMinimiser 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)) ((C.pi n ℓ.ord_le).unionSites Y.Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
    (outerSeq[h𝒳, hL, 𝔟].realLinkData 𝔟.hr (Data.averages 𝔟.hr Z.base) (h𝒳.plainField₃ hL 𝔟 Y Z))).extend 1

/-- The third configuration of the plain chain at its centre: the outer averages are those of the second. -/
def plainField₁ : GField G C.size :=
  (axialMinimiser 𝔟.hr (ℓ.labelSeqOn 𝔟 Y.Y₁) (Y.Y₁ ∩ ℓ.linkSupport) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
    (ℓ.toDomainSeq.realLinkData 𝔟.hr (Data.averages 𝔟.hr Z.base) (h𝒳.plainField₂ hL 𝔟 Y Z))).extend 1

/-- **The centre of the plain chain** (Core, `def:plain-chain`) over the base of `Z`, with the radius `C_dε` and the bound `B₆`. Nothing of the components enters. -/
def plainChainCentre : ℓ.ChainCentre G :=
  { Z with
    field₃ := h𝒳.plainField₃ hL 𝔟 Y Z
    field₂ := h𝒳.plainField₂ hL 𝔟 Y Z
    field₁ := h𝒳.plainField₁ hL 𝔟 Y Z
    radius := Kd.Cd * ε
    bound := Kd.B₆ }

/-- The centre of the first link of the plain chain. -/
theorem isCentreAt_plainFirst :
    letI Zp := h𝒳.plainChainCentre hL 𝔟 Kd ε Y Z
    letI Z₃ := (h𝒳.chainNewSeq hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound
    (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.a₀v 𝔟.a₁v Kd ε Z₃.data Z₃ :=
  ⟨rfl, restrict_extend _ _, rfl, rfl⟩

/-- The centre of the second link of the plain chain. -/
theorem isCentreAt_plainSecond :
    letI Zp := h𝒳.plainChainCentre hL 𝔟 Kd ε Y Z
    letI Z₂ := outerSeq[h𝒳, hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound
    (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites Y.Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔟.a₀v 𝔟.a₁v Kd ε Z₂.data Z₂ :=
  ⟨rfl, restrict_extend _ _, rfl, rfl⟩

/-- The centre of the third link of the plain chain. -/
theorem isCentreAt_plainThird :
    letI Zp := h𝒳.plainChainCentre hL 𝔟 Kd ε Y Z
    letI Z₁ := ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound
    (ℓ.labelSeqOn 𝔟 Y.Y₁).IsCentreAt 𝔟.hr 𝔟.hG (Y.Y₁ ∩ ℓ.linkSupport) 𝔟.a₀v 𝔟.a₁v Kd ε Z₁.data Z₁ :=
  ⟨rfl, restrict_extend _ _, rfl, rfl⟩

end CoreLean.WilsonLoop.Label.AreSmallOld

end
