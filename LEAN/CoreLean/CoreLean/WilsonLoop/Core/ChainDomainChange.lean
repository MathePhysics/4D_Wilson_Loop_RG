module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.ChainOnDomains
public import CoreLean.WilsonLoop.Core.CubeFieldComponents

/-!
# The chain on two domains

The pieces of a term are formed with a chain whose domains `Y₂` and `Y₃` depend on the sets of the
parameters (Core `def:term-pieces`).  The sum of the pieces is the value of the term at the
background, because each expansion begins with the function at which the one before it ends (Core
`lem:term-pieces`(i)).  There a domain is exchanged for a larger one: the domain `Y₃`, if the first
configurations agree on the smaller one, and then the domain `Y₂`, if the second configurations do.
This file proves that neither exchange changes the third configuration.

## Main statements

* `Label.AreSmallOld.secondConfig_congr_domain`, `.thirdConfig_congr_domain`: the configurations `c₂`
  and `c₁` read the configuration before them on their own domain.
* `Label.AreSmallOld.secondField_apply_eq_on_subdomain`, `.thirdField_apply_eq_on_subdomain`: the
  fields `𝐇₂` and `𝐇₁` on two domains.

## References

* Core `def:chain-pair`, `def:chain-fields`, `def:term-pieces`, `lem:term-pieces`(i), (ii),
  `prop:parameter-field`(iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open scoped Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The data of the label -/

/-- **The data of the label in a component of `𝒳` are the same for two domains** `Y ⊆ Y'` with
`X ⊆ Y` (Core `def:chain-pair`(i)). -/
theorem AreSmallOld.gluedLabelData_eq_of_subset {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {α : Type*}
    {F A : ∀ i, Fin 4 → Site (C.cellNum i) → α}
    {VX : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 → Site (C.cellNum i) → α}
    {Y Y' : Finset (Site C.size)} (hYY' : Y ⊆ Y') {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.componentsIn 𝒳 Y) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    ℓ.gluedLabelData P 𝒳 Y F VX A i b.1 b.2 = ℓ.gluedLabelData P 𝒳 Y' F VX A i b.1 b.2 := by
  have hX' : X ∈ ℓ.componentsIn 𝒳 Y' :=
    mem_componentsIn.2 ⟨(mem_componentsIn.1 hX).1, (mem_componentsIn.1 hX).2.trans hYY'⟩
  have hold (Z : Finset (Site C.size)) : ℓ.AreSmallOld P (ℓ.componentsIn 𝒳 Z) :=
    fun X hX ↦ h𝒳 X (mem_componentsIn.1 hX).1
  have hiff {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) :
      x ∈ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1 ↔ x ∈ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y') 1 :=
    ((hold Y).mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num)
      (componentInterior_subset X hx)).trans
      ((hold Y').mem_chainNbhd_iff_of_mem_unionSites hX' (by norm_num)
        (componentInterior_subset X hx)).symm
  have hb' := Scales.mem_bondsWithin.1 hb
  have hmeet : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1) ↔
      b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y') 1) := by
    rw [Scales.mem_bondsMeeting, Scales.mem_bondsMeeting, hiff hb'.1, hiff hb'.2]
  by_cases h : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1)
  · rw [gluedLabelData_of_mem_chainNbhd h, gluedLabelData_of_mem_chainNbhd (hmeet.1 h)]
  · rw [h𝒳.gluedLabelData_of_mem_componentInterior hX h hb,
      h𝒳.gluedLabelData_of_mem_componentInterior hX' (fun h' ↦ h (hmeet.2 h')) hb]

/-! ### The configurations -/

namespace AreSmallOld

section Configurations

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {G : GaugeGroup N} [CompactSpace G.carrier]
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Wp Y₁ Y₂ Y₂' Y₃ Y₃' : Finset (Site C.size)}
  {Z : ℓ.ChainCentre G} {A A' : ℓ.ChainArguments N} [NeZero N]

/-- **The second configuration for two domains `Y₃`** (Core `def:chain-pair`(iv)): it is the same, if
the first configurations agree on `Y₂` and the forms `𝐇₂` agree there. -/
theorem secondConfig_congr_domain (hY : (C.cells n ℓ.ord_le).IsUnion Y₂)
    (hc : EqOnBondsIn Y₂ (h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A) (h𝒳.firstConfig 𝔟 hL Wp Y₃' Z A'))
    (hU : A.config = A'.config) (hW : A.cutReference = A'.cutReference)
    (hH : ∀ b ∈ bondsIn Y₂, A.form₂ b.1 b.2 = A'.form₂ b.1 b.2) :
    h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A = h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃' Z A' := by
  rw [secondConfig, secondConfig, hU, hW]
  exact DomainSeq.linkMinimiser_congr ℓ.ord_le (h𝒳.chainOuterSeq_Ω_succ _ _)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun _ _ _ _ _ _ ↦ rfl) hH hc

/-- **The third configuration for two domains `Y₂` and `Y₃`** (Core `def:chain-pair`(v)): it is the
same, if the second configurations agree on `Y₁` and the forms `𝐇₁` agree there. -/
theorem thirdConfig_congr_domain (hY : (C.cells n ℓ.ord_le).IsUnion Y₁)
    (hc : EqOnBondsIn Y₁ (h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A)
      (h𝒳.secondConfig 𝔟 hL Wp Y₂' Y₃' Z A'))
    (hU : A.config = A'.config) (hV : A.labelData = A'.labelData)
    (hH : ∀ b ∈ bondsIn Y₁, A.form₁ b.1 b.2 = A'.form₁ b.1 b.2) :
    h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A = h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂' Y₃' Z A' := by
  rw [thirdConfig, thirdConfig, ChainCentre.pairLabelData, ChainCentre.pairLabelData, hU, hV]
  exact DomainSeq.linkMinimiser_congr ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun _ _ _ _ _ _ ↦ rfl) hH hc

end Configurations

/-! ### The fields -/

section Fields

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} [NeZero N] {G : GaugeGroup N}
  [CompactSpace G.carrier] [ConnectedSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {hG : G.LieInput} {κ : ℝ} {Y Y' : Finset (C.pi n ℓ.ord_le).Idx}
  {t t' : (C.pi n ℓ.ord_le).Idx → ℂ} {F F' : PairFrame N C.size}

/-- **The field `𝐇₂` on two domains `Y₃`** (Core `lem:term-pieces`(i), (ii)), here `Y ⊆ Y'`: the two
fields agree on `Y`, if there the parameters agree off the centre and the frames have one pair. -/
theorem secondField_apply_eq_on_subdomain {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hκ : 0 < κ) (hE : E.IsPairFunction) (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hYY' : Y ⊆ Y')
    {W₀ : ComplexData N C.toScales} {U : Config N C.size}
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y') t' F' (Cubes.shrink 1 Y'))
    (ht : ∀ i ∈ Y, i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y → t i = t' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hFG : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y') t' F' 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F'.pairConfig))
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (μ : Fin 4) :
    h𝒳.secondField hL 𝔟 Y t E W₀ U F μ x = h𝒳.secondField hL 𝔟 Y' t' E W₀ U F' μ x :=
  DomainSeq.paramCubeField_apply_eq_on_subdomain hκ hE hYY' h h'
    (h𝒳.fieldCubes_subset_shrink hY h.parameters)
    (fun i hi hM ↦ ht i hi fun hc ↦ hM (mem_inter.1 hc).2) hF hFG
    (fun _ hc ↦ secondFieldRows_congr hY (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hF.config hc)
    h𝔟 h𝔟' hx μ

/-- **The field `𝐇₁` on two domains `Y₂`** (Core `lem:term-pieces`(i), (ii)), here `Y ⊆ Y'`: the two
fields agree on `Y`, if there the parameters agree off the centre, the frames have one pair, and the
data of the label agree in the components. -/
theorem thirdField_apply_eq_on_subdomain {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}
    (hκ : 0 < κ) (hE : E.IsPairFunction) (he : 1 ≤ 𝔟.eMc) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hYY' : Y ⊆ Y') {V₀ V₀' : ComplexData N C.toScales}
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y') t' F' (Cubes.shrink 1 Y'))
    (ht : ∀ i ∈ Y, i ∉ ℓ.labelFieldCentre 𝒳 Y → t i = t' i)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hFG : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 16
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔟' : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y') t' F' 1
      (h𝒳.smoothPairSource 𝔟 hL F'.pairConfig (F'.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀' F'.pairConfig))
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (μ : Fin 4) :
    h𝒳.thirdField hL 𝔟 Y t E V₀ F μ x = h𝒳.thirdField hL 𝔟 Y' t' E V₀' F' μ x :=
  DomainSeq.paramCubeSourceField_apply_eq_on_subdomain hκ hE hYY' h h'
    (h.parameters.fieldCubes_subset.trans
      (union_subset (labelFieldCentre_subset_shrink hY) Subset.rfl))
    (fun i hi hM ↦ ht i hi fun hc ↦ hM (mem_inter.1 hc).2) hF hFG
    (fun μ _ hx ↦ pairSource_congr isChainCut_chainCutoff he hY hF.config hF.entry hx μ)
    (fun _ hc ↦ thirdFieldRows_congr hY hV hF.config hc) h𝔟 h𝔟' hx μ

end Fields

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
