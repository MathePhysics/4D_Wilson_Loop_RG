module

public import CoreLean.WilsonLoop.Core.ChainDomainChange
public import CoreLean.WilsonLoop.Core.WilsonPartLocality

/-!
# The chain on two systems of domains

Core (`BALABAN_CORE.tex`), `lem:term-pieces`(i).  A term of the label is expanded three times, first in
the parameters of `𝐇₁`, then in those of `𝐇₂`, and last in those of `𝐇₃`.  Each expansion restricts a
configuration of the chain to a smaller domain: the second one forms `c₂` on `Y₂(σ₁)`, and the third one
`c₃` on `Y₃(σ₁, σ₂)`.  When the parameters of the last expansion are one, the configuration on the small
domain is the restriction of the member of the chain (`prop:chain-real`).  The two theorems of this file
say that then the configurations which are formed later are the same for the two systems of domains:

* `AreSmallOld.domainSecondConfig_eq`: if the configurations `c₃` agree on `Y₃`, the configurations `c₂`
  for the domains `Y₃ ⊆ Y₃'` are equal;
* `AreSmallOld.domainThirdConfig_eq`: if the configurations `c₂` agree on `Y₂`, the configurations `c₁`
  for the domains `Y₂ ⊆ Y₂'` are equal.

## Main definitions

* `AreSmallOld.IsDomainDefined`: the fields of a chain on given domains are defined, with small data, the
  condition `IsBodyDefined` of the body for any domains.

## References

* Core `def:chain-pair`, `def:chain-fields`, `def:term-pieces`, `lem:term-pieces`, `prop:chain-real`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} [CompactSpace G.carrier] [NeZero N]

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (D : ℓ.ChainDomains)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The fields of the chain on given domains are defined, with small data** (Core
`prop:parameter-field`(iii), (vii), at the three pairs): the conditions of `IsBodyDefined` with the
domains `D` in the place of those of a body. -/
structure IsDomainDefined (a : ℝ) : Prop where
  /-- The parameters and the frame of `𝐇₃`. -/
  first : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 D.Y) t.s₃ F (Cubes.shrink 1 D.Y)
  /-- The constraint field of `𝐇₃` is small. -/
  first_small : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 D.Y) t.s₃ F a
      (h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box E.eW_le_eM F.pairConfig)
  /-- The parameters and the frame of `𝐇₂`. -/
  second : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 D.Y₃) t.s₂ 𝔣.first (Cubes.shrink 1 D.Y₃)
  /-- The constraint field of `𝐇₂` is small. -/
  second_small : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 D.Y₃) t.s₂ 𝔣.first a
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig
          𝔣.first.pairConfig)
  /-- The parameters and the frame of `𝐇₁`. -/
  third : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label
    (ℓ.labelFieldCentre 𝒳 D.Y₂) t.s₁ 𝔣.second (Cubes.shrink 1 D.Y₂)
  /-- The constraint field and the source of `𝐇₁` are small. -/
  third_small : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsSmallCubeSource E.label
    (ℓ.labelFieldCentre 𝒳 D.Y₂) t.s₁ 𝔣.second a
      (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
        (𝔣.second.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows E.eW_le_eM 𝒳 (h𝒳.domainLabelData hL 𝔫 R s D 𝒵 F f) 𝔣.second.pairConfig)

/-- **The first configuration does not read the fields `𝐇₁` and `𝐇₂`** (Core `def:chain-pair`(iii)). -/
theorem firstConfig_pairArguments (Wp Y₃ : Finset (Site C.size)) (Z : ℓ.ChainCentre G)
    (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size) :
    h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp Y₃ Z (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp Y₃ Z (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f 0 0 H₃) :=
  rfl

/-- **The second configuration does not read the field `𝐇₁` and the fields of the label** (Core
`def:chain-pair`(iv)). -/
theorem secondConfig_pairArguments (Wp Y₂ Y₃ : Finset (Site C.size)) (U : Config N C.size)
    (H₁ H₂ H₃ : Form1 N C.size) :
    h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp Y₂ Y₃ (𝒵.chainOf 𝒳 f)
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) =
      h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp Y₂ Y₃ 𝒵.chain
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f 0 H₂ H₃) :=
  rfl

/-- The reference data and the data of the label in the arguments do not depend on the fields. -/
theorem pairArguments_eq_fields (U : Config N C.size) (H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size) :
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).config =
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁' H₂' H₃').config ∧
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).cutReference =
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁' H₂' H₃').cutReference ∧
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData =
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁' H₂' H₃').labelData :=
  ⟨rfl, rfl, rfl⟩

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {D D' : ℓ.ChainDomains}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t t' : ℓ.ChainParameters} {𝔣 𝔣' : ChainFrames N C.size} [ConnectedSpace G.carrier]

/-- **The third expansion at the parameters one** (Core, `lem:term-pieces`(i)): the second configuration
is the same for two domains `Y₃ ⊆ Y₃'`, with one domain `Y₂ ⊆ Y₃`, if the first configurations agree on
`Y₃`, and the parameters of `𝐇₂` agree there off the centre.  The frames of the two pairs `(c₃, 𝕁₃)` are
related by a transformation with values in `G`. -/
theorem domainSecondConfig_eq (hκ : 0 < κ) (hE : E.outer.IsPairFunction)
    (h₂ : D.Y₂ = D'.Y₂) (h₂₃ : D.Y₂ ⊆ D.Y₃) (h₃ : D.Y₃ ⊆ D'.Y₃)
    (hY : Cubes.IsUnionOfComponents 𝒳 D.Y₃)
    (h𝔣 : h𝒳.AreDomainFrames hL 𝔫 R s D 𝒵 E F f t 𝔣)
    (h𝔣' : h𝒳.AreDomainFrames hL 𝔫 R s D' 𝒵 E F f t' 𝔣')
    (hdef : h𝒳.IsDomainDefined hL 𝔫 R s D 𝒵 E F f t 𝔣 16)
    (hdef' : h𝒳.IsDomainDefined hL 𝔫 R s D' 𝒵 E F f t' 𝔣' 1)
    (ht : ∀ i ∈ D.Y₃, i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 D.Y₃ → t.s₂ i = t'.s₂ i)
    (hu : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₃,
      (𝔣'.first.gauge x)⁻¹ * 𝔣.first.gauge x ∈ G.carrier)
    (hG : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃),
      𝔣'.first.config b.1 b.2 ∈ G.complexified)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₃)
      (h𝒳.domainFirstConfig hL 𝔫 R s D 𝒵 E F f t)
      (h𝒳.domainFirstConfig hL 𝔫 R s D' 𝒵 E F f t')) :
    h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣 =
      h𝒳.domainSecondConfig hL 𝔫 R s D' 𝒵 E F f t' 𝔣' := by
  have hs₃ : (C.pi n ℓ.ord_le).unionSites D.Y₃ ⊆ (C.pi n ℓ.ord_le).unionSites D'.Y₃ :=
    CubeGrid.unionSites_mono h₃
  have hs₂ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ :=
    CubeGrid.unionSites_mono h₂₃
  -- the frames of the pair `(c₃, 𝕁₃)` on the small domain
  have hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites D.Y₃)
      𝔣.first 𝔣'.first :=
    { config := (h𝔣.first_config.trans hc).trans (h𝔣'.first_config.mono hs₃).symm
      entry := fun b hb ↦ (h𝔣.first_entry b hb).trans
        ((current_congr_of_eqOnBondsIn _ 𝔫.cubeTest.hG hc hb).trans
          (h𝔣'.first_entry b (innerBondsIn_mono hs₃ hb)).symm)
      transition := hu }
  unfold domainSecondConfig
  rw [← h₂]
  refine secondConfig_congr_domain (ℓ.isUnion_cells_unionSites _) ?_
    (pairArguments_eq_fields ..).1 (pairArguments_eq_fields ..).2.1 fun b hb ↦ ?_
  · rw [firstConfig_pairArguments, firstConfig_pairArguments]
    exact hc.mono hs₂
  exact secondField_apply_eq_on_subdomain hκ hE hY h₃ hdef.second hdef'.second ht hF hG
    hdef.second_small hdef'.second_small (hs₂ (mem_bondsIn.1 hb).1) b.1

/-- **The second expansion at the parameters one** (Core, `lem:term-pieces`(i)): the third configuration
is the same for two systems of domains with `Y₂ ⊆ Y₂'` and one domain `Y₁ ⊆ Y₂`, if the second
configurations agree on `Y₂`, and the parameters of `𝐇₁` agree there off the centre.  The configurations
`U₂` of the two terms agree on the bonds of the components in `Y₂` which meet `𝒲₂`. -/
theorem domainThirdConfig_eq (hκ : 0 < κ) (hE : E.label.IsPairFunction) (he : 1 ≤ 𝔫.cubeTest.eMc)
    (h₁ : D.Y₁ = D'.Y₁) (h₁₂ : D.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₂) (h₂ : D.Y₂ ⊆ D'.Y₂)
    (hY₁ : (C.cells n ℓ.ord_le).IsUnion D.Y₁) (hY : Cubes.IsUnionOfComponents 𝒳 D.Y₂)
    (h𝔣 : h𝒳.AreDomainFrames hL 𝔫 R s D 𝒵 E F f t 𝔣)
    (h𝔣' : h𝒳.AreDomainFrames hL 𝔫 R s D' 𝒵 E F f t' 𝔣')
    (hdef : h𝒳.IsDomainDefined hL 𝔫 R s D 𝒵 E F f t 𝔣 16)
    (hdef' : h𝒳.IsDomainDefined hL 𝔫 R s D' 𝒵 E F f t' 𝔣' 1)
    (ht : ∀ i ∈ D.Y₂, i ∉ ℓ.labelFieldCentre 𝒳 D.Y₂ → t.s₁ i = t'.s₁ i)
    (hu : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂,
      (𝔣'.second.gauge x)⁻¹ * 𝔣.second.gauge x ∈ G.carrier)
    (hG : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂),
      𝔣'.second.config b.1 b.2 ∈ G.complexified)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂) 𝔣.inner 𝔣'.inner)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂)
      (h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣)
      (h𝒳.domainSecondConfig hL 𝔫 R s D' 𝒵 E F f t' 𝔣')) :
    h𝒳.domainThirdConfig hL 𝔫 R s D 𝒵 E F f t 𝔣 =
      h𝒳.domainThirdConfig hL 𝔫 R s D' 𝒵 E F f t' 𝔣' := by
  have hs₂ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites D'.Y₂ :=
    CubeGrid.unionSites_mono h₂
  -- the configurations of the pairs of the third field agree on the small domain
  have hcut : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites D.Y₂)
      (ℓ.cutPairConfig P.toOperationParams 𝒳
        (h𝒳.domainSecondConfig hL 𝔫 R s D 𝒵 E F f t 𝔣) 𝔣.inner)
      (ℓ.cutPairConfig P.toOperationParams 𝒳
        (h𝒳.domainSecondConfig hL 𝔫 R s D' 𝒵 E F f t' 𝔣') 𝔣'.inner) :=
    fun b hb ↦ ite_congr rfl (fun _ ↦ hc b hb) fun _ ↦ hU b hb
  have hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites D.Y₂)
      𝔣.second 𝔣'.second :=
    { config := (h𝔣.second_config.trans hcut).trans (h𝔣'.second_config.mono hs₂).symm
      entry := fun b hb ↦ by
        refine (h𝔣.second_entry b hb).trans
          (Eq.trans ?_ (h𝔣'.second_entry b (innerBondsIn_mono hs₂ hb)).symm)
        rw [cutPairEntry, cutPairEntry,
          current_congr_of_eqOnBondsIn _ 𝔫.cubeTest.hG hcut hb,
          current_congr_of_eqOnBondsIn _ 𝔫.cubeTest.hG hc hb]
      transition := hu }
  unfold domainThirdConfig
  rw [← h₁]
  refine thirdConfig_congr_domain hY₁ ?_ (pairArguments_eq_fields ..).1
    (pairArguments_eq_fields ..).2.2 fun b hb ↦ ?_
  · rw [secondConfig_pairArguments, secondConfig_pairArguments]
    exact hc.mono h₁₂
  refine thirdField_apply_eq_on_subdomain hκ hE he hY h₂ hdef.third hdef'.third ht
    (fun X hX hXY i hi b _ hb ↦ ?_) hF hG hdef.third_small hdef'.third_small
      (h₁₂ (mem_bondsIn.1 hb).1) b.1
  exact h𝒳.gluedLabelData_eq_of_subset hs₂
    (mem_componentsIn.2 ⟨hX, CubeGrid.unionSites_mono hXY⟩) hb

end CoreLean.WilsonLoop.Label.AreSmallOld

end
