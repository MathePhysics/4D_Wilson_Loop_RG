module

public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.ComplexFrameTransition
public import CoreLean.WilsonLoop.Core.ParameterFamiliesShrink

/-!
# The fields of the second and the third link in two frames with a complex transition

The frame of the pair of a link contains the transformation of the link before it.  For two
formations of one complex pair, over two gauge fields, these transformations differ by one with
values in `Gᶜ`.  The fields `𝐇₂` and `𝐇₁` are nevertheless the same: by `ComplexFrameTransition`
it is enough that the transition is bounded by `16`, and that the forms of one of the two frames are
admissible for a sixteenth of the radius `γ` of the families.

## Main definitions

* `PairFrame.SameComplexPairOn`: two frames of one pair on a set of sites, with a transition in `Gᶜ`.
* `DomainSeq.IsTransportable`: the quadruple of a frame is admissible for `γ / 16` on the cubes of a
  field.

## Main statements

* `DomainSeq.IsCubeFieldDefined.isTransportable_of_shrink`: it is so if the frame is admissible for
  the smaller domains of `ParameterFamilies.shrink`.
* `DomainSeq.paramCubeField_eq_of_sameComplexPairOn`,
  `DomainSeq.paramCubeSourceField_eq_of_sameComplexPairOn`: the fields on the cubes of `π_n`.
* `Label.AreSmallOld.secondField_eq_of_sameComplexPairOn`,
  `Label.AreSmallOld.thirdField_eq_of_sameComplexPairOn`: the fields `𝐇₂` and `𝐇₁` of the chain.

## References

* Core, the comparison of two formations after `prop:membership-operation`; `def:chain-entries`(i),
  `def:chain-fields`, `lem:second-entry`(i), `prop:parameter-field`(iv), (vi), (vii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Frames of one pair -/

namespace PairFrame

variable {m : ℕ} [NeZero m] {G : GaugeGroup N} {a : ℂ} {X X' : Finset (Site m)} {F F' : PairFrame N m}

/-- **Two frames of one pair on a set `X` of sites with a complex transition** (Core, the comparison
of two formations after `prop:membership-operation`): the configurations of the pairs agree on the
bonds of `X`, the second entries at the interior bonds of `X`, and the transition of the frames has
values in `Gᶜ`, with `‖Ad‖ ≤ 16`. -/
structure SameComplexPairOn (G : GaugeGroup N) (a : ℂ) (X : Finset (Site m)) (F F' : PairFrame N m) :
    Prop where
  config : EqOnBondsIn X F.pairConfig F'.pairConfig
  entry : ∀ b ∈ innerBondsIn X, F.pairEntry a b.1 b.2 = F'.pairEntry a b.1 b.2
  mem_complexified : ∀ x ∈ X, (F'.gauge x)⁻¹ * F.gauge x ∈ G.complexified
  norm_Ad_le : ∀ x ∈ X, ∀ Z : Mat, ‖Ad ((F'.gauge x)⁻¹ * F.gauge x) Z‖ ≤ 16 * ‖Z‖

/-- Frames of one pair on `X` are frames of one pair on every subset. -/
theorem SameComplexPairOn.mono (h : SameComplexPairOn G a X F F') (hX : X' ⊆ X) :
    SameComplexPairOn G a X' F F' where
  config := h.config.mono hX
  entry b hb := h.entry b (innerBondsIn_mono hX hb)
  mem_complexified x hx := h.mem_complexified x (hX hx)
  norm_Ad_le x hx := h.norm_Ad_le x (hX hx)

end PairFrame

/-! ### The fields on the cubes -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B B' : Finset (C.pi n hn).Idx}
  {s s' : (C.pi n hn).Idx → ℂ} {F F' : PairFrame N C.size}
  {𝔧 𝔧' : Form1 N C.size} {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

variable (D) in
omit [NeZero N] in
/-- Two frames of one pair on a set of sites give two quadruples of one pair on the lattice of the
sequence. -/
theorem _root_.CoreLean.WilsonLoop.PairFrame.SameComplexPairOn.gauge_toQuad {X : Finset (Site C.size)}
    (h : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ) X F F') :
    ParameterFamilies.SamePairOn {x | x.cast D.size_eq_N0.symm ∈ X}
      ((F.toQuad D).gauge (F.toGauge D)) ((F'.toQuad D).gauge (F'.toGauge D)) where
  config μ x hx hx' := by
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    have hc := h.config (μ, x.cast D.size_eq_N0.symm) (mem_bondsIn.2 ⟨hx, hx'⟩)
    change F.gauge _ * F.config.cast _ μ x * (F.gauge _)⁻¹ =
      F'.gauge _ * F'.config.cast _ μ x * (F'.gauge _)⁻¹
    rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_add_unit]
    exact hc
  entry μ x hx := by
    have key (F : PairFrame N C.size) : ((F.toQuad D).gauge (F.toGauge D)).J μ x =
        F.pairEntry (C.spacing 0 : ℂ) μ (x.cast D.size_eq_N0.symm) := by
      have hF := congrFun₂ (PairFrame.pairEntry_eq_cast D F) μ x
      rw [Form1.cast_apply_eq] at hF
      rw [J_gauge, hF]
    rw [key, key]
    exact h.entry (μ, x.cast D.size_eq_N0.symm) (mem_innerBondsIn_of_isInteriorBond hx)

variable (D E A₀ s F) in
/-- **The quadruple of the frame is admissible for `γ / 16` on the cubes of the field** (Core, the
comparison of two formations after `prop:membership-operation`, "the bounds for admissibility of the
forms with `γ_X / 16` in place of `γ_X`"). -/
def IsTransportable : Prop :=
  WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX (E.γ / 16) E.β)
    {x | x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)} (F.toQuad D)

/-- A frame which is admissible for the smaller domains of the families (`ParameterFamilies.shrink`)
may be transported by a complex transformation with `‖Ad_u‖ ≤ 16`. -/
theorem IsCubeFieldDefined.isTransportable_of_shrink (h : D.IsCubeFieldDefined E.shrink A₀ s F B) :
    D.IsTransportable E A₀ s F := fun q r hq hr hY ↦
  QXT_sub G (min_le_left E.ccube (1 / 256)) (min_le_left E.cE (min E.ccube (1 / 256)))
    (le_refl (E.γ / 16)) E.RX E.β q r (h.adm q r hq hr hY)

/-- The quadruples of two frames of one pair on the cubes of a field. -/
private theorem areComplexFrames
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hT : D.IsTransportable E A₀ s F) :
    E.AreComplexFrames (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
      (F.toQuad D) (F.toGauge D) (F'.toQuad D) (F'.toGauge D) := by
  constructor <;> rw [ySigma_torusRegion]
  · exact hF.gauge_toQuad D
  · exact fun x hx ↦ hF.mem_complexified _ hx
  · exact fun x hx ↦ hF.norm_Ad_le _ hx
  · exact hT

/-- **The field `𝓗°(s; 𝔟)` is the same in two frames of one pair with a complex transition** (Core,
the comparison of two formations after `prop:membership-operation`; `prop:parameter-field`(iv),
(vi)). -/
theorem paramCubeField_eq_of_sameComplexPairOn (hE : E.IsPairFunction)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B')
    (hT : D.IsTransportable E A₀ s F) (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      F'.config b.1 b.2 ∈ G.complexified)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀ s' F' 1 𝔟') :
    D.paramCubeField E A₀ s F 𝔟 = D.paramCubeField E A₀ s' F' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeData at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeField, paramCubeField, ← hc]
  refine congrArg _ (hE.framedField_eq_of_complex h.isDefinedAt h₁ (areComplexFrames hF hT) ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc))
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟')
  rw [ySigma_torusRegion]
  intro μ x hx hx'
  rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
  change F'.config.cast _ μ x ∈ _
  rw [Config.cast_apply_eq]
  exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source is the same in two frames of one pair with a complex
transition** (Core, the comparison of two formations after `prop:membership-operation`;
`prop:parameter-field`(iv), (vii)). -/
theorem paramCubeSourceField_eq_of_sameComplexPairOn (hE : E.IsPairFunction)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B')
    (hT : D.IsTransportable E A₀ s F) (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀ s' F' 1 𝔧' 𝔟') :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 = D.paramCubeSourceField E A₀ s' F' 𝔧' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeSource at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeSourceField, paramCubeSourceField, ← hc]
  refine congrArg _ (hE.framedSourceSolution_eq_of_complex h.isDefinedAt h₁ (areComplexFrames hF hT) ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) (fun μ x hx ↦ ?_)
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟')
  · rw [ySigma_torusRegion]
    intro μ x hx hx'
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F'.config.cast _ μ x ∈ _
    rw [Config.cast_apply_eq]
    exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rw [ParameterFamilies.region, ← torusRegion_fieldCubes, D.ef_mem_torusRegion] at hx
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact hj μ _ hx

end DomainSeq

/-! ### The fields of the chain -/

open scoped Label

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hG : G.LieInput} {κ : ℝ}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {t t' : (C.pi n ℓ.ord_le).Idx → ℂ} {F F' : PairFrame N C.size}

/-- **The field `𝐇₂` is the same in two frames of the pair `(c₃, 𝕁₃)` with a complex transition**
(Core, the comparison of two formations after `prop:membership-operation`), for configurations `𝐔`
which agree in `Y` and the same reference data in the boxes in `Y`. -/
theorem secondField_eq_of_sameComplexPairOn [CompactSpace G.carrier] {W₀ W₀' : ComplexData N C.toScales}
    {U U' : Config N C.size} {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hT : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsTransportable E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F)
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hUU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀' U' F'.pairConfig)) :
    h𝒳.secondField hL 𝔟 Y t E W₀ U F = h𝒳.secondField hL 𝔟 Y t' E W₀' U' F' :=
  have hsub := unionSites_fieldCubes_subset h.parameters
  DomainSeq.paramCubeField_eq_of_sameComplexPairOn hE h h' hT hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun _ hc ↦ secondFieldRows_congr hY hW hUU hF.config (hsub hc)) h𝔟 h𝔟'

/-- **The field `𝐇₁` is the same in two frames of the glued pair with a complex transition** (Core,
the comparison of two formations after `prop:membership-operation`), for the same data of the label
in the components in `Y`. -/
theorem thirdField_eq_of_sameComplexPairOn {V₀ V₀' : ComplexData N C.toScales} {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (he : 1 ≤ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hT : (ℓ.toDomainSeq.reblock eW hw).IsTransportable E (ℓ.labelFieldCentre 𝒳 Y) t F)
    (hs : ∀ i ∉ ℓ.labelFieldCentre 𝒳 Y, t i = t' i)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ) ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 16
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔟' : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t' F' 1
      (h𝒳.smoothPairSource 𝔟 hL F'.pairConfig (F'.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀' F'.pairConfig)) :
    h𝒳.thirdField hL 𝔟 Y t E V₀ F = h𝒳.thirdField hL 𝔟 Y t' E V₀' F' :=
  have hsub := unionSites_labelFieldCubes_subset h.parameters
  DomainSeq.paramCubeSourceField_eq_of_sameComplexPairOn hE h h' hT hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun μ _ hx ↦ pairSource_congr isChainCut_chainCutoff he hY hF.config
      (fun b hb ↦ hF.entry b hb) (hsub hx) μ)
    (fun _ hc ↦ thirdFieldRows_congr hY hV hF.config (hsub hc)) h𝔟 h𝔟'

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
