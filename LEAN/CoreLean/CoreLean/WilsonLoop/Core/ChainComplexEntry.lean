module

public import CoreLean.WilsonLoop.Core.BoxPairMatchedCentres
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

The pairs have to agree only on a set `T` of sites which contains the cubes of the walks and the
treated components.  For the fields of the chain this is the support of the label with the treated
components.

## Main definitions

* `PairFrame.SameComplexPairOn`: two frames of one pair on a set of sites, with a transition in `Gᶜ`.
* `DomainSeq.WalksIn`: the cubes of the walks lie in a set of sites.
* `DomainSeq.IsTransportable`: the quadruple of a frame is admissible for `γ / 16` on the cubes of a
  field.

## Main statements

* `DomainSeq.IsCubeFieldDefined.isTransportable_of_shrink`: it is so if the frame is admissible for
  the smaller domains of `ParameterFamilies.shrink`.
* `DomainSeq.paramCubeField_eq_of_sameComplexPairOn`,
  `DomainSeq.paramCubeSourceField_eq_of_sameComplexPairOn`: the fields on the cubes of `π_n`.
* `Label.AreSmallOld.firstField_eq_of_sameComplexPairOn`, `.secondField_eq_of_sameComplexPairOn`,
  `.thirdField_eq_of_sameComplexPairOn`: the fields `𝐇₃`, `𝐇₂`, and `𝐇₁` of the chain.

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
  {T : Finset (Site C.size)}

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

variable (D E) in
/-- **The enlarged cubes of the walks of the families lie in a set `T` of sites** of the fine lattice
(Core, `def:support`, "walks only through cubes of the domain"). -/
def WalksIn (T : Finset (Site C.size)) : Prop :=
  ∀ q : Cube D.toSeqDom E.hM E.hR, (WalkBridge.toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q →
    ∀ r ≤ E.RW, enl q (r + 9) ⊆ {x | x.cast D.size_eq_N0.symm ∈ T}

/-- The sites which a field reads, on the lattice of the sequence. -/
private theorem ySigma_inter :
    YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ s)) ∩ {x | x.cast D.size_eq_N0.symm ∈ T} =
      {x | x.cast D.size_eq_N0.symm ∈
        (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T} := by
  rw [ySigma_torusRegion]
  exact Set.ext fun x ↦ (Finset.mem_inter (a := x.cast D.size_eq_N0.symm)).symm

/-- The sites of `Z(σ)` lie in the cubes of the field and in `T`. -/
private theorem cast_mem_of_mem_zSigma (hW : D.WalksIn E T)
    {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : D.toSeqDom.ef x ∈ ZSigma E.hD C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s))) :
    x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T := by
  obtain ⟨q, hq, hqY, hxq⟩ : ∃ q : Cube D.toSeqDom E.hM E.hR,
      (WalkBridge.toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q ∧
      enl q 9 ⊆ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ s)) ∧ x ∈ enl q 4 := ZSigma_site hx
  have hx₉ : x ∈ enl q 9 := enl_mono q (by norm_num) hxq
  have hx₀ : x ∈ enl q (0 + 9) := by rwa [Nat.zero_add]
  have h : x ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) ∩ {x | x.cast D.size_eq_N0.symm ∈ T} :=
    ⟨hqY hx₉, hW q hq 0 (Nat.zero_le _) hx₀⟩
  rw [ySigma_inter] at h
  exact h

/-- The centres of the bonds of the layers in `Z(σ)` lie in the cubes of the field and in `T`. -/
private theorem centre_mem_of_mem_zSigma (hW : D.WalksIn E T) {c : LBond D.toSeqDom}
    (hc : c.val.2.1 ∈ ZSigma E.hD C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s))) :
    (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T := by
  have hsite : (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0).cast
      D.size_eq_N0.symm = (C.cells c.scale c.2.1).centre (D.lbondSite c) :=
    Site.cast_symm_cast D.size_eq_N0 _
  have hx : D.toSeqDom.ef (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0) ∈
      ZSigma E.hD C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ s)) := by
    rw [D.ef_eq_emb, hsite, D.emb_centre_lbondSite]
    exact hc
  exact hsite ▸ cast_mem_of_mem_zSigma hW hx

/-- The quadruples of two frames of one pair on the sites which a field reads. -/
private theorem areComplexFrames
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T) F F')
    (hT : D.IsTransportable E A₀ s F) :
    E.AreComplexFrames (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
      {x | x.cast D.size_eq_N0.symm ∈ T}
      (F.toQuad D) (F.toGauge D) (F'.toQuad D) (F'.toGauge D) := by
  constructor
  · rw [ySigma_inter]
    exact hF.gauge_toQuad D
  · rw [ySigma_inter]
    exact fun x hx ↦ hF.mem_complexified _ hx
  · rw [ySigma_inter]
    exact fun x hx ↦ hF.norm_Ad_le _ hx
  · rw [ySigma_torusRegion]
    exact hT

/-- **The field `𝓗°(s; 𝔟)` is the same in two frames of one pair with a complex transition** (Core,
the comparison of two formations after `prop:membership-operation`; `prop:parameter-field`(iv),
(vi)). -/
theorem paramCubeField_eq_of_sameComplexPairOn (hE : E.IsPairFunction) (hW : D.WalksIn E T)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B')
    (hT : D.IsTransportable E A₀ s F) (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T),
      F'.config b.1 b.2 ∈ G.complexified)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀ s' F' 1 𝔟') :
    D.paramCubeField E A₀ s F 𝔟 = D.paramCubeField E A₀ s' F' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeData at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeField, paramCubeField, ← hc]
  refine congrArg _ (hE.framedField_eq_of_complex hW h.isDefinedAt h₁ (areComplexFrames hF hT) ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc))
    (fun c hc ↦ hbb c (centre_mem_of_mem_zSigma hW hc)) h𝔟 h𝔟')
  rw [ySigma_inter]
  intro μ x hx hx'
  rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
  change F'.config.cast _ μ x ∈ _
  rw [Config.cast_apply_eq]
  exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source is the same in two frames of one pair with a complex
transition** (Core, the comparison of two formations after `prop:membership-operation`;
`prop:parameter-field`(iv), (vii)). -/
theorem paramCubeSourceField_eq_of_sameComplexPairOn (hE : E.IsPairFunction) (hW : D.WalksIn E T)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B')
    (hT : D.IsTransportable E A₀ s F) (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T),
      F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T, 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀ s' F' 1 𝔧' 𝔟') :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 = D.paramCubeSourceField E A₀ s' F' 𝔧' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeSource at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeSourceField, paramCubeSourceField, ← hc]
  refine congrArg _ (hE.framedSourceSolution_eq_of_complex hW h.isDefinedAt h₁ (areComplexFrames hF hT) ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) (fun μ x hx ↦ ?_)
    (fun c hc ↦ hbb c (centre_mem_of_mem_zSigma hW hc)) h𝔟 h𝔟')
  · rw [ySigma_inter]
    intro μ x hx hx'
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F'.config.cast _ μ x ∈ _
    rw [Config.cast_apply_eq]
    exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact hj μ _ (cast_mem_of_mem_zSigma hW hx)

end DomainSeq

/-! ### The fields of the chain -/

open scoped Label

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hG : G.LieInput} {κ : ℝ}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {t t' : (C.pi n ℓ.ord_le).Idx → ℂ} {F F' : PairFrame N C.size}
  {T : Finset (Site C.size)} {U U' c₃ c₃' : Config N C.size} {W₀ W₀' : ComplexData N C.toScales}

/-! #### The rows and the source read the components only -/

omit [NeZero N] in
/-- The union of the components of `𝒳` in `Y` is a union of components. -/
private theorem isUnionOfComponents_components (hY : Cubes.IsUnionOfComponents 𝒳 Y) :
    Cubes.IsUnionOfComponents 𝒳 (({X ∈ 𝒳 | X ⊆ Y} : Finset _).biUnion id) := by
  rintro X hX ⟨i, hi⟩
  obtain ⟨hiX, hi'⟩ := mem_inter.1 hi
  obtain ⟨X', hX', hiX'⟩ := mem_biUnion.1 hi'
  exact subset_biUnion_of_mem id
    (mem_filter.2 ⟨hX, hY X hX ⟨i, mem_inter.2 ⟨hiX, (mem_filter.1 hX').2 hiX'⟩⟩⟩)

/-- The components in `Y` lie in `Y` and in every set which contains the treated components. -/
private theorem unionSites_components_subset (hT : ℓ.treatedRegion 𝒳 ⊆ T) :
    (C.pi n ℓ.ord_le).unionSites (({X ∈ 𝒳 | X ⊆ Y} : Finset _).biUnion id) ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ T := fun x hx ↦ by
  obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨hX𝒳, hXY⟩ := mem_filter.1 hX
  exact mem_inter.2 ⟨CubeGrid.mem_unionSites.2 (hXY hxX),
    hT (unionSites_subset_treatedRegion hX𝒳 (CubeGrid.mem_unionSites.2 hxX))⟩

/-- A component in `Y` lies in their union. -/
private theorem mem_unionSites_components {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ (C.pi n ℓ.ord_le).unionSites (({X ∈ 𝒳 | X ⊆ Y} : Finset _).biUnion id) :=
  CubeGrid.mem_unionSites.2
    (mem_biUnion.2 ⟨X, mem_filter.2 ⟨hX, hXY⟩, CubeGrid.mem_unionSites.1 hx⟩)

/-- **The constraint field of `𝐇₃` reads the configuration in the components** (Core, after
`def:chain-fields`), at the bonds of the layers which begin in `Y`. -/
theorem firstFieldRows_congr_of_treated [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {eW : ℕ} {hw : eW ≤ C.eM}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hT : ℓ.treatedRegion 𝒳 ⊆ T)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) U U')
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = h𝒳.firstFieldRows hL 𝔫 R s z hw U' c := by
  by_cases h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
      (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
      (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
    obtain ⟨X, hX, hXY, -, hbw⟩ := h𝒳.exists_mem_bondsWithin hY hin h hc
    exact firstFieldRows_congr (isUnionOfComponents_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hY)
      (hU.mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT))
      (mem_unionSites_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hX hXY (Scales.mem_bondsWithin.1 hbw).1)
  · rw [firstFieldRows_eq_zero h, firstFieldRows_eq_zero h]

omit [NeZero N] in
/-- **The constraint field of `𝐇₃` is the same about two centres of the boxes with the same
backgrounds** (Core, `def:chain-fields`, the comparison of two formations after
`prop:membership-operation`), at the bonds of the layers which begin in `Y`. -/
theorem firstFieldRows_congr_centres [CompactSpace G.carrier] {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z z' : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {eW : ℕ} {hw : eW ≤ C.eM}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hz : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X,
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages U n) b.1 b.2 =
        ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z' X) (C.complexAverages U n) b.1 b.2)
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = h𝒳.firstFieldRows hL 𝔫 R s z' hw U c := by
  by_cases h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
      (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
      (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
    obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY hin h hc
    have key : ∀ (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
        b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
        ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 = ℓ.matchedBoxData P 𝒳 𝔫 R s z' U i b.1 b.2 := by
      intro i hi b hb
      rcases eq_or_ne i n with rfl | hne
      · rw [h𝒳.matchedBoxData_apply_of_mem hX hb, h𝒳.matchedBoxData_apply_of_mem hX hb]
        exact CubeTestParams.boxPairMatchedField_congr_background (h𝒳 X hX).isFreeDataRegion
          (hz X hX hXY) (fun _ _ ↦ rfl) hb
      · rw [matchedBoxData_apply_of_ne hne b hi, matchedBoxData_apply_of_ne hne b hi]
    refine RetainedVariational.retained_principal_constraint_local _ _ _ _ _ (fun b hb ↦ ?_)
      fun _ _ ↦ rfl
    by_cases hbc : b = c
    · subst hbc
      exact key b.scale b.2.1 (b.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite b) hbX
    · exact (matchedBoxData_toLayer_eq_of_uses hb hbc).trans
        (matchedBoxData_toLayer_eq_of_uses hb hbc).symm
  · rw [firstFieldRows_eq_zero h, firstFieldRows_eq_zero h]

/-- **The constraint field of `𝐇₂` reads the configurations in the components** (Core, after
`def:chain-fields`), at the bonds of the layers which begin in `Y`. -/
theorem secondFieldRows_congr_of_treated {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hT : ℓ.treatedRegion 𝒳 ⊆ T)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) U U')
    (hc₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) c₃ c₃')
    {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c = h𝒳.secondFieldRows hL 𝔟 hw W₀' U' c₃' c := by
  by_cases h : (c.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := outerWalkSeq[h𝒳, hL, 𝔟, hw])
      (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite c)
    obtain ⟨X, hX, hXY, -, hbw⟩ := h𝒳.exists_mem_bondsWithin hY hin h hc
    refine secondFieldRows_congr (isUnionOfComponents_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hY) (fun X' hX' hXX' b hb ↦ ?_)
      (hU.mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT)) (hc₃.mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT))
      (mem_unionSites_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hX hXY (Scales.mem_bondsWithin.1 hbw).1)
    have hsub : ({X ∈ 𝒳 | X ⊆ Y} : Finset _).biUnion id ⊆ Y :=
      biUnion_subset.2 fun Z hZ ↦ (mem_filter.1 hZ).2
    exact hW X' hX' (hXX'.trans hsub) b hb
  · unfold secondFieldRows DomainSeq.cutRows
    exact ite_congr rfl (fun h' ↦ absurd (mem_inter.1 h').1 h) fun _ ↦ rfl

/-- **The constraint field of `𝐇₁` reads the configuration in the components** (Core, after
`def:chain-fields`), at the bonds of the layers which begin in `Y`. -/
theorem thirdFieldRows_congr_of_treated {V₀ V₀' : ComplexData N C.toScales} {eW : ℕ}
    {hw : eW ≤ C.eM} (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hT : ℓ.treatedRegion 𝒳 ⊆ T)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) U U')
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    ℓ.thirdFieldRows hw 𝒳 V₀ U c = ℓ.thirdFieldRows hw 𝒳 V₀' U' c := by
  by_cases h : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ ℓ.interiorBonds 𝒳 c.scale c.2.1
  · obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 h
    have hcX : (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites X :=
      componentInterior_subset X (Scales.mem_bondsWithin.1 hbX).1
    have hXY : X ⊆ Y := hY.subset_of_mem_unionSites hX hcX hc
    have hsub : ({X ∈ 𝒳 | X ⊆ Y} : Finset _).biUnion id ⊆ Y :=
      biUnion_subset.2 fun Z hZ ↦ (mem_filter.1 hZ).2
    exact thirdFieldRows_congr (isUnionOfComponents_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hY)
      (fun X' hX' hXX' ↦ hV X' hX' (hXX'.trans hsub)) (hU.mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT))
      (mem_unionSites_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hX hXY hcX)
  · unfold thirdFieldRows DomainSeq.cutRows
    exact ite_congr rfl (fun h' ↦ absurd h' h) fun _ ↦ rfl

/-- **The source of `𝐇₁` reads the pair in the components** (Core, after `def:chain-fields`), at the
sites of `Y`. -/
theorem smoothPairSource_congr_of_treated {J J' : Form1 N C.size} (he : 1 ≤ 𝔟.eMc)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hT : ℓ.treatedRegion 𝒳 ⊆ T)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) U U')
    (hJ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T), J b.1 b.2 = J' b.1 b.2)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (μ : Fin 4) :
    h𝒳.smoothPairSource 𝔟 hL U J μ x = h𝒳.smoothPairSource 𝔟 hL U' J' μ x := by
  unfold smoothPairSource
  by_cases h : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * (C.L ^ 𝔟.eMc * C.L ^ P.toOperationParams.oldOrder n))
  · obtain ⟨X, hX, hxX, -⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL h
    have hxX' : x ∈ (C.pi n ℓ.ord_le).unionSites X := componentInterior_subset X hxX
    have hXY : X ⊆ Y := hY.subset_of_mem_unionSites hX hxX' hx
    exact pairSource_congr isChainCut_chainCutoff he (isUnionOfComponents_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hY)
      (hU.mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT))
      (fun b hb ↦ hJ b (innerBondsIn_mono (unionSites_components_subset (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hT) hb))
      (mem_unionSites_components (ℓ := ℓ) (𝒳 := 𝒳) (Y := Y) hX hXY hxX') μ
  · rw [pairSource_apply_eq_zero isChainCut_chainCutoff he h,
      pairSource_apply_eq_zero isChainCut_chainCutoff he h]

/-! #### The fields -/

/-- **The field `𝐇₃` is the same in two frames of one pair with a complex transition** (Core, the
comparison of two formations after `prop:membership-operation`), if the pairs agree in `Y` on a set
`T` which contains the walks and the treated components, and if the backgrounds of the boxes in `Y`
about the two centres agree. -/
theorem firstField_eq_of_sameComplexPairOn [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z z' : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (hWT : newWalkSeq[h𝒳, hL, hw].WalksIn E T)
    (hTT : ℓ.treatedRegion 𝒳 ⊆ T) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hT : newWalkSeq[h𝒳, hL, hw].IsTransportable E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F)
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hz : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X,
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages F'.pairConfig n) b.1 b.2 =
        ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z' X) (C.complexAverages F'.pairConfig n) b.1 b.2)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n ℓ.ord_le).unionSites Y ∩ T) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.firstFieldRows hL 𝔫 R s z hw F.pairConfig))
    (h𝔟' : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.firstFieldRows hL 𝔫 R s z' hw F'.pairConfig)) :
    h𝒳.firstField hL 𝔫 R s z Y t E F = h𝒳.firstField hL 𝔫 R s z' Y t' E F' :=
  have hsub := inter_subset_inter_right (u := T) (unionSites_fieldCubes_subset h.parameters)
  DomainSeq.paramCubeField_eq_of_sameComplexPairOn hE hWT h h' hT hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun _ hc ↦ (firstFieldRows_congr_of_treated hY hTT hF.config (mem_inter.1 (hsub hc)).1).trans
      (firstFieldRows_congr_centres hY hz (mem_inter.1 (hsub hc)).1)) h𝔟 h𝔟'

/-- **The field `𝐇₂` is the same in two frames of the pair `(c₃, 𝕁₃)` with a complex transition**
(Core, the comparison of two formations after `prop:membership-operation`), for configurations `𝐔`
which agree in `Y` and the same reference data in the boxes in `Y`. -/
theorem secondField_eq_of_sameComplexPairOn {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (hWT : outerWalkSeq[h𝒳, hL, 𝔟, hw].WalksIn E T)
    (hTT : ℓ.treatedRegion 𝒳 ⊆ T) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hT : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsTransportable E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F)
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hUU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T) U U')
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n ℓ.ord_le).unionSites Y ∩ T) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀' U' F'.pairConfig)) :
    h𝒳.secondField hL 𝔟 Y t E W₀ U F = h𝒳.secondField hL 𝔟 Y t' E W₀' U' F' :=
  have hsub := inter_subset_inter_right (u := T) (unionSites_fieldCubes_subset h.parameters)
  DomainSeq.paramCubeField_eq_of_sameComplexPairOn hE hWT h h' hT hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun _ hc ↦ secondFieldRows_congr_of_treated hY hTT hW hUU hF.config
      (mem_inter.1 (hsub hc)).1) h𝔟 h𝔟'

/-- **The field `𝐇₁` is the same in two frames of the glued pair with a complex transition** (Core,
the comparison of two formations after `prop:membership-operation`), for the same data of the label
in the components in `Y`. -/
theorem thirdField_eq_of_sameComplexPairOn {V₀ V₀' : ComplexData N C.toScales} {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}
    (hE : E.IsPairFunction) (hWT : (ℓ.toDomainSeq.reblock eW hw).WalksIn E T)
    (hTT : ℓ.treatedRegion 𝒳 ⊆ T) (he : 1 ≤ 𝔟.eMc) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hT : (ℓ.toDomainSeq.reblock eW hw).IsTransportable E (ℓ.labelFieldCentre 𝒳 Y) t F)
    (hs : ∀ i ∉ ℓ.labelFieldCentre 𝒳 Y, t i = t' i)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hF : PairFrame.SameComplexPairOn G (C.spacing 0 : ℂ)
      ((C.pi n ℓ.ord_le).unionSites Y ∩ T) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ T), F'.config b.1 b.2 ∈ G.complexified)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 16
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔟' : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t' F' 1
      (h𝒳.smoothPairSource 𝔟 hL F'.pairConfig (F'.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀' F'.pairConfig)) :
    h𝒳.thirdField hL 𝔟 Y t E V₀ F = h𝒳.thirdField hL 𝔟 Y t' E V₀' F' :=
  have hsub := inter_subset_inter_right (u := T) (unionSites_labelFieldCubes_subset h.parameters)
  DomainSeq.paramCubeSourceField_eq_of_sameComplexPairOn hE hWT h h' hT hs (hF.mono hsub)
    (fun b hb ↦ hU b (bondsIn_mono hsub hb))
    (fun μ _ hx ↦ smoothPairSource_congr_of_treated he hY hTT hF.config
      (fun b hb ↦ hF.entry b hb) (mem_inter.1 (hsub hx)).1 μ)
    (fun _ hc ↦ thirdFieldRows_congr_of_treated hY hTT hV hF.config
      (mem_inter.1 (hsub hc)).1) h𝔟 h𝔟'

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
