module

public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.ChainFirstFieldAtBackground
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport
public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.NestedScalarProjection
public import CoreLean.WilsonLoop.Core.SupportLayerData

/-!
# The second field of the chain at the new background

At the parameters one and at the pair of a configuration which is `U_{n,Λ}` on `W⁺`, the second field
`𝐇₂ = 𝓗°_𝒴(s₂; 𝖻(𝖵^c[𝐔], 𝖵_{c₃}))` of `def:chain-fields` is the form `𝓗_𝒴(𝔟_1)` of
`prop:chain-identities`(i) on the support `𝒴 ∩ W`, which is the second form of the arguments of
`prop:chain-real` (`Label.RChoice.IsNewBackgroundArguments`).

The operators have the Dirichlet domain `𝒴 ∩ D` (`Label.AreSmallOld.outerDomain`).  The bonds of the
layer zero next to `∂𝒲₂`, on which `𝖵^c = 1`, are bonds of this domain; their part of the constraint
field is not lost.  At the bonds of `𝒴 ∩ W` which are not bonds of `𝒴 ∩ D` the two data agree, so that
the form of the support `𝒴 ∩ W` is that of the domain `𝒴 ∩ D`.

## Main statements

* `Label.AreSmallOld.mem_walkDomain_of_mem_bondsMeeting`: the bonds of the layer zero in `𝒴` which
  meet the boxes are bonds of `𝒴 ∩ D`.
* `Label.RChoice.ChainHyp.exists_secondField_eq_complexAxialForm`: the second field at the new
  background, for small constants.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `prop:chain-identities`(i), (iii), `prop:chain-real`,
  `prop:r-local-terms`(i), `def:chain-members`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedVariational
  RetainedUnit BlockFormDirichlet RetainedGauge

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The bonds of the layer zero in `𝒴` which meet the boxes are bonds of `𝒴 ∩ D`** (Core, the
paragraph after `def:chain-fields`): an end in `Λ_𝒳 ∩ 𝒴 ⊂ 𝒵 ∩ 𝒴` lies in `Ω_1`, and the other end is
within `a₀` of it. -/
theorem AreSmallOld.mem_walkDomain_of_mem_bondsMeeting {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {i : ℕ}
    (hi0 : i = 0) {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳))
    (hY : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳)) :
    b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.walkDomain) := by
  obtain ⟨hy, hye⟩ := Scales.mem_bondsWithin.1 hY
  have hd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  have hs : (C.cells i hi).side ≤ C.M := by
    subst hi0
    change C.L ^ 0 ≤ _
    rw [pow_zero]
    exact Nat.pow_pos C.L_pos
  have hΩ {x : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P 𝒳) (hxY : x ∈ ℓ.chainOuterRegion P 𝒳) :
      x ∈ ℓ.Ω 1 :=
    h𝒳.treatedRegion_inter_chainOuterRegion_subset
      (mem_inter.2 ⟨h𝒳.treatedBoxRegion_subset_treatedRegion hx, hxY⟩)
  have hself {x : Site C.size} (hx : x ∈ ℓ.Ω 1) : x ∈ ℓ.walkDomain :=
    ℓ.Ω_one_subset_walkDomain hx
  refine Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hy, ?_⟩, mem_inter.2 ⟨hye, ?_⟩⟩
  · rcases Scales.mem_bondsMeeting.1 hΛ with h | h
    · exact hself (hΩ h hy)
    · exact ℓ.mem_walkDomain_of_dinf_le (hΩ h hye) (hd.trans hs)
  · rcases Scales.mem_bondsMeeting.1 hΛ with h | h
    · exact ℓ.mem_walkDomain_of_dinf_le (hΩ h hy) ((Blocks.dinf_comm _ _).trans_le (hd.trans hs))
    · exact hself (hΩ h hye)

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The second field of the chain at the new background** (Core, `def:chain-fields` at the
parameters `(1, …, 1)`, `prop:chain-identities`(i), (iii), in the proof of `prop:r-local-terms`(i)).
For a block size of the walks above a cutoff `w₀`, and given `κ`, `γ` and the numbers of
`thm:background-field`, there is `c > 0` with the following property.  Let the hypotheses `ChainHyp`
of the chain hold with `B₃ε₁ ≤ c` and `C_dε₁ ≤ c`, let the families of the outer part of the cut
sequence have the Dirichlet domain `𝒴 ∩ D`, and let `c₃` be a configuration with values in `Gᶜ` which
is `U_{n,Λ}` on the bonds of `W⁺`.  On the bonds of the layers in `𝒴 ∩ D` let the holomorphic averages
of `c₃` be the averages of `U_{n,Λ}`, and let `𝖵^c[U]` be the data `𝖵^c`
(`Label.pairCutData_toConfig_apply`).  Then `𝐇₂` at the pair `(c₃, J(c₃))`, with the parameters one,
is `𝓗_𝒴(𝔟_1)` on `𝒴 ∩ W`. -/
theorem RChoice.ChainHyp.exists_secondField_eq_complexAxialForm (hG : G.LieInput) (R₀ : SeqDom)
    (hL₀ : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ : ℝ}
      (Kd : BackgroundFieldNumbers), 0 < κ → 0 < γ → ∃ c > 0,
    ∀ {C : CubeSystem}, C.L = R₀.L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔟.r C.L} {K : CriticalExpansionNumbers}
      {PN : PropagatorNumbers C.L K'.R₂} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)},
      ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn →
      HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → Kd.Cd * ε₁ ≤ c →
      (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ 𝔟.eMc →
    ∀ (hw : W.w ≤ 𝔟.eMc)
      {E : ParameterFamilies outerWalkSeq[hρ, hL, 𝔟, hw].toSeqDom 𝔟.hG C.eM n κ},
      W.IsSupplied γ E → E.ΩD = AreSmallOld.outerDomain ℓ P.toOperationParams ρ.treated →
    ∀ {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
      (∀ i ∉ ℓ.chainFieldCentre P.toOperationParams ρ.treated Y₃, s₂ i = 1) →
    ∀ {U c₃ : Config N C.size}, (∀ μ x, c₃ μ x ∈ G.complexified) →
      (∀ b ∈ bondsIn ℓ.supportPlus,
        c₃ b.1 b.2 = (hρ.chainBoxField 𝔟 hL V VΛ).toConfig b.1 b.2) →
      (∀ c ∈ retainedLayerBonds outerSeq[hρ, hL, 𝔟].toSeqDom
          (AreSmallOld.outerDomain ℓ P.toOperationParams ρ.treated),
        ComplexData.toLayer outerSeq[hρ, hL, 𝔟] (C.complexAverages c₃) c =
          (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)).toLayer
            outerSeq[hρ, hL, 𝔟] c ∧
        (ℓ.pairCutData P.toOperationParams ρ.treated W₀.toComplex U).toLayer outerSeq[hρ, hL, 𝔟] c =
          (ℓ.chainCutData P.toOperationParams ρ.treated V W₀).toLayer outerSeq[hρ, hL, 𝔟] c) →
      AreSmallOld.secondField hρ hL 𝔟 Y₃ s₂ E W₀.toComplex U
          (PairFrame.ofPair c₃ (current (C.spacing 0 : ℂ) 𝔟.hG c₃)) =
        outerSeq[hρ, hL, 𝔟].complexAxialForm 𝔟.hG
          (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.support)
          (hρ.chainOuterAverages 𝔟 hL V VΛ) (hρ.chainBoxField 𝔟 hL V VΛ)
          (Kd.Cd * ε₁) Kd.B₆
          ((ℓ.chainCutData P.toOperationParams ρ.treated V W₀).toLayer outerSeq[hρ, hL, 𝔟]) := by
  obtain ⟨w₀, h₀⟩ := DomainSeq.exists_paramCubeField_eq_complexAxialForm hG R₀ hL₀
  refine ⟨w₀, fun W hW κ γ Kd hκ hγ ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h₀ W hW hκ hγ Kd.B₆_nonneg
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝔟 hL ρ hρ K' K PN ε₁ α₀ α₁ V W₀ VΛ Vn H hS hK hB₃ hCd hb hw E hE hEΩ Y₃ s₂ hs₂
    U c₃ hc₃ hc₃U hdata
  have hUn := H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL
  have hUo := H.isOfMinimiser.minimiserHyp_chainOuterSeq hK hρ hL
  have hM₁ : 0 < 𝔟.M₁ := H.isOfMinimiser.M₁_eq ▸ K'.M₁_pos
  have hL0 : 0 < R₀.L := by omega
  have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc := hUo.two_mul_L_le
  have hU₀ := AreSmallOld.restrict_chainBoxField (h𝒳 := hρ) (𝔟 := 𝔟) (hL := hL) (V := V) (VΛ := VΛ)
  -- the walks and the domain
  have hwalk : IsWalkSupport outerSeq[hρ, hL, 𝔟].toSeqDom n W.w (200 * R₀.L + 1) E.ΩD
      (outerSeq[hρ, hL, 𝔟].toSeqDom.ef ⁻¹' C.toTorus ℓ.supportPlus) := by
    rw [hEΩ]
    refine isWalkSupport_toTorus _ (hρ.chainOuterSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (by have := 𝔟.eMc_add_two_le; omega) (inter_subset_right.trans ℓ.walkDomain_subset_support)
      (le_trans ?_ (hb.trans_eq (congrArg (· ^ 𝔟.eMc) hCL.symm)))
    rw [hCL]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    nlinarith only [hL₀]
  have hEwide : outerSeq[hρ, hL, 𝔟].toSeqDom.IsWide E.ΩD := E.isWide
  have hDwide : outerSeq[hρ, hL, 𝔟].toSeqDom.IsWide
      (AreSmallOld.outerDomain ℓ P.toOperationParams ρ.treated) := hEΩ ▸ hEwide
  have hWwide : outerSeq[hρ, hL, 𝔟].toSeqDom.IsWide
      (C.toTorus (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.support)) :=
    IsWide.mono hDwide (Scales.toTorus_mono (inter_subset_inter_left ℓ.walkDomain_subset_support))
  have hmem {c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom} :
      c ∈ retainedLayerBonds outerSeq[hρ, hL, 𝔟].toSeqDom E.ΩD ↔
        (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
          (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.walkDomain) := by
    rw [hEΩ]
    exact DomainSeq.mem_retainedLayerBonds_toTorus_iff
  have hscale (c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom) : c.scale ≤ n :=
    DomainSeq.le_of_mem_layerBonds (AreSmallOld.chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (outerSeq[hρ, hL, 𝔟].mem_layerBonds_lbondSite c)
  -- the averages of `U_{n,Λ}` are the data `𝖵^Λ_𝒴` on the support
  have hmin := H.isMinimal_restrict_chainOuter hUo.toMinimiserUniquenessHyp
    hUn.toMinimiserUniquenessHyp hU₀
  have hav₀ : ∀ c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom,
      (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
        (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.support) →
      (hρ.chainOuterAverages 𝔟 hL V VΛ).toLayer outerSeq[hρ, hL, 𝔟] c =
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)).toLayer
          outerSeq[hρ, hL, 𝔟] c := fun c hc ↦
    congrArg Subtype.val (hρ.chainOuterAverages_of_mem 𝔟 hL (V := V) (VΛ := VΛ) c.2.1
      (Scales.bondsWithin_mono (inter_subset_inter_left ℓ.support_subset_supportPlus) hc))
  have hav : ∀ c ∈ retainedLayerBonds outerSeq[hρ, hL, 𝔟].toSeqDom E.ΩD,
      (hρ.chainOuterAverages 𝔟 hL V VΛ).toLayer outerSeq[hρ, hL, 𝔟] c =
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)).toLayer
          outerSeq[hρ, hL, 𝔟] c := fun c hc ↦
    hav₀ c (Scales.bondsWithin_mono (inter_subset_inter_left ℓ.walkDomain_subset_support) (hmem.1 hc))
  have hlayer : layerData outerSeq[hρ, hL, 𝔟].toSeqDom
      ((hρ.chainBoxField 𝔟 hL V VΛ).toConfig.cast outerSeq[hρ, hL, 𝔟].size_eq_N0) =
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)).toLayer
          outerSeq[hρ, hL, 𝔟] :=
    DomainSeq.layerData_eq_toLayer_averages_of_mem_regularFields 𝔟.hr 𝔟.hG hWwide hRM
      hUo.supportCollar hUo.a₀v_nonneg hUo.a₀v_le hmin.1.1
  -- `U_{n,Λ}` is regular on `W⁺` with `B₃ε₁`
  have hα : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg H.ε₁_pos.le
  have hreg : RetainedBaseFieldBounds (S := outerSeq[hρ, hL, 𝔟].toSeqDom) 𝔟.hG
      (outerSeq[hρ, hL, 𝔟].toSeqDom.ef ⁻¹' C.toTorus ℓ.supportPlus)
      ((hρ.chainBoxField 𝔟 hL V VΛ).toConfig.cast outerSeq[hρ, hL, 𝔟].size_eq_N0)
      (K'.B₃ * ε₁) := by
    rw [DomainSeq.ef_preimage_toTorus, retainedBaseFieldBounds_iff_restrict_mem_regularFields hα]
    exact regularFields_subset_of_Ω_subset
      (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (restrict_mem_regularFields_of_subset subset_union_left
        (H.restrict_chainBoxField_mem_regularFields hK))
  -- the two data agree on the bonds of the support off the boxes, and on the bonds off the domain
  have hbox : hρ.chainBoxMember 𝔟 hL V VΛ ∈ fieldsWithData 𝔟.hr
      (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated)
      (ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ) :=
    (H.isMinimal_chainBoxMember hUn.toMinimiserUniquenessHyp).1.2
  have heq {c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom}
      (hΛ : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∉ C.bondsMeeting c.scale c.2.1
        (ℓ.treatedBoxRegion P.toOperationParams ρ.treated))
      (hc : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
        (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)) :
      (ℓ.chainCutData P.toOperationParams ρ.treated V W₀).toLayer outerSeq[hρ, hL, 𝔟] c =
        (hρ.chainOuterAverages 𝔟 hL V VΛ).toLayer outerSeq[hρ, hL, 𝔟] c := by
    have hc' := Scales.mem_bondsWithin.1 hc
    exact congrArg Subtype.val (hρ.chainOuterAverages_eq_chainCutData 𝔟 hL (W₀ := W₀) hbox c.2.1
      (outerSeq[hρ, hL, 𝔟].mem_layerBonds_lbondSite c) hΛ
      (mem_union_left _ (mem_inter.1 hc'.1).2) (mem_union_left _ (mem_inter.1 hc'.2).2)).symm
  have hoffΛ {c : LBond outerSeq[hρ, hL, 𝔟].toSeqDom}
      (hc : c ∉ retainedLayerBonds outerSeq[hρ, hL, 𝔟].toSeqDom E.ΩD)
      (hY : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
        (ℓ.chainOuterRegion P.toOperationParams ρ.treated)) :
      (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∉ C.bondsMeeting c.scale c.2.1
        (ℓ.treatedBoxRegion P.toOperationParams ρ.treated) := fun hΛ ↦
    hc (hmem.2 (AreSmallOld.mem_walkDomain_of_mem_bondsMeeting hρ
      (scale_eq_zero_of_notMem_retainedLayerBonds hEwide hRM hc) hΛ hY))
  refine h hCL (D := outerSeq[hρ, hL, 𝔟]) (hn := ℓ.ord_le) (fun j hj ↦ ?_) le_rfl hb hw hE
    (hEΩ.le.trans (Scales.toTorus_mono (inter_subset_inter_left ℓ.walkDomain_subset_support)))
    (inter_subset_right.trans ℓ.support_subset_supportPlus) hwalk hα hB₃ hreg
    H.Cd_mul_ε₁_nonneg hCd
    (H.isSupportBackgroundBase_chainOuter hS hUo.toMinimiserUniquenessHyp
      hUn.toMinimiserUniquenessHyp hU₀)
    (fun c hc ↦ (hav₀ c (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)).trans
      (congrFun hlayer c).symm) hc₃ hc₃U hs₂
    ⟨fun c ↦ GaugeGroup.lie_subset_lieC (DomainSeq.dataRows_mem_lie 𝔟.hr
        (H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le c)),
      (pi_norm_le_iff_of_nonneg H.Cd_mul_ε₁_nonneg).2
        H.norm_dataRows_chainCutData_chainOuterAverages_le⟩
    (fun c ↦ (H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le c).trans_lt 𝔟.hr.lt_one)
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) fun c hc ↦ ?_
  · rw [DomainSeq.toSeqDom_Ω, subset_empty.1 ((outerSeq[hρ, hL, 𝔟].Ω_anti hj).trans
      (AreSmallOld.chainOuterSeq_Ω_succ (h𝒳 := hρ) (hL := hL) 𝔟.M₁_le 𝔟.eMc_add_two_le).subset),
      Scales.toTorus_empty]
    rfl
  · -- the data off the domain
    by_cases hY : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
        (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)
    · exact heq (hoffΛ hc (Scales.bondsWithin_mono inter_subset_left hY)) hY
    · exact congrArg Subtype.val (hρ.chainOuterAverages_of_notMem 𝔟 hL (V := V) (W₀ := W₀) (VΛ := VΛ) H.isOfMinimiser
        (outerSeq[hρ, hL, 𝔟].mem_layerBonds_lbondSite c) hY).symm
  · -- the constraint field on the domain
    have hread {b : LBond outerSeq[hρ, hL, 𝔟].toSeqDom}
        (hb : criticalRegularConstraintUses outerSeq[hρ, hL, 𝔟].toSeqDom c b) :
        b ∈ retainedLayerBonds outerSeq[hρ, hL, 𝔟].toSeqDom E.ΩD :=
      retained_support_constraint_reads_inside (S := outerSeq[hρ, hL, 𝔟].toSeqDom) E.ΩD hEwide
        hRM c b hc hb
    have hcY := Scales.bondsWithin_mono inter_subset_left (hmem.1 hc)
    by_cases hΛ : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsMeeting c.scale c.2.1
        (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)
    · refine (ite_eq_left (mem_inter.2 ⟨hΛ, hcY⟩)).trans ?_
      rw [PairFrame.pairConfig_ofPair]
      exact retained_principal_constraint_local (S := outerSeq[hρ, hL, 𝔟].toSeqDom) _ _ _ _ c
        (fun b hb ↦ (hdata b (hEΩ ▸ hread hb)).2)
        fun b hb ↦ (hdata b (hEΩ ▸ hread hb)).1.trans (hav b (hread hb)).symm
    · refine (ite_eq_right fun h' ↦ hΛ (mem_inter.1 h').1).trans ?_
      refine ((retained_principal_constraint_local (S := outerSeq[hρ, hL, 𝔟].toSeqDom) _ _ _ _ c
        (fun b hb ↦ ?_) fun _ _ ↦ rfl).trans (principalConstraintField_self _ _ c)).symm
      have hU : (C.cells c.scale c.2.1).IsUnion
          (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)ᶜ :=
        ((AreSmallOld.isUnion_treatedBoxRegion hρ).of_dvd
          (pow_dvd_pow _ (hscale c))).compl
      have hcΛ : (c.1.2.2, outerSeq[hρ, hL, 𝔟].lbondSite c) ∈ C.bondsWithin c.scale c.2.1
          (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)ᶜ := by
        have h' := mt Scales.mem_bondsMeeting.2 hΛ
        push Not at h'
        exact Scales.mem_bondsWithin.2 ⟨mem_compl.2 h'.1, mem_compl.2 h'.2⟩
      have hbΛ := Scales.mem_bondsWithin.1 (DomainSeq.mem_bondsWithin_of_uses hU hcΛ hb).2
      refine heq (fun h' ↦ ?_) (Scales.bondsWithin_mono
        (inter_subset_inter_left (ℓ.walkDomain_subset_support.trans ℓ.support_subset_supportPlus))
        (hmem.1 (hread hb)))
      exact (Scales.mem_bondsMeeting.1 h').elim (mem_compl.1 hbΛ.1) (mem_compl.1 hbΛ.2)
  · -- the constraint field off the domain
    refine ite_eq_right fun h' ↦ ?_
    obtain ⟨hΛ, hY⟩ := mem_inter.1 h'
    exact hoffΛ hc hY hΛ

end Label

end CoreLean.WilsonLoop

end
