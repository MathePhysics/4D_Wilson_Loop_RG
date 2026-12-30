module

public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.ChainNewBase
public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport
public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.StepGeometrySupport
public import CoreLean.WilsonLoop.Core.StepSupportSets
public import CoreLean.WilsonLoop.Core.SupportLayerData

/-!
# The first field of the chain at the new background

At the parameters one and at the pair of a continuation `U` of the new background `U_n`, the first
field `𝐇₃ = 𝓗°_n(s₃; 𝖻(𝖥^Λ[𝐔], 𝖵_𝐔))` of `def:chain-fields` is the form `𝓗_n(𝔟_Λ)` of
`prop:chain-identities`(ii) on the support `W ∪ 𝒵`, which is the first form of the arguments of
`prop:chain-real` (`Label.RChoice.IsNewBackgroundArguments`).

## Main statements

* `WalkFamilies.IsWalkSupport.subset_toTorus`: a support of the walks contains the Dirichlet domain.
* `Label.AreSmallOld.isWalkSupport_chainNewSeq`: `W ∪ 𝒵` is a support of the walks of the new
  sequence.
* `Label.RChoice.ChainHyp.exists_firstField_eq_complexAxialForm`: the first field at the new
  background, for small constants.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `prop:chain-identities`(ii), `prop:chain-real`,
  `prop:r-local-terms`(i), `def:support`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedVariational
  RetainedUnit BlockFormDirichlet RetainedGauge

variable {N : ℕ}

/-- **A support of the walks contains the Dirichlet domain** (Core, `def:walk-cubes`). -/
theorem _root_.CoreLean.WalkFamilies.IsWalkSupport.subset_toTorus {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} {n mw RW : ℕ}
    {ΩD : Set (Tor (ellT S.L S.mT))} {W : Finset (Site S.size)}
    (h : IsWalkSupport D.toSeqDom n mw RW ΩD (D.toSeqDom.ef ⁻¹' S.toTorus W)) :
    ΩD ⊆ S.toTorus W := by
  intro v hv
  obtain ⟨y, hy, hvy⟩ := Δ_cover (k := S.k) (m := S.mT) S.L_pos 0 v
  obtain ⟨x, rfl⟩ : y ∈ Set.range S.emb := by rwa [S.range_emb]
  refine Scales.mem_toTorus.2 ⟨x, ?_, hvy⟩
  have hef : D.toSeqDom.ef (x.cast D.size_eq_N0) = S.emb x :=
    (D.ef_eq_emb _).trans (congrArg S.emb (Site.cast_cast _ _ _))
  have hx := h.near_domain (x.cast D.size_eq_N0) v hv ?_
  · exact Scales.emb_mem_toTorus.1 ((iff_of_eq (congrArg (· ∈ S.toTorus W) hef)).1 hx)
  · have h1 : dist v (S.emb x) ≤ sp S.L S.k 0 / 2 := Metric.mem_closedBall.1 hvy
    have h2 := Lattices.sp_pos (k := S.k) S.L_pos 0
    have h3 : (1 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
    have h4 : sp S.L S.k 0 ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 0 := le_mul_of_one_le_left h2.le h3
    have h5 : ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 0 ≤
        2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 0) :=
      le_mul_of_one_le_left (h2.le.trans h4)
        (by linarith only [show (0 : ℝ) ≤ RW from Nat.cast_nonneg _])
    refine le_trans (le_of_eq ((congrArg (dist · v) hef).trans (dist_comm (S.emb x) v))) ?_
    exact h1.trans ((half_le_self h2.le).trans (h4.trans h5))

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **`W ∪ 𝒵` is a support of the walks of the new sequence** with the Dirichlet domain of the
supported step (Core, `def:support`, `def:chain-members`): the sites within `M a₁` of
`Ω^n_1 ⊆ Ω_1 ∪ 𝒵` lie in `W`, in `𝒵` or in `Λ_n`. -/
theorem AreSmallOld.isWalkSupport_chainNewSeq {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hn : n ≠ 0) {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) :
    IsWalkSupport (h𝒳.chainNewSeq hL).toSeqDom n mw RW (h𝒳.chainNewSeq hL).toSeqDom.collarDomain
      ((h𝒳.chainNewSeq hL).toSeqDom.ef ⁻¹' C.toTorus (ℓ.support ∪ ℓ.treatedRegion 𝒳)) := by
  rw [DomainSeq.ef_preimage_toTorus]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  refine (DomainSeq.Support.collarDomain_conditions ℓ.ord_le hM fun x y hy hxy ↦ ?_).2
  rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hy) with h | h
  · exact mem_union_left _ (ℓ.mem_support_of_dinf_le hn1 h hxy)
  · rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h hxy with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (ℓ.Ω_one_subset_support hn1
        (ℓ.toDomainSeq.Ω_anti hn1 (ℓ.Λ_subset_Ω n h')))

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The first field of the chain at the new background** (Core, `def:chain-fields` at the
parameters `(1, …, 1)`, `prop:chain-identities`(ii), in the proof of `prop:r-local-terms`(i)).  For
a block size of the walks above a cutoff `w₀`, and given `κ`, `γ` and the numbers of
`thm:background-field`, there is `c > 0` with the following property.  Let the hypotheses `ChainHyp`
of the chain hold with `B₃ε₁ ≤ c` and `C_dε₁ ≤ c`, let the families of the new sequence have the
Dirichlet domain of the supported step, and let `U` be a continuation of `U_n`.  On the bonds of
the layers in `W ∪ 𝒵` let the holomorphic averages of `U` be its averages, and `𝖥^Λ[U]` the data
`𝖵^Λ` (`AreSmallOld.exists_matchedBoxData_eq`).  Then `𝐇₃` at the pair `(U, J(U))`, with the
parameters one, is `𝓗_n(𝔟_Λ)` on `W ∪ 𝒵`. -/
theorem RChoice.ChainHyp.exists_firstField_eq_complexAxialForm (hG : G.LieInput) (R₀ : SeqDom)
    (hL₀ : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ : ℝ}
      (Kd : BackgroundFieldNumbers), 0 < κ → 0 < γ → ∃ c > 0,
    ∀ {C : CubeSystem}, C.L = R₀.L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {K : CriticalExpansionNumbers}
      {PN : PropagatorNumbers C.L K'.R₂} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)},
      ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn →
      HasSupportBackgroundField K' 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG PN Kd →
      K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG →
      K'.B₃ * ε₁ ≤ c → Kd.Cd * ε₁ ≤ c → n ≠ 0 →
      (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ C.eM →
    ∀ (hw : W.w ≤ C.eM)
      {E : ParameterFamilies newWalkSeq[hρ, hL, hw].toSeqDom 𝔫.toBoundaryParams.hG C.eM n κ},
      W.IsSupplied γ E → E.ΩD = (AreSmallOld.chainNewSeq hρ hL).toSeqDom.collarDomain →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
      {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ},
      (∀ i ∉ ℓ.chainFieldCentre P.toOperationParams ρ.treated Y, s₃ i = 1) →
    ∀ {U : GField G C.size}, SupportField.restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      (∀ c ∈ retainedLayerBonds (AreSmallOld.chainNewSeq hρ hL).toSeqDom
          (C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated)),
        ComplexData.toLayer (AreSmallOld.chainNewSeq hρ hL) (C.complexAverages U.toConfig) c =
          (Data.averages 𝔫.toBoundaryParams.hr U).toLayer (AreSmallOld.chainNewSeq hρ hL) c ∧
        (ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig).toLayer (AreSmallOld.chainNewSeq hρ hL) c =
          (ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer
            (AreSmallOld.chainNewSeq hρ hL) c) →
      AreSmallOld.firstField hρ hL 𝔫 R s z Y s₃ E (PairFrame.ofPair U.toConfig
          (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG U.toConfig)) =
        (AreSmallOld.chainNewSeq hρ hL).complexAxialForm 𝔫.toBoundaryParams.hG
          (ℓ.support ∪ ℓ.treatedRegion ρ.treated) (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
          ((ℓ.chainBoxData P.toOperationParams ρ.treated V VΛ).toLayer
            (AreSmallOld.chainNewSeq hρ hL)) := by
  obtain ⟨w₀, h₀⟩ := DomainSeq.exists_paramCubeField_eq_complexAxialForm hG R₀ hL₀
  refine ⟨w₀, fun W hW κ γ Kd hκ hγ ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h₀ W hW hκ hγ Kd.B₆_nonneg
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝔫 hL ρ hρ K' K PN ε₁ α₀ α₁ V W₀ VΛ Vn H hS hK hB₃ hCd hn hb hw E hE hEΩ R s z Y s₃ hs₃
    U hU hdata
  have hUn := H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL
  have hUu := H.isOfMinimiser.minimiserHyp_chainNewSeq_union hK hρ hL
  have hYW : ℓ.support ∪ ℓ.treatedRegion ρ.treated ⊆ ℓ.chainNewSupport ρ.treated :=
    union_subset_union_left ℓ.support_subset_supportPlus
  have hL0 : 0 < R₀.L := by omega
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := hUu.two_mul_L_le
  -- the walks and the domains
  have hwalk : IsWalkSupport (AreSmallOld.chainNewSeq hρ hL).toSeqDom n W.w (200 * R₀.L + 1) E.ΩD
      ((AreSmallOld.chainNewSeq hρ hL).toSeqDom.ef ⁻¹'
        C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated)) := by
    rw [hEΩ]
    refine AreSmallOld.isWalkSupport_chainNewSeq hρ hL hn (le_trans ?_ (hb.trans_eq (congrArg (· ^ C.eM) hCL.symm)))
    rw [hCL]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    nlinarith only [hL₀]
  have hΩW := hwalk.subset_toTorus
  have hEwide : (AreSmallOld.chainNewSeq hρ hL).toSeqDom.IsWide E.ΩD := E.isWide
  have hWwide := hEwide.mono hΩW
  have hsub {c : LBond (AreSmallOld.chainNewSeq hρ hL).toSeqDom}
      (hc : c ∈ retainedLayerBonds (AreSmallOld.chainNewSeq hρ hL).toSeqDom E.ΩD) :
      c ∈ retainedLayerBonds (AreSmallOld.chainNewSeq hρ hL).toSeqDom
        (C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated)) := ⟨hΩW hc.1, hΩW hc.2⟩
  -- the averages of `U` are the data `𝖵^n` on the support
  have hmin := H.isMinimal_restrict_chainNew hUu.toMinimiserUniquenessHyp
    hUn.toMinimiserUniquenessHyp hU
  have hav : ∀ c ∈ retainedLayerBonds (AreSmallOld.chainNewSeq hρ hL).toSeqDom
      (C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated)),
      (ρ.newData V Vn).toLayer (AreSmallOld.chainNewSeq hρ hL) c =
        (Data.averages 𝔫.toBoundaryParams.hr U).toLayer (AreSmallOld.chainNewSeq hρ hL) c := by
    intro c hc
    rw [DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData (U₀ := U) hRM hUu.hasCollar hmin.1.2
      fun _ _ ↦ rfl]
    replace hc := mem_retainedLayerBonds_ef_image_preimage_iff.2 hc
    rw [DomainSeq.ef_preimage_toTorus] at hc
    obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ :=
      (AreSmallOld.chainNewSeq hρ hL).layerBondEquiv.surjective c
    rw [DomainSeq.layerBondEquiv_apply] at hc ⊢
    have hbW := (DomainSeq.toLBond_mem_retainedLayerBonds_iff _ b hb).1 hc
    rw [Data.toLayer_toLBond, Data.toLayer_toLBond,
      Data.piecewise_apply_of_mem _ (Scales.mem_bondsWithin.2 hbW)]
  have hlayer : layerData (AreSmallOld.chainNewSeq hρ hL).toSeqDom
      (U.toConfig.cast (AreSmallOld.chainNewSeq hρ hL).size_eq_N0) =
        (Data.averages 𝔫.toBoundaryParams.hr U).toLayer (AreSmallOld.chainNewSeq hρ hL) :=
    DomainSeq.layerData_eq_toLayer_averages_of_mem_regularFields 𝔫.toBoundaryParams.hr
      𝔫.toBoundaryParams.hG hWwide hRM hUu.supportCollar hUu.a₀v_nonneg hUu.a₀v_le hmin.1.1
  -- `U` is regular on the support with `B₃ε₁`
  have hα : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg H.ε₁_pos.le
  have hreg : RetainedBaseFieldBounds (S := (AreSmallOld.chainNewSeq hρ hL).toSeqDom)
      𝔫.toBoundaryParams.hG ((AreSmallOld.chainNewSeq hρ hL).toSeqDom.ef ⁻¹'
        C.toTorus (ℓ.support ∪ ℓ.treatedRegion ρ.treated))
      (U.toConfig.cast (AreSmallOld.chainNewSeq hρ hL).size_eq_N0) (K'.B₃ * ε₁) := by
    rw [DomainSeq.ef_preimage_toTorus]
    exact RetainedSmallField.retainedBaseFieldBounds_subset
      (Set.image_mono (coe_subset.2 hYW))
      ((retainedBaseFieldBounds_iff_restrict_mem_regularFields hα U).2
        (H.restrict_mem_regularFields_of_eq_chainNewMember hK hU))
  -- the bonds off the domain have the scale `0`
  have hoff {c : LBond (AreSmallOld.chainNewSeq hρ hL).toSeqDom}
      (hc : c ∉ retainedLayerBonds (AreSmallOld.chainNewSeq hρ hL).toSeqDom E.ΩD) :
      c.scale ≠ n := by
    rw [scale_eq_zero_of_notMem_retainedLayerBonds hEwide hRM hc]
    exact hn.symm
  refine h hCL (D := AreSmallOld.chainNewSeq hρ hL) (hn := ℓ.ord_le) (fun j hj ↦ ?_) le_rfl hb hw hE
    hΩW subset_rfl hwalk hα hB₃ hreg H.Cd_mul_ε₁_nonneg hCd
    (H.isSupportBackgroundBase_chainNew hS hUu.toMinimiserUniquenessHyp
      hUn.toMinimiserUniquenessHyp hU) (fun c hc ↦ (hav c hc).trans (congrFun hlayer c).symm)
    (U' := U.toConfig) (fun μ x ↦ G.carrier_le_complexified (U μ x).2) (fun _ _ ↦ rfl) hs₃
    ⟨fun c ↦ GaugeGroup.lie_subset_lieC (DomainSeq.dataRows_mem_lie 𝔫.toBoundaryParams.hr
        (H.norm_toLayer_chainBoxData_newData_sub_one_le c)),
      (pi_norm_le_iff_of_nonneg H.Cd_mul_ε₁_nonneg).2 H.norm_dataRows_chainBoxData_newData_le⟩
    (fun c ↦ (H.norm_toLayer_chainBoxData_newData_sub_one_le c).trans_lt
      𝔫.toBoundaryParams.hr.lt_one) (fun c hc ↦ ?_) (fun c hc ↦ ?_) fun c hc ↦ ?_
  · rw [DomainSeq.toSeqDom_Ω, subset_empty.1 (((AreSmallOld.chainNewSeq hρ hL).Ω_anti hj).trans
      (AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := hρ) (hL := hL)).subset), Scales.toTorus_empty]
    rfl
  · simp only [Data.toLayer, chainBoxData_of_ne (hoff hc), RChoice.newData_of_ne (hoff hc)]
  · have hread {b : LBond (AreSmallOld.chainNewSeq hρ hL).toSeqDom}
        (hb : criticalRegularConstraintUses (AreSmallOld.chainNewSeq hρ hL).toSeqDom c b) :=
      hsub (retained_support_constraint_reads_inside
        (S := (AreSmallOld.chainNewSeq hρ hL).toSeqDom) E.ΩD hEwide hRM c b hc hb)
    rw [PairFrame.pairConfig_ofPair]
    exact retained_principal_constraint_local (S := (AreSmallOld.chainNewSeq hρ hL).toSeqDom)
      _ _ _ _ c (fun b hb ↦ (hdata b (hread hb)).2)
      fun b hb ↦ (hdata b (hread hb)).1.trans (hav b (hread hb)).symm
  · refine (AreSmallOld.firstFieldRows_apply (h𝒳 := hρ) (hL := hL) (𝔫 := 𝔫) (hw := hw) c).trans ?_
    rw [PairFrame.pairConfig_ofPair]
    have h1 : (ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig).toLayer newWalkSeq[hρ, hL, hw] c =
        ComplexData.toLayer newWalkSeq[hρ, hL, hw] (C.complexAverages U.toConfig) c :=
      matchedBoxData_apply_of_ne (hoff hc) (c.1.2.2, _) c.2.1
    rw [h1, mul_inv_cancel, Units.val_one, Logarithm.principalLog_one, smul_zero]

end Label

end CoreLean.WilsonLoop

end
