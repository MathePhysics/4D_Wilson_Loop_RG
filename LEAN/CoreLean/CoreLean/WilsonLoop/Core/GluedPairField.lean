module

public import CoreLean.WilsonLoop.Core.FirstPairFrame
public import CoreLean.WilsonLoop.Core.GluedPairArgument
public import CoreLean.WilsonLoop.Core.LabelFamilies
public import CoreLean.WilsonLoop.Core.PairFrameGauge

/-!
# The third field of a chain is defined at the glued pair — `lem:glued-admissible`(iii)

The third field of a chain is formed with the families of the sequence of the label at the glued pair, which is a regular argument in the units of the old sequence on the sites of `Y₂` in `W'` (`Core/GluedPairArgument.lean`). The domains of the sequence of the label lie in those of the
old sequence, and the walks around `W` read their pair within `M_c a₀` of `W`, hence in `W'`. So the field is defined on the cubes of `Y₂⁻` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:glued-admissible`(iii)).

## Main statements

* `Label.siteNbhd_support_subset_linkSupport`: the sites within `M a₀` of `W` lie in `W'`.
* `Label.AreSmallOld.isCubeFieldDefined_gluedPair`: **the third field is defined at a regular argument on the sites of `Y₂` in `W'`**, in every gauge.

## References

* Core `lem:glued-admissible`, `lem:argument-admissible`(ii), `def:chain-fields`, `def:support`, `prop:parameter-field`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom WalkFamilies

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The support of the walks does not change if the sequence is replaced by an equal one. -/
theorem ParameterFamilies.isWalkSupport_cast {hG : G.LieInput} {T T' : SeqDom} {m n w l : ℕ} {κ : ℝ} (h : T = T') (E : ParameterFamilies T hG m n κ) (hT : SequenceAverages.N0 T = l) (hT' : SequenceAverages.N0 T' = l) {W₀ : Finset (Site l)}
    (hW : IsWalkSupport T n w E.RW E.ΩD {x | x.cast hT ∈ W₀}) : IsWalkSupport T' n w (E.cast h).RW (E.cast h).ΩD {x | x.cast hT' ∈ W₀} := by
  subst h
  exact hW

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- The sites within `M a₀` of the support `W` lie in `W'`. -/
theorem siteNbhd_support_subset_linkSupport (ℓ : Label C n) {ρ : ℕ} (hρ : ρ ≤ C.L ^ C.eM) : siteNbhd ℓ.support ρ ⊆ ℓ.linkSupport := by
  have hside : (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).side = C.L ^ C.eM := rfl
  have h : siteNbhd ℓ.support ((C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).side * 1) ⊆ ℓ.linkSupport := CubeGrid.siteNbhd_subset_enlargeSites (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))) 1 ℓ.support
  rw [hside, mul_one] at h
  exact (siteNbhd_mono subset_rfl hρ).trans h

namespace AreSmallOld

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The third field is defined at a regular argument on the sites of `Y₂` in `W'`** (Core, `lem:glued-admissible`(iii)): the pair is regular in the units of the old sequence, and the families belong to the sequence of the label. The configuration `V` of the frame is any one which is that of the pair on the
bonds of its domain, and the gauge `k` of the frame is arbitrary. -/
theorem isCubeFieldDefined_gluedPair [CompactSpace G.carrier] [ConnectedSpace G.carrier] {K : ArgumentNumbers} (hK : K.Supplies 𝔟.hG C.L) {E : ChainFamilies h𝒳 hL 𝔟 κ} {βd t α γ₀ : ℝ} (hE : K.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM) E.labelReblock βd t α γ₀)
    (hΩD : E.label.ΩD = ℓ.supportDomain) (hroom : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    {s : (C.pi n ℓ.ord_le).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 Y₂) (Cubes.shrink 1 Y₂) s)
    {T : Finset (Site C.size)} (hT : T = (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) {q : PairOn N T} {U : SupportField G T} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : (h𝒳.chainOldSeq hL).IsRegularArgument 𝔟.hG n βd t α γ₀ univ q U A' F)
    {V : Config N C.size} (hV : EqOnBondsIn T V q.toConfig) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (ℓ.labelFieldCentre 𝒳 Y₂) s { q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₂)) V with gauge := k } (Cubes.shrink 1 Y₂) := by
  have hwalk : IsWalkSupport ℓ.toDomainSeq.toSeqDom n E.eW E.label.RW E.label.ΩD {x | x.cast ℓ.toDomainSeq.size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} := by
    rw [hΩD]
    exact ℓ.isWalkSupport_siteNbhd_support ℓ.toDomainSeq subset_rfl ℓ.walkDomain_subset_support hroom
  have hwalk₁ : IsWalkSupport (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom n E.eW E.label.RW E.label.ΩD {x | x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} := ⟨hwalk.near_domain, hwalk.near_layer⟩
  have hwalk₂ : IsWalkSupport ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).toSeqDom n E.eW E.labelReblock.RW E.labelReblock.ΩD
      {x | x.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} :=
    ParameterFamilies.isWalkSupport_cast (ℓ.toDomainSeq.toSeqDom_reblock_reblock 𝔟.eMc_le_eM E.eW_le).symm E.label (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0.symm hwalk₁
  have hwalk₃ : IsWalkSupport (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).toSeqDom n E.eW E.labelReblock.RW E.labelReblock.ΩD
      {x | x.cast (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} := ⟨hwalk₂.near_domain, hwalk₂.near_layer⟩
  have harg : ((h𝒳.chainOldSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM).IsRegularArgument 𝔟.hG n βd t α γ₀ ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₂)) q U A' F :=
    ⟨h.regular, h.eq, h.form_mem, fun x _ ↦ h.form_le x (mem_univ x), fun x _ ↦ h.grad_le x (mem_univ x), h.J_mem, h.forms, h.size⟩
  have hdvd : (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).side ∣ (C.pi n ℓ.ord_le).side := pow_dvd_pow C.L (Nat.add_le_add_right 𝔟.eMc_le_eM n)
  have hZ : (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₂)) ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := by
    refine (CubeGrid.enlargeSites_subset_of_dvd hdvd le_rfl _).trans ?_
    rw [CubeGrid.enlargeSites_unionSites]
    exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 Y₂)
  have hdef := hK.isCubeFieldDefined_frameOver_of_subset (D := (h𝒳.chainOldSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM) (D' := ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM) (hn := ℓ.ord_le) (W₀ := siteNbhd ℓ.support (C.L ^ C.eM)) 𝔟.eMc_le_eM
    (chainOldΩ_of_gt n.lt_succ_self) (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) hE hs (labelFieldCentre_subset_shrink hY) hwalk₃ (hT ▸ inter_subset_inter hZ (ℓ.siteNbhd_support_subset_linkSupport le_rfl)) harg hV
  exact ((DomainSeq.isCubeFieldDefined_cast_iff (DomainSeq.reblock_separation_eq _ _ 𝔟.eMc_le_eM E.eW_le).symm rfl (ℓ.toDomainSeq.toSeqDom_reblock_reblock _ E.eW_le).symm).1 hdef).isCubeFieldDefined_update_gauge k

end AreSmallOld

end Label

end CoreLean.WilsonLoop
