module

public import CoreLean.WilsonLoop.Core.ChainAtNewBackground
public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.FirstStepLayer
public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.SupportContinuation

/-!
# The regular centre of the third link of the chain

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) "holds for every regular
centre of the links in whose polydiscs" the averages of the members lie.  `Core/ChainCentres.lean`
has such centres for the first two links, at the pair of the new background.  Here is that of the
third link (`def:chain-pair`(v)), for the background `U^{(0)}_n` of the term.

By `exists_isCentreFor_localisedSeq` two things are needed.

* **The regular data of the link are near the averages of `U^{(0)}_n`.**  On the inner bonds they
  are the data `𝖵^{(0)}` of the label, which are these averages.  On the outer bonds they are the
  averages of the field `U_1^c` of the second centre.  This field is near `U_{1,2}`, and
  `U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})` by `lem:third-link-identity`, with a form
  of at most `B₂(C_pf α₀ + α₁)`.
* **`U^{(0)}_n` is regular near the domain.**  On `W⁺` it is in `𝔘(B₃ε₁)` by `thm:minimiser`(i).  In
  a treated component off `W⁺` it is the datum `V₀` of the layer `0`, which is regular by
  `lem:label-data-real`(i) at the new background (`Core/LabelDataRegular.lean`).

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ThirdLinkHyp.restrict_backgroundField_mem_regularFields`: the
  second point.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_bondDeviation_averages_backgroundField_le`:
  the averages of `U^{(0)}_n` and of `U_{1,2}` on the outer bonds.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_isCentreFor_thirdLink_of_plaqDev_le`: the
  centre, if the datum of the label is regular in the components.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_isCentreFor_thirdLink`: the centre, for the
  data of `def:label-data` in the components.

## Implementation notes

* **One centre for all links.**  `Z` is any centre formed at the new background as for the first two
  links (`RChoice.IsNewBackgroundCentre`), with the same radius `C_dε`, whose first field is the
  minimal configuration of the third link.
* **The components off `W⁺`.**  The domain of the link is `Y₁ ∩ (W⁺ ∪ 𝒵)`, and the minimal
  configuration of a centre is continued to a neighbourhood of it.  So the regularity of
  `U^{(0)}_n` is needed in the components too, where it is a condition on the datum `V₀` alone.
* **`lem:join-plaquettes`** is not used: a plaquette near the domain lies in `W⁺`, or in the
  interior of one component.

## References

* Core, `prop:chain-real`, `def:chain-pair`(ii), (v), `lem:third-link-identity`, `lem:gauged-bound`,
  `lem:label-data-background`, `lem:label-data-real`(i), `thm:minimiser`,
  `lem:support-continuation`, `eq:landau-bounds`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open SupportField WalkLocal

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier]

/-! ### The background is regular near the domain -/

omit [NeZero N] in
/-- **The fine plaquettes of the data of the label in a component** (Core, `lem:label-data-real`(i)
at the layer `0`): if the data `𝖵^{(0)}_X` of the recursion are regular with the constant `a`, the
datum `V₀` of the label has `|V₀(∂p) - 1| ≤ a` at the plaquettes `p` of the fine lattice in
`X^{∼-1}` with no corner in `Ω₁`, where it is that of `𝖵^{(0)}_X` (`RecoversStages`). -/
theorem IsSmallOld.RecoversStages.plaqDev_background_le {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {V W : Data G C.toScales} (hW : hX.RecoversStages hL 𝔫 V W) {a : ℝ}
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0) a)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X))
    (hΩ : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.Ω 1) : (plaqDev V.background p : ℝ) ≤ a := by
  obtain ⟨hμν, hpX⟩ := mem_plaquettesIn.1 hp
  have h := hreg.plaqDev_background_le hμν.ne (hpX.trans (componentInterior_subset X))
    fun z hz h ↦ hΩ z hz ?_
  · refine (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))).trans_le h
    obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
    rw [Data.background_apply, Data.background_apply]
    refine (hW.data_zero_eq 0 (Nat.zero_le _) (b.1, b.2.cast C.cellNum_zero.symm)
      (DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨hΩ _ h₀, hΩ _ h₁⟩) ?_).symm
    rw [Scales.mem_bondsWithin]
    exact ⟨(congrArg (· ∈ _) (C.centre_cells_zero_cast b.2)).mpr (hpX h₀),
      (congrArg (· ∈ _) (C.centre_cells_zero_cast_add_unit b.2 b.1)).mpr (hpX h₁)⟩
  · simp only [IsSmallOld.stageLocalSeq, DomainSeq.localisedSeq_Ω, IsSmallOld.stageSeq_Ω,
      stageΩ_zero, mem_inter] at h
    exact h.1

variable {P : OperationParams} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}

/-- **`U^{(0)}_n ∈ 𝔘(B₃ε₁)`** on `W⁺`, with the data `𝖵^{(0)}` (Core, `thm:minimiser`(i)). -/
theorem RChoice.ThirdLinkHyp.background_mem_regularFields
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (h𝔟 : 𝔟.IsOfMinimiser K')
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hn : n ≠ 0) (hε₁ : 0 ≤ ε₁) (hε₁a : ε₁ ≤ 𝔟.a₁v) :
    ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ∈
      regularFields ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG (K'.B₃ * ε₁) ∩
        fieldsWithData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V₀ := by
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := hW ▸ (h𝔟.minimiserHyp hK 𝔟.eMc_le_eM _ W).toMinimiserUniquenessHyp
  have h := HU.axialMinimiser_mem 𝔟.𝔱 hε₁a H₀.isRegularData
  rwa [max_eq_left hε₁, ← HU.measurableAxialMinimiser_eq, ← background_of_ord_ne_zero _ _ hn] at h

/-- **The background is regular near the domain of the third link** (Core, `def:chain-pair`(v),
`lem:support-continuation`).  Let `Y₁` contain the treated components which it meets, let the cubes
of the side `M_c` which touch `Y₁ ∩ (W⁺ ∪ 𝒵)` lie in `W⁺ ∪ 𝒵`, and let the datum `V₀` of the label
have `|V₀(∂p) - 1| ≤ η` at the fine plaquettes off `Ω₁` in `X^{∼-1}`, for the components
`X ⊆ Y₁`.  Then `U^{(0)}_n`, continued off `W⁺` by `V₀`, lies in `𝔘(6N(B₃ε₁ + η))` of the sequence
of the label on `W⁺` and these cubes.

The plaquettes there which are not in `W⁺` have a corner in a component `X`, off `Ω_n`.  It is near
`Y₁`, so that `X` meets `Y₁`, and further than `M a_n` from the complement of `X`. -/
theorem RChoice.ThirdLinkHyp.restrict_backgroundField_mem_regularFields
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (h𝔟 : 𝔟.IsOfMinimiser K')
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hn : n ≠ 0) (hε₁ : 0 < ε₁) (hε₁a : ε₁ ≤ 𝔟.a₁v)
    (hYX : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {hm : 𝔟.eMc ≤ C.mT + C.k}
    (hY : (C.grid 𝔟.eMc hm).enlargeSites 1 (Y₁ ∩ ℓ.chainNewSupport ρ.treated) ⊆
      ℓ.chainNewSupport ρ.treated) {η : ℝ} (hη : 0 ≤ η)
    (hreg : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ p ∈ plaquettesIn (ℓ.componentInterior X),
      (∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.Ω 1) → (plaqDev V₀.background p : ℝ) ≤ η) :
    restrict (ℓ.supportPlus ∪
        (C.grid 𝔟.eMc hm).enlargeSites 1 (Y₁ ∩ ℓ.chainNewSupport ρ.treated))
      (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) ∈
      regularFields ℓ.toDomainSeq (ℓ.supportPlus ∪
        (C.grid 𝔟.eMc hm).enlargeSites 1 (Y₁ ∩ ℓ.chainNewSupport ρ.treated)) 𝔟.hG
          (6 * N * (K'.B₃ * ε₁ + η)) := by
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  obtain ⟨hU, hUV⟩ := H₀.background_mem_regularFields h𝔟 hK hn hε₁.le hε₁a
  have hB : 0 < K'.B₃ * ε₁ := mul_pos (zero_lt_one.trans_le K'.one_le_B₃) hε₁
  -- the complement of `W⁺` is far from `Ω₁`
  have hfar : ∀ x ∉ ℓ.supportPlus, ∀ y ∈ ℓ.toDomainSeq.Ω 1, 10 < Blocks.dinf x y := by
    intro x hx y hy
    by_contra! h
    refine hx (hW ▸ W.mem_of_dinf_le x y hy (h.trans ?_))
    have h₁ := K'.twentyOne_mul_le_R₂
    have h₂ : 0 < C.L ^ K'.eM₁ := pow_pos C.L_pos _
    calc 10 ≤ 21 * C.L * 1 * 1 := by omega
      _ ≤ K'.R₂ * C.L ^ K'.eM₁ * C.L :=
        Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (by omega)
  rw [backgroundField_eq]
  refine restrict_extend_mem_regularFields_of_continuation subset_union_left le_rfl hfar
    (add_pos_of_pos_of_nonneg hB hη) (regularFields_mono (by linarith) hU)
    (fun b hb h₀ h₁ ↦ ?_) fun p hp hpW ↦ ?_
  · rw [← extend_background_apply_of_notMem_Ω_one hUV h₀ h₁, extend_of_mem _ _ hb]
  obtain ⟨hμν, hp⟩ := mem_plaquettesIn.1 hp
  obtain ⟨z, hz, hzW⟩ := not_subset.1 fun h ↦ hpW (mem_plaquettesIn.2 ⟨hμν, h⟩)
  have hnear : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, Blocks.dinf z y ≤ 1 := by
    intro y hy
    obtain ⟨z', hz', hzy⟩ := mem_siteNbhd.1 (plaqCorners_subset_siteNbhd (X := {z}) hμν.ne
      (mem_singleton_self z) hz hy)
    rwa [mem_singleton.1 hz', Blocks.dinf_comm] at hzy
  have hoff : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.Ω 1 := fun y hy hyΩ ↦ by
    have := hfar z hzW y hyΩ
    have := hnear y hy
    omega
  -- the corner lies in a component, off `Ω_n`
  have hzE := (mem_union.1 (hp hz)).resolve_left hzW
  obtain ⟨X, hX, hzX⟩ := mem_treatedRegion.1 ((mem_union.1 (hY hzE)).resolve_left hzW)
  have hzn : z ∉ ℓ.Ω n := fun h ↦
    hoff z hz (ℓ.toDomainSeq.Ω_anti (Nat.one_le_iff_ne_zero.2 hn) h)
  have hM : 2 * C.L ^ 𝔟.eMc < C.M * C.R n * C.L ^ n := by
    have h₁ : 2 * C.L ^ 𝔟.eMc < C.L ^ (𝔟.eMc + 2) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos C.L_pos _)
    exact h₁.trans_le ((Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))
  have hmem {x : Site C.size} (hx : Blocks.dinf z x ≤ 2 * C.L ^ 𝔟.eMc) :
      x ∈ ℓ.componentInterior X :=
    (hρ X hX).mem_componentInterior_of_dinf_lt hzX hzn (hx.trans_lt hM)
  -- the component meets `Y₁`
  obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 ((C.grid 𝔟.eMc hm).enlargeSites_subset_siteNbhd 1 _ hzE)
  rw [Scales.grid_side] at hzy
  have hyX := componentInterior_subset X (hmem (x := y) (by omega))
  refine (hreg X (mem_componentsIn.2 ⟨hX, hYX X hX ⟨y, mem_inter.2 ⟨hyX, (mem_inter.1 hy).1⟩⟩⟩) p
    (mem_plaquettesIn.2 ⟨hμν, fun x hx ↦ hmem ((hnear x hx).trans ?_)⟩) hoff).trans (by linarith)
  have := pow_pos C.L_pos 𝔟.eMc
  omega

/-! ### The data on the inner bonds -/

/-- **Off the components the data of the label are the averages of `U_n`** (Core,
`def:chain-pair`(i), the proof of `prop:chain-real`), on the bonds of the layers of the label in
`Y₁ ∩ (W⁺ ∪ 𝒵)` which are in no `X^{∼-1}`, for a continuation `U` of `U_n`: there the averages of
`U_n` are its data (`averages_eq_chainBoxData_of_notMem`), and the label and the new sequence have
the same layers. -/
theorem RChoice.ChainHyp.averages_eq_label_of_notMem_componentInterior
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hYX : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport ρ.treated))
    (h : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) :
    Data.averages 𝔟.hr U i b.1 b.2 = V₀ i b.1 b.2 := by
  obtain ⟨hold, hnew, hΛ, hplus⟩ := hρ.mem_layerBonds_of_notMem_componentInterior hL hYX hb hbY h
  rw [Data.averages_apply_of_le _ _ hi, H.averages_eq_chainBoxData_of_notMem hK hU hi hnew
      (Scales.bondsWithin_mono inter_subset_right hbY) fun h ↦ hΛ (mem_chainBoxBonds.1 h).2,
    chainBoxData_of_notMem hi hΛ, H₀.data_eq i hi b hb hold hplus]

/-- **On the inner bonds the data of the third link are the data of the label** (Core, the proof of
`prop:chain-real`), at a centre whose field continues `U_n`, if the field of the label and the data
in the components are `V₀` on their bonds, by `averages_eq_label_of_notMem_componentInterior`.
It is `ThirdLinkHyp.pairLabelData_eq` for the data with values in `G`. -/
theorem RChoice.ChainHyp.realLabelData_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hYX : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {Z : ℓ.ChainCentre G}
    (hZ : restrict (ℓ.chainNewSupport ρ.treated) Z.base = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hF : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn ρ.treated Y₁) 1) →
        Z.oldField i b.1 b.2 = V₀ i b.1 b.2)
    (hlabel : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → Z.labelData X i b.1 b.2 = V₀ i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport ρ.treated)) :
    Z.realLabelData P ρ.treated 𝔟.hr Y₁ i b.1 b.2 = V₀ i b.1 b.2 :=
  hρ.gluedLabelData_eq (hi := hi) (hF i hi b hb) (fun X hX ↦ hlabel X hX i hi b hb)
    (H.averages_eq_label_of_notMem_componentInterior H₀ hK hYX hZ hb hbY)

/-! ### The data on the outer bonds -/

/-- **The bound of `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`** (Core, `lem:third-link-identity` with
`eq:landau-bounds`): the form of the third link, about a continuation of `U_{1,2}`, has its values
in `𝔤` and is at most `B₂(C_pf α₀ + α₁)` in the units of the layers of the label. -/
theorem RChoice.ChainHyp.thirdLinkForm_bounds
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) {PN : PropagatorNumbers C.L K'.R₂}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hN : K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K) {U : GField G C.size}
    (hU : restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀) (μ : Fin 4) (x : Site C.size) :
    ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅ μ x ∈ G.lie ∧
      vectorBlockSpacing ℓ.toDomainSeq.toSeqDom (x.cast ℓ.toDomainSeq.size_eq_N0) *
        ‖ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅ μ x‖ ≤ K.B₂ * (K.Cpf * α₀ + α₁) := by
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_support ℓ
  have hX := H.isExpansionSetting_background (PN := PN) H₀ hα₀ hα₁ hn hK hN.c₄'_le hW hU
  rw [thirdLinkForm, ← hW]
  exact hN.hasCriticalExpansion.expansionFormOn_bounds hN.isMoveSmall hN.isPos.Cpf_nonneg
    hN.isPos.B₂_nonneg hX μ x

/-- **On the outer bonds of the third link the averages of `U^{(0)}_n` are near those of `U_{1,2}`**
(Core, `lem:third-link-identity`, `lem:gauged-bound`, `def:chain-pair`(v)): there are `c > 0` and
`A ≥ 1`, depending on `G`, `r_G` and `L` only, such that for `B₃ε₁ ≤ c`, `α₀ ≤ c` and
`B₂(C_pf α₀ + α₁) ≤ t ≤ c` they are within `A t`, at the bonds of the sequence of the label
localised to `Y₁` which are not bonds of the label and whose blocks lie in `Y₁`. -/
theorem RChoice.ChainHyp.exists_bondDeviation_averages_backgroundField_le {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) {PN : PropagatorNumbers C.L K'.R₂},
      0 < α₀ → 0 ≤ α₁ → n ≠ 0 → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → α₀ ≤ c →
      ∀ {t : ℝ}, K.B₂ * (K.Cpf * α₀ + α₁) ≤ t → t ≤ c → ∀ {Y₁ : Finset (Site C.size)},
      (∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ∀ {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)},
      b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds j hj → b ∉ ℓ.toDomainSeq.layerBonds j hj →
      C.bondCells hj b ⊆ Y₁ →
      bondDeviation (Data.averages 𝔟.hr (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) j)
        (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j) b ≤ ENNReal.ofReal (A * t) := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c, A, hc, hA, hdev⟩ := DomainSeq.exists_bondDeviation_averages_gaugedMove_le hr hG L
  refine ⟨c, A, hc, hA, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ Vn} H H₀ {PN}
    hα₀ hα₁ hn hK hN h𝔱 hα₀c {t} ht htc {Y₁} hYX {j hj b} hb hbD hbY ↦ ?_⟩
  subst h𝔟
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := H.isOfMinimiser.minimiserHyp hK 𝔟.eMc_le_eM _ W
  obtain ⟨hbW, hbΩ⟩ := DomainSeq.bondCells_subset_of_notMem_layerBonds HU.two_mul_L_le
    ℓ.hasCollar_supportPlus (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbD
  have hb₃ := hρ.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb hbD hbY
  have hU : restrict ℓ.supportPlus (hρ.chainCutField 𝔟 hL V W₀) = hρ.chainCutMember 𝔟 hL V W₀ :=
    AreSmallOld.restrict_chainCutField
  have hbounds := H.thirdLinkForm_bounds H₀ hα₀ hα₁ hn hK hN hU
  have ht₀ : 0 ≤ t := (mul_nonneg hN.isPos.B₂_nonneg
    (add_nonneg (mul_nonneg hN.isPos.Cpf_nonneg hα₀.le) hα₁)).trans ht
  refine hdev hCL (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega) HU.two_mul_L_le
    ℓ.hasCollar_supportPlus hα₀.le hα₀c (hU ▸ H.chainCutMember_mem_label)
    (by rw [backgroundField_eq, restrict_extend]; exact H₀.background_mem) ht₀ htc
    (A := ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅)
    (fun μ x ↦ G.lie_subset_lieC (hbounds μ x).1) (fun μ x ↦ (hbounds μ x).2.trans ht) hbW hbΩ
    fun b' hb' ↦ ?_
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb'
  rw [← H.background_eq_gaugedMove H₀ hα₀ hα₁ hn hK hN h𝔱 hU
    (bondsIn_mono hbW hb') (.inr (mem_compl.1 (hb₃ h₀))) (.inr (mem_compl.1 (hb₃ h₁)))]
  exact congrArg _ (extend_of_mem _ _ (bondsIn_mono hbW hb'))

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The blocks of the outer bonds of the third link lie well inside `Y₂`** (Core,
`def:chain-pair`): they lie in the support of the second configuration, and in the domain of their
layer of the outer part of the cut sequence localised to `Y₂`.  Outside `𝒲₃` the domains of the
label lie in those of the cut sequence (`AreSmallOld.mem_chainCutΩ_iff`). -/
theorem HasChainCollars.bondCells_subset_outerSeqOn (hY : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y)
    (hY₁₂ : Y₁ ⊆ Y₂)
    (hYX : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds j hj)
    (hbD : b ∉ ℓ.toDomainSeq.layerBonds j hj) (hbY : C.bondCells hj b ⊆ Y₁) :
    C.bondCells hj b ⊆ Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) ∧
      C.bondCells hj b ⊆ (hρ.outerSeqOn 𝔟 hL Y₂).Ω j := by
  have hjn : j ≤ n :=
    DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := by
    have : C.L ^ 1 ≤ C.L ^ C.eM :=
      Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
    rw [pow_one] at this
    omega
  obtain ⟨hbW, hbΩ⟩ := DomainSeq.bondCells_subset_of_notMem_layerBonds hRM
    ℓ.hasCollar_supportPlus (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbD
  have hb₃ := hρ.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb hbD hbY
  have hbO : C.bondCells hj b ⊆ ℓ.chainOuterRegion P ρ.treated :=
    hb₃.trans (compl_subset_compl.2 (chainNbhd_mono (by norm_num)))
  refine ⟨subset_inter (hbY.trans hY₁₂) (subset_inter hbO hbW), fun x hx ↦ ?_⟩
  rw [AreSmallOld.outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter,
    hρ.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ (hbO hx), AreSmallOld.chainCutSeq_Ω]
  refine ⟨(hρ.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (.inr (mem_compl.1 (hb₃ hx))) j).2
    (hρ.Ω_subset_chainOldΩ j (hbΩ hx)), hY.mem_minimalDomain (by omega)
      (hbY (C.centre_mem_bondCells_left hj b))
        ((C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans ?_) hjn⟩
  have := Nat.pow_le_pow_right C.L_pos hjn
  omega

/-! ### The centre -/

/-- **The third link is a regular centre for `U^{(0)}_n`** (Core, `def:chain-pair`(v),
`prop:chain-real`), if the data of the label in the components are regular.  There are `c > 0` and
`A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let (H1)–(H3) and the
hypotheses of `lem:third-link-identity` hold, with the theorems at numbers with `B₃a^v_1 ≤ c` and
`15 N ≤ C'_d`, let the domains be those of `def:chain-pair` with their layers, `Y ⊂ W⁺ ∪ 𝒵`, and let
`Z` be formed at the new background with the radius `C_dε`.  Let the field of the label and its data
in the components `X ⊆ Y₁` be `V₀`, and `|V₀(∂p) - 1| ≤ η` at the fine plaquettes of `X^{∼-1}` off
`Ω₁`.  If
`A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + η) ≤ ε` and `C'_dε ≤ a^v_1`,
the third link of `Z` is a centre for `U^{(0)}_n`, whose averages are regular with
`12 N L²(B₃ε₁ + η)`, and its data are regular with `ε`.

For the data of the label at the new background see `exists_isCentreFor_thirdLink`. -/
theorem RChoice.ChainHyp.exists_isCentreFor_thirdLink_of_plaqDev_le {r : ℝ} (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) {PN : PropagatorNumbers C.L K'.R₂},
      0 < α₀ → 0 ≤ α₁ → n ≠ 0 → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * 𝔟.a₁v ≤ c → 15 * N ≤ Kd.Cd' →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}, ℓ.IsChainDomains 𝔟 ρ.treated Y₁ Y₂ Y₃ Y →
      Y ⊆ ℓ.chainNewSupport ρ.treated → ∀ {ε η : ℝ}, 0 ≤ η →
      A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ + K.B₂ * (K.Cpf * α₀ + α₁) + η) ≤ ε →
      Kd.Cd' * ε ≤ 𝔟.a₁v →
      ∀ {Z : ℓ.ChainCentre G}, ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z →
      Z.field₁ = (axialMinimiser 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG
        (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
          (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).data).extend
            (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) →
      (∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn ρ.treated Y₁) 1) →
          Z.oldField i b.1 b.2 = V₀ i b.1 b.2) →
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          Z.labelData X i b.1 b.2 = V₀ i b.1 b.2) →
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ p ∈ plaquettesIn (ℓ.componentInterior X),
        (∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∉ ℓ.Ω 1) → (plaqDev V₀.background p : ℝ) ≤ η) →
      (ℓ.labelSeqOn 𝔟 Y₁).IsCentreFor 𝔟.hr 𝔟.hG (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z) (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀)
          (2 * ((L : ℝ) ^ 2 * (6 * N * (K'.B₃ * ε₁ + η)))) ∧
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.chainNewSupport ρ.treated)
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).data ε := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c₀, A₀, hc₀, hA₀, hcentre⟩ := exists_isCentreFor_localisedSeq (G := G) hr L
  obtain ⟨c₁, A₁, hc₁, hA₁, hlinks⟩ := exists_isCentreFor_firstLink_secondLink (G := G) hr L
  obtain ⟨c₂, A₂, hc₂, hA₂, hdata⟩ :=
    exists_deviationOnLayersLe_firstLink_secondLink (G := G) hr L
  obtain ⟨c₃, A₃, hc₃, hA₃, hfield⟩ := DomainSeq.exists_bondDeviation_averages_field_le hr hG L
  obtain ⟨c₄, A₄, hc₄, hA₄, hbg⟩ :=
    exists_bondDeviation_averages_backgroundField_le (G := G) hr L
  -- the factor
  obtain ⟨A, hA₁A, h₂A, hA⟩ : ∃ A : ℝ, A₁ ≤ A ∧ 2 * A₂ ≤ A ∧
      A₀ * (6 * N + (A₃ * (2 * A₂) + A₄)) ≤ A :=
    ⟨A₁ + 2 * A₂ + A₀ * (6 * N + (A₃ * (2 * A₂) + A₄)), by
      have : 0 ≤ A₀ * (6 * N + (A₃ * (2 * A₂) + A₄)) := by positivity
      linarith, by
      have : 0 ≤ A₀ * (6 * N + (A₃ * (2 * A₂) + A₄)) := by positivity
      linarith, by linarith⟩
  refine ⟨min (min c₀ c₁) (min (min c₂ c₃) (min c₄ (1 / 2))), A, by positivity, hA₁.trans hA₁A, ?_⟩
  intro C hCL n ℓ P 𝔟 h𝔟 hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ Vn H H₀ PN hα₀ hα₁ hn hK hN hS h𝔱 hBc
    hCd Y₁ Y₂ Y₃ Y hD hYW ε η hη hAε hε Z hZ hZ₁ hF hlabel hreg
  subst h𝔟
  have hY := hD.toHasChainCollars
  have hO := H.isOfMinimiser
  simp only [le_min_iff] at hBc
  obtain ⟨⟨hBc₀, hBc₁⟩, ⟨hBc₂, hBc₃⟩, hBc₄, hBc₅⟩ := hBc
  -- the numbers: every summand is at most the sum `s`, and `A s ≤ ε ≤ B₃a^v_1`
  have hB₆ := Kd.B₆_nonneg
  have hB₃₁ : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg H.ε₁_pos.le
  obtain ⟨T, hT⟩ : ∃ T, T = Kd.B₆ * (Kd.Cd * ε₁) := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := hT ▸ mul_nonneg hB₆ H.Cd_mul_ε₁_nonneg
  obtain ⟨t, ht⟩ : ∃ t, t = K.B₂ * (K.Cpf * α₀ + α₁) := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := ht ▸ mul_nonneg hN.isPos.B₂_nonneg
    (add_nonneg (mul_nonneg hN.isPos.Cpf_nonneg hα₀.le) hα₁)
  have hBT₀ : 0 ≤ (1 + Kd.B₆) * T := mul_nonneg (by linarith) hT₀
  have hBBT₀ : 0 ≤ Kd.B₆ * ((1 + Kd.B₆) * T) := mul_nonneg hB₆ hBT₀
  obtain ⟨s, hs⟩ : ∃ s, s = K'.B₃ * ε₁ + (1 + Kd.B₆) * T + Kd.B₆ * ((1 + Kd.B₆) * T) + α₀ + t + η :=
    ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by linarith
  have hA₀' : 0 ≤ A := by linarith
  have hsε : A * s ≤ ε := by
    refine le_of_eq_of_le ?_ hAε
    rw [hs, hT, ht]
    ring
  have hle {k x : ℝ} (hk : 0 ≤ k) (hkA : k ≤ A) (hx : x ≤ s) : k * x ≤ ε :=
    ((mul_le_mul_of_nonneg_left hx hk).trans (mul_le_mul_of_nonneg_right hkA hs₀)).trans hsε
  have hle₁ {x : ℝ} (hx : x ≤ s) : x ≤ ε := by
    have h := hle zero_le_one (by linarith) hx
    rwa [one_mul] at h
  have hε₀ : 0 ≤ ε := hB₃₁.trans (hle₁ (by linarith))
  have hεa : ε ≤ K'.B₃ * 𝔟.a₁v :=
    (Kd.le_of_Cd'_mul_le hε₀ hε).trans (le_mul_of_one_le_left
      (H.ε₁_pos.le.trans H.ε₁_le_a₁v) K'.one_le_B₃)
  have hεa₀ : 30 * N * K'.B₃ * ε ≤ 𝔟.a₀v :=
    hO.a₀v_eq ▸ K'.thirty_mul_B₃_mul_le_a₀v hCd hε₀ (hO.a₁v_eq ▸ hε)
  have hδ₀ : 0 ≤ A₂ * ((1 + Kd.B₆) * T) := mul_nonneg (by linarith) hBT₀
  have hδε : A₂ * ((1 + Kd.B₆) * T) ≤ ε := hle (by linarith) (by linarith) (by linarith)
  have ht₂ : 0 ≤ 2 * A₂ * (Kd.B₆ * ((1 + Kd.B₆) * T)) := mul_nonneg (by linarith) hBBT₀
  have ht₂ε : 2 * A₂ * (Kd.B₆ * ((1 + Kd.B₆) * T)) ≤ ε :=
    hle (by linarith) h₂A (by linarith)
  -- the first two links, and the deviation of the second one
  obtain ⟨hfirst, hsecond⟩ := hlinks hCL rfl H hK hS h𝔱 hBc₁ hCd hD.isUnion₂ hD.isUnion₃ hY hYW
    (ε := ε) (by
      refine le_of_eq_of_le ?_ (hle (by linarith) hA₁A
        (by linarith : K'.B₃ * ε₁ + (1 + Kd.B₆) * T ≤ s))
      rw [hT]
      ring) hε hZ
  have hdev₂ := (hdata hCL rfl H hK hS h𝔱 hBc₂ hD.isUnion₂ hD.isUnion₃ hY.second hT.ge
    (hδε.trans (hεa.trans hBc₂)) hZ).2 hfirst
  have HY₂ := hO.minimiserHyp_outerSeqOn hK hρ hL hD.isUnion₂
  have hmin := H.restrict_chainCutField_eq_axialMinimiser hK hD.isUnion₂ hsecond.nonneg hsecond.le
    hsecond.isRegularData
  rw [h𝔱] at hmin
  -- the domain of the third link
  have hY₁ : (C.grid (𝔟.eMc + 1) (by
      have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)).IsUnion Y₁ :=
    hD.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_right _ _))
  have HY₁ := hO.minimiserHyp_labelSeqOn_chainNewSupport hK hρ hL hY₁
  have hdev : (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).data.DeviationOnLayersLe (ℓ.labelSeqOn 𝔟 Y₁)
      (Y₁ ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀))
        (A₃ * (2 * A₂ * (Kd.B₆ * ((1 + Kd.B₆) * T))) + A₄ * t) := by
    refine DomainSeq.realLinkData_deviationOnLayersLe (fun j hj b hb hbW hbD ↦ ?_)
      fun j hj b hb hbW hbD ↦ ?_
    · -- the inner bonds
      have hU := H₀.background_mem_regularFields hO hK hn H.ε₁_pos.le H.ε₁_le_a₁v
      obtain ⟨W, hW⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ
      rw [H.realLabelData_eq H₀ hK hD.unionSites_subset hZ.restrict_base hF hlabel hbD hbW,
        backgroundField_eq, DomainSeq.averages_extend_background_of_mem_layerBonds hU.2
          ℓ.hasCollar_supportPlus (hO.minimiserHyp hK 𝔟.eMc_le_eM _ W).two_mul_L_le hbD]
    · -- the outer bonds
      have hbW' := Scales.mem_bondsWithin.1 hbW
      have hbY := (HY₁.containsLayerBlocks j hj b hb hbW'.1 hbW'.2).trans inter_subset_left
      obtain ⟨hcW, hcΩ⟩ := hY.bondCells_subset_outerSeqOn (hρ := hρ) (hL := hL) hD.subset₁₂
        hD.unionSites_subset hb hbD hbY
      have h₂ := hfield hCL (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)
        HY₂.toMinimiserUniquenessHyp HY₂.hasCollar K'.B₃_nonneg hBc₃ hmin hsecond
        (hZ.bound_eq.symm ▸ hB₆ : 0 ≤ Z.bound) hδ₀ (hδε.trans (hεa.trans hBc₅)) hdev₂
        (t := 2 * A₂ * (Kd.B₆ * ((1 + Kd.B₆) * T)))
        (le_of_eq (by change Z.bound * _ = _; rw [hZ.bound_eq]; ring)) (ht₂ε.trans (hεa.trans hBc₃))
        hcW hcΩ
      have h₁ := hbg hCL rfl H H₀ hα₀ hα₁ hn hK hN h𝔱 ((hle₁ (by linarith)).trans (hεa.trans hBc₄))
        ht.ge ((hle₁ (by linarith)).trans (hεa.trans hBc₄)) hD.unionSites_subset hb hbD hbY
      rw [bondDeviation_comm] at h₁
      rw [ENNReal.ofReal_add (mul_nonneg (by linarith) ht₂) (mul_nonneg (by linarith) ht₀)]
      exact (bondDeviation_le_add _ (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j) _ _).trans
        (add_le_add h₂ h₁)
  -- the background is regular near the domain, for a support of the new sequence
  obtain ⟨W, hW⟩ := hO.exists_support_chainNewSeq_eq_chainNewSupport hρ hL
  have hm : 𝔟.eMc ≤ C.mT + C.k := by
    have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega
  have hnbhd : (C.grid 𝔟.eMc hm).enlargeSites 1 (Y₁ ∩ ℓ.chainNewSupport ρ.treated) ⊆
      ℓ.chainNewSupport ρ.treated :=
    (CubeGrid.enlargeSites_mono _ 1 inter_subset_left).trans (hY.enlargeSites_subset.trans hYW)
  have hregF := H₀.restrict_backgroundField_mem_regularFields hO hK hn H.ε₁_pos H.ε₁_le_a₁v
    hD.unionSites_subset hnbhd hη hreg
  obtain ⟨W', hW'⟩ : ∃ W' : ℓ.toDomainSeq.Support K'.eM₁ hO.eM₁_le K'.R₂,
      W'.sites = ℓ.chainNewSupport ρ.treated :=
    ⟨W.ofΩOneSubset ((hρ.Ω_subset_chainOldΩ 1).trans (Label.chainOldΩ_subset_chainNewΩ 1)), hW⟩
  rw [← hW'] at hdev hZ₁ hregF ⊢
  refine hcentre hCL rfl hO hK hS (D₀ := ℓ.toDomainSeq) W' 𝔟.eMc_le_eM ℓ.ord_le hY₁ hε₀
    (hεa.trans hBc₀) hε hεa₀ le_rfl subset_union_right (by positivity)
    (add_nonneg (mul_nonneg (by linarith) ht₂) (mul_nonneg (by linarith) ht₀)) ?_ hregF hdev hZ₁
    hZ.radius_eq hZ.bound_eq
  -- the size
  refine le_trans ?_ (hle (by positivity) hA le_rfl)
  rw [mul_assoc A₀ _ s]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have e₁ : 6 * N * (K'.B₃ * ε₁ + η) ≤ 6 * N * s :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e₂ : A₃ * (2 * A₂) * (Kd.B₆ * ((1 + Kd.B₆) * T)) ≤ A₃ * (2 * A₂) * s :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e₃ : A₄ * t ≤ A₄ * s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **The third link is a regular centre for `U^{(0)}_n` at the new background** (Core,
`def:chain-pair`(v), `prop:chain-real`): `exists_isCentreFor_thirdLink_of_plaqDev_le` for the data
of `def:label-data` in the components.  There are `c > 0` and `A, A' ≥ 1`, depending on `G`, `r_G`
and `L` only, with the following property.  Let the hypotheses of `exists_chainConfig_eq` hold:
(H1)–(H3) and those of `lem:third-link-identity`, the numbers of the chain and of the operation, the
domains of `def:chain-pair`, here with their layers and `Y ⊂ W⁺ ∪ 𝒵`, and in the components `X ⊆ Y₁`
those of `lem:label-data-background`, with `Π^Θ_X ≠ 0`.  Let `Z` be formed at the new background
with the radius `C_dε`, and with the data of `def:label-data` in the components.  If
`A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + 2B₃a_⋆ + 4δ'_h) ≤ ε`, for the order `h` of
the operation, and `C'_dε ≤ a^v_1`, the third link of `Z` is a centre for `U^{(0)}_n`, whose
averages are regular with `12 N L²(B₃ε₁ + A'(2B₃a_⋆ + 4δ'_h))`, and its data are regular with `ε`.

* **The numbers.**  `ε₁`, `α₀`, `α₁`, `a_⋆` and `δ'_h` are chosen after `C'_d`, so that
  `ε = a^v_1/C'_d` is possible (`MinimiserConstants.IsChainNumbers.exists_le`).
* **The gauge.**  `V₀` is any field with these hypotheses.  Where the chain is formed at the
  transformed fields, the theorem is used for `V₀.gauge v`.
* **The isometry** `R X` is one for each component; a constant family gives the statement with one.
-/
theorem RChoice.ChainHyp.exists_isCentreFor_thirdLink {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A A' : ℝ, 0 < c ∧ 1 ≤ A ∧ 1 ≤ A' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁ V W₀ V₀), 0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd K c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      -- the domains
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ Y → Y ⊆ ℓ.chainNewSupport ρ.treated →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        K.B₂ * (K.Cpf * α₀ + α₁) + (K'.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n))) ≤ ε →
      Kd.Cd' * ε ≤ 𝔫.cubeTest.a₁v →
      -- the centre
      ∀ {Z : ℓ.ChainCentre G},
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z →
      Z.field₁ = (axialMinimiser 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data).extend
              (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) →
      -- the fields of the term in the components
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
        ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 =
              V n b.1 b.2) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 (R X) s V₀ Z.oldField (Θ X)
          (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages Z.base.toConfig n))) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 V₀ Z.oldField
          (C.complexAverages Z.base.toConfig n)
          (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages Z.base.toConfig n)) (ZX X)) →
      Z.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁)
        (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 ZX →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z)
        (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) (2 * ((L : ℝ) ^ 2 * (6 * N * (K'.B₃ * ε₁ +
          A' * (K'.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n)))))) ∧
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated)
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data ε := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, 1, one_pos, le_rfl, le_rfl, fun {_} _ {_ _ _ 𝔫} ↦ absurd 𝔫.cubeTest.hG hG⟩
  obtain ⟨c₁, A₁, hc₁, hA₁, hcentre⟩ :=
    exists_isCentreFor_thirdLink_of_plaqDev_le (G := G) hr L
  obtain ⟨c₂, A₂, hc₂, hA₂, hlabel⟩ := IsSmallOld.exists_isRegularData_realLabelData hr hG L
  obtain ⟨c₃, hc₃, havg⟩ := exists_complexAverages_eq_stageData (G := G) hr L
  refine ⟨min c₁ (min c₂ c₃), A₁ * A₂, A₂, by positivity, one_le_mul_of_one_le_of_one_le hA₁ hA₂,
    hA₂, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ VΛ Vn eMc H H₀ hα₀ hα₁ hn PN hN hCd hO
    Y₁ Y₂ Y₃ Y hD hYW ε hAε hε Z hZ hZ₁ R s z Θ ZX hV hDX hZX hZl
  subst h𝔫 hCL
  have hK := hO.minimiserSetting.isMinimalOrbit
  have h𝔱 := hO.usesMeanTransports
  have hBc := hN.B₃_mul_a₁v_le
  rw [← H.isOfMinimiser.a₁v_eq] at hBc
  simp only [le_min_iff] at hBc
  -- the numbers
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K'.B₃_nonneg
  have ha : 0 ≤ 2 * P.aStar := by have := P.aStar_pos; linarith
  have hδ : 0 ≤ 4 * P.δ' (P.oldOrder n) := by have := P.δ'_pos (P.oldOrder n); linarith
  obtain ⟨w, hw⟩ : ∃ w, w = K'.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n) := ⟨_, rfl⟩
  have hBa : 0 ≤ K'.B₃ * (2 * P.aStar) := mul_nonneg hB₃ ha
  have hw₀ : 0 ≤ w := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
      K.B₂ * (K.Cpf * α₀ + α₁) := ⟨_, rfl⟩
  have hx₀ : 0 ≤ x := by
    have := H.ε₁_pos
    have := hN.isPos.B₂_nonneg
    have := hN.isPos.Cpf_nonneg
    have := zero_le_one.trans Kd.one_le_Cd
    rw [hx]
    positivity
  rw [← hx, ← hw] at hAε
  have hxw : A₁ * (x + A₂ * w) ≤ ε := by
    refine le_trans ?_ hAε
    rw [show A₁ * A₂ * (x + w) = A₁ * (A₂ * x + A₂ * w) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left hx₀ hA₂) _)
      (by linarith)
  have hwε : w ≤ ε := (le_add_of_nonneg_left hx₀).trans ((le_mul_of_one_le_left
    (add_nonneg hx₀ hw₀) (one_le_mul_of_one_le_of_one_le hA₁ hA₂)).trans hAε)
  have hεa := Kd.le_of_Cd'_mul_le (hw₀.trans hwε) hε
  have hεB : ε ≤ K'.B₃ * 𝔫.cubeTest.a₁v :=
    hεa.trans (le_mul_of_one_le_left ((hw₀.trans hwε).trans hεa) K'.one_le_B₃)
  have hεc : ε ≤ c₂ := hεB.trans hBc.2.1
  have hac : 2 * P.aStar ≤ K'.a₁v :=
    ((le_mul_of_one_le_left ha K'.one_le_B₃).trans (by linarith)).trans
      (hεa.trans_eq H.isOfMinimiser.a₁v_eq)
  have hε₁c : K'.B₃ * ε₁ ≤ c₃ := (mul_le_mul_of_nonneg_left H.ε₁_le_a₁v hB₃).trans hBc.2.2
  -- the recursion gives the data of the stages in the components
  have hrec (X) (hX : X ∈ ℓ.componentsIn ρ.treated Y₁) :
      (hρ X (mem_componentsIn.1 hX).1).RecoversStages hL 𝔫 V₀ (ZX X).data :=
    MinimiserConstants.IsStageFieldConstant.recoversStages _ hL hN.isStageFieldConstant hO
      (havg rfl rfl H hK hε₁c hZ.restrict_base (mem_componentsIn.1 hX).1 (hV X hX)) (hDX X hX)
        (hZX X hX)
  rw [← hw]
  refine hcentre rfl rfl H H₀ hα₀ hα₁ hn hK hN.toIsExpansionNumbers hN.hasSupportBackgroundField h𝔱
    hBc.1 hCd hD hYW (η := A₂ * w) (mul_nonneg (by linarith) hw₀) (hx ▸ hxw) hε hZ hZ₁
    (hρ.oldField_eq_of_labelDataHyp hDX) (fun X hX i hi b hb hbX ↦ ?_) fun X hX p hp hpΩ ↦ ?_
  · rw [hZl X hX, (hZX X hX).coord_eq, (hrec X hX).data_zero_eq i hi b hb hbX]
  · exact (hrec X hX).plaqDev_background_le (hw ▸ hlabel hO.minimiserSetting hO.κs_pos hO.κs_le hac
      (by linarith) (by linarith) (hDX X hX).operationGaugeProduct_ne_zero
        (hrec X hX) (P.oldOrder_le n)) hp hpΩ

end CoreLean.WilsonLoop.Label
