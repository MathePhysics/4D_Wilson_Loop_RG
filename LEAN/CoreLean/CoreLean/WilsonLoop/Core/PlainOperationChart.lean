module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.PlainOperationCut

/-!
# The three comparison charts over the reference averages

Core, `lem:chain-far`, the links as moved minimisers. The centres here
are the minimal configurations for the averages of the gauge field of
the base. On the third link one first removes the interiors of the
components. The support of each chart includes the intersection with
the support of the link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Lattices WalkFamilies
open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers}

/-- A chart at the reference averages, with the continuation by the identity
of their axial minimiser. All pairs of rows use the same comparison map. -/
def DomainSeq.HasPlainChart {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : Finset (Site S.size)) (U : GField G S.size) (a₀ a₁ a ρ B δ M M' s : ℝ) : Prop :=
  let V := Data.averages hr U
  let F := (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀ a₁ V).extend 1
  let Z : MinimiserCentre G S := ⟨V, F, ρ, B⟩
  IsRegularData hr D W V a ∧ D.IsRegularCentre hr hG W a₀ a₁ Z ∧
    ∃ H w, IsComparisonMap D W
      ((axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀ a₁ Z.data).extend 1)
      δ M M' s (fun b ↦ D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (Z.data.toLayer D) b)) H w

/-- The three supports of the comparison, with a first domain on any
subdivision by cubes of side divisible by `L M_c`. -/
theorem BoundaryParams.IsOfMinimiser.plainOperationSupports
    (h : 𝔟.IsOfMinimiser K) {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) (J : ℓ.ChainDomains) {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion J.Y₁) :
    let Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
    let Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
    let Y₁ := ℓ.plainCut 𝒳 J.Y₁
    (∃ W : (h𝒳.newSeqOn 𝔟 hL Y₃).Support K.eM₁ h.eM₁_le K.R₂,
      W.sites = Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) ∧
    (∃ W : (h𝒳.outerSeqOn 𝔟 hL Y₂).Support K.eM₁ h.eM₁_le K.R₂,
      W.sites = Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∧
    ∃ W : (ℓ.labelSeqOn 𝔟 Y₁).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y₁ ∩ ℓ.linkSupport := by
  intro Y₃ Y₂ Y₁
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  obtain ⟨W₃, hW₃⟩ : ∃ W₃ : (h𝒳.chainNewSeq hL).Support K.eM₁ h.eM₁_le K.R₂, W₃.sites = ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 :=
    ⟨h𝒳.chainNewUnionSupport hL h.eM₁_le_eM (h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) W, congrArg (· ∪ ℓ.treatedRegion 𝒳) hW⟩
  have hM : 0 < 𝔟.M₁ := h.M₁_eq.symm ▸ K.M₁_pos
  have h₁ := h.eM₁_le_eMc.trans (Nat.le_succ _)
  have hcut : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁ :=
    Label.plainCut_isUnion (Scales.grid_side_dvd _ _ (by have := 𝔟.eMc_add_two_le; omega)) hY
  let W₂ := h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le hM h.eM₁_le_eM
    h.R₂_mul_M₁_le W
  exact ⟨⟨W₃.localisedInter (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites J.Y₃))
      h₁ hM h.R₂_mul_M₁_le, congrArg (Y₃ ∩ ·) hW₃⟩,
    ⟨W₂.localisedInter (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites J.Y₂))
      h₁ hM h.R₂_mul_M₁_le, congrArg (fun A ↦ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ A)) hW⟩,
    ⟨W.localisedInter hcut h₁ hM h.R₂_mul_M₁_le, congrArg (Y₁ ∩ ·) hW⟩⟩

/-- The comparison polydiscs of the first, second and cut third link
with one set of numbers. The three reference fields are the clauses of
`def:chain-base`(i). Only regularity of the restrictions is needed.
The numbers are chosen before the cube system, hence uniformly in the
lattice. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainOperationCharts [ConnectedSpace G.carrier]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ M M' ϱ c : ℝ, 0 < δ ∧ 0 ≤ M ∧ 0 ≤ M' ∧ 0 < c ∧
    ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
    ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
    letI 𝔟 := 𝔫.toBoundaryParams
    ∀ {t a s : ℝ}, 0 ≤ t → 2 * ((C.L : ℝ) ^ 2 * t) ≤ a → a ≤ c →
      Kd.Cd' * a ≤ K.a₁v → 0 ≤ s → 9 * s ≤ a →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
      (hL : 28 ≤ C.L) (J : ℓ.ChainDomains) {hg : 𝔟.eMc + 1 ≤ C.mT + C.k},
    (C.grid (𝔟.eMc + 1) hg).IsUnion J.Y₁ →
    ∀ U : GField G C.size,
    let Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
    let Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
    let Y₁ := ℓ.plainCut 𝒳 J.Y₁
    let D₃ := h𝒳.firstSetting 𝔟 hL Y₃
    let D₂ := h𝒳.secondSetting 𝔟 hL Y₂
    IsReferenceField D₃ 𝔟.hG t (SupportField.restrict D₃.X U) →
    IsReferenceField D₂ 𝔟.hG t (SupportField.restrict D₂.X U) →
    ∀ {X₁ : Finset (Site C.size)}, Y₁ ⊆ X₁ →
    SupportField.restrict X₁ U ∈ regularFields ℓ.toDomainSeq X₁ 𝔟.hG t →
    (h𝒳.newSeqOn 𝔟 hL Y₃).HasPlainChart 𝔟.hr 𝔟.hG (Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
      U K.a₀v K.a₁v a (Kd.Cd * a) Kd.B₆ δ M M' s ∧
    (h𝒳.outerSeqOn 𝔟 hL Y₂).HasPlainChart 𝔟.hr 𝔟.hG
      (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U K.a₀v K.a₁v a (Kd.Cd * a) Kd.B₆ δ M M' s ∧
    (ℓ.labelSeqOn 𝔟 Y₁).HasPlainChart 𝔟.hr 𝔟.hG (Y₁ ∩ ℓ.linkSupport)
      U K.a₀v K.a₁v a (Kd.Cd * a) Kd.B₆ δ M M' s := by
  obtain ⟨δ, M, M', ϱ, c, hδ, hM, hM', hc, hmap⟩ := hK.exists_isComparisonMap Kd
  refine ⟨δ, M, M', ϱ, c, hδ, hM, hM', hc, ?_⟩
  intro eMc hMc hϱ₀ C 𝔫 h𝔫 t a s ht hta hac hCd hs hsa n ℓ P 𝒳 h𝒳 hL J hg hY U Y₃ Y₂ Y₁ D₃ D₂
    h₃ h₂ X₁ hx₁ h₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  let 𝔟 : BoundaryParams C G := 𝔫.toBoundaryParams
  have h : 𝔟.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hϱ : ϱ ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ) := hϱ₀.trans
    (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔟.eMc) (by norm_num : 0 < 27))
  have ha : 0 ≤ a := le_trans (by positivity) hta
  have havg := h.le_regAvgSmallConst_of_two_mul_le
    (hta.trans ((Kd.le_of_Cd'_mul_le ha hCd).trans_eq h.a₁v_eq.symm))
  have chart {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
      {E : DomainSeq C.toScales C.eM C.eM_le_mT 27} {X : Finset (Site C.size)}
      (W : D.Support K.eM₁ h.eM₁_le K.R₂)
      (href : SupportField.restrict X U ∈ regularFields E X 𝔟.hG t)
      (hsub : ∀ i, D.Ω i ⊆ E.Ω i) (hx : W.sites ⊆ X) :
      D.HasPlainChart 𝔟.hr 𝔟.hG W.sites U K.a₀v K.a₁v a (Kd.Cd * a) Kd.B₆ δ M M' s := by
    have hfit := K.fits_of_le rfl 𝔟.heMc h.R₂_mul_M₁_le (by decide) le_rfl D
    have hmin := hK.minimiserHyp hfit W
    have hp := DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields ht href
    have hreg := (hp.isRegularData_averages 𝔟.hr hmin.two_mul_L_le hsub hx hmin.hasCollar
      ht havg).mono hta
    unfold DomainSeq.HasPlainChart
    intro V F Z
    have hz := hS.isRegularCentre hK hfit h.L_mul_R₂_mul_M₁_le le_rfl W ha hCd
      (Z := Z) hreg (SupportField.restrict_extend _ _) rfl rfl
    have hm := hmap (D := D) hfit hϱ W (a := a) (a₁ := a) (s := s) hac le_rfl hs hsa
      (Z := Z) hz hreg rfl rfl
    exact ⟨hreg, hz, hm⟩
  obtain ⟨⟨W₃, hw₃⟩, ⟨W₂, hw₂⟩, ⟨W₁, hw₁⟩⟩ := h.plainOperationSupports h𝒳 hL J hY
  rw [← hw₃, ← hw₂, ← hw₁]
  refine ⟨chart W₃ h₃.mem_regularFields D₃.Ω_subset ?_,
    chart W₂ h₂.mem_regularFields D₂.Ω_subset ?_,
    chart W₁ h₁ (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) ?_⟩
  · rw [hw₃]
    exact D₃.Y_subset_X
  · rw [hw₂]
    refine Subset.trans (fun x hx ↦ ?_) D₂.Y_subset_X
    obtain ⟨hxY, hx'⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨hxY, mem_compl.1 (mem_inter.1 hx').1⟩, (mem_inter.1 hx').2⟩
  · rw [hw₁]
    exact inter_subset_left.trans hx₁

end CoreLean.WilsonLoop

end
