module

public import CoreLean.WilsonLoop.Core.BaseAxialMinimiser
public import CoreLean.WilsonLoop.Core.FirstLinkBase
public import CoreLean.WilsonLoop.Core.OperationFirstFamily
public import CoreLean.WilsonLoop.Core.OuterOperationRead
public import CoreLean.WilsonLoop.Core.OuterOperationRows
public import CoreLean.WilsonLoop.Core.PairFlowBase

/-!
# The base of an operation outside the old region

Core, `def:evaluation-pairs`(i), `def:chain-base`(i), `lem:third-exists`: the gauge field of the centre on the domain of the third link outside the old region.

* `MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_commonSeqOn`: the gauge field of a base is the minimiser of its averages for the refinement of the third link.
* `forSmall_regularity`: the plaquettes of the critical gauge fields among the roots are small.
* `forSmall_outerMinimiser`: the averages of the gauge field of the centre are regular data for the common sequence of the second and the third link, and it is the minimiser of this sequence in the axial gauge for them.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- **The gauge field of a base on the common sequence of two links** (Core, `lem:third-sequence`, `def:evaluation-pairs`(i), `def:chain-base`(i)): let `U` be the gauge field of a base on a set `X₀` which contains the part of `Y₁ ∩ 𝒴` in the support `W` of the label. On a set `X` which contains `Y₁ ∩ (𝒴 ∩ W')` let it have small plaquettes for the new
sequence, and let it be in the axial gauge of this sequence. Then the averages of `U` are regular on `Y₁ ∩ (𝒴 ∩ W')` for the refinement of the third link, and `U` is there the minimiser in the axial gauge for them. -/
theorem MinimiserConstants.IsMinimalOrbit.restrict_eq_axialMinimiser_commonSeqOn {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {Kₘ : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} (hK : Kₘ.IsMinimalOrbit hr hG) {eMc : ℕ} (hMc : L * Kₘ.R₂ * Kₘ.M₁ ≤ L ^ eMc)
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting Kₘ hr hG eMc) {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y₁ X X₀ : Finset (Site C.size)}
    (hY₁ : ∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) {U : GField G C.size} {W : Config N C.size} {ε t ϱ η : ℝ} {Λ : ℕ → Finset (Site C.size)} (hε : ε ≤ Kₘ.a₁v) (ht : 0 ≤ t) (htc : (L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r L) (htε : 2 * ((L : ℝ) ^ 2 * t) ≤ ε)
    (hX : Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ X) (hreg : SupportField.restrict X U ∈ regularFields (h𝒳.chainNewSeq hL) X hG t)
    (hax : ∀ x ∈ X, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x, (TransportRule.mean C.toScales hr hG).chainStep hr ((SupportField.restrict X U).extend 1) m x = 1)
    (hX₀ : Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support) ⊆ X₀) (hbase : Kₘ.IsMinimiserBase hr hG Kd C.toScales ϱ ε η n Λ X₀ U.toConfig W) (hΛ : ∀ l, 1 ≤ l → l ≤ n → (h𝒳.chainNewSeq hL).Ω l ∩ X₀ ⊆ Λ l) :
    IsRegularData hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (Data.averages hr U) ε ∧
      SupportField.restrict (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U = axialMinimiser hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) hG (TransportRule.mean C.toScales hr hG) Kₘ.a₀v Kₘ.a₁v (Data.averages hr U) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser Kₘ := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨hg, hY⟩ := hY₁
  obtain ⟨D, hD⟩ : ∃ D, D = h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁ := ⟨_, rfl⟩
  have hfit : Kₘ.Fits D := by
    rw [hD]
    exact h𝔫.fits le_rfl (by norm_num) (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁)
  -- the two supports
  obtain ⟨S, hS⟩ : ∃ S : D.Support Kₘ.eM₁ h𝔟.eM₁_le Kₘ.R₂, S.sites = Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
    rw [hD]
    exact h𝔟.exists_support_commonSeqOn h𝒳 hL hY
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : D.Support Kₘ.eM₁ h𝔟.eM₁_le Kₘ.R₂, S₀.sites = Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support) := by
    rw [hD]
    obtain ⟨W₀, hW₀⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
    let W₁ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₁).Support Kₘ.eM₁ h𝔟.eM₁_le Kₘ.R₂ :=
      (h𝒳.chainOuterInterSupport hL 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le (h𝔟.M₁_eq.symm ▸ Kₘ.M₁_pos) h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le W₀).localisedInter hY (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) (h𝔟.M₁_eq.symm ▸ Kₘ.M₁_pos) h𝔟.R₂_mul_M₁_le
    exact ⟨W₁.ofΩOneSubset (h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔫.toBoundaryParams hL Finset.Subset.rfl 1), congrArg (fun W ↦ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ W)) hW₀⟩
  have H : D.MinimiserHyp hr S.sites hG Kₘ.a₀v Kₘ.a₁v Kₘ.B₃ := hK.minimiserHyp (D := D) hfit S
  have H₀ : D.MinimiserHyp hr S₀.sites hG Kₘ.a₀v Kₘ.a₁v Kₘ.B₃ := hK.minimiserHyp (D := D) hfit S₀
  have hC : D.HasCollar S.sites := S.hasCollar hfit.two_le_R₂_mul
  have hC₀ : D.HasCollar S₀.sites := S₀.hasCollar hfit.two_le_R₂_mul
  have hSS : S₀.sites ⊆ S.sites := by
    rw [hS, hS₀]
    exact Finset.inter_subset_inter_left (Finset.inter_subset_inter_left ℓ.support_subset_linkSupport)
  have hSX : S.sites ⊆ X := hS.subset.trans hX
  have hS₀X : S₀.sites ⊆ X₀ := hS₀.subset.trans hX₀
  have hΩ (j : ℕ) : D.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := by
    rw [hD]
    exact (h𝒳.commonSeqOn_Ω_subset_labelSeqOn 𝔫.toBoundaryParams hL j).trans ((DomainSeq.localisedSeq_Ω_subset j).trans ((h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j)))
  -- the averages are regular
  have hpl : (h𝒳.chainNewSeq hL).HasSmallPlaquettesOn X U t := DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields ht hreg
  have hav : IsRegularData hr D S.sites (Data.averages hr U) ε :=
    (hpl.isRegularData_averages hr hfit.two_mul_L_le hΩ hSX hC ht htc).mono htε
  have hav₀ : IsRegularData hr D S₀.sites (Data.averages hr U) Kₘ.a₁v := (hav.mono hε).of_forall_mem_Ω_iff (D' := D) (fun _ _ _ ↦ Iff.rfl) hSS
  -- the axial gauge
  have hsc (x : Site C.size) : D.toDomSeq.sc x ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x :=
    ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x _).1 ((h𝒳.chainNewSeq hL).mem_toDomSeq_Ω.2 (hΩ _ (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl))))
  have hax' : D.IsAxialGauge (TransportRule.mean C.toScales hr hG) hr ((SupportField.restrict X U).extend 1) := by
    refine (D.isAxialGauge_iff (TransportRule.mean C.toScales hr hG) hr).2 fun x m hm ↦ hax x ?_ m (hm.trans_le (hsc x))
    exact hSX (hC.Ω_one_subset (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x 1).2 (Nat.one_le_of_lt hm))))
  have hax₀ : D.IsAxialGaugeOn S₀.sites (TransportRule.mean C.toScales hr hG) hr (Data.averages hr U) (SupportField.restrict S₀.sites U) := by
    refine (DomainSeq.isAxialGauge_congr (D := D) (W := S₀.sites) hC₀.Ω_one_subset fun b hb ↦ ?_).2 hax'
    exact (SupportField.extend_of_mem _ _ hb).trans (SupportField.extend_of_mem 1 (SupportField.restrict X U) (bondsIn_mono (hSS.trans hSX) hb)).symm
  -- the domains of the base
  have hempty (l : ℕ) (hl : n < l) : D.Ω l = ∅ := by
    have h : (h𝒳.chainNewSeq hL).Ω l = ∅ := by
      rw [AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (not_le.2 hl)]
    exact Finset.subset_empty.1 ((hΩ l).trans h.subset)
  have hbase' : Kₘ.IsMinimiserBase hr hG Kd C.toScales ϱ ε η n D.Ω X₀ U.toConfig W := hbase.mono_domains fun l h₁ h₂ ↦
    (Finset.subset_inter (hΩ l) ((D.Ω_anti h₁).trans (hC₀.Ω_one_subset.trans hS₀X))).trans (hΛ l h₁ h₂)
  have h₀ : SupportField.restrict S₀.sites U = axialMinimiser hr D S₀.sites hG (TransportRule.mean C.toScales hr hG) Kₘ.a₀v Kₘ.a₁v (Data.averages hr U) :=
    hbase'.restrict_eq_axialMinimiser_averages hK hε hfit S₀ hS₀X (fun _ _ ↦ Finset.Subset.rfl) hempty hav₀ hax₀
  have h₁ : SupportField.restrict S.sites U = axialMinimiser hr D S.sites hG (TransportRule.mean C.toScales hr hG) Kₘ.a₀v Kₘ.a₁v (Data.averages hr U) :=
    H₀.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_averages_subset hC₀ H.toMinimiserUniquenessHyp hC hSS (hav.mono hε) h₀
  rw [hS] at hav h₁
  rw [hD] at hav h₁
  exact ⟨hav, h₁⟩

/-- **The plaquettes of the critical gauge fields among the roots are small for small couplings** (Core, `def:evaluation-pairs`(i), `lem:regular-membership`): they are below any number which is chosen before the thresholds. -/
theorem forSmall_regularity (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ l ≤ C.k, S.Φ.αr l ≤ δ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ hϖ h₁ h₂ h₃ ↦ ?_⟩⟩
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (div_pos (hδ K) hϖ) 0).mono fun a C h n S _ _ _ l hl ↦ (S.hαr l hl).trans ?_
  obtain ⟨-, -, -, -, p₀, -⟩ := h.1 (min l C.k) (min_le_right _ _)
  obtain ⟨-, -, -, l₀, -⟩ := h.2.1 (min l C.k) (min_le_right _ _)
  rw [S.hρ]
  exact (le_div_iff₀' hϖ).1 ((div_le_self p₀.le hf).trans l₀)

/-- **The gauge field of the centre is the minimiser of its own averages outside the old region** (Core, `def:evaluation-pairs`(i), `def:chain-base`(i), `lem:third-exists`): on the part of the domain of the third link outside the old region its averages are regular with the constant `ε` for the common sequence, and it is the minimiser in
the axial gauge for them. On the domain of the second link it is in the axial gauge of the old sequence. -/
theorem forSmall_outerMinimiser [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) →
    IsRegularData S.A.𝔫.cubeTest.hr S.common S.outerSites (Data.averages S.A.𝔫.cubeTest.hr S.centre.base) K.nb.ε ∧
    SupportField.restrict S.outerSites S.centre.base = axialMinimiser S.A.𝔫.cubeTest.hr S.common S.outerSites S.A.𝔫.cubeTest.hG (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG) S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v (Data.averages S.A.𝔫.cubeTest.hr S.centre.base) ∧
    ∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1 := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  have hL₂ : (0 : ℝ) < (B.L : ℝ) ^ 2 := by positivity
  obtain ⟨c, B₀, ϱ₀, hc, -, H⟩ := B.moved.exists_holds_of_mem_criticalRoots B.hKₘ ((by norm_num : 3 ≤ 28).trans hL)
  -- the constant of the reference field and the number of the regularity
  obtain ⟨ϑc, hϑe⟩ : ∃ ϑc : OperationConstants G B → ℝ, ϑc = fun K ↦ min (regAvgSmallConst G B.r B.L / (B.L : ℝ) ^ 2) (K.nb.ε / (2 * (B.L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hϑ (K : OperationConstants G B) : 0 < ϑc K := by
    rw [hϑe]
    exact lt_min (div_pos (regAvgSmallConst_pos G B.hr.pos hL₀) hL₂) (div_pos K.hε.1 (by positivity))
  obtain ⟨δ, hδe⟩ : ∃ δ : OperationConstants G B → ℝ, δ = fun K ↦ min c (K.nb.ε / (2 * (B.L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hδ (K : OperationConstants G B) : 0 < δ K := by
    rw [hδe]
    exact lt_min hc (div_pos K.hε.1 (by positivity))
  refine ⟨ϑc, hϑ, ((forSmall_constants B ϱ₀ hc).and (forSmall_regularity B (δ := δ) hδ)).mono ?_⟩
  rintro K T f c' ϖ a C n S ⟨⟨hMc, hϱ₀, hεc⟩, hα⟩ ⟨Zr, t, ht, hZr, -, -, -⟩
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have h𝔫 : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hεa : K.nb.ε ≤ B.Kₘ.a₁v := (le_mul_of_one_le_left hε₀.le K.nb.Kd.one_le_Cd').trans K.hε.2
  -- the numbers
  have ht₁ : (B.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G B.r B.L :=
    (le_div_iff₀' hL₂).1 (ht.trans (by rw [hϑe]; exact min_le_left _ _))
  have ht₂ : 2 * ((B.L : ℝ) ^ 2 * t) ≤ K.nb.ε := by
    have h : t ≤ K.nb.ε / (2 * (B.L : ℝ) ^ 2) := ht.trans (by rw [hϑe]; exact min_le_right _ _)
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 h
  have hδ₁ : δ K ≤ c := by rw [hδe]; exact min_le_left _ _
  have hδ₂ : 2 * ((B.L : ℝ) ^ 2 * δ K) ≤ K.nb.ε := by
    have h : δ K ≤ K.nb.ε / (2 * (B.L : ℝ) ^ 2) := by rw [hδe]; exact min_le_right _ _
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 h
  -- the block size of the lattice
  have heM : K.eMc ≤ C.eM := by
    have h := S.A.𝔫.toBoundaryParams.eMc_add_two_le
    have e : S.A.𝔫.toBoundaryParams.eMc = K.eMc := h𝔫.eMc_eq
    omega
  have hpow : B.L ^ K.eMc ≤ C.L ^ C.eM := by
    rw [S.hCL]
    exact Nat.pow_le_pow_right hL₀ heM
  have hpow' : ((27 * B.L ^ K.eMc : ℕ) : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) := Nat.cast_le.2 (Nat.mul_le_mul_left 27 hpow)
  have hϱ₁ : ϱ₀ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) := by
    refine hϱ₀.trans (le_trans ?_ hpow')
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  -- the domains of the links
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hY₁₂ : S.D.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂ := hD₁.subset.trans hD₁₂
  have hY₁₃ : S.D.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃ := (hY₁₂.trans (CubeGrid.subset_enlargeSites _ 1 _)).trans hD₂₃
  have hY₁₄ : S.D.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y := (hY₁₃.trans (CubeGrid.subset_enlargeSites _ 1 _)).trans hD₃
  have hYp : S.D.Y = S.Yp := (S.h𝒟 S.D S.hD).2
  -- the base of the pair
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : Finset (Site C.size), X₀ = (C.pi n S.t.1.label.ord_le).unionSites S.Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  have hmem : (S.p, S.Fz Complex.I) ∈ formedSet S.Φ.Q₀ S.Φ.ρ S.Φ.roots .strict := by
    have h := S.hv.mem 1 ⟨by norm_num, le_rfl⟩
    rwa [Complex.ofReal_one, one_mul, S.hv.at_I] at h
  have hroots : S.Φ.roots = stepRoots B.hG S.Φ.D₀.toSeqDom S.Φ.αr (rootBases B.Kₘ B.hr B.hG K.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) := by
    rw [StepFrame.roots, S.hmin.isSame.rootBases_eq S.Φ.c.hr B.hr S.Φ.c.hG, S.hnb]
  rw [hroots] at hmem
  have hcrit : selfRoot B.hG S.Φ.D₀.toSeqDom S.p.j S.p.Ω S.p.X S.p.U ∈ criticalRoots B.hG S.Φ.D₀.toSeqDom S.Φ.αr (rootBases B.Kₘ B.hr B.hG K.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) := (outerArgumentAt hmem).1
  have hholds : (rootBases B.Kₘ B.hr B.hG K.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀).holds S.p.j S.p.Ω S.p.X S.p.U S.p.U :=
    H (nb := { K.nb with τ := B₀ * δ K }) K.hKd hεc K.hη.le (a := δ K) (hδ K).le hδ₁ hδ₂ le_rfl (C := C) S.hCL hϱ₁ (K.hϱ.trans hpow') (hMc.trans hpow) S.Φ.D₀ (Kreg := S.Φ.ρ.Kreg) (reg := S.Φ.ρ.reg)
      (selfRoot B.hG S.Φ.D₀.toSeqDom S.p.j S.p.Ω S.p.X S.p.U) hcrit fun _ ↦ ⟨fun l hl ↦ hα l ((hl.trans S.hpj.le).trans S.t.1.label.ord_le), Or.inl ⟨X₀, by rw [hX₀]; exact S.hpX⟩⟩
  obtain ⟨Λ, Y, hΛ, hXY, hbase⟩ := hholds
  have hbase' : B.Kₘ.IsMinimiserBase B.hr B.hG K.nb.Kd C.toScales K.nb.ϱ K.nb.ε K.nb.η n Λ X₀ S.centre.base.toConfig (S.p.U.cast S.Φ.D₀.size_eq_N0.symm) := by
    have hX : X₀ ⊆ Y := by
      refine Scales.toTorus_subset_toTorus_iff.1 (Set.Subset.trans (Eq.subset ?_) hXY)
      rw [hX₀]
      exact S.hpX.symm
    have hU : S.p.U.cast S.Φ.D₀.size_eq_N0.symm = S.centre.base.toConfig := by
      rw [S.hpU, Config.cast_cast]
      rfl
    have h := hbase.mono le_rfl S.hpj.ge (fun _ _ ↦ Finset.Subset.rfl) hX
    rw [hU] at h ⊢
    exact h
  have hΛ' (l : ℕ) (_ : 1 ≤ l) (hl : l ≤ n) : (S.A.h𝒳.chainNewSeq S.A.hL).Ω l ∩ X₀ ⊆ Λ l := by
    refine Scales.toTorus_subset_toTorus_iff.1 (Set.Subset.trans (Set.subset_inter ?_ ?_) (hΛ l (hl.trans S.hpj.ge)))
    · rw [S.hpΩ]
      exact Scales.toTorus_mono Finset.inter_subset_left
    · rw [S.hpX, ← hX₀]
      exact Scales.toTorus_mono Finset.inter_subset_right
  -- the inclusions of the supports
  have hX₃ : S.outerSites ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X :=
    Finset.inter_subset_inter (hY₁₃.trans (CubeGrid.subset_enlargeSites _ 1 _)) (Finset.inter_subset_right.trans (S.ℓ.linkSupport_subset_supportPlus.trans Finset.subset_union_left))
  have hX₀' : S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.support) ⊆ X₀ := by
    rw [hX₀, ← hYp]
    exact Finset.inter_subset_inter hY₁₄ (Finset.inter_subset_right.trans Finset.subset_union_left)
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨_, (hg.outerStageCollars S.hY₁ (D := S.D) hst).2.2⟩
  -- the radius of the logarithm is that of the base of the constants
  have tr {r' : ℝ} (hr' : G.IsLogRadius r') (e : r' = B.r) (q : ∀ r₁ : ℝ, G.IsLogRadius r₁ → Prop) : q B.r B.hr ↔ q r' hr' := by
    subst e
    exact Iff.rfl
  have hax : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x,
      (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base).extend 1) m x = 1 :=
    (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x,
      (TransportRule.mean C.toScales h₁ B.hG).chainStep h₁ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base).extend 1) m x = 1).2 hZr.chainStep_eq_one
  have hax₂ : ∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1 :=
    (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ ∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales h₁ B.hG).chainStep h₁ (S.base₂.extend 1) m x = 1).2 (hZr.chainStep_secondSetting_eq_one hD₂₃)
  obtain ⟨k₁, k₂⟩ := B.hKₘ.restrict_eq_axialMinimiser_commonSeqOn (Kd := K.nb.Kd) hMc h𝔫 S.A.h𝒳 S.A.hL (Y₁ := S.D.Y₁) (X := (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X) (X₀ := X₀) hY₁ (U := S.centre.base)
    (W := S.p.U.cast S.Φ.D₀.size_eq_N0.symm) (ε := K.nb.ε) (t := t) (ϱ := K.nb.ϱ) (η := K.nb.η) (Λ := Λ) hεa hZr.nonneg ht₁ ht₂ hX₃ hZr.isReferenceField.mem_regularFields hax hX₀' hbase' hΛ'
  have k₃ := (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ IsRegularData h₁ S.common S.outerSites (Data.averages h₁ S.centre.base) K.nb.ε ∧
    SupportField.restrict S.outerSites S.centre.base = axialMinimiser h₁ S.common S.outerSites B.hG (TransportRule.mean C.toScales h₁ B.hG) B.Kₘ.a₀v B.Kₘ.a₁v (Data.averages h₁ S.centre.base)).1 ⟨k₁, k₂⟩
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq]
  exact ⟨k₃.1, k₃.2, hax₂⟩

end CoreLean.WilsonLoop

end
