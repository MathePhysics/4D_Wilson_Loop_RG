module

public import CoreLean.WilsonLoop.Core.OuterGaugeOutside
public import CoreLean.WilsonLoop.Core.OuterOperationCentres
public import CoreLean.WilsonLoop.Core.OuterOperationRows
public import CoreLean.WilsonLoop.Core.StageRealAverages

/-!
# The hypotheses of the outer family for an operation

Core, `prop:chain-excess`, `prop:chain-membership`(iii), `lem:third-exists`: the hypotheses of `MinimiserConstants.IsMinimalOrbit.exists_outerFamilyOn` for an operation with small couplings, in groups.

* `forSmall_outerCentres`: the real centres of the links, and their charts.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- The domain of the second link at the pairs satisfies the hypotheses on uniqueness of the minimiser for the outer part of the old sequence, and contains its collar (Core, `prop:chain-domains`(i), `def:support`). -/
theorem MinimiserConstants.IsMinimalOrbit.secondSetting_minimiserHyp {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {Kₘ : MinimiserConstants G r L} (hK : Kₘ.IsMinimalOrbit hr hG) {eMc : ℕ} (hMc : L * Kₘ.R₂ * Kₘ.M₁ ≤ L ^ eMc) {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting Kₘ hr hG eMc)
    {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y).MinimiserUniquenessHyp 𝔫.cubeTest.hr (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kₘ.B₃ ∧ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y).HasCollar (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser Kₘ := ⟨h𝔫.cubeTest_eq, hMc⟩
  have H : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y).MinimiserHyp 𝔫.toBoundaryParams.hr (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.toBoundaryParams.hG 𝔫.toBoundaryParams.a₀v 𝔫.toBoundaryParams.a₁v Kₘ.B₃ := h𝔟.minimiserHyp_outerSeqOn_linkSupport hK h𝒳 hL hY
  exact ⟨H.toMinimiserUniquenessHyp, H.hasCollar⟩

/-- **The real centres of the links** (Core, `lem:third-exists`): their data are regular, their averages are close to data `V'`, and they have charts over the gauge field of the centre, which is the minimal configuration of its own averages `V₀`. In the boxes `V'` is the transform of `V₀` by the gauge of the boxes, which is not close to `1`. The base is a reference field in the axial gauge of the new sequence. -/
theorem forSmall_outerCentres [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → ∀ L : S.ThirdLink,
    ∃ (V' V₀ : Data G C.toScales) (Z₀ : MinimiserCentre G C.toScales) (h' u' q' : Site C.size → G.carrier) (B₃ : ℝ),
      (∀ x, (q' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x)) ∧
      (IsRegularData S.A.𝔫.cubeTest.hr S.seq S.sites S.link.data K.nb.ε) ∧
      (S.seq.IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG S.sites S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε S.link.data S.link) ∧
      (IsRegularData S.A.𝔫.cubeTest.hr (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂) (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data K.nb.ε) ∧
      ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre)) ∧
      (IsRegularData S.A.𝔫.cubeTest.hr S.common S.outerSites V' K.nb.ε) ∧
      (IsRegularData S.A.𝔫.cubeTest.hr S.common S.outerSites V₀ K.nb.ε) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites) (V'.toComplex i) (ϑ K) (C.complexAverages S.centre.field₁.toConfig i)) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites) (V'.toComplex i) (ϑ K) (C.complexAverages S.centre.field₂.toConfig i)) ∧
      (IsReferenceField S.setting₂ B.hG S.t₀ S.base₂) ∧
      (S.common.IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG S.outerSites S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε V₀ Z₀) ∧
      (S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃) ∧
      (S.setting₂.D'.HasCollar S.setting₂.Y) ∧
      (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) ∧
      (S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr) ∧
      (S.ℓ.toDomainSeq.OuterAveragesAgree S.seq S.A.𝔫.cubeTest.hr S.sites S.centre.field₂) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, C.PlaqLeOnBlocks hi b S.centre.base (ϑ K) ∧ ∃ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, IsBaseStepChart (S := C.toScales) hi b S.centre.base (S.common.cellGauge h') (S.centre.field₂.toConfig.gauge u) (ϑ K) ∧ ∃ Y ∈ G.lieC, ‖Y‖ ≤ (ϑ K) ∧ C.complexAverages S.centre.field₁.toConfig i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages S.centre.field₂.toConfig i).gauge (fun y ↦ u ((C.cells i hi).centre y)) b.1 b.2) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, V₀ i b.1 b.2 = Data.averages S.A.𝔫.cubeTest.hr S.centre.base i b.1 b.2) ∧
      (EqOnBondsIn S.A.outerReadingSet S.realField (Z₀.field.toConfig.gauge fun x ↦ (u' x : (Matrix (Fin N) (Fin N) ℂ)ˣ))) ∧
      (∀ x ∈ S.A.outerReadingSet, q' x * u' x = h' (bc S.common.toDomSeq x)) := by
  obtain ⟨ϑc, hϑc, Hmin⟩ := forSmall_outerMinimiser B
  have hϑ' (K : OperationConstants G B) : 0 < min (ϑ K) (1 / 16) / 4 := div_pos (lt_min (hϑ K) (by norm_num)) (by norm_num)
  refine ⟨ϑc, hϑc, (((forSmall_constants B 0 one_pos).and Hmin).and (forSmall_centreAverages B (ϑ := fun K ↦ min (ϑ K) (1 / 16) / 4) hϑ')).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hMc, _, _⟩, hmin⟩, hav⟩ hfirst L
  obtain ⟨hreg₀, haxm, hax⟩ := hmin hfirst
  obtain ⟨q, hq, hqb⟩ := hav L
  have t₁ : min (ϑ K) (1 / 16) / 4 ≤ ϑ K := by linarith only [min_le_left (ϑ K) (1 / 16 : ℝ), hϑ K]
  have t₂ : 3 / 2 * (min (ϑ K) (1 / 16) / 4 + min (ϑ K) (1 / 16) / 4) ≤ ϑ K := by linarith only [min_le_left (ϑ K) (1 / 16 : ℝ), hϑ K]
  have t₃ : min (ϑ K) (1 / 16) / 4 + min (ϑ K) (1 / 16) / 4 ≤ 1 / 16 := by linarith only [min_le_right (ϑ K) (1 / 16 : ℝ)]
  have h𝔫 : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  -- the radius of the logarithm is that of the base of the constants
  have tr {r' : ℝ} (hr' : G.IsLogRadius r') (e : r' = B.r) (p : ∀ r₁ : ℝ, G.IsLogRadius r₁ → Prop) : p B.r B.hr ↔ p r' hr' := by
    subst e
    exact Iff.rfl
  have hcen : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -, -, -, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hos : S.A.outerReadingSet ⊆ S.outerSites := fun x hx ↦ by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hg.outerStageMargins (D := S.D) hst x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hYe : S.setting₂.Y = S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := by
    change (S.Y₂ \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) ∩ S.ℓ.linkSupport = _
    ext x
    simp only [Label.chainOuterRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, _root_.and_assoc]
  have hT : S.outerSites ⊆ S.setting₂.Y := by
    rw [hYe]
    exact Finset.inter_subset_inter_right (hD₁.subset.trans hD₁₂)
  -- the domain of the second link
  obtain ⟨huni, hcol⟩ : S.setting₂.D'.MinimiserUniquenessHyp S.A.𝔫.cubeTest.hr S.setting₂.Y S.A.𝔫.cubeTest.hG S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v B.Kₘ.B₃ ∧ S.setting₂.D'.HasCollar S.setting₂.Y := by
    rw [hYe]
    exact B.hKₘ.secondSetting_minimiserHyp hMc h𝔫 S.A.h𝒳 S.A.hL (fun _ hx ↦ CubeGrid.isUnion_unionSites _ _ hx)
  -- the gauge `q` is constant on the blocks of the common sequence
  have hqc (x : Site C.size) : q (bc S.common.toDomSeq x) = q x := by
    have hsc : S.common.toDomSeq.sc x ≤ S.setting₂.D'.toDomSeq.sc x := (S.setting₂.D'.toDomSeq.mem_iff x _).1 (S.setting₂.D'.mem_toDomSeq_Ω.2
      (S.A.h𝒳.commonSeqOn_Ω_subset_outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL (hD₁.subset.trans hD₁₂) _ (S.common.mem_toDomSeq_Ω.1 (S.common.toDomSeq.mem_sc x))))
    have e : bc S.setting₂.D'.toDomSeq (bc S.common.toDomSeq x) = bc S.setting₂.D'.toDomSeq x := by
      rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf S.common x]
      exact DomainSeq.bc_centre_cubeOf S.setting₂.D' (x := x) hsc
    apply Subtype.ext
    rw [hq, hq, e]
  obtain ⟨Z₀, hZ₀⟩ := DomainSeq.exists_isCentreAt (D := S.common) (hr := S.A.𝔫.cubeTest.hr) (hG := S.A.𝔫.cubeTest.hG) (W := S.outerSites) (a₀v := S.A.𝔫.cubeTest.a₀v) (a₁v := S.A.𝔫.cubeTest.a₁v) (Kd := K.nb.Kd) (ε := K.nb.ε) (Data.averages S.A.𝔫.cubeTest.hr S.centre.base)
  have hmoves (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites) :
      G.IsMoveOn {b} (((Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge q).toComplex i) (min (ϑ K) (1 / 16) / 4) (C.complexAverages S.centre.field₁.toConfig i) ∧
      G.IsMoveOn {b} (((Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge q).toComplex i) (min (ϑ K) (1 / 16) / 4) (C.complexAverages S.centre.field₂.toConfig i) :=
    (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ G.IsMoveOn {b} (((Data.averages h₁ S.centre.base).gauge q).toComplex i) (min (ϑ K) (1 / 16) / 4) (C.complexAverages S.centre.field₁.toConfig i) ∧
      G.IsMoveOn {b} (((Data.averages h₁ S.centre.base).gauge q).toComplex i) (min (ϑ K) (1 / 16) / 4) (C.complexAverages S.centre.field₂.toConfig i)).1 (hqb i hi b hb).2.2
  refine ⟨(Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge q, Data.averages S.A.𝔫.cubeTest.hr S.centre.base, Z₀, q, fun _ ↦ 1, q, B.Kₘ.B₃, hq, hcen.regular₁, hcen.centre₁, hcen.regular₂, hcen.centre₂, (isRegularData_gauge_iff (hr := S.A.𝔫.cubeTest.hr) (D := S.common) (W := S.outerSites) (V := Data.averages S.A.𝔫.cubeTest.hr S.centre.base) (u := q) (ε₁ := K.nb.ε)).2 hreg₀, hreg₀,
    fun i hi b hb ↦ ?_, fun i hi b hb ↦ ?_, L.input_centre.isReferenceField, hZ₀, ?_, hcol, hax, ?_, hcen.isChainCentre.averages_field₂, fun i hi b hb ↦ ?_, fun _ _ _ _ ↦ rfl, ?_, fun x _ ↦ ?_⟩
  · exact ((hmoves i hi b hb).1.mono subset_rfl t₁) b (Finset.mem_singleton_self b)
  · exact ((hmoves i hi b hb).2.mono subset_rfl t₁) b (Finset.mem_singleton_self b)
  · rw [K.hν.1, K.hν.2.1, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ S.setting₂.D'.MinimiserUniquenessHyp h₁ S.setting₂.Y B.hG S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v B.Kₘ.B₃).2 huni
  · exact (tr S.A.𝔫.cubeTest.hr h𝔫.r_eq fun r₁ h₁ ↦ S.setting₂.IsReferenceCentre h₁ B.hG K.ν S.base₂ L.Zr).2 L.reference_centre
  · -- the chart of the second field, and the averages of the two fields
    obtain ⟨p₁, p₂, -, -⟩ := hqb i hi b hb
    refine ⟨p₁.mono t₁, 1, ?_, ?_⟩
    · obtain ⟨F, k, e₁, e₂, e₃⟩ := p₂.mono t₁
      rw [Config.gauge_one]
      refine ⟨F, k, e₁, e₂, fun y hy ↦ ?_⟩
      obtain ⟨l, hl, hln, e⟩ := e₃ y hy
      refine ⟨l, hl, hln, ?_⟩
      rw [e]
      exact congrArg (fun g : G.carrier ↦ expU (Complex.I • l) * (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hqc _).symm
    · obtain ⟨X₁, hX₁, hXn₁, e₁⟩ := (hmoves i hi b hb).1 b (Finset.mem_singleton_self b)
      obtain ⟨X₂, hX₂, hXn₂, e₂⟩ := (hmoves i hi b hb).2 b (Finset.mem_singleton_self b)
      have m₂ : G.IsMoveOn {b} (C.complexAverages S.centre.field₂.toConfig i) (min (ϑ K) (1 / 16) / 4) (((Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge q).toComplex i) := by
        intro d hd
        obtain rfl := Finset.mem_singleton.1 hd
        refine ⟨-X₂, (G.lieCSubmodule B.hG).neg_mem hX₂, by rwa [norm_neg], ?_⟩
        rw [e₂, smul_neg, ← expU_inv, inv_mul_cancel_left]
      obtain ⟨X, hX, hXn, e⟩ := m₂.trans B.hG (hmoves i hi b hb).1 t₃ b (Finset.mem_singleton_self b)
      refine ⟨X, hX, hXn.trans t₂, ?_⟩
      have e₁' : (C.complexAverages S.centre.field₂.toConfig i).gauge (fun y ↦ (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ((C.cells i hi).centre y)) = C.complexAverages S.centre.field₂.toConfig i := Config.gauge_one _
      exact e.trans (congrArg (fun V : Config N (C.cellNum i) ↦ expU (Complex.I • X) * V b.1 b.2) e₁'.symm)
  · -- the gauge field is the field of the centre at its averages
    intro b hb
    have hb' : b ∈ bondsIn S.outerSites := bondsIn_mono hos hb
    have e : SupportField.restrict S.outerSites Z₀.field = SupportField.restrict S.outerSites S.centre.base := hZ₀.restrict_field.trans haxm.symm
    have e' : Z₀.field b.1 b.2 = S.centre.base b.1 b.2 := congrFun e ⟨b, hb'⟩
    have h₂ : S.realField b.1 b.2 = S.centre.base.toConfig b.1 b.2 := SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1 b (bondsIn_mono (hT.trans S.setting₂.Y_subset_X) hb')
    rw [h₂]
    change ((S.centre.base b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = ((1 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (Z₀.field b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (((1 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹
    rw [e', OneMemClass.coe_one, one_mul, inv_one, mul_one]
  · change q x * 1 = _
    rw [mul_one, hqc x]

/-- **The transformation of the second link** (Core, `prop:third-pair`(iv)): at the members and at the centre it is close to one real transformation, in the unit of the old region near this region. -/
theorem forSmall_outerGauge (B : OperationBase G) {κ κr : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.ThirdLink, ∀ B₃ : ℝ,
    S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃ → S.setting₂.D'.HasCollar S.setting₂.Y →
    (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) →
    S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr → ∀ T' : Finset (Site C.size),
    (∀ x ∈ T', x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ (S.A.h𝒳.commonSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.A.Y₁).toDomSeq.sc x = S.old ∧ x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
    ∃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ S.A.outerReadingSet, ∃ e ∈ G.lieC, ‖e‖ ≤ (if x ∈ T' then S.small (κ K) else κ K) ∧ L.kc₂ x = expU (Complex.I • e) * v x) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, ∃ e ∈ G.lieC, ‖e‖ ≤ (if x ∈ T' then S.small (κ K) else κ K) ∧ L.k₂ (y * Complex.I) x = expU (Complex.I • e) * v x) ∧
      -- the comparison with the gauge of the argument
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, AdBound (L.k₂ (y * Complex.I) x)⁻¹ 4 ∧ (x ∉ S.ξ.region → G.NearGroup ((L.k₂ (y * Complex.I) x)⁻¹ * S.argGauge (y * Complex.I) x) (κr K * S.siteRoom x)) ∧
        (x ∈ S.ξ.region → G.NearGroup (L.k₂ (y * Complex.I) x)⁻¹ (κr K * S.siteRoom x)) := by
  refine (((forSmall_linkCharts B (rF := 1) one_pos (ϑ := fun K ↦ min (κ K) (1 / 8)) fun K ↦ lt_min (hκ K) (by norm_num)).and (forSmall_outerGaugeNear B hκ)).and ((forSmall_outerGaugeOutside B hκr hκrb).and (forSmall_outerGaugeRegion B hκr))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hcha, hnear⟩, ⟨hout, hin⟩⟩ L B₃ huni hcol hax hZr T' hT'
  obtain ⟨-, -, -, -, -, -, -, -, q, -, -, -, hqc, hqk⟩ := hcha L.toSecondLink (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hos (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : x ∈ S.outerSites := by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hg.outerStageMargins (D := S.D) hst x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hT (x : Site C.size) (hx : x ∈ T') : x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := (hT' x hx).2.2
  refine ⟨fun x ↦ if x ∈ T' then L.v₀ (bc S.setting₂.D'.toDomSeq x) else (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ), fun x hx ↦ ?_, fun y hy x hx ↦ ?_, fun y hy x hx ↦ ⟨?_, fun hxr ↦ ?_, fun hxr ↦ ?_⟩⟩
  · by_cases h : x ∈ T'
    · simp only [ite_eq_left h]
      exact (hnear L.toSecondLink B₃ huni hcol hax hZr x hx (hT x h)).1
    · simp only [ite_eq_right h]
      obtain ⟨l, hl, hln, e⟩ := hqc x (hos x hx)
      exact ⟨l, hl, hln.trans (min_le_left _ _), e⟩
  · by_cases h : x ∈ T'
    · simp only [ite_eq_left h]
      exact (hnear L.toSecondLink B₃ huni hcol hax hZr x hx (hT x h)).2 y hy
    · simp only [ite_eq_right h]
      obtain ⟨l, hl, hln, e⟩ := hqk y hy x (hos x hx)
      exact ⟨l, hl, hln.trans (min_le_left _ _), e⟩
  · -- the adjoint action of the inverse
    obtain ⟨l, -, hln, e⟩ := hqk y hy x (hos x hx)
    have hl₁ : ‖l‖ ≤ 1 / 8 := hln.trans (min_le_right _ _)
    have h₁ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 := (norm_expU_I_smul_sub_one_le_two_mul (hl₁.trans (by norm_num))).trans (by linarith only [hl₁])
    have h₂ : AnchorBound (expU (Complex.I • l)) (1 / 2) := ⟨h₁.trans (by norm_num), (Units.norm_inv_sub_one_le_two_mul _ h₁ (by norm_num)).trans (by norm_num)⟩
    have h₃ : AdBound (expU (Complex.I • l))⁻¹ 4 := (h₂.inv.adBound (b := 3) (by norm_num)).mono (by norm_num)
    rw [e, mul_inv_rev]
    exact h₃.mul_left (inv_mem (q x).2)
  · refine ⟨1, one_mem _, ?_⟩
    rw [inv_one, mul_one]
    exact hout L.toSecondLink B₃ huni hcol hax hZr y hy x hx hxr
  · exact hin L.toSecondLink y hy x hx hxr

end CoreLean.WilsonLoop

end
