module

public import CoreLean.WilsonLoop.Core.OperationComponentBound
public import CoreLean.WilsonLoop.Core.OperationLabelBound
public import CoreLean.WilsonLoop.Core.OperationSecondClause
public import CoreLean.WilsonLoop.Core.OperationSecondForm
public import CoreLean.WilsonLoop.Core.OperationStagePoints
public import CoreLean.WilsonLoop.Core.PairFamilySource

/-!
# The points of the stages are a family of points

Core, `prop:chain-membership`(iii), `prop:membership-operation`: the points over the family of an argument, with the links of each stage and the second frames of `OperationSetting.ArePoints`, have the clauses of a family of points up to the second link.

* `OperationSetting.AreLinkedPoints`: the points over the family of an argument with the links of each stage.
* `forSmall_pointFamily`: **the points of the stages are a family of points for small couplings**.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceIndex SequenceOperators WalkFamilies WalkBridge WalkLocal Transports Cubes ParamExp Label Label.TermPieceChain Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- **The sites of the third field** (Core, the convention after `def:chain-fields`): the third field vanishes outside the sites of its cubes whose neighbours lie in `W'`, since the walk cubes lie in `W'`. -/
theorem Label.AreSmallOld.mem_fieldSites_of_thirdField_ne_zero {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔟 κ) (hΩD : E.label.ΩD = ℓ.supportDomain)
    (hRW : 1 ≤ E.label.RW) (hroom : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM) {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {s₁ : (C.pi n ℓ.ord_le).Idx → ℂ} {V₀ : ComplexData N C.toScales} {F : PairFrame N C.size} {μ : Fin 4} {x : Site C.size}
    (h : h𝒳.thirdField hL 𝔟 Y₂ s₁ E.label V₀ F μ x ≠ 0) : x ∈ ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s₁ := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (C.pi n ℓ.ord_le).Idx, A₀ = ℓ.labelFieldCentre 𝒳 Y₂ := ⟨_, rfl⟩
  have h₁ : (E.label.sourceSolution ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).torusRegion A₀) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).torusCubes (CubeSystem.parameterCubes A₀ s₁)) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).torusParameters s₁) (F.toQuad (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM))
      (AdF1 (F.toGauge (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM))⁻¹ (Form1.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0 (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))))
      (ParameterFamilies.gaugeRow (F.toGauge (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM))⁻¹ (ℓ.thirdFieldRows E.eW_le_eM 𝒳 V₀ F.pairConfig))).val μ (x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) ≠ 0 := fun h₀ ↦ h (by
    rw [hA₀] at h₀
    rw [Label.AreSmallOld.thirdField, DomainSeq.paramCubeSourceField, Form1.cast_apply_eq, ParameterFamilies.framedSourceSolution, AdF1, h₀]
    simp [Ad])
  obtain ⟨q, hq, hq₉, z, hz, hze⟩ := space_ne_zero_mem _ h₁
  have hzx : z = x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0 := GridMaps.ef_inj hze
  rw [hzx] at hz
  have h₂ : x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0 ∈ {y | y.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm ∈ ℓ.fieldSites A₀ s₁} := Label.AreSmallOld.containsWalkCubes_linkSupport E hΩD hRW hroom A₀ s₁ q hq hq₉ (enl_mono q (by norm_num : 4 ≤ 9) hz)
  rw [← hA₀]
  simpa using h₂

/-- **The transformation of the second frame near the boundary of `Y₁`** (Core, `eq:second-pair-frame`, `lem:boundary-field-third`): near the boundary of `Y₁`, which is far from the boxes, the transformation `𝗄₂ = k₂ṽ⁻¹` of the second frame is `k₂` on the domain of the second link, and elsewhere the third field vanishes. -/
theorem OperationSetting.Ad_form₁_eq_of_near_boundary {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) {w₀ : ℕ} (hW : K.AreWalkNumbers w₀) (hR : 8 ≤ C.R n) {D : S.t.1.label.ChainDomains} (hst : S.A.IsPieceStage D)
    {u : S.A.TermPiecePoint} {s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : (u.pieceFrames D s).second.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ v k) {x : Site C.size}
    (hx : x ∈ siteNbhd D.Y₁ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n))) (hx' : x ∈ siteNbhd D.Y₁ᶜ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n))) (μ : Fin 4) :
    Ad (k x)⁻¹ ((u.outerPieceArguments D s).form₁ μ x) = Ad ((u.pieceFrames D s).second.gauge x)⁻¹ ((u.outerPieceArguments D s).form₁ μ x) := by
  have hgeo : S.A.IsPieceGeometry := S.isPieceGeometry hR
  have hD₁ : D.Y₁ = S.A.Y₁ := (hgeo.outerStageDomains (D := D) hst).1
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.t.1.label.ord_le).unionSites X ∩ D.Y₁).Nonempty → (C.pi n S.t.1.label.ord_le).unionSites X ⊆ D.Y₁ := by
    rw [hD₁]
    exact hgeo.outerPieceSaturated
  -- the site is in no box
  have hbox : ∀ X ∈ S.ξ.treated, x ∉ S.t.1.label.treatedBox (S.op n).toOperationParams X := fun X hX hxb ↦ by
    obtain ⟨p, hp, hxp⟩ : ∃ p ∈ D.Y₁, dinf x p ≤ 9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := mem_siteNbhd.1 hx
    obtain ⟨u', hu', hxu'⟩ : ∃ u' ∈ D.Y₁ᶜ, dinf x u' ≤ 9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := mem_siteNbhd.1 hx'
    obtain ⟨w, hw, hxw⟩ : ∃ w ∉ (C.pi n S.t.1.label.ord_le).unionSites X, dinf x w ≤ 9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := by
      by_cases h : ((C.pi n S.t.1.label.ord_le).unionSites X ∩ D.Y₁).Nonempty
      · exact ⟨u', fun h' ↦ mem_compl.1 hu' (hYX X hX h h'), hxu'⟩
      · exact ⟨p, fun h' ↦ h ⟨p, mem_inter.2 ⟨h', hp⟩⟩, hxp⟩
    have h₁ : 10 * (C.M * C.R n * C.L ^ n) ≤ dinf x w - 1 := (S.A.h𝒳 X hX).distGE_treatedBox_compl x hxb w (mem_compl.2 hw)
    have h₂ : C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos)))
    have h₃ : 0 < C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    omega
  by_cases hxY : x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y
  · have h₁ : (u.pieceFrames D s).second.gauge x = k x := by
      rw [hg, Label.AreSmallOld.gluedGauge, ite_eq_left hxY, Label.secondFrameGauge_eq_one fun X hX _ ↦ hbox X hX, inv_one, mul_one]
    rw [h₁]
  · have h₁ : (u.outerPieceArguments D s).form₁ μ x = 0 := by
      by_contra h
      have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
      have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := by
        have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
          rw [S.h𝔫]
          exact S.hmin.usesMinimiserConstants B.hr B.hG
        exact huse.eMc_eq
      have hL₂ : 2 ≤ B.L := (by norm_num : 2 ≤ 28).trans B.hL
      have hRW : 1 ≤ S.A.E.label.RW := by
        rw [hsup.label.RW_eq]
        omega
      have hroom : (24 + 2 * S.A.E.label.RW) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ C.eM := by
        have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
        refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM)
        rw [hsup.label.RW_eq, hsup.eW_eq, heMc, S.hCL]
        refine le_trans (Nat.mul_le_mul_right _ ?_) hwb
        rw [LocalisationWalkConstants.walkBlock]
        refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
        calc 24 + 2 * (200 * B.L) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
          _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ hL₂
      have hxf : x ∈ S.t.1.label.fieldSites (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ := Label.AreSmallOld.mem_fieldSites_of_thirdField_ne_zero S.A.E hsup.label_domain hRW hroom h
      have hx₂ : x ∈ (C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁) ∧ siteNbhd {x} 1 ⊆ S.t.1.label.linkSupport := mem_filter.1 hxf
      have hxW : x ∈ S.t.1.label.linkSupport := hx₂.2 (mem_siteNbhd.2 ⟨x, mem_singleton_self x, by simp⟩)
      have hsub : CubeSystem.fieldCubes (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ ⊆ D.Y₂ := fun i hi ↦ by
        rcases mem_union.1 hi with hi | hi
        · exact (mem_inter.1 hi).1
        · by_contra hi'
          have h₀ : (pieceParameters D s).s₁ i = 0 := Finset.piecewise_eq_of_notMem (Cubes.shrink 1 D.Y₂) (s 0) 0 fun h' ↦ hi' (Cubes.shrink_subset 1 D.Y₂ h')
          exact (mem_filter.1 hi).2.2 h₀
      have hxY₂ : x ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := CubeGrid.unionSites_mono hsub hx₂.1
      refine hxY (mem_inter.2 ⟨mem_sdiff.2 ⟨hxY₂, fun hx₃ ↦ ?_⟩, hxW⟩)
      obtain ⟨X, hX, hxX⟩ : ∃ X ∈ S.ξ.treated, x ∈ S.t.1.label.oldNbhd X ((S.op n).oldOrder n) 2 := mem_chainNbhd.1 hx₃
      exact hbox X hX ((S.A.h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox (oldNbhd_mono (by norm_num) hxX))
    rw [h₁]
    simp [Ad]

/-- **The points over the family of an argument with the links of each stage** (Core, `prop:membership-operation`, `def:chain-base`, `def:chain-entries`): the family of the argument, valid links `Λ` at every stage in `𝒟`, the points `v` with these links and with good second frames wherever there are any, and the clauses of a family of points up to the second link. The number `t₁` bounds the data of the label and the field of the second link. -/
structure OperationSetting.AreLinkedPoints {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (Cb : ℝ) (ν : LinkNumbers (N := N)) (b₀ t t₁ tΛ τ₀ ς : ℝ) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx)
    (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) : Prop where
  argument : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz
  reference_le : 0 ≤ t ∧ t ≤ t₁
  box_nonneg : 0 ≤ tΛ
  base_le : 0 < τ₀ ∧ τ₀ ≤ t₁
  error_le : 0 ≤ 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ∧ 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ K.Cς * S.Φ.ρ.ρ₀ n
  source_le : ς ≤ K.Cς * S.Φ.ρ.ρ₀ n
  valid : ∀ D ∈ 𝒟, (Λ D).IsValid fc D ν b₀ (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ ς Yp Pz Fz
  points : S.ArePoints 𝒟 Yp fc Pz Fz Λ v
  family : S.Φ.IsPointFamily S.A 𝒟 (Real.exp K.κ₁) K.ν K.m (flowGaugeRadius B.hr B.hG B.L) K.cb (fun j ↦ K.Cς * a.ε j) t t₁ τ₀ (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) ς p Pz Fz v

/-- **The points of the stages are a family of points** (Core, `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings there are links `Λ` of all stages and points `v` over the family of an argument, with these links and with good second frames wherever there are any, which are a family of points up to the second link. The number `t₁` of the data of the label and of the field of the second link is `ϑ`. The factor `b₀` of the constraint fields is chosen after `ϑ`, the constant `C_b` before the block size, and the bound of `a_⋆` after all constants. -/
theorem forSmall_pointFamily [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) (Cρ : ℝ) :
    ∃ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cl Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 16 ≤ b₀ K) ∧
      ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ →
      ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cs K.sourceFree Cb ≤ K.m.C₂₈ → Cs K.sourceFree Cb ≤ K.m.C₄₀ → Cs K.sourceFree Cb ≤ K.Cς →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 15 * c ≤ K.cb → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          ∃ (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ), S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v := by
  classical
  obtain ⟨b₀, hb₀, HF⟩ := forSmall_secondForm B hϑ
  obtain ⟨ϑ₀, hϑ₀, HC⟩ := forSmall_secondClause B
  obtain ⟨ϑ', hϑ'⟩ : ∃ ϑ' : OperationConstants G B → ℝ, ϑ' = fun K ↦ min (ϑ K) (ϑ₀ K) := ⟨_, rfl⟩
  have hϑ'₀ (K : OperationConstants G B) : 0 < ϑ' K := hϑ' ▸ lt_min (hϑ K) (hϑ₀ K)
  have hϑ'₁ (K : OperationConstants G B) : ϑ' K ≤ ϑ K := hϑ' ▸ min_le_left _ _
  have hϑ'₂ (K : OperationConstants G B) : ϑ' K ≤ ϑ₀ K := hϑ' ▸ min_le_right _ _
  obtain ⟨ν, w₀, m₁, ε₁, ϱ₀, e₁, Cr₁, Ca, hε₁, HL⟩ := forSmall_argumentLinks B hβ hA₀ hϑ'₀ b₀ Cρ
  obtain ⟨m₂, ε₂, Cr₂, Cc, hε₂, HB⟩ := forSmall_componentBounded B Cρ
  obtain ⟨m₃, ε₃, hε₃, HD⟩ := forSmall_labelBounded B
  -- the number of the sources
  obtain ⟨Cl, hCl⟩ : ∃ Cl : OperationConstants G B → ℝ → ℝ, Cl = fun K Cb ↦ max (Ca K Cb) (Cc K Cb) := ⟨_, rfl⟩
  have hCa (K : OperationConstants G B) (Cb : ℝ) : Ca K Cb ≤ Cl K Cb := hCl ▸ le_max_left _ _
  have hCc (K : OperationConstants G B) (Cb : ℝ) : Cc K Cb ≤ Cl K Cb := hCl ▸ le_max_right _ _
  obtain ⟨m₄, e₄, ε₄, Cr₄, C₄₀, hε₄, HC⟩ := HC ν Cl (b₀ := b₀) hb₀
  obtain ⟨Ce, hCe⟩ : ∃ Ce : OperationConstants G B → ℝ → ℝ, Ce = fun K Cb ↦ 6400 * |K.B₈| * ((B.L : ℝ) ^ K.e) ^ 7 * (|Cb| * |Cρ|) := ⟨_, rfl⟩
  refine ⟨ν, b₀, w₀, max (max m₁ m₂) (max m₃ m₄), min (min ε₁ ε₂) (min ε₃ ε₄), ϱ₀, fun K Cb ↦ max (e₁ K Cb) e₄, fun K ↦ max (Cr₁ K) (max (Cr₂ K) (Cr₄ K)), Cl, fun K Cb ↦ max (max (Cl K Cb) (Ce K Cb)) (max (ν K.sizeFree).C₂₈ (C₄₀ K)),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), hb₀, fun K hW hm hε hη hϱ Cb hCb₀ hCb he hC₂₈ hC₄₀ hCς ↦ ?_⟩
  have hm₁ : m₁ ≤ K.eMc := ((le_max_left m₁ m₂).trans (le_max_left _ _)).trans hm
  have hm₂ : m₂ ≤ K.eMc := ((le_max_right m₁ m₂).trans (le_max_left _ _)).trans hm
  have hm₃ : m₃ ≤ K.eMc := ((le_max_left m₃ m₄).trans (le_max_right _ _)).trans hm
  have hm₄ : m₄ ≤ K.eMc := ((le_max_right m₃ m₄).trans (le_max_right _ _)).trans hm
  have hε₁' : min (min ε₁ ε₂) (min ε₃ ε₄) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hKε₂ : K.nb.ε ≤ ε₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKε₃ : K.nb.ε ≤ ε₃ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKε₄ : K.nb.ε ≤ ε₄ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₁ : K.nb.η ≤ ε₁ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right hε₁' K.hε.1.le)
  have hCb₁ : Cr₁ K.sizeFree ≤ Cb := (le_max_left _ _).trans hCb
  have hCb₂ : Cr₂ K.sizeFree ≤ Cb := ((le_max_left _ _).trans (le_max_right _ _)).trans hCb
  have hCb₄ : Cr₄ K.sizeFree ≤ Cb := ((le_max_right _ _).trans (le_max_right _ _)).trans hCb
  have hClς : Cl K.sourceFree Cb ≤ K.Cς := ((le_max_left _ _).trans (le_max_left _ _)).trans hCς
  have hCeς : Ce K.sourceFree Cb ≤ K.Cς := ((le_max_right _ _).trans (le_max_left _ _)).trans hCς
  have hC₂₈' : (ν K.sizeFree).C₂₈ ≤ K.m.C₂₈ := ((le_max_left _ _).trans (le_max_right _ _)).trans hC₂₈
  have hC₄₀' : C₄₀ K.sourceFree ≤ K.m.C₄₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hC₄₀
  obtain ⟨a₀, ha₀, HB⟩ := HB K hm₂ hKε₂ Cb hCb₀ hCb₂ ((hCc _ _).trans hClς)
  refine ⟨a₀, ha₀, fun aₛ haₛ haₛ' T f c ϖ hf hc hcb hϖ h₁ h₂ h₃ h₄ ↦ ?_⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  -- the smallness of `ρ₀` for the second link
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ν K.sizeFree).ϑ₄ / ((B.L : ℝ) ^ K.e * (|Cl K.sourceFree Cb| + 1)) := ⟨_, rfl⟩
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by norm_num : 0 < 28).trans_le B.hL
  have hQ : 0 < (B.L : ℝ) ^ K.e * (|Cl K.sourceFree Cb| + 1) := mul_pos (pow_pos hL₀ _) (by positivity)
  have hδ₀ : 0 < δ := hδ ▸ div_pos (ν K.sizeFree).pos.2 hQ
  have hbasic := forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hδ₀ 8
  have hnumbers : ForSmall T fun a C ↦ ∀ j ≤ C.k, a.α₀ j = T.Cα₀ * a.ĝ j * logInv (a.ĝ j) ^ T.q₀ ∧ a.α₁ j = T.Cα₁ * a.ĝ j * logInv (a.ĝ j) ^ T.q₁ :=
    hbasic.imp fun γ₀ ⟨g₁, g₂, _⟩ ↦ ⟨g₁, g₂, fun γ hγ hγ' {a C} h₀ j hj ↦ ⟨h₀.α₀_eq j hj, h₀.α₁_eq j hj⟩⟩
  have G₁ := HL K hW hm₁ (hε.trans hε₁') hη₁ hϱ Cb hCb₁ ((le_max_left _ _).trans he) T f c ϖ hf hc hcb hϖ h₁ h₂ h₃ h₄
  have G₂ := HB aₛ haₛ haₛ' T f c ϖ hf hc hcb hϖ h₁ h₂ h₃ h₄
  have G₃ := HD K hm₃ hKε₃ (ϑ K) (hϑ K) T f c ϖ hf h₁ h₂ h₃
  have G₄ := HC K hm₄ ((le_max_right _ _).trans he) hKε₄ hC₂₈' hC₄₀' Cb hCb₀.le hCb₄ T f c ϖ hf hc hcb hϖ h₁ h₂ h₃
  have G₅ := HF ν Cl K Cb T f c ϖ hf h₁ h₂ h₃
  refine (((((hbasic.and hnumbers).and G₁).and G₂).and G₃).and (G₄.and G₅)).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz hArg ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨hpos, hsm, -, -, hRw⟩, heqs⟩, I₁⟩, I₂⟩, I₃⟩, I₄, I₅⟩ := hall
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hR : 8 ≤ C.R n := hRw n hn
  have hM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [CubeSystem.M, S.hCe, S.hCL, Nat.cast_pow]
  have hα₀ : 0 < a.α₀ n := (hpos n hn).2.2.2.2.1
  have hα₁ : 0 < a.α₁ n := (hpos n hn).2.2.2.2.2
  have hρ₀e : S.Φ.ρ.ρ₀ n = a.α₀ n / f := by
    rw [S.hρ]
    change a.α₀ (min n C.k) / f = a.α₀ n / f
    rw [min_eq_left hn]
  have hρ₁e : S.Φ.ρ.ρ₁ n = a.α₁ n / f := by
    rw [S.hρ]
    change a.α₁ (min n C.k) / f = a.α₁ n / f
    rw [min_eq_left hn]
  have hρ₀ : 0 < S.Φ.ρ.ρ₀ n := hρ₀e ▸ div_pos hα₀ hf₀
  have hρ₁ : 0 < S.Φ.ρ.ρ₁ n := hρ₁e ▸ div_pos hα₁ hf₀
  have hρ₀δ : S.Φ.ρ.ρ₀ n ≤ δ := (hρ₀e ▸ div_le_self hα₀.le hf : S.Φ.ρ.ρ₀ n ≤ a.α₀ n).trans (hsm n hn).2.2.2.1
  have hρ₁₀ : S.Φ.ρ.ρ₁ n ≤ |Cρ| * S.Φ.ρ.ρ₀ n := by
    obtain ⟨j₀, j₁⟩ : a.α₀ n = T.Cα₀ * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ ∧ a.α₁ n = T.Cα₁ * a.ĝ n * logInv (a.ĝ n) ^ T.q₁ := heqs n hn
    have hz : 0 ≤ a.ĝ n * logInv (a.ĝ n) ^ T.q₀ := by
      have q₁ : 0 < T.Cα₀ * (a.ĝ n * logInv (a.ĝ n) ^ T.q₀) := by
        rw [← mul_assoc, ← j₀]
        exact hα₀
      exact (pos_of_mul_pos_right q₁ T.Cα₀_pos.le).le
    have j₂ : a.α₁ n ≤ |Cρ| * a.α₀ n := by
      have q₁ : T.Cα₁ ≤ |Cρ| * T.Cα₀ := h₄.trans (mul_le_mul_of_nonneg_right (le_abs_self _) T.Cα₀_pos.le)
      have q₂ : T.Cα₁ * (a.ĝ n * logInv (a.ĝ n) ^ T.q₀) ≤ |Cρ| * T.Cα₀ * (a.ĝ n * logInv (a.ĝ n) ^ T.q₀) := mul_le_mul_of_nonneg_right q₁ hz
      rw [j₁, j₀, h₃]
      linarith only [q₂]
    rw [hρ₁e, hρ₀e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right j₂ hf₀.le
  have hMς : C.M * (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ := by
    have q₁ : S.Φ.ρ.ρ₀ n * ((B.L : ℝ) ^ K.e * (|Cl K.sourceFree Cb| + 1)) ≤ (ν K.sizeFree).ϑ₄ := (le_div_iff₀ hQ).1 (hδ ▸ hρ₀δ)
    have q₂ : Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ (|Cl K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hρ₀.le
    have q₃ : (B.L : ℝ) ^ K.e * (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (B.L : ℝ) ^ K.e * ((|Cl K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left q₂ (pow_pos hL₀ _).le
    rw [hM]
    linarith only [q₁, q₃]
  have hB₈ : 0 ≤ K.B₈ := zero_le_one.trans K.hfree.one_le
  have herr : 0 ≤ 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ∧ 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ K.Cς * S.Φ.ρ.ρ₀ n := by
    have q₀ : 0 ≤ 6400 * K.B₈ * (C.M : ℝ) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) hB₈) (by positivity)
    refine ⟨mul_nonneg q₀ (mul_nonneg hCb₀.le hρ₁.le), ?_⟩
    have q₁ : Cb * S.Φ.ρ.ρ₁ n ≤ Cb * (|Cρ| * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left hρ₁₀ hCb₀.le
    have q₂ : 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * (|Cρ| * S.Φ.ρ.ρ₀ n)) := mul_le_mul_of_nonneg_left q₁ q₀
    have q₃ : Ce K.sourceFree Cb = 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * |Cρ|) := by
      rw [hCe, hM]
      change 6400 * |K.B₈| * ((B.L : ℝ) ^ K.e) ^ 7 * (|Cb| * |Cρ|) = 6400 * K.B₈ * ((B.L : ℝ) ^ K.e) ^ 7 * (Cb * |Cρ|)
      rw [abs_of_nonneg hB₈, abs_of_pos hCb₀]
    have q₄ : Ce K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ K.Cς * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right hCeς hρ₀.le
    rw [q₃] at q₄
    linarith only [q₂, q₄]
  have hςς : Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ K.Cς * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right hClς hρ₀.le
  -- the links of the stages
  obtain ⟨-, I₁⟩ := I₁ n S
  obtain ⟨t, tΛ, τ₀, ht, htΛ, hτ₀, I₁⟩ := I₁ 𝒟 Yp fc p Pz Fz hArg
  have hΛ (D : S.t.1.label.ChainDomains) : ∃ Λ : S.StageLinks, D ∈ 𝒟 → Λ.IsValid fc D (ν K.sizeFree) (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) Yp Pz Fz := by
    by_cases hD : D ∈ 𝒟
    · obtain ⟨m, hr, hlm, hZ, hZ₂, hself, W, form, 𝔄, g₀, g₂, F₃, hLF⟩ := I₁ D hD
      exact ⟨⟨m, W, form, 𝔄, g₀, g₂, F₃⟩, fun _ ↦ OperationSetting.StageLinks.IsValid.mono_source (Λ := ⟨m, W, form, 𝔄, g₀, g₂, F₃⟩) ⟨hr, hlm, hZ, hZ₂, hself, hLF⟩ (mul_le_mul_of_nonneg_right (hCa _ _) hρ₀.le)⟩
    · obtain ⟨Z⟩ : Nonempty (MinimiserCentre G C.toScales) := ⟨⟨fun _ _ _ ↦ 1, fun _ _ ↦ 1, 0, 0⟩⟩
      exact ⟨⟨⟨Z, Z, 0, 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 0, 0⟩, fun _ _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, fun z _ ↦ S.firstFrame Yp (Pz z) (Fz z)⟩, fun h ↦ absurd h hD⟩
  choose Λ hΛ using hΛ
  obtain ⟨v, hv⟩ : ∃ v : ℂ → S.A.TermPiecePoint, S.ArePoints 𝒟 Yp fc Pz Fz Λ v := S.exists_arePoints 𝒟 Yp fc Pz Fz Λ
  refine ⟨Λ, v, t, tΛ, τ₀, hArg, ⟨ht.1, ht.2.trans (hϑ'₁ K)⟩, htΛ, ⟨hτ₀.1, hτ₀.2.trans (hϑ'₁ K)⟩, herr, hςς, hΛ, hv, ?_⟩
  have hY (D : S.t.1.label.ChainDomains) (hD : D ∈ 𝒟) := (S.isPieceGeometry hR).outerStageDomains (D := D) (hArg.stage D hD).1
  have hpair (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hv.pair_eq z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1]
    rw [Config.cast_cast, Config.cast_rfl]
  -- the clause `component`
  have hcomp : ∀ D ∈ 𝒟, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X (hX : X ∈ S.ξ.treated), (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ →
      S.A.IsComponentBounded hX K.nb.Kd K.nb.ε (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) (fun j ↦ K.Cς * a.ε j) (v (y * Complex.I)).F.pairConfig ((v (y * Complex.I)).f X) := fun D hD y hy X hX hXY ↦ by
    rw [hv.fields_eq, hpair]
    exact I₂ n S haS 𝒟 Yp fc p Pz Fz hArg (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) (mul_le_mul_of_nonneg_right (hCc _ _) hρ₀.le) D hD y hy X hX (CubeGrid.unionSites_subset_unionSites.1 hXY)
  exact {
    at_I := hArg.at_I
    fixed := hArg.fixed
    analytic := hArg.analytic
    real := hArg.real
    mem := hArg.mem
    pair := fun z ↦ by
      have h := S.pair_firstFrame Yp (Pz z) (Fz z)
      rw [hv.pair_eq z]
      exact ⟨h.1, fun D hD b hb ↦ h.2 b (by rw [← (hArg.stage D hD).2]; exact hb)⟩
    fields := fun z ↦ ⟨(hv.fields_eq z).trans (hv.fields_eq Complex.I).symm, (hv.inner_eq z).trans (hv.inner_eq Complex.I).symm⟩
    geometry := S.isPieceGeometry hR
    pos := by
      rw [S.hκ]
      exact one_pos.trans_le K.hκ₁
    families := hArg.pairFunction
    label := fun D hD s hs y hy X hX i hi b hb ↦ by
      obtain ⟨hX₁, hX₂⟩ := mem_componentsIn.1 hX
      have hX₃ : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := hX₂.trans ((hY D hD).1 ▸ (hY D hD).2.1)
      have h := (I₃ n S X hX₁ (Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n) hςς (v (y * Complex.I)).F.pairConfig ((v (y * Complex.I)).f X) (hcomp D hD y hy X hX₁ hX₃) i hi).mono (singleton_subset_iff.2 hb) le_rfl
      have hlab : ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I))).labelData X = (S.A.h𝒳 X hX₁).pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX₁).lastStageData S.A.hL S.A.𝔫 (C.complexAverages (v (y * Complex.I)).F.pairConfig n)
          (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (v (y * Complex.I)).F.pairConfig n)) ((v (y * Complex.I)).f X).box ((v (y * Complex.I)).f X).old.toComplex) (((v (y * Complex.I)).f X).starForms S.t.1.label X) 0 := dite_eq_left hX₁
      rw [hlab]
      exact h
    component := fun D hD y hy X hX hX' ↦ by
      rw [S.hnb]
      exact hcomp D hD y hy X hX' (mem_componentsIn.1 hX).2
    second_form := fun D hD s hs y hy b hb ↦ by
      have hσ : pieceParameterLine s (y * Complex.I) ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := pieceParameterLine_mem_ball hs hy
      have hpt := ((hΛ D hD).family.point y hy).self_of_nhds (v (y * Complex.I)) (hv.pair_eq _) (hv.fields_eq _) (hv.first_eq _ D hD) (pieceParameterLine s (y * Complex.I)) hσ
      exact I₅ n S fc D (Λ D).m (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ _ _ _ (v (y * Complex.I)) (pieceParameterLine s (y * Complex.I)) (hArg.stage D hD).1 (mul_nonneg hCb₀.le hρ₁.le) ht.1 htΛ (hΛ D hD).maps hpt b hb
    second := fun D hD s hs ↦ by
      obtain ⟨gc₀, gc₂, hgc, hgc', hself₁, hself₂⟩ := (hΛ D hD).self
      obtain ⟨Zr, h₀, v₀, A₀', θ, χ₂, Bf, 𝔄, y₃, 𝒜, y₂, J, E, u₀, k₃, h, υ, gJ, k₂, -, H⟩ := I₄ n S hMς 𝒟 Yp fc p Pz Fz hArg D hD t tΛ τ₀ (ht.2.trans (hϑ'₂ K)) htΛ (hτ₀.2.trans (hϑ'₂ K)) (Λ D).m (hΛ D hD).radius.2 (hΛ D hD).maps (hΛ D hD).first (hΛ D hD).second gc₀ gc₂ hgc hgc' hself₁ hself₂
        (Λ D).W (Λ D).form (Λ D).𝔄 (Λ D).g₀ (Λ D).g₂ (Λ D).F₃ (hΛ D hD).family v hv.fields_eq hv.pair_eq (fun z ↦ hv.first_eq z D hD) s hs
        (fun y hy x hx hx' μ ↦ S.Ad_form₁_eq_of_near_boundary hW hR (hArg.stage D hD).1 (v := (Λ D).m.v) (k := (Λ D).secondGauge D (y * Complex.I) ((v (y * Complex.I)).outerPieceArguments D (pieceParameterLine s (y * Complex.I)))) (hv.second (y * Complex.I) D hD (pieceParameterLine s (y * Complex.I))).gauge_eq hx hx' μ)
      rw [hv.fields_eq Complex.I]
      exact ⟨Zr, h₀, v₀, A₀', θ, χ₂, Bf, 𝔄, y₃, 𝒜, y₂, J, E, u₀, k₃, h, υ, gJ, k₂, H⟩ }

end CoreLean.WilsonLoop

end
