module

public import CoreLean.WilsonLoop.Core.OperationBoxPair
public import CoreLean.WilsonLoop.Core.OperationBoxReal
public import CoreLean.WilsonLoop.Core.OperationJointForm
public import CoreLean.WilsonLoop.Core.OperationThirdReal

/-!
# The third field at the real members of the family of an argument

Core, `prop:chain-membership`(iii), `prop:membership-operation`, `prop:parameter-field`(i): the third field is real at the real members near zero, along the lines of the parameters of the pieces.

* `forSmall_realThirdForm`: **the third field has values in `𝔤` at the real members**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField ParamExp Label Label.TermPieceChain OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The third field is real at the real members** (Core, `prop:chain-membership`(iii), `prop:membership-operation`, `prop:parameter-field`(i)): for small couplings, if the second frames of the points are good near the real pair at zero, the third field has values in `𝔤` at the real members near zero, along the lines of the parameters of the pieces. -/
theorem forSmall_realThirdForm [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ),
      ∃ (w₀ m₀ : ℕ) (ε₀ : ℝ) (bc : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℕ) (Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧
        ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.cb ≤ bc K.boundaryFree → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → e₀ K.sizeFree ≤ K.e →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar ≤ a₀ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            (∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, ((0 : ℝ) : ℂ) * Complex.I), S.IsGoodFrame (v q.2) D ((v q.2).pieceFrames D q.1).second) →
            ∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ᶠ x : ℝ in 𝓝 0, ∀ μ w, ((v x).outerPieceArguments D (pieceParameterLine σ₀ x)).form₁ μ w ∈ G.lie := by
  classical
  obtain ⟨rs, hrs, Hre⟩ := forSmall_eventually_thirdField_mem_lie B
  obtain ⟨w₀, e₀, Dc, -, Hth⟩ := forSmall_thirdField B hβ hA₀ hrs
  obtain ⟨m₁, ε₁, bc, ϑ', hε₁, hbc, hϑ', H⟩ := (Hth.and Hre).exists_bound
  obtain ⟨m₂, Cr₂, Hbox⟩ := forSmall_boxPairProperty B
  obtain ⟨m₄, Cr₄, Href⟩ := forSmall_boxReference_mem_carrier B
  refine ⟨ϑ', hϑ', fun {ϑ} hϑ ν b₀ Cs ↦ ⟨w₀, max m₁ (max m₂ m₄), ε₁, bc, e₀, fun K ↦ max (Cr₂ K) (Cr₄ K), hε₁, hbc, fun K hW hm hε hcb Cb hCb hCr he ↦ ?_⟩⟩
  have hW₀ : K.AreWalkNumbers 0 := ⟨Nat.zero_le _, hW.radius, hW.blockSize⟩
  obtain ⟨f₀, cf, hf₀, hcf, H⟩ := H K ((le_max_left _ _).trans hm) hε hcb
  refine ⟨f₀, cf, ϑ' K, hf₀, hcf, hϑ' K, fun T f c ϖ hf hc hcc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hf₁ : 1 ≤ f := hf₀.trans hf
  have hτ : 0 < 1 / (16 * c) := by positivity
  have G₂ := Hbox K (((le_max_left _ _).trans (le_max_right _ _)).trans hm) Cb ((le_max_left _ _).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  have G₄ := Href K (((le_max_right _ _).trans (le_max_right _ _)).trans hm) Cb ((le_max_right _ _).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  refine ((G₂.and G₄).and ((H T f c ϖ hf hc hcc hϖ h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP hgood D hD σ₀ hσ₀ ↦ ?_
  obtain ⟨⟨g₂, g₄⟩, H, hpos, hsm, -, -, hRw⟩ := hall
  have hf' : 0 < f := one_pos.trans_le hf₁
  have hR : 8 ≤ C.R n := hRw n S.t.1.label.ord_le
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf'
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf'
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have hρ₀' : S.Φ.ρ.ρ₀ n ≤ 1 / (16 * c) := by
      rw [S.hρ]
      exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf₁).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left hρ₀' hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hϑK : ϑ K ≤ ϑ' K := (hϑ K).2
  have hArg : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz := hP.argument
  have hvf (z : ℂ) : (v z).f = fc := hP.points.fields_eq z
  have hz (z : ℂ) : ((1 : ℝ) : ℂ) * z = z := by rw [Complex.ofReal_one, one_mul]
  have hI₁ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [hzero]
    exact Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hP.points.pair_eq z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  have hY₂p : D.Y₂ ⊆ Yp := by
    obtain ⟨-, -, hD₂₃, hD₃, -, -, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hArg.stage D hD).1
    have k₁ : ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y := (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans hD₂₃).trans (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans hD₃)
    rw [← (hArg.stage D hD).2]
    exact CubeGrid.unionSites_subset_unionSites.1 k₁
  have hXp {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) : X ⊆ Yp := (CubeGrid.unionSites_subset_unionSites.1 h).trans hY₂p
  -- the operation with the family of the argument, and its second link
  obtain ⟨L, e₁, e₂, e₃, e₄⟩ := hP.link_rescale 1 hI₁ D hD σ₀ hσ₀
  obtain ⟨Kth, Kre⟩ := H n ((hArg.rescale hI₁).family (v := (fun z ↦ v (((1 : ℝ) : ℂ) * z))) (fun z ↦ hP.points.fields_eq (((1 : ℝ) : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale 1 hI₁) hD hσ₀) hϑK (hP.base_le.2.trans hϑK) haS
  have hhalf : ∀ X ∈ S.ξ.treated, S.t.1.label.IsBoxHalfRegular (S.op n) X S.A.𝔫 (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).oldField := by
    rw [hvf]
    exact hArg.halfRegular
  have hboxes : ∃ tΛ : ℝ, S.t.1.label.IsSecondBoxes (S.op n) S.ξ.treated D.Y₂ ((1 + K.ν.βd) / 2) tΛ (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).base.toConfig L.h₀ L.v₀ L.A₀ := by
    rw [hvf, e₁, e₂, e₃]
    exact ⟨tΛ, (hP.valid D hD).maps.boxes⟩
  have hargs : ∃ Cb : ℝ, S.IsArgumentFamily Cb 𝒟 Yp (v (((1 : ℝ) : ℂ) * Complex.I)).f (Pz (((1 : ℝ) : ℂ) * Complex.I)) (fun z ↦ Pz (((1 : ℝ) : ℂ) * z)) (fun z ↦ Fz (((1 : ℝ) : ℂ) * z)) := by
    rw [hvf]
    exact ⟨Cb, hArg.rescale hI₁⟩
  -- the glued pair at zero near the surface
  have hth := Kth hW he hArg.readsCurrent L hhalf hboxes hargs 0 hI₀
  rw [hzero] at hth
  obtain ⟨F₀, k₁, k₂, -, -, -, -, hsurf, -⟩ := hth
  -- the boxes at zero and at the real members
  have hbox₀ : ∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → ∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (v (((1 : ℝ) : ℂ) * 0)).F.pairConfig n) ϑ := fun X hX hXY ↦ by
    have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) := hArg.isMember hc.le hcρ hI₀
    obtain ⟨ϑb, hϑb⟩ := g₂ n S 𝒟 Yp fc .strict (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) hmem X hX (hXp hXY)
    rw [← hU, hzero] at hϑb
    rw [hz]
    exact ⟨ϑb, hϑb⟩
  have hboxr : ∀ᶠ x : ℝ in 𝓝 0, ∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) →
      (∀ b ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X), C.IsAverageDefined n S.t.1.label.ord_le (v (((1 : ℝ) : ℂ) * (x : ℂ))).F.pairConfig b ∧ C.complexAverages (v (((1 : ℝ) : ℂ) * (x : ℂ))).F.pairConfig n b.1 b.2 ∈ G.carrier) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi, S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (v (((1 : ℝ) : ℂ) * (x : ℂ))).F.pairConfig n) i b.1 b.2 ∈ G.carrier := by
    filter_upwards [hof.eventually (hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hI₀), hArg.real] with x hxm hxr X hX hXY
    rw [hz, hU]
    exact g₄ n S 𝒟 Yp fc .large (Pz x) (Fz x) hxm (fun μ y ↦ (hxr.1 μ y).1) X hX (hXp hXY)
  have hre := Kre hW₀ L hhalf hboxes hargs hbox₀ hboxr F₀.config (k₂.symm.trans (congrArg (fun g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ F₀.config.gauge g) k₁)) hsurf
  -- the good frames along the line of the parameters
  have hline : Tendsto (fun x : ℝ ↦ (pieceParameterLine σ₀ (x : ℂ), (x : ℂ))) (𝓝 0) (𝓝 (pieceParameterLine σ₀ (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I)) := by
    have h : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine σ₀ z, z)) (((0 : ℝ) : ℂ) * Complex.I) := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine σ₀ _ j a).prod analyticAt_id
    exact h.continuousAt.tendsto.comp hof
  have hσ₁ : pieceParameterLine σ₀ (((0 : ℝ) : ℂ) * Complex.I) ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := pieceParameterLine_mem_ball hσ₀ hI₀
  have hball : ∀ᶠ x : ℝ in 𝓝 0, pieceParameterLine σ₀ (x : ℂ) ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := (continuousAt_fst.tendsto.comp hline).eventually (isOpen_ball.mem_nhds hσ₁)
  filter_upwards [hre, hline.eventually (hgood D hD _ hσ₁), hball] with x h hg hs μ w
  have hsec : S.IsSecondFrameAt (v x) D (pieceParameterLine σ₀ (x : ℂ)) (Λ D).m.v ((Λ D).secondGauge D x ((v x).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ)))) ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second := hP.points.second x D hD _
  have hin : (v x).inner = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig := hP.points.inner_eq x
  have hgauge : ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ L.v₀ (L.k₂ x) := by
    have h₁ : L.k₂ x = (Λ D).secondGauge D (((1 : ℝ) : ℂ) * (x : ℂ)) ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))) := e₄ x
    rw [h₁, e₂, hz]
    exact hsec.gauge_eq
  have hconf : ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.pairConfig = S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f) ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ)))) (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).oldField).toConfig := by
    have h₁ := hsec.config_eq
    rw [hin, hvf] at h₁
    rw [hvf, hz]
    exact h₁
  have hentry (μ : Fin 4) (y : Site C.size) : ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.pairEntry (C.spacing 0 : ℂ) μ y = S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f) ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ)))) (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).oldField).toConfig (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f) ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))))) μ y := by
    have h₁ := hsec.entry_eq μ y
    rw [hin, hvf] at h₁
    rw [hvf, hz]
    exact h₁
  have hsmall := ParameterFamilies.IsSmallSource.of_factor_le (a := 16) (a' := 1) (hg.small _ hs) (by norm_num)
  have hsmall' : (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D (pieceParameterLine σ₀ (x : ℂ))).s₁ ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second 1
      (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.pairConfig (((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.pairEntry (C.spacing 0 : ℂ)))
      (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second.pairConfig) := by
    rw [hvf, hz, ← hvf x]
    exact hsmall
  have hmem : S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D (pieceParameterLine σ₀ (x : ℂ))).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v (((1 : ℝ) : ℂ) * (x : ℂ))).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second μ w ∈ G.lie :=
    h ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second hgauge hconf hentry hg.mem_complexified (pieceParameterLine σ₀ (x : ℂ)) (fun j i ↦ pieceParameterLine_im σ₀ x j i) (hg.defined _ hs) hsmall' μ w
  rw [hvf, hz, ← hvf x] at hmem
  have hform : ((v x).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))).form₁ = S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D (pieceParameterLine σ₀ (x : ℂ))).s₁ S.A.E.label
      ((S.A.centre.chainOf S.ξ.treated (v x).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v x).outerPieceArguments D (pieceParameterLine σ₀ (x : ℂ))) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) ((v x).pieceFrames D (pieceParameterLine σ₀ (x : ℂ))).second :=
    S.thirdField_eq_of_isGoodFrame hArg.pairFunction hs hsec hsec hg hg.mem_complexified (hg.defined _ hs) hsmall
  rw [hform]
  exact hmem

end CoreLean.WilsonLoop

end
