module

public import CoreLean.WilsonLoop.Core.ComplexMoveNear
public import CoreLean.WilsonLoop.Core.GluedConfigOperation
public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.OperationBoxPair
public import CoreLean.WilsonLoop.Core.OperationBoxReal
public import CoreLean.WilsonLoop.Core.OperationGoodFrames
public import CoreLean.WilsonLoop.Core.OperationJointLinks
public import CoreLean.WilsonLoop.Core.OperationLabelReal
public import CoreLean.WilsonLoop.Core.OuterOperationCharts

/-!
# The data of the third link over the family of an argument

Core, `def:chain-pair`(iii)–(v), `prop:chain-membership`(iii), `prop:membership-operation`: the data of the third link are holomorphic in the parameters of the pieces and the member together, with values in `G^c`, and the data of the label are real at the real members.

* `forSmall_jointThirdData`: **the data of the third link near a member of the segment and near parameters of the pieces, and at the real members**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField ParamExp Label Label.TermPieceChain OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The data of the label on `Y₁` and the data of a component do not depend on the parameters of the pieces (Core, `def:chain-fields`): the parameters enter the arguments of the chain through its three fields only. -/
private theorem pairLabelData_congr {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (Z : S.t.1.label.ChainCentre G) (u : S.A.TermPiecePoint) (D : S.t.1.label.ChainDomains) (s s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) :
    Z.pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s) D.Y₁ = Z.pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s') D.Y₁ := by
  have key (H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size) :
      Z.pairLabelData (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.pairArguments (P := (S.op n)) S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre u.F.pairConfig u.f H₁ H₂ H₃) D.Y₁ =
        Z.pairLabelData (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.pairArguments (P := (S.op n)) S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre u.F.pairConfig u.f H₁' H₂' H₃') D.Y₁ := rfl
  rw [TermPiecePoint.outerPieceArguments, TermPiecePoint.outerPieceArguments]
  exact key _ _ _ _ _ _

/-- **The data of the third link in the parameters and the member together** (Core, `def:chain-pair`(iii)–(v), `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings, over the family of an argument whose third field has values in `𝔤^c`, is at most `ϑ` in the units of the layers at the members of the segment, and is holomorphic in the parameters of the pieces and the member together, the data of the third link are so too, with values in `G^c`, and the data of the label are in `G` at the real members. -/
theorem forSmall_jointThirdData [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), (∀ K, 16 ≤ b₀ K) →
      ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ) (bc Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → K.cb ≤ bc K.boundaryFree → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar ≤ a₀ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            (∀ D ∈ 𝒟, ∀ σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              (∀ μ x, ((v (y * Complex.I)).outerPieceArguments D σ).form₁ μ x ∈ G.lieC) ∧
              (∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)), S.t.1.label.toDomainSeq.spacingAt b.2 * ‖((v (y * Complex.I)).outerPieceArguments D σ).form₁ b.1 b.2‖ ≤ ϑ K) ∧
              (∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ, (y : ℂ) * Complex.I), ∀ μ x, ((v q.2).outerPieceArguments D q.1).form₁ μ x ∈ G.lieC) ∧
              ∀ μ x, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₁ μ x) (σ, (y : ℂ) * Complex.I)) →
            (∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport),
              AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) ∧
              ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), (v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 ∈ G.complexified) ∧
            ∀ D ∈ 𝒟, ∀ᶠ x : ℝ in 𝓝 0, ∀ σ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ, ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport), b ∈ S.t.1.label.toDomainSeq.layerBonds i hi →
              (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v x).outerPieceArguments D σ) D.Y₁ i b.1 b.2 ∈ G.carrier := by
  classical
  obtain ⟨ρa, hρa, Hgm⟩ := DomainSeq.exists_analyticAt_average_gaugedMove (N := N) (G := G) B.hG B.L
  obtain ⟨ρp, hρp, Hpair⟩ := DomainSeq.exists_analytic_averages (N := N) (G := G) B.hr B.hG B.L
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min ρa (1 / 1024) := ⟨_, rfl⟩
  have hθ₀ : 0 < θ := hθ ▸ lt_min hρa (by norm_num)
  have hθa : θ ≤ ρa := hθ ▸ min_le_left _ _
  have hθ₁ : θ ≤ 1 / 1024 := hθ ▸ min_le_right _ _
  obtain ⟨m₁, ε₁, bc, ϑ', hε₁, hbc, hϑ', H⟩ := ((forSmall_linkCharts B hρp (ϑ := fun _ ↦ θ) fun _ ↦ hθ₀).and (forSmall_eventually_pairLabelData_mem_carrier B)).exists_bound
  obtain ⟨m₂, Cr₂, Hbox⟩ := forSmall_boxPairProperty B
  obtain ⟨Cr₃, Hav⟩ := forSmall_areBoxFieldsDefined B
  obtain ⟨m₄, Cr₄, Href⟩ := forSmall_boxReference_mem_carrier B
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by norm_num : 0 < 28).trans_le B.hL
  refine ⟨fun K ↦ min (ϑ' K) K.m.ϑ, fun K ↦ lt_min (hϑ' K) K.hlink.pos, fun {ϑ} hϑ ν b₀ Cs hb₀ ↦ ?_⟩
  obtain ⟨m₃, e₁, ε₂, Cr₁, hε₂, Hlinks⟩ := forSmall_jointLinks B ν Cs hb₀
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) (B.L * B.Kₘ.R₂ * B.Kₘ.M₁)), e₁, min ε₁ ε₂, bc, fun K ↦ max (max (Cr₁ K) (Cr₄ K)) (max (Cr₂ K) (Cr₃ K)), lt_min hε₁ hε₂, hbc, fun K hm he hε hcb Cb hCb hCr ↦ ?_⟩
  obtain ⟨f₀, cf, hf₀, hcf, H⟩ := H K (((le_max_left _ _).trans (le_max_left _ _)).trans hm) (hε.trans (min_le_left _ _)) hcb
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := (((le_max_right _ _).trans (le_max_right _ _)).trans hm).trans (Nat.lt_pow_self hL₁).le
  -- the smallness of `ρ₀` for the second link
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ν K.sizeFree).ϑ₄ / ((B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1)) := ⟨_, rfl⟩
  have hQ : 0 < (B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1) := mul_pos (pow_pos hL₀ _) (by positivity)
  have hδ₀ : 0 < δ := hδ ▸ div_pos (ν K.sizeFree).pos.2 hQ
  refine ⟨f₀, cf, ϑ' K, hf₀, hcf, hϑ' K, fun T f c ϖ hf hc hcc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hf₁ : 1 ≤ f := hf₀.trans hf
  have hτ : 0 < min δ (1 / (16 * c)) := lt_min hδ₀ (by positivity)
  have G₁ := Hlinks K ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hm) he (hε.trans (min_le_right _ _)) Cb hCb.le (((le_max_left _ _).trans (le_max_left _ _)).trans hCr) T f c ϖ hf₁ hc hϖ h₁ h₂ h₃
  have G₂ := Hbox K (((le_max_right _ _).trans (le_max_left _ _)).trans hm) Cb (((le_max_left _ _).trans (le_max_right _ _)).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  have G₃ := Hav K Cb (((le_max_right _ _).trans (le_max_right _ _)).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  have G₄ := Href K ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hm) Cb (((le_max_right _ _).trans (le_max_left _ _)).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  refine ((((G₁.and G₂).and G₃).and G₄).and ((H T f c ϖ hf hc hcc hϖ h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP hform ↦ ?_
  obtain ⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩, H, hpos, hsm, -, -, hRw⟩ := hall
  -- the numbers
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf' : 0 < f := one_pos.trans_le hf₁
  have hR : 8 ≤ C.R n := hRw n hn
  have hM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [CubeSystem.M, S.hCe, S.hCL, Nat.cast_pow]
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf'
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf'
  have hρ₀τ : S.Φ.ρ.ρ₀ n ≤ min δ (1 / (16 * c)) := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf₁).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left (hρ₀τ.trans (min_le_right _ _)) hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hMς : C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ := by
    have q₁ : S.Φ.ρ.ρ₀ n * ((B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1)) ≤ (ν K.sizeFree).ϑ₄ := (le_div_iff₀ hQ).1 (hδ ▸ hρ₀τ.trans (min_le_left _ _))
    have q₂ : Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ (|Cs K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (hρ₀ n).le
    have q₃ : (B.L : ℝ) ^ K.e * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (B.L : ℝ) ^ K.e * ((|Cs K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left q₂ (pow_pos hL₀ _).le
    rw [hM]
    linarith only [q₁, q₃]
  have hϑK : ϑ K ≤ ϑ' K := (hϑ K).2.trans (min_le_left _ _)
  have hArg : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz := hP.argument
  have hvf (z : ℂ) : (v z).f = fc := hP.points.fields_eq z
  have hone : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hI₁ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [hzero]
    exact Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hP.points.pair_eq z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  have hgeo : S.A.IsPieceGeometry := S.isPieceGeometry hR
  -- what holds for one stage
  have main (D : S.t.1.label.ChainDomains) (hD : D ∈ 𝒟) :
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport), b ∈ S.t.1.label.toDomainSeq.layerBonds i hi → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        AnalyticAt ℂ (fun z : ℂ ↦ ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v z).outerPieceArguments D 0) D.Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport), b ∈ S.t.1.label.toDomainSeq.layerBonds i hi → (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v x).outerPieceArguments D 0) D.Y₁ i b.1 b.2 ∈ G.carrier) ∧
      S.t.1.label.toDomainSeq.IsBlockUnion (D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport), b ∉ S.t.1.label.toDomainSeq.layerBonds i hi → C.bondCells hi b ⊆ (D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) ∩ S.t.1.label.toDomainSeq.Ω i) ∧
      (D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) ⊆ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y := by
    have hst : S.A.IsPieceStage D := (hArg.stage D hD).1
    have hYp : D.Y = Yp := (hArg.stage D hD).2
    obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, hYu₂, -, -⟩ := hgeo.outerStageDomains (D := D) hst
    obtain ⟨-, he₁, hgr⟩ := hgeo.outerStageCollars S.hY₁ (D := D) hst
    have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
    have hYu : (C.cells n S.t.1.label.ord_le).IsUnion D.Y₁ := by rw [hD₁]; exact hgeo.cells
    have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.t.1.label.ord_le).unionSites X ∩ D.Y₁).Nonempty → (C.pi n S.t.1.label.ord_le).unionSites X ⊆ D.Y₁ := by rw [hD₁]; exact hgeo.outerPieceSaturated
    have hY₁₂ : D.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := by rw [hD₁]; exact hD₁₂
    obtain ⟨-, G₁, G₂, G₃, -, -⟩ := (S.isMinimiserSetting hMc).linkDomains hMc S.A.hL S.A.h𝒳 (P := (S.op n).toOperationParams) (Y₁ := D.Y₁) (Y₂ := (C.pi n S.t.1.label.ord_le).unionSites D.Y₂) hY₁ hYu hYX (CubeGrid.isUnion_unionSites _)
    have hY₂p : D.Y₂ ⊆ Yp := by
      have k₁ : (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y := (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans hD₂₃).trans (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans hD₃)
      rw [← hYp]
      exact CubeGrid.unionSites_subset_unionSites.1 k₁
    have hmeet (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport)) : b ∈ C.bondsMeeting i hi (S.t.1.label.toDomainSeq.Ω i) ∧ C.bondCells hi b ⊆ (D.Y₁ ∩ S.t.1.label.linkSupport) := by
      obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
      exact ⟨Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₁).1), G₁ i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2⟩
    -- the family of the argument, with the parameters zero
    have h0 : (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := mem_ball_self (Real.exp_pos _)
    have hXp {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂) : X ⊆ Yp := (CubeGrid.unionSites_subset_unionSites.1 h).trans hY₂p
    have hlab (z : ℂ) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X)) :
        (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v z).outerPieceArguments D (pieceParameterLine 0 z)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 = ((v z).outerPieceArguments D (pieceParameterLine 0 z)).labelData X i b.1 b.2 :=
      (hArg.family (v := v) (fun z ↦ hP.points.fields_eq z) hP.reference_le hP.error_le hP.source_le hP.family hD h0).pairLabelData_eq_labelData z hX hXY hi hb
    -- the data of the components along the family
    have hcompA (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX : X ∈ S.ξ.treated) (hXY : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂) (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X)) :
        AnalyticAt ℂ (fun z : ℂ ↦ (((v z).outerPieceArguments D (pieceParameterLine 0 z)).labelData X i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
      have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hArg.isMember hc.le hcρ hy
      obtain ⟨ϑb, hϑb⟩ := g₂ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem X hX (hXp hXY)
      have hdef := (g₃ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem).isAverageDefined X hX (hXp hXY)
      rw [← hU] at hϑb hdef
      have h : AnalyticAt ℂ (fun z : ℂ ↦ ((S.A.centre.chainOf S.ξ.treated (v Complex.I).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v z).outerPieceArguments D (pieceParameterLine 0 z)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) :=
        (hArg.family (v := v) (fun z ↦ hP.points.fields_eq z) hP.reference_le hP.error_le hP.source_le hP.family hD h0).analyticAt_pairLabelData hy hX hXY (ϑ := ϑb) hϑb hdef hi hb
      exact h.congr (.of_forall fun z ↦ congrArg Units.val (hlab z hX hXY hi hb))
    -- the averages of the pairs along the family
    obtain ⟨L₁⟩ := (hArg.family (v := v) (fun z ↦ hP.points.fields_eq z) hP.reference_le hP.error_le hP.source_le hP.family hD h0).nonempty_secondLink
    obtain ⟨Hch, Hre⟩ := H n (hArg.family (v := v) (fun z ↦ hP.points.fields_eq z) hP.reference_le hP.error_le hP.source_le hP.family hD h0) hϑK (hP.base_le.2.trans hϑK) haS
    obtain ⟨-, U₁, -, A₁, -, -, -, hfam, -⟩ := Hch L₁ (fun i ↦ C.toScales.toTorus (S.t.1.label.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus (hArg.family (v := v) (fun z ↦ hP.points.fields_eq z) hP.reference_le hP.error_le hP.source_le hP.family hD h0).pairSites₂) rfl
    have hfam' : S.t.1.label.toDomainSeq.IsFamilyMoveOn G ρp (D.Y₁ ∩ S.t.1.label.linkSupport) U₁ A₁ (fun _ ↦ 0) (fun _ _ ↦ 1) (fun z ↦ (v z).F.pairConfig) := hfam
    obtain ⟨Ha, Hr⟩ := Hpair (S := C.toScales) S.hCL C.two_le_mT C.two_mul_L_le_mul_pow_eM hfam'
    -- the data of the components at the real members
    have hcompR : ∀ᶠ x : ℝ in 𝓝 0, ∀ X ∈ S.ξ.treated, (C.pi n S.t.1.label.ord_le).unionSites X ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X),
        (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v x).outerPieceArguments D (pieceParameterLine 0 x)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 ∈ G.carrier := by
      refine Hre L₁ (fun X hX hXY ↦ ?_) ?_
      · have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) := hArg.isMember hc.le hcρ hI₀
        obtain ⟨ϑb, hϑb⟩ := g₂ n S 𝒟 Yp fc .strict (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) hmem X hX (hXp hXY)
        rw [← hU, hzero] at hϑb
        exact ⟨ϑb, hϑb⟩
      · filter_upwards [hof.eventually (hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hI₀), hArg.real] with x hxm hxr X hX hXY
        have h := g₄ n S 𝒟 Yp fc .large (Pz x) (Fz x) hxm (fun μ y ↦ (hxr.1 μ y).1) X hX (hXp hXY)
        rw [← hU] at h
        exact h
    refine ⟨fun i hi b hb hbℓ y hy ↦ ?_, ?_, G₂, G₃, fun x hx ↦ ?_⟩
    · by_cases hF : b ∈ C.bondsMeeting i hi (S.t.1.label.chainNbhd (S.op n).toOperationParams (S.t.1.label.componentsIn S.ξ.treated D.Y₁) 1)
      · refine (analyticAt_const (v := ((S.A.centre.chainOf S.ξ.treated fc).oldField.toComplex i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ ?_)
        exact congrArg Units.val (gluedLabelData_of_mem_chainNbhd (ℓ := S.t.1.label) (P := (S.op n).toOperationParams) (𝒳 := S.ξ.treated) (Y₁ := D.Y₁) (hi := hi) hF).symm
      by_cases hX : ∃ X ∈ S.t.1.label.componentsIn S.ξ.treated D.Y₁, b ∈ C.bondsWithin i hi (S.t.1.label.componentInterior X)
      · obtain ⟨X, hX, hbX⟩ := hX
        obtain ⟨hX₁, hX₂⟩ := mem_componentsIn.1 hX
        refine (hcompA y hy X hX₁ (hX₂.trans hY₁₂) i hi b (mem_inter.2 ⟨hbℓ, hbX⟩)).congr (.of_forall fun z ↦ ?_)
        beta_reduce
        rw [pairLabelData_congr S (S.A.centre.chainOf S.ξ.treated fc) (v z) D 0 (pieceParameterLine 0 z), ChainCentre.pairLabelData, S.A.h𝒳.gluedLabelData_of_mem_componentInterior hX hF hbX]
      · push Not at hX
        refine (Ha y hy i hi b (hmeet i hi b hb).1 (hmeet i hi b hb).2).congr (.of_forall fun z ↦ ?_)
        exact congrArg Units.val (gluedLabelData_of_notMem (ℓ := S.t.1.label) (P := (S.op n).toOperationParams) (𝒳 := S.ξ.treated) (Y₁ := D.Y₁) (hi := hi) hF hX).symm
    · filter_upwards [hcompR, Hr] with x h₁ h₂ i hi b hb hbℓ
      by_cases hF : b ∈ C.bondsMeeting i hi (S.t.1.label.chainNbhd (S.op n).toOperationParams (S.t.1.label.componentsIn S.ξ.treated D.Y₁) 1)
      · rw [ChainCentre.pairLabelData, gluedLabelData_of_mem_chainNbhd hF, Data.toComplex_apply]
        exact SetLike.coe_mem _
      by_cases hX : ∃ X ∈ S.t.1.label.componentsIn S.ξ.treated D.Y₁, b ∈ C.bondsWithin i hi (S.t.1.label.componentInterior X)
      · obtain ⟨X, hX, hbX⟩ := hX
        obtain ⟨hX₁, hX₂⟩ := mem_componentsIn.1 hX
        have h := h₁ X hX₁ (hX₂.trans hY₁₂) i hi b (mem_inter.2 ⟨hbℓ, hbX⟩)
        rw [hlab x hX₁ (hX₂.trans hY₁₂) hi (mem_inter.2 ⟨hbℓ, hbX⟩)] at h
        rw [pairLabelData_congr S (S.A.centre.chainOf S.ξ.treated fc) (v x) D 0 (pieceParameterLine 0 x), ChainCentre.pairLabelData, S.A.h𝒳.gluedLabelData_of_mem_componentInterior hX hF hbX]
        exact h
      · push Not at hX
        rw [ChainCentre.pairLabelData, gluedLabelData_of_notMem hF hX]
        exact h₂ i hi b (hmeet i hi b hb).1 (hmeet i hi b hb).2
    · obtain ⟨hx₁, hx₂⟩ : x ∈ D.Y₁ ∧ x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport := mem_inter.1 hx
      obtain ⟨hx₃, hx₄⟩ : x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∧ x ∈ S.t.1.label.linkSupport := mem_inter.1 hx₂
      exact mem_inter.2 ⟨mem_sdiff.2 ⟨hY₁₂ hx₁, mem_compl.1 hx₃⟩, hx₄⟩
  refine ⟨fun D hD σ₀ hσ₀ y hy i hi b hb ↦ ?_, fun D hD ↦ ?_⟩
  swap
  · filter_upwards [(main D hD).2.1] with x hx σ i hi b hb hbℓ
    rw [pairLabelData_congr S (S.A.centre.chainOf S.ξ.treated fc) (v x) D σ 0]
    exact hx i hi b hb hbℓ
  obtain ⟨M₁, -, M₃, M₄, M₅⟩ := main D hD
  -- the charts at the points of the segment
  have hpts (σ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hσ : σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) (t' : ℝ) (ht' : t' ∈ Set.Icc (-1 : ℝ) 1) :
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport)) ((S.t.1.label.thirdLink (S.op n).toOperationParams S.ξ.treated S.A.𝔫.toBoundaryParams D.Y₁ (S.A.centre.chainOf S.ξ.treated fc)).data.toComplex i) θ ((v ((t' : ℂ) * Complex.I)).thirdData (S.A.centre.chainOf S.ξ.treated fc) D σ i)) ∧
      ∃ (F : Form1 N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G θ θ (C.spacing j) ((D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) ∩ S.t.1.label.toDomainSeq.Ω j) (S.A.centre.chainOf S.ξ.treated fc).base F ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ).form₁ k (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ)) := by
    obtain ⟨L₂⟩ := ((hArg.rescale ht').family (v := fun z ↦ v ((t' : ℂ) * z)) (fun z ↦ hP.points.fields_eq ((t' : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale t' ht') hD hσ).nonempty_secondLink
    obtain ⟨-, -, -, -, h₁, -, -, -⟩ := (H n ((hArg.rescale ht').family (v := fun z ↦ v ((t' : ℂ) * z)) (fun z ↦ hP.points.fields_eq ((t' : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale t' ht') hD hσ) hϑK (hP.base_le.2.trans hϑK) haS).1 L₂ (fun i ↦ C.toScales.toTorus (S.t.1.label.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus ((hArg.rescale ht').family (v := fun z ↦ v ((t' : ℂ) * z)) (fun z ↦ hP.points.fields_eq ((t' : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale t' ht') hD hσ).pairSites₂) rfl
    have hF₁ : ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)), ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I))).form₁ b.1 b.2 ∈ G.lieC ∧ S.t.1.label.toDomainSeq.spacingAt b.2 * ‖((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I))).form₁ b.1 b.2‖ ≤ ϑ K := by
      rw [hone, pieceParameterLine_I]
      exact fun b hb ↦ ⟨(hform D hD σ hσ t' ht').1 b.1 b.2, (hform D hD σ hσ t' ht').2.1 b hb⟩
    obtain ⟨k₁, -, F, k₂⟩ := h₁ 1 hI₁ hF₁
    have k₁' : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.t.1.label.labelSeqOn S.A.𝔫.toBoundaryParams D.Y₁).layerBonds i hi ∩ C.bondsWithin i hi (D.Y₁ ∩ S.t.1.label.linkSupport)) ((S.t.1.label.thirdLink (S.op n).toOperationParams S.ξ.treated S.A.𝔫.toBoundaryParams D.Y₁ (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f)).data.toComplex i) θ ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).thirdData (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f) D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I)) i) := k₁
    have k₂' : ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G θ θ (C.spacing j) ((D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) ∩ S.t.1.label.toDomainSeq.Ω j) (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).base F ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I))).form₁ (L₂.k₂ (((1 : ℝ) : ℂ) * Complex.I))
        (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f) ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I)))) := k₂
    rw [hvf, hone, pieceParameterLine_I] at k₁' k₂'
    exact ⟨k₁', F, _, k₂'⟩
  have hball : ∀ᶠ σ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ in 𝓝 σ₀, σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := isOpen_ball.mem_nhds hσ₀
  have han : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := by
    by_cases hbℓ : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi
    · -- the data of the label
      refine (AnalyticAt.comp_of_eq (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (σ₀, (y : ℂ) * Complex.I)) (M₁ i hi b hb hbℓ y hy) analyticAt_snd rfl).congr (.of_forall fun q ↦ ?_)
      have e₁ : (v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 = (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) D.Y₁ i b.1 b.2 := DomainSeq.linkData_of_mem hi hbℓ
      change (((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D 0) D.Y₁ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = (((v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
      rw [e₁, pairLabelData_congr S (S.A.centre.chainOf S.ξ.treated fc) (v q.2) D q.1 0]
    · -- the averages of the gauged move
      obtain ⟨F, k, hF⟩ := (hpts σ₀ hσ₀ y hy).2
      have hlinks := g₁ n S hMς 𝒟 Yp fc p Pz Fz Λ v t (ϑ K) tΛ τ₀ hP (hP.base_le.2.trans ((hϑ K).2.trans (min_le_right _ _))) D hD σ₀ hσ₀ y hy
      obtain ⟨-, -, hl₁, hl₂⟩ := hform D hD σ₀ hσ₀ y hy
      have key := Hgm (S := C.toScales) S.hCL C.two_le_mT S.t.1.label.toDomainSeq (T := (D.Y₁ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport))) M₃ (U := (S.A.centre.chainOf S.ξ.treated fc).base) (F := F) (k := k) (H := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₁)
        (W := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1))) (z₀ := (σ₀, (y : ℂ) * Complex.I)) (fun j hj ↦ (hF j hj).mono subset_rfl hθa hθa)
        (fun d hd ↦ hlinks.2.1 d (bondsIn_mono M₅ hd)) (hlinks.1.mono fun q hq d _ ↦ hq.2.1 d.1 d.2) (fun d _ ↦ hl₂ d.1 d.2) (hl₁.mono fun q hq d _ ↦ hq d.1 d.2) i hi b (M₄ i hi b hb hbℓ)
      refine key.congr (.of_forall fun q ↦ ?_)
      have e₁ : (v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2 = C.complexAverage i hi (S.t.1.label.toDomainSeq.gaugedMove ((v q.2).outerPieceArguments D q.1).form₁ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1))) b.1 b.2 := DomainSeq.linkData_of_notMem hi hbℓ
      beta_reduce
      rw [e₁]
  refine ⟨han, eventually_mem_complexified_prod (G := G) B.hG (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (v q.2).thirdData (S.A.centre.chainOf S.ξ.treated fc) D q.1 i b.1 b.2) (V := (S.t.1.label.thirdLink (S.op n).toOperationParams S.ξ.treated S.A.𝔫.toBoundaryParams D.Y₁ (S.A.centre.chainOf S.ξ.treated fc)).data.toComplex i b.1 b.2)
    (by rw [Data.toComplex_apply]; exact SetLike.coe_mem _) hy han (hball.mono fun σ hσ t' ht' ↦ ?_)⟩
  obtain ⟨X, hX, hXn, e⟩ := (hpts σ hσ t' ht').1 i hi b hb
  exact ⟨X, hX, hXn.trans hθ₁, e⟩

end CoreLean.WilsonLoop

end
