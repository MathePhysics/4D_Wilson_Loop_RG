module

public import CoreLean.WilsonLoop.Core.OperationPointFamily
public import CoreLean.WilsonLoop.Core.OperationThirdField

/-!
# The second frames of the points of an operation are good

Core, `prop:chain-membership`(iii), `prop:membership-operation`, `lem:glued-admissible`, `lem:boundary-field-third`: over the family of an argument the third field of the points is defined at every member of the segment and at all parameters of the pieces.

* `OperationSetting.pairLabelData_outerPieceArguments`: the data of the label do not depend on the parameters.
* `OperationSetting.thirdField_eq_of_isGoodFrame`: two good frames of one pair give the same third field.
* `forSmall_goodFrames`: **the second frames are good at every member of the segment and at all parameters**, and the third field is small with the profile of the layers.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The bound of `t₁` and `τ₀` as a function of the constants. -/
theorem ForSmallOperations.exists_bound {B : OperationBase G} {P : ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}, OperationFamily G K T f c ϖ a C n → Prop} (h : ForSmallOperations B P) :
    ∃ (m₀ : ℕ) (ε₀ : ℝ) (b₀ ϑ : OperationConstants G B → ℝ), 0 < ε₀ ∧ (∀ K, 0 < b₀ K) ∧ (∀ K, 0 < ϑ K) ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.cb ≤ b₀ K.boundaryFree →
      ∃ f₀ c₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationFamily G K T f c ϖ a C n), S.t₁ ≤ ϑ K → S.τ₀ ≤ ϑ K → S.aStar ≤ ϑ K → P S := by
  classical
  obtain ⟨m₀, ε₀, b₀, hε₀, hb₀, H⟩ := h
  refine ⟨m₀, ε₀, b₀, fun K ↦ if h : m₀ ≤ K.eMc ∧ K.nb.ε ≤ ε₀ ∧ K.cb ≤ b₀ K.boundaryFree then (H K h.1 h.2.1 h.2.2).choose_spec.choose_spec.choose else 1, hε₀, hb₀, fun K ↦ ?_, fun K hm hε hb ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [(H K h.1 h.2.1 h.2.2).choose_spec.choose_spec.choose_spec.2.2.1, one_pos]
  · have h₁ := (H K hm hε hb).choose_spec.choose_spec.choose_spec
    dsimp only
    rw [dite_eq_left (show m₀ ≤ K.eMc ∧ K.nb.ε ≤ ε₀ ∧ K.cb ≤ b₀ K.boundaryFree from ⟨hm, hε, hb⟩)]
    exact ⟨_, _, h₁.1, h₁.2.1, h₁.2.2.2⟩

/-- The data of the label do not depend on the parameters of the pieces (Core, `def:chain-fields`): the parameters enter the arguments of the chain through its three fields only. -/
theorem OperationSetting.pairLabelData_outerPieceArguments {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (u : S.A.TermPiecePoint) (D : S.t.1.label.ChainDomains) (s s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) :
    (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) =
      (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s') ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := by
  have key (H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size) :
      (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.pairArguments (P := (S.op n)) S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre u.F.pairConfig u.f H₁ H₂ H₃) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) =
        (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.pairArguments (P := (S.op n)) S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre u.F.pairConfig u.f H₁' H₂' H₃') ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := rfl
  rw [TermPiecePoint.outerPieceArguments, TermPiecePoint.outerPieceArguments]
  exact key _ _ _ _ _ _

/-- **The third field does not depend on the frame** (Core, `lem:second-entry`(i), `prop:parameter-field`(iv), (vi), (vii)): two good frames of the glued pair at one point of the family, with one transformation, give the same third field. -/
theorem OperationSetting.thirdField_eq_of_isGoodFrame [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (hE : S.A.E.IsPairFunction) {u : S.A.TermPiecePoint} {D : S.t.1.label.ChainDomains}
    {σ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hσ : σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {F F₀ : PairFrame N C.size} (hF : S.IsSecondFrameAt u D σ v k F) (hF₀ : S.IsSecondFrameAt u D σ v k F₀)
    (hg : S.IsGoodFrame u D F) (hm₀ : ∀ μ x, F₀.config μ x ∈ G.complexified)
    (hd₀ : (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D σ).s₁ F₀ (Cubes.shrink 1 D.Y₂))
    (hs₀ : (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D σ).s₁ F₀ 1
      (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ)))
      (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀.pairConfig)) :
    S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D σ).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F =
      S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D σ).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀ := by
  have hp : F.pairConfig = F₀.pairConfig := hF.config_eq.trans hF₀.config_eq.symm
  have he : F.pairEntry (C.spacing 0 : ℂ) = F₀.pairEntry (C.spacing 0 : ℂ) := funext fun μ ↦ funext fun x ↦ (hF.entry_eq μ x).trans (hF₀.entry_eq μ x).symm
  have hk : F.gauge = F₀.gauge := hF.gauge_eq.trans hF₀.gauge_eq.symm
  have hsame : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D σ).s₁)) F F₀ := by
    refine ⟨fun b _ ↦ by rw [hp], fun b _ ↦ by rw [he], fun x _ ↦ ?_⟩
    rw [hk, inv_mul_cancel]
    exact one_mem _
  have h₁ := hg.defined σ hσ
  have h₂ := hg.small σ hσ
  rw [hp, he] at h₂
  rw [Label.AreSmallOld.thirdField, Label.AreSmallOld.thirdField, hp, he]
  exact DomainSeq.paramCubeSourceField_eq_of_samePairOn (F := F) (F' := F₀) hE.label h₁ hd₀ (fun _ _ ↦ rfl) hsame (fun b _ ↦ hm₀ b.1 b.2) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h₂ hs₀

/-- **The second frames are good on the segment** (Core, `prop:membership-operation`, its third field; `lem:glued-admissible`, `lem:boundary-field-third`): there is a bound `ϑ₁`, chosen before the numbers of the links, such that for small couplings at every member of the segment and at all parameters of the pieces the second frame of the points is good, the third field has its values in `𝔤^c`, is at most `½ϑ e^{-½δ₅d}` in the units of the layers, for the distance `d` from the treated components, and has the profile of the layers near the boundary of `Y₁`. The same pair has a frame with the same transformation which is admissible for the smaller domains of the families, so that it can be transported by a complex transformation (Core, the comparison of two formations after `prop:membership-operation`). -/
theorem forSmall_goodFrames [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), (∀ K, 16 ≤ b₀ K) →
      ∃ (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (bc : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cm : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧
        ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → K.cb ≤ bc K.boundaryFree →
        ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cm K.sourceFree Cb ≤ K.m.C₂₈ → Cm K.sourceFree Cb ≤ K.m.C₄₀ → Cm K.sourceFree Cb ≤ K.Cς →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ K.Cρ * T.Cα₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            ∀ D ∈ 𝒟, ∀ σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              S.IsGoodFrame (v (y * Complex.I)) D ((v (y * Complex.I)).pieceFrames D σ).second ∧ (∀ μ x, ((v (y * Complex.I)).outerPieceArguments D σ).form₁ μ x ∈ G.lieC) ∧
              S.t.1.label.toDomainSeq.IsDecayingForm G (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) (S.t.1.label.treatedRegion S.ξ.treated) (ϑ K / 2) (S.A.E.label.θ / 4) ((v (y * Complex.I)).outerPieceArguments D σ).form₁ ∧
              (∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, x ∈ siteNbhd D.Y₁ 1 → x ∈ siteNbhd D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
                unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
                    (AdF1 (fun x ↦ (((v (y * Complex.I)).pieceFrames D σ).second.gauge x)⁻¹) ((v (y * Complex.I)).outerPieceArguments D σ).form₁) ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL D.Y₁).D.spacingAt x) x +
                  (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL D.Y₁).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
                    (AdF1 (fun x ↦ (((v (y * Complex.I)).pieceFrames D σ).second.gauge x)⁻¹) ((v (y * Complex.I)).outerPieceArguments D σ).form₁) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x) ∧
              ∃ F₀ : PairFrame N C.size, S.IsSecondFrameAt (v (y * Complex.I)) D σ (Λ D).m.v ((Λ D).secondGauge D (y * Complex.I) ((v (y * Complex.I)).outerPieceArguments D σ)) F₀ ∧ (∀ μ x, F₀.config μ x ∈ G.complexified) ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 32 →
                (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D σ).s₁ F₀ (Cubes.shrink 1 D.Y₂) ∧
                (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D σ).s₁ F₀ b
                  (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ)))
                  (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated (v (y * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v (y * Complex.I)).outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀.pairConfig) := by
  obtain ⟨w₀, e₀, Dc, hDc, H⟩ := forSmall_thirdField B hβ hA₀ (rs := 1) one_pos
  obtain ⟨m₀, ε₀, bc, ϑ₁, hε₀, hbc, hϑ₁, H⟩ := H.exists_bound
  refine ⟨ϑ₁, hϑ₁, fun {ϑ} hϑ ν b₀ Cs hb₀ ↦ ⟨w₀, m₀, ε₀, 0, bc, fun K _ ↦ e₀ K, fun _ ↦ 0, fun _ _ ↦ 0, hε₀, hbc, fun K hW hm hε _ _ hcb Cb _ _ he _ _ _ ↦ ?_⟩⟩
  obtain ⟨f₀, c₀, hf₀, hc₀, H⟩ := H K hm hε hcb
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ϑ K / (8 * Dc K) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := hδ ▸ div_pos (hϑ K).1 (mul_pos (by norm_num) (hDc K))
  have hδD : Dc K * (4 * δ) = ϑ K / 2 := by
    have h : Dc K ≠ 0 := (hDc K).ne'
    rw [hδ]
    field_simp
    ring
  refine ⟨f₀, c₀, min (ϑ₁ K) δ, hf₀, hc₀, lt_min (hϑ₁ K) hδ₀, fun aₛ haₛ haₛ' T f c ϖ hf hc hcc hϖ h₁ h₂ h₃ h₄ ↦ ?_⟩
  refine ((H T f c ϖ hf hc hcc hϖ h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hδ₀ 8)).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP D hD σ hσ y hy ↦ ?_
  obtain ⟨H, ⟨hpos, hsm, -, -, -⟩⟩ := hall
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hvf : ∀ z, (v z).f = fc := hP.points.fields_eq
  -- the operation at the member `y`, with its second link
  obtain ⟨L, e₁, e₂, e₃, e₄⟩ := hP.link_rescale y hy D hD σ hσ
  have hone : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hG := H n ((hP.argument.rescale hy).family (fun z ↦ hP.points.fields_eq ((y : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale y hy) hD hσ) (hϑ K).2 (hP.base_le.2.trans (hϑ K).2) (haS.trans_le (haₛ'.trans (min_le_left _ _))) hW he hP.argument.readsCurrent L
    (fun X hX ↦ by
      change S.t.1.label.IsBoxHalfRegular (S.op n) X S.A.𝔫 (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).oldField
      rw [hvf]
      exact hP.argument.halfRegular X hX)
    ⟨tΛ, by
      rw [e₁, e₂, e₃]
      change S.t.1.label.IsSecondBoxes (S.op n) S.ξ.treated D.Y₂ ((1 + K.ν.βd) / 2) tΛ (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).base.toConfig (Λ D).m.h₀ (Λ D).m.v (Λ D).m.A₀
      rw [hvf]
      exact (hP.valid D hD).maps.boxes⟩
    ⟨Cb, by
      change S.IsArgumentFamily Cb 𝒟 Yp (v ((y : ℂ) * Complex.I)).f (Pz ((y : ℂ) * Complex.I)) (fun z ↦ Pz ((y : ℂ) * z)) (fun z ↦ Fz ((y : ℂ) * z))
      rw [hvf]
      exact hP.argument.rescale hy⟩ 1 ⟨by norm_num, le_rfl⟩
  rw [hone] at hG
  obtain ⟨F₀, g₁, g₂, g₃, g₄, -, -, -, g₅⟩ := hG
  obtain ⟨u, hu⟩ : ∃ u : S.A.TermPiecePoint, u = v ((y : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hline : pieceParameterLine σ Complex.I = σ := pieceParameterLine_I σ
  have huf : u.f = fc := by rw [hu]; exact hvf _
  have hinner : u.inner = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated u.f).oldField).toConfig := by
    rw [huf, hu]
    exact hP.points.inner_eq _
  -- the data of the label do not depend on the parameters
  have hV (s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D (pieceParameterLine σ Complex.I)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) =
      (S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s') ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := S.pairLabelData_outerPieceArguments u D (pieceParameterLine σ Complex.I) s'
  -- the frame `F₀` describes the glued pair at the point
  have hF₀ : S.IsSecondFrameAt u D σ (Λ D).m.v ((Λ D).secondGauge D ((y : ℂ) * Complex.I) (u.outerPieceArguments D σ)) F₀ := by
    refine ⟨?_, ?_, fun μ x ↦ ?_⟩
    · have h : L.k₂ Complex.I = (Λ D).secondGauge D ((y : ℂ) * Complex.I) (u.outerPieceArguments D (pieceParameterLine σ Complex.I)) := by
        rw [hu]
        exact e₄ Complex.I
      rw [hline] at h
      rw [g₁, e₂, h]
    · rw [hinner]
      have h : F₀.pairConfig = S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated
          (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D (pieceParameterLine σ Complex.I)))
          (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated u.f).oldField).toConfig := by
        rw [hu]
        exact g₂
      rw [hline] at h
      exact h
    · rw [hinner]
      have h : F₀.pairEntry (C.spacing 0 : ℂ) μ x = S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2))
          (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D (pieceParameterLine σ Complex.I)))
          (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated u.f).oldField).toConfig
          (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated u.f) (u.outerPieceArguments D (pieceParameterLine σ Complex.I)))) μ x := by
        rw [hu]
        exact g₃ μ x
      rw [hline] at h
      exact h
  -- the field is defined with `F₀` at all parameters
  have hdef (s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs' : s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) (b : ℝ) (hb : 1 ≤ b) (hb' : b ≤ 32) :
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s').s₁ F₀ (Cubes.shrink 1 D.Y₂) ∧
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s').s₁ F₀ b
        (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ)))
        (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D s') ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀.pairConfig) := by
    rw [← hV s', hu]
    exact ⟨((g₅ s' hs').1 b hb hb').1, ((g₅ s' hs').1 b hb hb').2⟩
  have hgood₀ : S.IsGoodFrame u D F₀ := ⟨g₄, fun s' hs' ↦ (hdef s' hs' 1 le_rfl (by norm_num)).1.of_shrink, fun s' hs' ↦ (hdef s' hs' 16 (by norm_num) (by norm_num)).2⟩
  have hsec : S.IsSecondFrameAt u D σ (Λ D).m.v ((Λ D).secondGauge D ((y : ℂ) * Complex.I) (u.outerPieceArguments D σ)) (u.pieceFrames D σ).second := by
    rw [hu]
    exact hP.points.second _ D hD σ
  have hgood : S.IsGoodFrame u D (u.pieceFrames D σ).second := by
    rw [hu] at hF₀ hgood₀ ⊢
    exact hP.points.good _ D hD σ ⟨F₀, hF₀, hgood₀⟩
  -- the third field is the field with the frame `F₀`
  have hform : (u.outerPieceArguments D σ).form₁ = S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D σ).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated u.f).pairLabelData (S.op n).toOperationParams S.ξ.treated (u.outerPieceArguments D (pieceParameterLine σ Complex.I)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀ := by
    rw [hV σ]
    exact S.thirdField_eq_of_isGoodFrame hP.argument.pairFunction hσ hsec hF₀ hgood g₄ (hdef σ hσ 1 le_rfl (by norm_num)).1.of_shrink (hdef σ hσ 1 le_rfl (by norm_num)).2
  have hgauge : (u.pieceFrames D σ).second.gauge = F₀.gauge := hsec.gauge_eq.trans hF₀.gauge_eq.symm
  obtain ⟨-, k₁, k₂, k₃⟩ := g₅ σ hσ
  rw [← hu, hform, hgauge]
  subst hu
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hθ₀ : 0 ≤ S.A.E.label.θ / 4 := by
    rw [hsup.label.θ_eq]
    exact div_nonneg (div_nonneg K.Wc.δ_pos.le (by norm_num)) (by norm_num)
  have hq₀ : 0 ≤ Dc K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n) := by
    have hf₀' : 0 < f := one_pos.trans_le (hf₀.trans hf)
    have r₁ : 0 < S.Φ.ρ.ρ₀ n := by
      rw [S.hρ]
      exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1 hf₀'
    have r₂ : 0 < a.ε n := (hpos n hn).2.2.1
    have r₃ : 0 < S.aStar := haS ▸ haₛ
    exact mul_nonneg (hDc K).le (by linarith only [r₁, r₂, r₃])
  refine ⟨hgood, k₁, k₂.mono Subset.rfl hq₀ ?_ hθ₀ le_rfl, ?_, F₀, hF₀, g₄, hdef σ hσ⟩
  · have hf₀' : 0 < f := one_pos.trans_le (hf₀.trans hf)
    have hρ₀ : S.Φ.ρ.ρ₀ n ≤ δ := by
      have h : S.Φ.ρ.ρ₀ n = a.α₀ n / f := by
        rw [S.hρ]
        change a.α₀ (min n C.k) / f = a.α₀ n / f
        rw [min_eq_left hn]
      rw [h]
      exact (div_le_self (hpos n hn).2.2.2.2.1.le (hf₀.trans hf)).trans (hsm n hn).2.2.2.1
    have hε' : a.ε n ≤ δ := (hsm n hn).2.1
    have haδ : S.aStar ≤ δ := haS.trans_le (haₛ'.trans (min_le_right _ _))
    have h : Dc K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n) ≤ Dc K * (4 * δ) := mul_le_mul_of_nonneg_left (by linarith only [hρ₀, hε', haδ, hδ₀]) (hDc K).le
    exact h.trans hδD.le
  · intro x hx hx₁ hx₂
    have h := k₃ x hx hx₁ hx₂
    rw [← hvf ((y : ℂ) * Complex.I)]
    exact h

end CoreLean.WilsonLoop

end
