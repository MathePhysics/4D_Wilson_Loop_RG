module

public import CoreLean.WilsonLoop.Core.LieValuedProduct
public import CoreLean.WilsonLoop.Core.OperationBoxPair
public import CoreLean.WilsonLoop.Core.OperationGoodFrames
public import CoreLean.WilsonLoop.Core.OperationJointLinks

/-!
# The rows of the constraint in the parameters and the member together

Core, `eq:third-constraint`, `prop:chain-membership`(iii), `prop:membership-operation`: over the family of an argument the constraint field of the third field is holomorphic in the parameters of the pieces and the member together, with values in `𝔤^c`.

* `forSmall_jointRows`: **the second link and the constraint field near a member of the segment and near parameters of the pieces**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField SequenceIndex ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The constraint field in the parameters and the member together** (Core, `eq:third-constraint`, `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings, near a member of the segment and near parameters of the pieces, the second configuration of the points and the transformation `k₂` are as in `forSmall_jointLinks`, and the rows of the constraint of the third field have their values in `𝔤^c` and are holomorphic in the parameters and the member together. -/
theorem forSmall_jointRows [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), (∀ K, 16 ≤ b₀ K) →
      ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ) (bc Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → K.cb ≤ bc K.boundaryFree → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar ≤ a₀ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            ∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
            ((∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), (∃ (e : ℝ) (J : LinkArgument N C.toScales) (y₂ : Form1 N C.size), S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl e ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1) J y₂ ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1))) ∧
              (∀ μ x, S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1) μ x ∈ G.complexified) ∧
              ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, (Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x ∈ G.complexified) ∧
            (∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I)) ∧
            ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I)) ∧
            (∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), ∀ c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig) c ∈ G.lieC) ∧
            ∀ c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig) c) (σ₀, (y : ℂ) * Complex.I) := by
  classical
  obtain ⟨c₀, hc₀, Hmoves⟩ := Label.exists_analyticAt_thirdFieldRows_of_moves G B.L
  obtain ⟨D₁, hD₁, Hnear⟩ := forSmall_isNearMoves B hc₀
  obtain ⟨D₂, hD₂, Hrow⟩ := forSmall_thirdConstraint B
  obtain ⟨Cu, -, Hinner⟩ := forSmall_innerConfig B
  obtain ⟨m₁, ε₁, bc, ϑ', hε₁, hbc, hϑ', H⟩ := ((Hnear.and Hrow).and Hinner).exists_bound
  obtain ⟨m₂, Cr₂, Hbox⟩ := forSmall_boxPairProperty B
  obtain ⟨Cr₃, Hav⟩ := forSmall_areBoxFieldsDefined B
  obtain ⟨c₁, hc₁, Hcases⟩ := exists_gluedAverages_cases B
  obtain ⟨c₂, hc₂, Hdef⟩ := exists_isAverageDefined_config₂ B
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by norm_num : 0 < 28).trans_le B.hL
  refine ⟨fun K ↦ min (ϑ' K) K.m.ϑ, fun K ↦ lt_min (hϑ' K) K.hlink.pos, fun {ϑ} hϑ ν b₀ Cs hb₀ ↦ ?_⟩
  obtain ⟨m₃, e₁, ε₂, Cr₁, hε₂, Hlinks⟩ := forSmall_jointLinks B ν Cs hb₀
  refine ⟨max (max m₁ m₂) (max m₃ (B.L * B.Kₘ.R₂ * B.Kₘ.M₁)), e₁, min (min ε₁ ε₂) (min c₁ c₂), bc, fun K ↦ max (Cr₁ K) (max (Cr₂ K) (Cr₃ K)), lt_min (lt_min hε₁ hε₂) (lt_min hc₁ hc₂), hbc, fun K hm he hε hcb Cb hCb hCr ↦ ?_⟩
  obtain ⟨f₀, cf, hf₀, hcf, H⟩ := H K (((le_max_left _ _).trans (le_max_left _ _)).trans hm) (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) hcb
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := (((le_max_right _ _).trans (le_max_right _ _)).trans hm).trans (Nat.lt_pow_self hL₁).le
  have hKc₁ : K.nb.ε ≤ c₁ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKc₂ : K.nb.ε ≤ c₂ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the smallness of `ρ₀` for the second link
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ν K.sizeFree).ϑ₄ / ((B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1)) := ⟨_, rfl⟩
  have hQ : 0 < (B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1) := mul_pos (pow_pos hL₀ _) (by positivity)
  have hδ₀ : 0 < δ := hδ ▸ div_pos (ν K.sizeFree).pos.2 hQ
  refine ⟨f₀, cf, ϑ' K, hf₀, hcf, hϑ' K, fun T f c ϖ hf hc hcc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hf₁ : 1 ≤ f := hf₀.trans hf
  have hτ : 0 < min δ (1 / (16 * c)) := lt_min hδ₀ (by positivity)
  have G₁ := Hlinks K (((le_max_left _ _).trans (le_max_right _ _)).trans hm) he (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) Cb hCb.le ((le_max_left _ _).trans hCr) T f c ϖ hf₁ hc hϖ h₁ h₂ h₃
  have G₂ := Hbox K (((le_max_right _ _).trans (le_max_left _ _)).trans hm) Cb (((le_max_left _ _).trans (le_max_right _ _)).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  have G₃ := Hav K Cb (((le_max_right _ _).trans (le_max_right _ _)).trans hCr) T f c ϖ hf₁ hϖ h₁ h₂ h₃
  refine (((G₁.and G₂).and G₃).and ((H T f c ϖ hf hc hcc hϖ h₁ h₂ h₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP D hD σ₀ hσ₀ y hy ↦ ?_
  obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, H, hpos, hsm, -, -, hRw⟩ := hall
  -- the numbers
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf' : 0 < f := one_pos.trans_le hf₁
  have hR : 8 ≤ C.R n := hRw n hn
  have hM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [CubeSystem.M, S.hCe, S.hCL, Nat.cast_pow]
  have hα₀ : 0 < a.α₀ n := (hpos n hn).2.2.2.2.1
  have hρ₀e : S.Φ.ρ.ρ₀ n = a.α₀ n / f := by
    rw [S.hρ]
    change a.α₀ (min n C.k) / f = a.α₀ n / f
    rw [min_eq_left hn]
  have hρ₀ : 0 < S.Φ.ρ.ρ₀ n := hρ₀e ▸ div_pos hα₀ hf'
  have hρ₀τ : S.Φ.ρ.ρ₀ n ≤ min δ (1 / (16 * c)) := (hρ₀e ▸ div_le_self hα₀.le hf₁ : S.Φ.ρ.ρ₀ n ≤ a.α₀ n).trans (hsm n hn).2.2.2.1
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left (hρ₀τ.trans (min_le_right _ _)) hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hMς : C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ := by
    have q₁ : S.Φ.ρ.ρ₀ n * ((B.L : ℝ) ^ K.e * (|Cs K.sourceFree Cb| + 1)) ≤ (ν K.sizeFree).ϑ₄ := (le_div_iff₀ hQ).1 (hδ ▸ hρ₀τ.trans (min_le_left _ _))
    have q₂ : Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ (|Cs K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hρ₀.le
    have q₃ : (B.L : ℝ) ^ K.e * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (B.L : ℝ) ^ K.e * ((|Cs K.sourceFree Cb| + 1) * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left q₂ (pow_pos hL₀ _).le
    rw [hM]
    linarith only [q₁, q₃]
  have hϑK : ϑ K ≤ ϑ' K := (hϑ K).2.trans (min_le_left _ _)
  have hlinks := g₁ n S hMς 𝒟 Yp fc p Pz Fz Λ v t (ϑ K) tΛ τ₀ hP (hP.base_le.2.trans ((hϑ K).2.trans (min_le_right _ _))) D hD σ₀ hσ₀ y hy
  have hgeo : S.A.IsPieceGeometry := S.isPieceGeometry hR
  have hst : S.A.IsPieceStage D := (hP.argument.stage D hD).1
  have hcent : S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc) := hP.argument.centre D hD
  have hvf (z : ℂ) : (v z).f = fc := hP.points.fields_eq z
  have hone : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hhalf {t' : ℝ} : ∀ X ∈ S.ξ.treated, S.t.1.label.IsBoxHalfRegular (S.op n) X S.A.𝔫 (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).oldField := by
    rw [hvf]
    exact hP.argument.halfRegular
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Config N C.size, U₂ = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig := ⟨_, rfl⟩
  -- the inner configuration, the moves, and the rows at the points of the segment
  have hpts (σ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hσ : σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) (t' : ℝ) (ht' : t' ∈ Set.Icc (-1 : ℝ) 1) : S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField U₂ ∧
      (∀ X ∈ S.ξ.treated, (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X), S.t.1.label.IsNearMoves (C.bondCells hi b) ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ)) U₂) (S.A.centre.chain.labelData X) c₀ (D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n))) ∧
      ∀ c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v ((t' : ℂ) * Complex.I)).outerPieceArguments D σ)) U₂) c ∈ G.lieC := by
    obtain ⟨L, -⟩ := hP.link_rescale t' ht' D hD σ hσ
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := H n ((hP.argument.rescale ht').family (fun z ↦ hP.points.fields_eq ((t' : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale t' ht') hD hσ) hϑK (hP.base_le.2.trans hϑK) haS
    have hI : S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).oldField).toConfig := (k₃ hhalf).2
    have hI' : S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).oldField U₂ := by
      rw [hU₂]
      rw [hvf] at hI ⊢
      exact hI
    refine ⟨by rw [hvf] at hI'; exact hI', fun X hX hXY i hi b hb ↦ ?_, fun c hc ↦ ?_⟩
    · have h : S.t.1.label.IsNearMoves (C.bondCells hi b) ((S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I))) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f) ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I)))) U₂) (S.A.centre.chain.labelData X) c₀ (D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) := k₁ L U₂ hI' 1 ⟨by norm_num, le_rfl⟩ X hX hXY i hi b hb
      rw [hvf, hone, pieceParameterLine_I] at h
      exact h
    · have h : S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I))) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((t' : ℂ) * Complex.I)).f) ((v ((t' : ℂ) * (((1 : ℝ) : ℂ) * Complex.I))).outerPieceArguments D (pieceParameterLine σ (((1 : ℝ) : ℂ) * Complex.I)))) U₂) c ∈ G.lieC := (k₂ L U₂ hI' 1 ⟨by norm_num, le_rfl⟩ S.A.E.eW S.A.E.eW_le_eM c hc).1
      rw [hvf, hone, pieceParameterLine_I] at h
      exact h
  obtain ⟨hinner, hnear, -⟩ := hpts σ₀ hσ₀ y hy
  -- the boxes at the pair
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hP.points.pair_eq z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hP.argument.isMember hc.le hcρ hy
  have hY₂p : D.Y₂ ⊆ Yp := by
    obtain ⟨-, -, d₂, d₃, -⟩ := hgeo.outerStageDomains (D := D) hst
    rw [(hP.argument.stage D hD).2] at d₃
    exact CubeGrid.unionSites_subset_unionSites.1 (((CubeGrid.subset_enlargeSites (C.pi n S.t.1.label.ord_le) 1 _).trans d₂).trans ((CubeGrid.subset_enlargeSites (C.pi n S.t.1.label.ord_le) 1 _).trans d₃))
  -- the data of the label are holomorphic in the member and do not depend on the parameters
  have hdata (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX : X ∈ S.ξ.treated) (hXY : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X)) :
      AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := by
    have hXp : X ⊆ Yp := (CubeGrid.unionSites_subset_unionSites.1 hXY).trans hY₂p
    obtain ⟨ϑb, hϑb⟩ := g₂ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem X hX hXp
    have hdef := (g₃ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem).isAverageDefined X hX hXp
    rw [← hU] at hϑb hdef
    have hz (z : ℂ) : ((1 : ℝ) : ℂ) * z = z := by rw [Complex.ofReal_one, one_mul]
    have h : AnalyticAt ℂ (fun z ↦ ((S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v (((1 : ℝ) : ℂ) * z)).outerPieceArguments D (pieceParameterLine σ₀ z)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) :=
      ((hP.argument.rescale (r := 1) ⟨by norm_num, le_rfl⟩).family (fun z ↦ hP.points.fields_eq (((1 : ℝ) : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale 1 ⟨by norm_num, le_rfl⟩) hD hσ₀).analyticAt_pairLabelData hy hX hXY (ϑ := ϑb)
        (by change (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (v (((1 : ℝ) : ℂ) * ((y : ℂ) * Complex.I))).F.pairConfig n) ϑb; rw [hz]; exact hϑb)
        (by change ∀ b ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X), C.IsAverageDefined n S.t.1.label.ord_le (v (((1 : ℝ) : ℂ) * ((y : ℂ) * Complex.I))).F.pairConfig b; rw [hz]; exact hdef) hi hb
    refine (AnalyticAt.comp_of_eq (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (σ₀, (y : ℂ) * Complex.I)) h analyticAt_snd rfl).congr (.of_forall fun q ↦ ?_)
    have h' := S.pairLabelData_outerPieceArguments (v q.2) D (pieceParameterLine σ₀ q.2) q.1
    rw [hvf] at h'
    change (((S.A.centre.chainOf S.ξ.treated (v (((1 : ℝ) : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v (((1 : ℝ) : ℂ) * q.2)).outerPieceArguments D (pieceParameterLine σ₀ q.2)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [hvf, hz, h']
  -- the averages of the glued configuration
  have hWY : ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) ⊆ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ : x ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∧ x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport := mem_inter.1 hx
    obtain ⟨h₃, h₄⟩ : x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∧ x ∈ S.t.1.label.linkSupport := mem_inter.1 h₂
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, mem_compl.1 h₃⟩, h₄⟩
  have havg (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX : X ∈ S.ξ.treated) (hXY : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X)) :
      AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (C.complexAverages (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) U₂) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := by
    obtain h | ⟨hW, hmeet, e⟩ := Hcases S hMc hKc₁ hgeo hst hcent (S.A.centre.chainOf S.ξ.treated fc).oldField U₂ hinner X hX hXY i hi b hb
    · refine (analyticAt_const (v := ((S.t.1.label.chainInnerData (S.op n).toOperationParams S.ξ.treated (S.A.centre.chainOf S.ξ.treated fc).oldField).toComplex i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))).congr ?_
      filter_upwards [hlinks.1] with q hq
      obtain ⟨e', J, y₂, hq'⟩ := hq.1
      rw [h hq']
    obtain ⟨e', J, y₂, hq'⟩ := hlinks.1.self_of_nhds.1
    have key : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (C.complexAverage i hi (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) :=
      Scales.IsAverageDefined.analyticAt (U := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) (Hdef S hMc hKc₂ hgeo hst hcent hq' i hi b hmeet hW) fun d hd ↦ hlinks.2.1 d (bondsIn_mono (hW.trans hWY) hd)
    refine key.congr (.of_forall fun q ↦ ?_)
    beta_reduce
    rw [e]
  -- the rows
  have hrows (c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom) (hc : (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) U₂) c) (σ₀, (y : ℂ) * Complex.I) := by
    have hY₂c := (hgeo.outerStageDomains (D := D) hst).2.2.2.2.1
    refine Hmoves S.hCL (hw := S.A.E.eW_le_eM) (𝒳 := S.ξ.treated) (E := (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) (V₀ := fun q ↦ (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂))
      (U₂ := fun q ↦ S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) U₂) (e₀ := (σ₀, (y : ℂ) * Complex.I)) (α := D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) c fun X hX hcX ↦ ?_
    have hXY : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := by
      refine CubeGrid.unionSites_mono (hY₂c X hX ⟨(C.pi n S.t.1.label.ord_le).cubeOf ((C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c)), mem_inter.2 ⟨?_, CubeGrid.mem_unionSites.1 hc⟩⟩)
      exact CubeGrid.mem_unionSites.1 (componentInterior_subset X (Scales.mem_bondsWithin.1 hcX).1)
    have hcℓ : (c.1.2.2, (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.t.1.label.toDomainSeq.layerBonds c.scale c.2.1 := (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).mem_layerBonds_lbondSite c
    have hcn : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (S.t.1.label.Ω_of_lt (n + 1) n.lt_succ_self) hcℓ
    have hcI : C.bondCells c.2.1 (c.1.2.2, (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ⊆ S.t.1.label.componentInterior X := C.bondCells_subset c.2.1 ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells c.2.1 S.t.1.label.ord_le hcn)) (Scales.mem_bondsWithin.1 hcX).1 (Scales.mem_bondsWithin.1 hcX).2
    refine ⟨⟨S.A.centre.chain.labelData X, hnear X hX hXY c.scale c.2.1 (c.1.2.2, (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) (mem_inter.2 ⟨hcℓ, hcX⟩)⟩, fun i hi b hb ↦ ?_⟩
    have hbI : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X) := mem_inter.2 ⟨(mem_inter.1 hb).1, Scales.bondsWithin_mono hcI (mem_inter.1 hb).2⟩
    exact ⟨hdata X hX hXY i hi b hbI, havg X hX hXY i hi b hbI⟩
  rw [← hU₂]
  refine ⟨hlinks, eventually_all.2 fun c ↦ ?_, hrows⟩
  by_cases hc : (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)
  swap
  · exact .of_forall fun _ h ↦ absurd h hc
  exact (eventually_mem_lieC_prod S.A.𝔫.cubeTest.hG hy (hrows c hc) (Eventually.mono (isOpen_ball.mem_nhds hσ₀) fun σ hσ t' ht' ↦ (hpts σ hσ t' ht').2.2 c hc)).mono fun q hq _ ↦ hq

end CoreLean.WilsonLoop

end
