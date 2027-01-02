module

public import CoreLean.WilsonLoop.Core.OperationJointRows

/-!
# The third field in the parameters and the member together

Core, `prop:membership-operation`, `prop:parameter-field`(iii), (vii): over the family of an argument the third field is holomorphic in the parameters of the pieces and the member of the family together.

* `forSmall_jointThirdForm`: **the third field near a member of the segment and near parameters of the pieces**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField SequenceIndex ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- Data and a source term which are small with a factor are small with every smaller one. -/
theorem ParameterFamilies.IsSmallSource.of_factor_le {hG : G.LieInput} {T : Lattices.SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : WalkFamilies.Quad T N}
    {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ} {a a' : ℝ} (h : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟) (ha : a' ≤ a) : E.IsSmallSource Yc σ s Φ a' 𝔧 𝔟 where
  mem := h.mem
  le := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
    (add_nonneg (WalkLocal.retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _) (WalkLocal.landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _))).trans h.le

/-- **The third field is holomorphic in the parameters and the member together** (Core, `prop:membership-operation`, `prop:parameter-field`(iii), (vii)): near every member of the segment and all parameters of the pieces the second frame of the points stays good, and the third field is holomorphic there. -/
theorem forSmall_jointThirdForm [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) (Cρ : ℝ) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), (∀ K, 16 ≤ b₀ K) →
      ∃ (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (bc : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cm : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧
        ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → K.cb ≤ bc K.boundaryFree →
        ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cm K.sourceFree Cb ≤ K.m.C₂₈ → Cm K.sourceFree Cb ≤ K.m.C₄₀ → Cm K.sourceFree Cb ≤ K.Cς →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            ∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              (∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), S.IsGoodFrame (v q.2) D ((v q.2).pieceFrames D q.1).second ∧ ∀ μ x, ((v q.2).outerPieceArguments D q.1).form₁ μ x ∈ G.lieC) ∧
              ∀ μ x, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₁ μ x) (σ₀, (y : ℂ) * Complex.I) := by
  classical
  obtain ⟨rs, hrs, Hfr⟩ := OperationSetting.exists_thirdFrames B
  obtain ⟨w₁, ew, Dc, hDc, H⟩ := forSmall_thirdField B hβ hA₀ hrs
  obtain ⟨m₁, ε₁, bc₁, ϑa, hε₁, hbc₁, hϑa, H⟩ := H.exists_bound
  obtain ⟨ϑb, hϑb, HR⟩ := forSmall_jointRows B
  obtain ⟨ϑg, hϑg, HG⟩ := forSmall_goodFrames B hβ hA₀ Cρ
  refine ⟨fun K ↦ min (ϑa K) (min (ϑb K) (ϑg K)), fun K ↦ lt_min (hϑa K) (lt_min (hϑb K) (hϑg K)), fun {ϑ} hϑ ν b₀ Cs hb₀ ↦ ?_⟩
  obtain ⟨m₂, e₁, ε₂, bc₂, Cr₂, hε₂, hbc₂, HR⟩ := HR (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩) ν b₀ Cs hb₀
  obtain ⟨w₃, m₃, ε₃, ϱ₃, bc₃, e₃, Cr₃, Cm₃, hε₃, hbc₃, HG⟩ := HG (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩) ν b₀ Cs hb₀
  refine ⟨max w₁ w₃, max m₁ (max m₂ m₃), min ε₁ (min ε₂ ε₃), ϱ₃, fun K ↦ min (bc₁ K) (min (bc₂ K) (bc₃ K)), fun K Cb ↦ max (max (ew K) e₁) (e₃ K Cb), fun K ↦ max (Cr₂ K) (Cr₃ K), Cm₃, lt_min hε₁ (lt_min hε₂ hε₃), fun K ↦ lt_min (hbc₁ K) (lt_min (hbc₂ K) (hbc₃ K)), fun K hW hm hε hη hϱ hcb Cb hCb hCr he hC₂₈ hC₄₀ hCς ↦ ?_⟩
  have hW₀ : K.AreWalkNumbers 0 := { hW with cutoff := Nat.zero_le _ }
  have hW₁ : K.AreWalkNumbers w₁ := { hW with cutoff := (le_max_left _ _).trans hW.cutoff }
  have hW₃ : K.AreWalkNumbers w₃ := { hW with cutoff := (le_max_right _ _).trans hW.cutoff }
  obtain ⟨f₁, c₁, hf₁, hc₁, H⟩ := H K ((le_max_left _ _).trans hm) (hε.trans (min_le_left _ _)) (hcb.trans (min_le_left _ _))
  obtain ⟨f₂, c₂, a₂, hf₂, hc₂, ha₂, HR⟩ := HR K (((le_max_left _ _).trans (le_max_right _ _)).trans hm) (((le_max_right _ _).trans (le_max_left _ _)).trans he) (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) (hcb.trans ((min_le_right _ _).trans (min_le_left _ _))) Cb hCb ((le_max_left _ _).trans hCr)
  have hη₃ : K.nb.η ≤ ε₃ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) K.hε.1.le)
  obtain ⟨f₃, c₃, a₃, hf₃, hc₃, ha₃, HG⟩ := HG K hW₃ (((le_max_right _ _).trans (le_max_right _ _)).trans hm) (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hη₃ hϱ (hcb.trans ((min_le_right _ _).trans (min_le_right _ _))) Cb hCb ((le_max_right _ _).trans hCr) ((le_max_right _ _).trans he) hC₂₈ hC₄₀ hCς
  refine ⟨max f₁ (max f₂ f₃), min c₁ (min c₂ c₃), min (min (ϑa K) a₂) a₃, hf₁.trans (le_max_left _ _), lt_min hc₁ (lt_min hc₂ hc₃), lt_min (lt_min (hϑa K) ha₂) ha₃, fun aₛ haₛ haₛ' T f c ϖ hf hc hcc hϖ h₁ h₂ h₃ h₄ ↦ ?_⟩
  have J₁ := H T f c ϖ ((le_max_left _ _).trans hf) hc (hcc.trans (min_le_left _ _)) hϖ h₁ h₂ h₃
  have J₂ := HR T f c ϖ (((le_max_left _ _).trans (le_max_right _ _)).trans hf) hc (hcc.trans ((min_le_right _ _).trans (min_le_left _ _))) hϖ h₁ h₂ h₃
  have J₃ := HG aₛ haₛ (haₛ'.trans (min_le_right _ _)) T f c ϖ (((le_max_right _ _).trans (le_max_right _ _)).trans hf) hc (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hϖ h₁ h₂ h₃ h₄
  refine (((J₁.and J₂).and J₃).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 8)).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP D hD σ₀ hσ₀ y hy ↦ ?_
  obtain ⟨⟨⟨H, HR⟩, HG⟩, -, -, -, -, hRw⟩ := hall
  have hR : 8 ≤ C.R n := hRw n S.t.1.label.ord_le
  have hϑK : ϑ K ≤ ϑa K := (hϑ K).2.trans (min_le_left _ _)
  have hvf : ∀ z, (v z).f = fc := hP.points.fields_eq
  have hgeo : S.A.IsPieceGeometry := S.isPieceGeometry hR
  have hst : S.A.IsPieceStage D := (hP.argument.stage D hD).1
  -- the operation at the member `y`, with its second link
  obtain ⟨L, e₁, e₂, e₃, e₄⟩ := hP.link_rescale y hy D hD σ₀ hσ₀
  have hone : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hG := H n ((hP.argument.rescale hy).family (fun z ↦ hP.points.fields_eq ((y : ℂ) * z)) hP.reference_le hP.error_le hP.source_le (hP.family_rescale y hy) hD hσ₀) hϑK (hP.base_le.2.trans hϑK) (haS.trans_le (haₛ'.trans ((min_le_left _ _).trans (min_le_left _ _)))) hW₁ (((le_max_left _ _).trans (le_max_left _ _)).trans he) hP.argument.readsCurrent L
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
  obtain ⟨F₀, g₁, g₂, g₃, g₄, gB, -, gS, g₅⟩ := hG
  have hline : pieceParameterLine σ₀ Complex.I = σ₀ := pieceParameterLine_I σ₀
  -- the second link and the rows near the point
  obtain ⟨⟨hlink, hcA, hkA⟩, hrm, hrA⟩ := HR n S (haS.trans_le (haₛ'.trans ((min_le_left _ _).trans (min_le_right _ _)))) 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP D hD σ₀ hσ₀ y hy
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Config N C.size, U₂ = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc).oldField).toConfig := ⟨_, rfl⟩
  have hU₂m : ∀ μ x, U₂ μ x ∈ G.complexified := fun μ x ↦ by
    rw [hU₂]
    exact G.carrier_le_complexified (GField.isGField_toConfig _ μ x)
  have hinner (z : ℂ) : (v z).inner = U₂ := (hP.points.inner_eq z).trans hU₂.symm
  rw [← hU₂] at hrm hrA
  have hbx := (hP.valid D hD).maps.boxes
  obtain ⟨k, hk⟩ : ∃ k : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ q, k q = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (Λ D).m.v ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1)) := ⟨fun q ↦ S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (Λ D).m.v ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1)), fun _ ↦ rfl⟩
  have hkx (q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) (x : Site C.size) : k q x = if x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y then (Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x * (S.t.1.label.secondFrameGauge (S.op n) S.ξ.treated D.Y₂ (Λ D).m.v x)⁻¹ else 1 := by
    rw [hk q]
    rfl
  have hkm : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), ∀ x, k q x ∈ G.complexified := hlink.mono fun q hq x ↦ by
    rw [hkx q x]
    split_ifs with hx
    · exact G.complexified.mul_mem (hq.2.2 x hx) (G.complexified.inv_mem (G.carrier_le_complexified (secondFrameGauge_mem hbx.gauge_mem x)))
    · exact G.complexified.one_mem
  have hkA' : ∀ x ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂), AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (k q x : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := fun x _ ↦ by
    by_cases hx : x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y
    · have e : (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (k q x : Matrix (Fin N) (Fin N) ℂ)) = fun q ↦ ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x : Matrix (Fin N) (Fin N) ℂ) * (((S.t.1.label.secondFrameGauge (S.op n) S.ξ.treated D.Y₂ (Λ D).m.v x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := funext fun q ↦ congrArg Units.val ((hkx q x).trans (ite_eq_left hx))
      rw [e]
      exact (hkA x hx).fun_mul analyticAt_const
    · have e : (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (k q x : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ ((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := funext fun q ↦ congrArg Units.val ((hkx q x).trans (ite_eq_right hx))
      rw [e]
      exact analyticAt_const
  have hWY : ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) ⊆ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ : x ∈ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∧ x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport := mem_inter.1 hx
    obtain ⟨h₃, h₄⟩ : x ∈ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∧ x ∈ S.t.1.label.linkSupport := mem_inter.1 h₂
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, mem_compl.1 h₃⟩, h₄⟩
  -- the frame `F₀` at the point
  have hF₀ : S.IsSecondFrameAt (v ((y : ℂ) * Complex.I)) D σ₀ (Λ D).m.v ((Λ D).secondGauge D ((y : ℂ) * Complex.I) ((v ((y : ℂ) * Complex.I)).outerPieceArguments D σ₀)) F₀ := by
    have hi : (v ((y : ℂ) * Complex.I)).inner = (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).oldField).toConfig := by
      rw [hvf]
      exact hP.points.inner_eq _
    refine ⟨?_, ?_, fun μ x ↦ ?_⟩
    · have h : L.k₂ Complex.I = (Λ D).secondGauge D ((y : ℂ) * Complex.I) ((v ((y : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine σ₀ Complex.I)) := e₄ Complex.I
      rw [hline] at h
      rw [g₁, e₂, h]
    · rw [hi]
      have h : F₀.pairConfig = S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated
          (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f) ((v ((y : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine σ₀ Complex.I)))
          (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).oldField).toConfig := g₂
      rw [hline] at h
      exact h
    · rw [hi]
      have h : F₀.pairEntry (C.spacing 0 : ℂ) μ x = S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2))
          (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f) ((v ((y : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine σ₀ Complex.I)))
          (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).oldField).toConfig
          (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f) ((v ((y : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine σ₀ Complex.I)))) μ x := g₃ μ x
      rw [hline] at h
      exact h
  -- the data of the label do not depend on the parameters
  have hV (z : ℂ) (s s' : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v z).outerPieceArguments D s) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) = (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v z).outerPieceArguments D s') ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) := by
    have h := S.pairLabelData_outerPieceArguments (v z) D s s'
    rw [hvf] at h
    exact h
  have hsmall₀ (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) :
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ (Cubes.shrink 1 D.Y₂) ∧
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ 32
        (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ)))
        (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((y : ℂ) * Complex.I)).outerPieceArguments D σ₀) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀.pairConfig) := by
    have h : (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ (Cubes.shrink 1 D.Y₂) ∧
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ 32
        (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ)))
        (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated ((S.A.centre.chainOf S.ξ.treated (v ((y : ℂ) * Complex.I)).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v ((y : ℂ) * Complex.I)).outerPieceArguments D (pieceParameterLine σ₀ Complex.I)) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) F₀.pairConfig) := (g₅ s hs).1 32 (by norm_num) le_rfl
    rw [hvf, hline] at h
    exact h
  -- the frames near the point
  obtain ⟨F, -, hF, hFm, hFA⟩ := Hfr S hW₀ hgeo (D := D) hst (U₂ := U₂) hU₂m (𝓔 := (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) (c₂ := fun q ↦ S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1)) (V₀ := fun q ↦ (S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (k := k) (e₀ := (σ₀, (y : ℂ) * Complex.I))
    (hlink.mono fun q hq ↦ hq.2.1) hkm (fun b hb ↦ hcA b (bondsIn_mono hWY hb)) hkA' hrA hrm F₀ (hF₀.gauge_eq.trans (hk (σ₀, (y : ℂ) * Complex.I)).symm)
    (by
      have h := hF₀.config_eq
      rw [hvf, hinner] at h
      exact h)
    (fun μ x ↦ by
      have h := hF₀.entry_eq μ x
      rw [hvf, hinner] at h
      exact h)
    gB gS hsmall₀
  have hFat (q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) : S.IsSecondFrameAt (v q.2) D q.1 (Λ D).m.v ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1)) (F q) := by
    obtain ⟨j₁, j₂, j₃⟩ := hF q
    refine ⟨j₁.trans (hk q), ?_, fun μ x ↦ ?_⟩
    · rw [hvf, hinner]
      exact j₂
    · rw [hvf, hinner]
      exact j₃ μ x
  have hgood : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), S.IsGoodFrame (v q.2) D (F q) := hFm.mono fun q hq ↦ ⟨hq.1, fun s hs ↦ (hq.2 s hs).1, fun s hs ↦ by
    rw [hvf, hV q.2 s q.1]
    exact (hq.2 s hs).2⟩
  have hball : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), q.1 ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := (continuousAt_fst (p := (σ₀, (y : ℂ) * Complex.I))).eventually (isOpen_ball.mem_nhds hσ₀)
  have hsec : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), S.IsGoodFrame (v q.2) D ((v q.2).pieceFrames D q.1).second := hgood.mono fun q hq ↦ hP.points.good q.2 D hD q.1 ⟨F q, hFat q, hq⟩
  -- the third field is the field with the frames `F`
  have hform : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D q.1).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (F q) = ((v q.2).outerPieceArguments D q.1).form₁ := by
    filter_upwards [hgood, hsec, hball] with q hq hq' hqb
    have h := S.thirdField_eq_of_isGoodFrame hP.argument.pairFunction hqb (hP.points.second q.2 D hD q.1) (hFat q) hq' hq.mem_complexified (hq.defined q.1 hqb) (ParameterFamilies.IsSmallSource.of_factor_le (a := 16) (a' := 1) (hq.small q.1 hqb) (by norm_num))
    have h' : ((v q.2).outerPieceArguments D q.1).form₁ = S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D q.1).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated (v q.2).f).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (F q) := h
    rw [hvf] at h'
    exact h'.symm
  have hana (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₁ μ x) (σ₀, (y : ℂ) * Complex.I) := by
    have h : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D q.1).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v q.2).outerPieceArguments D q.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (F q) μ x) (σ₀, (y : ℂ) * Complex.I) :=
      AnalyticAt.comp_of_eq (g := fun r : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ((Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D r.1).s₁ S.A.E.label ((S.A.centre.chainOf S.ξ.treated fc).pairLabelData (S.op n).toOperationParams S.ξ.treated ((v r.2.2).outerPieceArguments D r.2.1) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (F r.2) μ x) (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (q.1, q)) (x := (σ₀, (y : ℂ) * Complex.I))
        (hFA σ₀ hσ₀ μ x) (analyticAt_fst.prod analyticAt_id) rfl
    exact h.congr (hform.mono fun q hq ↦ congrFun (congrFun hq μ) x)
  refine ⟨hsec.and (eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_), hana⟩
  exact eventually_mem_lieC_prod S.A.𝔫.cubeTest.hG hy (hana μ x) (Eventually.mono (isOpen_ball.mem_nhds hσ₀) fun σ hσ t' ht' ↦ (HG n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP D hD σ hσ t' ht').2.1 μ x)

end CoreLean.WilsonLoop

end
