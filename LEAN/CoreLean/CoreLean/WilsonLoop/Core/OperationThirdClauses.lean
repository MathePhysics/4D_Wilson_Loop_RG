module

public import CoreLean.WilsonLoop.Core.OperationGoodFrames
public import CoreLean.WilsonLoop.Core.OperationJointForm
public import CoreLean.WilsonLoop.Core.OperationRealFrames
public import CoreLean.WilsonLoop.Core.OperationRealThirdForm
public import CoreLean.WilsonLoop.Core.OperationThirdData
public import CoreLean.WilsonLoop.Core.OperationThirdPoint

/-!
# The third field of the points of an operation

Core, `prop:chain-membership`(iii), `prop:membership-operation`, `prop:boundary-fields`: the clauses of the third field over the family of an argument, and the family of an argument of an operation.

* `forSmall_isThirdFamily`: **the clauses of the third field**.
* `forSmall_operationFamily`: **the family of an argument**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- A label has finitely many stages, since a stage consists of four sets of cubes and sites. -/
private theorem finite_chainDomains {C : CubeSystem} {n : ℕ} (ℓ : Label C n) : Finite ℓ.ChainDomains :=
  Finite.of_injective (fun D : ℓ.ChainDomains ↦ (D.Y, D.Y₃, D.Y₂, D.Y₁)) fun D D' h ↦ by
    obtain ⟨h₁, h₂, h₃, h₄⟩ : D.Y = D'.Y ∧ D.Y₃ = D'.Y₃ ∧ D.Y₂ = D'.Y₂ ∧ D.Y₁ = D'.Y₁ := by simpa only [Prod.mk.injEq] using h
    cases D
    cases D'
    simp only at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    rfl

/-- **The clauses of the third field** (Core, `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings the points over the family of an argument are chains, and the third field and the data of the third link are holomorphic and real. -/
theorem forSmall_isThirdFamily [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) (Cρ : ℝ) :
    ∃ ϑ₁ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₁ K) ∧ ∀ {ϑ : OperationConstants G B → ℝ}, (∀ K, 0 < ϑ K ∧ ϑ K ≤ ϑ₁ K) → ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (b₀ : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), (∀ K, 16 ≤ b₀ K) →
      ∃ (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (bc : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cm : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 0 < bc K) ∧
        ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → K.cb ≤ bc K.boundaryFree →
        ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cm K.sourceFree Cb ≤ K.m.C₂₈ → Cm K.sourceFree Cb ≤ K.m.C₄₀ → Cm K.sourceFree Cb ≤ K.Cς →
        ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
          ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
            (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t tΛ τ₀ : ℝ),
            S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t (ϑ K) tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
            S.Φ.IsThirdFamily S.A 𝒟 (Real.exp K.κ₁) K.ν K.cb (ϑ K) v := by
  classical
  obtain ⟨ϑa, hϑa, HC⟩ := forSmall_goodFrames B hβ hA₀ Cρ
  obtain ⟨ϑb, hϑb, HJ⟩ := forSmall_jointThirdForm B hβ hA₀ Cρ
  obtain ⟨ϑc, hϑc, HR⟩ := forSmall_realThirdForm B hβ hA₀
  obtain ⟨ϑd, hϑd, HD⟩ := forSmall_jointThirdData B
  refine ⟨fun K ↦ min (min (ϑa K) (ϑb K)) (min (ϑc K) (ϑd K)), fun K ↦ lt_min (lt_min (hϑa K) (hϑb K)) (lt_min (hϑc K) (hϑd K)), fun {ϑ} hϑ ν b₀ Cs hb₀ ↦ ?_⟩
  obtain ⟨wa, ma, εa, ϱa, bca, ea, Cra, Cma, hεa, hbca, HC⟩ := HC (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) ν b₀ Cs hb₀
  obtain ⟨wb, mb, εb, ϱb, bcb, eb, Crb, Cmb, hεb, hbcb, HJ⟩ := HJ (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩) ν b₀ Cs hb₀
  obtain ⟨wc, mc, εc, bcc, ec, Crc, hεc, hbcc, HR⟩ := HR (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩) ν b₀ Cs
  obtain ⟨md, ed, εd, bcd, Crd, hεd, hbcd, HD⟩ := HD (ϑ := ϑ) (fun K ↦ ⟨(hϑ K).1, (hϑ K).2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩) ν b₀ Cs hb₀
  obtain ⟨me, ee, εe, Cre, hεe, HG⟩ := forSmall_realFrames B ν Cs hb₀
  refine ⟨max (max wa wb) wc, max (max ma mb) (max mc (max md me)), min (min εa εb) (min εc (min εd εe)), max ϱa ϱb, fun K ↦ min (min (bca K) (bcb K)) (min (bcc K) (bcd K)), fun K Cb ↦ max (max (ea K Cb) (eb K Cb)) (max (ec K) (max ed ee)), fun K ↦ max (max (Cra K) (Crb K)) (max (Crc K) (max (Crd K) (Cre K))),
    fun K Cb ↦ max (Cma K Cb) (Cmb K Cb), lt_min (lt_min hεa hεb) (lt_min hεc (lt_min hεd hεe)), fun K ↦ lt_min (lt_min (hbca K) (hbcb K)) (lt_min (hbcc K) (hbcd K)), fun K hW hm hε hη hϱ hcb Cb hCb hCr he hC₂₈ hC₄₀ hCς ↦ ?_⟩
  obtain ⟨⟨hma, hmb⟩, hmc, hmd, hme⟩ : (ma ≤ K.eMc ∧ mb ≤ K.eMc) ∧ mc ≤ K.eMc ∧ md ≤ K.eMc ∧ me ≤ K.eMc := by simpa only [max_le_iff] using hm
  obtain ⟨⟨hεa', hεb'⟩, hεc', hεd', hεe'⟩ : (K.nb.ε ≤ εa ∧ K.nb.ε ≤ εb) ∧ K.nb.ε ≤ εc ∧ K.nb.ε ≤ εd ∧ K.nb.ε ≤ εe := by simpa only [le_min_iff] using hε
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ : (K.cb ≤ bca K.boundaryFree ∧ K.cb ≤ bcb K.boundaryFree) ∧ K.cb ≤ bcc K.boundaryFree ∧ K.cb ≤ bcd K.boundaryFree := by simpa only [le_min_iff] using hcb
  obtain ⟨⟨hCa, hCb'⟩, hCc, hCd, hCe⟩ : (Cra K.sizeFree ≤ Cb ∧ Crb K.sizeFree ≤ Cb) ∧ Crc K.sizeFree ≤ Cb ∧ Crd K.sizeFree ≤ Cb ∧ Cre K.sizeFree ≤ Cb := by simpa only [max_le_iff] using hCr
  obtain ⟨⟨hea, heb⟩, hec, hed, hee⟩ : (ea K.sizeFree Cb ≤ K.e ∧ eb K.sizeFree Cb ≤ K.e) ∧ ec K.sizeFree ≤ K.e ∧ ed ≤ K.e ∧ ee ≤ K.e := by simpa only [max_le_iff] using he
  have hWa : K.AreWalkNumbers wa := ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hWb : K.AreWalkNumbers wb := ⟨((le_max_right _ _).trans (le_max_left _ _)).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hWc : K.AreWalkNumbers wc := ⟨(le_max_right _ _).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hηa : K.nb.η ≤ εa * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) K.hε.1.le)
  have hηb : K.nb.η ≤ εb * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) K.hε.1.le)
  obtain ⟨fa, ca, aa, hfa, hca, haa, HC⟩ := HC K hWa hma hεa' hηa ((le_max_left _ _).trans hϱ) hba Cb hCb hCa hea ((le_max_left _ _).trans hC₂₈) ((le_max_left _ _).trans hC₄₀) ((le_max_left _ _).trans hCς)
  obtain ⟨fb, cb, ab, hfb, hcb', hab, HJ⟩ := HJ K hWb hmb hεb' hηb ((le_max_right _ _).trans hϱ) hbb Cb hCb hCb' heb ((le_max_right _ _).trans hC₂₈) ((le_max_right _ _).trans hC₄₀) ((le_max_right _ _).trans hCς)
  obtain ⟨fc', cc, ac, hfc, hcc, hac, HR⟩ := HR K hWc hmc hεc' hbc Cb hCb hCc hec
  obtain ⟨fd, cd, ad, hfd, hcd, had, HD⟩ := HD K hmd hed hεd' hbd Cb hCb hCd
  refine ⟨max (max fa fb) (max fc' fd), min (min ca cb) (min cc cd), min (min aa ab) (min ac ad), (hfa.trans (le_max_left _ _)).trans (le_max_left _ _), lt_min (lt_min hca hcb') (lt_min hcc hcd), lt_min (lt_min haa hab) (lt_min hac had), fun aₛ haₛ haₛ' T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ h₄ ↦ ?_⟩
  obtain ⟨⟨hfa', hfb'⟩, hfc', hfd'⟩ : (fa ≤ f ∧ fb ≤ f) ∧ fc' ≤ f ∧ fd ≤ f := by simpa only [max_le_iff] using hf
  obtain ⟨⟨hca', hcb''⟩, hcc', hcd'⟩ : (c ≤ ca ∧ c ≤ cb) ∧ c ≤ cc ∧ c ≤ cd := by simpa only [le_min_iff] using hc'
  obtain ⟨⟨haa', hab'⟩, hac', had'⟩ : (aₛ ≤ aa ∧ aₛ ≤ ab) ∧ aₛ ≤ ac ∧ aₛ ≤ ad := by simpa only [le_min_iff] using haₛ'
  have hf₁ : 1 ≤ f := hfa.trans hfa'
  have hτ : 0 < 1 / (16 * c) := by positivity
  have Ga := HC aₛ haₛ haa' T f c ϖ hfa' hc hca' hϖ h₁ h₂ h₃ h₄
  have Gb := HJ aₛ haₛ hab' T f c ϖ hfb' hc hcb'' hϖ h₁ h₂ h₃ h₄
  have Gc := HR T f c ϖ hfc' hc hcc' hϖ h₁ h₂ h₃
  have Gd := HD T f c ϖ hfd' hc hcd' hϖ h₁ h₂ h₃
  have Ge := HG K hme hee hεe' Cb hCb.le hCe T f c ϖ hf₁ hc hϖ h₁ h₂ h₃
  refine (((Ga.and Gb).and (Gc.and Gd)).and (Ge.and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hall n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP ↦ ?_
  obtain ⟨⟨⟨ga, gb⟩, gc, gd⟩, ge, hpos, hsm, -, -, hRw⟩ := hall
  -- the numbers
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
  have hArg : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz := hP.argument
  have hvf (z : ℂ) : (v z).f = fc := hP.points.fields_eq z
  have hvF (z : ℂ) : (v z).F = S.firstFrame Yp (Pz z) (Fz z) := hP.points.pair_eq z
  have hfin : 𝒟.Finite := by
    have h : Finite S.t.1.label.ChainDomains := finite_chainDomains S.t.1.label
    exact Set.toFinite 𝒟
  have hgeo : S.A.IsPieceGeometry := S.isPieceGeometry hR
  have hκ : 0 < S.A.κ := by
    rw [S.hκ]
    exact one_pos.trans_le K.hκ₁
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [hzero]
    exact Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero
  -- the parameters of the line and the member together
  have hlineA (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (z₀ : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine s z, z)) z₀ := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine s z₀ j a).prod analyticAt_id
  have hlineT (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (z₀ : ℂ) : Tendsto (fun z : ℂ ↦ (pieceParameterLine s z, z)) (𝓝 z₀) (𝓝 (pieceParameterLine s z₀, z₀)) := (hlineA s z₀).continuousAt.tendsto
  have hlineR (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : Tendsto (fun x : ℝ ↦ (pieceParameterLine s (x : ℂ), (x : ℂ))) (𝓝 0) (𝓝 (pieceParameterLine s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I)) := (hlineT s (((0 : ℝ) : ℂ) * Complex.I)).comp hof
  -- a good point is a frame of the chain
  have hbase (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, (v z).F.config μ x ∈ G.complexified :=
    (hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hy).mono fun z hz μ x ↦ by
      obtain ⟨-, -, k₃, k₄⟩ := hz.forms rfl rfl rfl
      have k₅ : (v z).F.config μ x = _ := (congrArg (fun F : PairFrame N C.size ↦ F.config μ x) (hvF z)).trans (congrFun (congrFun k₄ μ) x)
      rw [k₅]
      exact expMul_mem_complexified B.hG (fun μ x ↦ G.carrier_le_complexified (GField.isGField_toConfig _ μ x)) (fun μ x ↦ (k₃ μ x).1) μ x
  have hpoint (D : S.t.1.label.ChainDomains) (hD : D ∈ 𝒟) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
      S.IsLinkPoint fc D (ν K.sizeFree) (Λ D).m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨(Λ D).W z, (Λ D).form z, (Λ D).g₀ z⟩ ((Λ D).g₂ z) ((Λ D).𝔄 z) (v z) s' :=
    ((hP.valid D hD).family.point y hy).mono fun z hz ↦ hz (v z) (hvF z) (hvf z) (hP.points.first_eq z D hD)
  have hframe (D : S.t.1.label.ChainDomains) (hD : D ∈ 𝒟) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), S.IsGoodFrame (v z) D ((v z).pieceFrames D s').second → (v z).IsPieceFrame D s' :=
    ((hbase y hy).and (hpoint D hD y hy)).mono fun z hz s' hs' hg ↦ S.isPieceFrame_of_isGoodFrame (hb₀ K) hs' (hz.2 s' hs') (hvf z) hz.1 (hP.points.second z D hD s') hg
  have hC := ga n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP
  have hJ := gb n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP
  have hϑ₂ : ϑ K / 2 < ϑ K := half_lt_self (hϑ K).1
  have hreal := gc n S (haS.trans_le hac') 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP fun D hD σ₀ hσ₀ ↦ (hJ D hD σ₀ hσ₀ 0 hI₀).1.mono fun q hq ↦ hq.1
  obtain ⟨hdata, hdataR⟩ := gd n S (haS.trans_le had') 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hP fun D hD σ hσ y hy ↦
    ⟨(hC D hD σ hσ y hy).2.1, fun b hb ↦ ((hC D hD σ hσ y hy).2.2.1.le hb).trans hϑ₂.le, (hJ D hD σ hσ y hy).1.mono fun q hq ↦ hq.2, (hJ D hD σ hσ y hy).2⟩
  exact
    { chain := fun y hy ↦ ⟨hgeo, hκ, hArg.pairFunction, fun D hD s hs ↦ (hframe D hD y hy).self_of_nhds s hs (hC D hD s hs y hy).1⟩
      chain_real := fun s hs ↦ by
        have h : ∀ᶠ x : ℝ in 𝓝 0, ∀ D ∈ 𝒟, (v x).IsPieceFrame D (pieceParameterLine s x) := (eventually_all_finite hfin).2 fun D hD ↦ by
          filter_upwards [hof.eventually (hframe D hD 0 hI₀), (hlineR s).eventually (hJ D hD _ (pieceParameterLine_mem_ball hs hI₀) 0 hI₀).1, eventually_pieceParameterLine_mem_ball hs] with x h₁ h₂ h₃
          exact h₁ _ h₃ h₂.1
        exact h.mono fun x hx ↦ ⟨hgeo, hκ, hArg.pairFunction, fun D hD s' hs' ↦ (Set.mem_singleton_iff.1 hs') ▸ hx D hD⟩
      compatible := by
        have h : ∀ᶠ x : ℝ in 𝓝 0, ∀ D ∈ 𝒟, ∀ σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), (∀ j i, (σ j i).im = 0) → (∀ w, ((v x).pieceFrames D σ).first.gauge w ∈ G.carrier) ∧ ∀ w, ((v x).pieceFrames D σ).second.gauge w ∈ G.carrier :=
          (eventually_all_finite hfin).2 (ge n S 𝒟 Yp fc p Pz Fz Λ v t (ϑ K) tΛ τ₀ hP)
        exact h.mono fun x hx D hD D' hD' _ _ s hs s' hs' hsr hsr' ↦ ⟨fun _ w _ ↦ mul_mem (inv_mem ((hx D' hD' s' hs' hsr').1 w)) ((hx D hD s hs hsr).1 w), fun _ w _ ↦ mul_mem (inv_mem ((hx D' hD' s' hs' hsr').2 w)) ((hx D hD s hs hsr).2 w)⟩
      joint := fun D hD s hs y hy i hi b hb ↦ by
        have h := hdata D hD _ (pieceParameterLine_mem_ball hs hy) y hy i hi b hb
        rw [← hvf Complex.I] at h
        exact h
      joint_real := fun D hD s _ ↦ (hdataR D hD).mono fun x hx i hi b hb hbℓ ↦ by
        have h := hx (pieceParameterLine s x) i hi b hb hbℓ
        rw [← hvf Complex.I] at h
        exact h
      form := fun D hD s hs ↦ by
        refine ⟨fun y hy ↦ ?_, (hreal D hD s hs).mono fun x hx b _ ↦ hx b.1 b.2⟩
        have hσ : pieceParameterLine s ((y : ℂ) * Complex.I) ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := pieceParameterLine_mem_ball hs hy
        have hana (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z : ℂ ↦ ((v z).outerPieceArguments D (pieceParameterLine s z)).form₁ μ x) ((y : ℂ) * Complex.I) :=
          AnalyticAt.comp_of_eq (g := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₁ μ x) (f := fun z : ℂ ↦ (pieceParameterLine s z, z)) (x := (y : ℂ) * Complex.I) ((hJ D hD _ hσ y hy).2 μ x) (hlineA s _) rfl
        have hle : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)), S.t.1.label.toDomainSeq.spacingAt b.2 * ‖((v z).outerPieceArguments D (pieceParameterLine s z)).form₁ b.1 b.2‖ ≤ ϑ K := (eventually_all_finset _).2 fun b hb ↦ by
          have hcont : ContinuousAt (fun z : ℂ ↦ S.t.1.label.toDomainSeq.spacingAt b.2 * ‖((v z).outerPieceArguments D (pieceParameterLine s z)).form₁ b.1 b.2‖) ((y : ℂ) * Complex.I) := continuousAt_const.mul (hana b.1 b.2).continuousAt.norm
          exact (hcont.eventually_lt continuousAt_const (((hC D hD _ hσ y hy).2.2.1.le hb).trans_lt hϑ₂)).mono fun z hz ↦ hz.le
        refine ⟨fun b _ ↦ hana b.1 b.2, ?_⟩
        filter_upwards [(hlineT s _).eventually (hJ D hD _ hσ y hy).1, hle] with z hz₁ hz₂ b hb
        exact ⟨hz₁.2 b.1 b.2, hz₂ b hb⟩
      form_decay := fun D hD s hs y hy ↦ by
        have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
        have hθ₀ : 0 ≤ S.A.E.label.θ / 4 := by
          rw [hsup.label.θ_eq]
          exact div_nonneg (div_nonneg K.Wc.δ_pos.le (by norm_num)) (by norm_num)
        exact (hC D hD _ (pieceParameterLine_mem_ball hs hy) y hy).2.2.1.mono Subset.rfl (half_pos (hϑ K).1).le hϑ₂.le hθ₀ le_rfl
      profile := fun D hD s hs y hy x hx hx₁ hx₂ ↦ by
        have h := (hC D hD _ (pieceParameterLine_mem_ball hs hy) y hy).2.2.2 x hx hx₁ hx₂
        rw [← hvf Complex.I] at h
        exact h }

/-- **The family of an argument** (Core, `prop:chain-membership`(i), (iii), `prop:membership-operation`): for small couplings, a family of pairs from the real pairs to the argument, over the gauge field of an operation, has the points of
the chain above it, with bounds `t₁`, `τ₀` below any number chosen before the thresholds. The bases lie near regular data, so that `η/ε` is small and the size `ϱ` of their sequences is large. The bound `C_ρ` of the ratio `C^α₁/C^α₀` of the radii is given before all other constants (Core, the constants of the construction), and the constant `C_b` of the regularity of the gauge field is chosen before the block size `M` (Core, `eq:boundary-constants`), which is chosen before `C₂₈`, `C₄₀`, and `C_ς`. The operators of the walks and the pairs have the same exponent `β_d = 1/2`. The bounds of `c_∂` and of `a_⋆` are chosen after the constants with which they are compared; the third field is given by `StepFrame.IsThirdFamily`. The bounds of the components hold at the gauge field of the centre too, with the same number `ς`, and there the data of the last stage are those of the centre (Core, `lem:label-data-background`). -/
theorem forSmall_operationFamily [ConnectedSpace G.carrier] (B : OperationBase G) (hodd : Odd B.L) (hβ : B.βd = 1 / 2) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) (Cρ : ℝ) :
    ∃ (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (b₀ : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 0 < b₀ K) ∧ ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → K.cb ≤ b₀ K.boundaryFree →
    ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cs K.sourceFree Cb ≤ K.m.C₂₈ → Cs K.sourceFree Cb ≤ K.m.C₄₀ → Cs K.sourceFree Cb ≤ K.Cς → ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
        ∃ (v : ℂ → S.A.TermPiecePoint) (t₀ t₁ τ₀ e₃ ς : ℝ), (0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ ϑ K) ∧ τ₀ ≤ ϑ K ∧ (0 ≤ e₃ ∧ e₃ ≤ K.Cς * S.Φ.ρ.ρ₀ n) ∧ ς ≤ K.Cς * S.Φ.ρ.ρ₀ n ∧ (∀ z, (v z).f = fc) ∧ S.Φ.IsPointFamily S.A 𝒟 (Real.exp K.κ₁) K.ν K.m (flowGaugeRadius B.hr B.hG B.L) K.cb (fun j ↦ K.Cς * a.ε j) t₀ t₁ τ₀ e₃ ς p Pz Fz v ∧
          S.Φ.IsThirdFamily S.A 𝒟 (Real.exp K.κ₁) K.ν K.cb t₁ v ∧ ∀ D ∈ 𝒟, ∀ X (hX : X ∈ S.ξ.treated), X ⊆ D.Y₂ → S.A.IsComponentBounded hX K.nb.Kd K.nb.ε ς ς (fun j ↦ K.Cς * a.ε j) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig (fc X) ∧
            (S.A.h𝒳 X hX).lastStageData (P := (S.op n).toOperationParams) S.A.hL S.A.𝔫 (C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n)
              (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n)) (fc X).box (fc X).old.toComplex = (S.A.centre.label X).data.toComplex := by
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ArgumentNumbers, A₀.Supplies B.hG B.L := ArgumentNumbers.exists_supplies (hG := B.hG) (L := B.L) hodd B.hL
  obtain ⟨ϑ₁, hϑ₁, HT⟩ := forSmall_isThirdFamily B hβ hA₀ Cρ
  obtain ⟨ϑ', hϑ'⟩ : ∃ ϑ' : OperationConstants G B → ℝ, ϑ' = fun K ↦ min (ϑ K) (ϑ₁ K) := ⟨_, rfl⟩
  have hϑ'₀ (K : OperationConstants G B) : 0 < ϑ' K := hϑ' ▸ lt_min (hϑ K) (hϑ₁ K)
  have hϑ'₁ (K : OperationConstants G B) : ϑ' K ≤ ϑ K := hϑ' ▸ min_le_left _ _
  have hϑ'₂ (K : OperationConstants G B) : ϑ' K ≤ ϑ₁ K := hϑ' ▸ min_le_right _ _
  obtain ⟨ν, b₀, w₁, m₁, ε₁, ϱ₁, e₁, Cr₁, Cl, Cs, hε₁, hb₀, HA⟩ := forSmall_pointFamily B hβ hA₀ hϑ'₀ Cρ
  obtain ⟨w₂, m₂, ε₂, ϱ₂, bc, e₂, Cr₂, Cm, hε₂, hbc, HT⟩ := HT (ϑ := ϑ') (fun K ↦ ⟨hϑ'₀ K, hϑ'₂ K⟩) ν b₀ Cl hb₀
  refine ⟨max w₁ w₂, max m₁ m₂, min ε₁ ε₂, max ϱ₁ ϱ₂, bc, fun K Cb ↦ max (e₁ K Cb) (e₂ K Cb), fun K ↦ max 1 (max (Cr₁ K) (Cr₂ K)), fun K Cb ↦ max (Cs K Cb) (Cm K Cb), lt_min hε₁ hε₂, hbc, fun K hW hm hε hη hϱ hb Cb hCb he hC₂₈ hC₄₀ hCς ↦ ?_⟩
  have hW₁ : K.AreWalkNumbers w₁ := ⟨(le_max_left w₁ w₂).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hW₂ : K.AreWalkNumbers w₂ := ⟨(le_max_right w₁ w₂).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hCb₀ : 0 < Cb := one_pos.trans_le ((le_max_left _ _).trans hCb)
  have hCb₁ : Cr₁ K.sizeFree ≤ Cb := (le_max_left _ _).trans ((le_max_right _ _).trans hCb)
  have hCb₂ : Cr₂ K.sizeFree ≤ Cb := (le_max_right _ _).trans ((le_max_right _ _).trans hCb)
  have hη₁ : K.nb.η ≤ ε₁ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right (min_le_left ε₁ ε₂) K.hε.1.le)
  have hη₂ : K.nb.η ≤ ε₂ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right (min_le_right ε₁ ε₂) K.hε.1.le)
  obtain ⟨a₁, ha₁, G₁⟩ := HA K hW₁ ((le_max_left m₁ m₂).trans hm) (hε.trans (min_le_left _ _)) hη₁ ((le_max_left ϱ₁ ϱ₂).trans hϱ) Cb hCb₀ hCb₁ ((le_max_left _ _).trans he) ((le_max_left _ _).trans hC₂₈) ((le_max_left _ _).trans hC₄₀) ((le_max_left _ _).trans hCς)
  obtain ⟨f₂, c₂, a₂, hf₂, hc₂, ha₂, G₂⟩ := HT K hW₂ ((le_max_right m₁ m₂).trans hm) (hε.trans (min_le_right _ _)) hη₂ ((le_max_right ϱ₁ ϱ₂).trans hϱ) hb Cb hCb₀ hCb₂ ((le_max_right _ _).trans he) ((le_max_right _ _).trans hC₂₈) ((le_max_right _ _).trans hC₄₀) ((le_max_right _ _).trans hCς)
  refine ⟨f₂, min c₂ (K.cb / 15), min a₁ a₂, hf₂, lt_min hc₂ (div_pos K.hcb (by norm_num)), lt_min ha₁ ha₂, fun aₛ haₛ haₛ' T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ h₄ ↦ ?_⟩
  have hcb : 15 * c ≤ K.cb := by linarith only [hc'.trans (min_le_right c₂ (K.cb / 15))]
  refine ((G₁ aₛ haₛ (haₛ'.trans (min_le_left _ _)) T f c ϖ (hf₂.trans hf) hc hcb hϖ h₁ h₂ h₃ h₄).and (G₂ aₛ haₛ (haₛ'.trans (min_le_right _ _)) T f c ϖ hf hc (hc'.trans (min_le_left _ _)) hϖ h₁ h₂ h₃ h₄)).mono ?_
  rintro a C ⟨I₁, I₂⟩ n S haS 𝒟 Yp fc p Pz Fz hArg
  obtain ⟨Λ, v, t, tΛ, τ₀, hL⟩ := I₁ n S haS 𝒟 Yp fc p Pz Fz hArg
  exact ⟨v, t, ϑ' K, τ₀, 6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n), Cl K.sourceFree Cb * S.Φ.ρ.ρ₀ n, ⟨hL.reference_le.1, hL.reference_le.2, hϑ'₁ K⟩, hL.base_le.2.trans (hϑ'₁ K), hL.error_le, hL.source_le, hL.points.fields_eq, hL.family,
    I₂ n S haS 𝒟 Yp fc p Pz Fz Λ v t tΛ τ₀ hL, hL.centre_component⟩

end CoreLean.WilsonLoop

end
