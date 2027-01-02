module

public import CoreLean.WilsonLoop.Core.OperationGluedFrame
public import CoreLean.WilsonLoop.Core.OperationPointFamily

/-!
# The second link in the parameters and the member together

Core, `prop:second-configuration`, its last sentence, `prop:membership-operation`, `prop:parameter-field`(iii): over the family of an argument the second configuration of the points and the transformation `k₂` are holomorphic in the parameters of the pieces and the member together, with values in `G^c`.

* `forSmall_jointLinks`: **the second configuration and the transformation `k₂` near a member of the segment and near parameters of the pieces**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The second link in the parameters and the member together** (Core, `prop:second-configuration`, its last sentence; `prop:membership-operation`): for small couplings, near a member of the segment and near parameters of the pieces, the second configuration of the points is defined, it and the transformation `k₂` have their values in `G^c`, and they are holomorphic there in the parameters and the member together. -/
theorem forSmall_jointLinks [ConnectedSpace G.carrier] (B : OperationBase G) (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) {b₀ : OperationConstants G B → ℝ} (hb₀ : ∀ K, 16 ≤ b₀ K) :
    ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ) (Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 ≤ Cb → Cr K.sizeFree ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t t₁ tΛ τ₀ : ℝ),
          S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t t₁ tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v → τ₀ ≤ K.m.ϑ →
          ∀ D ∈ 𝒟, ∀ σ₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
            (∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), (∃ (e : ℝ) (J : LinkArgument N C.toScales) (y₂ : Form1 N C.size), S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl e ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1) J y₂ ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1))) ∧
              (∀ μ x, S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1) μ x ∈ G.complexified) ∧
              ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, (Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x ∈ G.complexified) ∧
            (∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((v q.2).outerPieceArguments D q.1) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I)) ∧
            ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1) x : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := by
  obtain ⟨m₁, e₁, ε₁, hε₁, H₃⟩ := forSmall_linkFamily B ν Cs
  obtain ⟨Cr, H₅⟩ := forSmall_areBoxFieldsDefined B
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  have hd₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  refine ⟨max m₁ (B.Kₘ.R₂ * B.Kₘ.M₁), e₁, min ε₁ (secondLinkRadius B.hr B.hG B.L / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1))), Cr, lt_min hε₁ (div_pos (secondLinkRadius_pos B.hr B.hG B.L) hd₀), fun K hmc he hε Cb hCb hCr T f c ϖ hf hc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hτ : 0 < 1 / (16 * c) := by positivity
  have hb₁ : 1 ≤ b₀ K := (by norm_num : (1 : ℝ) ≤ 16).trans (hb₀ K)
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := ((le_max_right _ _).trans hmc).trans (Nat.lt_pow_self hL₁).le
  have hεr : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ secondLinkRadius B.hr B.hG B.L := (le_div_iff₀' hd₀).1 (hε.trans (min_le_right _ _))
  have G₃ := H₃ K ((le_max_left _ _).trans hmc) he (hε.trans (min_le_left _ _)) Cb hCb T f c ϖ hf h₁ h₂ h₃
  have G₅ := H₅ K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃
  refine ((G₃.and G₅).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8)).mono fun a C hall n S hMς 𝒟 Yp fc p Pz Fz Λ v t t₁ tΛ τ₀ hP hτm D hD σ₀ hσ₀ y hy ↦ ?_
  obtain ⟨⟨g₃, g₅⟩, hpos, hsm, -, -, hRw⟩ := hall
  -- the numbers
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hR : 8 ≤ C.R n := hRw n hn
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf₀
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have hρ₀' : S.Φ.ρ.ρ₀ n ≤ 1 / (16 * c) := by
      rw [S.hρ]
      exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left hρ₀' hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hArg : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz := hP.argument
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := hArg.areConfigDomains hR hD
  have hX : p.X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) := hArg.set
  have hval := hP.valid D hD
  have hvF (z : ℂ) : (v z).F = S.firstFrame Yp (Pz z) (Fz z) := hP.points.pair_eq z
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hvF z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hArg.isMember hc.le hcρ hy
  -- what holds or is holomorphic along the family is so for the parameters and the member together
  have hev {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), Q z) : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), Q q.2 := (continuousAt_snd (p := (σ₀, (y : ℂ) * Complex.I))).eventually h
  have han {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℂ → V} (h : AnalyticAt ℂ g ((y : ℂ) * Complex.I)) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ g q.2) (σ₀, (y : ℂ) * Complex.I) :=
    AnalyticAt.comp_of_eq (g := g) (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (σ₀, (y : ℂ) * Complex.I)) h analyticAt_snd rfl
  have hpar (j : Fin 3) (i : (C.pi n S.t.1.label.ord_le).Idx) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ q.1 j i) (σ₀, (y : ℂ) * Complex.I) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (C.pi n S.t.1.label.ord_le).Idx ↦ ℂ) i).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ (C.pi n S.t.1.label.ord_le).Idx → ℂ) j).comp (ContinuousLinearMap.fst ℂ (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) ℂ))).analyticAt _
  have hball : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), q.1 ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := (continuousAt_fst (p := (σ₀, (y : ℂ) * Complex.I))).eventually (isOpen_ball.mem_nhds hσ₀)
  have hpoint : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
      S.IsLinkPoint fc D (ν K.sizeFree) (Λ D).m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) (v q.2) s' :=
    hev ((hval.family.point y hy).mono fun z hz ↦ hz (v z) (hvF z) (hP.points.fields_eq z) (hP.points.first_eq z D hD))
  -- the first field
  have hfirst (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((v q.2).outerPieceArguments D q.1).form₃ μ x) (σ₀, (y : ℂ) * Complex.I) := by
    have hF := S.analyticAt_firstField hArg.toIsArgumentChain hR (X := p.X) hX (p := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ Pz q.2) (F := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ Fz q.2) (e₀ := (σ₀, (y : ℂ) * Complex.I))
      (hev (Q := fun z ↦ ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)), (Pz z).Ub μ x ∈ G.complexified) ((hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hy).mono fun z hz μ x ↦ by
        obtain ⟨-, -, k₃, k₄⟩ := hz.forms rfl rfl rfl
        have k₅ := congrFun (congrFun k₄ μ) (x.cast S.Φ.D₀.size_eq_N0.symm)
        rw [Config.cast_apply_cast] at k₅
        rw [k₅]
        exact expMul_mem_complexified B.hG (fun μ x ↦ G.carrier_le_complexified (GField.isGField_toConfig _ μ x)) (fun μ x ↦ (k₃ μ x).1) μ _))
      (fun μ x ↦ han ((hArg.analytic y hy).1 μ x)) (fun μ x ↦ han ((hArg.analytic y hy).2.1 μ x)) (fun μ ν' x h h' ↦ han ((hArg.analytic y hy).2.2.K μ ν' x h h')) (fun x h ↦ han ((hArg.analytic y hy).2.2.ψ x h))
      (g₅ n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem) hD
      (hpoint.mono fun q hq s' hs' ↦ by
        have k₁ := (hq s' hs').first 1 le_rfl hb₁
        rwa [hvF q.2] at k₁)
      (s := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ q.1) hσ₀ hpar μ x
    refine hF.congr (.of_forall fun q ↦ ?_)
    beta_reduce
    rw [← hvF q.2]
    rfl
  -- the arguments of the two links near the point
  have hpt : ∀ᶠ q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ in 𝓝 (σ₀, (y : ℂ) * Complex.I), S.IsLinkPoint fc D (ν K.sizeFree) (Λ D).m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) (v q.2) q.1 :=
    (hpoint.and hball).mono fun q hq ↦ hq.1 q.1 hq.2
  have hW (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ((Λ D).W q.2 μ x : Matrix (Fin N) (Fin N) ℂ)) (σ₀, (y : ℂ) * Complex.I) := han (((hval.family.analytic y hy).1 μ x).2.1)
  have h𝔄 (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (Λ D).𝔄 q.2 μ x) (σ₀, (y : ℂ) * Complex.I) := han (((hval.family.analytic y hy).1 μ x).2.2)
  obtain ⟨k₁, k₂, -, k₄⟩ := g₃ n S 𝒟 Yp fc hArg.toIsArgumentChain D hD (b₀ K) t tΛ τ₀ (hb₀ K) hP.box_nonneg hP.base_le.1.le (Λ D).m hval.maps hval.first (𝓔 := (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ) (e₀ := (σ₀, (y : ℂ) * Complex.I)) (fun q ↦ (Λ D).W q.2) (fun q ↦ (Λ D).form q.2) (fun q ↦ (Λ D).𝔄 q.2) (fun q ↦ (Λ D).g₀ q.2) (fun q ↦ (Λ D).g₂ q.2)
    (fun q ↦ v q.2) (fun q ↦ q.1) hpoint hσ₀ hpar
    (fun μ x ↦ by
      simp only [hU, Config.cast_apply_eq]
      exact han ((hArg.analytic y hy).1 μ _))
    hW h𝔄 hfirst
  obtain ⟨l₁, l₂, l₃⟩ := hval.maps.analyticAt_second hdom.enlargeSites_subset hτm hMς (z₀ := (σ₀, (y : ℂ) * Complex.I)) (B₀ := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩) (g := fun q ↦ (Λ D).g₂ q.2) (𝔄 := fun q ↦ (Λ D).𝔄 q.2) (A := fun q ↦ (v q.2).outerPieceArguments D q.1)
    (hpt.mono fun q hq ↦ ⟨hq.firstArgument, hq.secondArgument⟩) hW h𝔄 hfirst k₄ k₁ k₂
  -- the output of the second map at the points near `(σ₀, iy)`
  have hout := hpt.mono fun q hq ↦ (by
    obtain ⟨A', hA₁⟩ := hq.firstArgument
    exact (hval.maps.secondOutput τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) A' ((v q.2).outerPieceArguments D q.1) hA₁ hq.secondArgument hMς).secondConfig :
      S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1)
        ((Λ D).m.secondData D ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1))
        ((Λ D).m.y₂ ((Λ D).m.secondFlow ((Λ D).m.secondData D ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1)))) ((Λ D).secondGauge D q.2 ((v q.2).outerPieceArguments D q.1)))
  refine ⟨hout.mono fun q hq ↦ ⟨⟨_, _, _, hq⟩, fun μ x ↦ S.secondConfig_mem_complexified (S.isPieceGeometry hR) (hArg.stage D hD).1 (hArg.centre D hD) hMc hεr hArg.nonempty hq μ x, fun x hx ↦ (sup_le G.carrier_le_complexified le_rfl) (hq.gauge_mem x hx)⟩, fun b hb ↦ ?_, l₃⟩
  have hbX : b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X := bondsIn_mono (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y_subset_X hb
  have n₁ : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ NormedSpace.exp ((Complex.I * (C.spacing 0 : ℂ)) • (Λ D).m.y₂ ((Λ D).m.secondFlow ((Λ D).m.secondData D ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1))) b.1 b.2)) (σ₀, (y : ℂ) * Complex.I) :=
    AnalyticAt.comp_of_eq (g := (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)) (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ (Complex.I * (C.spacing 0 : ℂ)) • (Λ D).m.y₂ ((Λ D).m.secondFlow ((Λ D).m.secondData D ⟨(Λ D).W q.2, (Λ D).form q.2, (Λ D).g₀ q.2⟩ ((Λ D).g₂ q.2) ((Λ D).𝔄 q.2) ((v q.2).outerPieceArguments D q.1))) b.1 b.2)
      (x := (σ₀, (y : ℂ) * Complex.I)) (NormedSpace.exp_analytic (𝕂 := ℂ) _) ((l₂ b hbX).fun_const_smul (c := Complex.I * (C.spacing 0 : ℂ))) rfl
  refine (((l₃ b.2 (mem_bondsIn.1 hb).1).fun_mul (n₁.fun_mul (hW b.1 b.2))).fun_mul (l₃ (b.2 + unit _ b.1) (mem_bondsIn.1 hb).2).val_units_inv).congr ?_
  filter_upwards [hout] with q hq
  rw [hq.eq_gauge b hb]
  change _ = ((_ * (expU _ * _) * _ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
  rw [Units.val_mul, Units.val_mul, Units.val_mul, expU_val]
  rfl

end CoreLean.WilsonLoop

end
