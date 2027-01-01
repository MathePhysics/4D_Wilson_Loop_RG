module

public import CoreLean.WilsonLoop.Core.OperationFirstFieldHolomorphic
public import CoreLean.WilsonLoop.Core.OperationLinkPoint

/-!
# The first configuration and the second field of an operation along a family of pairs

Core, `prop:membership-operation`, with `prop:second-configuration`, its last sentence, and `prop:parameter-field`(iii), (iv): along a holomorphic family of pairs and of parameters of the pieces, the field `𝔶₃`, the transformation `k₃`, the configuration `c₃`, and the field `𝐇₂` of an operation are holomorphic.

* `forSmall_linkFamily`: **the first configuration and the second field**.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages SequenceIndex Blocks RetainedSmallField Metric

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The first configuration and the second field along a family** (Core, `prop:membership-operation`; `prop:second-configuration`, its last sentence; `prop:parameter-field`(iii), (iv)): for small couplings let the points of the chain near a point of a family have the properties `OperationSetting.IsLinkPoint` at all parameters of the pieces, with `ς` a multiple of `ρ_{0,n}`. Let the pairs, the configurations `W₀` of the bases, the forms `𝔄`, and the first field be holomorphic at the point, for parameters which are holomorphic there. Then so are `𝔶₃`, `k₃`, `c₃`, and the second field. -/
theorem forSmall_linkFamily [ConnectedSpace G.carrier] (B : OperationBase G) (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) :
    ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G), S.IsArgumentChain Cb 𝒟 Yp fc →
          ∀ D ∈ 𝒟, ∀ (b₀ t tΛ τ₀ : ℝ), 16 ≤ b₀ → 0 ≤ tΛ → 0 ≤ τ₀ → ∀ m : S.LinkMaps, S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t →
          ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {e₀ : 𝓔} (W : 𝓔 → Config N C.size) (form 𝔄 : 𝓔 → Form1 N C.size) (g₀ g₂ : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (u : 𝓔 → S.A.TermPiecePoint) (s : 𝓔 → Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ),
            (∀ᶠ e in 𝓝 e₀, ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), S.IsLinkPoint fc D (ν K.sizeFree) m b₀ (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W e, form e, g₀ e⟩ (g₂ e) (𝔄 e) (u e) s') →
            s e₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) → (∀ j i, AnalyticAt ℂ (fun e ↦ s e j i) e₀) →
            (∀ μ x, AnalyticAt ℂ (fun e ↦ ((u e).F.pairConfig μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) → (∀ μ x, AnalyticAt ℂ (fun e ↦ (W e μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) → (∀ μ x, AnalyticAt ℂ (fun e ↦ 𝔄 e μ x) e₀) →
            (∀ μ x, AnalyticAt ℂ (fun e ↦ ((u e).outerPieceArguments D (s e)).form₃ μ x) e₀) →
            (∀ b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X, AnalyticAt ℂ (fun e ↦ m.firstForm ⟨W e, form e, g₀ e⟩ (𝔄 e) ((u e).outerPieceArguments D (s e)).form₃ b.1 b.2) e₀) ∧
            (∀ x, AnalyticAt ℂ (fun e ↦ (m.firstGauge D ⟨W e, form e, g₀ e⟩ (𝔄 e) ((u e).outerPieceArguments D (s e)).form₃ x : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
            (∀ μ x, AnalyticAt ℂ (fun e ↦ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) ((u e).outerPieceArguments D (s e)) μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
            ∀ μ x, AnalyticAt ℂ (fun e ↦ ((u e).outerPieceArguments D (s e)).form₂ μ x) e₀ := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  obtain ⟨-, H₁⟩ := (Label.AreSmallOld.exists_analyticAt_secondFieldRows_of_isFirstOutput (G := G) B.hr B.hG B.L).choose_spec
  obtain ⟨e₁, B₀, hB₀, Hb⟩ := Label.AreSmallOld.exists_isBoxFrame_treatedBox_of_subset (N := N) B.hG (L := B.L) ((by norm_num : 5 ≤ 28).trans B.hL)
  choose! cΛ hcΛ Hb using Hb
  have HK (K : OperationConstants G B) := H₁ (K₁ := (ν K).K₁) (ν K).one_le.2.2.2
  choose c₁ hc₁ HC using HK
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = secondLinkRadius B.hr B.hG B.L := ⟨_, rfl⟩
  have hr₀' : 0 < r₀ := hr₀ ▸ secondLinkRadius_pos B.hr B.hG B.L
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂, e₁, r₀ / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)), by positivity, fun K hm hef hε Cb hCb T f c ϖ hf h₁ h₂ h₃ ↦ ?_⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := hM ▸ one_le_pow₀ (by exact_mod_cast hL₁.le)
  have hM₀ : 0 < M := one_pos.trans_le hM₁
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (c₁ K.sizeFree) (min (ν K.sizeFree).ϑ₁ (cΛ K.e)) := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ lt_min (hc₁ K.sizeFree) (lt_min (ν K.sizeFree).pos.1 (hcΛ K.e hef))
  have hd₁ : d ≤ c₁ K.sizeFree := hd ▸ min_le_left _ _
  have hd₂ : d ≤ (ν K.sizeFree).ϑ₁ := hd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ cΛ K.e := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = |Cs K.sourceFree Cb| := ⟨_, rfl⟩
  have hσ₀ : 0 ≤ σ := hσ ▸ abs_nonneg _
  have hb₀ := hB₀ (1 / 2)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M * σ + M * (B₀ (1 / 2) * M * Cb) + Cb + 1 := ⟨_, rfl⟩
  have hq₁ : 0 ≤ M * σ := mul_nonneg hM₀.le hσ₀
  have hq₂ : 0 ≤ M * (B₀ (1 / 2) * M * Cb) := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hCb]
  have hτ : 0 < d / Q := div_pos hd₀ hQ₀
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ (max 8 B.L)).mono fun a C hnum n S 𝒟 Yp fc hA D hD b₀ t tΛ τ₀ hb₁₆ htΛ hτ₀ m hlm hZ 𝓔 _ _ e₀ W form 𝔄 g₀ g₂ u s hpt hs hsa hUa hWa h𝔄a hH₃a ↦ ?_
  obtain ⟨hpos, hsm, -, -, hR⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ : S.Φ.ρ.ρ₀ n ≤ d / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ d / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρ₀' : 0 ≤ S.Φ.ρ.ρ₀ n := hv.ρ₀_nonneg n
  have hρ₁' : 0 ≤ S.Φ.ρ.ρ₁ n := hv.ρ₁_nonneg n
  have hα₀ : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb hρ₁'
  have hQd : Q * (d / Q) = d := mul_div_cancel₀ d hQ₀.ne'
  have hα : Cb * S.Φ.ρ.ρ₁ n ≤ d := by
    have e₂ := mul_le_mul_of_nonneg_left hρ₁ hCb
    have e₃ : Cb * (d / Q) ≤ Q * (d / Q) := mul_le_mul_of_nonneg_right (by linarith only [hQ, hq₁, hq₂]) hτ.le
    linarith only [e₂, e₃, hQd]
  obtain ⟨tb, htb⟩ : ∃ tb : ℝ, tb = B₀ (1 / 2) * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n) := ⟨_, rfl⟩
  have htb₀ : 0 ≤ tb := by rw [htb]; positivity
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  obtain ⟨ς', hς'⟩ : ∃ ς' : ℝ, ς' = σ * S.Φ.ρ.ρ₀ n + tb := ⟨_, rfl⟩
  have hςς : ς ≤ ς' := by
    have e₂ := mul_le_mul_of_nonneg_right (le_abs_self (Cs K.sourceFree Cb)) hρ₀'
    rw [← hσ] at e₂
    linarith only [e₂, hς, hς', htb₀]
  have hς₀' : 0 ≤ ς' := by rw [hς']; positivity
  have hMς : M * ς' ≤ d := by
    have e₂ := mul_le_mul_of_nonneg_left hρ₀ hq₁
    have e₃ := mul_le_mul_of_nonneg_left hρ₁ hq₂
    have e₄ : M * ς' = M * σ * S.Φ.ρ.ρ₀ n + M * (B₀ (1 / 2) * M * Cb) * S.Φ.ρ.ρ₁ n := by rw [hς', htb, hM]; ring
    have e₅ : (M * σ + M * (B₀ (1 / 2) * M * Cb)) * (d / Q) ≤ Q * (d / Q) := mul_le_mul_of_nonneg_right (by linarith only [hQ, hCb]) hτ.le
    linarith only [e₂, e₃, e₄, e₅, hQd]
  have hςd : ς' ≤ d := (le_mul_of_one_le_left hς₀' hM₁).trans hMς
  rw [← hς] at hpt
  -- the domains
  have hpst : S.A.IsPieceStage D := (hA.stage D hD).1
  have hDY : D.Y = Yp := (hA.stage D hD).2
  obtain ⟨-, -, hY₃, hY₄, -, hu₃, -⟩ := (S.isPieceGeometry ((le_max_left _ _).trans (hR n hn))).outerStageDomains (D := D) hpst
  subst hDY
  have hYY : D.Y₃ ⊆ D.Y := fun i hi ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre i ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' := CubeGrid.mem_unionSites.1 (hY₄ (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  -- the centre
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow hm
  have hmin := B.hKₘ.minimiserHyp_firstSetting huse hMc S.A.h𝒳 S.A.hL D.Y₃
  have hcen := (hA.centre D hD).centre₃
  have hZr : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := K.hKd ▸ hcen.radius_eq
  have hZb : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := K.hKd ▸ hcen.bound_eq
  have hZb₀ : 0 ≤ (S.A.centre.chainOf S.ξ.treated fc).bound := hZ.bound_eq ▸ K.hν.2.2.2.1
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hεr : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ r₀ := by
    have e₂ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hε e₂.le).trans (mul_div_cancel₀ r₀ e₂.ne').le
  have ha₀v : K.ν.a₀v ≤ r₀ := by rw [K.hν.1, hr₀]; exact B.ha₀''
  have hν₀ : 0 ≤ K.ν.a₀v := by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le
  have hpoly : (S.A.centre.chainOf S.ξ.treated fc).HasSmallPolydisc K.ν.a₀v r₀ := by
    have e₂ : B.Kd.Cd * K.nb.ε ≤ (|B.Kd.Cd| + 1) * K.nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε₀.le
    have e₃ : 0 ≤ (|B.Kd.Cd| + 1) * K.nb.ε := by positivity
    have e₄ : 0 ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := by positivity
    refine ⟨ha₀v, ?_, ?_⟩
    · rw [hZr]
      linarith only [e₂, e₃, e₄, hεr]
    · rw [hZr, hZb]
      have e₅ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) :=
        (mul_le_mul_of_nonneg_left e₂ (hZb ▸ hZb₀)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) e₃)
      linarith only [e₃, e₅, hεr]
  have hr₁ : r₀ ≤ (Label.AreSmallOld.exists_analyticAt_secondFieldRows_of_isFirstOutput (G := G) B.hr B.hG B.L).choose :=
    hr₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  -- the boxes
  have hfa : ∀ (r' : ℝ) (hr' : G.IsLogRadius r'), r' = B.r → fieldAverage C.toScales B.hr n hn (S.A.centre.chainOf S.ξ.treated fc).base = fieldAverage C.toScales hr' n hn (S.A.centre.chainOf S.ξ.treated fc).base := by
    rintro _ _ rfl; rfl
  have houter : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → (S.A.centre.box X).outer = fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base := fun X hX hXY ↦ by
    rw [hA.box X hX (hXY.trans hYY)]
    exact hfa _ _ hr𝔫
  have hframe : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → ∃ v A', IsBoxFrame C.toScales G n (1 / 2) tb (S.t.1.label.treatedBox (S.op n).toOperationParams X) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig v A' := fun X hX hXY ↦ by
    obtain ⟨v, A', h⟩ := Hb K.e hef (C := C) S.hCL S.hCe (n := n) (S.hCL.le.trans ((le_max_right _ _).trans (hR n hn))) (ℓ := S.t.1.label) (P := (S.op n).toOperationParams) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hd₃) hA.regular (X := X) hX
      (subset_inter (CubeGrid.unionSites_mono (hXY.trans hYY)) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩))
    exact ⟨v, A', htb ▸ h _ (by norm_num) (by norm_num)⟩
  -- the parameters near the point
  have hsc : ContinuousAt s e₀ := continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun i ↦ (hsa j i).continuousAt
  have hsb : ∀ᶠ e in 𝓝 e₀, s e ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := hsc.eventually (isOpen_ball.mem_nhds hs)
  obtain ⟨A, hAd⟩ : ∃ A : 𝓔 → S.t.1.label.ChainArguments N, A = fun e ↦ (u e).outerPieceArguments D (s e) := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : 𝓔 → FlowBase N C.toScales, Bf = fun e ↦ ⟨W e, form e, g₀ e⟩ := ⟨_, rfl⟩
  have hpts : ∀ᶠ e in 𝓝 e₀, S.IsLinkPoint fc D (ν K.sizeFree) m b₀ (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ ς (Bf e) (g₂ e) (𝔄 e) (u e) (s e) := by
    filter_upwards [hpt, hsb] with e he hse
    rw [hBf]
    exact he (s e) hse
  have hcut (e : 𝓔) : ∀ X ∈ S.ξ.treated, ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, (A e).cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (A e).config n) n b.1 b.2 := fun X hX b hb ↦ by
    rw [hAd]
    exact Label.AreSmallOld.cutReference_pairArguments hX hb
  -- the field `𝔶₃` and the transformation `k₃`
  have hadm : ∀ᶠ e in 𝓝 e₀, S.A.h𝒳.IsFirstAdmissible S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ (Bf e) (𝔄 e) (A e).form₃ := by
    filter_upwards [hpts] with e he
    obtain ⟨A', hA'⟩ := he.firstArgument
    rw [hAd]
    exact ⟨τ₀, A', _, rfl, hA'⟩
  obtain ⟨hya, hka⟩ := hlm.firstMap.holomorphic 𝓔 Bf 𝔄 (fun e ↦ (A e).form₃) e₀ hadm (fun b _ ↦ by rw [hBf]; exact hWa b.1 b.2) (fun b _ ↦ h𝔄a b.1 b.2) (fun b _ ↦ by rw [hAd]; exact hH₃a b.1 b.2)
  -- the conclusions of the first link
  have hout : ∀ᶠ e in 𝓝 e₀, S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (ν K.sizeFree).K₁ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) τ₀ ς'
      (Bf e) (𝔄 e) (A e) m.h₀ (m.firstForm (Bf e) (𝔄 e) (A e).form₃) (m.firstGauge D (Bf e) (𝔄 e) (A e).form₃) := by
    filter_upwards [hpts] with e he
    obtain ⟨A', hA'⟩ := he.firstArgument
    obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, -, hle⟩ := he.secondArgument.exists_le
    have e₂ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (zero_le_one.trans (ν K.sizeFree).one_le.2.1) (by positivity)) hα₀
    rw [hAd]
    exact hlm.firstOutput τ₀ ς' (Bf e) (𝔄 e) A' _ hA' (fun X hX _ b hb ↦ by have h := hcut e X hX b hb; rw [hAd] at h; exact h) m₃ hm₃₀ hm₃ (by linarith only [hle, hςς, hZ.nonneg, htΛ, hm₂₀, e₂]) (hςd.trans hd₂)
  have hsum : t ≤ ς' ∧ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ ς' ∧ τ₀ ≤ ς' := by
    obtain ⟨m₃, m₂, -, hm₃₀, hm₂₀, -, hle⟩ := hpts.self_of_nhds.secondArgument.exists_le
    have e₂ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (zero_le_one.trans (ν K.sizeFree).one_le.2.1) (by positivity)) hα₀
    have e₃ : 0 ≤ 32000 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans K.hfree.one_le)) (by positivity)) hα₀
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hle, hςς, hZ.nonneg, htΛ, hm₂₀, hm₃₀, e₂, e₃, hτ₀]
  have hϑ₀ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (zero_le_one.trans (ν K.sizeFree).one_le.2.1) (by positivity)) hα₀
  -- the configuration `c₃`
  have hca := Label.AreSmallOld.analyticAt_firstConfig (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (Y := D.Y₃) (Z := S.A.centre.chainOf S.ξ.treated fc) hmin.hasCollar (B := Bf) (𝔄 := 𝔄) (A := A) (hout.mono fun e he ↦ he.isFirstConfig) (fun b _ ↦ by rw [hBf]; exact hWa b.1 b.2) hya hka
  have hAUa (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ ((A e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    rw [hAd]
    exact hUa μ x
  have hrows := HC K.sizeFree (C := C) S.hCL hmT (ℓ := S.t.1.label) (P := S.op n) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (ν := K.ν) (Y := D.Y₃) (Y₂ := D.Y₂) hr𝔫 hu₃ hmin.hasCollar hν₀ hZb₀ (hpoly.mono hr₁) (B := Bf) (𝔄 := 𝔄) (A := A) hZ hout houter hframe (.of_forall fun e X hX _ b hb ↦ hcut e X hX b hb)
    hϑ₀ hτ₀ htb₀ hsum.1 hsum.2.1 hsum.2.2 (by rw [hς']; exact le_add_of_nonneg_left (by positivity)) (by rw [hCM]; exact hMς.trans hd₁) (fun b _ ↦ hAUa b.1 b.2) hca (eW := S.A.E.eW) (hw := S.A.E.eW_le)
  have hresult : ∀ μ x, AnalyticAt ℂ (fun e ↦ (A e).form₂ μ x) e₀ := by
    -- the frames of the first configuration
    obtain ⟨F, hF⟩ : ∃ F : 𝓔 → PairFrame N C.size, F = fun e ↦ ((u e).pieceFrames D (s e)).first := ⟨_, rfl⟩
    obtain ⟨c₃, hc₃⟩ : ∃ c₃ : 𝓔 → Config N C.size, c₃ = fun e ↦ S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (A e) := ⟨_, rfl⟩
    have hca' (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ (c₃ e μ x : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
      rw [hc₃]
      exact hca μ x
    have hFg : ∀ᶠ e in 𝓝 e₀, (F e).gauge = m.firstGauge D (Bf e) (𝔄 e) (A e).form₃ := by
      filter_upwards [hpts] with e he
      rw [hF, hAd]
      exact he.frame_gauge
    have hFc : ∀ᶠ e in 𝓝 e₀, (F e).pairConfig = c₃ e := by
      filter_upwards [hpts] with e he
      rw [hF, hc₃, hAd]
      exact he.frame_config
    have hFk (x : Site C.size) : AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀ := (hka x).congr (hFg.mono fun e he ↦ by beta_reduce; rw [he])
    have hFa (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
      refine (((RelativeAverage.inv_analyticAt (hFk x)).fun_mul (hca' μ x)).fun_mul (hFk (x + unit _ μ))).congr ?_
      filter_upwards [hFc] with e he
      rw [← he, ← Units.val_mul, ← Units.val_mul]
      refine congrArg Units.val ?_
      change ((F e).gauge x)⁻¹ * ((F e).gauge x * (F e).config μ x * ((F e).gauge (x + unit _ μ))⁻¹) * (F e).gauge (x + unit _ μ) = (F e).config μ x
      group
    obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (C.pi n S.t.1.label.ord_le).Idx, A₀ = S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃ := ⟨_, rfl⟩
    have hcentre : A₀ ⊆ shrink 1 D.Y₃ := hA₀ ▸ S.A.h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hu₃)
    obtain ⟨Mt, hMt⟩ : ∃ Mt : Finset (C.pi n S.t.1.label.ord_le).Idx, A₀ = D.Y₃ ∩ Mt := ⟨_, hA₀⟩
    obtain ⟨𝔟, h𝔟⟩ : ∃ 𝔟 : 𝓔 → LBond outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].toSeqDom → Matrix (Fin N) (Fin N) ℂ, 𝔟 = fun e ↦ S.A.h𝒳.secondFieldRows S.A.hL S.A.𝔫.toBoundaryParams S.A.E.eW_le (A e).cutReference (A e).config (c₃ e) := ⟨_, rfl⟩
    have hpar : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters S.A.κ A₀ (shrink 1 D.Y₃) (pieceParameters D (s e)).s₂ := by
      filter_upwards [hsb] with e he
      refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
      rw [S.hκ]
      by_cases hi : i ∈ shrink 1 D.Y₃
      · rw [show (pieceParameters D (s e)).s₂ i = s e 1 i from Finset.piecewise_eq_of_mem _ _ _ hi]
        exact ((norm_le_pi_norm (s e 1) i).trans (norm_le_pi_norm (s e) 1)).trans_lt (mem_ball_zero_iff.1 he)
      · rw [show (pieceParameters D (s e)).s₂ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
        exact Real.exp_pos _
    have hpara : ∀ i ∈ shrink 1 D.Y₃, AnalyticAt ℂ (fun e ↦ (pieceParameters D (s e)).s₂ i) e₀ := fun i hi ↦ (hsa 1 i).congr (.of_forall fun e ↦ (Finset.piecewise_eq_of_mem _ _ _ hi).symm)
    -- the field at all parameters on the cubes, in the frame at `s e`
    have hall : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n S.t.1.label.ord_le).Idx → ℂ, CubeSystem.IsCubeParameters S.A.κ A₀ (shrink 1 D.Y₃) s' →
        outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsCubeFieldDefined S.A.E.outer.shrink A₀ s' (F e) (shrink 1 D.Y₃) ∧
        ∀ b : ℝ, 1 ≤ b → b ≤ b₀ → outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsSmallCubeData S.A.E.outer A₀ s' (F e) b (𝔟 e) := by
      filter_upwards [hpt, hsb, hFc] with e he hse hce s' hs'
      obtain ⟨s₁, hs₁, hs₂⟩ := hs'.exists_mem_ball
      rw [S.hκ] at hs₁
      obtain ⟨s₃, hs₃⟩ : ∃ s₃ : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ, s₃ = ![0, s₁, s e 2] := ⟨_, rfl⟩
      have hs₃' : s₃ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := by
        rw [mem_ball_zero_iff] at hs₁ hse ⊢
        rw [pi_norm_lt_iff (Real.exp_pos _), hs₃]
        intro j
        fin_cases j
        · change ‖(0 : (C.pi n S.t.1.label.ord_le).Idx → ℂ)‖ < _
          rw [norm_zero]
          exact Real.exp_pos _
        · exact hs₁
        · exact (norm_le_pi_norm (s e) 2).trans_lt hse
      have hp := he s₃ hs₃'
      have h₁ : ((u e).pieceFrames D s₃).first = F e := by
        have h₀ : (pieceParameters D s₃).s₃ = (pieceParameters D (s e)).s₃ := by rw [hs₃]; rfl
        rw [hF]
        exact congrArg ((u e).frame₃ D) h₀
      have h₂ : CubeSystem.parameterCubes A₀ (pieceParameters D s₃).s₂ = CubeSystem.parameterCubes A₀ s' := by rw [hs₃]; exact hs₂
      have h₃ : ((u e).outerPieceArguments D s₃).cutReference = (A e).cutReference := by
        rw [hAd]
        exact (Label.AreSmallOld.pairArguments_eq_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.1
      have h₄ : (u e).F.pairConfig = (A e).config := by rw [hAd]; rfl
      have hsec := hp.second
      rw [h₁, h₃, h₄, hce, ← hA₀] at hsec
      refine ⟨(hsec 1 le_rfl (by linarith only [hb₁₆])).1.of_fieldCubes hs' ?_, fun b hb hb' ↦ ?_⟩
      · rw [CubeSystem.fieldCubes, CubeSystem.fieldCubes, h₂]
      · have h := (hsec b hb hb').2
        rw [DomainSeq.IsSmallCubeData, h₂] at h
        rw [h𝔟]
        exact h
    have hent : ∀ b ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃), AnalyticAt ℂ (fun e ↦ (F e).pairEntry (C.spacing 0 : ℂ) b.1 b.2) e₀ := fun b _ ↦ by
      refine (current_family_analyticAt (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₃ hca' b.1 b.2).congr ?_
      filter_upwards [hpts] with e he
      rw [hF, hc₃, hAd]
      exact (he.frame_entry b.1 b.2).symm
    intro μ x
    have hκ₀ : 0 < S.A.κ := by rw [S.hκ]; exact one_pos.trans_le K.hκ₁
    have H := DomainSeq.analyticAt_paramCubeField_of_pair (D := outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le]) (E := S.A.E.outer) (Y := D.Y₃) (M := Mt) (s := fun e ↦ (pieceParameters D (s e)).s₂) (F := F) (𝔟 := 𝔟) (e₀ := e₀) hκ₀ hA.pairFunction.outer (hMt ▸ hcentre) (hMt ▸ hpar) hpara
      (hMt ▸ hall.mono fun e he s' hs' ↦ (he s' hs').1) (hMt ▸ hall.mono fun e he s' hs' ↦ ⟨(he s' hs').2 1 le_rfl (by linarith only [hb₁₆]), (he s' hs').2 16 (by norm_num) hb₁₆⟩)
      (hpts.mono fun e he μ x ↦ by rw [hF]; exact he.frame_mem μ x) (fun b _ ↦ hFa b.1 b.2) (fun x _ ↦ hFk x) hent (fun c' hc' ↦ by rw [h𝔟, hc₃]; exact hrows c' hc') μ x
    refine H.congr ?_
    filter_upwards [hFc] with e he
    rw [← hMt, hA₀, h𝔟]
    beta_reduce
    rw [← he, hAd, hF]
    rfl
  rw [hBf, hAd] at hya hka
  rw [hAd] at hca hresult
  exact ⟨hya, hka, hca, hresult⟩

end CoreLean.WilsonLoop

end
