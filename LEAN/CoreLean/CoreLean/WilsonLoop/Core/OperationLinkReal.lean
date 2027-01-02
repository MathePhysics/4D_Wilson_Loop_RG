module

public import CoreLean.WilsonLoop.Core.ChainRowsReal
public import CoreLean.WilsonLoop.Core.OperationLinkPoint
public import CoreLean.WilsonLoop.Core.ParameterFieldReal

/-!
# The first configuration and the second field are real at a real pair

Core, `prop:membership-operation`, `prop:chain-real`: at a point of the chain of an operation with a real pair, a real base, a real first field, and real parameters, the field and the transformation of the first link, the first configuration, and the second field are real.

* `forSmall_linkReal`: **this holds for small couplings**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages SequenceIndex Blocks RetainedSmallField Metric

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The first configuration and the second field at a real pair** (Core, `prop:membership-operation`; `prop:second-configuration`, its last sentence; `prop:parameter-field`(i); `prop:chain-real`): for small couplings let a point of the chain have the properties `OperationSetting.IsLinkPoint` at real parameters of the pieces, with `ς` a multiple of `ρ_{0,n}`. If the configurations of the pair and of the base and the transformation of the base have values in `G`, and the move of the pair and the first field values in `𝔤`, then `𝔶₃` and the second field have values in `𝔤`, and `k₃` and `c₃` values in `G`. -/
theorem forSmall_linkReal [ConnectedSpace G.carrier] (B : OperationBase G) (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) :
    ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G), S.IsArgumentChain Cb 𝒟 Yp fc →
          ∀ D ∈ 𝒟, ∀ (b₀ t tΛ τ₀ : ℝ), 1 ≤ b₀ → 0 ≤ tΛ → 0 ≤ τ₀ → ∀ m : S.LinkMaps, S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t →
          ∀ (W : Config N C.size) (form 𝔄 : Form1 N C.size) (g₀ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (u : S.A.TermPiecePoint) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ),
            S.IsLinkPoint fc D (ν K.sizeFree) m b₀ (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W, form, g₀⟩ g₂ 𝔄 u s → (∀ j i, (s j i).im = 0) →
            (∀ μ x, u.F.pairConfig μ x ∈ G.carrier) → (∀ μ x, W μ x ∈ G.carrier) → (∀ x, g₀ x ∈ G.carrier) → (∀ μ x, 𝔄 μ x ∈ G.lie) → (∀ μ x, (u.outerPieceArguments D s).form₃ μ x ∈ G.lie) →
            (∀ b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X, m.firstForm ⟨W, form, g₀⟩ 𝔄 (u.outerPieceArguments D s).form₃ b.1 b.2 ∈ G.lie) ∧
            (∀ x, m.firstGauge D ⟨W, form, g₀⟩ 𝔄 (u.outerPieceArguments D s).form₃ x ∈ G.carrier) ∧
            (∀ μ x, S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (u.outerPieceArguments D s) μ x ∈ G.carrier) ∧
            ∀ μ x, (u.outerPieceArguments D s).form₂ μ x ∈ G.lie := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  obtain ⟨-, H₁⟩ := (Label.AreSmallOld.exists_secondFieldRows_mem_lie_of_isFirstOutput (G := G) B.hr B.hG B.L).choose_spec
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
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ (max 8 B.L)).mono fun a C hnum n S 𝒟 Yp fc hA D hD b₀ t tΛ τ₀ hb₁ htΛ hτ₀ m hlm hZ W form 𝔄 g₀ g₂ u s hpt hs hU hW h𝔤 h𝔄 hH₃ ↦ ?_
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
  have hr₁ : r₀ ≤ (Label.AreSmallOld.exists_secondFieldRows_mem_lie_of_isFirstOutput (G := G) B.hr B.hG B.L).choose :=
    hr₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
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
  obtain ⟨A, hAd⟩ : ∃ A : S.t.1.label.ChainArguments N, A = u.outerPieceArguments D s := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : FlowBase N C.toScales, Bf = ⟨W, form, g₀⟩ := ⟨_, rfl⟩
  have hp : S.IsLinkPoint fc D (ν K.sizeFree) m b₀ (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ ς Bf g₂ 𝔄 u s := by
    rw [hBf]
    exact hpt
  have hcut : ∀ X ∈ S.ξ.treated, ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) n b.1 b.2 := fun X hX b hb ↦ by
    rw [hAd]
    exact Label.AreSmallOld.cutReference_pairArguments hX hb
  have hϑ₀ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (zero_le_one.trans (ν K.sizeFree).one_le.2.1) (by positivity)) hα₀
  -- the field `𝔶₃` and the transformation `k₃`
  obtain ⟨A', hA'⟩ := hp.firstArgument
  rw [← hAd] at hA'
  have hadm : S.A.h𝒳.IsFirstAdmissible S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t (Cb * S.Φ.ρ.ρ₁ n) (ν K.sizeFree).ϑ₁ Bf 𝔄 A.form₃ :=
    ⟨τ₀, A', A, rfl, hA'⟩
  obtain ⟨hy, hk⟩ := hlm.firstMap.real Bf 𝔄 A.form₃ hadm (fun b _ ↦ by rw [hBf]; exact hW b.1 b.2) (fun x _ ↦ by rw [hBf]; exact h𝔤 x) (fun b _ ↦ ⟨h𝔄 b.1 b.2, by rw [hAd]; exact hH₃ b.1 b.2⟩)
  -- the conclusions of the first link
  have hout : S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) (ν K.sizeFree).K₁ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) τ₀ ς'
      Bf 𝔄 A m.h₀ (m.firstForm Bf 𝔄 A.form₃) (m.firstGauge D Bf 𝔄 A.form₃) := by
    obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, -, hle⟩ := hp.secondArgument.exists_le
    rw [← hAd] at hm₃
    exact hlm.firstOutput τ₀ ς' Bf 𝔄 A' A hA' (fun X hX _ b hb ↦ hcut X hX b hb) m₃ hm₃₀ hm₃ (by linarith only [hle, hςς, hZ.nonneg, htΛ, hm₂₀, hϑ₀]) (hςd.trans hd₂)
  have hsum : t ≤ ς' ∧ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ ς' ∧ τ₀ ≤ ς' := by
    obtain ⟨m₃, m₂, -, hm₃₀, hm₂₀, -, hle⟩ := hp.secondArgument.exists_le
    have e₃ : 0 ≤ 32000 * K.B₈ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans K.hfree.one_le)) (by positivity)) hα₀
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hle, hςς, hZ.nonneg, htΛ, hm₂₀, hm₃₀, hϑ₀, e₃, hτ₀]
  -- the configuration `c₃`
  have hc := Label.AreSmallOld.firstConfig_mem_carrier (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (Y := D.Y₃) (Z := S.A.centre.chainOf S.ξ.treated fc) hmin.hasCollar hout.isFirstConfig (fun b _ ↦ by rw [hBf]; exact hW b.1 b.2) hy hk
  have hAU (μ : Fin 4) (x : Site C.size) : A.config μ x ∈ G.carrier := by
    rw [hAd]
    exact hU μ x
  have hrows := HC K.sizeFree (C := C) S.hCL hmT (ℓ := S.t.1.label) (P := S.op n) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (ν := K.ν) (Y := D.Y₃) (Y₂ := D.Y₂) hr𝔫 hu₃ hmin.hasCollar hν₀ hZb₀ (hpoly.mono hr₁) (B := Bf) (𝔄 := 𝔄) (A := A) hZ hout houter hframe (fun X hX _ b hb ↦ hcut X hX b hb)
    hϑ₀ hτ₀ htb₀ hsum.1 hsum.2.1 hsum.2.2 (by rw [hς']; exact le_add_of_nonneg_left (by positivity)) (by rw [hCM]; exact hMς.trans hd₁) (fun b _ ↦ hAU b.1 b.2) hc (eW := S.A.E.eW) (hw := S.A.E.eW_le)
  have hresult (μ : Fin 4) (x : Site C.size) : A.form₂ μ x ∈ G.lie := by
    -- the frame of the first configuration
    obtain ⟨F, hF⟩ : ∃ F : PairFrame N C.size, F = (u.pieceFrames D s).first := ⟨_, rfl⟩
    obtain ⟨c₃, hc₃⟩ : ∃ c₃ : Config N C.size, c₃ = S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A := ⟨_, rfl⟩
    have hc' : LatticeKappa.IsGField G c₃ := by rw [hc₃]; exact hc
    have hFg : ∀ x, F.gauge x ∈ G.carrier := by rw [hF, hp.frame_gauge, ← hAd]; exact hk
    have hFc : F.pairConfig = c₃ := by rw [hF, hc₃, hAd]; exact hp.frame_config
    have hreal (X : Finset (Site C.size)) : F.IsRealPairOn G (C.spacing 0 : ℂ) X := by
      refine ⟨fun μ x _ _ ↦ ?_, fun b _ ↦ ?_, fun x _ ↦ hFg x⟩
      · have h₁ : F.config μ x = (F.gauge x)⁻¹ * F.pairConfig μ x * F.gauge (x + unit _ μ) := by
          change F.config μ x = (F.gauge x)⁻¹ * (F.gauge x * F.config μ x * (F.gauge (x + unit _ μ))⁻¹) * F.gauge (x + unit _ μ)
          group
        rw [h₁, hFc]
        exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hFg x)) (hc' μ x)) (hFg _)
      · have h₁ : F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₃ b.1 b.2 := by rw [hF, hc₃, hAd]; exact hp.frame_entry b.1 b.2
        rw [h₁]
        exact (CoreLean.current_mem_lie S.A.𝔫.cubeTest.hG (C.spacing 0) hc' b.1 b.2).1
    have h₄ : u.F.pairConfig = A.config := by rw [hAd]; rfl
    obtain ⟨hdef, hsm⟩ := hp.second 1 le_rfl hb₁
    rw [← hF, ← hAd, h₄, hFc] at hsm
    rw [← hF] at hdef
    have hcentre : S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃ ⊆ shrink 1 D.Y₃ := S.A.h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hu₃)
    have hAB : (C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ :=
      CubeGrid.unionSites_mono (hdef.parameters.fieldCubes_subset.trans (union_subset (hcentre.trans (Cubes.shrink_subset 1 D.Y₃)) (Cubes.shrink_subset 1 D.Y₃)))
    have H := DomainSeq.paramCubeField_mem_lie (D := outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le]) (E := S.A.E.outer) S.hE.outer.isReal hA.pairFunction.outer hdef.of_shrink (hreal _) (fun i _ ↦ by
      by_cases hi : i ∈ shrink 1 D.Y₃
      · rw [show (pieceParameters D s).s₂ i = s 1 i from Finset.piecewise_eq_of_mem _ _ _ hi]
        exact hs 1 i
      · rw [show (pieceParameters D s).s₂ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi]
        exact Complex.zero_im) hsm (fun c' hc' ↦ by rw [hc₃]; exact (hrows c' (hAB hc')).1) μ x
    rw [← hFc, hAd, hF] at H
    rw [hAd]
    exact H
  rw [hBf, hAd] at hy hk
  rw [hAd] at hc hresult
  exact ⟨hy, hk, hc, hresult⟩

end CoreLean.WilsonLoop

end

end
