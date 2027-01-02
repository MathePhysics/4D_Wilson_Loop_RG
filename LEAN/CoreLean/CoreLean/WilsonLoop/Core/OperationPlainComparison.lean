module

public import CoreLean.WilsonLoop.Core.OperationPlainInputs
public import CoreLean.WilsonLoop.Core.PlainChainComparisonInputs

@[expose] public section

/-!
# The third configuration of an operation against that of its plain chain

Core, `lem:chain-far`, `lem:chain-boundary-fields`(iii): outside of the treated components the averages of the third configuration differ from those of the plain chain by a factor which decays in the distance from the components.

* `forSmall_plainComparison`: the chain against its plain chain.
* `forSmall_plainAverages`: **the quotient of the averages**, with the holomorphy and the reality of those of the plain chain.
-/

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A member of a family as a move in the units of the layers** (Core, `def:chain-pair`(iii), `lem:chain-far`): if on each domain of the sequence a configuration is a move of a gauge field `U₀` in the unit of this domain with the constant `ρ`, then it is a move of `U₀` in the units of the layers with the constant `Lρ`, since a neighbour of a site of a layer lies in the layer or in the one before. -/
theorem DomainSeq.exists_isLayerMove_of_isComplexMoveOn (hG : G.LieInput) {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {ρ : ℝ} (hρ : 0 ≤ ρ) {U₀ : GField G S.size} {A : Form1 N S.size} {U : Config N S.size}
    (h : ∀ i ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing i) (W ∩ D.Ω i) U₀ A 0 (fun _ ↦ 1) U) :
    ∃ B : Form1 N S.size, D.IsLayerMove G W U₀.toConfig (fun _ ↦ S.L * ρ) B (fun _ ↦ 1) U ∧ D.PlaqDevLE W (S.L * ρ) U₀ := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hLρ : ρ ≤ S.L * ρ := le_mul_of_one_le_left hρ hL₁
  obtain ⟨B, hB⟩ : ∃ B : Form1 N S.size, ∀ μ x, B μ x = if (μ, x) ∈ bondsIn W then A μ x else 0 := ⟨fun μ x ↦ if (μ, x) ∈ bondsIn W then A μ x else 0, fun _ _ ↦ rfl⟩
  have hW₀ : W ∩ D.Ω 0 = W := by rw [D.Ω_zero, Finset.inter_univ]
  have h₀ := h 0 (Nat.zero_le _)
  rw [hW₀] at h₀
  have hone : ∀ x : Site S.size, (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ G.complexified := fun _ ↦ one_mem _
  refine ⟨B, ⟨⟨fun c hc ↦ ?_, fun μ x ↦ ?_, hone⟩, fun x hx ↦ ?_⟩, fun j hj p hp ↦ ((h j hj).plaq_le p hp).trans (mul_le_mul_of_nonneg_right hLρ (sq_nonneg _))⟩
  · refine (h₀.eqOn c hc).trans ?_
    have hBc : B c.1 c.2 = A c.1 c.2 := (hB c.1 c.2).trans (ite_eq_left hc)
    change 1 * (expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • A c.1 c.2)) * U₀.toConfig c.1 c.2) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = 1 * (expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • B c.1 c.2)) * U₀.toConfig c.1 c.2) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹
    rw [hBc]
  · rw [hB]
    split_ifs with hb
    · exact (h₀.base_le (μ, x) hb).1
    · exact (G.lieCSubmodule hG).zero_mem
  · have hxΩ : x ∈ D.Ω (D.toDomSeq.sc x) := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl)
    have hk : D.toDomSeq.sc x ≤ S.k := by
      by_contra hlt
      rw [D.Ω_eq_empty _ (not_le.1 hlt)] at hxΩ
      exact Finset.notMem_empty x hxΩ
    have hbd (μ : Fin 4) : S.spacing (D.toDomSeq.sc x) * ‖B μ x‖ ≤ S.L * ρ := by
      rw [hB]
      split_ifs with hb
      · obtain ⟨hx₁, hx₂⟩ := mem_bondsIn.1 hb
        rcases hi : D.toDomSeq.sc x with _ | j
        · exact (h₀.base_le (μ, x) hb).2.trans hLρ
        · rw [hi] at hxΩ hk
          have hy : x + unit S.size μ ∈ D.Ω j := by
            rcases j.eq_zero_or_pos with rfl | hj
            · rw [D.Ω_zero]
              exact Finset.mem_univ _
            · by_contra hy
              have h₁ := D.sep j hj hk (x + unit S.size μ) (Finset.mem_compl.2 hy) x hxΩ
              have h₂ : Blocks.dinf (x + unit S.size μ) x ≤ 1 := by
                rw [Blocks.dinf_comm (x + unit S.size μ) x]
                exact dinf_self_add_unit x μ
              omega
          have h₁ := ((h j ((Nat.le_succ j).trans hk)).base_le (μ, x) (mem_bondsIn.2 ⟨Finset.mem_inter.2 ⟨hx₁, D.Ω_succ_subset j hxΩ⟩, Finset.mem_inter.2 ⟨hx₂, hy⟩⟩)).2
          rw [S.spacing_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hL₁)
      · rw [norm_zero, mul_zero]
        exact hρ.trans hLρ
    have hs : 0 < S.spacing (D.toDomSeq.sc x) := S.spacing_pos _
    have hpi : ‖fun μ ↦ B μ x‖ ≤ S.L * ρ / S.spacing (D.toDomSeq.sc x) := (pi_norm_le_iff_of_nonneg (div_nonneg (hρ.trans hLρ) hs.le)).2 fun μ ↦ (le_div_iff₀' hs).2 (hbd μ)
    rw [Units.val_one, sub_self, norm_zero, add_zero]
    exact (le_div_iff₀' hs).1 hpi

/-- **The chain against its plain chain** (Core, `lem:chain-far`, `eq:chain-far-configuration`, `eq:chain-far-configuration-bound`): on the domain without the interiors of the components the third configuration is a move of that of the plain chain, by a form and a transformation which decay in the weighted distance from the components. The form is measured in the units of the sequence localised to `Y₁`. -/
theorem forSmall_plainComparison [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ (q : ℝ) (Kc : OperationConstants G B → ℝ), 0 < q ∧ (∀ K, 0 ≤ Kc K) ∧ ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ (H : Form1 N C.size) (ω : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      EqOnBondsIn (S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport) (S.config (y * Complex.I)) ((moveC (S.plainConfig (y * Complex.I)) ((C.spacing 0 : ℂ) • H)).gauge ω) ∧
      (∀ b ∈ bondsIn (S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport), H b.1 b.2 ∈ G.lieC) ∧
      ∀ x ∈ S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport, x ∉ S.ξ.region → ∀ d : ℝ, (∀ v ∈ S.ξ.region, d ≤ (S.A.h𝒳.chainNewSeq S.A.hL).siteDist x v) →
        ∀ μ, S.seq.spacingAt x * ‖H μ x‖ + ‖(ω x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Kc K * Real.exp (-(q * min 1 K.Wc.δ * d)) := by
  obtain ⟨Aa, hAa, ϑa, hϑa, hchain⟩ := forSmall_chainInputs B (η := fun K ↦ K.nb.ε) fun K ↦ ⟨K.hε.1, le_rfl⟩
  obtain ⟨Ap, hAp, ϑp, hϑp, hplain⟩ := forSmall_plainInputs B
  obtain ⟨q₀, c₀, ϱ, Kc, hq₀, hc₀, hKc, H⟩ := B.hKₘ.exists_plainChain_comparison_of_inputs B.moved B.ha₀' (A₀ := max Aa Ap) (le_max_of_le_left hAa)
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by have := B.hL; omega : 0 < B.L)
  have hρ₀ : 0 < c₀ / B.L := div_pos hc₀ hL₀
  obtain ⟨ϑf, hϑf, hfamF⟩ := forSmall_firstFamily B (ρ := fun _ ↦ c₀ / B.L) fun _ ↦ hρ₀
  obtain ⟨σ, hσe⟩ : ∃ σ : OperationConstants G B → ℝ, ∀ K, σ K = K.nb.ε / (2 * (B.L : ℝ) ^ 2) := ⟨_, fun _ ↦ rfl⟩
  have hσ (K : OperationConstants G B) : 0 < σ K := by
    rw [hσe]
    exact div_pos K.hε.1 (by positivity)
  have hδ (K : OperationConstants G B) : 0 < σ K / (K.Cς + 1) := div_pos (hσ K) (by linarith only [K.hCς])
  refine ⟨min q₀ (1 / 16) / 8, fun _ ↦ Kc, by positivity, fun _ ↦ hKc, fun K ↦ min (min (ϑa K) (ϑp K)) (min (ϑf K) (σ K)), fun K ↦ lt_min (lt_min (hϑa K) (hϑp K)) (lt_min (hϑf K) (hσ K)),
    ((((((OperationFamily.forSmall_constants B ϱ hc₀).and hchain).and hplain).and hfamF).and (forSmall_thirdNumber B fun _ ↦ hc₀)).and (forSmall_sizes B hδ)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨⟨⟨hMc, hϱ, hε⟩, hch⟩, hpl⟩, hfm⟩, ht₁⟩, ⟨_, _, hρn⟩⟩ hfc hthird y hy
  have h𝔫 := S.minimiserSetting hMc
  have hε₀ : 0 < K.nb.ε := K.hε.1
  obtain ⟨h₃, h₂, a₃, a₂, a₁, hh₃, hh₂⟩ := hch (hfc.mono ((min_le_left _ _).trans (min_le_left _ _))) hthird y hy
  obtain ⟨p₃, p₂, p₁⟩ := hpl (hfc.mono ((min_le_left _ _).trans (min_le_right _ _))) y hy
  obtain ⟨U₀, A₀, hU₀, hmv⟩ := hfm (hfc.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Zr, t', ht', hZr, -⟩ := hfc.mono ((min_le_right (min (ϑa K) (ϑp K)) (min (ϑf K) (σ K))).trans (min_le_right _ _))
  have hAaε : Aa * K.nb.ε ≤ max Aa Ap * K.nb.ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀.le
  have hApε : Ap * K.nb.ε ≤ max Aa Ap * K.nb.ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀.le
  -- the domains
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  rw [← hD₁] at hdom hgr
  -- the base is a reference field of the first two links
  have hS₀ : 0 ≤ S.t₀ := S.ht₀
  have hςσ : S.ς ≤ σ K := by
    have h₁ : K.Cς + 1 ≠ 0 := by linarith only [K.hCς]
    calc S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
      _ ≤ K.Cς * (σ K / (K.Cς + 1)) := mul_le_mul_of_nonneg_left (hρn n le_rfl).1.2 K.hCς
      _ ≤ (K.Cς + 1) * (σ K / (K.Cς + 1)) := mul_le_mul_of_nonneg_right (by linarith only []) (hδ K).le
      _ = σ K := mul_div_cancel₀ (σ K) h₁
  obtain ⟨L⟩ := S.nonempty_secondLink
  have hτ₀ : 0 ≤ S.τ₀ := L.input_centre.base_nonneg
  have hS₁ : S.t₀ ≤ σ K := by
    obtain ⟨m₃, m₂, -, k₃, k₂, -, k⟩ := L.input_centre.exists_le
    linarith only [k₃, k₂, k, hS₀, hτ₀, hςσ]
  obtain ⟨t, hte⟩ : ∃ t : ℝ, t = max t' S.t₀ := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by rw [hte]; exact le_max_of_le_right hS₀
  have htσ : t ≤ σ K := by rw [hte]; exact max_le ht' hS₁
  have htε : 2 * ((C.L : ℝ) ^ 2 * t) ≤ K.nb.ε := by
    rw [S.hCL]
    have h : 2 * (B.L : ℝ) ^ 2 * t ≤ K.nb.ε := (le_div_iff₀' (by positivity)).1 (htσ.trans_eq (hσe K))
    linarith only [h]
  have href₃ : IsReferenceField (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃) S.A.𝔫.cubeTest.hG t (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base) := hZr.isReferenceField.mono (by rw [hte]; exact le_max_left _ _)
  have href₂ : IsReferenceField (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₂) S.A.𝔫.cubeTest.hG t (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).X S.centre.base) := L.input_centre.isReferenceField.mono (by rw [hte]; exact le_max_right _ _)
  have hX₃ : S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X :=
    Finset.inter_subset_inter ((Finset.sdiff_subset.trans (hdom.subset₁₂.trans ((CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second))).trans (CubeGrid.subset_enlargeSites _ 1 _)) (S.ℓ.linkSupport_subset_supportPlus.trans Finset.subset_union_left)
  have hΩ (j : ℕ) : S.ℓ.toDomainSeq.Ω j ⊆ (S.A.h𝒳.chainNewSeq S.A.hL).Ω j := fun x hx ↦ by
    rw [AreSmallOld.chainNewSeq_Ω]
    exact chainOldΩ_subset_chainNewΩ j (S.A.h𝒳.Ω_subset_chainOldΩ j hx)
  have href₁ : SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base ∈ regularFields S.ℓ.toDomainSeq (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.A.𝔫.cubeTest.hG t := by
    obtain ⟨k₁, k₂⟩ := (restrict_mem_regularFields_iff (D := S.A.h𝒳.chainNewSeq S.A.hL) S.centre.base).1 href₃.mem_regularFields
    exact (restrict_mem_regularFields_iff (D := S.ℓ.toDomainSeq) S.centre.base).2 ⟨k₁.mono hΩ Finset.Subset.rfl le_rfl, fun j hj b hb hbΩ ↦ k₂ j hj b hb (bondsIn_mono (hΩ j) hbΩ)⟩
  -- the configuration of the pair
  have hpair : ∃ (V₀ : GField G C.size) (B₀ : Form1 N C.size) (k₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (S.A.h𝒳.chainNewSeq S.A.hL).IsLayerMove G (S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)) V₀.toConfig (fun _ ↦ c₀) B₀ k₀ (S.args (y * Complex.I)).config ∧
      (S.A.h𝒳.chainNewSeq S.A.hL).PlaqDevLE (S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)) c₀ V₀ := by
    obtain ⟨B₀, k₁, k₂⟩ := DomainSeq.exists_isLayerMove_of_isComplexMoveOn B.hG (D := S.A.h𝒳.chainNewSeq S.A.hL) hρ₀.le (hmv.isComplexMoveOn y hy).self_of_nhds
    have e : (C.toScales.L : ℝ) * (c₀ / B.L) = c₀ := by
      rw [S.hCL]
      exact mul_div_cancel₀ c₀ hL₀.ne'
    rw [e] at k₁ k₂
    exact ⟨U₀, B₀, fun _ ↦ 1, k₁, k₂⟩
  -- the fields of the chain
  have hδ₀ : 0 < K.Wc.δ := K.Wc.δ_pos
  obtain ⟨γ, hγe⟩ : ∃ γ : ℝ, γ = min q₀ (1 / 16) * min 1 K.Wc.δ := ⟨_, rfl⟩
  have hm₀ : 0 < min q₀ (1 / 16) := by positivity
  have hm₁ : 0 < min 1 K.Wc.δ := by positivity
  have hγ₀ : 0 ≤ γ := by rw [hγe]; positivity
  have hγq : γ ≤ q₀ := by
    rw [hγe]
    exact (mul_le_of_le_one_right hm₀.le (min_le_left _ _)).trans (min_le_left _ _)
  have hγθ : γ ≤ S.A.E.label.θ / 4 := by
    rw [hγe, S.hE.label.θ_eq]
    have h : min q₀ (1 / 16) * min 1 K.Wc.δ ≤ 1 / 16 * K.Wc.δ := mul_le_mul (min_le_right _ _) (min_le_right _ _) hm₁.le (by norm_num)
    linarith only [h]
  obtain ⟨f₃, f₂⟩ := S.hv.form_decay S.D S.hD S.s S.hs_mem y hy
  have f₁ := hthird.form_decay S.D S.hD S.s S.hs_mem y hy
  have ht₁₀ : 0 ≤ S.t₁ := hS₀.trans S.ht₁
  rw [← K.hKd] at H
  obtain ⟨F, ω, p, hF, hp⟩ := H hMc hϱ h𝔫 S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ S.centre.base S.plainCentre S.centre (S.args (y * Complex.I)) h₃ h₂ (ε := K.nb.ε) (t := t) (θ := c₀) (γ := γ) hε₀ hε ht₀ htε hc₀.le le_rfl hγ₀ hγq href₃ href₂ ⟨_, hX₃, href₁⟩
    (p₃.mono le_rfl hApε) (a₃.mono le_rfl hAaε) (p₂.mono le_rfl hApε) (a₂.mono le_rfl hAaε) (p₁.mono le_rfl hApε) (a₁.mono le_rfl hAaε) (fun x hx ↦ inv_eq_one.2 (hh₃ x hx)) (fun x hx ↦ inv_eq_one.2 (hh₂ x hx)) hpair
    (f₃.mono Finset.Subset.rfl ht₁₀ ht₁ hγ₀ hγθ) (f₂.mono (fun x hx ↦ Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).1).1).2⟩) ht₁₀ ht₁ hγ₀ hγθ) (f₁.mono Finset.sdiff_subset ht₁₀ ht₁ hγ₀ hγθ)
  have hcfg : S.config (y * Complex.I) = S.A.h𝒳.thirdConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ S.Y₂ S.Y₃ S.centre (S.args (y * Complex.I)) := S.config_eq (y * Complex.I)
  refine ⟨F, ω, fun b hb ↦ (congrFun (congrFun hcfg b.1) b.2).trans (hF.eq_gauge_moveC b hb), fun b _ ↦ hF.mem_lieC b.1 b.2, fun x hx hxT d hd μ ↦ ?_⟩
  have hs : (S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams (S.ℓ.plainCut S.ξ.treated S.D.Y₁)).spacingAt x = S.seq.spacingAt x := plainCut_spacing S.A.hL hxT
  have hsp : 0 ≤ S.seq.spacingAt x := (C.toScales.spacing_pos _).le
  have hsize := (hF.size_le x hx).trans (hp x hx d hd)
  change (S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams (S.ℓ.plainCut S.ξ.treated S.D.Y₁)).spacingAt x * ‖fun μ ↦ F μ x‖ + ‖(ω x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ _ at hsize
  rw [hs] at hsize
  have hμ : S.seq.spacingAt x * ‖F μ x‖ ≤ S.seq.spacingAt x * ‖fun μ ↦ F μ x‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ F μ x) μ) hsp
  have he : min q₀ (1 / 16) / 8 * min 1 K.Wc.δ * d = γ / 8 * d := by rw [hγe]; ring
  rw [he]
  linarith only [hμ, hsize]

/-- **The averages of the third configuration and of the plain chain** (Core, `eq:chain-boundary-difference`, `lem:chain-far`) at a bond whose two cells lie outside of the treated components: the average of the plain chain is holomorphic along the family and real at the real members, and its quotient with the average of the third configuration is close to one, with a decay in the weighted distance of the cells from the components. -/
theorem forSmall_plainAverages [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ (q : ℝ) (Kf : OperationConstants G B → ℝ), 0 < q ∧ (∀ K, 0 ≤ Kf K) ∧ ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    ∀ m (hm : m ≤ C.k), ∀ b ∈ C.bondsMeeting m hm (S.ℓ.Ω m), C.bondCells hm b ⊆ S.A.readSites ∩ S.ℓ.linkSupport → Disjoint (C.bondCells hm b) S.ξ.region →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (C.complexAverages (S.plainConfig z) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧
      ∀ d : ℝ, (∀ x ∈ C.bondCells hm b, ∀ v ∈ S.ξ.region, d ≤ (S.A.h𝒳.chainNewSeq S.A.hL).siteDist x v) →
        ‖((C.complexAverages (S.config (y * Complex.I)) m b.1 b.2 * (C.complexAverages (S.plainConfig (y * Complex.I)) m b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Kf K * Real.exp (-(q * min 1 K.Wc.δ * d))) ∧
    ∀ᶠ x : ℝ in 𝓝 0, C.complexAverages (S.plainConfig x) m b.1 b.2 ∈ G.carrier := by
  obtain ⟨c, K₁, hc, hK₁, hquot⟩ := ChainBoundaryField.exists_chain_boundary_difference (N := N) (G := G) B.hG B.L
  obtain ⟨q, Kc, hq, hKc, ϑ₁, hϑ₁, hcomp⟩ := forSmall_plainComparison B
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : ℝ, 0 < τ ∧ τ + τ ≤ c := ⟨c / 2, half_pos hc, (add_halves c).le⟩
  obtain ⟨ϑ₂, hϑ₂, hmemb⟩ := forSmall_plainMembers B hτ
  refine ⟨q, fun K ↦ K₁ * Kc K, hq, fun K ↦ mul_nonneg hK₁.le (hKc K), fun K ↦ min (ϑ₁ K) (ϑ₂ K), fun K ↦ lt_min (hϑ₁ K) (hϑ₂ K), (hmemb.and ((forSmall_thirdMoved B hτ).and hcomp)).mono ?_⟩
  intro K T f c' ϖ a C n S ⟨hmem, hthd, hcmp⟩ hfc hthird m hm b hb hbc hbd
  obtain ⟨hpl, hav⟩ := hmem (hfc.mono (min_le_right _ _)) hthird
  obtain ⟨hana, hreal⟩ := hav m hm b hb hbc
  refine ⟨fun y hy ↦ ⟨hana y hy, fun d hd ↦ ?_⟩, hreal⟩
  obtain ⟨hbs, hbW⟩ := S.mem_bondsMeeting_seq m hm b hb hbc
  obtain ⟨U, hU, hP⟩ := hpl y hy
  obtain ⟨V, hV, hQ⟩ := hthd hthird y hy
  obtain ⟨H, ω, hrel, hH, hbound⟩ := hcmp (hfc.mono (min_le_left _ _)) hthird y hy
  have hreg (x : Site C.size) (hx : x ∈ C.bondCells hm b) : x ∉ S.ξ.region := Finset.disjoint_left.1 hbd hx
  have hcut : C.bondCells hm b ⊆ S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport := by
    intro x hx
    obtain ⟨hxY, hxW⟩ := Finset.mem_inter.1 (hbW hx)
    refine Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hxY, fun h ↦ hreg x hx ?_⟩, hxW⟩
    obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.1 h
    exact unionSites_subset_treatedRegion hX (CubeGrid.unionSites_mono (Cubes.shrink_subset 1 X) hxX)
  have he₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hRM : 2 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he₁) C.L)
  obtain ⟨h₁, h₂⟩ := hquot (S := C.toScales) S.hCL C.two_le_mT S.seq hRM (W := S.sites) (U := U) (V := V) (α := τ) (t := τ) (s := τ) hτ.le (by linarith only [hτ, hτc]) hτ.le hτ.le hτc hU hV (P := S.plainConfig (y * Complex.I)) (Q := S.config (y * Complex.I)) hP hQ (i := m) hm (b := b) hbs hbW (H := H) (ω := ω)
    (hrel.mono hcut) (fun e he ↦ hH e (bondsIn_mono hcut he)) (fun _ ↦ Kc K * Real.exp (-(q * min 1 K.Wc.δ * d))) (fun _ ↦ Real.exp (-(q * min 1 K.Wc.δ * d))) (Kf := Kc K) (hKc K)
    (fun x hx μ ↦ hbound x (hcut hx) (hreg x hx) d (hd x hx) μ) fun _ _ ↦ le_rfl
  rw [Scales.complexAverages_of_le (S := C.toScales) (S.config (y * Complex.I)) hm, Scales.complexAverages_of_le (S := C.toScales) (S.plainConfig (y * Complex.I)) hm]
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (mul_nonneg hK₁.le (hKc K)))

end CoreLean.WilsonLoop

end
