module

public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.FlowBaseGauge

/-!
# The bases of a chain over a family

Core, `def:chain-base`(iii), `lem:frame-base`(ii), `lem:collar-flow`: a family of configurations `W(z) = e^{ia₀𝐒(z)}U` consists of bases of the flow at the points of the segment `iy`, `|y| ≤ 1`.  The transformation `g₀` of a base is determined by its form (`LocalisedSetting.exists_gauge_eq_moveGauge`), so that it is holomorphic in the parameter, and the configurations are bases
near the segment too.  At the real parameters near zero the transformation has values in `G`.

## Main statements

* `LocalisedSetting.exists_family_isFlowBase`: **the bases near the segment with one holomorphic family of transformations**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo RetainedAdmissiblePair RetainedGauge Lattices.SeqDom SequenceIndex RetainedVariational Transports Blocks LatticePaths LatticeKappa SmallFieldBlocks SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The bases near the segment** (Core, `def:chain-base`(iii), `lem:frame-base`(ii)): there are `c > 0` and `K ≥ 1`, depending on `G` and `L` only, with the following property.  Let the configurations `W(z)` and the forms `𝐒(z)`, holomorphic at the points of the segment, be there the configuration and the form of a base of the flow with the constant `τ₀`, and let `𝐒` have values
in `𝔤` at the real parameters near zero.  Then there is a family of transformations `g₀(z)`, holomorphic at the points of the segment and with values in `G` at the real parameters near zero, with which `W(z)`, `𝐒(z)` are bases near the segment with every constant `τ₁ > τ₀`, `τ₁ ≤ c`, and `‖g₀(z) - 1‖ ≤ Kτ₁`. -/
theorem exists_family_isFlowBase (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (ν : FlowNumbers) {B₃ : ℝ}, 2 * S.L ≤ R' * S.L ^ e' →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v → ν.a₀v ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ₀ τ₁ : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) → 𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c → 0 ≤ τ₀ → τ₀ < τ₁ → τ₁ ≤ c → K * τ₁ ≤ ν.radius → ∀ {A : ℂ → Form1 N S.size} {W : ℂ → Config N S.size},
        (∀ y ∈ Icc (-1 : ℝ) 1, ∃ g₀ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν U Z τ₀ ⟨W (y * Complex.I), A (y * Complex.I), g₀⟩) → (∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
        (∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn 𝔖.X, A x b.1 b.2 ∈ G.lie) → ∃ g : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y ∈ Icc (-1 : ℝ) 1, (∀ x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), 𝔖.IsFlowBase hG ν U Z τ₁ ⟨W z, A z, g z⟩ ∧ ∀ x, ‖(g z x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₁) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ x', g x x' ∈ G.carrier := by
  obtain ⟨c₁, K, hc₁, hK, hfam⟩ := exists_eventually_isFlowBase hr hG (N := N) L
  obtain ⟨c₂, hc₂, hform⟩ := exists_gauge_eq_moveGauge hr hG (N := N) L
  obtain ⟨c₃, K₃, hc₃, hK₃, hnear⟩ := exists_norm_gauge_sub_one_le hr hG (N := N) L
  obtain ⟨ρ₄, hρ₄, han⟩ := DomainSeq.exists_analyticAt_moveGauge hG (N := N) L
  obtain ⟨ρ₅, hρ₅, hmem⟩ := DomainSeq.exists_moveGauge_mem_of_mem_sites G L
  obtain ⟨r₀, hr₀, -, hlog⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨min (min c₁ (min c₂ c₃)) (min (min ρ₄ ρ₅) (min (r₀ / K₃) (1 / (128 * K₃)))), max K K₃, by positivity, hK.trans (le_max_left _ _), ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν B₃ hRM H hcol ha₀ ha U Z t τ₀ τ₁ hU ht htc hax hZ hB hBρ hτ₀ hττ hτc hKτ A W hseg hana hreal
  simp only [le_min_iff] at ha htc hBρ hτc
  have hτ₁₀ : 0 ≤ τ₁ := hτ₀.trans hττ.le
  have hKτ' : K * τ₁ ≤ ν.radius := (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ₁₀).trans hKτ
  have hτr : K₃ * τ₀ ≤ r₀ := (mul_le_mul_of_nonneg_left hττ.le hK₃.le).trans ((le_div_iff₀' hK₃).1 hτc.2.2.1)
  have hτ128 : K₃ * τ₀ ≤ 1 / 128 := by
    have h₁ := (le_div_iff₀' (by positivity)).1 hτc.2.2.2
    nlinarith only [h₁, mul_le_mul_of_nonneg_left hττ.le hK₃.le]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hbase {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) := eventually_isBaseRep hττ (GField.isGField_toConfig (U.extend 1)) hy (fun μ x ↦ (hana y hy μ x).1) (fun μ x ↦ (hana y hy μ x).2) fun t ht ↦ (hseg t ht).choose_spec.isBaseRep
  -- the block of a site, with the point of the determining set and the bounds on it
  have hblock (x : Site S.size) (hx : x ∈ 𝔖.Y) : ∃ (j : ℕ) (hj : j ≤ S.k) (q : (S.cells j hj).Idx), (∀ w ∈ (S.cells j hj).sites q, 𝔖.D'.toDomSeq.sc w = j) ∧ x ∈ (S.cells j hj).sites q ∧ bc 𝔖.D'.toDomSeq x ∈ (S.cells j hj).sites q ∧ (S.cells j hj).sites q ⊆ 𝔖.Y ∧
      ∀ p ∈ plaquettesIn ((S.cells j hj).sites q), (plaqDev (U.extend 1) p : ℝ) ≤ t * (S.spacing 0 / S.spacing j) ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p, p = determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0) := ⟨_, rfl⟩
    obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p (hp ▸ mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
    have hsc (z) (hz : z ∈ (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p)) : 𝔖.D'.toDomSeq.sc z = p.val.1 := (𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p ((𝔖.D'.ef_mem_Δy_iff p).2 hz)).1
    have hTY : (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) ⊆ 𝔖.Y := by
      have key : ∀ i (hi : i ≤ S.k), i = p.val.1 → (S.cells i hi).sites ((S.cells i hi).cubeOf x) = (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) := by
        rintro i hi rfl
        rw [CubeGrid.mem_sites.1 hxp]
      exact (key _ (𝔖.D'.toDomSeq.sc_le x) hs).symm.subset.trans (DomainSeq.isBlockUnion_of_Ω_one_subset hcol.Ω_one_subset x hx)
    refine ⟨p.val.1, p.2.1, 𝔖.D'.bptSite p, hsc, hxp, ?_, hTY, fun q hq ↦ ?_⟩
    · rw [bc, 𝔖.D'.toDomSeq_L, hs, ← S.centre_cubeOf_cells _ p.2.1, CubeGrid.mem_sites.1 hxp]
      exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)
    · refine hU.plaqDev_le ht p.2.1 ((mem_plaquettesIn.1 hq).2.trans fun z hz ↦ Finset.mem_inter.2 ⟨𝔖.Y_subset_X (hTY hz), ?_⟩)
      exact 𝔖.D'.mem_toDomSeq_Ω.1 (hsc z hz ▸ 𝔖.D'.toDomSeq.mem_sc z)
  have hbound {A' : Form1 N S.size} {W' : Config N S.size} (h : IsBaseRep 𝔖 hG ν.βd τ₁ (U.extend 1).toConfig A' W') {j : ℕ} {hj : j ≤ S.k} {q : (S.cells j hj).Idx} (hsc : ∀ w ∈ (S.cells j hj).sites q, 𝔖.D'.toDomSeq.sc w = j) (hTY : (S.cells j hj).sites q ⊆ 𝔖.Y) :
      ∀ b ∈ bondsIn ((S.cells j hj).sites q), A' b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A' b.1 b.2‖ ≤ τ₁ := fun b hb ↦ by
    have hb' := (mem_bondsIn.1 hb).1
    refine ⟨h.form_mem b (bondsIn_mono (hTY.trans 𝔖.Y_subset_X) hb), le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ((mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (h.unitNorm_le b.2 (hTY hb')))⟩
    have h₁ := 𝔖.spacingAt_le b.2
    rwa [DomainSeq.spacingAt, hsc _ hb'] at h₁
  -- the formula for the transformation
  obtain ⟨m, hm⟩ : ∃ m : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, m z x = (𝔖.D'.moveGauge (A z) (U.extend 1).toConfig x)⁻¹ * 𝔖.D'.moveGauge (A z) (U.extend 1).toConfig (bc 𝔖.D'.toDomSeq x) := ⟨_, fun _ _ ↦ rfl⟩
  have hma {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) (hx : x ∈ 𝔖.Y) : AnalyticAt ℂ (fun z ↦ (m z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    obtain ⟨j, hj, q, hsc, hxq, hcq, hTY, hplaq⟩ := hblock x hx
    have h₁ (w) (hw : w ∈ (S.cells j hj).sites q) : AnalyticAt ℂ (fun z ↦ (𝔖.D'.moveGauge (A z) (U.extend 1).toConfig w : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
      refine han hS 𝔖.D' (U := U.extend 1) (A := fun _ ↦ 0) (H := A) (k := fun _ ↦ 1) (W := fun _ ↦ (U.extend 1).toConfig) hw (hsc w hw) ?_ (fun b _ ↦ ⟨analyticAt_const, (hana y hy b.1 b.2).1⟩) fun _ _ ↦ analyticAt_const
      filter_upwards [hbase hy] with z hz
      refine ⟨fun p hp ↦ (hplaq p hp).trans (mul_le_mul_of_nonneg_right htc.2.1.1 (sq_nonneg _)), fun b _ ↦ ?_, fun b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hρ₄.le⟩, fun b hb ↦ ?_, fun _ _ ↦ one_mem _, fun _ _ X ↦ ?_⟩
      · rw [smul_zero, AverageHolo.moveC_zero, Config.gauge_one]
      · exact ⟨(hbound hz hsc hTY b hb).1, (hbound hz hsc hTY b hb).2.trans hτc.2.1.1⟩
      · simp only [Pi.one_apply, inv_one, Ad_one, and_self]
        linarith only [norm_nonneg X]
    simp only [hm, Units.val_mul]
    exact (AnalyticAt.val_units_inv (h₁ x hxq)).fun_mul (h₁ _ hcq)
  have hms {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) (hx : x ∈ 𝔖.Y) : (hseg y hy).choose x = m (y * Complex.I) x ∧ ‖(m (y * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K₃ * τ₀ := by
    have h := (hseg y hy).choose_spec
    have h₁ := hform hS 𝔖 ν B₃ H hcol ha₀ ha.1.2.1 U Z t τ₀ _ hU ht htc.1.2.1 hax hZ hB hBρ.1.2.1 h (hττ.le.trans hτc.1.2.1) x hx
    have h₂ := (hnear hS 𝔖 ν B₃ H hcol ha₀ ha.1.2.2 U Z t τ₀ _ hU ht htc.1.2.2 hax hZ hB hBρ.1.2.2 h (hττ.le.trans hτc.1.2.2) x hx).1
    rw [h₁, ← hm] at h₂
    exact ⟨h₁.trans (hm _ _).symm, h₂⟩
  -- its logarithm
  obtain ⟨l, hl⟩ : ∃ l : ℂ → Site S.size → Matrix (Fin N) (Fin N) ℂ, ∀ z x, l z x = if x ∈ 𝔖.Y then -Complex.I • LogM (m z x : Matrix (Fin N) (Fin N) ℂ) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hls {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) (hx : x ∈ 𝔖.Y) : l (y * Complex.I) x ∈ G.lieC ∧ ‖l (y * Complex.I) x‖ ≤ 1 / 64 ∧ expU (Complex.I • l (y * Complex.I) x) = m (y * Complex.I) x := by
    obtain ⟨h₁, h₂⟩ := hms hy x hx
    have h₃ : m (y * Complex.I) x ∈ G.complexified := h₁ ▸ (hseg y hy).choose_spec.gauge_mem x hx
    obtain ⟨B, hB₁, hB₂, hB₃⟩ := hlog (m := S.size) (T := {((0 : Fin 4), x)}) (V := 1) (W := fun _ ↦ m (y * Complex.I)) (by positivity) hτr (fun b hb ↦ by
      rw [Finset.mem_singleton.1 hb]
      simpa using Subgroup.mem_sup_left h₃) (fun b hb ↦ by
      rw [Finset.mem_singleton.1 hb]
      simpa using h₂) _ (Finset.mem_singleton_self _)
    have hB₄ : m (y * Complex.I) x = expU (Complex.I • B) := by simpa using hB₃
    have hB₅ : ‖B‖ ≤ 1 / 64 := hB₂.trans (by linarith only [hτ128])
    have h₄ : l (y * Complex.I) x = B := by
      rw [hl, ite_eq_left hx, hB₄, neg_I_smul_LogM_expU (hB₅.trans_lt (by linarith only [Real.log_two_gt_d9]))]
    rw [h₄]
    exact ⟨hB₁, hB₅, hB₄.symm⟩
  have hla {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) : AnalyticAt ℂ (fun z ↦ l z x) (y * Complex.I) := by
    by_cases hx : x ∈ 𝔖.Y
    · simp only [hl, ite_eq_left hx]
      have h₁ : AnalyticAt ℂ (LogM (N := N)) (m (y * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) := analyticOnNhd_LogM _ ((hms hy x hx).2.trans_lt (by linarith only [hτ128]))
      have h₂ : AnalyticAt ℂ (fun z ↦ LogM (m z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp (g := LogM (N := N)) (f := fun z ↦ (m z x : Matrix (Fin N) (Fin N) ℂ)) h₁ (hma hy x hx)
      exact (analyticAt_const (v := -Complex.I)).smul h₂
    · simp only [hl, ite_eq_right hx]
      exact analyticAt_const
  have hbcY (x) (hx : x ∈ 𝔖.Y) : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y := by
    obtain ⟨j, hj, q, -, -, hcq, hTY, -⟩ := hblock x hx
    exact hTY hcq
  refine ⟨fun z x ↦ expU (Complex.I • l z x), fun y hy ↦ ⟨fun x ↦ analyticAt_expU (hla hy x) Complex.I, ?_⟩, ?_⟩
  · have hnear₁ (z : ℂ) (h : 𝔖.IsFlowBase hG ν U Z τ₁ ⟨W z, A z, fun x ↦ expU (Complex.I • l z x)⟩) (x : Site S.size) : ‖(expU (Complex.I • l z x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ max K K₃ * τ₁ := by
      by_cases hx : x ∈ 𝔖.Y
      · exact (hnear hS 𝔖 ν B₃ H hcol ha₀ ha.1.2.2 U Z t τ₁ _ hU ht htc.1.2.2 hax hZ hB hBρ.1.2.2 h hτc.1.2.2 x hx).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ₁₀)
      · rw [hl, ite_eq_right hx, smul_zero, expU_zero, Units.val_one, sub_self, norm_zero]
        exact mul_nonneg (le_max_of_le_right hK₃.le) hτ₁₀
    refine Filter.Eventually.mono ?_ fun z h ↦ ⟨h, hnear₁ z h⟩
    refine hfam hS hmT 𝔖 ν hRM H hcol ha₀ ha.1.1 hU ht htc.1.1 hZ hB hBρ.1.1 hτ₀ hττ hτc.1.1 hKτ' (ϑ := 1 / 64) (by norm_num) (fun v hv ↦ ?_) (fun v hv x hx ↦ ⟨(hls hv x hx).1, (hls hv x hx).2.1⟩) y hy (fun μ x ↦ (hana y hy μ x).1) (fun μ x ↦ (hana y hy μ x).2) (hla hy)
    have h := (hseg v hv).choose_spec
    have hg (x) (hx : x ∈ 𝔖.Y) : expU (Complex.I • l (v * Complex.I) x) = (hseg v hv).choose x := (hls hv x hx).2.2.trans (hms hv x hx).1.symm
    refine ⟨h.isBaseRep, h.isDefined, fun b hb ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine (h.eq_gauge b hb).trans ?_
      simp only [Config.gauge, hg _ (mem_bondsIn.1 hb).1, hg _ (mem_bondsIn.1 hb).2]
    · change expU (Complex.I • l (v * Complex.I) x) ∈ _
      rw [hg x hx]
      exact h.gauge_mem x hx
    · exact (hg _ (hbcY x hx)).trans (h.gauge_bc x hx)
    · change ∀ X, ‖Ad (expU (Complex.I • l (v * Complex.I) x)) X‖ ≤ _ ∧ ‖Ad (expU (Complex.I • l (v * Complex.I) x))⁻¹ X‖ ≤ _
      rw [hg x hx]
      exact h.norm_Ad_le x hx
  -- the values at the real parameters
  · refine eventually_all.2 fun x ↦ ?_
    by_cases hx : x ∈ 𝔖.Y
    · obtain ⟨j, hj, q, hsc, hxq, hcq, hTY, hplaq⟩ := hblock x hx
      have h₁ : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ‖(m z x : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 :=
        ((hma h0 x hx).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const ((hms h0 x hx).2.trans_lt (by linarith only [hτ128]))
      filter_upwards [hreal, hx₀.eventually h₁, hx₀.eventually (hbase h0)] with s e₁ e₂ e₃
      have h₂ (w) (hw : w ∈ (S.cells j hj).sites q) : 𝔖.D'.moveGauge (A s) (U.extend 1).toConfig w ∈ G.carrier :=
        hmem hS 𝔖.D' (U.extend 1) (A s) t ht htc.2.1.2 j hj q w hw (hsc w hw) hplaq fun b hb ↦ ⟨e₁ b (bondsIn_mono (hTY.trans 𝔖.Y_subset_X) hb), (hbound e₃ hsc hTY b hb).2.trans hτc.2.1.2⟩
      have h₃ : expU (Complex.I • l s x) = m s x := by
        refine Units.ext ?_
        rw [expU_val, hl, ite_eq_left hx, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact exp_LogM e₂
      rw [h₃, hm]
      exact mul_mem (inv_mem (h₂ x hxq)) (h₂ _ hcq)
    · refine .of_forall fun s ↦ ?_
      beta_reduce
      rw [hl, ite_eq_right hx, smul_zero, expU_zero]
      exact one_mem _

end CoreLean.WilsonLoop.LocalisedSetting

end
