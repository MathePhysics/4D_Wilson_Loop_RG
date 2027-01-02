module

public import CoreLean.WilsonLoop.Core.ArgumentGaugeBoundary
public import CoreLean.WilsonLoop.Core.BlockTransportLocal

/-!
# The transformation of the base on a block

Core, `lem:argument-gauge`, `lem:gauged-bound`, and the proof of `prop:second-configuration`: the base `W₀ = e^{ia₀𝐒₀}U = U_{Y'}(𝖵_{W₀})^{g₀}` of a link is a small move of a reference field in the axial gauge. On a block of its sequence `g₀⁻¹` is the product of the transports of `W₀`. Hence `g₀` is as close to `1` as `𝐒₀` is
small on the block, and `g₀u_𝐔` is as close to `1` as `𝔄` is small on the block, for the gauge `u_𝐔` of the configuration `𝐔 = e^{ia₀𝔄}W₀`.

* `DomainSeq.exists_followsParents_norm_le`: two transformations into the axial gauge on one block.
* `LocalisedSetting.exists_norm_gauge_block`: the two bounds for the base of a link.
-/

@[expose] public section

noncomputable section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational RetainedAdmissiblePair AverageHolo Blocks SmallFieldBlocks RetainedGauge RetainedGaugedBound RetainedInteriorParentChain PairConcrete RelativeAverage LatticeKappa DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- The recursion on a block depends on the configuration on the bonds of the block only. -/
theorem FollowsParents.congr {S : SeqDom} {p : BPt S} {V W : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : FollowsParents S p V u) (h : AgreesOnDeterminingBlock S p 0 V W) : FollowsParents S p W u := fun j hj x hx ↦ by
  rw [hu j hj x hx]
  exact congrArg (fun a : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ u (SFCov.ups (hS S) S.mT S.k (j + 1) (parent S j x)) * a) (transportFromParent_congr_on_determining_block S .mean p (fun j hj ↦
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))) h hj x hx)

/-- **Two transformations into the axial gauge on a block** (Core, `lem:argument-gauge`, `eq:argument-inside`, `lem:gauged-bound`): there are `ρ > 0` and `K > 0`, depending on `G` and `L` only, with the following property. Let `U` be a gauge field in the axial gauge on a block `Δ` of the scale `a_j`, with small plaquettes,
`W = e^{ia₀A}U` and `V = e^{ia₀H}W`, with `a_j|A| ≤ ρ` and `a_j|H| ≤ t ≤ ρ` on the bonds of `Δ`. If `W^q` is in the axial gauge on `Δ`, if `k` satisfies the recursion for `V`, and if `q = k = 1` at one point of `Δ`, then `q⁻¹k` is within `Kt` of `1` on `Δ`. -/
theorem DomainSeq.exists_followsParents_norm_le (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A H : Form1 N S.size) (t : ℝ), 0 ≤ t → t ≤ ρ → ∀ p : BPt D.toSeqDom,
      (∀ q ∈ plaquettesIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)), (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)), A b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ ρ) →
      (∀ b ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)), S.spacing p.val.1 * ‖H b.1 b.2‖ ≤ t) →
      AxialOnBlock D.toSeqDom p (U.toConfig.cast D.size_eq_N0) → ∀ q k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), AdBound (q z) 2) →
      AxialOnBlock D.toSeqDom p (((moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)).gauge q).cast D.size_eq_N0) →
      FollowsParents D.toSeqDom p ((moveC (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) (((S.spacing 0 : ℝ) : ℂ) • H)).cast D.size_eq_N0) (fun z ↦ k (z.cast D.size_eq_N0.symm)) →
      ∀ z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), q z = 1 → k z = 1 → ∀ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), AnchorBound ((q x)⁻¹ * k x) (K * t) := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ₁, _, hρ₁, -, h₁⟩ := exists_move_of_move_chart G G.isClosed_mats ((L - 1) / 2) hL (r₀ := 1 / 4096) (by norm_num)
  obtain ⟨ρ₂, K, hρ₂, hK, h₂⟩ := argumentGauge_inside G G.isClosed_mats ((L - 1) / 2) hL
  refine ⟨min ρ₁ ρ₂, K, lt_min hρ₁ hρ₂, hK, ?_⟩
  intro S hS e he R _ D U A H t ht htρ p hU hA hH hax q k hq hWq hk z hz hqz hkz x hx
  subst hS
  have hU' (ρ' : ℝ) (hρ' : min ρ₁ ρ₂ ≤ ρ') : ∀ q ∈ plaquettesIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)), (plaqDev U q : ℝ) ≤ ρ' * (S.spacing 0 / S.spacing p.val.1) ^ 2 := fun q hq ↦ (hU q hq).trans (mul_le_mul_of_nonneg_right hρ' (sq_nonneg _))
  have hg : IsGField G (U.toConfig.cast D.size_eq_N0) := by
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  -- the transports of the move are in their charts
  have hchart := admissiblePair_analyticChart_of_groupChart D.toSeqDom p _ _ (by norm_num) le_rfl
    (h₁ D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) 0 ρ₁ ρ₁ 0 hg hρ₁.le le_rfl hρ₁.le le_rfl le_rfl hρ₁.le
      (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ₁.le (hU' ρ₁ (min_le_left _ _)) μ ν z)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ₁) fun b hb ↦ ⟨(hA b hb).1, (hA b hb).2.trans (min_le_left _ _)⟩)
      (fun μ z _ _ ↦ by simp)).1
  have hW := fun j hj ↦ (hchart j hj).2.2.2.1
  obtain ⟨w, hw⟩ : ∃ w, w = D.moveGauge A U.toConfig := ⟨_, rfl⟩
  have hsite {P : Site S.size → Prop} (h : ∀ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), P x) (z : Site (SequenceAverages.N0 D.toSeqDom)) (hz : D.toSeqDom.ef z ∈ D.toSeqDom.Δy p.val) : P (z.cast D.size_eq_N0.symm) :=
    h _ ((D.ef_mem_Δy_iff p).1 (by simpa using hz))
  -- `q = w(z)⁻¹w` on the block
  have hqw : ∀ y ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), q y = (w z)⁻¹ * w y := fun y hy ↦ by
    have key := gauge_mul_inv_eq_of_axialOnBlock hax hW (q := fun z ↦ q (z.cast D.size_eq_N0.symm))
      (fun z hz X ↦ hsite (P := fun x ↦ ‖Ad (q x) X‖ ≤ 2 * ‖X‖) (fun x hx ↦ (hq x hx X).1) z hz)
      (by rw [moveC_cast_aC_smul, ← Config.cast_gauge]; exact hWq) ((D.ef_mem_Δy_iff p).2 hy) ((D.ef_mem_Δy_iff p).2 hz)
    simp only [Site.cast_cast, Site.cast_rfl] at key
    replace key : q y * (D.moveGauge A U.toConfig y)⁻¹ = q z * (D.moveGauge A U.toConfig z)⁻¹ := key
    rw [hqz, one_mul, ← hw] at key
    exact mul_inv_eq_iff_eq_mul.1 key
  -- the recursion for `q` at `W`
  have hone : FollowsParents D.toSeqDom p (U.toConfig.cast D.size_eq_N0) (fun _ ↦ 1) := fun j hj x hx ↦ by rw [hax j hj x hx, one_mul]
  have hu := (hone.relative (W := moveC (U.toConfig.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A))).mul_left ((w z)⁻¹)
  have hV : (moveC (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) (((S.spacing 0 : ℝ) : ℂ) • H)).cast D.size_eq_N0 = moveC (moveC (U.toConfig.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)) (aC D.toSeqDom • Form1.cast D.size_eq_N0 H) := by
    rw [moveC_cast_aC_smul, moveC_cast_aC_smul]
  rw [hV] at hk
  have hval (y : Site S.size) (hy : y ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p)) : (w z)⁻¹ * (((fun _ ↦ 1 : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) * principalAdmissibleTransformation D.toSeqDom .mean (U.toConfig.cast D.size_eq_N0) (moveC (U.toConfig.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A))) (y.cast D.size_eq_N0)) = q y := by
    rw [hqw y hy, Pi.mul_apply, one_mul, hw]
    rfl
  have h := h₂ D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) (Form1.cast D.size_eq_N0 H) ρ₂ ρ₂ t hg hρ₂.le le_rfl hρ₂.le le_rfl ht (htρ.trans (min_le_right _ _))
    (fun μ ν z _ hz ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ₂.le (hU' ρ₂ (min_le_right _ _)) μ ν z hz)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ₂) fun b hb ↦ ⟨(hA b hb).1, (hA b hb).2.trans (min_le_right _ _)⟩)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn (P := fun X ↦ S.spacing p.val.1 * ‖X‖ ≤ t) hH)
    _ _ hu hk (x.cast D.size_eq_N0) (z.cast D.size_eq_N0) ((D.ef_mem_Δy_iff p).2 hx) ((D.ef_mem_Δy_iff p).2 hz)
  simp only [hval x hx, hval z hz, hqz, Site.cast_cast, Site.cast_rfl, hkz, mul_one, _root_.inv_one] at h
  have h' : AnchorBound ((q x)⁻¹ * k x) (4 * 0 + K * t) := h (fun X ↦ by
    have := hq x hx X
    rw [inv_inv]
    exact ⟨this.2, this.1⟩) 0 (by norm_num) (anchorBound_one le_rfl)
  rwa [mul_zero, zero_add] at h'

variable {r : ℝ}

/-- **The transformation of the base on a block** (Core, the proof of `prop:second-configuration`; `lem:argument-gauge`): there are `c > 0` and `K > 0`, depending on `G`, `r` and `L` only, with the following property, for a base `W₀ = e^{ia₀𝐒₀}U = U_{Y'}(𝖵_{W₀})^{g₀}` as in `exists_norm_gauge_sub_one_le`. Let `T` be the block of a site `x` of the
layer `i`. If `a_i|𝐒₀| ≤ m ≤ c` on the bonds of `T`, then `‖g₀(x)^{±1} - 1‖ ≤ Km`. If `D` is a sequence with the same layer at `x`, and `a_i|H| ≤ t ≤ c` on the bonds of `T`, then `g₀(x)u(x)` and its inverse are within `Kt` of `1`, for the product `u` of the transports of `e^{ia₀H}W₀` in the blocks of `D`. -/
theorem LocalisedSetting.exists_norm_gauge_block (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (ν : FlowNumbers) (B₃ : ℝ),
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v → ν.a₀v ≤ c → ∀ (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (t₀ τ₀ : ℝ) (B : FlowBase N S), IsReferenceField 𝔖 hG t₀ U → 0 ≤ t₀ → t₀ ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c → 𝔖.IsFlowBase hG ν U Z τ₀ B → τ₀ ≤ c →
      ∀ x ∈ 𝔖.Y, ∀ (i : ℕ) (hi : i ≤ S.k), 𝔖.D'.toDomSeq.sc x = i → ∀ T : Finset (Site S.size), T = (S.cells i hi).sites ((S.cells i hi).cubeOf x) →
        (∀ m : ℝ, 0 ≤ m → m ≤ c → (∀ b ∈ bondsIn T, S.spacing i * ‖B.form b.1 b.2‖ ≤ m) → AnchorBound (B.gauge x) (K * m)) ∧
        ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] (D : DomainSeq S e₁ he₁ R₁) (H : Form1 N S.size) (t : ℝ), D.toDomSeq.sc x = i → 0 ≤ t → t ≤ c → (∀ b ∈ bondsIn T, S.spacing i * ‖H b.1 b.2‖ ≤ t) →
          AnchorBound (B.gauge x * blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H B.config).cast D.size_eq_N0) (x.cast D.size_eq_N0)) (K * t) := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le G L
  obtain ⟨ρ', K', hρ', hK', h'⟩ := DomainSeq.exists_followsParents_norm_le G L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min (min ρ ρ') (regAvgSmallConst G r L), max K K', lt_min (lt_min hρ hρ') (regAvgSmallConst_pos G hr.pos hL), hK.trans_le (le_max_left _ _), ?_⟩
  intro S hS e e' he he' R R' _ 𝔖 ν B₃ H hW ha₀ ha U Z t₀ τ₀ B hU ht htc hax hZ hB₆ hBρ hB hτ x hx i hi hsx T hT'
  subst hS
  rw [le_min_iff, le_min_iff] at ha htc hBρ hτ
  have hΩ := hW.Ω_one_subset
  have hYX := 𝔖.Y_subset_X
  obtain ⟨p, hp_def⟩ : ∃ p, p = determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0) := ⟨_, rfl⟩
  obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p (hp_def ▸ mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
  obtain rfl : i = p.val.1 := hsx.symm.trans hs
  have hT : T = (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) := by rw [hT', CubeGrid.mem_sites.1 hxp]
  have hxT : x ∈ T := hT ▸ hxp
  have hsc (z : Site S.size) (hz : z ∈ T) : 𝔖.D'.toDomSeq.sc z = p.val.1 := (𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p ((𝔖.D'.ef_mem_Δy_iff p).2 (hT ▸ hz))).1
  have hTΩ (z : Site S.size) (hz : z ∈ T) : z ∈ 𝔖.D'.Ω p.val.1 := 𝔖.D'.mem_toDomSeq_Ω.1 (hsc z hz ▸ 𝔖.D'.toDomSeq.mem_sc z)
  have hTY : T ⊆ 𝔖.Y := by
    have key : ∀ (i : ℕ) (hi : i ≤ S.k), i = p.val.1 → (S.cells i hi).sites ((S.cells i hi).cubeOf x) = T := by
      rintro i hi rfl
      exact hT'.symm
    exact (key _ (𝔖.D'.toDomSeq.sc_le x) hs).symm.subset.trans (DomainSeq.isBlockUnion_of_Ω_one_subset hΩ x hx)
  -- the point of the determining set
  have hbce : bc 𝔖.D'.toDomSeq x = (S.cells p.val.1 p.2.1).centre (𝔖.D'.bptSite p) := by
    rw [bc, 𝔖.D'.toDomSeq_L, hs, ← S.centre_cubeOf_cells _ p.2.1, CubeGrid.mem_sites.1 hxp]
  have hbc : bc 𝔖.D'.toDomSeq x ∈ T := by
    rw [hbce, hT]
    exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)
  -- the bounds on the block
  have hUp (ρ₁ : ℝ) (hρ₁ : t₀ ≤ ρ₁) (q) (hq : q ∈ plaquettesIn T) : (plaqDev (U.extend 1) q : ℝ) ≤ ρ₁ * (S.spacing 0 / S.spacing p.val.1) ^ 2 := by
    have hq' := (mem_plaquettesIn.1 hq).2
    exact (hU.plaqDev_le ht p.2.1 (hq'.trans fun z hz ↦ mem_inter.2 ⟨hYX (hTY hz), hTΩ z hz⟩)).trans (mul_le_mul_of_nonneg_right hρ₁ (sq_nonneg _))
  have hZp := hW.plaqDev_le_of_mem_regularFields (hZ.restrict_field ▸ (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hZ.isRegularData).1.1) p.2.1 hxp hs
  -- the reference field is in the axial gauge of the localised sequence
  have hUax : AxialOnBlock 𝔖.D'.toSeqDom p ((U.extend 1).toConfig.cast 𝔖.D'.size_eq_N0) := by
    have hch : 𝔖.D'.MeanChains hr (U.extend 1) := DomainSeq.meanChains_of_plaqDev_le ht htc.2 fun i hi hik ↦ hU.hasSmallPlaquettes ht hΩ hi hik
    exact (hch.isAxialGauge_iff_axialOnBlock (hG := hG)).1 (𝔖.isAxialGauge_of_chainStep hΩ hax) p
  -- the minimiser at the data of the base is in the axial gauge
  have hdef := hB.isDefined
  have hMax := (h rfl 𝔖.D' Z.field _ _ (mul_nonneg hB₆ ((norm_nonneg _).trans hdef.layerRows_mem.2)) hBρ.1.1 p (fun q hq ↦ (hZp q hq).trans (by gcongr; exact ha.1.1))
    (fun b hb ↦ ⟨hdef.isSupportBackgroundBase.complexAxialForm_mem_lieC hdef.layerRows_mem _ _,
      hdef.isSupportBackgroundBase.mul_norm_complexAxialForm_le hdef.layerRows_mem (mul_le_mul_of_nonneg_left hdef.layerRows_mem.2 hB₆)
        (𝔖.D'.spacing_le_vectorBlockSpacing p.2.1 (by simpa using hTΩ _ (hT ▸ (mem_bondsIn.1 hb).1))) _⟩)
    (hZ.toIsRegularCentre.axialOnBlock H hΩ ha₀ ha.2 (hT ▸ hTY))).1
  -- the base is a small move of the reference field
  have hS := hB.isBaseRep
  have hform : ∀ b ∈ bondsIn T, B.form b.1 b.2 ∈ G.lieC := fun b hb ↦ hS.form_mem b (bondsIn_mono (hTY.trans hYX) hb)
  have hmove : ∀ b ∈ bondsIn T, moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form) b.1 b.2 = B.config b.1 b.2 := fun b hb ↦ by
    rw [hS.eq b (bondsIn_mono (hTY.trans hYX) hb)]
    simp only [expMul, moveC, Pi.smul_apply, smul_smul]
  have haxW : AxialOnBlock 𝔖.D'.toSeqDom p (((moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form)).gauge fun z ↦ (B.gauge z)⁻¹).cast 𝔖.D'.size_eq_N0) := by
    refine axialOnBlock_congr hMax (DomainSeq.agreesOnDeterminingBlock_cast fun b hb ↦ ?_)
    have hb' : b ∈ bondsIn T := hT ▸ hb
    rw [Config.gauge, hmove b hb', hB.eq_gauge b (bondsIn_mono hTY hb')]
    change 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) b.1 b.2 = _
    simp only [Config.gauge]
    group
  have hone : (B.gauge (bc 𝔖.D'.toDomSeq x))⁻¹ = 1 := by rw [hB.gauge_bc x hx, _root_.inv_one]
  refine ⟨fun m hm hmc hbm ↦ ?_, fun {e₁ he₁ R₁} _ D H₁ t hDx ht₁ htc₁ hH ↦ ?_⟩
  · rw [le_min_iff, le_min_iff] at hmc
    have key := (h rfl 𝔖.D' (U.extend 1) B.form m hm hmc.1.1 p (hT ▸ hUp ρ htc.1.1) (hT ▸ fun b hb ↦ ⟨hform b hb, hbm b hb⟩) hUax).2
      (fun z ↦ (B.gauge z)⁻¹) (fun z hz X ↦ (hB.norm_Ad_le z (hTY (hT ▸ hz)) X).2) haxW _ (hT ▸ hbc) hone x hxp
    rw [inv_inv] at key
    exact AnchorBound.mono (mul_le_mul_of_nonneg_right (le_max_left K K') hm) ⟨key.2, key.1⟩
  · rw [le_min_iff, le_min_iff] at htc₁
    have hbase : ∀ b ∈ bondsIn T, S.spacing p.val.1 * ‖B.form b.1 b.2‖ ≤ ρ' := fun b hb ↦ by
      have hbY : b.2 ∈ T := (mem_bondsIn.1 hb).1
      refine le_trans ?_ ((hS.unitNorm_le b.2 (hTY hbY)).trans hτ.1.2)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (mul_norm_le_unitNorm (S.spacing_pos _).le b.1)
      rw [← hsc _ hbY]
      exact 𝔖.spacingAt_le _
    -- the block of the other sequence
    obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) := ⟨_, rfl⟩
    obtain ⟨hs₁, hxp₁⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p₁ (hp₁ ▸ mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))
    have hpp : p.val.1 = p₁.val.1 := hDx.symm.trans hs₁
    have hT₁ : ∀ (j : ℕ) (hj : j ≤ S.k), j = p.val.1 → (S.cells j hj).sites ((S.cells j hj).cubeOf x) = T := by
      rintro j hj rfl
      exact hT'.symm
    have hT₂ : (S.cells p₁.val.1 p₁.2.1).sites (D.bptSite p₁) = T := by
      rw [← CubeGrid.mem_sites.1 hxp₁]
      exact hT₁ _ _ hpp.symm
    have hsub : 𝔖.D'.toSeqDom.Δy p.val ⊆ D.toSeqDom.Δy p₁.val := fun z hz ↦ by
      obtain ⟨y, rfl⟩ : ∃ y : Site S.size, 𝔖.D'.toSeqDom.ef (y.cast 𝔖.D'.size_eq_N0) = z := by
        have hz' : z ∈ 𝔖.D'.toSeqDom.TL 0 := ((𝔖.D'.toSeqDom.mem_Δy).1 hz).2
        obtain ⟨y, hy⟩ : ∃ y : Site S.size, y.cast 𝔖.D'.size_eq_N0 = crd 𝔖.D'.toSeqDom 0 z := Site.cast_surjective 𝔖.D'.size_eq_N0 _
        exact ⟨y, hy ▸ BlockFormDirichlet.LayerBump.ef_crd0 (S := 𝔖.D'.toSeqDom) hz'⟩
      have hy : y ∈ T := hT ▸ (𝔖.D'.ef_mem_Δy_iff p).1 hz
      exact (D.ef_mem_Δy_iff p₁).2 (hT₂.symm ▸ hy)
    have hk : FollowsParents 𝔖.D'.toSeqDom p ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast 𝔖.D'.size_eq_N0)
        (fun z ↦ blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0) ((z.cast 𝔖.D'.size_eq_N0.symm).cast D.size_eq_N0)) := by
      have h₀ : FollowsParents 𝔖.D'.toSeqDom p ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast 𝔖.D'.size_eq_N0) (blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0)) :=
        FollowsParents.restrict_argument (D := D) (D' := 𝔖.D') (p := p₁) (p' := p) hpp.le hsub ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0)
      intro j hj z hz
      have h₁ := h₀ j hj z hz
      simp only [Site.cast_cast]
      exact h₁
    have hk' : FollowsParents 𝔖.D'.toSeqDom p ((moveC (moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form)) (((S.spacing 0 : ℝ) : ℂ) • H₁)).cast 𝔖.D'.size_eq_N0)
        (fun z ↦ blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0) ((z.cast 𝔖.D'.size_eq_N0.symm).cast D.size_eq_N0)) := by
      refine FollowsParents.congr hk (DomainSeq.agreesOnDeterminingBlock_cast fun b hb ↦ ?_)
      have e : moveC (moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form)) (((S.spacing 0 : ℝ) : ℂ) • H₁) b.1 b.2 = expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • H₁) b.1 b.2) * moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form) b.1 b.2 := rfl
      rw [e, hmove b (hT ▸ hb)]
      simp only [expMul, Pi.smul_apply, smul_smul]
    have hfix : blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0) ((bc 𝔖.D'.toDomSeq x).cast D.size_eq_N0) = 1 := by
      have hbcT := hbc
      rw [hbce] at hbcT ⊢
      have hl : D.toDomSeq.sc ((S.cells p.val.1 p.2.1).centre (𝔖.D'.bptSite p)) = p.val.1 := (D.sc_eq_and_mem_sites_of_ef_mem_Δy p₁ ((D.ef_mem_Δy_iff p₁).2 (hT₂.symm ▸ hbcT))).1.trans hpp.symm
      exact (D.fixesDetermining_iff _).mp (blockChainTransport_fixes _ _) _ p.2.1 (𝔖.D'.bptSite p) (D.mem_layer.mpr (Finset.mem_sdiff.mpr ⟨D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ _).2 hl.ge), fun h ↦ absurd ((D.toDomSeq.mem_iff _ _).1 (D.mem_toDomSeq_Ω.2 h)) (by omega)⟩))
    have key := h' rfl 𝔖.D' (U.extend 1) B.form H₁ t ht₁ htc₁.1.2 p (hT ▸ hUp ρ' htc.1.2) (hT ▸ fun b hb ↦ ⟨hform b hb, hbase b hb⟩) (hT ▸ hH) hUax (fun z ↦ (B.gauge z)⁻¹)
      (fun z ↦ blockChainTransport D.toSeqDom ((expMul (S.spacing 0 : ℂ) H₁ B.config).cast D.size_eq_N0) (z.cast D.size_eq_N0))
      (fun z hz X ↦ by rw [inv_inv]; exact (hB.norm_Ad_le z (hTY (hT ▸ hz)) X).symm) haxW hk' _ (hT ▸ hbc) hone hfix x hxp
    rw [inv_inv] at key
    exact AnchorBound.mono (mul_le_mul_of_nonneg_right (le_max_right K K') ht₁) key

end CoreLean.WilsonLoop
