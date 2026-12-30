module

public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.TwoAverages

/-!
# Two critical configurations as a move with the gain across the layers

Core (`BALABAN_CORE.tex`), `prop:comparison`(ii), (iii) with `lem:layer-gain`, in the setting of `lem:two-minimisers`(ii): two critical configurations of one sequence on one support, for data which agree off a set `S₂` of
bonds, are up to gauge transformations with values in `G` a move of one another, `U₂^{u₂} = (e^{ia₀𝓗}U₁^{u₁})^w`.  In the unit `a_m` of a layer which every path from the site to `S₂` meets, the field `𝓗` has the size
`C (a_j/a_m)⁵ e^{-δd} b₂` with `d` the weighted distance to `S₂`, `a_j` the unit of the site, and `b₂` the bound of the difference of the data (`MinimiserConstants.IsMinimalOrbit.exists_criticalMove`).  In the proof of
`prop:chain-membership`(iii) at a real pair the two are the third configuration of the chain of the body and the background, on the body outside the component.

`lem:two-averages` (`Core/TwoAverages.lean`) uses the same move; there the configurations are in the axial gauge, and here the gauge is chosen in the proof.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Filter Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **Two critical configurations as a move with the gain across the layers** (Core `prop:comparison`(ii), (iii), `lem:layer-gain`): there are numbers `ε₁ > 0`, `C`, and `δ > 0` such that for every large block size and every
setting of `lem:two-minimisers`(ii) with `b₁ = 0` and `b₂ ≤ ε₁`, `U₂` is up to gauge transformations the move of `U₁` by a form `𝓗` with values in `𝔤`; and at a site `x` for which every path from the centre of its block to `S₂` meets a
layer with an index `≥ m` and which has the weighted distance `≥ d` from `S₂`, the left side of `eq:comparison` in the unit `a_m` is at most `C (a_{j(x)}/a_m)⁵ e^{-δd} b₂`. -/
theorem IsMinimalOrbit.exists_criticalMove [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) :
    ∃ ε₁ C δ : ℝ, 0 < ε₁ ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ Kd : BackgroundFieldNumbers, ∀ᶠ eMc in atTop,
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V₁ V₂ : Data G S⦄ ⦃U₁ U₂ : SupportField G W.sites⦄
        ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄ ⦃S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))⦄ ⦃b₂ : ℝ⦄, K.IsTwoMinimisersSetting hr hG eMc Kd W V₁ V₂ U₁ U₂ B S₂ 0 b₂ → b₂ ≤ ε₁ →
        ∃ (u₁ u₂ w : Site S.size → G.carrier) (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie),
          U₂.gauge u₂ = SupportField.restrict W.sites (((U₁.gauge u₁).extend 1).spacingMove hH w) ∧
          ∀ (m : ℕ) (x : Site S.size) (d : ℝ),
            (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S₂ j → D.PathsMeet m (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells j hj).centre b.2)) →
            (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S₂ j → d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells j hj).centre b.2)) →
            comparisonFieldSize ((U₁.gauge u₁).extend 1) H (S.spacing m) x ≤ C * (S.spacing (D.toDomSeq.sc x) / S.spacing m) ^ 5 * Real.exp (-(δ * d)) * b₂ := by
  classical
  have hL := K.one_lt_L
  have hL₀ : (1 : ℝ) < L := by exact_mod_cast hL
  have hR₂ := K.twentyOne_mul_le_R₂
  have hB₃ := K.B₃_pos
  obtain ⟨Qc, hQc⟩ := K.hasRestrictionComparison hG hr
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQc.exists_isComparisonMove (by omega)
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  replace hCA : 1 ≤ CA := by linarith only [hCA]
  have hδ₂ := Qc.δ₂_pos
  -- the threshold `ε₁` of the data
  obtain ⟨ε₁, hε₁, h₁, h₂, h₃, h₄, h₅, h₆⟩ : ∃ ε₁ > (0 : ℝ), ε₁ ≤ cA ∧ ε₁ ≤ Qc.ρ ∧ CA * ε₁ ≤ K.a₁v ∧ K.B₃ * (CA * ε₁) ≤ Qc.a₀ ∧ (L : ℝ) ^ 2 * (K.B₃ * ε₁) ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * (K.B₃ * ε₁)) ≤ Qc.εMax := by
    have hsmall : ∀ (a : ℝ) {b : ℝ}, 0 < b → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * ε ≤ b := fun a b hb =>
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul a).tendsto (0 : ℝ))).eventually_le_const hb
    obtain ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((hsmall 1 hcA).and ((hsmall 1 Qc.ρ_pos).and ((hsmall CA K.a₁v_pos).and
      ((hsmall (K.B₃ * CA) Qc.a₀_pos).and ((hsmall ((L : ℝ) ^ 2 * K.B₃) (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and (hsmall (2 * (L : ℝ) ^ 2 * K.B₃) Qc.εMax_pos))))))).exists
    rw [one_mul] at h₁ h₂
    exact ⟨ε, h₀, h₁, h₂, h₃, by rwa [← mul_assoc], by rwa [← mul_assoc], by rwa [← mul_assoc, ← mul_assoc]⟩
  refine ⟨ε₁, L ^ 8 * C, Qc.δ₂ / 4, hε₁, by positivity, by positivity, fun Kd ↦ ?_⟩
  -- the block size
  have hpow : Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hL₀
  have hstar : ∀ᶠ eMc in atTop, K.εStar Kd eMc ≤ ε₁ := by
    have : Tendsto (fun m : ℕ ↦ K.εStar Kd m) atTop (nhds 0) := tendsto_const_nhds.div_atTop ((hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 40)).atTop_mul_const Kd.Cd'_pos)
    exact this.eventually_le_const hε₁
  filter_upwards [hstar, hpow.eventually_ge_atTop ϱ, hpow.eventually_ge_atTop (8 * Real.log L / (Qc.δ₂ / 4))] with eMc hε hϱ hlog
  intro S e he R _ D heM₁ W V₁ V₂ U₁ U₂ B S₂ b₂ hX hbε
  obtain rfl : S.L = L := hX.fits.L_eq
  have hb₂ := hX.b₂_nonneg
  have hCA₀ : 0 ≤ CA := zero_le_one.trans hCA
  have hε₀ := (K.εStar_pos Kd eMc).le
  have hεa : K.εStar Kd eMc ≤ K.a₁v := (hε.trans (le_mul_of_one_le_left hε₁.le hCA)).trans h₃
  have hM := hK.minimiserHyp hX.fits W
  have hRM := hX.fits.two_mul_L_le
  -- the representatives in the axial gauge
  obtain ⟨u₁, hu₁, hax₁⟩ := hM.containsΩOneBonds.exists_isAxialGaugeOn_gauge (𝔱 := TransportRule.mean S hr hG) (hr := hr) V₁ U₁
  obtain ⟨u₂, hu₂, hax₂⟩ := hM.containsΩOneBonds.exists_isAxialGaugeOn_gauge (𝔱 := TransportRule.mean S hr hG) (hr := hr) V₂ U₂
  -- the function `B`, taken `0` off the bonds of `S₂` in the layers
  let P : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Prop := fun j b ↦ (∃ hj, b ∈ D.layerBonds j hj) ∧ b ∈ S₂ j
  obtain ⟨B', hB'⟩ : ∃ B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG, B' = fun j b ↦ if P j b then B j b else 0 := ⟨_, rfl⟩
  have hBon : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, B' j b = B j b := fun j hj b hb ↦ by
    rw [hB']
    by_cases hS : b ∈ S₂ j
    · exact ite_eq_left ⟨⟨hj, hb⟩, hS⟩
    · refine (ite_eq_right fun h => hS h.2).trans ?_
      have h0 := norm_le_zero_iff.1 (hX.norm_le_of_notMem j hj b hb hS)
      exact (LieSpace.val_injective (h0.trans (map_zero _).symm)).symm
  have hBne : ∀ j b, B' j b ≠ 0 → P j b := fun j b h => by
    by_contra hP
    exact h (by rw [hB']; exact ite_eq_right hP)
  have hBle : ∀ j b, ‖LieSpace.val (B' j b)‖ ≤ b₂ := fun j b ↦ by
    by_cases hb : B' j b = 0
    · rw [hb, map_zero, norm_zero]
      exact hb₂
    · obtain ⟨⟨hj, hb⟩, hS⟩ := hBne j b hb
      rw [hBon j hj b hb]
      exact hX.norm_le_of_mem j hj b hb hS
  have hV : V₂.EqOnLayers D W.sites (Data.expMul hG B' V₁) := ⟨fun j hj b hb h₁ h₂ ↦ by rw [hX.eqOnLayers.layer j hj b hb h₁ h₂, Data.expMul_apply, Data.expMul_apply, hBon j hj b hb]⟩
  have hreg : IsRegularData hr D W.sites V₂ (CA * ε₁) :=
    (hV.isRegularData_iff hRM (W.hasCollar hX.fits.two_le_R₂_mul)).2 (hA rfl D hRM W (one_le_two.trans K.two_le_eM₁) (by omega) hε₁.le h₁ (hX.isRegularData.mono hε) B' fun j _ b _ _ _ ↦ (hBle j b).trans hbε)
  -- the critical configurations are an orbit
  have hcrit : ∀ {V : Data G S} {U : SupportField G W.sites} {u : GaugeTransform G.carrier S.size}, IsRegularData hr D W.sites V K.a₁v → u ∈ D.detGauges G → IsCritical hr D W.sites hG K.a₀v V U →
      IsCritical hr D W.sites hG K.a₀v V (U.gauge ⇑u) := fun {V U u} hVr hu hU => by
    obtain ⟨U₀, -, -, horb⟩ := hM.minimalOrbit.criticalOrbit V K.a₁v K.a₁v_pos.le le_rfl hVr
    have hU' : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
    obtain ⟨g, hg, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU'
    have h1 : (U₀.gauge ⇑g).gauge ⇑u ∈ MulAction.orbit (D.detGauges G) U₀ := DomainSeq.mem_orbit_detGauges_iff.2 ⟨u * g, mul_mem hu hg, by rw [SupportField.gauge_gauge]; rfl⟩
    rw [← horb] at h1
    exact h1
  have hU₁c := hcrit (hX.isRegularData.mono hεa) hu₁ hX.isCritical_left
  have hU₂c := hcrit (hreg.mono h₃) hu₂ hX.isCritical_right
  -- the move of `U₁`
  have hU₁ : U₁.gauge ⇑u₁ = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁ :=
    eq_axialMinimiser_of_isCritical hRM hM.containsLayerBlocks hM.containsΩOneBonds hM.minimalOrbit K.a₁v_pos.le (hX.isRegularData.mono hεa) hU₁c hax₁
  have hBε : K.B₃ * K.εStar Kd eMc ≤ K.B₃ * ε₁ := mul_le_mul_of_nonneg_left hε hB₃.le
  have hLsq : (0 : ℝ) < (S.L : ℝ) ^ 2 := by positivity
  have hBε' := mul_le_mul_of_nonneg_left hBε hLsq.le
  have hset := hK.isComparisonSetting_axialMinimiser hX.fits hX.fits W W (fun _ ↦ subset_rfl) subset_rfl (TransportRule.mean S hr hG) (Q := Qc) hε₀ hεa
    (hBε.trans ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₁.le hCA) hB₃.le).trans h₄)) (hBε'.trans h₅) ((mul_le_mul_of_nonneg_left hBε' zero_le_two).trans h₆) hX.isRegularData
  rw [← hU₁] at hset
  have hblock : (S.L : ℝ) ^ eMc ≤ ((R * S.L ^ e : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right S.L_pos hX.eMc_le).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R)))
  obtain ⟨H, hH, w, hmove⟩ := hcomp D hX.fits heM₁ W (hϱ.trans hblock) hset fun j b ↦ (hBle j b).trans (hbε.trans h₂)
  refine ⟨⇑u₁, ⇑u₂, w, H, hH, hK.eq_restrict_spacingMove hX.fits W hmove hU₁c.1.2 hax₁ hU₂c hax₂ hV (by positivity) h₃ h₄ hreg, fun m x d hm hd ↦ ?_⟩
  refine hmove.size_le_of_rowPathsMeet (by positivity) (by linarith only []) ?_ (fun j hj b hb hB => hm j hj b hb (hBne j b hB).2) (fun j hj b hb hB => hd j hj b hb (hBne j b hB).2) hBle
  rw [div_le_iff₀' (by positivity)] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left hblock (by positivity))

end CoreLean.WilsonLoop.MinimiserConstants

end
