module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.FlowRealStep
public import CoreLean.WilsonLoop.Core.LinkEstimates
public import CoreLean.WilsonLoop.Core.LinkHolomorphy
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock

/-!
# The objects of a link at real data

If `W₀` is a gauge field and `𝔄`, `𝒜°`, `𝐇`, and `E°` have their values in `𝔤`, then the form `𝒜` and the function `E` of `lem:chain-link` have their values in `𝔤`, and `υ` has its values in `G`.  The moves of `W₀` which occur are gauge fields with small plaquettes, so that their averages and the
transformation of the gauged move are in `G`; and `E`, which is in `𝔤^c` and small, is in `𝔤` because `e^{iE}` is in `G`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_gField_of_isBaseRep`: a move of a base with values in `G` as a gauge field with small plaquettes.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_link_mem_lie`: **the values of `𝒜`, `E`, and `υ`**.

## References

* Core `lem:chain-link`, the last statement.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A move of a base with values in `G` is a gauge field with small plaquettes** (Core, `cor:moved-plaquette`, for the configurations of `lem:chain-link`): the plaquettes in `Y ∩ Ω_i` are at most `(t + 20(τ + m))(a₀/a_i)²`. -/
theorem exists_gField_of_isBaseRep [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {βd t τ m : ℝ} {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U) (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτm : τ + m ≤ 1 / 1024)
    {C y : Form1 N S.size} {W : Config N S.size} (hB : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig C W) (hW : ∀ b ∈ bondsIn 𝔖.X, W b.1 b.2 ∈ G.carrier) (hy : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lie)
    (hyn : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt z) z ≤ m) :
    ∃ V : GField G S.size, EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y W) V.toConfig ∧
      ∀ i ≤ S.k, ∀ q ∈ plaquettesIn (𝔖.Y ∩ 𝔖.D.Ω i), (plaqDev V q : ℝ) ≤ (t + 20 * (τ + m)) * (S.spacing 0 / S.spacing i) ^ 2 := by
  classical
  have hmem (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : expMul (S.spacing 0 : ℂ) y W b.1 b.2 ∈ G.carrier := by
    have h₁ : expU (Complex.I • ((S.spacing 0 : ℝ) • y b.1 b.2)) ∈ G.carrier := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hy b hb) (S.spacing 0))
    have h₂ : Complex.I • ((S.spacing 0 : ℝ) • y b.1 b.2) = (Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2 := by rw [← Complex.coe_smul, smul_smul]
    rw [h₂] at h₁
    exact G.carrier.mul_mem h₁ (hW b hb)
  obtain ⟨V, hV⟩ : ∃ V : GField G S.size, V = fun μ x ↦ if h : (μ, x) ∈ bondsIn 𝔖.X then ⟨expMul (S.spacing 0 : ℂ) y W μ x, hmem (μ, x) h⟩ else 1 := ⟨_, rfl⟩
  have heq : EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y W) V.toConfig := fun b hb ↦ by
    have h₁ : V b.1 b.2 = ⟨expMul (S.spacing 0 : ℂ) y W b.1 b.2, hmem b hb⟩ := by rw [hV]; exact dite_eq_left hb
    rw [GField.toConfig_apply, h₁]
  refine ⟨V, heq, fun i hi q hq ↦ ?_⟩
  have hq' : plaqCorners q.1 q.2.1 q.2.2 ⊆ 𝔖.Y ∩ 𝔖.D.Ω i := (mem_plaquettesIn.1 hq).2
  have hqX : plaqCorners q.1 q.2.1 q.2.2 ⊆ 𝔖.X := (hq'.trans Finset.inter_subset_left).trans 𝔖.Y_subset_X
  have hp := plaqDev_extend_le_of_mem_regularFields 𝔖.D hG ht hU.mem_regularFields 1 hi (Finset.subset_inter hqX (hq'.trans Finset.inter_subset_right))
  rw [coe_plaqDev] at hp
  rw [coe_plaqDev, ← plaq_congr_of_bondsIn (heq.mono hqX) subset_rfl]
  exact hB.hs_plaq_expMul_sub_one_le (U.extend 1).isGField_toConfig ht htN hτm hq' hp (hyn q.1 (Finset.mem_inter.1 (hq' (mem_plaqCorners_self q.1 q.2.1 q.2.2))).1)

/-- **The values of the objects of a link at real data** (Core, `lem:chain-link`, the last statement): there is `ρ > 0`, depending on `G` and `L` only, such that, for a gauge field `W₀` and forms and a function `E°` with values in `𝔤`, the values of `𝒜` and `E` are in `𝔤` and those of `υ` are in `G`, if the
hypotheses of the lemma hold with a constant `ϑ`, `e^{8δL²}ϑ ≤ ρ`, and `n_𝒜 ≤ ρ`. -/
theorem exists_link_mem_lie [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e → 2 * S.L ≤ R' * S.L ^ e' →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}, 𝔖.IsLinkGeometry M₁ n Y₀ → 𝔖.IsBoundaryCutoff M₁ n Y₀ χ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) → (∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y) →
      ∀ {ν : FlowNumbers}, 0 ≤ ν.rate → ∀ {t τ₀ ϑ : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ϑ → τ₀ ≤ ϑ → Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) * ϑ ≤ ρ →
      ∀ {J : LinkArgument N S}, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ J → (∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (linkMove χ J) z ≤ ρ) →
        (∀ b ∈ bondsIn 𝔖.X, J.config b.1 b.2 ∈ G.carrier) → (∀ b ∈ bondsIn 𝔖.X, J.fluctuation b.1 b.2 ∈ G.lie ∧ J.inner b.1 b.2 ∈ G.lie ∧ J.outer b.1 b.2 ∈ G.lie) →
        (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → J.exponent i b.1 b.2 ∈ G.lie) →
        (∀ b ∈ bondsIn 𝔖.X, linkMove χ J b.1 b.2 ∈ G.lie) ∧ (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → 𝔖.linkExponent n Y₀ χ J i b.1 b.2 ∈ G.lie) ∧
          ∀ x ∈ 𝔖.Y, 𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq x) ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, one_pos, fun {S} {_ _ _ _ _ _} _ _ {_} hS ↦ absurd S.three_le_L (by omega)⟩
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  have hN₀ : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  obtain ⟨c₁, hc₁, hfield⟩ := exists_fieldAverage_eq_complexAverage (N := N) (G := G) hr hL
  obtain ⟨ρ₂, C₂, hρ₂, hρ₂', hC₂, hE⟩ := exists_linkExponent_bound (N := N) (G := G) hr hG L
  obtain ⟨ρ₃, hρ₃, hυ⟩ := DomainSeq.exists_moveGauge_mem_of_mem_sites G L
  obtain ⟨ρ, hρ, r₀, r₁, r₂, r₃, r₄, r₅⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16384 ∧ (L : ℝ) ^ 2 * (101 * ρ) ≤ c₁ ∧ ρ ≤ ρ₂ ∧ 101 * ρ ≤ ρ₃ ∧ (1 + C₂) * ρ ≤ 1 / 4 ∧ √N * ρ ≤ 1 / 512 := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min (min (1 / 16384) (c₁ / ((L : ℝ) ^ 2 * 101))) (min ρ₂ (ρ₃ / 101))) (min (1 / (4 * (1 + C₂))) (1 / (512 * √N))) := ⟨_, rfl⟩
    have hρ₀ : 0 < ρ := by rw [hρ]; positivity
    have h := hρ.le
    simp only [le_min_iff] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆⟩ := h
    rw [le_div_iff₀ (by positivity)] at h₂ h₄ h₅ h₆
    exact ⟨ρ, hρ₀, h₁, by linarith only [h₂], h₃, by linarith only [h₄], by linarith only [h₅], by linarith only [h₆]⟩
  refine ⟨ρ, hρ, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL h11 hmT hRM hRM₁ M₁ n Y₀ χ hgeo hχ hΩ hX hbc ν hδ t τ₀ ϑ U Z hU ht htϑ hτ hϑ J hJ h𝒜 hconf hforms hexp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hκ₁ : 1 ≤ κ := by rw [hκ, Real.one_le_exp_iff]; positivity
  rw [← hκ] at hϑ
  have hϑ₀ : 0 ≤ ϑ := ht.trans htϑ
  have hϑρ : ϑ ≤ ρ := (le_mul_of_one_le_left hϑ₀ hκ₁).trans hϑ
  have hκϑ : 0 ≤ κ * ϑ := mul_nonneg (zero_le_one.trans hκ₁) hϑ₀
  have hlog := Real.log_two_gt_d9
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hhalf : S.blockRadius = (L - 1) / 2 := by rw [← hSL]; rfl
  have hIn := hJ.isLinkInput hU
  have htN : √N * t ≤ 1 / 512 := (mul_le_mul_of_nonneg_left (htϑ.trans hϑρ) hN₀.le).trans r₅
  have hout (w : Site S.size) (hw : w ∈ 𝔖.boundarySites n Y₀) : unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ κ * ϑ := by
    have k₁ := hJ.unitNorm_outer_le hδ hRM₁ hw
    rwa [hSL, ← hκ] at k₁
  have hsm (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖J.inner d.1 d.2‖ ≤ ϑ ∧ S.spacing 0 * ‖J.fluctuation d.1 d.2‖ ≤ ϑ ∧
      S.spacing 0 * (‖(χ d.2 : ℂ) • J.outer d.1 d.2‖ + ‖J.inner d.1 d.2‖ + ‖J.fluctuation d.1 d.2‖) ≤ ϑ := by
    have k₀ := hIn.norm_le d hd
    have k₂ := mul_nonneg ha₀.le (norm_nonneg (J.fluctuation d.1 d.2))
    have k₃ := mul_nonneg ha₀.le (norm_nonneg (J.inner d.1 d.2))
    have k₄ := mul_nonneg ha₀.le (norm_nonneg (J.outer d.1 d.2))
    have k₅ := mul_le_mul_of_nonneg_left (norm_cutoff_smul_le (hχ.mem_Icc d.2 (mem_bondsIn.1 hd).1) (J.outer d.1 d.2)) ha₀.le
    rw [mul_add, mul_add] at k₀
    refine ⟨by linarith only [k₀, k₂, k₃, k₄], by linarith only [k₀, k₂, k₃, k₄], ?_⟩
    rw [mul_add, mul_add]
    linarith only [k₀, k₂, k₃, k₄, k₅]
  have h𝒜mem (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : linkMove χ J b.1 b.2 ∈ G.lie :=
    linkMove_mem_lie hG (hforms b hb).2.2 (hforms b hb).2.1 (hforms b hb).1 ((hsm b hb).2.2.trans (by linarith only [hϑρ, r₀]))
  -- the values of `υ`
  have hυmem (z : Site S.size) (hz : z ∈ 𝔖.Y) : 𝔖.linkDataFactor n Y₀ J z ∈ G.carrier := by
    by_cases hend : ∃ (i : ℕ) (hi : i ≤ S.k), ∃ b ∈ 𝔖.boundaryBonds n Y₀ i hi, (S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z
    swap
    · have h₁ : 𝔖.linkDataFactor n Y₀ J z = 1 := ite_eq_right hend
      rw [h₁]; exact one_mem _
    have h₁ : 𝔖.linkDataFactor n Y₀ J z = 𝔖.D.moveGauge J.outer J.before z := ite_eq_left hend
    rw [h₁]
    obtain ⟨i, hi, b, hb, hbz⟩ := hend
    have hblock := hgeo.block_subset i hi b hb z hz hbz
    obtain ⟨T, hT⟩ : ∃ T : Finset (Site S.size), T = (S.cells (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z)).sites ((S.cells (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z)).cubeOf z) := ⟨_, rfl⟩
    have hTb (w : Site S.size) (hw : w ∈ T) : bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq z ∧ 𝔖.D.toDomSeq.sc w = 𝔖.D.toDomSeq.sc z := by rw [hT] at hw; exact bc_eq_of_mem_sites hw
    have hTY : T ⊆ 𝔖.Y := fun w hw ↦ (hblock w (hTb w hw).1).1
    have hTΩ : T ⊆ 𝔖.D.Ω (𝔖.D.toDomSeq.sc z) := fun w hw ↦ by rw [← (hTb w hw).2]; exact 𝔖.D.toDomSeq.mem_sc w
    obtain ⟨V, hV, hVp⟩ := exists_gField_of_isBaseRep (𝔖 := 𝔖) (hG := hG) (τ := τ₀) (m := ϑ) hU ht htN (by linarith only [hτ, hϑρ, r₀]) (C := J.form) (y := J.fluctuation) (W := J.config) hIn.isBaseRep hconf (fun d hd ↦ (hforms d hd).1) hIn.fluctuation_le
    have hVT : EqOnBondsIn T J.before V.toConfig := hV.mono (hTY.trans 𝔖.Y_subset_X)
    have h₂ : 𝔖.D.moveGauge J.outer J.before z = 𝔖.D.moveGauge J.outer V.toConfig z :=
      DomainSeq.moveGauge_congr_of_sites (hj := 𝔖.D.toDomSeq.sc_le z) (CubeGrid.mem_sites.2 rfl) rfl (by rw [← hT]; exact hVT)
    rw [h₂]
    refine hυ hSL 𝔖.D V J.outer (101 * ρ) (by linarith only [hρ]) r₃ (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z) _ z (CubeGrid.mem_sites.2 rfl) rfl (fun q hq ↦ ?_) fun d hd ↦ ?_
    · rw [← hT] at hq
      exact (hVp _ (𝔖.D.toDomSeq.sc_le z) q (plaquettesIn_mono (Finset.subset_inter hTY hTΩ) hq)).trans (mul_le_mul_of_nonneg_right (by linarith only [htϑ, hτ, hϑρ, hρ]) (sq_nonneg _))
    · rw [← hT] at hd
      have hdT := (mem_bondsIn.1 hd).1
      refine ⟨(hforms d (bondsIn_mono (hTY.trans 𝔖.Y_subset_X) hd)).2.2, ?_⟩
      have k₁ := hout d.2 (Finset.mem_inter.2 ⟨𝔖.Y_subset_plusSites (hTY hdT), (hblock d.2 (hTb d.2 hdT).1).2⟩)
      have k₂ : S.spacing (𝔖.D.toDomSeq.sc z) = 𝔖.D.spacingAt d.2 := by rw [← (hTb d.2 hdT).2]; rfl
      rw [k₂]
      exact ((mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (𝔖.D.spacingAt_pos d.2).le d.1).trans k₁).trans (by linarith only [hϑ, r₃, hρ])
  refine ⟨h𝒜mem, fun i hi b hb hbY ↦ ?_, fun x hx ↦ hυmem _ (hbc x hx)⟩
  have hends := Scales.mem_bondsWithin.1 hbY
  have hEs : ‖J.exponent i b.1 b.2‖ ≤ ϑ := by
    obtain ⟨s₁, s₂, hs₁₂, h₁, -, h₂⟩ := hJ.exists_le
    have k₀ := h₁ _ hends.1
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer ((S.cells i hi).centre b.2) := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation ((S.cells i hi).centre b.2) := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner ((S.cells i hi).centre b.2) := weightedUnitNorm_nonneg
    have k₆ := h₂ i hi b hb hbY
    linarith only [k₀, k₃, k₄, k₅, k₆, hs₁₂]
  by_cases hbS : b ∈ S.bondsMeeting i hi (𝔖.boundarySites n Y₀)
  swap
  · rw [(hgeo.transform_eq_of_notMem_bondsMeeting hχ hIn (by linarith only [hϑρ, r₀]) hb hbY hbS (hEs.trans_lt (by linarith only [hϑρ, r₀, hlog]))).2]
    exact hexp i hi b hb hbY
  by_cases hbD : b ∈ 𝔖.D.layerBonds i hi
  swap
  · rw [(hgeo.transform_eq_of_mem_boundaryBonds hχ hIn (by linarith only [hϑρ, r₀]) (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hb, hbD⟩, hbS⟩) hbY).2]
    exact (G.lieSubmodule hG).zero_mem
  have hbB : b ∉ 𝔖.boundaryBonds n Y₀ i hi := fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).1).2 hbD
  have hcY : S.bondCells hi b ⊆ 𝔖.Y := hgeo.cells_subset i hi b hb hbY
  have hcX : S.bondCells hi b ⊆ 𝔖.X := hcY.trans 𝔖.Y_subset_X
  have hmeet : b ∈ S.bondsMeeting i hi (𝔖.D.Ω i) := by
    rw [DomainSeq.layerBonds_eq_sdiff] at hbD
    exact (Finset.mem_sdiff.1 hbD).1
  have hcΩ : S.bondCells hi b ⊆ 𝔖.D.Ω (i - 1) := 𝔖.D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hmeet
  have hratio : (S.spacing 0 / S.spacing (i - 1)) ^ 2 ≤ (L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by
    have hai : S.spacing i ≤ L * S.spacing (i - 1) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · exact le_mul_of_one_le_left ha₀.le hL₁
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, S.spacing_succ, hSL]
    have h₁ : S.spacing 0 / S.spacing (i - 1) ≤ L * (S.spacing 0 / S.spacing i) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (S.spacing_pos _) (S.spacing_pos _)]
      have h₂ := mul_le_mul_of_nonneg_left hai ha₀.le
      linarith only [h₂]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg ha₀.le (S.spacing_pos _).le) h₁ 2
  -- the average of a move of the base
  have hav (y : Form1 N S.size) (m : ℝ) (hm : m ≤ 4 * ρ) (hy : ∀ d ∈ bondsIn 𝔖.X, y d.1 d.2 ∈ G.lie) (hyn : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt z) z ≤ m) :
      S.complexAverage i hi (expMul (S.spacing 0 : ℂ) y J.config) b.1 b.2 ∈ G.carrier := by
    obtain ⟨V, hV, hVp⟩ := exists_gField_of_isBaseRep (𝔖 := 𝔖) (hG := hG) (τ := τ₀) (m := m) hU ht htN (by linarith only [hτ, hϑρ, r₀, hm]) (C := J.form) (y := y) (W := J.config) hIn.isBaseRep hconf hy hyn
    rw [Scales.complexAverage_congr (hV.mono hcX), ← hfield hhalf (hn := hi) (U := V) (b := b) (α := (L : ℝ) ^ 2 * (101 * ρ)) (by positivity) r₁ ((Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn (by positivity)).2 fun q hq ↦ ?_)]
    · exact Subtype.prop _
    refine (hVp (i - 1) ((Nat.sub_le i 1).trans hi) q (plaquettesIn_mono (Finset.subset_inter hcY hcΩ) hq)).trans ?_
    have h₁ : t + 20 * (τ₀ + m) ≤ 101 * ρ := by linarith only [htϑ, hτ, hϑρ, hm]
    exact (mul_le_mul h₁ hratio (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hM : S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 ∈ G.carrier := by
    rw [Scales.complexAverages_of_le _ hi]
    exact hav (linkMove χ J) ρ (by linarith only [hρ]) h𝒜mem fun z hz ↦ (unitNorm_le_weightedUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (U := (U.extend 1).toConfig) (A := linkMove χ J) hz).trans (h𝒜 z hz)
  have hM' : S.complexAverages (expMul (S.spacing 0 : ℂ) J.inner J.before) i b.1 b.2 ∈ G.carrier := by
    have h₁ : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) J.inner J.before) (expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) J.inner J.fluctuation) J.config) := fun d hd ↦ by
      have hdX := bondsIn_mono hcX hd
      have h₂ := expU_movedForm (A := J.inner) (A' := J.fluctuation) (μ := d.1) (x := d.2) ((hsm d hdX).1.trans_lt (by linarith only [hϑρ, r₀])) ((hsm d hdX).2.1.trans_lt (by linarith only [hϑρ, r₀]))
      change expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner d.1 d.2) * (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation d.1 d.2) * J.config d.1 d.2) =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) J.inner J.fluctuation d.1 d.2) * J.config d.1 d.2
      rw [h₂, mul_assoc]
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr h₁]
    refine hav (movedForm (S.spacing 0) J.inner J.fluctuation) (4 * ϑ) (by linarith only [hϑρ]) (fun d hd ↦ movedForm_mem_lie hG ha₀ (hforms d hd).2.1 (hforms d hd).1 (by linarith only [(hsm d hd).1, (hsm d hd).2.1, hϑρ, r₀])) fun z hz ↦ ?_
    have k₁ := hIn.inner_le z hz
    have k₂ := hIn.fluctuation_le z hz
    exact (unitNorm_movedForm_le (a := 𝔖.D.spacingAt z) (U.extend 1).isGField_toConfig (S.spacing_monotone (Nat.zero_le _)) (k₁.trans (by linarith only [hϑρ, r₀])) (k₂.trans (by linarith only [hϑρ, r₀]))).trans (by linarith only [k₁, k₂])
  obtain ⟨hmem, hn, heq⟩ := hE (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hχ hΩ hX hIn ht ((htϑ.trans hϑρ).trans r₂) (hϑρ.trans r₂) ((hτ.trans hϑρ).trans r₂) hκϑ (hϑ.trans r₂) hb hbD hbY (hJ.exponent_mem i hi b hb hbY) ((hEs.trans hϑρ).trans r₂) fun w hw _ ↦ hout w hw
  have hT : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 ∈ G.carrier := by
    rw [linkData_transform_apply hi, linkData, ComplexData.piecewise_apply_of_notMem hi hbB]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hυmem _ hends.1)) (G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hexp i hi b hb hbY)) hM')) (hυmem _ hends.2)
  refine GaugeGroup.mem_lie_of_expU_mem_unitaryGroup hmem ?_ (G.unitary _ ?_)
  · have k₂ := mul_le_mul_of_nonneg_left hϑ hC₂.le
    linarith only [hn, hEs, k₂, hϑρ, r₄, hlog]
  · rw [eq_mul_inv_of_mul_eq heq.symm]
    exact G.carrier.mul_mem hT (G.carrier.inv_mem hM)

end CoreLean.WilsonLoop.LocalisedSetting

end

end
