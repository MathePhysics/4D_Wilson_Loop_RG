module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# The minimiser is continuous in the data — `thm:background-field`(iii)

The Core (`BALABAN_CORE.tex`, `thm:background-field`(iii)) parametrises the minimiser near regular data: for data `V₀` regular with `ε₁`, `C'_d ε₁ ≤ a^v_1`, with minimiser `U₀`, the minimiser for the
moved data `e^{iB} V₀` is `(e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}`, holomorphic in `B`, and in the axial gauge for the mean transports. This file states the consequence which the case of a step of
`thm:fluctuation-coordinates` reads: the minimiser in the axial gauge of the mean transports is a continuous function of the data which are regular with a small constant, on every support of every
sequence which fits the numbers of `thm:minimiser`, if `M₁` and `R₂` are large.

The proof is the comparison of two minimisers (`DomainSeq.exists_comparison_fieldAverage`, at the order zero and without a distance): the two fields differ at every bond by at most a constant times the
largest difference of the data. `Core/AxialMinimiserContinuity.lean` proves it without a condition on `M₁` and `R₂`.
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The minimiser in the axial gauge is continuous in the data** (Core, `thm:background-field`(iii), on supports): for a connected `G` there are bounds `e₀`, `R₀` such that at numbers `K` at which
`thm:minimiser` holds, with `M₁ ≥ L^{e₀}` and `R₂ ≥ R₀`, there is a number `c > 0` such that on every support of every sequence of domains which fits `K`, the minimiser in the axial gauge of the mean
transports is continuous on the data which are regular with the constant `c`. -/
theorem exists_continuousOn_axialMinimiser [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v) {V | IsRegularData hr D W.sites V c} := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, hδ, hC, Hcmp⟩ := DomainSeq.exists_comparison_fieldAverage hG hr L 2
  refine ⟨m₁ + Q, R₂ + 1, fun K hK hKe hKR => ⟨min K.a₁v (a₀ / K.B₃), lt_min K.a₁v_pos (div_pos ha₀ K.B₃_pos), ?_⟩⟩
  intro S e he R _ D hD heM₁ W
  obtain rfl := hD.L_eq
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR21 := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hLe : S.L ≤ S.L ^ K.eM₁ := Nat.le_self_pow (by omega) _
  have hRM : 4 * S.L ≤ R * S.L ^ e := (Nat.mul_le_mul (by omega) hLe).trans hD.R₂_mul_le
  have hRM2 : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRM
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ := hK D hD heM₁ W
  have hB0 := K.B₃_pos
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 K.a₁v_pos
    linarith only [h1, h2]
  have hWL := W.containsLayerBlocks hRM2 hR2
  have hWO := W.containsΩOneBonds (by omega : 0 < K.R₂)
  set c := min K.a₁v (a₀ / K.B₃) with hc
  have hc0 : 0 < c := lt_min K.a₁v_pos (div_pos ha₀ hB0)
  have hc1 : c ≤ K.a₁v := min_le_left _ _
  have hBc : K.B₃ * c ≤ a₀ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le).trans_eq (mul_div_cancel₀ _ hB0.ne')
  -- the minimiser for regular data
  have hMin : ∀ {V : Data G S}, IsRegularData hr D W.sites V c →
      IsCritical hr D W.sites hG K.a₀v V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) ∧
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V ∈ regularFields D W.sites hG a₀ ∧
      D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) := fun {V} hV => by
    obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG) hRM2 hWL hWO hO K.a₁v_pos.le (hV.mono hc1)
    have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM2 hWL hWO hO hc0.le hc1 hV
    exact ⟨hmin.isCritical hRM (W.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
      (regularFields_mono (mul_le_mul_of_nonneg_left hc1 hB0.le) hreg), regularFields_mono hBc hreg, hax⟩
  intro V₀ hV₀
  obtain ⟨hc₀, hr₀, hx₀⟩ := hMin hV₀
  refine continuousWithinAt_pi.2 fun ⟨⟨μ, x₀⟩, hb⟩ => ?_
  refine ((Matrix.isEmbedding_units_val (n := Fin N) (R := ℂ)).isInducing.comp Topology.IsInducing.subtypeVal).continuousWithinAt_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨β, hβ, hβ1, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ β₀ ∧ C * β < ε :=
    ⟨min β₀ (ε / (2 * C)), lt_min hβ₀ (by positivity), min_le_left _ _, by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).1 (min_le_right β₀ (ε / (2 * C)))
      linarith only [h, hε]⟩
  have hnear : ∀ᶠ V in 𝓝[{V : Data G S | IsRegularData hr D W.sites V c}] V₀, ∀ i ∈ Set.Iic S.k, ∀ b : Fin 4 × Site (S.cellNum i),
      ‖((V₀ i b.1 b.2 : GLN) : Mat) - (V i b.1 b.2 : GLN)‖ ≤ β := by
    refine (eventually_all_finite (Set.finite_Iic S.k)).2 fun i _ => eventually_all.2 fun b => mem_nhdsWithin_of_mem_nhds ?_
    have h1 : Continuous fun V : Data G S => ((V i b.1 b.2 : GLN) : Mat) :=
      (Matrix.isEmbedding_units_val (n := Fin N) (R := ℂ)).isInducing.continuous.comp (continuous_subtype_val.comp ((continuous_apply b.2).comp ((continuous_apply b.1).comp (continuous_apply i))))
    filter_upwards [Metric.tendsto_nhds.1 (h1.tendsto V₀) β hβ] with V hV
    rw [← norm_neg, neg_sub, ← dist_eq_norm]
    exact hV.le
  filter_upwards [hnear, self_mem_nhdsWithin] with V hV hVs
  obtain ⟨hc₁, hr₁, hx₁⟩ := hMin hVs
  have hbW := mem_bondsIn.1 hb
  have hcells : ∀ x ∈ S.bondCells (Nat.zero_le S.k) (μ, x₀.cast S.cellNum_zero.symm), x ∈ W.sites := fun x hx => by
    rcases Scales.mem_bondCells.1 hx with h | h
    · rw [← S.centre_cubeOf_zero x, h]
      exact (S.centre_cells_zero_cast x₀).symm ▸ hbW.1
    · rw [← S.centre_cubeOf_zero x, h]
      exact (S.centre_cells_zero_cast_add_unit x₀ μ).symm ▸ hbW.2
  have key := Hcmp rfl ((Nat.mul_le_mul_left 10 (hple (by omega : m₁ ≤ K.eM₁))).trans_lt hD.ten_mul_lt) D D ((by omega : m₁ ≤ K.eM₁).trans hD.eM₁_le) ((by omega : Q ≤ K.eM₁).trans hD.eM₁_le)
    ((by omega : R₂ ≤ K.R₂).trans (hD.le_reblock_R.trans (Nat.mul_le_mul_left _ (hple (by omega))))) hRM2 (fun _ => Subset.rfl)
    (W.supportCollar hR2) (W.mono (heM₁ := (by omega : m₁ ≤ K.eM₁).trans heM₁) (by omega) hKR) (Finset.Subset.refl _) hc₀ hr₀ hx₀ hc₁ hr₁ hx₁ hβ.le hβ1
    (fun i hi b hb h1 h2 => by rw [hc₀.1.2 i hi b hb h1 h2]; exact hV i hi b) (J := S.k) (D.Ω_eq_empty _ (Nat.lt_succ_self _)) (Nat.zero_le _) (μ, x₀.cast S.cellNum_zero.symm)
    (fun _ _ => Nat.zero_le _) (fun x hx z hz => ?_) 0 le_rfl (fun h => absurd h (lt_irrefl _))
  swap
  · have hz := CubeGrid.mem_sites.1 hz
    have hxs := Finset.mem_sdiff.1 (D.mem_sdiff_sc x)
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h0
    · have h1 := CubeGrid.dinf_le_side_sub_one hz
      have h2 : (S.cells _ (D.toDomSeq.sc_le x)).side = 1 := by
        change S.L ^ _ = 1
        rw [h0, pow_zero]
      rw [h2, Nat.sub_self, Nat.le_zero, dinf_eq_zero] at h1
      exact h1 ▸ hcells x hx
    · exact W.Ω_one_subset (D.Ω_anti h0 (D.isUnion_cells (D.toDomSeq.sc_le x) x hxs.1 (CubeGrid.mem_sites.2 hz)))
  rw [mul_zero, Real.exp_zero, one_mul, S.fieldAverage_zero_apply hr _ S.cellNum_zero, S.fieldAverage_zero_apply hr _ S.cellNum_zero] at key
  have hb1 : ((x₀.cast S.cellNum_zero.symm).cast S.cellNum_zero : Site S.size) = x₀ := Site.cast_symm_cast _ x₀
  dsimp only at key
  rw [hb1] at key
  set X := axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V ⟨(μ, x₀), hb⟩
  set Y := axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ ⟨(μ, x₀), hb⟩
  have hX₁ : SupportField.extend V.background (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) μ x₀ = X := SupportField.extend_of_mem _ _ hb
  have hY₁ : SupportField.extend V₀.background (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀) μ x₀ = Y := SupportField.extend_of_mem _ _ hb
  replace key : ‖((X * Y⁻¹ : G.carrier) : GLN).val - 1‖ ≤ C * β := by
    rw [← hX₁, ← hY₁]
    exact key
  have hY : ‖((Y : GLN) : Mat)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (G.unitary _ Y.2)).le
  have hXY : ((X : GLN) : Mat) - (Y : GLN) = (((X * Y⁻¹ : G.carrier) : GLN).val - 1) * (Y : GLN) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  change dist ((X : GLN) : Mat) (Y : GLN) < ε
  rw [dist_eq_norm, hXY]
  exact ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hY).trans key)).trans_lt hβ2

end MinimiserConstants

end WilsonLoop

end CoreLean

end
