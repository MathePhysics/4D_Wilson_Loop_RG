module

public import CoreLean.AxialBox
public import CoreLean.RegularOn
public import CoreLean.RetainedCloseTransports
public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.PrincipalConstraintAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic

/-!
# The constraint field of two complex moves of one set of data

Let `V₀` be data with values in `G`, whose plaquettes are small in the blocks of the ends of a bond, and let `V` and `V'` be complex moves of `V₀` there. Then the constraint field `𝖻(V, V')` at the bond lies in `𝔤ᶜ`, and it is at most a multiple of the sizes of the
moves and of the plaquettes (Core, `eq:third-constraint`, "The constraint field"). The transports of the blocks are compared in the axial gauge of `V₀`, in which all three configurations are close to `1`.

## Main statements

* `RetainedGauge.exists_trans_of_moves`: the transports of a move of a regular configuration in a block are close to those of a real gauge.
* `RetainedGauge.exists_principalConstraintFactor_of_ratios`: the factor at an end of a bond, for transports with ratios close to `1`.
* `RetainedGauge.exists_principalConstraintField_le_of_moves`: the constraint field.

## References

* Core, `def:constraint-field`, `eq:third-constraint`, `lem:moved-transports`, `lem:axial-box`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational MultiscaleAverages LatticePaths BlockPaths BlockHolonomies AxialReference RelativeAverage RetainedCloseTransports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The mean transports from the centre of a block are covariant** under every gauge transformation which is `1` at the centre: the exponents of the means do not change. -/
theorem _root_.CoreLean.RelativeAverage.trans_gauge_of_eq_one {n : ℕ} [NeZero n] (V : Config N n) {u : Site n → GLN} {y : Site n} (hu : u y = 1) (h : ℕ) (x : Pts h) : trans (V.gauge u) y h x = trans V y h x * (u (ofs y (offP h x)))⁻¹ := by
  have hAd (X : Mat) : Ad (1 : GLN) X = X := by simp [Ad]
  unfold RelativeAverage.trans
  rw [expsG_gauge, holG_gauge, hu, one_mul]
  simp only [hAd]
  exact (mul_assoc _ _ _).symm

/-- **The transports of the moves of a regular configuration in a block** (Core, `lem:axial-box`, `lem:moved-transports`(ii)): let `V₀` have values in `G` on the bonds of a block, with plaquettes at most `ε`. There are numbers `v` such that for every configuration `V = e^{iY}V₀` on these bonds, with
`‖Y‖ ≤ δ`, the transports of `V` from the centre of the block are `T̃v⁻¹` with `T̃` within `C(ε + δ)` of `1`, in `Gᶜ` if `Y` is in `𝔤ᶜ`, and holomorphic in a parameter if `V` is. -/
theorem exists_trans_of_moves (G : GaugeGroup N) [CompactSpace G.carrier] (h : ℕ) : ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ {n : ℕ} [NeZero n] {y : Site n} {V₀ : Config N n} {ε : ℝ}, 4 * h + 4 ≤ n → 0 ≤ ε → ε ≤ c →
    (∀ μ z, z ∈ block y h → z + unit n μ ∈ block y h → V₀ μ z ∈ G.carrier) → PlaqBoundHS V₀ (block y h) ε → ∃ v : Pts h → GLN, (∀ {V : Config N n} {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ μ z, z ∈ block y h → z + unit n μ ∈ block y h → ∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ V μ z = expU (Complex.I • Y) * V₀ μ z) →
      ∀ x : Pts h, trans V y h x * v x ∈ G.complexified ∧ ‖((trans V y h x * v x : GLN) : Mat) - 1‖ ≤ C * (ε + δ)) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : E → Config N n} {e₀ : E} {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ μ z, z ∈ block y h → z + unit n μ ∈ block y h → AnalyticAt ℂ (fun e ↦ (V e μ z : Mat)) e₀ ∧ ∃ Y, ‖Y‖ ≤ δ ∧ V e₀ μ z = expU (Complex.I • Y) * V₀ μ z) →
      ∀ x : Pts h, AnalyticAt ℂ (fun e ↦ ((trans (V e) y h x * v x : GLN) : Mat)) e₀ ∧ ‖((trans (V e₀) y h x * v x : GLN) : Mat) - 1‖ ≤ C * (ε + δ) := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨r, hr, hax⟩ := AxialBox.axial_box G G.isClosed_mats
  obtain ⟨c₁, hc₁, hnear⟩ := RelativeAverage.exists_trans_near_one G
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.pi / 2 * (Real.sqrt N * (4 * h)) := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (r / (Real.sqrt N * (4 * h) + 1)) (c₁ / (8 * (h + 1) * (K + 1)))) (min (1 / (131072 * (8 * (h + 1) * (K + 1)))) (1 / (8 * (K + 1)))) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hcl := hc.le
  simp only [le_min_iff] at hcl
  obtain ⟨⟨l₁, l₂⟩, l₃, l₅⟩ := hcl
  rw [le_div_iff₀ (by positivity)] at l₁ l₂ l₃ l₅
  refine ⟨c, hc₀, 2048 * (h + 1) * (4 * (K + 1)), by nlinarith only [hh, hK₀, mul_nonneg hh hK₀], ?_⟩
  intro n _ y V₀ ε hn hε hεc hV₀ hP
  have hBm {w : Site n} (hw : w ∈ block y h) : Bm y h w := by
    obtain ⟨m, hm, rfl⟩ := hw
    exact bm_ofs (by omega) hm
  have hblock {w : Site n} (hw : Bm y h w) : w ∈ block y h := ⟨rep y h w, hw, (StraightExtension.ofs_rep y h w).symm⟩
  -- the configuration of the block, continued by `1`
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Config N n, V₁ = fun μ z ↦ if z ∈ block y h ∧ z + unit n μ ∈ block y h then V₀ μ z else 1 := ⟨_, rfl⟩
  have hV₁b (μ : Fin 4) (z : Site n) (hz : z ∈ block y h) (hz' : z + unit n μ ∈ block y h) : V₁ μ z = V₀ μ z := by
    rw [hV₁]
    exact ite_eq_left ⟨hz, hz'⟩
  have hV₁G : LatticeKappa.IsGField G V₁ := fun μ z ↦ by
    rw [hV₁]
    dsimp only
    split_ifs with hz
    · exact hV₀ μ z hz.1 hz.2
    · exact G.carrier.one_mem
  have hP₁ : PlaqBoundHS V₁ (block y h) ε := fun μ ν x hx ↦ by
    rw [RetainedSmallField.plaq_congr_in (V := V₁) (W := V₀) (F := block y h) (fun μ x hx ↦ hV₁b μ x hx.1 hx.2) hx]
    exact hP μ ν x hx
  have hsm : Real.sqrt N * (4 * h) * ε ≤ r := by
    have h₁ : Real.sqrt N * (4 * h) * ε ≤ Real.sqrt N * (4 * h) * c := mul_le_mul_of_nonneg_left hεc (by positivity)
    linarith only [h₁, l₁, hc₀]
  obtain ⟨g₁, g₂, g₃, -⟩ := hax V₁ hV₁G y (loB h) (fun _ ↦ (h : ℤ)) (fun σ ↦ ⟨by simp [loB], by positivity⟩) (4 * h) ε (fun m hm ↦ by
    have h₁ (σ : Fin 4) : (m σ).natAbs ≤ h := by
      have h₂ := hm σ
      simp only [loB] at h₂
      omega
    exact_mod_cast (Finset.sum_le_sum fun σ _ ↦ h₁ σ).trans_eq (by simp)) hε hP₁ hsm
  obtain ⟨u, hu⟩ : ∃ u : Site n → GLN, u = fun z ↦ V₁.hol (stair y (rep y h z) [0, 1, 2, 3] 0) := ⟨_, rfl⟩
  have huG (z : Site n) : u z ∈ G.carrier := by rw [hu]; exact hV₁G.hol_mem _
  have huy : u y = 1 := by
    have h₁ : rep y h y = 0 := by
      have h₂ := AxialReference.rep_ofs y h (v := 0) (fun σ ↦ ⟨by rw [Pi.zero_apply]; omega, by rw [Pi.zero_apply]; omega⟩)
      rwa [LatticePaths.ofs_zero] at h₂
    rw [hu]
    dsimp only
    rw [h₁]
    exact g₂
  -- the bonds of the block in the axial gauge
  have haxb (μ : Fin 4) (z : Site n) (hz : z ∈ block y h) (hz' : z + unit n μ ∈ block y h) : ∃ A ∈ G.lie, u z * V₁ μ z * (u (z + unit n μ))⁻¹ = expU (Complex.I • A) ∧ ‖A‖ ≤ K * ε := by
    have h₁ : rep y h (z + unit n μ) = rep y h z + Pi.single μ 1 := StraightExtension.rep_succ hn (μ := μ) (Or.inl (hBm hz)) μ
    obtain ⟨A, hA, hA₁, hA₂⟩ := g₃ (rep y h z) μ (hBm hz) (h₁ ▸ hBm hz')
    refine ⟨A, hA, ?_, hA₂.trans_eq (by rw [hK]; ring)⟩
    rw [StraightExtension.ofs_rep, ← h₁] at hA₁
    rw [hu]
    exact hA₁
  have hunit (z : Site n) (X : Mat) : ‖Ad (u z) X‖ = ‖X‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ (huG z)) X
  -- a move of `V₀` in the axial gauge
  have hmove {V : Config N n} {δ : ℝ} (hδ : 0 ≤ δ) (hδc : δ ≤ c) {μ : Fin 4} {z : Site n} (hz : z ∈ block y h) (hz' : z + unit n μ ∈ block y h) {Y : Mat} (hY : ‖Y‖ ≤ δ) (hVY : V μ z = expU (Complex.I • Y) * V₀ μ z) :
      ∃ B ∈ G.lie, V.gauge u μ z = expU (Complex.I • Ad (u z) Y) * expU (Complex.I • B) ∧ ‖(V.gauge u μ z : Mat) - 1‖ ≤ 4 * (K + 1) * (ε + δ) := by
    obtain ⟨B, hB, hB₁, hB₂⟩ := haxb μ z hz hz'
    have e : V.gauge u μ z = expU (Complex.I • Ad (u z) Y) * expU (Complex.I • B) := by
      rw [← hB₁, ← Ad_smul, RelativeAverage.expU_Ad, hV₁b μ z hz hz']
      change u z * V μ z * (u (z + unit n μ))⁻¹ = _
      rw [hVY]
      group
    have hs : 0 ≤ ε + δ := add_nonneg hε hδ
    have hs₁ : 8 * (K + 1) * (ε + δ) ≤ 2 := by
      have h₁ : 8 * (K + 1) * (ε + δ) ≤ 8 * (K + 1) * (c + c) := by gcongr
      linarith only [h₁, l₅]
    have hKs : K * ε + δ ≤ (K + 1) * (ε + δ) := by
      have h₁ := mul_nonneg hK₀ hδ
      linarith only [h₁, hε]
    refine ⟨B, hB, e, ?_⟩
    rw [e]
    have h₁ : ‖((expU (Complex.I • Ad (u z) Y) : GLN) : Mat) - 1‖ ≤ 2 * δ := (norm_expU_I_smul_sub_one_le_two_mul (by rw [hunit]; linarith only [hY, hs₁, hε, hδ, mul_nonneg hK₀ hs])).trans (by rw [hunit]; linarith only [hY])
    have h₂ : ‖((expU (Complex.I • B) : GLN) : Mat) - 1‖ ≤ 2 * (K * ε) := (norm_expU_I_smul_sub_one_le_two_mul (by linarith only [hB₂, hKs, hs₁, hδ])).trans (by linarith only [hB₂])
    have h₃ := one_add_norm_mul_sub_one ((expU (Complex.I • Ad (u z) Y) : GLN) : Mat) ((expU (Complex.I • B) : GLN) : Mat)
    have h₄ := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    have h₅ : 2 * δ * (2 * (K * ε)) ≤ 2 * δ := mul_le_of_le_one_right (by positivity) (by linarith only [hKs, hs₁, hδ])
    rw [Units.val_mul]
    linarith only [h₁, h₂, h₃, h₄, h₅, hKs, mul_nonneg hK₀ hε]
  have hsum {δ : ℝ} (hδc : δ ≤ c) : (h + 1) * (4 * (K + 1) * (ε + δ)) ≤ 8 * (h + 1) * (K + 1) * c := by
    have h₁ : (h + 1) * (4 * (K + 1) * (ε + δ)) ≤ (h + 1) * (4 * (K + 1) * (c + c)) := by gcongr
    linarith only [h₁]
  refine ⟨fun x ↦ (u (ofs y (offP h x)))⁻¹, fun {V δ} hδ hδc hV x ↦ ?_, fun {E _ _ V e₀ δ} hδ hδc hV x ↦ ?_⟩
  · rw [← RelativeAverage.trans_gauge_of_eq_one V huy h x]
    have hs : 0 ≤ ε + δ := add_nonneg hε hδ
    have key := hnear (V := V.gauge u) (y := y) (h := h) (δ := 4 * (K + 1) * (ε + δ)) (by omega) ((hsum hδc).trans (by linarith only [l₂])) (fun μ z hz hz' ↦ by
      obtain ⟨Y, hY, hYn, hYe⟩ := hV μ z (hblock hz) (hblock hz')
      obtain ⟨B, hB, hB₁, hB₂⟩ := hmove hδ hδc (hblock hz) (hblock hz') hYn hYe
      have hm₁ : Ad (u z) Y ∈ G.lieC := GaugeGroup.Ad_mem_lieC_of_mem_sup hG ((le_sup_right : G.carrier ≤ G.complexified ⊔ G.carrier) (huG z)) hY
      refine ⟨?_, hB₂⟩
      rw [hB₁]
      exact G.complexified.mul_mem (GaugeGroup.expU_I_smul_mem_complexified hm₁) (GaugeGroup.expU_I_smul_mem_complexified (G.lie_subset_lieC hB))) (by positivity) x
    exact ⟨key.1, key.2.trans_eq (by ring)⟩
  · simp only [← RelativeAverage.trans_gauge_of_eq_one _ huy h x]
    have hs : 0 ≤ ε + δ := add_nonneg hε hδ
    have key := RelativeAverage.analyticAt_trans_near_one (V := fun e ↦ (V e).gauge u) (e₀ := e₀) (y := y) (h := h) (δ := 4 * (K + 1) * (ε + δ)) (by omega) (by positivity) ((hsum hδc).trans (by linarith only [l₃])) (fun μ z hz hz' ↦ by
      obtain ⟨han, Y, hYn, hYe⟩ := hV μ z (hblock hz) (hblock hz')
      obtain ⟨-, -, -, hB₂⟩ := hmove hδ hδc (hblock hz) (hblock hz') hYn hYe
      refine ⟨?_, hB₂⟩
      change AnalyticAt ℂ (fun e ↦ ((u z * V e μ z * (u (z + unit n μ))⁻¹ : GLN) : Mat)) e₀
      simp only [Units.val_mul]
      exact (analyticAt_const.fun_mul han).fun_mul analyticAt_const) x
    exact ⟨key.1, key.2.trans_eq (by ring)⟩

/-- **The factor at an end of a bond, for transports with ratios close to `1`** (Core, `eq:block-mean-factor`): if the ratios of the transports of `V` and `V₀` in the block of the end lie in `Gᶜ` within `δ` of `1`, then the factor lies in `Gᶜ` within `4δ` of `1`. -/
theorem exists_principalConstraintFactor_of_ratios (G : GaugeGroup N) [CompactSpace G.carrier] : ∃ c > (0 : ℝ), ∀ (S : SeqDom) (V V₀ : LBond S → GLN) {n : ℕ} {p : Tor (ellT S.L S.mT)} {δ : ℝ}, 0 ≤ δ → δ ≤ c →
    (p ∉ S.Ω (n + 1) → ∀ x, blockTransport .mean (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (blockTransport .mean (layerConfig S V₀ n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ ∈ G.complexified ∧
      ‖((blockTransport .mean (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (blockTransport .mean (layerConfig S V₀ n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤ δ) →
    principalConstraintFactor S V₀ V (n + 1) p ∈ G.complexified ∧ ‖(principalConstraintFactor S V₀ V (n + 1) p : Mat) - 1‖ ≤ 4 * δ := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (G.eventually_logM_mem_lieC_of_mem_complexified)
  refine ⟨min (r / 2) (1 / 64), by positivity, ?_⟩
  intro S V V₀ n p δ hδ hδc hratio
  obtain ⟨hδ₁, hδ₂⟩ := le_min_iff.1 hδc
  by_cases hpΩ : p ∈ S.Ω (n + 1)
  · simp only [principalConstraintFactor, ite_eq_left hpΩ]
    exact ⟨G.complexified.one_mem, by rw [Units.val_one, sub_self, norm_zero]; positivity⟩
  simp only [principalConstraintFactor, ite_eq_right hpΩ]
  obtain ⟨R, hR⟩ : ∃ R : Pts (hS S) → GLN, R = fun x ↦ blockTransport .mean (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (blockTransport .mean (layerConfig S V₀ n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ := ⟨_, rfl⟩
  have hRx (x : Pts (hS S)) : R x ∈ G.complexified ∧ ‖(R x : Mat) - 1‖ ≤ δ := by rw [hR]; exact hratio hpΩ x
  have hterm (x : Pts (hS S)) : Logarithm.principalLog (R x : Mat) ∈ G.lieC ∧ ‖Logarithm.principalLog (R x : Mat)‖ ≤ 2 * δ := by
    obtain ⟨h₁, h₂⟩ := hRx x
    rw [Logarithm.principalLog_eq_LogM (h₂.trans_lt (by linarith only [hδ₂]))]
    exact ⟨hlog _ (mem_ball_iff_norm.2 (h₂.trans_lt (by linarith only [hδ₁, hr]))) _ h₁ rfl, (RegularAverages.norm_LogM_le (h₂.trans (by linarith only [hδ₂]))).trans (by linarith only [h₂])⟩
  obtain ⟨A, hA⟩ : ∃ A : Mat, A = ((S.L : ℂ) ^ 4)⁻¹ • ∑ x, Logarithm.principalLog (R x : Mat) := ⟨_, rfl⟩
  have hAm : A ∈ G.lieC := by
    rw [hA]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sum_mem fun x _ ↦ (hterm x).1)
  have hAn : ‖A‖ ≤ 2 * δ := by
    have hcard : (Fintype.card (Pts (hS S)) : ℝ) = (S.L : ℝ) ^ 4 := by
      rw [L_eq S]
      exact RetainedUnit.card_pts _
    have hL₀ : (0 : ℝ) < (S.L : ℝ) ^ 4 := pow_pos (by exact_mod_cast S.Lpos) _
    rw [hA, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL₀]
    refine (norm_sum_le_of_le _ fun x _ ↦ (hterm x).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have e : A = Complex.I • (-Complex.I • A) := by rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hA' : ‖-Complex.I • A‖ ≤ 2 * δ := by rwa [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hgoal : expU A ∈ G.complexified ∧ ‖((expU A : GLN) : Mat) - 1‖ ≤ 4 * δ := by
    rw [e]
    exact ⟨GaugeGroup.expU_I_smul_mem_complexified ((G.lieCSubmodule hG).smul_mem _ hAm), (norm_expU_I_smul_sub_one_le_two_mul (hA'.trans (by linarith only [hδ₂]))).trans (by linarith only [hA'])⟩
  rw [hA, hR] at hgoal
  exact hgoal

/-- **The constraint field of two complex moves of one set of data** (Core, `eq:third-constraint`, "The constraint field"): let the data `V₀` have values in `G` on the bonds which the constraint field at `c'` reads, with plaquettes at most `ε` in the blocks of the ends of `c'`, and let there
`V = e^{iY}V₀` and `V' = e^{iY'}V₀` with `Y`, `Y'` in `𝔤ᶜ` and at most `δ`. Then `𝖻(V, V')(c')` lies in `𝔤ᶜ`, and `a_j‖𝖻(V, V')(c')‖ ≤ C(ε + δ)`, with numbers which depend on `G` and `L` only. -/
theorem exists_principalConstraintField_le_of_moves (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) : ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ S : SeqDom, S.L = L → ∀ (V₀ V V' : LBond S → GLN) (c' : LBond S) {ε δ : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ δ → δ ≤ c →
    (∀ b, criticalRegularConstraintUses S c' b → V₀ b ∈ G.carrier ∧ (∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ V b = expU (Complex.I • Y) * V₀ b) ∧ ∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ V' b = expU (Complex.I • Y) * V₀ b) →
    (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → PlaqBoundHS (layerConfig S V₀ n) (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) ε) →
    principalConstraintField S V V' c' ∈ G.lieC ∧ c'.ac * ‖principalConstraintField S V V' c'‖ ≤ C * (ε + δ) := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨c₁, hc₁, C₁, hC₁, Htr⟩ := exists_trans_of_moves G ((L - 1) / 2)
  obtain ⟨c₂, hc₂, Hfac⟩ := exists_principalConstraintFactor_of_ratios G
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff_ball.1 G.eventually_logM_mem_lieC_of_mem_sup
  have hC₀ : 0 < C₁ := by linarith only [hC₁]
  refine ⟨min c₁ (min (c₂ / (8 * C₁)) (min (r / (1024 * C₁)) (1 / (8192 * C₁)))), by positivity, 1024 * C₁, by linarith only [hC₁], ?_⟩
  intro S hSL V₀ V V' c' ε δ hε hεc hδ hδc hV hP
  subst hSL
  simp only [le_min_iff] at hεc hδc
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hεc
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hδc
  rw [le_div_iff₀ (by positivity)] at e₂ e₃ e₄ d₂ d₃ d₄
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = C₁ * (ε + δ) := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hδs : δ ≤ s := by
    have h₁ : 1 * (ε + δ) ≤ C₁ * (ε + δ) := mul_le_mul_of_nonneg_right hC₁ (add_nonneg hε hδ)
    rw [hs]
    linarith only [h₁, hε]
  have hs₂ : 4 * s ≤ c₂ := by rw [hs]; linarith only [e₂, d₂]
  have hs₃ : 512 * s ≤ r := by rw [hs]; linarith only [e₃, d₃]
  have hs₄ : 4096 * s ≤ 1 := by rw [hs]; linarith only [e₄, d₄]
  have hone : (1 : GLN) ∈ G.complexified ∧ ‖((1 : GLN) : Mat) - 1‖ ≤ 16 * s := ⟨G.complexified.one_mem, by rw [Units.val_one, sub_self, norm_zero]; positivity⟩
  -- the factors at the ends
  have hfactor (p : Tor (ellT S.L S.mT)) (hp : p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) :
      principalConstraintFactor S V' V c'.scale p ∈ G.complexified ∧ ‖(principalConstraintFactor S V' V c'.scale p : Mat) - 1‖ ≤ 16 * s := by
    obtain hsc | ⟨n, hsc⟩ : c'.scale = 0 ∨ ∃ n, c'.scale = n + 1 := by cases c'.scale <;> simp
    · rw [hsc]
      exact hone
    rw [hsc]
    have hnk : n < S.k := by
      have h : c'.scale ≤ S.k := c'.2.1
      omega
    have hsize := RetainedInteriorAveragesStep.level_size S hnk
    have h3 := S.three_le_L
    have hLS := L_eq S
    have h₁ := Hfac S V V' (n := n) (p := p) (δ := 4 * s) (by positivity) hs₂ (fun hpΩ x ↦ ?_)
    · exact ⟨h₁.1, h₁.2.trans_eq (by ring)⟩
    obtain ⟨z, hz⟩ : ∃ z, z = up (hS S) S.mT S.k n (crd S (n + 1) p) := ⟨_, rfl⟩
    have hP' := hP n hsc p hp hpΩ
    rw [← hz] at hP' ⊢
    have hBm {w : Site (nn (hS S) S.mT S.k n)} (hw : w ∈ block z (hS S)) : Bm z (hS S) w := by
      obtain ⟨m, hm, rfl⟩ := hw
      exact bm_ofs (by omega) hm
    -- the data on the bonds of the block
    have hdata (μ : Fin 4) (w : Site (nn (hS S) S.mT S.k n)) (hw : w ∈ block z (hS S)) (hw' : w + unit _ μ ∈ block z (hS S)) :
        layerConfig S V₀ n μ w ∈ G.carrier ∧ (∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ layerConfig S V n μ w = expU (Complex.I • Y) * layerConfig S V₀ n μ w) ∧
          ∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ layerConfig S V' n μ w = expU (Complex.I • Y) * layerConfig S V₀ n μ w := by
      unfold layerConfig
      dsimp only
      split
      · refine hV _ (Or.inr ⟨n, hsc, rfl, p, hp, hpΩ, ?_⟩)
        change Bm _ (hS S) (crd S n (levelPoint S n w)) ∧ Bm _ (hS S) (crd S n (levelPoint S n w) + unit _ μ)
        rw [RetainedInteriorStraddling.levelCoordinates S hnk.le, ← hz]
        exact ⟨hBm hw, hBm hw'⟩
      · have h₂ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ δ ∧ (1 : GLN) = expU (Complex.I • Y) * 1 := ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero], by rw [smul_zero, expU_zero, one_mul]⟩
        exact ⟨G.carrier.one_mem, h₂, h₂⟩
    obtain ⟨v, hv, -⟩ := Htr (y := z) (V₀ := layerConfig S V₀ n) (ε := ε) (by omega) hε e₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').1) hP'
    obtain ⟨t₁, t₂⟩ := hv (V := layerConfig S V n) hδ d₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').2.1) x
    obtain ⟨t₃, t₄⟩ := hv (V := layerConfig S V' n) hδ d₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').2.2) x
    rw [← hs] at t₂ t₄
    have e : trans (layerConfig S V n) z (hS S) x * (trans (layerConfig S V' n) z (hS S) x)⁻¹ = trans (layerConfig S V n) z (hS S) x * v x * (trans (layerConfig S V' n) z (hS S) x * v x)⁻¹ := by group
    change trans (layerConfig S V n) z (hS S) x * (trans (layerConfig S V' n) z (hS S) x)⁻¹ ∈ G.complexified ∧ ‖((trans (layerConfig S V n) z (hS S) x * (trans (layerConfig S V' n) z (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * s
    rw [e]
    refine ⟨G.complexified.mul_mem t₁ (G.complexified.inv_mem t₃), ?_⟩
    have t₅ := Units.norm_inv_sub_one_le_two_mul _ t₄ (by linarith only [hs₄])
    obtain ⟨a, ha⟩ : ∃ a : GLN, a = trans (layerConfig S V n) z (hS S) x * v x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : GLN, b = (trans (layerConfig S V' n) z (hS S) x * v x)⁻¹ := ⟨_, rfl⟩
    have t₂ : ‖(a : Mat) - 1‖ ≤ s := by rw [ha]; exact t₂
    have t₅ : ‖(b : Mat) - 1‖ ≤ 2 * s := by rw [hb]; exact t₅
    rw [← ha, ← hb]
    have t₆ := one_add_norm_mul_sub_one (a : Mat) (b : Mat)
    have t₇ : ‖(a : Mat) - 1‖ * ‖(b : Mat) - 1‖ ≤ s * (2 * s) := mul_le_mul t₂ t₅ (norm_nonneg _) hs₀
    have t₈ : s * (2 * s) ≤ s * 1 := mul_le_mul_of_nonneg_left (by linarith only [hs₄, hs₀]) hs₀
    rw [Units.val_mul]
    linarith only [t₂, t₅, t₆, t₇, t₈]
  obtain ⟨hm₁, hm₁'⟩ := hfactor _ (Or.inl rfl)
  obtain ⟨hm₂, hm₂'⟩ := hfactor _ (Or.inr rfl)
  obtain ⟨hW, ⟨Y, hY, hYn, hYe⟩, Y', hY', hYn', hYe'⟩ := hV c' (Or.inl rfl)
  obtain ⟨m₁, hm₁e⟩ : ∃ m₁, m₁ = principalConstraintFactor S V' V c'.scale c'.val.2.1 := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂e⟩ : ∃ m₂, m₂ = principalConstraintFactor S V' V c'.scale (S.bend c'.scale c'.val.2.1 c'.val.2.2) := ⟨_, rfl⟩
  rw [← hm₁e] at hm₁ hm₁'
  rw [← hm₂e] at hm₂ hm₂'
  -- the quotient whose logarithm is the constraint field
  have hquot : constraintQuotientWithFactor S (principalConstraintFactor S V') V V' c' = m₁⁻¹ * expU (Complex.I • Y) * (V₀ c' * m₂ * (V₀ c')⁻¹) * (expU (Complex.I • Y'))⁻¹ := by
    unfold constraintQuotientWithFactor
    rw [← hm₁e, ← hm₂e, hYe, hYe']
    group
  have n₁ := Units.norm_inv_sub_one_le_two_mul _ hm₁' (by linarith only [hs₄])
  have n₂ : ‖((expU (Complex.I • Y) : GLN) : Mat) - 1‖ ≤ 32 * s := (norm_expU_I_smul_sub_one_le_two_mul (hYn.trans (by linarith only [hδs, hs₄, hs₀]))).trans (by linarith only [hYn, hδs, hs₀])
  have n₃ : ‖((V₀ c' * m₂ * (V₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ 32 * s := (norm_conj_sub_one' (G.unitary _ hW)).trans_le (hm₂'.trans (by linarith only [hs₀]))
  have n₄ : ‖(((expU (Complex.I • Y'))⁻¹ : GLN) : Mat) - 1‖ ≤ 32 * s :=
    (Units.norm_inv_sub_one_le_two_mul _ (norm_expU_I_smul_sub_one_le_two_mul (hYn'.trans (by linarith only [hδs, hs₄, hs₀]))) (by linarith only [hYn', hδs, hs₄, hs₀])).trans (by linarith only [hYn', hδs, hs₀])
  have hmul {a b : GLN} {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (ha : ‖(a : Mat) - 1‖ ≤ x) (hb : ‖(b : Mat) - 1‖ ≤ y) : ‖((a * b : GLN) : Mat) - 1‖ ≤ 2 * x + y := by
    have h₁ := one_add_norm_mul_sub_one (a : Mat) (b : Mat)
    have h₂ := mul_le_mul ha (hb.trans hy) (norm_nonneg _) hx
    rw [Units.val_mul]
    linarith only [h₁, h₂, ha, hb]
  have hq : ‖((constraintQuotientWithFactor S (principalConstraintFactor S V') V V' c' : GLN) : Mat) - 1‖ ≤ 480 * s := by
    rw [hquot]
    have h₁ := hmul (by positivity) (by linarith only [hs₄, hs₀]) (n₁.trans (by linarith only [] : 2 * (16 * s) ≤ 32 * s)) n₂
    have h₂ := hmul (by positivity) (by linarith only [hs₄, hs₀]) h₁ n₃
    have h₃ := hmul (by positivity) (by linarith only [hs₄, hs₀]) h₂ n₄
    exact h₃.trans (by linarith only [])
  have hmem : constraintQuotientWithFactor S (principalConstraintFactor S V') V V' c' ∈ G.complexified ⊔ G.carrier := by
    have hl : G.complexified ≤ G.complexified ⊔ G.carrier := le_sup_left
    have hr' : G.carrier ≤ G.complexified ⊔ G.carrier := le_sup_right
    rw [hquot]
    exact mul_mem (mul_mem (mul_mem (inv_mem (hl hm₁)) (hl (GaugeGroup.expU_I_smul_mem_complexified hY))) (mul_mem (mul_mem (hr' hW) (hl hm₂)) (inv_mem (hr' hW)))) (inv_mem (hl (GaugeGroup.expU_I_smul_mem_complexified hY')))
  have hac : 0 < c'.ac := c'.ac_pos
  have hrs : 480 * s < r := by
    rcases hs₀.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hr
    · linarith only [hs₃, h]
  unfold principalConstraintField
  simp only [Logarithm.principalLog_eq_LogM (hq.trans_lt (by linarith only [hs₄, hs₀] : 480 * s < 1))]
  refine ⟨(G.lieCSubmodule hG).smul_mem _ (hlog _ (mem_ball_iff_norm.2 (hq.trans_lt hrs)) _ hmem rfl), ?_⟩
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hac.le, mul_inv_cancel_left₀ hac.ne']
  refine (RegularAverages.norm_LogM_le (hq.trans (by linarith only [hs₄, hs₀]))).trans ?_
  have e : 1024 * C₁ * (ε + δ) = 1024 * s := by rw [hs]; ring
  rw [e]
  linarith only [hq, hs₀]

end CoreLean.RetainedGauge

end
