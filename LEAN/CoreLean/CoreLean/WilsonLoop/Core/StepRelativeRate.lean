module

public import CoreLean.WilsonLoop.Core.StepNumbersBound
public import CoreLean.WilsonLoop.Core.StepRelativeFactor
public import Mathlib.Analysis.PSeries

/-!
# The relative factor after a step, with the power of the logarithm

For an admissible system of parameters the cost of a cube in `StepTermData.factor_formed_le` is at most a constant times `ℓ_n^{4r+1}`, `ℓ_n = log ĝ_n^{-2}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-relative-factor`).

## Main statements

* `CoreLean.WilsonLoop.StepNumbers.IsAdmissible.sum_rpow_le`: the sums over the scales of the powers `ĝ_l^p`, `p > 2`, are bounded uniformly (Core, the remark after `def:admissible`).
* `CoreLean.WilsonLoop.StepFrame.StepTermData.factor_formed_le_rpow`: `lem:step-relative-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests CoreTerm Label

/-! ### The sums over the scales -/

/-- The bound of the sums over the scales of the powers `ĝ_l^p` (Core, the remark after `def:admissible`). -/
def scaleSum (cg p : ℝ) : ℝ := ∑' m : ℕ, (1 + cg * m) ^ (-(p / 2))

theorem summable_scaleSum {cg p : ℝ} (hcg : 0 < cg) (hp : 2 < p) : Summable fun m : ℕ ↦ (1 + cg * m) ^ (-(p / 2)) := by
  refine (((Real.summable_one_div_nat_add_rpow (1 / cg) (p / 2)).2 (by linarith only [hp])).mul_left (cg ^ (-(p / 2)))).congr fun m ↦ ?_
  have h1 : (0 : ℝ) < m + 1 / cg := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (one_div_pos.2 hcg)
  rw [abs_of_pos h1, one_div, ← Real.rpow_neg h1.le, ← Real.mul_rpow hcg.le h1.le]
  congr 1
  field_simp
  ring

theorem StepNumbers.IsAdmissible.sum_rpow_le {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} (h : s.IsAdmissible D C) (hγ : D.γ ≤ 1) {p : ℝ} (hp : 2 < p) {i : ℕ} (hi : i ≤ C.k) :
    ∑ l ∈ Icc 1 i, s.ĝ l ^ p ≤ scaleSum D.cg p := by
  have h1 : ∀ l ∈ Icc 1 i, s.ĝ l ^ p ≤ (1 + D.cg * ((i - l : ℕ) : ℝ)) ^ (-(p / 2)) := by
    intro l hl
    obtain ⟨-, hl⟩ := mem_Icc.1 hl
    have h2 := h.inv_sq_ge hl hi
    have h3 := h.ĝ_pos l (hl.trans hi)
    have h4 : 1 ≤ (s.ĝ i)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (h.ĝ_pos i hi)).2 ((h.ĝ_le i hi).trans hγ))
    have h5 : s.ĝ l ^ p = ((s.ĝ l)⁻¹ ^ 2) ^ (-(p / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 h3.le), Real.inv_rpow h3.le, ← Real.rpow_neg h3.le]
      congr 1
      push_cast
      ring
    rw [h5, Nat.cast_sub hl]
    refine Real.rpow_le_rpow_of_nonpos ?_ (by linarith only [h2, h4]) (by linarith only [hp])
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg D.cg_pos.le (sub_nonneg.2 (Nat.cast_le.2 hl)))
  refine (sum_le_sum h1).trans ?_
  have hinj : Set.InjOn (fun l ↦ i - l) (Icc 1 i : Finset ℕ) := fun l hl l' hl' h2 ↦ by
    have h3 := mem_Icc.1 (mem_coe.1 hl)
    have h4 := mem_Icc.1 (mem_coe.1 hl')
    dsimp only at h2
    omega
  rw [← sum_image (f := fun m : ℕ ↦ (1 + D.cg * (m : ℝ)) ^ (-(p / 2))) hinj]
  exact (summable_scaleSum D.cg_pos hp).sum_le_tsum _ fun m _ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (mul_nonneg D.cg_pos.le (Nat.cast_nonneg m))) _

/-- **The bound of the numbers of the regular sums and of the `𝐑`-terms** (Core, the remark after `def:admissible`), for `E^c_l = E^c₀ĝ_l^{κ₀-4}` and `ϱ_l = ĝ_l^{κ₀}`. -/
def cellConst (L : ℕ) (β' cg E₀c κ₀ : ℝ) : ℝ := 1 / (1 - (L : ℝ) ^ (-β')) + (E₀c * scaleSum cg (κ₀ - 6) + scaleSum cg (κ₀ - 2))

theorem StepFrame.IsFor.cell_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {s : StepNumbers} {κ κ₀ E₀c cθ ch : ℝ} (hΦ : Φ.IsFor s κ κ₀ E₀c cθ ch) {D : ThresholdData}
    (h : s.IsAdmissible D C) (hγ : D.γ ≤ 1) (hκ₀ : 8 < κ₀) (hE : 0 ≤ E₀c) {β' : ℝ} (hβ : 0 < β') (hL : 1 < C.L) {i : ℕ} (hi : i ≤ C.k) :
    0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ cellConst C.L β' D.cg E₀c κ₀ := by
  have h1 : ∀ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) = E₀c * s.ĝ l ^ (κ₀ - 6) + s.ĝ l ^ (κ₀ - 2) := by
    intro l hl
    have hl := (mem_Icc.1 hl).2.trans hi
    have h2 := h.ĝ_pos l hl
    rw [hΦ.Ec_eq l hl, hΦ.ϱ_eq l hl, hΦ.s_eq, show κ₀ - 6 = κ₀ - 4 - 2 by ring, Real.rpow_sub h2 (κ₀ - 4) 2, Real.rpow_sub h2 κ₀ 2, Real.rpow_two]
    ring
  have h2 : (0 : ℝ) < 1 / (1 - (C.L : ℝ) ^ (-β')) := one_div_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.2 hL) (neg_lt_zero.2 hβ)))
  rw [sum_congr rfl h1]
  refine ⟨add_nonneg h2.le (sum_nonneg fun l hl ↦ ?_), ?_⟩
  · have h3 := (h.ĝ_pos l ((mem_Icc.1 hl).2.trans hi)).le
    exact add_nonneg (mul_nonneg hE (Real.rpow_nonneg h3 _)) (Real.rpow_nonneg h3 _)
  · rw [sum_add_distrib, ← mul_sum, cellConst]
    have h3 := mul_le_mul_of_nonneg_left (h.sum_rpow_le hγ (p := κ₀ - 6) (by linarith only [hκ₀]) hi) hE
    have h4 := h.sum_rpow_le hγ (p := κ₀ - 2) (by linarith only [hκ₀]) hi
    linarith only [h3, h4]

/-! ### The cost of a cube -/

/-- **The number `C_𝖲`** (Core, `lem:step-relative-factor`), for the number `Cε` of the bound of the numbers of a step (`eq:step-numbers-bound`), the number `CE` of the sums over the scales, and the gap `γ` of the Gaussian weight. -/
def stepRateConst (L M : ℕ) (Cε B₀ E₁ CE γ : ℝ) (d : ℕ) : ℝ := stepCubeCost (2 * Cε) B₀ E₁ CE γ d * (L * (M * L)) ^ 4

theorem stepCubeCost_mul_le {L M R d : ℕ} {Cε B₀ E₁ CE γ b ℓ r : ℝ} (hCε : 0 ≤ Cε) (hB₀ : 0 ≤ B₀) (hE₁ : 0 ≤ E₁) (hCE : 0 ≤ CE) (hℓ : 1 ≤ ℓ) (hb0 : 0 ≤ b) (hb : b ≤ Cε * (1 + ℓ)) (hR : (R : ℝ) ≤ L * ℓ ^ r) :
    stepCubeCost b B₀ E₁ CE γ d * (L * (M * R) : ℕ) ^ 4 ≤ stepRateConst L M Cε B₀ E₁ CE γ d * ℓ ^ (4 * r + 1) := by
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have hrest : 0 ≤ 2 * 104 ^ 4 * PolymerGrid.D7 * B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1)) + Real.log 4 + 8 * d * max 0 (Real.log (Real.sqrt (8 * Real.pi / γ))) := by
    have h1 := PolymerGrid.D7_pos.le
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 := le_max_left 0 (Real.log (Real.sqrt (8 * Real.pi / γ)))
    positivity
  have h1 : stepCubeCost b B₀ E₁ CE γ d ≤ stepCubeCost (2 * Cε) B₀ E₁ CE γ d * ℓ := by
    have h2 := mul_le_mul_of_nonneg_left hℓ hrest
    have h3 := mul_le_mul_of_nonneg_left hℓ hCε
    unfold stepCubeCost
    linarith only [h2, h3, hb]
  have h0 : 0 ≤ stepCubeCost b B₀ E₁ CE γ d := by
    unfold stepCubeCost
    linarith only [hrest, hb0]
  have h4 : ((L * (M * R) : ℕ) : ℝ) ≤ L * (M * L) * ℓ ^ r := by
    push_cast
    calc (L : ℝ) * (M * R) ≤ L * (M * (L * ℓ ^ r)) := by gcongr
      _ = _ := by ring
  calc stepCubeCost b B₀ E₁ CE γ d * (L * (M * R) : ℕ) ^ 4 ≤ stepCubeCost (2 * Cε) B₀ E₁ CE γ d * ℓ * (L * (M * L) * ℓ ^ r) ^ 4 :=
        mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 4) (pow_nonneg (Nat.cast_nonneg _) 4) (h0.trans h1)
    _ = _ := by
        rw [stepRateConst, Real.rpow_add hℓ0, Real.rpow_one, mul_comm 4 r, Real.rpow_mul hℓ0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        push_cast
        ring

/-- `R_j ≤ L ℓ_j^r` (Core, `def:admissible`(iii)). -/
theorem StepNumbers.IsAdmissible.R_le {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} (h : s.IsAdmissible D C) {j : ℕ} (hj : j ≤ C.k) (hℓ : 1 ≤ logInv (s.ĝ j)) :
    (C.R j : ℝ) ≤ C.L * logInv (s.ĝ j) ^ D.r := by
  have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have h1 : 1 ≤ logInv (s.ĝ j) ^ D.r := Real.one_le_rpow hℓ (by linarith only [D.two_le_r])
  rcases Nat.eq_zero_or_pos (C.eR j) with h0 | h0
  · rw [CubeSystem.R, h0, pow_zero, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hL h1
  · have h2 : ¬ logInv (s.ĝ j) ^ D.r ≤ (C.L : ℝ) ^ (C.eR j - 1) := fun h3 ↦ by
      have := (h.R_least j hj).2 h3
      omega
    have h3 : (C.R j : ℝ) = C.L * (C.L : ℝ) ^ (C.eR j - 1) := by
      rw [CubeSystem.R, ← pow_succ', Nat.sub_add_cancel h0, Nat.cast_pow]
    rw [h3]
    exact mul_le_mul_of_nonneg_left (not_le.1 h2).le (zero_le_one.trans hL)

namespace StepFrame.StepTermData

/-- **The numbers of the step at two regions** (Core, `eq:step-numbers-bound`): the difference of the numbers `ε_i(□; Ω, Λ)` and `ε_i(□; 𝕋, 𝕋)` is at most `C_ε (1 + log g⁻¹)` for each point of
`□`. -/
theorem exists_abs_stepNumber_sub_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {rG rσ : ℝ} (hrG : G.IsLogRadius rG) (hG : G.LieInput) (hrσ : IsHaarDensityRadius hG rσ) (L : ℕ) (γr : ℝ) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ (C : CubeSystem), C.L = L → ∀ (c : DensityConstants C G) (g : ℕ → ℝ) (n : ℕ) (hk : n < C.k), 0 < g n → g n ≤ (c.ε n).toReal → (c.ε n).toReal ≤ min rG (2 * rσ / Real.pi) →
      ∀ (q : (C.s (n + 1) hk).Idx) (Ω Λ : Finset (Site C.size)),
        |CoreTerm.stepNumber c g γr hk q Ω Λ - CoreTerm.stepNumber c g γr hk q univ univ| ≤
          Cε * (1 + Real.log (g n)⁻¹) * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)) := by
  set d : ℝ := ((Module.finrank ℝ (GaugeGroup.LieSpace hG) : ℕ) : ℝ) with hd
  obtain ⟨Cε, hCε, h⟩ := exists_abs_stepConstantAt_sub_le hrG hrσ L (d / 2 * Real.log (2 * Real.pi / γr)) 0
  have hL0 : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
  refine ⟨Cε + 12 * d * Real.log L, by positivity, ?_⟩
  rintro C rfl c g n hk hg hgε hε q Ω Λ
  have hg₁ : g n ≤ 1 := hgε.trans ((hε.trans (min_le_right _ _)).trans hrσ.two_mul_div_pi_lt_one.le)
  have hlog : 0 ≤ Real.log (g n)⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg₁)
  have h1 := h rfl hk hg hgε hε q Ω Λ
  set pts := #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)) with hpts
  -- the bonds with the first end in the cube
  have hcard (Y : Finset (Site C.size)) : (#((C.bondsMeeting (n + 1) hk Y).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q) : ℝ) ≤ 4 * pts := by
    have h2 : ((C.bondsMeeting (n + 1) hk Y).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q) ⊆ univ ×ˢ (C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q) := fun e he => by
      refine mem_product.2 ⟨mem_univ _, CubeGrid.mem_pointsIn.2 (CubeGrid.mem_sites.2 (mem_filter.1 he).2)⟩
    have h3 := (card_le_card h2).trans_eq (Finset.card_product _ _)
    rw [card_univ, Fintype.card_fin] at h3
    exact_mod_cast h3
  have e : CoreTerm.stepNumber c g γr hk q Ω Λ - CoreTerm.stepNumber c g γr hk q univ univ =
      (stepConstantAt hG hk (g n) (c.ε n).toReal (d / 2 * Real.log (2 * Real.pi / γr)) 0 q Ω Λ - stepConstantAt hG hk (g n) (c.ε n).toReal (d / 2 * Real.log (2 * Real.pi / γr)) 0 q univ univ) -
        3 * d * Real.log C.L * ((#((C.bondsMeeting (n + 1) hk Ω).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q) : ℝ) -
          #((C.bondsMeeting (n + 1) hk univ).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q)) := by
    unfold CoreTerm.stepNumber
    ring
  have h4 : |(#((C.bondsMeeting (n + 1) hk Ω).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q) : ℝ) -
      #((C.bondsMeeting (n + 1) hk univ).filter fun e => C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q)| ≤ 4 * pts :=
    abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (hcard _) (Nat.cast_nonneg _) (hcard _)
  have h0 : 0 ≤ 3 * d * Real.log C.L := by positivity
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 ?_).trans (?_ : Cε * (1 + Real.log (g n)⁻¹) * pts + 3 * d * Real.log C.L * (4 * pts) ≤ _))
  · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h4 h0
  · have h5 : 0 ≤ 12 * d * Real.log C.L * Real.log (g n)⁻¹ * pts := by positivity
    linarith only [h5]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n}
  {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)
  {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ η A₀ A₁ rσ : ℝ} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}

open Classical in
/-- **The relative factor after a step** (Core, `lem:step-relative-factor`), for an admissible system of parameters with `𝖾 = 4r + 1`. The number `Cε` is that of `eq:step-numbers-bound`. -/
theorem factor_formed_le_rpow [ConnectedSpace G.carrier] {op : ℕ → ROperationParams} {E₁ β' Cε : ℝ} {s : StepNumbers} {κ κ₀ E₀c cθ ch : ℝ} {𝔡 : ThresholdData}
    (hΦ : Φ.IsFor s κ κ₀ E₀c cθ ch) (hs : s.IsAdmissible 𝔡 C) (hγ : 𝔡.γ ≤ Real.exp (-(1 / 2))) (hκ₀ : 8 < κ₀) (hE : 0 ≤ E₀c) (hβ : 0 < β')
    (num : FailedTestNumbers Φ.c Q c₀ Cα δ γ₀ C₄ (op n).aStar η n) (hγ₀ : 0 ≤ γ₀) (hstar : (op (n + 1)).aStar = (op n).aStar)
    (hη : Φ.c.historyTests.newDataConstant d.T.ε ≤ η) (hL : 28 ≤ C.L)
    (ht : t.1.IsDensityTerm Φ.c D Φ.Sp) (hrσ : IsHaarDensityRadius Φ.c.historyTests.cubeTest.hG rσ) (hgε : Φ.s.g n ≤ (Φ.c.ε n).toReal)
    (hε : (Φ.c.ε n).toReal ≤ min Φ.c.r (2 * rσ / Real.pi)) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hB₃ : 0 < Φ.c.minimiser.B₃) (hK₁ : 0 ≤ Φ.K₁)
    (hϑ0 : 0 ≤ Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hϑ : Φ.s.ϑ n = A₁ / A₀ * (Φ.c.ε n).toReal) (hε2 : (Φ.c.ε n).toReal / 2 ≤ (Φ.c.ε (n + 1)).toReal)
    (hgain : 0 ≤ stepGain C Φ.c.historyTests.cubeTest.hG
      (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n)
    (hB₀ : 0 ≤ Φ.c.B₀) (hE₁ : 0 ≤ E₁) (hCε : 0 ≤ Cε)
    (hb : ∀ (q : (C.s (n + 1) hk).Idx) (Ω' Λ' : Finset (Site C.size)),
      |stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q Ω' Λ' - stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q univ univ| ≤
        Cε * (1 + Real.log (Φ.s.g n)⁻¹) * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)))
    (b₁ : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) :
    Φ.factor op K heM₁ E₁ β' (d.formed b₁) X ≤
      (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' t Z.1) *
        ENNReal.ofReal (Real.exp (-(stepGain C Φ.c.historyTests.cubeTest.hG
          (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n *
            d.failures X) +
          stepRateConst C.L C.M Cε Φ.c.B₀ E₁ (cellConst C.L β' 𝔡.cg E₀c κ₀) (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM)
            (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG)) * logInv (s.ĝ n) ^ (4 * 𝔡.r + 1) *
              #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1))) := by
  have hγ1 : 𝔡.γ ≤ 1 := hγ.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hℓγ : 1 ≤ logInv 𝔡.γ := by
    have h1 := Real.log_le_log 𝔡.γ_pos hγ
    rw [Real.log_exp] at h1
    rw [logInv_eq]
    linarith only [h1]
  have hĝ := hs.ĝ_pos n hk.le
  have hg0 : 0 < Φ.s.g n := hΦ.s_eq ▸ hĝ.trans_le (hs.ĝ_le_g n hk.le)
  have hℓ1 : 1 ≤ logInv (s.ĝ (n + 1)) := hℓγ.trans (hs.logInv_ge hk)
  have hℓ : 1 ≤ logInv (s.ĝ n) := hℓγ.trans (hs.logInv_ge hk.le)
  have hℓle : logInv (s.ĝ (n + 1)) ≤ logInv (s.ĝ n) := hs.logInv_le n.le_succ hk
  have hlogg : Real.log (Φ.s.g n)⁻¹ ≤ logInv (s.ĝ n) := by
    have h1 := Real.log_le_log hĝ (hs.ĝ_le_g n hk.le)
    rw [logInv_eq] at hℓ ⊢
    rw [Real.log_inv, hΦ.s_eq]
    linarith only [h1, hℓ]
  have hlogg0 : 0 ≤ 1 + Real.log (Φ.s.g n)⁻¹ := by
    have h1 : Φ.s.g n ≤ 2 := by
      rw [hΦ.s_eq]
      have h2 := hs.g_le_ĝ n hk.le
      have h3 := (hs.ĝ_le n hk.le).trans hγ1
      have h4 : Real.sqrt (3 / 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      calc s.g n ≤ 2 * 1 := h2.trans (mul_le_mul h4 h3 hĝ.le zero_le_two)
        _ = 2 := mul_one 2
    have h2 := Real.log_le_log hg0 h1
    have h3 := Real.log_two_lt_d9
    rw [Real.log_inv]
    linarith only [h2, h3]
  have hcell := fun i (hi : i ≤ n + 1) ↦ hΦ.cell_le hs hγ1 hκ₀ hE hβ (by omega : 1 < C.L) (hi.trans hk)
  have hCE := (hcell 0 (Nat.zero_le _)).1.trans (hcell 0 (Nat.zero_le _)).2
  refine (d.factor_formed_le num hγ₀ hstar hη hL ht hrσ hg0 hgε hε hA₀ hA₁ hB₃ hK₁ hϑ0 hϑc hϑ hε2 hgain hB₀ hE₁ hcell (mul_nonneg hCε hlogg0) hb b₁ X).trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))))
  refine stepCubeCost_mul_le hCε hB₀ hE₁ hCE hℓ (mul_nonneg hCε hlogg0) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlogg) hCε) ((hs.R_le hk hℓ1).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hℓ1) hℓle (by linarith only [𝔡.two_le_r])) (Nat.cast_nonneg _)

end StepFrame.StepTermData

end CoreLean.WilsonLoop

end

end
