module

public import CoreLean.WilsonLoop.Core.ComponentCreditSum
public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.Proof.LargeFieldSum

/-!
# The weight of the large-field terms from the masses — [WL] `prop:large-field-weight`

The bounds of the masses of the terms at the stopping step, with the volumes of any histories of
the terms (`ParameterConstants.TubeSetting.HasHistoryMassBound`), bound the sum over the terms with
large fields.  For the volumes read from the labels
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`) they give the weight of the
large-field terms (`ZeroCouplingSetting.WLConstruction.HasLargeFieldWeight`) of [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), with a number `δ̄_LF(ḡ)` which
tends to zero with `ḡ` at every torus size and level.

At the stopping step `ĝ_{K'}⁻² = u_{j_q}` depends on `ḡ` and `q` and not on `K`.  With
`y = log u_{j_q} ≥ log ḡ⁻²` the number of sites satisfies `N_q⁴ ≤ B y^{4r}`, so that the exponent
`2A - log v` of the comparison of the masses is at most a multiple of `y^{4r+1}`, while the reserve
of a component is `¼ c_⋆ y^{p_⋆}` with `p_⋆ > 4r + 1` ([WL], the remark after
`prop:large-field-weight`).

## Main definitions

* `largeFieldRate κ b c m p y = e^{κ y^m} (exp (b e^{y^m - c y^p}) - 1)`: the bound `δ̄_LF` as a
  function of `y`.

## Main statements

* `tendsto_largeFieldRate`: it tends to zero as `y → ∞`, for `c > 0` and `p > m`.
* `ParameterConstants.TubeSetting.HasHistoryMassBound.hasHistoryWeightBound`: the bound of the
  sum over the terms with large fields for one density of a run, with the volumes of histories;
  `ParameterConstants.TubeSetting.HasLargeFieldMassBound.tsum_indicator_le`: the same over the
  labelled terms `ℓ ≠ ℓ₀`.
* `ZeroCouplingSetting.WLConstruction.exists_rate_hasHistoryWeightBound`: at the stopping steps
  of a construction the bound tends to zero, whatever the histories.
* `ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound.hasLargeFieldWeight`: the bounds of the
  masses give the weight of the large-field terms.

## References

* [WL] `prop:large-field-weight`, `eq:large-field-constants`, the remark after the proposition.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

open scoped Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The limit -/

/-- **The bound `δ̄_LF` of the weight of the large-field terms** as a function of
`y = log ĝ_{K'}⁻²` ([WL] `eq:large-field-constants`): `e^{κ y^m} (exp (b e^{y^m - c y^p}) - 1)`. -/
def largeFieldRate (κ b c : ℝ) (m : ℕ) (p y : ℝ) : ℝ :=
  Real.exp (κ * y ^ m) * (Real.exp (b * Real.exp (y ^ m - c * y ^ p)) - 1)

/-- The bound `δ̄_LF` is nonnegative for `b ≥ 0`. -/
theorem largeFieldRate_nonneg {κ b c : ℝ} (hb : 0 ≤ b) (m : ℕ) (p y : ℝ) :
    0 ≤ largeFieldRate κ b c m p y :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.one_le_exp (by positivity)))

/-- `κ y^m - c y^p → -∞` for `c > 0` and `p > m`. -/
theorem tendsto_mul_pow_sub_mul_rpow_atBot (κ : ℝ) {c : ℝ} (hc : 0 < c) {m : ℕ} {p : ℝ}
    (hp : m < p) : Tendsto (fun y : ℝ ↦ κ * y ^ m - c * y ^ p) atTop atBot := by
  have hp₀ : (0 : ℝ) < p := (Nat.cast_nonneg m).trans_lt hp
  have h1 : Tendsto (fun y : ℝ ↦ κ * y ^ ((m : ℝ) - p) - c) atTop (𝓝 (κ * 0 - c)) := by
    refine ((?_ : Tendsto (fun y : ℝ ↦ y ^ ((m : ℝ) - p)) atTop (𝓝 0)).const_mul κ).sub_const c
    simpa using tendsto_rpow_neg_atTop (sub_pos.2 hp)
  refine ((tendsto_rpow_atTop hp₀).atTop_mul_neg (by linarith) h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [mul_sub, mul_left_comm, ← Real.rpow_add hy, add_sub_cancel, Real.rpow_natCast]
  ring

/-- **`δ̄_LF → 0` as `y → ∞`** ([WL], the remark after `prop:large-field-weight`), since
`p_⋆ > 4r + 1`. -/
theorem tendsto_largeFieldRate (κ b : ℝ) {c : ℝ} (hc : 0 < c) {m : ℕ} {p : ℝ} (hp : m < p) :
    Tendsto (largeFieldRate κ b c m p) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ ↦ b * Real.exp (y ^ m - c * y ^ p)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_mul_pow_sub_mul_rpow_atBot 1 hc hp)).const_mul b
  have h2 : Tendsto (fun y : ℝ ↦ 2 * |b| * Real.exp ((κ + 1) * y ^ m - c * y ^ p)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_mul_pow_sub_mul_rpow_atBot (κ + 1) hc hp)).const_mul (2 * |b|)
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [ht.abs.eventually (ge_mem_nhds (by simp : |(0 : ℝ)| < 1))] with y hy
  rw [largeFieldRate, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  calc Real.exp (κ * y ^ m) * |Real.exp (b * Real.exp (y ^ m - c * y ^ p)) - 1|
      ≤ Real.exp (κ * y ^ m) * (2 * |b * Real.exp (y ^ m - c * y ^ p)|) := by
        gcongr
        exact Real.abs_exp_sub_one_le hy
    _ = 2 * |b| * Real.exp ((κ + 1) * y ^ m - c * y ^ p) := by
        rw [abs_mul, Real.abs_exp,
          show (κ + 1) * y ^ m - c * y ^ p = κ * y ^ m + (y ^ m - c * y ^ p) by ring, Real.exp_add]
        ring

/-- **The bound of the weight in terms of `y = log ĝ_{K'}⁻²`** ([WL], the remark after
`prop:large-field-weight`): if the lattice has `m` sites per side with `m⁴ ≤ B y^{4r}`, `y ≥ 1`, the
number `e^{2A} (e^S - 1) / v` for `A = C_f m⁴`, `S = m⁴ (C e^{-c y^p})` and the lower bound
`v = (c₀ (b₀ e^{-y/2})^d)^{4 m⁴}` of the Haar volume is at most `largeFieldRate` at `y`. -/
theorem exp_mul_div_le_largeFieldRate {B Cf C c c₀ b₀ p y : ℝ} {m r d : ℕ} (hCf : 0 ≤ Cf)
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ 1) (hy : 1 ≤ y)
    (hm : (m : ℝ) ^ 4 ≤ B * y ^ (4 * r)) :
    Real.exp (2 * (Cf * (m : ℝ) ^ 4)) *
        (Real.exp ((m : ℝ) ^ 4 * (C * Real.exp (-(c * y ^ p)))) - 1) /
          (c₀ * (b₀ * Real.exp (-(y / 2))) ^ d) ^ (4 * m ^ 4) ≤
      largeFieldRate (B * (2 * Cf + 4 * (-Real.log c₀ - d * Real.log b₀) + 2 * d)) (B * C) c
        (4 * r + 1) p y := by
  have hy₀ : 0 < y := one_pos.trans_le hy
  have ha₁ := Real.log_nonpos hc₀.le hc₀₁
  have ha₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (neg_nonneg.2 (Real.log_nonpos hb₀.le hb₀₁))
  set κ := 2 * Cf + 4 * (-Real.log c₀ - d * Real.log b₀) + 2 * d with hκ
  have hκ₀ : 0 ≤ κ := by
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hm₀ : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
  have hv : (c₀ * (b₀ * Real.exp (-(y / 2))) ^ d) ^ (4 * m ^ 4) =
      Real.exp (-((m : ℝ) ^ 4 * (4 * (-Real.log c₀ - d * Real.log b₀) + 2 * d * y))) := by
    conv_lhs => rw [← Real.exp_log hc₀, ← Real.exp_log hb₀]
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hv, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_right_comm, ← Real.exp_add, largeFieldRate]
  have hpow : y ^ (4 * r) ≤ Real.exp (y ^ (4 * r + 1)) :=
    (pow_le_pow_right₀ hy (Nat.le_succ _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hB : 0 ≤ B := by
    by_contra! h
    exact absurd (hm₀.trans hm) (not_le.2 (mul_neg_of_neg_of_pos h (by positivity)))
  have hS : (m : ℝ) ^ 4 * (C * Real.exp (-(c * y ^ p))) ≤
      B * C * Real.exp (y ^ (4 * r + 1) - c * y ^ p) := by
    calc (m : ℝ) ^ 4 * (C * Real.exp (-(c * y ^ p)))
        ≤ B * Real.exp (y ^ (4 * r + 1)) * (C * Real.exp (-(c * y ^ p))) := by
          gcongr
          exact hm.trans (mul_le_mul_of_nonneg_left hpow hB)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have hE : 2 * (Cf * (m : ℝ) ^ 4) +
      (m : ℝ) ^ 4 * (4 * (-Real.log c₀ - d * Real.log b₀) + 2 * d * y) ≤
        B * κ * y ^ (4 * r + 1) := by
    calc _ = (m : ℝ) ^ 4 * (2 * Cf + 4 * (-Real.log c₀ - d * Real.log b₀) + 2 * d * y) := by ring
      _ ≤ (m : ℝ) ^ 4 * (κ * y) := by
          refine mul_le_mul_of_nonneg_left ?_ hm₀
          have h : 0 ≤ 2 * Cf + 4 * (-Real.log c₀ - d * Real.log b₀) := by linarith
          rw [hκ, add_mul]
          linarith [le_mul_of_one_le_right h hy]
      _ ≤ B * y ^ (4 * r) * (κ * y) := by gcongr
      _ = _ := by ring
  have h1 : 0 ≤ Real.exp ((m : ℝ) ^ 4 * (C * Real.exp (-(c * y ^ p)))) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  gcongr

/-! ### The numbers of the stopping step -/

/-- The grid `𝗋_j` has at most as many cubes per side as the lattice of the order `j` has sites. -/
theorem CubeSystem.num_r_le_cellNum (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k) :
    (C.r j hj).num ≤ C.cellNum j :=
  Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (by omega))

/-- **The sum of the credits over the connected regions**, with an unspecified constant
(`CubeSystem.sum_exp_neg_componentCredit_le`, with `2^{201⁴} + 1`), in terms of the number of sites:
`∑_X e^{-credit(X)} ≤ N_j⁴ C e^{-ι}` for `μ ≥ 10 · 50⁴`. -/
theorem exists_sum_exp_neg_componentCredit_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (𝒞 : CubeSystem) (j : ℕ) (hj : j ≤ 𝒞.k) (ι μ : ℝ), 10 * 50 ^ 4 ≤ μ →
      open Classical in
      ∑ X with Cubes.IsTouchConn X, Real.exp (-𝒞.componentCredit hj ι μ X) ≤
        (𝒞.cellNum j : ℝ) ^ 4 * (C * Real.exp (-ι)) := by
  refine ⟨2 ^ 201 ^ 4 + 1, by positivity, fun 𝒞 j hj ι μ hμ ↦
    (𝒞.sum_exp_neg_componentCredit_le hj ι hμ).trans (mul_le_mul_of_nonneg_right ?_
      (by positivity))⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact_mod_cast Nat.pow_le_pow_left (𝒞.num_r_le_cellNum hj) 4

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {n : ℕ} {hn : n ≤ S.k} {Bh C c₀ B : ℝ} {d : ℕ}
  {c : LargeFieldMassConstants}

/-- **The bound of the weight of the large-field terms for one density of a run** ([WL]
`eq:large-field-weight`, `eq:large-field-constants`), with the volumes of histories `R` of its
terms: from the bounds of the masses, the bound `C`
of the sum of the credits, the lower bound `(c₀ r^d)^{4 m⁴}` of the Haar volume of the ball of
fields and the number `N_n⁴ ≤ B y^{4r}` of sites, with `y = log ĝ_n⁻²` and `g_n ≥ e^{-y/2}`, the sum
over the terms whose label is not that of `ℓ₀` is at most `largeFieldRate` at `y` times the mass of
`ℓ₀`. -/
theorem HasHistoryMassBound.hasHistoryWeightBound
    {R : (S.historyDensity 𝔇 β x n hn).Index → RegionHistory S.cubeSystem n}
    (h : S.HasHistoryMassBound 𝔇 β x n hn R Bh c) (h1 : 1 ≤ n)
    (hC₀ : 0 ≤ C)
    (hC : ∀ ι μ : ℝ, 10 * 50 ^ 4 ≤ μ →
      open Classical in
      ∑ X with Cubes.IsTouchConn X, Real.exp (-S.cubeSystem.componentCredit hn ι μ X) ≤
        (S.cubeSystem.cellNum n : ℝ) ^ 4 * (C * Real.exp (-ι)))
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hH : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((c₀ * r ^ d) ^ (4 * S.cubeSystem.cellNum n ^ 4)) ≤
        haarField G (S.cubeSystem.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r})
    {y : ℝ} (hy : Real.log (S.ref n ^ (-2 : ℤ)) = y)
    (hg : Real.exp (-(y / 2)) ≤ (S.parameterSystem x).coupling n)
    (hB : (S.cubeSystem.cellNum n : ℝ) ^ 4 ≤ B * y ^ (4 * PC.r)) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasHistoryWeightBound hn R Bh
      (largeFieldRate
        (B * (2 * c.Cf + 4 * (-Real.log c₀ - d * Real.log (min c.cB 1)) + 2 * d)) (B * C)
        (c.cstar / 4) (4 * PC.r + 1) (2 * PC.p₁ - 14 * PC.r) y) := by
  obtain ⟨s, hs⟩ := h
  have hy₂ : 2 ≤ y := (S.two_le_log_ref n).trans_eq hy
  rw [hy] at hs
  have hb₀ : 0 < min c.cB 1 := lt_min c.cB_pos one_pos
  have hμ : (10 : ℝ) * 50 ^ 4 ≤ 2 * 52 ^ 4 * y ^ (4 * PC.r + 1) := by
    have h1 : (2 : ℝ) ^ 3 ≤ y ^ (4 * PC.r + 1) :=
      (pow_le_pow_right₀ one_le_two (by have := PC.two_le_r; omega)).trans
        (pow_le_pow_left₀ zero_le_two hy₂ _)
    linarith
  have hρ : min c.cB 1 * Real.exp (-(y / 2)) ≤ c.cB * (S.parameterSystem x).coupling n :=
    mul_le_mul (min_le_left _ _) hg (Real.exp_pos _).le c.cB_pos.le
  have hρ₁ : min c.cB 1 * Real.exp (-(y / 2)) ≤ 1 :=
    (mul_le_of_le_one_right hb₀.le (Real.exp_le_one_iff.2 (by linarith))).trans (min_le_right _ _)
  have hv := (hH _ (by positivity) hρ₁).trans
    (measure_mono (setOf_forall_mem_gaugeBall_mono (S.cubeSystem.cellNum n) hρ))
  have hm := hs.hasHistoryWeightBound h1
    (fun i ↦ (S.isSpaced_label_historyDensity 𝔇 β x n hn i).confinedRelics) (hC _ _ hμ)
    (by positivity) hv
  refine ⟨hm.1, hm.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
  exact exp_mul_div_le_largeFieldRate c.Cf_nonneg hC₀ hc₀ hc₀₁ hb₀ (min_le_right _ _)
    (one_le_two.trans hy₂) hB

/-- **The bound of the weight of the large-field terms for one density of a run** ([WL]
`eq:large-field-weight`, `eq:large-field-constants`), with the volumes read from the labels, for the
sum over the labelled terms `ℓ ≠ ℓ₀`; from `HasHistoryMassBound.hasHistoryWeightBound`. -/
theorem HasLargeFieldMassBound.tsum_indicator_le
    (h : S.HasLargeFieldMassBound 𝔇 β x n hn Bh c) (h1 : 1 ≤ n)
    (hC₀ : 0 ≤ C)
    (hC : ∀ ι μ : ℝ, 10 * 50 ^ 4 ≤ μ →
      open Classical in
      ∑ X with Cubes.IsTouchConn X, Real.exp (-S.cubeSystem.componentCredit hn ι μ X) ≤
        (S.cubeSystem.cellNum n : ℝ) ^ 4 * (C * Real.exp (-ι)))
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hH : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((c₀ * r ^ d) ^ (4 * S.cubeSystem.cellNum n ^ 4)) ≤
        haarField G (S.cubeSystem.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r})
    {y : ℝ} (hy : Real.log (S.ref n ^ (-2 : ℤ)) = y)
    (hg : Real.exp (-(y / 2)) ≤ (S.parameterSystem x).coupling n)
    (hB : (S.cubeSystem.cellNum n : ℝ) ^ 4 ≤ B * y ^ (4 * PC.r)) :
    (S.historyDensity 𝔇 β x n hn).labelledTerms.mass
        ((S.historyDensity 𝔇 β x n hn).trivialTerm hn) ≠ 0 ∧
      ∑' ℓ : (S.historyDensity 𝔇 β x n hn).labels,
          ({(S.historyDensity 𝔇 β x n hn).trivialTerm hn}ᶜ :
            Set (S.historyDensity 𝔇 β x n hn).labels).indicator (fun ℓ ↦
              (S.historyDensity 𝔇 β x n hn).labelledTerms.mass ℓ *
                ENNReal.ofReal (∏ X : ℓ.1.largeComponents, Real.exp (Bh *
                  ℓ.1.historyVolume ((S.cubeSystem.pi n ℓ.1.ord_le).unionSites X.1)))) ℓ ≤
        ENNReal.ofReal (largeFieldRate
            (B * (2 * c.Cf + 4 * (-Real.log c₀ - d * Real.log (min c.cB 1)) + 2 * d)) (B * C)
            (c.cstar / 4) (4 * PC.r + 1) (2 * PC.p₁ - 14 * PC.r) y) *
          (S.historyDensity 𝔇 β x n hn).labelledTerms.mass
            ((S.historyDensity 𝔇 β x n hn).trivialTerm hn) := by
  exact ((hasHistoryMassBound_label_iff.2 h).hasHistoryWeightBound h1 hC₀ hC hc₀ hc₀₁ hH hy hg
    hB).tsum_indicator_labelledTerms_le

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

open ConstructionConstants in
/-- **The number `y = log ĝ_{K'}⁻² = log u_{j_q}`** of the stopping step, as a function of `ḡ`
(with the value `log ḡ⁻²` for `ḡ` outside `(0, γ₀]`). -/
def stoppingLog (q : ℕ) (g : ℝ) : ℝ :=
  open Classical in
  if h : 0 < g ∧ g ≤ w.PC.γ₀ then Real.log ((tube h.1 h.2).upper (w.rg.stoppingIndex g q))
  else Real.log (g ^ (-2 : ℤ))

/-- `log ḡ⁻² ≤ y`: the upper end `u_n = ḡ⁻² + b' n + C_W` of the tube is at least `ḡ⁻²` ([WL], the
end of the proof of `prop:large-field-weight`: `ℓ_{K'} ≥ log ḡ⁻²`). -/
theorem log_zpow_le_stoppingLog (q : ℕ) {g : ℝ} (hg : 0 < g) :
    Real.log (g ^ (-2 : ℤ)) ≤ w.stoppingLog q g := by
  unfold stoppingLog
  split_ifs with h
  · refine Real.log_le_log (by positivity) ?_
    have := (ConstructionConstants.tube h.1 h.2).CW_nonneg
    have := mul_nonneg (ConstructionConstants.tube h.1 h.2).b'_pos.le
      (Nat.cast_nonneg (α := ℝ) (w.rg.stoppingIndex g q))
    unfold Tube.upper Tube.t
    rw [ConstructionConstants.tube_gbar]
    linarith
  · exact le_rfl

/-- **`y → ∞` as `ḡ → 0`** ([WL], the end of the proof of `prop:large-field-weight`:
`ℓ_{K'} ≥ log ḡ⁻²`). -/
theorem tendsto_stoppingLog (q : ℕ) : Tendsto (w.stoppingLog q) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ (eventually_mem_nhdsWithin.mono fun g hg ↦
    w.log_zpow_le_stoppingLog q hg) ?_
  simp only [Real.log_zpow]
  exact Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)

variable {w} {g : ℝ} {hg : 0 < g} {hle : g ≤ w.rg.constants.γ₀} {mT q K : ℕ}

/-- `log ĝ_{K'}⁻²` is `stoppingLog`: the scale of the stopping step is `j_q` steps below the unit
scale. -/
theorem log_ref_stoppingTubeSetting (hK : w.rg.stoppingIndex g q ≤ K) :
    Real.log ((w.stoppingTubeSetting hg hle mT q K hK).ref (K - w.rg.stoppingIndex g q) ^
      (-2 : ℤ)) = w.stoppingLog q g := by
  rw [ParameterConstants.TubeSetting.ref_zpow, stoppingLog, dite_eq_left ⟨hg, w.le_γ₀ hle⟩]
  congr 2
  exact Nat.sub_sub_self hK

/-- **The number of sites of the lattice of the stopping step** ([WL], the remark after
`prop:large-field-weight`: "`L^{j_q}` grows like `(log ḡ⁻²)^r`"): `N_q ≤ B y^r` with
`B = 2 L^{m_T + q} L³ M L 2^r`, by `L^{j_q - q} = L³ M R_{K'-1}`. -/
theorem cellNum_stoppingTubeSetting_le (hK : w.rg.stoppingIndex g q < K) :
    ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum
        (K - w.rg.stoppingIndex g q) : ℝ) ≤
      L ^ 3 * L ^ w.PC.m * (L * 2 ^ w.PC.r) * (2 * L ^ (mT + q)) *
        w.stoppingLog q g ^ w.PC.r := by
  have hg₁ : g ≤ 1 := (w.le_γ₀ hle).trans w.PC.γ₀_le_one
  set S := w.stoppingTubeSetting hg hle mT q K hK.le with hS
  have hqj : q ≤ w.rg.stoppingIndex g q := by
    rw [w.stoppingIndex_eq]
    exact StoppingData.level_le_stoppingIndex hg hg₁ q
  have hcell : S.cubeSystem.cellNum (K - w.rg.stoppingIndex g q) =
      L ^ (w.rg.stoppingIndex g q - q) * (2 * L ^ (mT + q)) := by
    rw [show w.rg.stoppingIndex g q - q = K - q - (K - w.rg.stoppingIndex g q) by omega]
    exact ParameterConstants.cellNum_levelTubeSetting (w.stoppingIndex_eq ▸ (by omega)) le_rfl
  have hpow : L ^ (w.rg.stoppingIndex g q - q) = L ^ 3 * L ^ w.PC.m *
      w.PC.stoppingData.cubeSize g (w.rg.stoppingIndex g q + 1) := by
    rw [w.stoppingIndex_eq]
    exact StoppingData.pow_stoppingIndex_sub hg hg₁ q
  -- `R_{K'-1} ≤ L (2 y)^r`
  have hR : (w.PC.stoppingData.cubeSize g (w.rg.stoppingIndex g q + 1) : ℝ) ≤
      L * (2 * w.stoppingLog q g) ^ w.PC.r := by
    have hlog := S.log_ref_le_two_mul_log_ref_succ (n := K - w.rg.stoppingIndex g q - 1)
      (by change _ < K - w.rg.stoppingIndex g q; omega)
    rw [show K - w.rg.stoppingIndex g q - 1 + 1 = K - w.rg.stoppingIndex g q by omega,
      log_ref_stoppingTubeSetting hK.le] at hlog
    have h₂ := S.two_le_log_ref (K - w.rg.stoppingIndex g q - 1)
    rw [S.ref_zpow, show S.K - (K - w.rg.stoppingIndex g q - 1) = w.rg.stoppingIndex g q + 1 by
      change K - _ = _; omega] at hlog h₂
    refine (StoppingData.cubeSize_lt (D := w.PC.stoppingData) (gbar := g)
      (w.rg.stoppingIndex g q + 1) (one_le_pow₀ (one_le_two.trans h₂))).le.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_two.trans h₂) hlog _)
      (Nat.cast_nonneg _)
  rw [hcell, hpow]
  push_cast
  calc (L : ℝ) ^ 3 * L ^ w.PC.m * w.PC.stoppingData.cubeSize g (w.rg.stoppingIndex g q + 1) *
        (2 * L ^ (mT + q))
      ≤ (L : ℝ) ^ 3 * L ^ w.PC.m * (L * (2 * w.stoppingLog q g) ^ w.PC.r) *
        (2 * L ^ (mT + q)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **The radius of the ball at the stopping step**: `g_{K'} ≥ ĝ_{K'} = e^{-y/2}`
([WL] `lem:tube-couplings`(i)). -/
theorem exp_neg_le_coupling_stoppingTubeSetting (hK : w.rg.stoppingIndex g q ≤ K) :
    Real.exp (-(w.stoppingLog q g / 2)) ≤
      ((w.stoppingTubeSetting hg hle mT q K hK).parameterSystem (w.rg.invSq K g)).coupling
        (K - w.rg.stoppingIndex g q) := by
  set S := w.stoppingTubeSetting hg hle mT q K hK with hS
  have hist : S.tube.IsHistory K (K - w.rg.stoppingIndex g q) (w.rg.invSq K g) :=
    isHistory_levelTubeSetting (by omega)
  have hx : 0 < w.rg.invSq K g (K - w.rg.stoppingIndex g q) :=
    (S.tube.lower_pos _).trans_le (hist.lower_le _ le_rfl)
  have hu : Real.exp (w.stoppingLog q g) = S.tube.upper (K - (K - w.rg.stoppingIndex g q)) := by
    rw [← log_ref_stoppingTubeSetting (mT := mT) (hg := hg) (hle := hle) hK,
      ParameterConstants.TubeSetting.ref_zpow, Real.exp_log (S.tube.upper_pos _)]
    rfl
  rw [ParameterConstants.TubeSetting.parameterSystem_coupling, Real.exp_neg]
  refine inv_anti₀ (Real.sqrt_pos.2 hx) ?_
  rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (w.stoppingLog q g / 2) = w.stoppingLog q g by push_cast; ring, hu]
  exact hist.le_upper _ le_rfl

/-- **The rate of the large-field terms at the stopping steps** ([WL] `prop:large-field-weight`,
`eq:large-field-constants`): for `p_⋆ > 4r + 1` there is a function `δ̄_LF ≥ 0`, tending to zero
with `ḡ`, such that the bounds `TubeSetting.HasHistoryMassBound` at a stopping step, for any
histories `R` of its terms and any coefficient `B_h`, give the bound
`DensityExpansion.HasHistoryWeightBound` of the terms with large fields by `δ̄_LF(ḡ)`.  Here
`δ̄_LF(ḡ) = largeFieldRate (stoppingLog q ḡ)`. -/
theorem exists_rate_hasHistoryWeightBound (w : P.WLConstruction T) (c : LargeFieldMassConstants)
    (hp : 4 * (w.PC.r : ℝ) + 1 < 2 * w.PC.p₁ - 14 * w.PC.r) (mT q : ℕ) :
    ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (K : ℕ)
        (hK : w.rg.stoppingIndex g q < K)
        (R : ((w.stoppingTubeSetting hg hle mT q K hK.le).historyDensity
            (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le))
            (w.flowCoeff hg hle K) (w.rg.invSq K g) (K - w.rg.stoppingIndex g q) le_rfl).Index →
          RegionHistory (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem
            (K - w.rg.stoppingIndex g q)) (Bh : ℝ),
        (w.stoppingTubeSetting hg hle mT q K hK.le).HasHistoryMassBound
            (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le))
            (w.flowCoeff hg hle K) (w.rg.invSq K g) (K - w.rg.stoppingIndex g q) le_rfl R Bh c →
          ((w.stoppingTubeSetting hg hle mT q K hK.le).historyDensity
            (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le))
            (w.flowCoeff hg hle K) (w.rg.invSq K g) (K - w.rg.stoppingIndex g q)
              le_rfl).toDensityExpansion.HasHistoryWeightBound le_rfl R Bh (δ g) := by
  obtain ⟨C, hC₀, hC⟩ := exists_sum_exp_neg_componentCredit_le
  obtain ⟨c₀, hc₀, hc₀₁, hH⟩ := exists_pow_le_haarField_gaugeBall G.lieInput_of_compactSpace
  set d := Module.finrank ℝ (GaugeGroup.LieSpace G.lieInput_of_compactSpace)
  set B : ℝ := (L ^ 3 * L ^ w.PC.m * (L * 2 ^ w.PC.r) * (2 * L ^ (mT + q))) ^ 4 with hB
  set δ : ℝ → ℝ := fun y ↦ largeFieldRate
    (B * (2 * c.Cf + 4 * (-Real.log c₀ - d * Real.log (min c.cB 1)) + 2 * d)) (B * C) (c.cstar / 4)
    (4 * w.PC.r + 1) (2 * w.PC.p₁ - 14 * w.PC.r) y
  have hcs := c.cstar_pos
  have hδ : ∀ y, 0 ≤ δ y := fun y ↦ largeFieldRate_nonneg (by positivity) _ _ _
  refine ⟨fun g ↦ δ (w.stoppingLog q g), fun g ↦ hδ _,
    (tendsto_largeFieldRate _ _ (by positivity) (by push_cast; exact hp)).comp
      (w.tendsto_stoppingLog q), fun g hg hle K hK R Bh h ↦ ?_⟩
  have hsites : ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum
      (K - w.rg.stoppingIndex g q) : ℝ) ^ 4 ≤ B * w.stoppingLog q g ^ (4 * w.PC.r) := by
    rw [hB, mul_comm 4 w.PC.r, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (cellNum_stoppingTubeSetting_le hK) 4
  exact h.hasHistoryWeightBound (Nat.sub_pos_of_lt hK) hC₀ (hC _ _ _) hc₀ hc₀₁ (hH _)
    (log_ref_stoppingTubeSetting hK.le) (exp_neg_le_coupling_stoppingTubeSetting hK.le) hsites

/-- **[WL] `prop:large-field-weight` from the bounds of the masses**: for `p_⋆ > 4r + 1` the bounds
`HasLargeFieldMassBound` of the masses of the terms at the stopping step give the weight of the
large-field terms, with the rate of `exists_rate_hasHistoryWeightBound`. -/
theorem HasLargeFieldMassBound.hasLargeFieldWeight {Bh : ℝ}
    {c : LargeFieldMassConstants} (h : w.HasLargeFieldMassBound Bh c)
    (hp : 4 * (w.PC.r : ℝ) + 1 < 2 * w.PC.p₁ - 14 * w.PC.r) : w.HasLargeFieldWeight Bh := by
  intro mT q hmq
  obtain ⟨δ, hδ, hlim, hrate⟩ := w.exists_rate_hasHistoryWeightBound c hp mT q
  refine ⟨δ, hδ, hlim, fun g hg hle E hE K hK D ↦ ?_⟩
  have hm := (hrate g hg hle K hK _ Bh
    (ParameterConstants.TubeSetting.hasHistoryMassBound_label_iff.2
      (h mT q hmq g hg hle E hE K hK))).tsum_indicator_labelledTerms_le
  exact StoppingTerms.largeFieldWeight_of_tsum_indicator_le (hδ _) hm.1 hm.2

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
