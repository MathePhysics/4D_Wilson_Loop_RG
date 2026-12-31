module

public import CoreLean.WilsonLoop.Core.LocalisedOperators
public import CoreLean.WilsonLoop.Core.TwoMoves

/-!
# The current of a base in the unit

The current `J(W)` of a base `W = e^{ia₀𝐒}U` is not bounded in the unit `a(x)`, because the divergence of
`D_U𝐒` is a second difference of `𝐒`. By Core, `eq:base-current`, it is `D^*K + p` with `K = D_U𝐒`, where
`a²‖K‖ ≤ Cτ` and `a³‖p‖ ≤ C(t + τ)`. The operators of the localised sequence have the divergence `D^*` at the
configuration with the form cut off at `Y`, and they read the current near `Ω'₁` only. The two-form is therefore
cut off at `Y` and `p` near `Ω'₁`.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.cutConfig`: the configuration with the form cut off at `Y`.
* `CoreLean.WilsonLoop.LocalisedSetting.curlForm`: the two-form `K`.
* `CoreLean.WilsonLoop.LocalisedSetting.currentRest`: the one-form `p`.

## Main statements

* `CoreLean.WilsonLoop.IsBaseRep.sq_mul_norm_curlForm_le`: the bound of `K` in the unit.
* `CoreLean.WilsonLoop.IsBaseRep.pow_three_mul_norm_currentRest_le`: the bound of `p` in the unit.

## References

* Core, `eq:base-current`, `eq:current-remainder`, `lem:collar-response`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- The configuration `e^{ia₀𝐒}U` with the form cut off at `Y`, at which the operators of the localised sequence
are taken. -/
def LocalisedSetting.cutConfig (𝔖 : LocalisedSetting he R he' R') (U : Config N S.size) (A : Form1 N S.size) :
    Config N S.size :=
  fun μ x ↦ expU (Complex.I • 𝔖.cutForm A μ x) * U μ x

/-- **The two-form `K = D_U𝐒`**, cut off at `Y`. -/
def LocalisedSetting.curlForm (𝔖 : LocalisedSetting he R he' R') (U : Config N S.size) (A : Form1 N S.size) :
    Form2 N S.size :=
  fun μ ν x ↦ if x ∈ 𝔖.Y then D1 (S.spacing 0 : ℂ) U A μ ν x else 0

/-- **The one-form `p`** of the current of a base: `J(W) - D^*K` on the bonds with an end in `Ω'₁`. -/
def LocalisedSetting.currentRest (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (U : Config N S.size)
    (A : Form1 N S.size) (W : Config N S.size) : Form1 N S.size :=
  fun μ x ↦ if x ∈ 𝔖.D'.Ω 1 ∨ x + unit S.size μ ∈ 𝔖.D'.Ω 1 then
    𝔖.cutCurrent hG W μ x - Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig U A) (𝔖.curlForm U A) μ x else 0

/-- `J = D^*K + p` on the bonds with an end in `Ω'₁`. -/
theorem LocalisedSetting.cutCurrent_eq (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size) {μ : Fin 4} {x : Site S.size}
    (hx : x ∈ 𝔖.D'.Ω 1 ∨ x + unit S.size μ ∈ 𝔖.D'.Ω 1) :
    𝔖.cutCurrent hG W μ x = Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig U A) (𝔖.curlForm U A) μ x +
      𝔖.currentRest hG U A W μ x := by
  unfold LocalisedSetting.currentRest
  rw [ite_eq_left hx]
  abel

/-- `K` is antisymmetric. -/
theorem LocalisedSetting.curlForm_antisymm (𝔖 : LocalisedSetting he R he' R') (U : Config N S.size)
    (A : Form1 N S.size) (μ ν : Fin 4) (x : Site S.size) :
    𝔖.curlForm U A ν μ x = -𝔖.curlForm U A μ ν x := by
  unfold LocalisedSetting.curlForm
  split_ifs
  · unfold D1; abel
  · rw [neg_zero]

/-- `N(c; y)` in a unit which is larger by the factor `L` at most. -/
theorem unitNorm_le_sq_mul_unitNorm {U : Config N S.size} {c : Form1 N S.size} {a a' : ℝ} {y : Site S.size}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : a ≤ S.L * a') :
    unitNorm U c a y ≤ (S.L : ℝ) ^ 2 * unitNorm U c a' y := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  refine (unitNorm_mono_unit ha h).trans ?_
  unfold unitNorm
  have h₁ : (S.L : ℝ) * (a' * ‖fun μ ↦ c μ y‖) ≤ (S.L : ℝ) ^ 2 * (a' * ‖fun μ ↦ c μ y‖) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL two_ne_zero) (by positivity)
  calc _ = (S.L : ℝ) * (a' * ‖fun μ ↦ c μ y‖) +
        (S.L : ℝ) ^ 2 * (a' ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i y‖) := by ring
    _ ≤ _ := by linarith only [h₁]

/-- **The bound of `K` in the unit**: `a(x)²‖K(x)‖ ≤ 2τ`. -/
theorem IsBaseRep.sq_mul_norm_curlForm_le {hG : G.LieInput} {βd τ : ℝ} {U W : Config N S.size}
    {A : Form1 N S.size} (hτ : 0 ≤ τ) (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ ν : Fin 4) (x : Site S.size) :
    𝔖.D.spacingAt x ^ 2 * ‖𝔖.curlForm U A μ ν x‖ ≤ 2 * τ := by
  unfold LocalisedSetting.curlForm
  split_ifs with hx
  · have ha := 𝔖.D.spacingAt_pos x
    have h₁ := hW.unitNorm_le x hx
    unfold unitNorm at h₁
    have h₂ : ∀ i j, ‖Dfw (S.spacing 0 : ℂ) U i (A j) x‖ ≤ ‖fun q ↦ gradU (S.spacing 0 : ℂ) U A q x‖ :=
      fun i j ↦ norm_le_pi_norm (fun q ↦ gradU (S.spacing 0 : ℂ) U A q x) (i, j)
    have h₃ : ‖D1 (S.spacing 0 : ℂ) U A μ ν x‖ ≤ 2 * ‖fun q ↦ gradU (S.spacing 0 : ℂ) U A q x‖ := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [h₂ μ ν, h₂ ν μ]
    have h₄ : 0 ≤ 𝔖.D.spacingAt x * ‖fun μ ↦ A μ x‖ := by positivity
    have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (𝔖.D.spacingAt x))
    linarith only [h₁, h₄, h₅]
  · rw [norm_zero, mul_zero]; positivity

/-- **The bound of `p` in the unit** (Core, `eq:base-current`): `a(x)³‖p(x)‖ ≤ (49L³ + 512NL²)(t + τ)`, if `t`
and `τ` are small in terms of `L` and `N`. -/
theorem IsBaseRep.pow_three_mul_norm_currentRest_le [NeZero N] {hG : G.LieInput}
    (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R * S.L ^ e) (hcol : 𝔖.D'.HasCollar 𝔖.Y) {βd t τ : ℝ}
    (ht : 0 ≤ t) (htN : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ)
    (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * Real.sqrt N)) {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U)
    {A : Form1 N S.size} {W : Config N S.size} (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W)
    (μ : Fin 4) (x : Site S.size) :
    𝔖.D.spacingAt x ^ 3 * ‖𝔖.currentRest hG (U.extend 1).toConfig A W μ x‖ ≤
      (49 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (t + τ) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  unfold LocalisedSetting.currentRest
  split_ifs with hin
  swap
  · rw [norm_zero, mul_zero]; positivity
  -- the sites near the bond lie in `Y`
  have h1L : 2 ≤ 2 * S.L := Nat.le_mul_of_pos_right 2 S.L_pos
  have hY : ∀ w, dinf w x ≤ 1 → w ∈ 𝔖.Y := fun w hw ↦ by
    rcases hin with h | h
    · exact hcol w x h (hw.trans (by omega))
    · refine hcol w _ h ((dinf_triangle w x _).trans ?_)
      have h₁ := dinf_add_unit x μ
      rw [dinf_comm] at h₁
      omega
  have hxY : x ∈ 𝔖.Y := hY x (by simp)
  have hxμ : x + unit S.size μ ∈ 𝔖.Y := hY _ (dinf_add_unit x μ)
  have hb : (μ, x) ∈ innerBondsIn 𝔖.X := 𝔖.mem_innerBondsIn_X hxY μ
  have hback : ∀ ν : Fin 4, x - unit S.size ν ∈ 𝔖.Y := fun ν ↦ by
    refine hY _ ?_
    rw [dinf_comm]
    exact (dinf_le_d1 _ _).trans (WalkLocal.d1_sub_unit_le x ν)
  -- the units near `x`
  have hk := Nat.one_le_pow (𝔖.D.toDomSeq.sc x) S.L S.L_pos
  have hRM' : (𝔖.D.toDomSeq.L : ℝ) ≤ 𝔖.D.toDomSeq.RM := by
    rw [𝔖.D.toDomSeq_RM]; exact_mod_cast hRM
  have hunit : ∀ y, dinf y x ≤ 1 → 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt y := fun y hy ↦ by
    have h₁ : 𝔖.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc y + 1 :=
      𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' (x := y) (y := x) (hy.trans hk)
    change S.spacing (𝔖.D.toDomSeq.sc x) ≤ S.L * S.spacing (𝔖.D.toDomSeq.sc y)
    rw [← S.spacing_succ]
    exact S.spacing_monotone h₁
  have hnorm : ∀ y, dinf y x ≤ 1 → unitNorm (U.extend 1).toConfig A (𝔖.D.spacingAt x) y ≤ (S.L : ℝ) ^ 2 * τ :=
    fun y hy ↦ (unitNorm_le_sq_mul_unitNorm ha.le (𝔖.D.spacingAt_pos y).le (hunit y hy)).trans
      (mul_le_mul_of_nonneg_left (hW.unitNorm_le y (hY y hy)) (sq_nonneg _))
  have hstar : ∀ ν : Fin 4, ∀ y ∈ ({x, x - unit S.size ν} : Finset (Site S.size)), dinf y x ≤ 1 := fun ν y hy ↦ by
    rcases mem_insert.1 hy with rfl | hy
    · simp
    · rw [mem_singleton.1 hy, dinf_comm]
      exact (dinf_le_d1 _ _).trans (WalkLocal.d1_sub_unit_le x ν)
  have hF := hU.mem_regularFields
  -- the current of the reference field
  have hJU : 𝔖.D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * t := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 𝔖.D.toDomSeq.sc x - 1 := ⟨_, rfl⟩
    have h₁ : 𝔖.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc (x + unit S.size μ) + 1 :=
      𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' (x := x + unit S.size μ) (y := x)
        ((dinf_add_unit x μ).trans hk)
    have hJ := hF.2 j (hj ▸ (Nat.sub_le _ _).trans (𝔖.D.toDomSeq.sc_le x)) (μ, x) hb
      (mem_bondsIn.2 ⟨(𝔖.D.toDomSeq.mem_iff x j).2 (hj ▸ Nat.sub_le _ _),
        (𝔖.D.toDomSeq.mem_iff (x + unit S.size μ) j).2 (by omega)⟩)
    have hsp : 𝔖.D.spacingAt x ≤ S.L * S.spacing j := by
      rw [← S.spacing_succ]; exact S.spacing_monotone (by omega)
    have := S.spacing_pos j
    refine (mul_le_mul (pow_le_pow_left₀ ha.le hsp 3) hJ (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  -- the remainder of the current
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hrem := pow_mul_norm_currentRemainder_expMul_le (A := 0) (c := A) (τ := 0) (a := 𝔖.D.spacingAt x)
    (D := 𝔖.X) hG hGc (U.extend 1).isGField_toConfig (S.spacing_monotone (Nat.zero_le _))
    (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) hW.form_mem hb
    (fun _ _ _ _ ↦ unitNorm_zero.le) (fun ν _ y hy ↦ hnorm y (hstar ν y hy))
    (fun ν hν y hy ↦ 𝔖.D.plaqDev_extend_le_of_mem_plaqCorners hG ht hF 1
      (S.L_pos.trans_le hRM) hν ((mem_insert.1 hy).elim
        (fun e ↦ e ▸ (mem_innerBondsIn.1 hb ν hν).1)
        fun e ↦ (mem_singleton.1 e) ▸ (mem_innerBondsIn.1 hb ν hν).2)
      (by rcases mem_insert.1 hy with rfl | hy
          · simp [plaqCorners]
          rw [mem_singleton.1 hy]; simp [plaqCorners]))
    htN (by norm_num) (by rw [mul_zero, add_zero, le_div_iff₀ (by positivity)]
                          linarith only [htN]) hτN
  rw [expMul_zero_left] at hrem
  -- the divergence at the cut-off configuration
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k : ℝ, k = 2 * τ * (S.L : ℝ) ^ 2 / 𝔖.D.spacingAt x ^ 2 := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  have hk₀ : 0 ≤ k := by rw [hk']; positivity
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h48 : (S.L : ℝ) ^ 2 * τ ≤ 1 / 48 := hτN.trans (by gcongr; linarith only [hN₁])
  have hAn : ∀ ν y, dinf y x ≤ 1 → ‖A ν y‖ ≤ g := fun ν y hy ↦ by
    have h₁ := hnorm y hy
    unfold unitNorm at h₁
    have h₂ : 0 ≤ 𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A i y‖ := by
      positivity
    rw [hg, le_div_iff₀ ha, mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun κ ↦ A κ y) ν) ha.le).trans (by linarith only [h₁, h₂])
  have hKn : ∀ κ ν y, dinf y x ≤ 1 → ‖D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A κ ν y‖ ≤ k :=
    fun κ ν y hy ↦ by
      have h₁ := hW.sq_mul_norm_curlForm_le hτ κ ν y
      unfold LocalisedSetting.curlForm at h₁
      rw [ite_eq_left (hY y hy)] at h₁
      rw [hk', le_div_iff₀ (by positivity), mul_comm]
      have h₂ := pow_le_pow_left₀ ha.le (hunit y hy) 2
      calc _ ≤ (S.L * 𝔖.D.spacingAt y) ^ 2 * ‖D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A κ ν y‖ :=
            mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
        _ = (S.L : ℝ) ^ 2 *
            (𝔖.D.spacingAt y ^ 2 * ‖D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A κ ν y‖) := by ring
        _ ≤ (S.L : ℝ) ^ 2 * (2 * τ) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
        _ = _ := by ring
  have hsmall : S.spacing 0 * g ≤ 1 / 32 := by
    have h₁ : S.spacing 0 * g ≤ 𝔖.D.spacingAt x * g :=
      mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) hg₀
    have h₂ : 𝔖.D.spacingAt x * g = (S.L : ℝ) ^ 2 * τ := by rw [hg]; exact mul_div_cancel₀ _ ha.ne'
    linarith only [h₁, h₂, h48]
  have hdiff : ‖Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
        (𝔖.curlForm (U.extend 1).toConfig A) μ x -
      Ds2 (S.spacing 0 : ℂ) (U.extend 1).toConfig (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A) μ x‖ ≤
      24 * g * k := by
    have e₁ : Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
          (𝔖.curlForm (U.extend 1).toConfig A) μ x -
        Ds2 (S.spacing 0 : ℂ) (U.extend 1).toConfig (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A) μ x =
        ∑ ν, if ν ≠ μ then
          Dbw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) ν
              (𝔖.curlForm (U.extend 1).toConfig A ν μ) x -
            Dbw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν
              (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ) x else 0 := by
      simp only [Ds2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by split_ifs <;> simp
    rw [e₁]
    refine (norm_sum_ne_le (B := 8 * g * k) fun ν hν ↦ ?_).trans_eq (by ring)
    have hyν : dinf (x - unit S.size ν) x ≤ 1 := hstar ν _ (by simp)
    have e₂ : 𝔖.cutConfig (U.extend 1).toConfig A ν (x - unit S.size ν) =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • A ν (x - unit S.size ν)) *
          (U.extend 1).toConfig ν (x - unit S.size ν) := by
      unfold LocalisedSetting.cutConfig LocalisedSetting.cutForm
      rw [ite_eq_left ⟨hback ν, by rw [sub_add_cancel]; exact hxY⟩, smul_smul]
    have e₃ : 𝔖.curlForm (U.extend 1).toConfig A ν μ (x - unit S.size ν) =
        D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ (x - unit S.size ν) := ite_eq_left (hback ν)
    have e₄ : 𝔖.curlForm (U.extend 1).toConfig A ν μ x =
        D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ x := ite_eq_left hxY
    have h₁ := RetainedSmallField.dbw_moved_le (G := G) h₀
      ((mul_le_mul_of_nonneg_left (hAn ν _ hyν) h₀.le).trans hsmall)
      ((U.extend 1).isGField_toConfig ν (x - unit S.size ν))
      (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ (x - unit S.size ν))
      (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ x)
    have h₂ : Dbw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) ν
          (𝔖.curlForm (U.extend 1).toConfig A ν μ) x =
        (S.spacing 0 : ℂ)⁻¹ • (Ad ((expU ((Complex.I * (S.spacing 0 : ℂ)) • A ν (x - unit S.size ν)) *
            (U.extend 1).toConfig ν (x - unit S.size ν))⁻¹)
          (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ (x - unit S.size ν)) -
          D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A ν μ x) := by
      rw [← e₂, ← e₃, ← e₄]; rfl
    rw [h₂]
    refine le_trans h₁ ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hAn ν _ hyν) (by norm_num)) (hKn ν μ _ hyν) (norm_nonneg _)
      (by positivity)
  -- the sum
  have hsplit : 𝔖.cutCurrent hG W μ x - Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
        (𝔖.curlForm (U.extend 1).toConfig A) μ x =
      current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x +
        currentRemainder (S.spacing 0 : ℂ) hG (U.extend 1).toConfig A μ x -
        (Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
            (𝔖.curlForm (U.extend 1).toConfig A) μ x -
          Ds2 (S.spacing 0 : ℂ) (U.extend 1).toConfig
            (D1 (S.spacing 0 : ℂ) (U.extend 1).toConfig A) μ x) := by
    have h₁ : 𝔖.cutCurrent hG W μ x =
        current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) μ x := by
      unfold LocalisedSetting.cutCurrent
      rw [ite_eq_left ⟨hxY, hxμ⟩]
      exact current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hW.eq hb
    rw [h₁, current_expMul]
    simp only [Pi.add_apply]
    abel
  rw [hsplit]
  have h₁ := (norm_sub_le _ _).trans (add_le_add (norm_add_le
    (current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x)
    (currentRemainder (S.spacing 0 : ℂ) hG (U.extend 1).toConfig A μ x)) hdiff)
  refine (mul_le_mul_of_nonneg_left h₁ (pow_pos ha 3).le).trans ?_
  have h₂ : 𝔖.D.spacingAt x ^ 3 * (24 * g * k) = 48 * (S.L : ℝ) ^ 2 * τ * ((S.L : ℝ) ^ 2 * τ) := by
    rw [hg, hk']; field_simp; ring
  have h₃ : 48 * (S.L : ℝ) ^ 2 * τ * ((S.L : ℝ) ^ 2 * τ) ≤ 48 * (S.L : ℝ) ^ 2 * τ * (1 / 48) :=
    mul_le_mul_of_nonneg_left h48 (by positivity)
  have h₄ : (S.L : ℝ) ^ 2 * τ ≤ (S.L : ℝ) ^ 3 * τ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hτ
  have h₅ : 0 ≤ 512 * (N : ℝ) * (S.L : ℝ) ^ 2 * t := by positivity
  have h₆ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  have h₇ : 0 ≤ (S.L : ℝ) ^ 3 * τ := by positivity
  rw [mul_add, mul_add, h₂]
  linarith only [hJU, hrem, h₃, h₄, h₅, h₆, h₇]

end CoreLean.WilsonLoop
