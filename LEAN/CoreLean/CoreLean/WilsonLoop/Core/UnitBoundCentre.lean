module

public import CoreLean.WilsonLoop.Core.UnitBound

/-!
# Bounds of a form in a ball from the bounds at its centre

Core, `eq:unit-norms`, `eq:chain-sources`: the numbers `N(c; x)` and `[c]_β(x)` at a site bound the form in the ball of one unit around the site, and a form is not larger in a smaller unit.

* `IsUnitBoundAt.of_centre`: the bound in the ball.
* `IsUnitBoundAt.smallerUnit`: the change to a smaller unit and exponent.
* `IsUnitCutoff.smaller`: a cut-off in a smaller unit.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ} {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {c : Form1 N S.size} {h j n r : ℕ} {β β' ν m M κ : ℝ} {x : Site S.size}

/-- **The bounds in the unit `a₀` from the values** (Core, `eq:unit-norms`): if `a₀‖c‖ ≤ v` at the sites within the distance two of `x`, then in the unit `a₀` the numbers `N(c; ·)` are at most `3v` in the ball of radius one, and the first differences have the Hölder bound `4v` from `x` for every exponent. -/
theorem IsUnitBoundAt.of_values (hU : IsGField G U) {v : ℝ} (hv : 0 ≤ v) (h : ∀ p, dinf x p ≤ 2 → ∀ i, S.spacing 0 * ‖c i p‖ ≤ v) :
    IsUnitBoundAt S U c 0 (S.L ^ 0) β x (3 * v) (4 * v) := by
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hgrad (p : Site S.size) (hp : dinf x p ≤ 1) (i : Fin 4 × Fin 4) : S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i p‖ ≤ 2 * v := by
    have h₁ : dinf x (p + unit _ i.1) ≤ 2 := by
      have k₁ := dinf_triangle x p (p + unit _ i.1)
      have k₂ := dinf_add_unit p i.1
      rw [dinf_comm] at k₂
      omega
    have h₂ := norm_sub_le (Ad (U i.1 p) (c i.2 (p + unit _ i.1))) (c i.2 p)
    rw [G.opNorm_Ad (hU i.1 p), norm_Ad_sub_eq] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ ha₀.le
    rw [← mul_assoc, ← sq, mul_add] at h₃
    linarith only [h₃, h _ h₁ i.2, h p (hp.trans one_le_two) i.2]
  refine ⟨fun p hp ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · rw [pow_zero] at hp
    have hp' : dinf x p ≤ 1 := (dinf_le_d1 x p).trans hp
    exact (unitNorm_le_add ha₀.le hv (mul_nonneg zero_le_two hv) (h p (hp'.trans one_le_two)) (hgrad p hp')).trans_eq (by ring)
  · rw [pow_zero] at hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with h0 | h1
    · obtain ⟨-, hend, hlen⟩ := hγ
      rw [h0] at hlen
      obtain rfl := List.length_eq_zero_iff.1 hlen
      obtain rfl : x = z := hend
      have h₁ : gradIncrement U c x x [] = 0 := by
        rw [gradIncrement, norm_eq_zero]
        funext i
        simp [Config.hol, Ad]
      rw [h₁, mul_zero]
      positivity
    · have hz' : dinf x z ≤ 1 := (dinf_le_d1 x z).trans hz
      rw [h1, pow_zero, Nat.cast_one, div_one, Real.one_rpow, mul_one, gradIncrement, ← le_div_iff₀' (pow_pos ha₀ 2)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [le_div_iff₀' (pow_pos ha₀ 2)]
      have h₂ := norm_sub_le (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z)) (gradU (S.spacing 0 : ℂ) U c i x)
      rw [G.opNorm_Ad (hU.hol_mem γ)] at h₂
      have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.spacing 0))
      rw [mul_add] at h₃
      linarith only [h₃, hgrad z hz' i, hgrad x ((dinf_self x).trans_le zero_le_one) i]

/-- **The bounds in a ball from the numbers at its centre** (Core, `eq:unit-norms`): if `N(c; x) ≤ ν` in the unit `a_j`, and the first differences have the Hölder bound `ν` from `x` within the distance `r ≤ L^j`, then `N(c; ·) ≤ 5ν` in this ball. -/
theorem IsUnitBoundAt.of_centre (hU : IsGField G U) (hβ : 0 ≤ β) (hr : r ≤ S.L ^ j) (h₁ : unitNorm U c (S.spacing j) x ≤ ν)
    (h₂ : ∀ z γ, IsShortest x z γ → d1 x z ≤ r → S.spacing j ^ 2 * gradIncrement U c x z γ ≤ ν * ((d1 x z : ℝ) / S.L ^ j) ^ β) : IsUnitBoundAt S U c j r β x (5 * ν) ν := by
  refine ⟨fun z hz ↦ ?_, h₂⟩
  have ha₀ : 0 < S.spacing j := S.spacing_pos j
  have hν : 0 ≤ ν := (unitNorm_nonneg ha₀.le).trans h₁
  have hL₀ : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  have hgrad (p : Site S.size) (hp : d1 x p ≤ r) (i : Fin 4 × Fin 4) : S.spacing j ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i p‖ ≤ 2 * ν := by
    have k₁ : S.spacing j ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖ ≤ ν := (sq_mul_norm_gradU_le_unitNorm (U := U) (c := c) ha₀.le i).trans h₁
    obtain ⟨γ, hγ⟩ := exists_shortest x p
    have hq : ((d1 x p : ℝ) / S.L ^ j) ^ β ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hL₀).2 (by exact_mod_cast hp.trans hr)) hβ
    have k₂ : S.spacing j ^ 2 * gradIncrement U c x p γ ≤ ν := (h₂ p γ hγ hp).trans (mul_le_of_le_one_right hν hq)
    have k₃ : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i p) - gradU (S.spacing 0 : ℂ) U c i x‖ ≤ gradIncrement U c x p γ :=
      norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i p) - gradU (S.spacing 0 : ℂ) U c i x) i
    have k₄ := norm_le_insert' (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i p)) (gradU (S.spacing 0 : ℂ) U c i x)
    rw [G.opNorm_Ad (hU.hol_mem γ)] at k₄
    have k₅ := mul_le_mul_of_nonneg_left (k₄.trans (add_le_add_right k₃ _)) (sq_nonneg (S.spacing j))
    rw [mul_add] at k₅
    linarith only [k₁, k₂, k₅]
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  refine (unitNorm_le_add ha₀.le (p := 3 * ν) (q := 2 * ν) (by positivity) (by positivity) (fun μ ↦ ?_) (hgrad z hz)).trans_eq (by ring)
  have k₁ := norm_transport_sub_le hU hγ (f := c μ) (δ := S.spacing 0 * (2 * ν / S.spacing j ^ 2)) fun p hp κ ↦ by
    rw [norm_Ad_sub_eq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (sq_pos_of_pos ha₀)).2 (hgrad p (hp.trans hz) _)) (S.spacing_pos 0).le
  have k₂ := norm_le_insert' (Ad (U.hol γ) (c μ z)) (c μ x)
  rw [G.opNorm_Ad (hU.hol_mem γ)] at k₂
  have k₃ : S.spacing 0 * d1 x z / S.spacing j ≤ 1 := by
    rw [Scales.spacing_zero_mul_div_spacing]
    exact (div_le_one hL₀).2 (by exact_mod_cast hz.trans hr)
  have k₄ : S.spacing j * ‖c μ x‖ ≤ ν := (mul_norm_le_unitNorm (U := U) (c := c) ha₀.le μ).trans h₁
  calc S.spacing j * ‖c μ z‖ ≤ S.spacing j * (‖c μ x‖ + d1 x z * (S.spacing 0 * (2 * ν / S.spacing j ^ 2))) :=
        mul_le_mul_of_nonneg_left (k₂.trans (add_le_add_right k₁ _)) ha₀.le
    _ = S.spacing j * ‖c μ x‖ + S.spacing 0 * d1 x z / S.spacing j * (2 * ν) := by field_simp
    _ ≤ ν + 1 * (2 * ν) := add_le_add k₄ (mul_le_mul_of_nonneg_right k₃ (by positivity))
    _ = 3 * ν := by ring

/-- The form `0` has the bounds `0`. -/
theorem isUnitBoundAt_zero : IsUnitBoundAt S U (0 : Form1 N S.size) j r β x 0 0 :=
  ⟨fun _ _ ↦ unitNorm_zero.le, fun _ _ _ _ ↦ by rw [gradIncrement_zero, mul_zero, zero_mul]⟩

/-- A cut-off in the unit `a_n` is one in every smaller unit. -/
theorem IsUnitCutoff.smaller {φ : Site S.size → ℝ} (H : IsUnitCutoff S n κ φ) (hhn : h ≤ n) : IsUnitCutoff S h κ φ := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hp : (S.L : ℝ) ^ h ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL₁ hhn
  exact ⟨H.mem_Icc, fun x μ ↦ (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (H.diff_le x μ),
    fun x μ ν ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (abs_nonneg _)).trans (H.second_diff_le x μ ν)⟩

/-- The function `1` is a cut-off without differences. -/
theorem isUnitCutoff_one : IsUnitCutoff S h 0 fun _ ↦ 1 :=
  ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by rw [sub_self, abs_zero, mul_zero], fun _ _ _ ↦ by rw [sub_self, abs_zero, mul_zero]⟩

/-- **The bounds in a smaller unit** `a_h ≤ a_n` and with a smaller exponent: both are multiplied by `a_h/a_n`. -/
theorem IsUnitBoundAt.smallerUnit (hU : IsGField G U) (hhn : h ≤ n) (hr : r ≤ S.L ^ h) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ₁ : β ≤ 1) (hM : 0 ≤ M) (H : IsUnitBoundAt S U c n r β' x m M) :
    IsUnitBoundAt S U c h r β x (S.spacing h / S.spacing n * m) (S.spacing h / S.spacing n * M) := by
  have k := H.scaleForm (φ := fun _ ↦ 1) (κ := 0) hU isUnitCutoff_one hhn hr hβ₀ hβ hβ₁ hM
  have e : CoreLean.WilsonLoop.scaleForm (fun _ ↦ ((1 : ℝ) : ℂ)) c = c := by
    funext μ y
    change ((1 : ℝ) : ℂ) • c μ y = c μ y
    rw [Complex.ofReal_one, one_smul]
  rw [e] at k
  exact k.mono (by rw [add_zero, one_mul]) (by rw [mul_zero, zero_mul, add_zero])

/-- **The bounds in the ball of the unit from the numbers of a setting**, at a site whose ball lies in `X` (it need not lie in `Y'`): if `N(c; x) + [c]_β(x) ≤ ν`, then `N(c; ·) ≤ 5ν` in the ball. -/
theorem LocalisedSetting.isUnitBoundAt_of_forall_mem_X {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'} (hU : IsGField G U) (hβ : 0 ≤ β) (hj : 𝔖.D.toDomSeq.sc x = j)
    (hX : ∀ z, d1 x z ≤ S.L ^ j → z ∈ 𝔖.X) (h : unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x ≤ ν) : IsUnitBoundAt S U c j (S.L ^ j) β x (5 * ν) ν := by
  subst hj
  have h₁ : unitNorm U c (𝔖.D.spacingAt x) x ≤ ν := (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans h
  have h₂ : 𝔖.unitHolder β U c x ≤ ν := (le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans h
  have hν : 0 ≤ ν := LocalisedSetting.unitHolder_nonneg.trans h₂
  refine IsUnitBoundAt.of_centre (j := 𝔖.D.toDomSeq.sc x) hU hβ le_rfl h₁ fun z γ hγ hz ↦ ?_
  rcases eq_or_ne x z with rfl | hne
  · rw [gradIncrement_of_d1_eq_zero hγ (d1_self x), mul_zero]
    positivity
  · exact (LocalisedSetting.unitHolder_le_iff (𝔖 := 𝔖) hν).1 h₂ z (hX z hz) γ hne hz hγ

/-- The numbers of a setting from the bounds in the ball. -/
theorem IsUnitBoundAt.unitNorm_add_unitHolder_le {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'} (hj : 𝔖.D.toDomSeq.sc x = j) (hM : 0 ≤ M) (H : IsUnitBoundAt S U c j (S.L ^ j) β x m M) :
    unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x ≤ m + M := by
  have h := H.unitNorm_le_and_unitHolder_le (𝔖 := 𝔖) hM hj
  exact add_le_add h.1 h.2

end CoreLean.WilsonLoop

end
