module

public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The numbers of a failed deviation test — `eq:deviation-a-star`, `eq:deviation-radius`

`lem:deviation-test-action` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6) bounds
from below the action of a configuration near a cube `□'` at which the test of the deviation of a
step fails, together with the weight of the gauge fixing there, by `γ₀ ϑ_n² / (8 N_G)`.  It holds
for the constants `2a_⋆` of regularity up to a number `a_𝖰` (`eq:deviation-a-star`), the largest
number below which a list of upper bounds on `a` holds, and on a neighbourhood of `□'` of a radius
`r_𝖰` (`eq:deviation-radius`).  This file states both.

## Main definitions

* `CoreLean.WilsonLoop.deviationEps`, `CoreLean.WilsonLoop.deviationBStar`: the numbers
  `ε''(a) = 4 L⁴ B₃ a` and `b_⋆(a) = 5800 √N L² B₃ ε''(a)`.
* `CoreLean.WilsonLoop.DeviationThresholds`: the thresholds which other results of the Core choose
  (the hypothesis of `lem:block-bond-comparison`, and the upper bounds on `b_⋆` of the expansion
  of the action and of the plaquettes outside the neighbourhood).
* `CoreLean.WilsonLoop.DeviationExplicitConstants`: the explicit conditions of
  `eq:deviation-a-star` on `a`; `CoreLean.WilsonLoop.DeviationActionConstants`: all of them.
* `CoreLean.WilsonLoop.deviationBondCount`, `CoreLean.WilsonLoop.deviationRadius`: `N_𝒪` and `r_𝖰`.

## Main statements

* `CoreLean.WilsonLoop.exists_pos_deviationActionConstants`: some `a_𝖰 > 0` satisfies
  `eq:deviation-a-star` together with every `0 < a ≤ a_𝖰`.
* `CoreLean.WilsonLoop.mul_exp_neg_deviationRadius_le`: the choice of `r_𝖰` makes the loss of the
  plaquettes outside the neighbourhood at most `γ₀ ϑ² / (8 N_G)`.

## Implementation notes

* **`a_𝖰`.**  The Core takes `a_𝖰` to be the largest number with the property; what is used is
  that the conditions hold for all `0 < a ≤ a_𝖰`, which `exists_pos_deviationActionConstants`
  gives, for some `a_𝖰 > 0`.
* **The conditions of other results.**  The Core asks `b_⋆ ≤ ¼ a₈`, `b_⋆ ≤ ½ r_*`,
  `b_⋆ ≤ 1/(4096 B₆ c₁(½, δ₂))`, `C_V b_⋆ ≤ ¼ γ₀`, that `ε₁ = b_⋆` satisfies the conditions of
  `thm:background-field`, `thm:unit-lattice`, `def:step-setting`(iii) and `lem:remainder-local`,
  and that `2400 √N L² B₃ ε''` satisfies the hypothesis of `lem:block-bond-comparison`.  These
  numbers and conditions belong to results which are not formalised here; each is an upper bound
  on `a` by a positive number, and the results which use them (the named steps of
  `lem:deviation-test-action`, `Core/DeviationTestAction.lean`) state the existence of that
  number.  `DeviationThresholds` carries the numbers, and `DeviationActionConstants` the bounds.
* **`N_G`** is the matrix dimension `N` of the normalised trace `tr = N⁻¹ Tr` (Core, before
  `lem:fluctuation-factor`).

## References

* Core, `eq:deviation-a-star`, `lem:deviation-test-action`, `eq:deviation-radius`,
  `lem:block-bond-comparison`.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The numbers `ε''` and `b_⋆` -/

/-- **`ε''(a) = 4 L⁴ B₃ a`** (Core, before `eq:deviation-a-star`). -/
def deviationEps (L : ℕ) (B₃ a : ℝ) : ℝ := 4 * L ^ 4 * B₃ * a

/-- **`b_⋆(a) = 5800 √N L² B₃ ε''(a)`** (Core, before `eq:deviation-a-star`). -/
def deviationBStar (N L : ℕ) (B₃ a : ℝ) : ℝ :=
  5800 * Real.sqrt N * L ^ 2 * B₃ * deviationEps L B₃ a

theorem deviationEps_nonneg {L : ℕ} {B₃ a : ℝ} (hB : 0 ≤ B₃) (ha : 0 ≤ a) :
    0 ≤ deviationEps L B₃ a := by
  unfold deviationEps; positivity

theorem deviationBStar_nonneg {N L : ℕ} {B₃ a : ℝ} (hB : 0 ≤ B₃) (ha : 0 ≤ a) :
    0 ≤ deviationBStar N L B₃ a := by
  have := deviationEps_nonneg (L := L) hB ha
  unfold deviationBStar; positivity

theorem deviationEps_eq (L : ℕ) (B₃ a : ℝ) : deviationEps L B₃ a = (4 * L ^ 4 * B₃) * a := rfl

theorem deviationBStar_eq (N L : ℕ) (B₃ a : ℝ) :
    deviationBStar N L B₃ a = (5800 * Real.sqrt N * L ^ 2 * B₃ * (4 * L ^ 4 * B₃)) * a := by
  rw [deviationBStar, deviationEps_eq]; ring

/-! ### The conditions `eq:deviation-a-star` -/

/-- **The thresholds of `eq:deviation-a-star` which other results choose** (Core,
`eq:deviation-a-star`):
* `η₀`: the number `2400 √N L² B₃ ε'' = 1200 L² η` must satisfy the hypothesis of
  `lem:block-bond-comparison` on `1200 L² η` (`exists_norm_mul_inv_sub_one_le_of_stepAverage_eq`);
* `bLower`: the upper bound on `b_⋆` of the expansion of the action
  (`eq:deviation-lower`): `b_⋆ ≤ ¼ a₈`, `b_⋆ ≤ ½ r_*`, `C_V b_⋆ ≤ ¼ γ₀`, and the conditions on
  `ε₁ = b_⋆` of `thm:background-field`, `thm:unit-lattice`, `def:step-setting`(iii) and
  `lem:remainder-local` with the numbers of `thm:small-field-step`;
* `bOuter`: the upper bound `b_⋆ ≤ 1/(4096 B₆ c₁(½, δ₂))` of the plaquettes outside the
  neighbourhood `N` (Core, the proof of `lem:deviation-test-action`). -/
structure DeviationThresholds where
  /-- The threshold of `lem:block-bond-comparison`. -/
  η₀ : ℝ
  /-- The upper bound on `b_⋆` of the expansion of the action. -/
  bLower : ℝ
  /-- The upper bound on `b_⋆` of the plaquettes outside the neighbourhood. -/
  bOuter : ℝ
  /-- `η₀ > 0`. -/
  η₀_pos : 0 < η₀
  /-- `bLower > 0`. -/
  bLower_pos : 0 < bLower
  /-- `bOuter > 0`. -/
  bOuter_pos : 0 < bOuter

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The explicit conditions of `eq:deviation-a-star` on `a`** (Core): with `ε'' = 4 L⁴ B₃ a` and
`b_⋆ = 5800 √N L² B₃ ε''`, the numbers `B₃`, `a^v_1` of `thm:minimiser` (`K`), the constant `c₂`
of `prop:regular-averages` and the threshold `a_∘` of `lem:two-minimisers` (`Q`),
`2 L⁴ B₃ a ≤ c₂`, `4 B₃ b_⋆ ≤ a^v_1`, `ε'' ≤ a_∘` and `b_⋆ ≤ 1/(512 √N B₃)`.  These are the
conditions which the steps of the proof of `lem:deviation-test-action` up to the coordinates use
(the regularity of the data of the sequence of the cube, by `lem:two-minimisers`(i), and the
existence of its minimal configuration); the others are the bounds of the thresholds of
`DeviationActionConstants`. -/
structure DeviationExplicitConstants (K : MinimiserConstants G r L)
    (Q : LocalisedBackgroundConstants) (a : ℝ) : Prop where
  /-- `a > 0`. -/
  pos : 0 < a
  /-- `2 L⁴ B₃ a ≤ c₂`: `lem:two-minimisers`(i) applies with `α = 2 L² B₃ a`, `L² α ≤ c₂`. -/
  two_mul_le_c₂ : 2 * (L : ℝ) ^ 4 * K.B₃ * a ≤ regAvgSmallConst G r L
  /-- `4 B₃ b_⋆ ≤ a^v_1`. -/
  four_mul_bStar_le : 4 * K.B₃ * deviationBStar N L K.B₃ a ≤ K.a₁v
  /-- `ε'' ≤ a_∘`, the threshold of `lem:two-minimisers`. -/
  eps_le_aCirc : deviationEps L K.B₃ a ≤ Q.aCirc
  /-- `b_⋆ ≤ 1/(512 √N B₃)`. -/
  bStar_le_inv : deviationBStar N L K.B₃ a ≤ 1 / (512 * Real.sqrt N * K.B₃)

/-- `b_⋆ ≥ 0`, for `a > 0`. -/
theorem DeviationExplicitConstants.bStar_nonneg {K : MinimiserConstants G r L}
    {Q : LocalisedBackgroundConstants} {a : ℝ} (ha : DeviationExplicitConstants K Q a) :
    0 ≤ deviationBStar N L K.B₃ a :=
  deviationBStar_nonneg K.B₃_pos.le ha.pos.le

/-- `b_⋆ ≤ 1`, by `b_⋆ ≤ 1/(512 √N B₃)` and `B₃ ≥ 1`. -/
theorem DeviationExplicitConstants.bStar_le_one {K : MinimiserConstants G r L}
    {Q : LocalisedBackgroundConstants} {a : ℝ} (ha : DeviationExplicitConstants K Q a) :
    deviationBStar N L K.B₃ a ≤ 1 := by
  have hB := K.one_le_B₃
  have hN := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ N by exact_mod_cast NeZero.one_le)
  have : 1 ≤ 512 * Real.sqrt N * K.B₃ := by nlinarith
  exact ha.bStar_le_inv.trans ((div_le_one (by linarith)).2 this)

/-- `2a ≤ ε''`, for `L ≥ 1`, `B₃ ≥ 1` and `a ≥ 0`. -/
theorem two_mul_le_deviationEps {L : ℕ} {B₃ a : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B₃) (ha : 0 ≤ a) :
    2 * a ≤ deviationEps L B₃ a := by
  have hL' : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hL)
  rw [deviationEps_eq]
  nlinarith [mul_le_mul hL' hB zero_le_one (by positivity)]

/-- `ε'' ≤ b_⋆`, for `N ≥ 1`, `L ≥ 1`, `B₃ ≥ 1` and `a ≥ 0`. -/
theorem deviationEps_le_deviationBStar {N L : ℕ} [NeZero N] {B₃ a : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B₃)
    (ha : 0 ≤ a) : deviationEps L B₃ a ≤ deviationBStar N L B₃ a := by
  have hN := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ N by exact_mod_cast NeZero.one_le)
  have hL' : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  have h1 : 1 ≤ 5800 * Real.sqrt N * (L : ℝ) ^ 2 * B₃ := by
    have := mul_le_mul hN hL' zero_le_one (by positivity)
    nlinarith [mul_le_mul this hB zero_le_one (by positivity)]
  exact le_mul_of_one_le_left (deviationEps_nonneg (by linarith) ha) h1

namespace DeviationExplicitConstants

variable {K : MinimiserConstants G r L} {Q : LocalisedBackgroundConstants} {a : ℝ}
  (ha : DeviationExplicitConstants K Q a)
include ha

/-- `4 B₃ ε'' ≤ a^v_1`, by `ε'' ≤ b_⋆` and `4 B₃ b_⋆ ≤ a^v_1`: the data regular with `ε''` are
those of a setting of a step (`def:step-setting`(iii)). -/
theorem four_mul_deviationEps_le : 4 * K.B₃ * deviationEps L K.B₃ a ≤ K.a₁v :=
  le_trans (mul_le_mul_of_nonneg_left (deviationEps_le_deviationBStar (N := N) K.L_pos K.one_le_B₃
    ha.pos.le) (by linarith [K.one_le_B₃])) ha.four_mul_bStar_le

/-- `ε'' ≤ a^v_1`. -/
theorem deviationEps_le_a₁v : deviationEps L K.B₃ a ≤ K.a₁v := by
  have h := ha.four_mul_deviationEps_le
  have := deviationEps_nonneg (L := L) K.B₃_pos.le ha.pos.le
  nlinarith [K.one_le_B₃]

/-- `2a ≤ a^v_1`: the data regular with the constant `2a` are regular with `a^v_1`. -/
theorem two_mul_le_a₁v : 2 * a ≤ K.a₁v :=
  (two_mul_le_deviationEps K.L_pos K.one_le_B₃ ha.pos.le).trans ha.deviationEps_le_a₁v

/-- `B₃ ε'' ≤ c₂`: by `4 B₃ ε'' ≤ a^v_1`, `2 B₃ a^v_1 ≤ a^v_0` and `a^v_0 ≤ c₂`; the threshold of
`prop:regular-averages`(ii) for the plaquettes of the minimiser of `𝒮`. -/
theorem B₃_mul_deviationEps_le : K.B₃ * deviationEps L K.B₃ a ≤ regAvgSmallConst G r L := by
  have h := ha.four_mul_deviationEps_le
  have h₁ := K.two_mul_B₃_mul_a₁v_le
  have h₂ := K.a₀v_le_regAvgSmallConst
  have := deviationEps_nonneg (L := L) K.B₃_pos.le ha.pos.le
  nlinarith [K.one_le_B₃, K.a₁v_pos]

end DeviationExplicitConstants

/-- **The conditions `eq:deviation-a-star` on `a`** (Core): the explicit conditions
(`DeviationExplicitConstants`) and the bounds of the thresholds `T` which other results choose
(`DeviationThresholds`). -/
structure DeviationActionConstants (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants)
    (T : DeviationThresholds) (a : ℝ) : Prop extends DeviationExplicitConstants K Q a where
  /-- `2400 √N L² B₃ ε''` satisfies the hypothesis of `lem:block-bond-comparison`. -/
  blockBond : 2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ T.η₀
  /-- The upper bound on `b_⋆` of the expansion of the action (`eq:deviation-lower`). -/
  bStar_le_lower : deviationBStar N L K.B₃ a ≤ T.bLower
  /-- The upper bound on `b_⋆` of the plaquettes outside the neighbourhood. -/
  bStar_le_outer : deviationBStar N L K.B₃ a ≤ T.bOuter

/-- A linear upper bound `c a ≤ b`, `b > 0`, holds for all small `a > 0`. -/
private theorem eventually_mul_le_of_pos (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), c * a ≤ b :=
  ((((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

/-- **`a_𝖰` exists** (Core, `eq:deviation-a-star`): some `a_𝖰 > 0` satisfies the conditions
together with every `0 < a ≤ a_𝖰`.  Each condition is an upper bound `c a ≤ b` with `b > 0`. -/
theorem exists_pos_deviationActionConstants (hr : 0 < r) (hL : 0 < L)
    (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) (T : DeviationThresholds) :
    ∃ aQ > 0, ∀ a, 0 < a → a ≤ aQ → DeviationActionConstants K Q T a := by
  have hB := K.B₃_pos
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ 2 * (L : ℝ) ^ 4 * K.B₃ * a ≤ regAvgSmallConst G r L ∧
      4 * K.B₃ * deviationBStar N L K.B₃ a ≤ K.a₁v ∧ deviationEps L K.B₃ a ≤ Q.aCirc ∧
      deviationBStar N L K.B₃ a ≤ 1 / (512 * Real.sqrt N * K.B₃) ∧
      2400 * Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a ≤ T.η₀ ∧
      deviationBStar N L K.B₃ a ≤ T.bLower ∧ deviationBStar N L K.B₃ a ≤ T.bOuter := by
    have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    simp only [deviationBStar_eq, deviationEps_eq, ← mul_assoc]
    filter_upwards [self_mem_nhdsWithin,
      eventually_mul_le_of_pos _ (regAvgSmallConst_pos G hr hL),
      eventually_mul_le_of_pos _ K.a₁v_pos, eventually_mul_le_of_pos _ Q.aCirc_pos,
      eventually_mul_le_of_pos _ (by positivity : 0 < 1 / (512 * Real.sqrt N * K.B₃)),
      eventually_mul_le_of_pos _ T.η₀_pos, eventually_mul_le_of_pos _ T.bLower_pos,
      eventually_mul_le_of_pos _ T.bOuter_pos] with a ha h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨ha, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨aQ, haQ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h
  refine ⟨aQ, haQ, fun a ha haQ' ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hsub ⟨ha, haQ'⟩
  exact ⟨⟨h₀, h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇⟩

/-! ### The radius `r_𝖰` -/

/-- **`N_𝒪 = 16 (3 L M R_{n+1})⁴`** (Core, `eq:deviation-radius`): a bound of the number of the
bonds of `𝖻(𝒪)`. -/
def deviationBondCount (L M R : ℕ) : ℕ := 16 * (3 * L * M * R) ^ 4

/-- **The radius `r_𝖰`** (Core, `eq:deviation-radius`):
`r_𝖰 = max {1, (2/δ₂) log(8 N_G C₄ N_𝒪 b_⋆² / (γ₀ ϑ_n²))}`, for the rate `δ₂`, the number `C₄`
of the plaquettes outside the neighbourhood, `γ₀` of `thm:unit-lattice`, `N_𝒪`, `b_⋆` and
`ϑ = ϑ_n`. -/
def deviationRadius (N : ℕ) (δ₂ C₄ γ₀ NO bStar ϑ : ℝ) : ℝ :=
  max 1 (2 / δ₂ * Real.log (8 * N * C₄ * NO * bStar ^ 2 / (γ₀ * ϑ ^ 2)))

theorem one_le_deviationRadius (N : ℕ) (δ₂ C₄ γ₀ NO bStar ϑ : ℝ) :
    1 ≤ deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ :=
  le_max_left _ _

/-- **The choice of `r_𝖰`** (Core, after `eq:deviation-radius`: "so that the last term is at
most `γ₀ ϑ_n² / (8 N_G)`"): `C₄ N_𝒪 e^{-δ₂ r_𝖰 / 2} b_⋆² ≤ γ₀ ϑ² / (8 N_G)`. -/
theorem mul_exp_neg_deviationRadius_le {δ₂ C₄ γ₀ NO bStar ϑ : ℝ} (hδ : 0 < δ₂) (hγ : 0 < γ₀)
    (hϑ : 0 < ϑ) (hC : 0 ≤ C₄ * NO) :
    C₄ * NO * Real.exp (-(δ₂ / 2 * deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ)) * bStar ^ 2 ≤
      γ₀ * ϑ ^ 2 / (8 * N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hrhs : 0 < γ₀ * ϑ ^ 2 / (8 * N) := by positivity
  set X := 8 * N * C₄ * NO * bStar ^ 2 / (γ₀ * ϑ ^ 2) with hX
  rcases (mul_nonneg hC (sq_nonneg bStar)).eq_or_lt with h0 | hpos
  · rw [mul_right_comm, ← h0, zero_mul]
    exact hrhs.le
  have hXpos : 0 < X := by
    rw [hX]
    have : 8 * N * C₄ * NO * bStar ^ 2 = 8 * N * (C₄ * NO * bStar ^ 2) := by ring
    rw [this]
    positivity
  -- `e^{-δ₂ r_𝖰 / 2} ≤ X⁻¹`
  have hexp : Real.exp (-(δ₂ / 2 * deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ)) ≤ X⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 hXpos), Real.log_inv, Real.exp_le_exp, neg_le_neg_iff]
    calc Real.log X = δ₂ / 2 * (2 / δ₂ * Real.log X) := by field_simp
      _ ≤ δ₂ / 2 * deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  calc C₄ * NO * Real.exp (-(δ₂ / 2 * deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ)) * bStar ^ 2
      = (C₄ * NO * bStar ^ 2) * Real.exp (-(δ₂ / 2 * deviationRadius N δ₂ C₄ γ₀ NO bStar ϑ)) := by
        ring
    _ ≤ (C₄ * NO * bStar ^ 2) * X⁻¹ := mul_le_mul_of_nonneg_left hexp hpos.le
    _ = γ₀ * ϑ ^ 2 / (8 * N) := by
        have hA := hpos.ne'
        rw [hX, show 8 * (N : ℝ) * C₄ * NO * bStar ^ 2 = 8 * N * (C₄ * NO * bStar ^ 2) by ring,
          inv_div]
        field_simp
        exact div_self fun h ↦ hA (by rw [pow_two, ← mul_assoc, h, zero_mul])

end WilsonLoop

end CoreLean
