module

public import CoreLean.WilsonLoop.Core.MovedAverageCurvature
public import CoreLean.WilsonLoop.Core.MovedPairConfig
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.InterpolatedGauge
import CoreLean.WilsonLoop.Core.ProductRemainder
import CoreLean.WilsonLoop.Core.RelativeAverageTwoMoves
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ProductDefectField

/-!
# The two routes to the average of a doubly moved field

A gauge field `U` on `T^{(-1)}` is moved to `U' = e^{iaξ₁}U`, and `U'` to `W = e^{iaξ}U'`; the
field `ξ₂` moves `U` to `W` in one step. The average `M(W)` is read from `U` in one step, which
gives `V₂ = e^{ia₀Y_U(ξ₂)}M(U)`, or in two steps through `U'`, which gives `e^{ia₀𝐀ᶜ}V₁` with
`V₁ = e^{ia₀Y_U(ξ₁)}M(U)` and `𝐀ᶜ = Ad_{v₁}⁻¹ Y_{U'}(ξ)`. This file compares the two (Supplement
`lem:moved-readings`, the first step of the proof and the bound of `𝐀ᶜ - 𝐀ᴾ`).

## Main definitions

* `MultiscaleAverages.movedSiteFactor`: the site factor `v_U(ξ)` of `lem:change-of-base`(i).
* `MultiscaleAverages.movedAverage`: the configuration `e^{ia₀Y_U(ξ)}M(U)`.
* `MultiscaleAverages.twoStepField`: the form `𝐀ᶜ`.
* `MultiscaleAverages.twoStepGauge`: the gauge transformation `σ = v₂⁻¹v₃v₁`.
* `MultiscaleAverages.IsTwoStepMoveAt`: the hypotheses at a site of `T^{(0)}`.

## Main statements

* `MultiscaleAverages.isTwoStepMoveAt_movedForm`: the hypotheses hold for any two small forms and
  the field of their composition.
* `MultiscaleAverages.exists_movedSiteFactor_bounds`: `lem:change-of-base`(i) at a site, with the
  hypotheses near it.
* `MultiscaleAverages.exists_gauge_firstMovedField_of_expMul`: `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ`, `σ` is
  within `C α a/t` of `1`, and is `1` where `ξ` vanishes at the bonds with both ends in the block;
  and `t ‖𝐀ᶜ - 𝐀ᴾ‖ ≤ C α ρ a₀/t` for the field `𝐀ᴾ` with `V₂ = e^{ia₀𝐀ᴾ}V₁`.

## Implementation notes

The closeness of `σ` to `1` only gives `t ‖𝐀ᶜ - 𝐀ᴾ‖ ≤ C α`, so the second bound is proved from the
expansion of the source. Its terms are estimated without units in
`RelativeAverage.exists_norm_relLog_moveC_sub_le`: if `aξ₁` and `aξ₂` are at most `α` and `aξ` at
most `ρ ≤ α` on the box of the bond, each term is at most `C α ρ`.

Everything is stated at one site `y` of `T^{(0)}` and reads the fields within `3L` of `Ly`.

## References

Supplement `lem:moved-readings`, `lem:change-of-base`(i), `lem:product-field`,
`eq:moved-average-field`. Core `prop:relative-average`, `eq:linear-part`, `eq:product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open WilsonLoop LatticePaths LatticeKappa BlockHolonomies Blocks AverageHolo AxialReference
  RegularAverages RelativeAverage Transports

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

variable {h m k : ℕ}

local notation "L" => (2 * h + 1 : ℕ)
local notation "toRunA" => Site.cast (nn_succ_succ h m k 0)
local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-! ### The objects of the comparison -/

/-- **The site factor `v_U(ξ)`** of Supplement `lem:change-of-base`(i) at a site of `T^{(0)}`. -/
def movedSiteFactor (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (ξ : Form1 N (nn h m (k + 1) 0))
    (y : Site (nn h m (k + 1) 1)) : GLN :=
  siteFactor U (a • ξ) (up h m (k + 1) 0 y) h

/-- **The configuration `e^{ia₀Y_U(ξ)}M(U)`** of Supplement `eq:pull-back`, `a₀ = L a`: the average
of `e^{iaξ}U` before the change of gauge by `v_U(ξ)`. -/
def movedAverage (U : Config N (nn h m (k + 1) 0)) (a : ℝ) (ξ : Form1 N (nn h m (k + 1) 0)) :
    Config N (nn h m k 0) :=
  expMul (((L : ℝ) * a : ℝ) : ℂ) (firstMovedField U a ξ) (M₁ U)

/-- **The form `𝐀ᶜ = Ad_{v₁}⁻¹ Y_{U'}(ξ)`** of Supplement `lem:moved-readings`, `U' = e^{iaξ₁}U` and
`v₁ = v_U(ξ₁)`, at the bond of `T^{(0)}` from `y` in the direction `μ`. -/
def twoStepField (U : Config N (nn h m (k + 1) 0)) (a : ℝ) (ξ₁ ξ : Form1 N (nn h m (k + 1) 0))
    (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) : Mat :=
  Ad (movedSiteFactor U a ξ₁ y)⁻¹ (firstMovedField (expMul (a : ℂ) ξ₁ U) a ξ μ (toRunA y))

/-- **The gauge transformation `σ = v₂⁻¹ v₃ v₁`** of Supplement `lem:moved-readings`, with
`v₁ = v_U(ξ₁)`, `v₂ = v_U(ξ₂)` and `v₃ = v_{U'}(ξ)`, `U' = e^{iaξ₁}U`. -/
def twoStepGauge (U : Config N (nn h m (k + 1) 0)) (a : ℝ)
    (ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)) : GLN :=
  (movedSiteFactor U a ξ₂ y)⁻¹ * movedSiteFactor (expMul (a : ℂ) ξ₁ U) a ξ y *
    movedSiteFactor U a ξ₁ y

/-- **Two moves and their composition near a site** (the setting of Supplement
`lem:moved-readings`, with any three forms in place of `A'_ϑ`, `𝐀_ϑ` and their composition): `U` is
a gauge field with values in `G` and the forms have values in `𝔤`. At the sites within `3L` of `Ly`
the plaquettes of `U` are at most `ω (a/t)²`, `ξ₁` and `ξ₂` are at most `α/t`, `ξ` is at most `ρ/t`
with `ρ ≤ α`, and `e^{iaξ₂}U = e^{iaξ}e^{iaξ₁}U`. Also `t ‖ξ₁‖ + t² ‖∇_U ξ₁‖ ≤ α` there, which
controls the plaquettes of `e^{iaξ₁}U`. -/
structure IsTwoStepMoveAt (G : GaugeGroup N) (U : Config N (nn h m (k + 1) 0))
    (ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)) (a t ω α ρ : ℝ) (y : Site (nn h m (k + 1) 1)) :
    Prop where
  gauge : IsGField G U
  mem₁ : ∀ κ z, ξ₁ κ z ∈ G.lie
  mem : ∀ κ z, ξ κ z ∈ G.lie
  mem₂ : ∀ κ z, ξ₂ κ z ∈ G.lie
  le : ρ ≤ α
  plaq_le : ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L →
    hs (((plaq U κ κ' z : GLN) : Mat) - 1) ≤ ω * (a / t) ^ 2
  size₁ : ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L →
    t * ‖ξ₁ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (ξ₁ κ) z‖ ≤ α
  size : ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L → t * ‖ξ κ z‖ ≤ ρ
  size₂ : ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L → t * ‖ξ₂ κ z‖ ≤ α
  move : ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L →
    expMul (a : ℂ) ξ₂ U κ z = expMul (a : ℂ) ξ (expMul (a : ℂ) ξ₁ U) κ z

/-- **Two small forms and the field of their composition** satisfy `IsTwoStepMoveAt`: let `U` be a
gauge field with values in `G` whose plaquettes near `Ly` are at most `ω (a/t)²`, and `ξ₁`, `ξ`
forms with values in `𝔤`, `a ‖ξ‖ + a ‖ξ₁‖ < 1/10`, which near `Ly` are at most `α/t` (with the
differences) and `ρ/t`. Then the form `ξ₂` with `e^{iaξ₂} = e^{iaξ}e^{iaξ₁}` (Supplement
`lem:product-field`) is at most `(α + 9ρ)/t` near `Ly`. -/
theorem isTwoStepMoveAt_movedForm (hG : G.LieInput) {U : Config N (nn h m (k + 1) 0)}
    (hU : IsGField G U) {ξ₁ ξ : Form1 N (nn h m (k + 1) 0)} (h₁ : ∀ κ z, ξ₁ κ z ∈ G.lie)
    (h₀ : ∀ κ z, ξ κ z ∈ G.lie) {a t ω α ρ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hsmall : ∀ κ z, a * ‖ξ κ z‖ + a * ‖ξ₁ κ z‖ < 1 / 10) (y : Site (nn h m (k + 1) 1))
    (hP : ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L →
      hs (((plaq U κ κ' z : GLN) : Mat) - 1) ≤ ω * (a / t) ^ 2)
    (hs₁ : ∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L →
      t * ‖ξ₁ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (ξ₁ κ) z‖ ≤ α)
    (hs₀ : ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * L → t * ‖ξ κ z‖ ≤ ρ) :
    IsTwoStepMoveAt G U ξ₁ ξ (movedForm a ξ ξ₁) a t ω (α + 9 * ρ) ρ y := by
  have hα₀ : 0 ≤ α :=
    (by positivity : (0 : ℝ) ≤ _).trans (hs₁ 0 0 (up h m (k + 1) 0 y) (by simp))
  have hρ₀ : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ _).trans (hs₀ 0 (up h m (k + 1) 0 y) (by simp))
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hn (X : Mat) : ‖(a : ℂ) • X‖ = a * ‖X‖ := Complex.norm_ofReal_smul_of_nonneg ha.le X
  have hξ κ z : a * ‖ξ κ z‖ ≤ 1 / 8 := by
    linarith [hsmall κ z, mul_nonneg ha.le (norm_nonneg (ξ₁ κ z))]
  have hξ₁ κ z : a * ‖ξ₁ κ z‖ ≤ 1 / 8 := by
    linarith [hsmall κ z, mul_nonneg ha.le (norm_nonneg (ξ κ z))]
  have hmoved κ z : (a : ℂ) • movedForm a ξ ξ₁ κ z = psi ((a : ℂ) • ξ κ z) ((a : ℂ) • ξ₁ κ z) := by
    rw [movedForm_apply, smul_inv_smul₀ ha']
  have hsize κ z : ‖movedForm a ξ ξ₁ κ z‖ ≤ ‖ξ₁ κ z‖ + 9 * ‖ξ κ z‖ := by
    have d := norm_psi_sub_right_le_mul ((hn _).trans_le (hξ κ z)) ((hn _).trans_le (hξ₁ κ z))
    rw [← hmoved, ← smul_sub, hn, hn, hn, mul_left_comm] at d
    have d' := (le_of_mul_le_mul_left d ha).trans (mul_le_mul_of_nonneg_right
      (show 1 + 64 * (a * ‖ξ₁ κ z‖) ≤ 9 by linarith [hξ₁ κ z]) (norm_nonneg _))
    exact (norm_le_norm_add_norm_sub' _ _).trans (by gcongr)
  exact
    { gauge := hU
      mem₁ := h₁
      mem := h₀
      mem₂ := fun κ z ↦ movedForm_mem_lie hG ha (h₀ κ z) (h₁ κ z) (hsmall κ z)
      le := by linarith
      plaq_le := hP
      size₁ := fun κ κ' z hz ↦ (hs₁ κ κ' z hz).trans (by linarith)
      size := hs₀
      size₂ := fun κ z hz ↦ by
        have b₁ : t * ‖ξ₁ κ z‖ ≤ α := le_of_add_le_of_nonneg_left (hs₁ κ 0 z hz) (by positivity)
        linarith [hs₀ κ z hz, mul_le_mul_of_nonneg_left (hsize κ z) ht.le]
      move := fun κ z _ ↦ by
        simp only [expMul, ← mul_assoc, mul_smul, hmoved]
        rw [expU_mul_expU (by rw [hn, hn]; linarith [hsmall κ z, Real.log_two_gt_d9])] }

/-! ### The identity -/

/-- **The average of a moved field** (Supplement `lem:change-of-base`(i)) at one bond, in the names
of this file: `M(e^{iaξ}U) = (e^{ia₀Y_U(ξ)}M(U))^{v_U(ξ)}`. -/
theorem MovedAverageAt.firstAverage_eq_movedAverage {U : Config N (nn h m (k + 1) 0)}
    {ξ : Form1 N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ} {μ : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (H : MovedAverageAt G U a t ξ μ y C₂ C₃) :
    M₁ (expMul (a : ℂ) ξ U) μ (toRunA y) =
      movedSiteFactor U a ξ y * movedAverage U a ξ μ (toRunA y) *
        (movedSiteFactor U a ξ (y + unit _ μ))⁻¹ := by
  rw [H.firstAverage_expMul, Config.gauge, ← Site.cast_add_unit, firstGrid_centre_cast,
    firstGrid_centre_cast]
  rfl

/-- **The two routes to the average** (Supplement, the proof of `lem:moved-readings`, the gauge
transformation): `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ` at a bond at which the identities of `lem:change-of-base`(i)
hold for the three moves and the averages of the two sides of `e^{iaξ₂}U = e^{iaξ}e^{iaξ₁}U`
agree. -/
theorem movedAverage_eq_twoStepGauge_mul {U : Config N (nn h m (k + 1) 0)}
    {ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ} {μ : Fin 4}
    {y : Site (nn h m (k + 1) 1)} (H₁ : MovedAverageAt G U a t ξ₁ μ y C₂ C₃)
    (H₂ : MovedAverageAt G U a t ξ₂ μ y C₂ C₃)
    (H : MovedAverageAt G (expMul (a : ℂ) ξ₁ U) a t ξ μ y C₂ C₃)
    (hW : M₁ (expMul (a : ℂ) ξ₂ U) μ (toRunA y) =
      M₁ (expMul (a : ℂ) ξ (expMul (a : ℂ) ξ₁ U)) μ (toRunA y)) :
    movedAverage U a ξ₂ μ (toRunA y) = twoStepGauge U a ξ₁ ξ ξ₂ y *
      (expU (Complex.I • ((L : ℝ) * a) • twoStepField U a ξ₁ ξ μ y) *
        movedAverage U a ξ₁ μ (toRunA y)) * (twoStepGauge U a ξ₁ ξ ξ₂ (y + unit _ μ))⁻¹ := by
  have hE : expU (Complex.I • ((L : ℝ) * a) • twoStepField U a ξ₁ ξ μ y) =
      (movedSiteFactor U a ξ₁ y)⁻¹ * expU ((Complex.I * (((L : ℝ) * a : ℝ) : ℂ)) •
        firstMovedField (expMul (a : ℂ) ξ₁ U) a ξ μ (toRunA y)) * movedSiteFactor U a ξ₁ y := by
    rw [twoStepField, ← Complex.coe_smul, smul_smul, ← Ad_smul, expU_Ad, inv_inv]
  have hU' : movedAverage (expMul (a : ℂ) ξ₁ U) a ξ μ (toRunA y) =
      expU ((Complex.I * (((L : ℝ) * a : ℝ) : ℂ)) •
        firstMovedField (expMul (a : ℂ) ξ₁ U) a ξ μ (toRunA y)) *
          M₁ (expMul (a : ℂ) ξ₁ U) μ (toRunA y) := rfl
  rw [H₂.firstAverage_eq_movedAverage, H.firstAverage_eq_movedAverage, hU',
    H₁.firstAverage_eq_movedAverage, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at hW
  rw [hW, hE, twoStepGauge, twoStepGauge]
  group

/-! ### The gauge transformation -/

namespace IsTwoStepMoveAt

variable {U : Config N (nn h m (k + 1) 0)} {ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)}
  {a t ω α ρ : ℝ} {y : Site (nn h m (k + 1) 1)}

/-- The bound of the small form is nonnegative. -/
theorem nonneg (H : IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y) (ht : 0 < t) : 0 ≤ ρ :=
  (mul_nonneg ht.le (norm_nonneg _)).trans (H.size 0 (up h m (k + 1) 0 y) (by simp))

/-- The form `ξ₁` without its differences. -/
theorem norm_le₁ (H : IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y) (κ : Fin 4)
    {z : Site (nn h m (k + 1) 0)} (hz : dinf z (up h m (k + 1) 0 y) ≤ 3 * L) :
    t * ‖ξ₁ κ z‖ ≤ α :=
  le_of_add_le_of_nonneg_left (H.size₁ κ 0 z hz) (by positivity)

/-- **`e^{iaξ₂} = e^{iaξ}e^{iaξ₁}`** at the bonds near `Ly`. -/
theorem expU_eq_mul (H : IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y) (κ : Fin 4)
    {z : Site (nn h m (k + 1) 0)} (hz : dinf z (up h m (k + 1) 0 y) ≤ 3 * L) :
    expU (Complex.I • ((a : ℂ) • ξ₂) κ z) =
      expU (Complex.I • ((a : ℂ) • ξ) κ z) * expU (Complex.I • ((a : ℂ) • ξ₁) κ z) := by
  have := H.move κ z hz
  simp only [expMul, ← mul_assoc, mul_left_inj] at this
  simpa only [Pi.smul_apply, smul_smul] using this

end IsTwoStepMoveAt

/-- The scale `t` against the spacing `a`: `‖aX‖ ≤ b (a/t)` if `t ‖X‖ ≤ b`. -/
private theorem norm_smul_le_mul_div {a t b : ℝ} (ha : 0 < a) (ht : 0 < t) {X : Mat}
    (hX : t * ‖X‖ ≤ b) : ‖(a : ℂ) • X‖ ≤ b * (a / t) := by
  rw [Complex.norm_ofReal_smul_of_nonneg ha.le, mul_div_assoc', le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_left hX ha.le]

/-- **`σ(y) = 1` where the second move vanishes** (Supplement, the proof of `lem:moved-readings`):
if `ξ = 0` at the bonds with both ends in the block of `y`, then `ξ₂ = ξ₁` there, so
`v₂ = v₁` and `v₃ = 1` at `y`. -/
theorem IsTwoStepMoveAt.twoStepGauge_eq_one {U : Config N (nn h m (k + 1) 0)}
    {ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)} {a t ω α ρ : ℝ} {y : Site (nn h m (k + 1) 1)}
    (H : IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y) (ha : 0 < a) (ht : 0 < t)
    (hα : α * (a / t) < 1 / 4)
    (hξ : ∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ h →
      dinf (z + unit _ κ) (up h m (k + 1) 0 y) ≤ h → ξ κ z = 0) :
    twoStepGauge U a ξ₁ ξ ξ₂ y = 1 := by
  have hn := four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos
  have h₃ : movedSiteFactor (expMul (a : ℂ) ξ₁ U) a ξ y = 1 := by
    rw [movedSiteFactor, ← siteFactor_zero (expMul (a : ℂ) ξ₁ U) (up h m (k + 1) 0 y) h]
    exact siteFactor_local hn fun κ z hz hz' ↦
      ⟨rfl, by simp [hξ κ z (dinf_le_of_bm hz) (dinf_le_of_bm hz')]⟩
  have h₂ : movedSiteFactor U a ξ₂ y = movedSiteFactor U a ξ₁ y := by
    refine siteFactor_local hn fun κ z hz hz' ↦ ⟨rfl, ?_⟩
    have hd := dinf_le_of_bm hz
    have hd' : dinf z (up h m (k + 1) 0 y) ≤ 3 * L := hd.trans (by omega)
    have e := H.expU_eq_mul κ hd'
    have h₀ : ((a : ℂ) • ξ) κ z = 0 := by simp [hξ κ z hd (dinf_le_of_bm hz')]
    rw [h₀, smul_zero, expU_zero, one_mul] at e
    exact eq_of_expU_I_smul_eq_of_small
      ((norm_smul_le_mul_div ha ht (H.size₂ κ z hd')).trans_lt hα)
      ((norm_smul_le_mul_div ha ht (H.norm_le₁ κ hd')).trans_lt hα) e
  rw [twoStepGauge, h₃, h₂, mul_one, inv_mul_cancel]

/-- The box of a coarse bond from `y` lies within `3L` of `Ly`. -/
private theorem boxR_subset_near (y : Site (nn h m (k + 1) 1)) (μ : Fin 4) :
    boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ μ) ⊆
      {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * L} := fun _ hz ↦
  mem_siteBox.1 (mem_siteBox_of_mem_boxR_union_cPlus (ν := μ) (.inl hz))

/-- A bond of the box of a coarse bond from `y` begins within `3L` of `Ly`. -/
private theorem dinf_le_of_boxBond {y : Site (nn h m (k + 1) 1)} {μ κ : Fin 4}
    {z : Site (nn h m (k + 1) 0)} (hz : BoxBond (up h m (k + 1) 0 y) h μ κ z) :
    dinf z (up h m (k + 1) 0 y) ≤ 3 * L :=
  (dinf_le_of_inBoxB_up hz.1).trans (by omega)

/-- `L a ≤ t` gives `a/t ≤ 1`. -/
private theorem div_le_one_of_mul_le {a t : ℝ} (ha : 0 < a) (hat : (L : ℝ) * a ≤ t) :
    0 < t ∧ a / t ≤ 1 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hat' := (le_mul_of_one_le_left ha.le hL).trans hat
  exact ⟨ha.trans_le hat', (div_le_one (ha.trans_le hat')).2 hat'⟩

/-- **The average of a moved field at a site** (Supplement `lem:change-of-base`(i)), with the
hypotheses at the sites within `3L` of `Ly`: for a gauge field `U` with values in `G` whose
plaquettes there are at most `c`, and a `𝔤`-valued form with `t ‖ξ‖ ≤ α ≤ c` there, the identity of
`lem:moved-average`(i) holds at the bonds from `y`, and `v_U(ξ)(y)` lies in `G` within `C α a/t`
of `1`. -/
theorem exists_movedSiteFactor_bounds [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₂ C₃ : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t α : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ α → α ≤ c →
      ∀ y : Site (nn h m (k + 1) 1),
      PlaqBoundHS U {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)} c →
      (∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1) → t * ‖ξ κ z‖ ≤ α) →
        (∀ μ, MovedAverageAt G U a t ξ μ y C₂ C₃) ∧ movedSiteFactor U a ξ y ∈ G.carrier ∧
        ‖(movedSiteFactor U a ξ y : Mat) - 1‖ ≤ C * α * (a / t) := by
  classical
  obtain ⟨d, D, hd, hD, Hv⟩ := exists_norm_siteFactor_sub_one_le N h
  obtain ⟨C₂, C₃, -, -, HM⟩ := exists_movedAverageAt_of_restrictF G hGc h hh le_rfl
  have hr := movedAverageRadius_pos G hGc h
  refine ⟨min d (movedAverageRadius G hGc h) / 2, D, C₂, C₃, by positivity, hD, ?_⟩
  intro m k hmk U hU ξ hξ a t α ha hat hα hαc y hP hs
  obtain ⟨ht, hq⟩ := div_le_one_of_mul_le ha hat
  have hc : min d (movedAverageRadius G hGc h) / 2 < min d (movedAverageRadius G hGc h) :=
    half_lt_self (by positivity)
  have hsmall := ((mul_le_of_le_one_right hα hq).trans hαc).trans_lt hc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hA (μ) : MovedAverageAt G U a t ξ μ y C₂ C₃ := by
    refine HM hmk U hU _ _ hP (hc.le.trans (min_le_right _ _)) a t ha ht ξ μ y
      (lt_of_le_of_lt (norm_restrictF_box_le (by positivity) fun κ z hz ↦ ?_)
        (hsmall.trans_le (min_le_right _ _))) (boxR_subset_near y μ)
    exact norm_smul_le_mul_div ha ht (hs κ z (dinf_le_of_boxBond hz))
  refine ⟨hA, ((hA 0).real hξ).2.1, (Hv hn U hU.gauge _ 0
    (hP.mono (boxR_subset_near y 0) (hc.le.trans (min_le_left _ _))) _ (by positivity)
    (hsmall.trans_le (min_le_left _ _)) fun κ z hz _ ↦ ?_).trans_eq (mul_assoc _ _ _).symm⟩
  exact norm_smul_le_mul_div ha ht (hs κ z ((dinf_le_of_bm hz).trans (by omega)))

/-- **The plaquettes of `U` near `Ly`** in the units of the lattice. -/
theorem IsTwoStepMoveAt.plaqBoundHS {U : Config N (nn h m (k + 1) 0)}
    {ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0)} {a t ω α ρ c : ℝ} {y : Site (nn h m (k + 1) 1)}
    (H : IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y) (hq₀ : 0 ≤ a / t) (hq₁ : a / t ≤ 1)
    (hc : 0 ≤ c) (hω : ω ≤ c) :
    PlaqBoundHS U {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * L} c := fun κ κ' z hz ↦
  calc _ ≤ ω * (a / t) ^ 2 := H.plaq_le κ κ' z hz.1
    _ ≤ c * (a / t) ^ 2 := by gcongr
    _ ≤ c := mul_le_of_le_one_right hc (pow_le_one₀ hq₀ hq₁)

/-- **The change of gauge between the two routes** (Supplement, the proof of `lem:moved-readings`,
the first step; `lem:change-of-base`(i)). Under `IsTwoStepMoveAt` with `ω, α ≤ c` the
transformation `σ = v₂⁻¹v₃v₁` has its value at `y` in `G`, within `C α a/t` of `1`, and equal to `1`
if `ξ` vanishes at the bonds with both ends in the block of `y`; and `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ` at the
bonds from `y`. -/
theorem exists_twoStepGauge_bounds [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)) (ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0))
        {a t ω α ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → ω ≤ c → α ≤ c →
      ∀ y : Site (nn h m (k + 1) 1), IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y →
        twoStepGauge U a ξ₁ ξ ξ₂ y ∈ G.carrier ∧
        ‖(twoStepGauge U a ξ₁ ξ ξ₂ y : Mat) - 1‖ ≤ C * α * (a / t) ∧
        ((∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ h →
            dinf (z + unit _ κ) (up h m (k + 1) 0 y) ≤ h → ξ κ z = 0) →
          twoStepGauge U a ξ₁ ξ ξ₂ y = 1) ∧
        ∀ μ, movedAverage U a ξ₂ μ (Site.cast (nn_succ_succ h m k 0) y) =
          twoStepGauge U a ξ₁ ξ ξ₂ y *
            (expU (Complex.I • (((2 * h + 1 : ℕ) : ℝ) * a) • twoStepField U a ξ₁ ξ μ y) *
              movedAverage U a ξ₁ μ (Site.cast (nn_succ_succ h m k 0) y)) *
            (twoStepGauge U a ξ₁ ξ ξ₂ (y + unit _ μ))⁻¹ := by
  obtain ⟨d, D, C₂, C₃, hd, hD, Hv⟩ := exists_movedSiteFactor_bounds G hGc h hh
  refine ⟨min (d / 5) (1 / 8), 3 * D, by positivity, by positivity, ?_⟩
  intro m k hmk U ξ₁ ξ ξ₂ a t ω α ρ ha hat hω hα y H
  obtain ⟨hω₁, hω₂⟩ := le_min_iff.1 hω
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.1 hα
  obtain ⟨ht, hq₁⟩ := div_le_one_of_mul_le ha hat
  have hq₀ : 0 < a / t := by positivity
  have hα₀ := (H.nonneg ht).trans H.le
  have hαd : α ≤ d := by linarith
  -- the plaquettes of `U' = e^{iaξ₁}U` near `Ly`
  have hP := H.plaqBoundHS hq₀.le hq₁ hd.le (by linarith)
  have hP' : PlaqBoundHS (expMul (a : ℂ) ξ₁ U)
      {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)} d := by
    have hmax : max ω α ≤ d / 5 := max_le hω₁ hα₁
    have hmax₀ : 0 ≤ max ω α := hα₀.trans (le_max_right _ _)
    refine (plaqBoundHS_expMul H.gauge H.mem₁ ha ht (ρ := max ω α)
      (max_le (hω₂.trans (by norm_num)) (hα₂.trans (by norm_num)))
      (fun κ κ' z hz ↦ (H.plaq_le κ κ' z hz).trans (by gcongr; exact le_max_left _ _))
      fun κ κ' z hz ↦ (H.size₁ κ κ' z hz).trans (le_max_right _ _)).mono subset_rfl ?_
    calc _ ≤ 5 * max ω α := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq₀.le hq₁)
      _ ≤ d := by linarith
  have hU' : IsGField G (expMul (a : ℂ) ξ₁ U) := fun κ z ↦
    G.carrier.mul_mem ((H.mem₁ κ z).2 a) (H.gauge κ z)
  -- the three site factors
  obtain ⟨A₁, m₁, b₁⟩ := Hv hmk U H.gauge ξ₁ H.mem₁ ha hat hα₀ hαd y hP fun κ z ↦ H.norm_le₁ κ
  obtain ⟨A₂, m₂, b₂⟩ := Hv hmk U H.gauge ξ₂ H.mem₂ ha hat hα₀ hαd y hP H.size₂
  obtain ⟨A₃, m₃, b₃⟩ := Hv hmk _ hU' ξ H.mem ha hat hα₀ hαd y hP' fun κ z hz ↦
    (H.size κ z hz).trans H.le
  refine ⟨G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem m₂) m₃) m₁, ?_, fun hξ ↦
    H.twoStepGauge_eq_one ha ht ?_ hξ, fun μ ↦
      movedAverage_eq_twoStepGauge_mul (A₁ μ) (A₂ μ) (A₃ μ) ?_⟩
  · have m := G.carrier.mul_mem (G.carrier.inv_mem m₂) m₃
    refine (norm_mul_sub_one_le (G.unitary _ m)).trans ?_
    refine (add_le_add ((norm_mul_sub_one_le (G.unitary _ (G.carrier.inv_mem m₂))).trans (add_le_add
      ((norm_inv_sub_one' (G.unitary _ m₂)).trans_le b₂) b₃)) b₁).trans_eq (by ring)
  · exact (mul_le_of_le_one_right hα₀ hq₁).trans_lt (hα₂.trans_lt (by norm_num))
  · refine firstAverage_congr_of_near (Y := siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)))
      (fun b hb ↦ ?_) (fun x hx ↦ mem_siteBox.2 (hx.trans (by omega))) μ
    exact H.move b.1 b.2 (mem_siteBox.1 (mem_bondsIn.1 hb).1)

/-! ### The fields -/

/-- `ia₀Y_U(ξ)` is `i` times the logarithm of the relative average (Supplement
`eq:moved-average-field`), at one bond. -/
theorem smul_firstMovedField_apply {a : ℝ} (ha : 0 < a) (U : Config N (nn h m (k + 1) 0))
    (ξ : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    ((L : ℝ) * a) • firstMovedField U a ξ μ (toRunA y) =
      relLog U ((a : ℂ) • ξ) (up h m (k + 1) 0 y) μ h := by
  rw [firstMovedField_apply, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_natCast,
    smul_inv_smul₀ (mul_ne_zero (RemainderLink.Lc_ne h) (Complex.ofReal_ne_zero.2 ha.ne'))]

/-- **The fields of the two routes** (Supplement, the proof of `lem:moved-readings`, the bound of
`𝐀ᶜ - 𝐀ᴾ` by its six terms). Under `IsTwoStepMoveAt` with `ω, α ≤ c`, let `𝐀ᴾ` be a matrix with
`t ‖𝐀ᴾ‖ ≤ c` and `V₂ = e^{ia₀𝐀ᴾ}V₁` at a bond from `y`. Then `t ‖𝐀ᶜ - 𝐀ᴾ‖ ≤ C α ρ a₀/t` there. -/
theorem exists_norm_twoStepField_sub_le [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)) (ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0))
        {a t ω α ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → ω ≤ c → α ≤ c →
      ∀ y : Site (nn h m (k + 1) 1), IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y →
      ∀ (μ : Fin 4) (AP : Mat), t * ‖AP‖ ≤ c →
        movedAverage U a ξ₂ μ (Site.cast (nn_succ_succ h m k 0) y) =
          expU (Complex.I • (((2 * h + 1 : ℕ) : ℝ) * a) • AP) *
            movedAverage U a ξ₁ μ (Site.cast (nn_succ_succ h m k 0) y) →
        t * ‖twoStepField U a ξ₁ ξ μ y - AP‖ ≤
          C * α * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_norm_relLog_moveC_le N h
  obtain ⟨c₂, K, hc₂, hK, H₂⟩ := exists_norm_relLog_moveC_sub_le G hGc h
  obtain ⟨d, D, _, _, hd, hD, Hv⟩ := exists_movedSiteFactor_bounds G hGc h hh
  refine ⟨min (min c₁ c₂) (min d (1 / (128 * (C₁ + 1)))),
    2 * D * C₁ + K + 128 * C₁ * (C₁ + K), by positivity, by positivity, ?_⟩
  intro m k hmk U ξ₁ ξ ξ₂ a t ω α ρ ha hat hω hα y H μ AP hAP hV
  simp only [le_min_iff] at hω hα hAP
  obtain ⟨⟨hω₁, hω₂⟩, hω₃, -⟩ := hω
  obtain ⟨⟨hα₁, hα₂⟩, hα₃, hα₄⟩ := hα
  obtain ⟨ht, hq₁⟩ := div_le_one_of_mul_le ha hat
  have hq₀ : 0 < a / t := by positivity
  have hρ := H.nonneg ht
  have hα₀ := hρ.trans H.le
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hCα : (C₁ + 1) * α ≤ 1 / 128 := by
    rw [le_div_iff₀ (by positivity)] at hα₄
    linarith
  -- the three forms without units, at most `α' = α a/t`, `ρ' = ρ a/t`, `α'` on the box
  obtain ⟨α', hα'⟩ : ∃ α', α' = α * (a / t) := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = ρ * (a / t) := ⟨_, rfl⟩
  have hρ'₀ : 0 ≤ ρ' := hρ' ▸ by positivity
  have hρα' : ρ' ≤ α' := by rw [hρ', hα']; gcongr; exact H.le
  have hα'₀ := hρ'₀.trans hρα'
  have hαα' : α' ≤ α := hα' ▸ mul_le_of_le_one_right hα₀ hq₁
  have hα'₁ : α' ≤ 1 := by nlinarith
  have h₁ κ z (hz : BoxBond (up h m (k + 1) 0 y) h μ κ z) : ‖((a : ℂ) • ξ₁) κ z‖ ≤ α' :=
    (norm_smul_le_mul_div ha ht (H.norm_le₁ κ (dinf_le_of_boxBond hz))).trans_eq hα'.symm
  have h₂ κ z (hz : BoxBond (up h m (k + 1) 0 y) h μ κ z) : ‖((a : ℂ) • ξ₂) κ z‖ ≤ α' :=
    (norm_smul_le_mul_div ha ht (H.size₂ κ z (dinf_le_of_boxBond hz))).trans_eq hα'.symm
  have h₃ κ z (hz : BoxBond (up h m (k + 1) 0 y) h μ κ z) : ‖((a : ℂ) • ξ) κ z‖ ≤ ρ' :=
    (norm_smul_le_mul_div ha ht (H.size κ z (dinf_le_of_boxBond hz))).trans_eq hρ'.symm
  have hP {c : ℝ} (hc : 0 ≤ c) (hωc : ω ≤ c) :=
    (H.plaqBoundHS hq₀.le hq₁ hc hωc).mono (boxR_subset_near y μ) le_rfl
  -- the three logarithms of averages, `a₀Y_U(ξ₁)`, `a₀Y_U(ξ₂)` and `a₀Y_{U'}(ξ)`
  obtain ⟨Y₁, hY₁⟩ : ∃ Y, Y = relLog U ((a : ℂ) • ξ₁) (up h m (k + 1) 0 y) μ h := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y, Y = relLog U ((a : ℂ) • ξ₂) (up h m (k + 1) 0 y) μ h := ⟨_, rfl⟩
  obtain ⟨Y₃, hY₃⟩ : ∃ Y, Y = relLog (moveC U ((a : ℂ) • ξ₁)) ((a : ℂ) • ξ)
    (up h m (k + 1) 0 y) μ h := ⟨_, rfl⟩
  have s₀ (η : Form1 N (nn h m (k + 1) 0))
      (hη : ∀ κ z, BoxBond (up h m (k + 1) 0 y) h μ κ z → ‖((a : ℂ) • η) κ z‖ ≤ α') :
      ‖relLog U ((a : ℂ) • η) (up h m (k + 1) 0 y) μ h‖ ≤ C₁ * α' := by
    have := (H₁ hn U H.gauge.gauge _ μ (hP hc₁.le hω₁) 0 _ hα'₀ (hαα'.trans hα₁)
      (fun _ _ _ ↦ norm_zero.trans_le hc₁.le) hη).1
    rwa [RelativeAverage.moveC_zero] at this
  have s₁ : ‖Y₁‖ ≤ C₁ * α' := hY₁ ▸ s₀ ξ₁ h₁
  have s₂ : ‖Y₂‖ ≤ C₁ * α' := hY₂ ▸ s₀ ξ₂ h₂
  have s₃ : ‖Y₃‖ ≤ C₁ * ρ' := hY₃ ▸ (H₁ hn U H.gauge.gauge _ μ (hP hc₁.le hω₁) _ _ hρ'₀
    ((hρα'.trans hαα').trans hα₁) (fun κ z hz ↦ (h₁ κ z hz).trans (hαα'.trans hα₁)) h₃).1
  have hsmall : C₁ * α' ≤ 1 / 128 := by
    nlinarith [mul_le_mul_of_nonneg_left hαα' hC₁]
  -- the second-order additivity, and `𝐀ᴾ` against `Y₂ - Y₁`
  have hadd : ‖Y₃ - (Y₂ - Y₁)‖ ≤ K * α' * ρ' := by
    rw [hY₁, hY₂, hY₃]
    exact H₂ hn U H.gauge.gauge _ μ (hP hc₂.le hω₂) _ _ _ hρ'₀ hρα' (hαα'.trans hα₂) h₁ h₃ h₂
      fun κ z hz ↦ H.expU_eq_mul κ (dinf_le_of_boxBond hz)
  have hexp : expU (Complex.I • Y₂) =
      expU (Complex.I • (((2 * h + 1 : ℕ) : ℝ) * a) • AP) * expU (Complex.I • Y₁) := by
    simp only [movedAverage, expMul, mul_smul Complex.I, Complex.coe_smul,
      smul_firstMovedField_apply ha, ← mul_assoc, mul_left_inj] at hV
    rw [hY₁, hY₂]
    exact hV
  have hAP' : ‖(((2 * h + 1 : ℕ) : ℝ) * a) • AP‖ ≤ 1 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine ((mul_le_mul_of_nonneg_right hat (norm_nonneg _)).trans hAP.2.2).trans ?_
    gcongr
    linarith
  have hfar := norm_sub_le_of_expU_eq_mul hAP' (s₁.trans hsmall)
    ((s₂.trans hsmall).trans_lt (by norm_num)) hexp hadd
  -- the transform by the site factor
  obtain ⟨-, hv, hv₁⟩ := Hv hmk U H.gauge ξ₁ H.mem₁ ha hat hα₀ hα₃ y
    (H.plaqBoundHS hq₀.le hq₁ hd.le hω₃) fun κ z ↦ H.norm_le₁ κ
  have hAd := norm_Ad_sub_le_of_isU (G.unitary _ (G.carrier.inv_mem hv)) Y₃
  rw [norm_inv_sub_one' (G.unitary _ hv)] at hAd
  have hsum : (((2 * h + 1 : ℕ) : ℝ) * a) * ‖twoStepField U a ξ₁ ξ μ y - AP‖ ≤
      (2 * D * C₁ + K + 128 * C₁ * (C₁ + K)) * (α' * ρ') := by
    have e : (((2 * h + 1 : ℕ) : ℝ) * a) • (twoStepField U a ξ₁ ξ μ y - AP) =
        Ad (movedSiteFactor U a ξ₁ y)⁻¹ Y₃ - Y₃ + (Y₃ - (((2 * h + 1 : ℕ) : ℝ) * a) • AP) := by
      rw [sub_add_sub_cancel, smul_sub, twoStepField, ← Complex.coe_smul, ← Ad_smul,
        Complex.coe_smul, smul_firstMovedField_apply ha, hY₃,
        RetainedSmallField.SignedPerm.expMul_eq_moveC]
    rw [← Real.norm_of_nonneg (show 0 ≤ ((2 * h + 1 : ℕ) : ℝ) * a by positivity), ← norm_smul, e]
    calc _ ≤ 2 * (D * α') * (C₁ * ρ') +
          (K * α' * ρ' + 128 * (C₁ * α') * (C₁ * ρ' + K * 1 * ρ')) := by
          refine norm_add_le_of_le (hAd.trans ?_) (hfar.trans ?_)
          · gcongr
            rwa [hα', ← mul_assoc]
          · gcongr
      _ = _ := by ring
  rw [← mul_le_mul_iff_right₀ (show 0 < ((2 * h + 1 : ℕ) : ℝ) * a by positivity)]
  calc _ = t * ((((2 * h + 1 : ℕ) : ℝ) * a) * ‖twoStepField U a ξ₁ ξ μ y - AP‖) := by ring
    _ ≤ t * ((2 * D * C₁ + K + 128 * C₁ * (C₁ + K)) * (α' * ρ')) := by gcongr
    _ = (2 * D * C₁ + K + 128 * C₁ * (C₁ + K)) * α * ρ * (a * a / t) := by
        rw [hα', hρ']
        field_simp
    _ ≤ (2 * D * C₁ + K + 128 * C₁ * (C₁ + K)) * α * ρ *
        (((2 * h + 1 : ℕ) : ℝ) * a * (((2 * h + 1 : ℕ) : ℝ) * a) / t) := by
        gcongr <;> exact le_mul_of_one_le_left ha.le hL
    _ = _ := by ring

/-- **The two routes to the average of a doubly moved field** (Supplement `lem:moved-readings`, the
first step of the proof and the bound of `𝐀ᶜ - 𝐀ᴾ`). There are numbers `c > 0` and `C`, which depend
on `G` and `L = 2h + 1` only, with the following property. Under `IsTwoStepMoveAt` at a site `y` of
`T^{(0)}`, with `a₀ = L a ≤ t` and `ω, α ≤ c`, let `V_i = e^{ia₀Y_U(ξ_i)}M(U)`. Then

* `σ(y) ∈ G`, `‖σ(y) - 1‖ ≤ C α a/t`, and `σ(y) = 1` if `ξ` vanishes at the bonds with both
  ends in the block of `y`;
* `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ` at the bonds from `y`;
* `t ‖𝐀ᶜ - 𝐀ᴾ‖ ≤ C α ρ a₀/t` at such a bond for every `𝐀ᴾ` with `t ‖𝐀ᴾ‖ ≤ c` and
  `V₂ = e^{ia₀𝐀ᴾ}V₁`.

The source states this for the families of `lem:moved-families`; here the three forms are any forms
with `e^{iaξ₂}U = e^{iaξ}e^{iaξ₁}U` near `Ly`. -/
theorem exists_gauge_firstMovedField_of_expMul [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)) (ξ₁ ξ ξ₂ : Form1 N (nn h m (k + 1) 0))
        {a t ω α ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → ω ≤ c → α ≤ c →
      ∀ y : Site (nn h m (k + 1) 1), IsTwoStepMoveAt G U ξ₁ ξ ξ₂ a t ω α ρ y →
        twoStepGauge U a ξ₁ ξ ξ₂ y ∈ G.carrier ∧
        ‖(twoStepGauge U a ξ₁ ξ ξ₂ y : Mat) - 1‖ ≤ C * α * (a / t) ∧
        ((∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ h →
            dinf (z + unit _ κ) (up h m (k + 1) 0 y) ≤ h → ξ κ z = 0) →
          twoStepGauge U a ξ₁ ξ ξ₂ y = 1) ∧
        ∀ μ, movedAverage U a ξ₂ μ (Site.cast (nn_succ_succ h m k 0) y) =
          twoStepGauge U a ξ₁ ξ ξ₂ y *
            (expU (Complex.I • (((2 * h + 1 : ℕ) : ℝ) * a) • twoStepField U a ξ₁ ξ μ y) *
              movedAverage U a ξ₁ μ (Site.cast (nn_succ_succ h m k 0) y)) *
            (twoStepGauge U a ξ₁ ξ ξ₂ (y + unit _ μ))⁻¹ ∧
          ∀ AP : Mat, t * ‖AP‖ ≤ c →
            movedAverage U a ξ₂ μ (Site.cast (nn_succ_succ h m k 0) y) =
              expU (Complex.I • (((2 * h + 1 : ℕ) : ℝ) * a) • AP) *
                movedAverage U a ξ₁ μ (Site.cast (nn_succ_succ h m k 0) y) →
            t * ‖twoStepField U a ξ₁ ξ μ y - AP‖ ≤
              C * α * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_twoStepGauge_bounds G hGc h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := exists_norm_twoStepField_sub_le G hGc h hh
  refine ⟨min c₁ c₂, max C₁ C₂, by positivity, hC₁.trans (le_max_left _ _), ?_⟩
  intro m k hmk U ξ₁ ξ ξ₂ a t ω α ρ ha hat hω hα y H
  obtain ⟨hω₁, hω₂⟩ := le_min_iff.1 hω
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.1 hα
  have ht := (div_le_one_of_mul_le ha hat).1
  have hρ := H.nonneg ht
  have hα₀ := hρ.trans H.le
  obtain ⟨hσ, hσ₁, hσ₀, hV⟩ := H₁ hmk U ξ₁ ξ ξ₂ ha hat hω₁ hα₁ y H
  refine ⟨hσ, hσ₁.trans (by gcongr; exact le_max_left _ _), hσ₀, fun μ ↦ ⟨hV μ, fun AP hAP e ↦ ?_⟩⟩
  exact (H₂ hmk U ξ₁ ξ ξ₂ ha hat hω₂ hα₂ y H μ AP (hAP.trans (min_le_right _ _)) e).trans
    (by gcongr; exact le_max_right _ _)

end MultiscaleAverages

end CoreLean
