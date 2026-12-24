/-
The product commutators of `K(h)` at a site (BALABAN_CORE.tex, `lem:vector-commutator`(i): "each of the ten products
`𝒟₁𝒟₂` … `[h, 𝒟₁𝒟₂]u` … by `eq:commutator-second`"), on the fine model with the spacing `a`: for differences of either
kind (`sD b U κ`, the shift `z ↦ z + sh b κ`), `‖h𝒟₁𝒟₂u - 𝒟₁𝒟₂(hu)‖(x) ≤ 8m(2G) + m₂‖u(x)‖` from the first and second
differences of `h` (`|Δh| ≤ am`, `|Δ²h| ≤ a²m₂`), the links (`‖Ad^{±1}‖ ≤ 2`), and the forward differences of `u` at the
sites within the distance `2` of `x` (`≤ G`; a backward difference is a transported forward one, `Dbw_eq_Dfw_a`).

* `sD`, `sD_σ`, `dinf_shv_le`, `sD_D_le`; `commDD_site`.
-/
module

public import CoreLean.WalkVecDecomp
public import CoreLean.WalkUnitsL2DD
public import CoreLean.SFSecondBw

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators WalkCommutators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The shift of the difference of either kind. -/
def sD {n : ℕ} [NeZero n] (b : Bool) (U : Config N n) (κ : Fin 4) : Shift N (Site n) :=
  if b then sFw U κ else sBw U κ

lemma sD_σ {n : ℕ} [NeZero n] (b : Bool) (U : Config N n) (κ : Fin 4) (z : Site n) :
    (sD b U κ).σ z = z + sh b κ := by
  cases b
  · show z - unit n κ = z + (if false = true then unit n κ else -unit n κ)
    simp [sub_eq_add_neg]
  · show z + unit n κ = z + (if true = true then unit n κ else -unit n κ)
    simp

lemma dinf_shv_le (T : SeqDom) (b : Bool) (κ : Fin 4) (z : Site (SequenceAverages.N0 T)) :
    Blocks.dinf (z + sh b κ) z ≤ 1 := by
  cases b
  · have e : z + sh (n := SequenceAverages.N0 T) false κ = z - unit _ κ := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e]
    have := SFBounds.dinf_add_unit' T (z - unit _ κ) κ
    rwa [sub_add_cancel, Blocks.dinf_comm] at this
  · have e : z + sh (n := SequenceAverages.N0 T) true κ = z + unit _ κ := by simp only [sh]; simp
    rw [e]
    exact SFBounds.dinf_add_unit' T z κ

/-- **A difference of either kind** is bounded by the forward differences near the site. -/
lemma sD_D_le (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → Mat)
    (x : Site (SequenceAverages.N0 T)) (b : Bool) (κ : Fin 4) {a G : ℝ}
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hG : ∀ ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) U ν u z‖ ≤ G) {z : Site (SequenceAverages.N0 T)}
    (hz : Blocks.dinf z x ≤ 1) : ‖(sD b U κ).D (a : ℂ) u z‖ ≤ 2 * G := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG κ x (by rw [SFBounds.dinf_self'']; omega))
  cases b
  · show ‖Dbw (a : ℂ) U κ u z‖ ≤ 2 * G
    rw [SFBounds.Dbw_eq_Dfw_a T (a : ℂ) U κ u z, norm_neg]
    have hz' : Blocks.dinf (z - unit _ κ) x ≤ 2 := by
      have h1 := Blocks.dinf_triangle (z - unit _ κ) z x
      have h2 : Blocks.dinf (z - unit _ κ) z ≤ 1 := by
        have := SFBounds.dinf_add_unit' T (z - unit _ κ) κ
        rwa [sub_add_cancel, Blocks.dinf_comm] at this
      omega
    exact (hlink κ _ _).2.trans (by linarith [hG κ _ hz'])
  · show ‖Dfw (a : ℂ) U κ u z‖ ≤ 2 * G
    linarith [hG κ z (by omega)]
/-- **One product commutator of `K(h)` at a site.** -/
theorem commDD_site (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℝ) (u : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T))
    (b₁ : Bool) (κ₁ : Fin 4) (b₂ : Bool) (κ₂ : Fin 4) {a m m₂ G : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : ∀ b κ z, |h (z + sh b κ) - h z| ≤ a * m)
    (h2 : |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x| ≤ a ^ 2 * m₂)
    (hG : ∀ ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) U ν u z‖ ≤ G) :
    ‖commDD (a : ℂ) (sD b₁ U κ₁) (sD b₂ U κ₂) (fun z => ((h z : ℝ) : ℂ)) u x‖ ≤ 8 * m * (2 * G) + m₂ * ‖u x‖ := by
  have hainv : (0 : ℝ) < a⁻¹ := inv_pos.2 ha
  have hσ1 := sD_σ b₁ U κ₁
  have hσ2 := sD_σ b₂ U κ₂
  have hnorm : ∀ r : ℝ, ‖((a : ℂ))⁻¹ * (r : ℂ)‖ = a⁻¹ * |r| := fun r => by
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
  unfold commDD
  refine comm_DD_bound (sD b₁ U κ₁) (sD b₂ U κ₂) ha _ u x hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the transport of the first shift
    intro Z
    cases b₁
    · show ‖Ad (U.val ⟨x, κ₁, false⟩) Z‖ ≤ 2 * ‖Z‖
      exact (hlink κ₁ (x - unit _ κ₁) Z).2
    · exact (hlink κ₁ x Z).1
  · -- `h - h^{𝒟₁𝒟₂}`
    show ‖((h x : ℝ) : ℂ) - ((h ((sD b₂ U κ₂).σ ((sD b₁ U κ₁).σ x)) : ℝ) : ℂ)‖ ≤ 2 * a * m
    rw [hσ1, hσ2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have t1 := h1 b₁ κ₁ x
    have t2 := h1 b₂ κ₂ (x + sh b₁ κ₁)
    calc |h x - h (x + sh b₁ κ₁ + sh b₂ κ₂)|
        ≤ |h (x + sh b₁ κ₁) - h x| + |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁)| := by
          rw [abs_sub_comm (h (x + sh b₁ κ₁)) (h x)]
          exact abs_sub_le _ _ _ |>.trans (by rw [abs_sub_comm (h (x + sh b₁ κ₁))])
      _ ≤ a * m + a * m := add_le_add t1 t2
      _ = 2 * a * m := by ring
  · -- `∂_𝒟₁ h^{𝒟₂}`
    show ‖((a : ℂ))⁻¹ * (((h ((sD b₂ U κ₂).σ ((sD b₁ U κ₁).σ x)) : ℝ) : ℂ) -
      ((h ((sD b₂ U κ₂).σ x) : ℝ) : ℂ))‖ ≤ m
    rw [hσ1, hσ2, hσ2, ← Complex.ofReal_sub, hnorm]
    have t := h1 b₁ κ₁ (x + sh b₂ κ₂)
    rw [add_right_comm] at t
    calc a⁻¹ * |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₂ κ₂)| ≤ a⁻¹ * (a * m) := by gcongr
      _ = m := by field_simp
  · -- `(∂_𝒟₂ h)^{𝒟₁}`
    show ‖((a : ℂ))⁻¹ * (((h ((sD b₂ U κ₂).σ ((sD b₁ U κ₁).σ x)) : ℝ) : ℂ) -
      ((h ((sD b₁ U κ₁).σ x) : ℝ) : ℂ))‖ ≤ m
    rw [hσ1, hσ2, ← Complex.ofReal_sub, hnorm]
    calc a⁻¹ * |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁)| ≤ a⁻¹ * (a * m) := by
          gcongr; exact h1 b₂ κ₂ (x + sh b₁ κ₁)
      _ = m := by field_simp
  · -- the second difference of `h`
    show ‖((a : ℂ))⁻¹ * (((a : ℂ))⁻¹ * (((h ((sD b₂ U κ₂).σ ((sD b₁ U κ₁).σ x)) : ℝ) : ℂ) -
      ((h ((sD b₁ U κ₁).σ x) : ℝ) : ℂ)) - ((a : ℂ))⁻¹ * (((h ((sD b₂ U κ₂).σ x) : ℝ) : ℂ) - ((h x : ℝ) : ℂ)))‖ ≤ m₂
    rw [hσ1, hσ2, hσ2, ← mul_sub, ← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha]
    have e : h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - (h (x + sh b₂ κ₂) - h x) =
        h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x := by ring
    rw [e]
    calc a⁻¹ * a⁻¹ * |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x|
        ≤ a⁻¹ * a⁻¹ * (a ^ 2 * m₂) := by gcongr
      _ = m₂ := by field_simp
  · exact sD_D_le T U u x b₂ κ₂ hlink hG (by rw [SFBounds.dinf_self'']; omega)
  · exact sD_D_le T U u _ b₂ κ₂ hlink hG (by rw [hσ1]; exact dinf_shv_le T b₁ κ₁ x)
  · exact sD_D_le T U u x b₁ κ₁ hlink hG (by rw [SFBounds.dinf_self'']; omega)

end WalkLocal
end CoreLean

end
