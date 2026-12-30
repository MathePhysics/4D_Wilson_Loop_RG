module

public import CoreLean.WilsonLoop.Core.LinearGaugePair

/-!
# A regular term at a smooth pair

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`: at a pair which is smooth on a ball about a site `x₀`, a regular term is its value at the trivial pair, plus half its second derivative at the affine field `L^{F̂}` of a constant curvature `F̂`, plus an error of a higher order. The curvature is that of the pair in the linear gauge about `x₀`; it does not depend on the domain of the term.

* `IsSmoothOnBall`, `IsSmoothPairRep.isSmoothOnBall`: the bounds of the field on the ball, in units of the lattice.
* `smoothCurvature`: the curvature `F̂`, with `smoothCurvature_mem`, `norm_smoothCurvature_le`.
* `isNearSize_constCurvatureForm`, `isNearSize_affineRemainder`: the sizes of the affine field and of the remainder.
* `RegularFamily.IsRegular.norm_term_sub_affine_le`: the statement.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {X : Finset (Site S.size)} {j D : ℕ} {r h t β' βd : ℝ} {x₀ x : Site S.size} {A : Form1 N S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bounds of a smooth field on the ball of the radius `D`** about `x₀`, for the products with the spacing. -/
structure IsSmoothOnBall (G : GaugeGroup N) (S : Scales) (j D : ℕ) (r h t β' : ℝ) (x₀ : Site S.size) (A : Form1 N S.size) : Prop where
  mem : ∀ ν x, d1 x₀ x ≤ D → A ν x ∈ G.lieC
  sup : ∀ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖A ν x‖ ≤ h * t / S.L ^ j
  grad : ∀ κ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖(A ν (x + unit S.size κ) - A ν x : Matrix (Fin N) (Fin N) ℂ)‖ ≤ h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2
  holder : ∀ κ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖((A ν (x + unit S.size κ) - A ν x) - (A ν (x₀ + unit S.size κ) - A ν x₀) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * h ^ (2 + β') * t * r / ((S.L : ℝ) ^ j) ^ 2
  shift : ∀ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖(A ν x - A ν x₀ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ r * (h ^ 2 * t) / S.L ^ j

theorem IsSmoothPairRep.isSmoothOnBall {Q : Finset (Site S.size)} {q : PairOn N Q} {u : Site S.size → G.carrier} {F : SecondEntryForms N S.size} (H : IsSmoothPairRep j βd h t β' q u A F) (hh : 0 ≤ h) (ht : 0 ≤ t) (hβ : 0 ≤ β') (hβ1 : β' ≤ 1) (hr : 1 ≤ r) (hDr : (D : ℝ) ≤ r * S.L ^ j)
    (hball : ∀ x μ ν, d1 x₀ x ≤ D → plaqCorners x μ ν ⊆ Q) : IsSmoothOnBall G S j D r h t β' x₀ A := by
  have h0 := S.spacing_pos 0
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hLj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have hb : ∀ ν x, d1 x₀ x ≤ D → (ν, x) ∈ bondsIn Q := fun ν x hx ↦ by
    obtain ⟨p1, p2, -, -⟩ := plaqCorners_subset_iff.1 (hball x ν ν hx)
    exact mem_bondsIn.2 ⟨p1, p2⟩
  have eD : ∀ κ ν x, Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x = (S.spacing 0 : ℂ)⁻¹ • (A ν (x + unit S.size κ) - A ν x) := fun κ ν x ↦ D0_trivial_apply (S.spacing 0 : ℂ) (A ν) κ x
  have eN : ∀ (Z : Mat) {c : ℝ}, S.spacing j ^ 2 * ‖(S.spacing 0 : ℂ)⁻¹ • Z‖ ≤ c → S.spacing 0 * ‖Z‖ ≤ c / ((S.L : ℝ) ^ j) ^ 2 := fun Z c hc ↦ by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, hLj] at hc
    rw [le_div_iff₀' (by positivity)]
    refine le_trans (le_of_eq ?_) hc
    field_simp
  have hgrad : ∀ κ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖(A ν (x + unit S.size κ) - A ν x : Mat)‖ ≤ h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2 := fun κ ν x hx ↦ by
    have := H.norm_grad_le x κ ν (hball x κ ν hx)
    rw [eD] at this
    exact eN _ this
  refine ⟨fun ν x hx ↦ H.A_mem _ (hb ν x hx), fun ν x hx ↦ ?_, hgrad, fun κ ν x hx ↦ ?_, fun ν x hx ↦ ?_⟩
  · have := H.norm_A_le _ (hb ν x hx)
    rw [hLj, mul_assoc] at this
    exact (le_div_iff₀' hs0).2 this
  · have h1 := H.norm_grad_sub_le x₀ x κ ν (hball x₀ κ ν hx0) (hball x κ ν hx)
    rw [eD, eD, ← smul_sub] at h1
    refine eN _ (h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have h2 : (d1 x₀ x : ℝ) / S.L ^ j ≤ r := (div_le_iff₀ hs0).2 ((Nat.cast_le.2 hx).trans hDr)
    calc _ ≤ r ^ β' := Real.rpow_le_rpow (by positivity) h2 hβ
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hβ1
      _ = r := Real.rpow_one r
  · have h1 := norm_sub_le_of_ball (f := A ν) (K := h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2 / S.spacing 0) (fun x κ hx _ ↦ (le_div_iff₀' h0).2 (hgrad κ ν x hx)) hx
    have h2 : (d1 x₀ x : ℝ) ≤ r * S.L ^ j := (Nat.cast_le.2 hx).trans hDr
    calc _ ≤ S.spacing 0 * (d1 x₀ x * (h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2 / S.spacing 0)) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = d1 x₀ x * (h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2) := by field_simp
      _ ≤ r * S.L ^ j * (h ^ 2 * t / ((S.L : ℝ) ^ j) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by field_simp

/-- The field in the linear gauge about `x₀` with its own values there. -/
abbrev ownGauged (S : Scales) (x₀ : Site S.size) (A : Form1 N S.size) : Form1 N S.size := gaugedAt (S.spacing 0) (fun ν ↦ A ν x₀) x₀ A

/-- **The curvature `F̂`** of a smooth field at `x₀` (Core, the proof of `lem:cell-smooth`, "The affine part"). -/
def smoothCurvature (S : Scales) (x₀ : Site S.size) (A : Form1 N S.size) : Fin 4 → Fin 4 → Mat := curvatureAt (S.spacing 0) x₀ (ownGauged S x₀ A)

/-- The conditions on the numbers: `h` and `t` are at most one, `r` is at least one, and `rht` is small. -/
structure AreSmoothNumbers (r h t β' : ℝ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1
  t_pos : 0 < t
  t_le : t ≤ 1
  β_pos : 0 < β'
  β_le : β' ≤ 1
  one_le : 1 ≤ r
  small : 2 ^ 12 * (r * h * t) ≤ 1

namespace AreSmoothNumbers

variable (hn : AreSmoothNumbers r h t β')

include hn

theorem ht_le : h * t ≤ r * h * t := by
  have := mul_le_mul_of_nonneg_right hn.one_le (mul_nonneg hn.h_pos.le hn.t_pos.le)
  rwa [one_mul, ← mul_assoc] at this

theorem sq_le : h ^ 2 * t ≤ h * t := by
  have := mul_le_mul_of_nonneg_right hn.h_le (mul_nonneg hn.h_pos.le hn.t_pos.le)
  calc _ = h * (h * t) := by ring
    _ ≤ 1 * (h * t) := this
    _ = _ := one_mul _

theorem rpow_le_sq : h ^ (2 + β') ≤ h ^ 2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hn.h_pos hn.h_le (by linarith only [hn.β_pos])

theorem cube_le : h ^ 3 ≤ h ^ (2 + β') := by
  rw [show h ^ 3 = h ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast h 3).symm]
  exact Real.rpow_le_rpow_of_exponent_ge hn.h_pos hn.h_le (by push_cast; linarith only [hn.β_le])

/-- The first differences of the field in the linear gauge. -/
theorem step_le : 2 ^ 13 * (h * t) * (h * t + r * (h ^ 2 * t)) + 2 ^ 5 * (h ^ 2 * t) ≤ 2 ^ 15 * (h ^ 2 * t) := by
  have h1 : 0 ≤ h ^ 2 * t := mul_nonneg (sq_nonneg h) hn.t_pos.le
  have h2 : h * t * (h * t) ≤ h ^ 2 * t := by
    calc h * t * (h * t) = h ^ 2 * t * t := by ring
      _ ≤ h ^ 2 * t * 1 := mul_le_mul_of_nonneg_left hn.t_le h1
      _ = _ := mul_one _
  have h3 : h * t * (r * (h ^ 2 * t)) ≤ h ^ 2 * t := by
    calc h * t * (r * (h ^ 2 * t)) = r * h * t * (h ^ 2 * t) := by ring
      _ ≤ 1 * (h ^ 2 * t) := mul_le_mul_of_nonneg_right (by linarith only [hn.small, hn.ht_le, mul_pos hn.h_pos hn.t_pos]) h1
      _ = _ := one_mul _
  linarith only [h1, h2, h3]

/-- The difference of the first differences. -/
theorem second_le : 2 ^ 21 * (r * (h * t)) * (h * t) ^ 2 + 2 ^ 13 * (h * t) * (r * (h ^ 2 * t) + 2 * (h ^ 2 * t)) + 2 ^ 5 * (2 * h ^ (2 + β') * t * r) + 2 ^ 16 * (h ^ 2 * t) * (r * (h * t) + r * (h ^ 2 * t)) ≤ 2 ^ 22 * (r * h ^ (2 + β') * t) := by
  have hr := hn.one_le
  have r0 : 0 < r := one_pos.trans_le hr
  have h0 := hn.h_pos
  have t0 := hn.t_pos
  have q0 : 0 ≤ r * h ^ 3 * t := by positivity
  have k : r * h ^ 3 * t ≤ r * h ^ (2 + β') * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.cube_le r0.le) t0.le
  have t2 : t ^ 2 ≤ t := by nlinarith only [hn.t_le, t0]
  have t3 : t ^ 3 ≤ t := by nlinarith only [hn.t_le, t0, t2]
  have a1 : r * (h * t) * (h * t) ^ 2 ≤ r * h ^ 3 * t := by
    calc _ = r * h ^ 3 * t ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t3 (by positivity)
  have a2 : h * t * (r * (h ^ 2 * t)) ≤ r * h ^ 3 * t := by
    calc _ = r * h ^ 3 * t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t2 (by positivity)
  have a3 : h * t * (h ^ 2 * t) ≤ r * h ^ 3 * t := by
    calc _ = 1 * (h ^ 3 * t ^ 2) := by ring
      _ ≤ r * (h ^ 3 * t) := mul_le_mul hr (mul_le_mul_of_nonneg_left t2 (by positivity)) (by positivity) r0.le
      _ = _ := by ring
  have a4 : h ^ 2 * t * (r * (h ^ 2 * t)) ≤ r * h ^ 3 * t := by
    calc _ = h * (h * t * (r * (h ^ 2 * t))) := by ring
      _ ≤ 1 * (h * t * (r * (h ^ 2 * t))) := mul_le_mul_of_nonneg_right hn.h_le (by positivity)
      _ ≤ _ := by rw [one_mul]; exact a2
  have e : (2 : ℝ) ^ 5 * (2 * h ^ (2 + β') * t * r) = 2 ^ 6 * (r * h ^ (2 + β') * t) := by ring
  rw [e]
  linarith only [a1, a2, a3, a4, k, q0]

end AreSmoothNumbers

section Ball

variable [NeZero N] (hA : IsSmoothOnBall G S j D r h t β' x₀ A) (hn : AreSmoothNumbers r h t β') (hD1 : 1 ≤ D) (hD : 4 * (D + 1) < S.size) (hDr : (D : ℝ) ≤ r * S.L ^ j)

include hA hn hD hDr

theorem IsSmoothOnBall.norm_step_le (κ ν : Fin 4) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit S.size κ) ≤ D) :
    S.spacing 0 * ‖(ownGauged S x₀ A ν (x + unit S.size κ) - ownGauged S x₀ A ν x : Mat)‖ ≤ 2 ^ 15 * (h ^ 2 * t) / ((S.L : ℝ) ^ j) ^ 2 := by
  have hs : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have r1 := hn.small
  have r2 := hn.ht_le
  have r3 : r * (h ^ 2 * t) ≤ r * h * t := (mul_le_mul_of_nonneg_left hn.sq_le (one_pos.trans_le hn.one_le).le).trans_eq (by ring)
  exact (norm_gaugedAt_step_le (S.spacing_pos 0) hs (by omega) hDr (fun ν ↦ hA.sup ν x₀ hx0) hA.shift (by linarith only [r1]) (by linarith only [r1, r2]) (by linarith only [r1, r3]) (fun κ ν x hx _ ↦ hA.grad κ ν x hx) κ ν hx hx').trans
    (div_le_div_of_nonneg_right hn.step_le (by positivity))

include hD1

theorem IsSmoothOnBall.norm_step_sub_le (κ ν : Fin 4) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit S.size κ) ≤ D) :
    S.spacing 0 * ‖((ownGauged S x₀ A ν (x + unit S.size κ) - ownGauged S x₀ A ν x) - (ownGauged S x₀ A ν (x₀ + unit S.size κ) - ownGauged S x₀ A ν x₀) : Mat)‖ ≤ 2 ^ 22 * (r * h ^ (2 + β') * t) / ((S.L : ℝ) ^ j) ^ 2 := by
  have hs : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have r1 := hn.small
  have r2 := hn.ht_le
  have r4 := hn.sq_le
  have r3 : r * (h ^ 2 * t) ≤ r * h * t := (mul_le_mul_of_nonneg_left hn.sq_le (one_pos.trans_le hn.one_le).le).trans_eq (by ring)
  exact (norm_gaugedAt_step_sub_le (S.spacing_pos 0) hs (by omega) hDr (fun ν ↦ hA.sup ν x₀ hx0) hA.shift (by linarith only [r1]) (by linarith only [r1, r2]) (by linarith only [r1, r3]) (fun κ ν x hx _ ↦ hA.grad κ ν x hx) rfl hD1 (by linarith only [r1, r2, r4]) (fun κ ν x hx _ ↦ hA.holder κ ν x hx) κ ν hx hx').trans
    (div_le_div_of_nonneg_right hn.second_le (by positivity))

theorem IsSmoothOnBall.norm_smoothCurvature_le (κ ν : Fin 4) : S.spacing j ^ 2 * ‖smoothCurvature S x₀ A κ ν‖ ≤ 2 ^ 16 * (h ^ 2 * t) := by
  have h0 := S.spacing_pos 0
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have h1 : ∀ κ ν, S.spacing j ^ 2 * ‖slopeAt (S.spacing 0) x₀ (ownGauged S x₀ A) κ ν‖ ≤ 2 ^ 15 * (h ^ 2 * t) := fun κ ν ↦ by
    have h2 := hA.norm_step_le hn hD hDr κ ν hx0 ((WalkLocal.d1_add_unit_le x₀ κ).trans hD1)
    rw [le_div_iff₀' (by positivity)] at h2
    unfold slopeAt
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, S.spacing_eq_pow_mul j]
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have h3 := mul_le_mul_of_nonneg_left (norm_sub_le (slopeAt (S.spacing 0) x₀ (ownGauged S x₀ A) κ ν) (slopeAt (S.spacing 0) x₀ (ownGauged S x₀ A) ν κ)) (sq_nonneg (S.spacing j))
  unfold smoothCurvature curvatureAt
  linarith only [h1 κ ν, h1 ν κ, h3]

theorem IsSmoothOnBall.ownGauged_mem (hG : G.LieInput) (ν : Fin 4) (hx : d1 x₀ x ≤ D) : ownGauged S x₀ A ν x ∈ G.lieC := by
  have h0 := S.spacing_pos 0
  have hs : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have r1 := hn.small
  have r2 := hn.ht_le
  have r3 : r * (h ^ 2 * t) ≤ r * h * t := (mul_le_mul_of_nonneg_left hn.sq_le (one_pos.trans_le hn.one_le).le).trans_eq (by ring)
  have e0 : 0 ≤ r * (h ^ 2 * t) := mul_nonneg (one_pos.trans_le hn.one_le).le (mul_nonneg (sq_nonneg h) hn.t_pos.le)
  refine gaugedAt_mem_lieC h0 hG (fun ν ↦ hA.mem ν x₀ hx0) (hA.mem ν x hx) ?_ ?_ ?_
  · exact (norm_linExp_crdAt_le h0 (one_pos.trans_le hs) (by omega) hDr (fun ν ↦ hA.sup ν x₀ hx0) hx).trans (by linarith only [r1])
  · exact (hA.sup ν x₀ hx0).trans ((div_le_self (mul_nonneg hn.h_pos.le hn.t_pos.le) hs).trans (by linarith only [r1, r2]))
  · exact (hA.shift ν x hx).trans ((div_le_self e0 hs).trans (by linarith only [r1, r3]))

theorem IsSmoothOnBall.slopeAt_mem (hG : G.LieInput) (κ ν : Fin 4) : slopeAt (S.spacing 0) x₀ (ownGauged S x₀ A) κ ν ∈ G.lieC := by
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  exact _root_.CoreLean.WilsonLoop.slopeAt_mem hG (hA.ownGauged_mem hn hD1 hD hDr hG ν ((WalkLocal.d1_add_unit_le x₀ κ).trans hD1)) (hA.ownGauged_mem hn hD1 hD hDr hG ν hx0)

theorem IsSmoothOnBall.smoothCurvature_mem (hG : G.LieInput) (κ ν : Fin 4) : smoothCurvature S x₀ A κ ν ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem (hA.slopeAt_mem hn hD1 hD hDr hG κ ν) (hA.slopeAt_mem hn hD1 hD hDr hG ν κ)

/-! ### The sizes of the affine field and of the remainder -/

omit [NeZero N] hA hn hD1 hD hDr in
theorem constCurvatureForm_eq_linExp {n : ℕ} [NeZero n] (a : ℝ) (x₀ : Site n) (K : Fin 4 → Fin 4 → Mat) (ν : Fin 4) (x : Site n) : constCurvatureForm a x₀ K ν x = linExp a (fun κ ↦ (2 : ℂ)⁻¹ • K κ ν) (crdAt x₀) x := by
  rw [constCurvatureForm_apply, linExp, smul_sum]
  exact sum_congr rfl fun κ _ ↦ smul_comm _ _ _

theorem IsSmoothOnBall.isNearSize_constCurvatureForm (hG : G.LieInput) (hX : ∀ x ∈ X, d1 x₀ x ≤ D) (β : ℝ) :
    IsNearSize G S X j β (2 ^ 15 * (r * (h ^ 2 * t))) (constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A), 0) := by
  have h0 := S.spacing_pos 0
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have e0 : 0 ≤ h ^ 2 * t := mul_nonneg (sq_nonneg h) hn.t_pos.le
  have r0 : 0 ≤ r := (one_pos.trans_le hn.one_le).le
  have hC : ∀ ν κ, S.spacing 0 * ‖(2 : ℂ)⁻¹ • smoothCurvature S x₀ A κ ν‖ ≤ 2 ^ 15 * (h ^ 2 * t) / (S.L ^ j * S.spacing 0) / S.L ^ j := fun ν κ ↦ by
    have h1 := hA.norm_smoothCurvature_le hn hD1 hD hDr κ ν
    rw [S.spacing_eq_pow_mul j] at h1
    rw [norm_smul, norm_inv, Complex.norm_ofNat, div_div, le_div_iff₀' (by positivity)]
    calc _ = 2⁻¹ * (((S.L : ℝ) ^ j * S.spacing 0) ^ 2 * ‖smoothCurvature S x₀ A κ ν‖) := by ring
      _ ≤ 2⁻¹ * (2 ^ 16 * (h ^ 2 * t)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  have hgr : h ^ 2 * t ≤ r * (h ^ 2 * t) := le_mul_of_one_le_left e0 hn.one_le
  refine ⟨fun ν x ↦ ?_, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, isFieldOfSize_one_of_lattice (fun b hb ↦ ?_) fun κ ν x hx ↦ ?_, 0, SecondEntryForms.isFormOf_zero _ _ _ _, SecondEntryForms.IsOfSizeOn.zero _ _ _ _ _ (by positivity)⟩
  · change constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) ν x ∈ G.lieC
    rw [constCurvatureForm_eq_linExp]
    exact linExp_crdAt_mem hG (fun κ ↦ (G.lieCSubmodule hG).smul_mem _ (hA.smoothCurvature_mem hn hD1 hD hDr hG κ ν)) x
  · have h1 := norm_linExp_crdAt_le h0 hs0 (by omega) hDr (hC b.1) (hX _ (mem_bondsIn.1 hb).1)
    change S.spacing 0 * ‖constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) b.1 b.2‖ ≤ _
    rw [constCurvatureForm_eq_linExp]
    refine (mul_le_mul_of_nonneg_left h1 h0.le).trans_eq ?_
    field_simp
  · obtain ⟨p1, p2, -, -⟩ := plaqCorners_subset_iff.1 hx
    change S.spacing 0 * ‖(constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) ν (x + unit S.size κ) - constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) ν x : Mat)‖ ≤ _
    rw [constCurvatureForm_eq_linExp, constCurvatureForm_eq_linExp, linExp_step (linChart_crdAt (W := {x | d1 x₀ x ≤ D}) (by omega) fun _ h ↦ h) _ ⟨hX _ p1, hX _ p2⟩, add_sub_cancel_left, norm_ofReal_smul_mat h0.le]
    refine (mul_le_mul_of_nonneg_left (hC ν κ) h0.le).trans ?_
    calc _ = 2 ^ 15 * (h ^ 2 * t) / ((S.L : ℝ) ^ j) ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgr (by norm_num)) (by positivity)

theorem IsSmoothOnBall.isFieldOfSize_affineRemainder (hX : ∀ x ∈ X, d1 x₀ x ≤ D) : IsFieldOfSize S 1 X j (2 ^ 22 * (r ^ 2 * h ^ (2 + β') * t)) (affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) X) := by
  have h0 := S.spacing_pos 0
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have r0 : 0 < r := one_pos.trans_le hn.one_le
  have P0 : 0 < h ^ (2 + β') := Real.rpow_pos_of_pos hn.h_pos _
  have t0 := hn.t_pos
  have hD2 : 2 * (D + 1) < S.size := by omega
  have hin : ∀ {ν x}, (ν, x) ∈ bondsIn X → affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) X ν x = affineDefect (S.spacing 0) x₀ (ownGauged S x₀ A) ν x := fun h ↦ ite_eq_left h
  refine isFieldOfSize_one_of_lattice (fun b hb ↦ ?_) fun κ ν x hx ↦ ?_
  · rw [hin hb]
    refine (norm_affineDefect_le h0 hD2 hD1 (gaugedAt_self b.1) (fun κ x hx hx' ↦ hA.norm_step_sub_le hn hD1 hD hDr κ b.1 hx hx') (hX _ (mem_bondsIn.1 hb).1)).trans ?_
    calc _ ≤ r * S.L ^ j * (2 ^ 22 * (r * h ^ (2 + β') * t) / ((S.L : ℝ) ^ j) ^ 2) := mul_le_mul_of_nonneg_right hDr (by positivity)
      _ = _ := by field_simp
  · obtain ⟨p1, p2, p3, p4⟩ := plaqCorners_subset_iff.1 hx
    rw [hin (mem_bondsIn.2 ⟨p2, p4⟩), hin (mem_bondsIn.2 ⟨p1, p3⟩), affineDefect_step h0 hD2 κ ν (hX _ p1) (hX _ p2)]
    refine (hA.norm_step_sub_le hn hD1 hD hDr κ ν (hX _ p1) (hX _ p2)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
    calc r * h ^ (2 + β') * t = 1 * (r * h ^ (2 + β') * t) := (one_mul _).symm
      _ ≤ r * (r * h ^ (2 + β') * t) := mul_le_mul_of_nonneg_right hn.one_le (by positivity)
      _ = _ := by ring

end Ball

/-! ### The second entry of a smooth pair -/

/-- The bounds of the forms of a smooth pair on a set `X` of the ball, in the linear gauge about `x₀` with the coefficients `C` (Core, the proof of `lem:cell-smooth`, "The linear gauge"). -/
theorem IsSmoothPairRep.isNearSize_gaugedPair [NeZero N] (hG : G.LieInput) {Q : Finset (Site S.size)} {q : PairOn N Q} {u : Site S.size → G.carrier} {F : SecondEntryForms N S.size} (H : IsSmoothPairRep j βd h t β' q u A F) (hn : AreSmoothNumbers r h t β') (hβ : β' ≤ βd) (hβd : βd ≤ 1)
    (hD : 4 * (D + 1) < S.size) (hDr : (D : ℝ) ≤ r * S.L ^ j) (hball : ∀ x μ ν, d1 x₀ x ≤ D → plaqCorners x μ ν ⊆ Q) (hXQ : X ⊆ Q) (hX : ∀ x ∈ X, d1 x₀ x ≤ D) {C : Fin 4 → Mat} (hC : ∀ ν, C ν ∈ G.lieC) (hC' : ∀ ν, S.spacing 0 * ‖C ν‖ ≤ 3 * (h * t) / S.L ^ j) :
    IsNearSize G S X j βd (2 ^ 16 * (r * h * t)) (gaugedPair (S.spacing 0) C x₀ A X ((q.gauge fun x ↦ u x).interiorPart.restrict hXQ).J) := by
  have h0 := S.spacing_pos 0
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hA := H.isSmoothOnBall hn.h_pos.le hn.t_pos.le hn.β_pos.le hn.β_le hn.one_le hDr hball
  have m0 : 0 < h * t := mul_pos hn.h_pos hn.t_pos
  have r1 := hn.small
  have r2 := hn.ht_le
  have r3 := hn.sq_le
  have e0 : 0 ≤ h ^ 2 * t := mul_nonneg (sq_nonneg h) hn.t_pos.le
  have ek : h ^ (2 + βd) * t ≤ h ^ 2 * t := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge hn.h_pos hn.h_le (by linarith only [hβ])).trans hn.rpow_le_sq) hn.t_pos.le
  have ep : h ^ 3 * t ≤ h ^ 2 * t := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hn.h_pos.le hn.h_le (by norm_num)) hn.t_pos.le
  have hT2 : ∀ x ∈ X, ∀ Z : Mat, ‖AdE (linExp (S.spacing 0) C (crdAt x₀) x) Z‖ ≤ 2 * ‖Z‖ := fun x hx Z ↦ norm_AdE_apply_le ((norm_linExp_crdAt_le h0 hs0 (by omega) hDr hC' (hX x hx)).trans (by linarith only [r1])) Z
  have hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ h ^ 2 * t := fun x μ ν hx ↦ (le_add_of_nonneg_right (by positivity)).trans (H.norm_K_add_norm_ψ_le x μ ν (hx.trans hXQ) x (hXQ (plaqCorners_subset_iff.1 hx).1))
  have hψ : ∀ x ∈ X, S.spacing j ^ 2 * ‖F.ψ x‖ ≤ h ^ 2 * t := fun x hx ↦ H.norm_ψ_le x (hXQ hx)
  have k1 : h * t * (h ^ 2 * t) ≤ h ^ 2 * t := (mul_le_mul_of_nonneg_right (by linarith only [r1, r2, m0]) e0).trans_eq (one_mul _)
  have k2 : 2 ^ 12 * (h * t) * (h * t) ≤ h * t := (mul_le_mul_of_nonneg_right (by linarith only [r1, r2]) m0.le).trans_eq (one_mul _)
  have k3 : r * (3 * (h * t)) * (3 * (h * t)) * 2 ^ 12 ≤ 9 * (h * t) := by
    calc _ = 9 * (2 ^ 12 * (r * h * t)) * (h * t) := by ring
      _ ≤ 9 * 1 * (h * t) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r1 (by norm_num)) m0.le
      _ = _ := by ring
  refine (_root_.CoreLean.WilsonLoop.isNearSize_gaugedPair hG (r := r) (m := 3 * (h * t)) (τ := 4 * (h * t)) (e := h ^ 2 * t) (k := h ^ 2 * t) (k₁ := 2 * h ^ (2 + βd) * t) (p := h ^ 3 * t) (γ := 2 ^ 8 * (h ^ 2 * t)) (cK := 0) (cψ := 0) hD hDr hX hC hA.mem (by positivity) hC' (fun ν x hx ↦ ?_) (fun κ ν x hx _ ↦ hA.grad κ ν x hx) (by linarith only [r1]) (by linarith only [r1, r2]) (by linarith only [r1, r2])
    ((H.isFormOf.congr_interior (PairOn.eqOnInterior_interiorPart _).2).restrict hXQ) (fun b ↦ H.interiorPart_J_mem hG _) (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) (fun _ _ ↦ by simp) (G.lieCSubmodule hG).zero_mem hβd e0 (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn.h_pos.le _)) hn.t_pos.le) hK hψ (fun x x' μ ν hx hx' ↦ ?_) (fun x hx x' hx' ↦ H.norm_ψ_sub_le x (hXQ hx) x' (hXQ hx'))
    (fun x μ ν hx ↦ ?_) (fun x hx ↦ ?_) (fun b hb ↦ H.norm_p_le b (innerBondsIn_mono hXQ hb)) (by linarith only [ek, k1, e0]) (by linarith only [ep, k1, e0]) (by linarith only [k3, r2, m0]) (by linarith only [k1, k2, r2, r3, m0]) (by linarith only [r2, r3, m0])).1
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h0.le).trans ?_
    rw [mul_add]
    exact (add_le_add (hA.sup ν x hx) (hC' ν)).trans_eq (by ring)
  · exact (le_add_of_nonneg_right (by positivity)).trans (H.norm_K_sub_add_norm_ψ_sub_le x x' μ ν (hx.trans hXQ) (hx'.trans hXQ))
  · rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact (mul_le_mul_of_nonneg_left (hT2 x (plaqCorners_subset_iff.1 hx).1 _) (sq_nonneg _)).trans (by linarith only [hK x μ ν hx, e0])
  · rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left (hT2 x hx _) (sq_nonneg _)).trans (by linarith only [hψ x hx, e0])

/-! ### The term -/

/-- The size of a field depends on its values on the bonds of the set. -/
theorem IsFieldOfSize.congr_form {ρ : ℝ} {B B' : Form1 N S.size} (hB : IsFieldOfSize S 1 X j ρ B) (h : ∀ b ∈ bondsIn X, B b.1 b.2 = B' b.1 b.2) : IsFieldOfSize S 1 X j ρ B' := by
  refine ⟨fun b hb ↦ h b hb ▸ hB.A_le b hb, fun x κ ν hx ↦ ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := plaqCorners_subset_iff.1 hx
  have e1 := h (ν, x) (mem_bondsIn.2 ⟨p1, p3⟩)
  have e2 := h (ν, x + unit S.size κ) (mem_bondsIn.2 ⟨p2, p4⟩)
  dsimp only at e1 e2
  have := hB.grad_le x κ ν hx
  unfold Dfw at this ⊢
  rwa [e1, e2] at this

/-- **A regular term at a smooth pair** (Core, the proof of `lem:cell-smooth`, "The quadratic part"): the value less that at the trivial pair is half the second derivative at the affine field of the curvature `F̂`, up to an error of a higher order. The curvature depends on the pair and on `x₀` only. -/
theorem RegularFamily.IsRegular.norm_term_sub_affine_le [NeZero N] [CompactSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) {π c : CubeGrid S.size} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ ρ₀ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) {X : Finset π.Idx} (hXd : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hρ₀ : 0 < ρ₀)
    (hmem : ∀ {P : Form1 N S.size × Form1 N S.size}, IsNearSize G S (π.unionSites X) j βd ρ₀ P → nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2 ∈ 𝔘 X)
    {Q : Finset (Site S.size)} {q : PairOn N Q} {u : Site S.size → G.carrier} {F : SecondEntryForms N S.size} (H : IsSmoothPairRep j βd h t β' q u A F) (hn : AreSmoothNumbers r h t β') (hβ : β' ≤ βd) (hβd : βd ≤ 1) (hD1 : 1 ≤ D) (hD : 4 * (D + 1) < S.size) (hDr : (D : ℝ) ≤ r * S.L ^ j)
    (hball : ∀ x μ ν, d1 x₀ x ≤ D → plaqCorners x μ ν ⊆ Q) (hXQ : π.unionSites X ⊆ Q) (hX : ∀ x ∈ π.unionSites X, d1 x₀ x ≤ D) (hsmall : 2 ^ 16 * (r * h * t) ≤ ρ₀) (hq : (q.gauge fun x ↦ u x).interiorPart.restrict hXQ ∈ 𝔘 X) :
    ‖E X ((q.gauge fun x ↦ u x).interiorPart.restrict hXQ) z - E X .trivial z - 2⁻¹ * fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG (constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A), 0)) (toNearForms hG (constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A), 0))‖ ≤
      E₀ * Real.exp (-κ * π.linSize X) * (2 * (2 ^ 15 * (r * (h ^ 2 * t)) / ρ₀) ^ 3 + 16 * (2 ^ 15 * (r * (h ^ 2 * t)) * (2 ^ 22 * (r ^ 2 * h ^ (2 + β') * t)) / ρ₀ ^ 2) + 4 * (2 ^ 22 * (r ^ 2 * h ^ (2 + β') * t) / ρ₀) ^ 2) := by
  have h0 := S.spacing_pos 0
  have hs : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := one_pos.trans_le hs
  have hD2 : 2 * (D + 1) < S.size := by omega
  have hx0 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have hA := H.isSmoothOnBall hn.h_pos.le hn.t_pos.le hn.β_pos.le hn.β_le hn.one_le hDr hball
  have r0 : 0 < r := one_pos.trans_le hn.one_le
  have t0 := hn.t_pos
  have h0' := hn.h_pos
  have P0 : 0 < h ^ (2 + β') := Real.rpow_pos_of_pos hn.h_pos _
  have r1 := hn.small
  have r2 := hn.ht_le
  have r3 := hn.sq_le
  have m0 : 0 < h * t := mul_pos hn.h_pos hn.t_pos
  have r4 : r * (h ^ 2 * t) ≤ r * h * t := (mul_le_mul_of_nonneg_left hn.sq_le r0.le).trans_eq (by ring)
  have e0 : 0 < h ^ 2 * t := by positivity
  have hgr : h ^ 2 * t ≤ r * (h ^ 2 * t) := le_mul_of_one_le_left e0.le hn.one_le
  obtain ⟨p, hp⟩ : ∃ p, p = (q.gauge fun x ↦ u x).interiorPart.restrict hXQ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Fin 4 → Mat, C = fun ν ↦ A ν x₀ := ⟨_, rfl⟩
  have hCm : ∀ ν, C ν ∈ G.lieC := fun ν ↦ by rw [hC]; exact hA.mem ν x₀ hx0
  have hCs : ∀ ν, S.spacing 0 * ‖C ν‖ ≤ h * t / S.L ^ j := fun ν ↦ by rw [hC]; exact hA.sup ν x₀ hx0
  have hpU : ∀ b, p.U b = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1.1 b.1.2) := fun b ↦ by rw [hp]; exact H.U_eq ⟨b, bondsIn_mono hXQ b.2⟩
  have hpJ : ∀ b, p.J b ∈ G.lieC := fun b ↦ by rw [hp]; exact H.interiorPart_J_mem hG _
  have hpC : p.MemComplexified G := fun b ↦ ⟨by
    rw [hpU, mul_smul]
    exact expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ (hA.mem _ _ (hX _ (mem_bondsIn.1 b.2).1))), hpJ b⟩
  have hFp : F.IsFormOf G (S.spacing 0 : ℂ) 1 (π.unionSites X) p.J := by rw [hp]; exact (H.isFormOf.congr_interior (PairOn.eqOnInterior_interiorPart _).2).restrict hXQ
  -- the transform with any coefficients which are not too large
  have hgauge : ∀ {C' : Fin 4 → Mat}, (∀ ν, C' ν ∈ G.lieC) → (∀ ν, S.spacing 0 * ‖C' ν‖ ≤ 3 * (h * t) / S.L ^ j) →
      nearPair (S.spacing 0 : ℂ) (π.unionSites X) (gaugedPair (S.spacing 0) C' x₀ A (π.unionSites X) p.J).1 (gaugedPair (S.spacing 0) C' x₀ A (π.unionSites X) p.J).2 = p.gauge fun x ↦ expU (Complex.I • linExp (S.spacing 0) C' (crdAt x₀) x) := fun {C'} hC1 hC2 ↦ by
    have hC3 : ∀ ν, S.spacing 0 * ‖C' ν‖ ≤ 3 * (h * t) := fun ν ↦ (hC2 ν).trans (div_le_self (by positivity) hs)
    refine nearPair_gaugedPair h0 hD2 hX hpU (fun x hx ↦ (norm_linExp_crdAt_le h0 hs0 hD2 hDr hC2 (hX x hx)).trans (by linarith only [r1])) (fun ν ↦ (hC3 ν).trans (by linarith only [r1, r2])) fun ν x hx ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (norm_sub_le (A ν x) (C' ν)) h0.le
    have h2 : S.spacing 0 * ‖A ν x‖ ≤ h * t := (hA.sup ν x (hX x hx)).trans (div_le_self m0.le hs)
    rw [mul_add] at h1
    linarith only [h1, h2, hC3 ν, r1, r2]
  have h13 : h * t / (S.L : ℝ) ^ j ≤ 3 * (h * t) / S.L ^ j := div_le_div_of_nonneg_right (by linarith only [m0]) hs0.le
  -- the value at the transform
  have hval : E X (nearPair (S.spacing 0 : ℂ) (π.unionSites X) (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).1 (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).2) z = E X p z := by
    rw [hgauge hCm fun ν ↦ (hCs ν).trans h13]
    have hlin : ∀ (w : ℂ) x, linExp (S.spacing 0) (fun ν ↦ (ℜ (C ν) : Mat) + w • (ℑ (C ν) : Mat)) (crdAt x₀) x = linExp (S.spacing 0) (fun ν ↦ (ℜ (C ν) : Mat)) (crdAt x₀) x + w • linExp (S.spacing 0) (fun ν ↦ (ℑ (C ν) : Mat)) (crdAt x₀) x := fun w x ↦ by
      unfold linExp
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [smul_add, smul_comm w]
    have hreal : ∀ {T : Fin 4 → Mat}, (∀ ν, T ν ∈ G.lie) → ∀ x, linExp (S.spacing 0) T (crdAt x₀) x ∈ G.lie := fun hT x ↦ (G.lieSubmodule hG).sum_mem fun ν _ ↦ G.smul_mem_lie (hT ν) _
    have h1 := hE.term_gauge_complex_eq hG hXd hz (q := p) (hp ▸ hq) hpC (hreal fun ν ↦ (mem_lieC_iff.1 (hCm ν)).1) (hreal fun ν ↦ (mem_lieC_iff.1 (hCm ν)).2) fun w hw ↦ ?_
    · rw [← h1]
      congr 2
      funext x
      rw [← hlin]
      congr 3
      funext ν
      exact (realPart_add_I_smul_imaginaryPart (C ν)).symm
    · simp only [← hlin]
      have hwC : ∀ ν, (ℜ (C ν) : Mat) + w • (ℑ (C ν) : Mat) ∈ G.lieC := fun ν ↦ (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (mem_lieC_iff.1 (hCm ν)).1) ((G.lieCSubmodule hG).smul_mem w (G.lie_subset_lieC (mem_lieC_iff.1 (hCm ν)).2))
      have hwn : ∀ ν, S.spacing 0 * ‖(ℜ (C ν) : Mat) + w • (ℑ (C ν) : Mat)‖ ≤ 3 * (h * t) / S.L ^ j := fun ν ↦ by
        have k1 : ‖(ℜ (C ν) : Mat)‖ ≤ ‖C ν‖ := realPart.norm_le (C ν)
        have k2 : ‖(ℑ (C ν) : Mat)‖ ≤ ‖C ν‖ := imaginaryPart.norm_le (C ν)
        have k3 : ‖(ℜ (C ν) : Mat) + w • (ℑ (C ν) : Mat)‖ ≤ 3 * ‖C ν‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul]
          linarith only [k1, mul_le_mul hw.le k2 (norm_nonneg _) zero_le_two]
        calc _ ≤ S.spacing 0 * (3 * ‖C ν‖) := mul_le_mul_of_nonneg_left k3 h0.le
          _ = 3 * (S.spacing 0 * ‖C ν‖) := by ring
          _ ≤ 3 * (h * t / S.L ^ j) := mul_le_mul_of_nonneg_left (hCs ν) (by norm_num)
          _ = _ := by ring
      rw [← hgauge hwC hwn]
      refine hmem (IsNearSize.mono ?_ hsmall)
      rw [hp]
      exact H.isNearSize_gaugedPair hG hn hβ hβd hD hDr hball hXQ hX hwC hwn
  -- the sizes at the values of the field at `x₀`
  have hK0 : ∀ μ ν, plaqCorners x₀ μ ν ⊆ Q := fun μ ν ↦ hball x₀ μ ν hx0
  have hx0Q : x₀ ∈ Q := (plaqCorners_subset_iff.1 (hK0 0 0)).1
  have ek : h ^ (2 + βd) ≤ h ^ (2 + β') := Real.rpow_le_rpow_of_exponent_ge hn.h_pos hn.h_le (by linarith only [hβ])
  have ek0 : 0 < h ^ (2 + βd) := Real.rpow_pos_of_pos hn.h_pos _
  have hrP : h ^ (2 + β') * t ≤ r * h ^ (2 + β') * t := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hn.one_le
  have k0 : h * t * (h ^ 2 * t) ≤ h ^ (2 + β') * t := by
    calc _ = h ^ 3 * t * t := by ring
      _ ≤ h ^ 3 * t * 1 := mul_le_mul_of_nonneg_left hn.t_le (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hn.cube_le t0.le
  have k0' : r * (h * t) * (h ^ 2 * t) ≤ r * h ^ (2 + β') * t := by
    calc _ = r * (h * t * (h ^ 2 * t)) := by ring
      _ ≤ r * (h ^ (2 + β') * t) := mul_le_mul_of_nonneg_left k0 r0.le
      _ = _ := by ring
  have hdr : ∀ x ∈ π.unionSites X, ((d1 x₀ x : ℝ) / S.L ^ j) ^ βd ≤ r := fun x hx ↦ by
    calc _ ≤ r ^ βd := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hs0).2 ((Nat.cast_le.2 (hX x hx)).trans hDr)) (hn.β_pos.le.trans hβ)
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn.one_le hβd
      _ = r := Real.rpow_one r
  have hconst : ∀ {f : Site S.size → Mat} {x : Site S.size}, x ∈ π.unionSites X → S.spacing j ^ 2 * ‖f x₀‖ ≤ h ^ 2 * t → S.spacing j ^ 2 * ‖f x - f x₀‖ ≤ 2 * h ^ (2 + βd) * t * ((d1 x₀ x : ℝ) / S.L ^ j) ^ βd → S.spacing j ^ 2 * ‖AdE (linExp (S.spacing 0) C (crdAt x₀) x) (f x) - f x₀‖ ≤ 2 ^ 6 * (r * h ^ (2 + β') * t) := fun {f x} hx hf hf' ↦ by
    have y1 := norm_linExp_crdAt_le h0 hs0 hD2 hDr hCs (hX x hx)
    have e : AdE (linExp (S.spacing 0) C (crdAt x₀) x) (f x) - f x₀ = AdE (linExp (S.spacing 0) C (crdAt x₀) x) (f x - f x₀) + (AdE (linExp (S.spacing 0) C (crdAt x₀) x) - AdE (0 : Mat)) (f x₀) := by
      rw [map_sub, _root_.sub_apply, AdE_zero]
      abel
    have z1 : ‖AdE (linExp (S.spacing 0) C (crdAt x₀) x) (f x - f x₀)‖ ≤ 2 * ‖f x - f x₀‖ := norm_AdE_apply_le (y1.trans (by linarith only [r1])) _
    have z2 : ‖(AdE (linExp (S.spacing 0) C (crdAt x₀) x) - AdE (0 : Mat)) (f x₀)‖ ≤ 8 * (r * (h * t)) * ‖f x₀‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((norm_AdE_sub_le (by rw [norm_zero]; norm_num) (y1.trans (by linarith only [r1]))).trans (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left y1 (by norm_num))) (norm_nonneg _))
    have z3 : 2 * h ^ (2 + βd) * t * ((d1 x₀ x : ℝ) / S.L ^ j) ^ βd ≤ 2 * (r * h ^ (2 + β') * t) := by
      calc _ ≤ 2 * h ^ (2 + β') * t * r := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ek (by norm_num)) t0.le) (hdr x hx) (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = _ := by ring
    rw [e]
    calc _ ≤ S.spacing j ^ 2 * (2 * ‖f x - f x₀‖ + 8 * (r * (h * t)) * ‖f x₀‖) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add z1 z2)) (sq_nonneg _)
      _ = 2 * (S.spacing j ^ 2 * ‖f x - f x₀‖) + 8 * (r * (h * t)) * (S.spacing j ^ 2 * ‖f x₀‖) := by ring
      _ ≤ 2 * (2 * (r * h ^ (2 + β') * t)) + 8 * (r * (h * t)) * (h ^ 2 * t) := add_le_add (mul_le_mul_of_nonneg_left (hf'.trans z3) (by norm_num)) (mul_le_mul_of_nonneg_left hf (by positivity))
      _ ≤ _ := by linarith only [k0', mul_pos (mul_pos r0 P0) t0]
  have hrP2 : r * h ^ (2 + β') * t ≤ r * (h ^ 2 * t) := by
    calc _ = r * (h ^ (2 + β') * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn.rpow_le_sq t0.le) r0.le
  obtain ⟨hB, hJ⟩ := _root_.CoreLean.WilsonLoop.isNearSize_gaugedPair hG (X := π.unionSites X) (r := r) (m := h * t) (τ := r * (h ^ 2 * t)) (e := h ^ 2 * t) (k := h ^ 2 * t) (k₁ := 2 * h ^ (2 + βd) * t) (p := h ^ 3 * t) (γ := 2 ^ 6 * (r * h ^ (2 + β') * t)) (ρ := 2 ^ 15 * (r * (h ^ 2 * t))) (cK := fun μ ν ↦ F.K μ ν x₀) (cψ := F.ψ x₀) hD hDr hX hCm hA.mem m0.le hCs
    (fun ν x hx ↦ by rw [hC]; exact hA.shift ν x hx) (fun κ ν x hx _ ↦ hA.grad κ ν x hx) (by linarith only [r1]) (by linarith only [r1, r2]) (by linarith only [r1, r4]) hFp hpJ (fun μ ν ↦ H.isFormOf.K_mem x₀ μ ν (hK0 μ ν)) (fun μ ν ↦ H.isFormOf.K_antisymm x₀ μ ν (hK0 μ ν)) (H.isFormOf.ψ_mem x₀ hx0Q) hβd e0.le (by positivity)
    (fun x μ ν hx ↦ (le_add_of_nonneg_right (by positivity)).trans (H.norm_K_add_norm_ψ_le x μ ν (hx.trans hXQ) x (hXQ (plaqCorners_subset_iff.1 hx).1))) (fun x hx ↦ H.norm_ψ_le x (hXQ hx)) (fun x x' μ ν hx hx' ↦ (le_add_of_nonneg_right (by positivity)).trans (H.norm_K_sub_add_norm_ψ_sub_le x x' μ ν (hx.trans hXQ) (hx'.trans hXQ))) (fun x hx x' hx' ↦ H.norm_ψ_sub_le x (hXQ hx) x' (hXQ hx'))
    (fun x μ ν hx ↦ hconst (f := F.K μ ν) (plaqCorners_subset_iff.1 hx).1 ((le_add_of_nonneg_right (by positivity)).trans (H.norm_K_add_norm_ψ_le x₀ μ ν (hK0 μ ν) x₀ hx0Q)) ((le_add_of_nonneg_right (by positivity)).trans (H.norm_K_sub_add_norm_ψ_sub_le x₀ x μ ν (hK0 μ ν) (hx.trans hXQ)))) (fun x hx ↦ hconst (f := F.ψ) hx (H.norm_ψ_le x₀ hx0Q) (H.norm_ψ_sub_le x₀ hx0Q x (hXQ hx)))
    (fun b hb ↦ H.norm_p_le b (innerBondsIn_mono hXQ hb)) (by linarith only [k0, hrP, mul_le_mul_of_nonneg_right ek t0.le, mul_pos P0 t0]) (by linarith only [k0, hrP, mul_le_mul_of_nonneg_right hn.cube_le t0.le, mul_pos P0 t0])
    (by
      have : r * (h * t) * (h * t) ≤ r * (h ^ 2 * t) := by
        calc _ = r * (h ^ 2 * t) * t := by ring
          _ ≤ r * (h ^ 2 * t) * 1 := mul_le_mul_of_nonneg_left hn.t_le (by positivity)
          _ = _ := mul_one _
      linarith only [this, e0, hgr]) (hn.step_le.trans (mul_le_mul_of_nonneg_left hgr (by norm_num))) (by linarith only [hrP2, e0, hgr])
  -- the decomposition of the field
  have hdec : ∀ b ∈ bondsIn (π.unionSites X), (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).1 b.1 b.2 = (flatGradient (S.spacing 0 : ℂ) (quadraticForm (S.spacing 0) x₀ (symmetricSlope (S.spacing 0) x₀ (ownGauged S x₀ A))) + constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) + affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) (π.unionSites X)) b.1 b.2 := fun b hb ↦ by
    unfold smoothCurvature
    rw [sum_affine_eq h0 hD2 hX hb]
    refine (ite_eq_left (show (b.1, b.2) ∈ bondsIn (π.unionSites X) from hb)).trans ?_
    rw [hC]
  have hlC : ∀ x, quadraticForm (S.spacing 0) x₀ (symmetricSlope (S.spacing 0) x₀ (ownGauged S x₀ A)) x ∈ G.lieC := quadraticForm_mem hG fun κ ν ↦ (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem (hA.slopeAt_mem hn hD1 hD hDr hG κ ν) (hA.slopeAt_mem hn hD1 hD hDr hG ν κ))
  have hL := hA.isNearSize_constCurvatureForm hn hD1 hD hDr hG hX βd
  have hRm : ∀ ν x, affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) (π.unionSites X) ν x ∈ G.lieC := fun ν x ↦ by
    unfold affineRemainder
    split_ifs with hb
    · exact (G.lieCSubmodule hG).sub_mem (hA.ownGauged_mem hn hD1 hD hDr hG ν (hX _ (mem_bondsIn.1 hb).1)) ((G.lieCSubmodule hG).sum_mem fun κ _ ↦ (G.lieCSubmodule hG).smul_mem _ (hA.slopeAt_mem hn hD1 hD hDr hG κ ν))
    · exact (G.lieCSubmodule hG).zero_mem
  have hR : IsNearSize G S (π.unionSites X) j βd (2 ^ 22 * (r ^ 2 * h ^ (2 + β') * t)) (affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) (π.unionSites X), (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).2) := by
    refine ⟨hRm, hB.snd_mem, hA.isFieldOfSize_affineRemainder hn hD1 hD hDr hX, hJ.mono_const ?_⟩
    have : r * h ^ (2 + β') * t ≤ r ^ 2 * h ^ (2 + β') * t := by
      calc _ = 1 * (r * h ^ (2 + β') * t) := (one_mul _).symm
        _ ≤ r * (r * h ^ (2 + β') * t) := mul_le_mul_of_nonneg_right hn.one_le (by positivity)
        _ = _ := by ring
    linarith only [this, mul_pos (mul_pos r0 P0) t0]
  have hB' : IsNearSize G S (π.unionSites X) j βd (2 ^ 15 * (r * (h ^ 2 * t))) (flatGradient (S.spacing 0 : ℂ) (quadraticForm (S.spacing 0) x₀ (symmetricSlope (S.spacing 0) x₀ (ownGauged S x₀ A))) + constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) + affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) (π.unionSites X), (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).2) :=
    ⟨fun ν x ↦ (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hlC _) (hlC _))) (hL.fst_mem ν x)) (hRm ν x), hB.snd_mem, hB.field.congr_form hdec, hB.entry⟩
  have hpair : nearPair (S.spacing 0 : ℂ) (π.unionSites X) (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).1 (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).2 = nearPair (S.spacing 0 : ℂ) (π.unionSites X) (flatGradient (S.spacing 0 : ℂ) (quadraticForm (S.spacing 0) x₀ (symmetricSlope (S.spacing 0) x₀ (ownGauged S x₀ A))) + constCurvatureForm (S.spacing 0) x₀ (smoothCurvature S x₀ A) + affineRemainder (S.spacing 0) x₀ (ownGauged S x₀ A) (π.unionSites X)) (gaugedPair (S.spacing 0) C x₀ A (π.unionSites X) p.J).2 := by
    unfold nearPair
    congr 1
    funext b
    rw [hdec b.1 b.2]
  rw [← hp, ← hval, hpair]
  exact hE.norm_term_sub_secondForm_le hXd hz hρ₀ hmem hsimple (by positivity) (by positivity) (by positivity) (by linarith only [hsmall, r4]) hlC hB' hL hR

end CoreLean.WilsonLoop

end
