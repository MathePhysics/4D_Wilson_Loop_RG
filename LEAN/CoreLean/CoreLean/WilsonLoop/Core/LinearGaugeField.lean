module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.LinearGaugeHolder

/-!
# A field in the linear gauge about a site

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The linear gauge": the transform of a field `A` on a ball about `x₀` by `g = e^{iμ}`, `μ(x) = Σ_ν C_ν(x - x₀)_ν`, with its bounds. For the values `C_ν = A_ν(x₀)` the transform vanishes at `x₀`, and its first differences at a site and at `x₀` are close.

The bounds are those of the products of the fields with the spacing `a`; the number `s` is the scale in units of `a`, and `r` is the radius of the ball in units of `s`.

* `norm_sub_le_of_ball`: the increments of a function on a ball.
* `gaugedAt`, `expU_gaugedAt`, `gaugedAt_mem_lieC`, `gaugedAt_self`: the transform.
* `norm_gaugedAt_le`, `norm_gaugedAt_step_le`: its bounds for any `C`.
* `norm_gaugedAt_step_sub_le`: the first differences at a site and at `x₀`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports SequenceOperators _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Increments on a ball -/

private theorem norm_sub_le_of_isPath_in {E : Type*} [SeminormedAddCommGroup E] {f : Site n → E} {P : Site n → Prop} {K : ℝ} (hf : ∀ x κ, P x → P (x + unit n κ) → ‖f (x + unit n κ) - f x‖ ≤ K) :
    ∀ (γ : List (Bond n)) (x : Site n), IsPath x γ → (∀ b ∈ γ, P b.site ∧ P b.plus) → ‖f (pend x γ) - f x‖ ≤ γ.length * K
  | [], x, _, _ => by simp [pend]
  | b :: γ, x, h, hP => by
    obtain ⟨rfl, h2⟩ := h
    have h3 := norm_sub_le_of_isPath_in hf γ b.plus h2 fun c hc ↦ hP c (List.mem_cons_of_mem _ hc)
    obtain ⟨p1, p2⟩ := hP b List.mem_cons_self
    have h4 : ‖f b.plus - f b.site‖ ≤ K := by
      rw [Bond.plus] at p2 ⊢
      split_ifs at p2 ⊢ with hb
      · exact hf _ _ p1 p2
      · have h5 := hf (b.site - unit n b.dir) b.dir p2 (by rwa [sub_add_cancel])
        rwa [sub_add_cancel, norm_sub_rev] at h5
    calc ‖f (pend b.plus γ) - f b.site‖ ≤ ‖f (pend b.plus γ) - f b.plus‖ + ‖f b.plus - f b.site‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ γ.length * K + K := add_le_add h3 h4
      _ = ((b :: γ).length : ℝ) * K := by rw [List.length_cons]; push_cast; ring

/-- A function whose differences are at most `K` on a ball about `x₀` changes by at most `K|x - x₀|₁` there. -/
theorem norm_sub_le_of_ball {E : Type*} [SeminormedAddCommGroup E] {f : Site n → E} {x₀ : Site n} {D : ℕ} {K : ℝ} (hf : ∀ x κ, d1 x₀ x ≤ D → d1 x₀ (x + unit n κ) ≤ D → ‖f (x + unit n κ) - f x‖ ≤ K) {x : Site n} (hx : d1 x₀ x ≤ D) : ‖f x - f x₀‖ ≤ d1 x₀ x * K := by
  obtain ⟨γ, hγ⟩ := exists_shortest x₀ x
  have hb := between_of_shortest hγ
  have h := norm_sub_le_of_isPath_in (P := fun y ↦ d1 x₀ y ≤ D) hf γ x₀ hγ.1 fun b h ↦ by
    obtain ⟨h1, h2⟩ := hb b h
    exact ⟨by omega, by omega⟩
  rwa [hγ.2.1, hγ.2.2] at h

/-! ### The transform -/

/-- **The field `A` in the linear gauge** about `x₀` with the coefficients `C`. -/
def gaugedAt (a : ℝ) (C : Fin 4 → Mat) (x₀ : Site n) (A : Form1 N n) : Form1 N n := gaugedForm a C (crdAt x₀) fun ν x ↦ A ν x - C ν

variable {a m r s τ e e' : ℝ} {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {x₀ x : Site n} {D : ℕ} {A : Form1 N n}

theorem norm_ofReal_smul_mat (ha : 0 ≤ a) (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]

/-- The exponent of the transformation is at most `rm` on the ball. -/
theorem norm_linExp_crdAt_le (ha : 0 < a) (hs : 0 < s) (hD : 2 * (D + 1) < n) (hDr : (D : ℝ) ≤ r * s) (hC : ∀ ν, a * ‖C ν‖ ≤ m / s) (hx : d1 x₀ x ≤ D) : ‖linExp a C (crdAt x₀) x‖ ≤ r * m := by
  have hm : 0 ≤ m / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hC 0)
  have h := norm_linExp_le ha.le (linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h) (C := C) (M := m / s / a) (fun ν ↦ (le_div_iff₀' ha).2 (hC ν)) (x := x) hx
  calc _ ≤ a * (m / s / a) * D := h
    _ = m / s * D := by field_simp
    _ ≤ m / s * (r * s) := mul_le_mul_of_nonneg_left hDr hm
    _ = r * m := by field_simp

theorem linExp_crdAt_mem (hG : G.LieInput) (hC : ∀ ν, C ν ∈ G.lieC) (x : Site n) : linExp a C (crdAt x₀) x ∈ G.lieC :=
  (G.lieCSubmodule hG).sum_mem fun ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (hC ν)

theorem gaugedAt_mem_lieC (ha : 0 < a) (hG : G.LieInput) (hC : ∀ ν, C ν ∈ G.lieC) {ν : Fin 4} (hA : A ν x ∈ G.lieC) (h1 : ‖linExp a C (crdAt x₀) x‖ ≤ 1 / 128) (h2 : a * ‖C ν‖ ≤ 1 / 128) (h3 : a * ‖(A ν x - C ν : Mat)‖ ≤ 1 / 128) : gaugedAt a C x₀ A ν x ∈ G.lieC := by
  have hS : ∀ (c : ℂ) {Z : Mat}, Z ∈ G.lieC → c • Z ∈ G.lieC := fun c _ hZ ↦ (G.lieCSubmodule hG).smul_mem c hZ
  unfold gaugedAt gaugedForm
  refine hS _ (upsilon_mem hG (linExp_crdAt_mem hG hC x) (hS _ (hC ν)) (hS _ ((G.lieCSubmodule hG).sub_mem hA (hC ν))) h1 ?_ ?_)
  · rwa [norm_ofReal_smul_mat ha.le]
  · rwa [norm_ofReal_smul_mat ha.le]

variable [NeZero N]

/-- **`e^{ia𝐁(b)} = g(b₋)e^{iaA(b)}g(b₊)⁻¹`** on the bonds of the ball. -/
theorem expU_gaugedAt (ha : 0 < a) (hD : 2 * (D + 1) < n) {ν : Fin 4} (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit n ν) ≤ D) (h1 : ‖linExp a C (crdAt x₀) x‖ ≤ 1 / 64) (h2 : a * ‖C ν‖ ≤ 1 / 64) (h3 : a * ‖(A ν x - C ν : Mat)‖ ≤ 1 / 64) :
    expU ((Complex.I * (a : ℂ)) • gaugedAt a C x₀ A ν x) = expU (Complex.I • linExp a C (crdAt x₀) x) * expU ((Complex.I * (a : ℂ)) • A ν x) * (expU (Complex.I • linExp a C (crdAt x₀) (x + unit n ν)))⁻¹ := by
  have h := expU_gaugedForm (N := N) ha (linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h) (C := C) (b' := fun ν x ↦ A ν x - C ν) (ρ := ν) (x := x) ⟨hx, hx'⟩ h1 h2 h3
  rw [add_sub_cancel] at h
  exact h

/-- For the values at `x₀` the transform vanishes at `x₀`. -/
theorem gaugedAt_self (ν : Fin 4) : gaugedAt a (fun ν ↦ A ν x₀) x₀ A ν x₀ = 0 := by
  have h : linExp a (fun ν ↦ A ν x₀) (crdAt x₀) x₀ = 0 := sum_eq_zero fun ν _ ↦ by simp [crdAt]
  unfold gaugedAt gaugedForm
  simp only [h, sub_self, smul_zero, upsilon_zero_left]

theorem ofReal_mul_norm_gaugedAt (ha : 0 < a) (C : Fin 4 → Mat) (x₀ : Site n) (A : Form1 N n) (ν : Fin 4) (x : Site n) : (a : ℂ) • gaugedAt a C x₀ A ν x = upsilon (linExp a C (crdAt x₀) x) ((a : ℂ) • C ν) ((a : ℂ) • (A ν x - C ν)) := by
  unfold gaugedAt gaugedForm
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast ha.ne'), one_smul]

section Bounds

variable (ha : 0 < a) (hs : 1 ≤ s) (hD : 2 * (D + 1) < n) (hDr : (D : ℝ) ≤ r * s) (hC : ∀ ν, a * ‖C ν‖ ≤ m / s) (hA : ∀ ν x, d1 x₀ x ≤ D → a * ‖(A ν x - C ν : Matrix (Fin N) (Fin N) ℂ)‖ ≤ τ / s) (hrm : r * m ≤ 1 / 512) (hm : m ≤ 1 / 512) (hτ : τ ≤ 1 / 512)

include ha hs hD hDr hC hA hrm hm hτ

/-- **The bound of the transform.** -/
theorem norm_gaugedAt_le (ν : Fin 4) (hx : d1 x₀ x ≤ D) : a * ‖gaugedAt a C x₀ A ν x‖ ≤ (2 ^ 12 * (r * m) * m + 2 ^ 5 * τ) / s := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hm0 : 0 ≤ m / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hC 0)
  have hm0' : 0 ≤ m := by simpa using (le_div_iff₀ hs0).1 hm0
  have hτ0 : 0 ≤ τ := by simpa using (le_div_iff₀ hs0).1 ((mul_nonneg ha.le (norm_nonneg _)).trans (hA ν x hx))
  have h1 := norm_linExp_crdAt_le ha hs0 hD hDr hC hx
  have h2 : ‖(a : ℂ) • C ν‖ ≤ m / s := by rw [norm_ofReal_smul_mat ha.le]; exact hC ν
  have h3 : ‖(a : ℂ) • (A ν x - C ν)‖ ≤ τ / s := by rw [norm_ofReal_smul_mat ha.le]; exact hA ν x hx
  have h2' : m / s ≤ 1 / 512 := (div_le_self hm0' hs).trans hm
  have h3' : τ / s ≤ 1 / 512 := (div_le_self hτ0 hs).trans hτ
  have k1 := norm_upsilon_zero_le (h1.trans_lt (by linarith only [hrm])) (h2.trans_lt (by linarith only [h2']))
  have k2 := norm_upsilon_sub_le (β' := 0) (h1.trans_lt (by linarith only [hrm])) (h2.trans_lt (by linarith only [h2'])) (h3.trans (by linarith only [h3'])) (by rw [norm_zero]; norm_num)
  rw [sub_zero] at k2
  have k3 := norm_le_norm_sub_add (upsilon (linExp a C (crdAt x₀) x) ((a : ℂ) • C ν) ((a : ℂ) • (A ν x - C ν))) (upsilon (linExp a C (crdAt x₀) x) ((a : ℂ) • C ν) 0)
  have k4 : 2 ^ 12 * ‖linExp a C (crdAt x₀) x‖ * ‖(a : ℂ) • C ν‖ ≤ 2 ^ 12 * (r * m) * (m / s) := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans h1))
  rw [← norm_ofReal_smul_mat ha.le, ofReal_mul_norm_gaugedAt ha]
  calc _ ≤ 2 ^ 5 * (τ / s) + 2 ^ 12 * (r * m) * (m / s) := by linarith only [k1, k2, k3, k4, h3]
    _ = _ := by ring

variable (he : ∀ κ ν x, d1 x₀ x ≤ D → d1 x₀ (x + unit n κ) ≤ D → a * ‖(A ν (x + unit n κ) - A ν x : Matrix (Fin N) (Fin N) ℂ)‖ ≤ e / s ^ 2)

include he

/-- **The bound of the first differences.** -/
theorem norm_gaugedAt_step_le (κ ν : Fin 4) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit n κ) ≤ D) : a * ‖gaugedAt a C x₀ A ν (x + unit n κ) - gaugedAt a C x₀ A ν x‖ ≤ (2 ^ 13 * m * (m + τ) + 2 ^ 5 * e) / s ^ 2 := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hm0 : 0 ≤ m / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hC 0)
  have hm0' : 0 ≤ m := by simpa using (le_div_iff₀ hs0).1 hm0
  have hτ1 : 0 ≤ τ / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hA ν x hx)
  have hτ0 : 0 ≤ τ := by simpa using (le_div_iff₀ hs0).1 hτ1
  have h1 := norm_linExp_crdAt_le ha hs0 hD hDr hC hx
  have h2 : ∀ ν, ‖(a : ℂ) • C ν‖ ≤ m / s := fun ν ↦ by rw [norm_ofReal_smul_mat ha.le]; exact hC ν
  have h3 : ∀ y, d1 x₀ y ≤ D → ‖(a : ℂ) • (A ν y - C ν)‖ ≤ τ / s := fun y hy ↦ by rw [norm_ofReal_smul_mat ha.le]; exact hA ν y hy
  have h2' : m / s ≤ 1 / 512 := (div_le_self hm0' hs).trans hm
  have h3' : τ / s ≤ 1 / 512 := (div_le_self hτ0 hs).trans hτ
  have k1 := norm_upsilon_add_sub_le (h1.trans (by linarith only [hrm])) ((h2 κ).trans_lt (by linarith only [h2'])) ((h2 ν).trans_lt (by linarith only [h2'])) ((h3 _ hx').trans_lt (by linarith only [h3']))
  have k2 := norm_upsilon_sub_le (h1.trans_lt (by linarith only [hrm])) ((h2 ν).trans_lt (by linarith only [h2'])) ((h3 _ hx').trans (by linarith only [h3'])) ((h3 _ hx).trans (by linarith only [h3']))
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_ofReal_smul_mat ha.le] at k2
  have k3 : max ‖(a : ℂ) • C ν‖ ‖(a : ℂ) • (A ν (x + unit n κ) - C ν)‖ ≤ (m + τ) / s := by
    rw [add_div]
    exact max_le ((h2 ν).trans (le_add_of_nonneg_right hτ1)) ((h3 _ hx').trans (le_add_of_nonneg_left hm0))
  have k4 : 2 ^ 13 * ‖(a : ℂ) • C κ‖ * max ‖(a : ℂ) • C ν‖ ‖(a : ℂ) • (A ν (x + unit n κ) - C ν)‖ ≤ 2 ^ 13 * (m / s) * ((m + τ) / s) := mul_le_mul (mul_le_mul_of_nonneg_left (h2 κ) (by norm_num)) k3 ((norm_nonneg _).trans (le_max_left _ _)) (by positivity)
  rw [← norm_ofReal_smul_mat ha.le, smul_sub, ofReal_mul_norm_gaugedAt ha, ofReal_mul_norm_gaugedAt ha, linExp_step (linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h) C ⟨hx, hx'⟩]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (upsilon (linExp a C (crdAt x₀) x) ((a : ℂ) • C ν) ((a : ℂ) • (A ν (x + unit n κ) - C ν))) _).trans ?_
  calc _ ≤ 2 ^ 13 * (m / s) * ((m + τ) / s) + 2 ^ 5 * (e / s ^ 2) := add_le_add (k1.trans k4) (k2.trans (mul_le_mul_of_nonneg_left (he κ ν x hx hx') (by norm_num)))
    _ = _ := by field_simp

/-- **The first differences at a site and at `x₀`**, for the values `C_ν = A_ν(x₀)`. -/
theorem norm_gaugedAt_step_sub_le (hC₀ : C = fun ν ↦ A ν x₀) (hD1 : 1 ≤ D) (he1 : e ≤ 1 / 512)
    (he' : ∀ κ ν x, d1 x₀ x ≤ D → d1 x₀ (x + unit n κ) ≤ D → a * ‖((A ν (x + unit n κ) - A ν x) - (A ν (x₀ + unit n κ) - A ν x₀) : Mat)‖ ≤ e' / s ^ 2) (κ ν : Fin 4) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ (x + unit n κ) ≤ D) :
    a * ‖(gaugedAt a C x₀ A ν (x + unit n κ) - gaugedAt a C x₀ A ν x) - (gaugedAt a C x₀ A ν (x₀ + unit n κ) - gaugedAt a C x₀ A ν x₀)‖ ≤ (2 ^ 21 * (r * m) * m ^ 2 + 2 ^ 13 * m * (τ + 2 * e) + 2 ^ 5 * e' + 2 ^ 16 * e * (r * m + τ)) / s ^ 2 := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hm0 : 0 ≤ m / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hC 0)
  have hm0' : 0 ≤ m := by simpa using (le_div_iff₀ hs0).1 hm0
  have hτ1 : 0 ≤ τ / s := (mul_nonneg ha.le (norm_nonneg _)).trans (hA ν x hx)
  have hτ0 : 0 ≤ τ := by simpa using (le_div_iff₀ hs0).1 hτ1
  have he0' : 0 ≤ e / s ^ 2 := (mul_nonneg ha.le (norm_nonneg _)).trans (he κ ν x hx hx')
  have he0 : 0 ≤ e := by simpa using (le_div_iff₀ (by positivity)).1 he0'
  have hs2 : e / s ^ 2 ≤ e / s := div_le_div_of_nonneg_left he0 hs0 (by nlinarith only [hs])
  have hes : e / s ≤ 1 / 512 := (div_le_self he0 hs).trans he1
  have x1 : d1 x₀ x₀ ≤ D := by rw [d1_self]; exact Nat.zero_le _
  have x2 : d1 x₀ (x₀ + unit n κ) ≤ D := (WalkLocal.d1_add_unit_le x₀ κ).trans hD1
  have h1 := norm_linExp_crdAt_le ha hs0 hD hDr hC hx
  have h2 : ∀ ν, ‖(a : ℂ) • C ν‖ ≤ m / s := fun ν ↦ by rw [norm_ofReal_smul_mat ha.le]; exact hC ν
  have h3 : ‖(a : ℂ) • (A ν x - C ν)‖ ≤ τ / s := by rw [norm_ofReal_smul_mat ha.le]; exact hA ν x hx
  have h4 : ∀ y, d1 x₀ y ≤ D → d1 x₀ (y + unit n κ) ≤ D → ‖(a : ℂ) • (A ν (y + unit n κ) - A ν y)‖ ≤ e / s ^ 2 := fun y hy hy' ↦ by rw [norm_ofReal_smul_mat ha.le]; exact he κ ν y hy hy'
  have h5 : ‖(a : ℂ) • (A ν (x + unit n κ) - A ν x) - (a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)‖ ≤ e' / s ^ 2 := by rw [← smul_sub, norm_ofReal_smul_mat ha.le]; exact he' κ ν x hx hx'
  have h2' : m / s ≤ 1 / 512 := (div_le_self hm0' hs).trans hm
  have h3' : τ / s ≤ 1 / 512 := (div_le_self hτ0 hs).trans hτ
  have k := norm_upsilon_step_sub_le (h1.trans_lt (by linarith only [hrm])) ((h2 κ).trans_lt (by linarith only [h2'])) ((h2 ν).trans_lt (by linarith only [h2'])) (h3.trans_lt (by linarith only [h3']))
    ((h4 x hx hx').trans_lt (by linarith only [hs2, hes])) ((h4 x₀ x1 x2).trans_lt (by linarith only [hs2, hes]))
  have hl : linExp a C (crdAt x₀) x₀ = 0 := sum_eq_zero fun ν _ ↦ by simp [crdAt]
  have hW := linChart_crdAt (W := {x | d1 x₀ x ≤ D}) hD fun _ h ↦ h
  have e1 : (a : ℂ) • (A ν (x + unit n κ) - C ν) = (a : ℂ) • (A ν x - C ν) + (a : ℂ) • (A ν (x + unit n κ) - A ν x) := by rw [← smul_add]; congr 1; abel
  have e2 : A ν x₀ - C ν = 0 := by rw [hC₀, sub_self]
  have e3 : A ν (x₀ + unit n κ) - C ν = A ν (x₀ + unit n κ) - A ν x₀ := by rw [hC₀]
  rw [← norm_ofReal_smul_mat ha.le, smul_sub, smul_sub, smul_sub, ofReal_mul_norm_gaugedAt ha, ofReal_mul_norm_gaugedAt ha, ofReal_mul_norm_gaugedAt ha, ofReal_mul_norm_gaugedAt ha, linExp_step hW C ⟨hx, hx'⟩, linExp_step hW C ⟨x1, x2⟩, hl, zero_add, e1, e2, e3, smul_zero]
  refine k.trans ?_
  have hrm0 : 0 ≤ r * m := (norm_nonneg _).trans h1
  have p1 : 2 ^ 21 * ‖(a : ℂ) • C κ‖ * ‖linExp a C (crdAt x₀) x‖ * ‖(a : ℂ) • C ν‖ ≤ 2 ^ 21 * (m / s) * (r * m) * (m / s) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h2 κ) (by norm_num)) h1 (norm_nonneg _) (by positivity)) (h2 ν) (norm_nonneg _) (by positivity)
  have p2 : 2 ^ 13 * ‖(a : ℂ) • C κ‖ * (‖(a : ℂ) • (A ν x - C ν)‖ + ‖(a : ℂ) • (A ν (x + unit n κ) - A ν x)‖ + ‖(a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)‖) ≤ 2 ^ 13 * (m / s) * ((τ + 2 * e) / s) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (h2 κ) (by norm_num)) ?_ (by positivity) (by positivity)
    calc _ ≤ τ / s + e / s + e / s := add_le_add (add_le_add h3 ((h4 x hx hx').trans hs2)) ((h4 x₀ x1 x2).trans hs2)
      _ = _ := by ring
  have p3 : 2 ^ 16 * ‖(a : ℂ) • (A ν (x₀ + unit n κ) - A ν x₀)‖ * (‖linExp a C (crdAt x₀) x‖ + ‖(a : ℂ) • (A ν x - C ν)‖) ≤ 2 ^ 16 * (e / s ^ 2) * (r * m + τ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (h4 x₀ x1 x2) (by norm_num)) (add_le_add h1 (h3.trans (div_le_self hτ0 hs))) (by positivity) (by positivity)
  calc _ ≤ 2 ^ 21 * (m / s) * (r * m) * (m / s) + 2 ^ 13 * (m / s) * ((τ + 2 * e) / s) + 2 ^ 5 * (e' / s ^ 2) + 2 ^ 16 * (e / s ^ 2) * (r * m + τ) := add_le_add (add_le_add (add_le_add p1 p2) (mul_le_mul_of_nonneg_left h5 (by norm_num))) p3
    _ = _ := by field_simp

end Bounds

end CoreLean.WilsonLoop

end
