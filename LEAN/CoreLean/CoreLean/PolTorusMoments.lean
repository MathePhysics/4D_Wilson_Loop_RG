module

public import CoreLean.PolTorusSym
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # `prop:polarisation`(iv) on the torus: the moments

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv). For a kernel `K_{μν}(x)` on `(ℤ/n)⁴`, `n` even, with
* the Ward identity `Σ_{x,ν}K_{μν}(x)(λ(x + e_ν) − λ(x)) = 0` for every function `λ` (from (iii)),
* the symmetries `K_{μν}(x) = ε_με_νK_{πμ,πν}(rx + s)`, `s = ½(1 − ε_μ)e_{πμ} − ½(1 − ε_ν)e_{πν}`, for the signed
  permutations (from (ii)),
* the boundary mass `Σ_{y not interior}|K_{μν}(y)| ⩽ B` (from (i)),
the moments over the box `(−n/2, n/2]⁴` satisfy, with `u = (n + 2)³`: `|m⁰_{μν}| ⩽ 8uB`, `|m¹_{μν;κ}| ⩽ 5uB`, and
`|m²_{μν;κλ} − m²_{01;01}(δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ})| ⩽ 51uB` (`torus_moments`). The steps are the core's:
the Ward identities of `x_κ`, `x_κx_λx_σ` cut at the seam (`ward_seam`, the seam points are not interior, each term at
most `2u|K|`), the reflection `r = −id` for the first moments, the cubic identity for the cyclic relation, the signed
permutations for the second moments (`sym_torus`, each boundary term at most `2u|K|`), and `second_moments_approx'`.
* `coord_le`, `seam_bound`, `sym1`, `sym2`, `torus_moments`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Polarisation

variable {n : ℕ} [NeZero n]

lemma abs_nc_le (x : Fin 4 → ZMod n) (i : Fin 4) : |(nc x i : ℝ)| ≤ n / 2 := by
  obtain ⟨h1, h2⟩ := two_nc_mem x i
  have h1' : -(n : ℝ) < (nc x i : ℝ) * 2 := by exact_mod_cast h1
  have h2' : (nc x i : ℝ) * 2 ≤ n := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- A coordinate of size at most `n/2 + 1` is at most `n + 2`, and a product of at most three such is at most `u`. -/
lemma prod_le_u {a b c : ℝ} (n' : ℝ) (hn : 0 ≤ n') (ha : |a| ≤ n' / 2 + 1) (hb : |b| ≤ n' / 2 + 1)
    (hc : |c| ≤ n' / 2 + 1) :
    |a| ≤ (n' + 2) ^ 3 ∧ |a * b| ≤ (n' + 2) ^ 3 ∧ |a * b * c| ≤ (n' + 2) ^ 3 := by
  have h1 : 1 ≤ n' + 2 := by linarith
  have ha' : |a| ≤ n' + 2 := by linarith
  have hb' : |b| ≤ n' + 2 := by linarith
  have hc' : |c| ≤ n' + 2 := by linarith
  have hab : |a * b| ≤ (n' + 2) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha' hb' (abs_nonneg _) (by linarith)
  have habc : |a * b * c| ≤ (n' + 2) ^ 3 := by
    rw [abs_mul, pow_succ]; exact mul_le_mul hab hc' (abs_nonneg _) (by positivity)
  refine ⟨ha'.trans ?_, hab.trans ?_, habc⟩
  · calc n' + 2 = (n' + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n' + 2) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  · exact pow_le_pow_right₀ h1 (by norm_num)

lemma abs_shiftv_le (ε : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (μ ν i : Fin 4) : |shiftv ε π μ ν i| ≤ 1 := by
  unfold shiftv
  simp only [Pi.sub_apply]
  split_ifs <;> simp only [Pi.zero_apply, Pi.single_apply] <;> (try split_ifs) <;> norm_num

omit [NeZero n] in
lemma not_interior_of_seam {x : Fin 4 → ZMod n} {ν : Fin 4} (h : nc x ν * 2 = n) : ¬ Interior x := by
  intro hI
  have := hI ν
  have h0 : 0 ≤ nc x ν := by
    by_contra h'; push Not at h'; have : (0 : ℤ) ≤ n := Int.natCast_nonneg n; linarith
  rw [abs_of_nonneg h0] at this
  linarith

lemma coord_add_single_le (x : Fin 4 → ZMod n) (ν i : Fin 4) :
    |(((nc x + Pi.single ν 1 : Fin 4 → ℤ) i : ℤ) : ℝ)| ≤ n / 2 + 1 := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs
  · push_cast; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [abs_nc_le x i])
  · push_cast; rw [add_zero]; linarith [abs_nc_le x i]

variable (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℝ)

/-- **The Ward sum of a polynomial is at most its seam bound times the boundary mass.** -/
theorem seam_bound (hn : Even n) (μ : Fin 4)
    (hW : ∀ lam : (Fin 4 → ZMod n) → ℝ, ∑ x, ∑ ν, K μ ν x * (lam (x + Pi.single ν 1) - lam x) = 0)
    (p : (Fin 4 → ℤ) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ (x : Fin 4 → ZMod n) ν, nc x ν * 2 = n → |p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))| ≤ c) :
    |ward (boxS n) (toZ K) μ p| ≤ c * ∑ ν, bmass K μ ν := by
  classical
  refine (ward_seam K hn μ hW p).trans ?_
  have h1 : ∀ x ν, (if nc x ν * 2 = n then
      |K μ ν x| * |p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))| else 0) ≤
      c * (if Interior x then 0 else |K μ ν x|) := fun x ν => by
    by_cases h : nc x ν * 2 = n
    · simp only [h, ↓reduceIte, not_interior_of_seam h]
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hp x ν h) (abs_nonneg _)
    · simp only [h, ↓reduceIte]
      split_ifs
      · rw [mul_zero]
      · exact mul_nonneg hc (abs_nonneg _)
  calc ∑ x, ∑ ν, (if nc x ν * 2 = n then
        |K μ ν x| * |p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))| else 0)
      ≤ ∑ x, ∑ ν, c * (if Interior x then 0 else |K μ ν x|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ν _ => h1 x ν
    _ = c * ∑ ν, bmass K μ ν := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [bmass, Finset.mul_sum]

lemma u_ge_one (n' : ℝ) (hn : 0 ≤ n') : 1 ≤ (n' + 2) ^ 3 := one_le_pow₀ (by linarith)

lemma bmass_nonneg (μ ν : Fin 4) : 0 ≤ bmass K μ ν :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> simp

/-- **The first moments under a signed permutation, up to the boundary.** -/
theorem sym1 {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν κ : Fin 4)
    (hsym : ∀ x, K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x)) :
    |m1 (boxS n) (toZ K) μ ν κ - ε μ * ε ν * ε κ * (m1 (boxS n) (toZ K) (π μ) (π ν) (π κ) -
      shiftv ε π μ ν (π κ) * m0 (boxS n) (toZ K) (π μ) (π ν))| ≤
      2 * ((n : ℝ) + 2) ^ 3 * bmass K (π μ) (π ν) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg : ∀ y : Fin 4 → ZMod n, ¬ Interior y →
      |(((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) κ : ℤ) : ℝ)) -
        (((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) κ : ℤ) : ℝ)| ≤ 2 * ((n : ℝ) + 2) ^ 3 := by
    intro y _
    have ha := abs_nc_le ((rT ε hε π (shiftv ε π μ ν)).symm y) κ
    have hb : |(((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) κ : ℤ) : ℝ)| ≤ n / 2 + 1 := by
      rw [symm_coord, abs_mul]
      have hs := abs_shiftv_le ε π μ ν (π κ)
      have hs' : |((shiftv ε π μ ν (π κ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hs
      have hε1 : |((ε κ : ℤ) : ℝ)| = 1 := by rcases hε κ with h | h <;> rw [h] <;> norm_num
      rw [hε1, one_mul]
      exact (abs_sub _ _).trans (by linarith [abs_nc_le y (π κ)])
    have ha1 : |(((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) κ : ℤ) : ℝ))| ≤ n / 2 + 1 := ha.trans (by linarith)
    have ha' := (prod_le_u n hn0 ha1 ha1 ha1).1
    have hb' := (prod_le_u n hn0 hb hb hb).1
    exact (abs_sub _ _).trans (by linarith)
  have h := sym_torus K hε π (abs_shiftv_le ε π μ ν) μ ν hsym (fun m => (m κ : ℝ)) hg
  have hcomp : ∑ y, K (π μ) (π ν) y * (((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) κ : ℤ) : ℝ) =
      ε κ * (∑ y, K (π μ) (π ν) y * (nc y (π κ) : ℝ) -
        (shiftv ε π μ ν (π κ) : ℝ) * ∑ y, K (π μ) (π ν) y) := by
    simp only [symm_coord, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hcomp] at h
  rw [m1_eq, m1_eq, m0_eq]
  have e : ∑ x, K μ ν x * (nc x κ : ℝ) - ε μ * ε ν * ε κ * (∑ y, K (π μ) (π ν) y * (nc y (π κ) : ℝ) -
      (shiftv ε π μ ν (π κ) : ℝ) * ∑ y, K (π μ) (π ν) y) =
      ∑ x, K μ ν x * (nc x κ : ℝ) - ε μ * ε ν * (ε κ * (∑ y, K (π μ) (π ν) y * (nc y (π κ) : ℝ) -
        (shiftv ε π μ ν (π κ) : ℝ) * ∑ y, K (π μ) (π ν) y)) := by ring
  rw [e]
  exact h

/-- **The second moments under a signed permutation, up to the boundary.** -/
theorem sym2 {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν κ l : Fin 4)
    (hsym : ∀ x, K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x)) :
    |m2 (boxS n) (toZ K) μ ν κ l - ε μ * ε ν * ε κ * ε l * (m2 (boxS n) (toZ K) (π μ) (π ν) (π κ) (π l) -
      shiftv ε π μ ν (π l) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ) -
      shiftv ε π μ ν (π κ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l) +
      shiftv ε π μ ν (π κ) * shiftv ε π μ ν (π l) * m0 (boxS n) (toZ K) (π μ) (π ν))| ≤
      2 * ((n : ℝ) + 2) ^ 3 * bmass K (π μ) (π ν) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : ∀ (y : Fin 4 → ZMod n) (i : Fin 4),
      |(((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) i : ℤ) : ℝ)| ≤ n / 2 + 1 := by
    intro y i
    rw [symm_coord, abs_mul]
    have hs := abs_shiftv_le ε π μ ν (π i)
    have hs' : |((shiftv ε π μ ν (π i) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hs
    have hε1 : |((ε i : ℤ) : ℝ)| = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
    rw [hε1, one_mul]
    exact (abs_sub _ _).trans (by linarith [abs_nc_le y (π i)])
  have hg : ∀ y : Fin 4 → ZMod n, ¬ Interior y →
      |(((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) κ : ℤ) : ℝ)) *
          (((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) l : ℤ) : ℝ)) -
        (((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) κ : ℤ) : ℝ) *
          (((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) l : ℤ) : ℝ)| ≤ 2 * ((n : ℝ) + 2) ^ 3 := by
    intro y _
    have ha1 : |(((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) κ : ℤ) : ℝ))| ≤ n / 2 + 1 :=
      (abs_nc_le _ κ).trans (by linarith)
    have ha2 : |(((nc ((rT ε hε π (shiftv ε π μ ν)).symm y) l : ℤ) : ℝ))| ≤ n / 2 + 1 :=
      (abs_nc_le _ l).trans (by linarith)
    have ha := (prod_le_u n hn0 ha1 ha2 ha2).2.1
    have hb' := (prod_le_u n hn0 (hb y κ) (hb y l) (hb y l)).2.1
    exact (abs_sub _ _).trans (by linarith)
  have h := sym_torus K hε π (abs_shiftv_le ε π μ ν) μ ν hsym (fun m => (m κ : ℝ) * (m l : ℝ)) hg
  have hcomp : ∑ y, K (π μ) (π ν) y * ((((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) κ : ℤ) : ℝ) *
      (((rmap ε hε π (shiftv ε π μ ν)).symm (nc y) l : ℤ) : ℝ)) =
      ε κ * ε l * (∑ y, K (π μ) (π ν) y * ((nc y (π κ) : ℝ) * (nc y (π l) : ℝ)) -
        (shiftv ε π μ ν (π l) : ℝ) * ∑ y, K (π μ) (π ν) y * (nc y (π κ) : ℝ) -
        (shiftv ε π μ ν (π κ) : ℝ) * ∑ y, K (π μ) (π ν) y * (nc y (π l) : ℝ) +
        (shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * ∑ y, K (π μ) (π ν) y) := by
    simp only [symm_coord, Finset.mul_sum, mul_sub, mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hcomp] at h
  rw [m2_eq, m2_eq, m1_eq, m1_eq, m0_eq]
  have e : ∀ A A' B₁ B₂ C : ℝ, A - (ε μ : ℝ) * ε ν * ε κ * ε l *
      (A' - (shiftv ε π μ ν (π l) : ℝ) * B₁ - (shiftv ε π μ ν (π κ) : ℝ) * B₂ +
        (shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * C) =
      A - ε μ * ε ν * (ε κ * ε l * (A' - (shiftv ε π μ ν (π l) : ℝ) * B₁ - (shiftv ε π μ ν (π κ) : ℝ) * B₂ +
        (shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * C)) := fun _ _ _ _ _ => by ring
  rw [e]
  exact h

/-- **`prop:polarisation`(iv) on the torus** (see the module documentation). -/
theorem torus_moments (hn : Even n)
    (hW : ∀ μ (lam : (Fin 4 → ZMod n) → ℝ), ∑ x, ∑ ν, K μ ν x * (lam (x + Pi.single ν 1) - lam x) = 0)
    (hS : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Fin 4 → ZMod n),
      K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x))
    {B : ℝ} (hB : ∀ μ ν, bmass K μ ν ≤ B) :
    (∀ μ ν, |m0 (boxS n) (toZ K) μ ν| ≤ 8 * ((n : ℝ) + 2) ^ 3 * B) ∧
    (∀ μ ν κ, |m1 (boxS n) (toZ K) μ ν κ| ≤ 5 * ((n : ℝ) + 2) ^ 3 * B) ∧
    (∀ μ ν κ l, |m2 (boxS n) (toZ K) μ ν κ l - m2 (boxS n) (toZ K) 0 1 0 1 *
      ((if μ = κ ∧ ν = l then 1 else 0) + (if μ = l ∧ ν = κ then 1 else 0) -
        2 * (if μ = ν ∧ κ = l then 1 else 0))| ≤ 51 * ((n : ℝ) + 2) ^ 3 * B) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set u : ℝ := ((n : ℝ) + 2) ^ 3 with hu
  have hu1 : 1 ≤ u := u_ge_one n hn0
  have hB0 : 0 ≤ B := (bmass_nonneg K 0 0).trans (hB 0 0)
  have hsumB : ∀ μ, ∑ ν, bmass K μ ν ≤ 4 * B := fun μ => by
    calc ∑ ν, bmass K μ ν ≤ ∑ _ν : Fin 4, B := Finset.sum_le_sum fun ν _ => hB μ ν
      _ = 4 * B := by simp
  -- the seam bounds of the polynomials
  have hseam : ∀ (x : Fin 4 → ZMod n) (ν i : Fin 4),
      |(((nc x + Pi.single ν 1 : Fin 4 → ℤ) i : ℤ) : ℝ)| ≤ n / 2 + 1 ∧
        |(((nc (x + Pi.single ν 1) i : ℤ) : ℝ))| ≤ n / 2 + 1 := fun x ν i =>
    ⟨coord_add_single_le x ν i, (abs_nc_le _ i).trans (by linarith)⟩
  -- (1) the zeroth moments
  have h0 : ∀ μ ν, |m0 (boxS n) (toZ K) μ ν| ≤ 8 * u * B := fun μ κ => by
    rw [← ward_lin]
    refine (seam_bound K hn μ (hW μ) _ (c := 2 * u) (by linarith) fun x ν _ => ?_).trans ?_
    · have h1 := (prod_le_u n hn0 (hseam x ν κ).1 (hseam x ν κ).1 (hseam x ν κ).1).1
      have h2 := (prod_le_u n hn0 (hseam x ν κ).2 (hseam x ν κ).2 (hseam x ν κ).2).1
      exact (abs_sub _ _).trans (by rw [← hu] at h1 h2; linarith)
    · calc 2 * u * ∑ ν, bmass K μ ν ≤ 2 * u * (4 * B) := mul_le_mul_of_nonneg_left (hsumB μ) (by linarith)
        _ = 8 * u * B := by ring
  -- (2) the first moments, from `r = -id`
  have hneg : IsSign (fun _ => -1) := fun _ => Or.inr rfl
  have h1 : ∀ μ ν κ, |m1 (boxS n) (toZ K) μ ν κ| ≤ 5 * u * B := fun μ ν κ => by
    have h := sym1 K hneg (Equiv.refl _) μ ν κ (hS _ hneg (Equiv.refl _) μ ν)
    simp only [Equiv.refl_apply] at h
    have hs : |((shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast abs_shiftv_le _ _ μ ν κ
    have hb := hB μ ν
    have hm0 := h0 μ ν
    have e : m1 (boxS n) (toZ K) μ ν κ - ((-1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) *
        (m1 (boxS n) (toZ K) μ ν κ - (shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℝ) * m0 (boxS n) (toZ K) μ ν) =
        2 * m1 (boxS n) (toZ K) μ ν κ - (shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℝ) *
          m0 (boxS n) (toZ K) μ ν := by push_cast; ring
    rw [e] at h
    have hsm : |(shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℝ) * m0 (boxS n) (toZ K) μ ν| ≤ 8 * u * B := by
      rw [abs_mul]; exact (mul_le_mul hs hm0 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : |2 * m1 (boxS n) (toZ K) μ ν κ| ≤ 2 * u * B + 8 * u * B := by
      have := abs_add_le (2 * m1 (boxS n) (toZ K) μ ν κ - (shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℝ) *
        m0 (boxS n) (toZ K) μ ν) ((shiftv (fun _ => -1) (Equiv.refl _) μ ν κ : ℝ) * m0 (boxS n) (toZ K) μ ν)
      rw [sub_add_cancel] at this
      have hb' : 2 * u * bmass K μ ν ≤ 2 * u * B := mul_le_mul_of_nonneg_left hb (by linarith)
      linarith
    rw [abs_mul, abs_two] at h2
    linarith
  refine ⟨h0, h1, ?_⟩
  -- (3) the cyclic relation `eq:polarisation-cyclic`
  have hite1 : ∀ (P : Prop) [Decidable P] (z : ℝ), |z| ≤ 5 * u * B → |if P then z else 0| ≤ 5 * u * B :=
    fun P _ z hz => by split_ifs; exacts [hz, by rw [abs_zero]; exact (abs_nonneg z).trans hz]
  have hcyc : ∀ μ κ l σ, |m2 (boxS n) (toZ K) μ κ l σ + m2 (boxS n) (toZ K) μ l κ σ +
      m2 (boxS n) (toZ K) μ σ κ l| ≤ 31 * u * B := fun μ κ l σ => by
    have hw := ward_cubic_gen (boxS n) (toZ K) μ κ l σ
    have hwb : |ward (boxS n) (toZ K) μ (fun x => (x κ : ℝ) * (x l : ℝ) * (x σ : ℝ))| ≤ 8 * u * B := by
      refine (seam_bound K hn μ (hW μ) _ (c := 2 * u) (by linarith) fun x ν _ => ?_).trans ?_
      · have h1 := (prod_le_u n hn0 (hseam x ν κ).1 (hseam x ν l).1 (hseam x ν σ).1).2.2
        have h2 := (prod_le_u n hn0 (hseam x ν κ).2 (hseam x ν l).2 (hseam x ν σ).2).2.2
        exact (abs_sub _ _).trans (by rw [← hu] at h1 h2; linarith)
      · calc 2 * u * ∑ ν, bmass K μ ν ≤ 2 * u * (4 * B) := mul_le_mul_of_nonneg_left (hsumB μ) (by linarith)
          _ = 8 * u * B := by ring
    have i1 := hite1 (κ = l) _ (h1 μ κ σ)
    have i2 := hite1 (κ = σ) _ (h1 μ κ l)
    have i3 := hite1 (l = σ) _ (h1 μ l κ)
    have i4 : |(if κ = l then (if l = σ then m0 (boxS n) (toZ K) μ κ else 0) else 0)| ≤ 8 * u * B := by
      split_ifs <;> simp [h0 μ κ] <;> positivity
    rw [hw] at hwb
    have t1 := abs_add_le ((if κ = l then m1 (boxS n) (toZ K) μ κ σ else 0) +
      (if κ = σ then m1 (boxS n) (toZ K) μ κ l else 0) + (if l = σ then m1 (boxS n) (toZ K) μ l κ else 0))
      (if κ = l then (if l = σ then m0 (boxS n) (toZ K) μ κ else 0) else 0)
    have t2 := abs_add_le ((if κ = l then m1 (boxS n) (toZ K) μ κ σ else 0) +
      (if κ = σ then m1 (boxS n) (toZ K) μ κ l else 0)) (if l = σ then m1 (boxS n) (toZ K) μ l κ else 0)
    have t3 := abs_add_le (if κ = l then m1 (boxS n) (toZ K) μ κ σ else 0)
      (if κ = σ then m1 (boxS n) (toZ K) μ κ l else 0)
    have t4 := abs_sub (m2 (boxS n) (toZ K) μ κ l σ + m2 (boxS n) (toZ K) μ l κ σ + m2 (boxS n) (toZ K) μ σ κ l +
      ((if κ = l then m1 (boxS n) (toZ K) μ κ σ else 0) + (if κ = σ then m1 (boxS n) (toZ K) μ κ l else 0) +
        (if l = σ then m1 (boxS n) (toZ K) μ l κ else 0) +
        (if κ = l then (if l = σ then m0 (boxS n) (toZ K) μ κ else 0) else 0)))
      ((if κ = l then m1 (boxS n) (toZ K) μ κ σ else 0) + (if κ = σ then m1 (boxS n) (toZ K) μ κ l else 0) +
        (if l = σ then m1 (boxS n) (toZ K) μ l κ else 0) +
        (if κ = l then (if l = σ then m0 (boxS n) (toZ K) μ κ else 0) else 0))
    rw [add_sub_cancel_right] at t4
    linarith
  -- (4) the second moments under the signed permutations
  have hsym2 : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν κ l : Fin 4),
      |m2 (boxS n) (toZ K) μ ν κ l - ε μ * ε ν * ε κ * ε l * m2 (boxS n) (toZ K) (π μ) (π ν) (π κ) (π l)| ≤
        20 * u * B := fun ε hε π μ ν κ l => by
    have h := sym2 K hε π μ ν κ l (hS ε hε π μ ν)
    have hb := mul_le_mul_of_nonneg_left (hB (π μ) (π ν)) (by linarith : (0 : ℝ) ≤ 2 * u)
    have hε1 : |((ε μ : ℤ) : ℝ) * ε ν * ε κ * ε l| = 1 := by
      simp only [abs_mul]
      have : ∀ i, |((ε i : ℤ) : ℝ)| = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
      rw [this, this, this, this]; norm_num
    have hs : ∀ i, |((shiftv ε π μ ν i : ℤ) : ℝ)| ≤ 1 := fun i => by exact_mod_cast abs_shiftv_le ε π μ ν i
    have r1 : |(shiftv ε π μ ν (π l) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ)| ≤ 5 * u * B := by
      rw [abs_mul]; exact (mul_le_mul (hs _) (h1 _ _ _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have r2 : |(shiftv ε π μ ν (π κ) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l)| ≤ 5 * u * B := by
      rw [abs_mul]; exact (mul_le_mul (hs _) (h1 _ _ _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have r3 : |(shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * m0 (boxS n) (toZ K) (π μ) (π ν)| ≤
        8 * u * B := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (hs (π κ)) (hs (π l)) (abs_nonneg _) zero_le_one
      rw [one_mul] at this
      exact (mul_le_mul this (h0 _ _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    set A := m2 (boxS n) (toZ K) μ ν κ l
    set A' := m2 (boxS n) (toZ K) (π μ) (π ν) (π κ) (π l)
    set e4 : ℝ := ((ε μ : ℤ) : ℝ) * ε ν * ε κ * ε l
    set R := (shiftv ε π μ ν (π l) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ) +
      (shiftv ε π μ ν (π κ) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l) -
      (shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * m0 (boxS n) (toZ K) (π μ) (π ν) with hR
    have hRb : |R| ≤ 18 * u * B := by
      have := abs_sub ((shiftv ε π μ ν (π l) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ) +
        (shiftv ε π μ ν (π κ) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l))
        ((shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * m0 (boxS n) (toZ K) (π μ) (π ν))
      have := abs_add_le ((shiftv ε π μ ν (π l) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ))
        ((shiftv ε π μ ν (π κ) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l))
      linarith
    have e : A - e4 * (A' - (shiftv ε π μ ν (π l) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π κ) -
        (shiftv ε π μ ν (π κ) : ℝ) * m1 (boxS n) (toZ K) (π μ) (π ν) (π l) +
        (shiftv ε π μ ν (π κ) : ℝ) * (shiftv ε π μ ν (π l) : ℝ) * m0 (boxS n) (toZ K) (π μ) (π ν)) =
        (A - e4 * A') + e4 * R := by rw [hR]; ring
    rw [e] at h
    have hR' : |e4 * R| ≤ 18 * u * B := by rw [abs_mul, hε1, one_mul]; exact hRb
    have := abs_sub (A - e4 * A' + e4 * R) (e4 * R)
    rw [add_sub_cancel_right] at this
    linarith
  -- (5) the algebra
  have hpos : IsSign (fun _ => 1) := fun _ => Or.inl rfl
  intro μ ν κ l
  have key := second_moments_approx' (m2 (boxS n) (toZ K)) (η := 20 * u * B) (ω := 31 * u * B)
    (fun μ ν κ l => by unfold m2; exact Finset.sum_congr rfl fun x _ => by ring)
    (fun π μ ν κ l => by
      have h := hsym2 (fun _ => 1) hpos π μ ν κ l
      simp only [Int.cast_one, one_mul] at h
      rw [abs_sub_comm]; exact h)
    (fun σ μ ν κ l => by
      have hε : IsSign (fun i => if i = σ then -1 else 1) := fun i => by show (if i = σ then (-1 : ℤ) else 1) = 1 ∨ (if i = σ then (-1 : ℤ) else 1) = -1; split_ifs <;> simp
      have h := hsym2 (fun i => if i = σ then -1 else 1) hε (Equiv.refl _) μ ν κ l
      simp only [Equiv.refl_apply] at h
      have hs : ∀ i, (((if i = σ then -1 else 1 : ℤ)) : ℝ) = sgn σ i := fun i => by
        unfold sgn; split_ifs <;> simp
      rw [hs, hs, hs, hs] at h
      exact h)
    hcyc μ ν κ l
  linarith

/-- **The boundary mass under exponential decay**: `|K_{μν}(y)| ⩽ Ce^{−δ|n_i(y)|}` for every coordinate gives
`bmass ⩽ n⁴Ce^{−δ(n/2 − 2)}`. -/
theorem bmass_le_decay {C δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ μ ν (y : Fin 4 → ZMod n) i, |K μ ν y| ≤ C * Real.exp (-δ * |(nc y i : ℝ)|)) (μ ν : Fin 4) :
    bmass K μ ν ≤ (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) := by
  classical
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hD μ ν 0 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have h1 : ∀ y : Fin 4 → ZMod n, (if Interior y then 0 else |K μ ν y|) ≤
      C * Real.exp (-δ * ((n : ℝ) / 2 - 2)) := fun y => by
    split_ifs with hy
    · positivity
    · simp only [Interior, not_forall, not_le] at hy
      obtain ⟨i, hi⟩ := hy
      refine (hD μ ν y i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      have : ((n : ℤ) : ℝ) < 2 * |((nc y i : ℤ) : ℝ)| + 4 := by
        rw [← Int.cast_abs]; exact_mod_cast hi
      push_cast at this
      nlinarith
  calc bmass K μ ν ≤ ∑ _y : Fin 4 → ZMod n, C * Real.exp (-δ * ((n : ℝ) / 2 - 2)) :=
        Finset.sum_le_sum fun y _ => h1 y
    _ = (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- `(n + 2)⁷e^{−δn/4} ⩽ 7!(4/δ)⁷e^{δ/2}`. -/
lemma poly_exp_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    (x + 2) ^ 7 * Real.exp (-(δ * x / 4)) ≤ 5040 * (4 / δ) ^ 7 * Real.exp (δ / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := δ * (x + 2) / 4) (by positivity) 7
  have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf] at h
  have e1 : (δ * (x + 2) / 4) ^ 7 = (δ / 4) ^ 7 * (x + 2) ^ 7 := by ring
  rw [e1, div_le_iff₀ (by norm_num : (0 : ℝ) < 5040)] at h
  have hδ4 : 0 < (δ / 4) ^ 7 := by positivity
  have h2 : (x + 2) ^ 7 ≤ 5040 * (4 / δ) ^ 7 * Real.exp (δ * (x + 2) / 4) := by
    have e2 : (4 / δ) ^ 7 * (δ / 4) ^ 7 = 1 := by rw [← mul_pow]; field_simp
    calc (x + 2) ^ 7 = (4 / δ) ^ 7 * ((δ / 4) ^ 7 * (x + 2) ^ 7) := by rw [← mul_assoc, e2, one_mul]
      _ ≤ (4 / δ) ^ 7 * (Real.exp (δ * (x + 2) / 4) * 5040) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 5040 * (4 / δ) ^ 7 * Real.exp (δ * (x + 2) / 4) := by ring
  calc (x + 2) ^ 7 * Real.exp (-(δ * x / 4)) ≤
        5040 * (4 / δ) ^ 7 * Real.exp (δ * (x + 2) / 4) * Real.exp (-(δ * x / 4)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 5040 * (4 / δ) ^ 7 * Real.exp (δ / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **`prop:polarisation`(iv) on the torus with the decay of (i)**: every error is at most `C'e^{−δn/4}` with
`C' = 51·7!(4/δ)⁷e^{5δ/2}C`. -/
theorem torus_moments_decay (hn : Even n)
    (hW : ∀ μ (lam : (Fin 4 → ZMod n) → ℝ), ∑ x, ∑ ν, K μ ν x * (lam (x + Pi.single ν 1) - lam x) = 0)
    (hS : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Fin 4 → ZMod n),
      K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x))
    {C δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ μ ν (y : Fin 4 → ZMod n) i, |K μ ν y| ≤ C * Real.exp (-δ * |(nc y i : ℝ)|)) :
    (∀ μ ν, |m0 (boxS n) (toZ K) μ ν| ≤
      51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))) ∧
    (∀ μ ν κ, |m1 (boxS n) (toZ K) μ ν κ| ≤
      51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))) ∧
    (∀ μ ν κ l, |m2 (boxS n) (toZ K) μ ν κ l - m2 (boxS n) (toZ K) 0 1 0 1 *
      ((if μ = κ ∧ ν = l then 1 else 0) + (if μ = l ∧ ν = κ then 1 else 0) -
        2 * (if μ = ν ∧ κ = l then 1 else 0))| ≤
      51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hD 0 0 0 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set B := (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) with hBd
  obtain ⟨h0, h1, h2⟩ := torus_moments K hn hW hS (B := B) fun μ ν => bmass_le_decay K hδ.le hD μ ν
  -- `51(n + 2)³B ⩽ C'e^{−δn/4}`
  have hkey : 51 * ((n : ℝ) + 2) ^ 3 * B ≤
      51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4)) := by
    have hp := poly_exp_le hδ hn0
    have hn4 : (n : ℝ) ^ 4 * ((n : ℝ) + 2) ^ 3 ≤ ((n : ℝ) + 2) ^ 7 := by
      have : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 4 := pow_le_pow_left₀ hn0 (by linarith) 4
      calc (n : ℝ) ^ 4 * ((n : ℝ) + 2) ^ 3 ≤ ((n : ℝ) + 2) ^ 4 * ((n : ℝ) + 2) ^ 3 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ((n : ℝ) + 2) ^ 7 := by ring
    have e : Real.exp (-δ * ((n : ℝ) / 2 - 2)) =
        Real.exp (-(δ * n / 4)) * Real.exp (-(δ * n / 4)) * Real.exp (2 * δ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hq : Real.exp (-(δ * n / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc 51 * ((n : ℝ) + 2) ^ 3 * B
        = 51 * C * Real.exp (2 * δ) * ((n : ℝ) ^ 4 * ((n : ℝ) + 2) ^ 3) *
            (Real.exp (-(δ * n / 4)) * Real.exp (-(δ * n / 4))) := by rw [hBd, e]; ring
      _ ≤ 51 * C * Real.exp (2 * δ) * ((n : ℝ) + 2) ^ 7 *
            (Real.exp (-(δ * n / 4)) * Real.exp (-(δ * n / 4))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn4 (by positivity)) (by positivity)
      _ = 51 * C * Real.exp (2 * δ) * (((n : ℝ) + 2) ^ 7 * Real.exp (-(δ * n / 4))) *
            Real.exp (-(δ * n / 4)) := by ring
      _ ≤ 51 * C * Real.exp (2 * δ) * (5040 * (4 / δ) ^ 7 * Real.exp (δ / 2)) * Real.exp (-(δ * n / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.exp_pos _).le
      _ = 51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4)) := by
          rw [show Real.exp (5 * δ / 2) = Real.exp (2 * δ) * Real.exp (δ / 2) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
  have hB0 : 0 ≤ B := by positivity
  have hu : 0 ≤ ((n : ℝ) + 2) ^ 3 := by positivity
  refine ⟨fun μ ν => (h0 μ ν).trans (le_trans ?_ hkey), fun μ ν κ => (h1 μ ν κ).trans (le_trans ?_ hkey),
    fun μ ν κ l => (h2 μ ν κ l).trans hkey⟩
  · nlinarith
  · nlinarith

end Polarisation
end CoreLean

end
