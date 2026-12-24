/-
Geometry and elementary sums for `lem:near-cancellation` of BALABAN_CORE.tex (`caba3218c234`): distances of lattice
points in `ℝ⁴`, the distance of a point from a bounded set, the shells of the bonds, the sums of exponentials over
the shells, and the expansion of a product of sums with one small factor.
-/
module

public import CoreLean.RetainedNearSetting
public import CoreLean.RetainedNearAnalytic
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open Metric

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

/-! ### Distances of lattice points -/

lemma abs_sub_le_dist_lpt (z x : Z4) (i : Fin 4) : |((z i : ℝ) - x i)| ≤ dist (lpt z) (lpt x) := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (lpt z - lpt x) i
  simpa using this

lemma abs_sub_le_dist (p p' : P) (i : Fin 4) : |p i - p' i| ≤ dist p p' := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p - p') i
  simpa using this

lemma dist_lpt_add_ev (x : Z4) (μ : Fin 4) : dist (lpt x) (lpt (x + ev μ)) = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have h : ∀ i, ‖(lpt x - lpt (x + ev μ)) i‖ ^ 2 = if i = μ then 1 else 0 := by
    intro i
    by_cases h : i = μ
    · subst h; simp [ev]
    · simp [ev, h]
  simp only [h]
  simp

/-- `nn z = |z|₁` as a natural number. -/
def nn (z : Z4) : ℕ := ∑ i, (z i).natAbs

lemma nn_cast (z : Z4) : (nn z : ℝ) = n1 z := by
  simp only [nn, n1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma n1_le_four_abs (z : Z4) : ∃ i, n1 z ≤ 4 * |(z i : ℝ)| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |(z i : ℝ)|) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc n1 z = ∑ j, |(z j : ℝ)| := rfl
    _ ≤ ∑ _j : Fin 4, |(z i : ℝ)| := Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
    _ = 4 * |(z i : ℝ)| := by simp

lemma n1_sub_le_dist (z x : Z4) : n1 (z - x) ≤ 4 * dist (lpt z) (lpt x) := by
  obtain ⟨i, hi⟩ := n1_le_four_abs (z - x)
  have h := abs_sub_le_dist_lpt z x i
  have e : (((z - x) i : ℤ) : ℝ) = (z i : ℝ) - x i := by push_cast [Pi.sub_apply]; ring
  rw [e] at hi
  linarith

/-! ### The distance of a point from a bounded set -/

lemma dist_le_infDist_add_diam {X : Set P} (hne : X.Nonempty) (hb : Bornology.IsBounded X) (p : P) {y : P}
    (hy : y ∈ X) : dist p y ≤ infDist p X + diam X := by
  have : dist p y - diam X ≤ infDist p X := by
    refine (le_infDist hne).2 fun y' hy' => ?_
    have h1 := dist_triangle p y' y
    have h2 := dist_le_diam_of_mem hb hy' hy
    linarith
  linarith

lemma infDist_ge {X : Set P} (hne : X.Nonempty) (hb : Bornology.IsBounded X) (p x₀ : P) :
    dist p x₀ - (infDist x₀ X + diam X) ≤ infDist p X := by
  refine (le_infDist hne).2 fun y hy => ?_
  have h1 := dist_triangle p y x₀
  have h2 := dist_le_infDist_add_diam hne hb x₀ hy
  rw [dist_comm y x₀] at h1
  linarith

/-! ### Cubes -/

lemma mem_cube_iff {q p : P} {s : ℝ} : p ∈ cube q s ↔ ∀ i, |p i - q i| ≤ s := Iff.rfl

lemma cube_mono {q : P} {s s' : ℝ} (h : s ≤ s') : cube q s ⊆ cube q s' := fun _ hp i => (hp i).trans h

/-- A point outside `cube q s` and a point of `cube q s'` have a distance of more than `s - s'`. -/
lemma dist_gt_of_not_mem_cube {q p p' : P} {s s' : ℝ} (hp : p ∉ cube q s) (hp' : p' ∈ cube q s') :
    s - s' < dist p p' := by
  simp only [mem_cube_iff, not_forall, not_le] at hp
  obtain ⟨i, hi⟩ := hp
  have h1 := hp' i
  have h2 := abs_sub_le_dist p p' i
  have h3 : |p i - q i| ≤ |p i - p' i| + |p' i - q i| := by
    have := abs_add_le (p i - p' i) (p' i - q i)
    rwa [show p i - p' i + (p' i - q i) = p i - q i by ring] at this
  linarith

/-! ### Sums of exponentials -/

lemma sum_exp_max (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∑ t ∈ Finset.range n, Real.exp (-c * max ((t : ℝ) - a) 0) ≤ a + 1 + (1 - Real.exp (-c))⁻¹ := by
  classical
  set m := ⌊a⌋₊ + 1
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun t : ℕ => (t : ℝ) ≤ a)]
  have h1 : ∑ t ∈ (Finset.range n).filter (fun t : ℕ => (t : ℝ) ≤ a),
      Real.exp (-c * max ((t : ℝ) - a) 0) ≤ a + 1 := by
    have hsub : (Finset.range n).filter (fun t : ℕ => (t : ℝ) ≤ a) ⊆ Finset.range (⌊a⌋₊ + 1) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor ht.2
    calc _ ≤ ∑ _t ∈ (Finset.range n).filter (fun t : ℕ => (t : ℝ) ≤ a), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => by
            rw [Real.exp_le_one_iff]; nlinarith [le_max_right ((t : ℝ) - a) 0]
      _ = ((Finset.range n).filter (fun t : ℕ => (t : ℝ) ≤ a)).card := by simp
      _ ≤ (Finset.range (⌊a⌋₊ + 1)).card := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊a⌋₊ + 1 := by simp
      _ ≤ a + 1 := by linarith [Nat.floor_le ha]
  have h2 : ∑ t ∈ (Finset.range n).filter (fun t : ℕ => ¬ (t : ℝ) ≤ a),
      Real.exp (-c * max ((t : ℝ) - a) 0) ≤ (1 - Real.exp (-c))⁻¹ := by
    have hm : ∀ t ∈ (Finset.range n).filter (fun t : ℕ => ¬ (t : ℝ) ≤ a), m ≤ t := by
      intro t ht
      rw [Finset.mem_filter, not_le] at ht
      exact Nat.floor_lt ha |>.2 ht.2
    calc _ ≤ ∑ t ∈ (Finset.range n).filter (fun t : ℕ => ¬ (t : ℝ) ≤ a), Real.exp (-c) ^ (t - m) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have htm := hm t ht
          have hcast : ((t - m : ℕ) : ℝ) = t - m := by rw [Nat.cast_sub htm]
          rw [hcast]
          have hma : a < (m : ℝ) := by
            simp only [m, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one a
          have : (t : ℝ) - m ≤ max ((t : ℝ) - a) 0 := (by linarith : (t : ℝ) - m ≤ t - a).trans (le_max_left _ _)
          nlinarith
      _ = ∑ j ∈ ((Finset.range n).filter (fun t : ℕ => ¬ (t : ℝ) ≤ a)).image (fun t => t - m),
            Real.exp (-c) ^ j := by
          rw [Finset.sum_image]
          intro t ht t' ht' he
          have := hm t ht; have := hm t' ht'
          simp only at he; omega
      _ ≤ ∑ j ∈ Finset.range n, Real.exp (-c) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hr0 _
          intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨t, ht, rfl⟩ := hj
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_range]; omega
      _ ≤ (1 - Real.exp (-c))⁻¹ := by
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
          rw [Finset.range_eq_Ico]
          simpa [div_eq_mul_inv] using this
  linarith

/-- The number `S` of `shell_sum`. -/
noncomputable def shellC (κ : ℝ) : ℝ := 64 * (6 * (2 / κ) ^ 3 * Real.exp (κ / 2)) * (4 + (1 - Real.exp (-(κ / 8)))⁻¹)

/-- The sum over the shells: `Σ_t (2 + t)³e^{-κ max(t/4 - A, 0)} ≤ S(2 + A)⁴`, with `S = shellC κ`. -/
lemma shell_sum {κ : ℝ} (hκ : 0 < κ) : ∃ S > 0, S = shellC κ ∧ ∀ (n : ℕ) {A : ℝ}, 0 ≤ A →
    ∑ t ∈ Finset.range n, (2 + (t : ℝ)) ^ 3 * Real.exp (-κ * max ((t : ℝ) / 4 - A) 0) ≤ S * (2 + A) ^ 4 := by
  set c := κ / 8
  have hc : 0 < c := by positivity
  set K := 64 * (6 * (2 / κ) ^ 3 * Real.exp (κ / 2))
  refine ⟨K * (4 + (1 - Real.exp (-c))⁻¹), ?_, rfl, fun n A hA => ?_⟩
  · have : 0 < (1 - Real.exp (-c))⁻¹ := by
      rw [inv_pos, sub_pos, Real.exp_lt_one_iff]; linarith
    positivity
  have hterm : ∀ t : ℕ, (2 + (t : ℝ)) ^ 3 * Real.exp (-κ * max ((t : ℝ) / 4 - A) 0) ≤
      K * (2 + A) ^ 3 * Real.exp (-c * max ((t : ℝ) - 4 * A) 0) := by
    intro t
    set u := max ((t : ℝ) / 4 - A) 0
    have hu0 : 0 ≤ u := le_max_right _ _
    have hut : (t : ℝ) / 4 - A ≤ u := le_max_left _ _
    have h1 : 2 + (t : ℝ) ≤ 4 * (2 + A) * (1 + u) := by nlinarith
    have h2 : (1 + u) ^ 3 ≤ 6 * (2 / κ) ^ 3 * Real.exp (κ / 2 * (1 + u)) := by
      have := Real.pow_div_factorial_le_exp (κ / 2 * (1 + u)) (by positivity) 3
      rw [div_le_iff₀ (by positivity)] at this
      have e : (κ / 2 * (1 + u)) ^ 3 = (κ / 2) ^ 3 * (1 + u) ^ 3 := by ring
      rw [e] at this
      have hk : 0 < (κ / 2) ^ 3 := by positivity
      have e2 : 6 * (2 / κ) ^ 3 * Real.exp (κ / 2 * (1 + u)) =
          Real.exp (κ / 2 * (1 + u)) * ↑(Nat.factorial 3) / (κ / 2) ^ 3 := by
        simp [Nat.factorial]; field_simp
      rw [e2, le_div_iff₀ hk]; linarith
    have h3 : max ((t : ℝ) - 4 * A) 0 = 4 * u := by
      simp only [u]
      rw [show (t : ℝ) - 4 * A = 4 * ((t : ℝ) / 4 - A) by ring]
      rcases le_total ((t : ℝ) / 4 - A) 0 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]
    rw [h3]
    have e1 : Real.exp (κ / 2 * (1 + u)) * Real.exp (-κ * u) = Real.exp (κ / 2) * Real.exp (-c * (4 * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [c]; ring
    calc (2 + (t : ℝ)) ^ 3 * Real.exp (-κ * u) ≤ (4 * (2 + A) * (1 + u)) ^ 3 * Real.exp (-κ * u) := by
          gcongr
      _ = 64 * (2 + A) ^ 3 * ((1 + u) ^ 3 * Real.exp (-κ * u)) := by ring
      _ ≤ 64 * (2 + A) ^ 3 * (6 * (2 / κ) ^ 3 * Real.exp (κ / 2 * (1 + u)) * Real.exp (-κ * u)) := by
          gcongr
      _ = 64 * (2 + A) ^ 3 * (6 * (2 / κ) ^ 3 * (Real.exp (κ / 2 * (1 + u)) * Real.exp (-κ * u))) := by ring
      _ = K * (2 + A) ^ 3 * Real.exp (-c * (4 * u)) := by rw [e1]; simp only [K]; ring
  have hs := sum_exp_max n (a := 4 * A) (c := c) (by linarith) hc
  have hinv : 0 ≤ (1 - Real.exp (-c))⁻¹ := by
    rw [inv_nonneg, sub_nonneg, Real.exp_le_one_iff]; linarith
  have hK : 0 ≤ K := by positivity
  calc _ ≤ ∑ t ∈ Finset.range n, K * (2 + A) ^ 3 * Real.exp (-c * max ((t : ℝ) - 4 * A) 0) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = K * (2 + A) ^ 3 * ∑ t ∈ Finset.range n, Real.exp (-c * max ((t : ℝ) - 4 * A) 0) := by
        rw [Finset.mul_sum]
    _ ≤ K * (2 + A) ^ 3 * (4 * A + 1 + (1 - Real.exp (-c))⁻¹) := by gcongr
    _ ≤ K * (2 + A) ^ 3 * ((2 + A) * (4 + (1 - Real.exp (-c))⁻¹)) := by
        gcongr
        nlinarith
    _ = K * (4 + (1 - Real.exp (-c))⁻¹) * (2 + A) ^ 4 := by ring

/-- `(4 + d)¹²e^{-(δ/4)d} ≤ C e^{-(δ/8)d}`. -/
lemma pow_exp_le {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 ≤ d) :
    (4 + d) ^ 12 * Real.exp (-(δ / 4) * d) ≤
      (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 2) * Real.exp (-(δ / 8) * d) := by
  have h := Real.pow_div_factorial_le_exp (δ / 8 * (4 + d)) (by positivity) 12
  rw [div_le_iff₀ (by positivity)] at h
  have e : (δ / 8 * (4 + d)) ^ 12 = (δ / 8) ^ 12 * (4 + d) ^ 12 := by ring
  rw [e] at h
  have hk : 0 < (δ / 8) ^ 12 := by positivity
  have h' : (4 + d) ^ 12 ≤ (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 8 * (4 + d)) := by
    have e2 : (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 8 * (4 + d)) =
        Real.exp (δ / 8 * (4 + d)) * (Nat.factorial 12 : ℝ) / (δ / 8) ^ 12 := by
      field_simp
    rw [e2, le_div_iff₀ hk]; linarith
  have e3 : Real.exp (δ / 8 * (4 + d)) * Real.exp (-(δ / 4) * d) = Real.exp (δ / 2) * Real.exp (-(δ / 8) * d) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (4 + d) ^ 12 * Real.exp (-(δ / 4) * d) ≤
        (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * Real.exp (δ / 8 * (4 + d)) * Real.exp (-(δ / 4) * d) := by
        gcongr
    _ = (Nat.factorial 12 : ℝ) * (8 / δ) ^ 12 * (Real.exp (δ / 8 * (4 + d)) * Real.exp (-(δ / 4) * d)) := by
        ring
    _ = _ := by rw [e3]; ring

/-- A product of sums with one small factor: `Π(f_i + f'_iw) ≤ (1 - w)Πf_i + wΠ(f_i + f'_i)` for `0 ≤ w ≤ 1`. -/
lemma prod_add_mul_le' : ∀ (k : ℕ) (f f' : Fin k → ℝ) {w : ℝ}, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ f' i) → 0 ≤ w →
    w ≤ 1 → ∏ i, (f i + f' i * w) ≤ (1 - w) * ∏ i, f i + w * ∏ i, (f i + f' i)
  | 0, f, f', w, _, _, _, _ => by simp
  | k + 1, f, f', w, hf, hf', hw0, hw1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ih := prod_add_mul_le' k (fun i => f i.succ) (fun i => f' i.succ) (fun i => hf _) (fun i => hf' _) hw0
      hw1
    set Q := ∏ i : Fin k, f i.succ
    set P := ∏ i : Fin k, (f i.succ + f' i.succ)
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i _ => hf _
    have hQP : Q ≤ P := Finset.prod_le_prod₀ (fun i _ => hf _) fun i _ => by linarith [hf' i.succ]
    have h0 := hf 0
    have h0' := hf' 0
    have hA : 0 ≤ f 0 + f' 0 * w := by positivity
    calc (f 0 + f' 0 * w) * ∏ i : Fin k, (f i.succ + f' i.succ * w)
        ≤ (f 0 + f' 0 * w) * ((1 - w) * Q + w * P) := mul_le_mul_of_nonneg_left ih hA
      _ = (1 - w) * (f 0 * Q) + w * ((f 0 + f' 0) * P) - w * f' 0 * (1 - w) * (P - Q) := by ring
      _ ≤ (1 - w) * (f 0 * Q) + w * ((f 0 + f' 0) * P) := by
          have : 0 ≤ w * f' 0 * (1 - w) * (P - Q) := by
            have : 0 ≤ 1 - w := by linarith
            have : 0 ≤ P - Q := by linarith
            positivity
          linarith

/-- `Π(f_i + f'_iw) ≤ Πf_i + wΠ(f_i + f'_i)` for `0 ≤ w ≤ 1`. -/
lemma prod_add_mul_le (k : ℕ) (f f' : Fin k → ℝ) {w : ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : ∏ i, (f i + f' i * w) ≤ ∏ i, f i + w * ∏ i, (f i + f' i) := by
  have h := prod_add_mul_le' k f f' hf hf' hw0 hw1
  have : 0 ≤ w * ∏ i, f i := mul_nonneg hw0 (Finset.prod_nonneg fun i _ => hf i)
  nlinarith

end RetainedNear
end CoreLean

end
