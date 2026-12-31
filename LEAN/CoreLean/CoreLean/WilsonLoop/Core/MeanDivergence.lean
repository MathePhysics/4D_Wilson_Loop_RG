module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import CoreLean.WilsonLoop.Core.TensorDivergence

/-!
# Differences of local means on the cover

## Main statements

* `exists_sum_smul_sub_sum_smul_eq_sum_Icc` gives, for two weights of equal mass on a
  rectangle, a single collection of bounded edge weights valid for every test function.
* `exists_sum_smul_sub_sum_smul_eq_sum_smul_sub` is the case of a cube around a point.

## Implementation notes

Each coordinate segment is oriented by a sign and uses each positive edge at
most once. The bound therefore uses total variation, independently of path length.

## References

Supplement `lem:two-lattice-products` (the two means and the differences), `eq:tensor-form`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

local notation "Λ" => (Fin 4 → ℤ)

private theorem exists_forward_segment (V : Type*) [AddCommGroup V] [Module ℝ V]
    {l u x y : Λ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (i : Fin 4)
    (he : ∀ j, j ≠ i → x j = y j) (hi : x i ≤ y i) :
    ∃ a : Λ → ℝ, (∀ z, |a z| ≤ 1) ∧ ∀ φ : Λ → V,
      φ y - φ x = ∑ z ∈ Icc l u, a z • (φ (z + e4 i) - φ z) := by
  let d := (y i - x i).toNat
  let f (k : ℕ) := x + k • e4 i
  have fi (k : ℕ) : f k i = x i + k := by simp [f, e4]
  have fj (k : ℕ) (j : Fin 4) (h : j ≠ i) : f k j = x j := by
    simp [f, e4, Pi.single_eq_of_ne h]
  have fd : f d = y := by
    funext j
    by_cases h : j = i
    · subst j
      rw [fi]
      unfold d
      omega
    · exact (fj d j h).trans (he j h)
  have sub : (range d).image f ⊆ Icc l u := by
    rintro _ hz
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
    have hk' := mem_range.1 hk
    rw [mem_Icc] at hx hy ⊢
    refine ⟨hx.1.trans fun j ↦ ?_, le_trans (b := y) (fun j ↦ ?_) hy.2⟩
    · by_cases h : j = i
      · subst j
        rw [fi]
        exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      · exact (fj k j h).ge
    · by_cases h : j = i
      · subst j
        rw [fi]
        have eq := congrFun fd i
        rw [fi] at eq
        exact (add_le_add_right (Int.ofNat_le.mpr hk'.le) (x i)).trans_eq eq
      · exact ((fj k j h).trans (he j h)).le
  refine ⟨fun z ↦ if z ∈ (range d).image f then 1 else 0, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ (range d).image f <;> simp only [hz, ↓reduceIte, abs_one, abs_zero,
      le_refl, zero_le_one]
  intro φ
  simp only [ite_smul, one_smul, zero_smul, sum_ite_mem, inter_eq_right.mpr sub]
  rw [sum_image]
  · have step (k : ℕ) : f k + e4 i = f (k + 1) := by
      simp only [f, add_smul, one_smul, add_assoc]
    simp_rw [step]
    rw [sum_range_sub (fun k ↦ φ (f k)), fd]
    simp [f]
  · intro a _ b _ hab
    have eq := congrFun hab i
    rw [fi, fi] at eq
    omega

private theorem exists_coordinate_path (V : Type*) [AddCommGroup V] [Module ℝ V]
    {l u x y : Λ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    ∃ a : Λ → Fin 4 → ℝ, (∀ z i, |a z i| ≤ 1) ∧ ∀ φ : Λ → V,
      φ y - φ x = ∑ z ∈ Icc l u, ∑ i, a z i • (φ (z + e4 i) - φ z) := by
  let c (k : ℕ) : Λ := fun j ↦ if j.val < k then y j else x j
  have hc (k : ℕ) : c k ∈ Icc l u := by
    rw [mem_Icc] at hx hy ⊢
    constructor <;> intro j <;> unfold c <;> split
    exacts [hy.1 j, hx.1 j, hy.2 j, hx.2 j]
  have seg (i : Fin 4) : ∃ a : Λ → ℝ, (∀ z, |a z| ≤ 1) ∧ ∀ φ : Λ → V,
      φ (c (i.val + 1)) - φ (c i.val) =
        ∑ z ∈ Icc l u, a z • (φ (z + e4 i) - φ z) := by
    have he (j : Fin 4) (hj : j ≠ i) : c i.val j = c (i.val + 1) j := by
      unfold c
      split_ifs <;> first | rfl | omega
    rcases le_total (c i.val i) (c (i.val + 1) i) with hi | hi
    · exact exists_forward_segment V (hc _) (hc _) i he hi
    obtain ⟨a, ha, h⟩ := exists_forward_segment V (hc _) (hc _) i
      (fun j hj ↦ (he j hj).symm) hi
    refine ⟨fun z ↦ -a z, fun z ↦ by rw [abs_neg]; exact ha z, fun φ ↦ ?_⟩
    simp only [neg_smul, sum_neg_distrib, ← h φ, neg_sub]
  choose a ha h using seg
  refine ⟨fun z i ↦ a i z, fun z i ↦ ha i z, fun φ ↦ ?_⟩
  rw [sum_comm, sum_congr rfl (fun i _ ↦ (h i φ).symm),
    Fin.sum_univ_eq_sum_range (fun k ↦ φ (c (k + 1)) - φ (c k)),
    sum_range_sub (fun k ↦ φ (c k))]
  have h₄ : c 4 = y := funext fun j ↦ by simp [c, j.isLt]
  have h₀ : c 0 = x := funext fun j ↦ by simp [c]
  rw [h₄, h₀]

private theorem exists_mean_path (V : Type*) [AddCommGroup V] [Module ℝ V]
    {l u y : Λ} (hy : y ∈ Icc l u) (w : Λ →₀ ℝ) (hw : w.support ⊆ Icc l u) :
    ∃ a : Λ → Fin 4 → ℝ, (∀ z i, |a z i| ≤ w.sum fun _ r ↦ |r|) ∧ ∀ φ : Λ → V,
      (w.sum fun c r ↦ r • φ c) - (w.sum fun _ r ↦ r) • φ y =
        ∑ z ∈ Icc l u, ∑ i, a z i • (φ (z + e4 i) - φ z) := by
  choose! a ha h using fun c (hc : c ∈ w.support) ↦ exists_coordinate_path V hy (hw hc)
  refine ⟨fun z i ↦ ∑ c ∈ w.support, w c * a c z i, fun z i ↦ ?_, fun φ ↦ ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha c hc z i)
  · rw [Finsupp.sum, Finsupp.sum, sum_smul, ← sum_sub_distrib, sum_comm (s := Icc l u)]
    simp only [sum_smul, mul_smul]
    simp_rw [sum_comm (s := Icc l u) (t := w.support)]
    rw [sum_comm (s := univ) (t := w.support)]
    refine sum_congr rfl fun c hc ↦ ?_
    rw [← smul_sub, h c hc φ, sum_comm]
    simp only [smul_sum]

/-- **Equal-mass means on a rectangle differ by a sum of first differences**
(Supplement `lem:two-lattice-products`, the two means). The coefficients start in the rectangle,
are bounded by the total variation, and work simultaneously for all test functions with values
in a given real module. The rectangle may be empty or degenerate. -/
theorem exists_sum_smul_sub_sum_smul_eq_sum_Icc (V : Type*) [AddCommGroup V] [Module ℝ V]
    {l u : Λ} (w₁ w₂ : Λ →₀ ℝ) (hw₁ : w₁.support ⊆ Icc l u) (hw₂ : w₂.support ⊆ Icc l u)
    (hsum : (w₁.sum fun _ r ↦ r) = w₂.sum fun _ r ↦ r) :
    ∃ m : Λ → Fin 4 → ℝ,
      (∀ z ρ, m z ρ ≠ 0 → z ∈ Icc l u) ∧
      (∀ z ρ, |m z ρ| ≤ (w₁.sum fun _ r ↦ |r|) + w₂.sum fun _ r ↦ |r|) ∧
      ∀ φ : Λ → V, (w₁.sum fun c r ↦ r • φ c) - (w₂.sum fun c r ↦ r • φ c) =
        ∑ z ∈ Icc l u, ∑ ρ, m z ρ • (φ (z + e4 ρ) - φ z) := by
  rcases (Icc l u).eq_empty_or_nonempty with h₀ | ⟨y, hy⟩
  · rw [h₀, subset_empty, Finsupp.support_eq_empty] at hw₁ hw₂
    exact ⟨0, by simp, by simp [hw₁, hw₂], by simp [hw₁, hw₂, h₀]⟩
  obtain ⟨a, ha, ea⟩ := exists_mean_path V hy w₁ hw₁
  obtain ⟨b, hb, eb⟩ := exists_mean_path V hy w₂ hw₂
  refine ⟨fun z i ↦ if z ∈ Icc l u then a z i - b z i else 0, ?_, ?_, ?_⟩
  · intro z i hz
    by_contra h
    simp [h] at hz
  · intro z i
    have h := (abs_sub _ _).trans (add_le_add (ha z i) (hb z i))
    by_cases hz : z ∈ Icc l u
    · simpa only [hz, ↓reduceIte] using h
    · simpa only [hz, ↓reduceIte, abs_zero] using (abs_nonneg _).trans h
  · intro φ
    have e := congrArg₂ (· - ·) (ea φ) (eb φ)
    rw [hsum, sub_sub_sub_cancel_right] at e
    refine e.trans ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    simp only [hz, ↓reduceIte, sub_smul, sum_sub_distrib]

/-- Equal-mass local means differ by a sum of first differences
(Supplement `lem:two-lattice-products`). The coefficients work simultaneously for all
test functions with values in any given real module. The spacing here is one. -/
theorem exists_sum_smul_sub_sum_smul_eq_sum_smul_sub (V : Type*) [AddCommGroup V] [Module ℝ V]
    (y : Λ) (R : ℕ) (w₁ w₂ : Λ →₀ ℝ)
    (hw₁ : ∀ c ∈ w₁.support, ∀ i, |c i - y i| ≤ R)
    (hw₂ : ∀ c ∈ w₂.support, ∀ i, |c i - y i| ≤ R)
    (hsum : (w₁.sum fun _ r ↦ r) = w₂.sum fun _ r ↦ r) :
    ∃ m : Λ → Fin 4 → ℝ,
      (∀ z ρ, m z ρ ≠ 0 → ∀ i, |z i - y i| ≤ R) ∧
      (∀ z ρ, |m z ρ| ≤ (w₁.sum fun _ r ↦ |r|) + w₂.sum fun _ r ↦ |r|) ∧
      ∀ φ : Λ → V, (w₁.sum fun c r ↦ r • φ c) - (w₂.sum fun c r ↦ r • φ c) =
        ∑ z ∈ Icc (y - fun _ ↦ (R : ℤ)) (y + fun _ ↦ (R : ℤ)), ∑ ρ,
          m z ρ • (φ (z + e4 ρ) - φ z) := by
  have mem (z : Λ) : z ∈ Icc (y - fun _ ↦ (R : ℤ)) (y + fun _ ↦ (R : ℤ)) ↔
      ∀ i, |z i - y i| ≤ R := by
    simp only [mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, abs_le, ← forall_and]
    exact forall_congr' fun i ↦ by omega
  obtain ⟨m, hm, hb, h⟩ := exists_sum_smul_sub_sum_smul_eq_sum_Icc V w₁ w₂
    (fun c hc ↦ (mem c).2 (hw₁ c hc)) (fun c hc ↦ (mem c).2 (hw₂ c hc)) hsum
  exact ⟨m, fun z ρ hz ↦ (mem z).1 (hm z ρ hz), hb, h⟩

end CoreLean.WilsonLoop
