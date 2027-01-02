module

public import CoreLean.WilsonLoop.Core.SiteCutoff

/-!
# A cut-off function at a site with bounds of three differences

The change of gauge at an anchor of a relic region interpolates between its value at the anchor and `1`. The Hölder bound of the first differences of its form needs a cut-off function with bounds of the differences up to the third order: a threefold mean over cubes, where
the twofold mean is `siteCutoff`.

## Main definitions

* `IsPointCutoff`: a cut-off function in the unit `a_m` which equals `1` at a site and vanishes beyond a quarter of the unit.

## Main statements

* `exists_isPointCutoff`: it exists if the unit has at least `16` sites.

## References

* Core, `lem:twist-interpolation`, for two differences. The third difference is an own addition.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Finset

/-- **A cut-off function at the site `y` in the unit `a_m`**: it equals `1` at `y`, it vanishes at the sites farther than a quarter of the unit, and its differences up to the third order are at most `κ` in the unit. -/
structure IsPointCutoff (S : Scales) (m : ℕ) (κ : ℝ) (y : Site S.size) (φ : Site S.size → ℝ) : Prop extends IsUnitCutoff S m κ φ where
  eq_one_self : φ y = 1
  eq_zero : ∀ x : Site S.size, S.L ^ m < 4 * dinf x y → φ x = 0
  third_diff_le : ∀ (x : Site S.size) (μ ν ι : Fin 4), ((S.L : ℝ) ^ m) ^ 3 *
    |((φ (x + unit _ ι + unit _ μ + unit _ ν) - φ (x + unit _ ι + unit _ μ)) - (φ (x + unit _ ι + unit _ ν) - φ (x + unit _ ι))) -
      ((φ (x + unit _ μ + unit _ ν) - φ (x + unit _ μ)) - (φ (x + unit _ ν) - φ x))| ≤ κ

/-- A translation of the mean over cubes of side `k` in the coordinate directions moves a site by less than `k`. -/
theorem dinf_add_translationShifts_unit_le {n : ℕ} [NeZero n] {k : ℕ} {v : Site n} (hv : v ∈ translationShifts k ((List.finRange 4).map (unit n))) (x : Site n) : dinf x (x + v) ≤ k - 1 := by
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, translationShifts, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv
  obtain ⟨a₀, h₀, _, ⟨a₁, h₁, _, ⟨a₂, h₂, _, ⟨a₃, h₃, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  refine Finset.sup_le fun ν _ ↦ ?_
  have key (a : ℕ) (ha : a < k) : cd (-(a : ZMod n)) ≤ k - 1 := by
    rw [cd_neg]
    have h : cd (((a : ℤ) : ZMod n)) ≤ (a : ℤ).natAbs := cd_intCast_le (N := n) (a : ℤ)
    push_cast at h
    exact h.trans (by omega)
  rw [Pi.add_apply, sub_add_cancel_left]
  fin_cases ν
  · simpa [unit] using key a₀ h₀
  · simpa [unit] using key a₁ h₁
  · simpa [unit] using key a₂ h₂
  · simpa [unit] using key a₃ h₃

/-- **The cut-off function at a site exists**, with an absolute constant. -/
theorem exists_isPointCutoff (S : Scales) {m : ℕ} (hm : 16 ≤ S.L ^ m) (y : Site S.size) : ∃ φ : Site S.size → ℝ, IsPointCutoff S m (2 ^ 17) y φ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = S.L ^ m / 16 := ⟨_, rfl⟩
  have hk₀ : k ≠ 0 := by omega
  have hkL : S.L ^ m ≤ 32 * k := by omega
  have hk₁ : 16 * k ≤ S.L ^ m := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
  -- the unit against the side of the cubes
  have hq : (S.L : ℝ) ^ m * (k : ℝ)⁻¹ ≤ 32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hkR]
    exact_mod_cast hkL
  have hq₀ : 0 ≤ (S.L : ℝ) ^ m * (k : ℝ)⁻¹ := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : Site S.size → ℝ, θ = siteCutoff {y} k k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : List (Site S.size), l = (List.finRange 4).map (unit S.size) := ⟨_, rfl⟩
  have hmem (μ : Fin 4) : unit S.size μ ∈ l := hl ▸ List.mem_map_of_mem (List.mem_finRange μ)
  have hshift {v : Site S.size} (hv : v ∈ translationShifts k l) (x : Site S.size) : dinf x (x + v) ≤ k - 1 := dinf_add_translationShifts_unit_le (hl ▸ hv) x
  obtain ⟨φ, hφ⟩ : ∃ φ : Site S.size → ℝ, φ = translationMean k l θ := ⟨_, rfl⟩
  -- the differences of the mean are the means of the differences
  have h₁ (x v : Site S.size) : φ (x + v) - φ x = translationMean k l (fun z ↦ θ (z + v) - θ z) x := by
    rw [translationMean_sub, translationMean_comp_add, hφ]
  have h₂ (x : Site S.size) (μ ν : Fin 4) : (φ (x + unit _ μ + unit _ ν) - φ (x + unit _ μ)) - (φ (x + unit _ ν) - φ x) =
      translationMean k l (fun z ↦ (θ (z + unit _ μ + unit _ ν) - θ (z + unit _ μ)) - (θ (z + unit _ ν) - θ z)) x := by
    rw [h₁, h₁, ← translationMean_comp_add, ← translationMean_sub]
  have hD₂ (x : Site S.size) (μ ν : Fin 4) : |(θ (x + unit _ μ + unit _ ν) - θ (x + unit _ μ)) - (θ (x + unit _ ν) - θ x)| ≤ 2 * ((k : ℝ)⁻¹) ^ 2 := by
    rw [hθ]
    exact abs_siteCutoff_second_diff_le hk₀ x μ ν
  refine ⟨φ, ⟨⟨fun x ↦ ?_, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩, ?_, fun x hx ↦ ?_, fun x μ ν ι ↦ ?_⟩⟩
  · rw [hφ]
    exact translationMean_mem_Icc hk₀ fun v _ ↦ by rw [hθ]; exact siteCutoff_mem_Icc hk₀ _
  · rw [h₁]
    have h : |translationMean k l (fun z ↦ θ (z + unit _ μ) - θ z) x| ≤ (k : ℝ)⁻¹ := abs_translationMean_le hk₀ (fun z ↦ by rw [hθ]; exact abs_siteCutoff_add_sub_le hk₀ z μ) x
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans hq).trans (by norm_num)
  · rw [h₂]
    have h : |translationMean k l (fun z ↦ (θ (z + unit _ μ + unit _ ν) - θ (z + unit _ μ)) - (θ (z + unit _ ν) - θ z)) x| ≤ 2 * ((k : ℝ)⁻¹) ^ 2 := abs_translationMean_le hk₀ (fun z ↦ hD₂ z μ ν) x
    calc ((S.L : ℝ) ^ m) ^ 2 * _ ≤ ((S.L : ℝ) ^ m) ^ 2 * (2 * ((k : ℝ)⁻¹) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * ((S.L : ℝ) ^ m * (k : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ 2 * 32 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq 2) (by norm_num)
      _ ≤ 2 ^ 17 := by norm_num
  · rw [hφ]
    refine translationMean_eq_of_forall hk₀ fun v hv ↦ ?_
    rw [hθ]
    refine siteCutoff_eq_one hk₀ (mem_siteNbhd.2 ⟨y, Finset.mem_singleton_self y, ?_⟩)
    rw [Blocks.dinf_comm]
    exact (hshift hv y).trans (Nat.sub_le k 1)
  · rw [hφ]
    refine translationMean_eq_of_forall hk₀ fun v hv ↦ ?_
    rw [hθ]
    refine siteCutoff_eq_zero hk₀ fun h ↦ ?_
    obtain ⟨y', hy', hxy⟩ := mem_siteNbhd.1 h
    rw [Finset.mem_singleton.1 hy'] at hxy
    have h₃ : dinf x y ≤ dinf x (x + v) + dinf (x + v) y := dinf_triangle x (x + v) y
    have h₄ : dinf x (x + v) ≤ k - 1 := hshift hv x
    omega
  · rw [h₂ (x + unit _ ι) μ ν, h₂ x μ ν]
    have h : |translationMean k l (fun z ↦ (θ (z + unit _ μ + unit _ ν) - θ (z + unit _ μ)) - (θ (z + unit _ ν) - θ z)) (x + unit _ ι) -
        translationMean k l (fun z ↦ (θ (z + unit _ μ + unit _ ν) - θ (z + unit _ μ)) - (θ (z + unit _ ν) - θ z)) x| ≤ (k : ℝ)⁻¹ * (4 * ((k : ℝ)⁻¹) ^ 2) :=
      abs_translationMean_add_sub_le hk₀ (fun z z' ↦ (abs_sub _ _).trans (by linarith only [hD₂ z μ ν, hD₂ z' μ ν])) (.inl (hmem ι)) x
    calc ((S.L : ℝ) ^ m) ^ 3 * _ ≤ ((S.L : ℝ) ^ m) ^ 3 * ((k : ℝ)⁻¹ * (4 * ((k : ℝ)⁻¹) ^ 2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * ((S.L : ℝ) ^ m * (k : ℝ)⁻¹) ^ 3 := by ring
      _ ≤ 4 * 32 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq 3) (by norm_num)
      _ ≤ 2 ^ 17 := by norm_num

end CoreLean.WilsonLoop

end
