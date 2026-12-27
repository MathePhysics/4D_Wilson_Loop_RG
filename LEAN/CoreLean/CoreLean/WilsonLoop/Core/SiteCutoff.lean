module

public import CoreLean.LipSteps
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.ForMathlib.Dynamics.BirkhoffSum.TranslationMean

/-!
# Cut-off functions on the sites with bounds of two differences

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:second-configuration`, "The
transformation, the field, and the function"): the function `θ_∂` which equals one near the hole
`𝒲` and vanishes farther from it, with bounds of its first and second differences in the unit `a_h`.
It is a twofold mean, over cubes of side `m`, of the indicator function of a neighbourhood of `𝒲`,
"each mean giving a difference" a factor of the order `1 / m`.

## Main definitions

* `siteCutoff A r m`: the twofold mean over cubes of side `m` of the indicator function of the sites
  within the distance `r + m` of the set `A` of sites.
* `IsHoleCutoff`: the properties of `θ_∂`.

## Main statements

* `siteCutoff_mem_Icc`, `siteCutoff_eq_one`, `siteCutoff_eq_zero`: the values are in `[0, 1]`, and
  equal one within `r` of `A` and zero beyond `r + 2m`.
* `abs_siteCutoff_add_sub_le`, `abs_siteCutoff_second_diff_le`: the differences are at most `1 / m`,
  and the second differences at most `2 / m²`.
* `exists_isHoleCutoff`: `θ_∂` exists.
* `IsHoleCutoff.abs_sub_le`, `IsHoleCutoff.abs_diff_sub_diff_le`: `θ_∂` and its differences are
  Lipschitz continuous in the unit `a_h`.

## Implementation notes

The Core takes the mean over centred cubes twice.  Here the first mean is over the cubes
`x + {0, …, m - 1}⁴` and the second over `x - {0, …, m - 1}⁴`, so that the two together are
symmetric, without a condition on the parity of `m`.

## References

* Core, the proof of `prop:second-configuration`, before `eq:second-objects`, and the paragraph
  after `def:chain-entries` (the functions `χ_i`).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {n : ℕ} [NeZero n]

/-! ### The twofold mean of an indicator function -/

/-- The coordinate directions and their opposites. -/
def signedUnits (n : ℕ) : List (Site n) :=
  (List.finRange 4).map (unit n) ++ (List.finRange 4).map fun μ ↦ -unit n μ

omit [NeZero n] in
theorem neg_unit_mem_signedUnits (μ : Fin 4) : -unit n μ ∈ signedUnits n :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange μ))

/-- A translation of the twofold mean over cubes of side `m` moves a site by less than `m`. -/
theorem dinf_add_translationShifts_le {m : ℕ} {v : Site n}
    (hv : v ∈ translationShifts m (signedUnits n)) (x : Site n) : dinf x (x + v) ≤ m - 1 := by
  simp only [signedUnits, List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
    List.cons_append, List.nil_append, translationShifts, Set.mem_ofPred_eq,
    Set.mem_singleton_iff] at hv
  obtain ⟨a₀, h₀, _, ⟨a₁, h₁, _, ⟨a₂, h₂, _, ⟨a₃, h₃, _, ⟨b₀, k₀, _, ⟨b₁, k₁, _, ⟨b₂, k₂, _,
    ⟨b₃, k₃, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  refine Finset.sup_le fun ν _ ↦ ?_
  have key (a b : ℕ) (ha : a < m) (hb : b < m) :
      cd (-((a : ZMod n) - (b : ZMod n))) ≤ m - 1 := by
    rw [cd_neg]
    have := cd_intCast_le (N := n) ((a : ℤ) - b)
    push_cast at this
    exact this.trans (by omega)
  rw [Pi.add_apply, sub_add_cancel_left]
  fin_cases ν
  · simpa [unit, sub_eq_add_neg] using key a₀ b₀ h₀ k₀
  · simpa [unit, sub_eq_add_neg] using key a₁ b₁ h₁ k₁
  · simpa [unit, sub_eq_add_neg] using key a₂ b₂ h₂ k₂
  · simpa [unit, sub_eq_add_neg] using key a₃ b₃ h₃ k₃

/-- **The twofold mean, over cubes of side `m`, of the indicator function of the sites within the
distance `r + m` of `A`** (Core, the proof of `prop:second-configuration`). -/
def siteCutoff (A : Finset (Site n)) (r m : ℕ) : Site n → ℝ :=
  translationMean m (signedUnits n) (Set.indicator (siteNbhd A (r + m)) 1)

variable {A : Finset (Site n)} {r m : ℕ}

omit [NeZero n] in
private theorem indicator_mem_Icc (s : Set (Site n)) (x : Site n) :
    s.indicator (1 : Site n → ℝ) x ∈ Set.Icc 0 1 := by
  by_cases h : x ∈ s <;> simp [h]

omit [NeZero n] in
private theorem abs_indicator_sub_le (s : Set (Site n)) (x y : Site n) :
    |s.indicator (1 : Site n → ℝ) x - s.indicator (1 : Site n → ℝ) y| ≤ 1 := by
  by_cases h : x ∈ s <;> by_cases h' : y ∈ s <;> simp [h, h']

theorem siteCutoff_mem_Icc (hm : m ≠ 0) (x : Site n) : siteCutoff A r m x ∈ Set.Icc 0 1 :=
  translationMean_mem_Icc hm fun _ _ ↦ indicator_mem_Icc _ _

/-- The cut-off equals one within the distance `r` of `A`. -/
theorem siteCutoff_eq_one (hm : m ≠ 0) {x : Site n} (hx : x ∈ siteNbhd A r) :
    siteCutoff A r m x = 1 := by
  refine translationMean_eq_of_forall hm fun v hv ↦ Set.indicator_of_mem ?_ _
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have := dinf_add_translationShifts_le hv x
  exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle _ x _).trans (by rw [Blocks.dinf_comm]; omega)⟩

/-- The cut-off vanishes beyond the distance `r + 2m` from `A`. -/
theorem siteCutoff_eq_zero (hm : m ≠ 0) {x : Site n} (hx : x ∉ siteNbhd A (r + 2 * m)) :
    siteCutoff A r m x = 0 := by
  refine translationMean_eq_of_forall hm fun v hv ↦ Set.indicator_of_notMem (fun h ↦ hx ?_) _
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h
  have := dinf_add_translationShifts_le hv x
  exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle _ (x + v) _).trans (by omega)⟩

/-- **The differences of the cut-off** are at most `1 / m`. -/
theorem abs_siteCutoff_add_sub_le (hm : m ≠ 0) (x : Site n) (μ : Fin 4) :
    |siteCutoff A r m (x + unit n μ) - siteCutoff A r m x| ≤ (m : ℝ)⁻¹ := by
  simpa only [mul_one] using! abs_translationMean_add_sub_le hm (abs_indicator_sub_le _)
    (.inr (neg_unit_mem_signedUnits μ)) x

/-- **The second differences of the cut-off** are at most `2 / m²`. -/
theorem abs_siteCutoff_second_diff_le (hm : m ≠ 0) (x : Site n) (μ ν : Fin 4) :
    |(siteCutoff A r m (x + unit n μ + unit n ν) - siteCutoff A r m (x + unit n μ)) -
        (siteCutoff A r m (x + unit n ν) - siteCutoff A r m x)| ≤ 2 * ((m : ℝ)⁻¹) ^ 2 := by
  have hμ : unit n μ ∈ (List.finRange 4).map (unit n) := List.mem_map_of_mem (List.mem_finRange μ)
  refine (abs_translationMean_second_diff_le hm (abs_indicator_sub_le _) (.inl rfl)
    (List.perm_cons_erase (List.mem_append_left _ hμ)) (.inr ?_) x).trans_eq (by ring)
  rw [List.erase_append_left _ hμ]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange ν))

/-! ### The function `θ_∂` -/

/-- **The function `θ_∂` for a hole `𝒲`** (Core, `prop:second-configuration`(iv)), with the block
size `M_c = L^{eMc}`: it has its values in `[0, 1]`, equals one within the distance `6M_c a_h` of
`𝒲`, vanishes beyond the distance `8M_c a_h`, and `a_h‖∂θ_∂‖_∞ ≤ 1` and `a_h²‖∂∂θ_∂‖_∞ ≤ 1`. -/
structure IsHoleCutoff (S : Scales) (eMc h : ℕ) (W : Finset (Site S.size))
    (θ : Site S.size → ℝ) : Prop where
  mem_Icc : ∀ x, θ x ∈ Set.Icc 0 1
  eq_one : ∀ x ∈ siteNbhd W (6 * S.L ^ eMc * S.L ^ h), θ x = 1
  eq_zero : ∀ x ∉ siteNbhd W (8 * S.L ^ eMc * S.L ^ h), θ x = 0
  diff_le : ∀ x μ, (S.L : ℝ) ^ h * |θ (x + unit _ μ) - θ x| ≤ 1
  second_diff_le : ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
    |(θ (x + unit _ μ + unit _ ν) - θ (x + unit _ μ)) - (θ (x + unit _ ν) - θ x)| ≤ 1

variable {S : Scales} {eMc h : ℕ} {W : Finset (Site S.size)} {θ : Site S.size → ℝ}

/-- **The function `θ_∂` exists** (Core, the proof of `prop:second-configuration`, before
`eq:second-objects`): the twofold mean, over cubes of side `M_c a_h`, of the indicator function of
the sites within `7M_c a_h` of `𝒲`. -/
theorem exists_isHoleCutoff (S : Scales) (h : ℕ) (W : Finset (Site S.size)) (he : 1 ≤ eMc) :
    ∃ θ, IsHoleCutoff S eMc h W θ := by
  have hL : 1 < S.L := S.one_lt_L
  have hm : S.L ^ eMc * S.L ^ h ≠ 0 := by positivity
  have hMc : (2 : ℝ) ≤ (S.L : ℝ) ^ eMc := by
    exact_mod_cast (Nat.succ_le_of_lt hL).trans (Nat.le_self_pow (by omega) _)
  have hh : (0 : ℝ) < (S.L : ℝ) ^ h := by positivity
  refine ⟨siteCutoff W (6 * S.L ^ eMc * S.L ^ h) (S.L ^ eMc * S.L ^ h), siteCutoff_mem_Icc hm,
    fun x hx ↦ siteCutoff_eq_one hm hx, fun x hx ↦ siteCutoff_eq_zero hm ?_, fun x μ ↦ ?_,
    fun x μ ν ↦ ?_⟩
  · rwa [show 6 * S.L ^ eMc * S.L ^ h + 2 * (S.L ^ eMc * S.L ^ h) = 8 * S.L ^ eMc * S.L ^ h by
      ring]
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le hm x μ) hh.le).trans ?_
    push_cast
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hh.ne', mul_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_second_diff_le hm x μ ν)
      (sq_nonneg _)).trans ?_
    push_cast
    have h₁ : ((S.L : ℝ) ^ eMc)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hMc
    have h₂ : 0 ≤ ((S.L : ℝ) ^ eMc)⁻¹ := by positivity
    calc _ = 2 * (((S.L : ℝ) ^ eMc)⁻¹) ^ 2 * ((S.L : ℝ) ^ h * ((S.L : ℝ) ^ h)⁻¹) ^ 2 := by ring
      _ ≤ 1 := by
        rw [mul_inv_cancel₀ hh.ne']
        nlinarith

namespace IsHoleCutoff

/-- **`θ_∂` is Lipschitz continuous in the unit `a_h`**: `|θ(x) - θ(z)| ≤ |x - z|₁ / a_h`. -/
theorem abs_sub_le (H : IsHoleCutoff S eMc h W θ) (x z : Site S.size) :
    |θ x - θ z| ≤ (d1 x z : ℝ) / (S.L : ℝ) ^ h := by
  have hh : (0 : ℝ) < (S.L : ℝ) ^ h := by have := S.one_lt_L; positivity
  rw [div_eq_inv_mul]
  exact LipSteps.lip_of_steps θ (fun y μ ↦ by
    rw [← one_div, le_div_iff₀' hh]
    exact H.diff_le y μ) x z

/-- **The differences of `θ_∂` are Lipschitz continuous in the unit `a_h`**. -/
theorem abs_diff_sub_diff_le (H : IsHoleCutoff S eMc h W θ) (x z : Site S.size) (ν : Fin 4) :
    |(θ (x + unit _ ν) - θ x) - (θ (z + unit _ ν) - θ z)| ≤
      (d1 x z : ℝ) / ((S.L : ℝ) ^ h) ^ 2 := by
  have hh : (0 : ℝ) < ((S.L : ℝ) ^ h) ^ 2 := by have := S.one_lt_L; positivity
  rw [div_eq_inv_mul]
  exact LipSteps.lip_of_steps (fun y ↦ θ (y + unit _ ν) - θ y) (fun y μ ↦ by
    rw [← one_div, le_div_iff₀' hh]
    exact H.second_diff_le y μ ν) x z

end IsHoleCutoff

end CoreLean.WilsonLoop

end
