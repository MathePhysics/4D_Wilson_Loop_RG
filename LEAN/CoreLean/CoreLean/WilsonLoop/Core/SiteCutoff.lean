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
* `IsUnitCutoff`: a cut-off function with bounds of its first and second differences in a unit
  `a_h`.
* `IsSiteCutoff`: a cut-off function between two radii around a set, with the bound of its first and
  second differences in a unit `a_h`, as `θ_♭` of `lem:second-pair-frame`.
* `IsHoleCutoff`: the properties of `θ_∂`.

## Main statements

* `siteCutoff_mem_Icc`, `siteCutoff_eq_one`, `siteCutoff_eq_zero`: the values are in `[0, 1]`, and
  equal one within `r` of `A` and zero beyond `r + 2m`.
* `abs_siteCutoff_add_sub_le`, `abs_siteCutoff_second_diff_le`: the differences are at most `1 / m`,
  and the second differences at most `2 / m²`.
* `exists_isSiteCutoff`: there is a cut-off between two radii which differ by at least `4a_h`.
* `exists_isHoleCutoff`: `θ_∂` exists; `IsHoleCutoff.isSiteCutoff`: it is such a cut-off.
* `IsHoleCutoff.isUnitCutoff`, `IsSiteCutoff.isUnitCutoff`, `IsUnitCutoff.one_sub`: `θ_∂`, `θ_♭` and
  their complements are cut-off functions in the unit `a_h`.
* `IsUnitCutoff.abs_sub_le`, `IsUnitCutoff.abs_diff_sub_diff_le`: a cut-off function and its
  differences are Lipschitz continuous in the unit `a_h`.

## Implementation notes

The Core takes the mean over centred cubes twice.  Here the first mean is over the cubes
`x + {0, …, m - 1}⁴` and the second over `x - {0, …, m - 1}⁴`, so that the two together are
symmetric, without a condition on the parity of `m`.

## References

* Core, the proof of `prop:second-configuration`, before `eq:second-objects`, and the paragraph
  after `def:chain-entries` (the functions `χ_i`); `lem:second-pair-frame` (the function `θ_♭`).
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

/-! ### Cut-off functions in a unit -/

/-- **A cut-off function in the unit `a_h`, with the constant `κ`**: its values are in `[0, 1]`, and
its first and second differences are at most `κ` in the unit `a_h`.  The functions `θ_∂`
(`IsHoleCutoff`) and `θ_♭` (`IsSiteCutoff`) of the Core are such functions, and so are `1 - θ_∂` and
`1 - θ_♭`: this is what the bounds of the product of a field with one of them use. -/
structure IsUnitCutoff (S : Scales) (h : ℕ) (κ : ℝ) (φ : Site S.size → ℝ) : Prop where
  /-- The cut-off takes values in the unit interval. -/
  mem_Icc : ∀ x, φ x ∈ Set.Icc 0 1
  /-- First differences in the unit `a_h` are bounded by `κ`. -/
  diff_le : ∀ x μ, (S.L : ℝ) ^ h * |φ (x + unit _ μ) - φ x| ≤ κ
  /-- Second differences in the unit `a_h` are bounded by `κ`. -/
  second_diff_le : ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
    |(φ (x + unit _ μ + unit _ ν) - φ (x + unit _ μ)) - (φ (x + unit _ ν) - φ x)| ≤ κ

namespace IsUnitCutoff

variable {S : Scales} {h : ℕ} {κ : ℝ} {φ : Site S.size → ℝ}

/-- A bound on the absolute first differences is nonnegative. -/
theorem nonneg (H : IsUnitCutoff S h κ φ) : 0 ≤ κ :=
  (by positivity : (0 : ℝ) ≤ _).trans (H.diff_le 0 0)

/-- With `φ` also `1 - φ` is a cut-off function. -/
theorem one_sub (H : IsUnitCutoff S h κ φ) : IsUnitCutoff S h κ fun x ↦ 1 - φ x where
  mem_Icc x := ⟨sub_nonneg.2 (H.mem_Icc x).2, sub_le_self _ (H.mem_Icc x).1⟩
  diff_le x μ := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact H.diff_le x μ
  second_diff_le x μ ν := by
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, ← abs_neg]
    convert H.second_diff_le x μ ν using 3
    ring

/-- **A cut-off function is Lipschitz continuous in the unit `a_h`**:
`|φ(x) - φ(z)| ≤ κ |x - z|₁ / a_h`. -/
theorem abs_sub_le (H : IsUnitCutoff S h κ φ) (x z : Site S.size) :
    |φ x - φ z| ≤ κ * ((d1 x z : ℝ) / (S.L : ℝ) ^ h) := by
  have hh : (0 : ℝ) < (S.L : ℝ) ^ h := by have := S.one_lt_L; positivity
  rw [mul_div_assoc', mul_div_right_comm]
  exact LipSteps.lip_of_steps φ (fun y μ ↦ (le_div_iff₀' hh).2 (H.diff_le y μ)) x z

/-- **The differences of a cut-off function are Lipschitz continuous in the unit `a_h`**. -/
theorem abs_diff_sub_diff_le (H : IsUnitCutoff S h κ φ) (x z : Site S.size) (ν : Fin 4) :
    |(φ (x + unit _ ν) - φ x) - (φ (z + unit _ ν) - φ z)| ≤
      κ * ((d1 x z : ℝ) / ((S.L : ℝ) ^ h) ^ 2) := by
  have hh : (0 : ℝ) < ((S.L : ℝ) ^ h) ^ 2 := by have := S.one_lt_L; positivity
  rw [mul_div_assoc', mul_div_right_comm]
  exact LipSteps.lip_of_steps (fun y ↦ φ (y + unit _ ν) - φ y)
    (fun y μ ↦ (le_div_iff₀' hh).2 (H.second_diff_le y μ ν)) x z

end IsUnitCutoff

/-! ### Cut-off functions between two radii -/

/-- **A cut-off function between the distances `r₀` and `r₁` from a set `W`, in the unit `a_h`**
(Core, `lem:second-pair-frame`, the function `θ_♭`, with `W = 𝒲₂`, `r₀ = 9M_c a_h` and
`r₁ = 10M_c a_h`): it has its values in `[0, 1]`, equals one within `r₀` of `W`, vanishes beyond
`r₁`, and `a_h‖∂θ‖_∞ + a_h²‖∂∂θ‖_∞ ≤ 2`.  The last bound is stated for a first difference and a
second difference at any two sites, which is the bound of the sum of the two suprema. -/
structure IsSiteCutoff (S : Scales) (h r₀ r₁ : ℕ) (W : Finset (Site S.size))
    (θ : Site S.size → ℝ) : Prop where
  /-- The cut-off takes values in the unit interval. -/
  mem_Icc : ∀ x, θ x ∈ Set.Icc 0 1
  /-- The cut-off is one throughout the inner neighbourhood. -/
  eq_one : ∀ x ∈ siteNbhd W r₀, θ x = 1
  /-- The cut-off vanishes outside the outer neighbourhood. -/
  eq_zero : ∀ x ∉ siteNbhd W r₁, θ x = 0
  /-- The first and second differences at any two sites sum in absolute value to at most
  two in the unit `a_h`. -/
  diff_add_second_diff_le : ∀ x μ y κ ν, (S.L : ℝ) ^ h * |θ (x + unit _ μ) - θ x| +
    ((S.L : ℝ) ^ h) ^ 2 *
      |(θ (y + unit _ κ + unit _ ν) - θ (y + unit _ κ)) - (θ (y + unit _ ν) - θ y)| ≤ 2

/-- **Cut-off functions exist** between two radii which differ by at least `4a_h`: the twofold mean
`siteCutoff` over cubes of half the difference. -/
theorem exists_isSiteCutoff (S : Scales) (h : ℕ) (W : Finset (Site S.size)) {r₀ r₁ : ℕ}
    (hr : r₀ + 4 * S.L ^ h ≤ r₁) : ∃ θ, IsSiteCutoff S h r₀ r₁ W θ := by
  have hh : 0 < S.L ^ h := pow_pos S.L_pos _
  set m := (r₁ - r₀) / 2 with hm
  have hm' : 2 * S.L ^ h ≤ m := by omega
  have hm₀ : m ≠ 0 := by omega
  refine ⟨siteCutoff W r₀ m, siteCutoff_mem_Icc hm₀, fun x hx ↦ siteCutoff_eq_one hm₀ hx,
    fun x hx ↦ siteCutoff_eq_zero hm₀ fun h ↦
      hx (siteNbhd_mono subset_rfl (by omega) h),
    fun x μ y κ ν ↦ ?_⟩
  have hh' : (0 : ℝ) < (S.L : ℝ) ^ h := by exact_mod_cast hh
  have hq : (S.L : ℝ) ^ h * (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * (S.L : ℝ) ^ h ≤ m := by exact_mod_cast hm'
    linarith
  have hq₀ : 0 ≤ (S.L : ℝ) ^ h * (m : ℝ)⁻¹ := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le (A := W) (r := r₀) hm₀ x μ) hh'.le
  have h₂ := mul_le_mul_of_nonneg_left
    (abs_siteCutoff_second_diff_le (A := W) (r := r₀) hm₀ y κ ν) (sq_nonneg ((S.L : ℝ) ^ h))
  nlinarith

namespace IsSiteCutoff

variable {S : Scales} {h r₀ r₁ : ℕ} {W : Finset (Site S.size)} {θ : Site S.size → ℝ}

theorem abs_diff_le (H : IsSiteCutoff S h r₀ r₁ W θ) (x : Site S.size) (μ : Fin 4) :
    (S.L : ℝ) ^ h * |θ (x + unit _ μ) - θ x| ≤ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans (H.diff_add_second_diff_le x μ x μ μ)

/-- Each difference is bounded by the joint bound of `lem:second-pair-frame`. -/
theorem isUnitCutoff (H : IsSiteCutoff S h r₀ r₁ W θ) : IsUnitCutoff S h 2 θ :=
  ⟨H.mem_Icc, H.abs_diff_le, fun x μ ν ↦
    (le_add_of_nonneg_left (by positivity)).trans (H.diff_add_second_diff_le x μ x μ ν)⟩

/-- The first and the second differences have bounds whose sum is at most `2`. -/
theorem exists_add_le (H : IsSiteCutoff S h r₀ r₁ W θ) : ∃ κ₁ κ₂ : ℝ, κ₁ + κ₂ ≤ 2 ∧
    (∀ x μ, (S.L : ℝ) ^ h * |θ (x + unit _ μ) - θ x| ≤ κ₁) ∧
    ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
      |(θ (x + unit _ μ + unit _ ν) - θ (x + unit _ μ)) - (θ (x + unit _ ν) - θ x)| ≤ κ₂ := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Site S.size × Fin 4 ↦
    (S.L : ℝ) ^ h * |θ (p.1 + unit _ p.2) - θ p.1|
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Site S.size × Fin 4 × Fin 4 ↦ ((S.L : ℝ) ^ h) ^ 2 *
    |(θ (q.1 + unit _ q.2.1 + unit _ q.2.2) - θ (q.1 + unit _ q.2.1)) -
      (θ (q.1 + unit _ q.2.2) - θ q.1)|
  exact ⟨_, _, H.diff_add_second_diff_le p.1 p.2 q.1 q.2.1 q.2.2, fun x μ ↦ hp (x, μ),
    fun x μ ν ↦ hq (x, μ, ν)⟩

end IsSiteCutoff

/-! ### The function `θ_∂` -/

/-- **The function `θ_∂` for a hole `𝒲`** (Core, `prop:second-configuration`(iv)), with the block
size `M_c = L^{eMc}`: it has its values in `[0, 1]`, equals one within the distance `6M_c a_h` of
`𝒲`, vanishes beyond the distance `8M_c a_h`, and `a_h‖∂θ_∂‖_∞ ≤ 1` and `a_h²‖∂∂θ_∂‖_∞ ≤ 1`. -/
structure IsHoleCutoff (S : Scales) (eMc h : ℕ) (W : Finset (Site S.size))
    (θ : Site S.size → ℝ) : Prop extends
    IsSiteCutoff S h (6 * S.L ^ eMc * S.L ^ h) (8 * S.L ^ eMc * S.L ^ h) W θ where
  /-- First differences have the sharper bound one in the unit `a_h`. -/
  diff_le : ∀ x μ, (S.L : ℝ) ^ h * |θ (x + unit _ μ) - θ x| ≤ 1
  /-- Second differences also have bound one in the unit `a_h`. -/
  second_diff_le : ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
    |(θ (x + unit _ μ + unit _ ν) - θ (x + unit _ μ)) - (θ (x + unit _ ν) - θ x)| ≤ 1

variable {S : Scales} {eMc h : ℕ} {W : Finset (Site S.size)} {θ : Site S.size → ℝ}

/-- The separate bounds in the proof of `prop:second-configuration`(iv) imply the joint
bound of a site cut-off. -/
theorem IsHoleCutoff.of_isUnitCutoff
    (h₁ : ∀ x ∈ siteNbhd W (6 * S.L ^ eMc * S.L ^ h), θ x = 1)
    (h₀ : ∀ x ∉ siteNbhd W (8 * S.L ^ eMc * S.L ^ h), θ x = 0)
    (H : IsUnitCutoff S h 1 θ) : IsHoleCutoff S eMc h W θ :=
  ⟨⟨H.mem_Icc, h₁, h₀, fun x μ y κ ν ↦
    (add_le_add (H.diff_le x μ) (H.second_diff_le y κ ν)).trans_eq one_add_one_eq_two⟩,
    H.diff_le, H.second_diff_le⟩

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
  refine ⟨siteCutoff W (6 * S.L ^ eMc * S.L ^ h) (S.L ^ eMc * S.L ^ h),
    .of_isUnitCutoff (fun x hx ↦ siteCutoff_eq_one hm hx) (fun x hx ↦ siteCutoff_eq_zero hm ?_)
      ⟨siteCutoff_mem_Icc hm, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩⟩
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

/-- `θ_∂` is a cut-off function between the distances `6M_c a_h` and `8M_c a_h`. -/
theorem isSiteCutoff (H : IsHoleCutoff S eMc h W θ) :
    IsSiteCutoff S h (6 * S.L ^ eMc * S.L ^ h) (8 * S.L ^ eMc * S.L ^ h) W θ :=
  H.toIsSiteCutoff

/-- `θ_∂` has first and second differences of size one in the unit `a_h`. -/
theorem isUnitCutoff (H : IsHoleCutoff S eMc h W θ) : IsUnitCutoff S h 1 θ :=
  ⟨H.mem_Icc, H.diff_le, H.second_diff_le⟩

end IsHoleCutoff

end CoreLean.WilsonLoop

end
