module

public import CoreLean.SFBox
public import CoreLean.WilsonLoop.Core.BondPathIn

/-!
# Following a path by bonds

A continuous path `y` of `ℝ⁴` is followed by a path of bonds of the lattice `ℤ⁴`, read in the torus
(Core, the proof of `lem:collar-geometry`(iii)), with no more bonds than the `ℓ¹`-length of `y`.
The current site `w` stays within the `ℓ^∞`-distance `1` of `y(t)`, and

`(number of the bonds up to t) + |y(t) - w|₁ ≤ (ℓ¹-length of y up to t)`

is kept (`FollowedByBonds`): a step in a direction reduces the corresponding coordinate of
`|y(t) - w|` by `1`.  At the end `y(T)` is a site, and `|y(T) - w|₁` more bonds reach it.

The path may leave a closed set `C`, if every excursion outside `C` can be replaced by two segments
in `C` which are not longer (`exists_bondPathIn_of_detours`): the path of bonds then stays near `C`.
With `C` the whole space this is the plain statement.  In the Core `C` is a union of cubes.

## Main definitions

* `CoreLean.WilsonLoop.FollowedByBonds`: the invariant above.

## Main statements

* `CoreLean.WilsonLoop.bondPathIn_box`: two points of `ℤ⁴` are joined by a path of `|p - q|₁` bonds
  in the box which they span.
* `CoreLean.WilsonLoop.exists_bondPathIn_of_detours`: the path of bonds which follows a path.

## Implementation notes

The Core replaces the path outside `C` on countably many intervals and then follows the new path.
Here the time runs in steps of a fixed length `h`, and an excursion is replaced only if it contains
the end of a step, so that finitely many replacements suffice.

## References

* Core, `lem:collar-geometry`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

/-- Every site of the torus lies under a point of `ℤ⁴`. -/
theorem SFBox.castS_surjective {n : ℕ} : Function.Surjective (SFBox.castS (n := n)) :=
  ZMod.intCast_surjective.comp_left

namespace WilsonLoop

open Blocks Transports SFBox

variable {n : ℕ}

/-! ### Boxes of `ℤ⁴` -/

/-- A sum over the coordinates after a change of one of them. -/
private theorem sum_update_add {ι α M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → α → M) (p : ι → α) (ν : ι) (t : α) :
    ∑ κ, f κ (Function.update p ν t κ) + f ν (p ν) = ∑ κ, f κ (p κ) + f ν t := by
  rw [← add_sum_erase _ _ (mem_univ ν), ← add_sum_erase _ (fun κ ↦ f κ (p κ)) (mem_univ ν),
    Function.update_self, sum_congr rfl fun κ hκ ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hκ)]]
  abel

/-- `u` lies between `a` and `b` if and only if `|a - u| + |u - b| = |a - b|`. -/
private theorem mem_uIcc_iff_natAbs {a b u : ℤ} :
    u ∈ Set.uIcc a b ↔ (a - u).natAbs + (u - b).natAbs = (a - b).natAbs := by
  rw [Set.mem_uIcc]
  omega

variable [NeZero n] in
/-- The step `w ↦ w ± e_ν` of `ℤ⁴` is a bond of the torus. -/
theorem exists_bond_castS_update (w : Fin 4 → ℤ) (ν : Fin 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ b : Bond n, b.site = castS w ∧
      b.plus = castS (Function.update w ν (w ν + σ)) := by
  have key : ∀ τ : ℤ, Function.update w ν (w ν + τ) = w + Pi.single ν τ := fun τ ↦ by
    funext κ
    rcases eq_or_ne κ ν with rfl | hκ
    · simp
    · simp [hκ]
  rcases hσ with rfl | rfl
  · exact ⟨⟨castS w, ν, true⟩, rfl, by rw [key]; exact (castS_add_e4 w ν).symm⟩
  · refine ⟨⟨castS w, ν, false⟩, rfl, ?_⟩
    rw [key, Pi.single_neg, ← sub_eq_add_neg]
    exact (castS_sub_e4 w ν).symm

variable [NeZero n] in
/-- **Two points of `ℤ⁴` are joined by a path of `|p - q|₁` bonds in the box which they span.** -/
theorem bondPathIn_box {P : Site n → Prop} {p q : Fin 4 → ℤ}
    (h : ∀ u : Fin 4 → ℤ, (∀ ν, u ν ∈ Set.uIcc (p ν) (q ν)) → P (castS u)) :
    BondPathIn P (∑ ν, (p ν - q ν).natAbs) (castS p) (castS q) := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ ν, (p ν - q ν).natAbs = m := ⟨_, rfl⟩
  rw [hm]
  induction m generalizing p with
  | zero =>
    obtain rfl : p = q := funext fun ν ↦ by
      have := sum_eq_zero_iff.1 hm ν (mem_univ ν)
      omega
    exact BondPathIn.refl (h p fun ν ↦ Set.left_mem_uIcc)
  | succ m ih =>
    obtain ⟨ν, hν⟩ : ∃ ν, p ν ≠ q ν := by
      by_contra! hc
      simp [hc] at hm
    obtain ⟨σ, hσ, hσν⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (p ν + σ - q ν).natAbs + 1 = (p ν - q ν).natAbs := by
      rcases lt_or_gt_of_ne hν with hlt | hlt
      · exact ⟨1, Or.inl rfl, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega⟩
    obtain ⟨b, hb, hb'⟩ := exists_bond_castS_update (n := n) p ν hσ
    have hsum := sum_update_add (fun κ t ↦ (t - q κ).natAbs) p ν (p ν + σ)
    have hbox : ∀ u : Fin 4 → ℤ,
        (∀ κ, u κ ∈ Set.uIcc (Function.update p ν (p ν + σ) κ) (q κ)) → P (castS u) :=
      fun u hu ↦ h u fun κ ↦ by
        have hκ := hu κ
        rcases eq_or_ne κ ν with rfl | hne
        · rw [Function.update_self, mem_uIcc_iff_natAbs] at hκ
          rw [mem_uIcc_iff_natAbs]
          rcases hσ with rfl | rfl <;> omega
        · rwa [Function.update_of_ne hne] at hκ
    have h₁ : BondPathIn P 1 (castS p) (castS (Function.update p ν (p ν + σ))) := by
      rw [← hb, ← hb']
      exact BondPathIn.single b (by rw [hb]; exact h p fun κ ↦ Set.left_mem_uIcc)
        (by rw [hb']; exact hbox _ fun κ ↦ Set.left_mem_uIcc)
    exact (h₁.trans (ih hbox (by omega))).mono (fun _ ↦ id) (by omega)

/-! ### Following a path -/

/-- **One coordinate of a move**: if the integer `w` is within `1` of `a`, there is an integer `w'`
within `1` of `b` with `|w - w'| + |b - w'| ≤ |a - w| + |a - b|`, and the integers between `w` and
`w'` are within `1` of a point between `a` and `b`. -/
private theorem exists_int_follow {a b : ℝ} {w : ℤ} (hw : |a - w| ≤ 1) :
    ∃ w' : ℤ, |b - w'| ≤ 1 ∧ ((w - w').natAbs : ℝ) + |b - w'| ≤ |a - w| + |a - b| ∧
      ∀ u ∈ Set.uIcc w w', ∃ v ∈ Set.uIcc a b, |(u : ℝ) - v| ≤ 1 := by
  have hcast : ∀ i : ℤ, ((i.natAbs : ℕ) : ℝ) = |(i : ℝ)| := fun i ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have habs := abs_le.1 hw
  by_cases hb : |b - w| ≤ 1
  · refine ⟨w, hb, ?_, fun u hu ↦ ⟨a, Set.left_mem_uIcc, ?_⟩⟩
    · have := abs_sub_le b a w
      rw [abs_sub_comm b a] at this
      simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_add]
      linarith
    · rw [Set.uIcc_self, Set.mem_singleton_iff] at hu
      rwa [hu, abs_sub_comm]
  · rcases lt_abs.1 (not_le.1 hb) with h | h
    · -- upwards
      have h₁ := Int.floor_le b
      have h₂ := Int.lt_floor_add_one b
      have h₃ : w ≤ ⌊b⌋ := Int.le_floor.2 (by linarith)
      have h₃' : (w : ℝ) ≤ ⌊b⌋ := by exact_mod_cast h₃
      refine ⟨⌊b⌋, abs_le.2 ⟨by linarith, by linarith⟩, ?_, fun u hu ↦ ?_⟩
      · rw [hcast, Int.cast_sub, abs_of_nonpos (by linarith : (w : ℝ) - ⌊b⌋ ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ b - ⌊b⌋)]
        linarith [neg_abs_le (a - b), neg_abs_le (a - w), le_abs_self (a - w)]
      · rw [Set.uIcc_of_le h₃] at hu
        have hu₁ : (w : ℝ) ≤ u := by exact_mod_cast hu.1
        have hu₂ : (u : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hu.2
        rw [Set.uIcc_of_le (by linarith)]
        rcases le_total a u with hau | hau
        · exact ⟨u, ⟨hau, by linarith⟩, by simp⟩
        · exact ⟨a, ⟨le_rfl, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · -- downwards
      have h₁ := Int.le_ceil b
      have h₂ := Int.ceil_lt_add_one b
      have h₃ : ⌈b⌉ ≤ w := Int.ceil_le.2 (by linarith)
      have h₃' : (⌈b⌉ : ℝ) ≤ w := by exact_mod_cast h₃
      refine ⟨⌈b⌉, abs_le.2 ⟨by linarith, by linarith⟩, ?_, fun u hu ↦ ?_⟩
      · rw [hcast, Int.cast_sub, abs_of_nonneg (by linarith : 0 ≤ (w : ℝ) - ⌈b⌉),
          abs_of_nonpos (by linarith : b - ⌈b⌉ ≤ 0)]
        linarith [le_abs_self (a - b), neg_abs_le (a - w)]
      · rw [Set.uIcc_of_ge h₃] at hu
        have hu₁ : (⌈b⌉ : ℝ) ≤ u := by exact_mod_cast hu.1
        have hu₂ : (u : ℝ) ≤ w := by exact_mod_cast hu.2
        rw [Set.uIcc_of_ge (by linarith)]
        rcases le_total (u : ℝ) a with hau | hau
        · exact ⟨u, ⟨by linarith, hau⟩, by simp⟩
        · exact ⟨a, ⟨by linarith, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The invariant of the path of bonds which follows a path of `ℝ⁴`**: a path of `m` bonds with
sites in `P` joins `x` to a site `w` within the `ℓ^∞`-distance `1` of the present point `p`, and
`m + |p - w|₁ ≤ B`, where `B` is the length up to `p`. -/
def FollowedByBonds (P : Site n → Prop) (x : Site n) (p : Fin 4 → ℝ) (B : ℝ) : Prop :=
  ∃ (w : Fin 4 → ℤ) (m : ℕ), BondPathIn P m x (castS w) ∧ (∀ ν, |p ν - w ν| ≤ 1) ∧
    m + ∑ ν, |p ν - w ν| ≤ B

namespace FollowedByBonds

variable {P : Site n → Prop} {x : Site n} {p q : Fin 4 → ℝ} {B B' : ℝ}

theorem mono (h : FollowedByBonds P x p B) (hB : B ≤ B') : FollowedByBonds P x p B' :=
  let ⟨w, m, h₁, h₂, h₃⟩ := h
  ⟨w, m, h₁, h₂, h₃.trans hB⟩

/-- The beginning at a site. -/
theorem start {w : Fin 4 → ℤ} (h : P (castS w)) (hB : 0 ≤ B) :
    FollowedByBonds P (castS w) (fun ν ↦ w ν) B :=
  ⟨w, 0, BondPathIn.refl h, by simp, by simpa using hB⟩

variable [NeZero n] in
/-- **The site follows a move** from `p` to `q`, along sites within the distance `1` of the box
which `p` and `q` span; the length grows by `|p - q|₁`. -/
theorem move (h : FollowedByBonds P x p B)
    (hP : ∀ (u : Fin 4 → ℤ) (v : Fin 4 → ℝ), (∀ ν, v ν ∈ Set.uIcc (p ν) (q ν)) →
      (∀ ν, |(u ν : ℝ) - v ν| ≤ 1) → P (castS u)) :
    FollowedByBonds P x q (B + ∑ ν, |p ν - q ν|) := by
  obtain ⟨w, m, h₁, h₂, h₃⟩ := h
  choose w' h₁' h₂' h₃' using fun ν ↦ exists_int_follow (b := q ν) (h₂ ν)
  refine ⟨w', m + ∑ ν, (w ν - w' ν).natAbs, h₁.trans (bondPathIn_box fun u hu ↦ ?_), h₁', ?_⟩
  · choose v hv hv' using fun ν ↦ h₃' ν (u ν) (hu ν)
    exact hP u v hv hv'
  · have := sum_le_sum fun ν (_ : ν ∈ univ) ↦ h₂' ν
    rw [sum_add_distrib, sum_add_distrib] at this
    push_cast
    linarith

variable [NeZero n] in
/-- **The end at a site.** -/
theorem finish {w : Fin 4 → ℤ} (h : FollowedByBonds P x (fun ν ↦ w ν) B)
    (hP : ∀ u : Fin 4 → ℤ, (∀ ν, |(u ν : ℝ) - w ν| ≤ 1) → P (castS u)) :
    ∃ m : ℕ, (m : ℝ) ≤ B ∧ BondPathIn P m x (castS w) := by
  obtain ⟨w', m, h₁, h₂, h₃⟩ := h
  refine ⟨m + ∑ ν, (w' ν - w ν).natAbs, ?_, h₁.trans (bondPathIn_box fun u hu ↦ hP u fun ν ↦ ?_)⟩
  · have : ∀ ν, (((w' ν - w ν).natAbs : ℕ) : ℝ) = |(w ν : ℝ) - w' ν| := fun ν ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_sub_comm]
    push_cast
    simpa only [this] using h₃
  · have h₂ν : |w ν - w' ν| ≤ 1 := by
      have : |(w ν : ℝ) - w' ν| ≤ 1 := h₂ ν
      exact_mod_cast this
    have hu := mem_uIcc_iff_natAbs.1 (hu ν)
    have : |u ν - w ν| ≤ 1 := by rw [abs_le] at h₂ν ⊢; omega
    exact_mod_cast this

end FollowedByBonds

variable [NeZero n] in
/-- **A path of `ℝ⁴` is followed by bonds, and its excursions outside a closed set are replaced**
(Core, the proof of `lem:collar-geometry`(iii)).  Let `y` be a path on `[0, T]` from a site `k₀` to
a site `k₁`, both in the closed set `C`, let `ℓ` bound its `ℓ¹`-length, and let `Λ` be an increasing
function, the weighted length in the application.  For every excursion of `y` outside `C`, between
the times `s < e`, let there be a point `c` such that the boxes spanned by `y(s), c` and by
`c, y(e)` lie in `C` and `|y(s) - c|₁ + |c - y(e)|₁` is at most the growth of both `ℓ` and `Λ`.
Then a path of at most `ℓ(T) - ℓ(0)` bonds joins `k₀` to `k₁`, each site `u` of which

* is within the `ℓ^∞`-distance `5/4` of a point of `C`, and
* has `|y(t) - u|₁ ≤ Λ(T) - Λ(t) + 5` for a time `t`. -/
theorem exists_bondPathIn_of_detours {C : Set (Fin 4 → ℝ)} (hC : IsClosed C) {y : ℝ → Fin 4 → ℝ}
    {T : ℝ} (hy : ContinuousOn y (Set.Icc 0 T)) (hT : 0 ≤ T) {k₀ k₁ : Fin 4 → ℤ}
    (h₀ : y 0 = fun ν ↦ (k₀ ν : ℝ)) (h₁ : y T = fun ν ↦ (k₁ ν : ℝ)) (h₀C : y 0 ∈ C) (h₁C : y T ∈ C)
    {ℓ Λ : ℝ → ℝ} (hℓ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∑ ν, |y s ν - y t ν| ≤ ℓ t - ℓ s)
    (hΛ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → Λ s ≤ Λ t)
    (hdet : ∀ s e, 0 ≤ s → s < e → e ≤ T → y s ∈ C → y e ∈ C →
      (∀ t ∈ Set.Ioo s e, y t ∉ C) → ∃ c : Fin 4 → ℝ,
        (∀ v : Fin 4 → ℝ, (∀ ν, v ν ∈ Set.uIcc (y s ν) (c ν)) → v ∈ C) ∧
        (∀ v : Fin 4 → ℝ, (∀ ν, v ν ∈ Set.uIcc (c ν) (y e ν)) → v ∈ C) ∧
        ∑ ν, |y s ν - c ν| + ∑ ν, |c ν - y e ν| ≤ ℓ e - ℓ s ∧
        ∑ ν, |y s ν - c ν| + ∑ ν, |c ν - y e ν| ≤ Λ e - Λ s)
    {P : Site n → Prop}
    (hP : ∀ (u : Fin 4 → ℤ) (v : Fin 4 → ℝ) (t : ℝ), v ∈ C → (∀ ν, |(u ν : ℝ) - v ν| ≤ 5 / 4) →
      0 ≤ t → t ≤ T → ∑ ν, |y t ν - u ν| ≤ Λ T - Λ t + 5 → P (castS u)) :
    ∃ m : ℕ, (m : ℝ) ≤ ℓ T - ℓ 0 ∧ BondPathIn P m (castS k₀) (castS k₁) := by
  obtain ⟨h, hh, hh'⟩ : ∃ h > 0, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |s - t| ≤ h →
      ∀ ν, |y s ν - y t ν| ≤ 1 / 4 := by
    obtain ⟨ε, hε, hε'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hy) (1 / 4) (by norm_num)
    refine ⟨ε / 2, half_pos hε, fun s hs t ht hst ν ↦ ?_⟩
    have := (hε' s hs t ht (by rw [Real.dist_eq]; linarith)).le
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ ν).trans this
  -- a short move between two times at which the path is in `C`
  have hshort : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ h → y s ∈ C →
      FollowedByBonds P (castS k₀) (y s) (ℓ s - ℓ 0) →
      FollowedByBonds P (castS k₀) (y t) (ℓ t - ℓ 0) := fun s t hs hst htT hd hsC hF ↦ by
    refine (hF.move (q := y t) fun u v hv huv ↦ ?_).mono (by linarith [hℓ s t hs hst htT])
    have hus : ∀ ν, |(u ν : ℝ) - y s ν| ≤ 5 / 4 := fun ν ↦ by
      have h₂ := (Set.abs_sub_left_of_mem_uIcc (hv ν)).trans
        (hh' t ⟨hs.trans hst, htT⟩ s ⟨hs, hst.trans htT⟩
          (by rw [abs_of_nonneg (by linarith)]; exact hd) ν)
      linarith [abs_sub_le (u ν : ℝ) (v ν) (y s ν), huv ν]
    refine hP u (y s) s hsC hus hs (hst.trans htT) ?_
    calc ∑ ν, |y s ν - u ν| ≤ ∑ _ν : Fin 4, (5 / 4 : ℝ) :=
          sum_le_sum fun ν _ ↦ by rw [abs_sub_comm]; exact hus ν
      _ = 5 := by norm_num
      _ ≤ _ := by linarith [hΛ s T hs (hst.trans htT) le_rfl]
  -- the replacement of an excursion
  have hlong : ∀ s e, 0 ≤ s → s < e → e ≤ T → y s ∈ C → y e ∈ C →
      (∀ t ∈ Set.Ioo s e, y t ∉ C) → FollowedByBonds P (castS k₀) (y s) (ℓ s - ℓ 0) →
      FollowedByBonds P (castS k₀) (y e) (ℓ e - ℓ 0) := fun s e hs hse heT hsC heC hout hF ↦ by
    obtain ⟨c, hc₁, hc₂, hcℓ, hcΛ⟩ := hdet s e hs hse heT hsC heC hout
    have hΛe := hΛ e T (hs.trans hse.le) heT le_rfl
    have h4 : ∑ _ν : Fin 4, (1 : ℝ) = 4 := by norm_num
    have hc₀ : 0 ≤ ∑ ν, |c ν - y e ν| := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ((hF.move (q := c) fun u v hv huv ↦ ?_).move (q := y e) fun u v hv huv ↦ ?_).mono
      (by linarith)
    · refine hP u v s (hc₁ v hv) (fun ν ↦ (huv ν).trans (by norm_num)) hs (hse.le.trans heT) ?_
      have : ∑ ν, |y s ν - u ν| ≤ ∑ ν, (|y s ν - c ν| + 1) := sum_le_sum fun ν _ ↦ by
        have := (Set.abs_sub_left_of_mem_uIcc (hv ν)).trans_eq (abs_sub_comm _ _)
        rw [abs_sub_comm (y s ν) (u ν)]
        linarith [abs_sub_le (u ν : ℝ) (v ν) (y s ν), huv ν]
      rw [sum_add_distrib, h4] at this
      linarith
    · refine hP u v s (hc₂ v hv) (fun ν ↦ (huv ν).trans (by norm_num)) hs (hse.le.trans heT) ?_
      have : ∑ ν, |y s ν - u ν| ≤ ∑ ν, (|y s ν - c ν| + |c ν - y e ν| + 1) :=
        sum_le_sum fun ν _ ↦ by
          have := (Set.abs_sub_left_of_mem_uIcc (hv ν)).trans_eq (abs_sub_comm _ _)
          rw [abs_sub_comm (y s ν) (u ν)]
          linarith [abs_sub_le (u ν : ℝ) (v ν) (y s ν), abs_sub_le (v ν) (c ν) (y s ν), huv ν,
            abs_sub_comm (c ν) (y s ν)]
      rw [sum_add_distrib, sum_add_distrib, h4] at this
      linarith
  -- the times run in steps of the length `h`
  have key : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ T → T - t ≤ N * h → y t ∈ C →
      FollowedByBonds P (castS k₀) (y t) (ℓ t - ℓ 0) →
      FollowedByBonds P (castS k₀) (y T) (ℓ T - ℓ 0) := by
    intro N
    induction N with
    | zero =>
      intro t ht htT hN _ hF
      obtain rfl : t = T := le_antisymm htT (by simpa using hN)
      exact hF
    | succ N ih =>
      intro t ht htT hN htC hF
      push_cast at hN
      rcases le_total T (t + h) with hle | hle
      · exact hshort t T ht htT le_rfl (by linarith) htC hF
      by_cases hC' : y (t + h) ∈ C
      · exact ih (t + h) (by linarith) hle (by linarith) hC'
          (hshort t (t + h) ht (by linarith) hle (by linarith) htC hF)
      -- the excursion which contains the time `t + h`
      have hcl : ∀ a b, 0 ≤ a → b ≤ T → IsCompact (Set.Icc a b ∩ y ⁻¹' C) := fun a b ha hb ↦
        isCompact_Icc.of_isClosed_subset ((hy.mono (Set.Icc_subset_Icc ha hb)
          ).preimage_isClosed_of_isClosed isClosed_Icc hC) Set.inter_subset_left
      obtain ⟨s, ⟨⟨hs₁, hs₂⟩, hsC⟩, hsmax⟩ :=
        (hcl t (t + h) ht hle).exists_isGreatest
          ⟨t, ⟨le_rfl, by linarith⟩, htC⟩
      obtain ⟨e, ⟨⟨he₁, he₂⟩, heC⟩, hemin⟩ :=
        (hcl (t + h) T (by linarith) le_rfl).exists_isLeast
          ⟨T, ⟨hle, le_rfl⟩, h₁C⟩
      have hs₃ : s < t + h := lt_of_le_of_ne hs₂ fun h' ↦ hC' (h' ▸ hsC)
      have he₃ : t + h < e := lt_of_le_of_ne he₁ fun h' ↦ hC' (h' ▸ heC)
      refine ih e (by linarith) he₂ (by linarith) heC (hlong s e (by linarith) (by linarith) he₂ hsC
        heC (fun r hr hrC ↦ ?_) (hshort t s ht hs₁ (by linarith) (by linarith) htC hF))
      rcases le_total r (t + h) with hr' | hr'
      · exact absurd (hsmax ⟨⟨hs₁.trans hr.1.le, hr'⟩, hrC⟩) (not_le.2 hr.1)
      · exact absurd (hemin ⟨⟨hr', hr.2.le.trans he₂⟩, hrC⟩) (not_le.2 hr.2)
  have hstart : P (castS k₀) := hP k₀ (y 0) 0 h₀C
    (fun ν ↦ by rw [h₀, sub_self, abs_zero]; norm_num) le_rfl hT (by
    simp only [h₀, sub_self, abs_zero, sum_const_zero]
    linarith [hΛ 0 T le_rfl hT le_rfl])
  obtain ⟨N, hN⟩ := exists_nat_ge (T / h)
  have hend := key N 0 le_rfl hT (by rw [sub_zero]; exact (div_le_iff₀ hh).1 hN) h₀C (by
    rw [h₀, sub_self]
    exact FollowedByBonds.start hstart le_rfl)
  rw [h₁] at hend
  refine hend.finish fun u hu ↦ hP u (y T) T h₁C (fun ν ↦ ?_) hT le_rfl ?_
  · rw [h₁]
    exact (hu ν).trans (by norm_num)
  · calc ∑ ν, |y T ν - u ν| ≤ ∑ _ν : Fin 4, (1 : ℝ) := sum_le_sum fun ν _ ↦ by
          rw [h₁, abs_sub_comm]
          exact hu ν
      _ ≤ _ := by norm_num

end WilsonLoop

end CoreLean

end
