module

public import CoreLean.SFConstraintBound

/-!
# A weight on the bonds which cross a face between two blocks

Let `y` be a point of `T^{(j)}`, `j ≥ 1`, and `n = L^j = 2r + 1`.  The fine bonds which go from the
block of `y` to the block of `y + a_j e_μ` are the bonds `(x, μ)` with `x_μ = y_μ + r` over the
common face of the blocks.  The weight `faceWeight S j y μ x` is `n ∏_{ν ≠ μ} (1 - |x_ν - y_ν|/r)⁺`
on them and `0` elsewhere.  It vanishes at the edges of the face, so that a plaquette with a bond of
its support has its four corners in the two blocks; it changes by at most `3` from a bond to the
next one in a transverse direction, although its size is `n`; and the straight average of the
`1`-form `faceWeight · w` over the blocks at the bond `(y, μ)` is `(r/n)³ w`.

It gives the fields by which, in the proof of `prop:wilson-local-complex`, the averages of a
`1`-form at single bonds of a layer are corrected without a change at any other bond
(`Core/FaceCorrection.lean`).

## Main statements

* `SequenceOperators.faceWeight_ne_zero`: the support of the weight.
* `SequenceOperators.abs_faceWeight_add_unit_sub_le`: the transverse difference is at most `3`.
* `SequenceOperators.sum_faceWeight`: the sum over the block of `y` and over its translates.
* `SequenceOperators.Qt_faceWeight`: the straight average.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents

namespace SequenceOperators

variable (S : SeqDom)

/-- The factor `(1 - |u|/r)⁺` of a transverse coordinate. -/
def hatFactor (r : ℕ) {n : ℕ} (u : ZMod n) : ℝ := max 0 (1 - (cd u : ℝ) / r)

/-- **The weight of a fine bond `(x, μ)` over the face between the blocks of `y` and of
`y + a_j e_μ`**: `n ∏_{ν ≠ μ} (1 - |x_ν - y_ν|/r)⁺` at `x_μ = y_μ + r`, `n = L^j = 2r + 1`. -/
def faceWeight (j : ℕ) (y : Site (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : ℝ :=
  if x μ = y μ + (half S.L j : ℕ) then
    (S.L ^ j : ℕ) * ∏ i : Fin 3, hatFactor (half S.L j) (x (μ.succAbove i) - y (μ.succAbove i))
  else 0

variable {S}

theorem hatFactor_nonneg (r : ℕ) {n : ℕ} (u : ZMod n) : 0 ≤ hatFactor r u := le_max_left _ _

theorem hatFactor_le_one (r : ℕ) {n : ℕ} (u : ZMod n) : hatFactor r u ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem abs_hatFactor_add_one_sub_le (r : ℕ) {n : ℕ} [NeZero n] (u : ZMod n) :
    |hatFactor r (u + 1) - hatFactor r u| ≤ 1 / r := by
  have h1 : cd (1 : ZMod n) ≤ 1 := by simpa using cd_intCast_le (N := n) 1
  have h2 := cd_add_le u 1
  have h3 := cd_add_le (u + 1) (-1)
  rw [cd_neg, add_neg_cancel_right] at h3
  have h : |(cd (u + 1) : ℝ) - cd u| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (cd u : ℝ) ≤ cd (u + 1) + 1 := by exact_mod_cast h3.trans (by omega)
      linarith
    · have : (cd (u + 1) : ℝ) ≤ cd u + 1 := by exact_mod_cast h2.trans (by omega)
      linarith
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, sub_sub_sub_cancel_left, ← sub_div, abs_div, Nat.abs_cast, abs_sub_comm]
  exact max_le (by positivity) (by gcongr)

/-- `(1 - |b - r|/r)⁺` at the offsets `b = 0, …, 2r` of a block: the sum is `r`. -/
theorem sum_hatFactor {r n : ℕ} (hr : 1 ≤ r) [NeZero n] (hn : 2 * r + 1 ≤ n) :
    ∑ b ∈ range (2 * r + 1), hatFactor r (((b : ℤ) - r : ℤ) : ZMod n) = r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h : ∀ b ∈ range (2 * r + 1), hatFactor r (((b : ℤ) - r : ℤ) : ZMod n) =
      1 - ((b : ℤ) - r).natAbs / r := fun b hb ↦ by
    have hb := mem_range.1 hb
    rw [hatFactor, cd_intCast_eq (by omega), max_eq_right]
    rw [sub_nonneg, div_le_one hr0]
    exact_mod_cast (by omega : ((b : ℤ) - r).natAbs ≤ r)
  rw [sum_congr rfl h]
  have key : ∀ m : ℕ, ∑ b ∈ range (2 * m + 1), (((b : ℤ) - m).natAbs : ℝ) = m * (m + 1) := by
    intro m
    have e : ∑ b ∈ range (2 * m + 1), ((b : ℤ) - m).natAbs =
        2 * ∑ b ∈ range (m + 1), b := by
      rw [show 2 * m + 1 = m + (m + 1) by ring, sum_range_add, ← sum_range_reflect, two_mul,
        sum_range_succ (fun b ↦ b) m]
      have h1 : ∑ x ∈ range m, ((((m - 1 - x : ℕ) : ℤ) - m).natAbs) = ∑ x ∈ range m, x + m := by
        rw [sum_congr rfl fun x hx ↦ (by have := mem_range.1 hx; omega :
          ((((m - 1 - x : ℕ) : ℤ) - m).natAbs) = x + 1), sum_add_distrib]
        simp
      have h2 : ∑ x ∈ range (m + 1), ((((m + x : ℕ) : ℤ) - m).natAbs) = ∑ x ∈ range m, x + m := by
        rw [sum_congr rfl fun x _ ↦ (by omega : ((((m + x : ℕ) : ℤ) - m).natAbs) = x),
          sum_range_succ]
      rw [h1, h2]
    have e' : 2 * ∑ b ∈ range (m + 1), b = m * (m + 1) := by
      rw [mul_comm, sum_range_id_mul_two]; simp [mul_comm]
    exact_mod_cast e.trans e'
  rw [sum_sub_distrib, ← sum_div, key]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp
  push_cast
  ring

variable {j : ℕ} {y x : Site (SequenceAverages.N0 S)} {μ : Fin 4}

theorem faceWeight_nonneg : 0 ≤ faceWeight S j y μ x := by
  rw [faceWeight]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ ↦ hatFactor_nonneg _ _)
  · exact le_rfl

theorem faceWeight_le : faceWeight S j y μ x ≤ (S.L : ℝ) ^ j := by
  rw [faceWeight]
  split_ifs
  · rw [Nat.cast_pow]
    exact mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun _ _ ↦ hatFactor_nonneg _ _) fun _ _ ↦ hatFactor_le_one _ _)
  · positivity

theorem one_le_half (hj : 1 ≤ j) : 1 ≤ half S.L j := by
  have h := two_half_add_one S.L_odd j
  have := Nat.pow_le_pow_right S.Lpos hj
  rw [pow_one] at this
  have := S.three_le_L
  omega

/-- A fine site lies in the block of a point of `T^{(j)}` if its coordinates are within `r` of those
of the point. -/
theorem mem_Blk_of_cd_le (hj : j ≤ S.k) (hy : InLat S.L j y)
    (h : ∀ ν, cd (x ν - y ν) ≤ half S.L j) : x ∈ Blk S.toDomSeq j y := by
  simp only [Blk, mem_filter, mem_univ, true_and]
  exact funext fun ν ↦ (eq_cen1 S.L_odd (S.toDomSeq.dvd_N hj) (hy ν) (h ν)).symm

variable (S j y μ) in
/-- The first ends `x` of the fine bonds `(x, μ)` over the common face of the blocks of `y` and of
`y + a_j e_μ`. -/
def faceSites : Finset (Site (SequenceAverages.N0 S)) :=
  univ.filter fun x ↦ x μ = y μ + (half S.L j : ℕ) ∧ ∀ ν ≠ μ, cd (x ν - y ν) ≤ half S.L j

/-- **The bonds over the face** go from the block of `y` to that of `y + a_j e_μ`. -/
theorem mem_Blk_of_mem_faceSites (hj : j ≤ S.k) (hy : InLat S.L j y) (hx : x ∈ faceSites S j y μ) :
    x ∈ Blk S.toDomSeq j y ∧
      x + unit (SequenceAverages.N0 S) μ ∈ Blk S.toDomSeq j (ynext S j y μ) := by
  have hodd : (2 * (half S.L j : ZMod (SequenceAverages.N0 S)) + 1) = (S.L ^ j : ℕ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (SequenceAverages.N0 S))
      (two_half_add_one S.L_odd j)
  have hr : cd (half S.L j : ZMod (SequenceAverages.N0 S)) ≤ half S.L j := by
    simpa using cd_intCast_le (N := SequenceAverages.N0 S) (half S.L j)
  obtain ⟨-, hμ, h⟩ := mem_filter.1 hx
  refine ⟨mem_Blk_of_cd_le hj hy fun ν ↦ ?_, mem_Blk_of_cd_le hj (inLat_ynext S hy μ) fun ν ↦ ?_⟩
  · by_cases hν : ν = μ
    · subst hν
      rwa [hμ, add_sub_cancel_left]
    · exact h ν hν
  · by_cases hν : ν = μ
    · subst hν
      have e : (x + unit (SequenceAverages.N0 S) ν) ν - ynext S j y ν ν =
          -(half S.L j : ZMod (SequenceAverages.N0 S)) := by
        simp only [ynext, unit, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hμ, smul_eq_mul,
          ← hodd]
        ring
      rwa [e, cd_neg]
    · have e : (x + unit (SequenceAverages.N0 S) μ) ν - ynext S j y μ ν = x ν - y ν := by
        simp [ynext, unit, Pi.single_eq_of_ne hν]
      rw [e]
      exact h ν hν

/-- The number of the bonds over the face is at most `n³`. -/
theorem card_face_le (hj : j ≤ S.k) (hy : InLat S.L j y) :
    (faceSites S j y μ).card ≤ (S.L ^ j) ^ 3 := by
  have hodd := two_half_add_one S.L_odd j
  have hN := two_n_le S hj
  calc _ ≤ ((range (S.L ^ j) ×ˢ range (S.L ^ j) ×ˢ range (S.L ^ j)).image fun q ↦
        phiB S j y μ (S.L ^ j - 1) q.1 q.2.1 q.2.2).card := by
        refine card_le_card fun x hx ↦ ?_
        have hμ := (mem_filter.1 hx).2.1
        have hB := (mem_Blk_of_mem_faceSites hj hy hx).1
        have ho := SmallFieldBlocks.psi_mem hB
        simp only [DiscretePoincare.box, Fintype.mem_piFinset] at ho
        refine mem_image.2 ⟨(SmallFieldBlocks.psi S.toDomSeq j y x (μ.succAbove 0),
          SmallFieldBlocks.psi S.toDomSeq j y x (μ.succAbove 1),
          SmallFieldBlocks.psi S.toDomSeq j y x (μ.succAbove 2)),
          by simpa only [mem_product] using ⟨ho _, ho _, ho _⟩, ?_⟩
        have hoμ : SmallFieldBlocks.psi S.toDomSeq j y x μ = S.L ^ j - 1 := by
          have e : x μ - y μ = (half S.L j : ℕ) := by rw [hμ, add_sub_cancel_left]
          have e' : ((half S.L j : ℕ) : ZMod (SequenceAverages.N0 S)).valMinAbs = half S.L j := by
            simpa using valMinAbs_intCast (N := SequenceAverages.N0 S) (t := half S.L j)
              (by omega) (by omega)
          rw [SmallFieldBlocks.psi, e]
          change (((half S.L j : ℕ) : ZMod (SequenceAverages.N0 S)).valMinAbs +
            half S.L j).toNat = _
          rw [e']
          omega
        rw [phiB, ← hoμ, bx_self, phi_psi hB]
    _ ≤ _ := card_image_le.trans (by simp [card_product, pow_succ, mul_assoc])

/-- **The support of the weight**: the coordinate in the direction `μ` is that of the last points of
the block, and the others are at a distance of less than `r`. -/
theorem faceWeight_ne_zero (hj : 1 ≤ j) (h : faceWeight S j y μ x ≠ 0) :
    x μ = y μ + (half S.L j : ℕ) ∧ ∀ ν ≠ μ, cd (x ν - y ν) < half S.L j := by
  rw [faceWeight] at h
  split_ifs at h with hμ
  swap
  · exact absurd rfl h
  refine ⟨hμ, fun ν hν ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hν
  have h0 := (prod_ne_zero_iff.1 (right_ne_zero_of_mul h)) i (mem_univ i)
  by_contra hc
  refine h0 (max_eq_left (sub_nonpos.2 ?_))
  rw [one_le_div (by exact_mod_cast one_le_half hj)]
  exact_mod_cast not_lt.1 hc

/-- **The support of the weight and its neighbours in the transverse directions lie over the
face.** -/
theorem mem_faceSites_of_faceWeight_ne_zero (hj : 1 ≤ j) {ν : Fin 4} (hν : ν ≠ μ)
    (h : faceWeight S j y μ x ≠ 0 ∨
      faceWeight S j y μ (x + unit (SequenceAverages.N0 S) ν) ≠ 0) :
    x ∈ faceSites S j y μ ∧ x + unit (SequenceAverages.N0 S) ν ∈ faceSites S j y μ := by
  have hμ : (x + unit (SequenceAverages.N0 S) ν) μ = x μ := by
    simp [unit, Pi.single_eq_of_ne hν.symm]
  have hone : cd (1 : ZMod (SequenceAverages.N0 S)) ≤ 1 := by
    simpa using cd_intCast_le (N := SequenceAverages.N0 S) 1
  have hs : ∀ ν', cd ((x + unit (SequenceAverages.N0 S) ν) ν' - x ν') ≤ 1 := fun ν' ↦ by
    by_cases h' : ν' = ν
    · subst h'
      simpa [unit] using hone
    · simp [unit, Pi.single_eq_of_ne h', cd_zero]
  simp only [faceSites, mem_filter, mem_univ, true_and, hμ]
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := faceWeight_ne_zero hj h
  · refine ⟨⟨h1, fun ν' hν' ↦ (h2 ν' hν').le⟩, h1, fun ν' hν' ↦ ?_⟩
    have := cd_sub_le ((x + unit (SequenceAverages.N0 S) ν) ν') (x ν') (y ν')
    have := hs ν'
    have := h2 ν' hν'
    omega
  · rw [hμ] at h1
    refine ⟨⟨h1, fun ν' hν' ↦ ?_⟩, h1, fun ν' hν' ↦ (h2 ν' hν').le⟩
    have := cd_sub_le (x ν') ((x + unit (SequenceAverages.N0 S) ν) ν') (y ν')
    have := cd_sub_comm (x ν') ((x + unit (SequenceAverages.N0 S) ν) ν')
    have := hs ν'
    have := h2 ν' hν'
    omega

theorem mem_faceSites_of_ne_zero (hj : 1 ≤ j) (h : faceWeight S j y μ x ≠ 0) :
    x ∈ faceSites S j y μ :=
  mem_filter.2 ⟨mem_univ _, (faceWeight_ne_zero hj h).1,
    fun ν hν ↦ ((faceWeight_ne_zero hj h).2 ν hν).le⟩

/-- **The transverse difference of the weight is at most `3`.** -/
theorem abs_faceWeight_add_unit_sub_le (hj : 1 ≤ j) {ν : Fin 4} (hν : ν ≠ μ) :
    |faceWeight S j y μ (x + unit (SequenceAverages.N0 S) ν) - faceWeight S j y μ x| ≤ 3 := by
  have hr : (1 : ℝ) ≤ half S.L j := by exact_mod_cast one_le_half (S := S) hj
  have hodd : (2 * half S.L j + 1 : ℝ) = (S.L ^ j : ℕ) := by
    exact_mod_cast two_half_add_one S.L_odd j
  have hμ : (x + unit (SequenceAverages.N0 S) ν) μ = x μ := by
    simp [unit, Pi.single_eq_of_ne hν.symm]
  rw [faceWeight, faceWeight, hμ]
  split_ifs
  swap
  · norm_num
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hν
  rw [← mul_sub, abs_mul, Nat.abs_cast, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun i' ↦ hatFactor _ (x (μ.succAbove i') - _)) (mem_univ i)]
  have hp : ∏ i' ∈ univ.erase i, hatFactor (half S.L j)
        ((x + unit (SequenceAverages.N0 S) (μ.succAbove i)) (μ.succAbove i') - y (μ.succAbove i')) =
      ∏ i' ∈ univ.erase i, hatFactor (half S.L j)
        (x (μ.succAbove i') - y (μ.succAbove i')) :=
    prod_congr rfl fun i' hi' ↦ by
      have : μ.succAbove i' ≠ μ.succAbove i := fun e ↦
        (mem_erase.1 hi').1 (Fin.succAbove_right_injective e)
      simp [unit, Pi.single_eq_of_ne this]
  have hi : (x + unit (SequenceAverages.N0 S) (μ.succAbove i)) (μ.succAbove i) - y (μ.succAbove i) =
      x (μ.succAbove i) - y (μ.succAbove i) + 1 := by
    simp only [unit, Pi.add_apply, Pi.single_eq_same]; ring
  rw [hp, hi, ← sub_mul, abs_mul]
  have h1 := abs_hatFactor_add_one_sub_le (half S.L j) (x (μ.succAbove i) - y (μ.succAbove i))
  have h2 : |∏ i' ∈ univ.erase i, hatFactor (half S.L j)
      (x (μ.succAbove i') - y (μ.succAbove i'))| ≤ 1 := by
    rw [abs_of_nonneg (prod_nonneg fun _ _ ↦ hatFactor_nonneg _ _)]
    exact prod_le_one₀ (fun _ _ ↦ hatFactor_nonneg _ _) fun _ _ ↦ hatFactor_le_one _ _
  calc _ ≤ ((S.L ^ j : ℕ) : ℝ) * (1 / half S.L j * 1) := by gcongr
    _ ≤ 3 := by
      rw [mul_one, mul_one_div, div_le_iff₀ (by linarith), ← hodd]
      linarith

/-- The weight at the site of the offsets `(a, b, c, d)`. -/
theorem faceWeight_phiB (hj : j ≤ S.k) {a b c d : ℕ} (ha : a < 2 * S.L ^ j) :
    faceWeight S j y μ (phiB S j y μ a b c d) = if a + 1 = S.L ^ j then
      (S.L ^ j : ℕ) *
        (hatFactor (half S.L j) (((b : ℤ) - half S.L j : ℤ) : ZMod (SequenceAverages.N0 S)) *
        hatFactor (half S.L j) (((c : ℤ) - half S.L j : ℤ) : ZMod (SequenceAverages.N0 S)) *
        hatFactor (half S.L j) (((d : ℤ) - half S.L j : ℤ) : ZMod (SequenceAverages.N0 S)))
      else 0 := by
  have hodd := two_half_add_one S.L_odd j
  have hN := two_n_le S hj
  have hμ : phiB S j y μ a b c d μ = y μ + (half S.L j : ℕ) ↔ a + 1 = S.L ^ j := by
    simp only [phiB, phi, bx_same, add_right_inj]
    change (((a : ℤ) - half S.L j : ℤ) : ZMod (SequenceAverages.N0 S)) = _ ↔ _
    rw [Int.cast_sub, sub_eq_iff_eq_add, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add]
    constructor
    · intro h
      have := natCast_inj_lt S (by omega) (by omega) h
      omega
    · intro h
      congr 1
      omega
  simp only [faceWeight, hμ]
  congr 2
  simp only [Fin.prod_univ_three, phiB, phi, bx_succAbove, add_sub_cancel_left]
  rfl

/-- **The sum of the weight over the block of `y`, moved by `t < n` in the direction `μ`**, is
`n r³`. -/
theorem sum_faceWeight (hj1 : 1 ≤ j) (hj : j ≤ S.k) (hy : InLat S.L j y) {t : ℕ}
    (ht : t < S.L ^ j) : ∑ x ∈ Blk S.toDomSeq j y,
      faceWeight S j y μ (x + (t : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) μ) =
        (S.L : ℝ) ^ j * (half S.L j : ℝ) ^ 3 := by
  have hodd := two_half_add_one S.L_odd j
  have hN := two_n_le S hj
  have hs : ∀ a b c d, phiB S j y μ a b c d +
      (t : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) μ =
        phiB S j y μ (a + t) b c d := fun a b c d ↦ by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, phiB_succ0, ← ih, Nat.cast_succ, add_smul, one_smul, add_assoc]
  rw [sum_Blk_box S hj hy μ]
  simp only [hs]
  rw [sum_eq_single (S.L ^ j - 1 - t)]
  · have h : ∀ b c d, faceWeight S j y μ (phiB S j y μ (S.L ^ j - 1 - t + t) b c d) = _ :=
      fun b c d ↦ (faceWeight_phiB hj (by omega)).trans (ite_eq_left (by omega))
    simp only [h]
    simp only [← mul_sum, ← sum_mul]
    rw [show range (S.L ^ j) = range (2 * half S.L j + 1) by rw [hodd],
      sum_hatFactor (one_le_half hj1) (by omega)]
    push_cast
    ring
  · intro a ha hne
    have ha := mem_range.1 ha
    refine sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ ?_
    rw [faceWeight_phiB hj (by omega), ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- The sum of the weight over all sites is `n r³`. -/
theorem sum_univ_faceWeight (hj1 : 1 ≤ j) (hj : j ≤ S.k) (hy : InLat S.L j y) :
    ∑ x, faceWeight S j y μ x = (S.L : ℝ) ^ j * (half S.L j : ℝ) ^ 3 := by
  have h := sum_faceWeight (μ := μ) hj1 hj hy (pow_pos S.Lpos j)
  simp only [Nat.cast_zero, zero_smul, add_zero] at h
  rw [← h]
  refine (sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
  by_contra h0
  exact hx (mem_Blk_of_mem_faceSites hj hy (mem_faceSites_of_ne_zero hj1 h0)).1

/-- **The straight average of `faceWeight · w`** at the bond `(y, μ)` is `(r/n)³ w`. -/
theorem Qt_faceWeight {N : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k) (hy : InLat S.L j y)
    (A : Form1 N (SequenceAverages.N0 S)) (w : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ x, A μ x = (faceWeight S j y μ x : ℂ) • w) :
    Qt S A j y μ = (((half S.L j : ℝ) / (S.L : ℝ) ^ j) ^ 3 : ℝ) • w := by
  have hL : ((S.L : ℂ)) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  unfold Qt
  rw [sum_comm]
  simp only [hA, ← sum_smul, ← Complex.ofReal_sum]
  rw [sum_congr rfl fun t ht ↦ by rw [sum_faceWeight hj1 hj hy (mem_range.1 ht)], sum_const,
    card_range, smul_smul, ← Complex.coe_smul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  field_simp

end SequenceOperators

end CoreLean
