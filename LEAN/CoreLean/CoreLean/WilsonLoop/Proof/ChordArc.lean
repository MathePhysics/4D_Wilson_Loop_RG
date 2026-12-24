module

public import CoreLean.WilsonLoop.Proof.ChordBelowArc

@[expose] public section

/-!
# Counting the sites of a loop in a small set

The chord–arc constant of a loop bounds the distance along the loop by the distance on the
torus, and so the number of the sites of the loop in a set of small diameter.  This file proves
the count of [WL] `lem:arcs-around-set`(i): the sites of a loop `C` in a set of
`ℓ^∞`-diameter `D`, in the periodic distance, are at most `2 Λ(C) D + 1`.  Of
[WL] `lem:arcs-around-set`(ii) it proves the last step only; the gaps of the set and its
shortest arc `I(S)` are not defined here.

## Main results

* `CoreLean.WilsonLoop.card_le_of_cyclic_dist_le`: at most `2 m + 1` indices modulo `P` are
  within the cyclic distance `m` of a given one.
* `CoreLean.WilsonLoop.Loop.ChordArcLE.card_le`: the count of [WL] `lem:arcs-around-set`(i).
* `CoreLean.WilsonLoop.Loop.ChordArcLE.arcDist_le`: the set lies in the arc `A` of `2 Λ D` bonds
  around each of its sites ([WL] `lem:arcs-around-set`(i), `S ⊂ A`).
* `CoreLean.WilsonLoop.Loop.torusDist_le_of_arcDist_le`,
  `CoreLean.WilsonLoop.Loop.ChordArcLE.torusDist_le`: the points of that arc are within the
  distance `Λ D` of the site (the last step of the proof of [WL] `lem:arcs-around-set`(ii)).
* `CoreLean.WilsonLoop.Loop.ChordArcLE.half_le_torusDist`: [WL] `lem:long-arcs`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- At most `2 m + 1` of the numbers `0, …, P - 1` are within the cyclic distance `m` of a given
one. -/
theorem card_le_of_cyclic_dist_le {P m i₀ : ℕ} (hi₀ : i₀ < P) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < P)
    (hdist : ∀ i ∈ S, |(i₀ : ℤ) - i| ≤ m ∨ (P : ℤ) - |(i₀ : ℤ) - i| ≤ m) :
    S.card ≤ 2 * m + 1 := by
  have hsub : S ⊆ (Finset.Icc (-(m : ℤ)) m).image fun d ↦ (((i₀ : ℤ) + d) % P).toNat := by
    intro i hi
    have hiP := hS i hi
    have hi₀' : (i₀ : ℤ) < P := by exact_mod_cast hi₀
    have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    have hiP' : (i : ℤ) < P := by exact_mod_cast hiP
    have hmod : ((i : ℤ) % P).toNat = i := by
      rw [Int.emod_eq_of_lt hi0 hiP']
      exact Int.toNat_natCast i
    rw [Finset.mem_image]
    rcases hdist i hi with h | h
    · refine ⟨(i : ℤ) - i₀, Finset.mem_Icc.2 ?_, ?_⟩
      · have := abs_le.1 h
        constructor <;> omega
      · rw [add_sub_cancel]
        exact hmod
    · rcases le_total (i₀ : ℤ) i with hle | hle
      · rw [abs_of_nonpos (by linarith)] at h
        refine ⟨(i : ℤ) - i₀ - P, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩, ?_⟩
        have e : (i₀ : ℤ) + ((i : ℤ) - i₀ - P) = i + (-1) * P := by ring
        rw [e, Int.add_mul_emod_self_right]
        exact hmod
      · rw [abs_of_nonneg (by linarith)] at h
        refine ⟨(i : ℤ) - i₀ + P, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩, ?_⟩
        have e : (i₀ : ℤ) + ((i : ℤ) - i₀ + P) = i + 1 * P := by ring
        rw [e, Int.add_mul_emod_self_right]
        exact hmod
  calc S.card ≤ ((Finset.Icc (-(m : ℤ)) m).image fun d ↦ (((i₀ : ℤ) + d) % P).toNat).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(m : ℤ)) m).card := Finset.card_image_le
    _ = 2 * m + 1 := by
        rw [Int.card_Icc]
        omega

namespace Loop

/-- **[WL] `lem:arcs-around-set`(i)**, the count of the sites: if `Λ(C) ≤ Λ`, then a set of
sites of the loop whose points are pairwise at periodic `ℓ^∞`-distance at most `D` has at most
`2 Λ D + 1` elements.  The sites are given by their indices `i < P(C)`. -/
theorem ChordArcLE.card_le {C : Loop n} {Λ D : ℝ} (hΛ : C.ChordArcLE Λ) (hD0 : 0 ≤ D)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < C.perimeter)
    (hD : ∀ i ∈ S, ∀ j ∈ S, torusDist n (C.point i) (C.point j) ≤ D) :
    (S.card : ℝ) ≤ 2 * Λ * D + 1 := by
  obtain ⟨hΛ2, hchord⟩ := hΛ
  have hΛD : 0 ≤ Λ * D := mul_nonneg (by linarith) hD0
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hcard : S.card ≤ 2 * ⌊Λ * D⌋₊ + 1 := by
    refine card_le_of_cyclic_dist_le (hS i₀ hi₀) S hS fun i hi ↦ ?_
    have h1 := hchord i₀ i (Nat.cast_nonneg _) (by exact_mod_cast hS i₀ hi₀)
      (Nat.cast_nonneg _) (by exact_mod_cast hS i hi)
    have h2 : C.arcDist i₀ i ≤ Λ * D :=
      h1.trans (mul_le_mul_of_nonneg_left (hD i₀ hi₀ i hi) (by linarith))
    have h3 : ((min |(i₀ : ℤ) - i| ((C.perimeter : ℤ) - |(i₀ : ℤ) - i|) : ℤ) : ℝ) ≤ Λ * D := by
      have : ((min |(i₀ : ℤ) - i| ((C.perimeter : ℤ) - |(i₀ : ℤ) - i|) : ℤ) : ℝ) =
          C.arcDist i₀ i := by
        simp [arcDist, Int.cast_min, Int.cast_abs]
      rw [this]
      exact h2
    have h4 : min |(i₀ : ℤ) - i| ((C.perimeter : ℤ) - |(i₀ : ℤ) - i|) ≤ (⌊Λ * D⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor hΛD]
      exact Int.le_floor.2 h3
    exact min_le_iff.1 h4
  have h5 : ((2 * ⌊Λ * D⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Λ * D + 1 := by
    have := Nat.floor_le hΛD
    push_cast
    linarith
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ ((2 * ⌊Λ * D⌋₊ + 1 : ℕ) : ℝ)).trans h5

/-- **[WL] `lem:arcs-around-set`(i)**, `S ⊂ A`: two sites of a loop at periodic distance at most
`D` are at distance at most `Λ D` along the loop. -/
theorem ChordArcLE.arcDist_le {C : Loop n} {Λ D : ℝ} (hΛ : C.ChordArcLE Λ) {i j : ℕ}
    (hi : i < C.perimeter) (hj : j < C.perimeter)
    (hD : torusDist n (C.point i) (C.point j) ≤ D) : C.arcDist i j ≤ Λ * D :=
  (hΛ.2 i j (Nat.cast_nonneg _) (by exact_mod_cast hi) (Nat.cast_nonneg _)
    (by exact_mod_cast hj)).trans (mul_le_mul_of_nonneg_left hD (by linarith [hΛ.1]))

/-- A point at distance at most `R` along the loop from a point `x₀` is within the periodic
distance `R` of `x₀`, by [WL] `eq:chord-below-arc`.  With `R = Λ D` this is the last step of
the proof of [WL] `lem:arcs-around-set`(ii), for the points of the arc
`A = {x | d_C(x₀, x) ≤ Λ D}`; the other assertions of (ii), on the gaps of the set and its
shortest arc, are not proved here. -/
theorem torusDist_le_of_arcDist_le [NeZero n] (C : Loop n) {t₀ t : ℝ} {R : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀P : t₀ ≤ C.perimeter) (ht : 0 ≤ t) (htP : t ≤ C.perimeter) (h : C.arcDist t₀ t ≤ R) :
    torusDist n (C.point t₀) (C.point t) ≤ R :=
  (C.torusDist_point_le_arcDist ht₀ ht₀P ht htP).trans h

/-- If `Λ(C) ≤ Λ` and two sites `x₀`, `x` of a loop are at periodic distance at most `D`, then
every point of the loop which is no further from `x₀` along the loop than `x` is within the
periodic distance `Λ D` of `x₀`.  This is the last step of the proof of
[WL] `lem:arcs-around-set`(ii), for the points of an arc between `x₀` and a site of the set;
the other assertions of (ii) are not proved here. -/
theorem ChordArcLE.torusDist_le [NeZero n] {C : Loop n} {Λ D : ℝ} (hΛ : C.ChordArcLE Λ)
    {i₀ i : ℕ} (hi₀ : i₀ < C.perimeter) (hi : i < C.perimeter)
    (hD : torusDist n (C.point i₀) (C.point i) ≤ D) {t : ℝ} (ht : 0 ≤ t)
    (htP : t ≤ C.perimeter) (harc : C.arcDist i₀ t ≤ C.arcDist i₀ i) :
    torusDist n (C.point i₀) (C.point t) ≤ Λ * D :=
  C.torusDist_le_of_arcDist_le (Nat.cast_nonneg _) (by exact_mod_cast hi₀.le) ht htP
    (harc.trans (hΛ.arcDist_le hi₀ hi hD))

/-- **[WL] `lem:long-arcs`**: two sites of a loop which are half the loop apart along it are at
periodic distance at least `P(C) / (2 Λ)`: a piece which contains half of the loop cannot be
small.  Here `P(C)` is even, as on the tori of the construction
(`CoreLean.WilsonLoop.Loop.even_perimeter`). -/
theorem ChordArcLE.half_le_torusDist {C : Loop n} {Λ : ℝ} (hΛ : C.ChordArcLE Λ)
    (hP : Even C.perimeter) {i j : ℕ} (hj : j < C.perimeter) (hij : i + C.perimeter / 2 = j) :
    (C.perimeter : ℝ) / (2 * Λ) ≤ torusDist n (C.point i) (C.point j) := by
  obtain ⟨hΛ2, hchord⟩ := hΛ
  obtain ⟨h, hh⟩ := hP
  have hhalf : C.perimeter / 2 = h := by omega
  have hjR : (j : ℝ) = i + h := by
    rw [← hij, hhalf]
    push_cast
    ring
  have hPR : (C.perimeter : ℝ) = h + h := by exact_mod_cast hh
  have h1 := hchord i j (Nat.cast_nonneg _) (by exact_mod_cast (by omega : i < C.perimeter))
    (Nat.cast_nonneg _) (by exact_mod_cast hj)
  have h2 : C.arcDist i j = h := by
    unfold arcDist
    rw [hjR, hPR, show (i : ℝ) - (i + h) = -h by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg h)]
    simp
  rw [h2] at h1
  rw [div_le_iff₀ (by linarith), hPR]
  linarith

end Loop

end WilsonLoop

end CoreLean
