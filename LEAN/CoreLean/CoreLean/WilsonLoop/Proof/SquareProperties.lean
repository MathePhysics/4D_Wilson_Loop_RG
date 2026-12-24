module

public import CoreLean.WilsonLoop.Proof.SmallLoops
public import CoreLean.WilsonLoop.Proof.ChordArc

@[expose] public section

/-!
# The chord–arc constant and the corner isolation; the square properties

This file completes the bounds of [WL] `lem:chord-arc` (`eq:chord-arc-bounds`) by the corner
isolation,

`Λ(C) ≤ max(2, P(C) / (2 δ(C))) ≤ max(2, P(C) / (2 r(C)))`,
`|𝒦(C)| ≤ P(C) / s(C) ≤ P(C) / (2 r(C))`,

and proves the counts of [WL] `lem:square-properties`(i), for loops on the torus in the form
of [WL] `prop:loops-on-torus`(v), with the periodic distance.

## Main results

* `CoreLean.WilsonLoop.Loop.chordArcLE_max_cornerIsolation`:
  `Λ(C) ≤ max(2, P(C) / (2 r(C)))`.
* `CoreLean.WilsonLoop.Loop.card_cornerIndices_le_div_cornerIsolation`:
  `|𝒦(C)| ≤ P(C) / (2 r(C))`.
* `CoreLean.WilsonLoop.Loop.ChordArcLE.card_sites_le`: the sites of `C` in a set of periodic
  diameter `D` are at most `2 Λ(C) (D + 1) + 1` ([WL] `lem:square-properties`(i)).
* `CoreLean.WilsonLoop.Loop.ChordArcLE.card_bonds_le`: the bonds of `C` which meet a set of
  periodic diameter `s`, for instance a closed cube of side `s`, are at most `2 Λ(C) (s + 1)`
  ([WL] `lem:square-properties`(i)).

## Implementation notes

[WL] `lem:square-properties`(i) is stated for a closed `ℓ^∞`-cube of side `s`; its proof uses
only that two points of the cube are at distance at most `s`, and so do the statements here.
A bond meets the set if one of its points, at an arc length `τ ∈ [m, m + 1]` for the bond `m`,
lies in it.  The proof in [WL] counts the bonds through their end sites in the cube ("a bond
which meets the cube has an end among them or is one of the two bonds at each end"), which is
not correct for a cube whose corners are not sites (a bond may cross a thin cube without an end
site in it); here the points of the bonds in the set are used instead, which gives the same
bound `2 Λ(C) (s + 1)`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- At most `L + 1` of the numbers `0, …, P - 1` have a representative modulo `P` in an
interval `[a, a + L]` of integers. -/
theorem card_le_of_mem_window {P L : ℕ} (a : ℤ) (S : Finset ℕ) (hS : ∀ i ∈ S, i < P)
    (h : ∀ i ∈ S, ∃ z : ℤ, a ≤ i + z * P ∧ (i : ℤ) + z * P ≤ a + L) :
    S.card ≤ L + 1 := by
  have hsub : S ⊆ (Finset.Icc a (a + L)).image fun j : ℤ ↦ (j % (P : ℤ)).toNat := by
    intro i hi
    obtain ⟨z, h1, h2⟩ := h i hi
    have hiP : (i : ℤ) < P := by exact_mod_cast hS i hi
    refine Finset.mem_image.2 ⟨(i : ℤ) + z * P, Finset.mem_Icc.2 ⟨h1, h2⟩, ?_⟩
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg i) hiP]
    exact Int.toNat_natCast i
  calc S.card ≤ ((Finset.Icc a (a + L)).image fun j : ℤ ↦ (j % (P : ℤ)).toNat).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc a (a + L)).card := Finset.card_image_le
    _ = L + 1 := by
        rw [Int.card_Icc]
        omega

namespace Loop

variable {C : Loop n}

/-! ### The chord–arc constant and the corner isolation ([WL] `lem:chord-arc`) -/

/-- **[WL] `lem:chord-arc`**, the third inequality of `eq:chord-arc-bounds`:
`Λ(C) ≤ max(2, P(C) / (2 r(C)))`, because `δ(C) ≥ r(C) > 0`. -/
theorem chordArcLE_max_cornerIsolation [NeZero n] (C : Loop n) :
    C.ChordArcLE (max 2 ((C.perimeter : ℝ) / (2 * C.cornerIsolation))) := by
  refine C.chordArcLE_max.mono (max_le_max le_rfl ?_)
  have hr := C.cornerIsolation_pos
  have hrδ : C.cornerIsolation ≤ C.separation := C.cornerIsolation_le_min.trans (min_le_right _ _)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

/-- **[WL] `lem:chord-arc`**, the bound on the corners in `eq:chord-arc-bounds`:
`|𝒦(C)| ≤ P(C) / s(C) ≤ P(C) / (2 r(C))`, because `s(C) ≥ 2 r(C) > 0`. -/
theorem card_cornerIndices_le_div_cornerIsolation [NeZero n] (C : Loop n) :
    (C.cornerIndices.card : ℝ) ≤ (C.perimeter : ℝ) / (2 * C.cornerIsolation) := by
  refine C.card_cornerIndices_le_div.trans ?_
  have hr := C.cornerIsolation_pos
  have hrs : C.cornerIsolation ≤ (C.shortestSegment : ℝ) / 2 :=
    C.cornerIsolation_le_min.trans (min_le_left _ _)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

/-! ### The square properties ([WL] `lem:square-properties`(i)) -/

/-- The bound `Λ(C) ≤ Λ` holds for all arc lengths in the closed interval `[0, P(C)]`: the
point at the arc length `P(C)` is the initial point translated by a period. -/
theorem ChordArcLE.le_of_le_perimeter [NeZero n] {Λ : ℝ} (hΛ : C.ChordArcLE Λ) {t t' : ℝ}
    (ht : 0 ≤ t) (htP : t ≤ C.perimeter) (ht' : 0 ≤ t') (htP' : t' ≤ C.perimeter) :
    C.arcDist t t' ≤ Λ * torusDist n (C.point t) (C.point t') := by
  have hP : (0 : ℝ) < C.perimeter := by exact_mod_cast C.perimeter_pos
  -- replace the arc length `P(C)` by `0`
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ C.perimeter → ∃ v : ℝ, 0 ≤ v ∧ v < C.perimeter ∧
      (∀ w : ℝ, 0 ≤ w → w ≤ C.perimeter → C.arcDist u w = C.arcDist v w) ∧
      ∃ k : Fin 4 → ℤ, C.point u = C.point v + periodShift n k := by
    intro u hu huP
    rcases huP.lt_or_eq with hlt | heq
    · exact ⟨u, hu, hlt, fun _ _ _ ↦ rfl, 0, by rw [periodShift_zero, add_zero]⟩
    · refine ⟨0, le_rfl, hP, fun w hw0 hwP ↦ ?_, C.winding, ?_⟩
      · unfold arcDist
        rw [heq, abs_of_nonneg (sub_nonneg.2 hwP), zero_sub, abs_neg, abs_of_nonneg hw0,
          sub_sub_cancel, min_comm]
      · rw [heq, ← C.point_add_perimeter le_rfl, zero_add]
  obtain ⟨v, hv, hvP, hav, k, hk⟩ := key t ht htP
  obtain ⟨v', hv', hvP', hav', k', hk'⟩ := key t' ht' htP'
  have hsymm : ∀ a b : ℝ, C.arcDist a b = C.arcDist b a := fun a b ↦ by
    unfold arcDist
    rw [abs_sub_comm]
  rw [hav t' ht' htP', hsymm, hav' v hv hvP.le, hsymm, hk, hk', torusDist_add_periodShift,
    torusDist_add_periodShift_right]
  exact hΛ.2 v v' hv hvP hv' hvP'

/-- **[WL] `lem:square-properties`(i)**, the count of the sites: the sites of `C` whose points
are pairwise at periodic distance at most `D` are at most `2 Λ(C) (D + 1) + 1`; in fact at most
`2 Λ(C) D + 1` (`CoreLean.WilsonLoop.Loop.ChordArcLE.card_le`). -/
theorem ChordArcLE.card_sites_le {Λ D : ℝ} (hΛ : C.ChordArcLE Λ) (hD0 : 0 ≤ D)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < C.perimeter)
    (hD : ∀ i ∈ S, ∀ j ∈ S, torusDist n (C.point i) (C.point j) ≤ D) :
    (S.card : ℝ) ≤ 2 * Λ * (D + 1) + 1 := by
  have := hΛ.card_le hD0 S hS hD
  nlinarith [hΛ.1]

/-- **[WL] `lem:square-properties`(i)**, the count of the bonds: if `Λ(C) ≤ Λ`, the bonds of
`C` which meet a set of periodic diameter at most `s`, for instance a closed cube of side `s`,
are at most `2 Λ (s + 1)`.  The bonds are given by their indices `m < P(C)`, and `τ m ∈ [m, m+1]`
is the arc length of a point of the bond `m` in the set; the hypothesis is that these points
are pairwise at periodic distance at most `s`.

All these points lie within the distance `Λ s` along the loop from one of them, so that the
bonds lie in an arc of `2 Λ s + 1` bonds' length, which contains at most `2 Λ s + 2` initial
sites. -/
theorem ChordArcLE.card_bonds_le [NeZero n] {Λ s : ℝ} (hΛ : C.ChordArcLE Λ) (hs : 0 ≤ s)
    (S : Finset ℕ) (hS : ∀ m ∈ S, m < C.perimeter) (τ : ℕ → ℝ)
    (hτ : ∀ m ∈ S, (m : ℝ) ≤ τ m ∧ τ m ≤ m + 1)
    (hd : ∀ m ∈ S, ∀ m' ∈ S, torusDist n (C.point (τ m)) (C.point (τ m')) ≤ s) :
    (S.card : ℝ) ≤ 2 * Λ * (s + 1) := by
  have hΛ2 := hΛ.1
  have hΛs : 0 ≤ Λ * s := mul_nonneg (by linarith) hs
  rcases S.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    nlinarith
  have hP : (0 : ℝ) < C.perimeter := by exact_mod_cast C.perimeter_pos
  have hτP : ∀ m ∈ S, 0 ≤ τ m ∧ τ m ≤ C.perimeter := fun m hm ↦ by
    have h1 := hτ m hm
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ C.perimeter := by exact_mod_cast hS m hm
    push_cast at h2
    exact ⟨(Nat.cast_nonneg m).trans h1.1, by linarith⟩
  set τ₀ := τ m₀
  set L := ⌊2 * (Λ * s) + 1⌋₊
  have hcard : S.card ≤ L + 1 := by
    refine card_le_of_mem_window ⌈τ₀ - Λ * s - 1⌉ S hS fun m hm ↦ ?_
    have harc : C.arcDist τ₀ (τ m) ≤ Λ * s :=
      (hΛ.le_of_le_perimeter (hτP m₀ hm₀).1 (hτP m₀ hm₀).2 (hτP m hm).1 (hτP m hm).2).trans
        (mul_le_mul_of_nonneg_left (hd m₀ hm₀ m hm) (by linarith))
    have hm1 := hτ m hm
    have hm01 := hτP m₀ hm₀
    have hmP := hτP m hm
    -- the representative `m + z P` lies in `[τ₀ - Λ s - 1, τ₀ + Λ s]`
    obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, τ₀ - Λ * s - 1 ≤ (m : ℝ) + z * C.perimeter ∧
        (m : ℝ) + z * C.perimeter ≤ τ₀ + Λ * s := by
      unfold arcDist at harc
      rcases min_le_iff.1 harc with h | h
      · refine ⟨0, ?_, ?_⟩ <;> push_cast <;> linarith [abs_le.1 (h.trans le_rfl),
          le_abs_self (τ₀ - τ m), neg_abs_le (τ₀ - τ m)]
      · rcases le_total τ₀ (τ m) with hle | hle
        · rw [abs_of_nonpos (by linarith)] at h
          refine ⟨-1, ?_, ?_⟩ <;> push_cast <;> linarith
        · rw [abs_of_nonneg (by linarith)] at h
          refine ⟨1, ?_, ?_⟩ <;> push_cast <;> linarith
    refine ⟨z, Int.ceil_le.2 (by push_cast; exact hz1), ?_⟩
    have h1 : ((m + z * C.perimeter : ℤ) : ℝ) - ⌈τ₀ - Λ * s - 1⌉ ≤ 2 * (Λ * s) + 1 := by
      have := Int.le_ceil (τ₀ - Λ * s - 1)
      push_cast
      linarith
    have h2 : (m + z * C.perimeter : ℤ) - ⌈τ₀ - Λ * s - 1⌉ ≤ (L : ℤ) := by
      rw [Int.natCast_floor_eq_floor (by positivity)]
      exact Int.le_floor.2 (by push_cast at h1 ⊢; linarith)
    linarith
  have hL : (L : ℝ) ≤ 2 * (Λ * s) + 1 := Nat.floor_le (by positivity)
  have : (S.card : ℝ) ≤ L + 1 := by exact_mod_cast hcard
  nlinarith

end Loop

end WilsonLoop

end CoreLean
