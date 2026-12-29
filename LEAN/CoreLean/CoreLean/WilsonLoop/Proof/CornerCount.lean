module

public import Mathlib.Data.List.GetD
public import CoreLean.WilsonLoop.Proof.Segments

/-!
# The number of corners of a loop

This file proves the bound `|𝒦(C)| ≤ P(C) / s(C)` of [WL] `lem:chord-arc`
(`eq:chord-arc-bounds`): every corner is followed by a segment of at least `s(C)` bonds, and
these segments make up one turn of the loop.

## Main definitions

* `CoreLean.WilsonLoop.Loop.cornerIndices`: the indices `1 ≤ i ≤ P(C)` of the corners.

## Main results

* `CoreLean.WilsonLoop.Loop.IsCornerAt.add_shortestSegment_le`: two corners of the lift are at
  least `s(C)` bonds apart.
* `CoreLean.WilsonLoop.Loop.card_corners_sub_one_mul_le`: an arc of `m` bonds contains at most
  `m / s(C) + 1` corners ([WL] `lem:cubes-along-arc`).
* `CoreLean.WilsonLoop.Loop.card_cornerIndices_mul_le`: `|𝒦(C)| s(C) ≤ P(C)`.
* `CoreLean.WilsonLoop.Loop.length_corners`, `CoreLean.WilsonLoop.Loop.length_corners_mul_le`:
  the same for the list `Loop.corners`, over which the normalisation sums.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n}

/-- Two corners of the lift of a loop are at least `s(C)` bonds apart. -/
theorem IsCornerAt.add_shortestSegment_le {c c' : ℕ} (hc : C.IsCornerAt c)
    (hc' : C.IsCornerAt c') (hlt : c < c') : c + C.shortestSegment ≤ c' := by
  obtain ⟨j, hseg⟩ := hc.exists_isSegment
  have hj : j ≤ c' := by
    by_contra hcon
    exact hseg.not_isCornerAt hlt (not_le.1 hcon) hc'
  have hs : C.shortestSegment ≤ j - c := C.shortestSegment_le (Or.inl ⟨c, j, hseg, rfl⟩)
  have := hseg.lt
  omega

/-- **[WL] `lem:cubes-along-arc`**, the straight pieces: an arc of `m` bonds contains at most
`m / s(C) + 1` corners, so that it consists of at most `m / s(C) + 2` straight pieces.  Here `T`
is a set of corners of the lift with indices in `[a, a + m]`. -/
theorem card_corners_sub_one_mul_le (C : Loop n) {a m : ℕ} (T : Finset ℕ)
    (hT : ∀ c ∈ T, C.IsCornerAt c ∧ a ≤ c ∧ c ≤ a + m) :
    (T.card - 1) * C.shortestSegment ≤ m := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set cmax := T.max' hne with hcmax
  have hmaxmem := T.max'_mem hne
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2)
      (T.erase cmax ×ˢ Finset.range C.shortestSegment : Finset (ℕ × ℕ)) := by
    rintro ⟨c, j⟩ hp ⟨c', j'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_erase] at hp hp'
    simp only at heq
    have hcc' : c = c' := by
      rcases lt_trichotomy c c' with hlt | he | hgt
      · have := (hT c hp.1.2).1.add_shortestSegment_le (hT c' hp'.1.2).1 hlt
        omega
      · exact he
      · have := (hT c' hp'.1.2).1.add_shortestSegment_le (hT c hp.1.2).1 hgt
        omega
    subst hcc'
    have : j = j' := by omega
    rw [this]
  have himage : ∀ p ∈ (T.erase cmax ×ˢ Finset.range C.shortestSegment : Finset (ℕ × ℕ)),
      p.1 + p.2 ∈ Finset.Ico a (a + m) := by
    rintro ⟨c, j⟩ hp
    obtain ⟨hc, hj⟩ := Finset.mem_product.1 hp
    obtain ⟨hcne, hcT⟩ := Finset.mem_erase.1 hc
    have hj' := Finset.mem_range.1 hj
    have hlt : c < cmax := lt_of_le_of_ne (T.le_max' c hcT) hcne
    have hnext := (hT c hcT).1.add_shortestSegment_le (hT cmax hmaxmem).1 hlt
    have h1 := (hT c hcT).2.1
    have h2 := (hT cmax hmaxmem).2.2
    exact Finset.mem_Ico.2 ⟨by simp only; omega, by simp only; omega⟩
  have hcard := Finset.card_le_card_of_injOn _ himage hinj
  rwa [Finset.card_product, Finset.card_range, Nat.card_Ico, Nat.add_sub_cancel_left,
    Finset.card_erase_of_mem hmaxmem] at hcard

/-- The indices `1 ≤ i ≤ P(C)` of the corners of a loop: every corner occurs once
([WL], before `lem:corners`). -/
def cornerIndices (C : Loop n) : Finset ℕ :=
  (Finset.Icc 1 C.perimeter).filter C.IsCornerAt

/-- The indices of the corners are the corners `x̃_i` of the lift with `i ≤ P(C)`. -/
theorem mem_cornerIndices {i : ℕ} : i ∈ C.cornerIndices ↔ i ≤ C.perimeter ∧ C.IsCornerAt i := by
  rw [cornerIndices, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩

/-- **[WL] `lem:chord-arc`**, `|𝒦(C)| ≤ P(C) / s(C)`: the number of the corners of a loop times
its shortest segment is at most its perimeter. -/
theorem card_cornerIndices_mul_le (C : Loop n) :
    C.cornerIndices.card * C.shortestSegment ≤ C.perimeter := by
  classical
  rcases C.cornerIndices.eq_empty_or_nonempty with he | hne
  · simp [he]
  set c₀ := C.cornerIndices.min' hne with hc₀
  have hmem : ∀ c ∈ C.cornerIndices, 1 ≤ c ∧ c ≤ C.perimeter ∧ C.IsCornerAt c := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_cornerIndices.1 hc
    exact ⟨h2.one_le, h1, h2⟩
  have hc₀mem := hmem c₀ (Finset.min'_mem _ hne)
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2)
      (C.cornerIndices ×ˢ Finset.range C.shortestSegment : Finset (ℕ × ℕ)) := by
    rintro ⟨c, j⟩ hp ⟨c', j'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    simp only at heq
    have hcc' : c = c' := by
      rcases lt_trichotomy c c' with hlt | he | hgt
      · have := (hmem c hp.1).2.2.add_shortestSegment_le (hmem c' hp'.1).2.2 hlt
        omega
      · exact he
      · have := (hmem c' hp'.1).2.2.add_shortestSegment_le (hmem c hp.1).2.2 hgt
        omega
    subst hcc'
    have : j = j' := by omega
    rw [this]
  have himage : ∀ p ∈ (C.cornerIndices ×ˢ Finset.range C.shortestSegment : Finset (ℕ × ℕ)),
      p.1 + p.2 ∈ Finset.Ico c₀ (c₀ + C.perimeter) := by
    rintro ⟨c, j⟩ hp
    obtain ⟨hc, hj⟩ := Finset.mem_product.1 hp
    have hj' := Finset.mem_range.1 hj
    have hcge : c₀ ≤ c := Finset.min'_le _ c hc
    have hnext := (hmem c hc).2.2.add_shortestSegment_le hc₀mem.2.2.add_perimeter
      (by have := (hmem c hc).2.1; have := hc₀mem.1; omega)
    exact Finset.mem_Ico.2 ⟨by simp only; omega, by simp only; omega⟩
  have hcard := Finset.card_le_card_of_injOn _ himage hinj
  rwa [Finset.card_product, Finset.card_range, Nat.card_Ico, Nat.add_sub_cancel_left] at hcard

/-- The pairs of the orientations of consecutive bonds, by their indices. -/
theorem zip_orients_rotate (C : Loop n) :
    C.orients.zip (C.orients.rotate 1) =
      (List.range C.perimeter).map fun i ↦ (C.orientAt i, C.orientAt (i + 1)) := by
  have hlen := C.length_orients
  have hpos : 0 < C.perimeter := lt_of_lt_of_le (by norm_num) C.three_le
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
  have hi : i < C.perimeter := by simpa using h2
  have hi' : i < C.orients.length := hlen ▸ hi
  have hmod : (i + 1) % C.perimeter < C.orients.length := by
    rw [hlen]
    exact Nat.mod_lt _ hpos
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_rotate,
    orientAt, hlen, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem _ _ hmod]

/-- The list `Loop.corners` has one entry for each corner of the loop. -/
theorem length_corners (C : Loop n) : C.corners.length = C.cornerIndices.card := by
  classical
  have h1 : C.corners.length =
      ((Finset.range C.perimeter).filter fun i ↦ C.orientAt i ≠ C.orientAt (i + 1)).card := by
    unfold corners
    rw [C.zip_orients_rotate, List.filter_map, List.length_map]
    simp [Finset.card, Finset.filter, Finset.range, Multiset.range, Function.comp_def]
  rw [h1]
  refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun i _ j _ h ↦ by omega)
    fun c hc ↦ ?_
  · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    have := Finset.mem_range.1 hi1
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, by simpa using hi2⟩
  · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hc1
    refine ⟨c - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by omega⟩
    have := hc2.2
    rwa [Nat.sub_add_cancel h1]

/-- The number of the entries of `Loop.corners` times the shortest segment is at most the
perimeter ([WL] `eq:chord-arc-bounds`). -/
theorem length_corners_mul_le (C : Loop n) :
    C.corners.length * C.shortestSegment ≤ C.perimeter := by
  rw [C.length_corners]
  exact C.card_cornerIndices_mul_le

/-- `|𝒦(C)| ≤ P(C) / s(C)` ([WL] `eq:chord-arc-bounds`). -/
theorem card_cornerIndices_le_div (C : Loop n) :
    (C.cornerIndices.card : ℝ) ≤ (C.perimeter : ℝ) / C.shortestSegment := by
  rw [le_div_iff₀ (by exact_mod_cast C.shortestSegment_pos)]
  exact_mod_cast C.card_cornerIndices_mul_le

end Loop

end WilsonLoop

end CoreLean
