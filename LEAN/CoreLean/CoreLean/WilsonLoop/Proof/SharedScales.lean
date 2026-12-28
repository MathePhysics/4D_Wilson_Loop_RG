module

public import CoreLean.WilsonLoop.Core.LabelNoLargeFieldsAt
public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# Matched labels, birth scales and young labels at the shared scales of two runs

[WL] (`sec:two-runs`, `sec:matched-decomposition`) compares run A, stopped after `K'` steps, with
run B, stopped after `K' + 1` steps, whose step `k + 1` makes its choices at the shared scale `k`
of the step `k` of run A.  Matched terms have the same labels at the shared scales `j ≥ 1`
(Supplement `S-lem:matched-terms`, `Label.AgreeShifted`, `Core/LabelShift.lean`), and the extra
step of run B is trivial on them, `Z^B_1 = ∅`.

This file shows that each of two such labels determines the other, and that their birth scales
(Supplement `S-def:matched-terms`(iii), `Label.birthScale`) and their young labels ([WL]
`eq:young-old`, `Label.IsYoung`) agree, the scales of run B being shifted by one: the history of a
component of run A is, shifted by one scale, the history of the corresponding part of the region of
run B.

## Main statements

* `blockPreimage_injective`: the preimage under the blocking is injective.
* `Label.AgreeShifted.left_unique`, `Label.AgreeShifted.right_unique`: the label of run A is fixed
  by the label of run B which agrees with it at the shared scales, and the label of run B with no
  large field at the extra step by that of run A; agreement at the shared scales is the graph of
  the shift of the labels of run A to those of run B with a trivial extra step.
* `Label.AgreeShifted.Z_eq_empty`: the shift of a label without large fields has none.
* `Label.exists_mem_largeComponents_birthScale_le`: a site of the region of large fields at the
  scale `b` lies in a component born at the latest at `b`.
* `Label.AgreeShifted.birthScale_blockPreimage`: if the extra step of run B is trivial
  (`Z^B_1 = ∅`), the preimage of a nonempty set is born one scale later, at the same shared scale.
* `Label.AgreeShifted.not_isYoung_succ`: a label of run A which is not young at the scale `j` has a
  matched label of run B which is not young at the scale `j + 1`.
* `Label.AgreeShifted.isYoung_succ_iff`: if the extra step of run B is trivial, the label of run B
  is young at the scale `j + 1` iff that of run A is young at the scale `j`.

## References

* [WL] `lem:matched-decomposition`, `eq:young-old`, `cor:unmatched-old`,
  `thm:lf-comparison` and the proof of `thm:cauchy` in `sec:cauchy-proof`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The preimage under the blocking -/

/-- **The preimage under the blocking is injective**: the blocking is onto
(`blockSite_surjective`). -/
theorem blockPreimage_injective {n m s : ℕ} [NeZero n] (h : s * m = n)
    (hs : Odd s) : Function.Injective (blockPreimage (m := m) s n) := fun Y Y' hY ↦ by
  ext y
  obtain ⟨x, rfl⟩ := blockSite_surjective h hs y
  rw [← mem_blockPreimage, hY, mem_blockPreimage]

@[simp]
theorem blockPreimage_empty {n m s : ℕ} [NeZero n] :
    blockPreimage (m := m) s n ∅ = ∅ := by
  ext x
  simp

namespace Label

/-! ### Components born at the latest at a scale -/

section Components

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- A site of the region of large fields at a scale `b ≤ ord` lies in a component of `Z_ord` born
at the latest at `b`. -/
theorem exists_mem_largeComponents_birthScale_le {b : ℕ} (hb : b ≤ ord) {x : Site C.size}
    (hx : x ∈ ℓ.Z b) :
    ∃ Y ∈ ℓ.largeComponents, ℓ.birthScale ((C.pi ord ℓ.ord_le).unionSites Y) ≤ b := by
  obtain ⟨Y, hY, hxY⟩ := ℓ.exists_mem_largeComponents_of_mem_Z (ℓ.Z_mono hb hx)
  exact ⟨Y, hY, birthScale_le ⟨x, mem_inter.2 ⟨hx, hxY⟩⟩⟩

variable {ℓ} in
/-- A component of `Z_ord` is born at the latest at the scale `ord`. -/
theorem birthScale_le_of_mem_largeComponents {Y : Finset (C.pi ord ℓ.ord_le).Idx}
    (hY : Y ∈ ℓ.largeComponents) : ℓ.birthScale ((C.pi ord ℓ.ord_le).unionSites Y) ≤ ord :=
  let ⟨z, hz⟩ := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hY)
  birthScale_le ⟨z, mem_inter.2 ⟨unionSites_subset_Z_of_mem_largeComponents hY hz, hz⟩⟩

end Components

/-! ### Birth scales at the shared scales -/

variable {C C' : CubeSystem} {ord : ℕ} {ℓA : Label C ord} {ℓB : Label C' (ord + 1)}

/-- **The birth scale at the shared scales** (Supplement `S-def:matched-terms`(iii)): if the
extra step of run B is trivial, `Z^B_1 = ∅`, the preimage under the blocking of a nonempty set of
sites of run A is born one scale later in run B, at the same shared scale.  It is to be used in the
comparison of the young pairs ([WL] `thm:lf-comparison` and `sec:cauchy-proof`,
`StoppingTerms.Matching.YoungPairBound`), where the history volumes and the attached weights of
matched components are compared scale by scale. -/
theorem AgreeShifted.birthScale_blockPreimage (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h1 : ℓB.Z 1 = ∅) {X : Finset (Site C.size)} (hX : X.Nonempty) :
    ℓB.birthScale (blockPreimage C.L C'.size X) = ℓA.birthScale X + 1 := by
  have hs := hC.size_eq.symm
  -- at the scales `j + 1 ≥ 2` the preimage meets `Z^B_{j+1}` iff `X` meets `Z^A_j`
  have key : ∀ j, 1 ≤ j →
      ((ℓB.Z (j + 1) ∩ blockPreimage C.L C'.size X).Nonempty ↔ (ℓA.Z j ∩ X).Nonempty) :=
    fun j hj ↦ by rw [h.Z_succ hj, ← blockPreimage_inter, blockPreimage_nonempty hs C.odd_L]
  have hXB := (blockPreimage_nonempty hs C.odd_L).2 hX
  have hbA := one_le_birthScale (ℓ := ℓA) hX
  refine le_antisymm (birthScale_le ((key _ hbA).2 (nonempty_inter_Z_birthScale hX))) ?_
  -- the preimage does not meet `Z^B_0 = ∅` nor `Z^B_1 = ∅`
  obtain ⟨j, hj⟩ : ∃ j, ℓB.birthScale (blockPreimage C.L C'.size X) = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 (one_le_birthScale hXB))
  have hne := nonempty_inter_Z_birthScale (ℓ := ℓB) hXB
  rw [hj] at hne ⊢
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [h1, empty_inter] at hne
    exact absurd hne not_nonempty_empty
  · exact Nat.succ_le_succ (birthScale_le ((key j hj1).1 hne))

/-! ### Young labels at the shared scales -/

/-- **An old label of run A has an old matched label of run B** ([WL] `eq:young-old`, with
Supplement `S-lem:matched-terms`): if `ℓA` is not young at the scale `j`, then `ℓB` is not young at
the scale `j + 1`, the same shared scale.  A component of `ℓA` born at `b < j` meets `Z^A_b`, and
a site of run B above a point of it lies in `Z^B_{b+1}`, hence in a component of `ℓB` born at the
latest at `b + 1`. -/
theorem AgreeShifted.not_isYoung_succ (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C') {j : ℕ}
    (hA : ¬ ℓA.IsYoung j) : ¬ ℓB.IsYoung (j + 1) := by
  simp only [IsYoung, not_forall, not_le, exists_prop] at hA ⊢
  obtain ⟨Y, hY, hb⟩ := hA
  have hne := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hY)
  obtain ⟨y, hy⟩ := nonempty_inter_Z_birthScale (ℓ := ℓA) hne
  obtain ⟨x, rfl⟩ := blockSite_surjective (n := C'.size) hC.size_eq.symm C.odd_L y
  have hx := (h.mem_Z_succ_iff (one_le_birthScale hne)).2 (mem_inter.1 hy).1
  obtain ⟨Y', hY', hb'⟩ := ℓB.exists_mem_largeComponents_birthScale_le
    (Nat.succ_le_succ (birthScale_le_of_mem_largeComponents hY)) hx
  exact ⟨Y', hY', by omega⟩

/-- **The young labels at the shared scales** ([WL] `eq:young-old`): if the extra step of run B
is trivial, `Z^B_1 = ∅`, then `ℓB` is young at the scale `j + 1` iff `ℓA` is young at the scale
`j`.  A component of `ℓB` born at `b' ≤ j` has `b' ≥ 2`, since `Z^B_0 = Z^B_1 = ∅`; with
`b' = i + 1`, the block of one of its points of `Z^B_{i+1}` lies in `Z^A_i`, hence in a component of
`ℓA` born at the latest at `i < j`. -/
theorem AgreeShifted.isYoung_succ_iff (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h1 : ℓB.Z 1 = ∅) {j : ℕ} : ℓB.IsYoung (j + 1) ↔ ℓA.IsYoung j := by
  refine ⟨not_imp_not.1 (h.not_isYoung_succ hC), fun hA ↦ ?_⟩
  by_contra hB
  simp only [IsYoung, not_forall, not_le, exists_prop] at hB
  obtain ⟨Y', hY', hb'⟩ := hB
  have hne := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hY')
  have hbo := birthScale_le_of_mem_largeComponents hY'
  obtain ⟨x, hx⟩ := nonempty_inter_Z_birthScale (ℓ := ℓB) hne
  -- the birth scale of the component is `i + 1` with `i ≥ 1`
  obtain ⟨i, hi⟩ : ∃ i, ℓB.birthScale ((C'.pi (ord + 1) ℓB.ord_le).unionSites Y') = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 (one_le_birthScale hne))
  rw [hi] at hx hb' hbo
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [h1] at hx
    exact notMem_empty _ (mem_inter.1 hx).1
  obtain ⟨Y, hY, hb⟩ := ℓA.exists_mem_largeComponents_birthScale_le (by omega)
    ((h.mem_Z_succ_iff hi1).1 (mem_inter.1 hx).1)
  exact absurd (hA Y hY) (by omega)

/-! ### The labels of matched terms determine each other -/

/-- **The label of run A is fixed by the label of run B** ([WL] `lem:matched-decomposition`,
Supplement `S-lem:matched-terms`): at the scale `0` all labels have the whole torus, at the scales
`j ≥ 1` the sets of run A are those whose preimages under the blocking are the sets of run B at
`j + 1`, and the relic regions of run A are those whose shifts are the relic regions of run B. -/
theorem AgreeShifted.left_unique {ℓA' : Label C ord}
    (hC : C.IsShift C') (h : ℓA.AgreeShifted ℓB) (h' : ℓA'.AgreeShifted ℓB) : ℓA = ℓA' := by
  have hi := blockPreimage_injective (m := C.size) hC.size_eq.symm C.odd_L
  have key : ∀ {X X' : ℕ → Finset (Site C.size)}, X 0 = X' 0 →
      (∀ j, 1 ≤ j → blockPreimage C.L C'.size (X j) = blockPreimage C.L C'.size (X' j)) →
      X = X' := fun h0 hj ↦ funext fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact h0
    · exact hi (hj j hj1)
  refine Label.ext (key (ℓA.Ω_zero.trans ℓA'.Ω_zero.symm) fun j hj ↦ ?_)
    (key (ℓA.Λ_zero.trans ℓA'.Λ_zero.symm) fun j hj ↦ ?_)
    (key (ℓA.S_zero.trans ℓA'.S_zero.symm) fun j hj ↦ ?_) ?_
  · rw [← h.Ω_succ j hj, h'.Ω_succ j hj]
  · rw [← h.Λ_succ j hj, h'.Λ_succ j hj]
  · rw [← h.S_succ j hj, h'.S_succ j hj]
  · refine Finset.image_injective (fun p q hpq ↦ ?_) (h.relics_eq.symm.trans h'.relics_eq)
    simp only [Prod.mk.injEq, add_left_inj] at hpq
    exact Prod.ext hpq.1 (hi hpq.2)

/-- **The label of run B with no large field at the extra step is fixed by the label of run A**
([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`): at the scales `0` and `1` it
has `Ω = Λ = 𝕋` and `S = ∅` (`Label.Ω_eq_univ_of_Z_eq_empty`), at the scales `j + 1 ≥ 2` and on
the relic regions it is the shift of the label of run A. -/
theorem AgreeShifted.right_unique {ℓB' : Label C' (ord + 1)}
    (h : ℓA.AgreeShifted ℓB) (h' : ℓA.AgreeShifted ℓB') (h1 : ℓB.Z 1 = ∅) (h1' : ℓB'.Z 1 = ∅) :
    ℓB = ℓB' := by
  have key : ∀ {X X' : ℕ → Finset (Site C'.size)}, (∀ j, j < 2 → X j = X' j) →
      (∀ j, 1 ≤ j → X (j + 1) = X' (j + 1)) → X = X' := fun h01 hj ↦ funext fun j ↦ by
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · exact h01 j hj2
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact hj i (by omega)
  refine Label.ext (key (fun j hj ↦ ?_) fun j hj ↦ ?_) (key (fun j hj ↦ ?_) fun j hj ↦ ?_)
    (key (fun j hj ↦ ?_) fun j hj ↦ ?_) (h.relics_eq.trans h'.relics_eq.symm)
  · rw [Ω_eq_univ_of_Z_eq_empty h1 (by omega), Ω_eq_univ_of_Z_eq_empty h1' (by omega)]
  · rw [h.Ω_succ j hj, h'.Ω_succ j hj]
  · rw [Λ_eq_univ_of_Z_eq_empty h1 (by omega), Λ_eq_univ_of_Z_eq_empty h1' (by omega)]
  · rw [h.Λ_succ j hj, h'.Λ_succ j hj]
  · rw [S_eq_empty_of_Z_eq_empty h1 (by omega), S_eq_empty_of_Z_eq_empty h1' (by omega)]
  · rw [h.S_succ j hj, h'.S_succ j hj]

/-- **A label of run B matched to a label without large fields has none** ([WL]
`lem:matched-decomposition`: the all-small-field terms are matched): if `Z^A_ord = ∅` and the
extra step of run B is trivial, `Z^B_{ord+1} = ∅`. -/
theorem AgreeShifted.Z_eq_empty
    (h : ℓA.AgreeShifted ℓB) (h1 : ℓB.Z 1 = ∅) (hA : ℓA.Z ord = ∅) : ℓB.Z (ord + 1) = ∅ := by
  rcases Nat.eq_zero_or_pos ord with rfl | hord
  · exact h1
  · rw [h.Z_succ hord, hA, blockPreimage_empty]

end Label

end WilsonLoop

end CoreLean
