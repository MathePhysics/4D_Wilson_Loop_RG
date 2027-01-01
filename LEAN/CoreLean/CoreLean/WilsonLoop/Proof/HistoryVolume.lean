module

public import CoreLean.WilsonLoop.Core.Label

/-!
# Region histories — history volume, attached exponent, birth scale

[WL] `eq:history-quantities` follows a component `X` of `Z_{K'}` back through the relics
of treatments of the second class. The birth and volume depend only on an increasing family of
regions (`RegionHistory`), through the sets `Z_n ∩ X` at the earlier scales `n ≤ K'`.

* the *history volume* `P(X) = ∑_{n ≤ K'} L⁴ |Z_n ∩ X|_n` (`eq:history-quantities`), with
  `|Y|_n` the number of the points of the lattice `T^{(n)}` in `Y`;
* the *attached exponent* `∑_{n ≤ K'} C_{A,n} #_n(Z_n ∩ X)`, with `#_n(Y)` the number of the cubes
  of side `M R_n` (of the grid `𝗋_n`) in `Y`: the costs of the history collected per cube with
  constants `C_{A,n}`.  [WL] `eq:attached-weight` takes `ω_A(X) = e^{C_w P(X)}`, with
  `C_w = C_fam + 1`, and the proof of `lem:term-bound` bounds the costs of the local terms per
  cube in this way: every exponent with `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` is at most `C_w P(X)`, with
  equality when `C_{A,n} = C_w L⁴ (M R_n)⁴` and the sets `Z_n ∩ X` are unions of cubes of `𝗋_n`;
* the *birth scale* read from the label, the least scale at which its region of large fields
  meets a nonempty `X`. This gives the label criterion for young pairs ([WL] `eq:young-old`).

This file defines these quantities for the labels of the Core (`CoreLean.WilsonLoop.Label`,
Core `def:label`), whose regions of large fields `Label.Z` increase with the scale, and proves
what [WL] reads off from them: `∑_n C_{A,n} #_n(Z_n ∩ X) ≤ C_w P(X)` if
`C_{A,n} ≤ C_w L⁴ (M R_n)⁴` (the end of the proof of `lem:term-bound`), and the count of
`cor:unmatched-old`: a component whose history begins at the scale `b` meets the region of large
fields at every scale from `b` to the stopping step, so that its history volume is at least the
number `K' + 1 - b` of these scales (indeed at least `L⁴ M⁴` times it).

## Main definitions

* `CoreLean.WilsonLoop.Scales.pointCount`: `|Y|_n`, the number of the points of `T^{(n)}` in a set
  of fine sites.
* `CoreLean.WilsonLoop.CubeSystem.rCubeCount`: `#_n(Y)`, the number of the cubes of `𝗋_n` in a set.
* `RegionHistory.birthScale`, `RegionHistory.historyVolume`, `RegionHistory.IsYoung` apply both to
  the regions of one label (`Label.toRegionHistory`) and to the regions along a genealogy.
* `CoreLean.WilsonLoop.Label.historyVolume`: the history volume `P(X)` ([WL]
  `eq:history-quantities`).
* `CoreLean.WilsonLoop.Label.attachedExponent`: the exponent `∑_n C_{A,n} #_n(Z_n ∩ X)` of the
  costs per cube ([WL] `eq:attached-weight`, `lem:term-bound`), for given constants `C_{A,n}`.
* `CoreLean.WilsonLoop.Label.birthScale` reads the first scale meeting `X` from the label.
* `CoreLean.WilsonLoop.Label.IsYoung`: every component of the region of large fields at the order
  of the label is born at a scale `≥ j` ([WL] `eq:young-old`).

## Main statements

* `CubeSystem.rCubeCount_mul_le_pointCount`, `CubeSystem.rCubeCount_mul_eq_pointCount`:
  `#_n(Y) (M R_n)⁴ ≤ |Y|_n`, with equality for a union of cubes of `𝗋_n`.
* `Label.attachedExponent_le_mul_historyVolume`: `∑_n C_{A,n} #_n(Z_n ∩ X) ≤ C_w P(X)` if
  `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` (the proof of [WL] `lem:term-bound`).
* `Scales.pointCount_biUnion`, `Label.historyVolume_biUnion`: `|Y|_n` and the history volume are
  additive over disjoint sets.
* `Label.biUnion_largeComponents`, `Label.pairwiseDisjoint_unionSites_largeComponents`: the
  components of the region of large fields at the order cover it, and are pairwise disjoint.
* `Label.historyVolume_inter_Z`, `Label.historyVolume_Z`: the history volume sees only the region
  of large fields at the order of the label, so that the history volume of that region is the
  history volume of the whole torus.
* `RegionHistory.Dominates` compares histories scale by scale. Enlarging the regions can only
  lower the birth and increase the volume. Youth for the larger history implies it for the smaller.
* `Label.nonempty_inter_Z_iff`: a nonempty set meets the region of large fields exactly at the
  scales from its birth scale on, since the regions grow.
* `Label.mul_le_historyVolume`, `Label.sub_birthScale_le_historyVolume`: **the count of [WL]
  `cor:unmatched-old`**: the history volume of a union of cubes of `π_{K'}` is at least `L⁴ M⁴`
  times, hence at least, the number of the scales from its birth to the stopping step.
* `Label.sub_le_historyVolume_of_birthScale_le`, `Label.exists_add_two_le_historyVolume`: the
  forms used for the unmatched terms (born at the shared scale `0`) and the old pairs (born before
  the scale `K' - m`).

## Implementation notes

* The sums run over the scales `n ∈ range (K' + 1)`; the scale `0` contributes nothing, since
  `Z₀ = ∅`.  To keep the sums free of proofs of `n ≤ k`, the counts `|Y|_n` and `#_n(Y)` are
  defined for every `n` and vanish for `n > k`.
* `#_n(Y)` counts the cubes of `𝗋_n` *contained* in `Y`.  [WL] (the paragraph after
  `eq:cross-bound`, with `#_n(Z_n)` "the number of its cubes of side `M R_n`") counts the cubes of
  which a region consists; for the labels of the construction, which have confined relic regions
  (`Label.ConfinedRelics`, a field of `StoppingTerms`), `Z_n` is a union of cubes of `𝗋_n` for
  `1 ≤ n` (`Label.ConfinedRelics.isUnion_r_Z`), and the two counts agree
  (`CubeSystem.rCubeCount_mul_eq_pointCount`: `#_n(Z_n) (M R_n)⁴ = |Z_n|_n`).  The bound
  `∑_n C_{A,n} #_n(Z_n ∩ X) ≤ C_w P(X)` uses only `#_n(Y) (M R_n)⁴ ≤ |Y|_n`
  (`CubeSystem.rCubeCount_mul_le_pointCount`), which holds for the inner count of every set.
* For every nonempty set the infimum in `Label.birthScale` is attained, since `Z_n = 𝕋` above
  the order of the label. Supplement `S-def:matched-terms`(iii) takes the least shared scale
  in the component's history, the minimum of the predecessor births at a merger. A treatment
  of the first class ends the history. A treatment of the second class continues it through
  the relic even when the new label erases earlier regions. The label can then give a later
  birth and a smaller volume (see `TermGenealogy.historyVolume_label_le_historyVolume`).

## References

* [WL] `sec:large-field-weight`: `eq:history-quantities`; `sec:uniform-bound`:
  `eq:attached-weight`, `lem:term-bound`, `eq:attached-condition`; `sec:matched-decomposition`:
  `lem:matched-decomposition`, `eq:young-old`, `cor:unmatched-old`.
* Supplement `S-def:matched-terms`(iii).
* Core `def:label`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The counts `|Y|_n` and `#_n(Y)` -/

/-- The points of a lattice in a union of sets are those in one of them. -/
theorem CubeGrid.pointsIn_biUnion {n : ℕ} [NeZero n] {ι : Type*} (c : CubeGrid n) (s : Finset ι)
    (f : ι → Finset (Site n)) :
    c.pointsIn (s.biUnion f) = s.biUnion fun i ↦ c.pointsIn (f i) := by
  ext z
  simp

namespace Scales

variable (S : Scales)

/-- **`|Y|_n`, the number of the points of the lattice `T^{(n)}` in a set `Y` of fine sites**
([WL] `eq:history-quantities`): the number of the cells of the scale `n` whose centres lie in `Y`;
`0` for `n > k`. -/
def pointCount (n : ℕ) (Y : Finset (Site S.size)) : ℕ :=
  if h : n ≤ S.k then #((S.cells n h).pointsIn Y) else 0

variable {S}

theorem pointCount_of_le {n : ℕ} (hn : n ≤ S.k) (Y : Finset (Site S.size)) :
    S.pointCount n Y = #((S.cells n hn).pointsIn Y) := by
  simp [pointCount, hn]

/-- `|Y|_n` increases with `Y`. -/
theorem pointCount_mono {n : ℕ} {Y Y' : Finset (Site S.size)} (h : Y ⊆ Y') :
    S.pointCount n Y ≤ S.pointCount n Y' := by
  unfold pointCount
  split_ifs
  exacts [card_le_card (CubeGrid.pointsIn_mono h), le_rfl]

@[simp]
theorem pointCount_empty (n : ℕ) : S.pointCount n ∅ = 0 := by
  simp [pointCount, CubeGrid.pointsIn]

/-- **`|Y|_n` is additive over disjoint sets.** -/
theorem pointCount_biUnion {ι : Type*} (n : ℕ) {s : Finset ι} {f : ι → Finset (Site S.size)}
    (hf : (s : Set ι).PairwiseDisjoint f) :
    S.pointCount n (s.biUnion f) = ∑ i ∈ s, S.pointCount n (f i) := by
  unfold pointCount
  split_ifs with hn
  · rw [CubeGrid.pointsIn_biUnion, card_biUnion]
    exact fun i hi j hj hij ↦ disjoint_left.2 fun z hz hz' ↦
      disjoint_left.1 (hf hi hj hij) (CubeGrid.mem_pointsIn.1 hz) (CubeGrid.mem_pointsIn.1 hz')
  · simp

end Scales

namespace CubeSystem

variable (C : CubeSystem)

/-- **`#_n(Y)`, the number of the cubes of side `M R_n` in a set `Y`** ([WL]
`eq:attached-weight`): the number of the cubes of the grid `𝗋_n` contained in `Y`; `0` for
`n > k`. -/
def rCubeCount (n : ℕ) (Y : Finset (Site C.size)) : ℕ :=
  if h : n ≤ C.k then #((C.r n h).inner Y) else 0

variable {C}

theorem rCubeCount_of_le {n : ℕ} (hn : n ≤ C.k) (Y : Finset (Site C.size)) :
    C.rCubeCount n Y = #((C.r n hn).inner Y) := by
  simp [rCubeCount, hn]

/-- For a union of cubes of `𝗋_n`, the count in [WL] `eq:history-quantities` uses exactly
the covering cubes of Core `eq:summed-step`. -/
theorem cubeCount_eq_card_cover {n : ℕ} (hn : n ≤ C.k) {X : Finset (C.pi n hn).Idx}
    (hX : (C.r n hn).IsUnion ((C.pi n hn).unionSites X)) :
    C.rCubeCount n ((C.pi n hn).unionSites X) =
      #(CubeGrid.cover (C.pi n hn) (C.r n hn) X) := by
  have hdvd := C.pi_side_dvd_r hn
  rw [rCubeCount_of_le hn]
  apply congrArg Finset.card
  apply Subset.antisymm
  · rw [← CubeGrid.unionSites_subset_unionSites, hX.unionSites_inner]
    exact CubeGrid.unionSites_subset_cover hdvd X
  · rw [CubeGrid.cover_subset_iff_unionSites hdvd, hX.unionSites_inner]

@[simp]
theorem rCubeCount_empty (n : ℕ) : C.rCubeCount n ∅ = 0 := by
  unfold rCubeCount
  split_ifs
  exacts [card_eq_zero.2 (CubeGrid.isUnion_empty.inner_eq_empty_iff.2 rfl), rfl]

/-- `#_n(Y)` increases with `Y`. -/
theorem rCubeCount_mono {n : ℕ} {Y Y' : Finset (Site C.size)} (h : Y ⊆ Y') :
    C.rCubeCount n Y ≤ C.rCubeCount n Y' := by
  unfold rCubeCount
  split_ifs
  exacts [card_le_card (CubeGrid.inner_mono h), le_rfl]

/-- **A cube of side `M R_n` contains `(M R_n)⁴` points of `T^{(n)}`**: `#_n(Y) (M R_n)⁴ ≤ |Y|_n`
(the step `∑_n C_{A,n} #_n(Z_n ∩ X) ≤ ∑_n L⁴ |Z_n ∩ X|_n` of the proof of [WL] `lem:term-bound`).
-/
theorem rCubeCount_mul_le_pointCount (n : ℕ) (Y : Finset (Site C.size)) :
    C.rCubeCount n Y * (C.M * C.R n) ^ 4 ≤ C.pointCount n Y := by
  unfold rCubeCount
  split_ifs with hn
  · rw [Scales.pointCount_of_le hn]
    have := CubeGrid.card_inner_mul_le_card_pointsIn (cells_side_dvd_r hn) Y
    rwa [r_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)] at this
  · simp

/-- **A union of cubes of side `M R_n` contains `(M R_n)⁴` points of `T^{(n)}` per cube**:
`#_n(Y) (M R_n)⁴ = |Y|_n` (`rCubeCount_mul_le_pointCount` for general sets). -/
theorem rCubeCount_mul_eq_pointCount {n : ℕ} (hn : n ≤ C.k) {Y : Finset (Site C.size)}
    (hY : (C.r n hn).IsUnion Y) : C.rCubeCount n Y * (C.M * C.R n) ^ 4 = C.pointCount n Y := by
  rw [rCubeCount_of_le hn, Scales.pointCount_of_le hn, hY.card_pointsIn (cells_side_dvd_r hn),
    r_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]

/-- **A nonempty union of cubes of `π_n` contains at least `M⁴` points of `T^{(n)}`**: a cube of
`π_n`, of side `M a_n`, contains `M⁴` of them. -/
theorem pow_four_le_pointCount {n : ℕ} (hn : n ≤ C.k) {Y : Finset (Site C.size)}
    (hY : (C.pi n hn).IsUnion Y) (hne : Y.Nonempty) : C.M ^ 4 ≤ C.pointCount n Y := by
  rw [Scales.pointCount_of_le hn, hY.card_pointsIn (cells_side_dvd_pi hn), pi_side,
    Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]
  exact Nat.le_mul_of_pos_left _ (card_pos.2 (hY.inner_nonempty hne))

end CubeSystem

/-! ### The components cover the region of large fields -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- The components of the region of large fields at the order of the label cover it. -/
theorem biUnion_largeComponents :
    ℓ.largeComponents.biUnion (C.pi ord ℓ.ord_le).unionSites = ℓ.Z ord := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨X, hX, hx⟩ := mem_biUnion.1 hx
    exact unionSites_subset_Z_of_mem_largeComponents hX hx
  · obtain ⟨X, hX, hxX⟩ := Cubes.exists_mem_touchComponents
      ((ℓ.mem_largeCubes).2 (ℓ.isUnion_Z le_rfl x hx))
    exact mem_biUnion.2 ⟨X, hX, CubeGrid.mem_unionSites.2 hxX⟩

/-- The sets of the components of the region of large fields are pairwise disjoint. -/
theorem pairwiseDisjoint_unionSites_largeComponents :
    (ℓ.largeComponents : Set (Finset (C.pi ord ℓ.ord_le).Idx)).PairwiseDisjoint
      (C.pi ord ℓ.ord_le).unionSites :=
  fun _ hX _ hY h ↦ disjoint_unionSites_of_mem_largeComponents hX hY h

end Label

/-! ### Region histories ([WL] `eq:history-quantities`, `eq:young-old`) -/

/-- The increasing regions used in the proof of [WL] `cor:unmatched-old`. At each order we need
only the large-field region, so the regions can come from different labels along a genealogy. -/
@[ext]
structure RegionHistory (C : CubeSystem) (ord : ℕ) where
  /-- The last order is a scale of the system. -/
  ord_le : ord ≤ C.k
  /-- The region of large fields, extended by the whole torus above the last order. -/
  Z : ℕ → Finset (Site C.size)
  Z_zero : Z 0 = ∅
  Z_mono : Monotone Z
  Z_of_lt : ∀ j, ord < j → Z j = univ
  isUnion_Z : ∀ j (hj : j ≤ ord), (C.pi j (hj.trans ord_le)).IsUnion (Z j)

namespace RegionHistory

variable {C : CubeSystem} {ord : ℕ} (R : RegionHistory C ord)

/-- History volume of [WL] `eq:history-quantities`, with each site counted once per order. -/
def historyVolume (X : Finset (Site C.size)) : ℕ :=
  ∑ n ∈ range (ord + 1), C.L ^ 4 * C.pointCount n (R.Z n ∩ X)

/-- The positive orders in the history volume of [WL] `eq:history-quantities`.
The order zero region is empty. -/
theorem historyVolume_eq_sum_range_succ (X : Finset (Site C.size)) :
    R.historyVolume X =
      ∑ j ∈ range ord, C.L ^ 4 * C.pointCount (j + 1) (R.Z (j + 1) ∩ X) := by
  rw [historyVolume, sum_range_succ', R.Z_zero, empty_inter, Scales.pointCount_empty,
    mul_zero, add_zero]

/-- The history volume of [WL] `eq:history-quantities` indexed as in Core `def:local-density`. -/
theorem historyVolume_eq_sum_fin_succ (X : Finset (Site C.size)) :
    R.historyVolume X =
      ∑ j : Fin ord, C.L ^ 4 * C.pointCount (j + 1) (R.Z (j + 1) ∩ X) := by
  rw [historyVolume_eq_sum_range_succ, Fin.sum_univ_eq_sum_range
    (fun j ↦ C.L ^ 4 * C.pointCount (j + 1) (R.Z (j + 1) ∩ X))]

/-- Summing an estimate per order in [WL] `eq:constant-difference` costs at most the
corresponding multiple of the total history volume. -/
theorem norm_sum_le_mul_historyVolume {E : Type*} [SeminormedAddCommGroup E] {f : Fin ord → E}
    {b : ℝ} (hf : ∀ j : Fin ord,
      ‖f j‖ ≤ b * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) (R.Z (j + 1))) :
    ‖∑ j, f j‖ ≤ b * R.historyVolume univ := by
  rw [historyVolume_eq_sum_fin_succ, Nat.cast_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [inter_univ, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact hf j

variable {R}

/-- The history volume increases with the set. -/
theorem historyVolume_mono {X Y : Finset (Site C.size)} (h : X ⊆ Y) :
    R.historyVolume X ≤ R.historyVolume Y :=
  sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left _ (Scales.pointCount_mono (inter_subset_inter_left h))

variable (R) in
/-- **The history volume is additive over disjoint sets.** -/
theorem historyVolume_biUnion {ι : Type*} {s : Finset ι} {f : ι → Finset (Site C.size)}
    (hf : (s : Set ι).PairwiseDisjoint f) :
    R.historyVolume (s.biUnion f) = ∑ i ∈ s, R.historyVolume (f i) := by
  unfold historyVolume
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum, inter_biUnion, Scales.pointCount_biUnion]
  exact hf.mono_on fun i _ ↦ inter_subset_right

@[simp]
theorem historyVolume_empty : R.historyVolume ∅ = 0 := by
  simp [historyVolume]

/-- **Only the region of large fields at the order counts**: the regions of the earlier scales lie
in it (`RegionHistory.Z_mono`). -/
theorem historyVolume_inter_Z (X : Finset (Site C.size)) :
    R.historyVolume (X ∩ R.Z ord) = R.historyVolume X := by
  refine sum_congr rfl fun n hn ↦ ?_
  rw [← inter_assoc, inter_right_comm,
    inter_eq_left.2 (R.Z_mono (Nat.lt_succ_iff.1 (mem_range.1 hn)))]

variable (R) in
/-- **The history volume of the region of large fields** at the last order is that of the
whole torus, the total history volume `V` of Supplement `S-eq:carry-bound`. -/
theorem historyVolume_Z : R.historyVolume (R.Z ord) = R.historyVolume univ := by
  rw [← historyVolume_inter_Z univ, univ_inter]

variable (R)

/-- Least order meeting a nonempty set (Supplement `S-def:matched-terms`(iii)), in the
numbering of this run. A nonempty set missed up to the last order has birth `ord + 1`. -/
noncomputable def birthScale (X : Finset (Site C.size)) : ℕ :=
  sInf {n | (R.Z n ∩ X).Nonempty}

/-- The components of the last region, as in Core `def:density`(iv). -/
noncomputable def largeComponents : Finset (Finset (C.pi ord R.ord_le).Idx) :=
  Cubes.touchComponents ((C.pi ord R.ord_le).inner (R.Z ord))

/-- Youth at the threshold `j` of [WL] `eq:young-old` for components alive at the last order. -/
def IsYoung (j : ℕ) : Prop :=
  ∀ X ∈ R.largeComponents, j ≤ R.birthScale ((C.pi ord R.ord_le).unionSites X)

variable {R} {X : Finset (Site C.size)}

/-- A set which meets the region of large fields at the scale `n` is born at the latest at `n`. -/
theorem birthScale_le {n : ℕ} (h : (R.Z n ∩ X).Nonempty) : R.birthScale X ≤ n :=
  Nat.sInf_le h

/-- A nonempty set meets the region of large fields at its birth scale. -/
theorem nonempty_inter_Z_birthScale (hX : X.Nonempty) : (R.Z (R.birthScale X) ∩ X).Nonempty :=
  Nat.sInf_mem (s := {n | (R.Z n ∩ X).Nonempty})
    ⟨ord + 1, show (R.Z (ord + 1) ∩ X).Nonempty by
      rwa [R.Z_of_lt _ (Nat.lt_succ_self _), univ_inter]⟩

/-- **A nonempty set meets the region of large fields exactly at the scales from its birth on**,
because the regions of large fields increase ([WL], the proof of `lem:matched-decomposition`). -/
theorem nonempty_inter_Z_iff (hX : X.Nonempty) {n : ℕ} :
    (R.Z n ∩ X).Nonempty ↔ R.birthScale X ≤ n :=
  ⟨birthScale_le, fun h ↦ (nonempty_inter_Z_birthScale hX).mono
    (inter_subset_inter_right (R.Z_mono h))⟩

/-- A nonempty set is born at a scale `≥ 1`, since `Z₀ = ∅`. -/
theorem one_le_birthScale (hX : X.Nonempty) : 1 ≤ R.birthScale X := by
  by_contra! h
  have := nonempty_inter_Z_birthScale (R := R) hX
  rw [Nat.lt_one_iff.1 h, Z_zero, empty_inter] at this
  exact not_nonempty_empty this

/-- A larger nonempty set is born earlier. -/
theorem birthScale_anti {Y : Finset (Site C.size)} (hX : X.Nonempty) (h : X ⊆ Y) :
    R.birthScale Y ≤ R.birthScale X :=
  birthScale_le ((nonempty_inter_Z_birthScale hX).mono (inter_subset_inter_left h))

/-- **The count of [WL] `cor:unmatched-old`, with the volume of a cube**: a nonempty union `X` of
cubes of `π_ord` meets the region of large fields at every scale `n` from its birth scale to the
last order, there in a nonempty union of cubes of `π_n`, which contains at least `M⁴` points
of `T^{(n)}`; so its history volume is at least `L⁴ M⁴` times the number `ord + 1 - b(X)` of these
scales. -/
theorem mul_le_historyVolume (hX : (C.pi ord R.ord_le).IsUnion X) (hne : X.Nonempty) :
    (ord + 1 - R.birthScale X) * (C.L ^ 4 * C.M ^ 4) ≤ R.historyVolume X := by
  have hsub : Ico (R.birthScale X) (ord + 1) ⊆ range (ord + 1) := fun n hn ↦
    mem_range.2 (mem_Ico.1 hn).2
  calc (ord + 1 - R.birthScale X) * (C.L ^ 4 * C.M ^ 4)
      = ∑ _n ∈ Ico (R.birthScale X) (ord + 1), C.L ^ 4 * C.M ^ 4 := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ ∑ n ∈ Ico (R.birthScale X) (ord + 1), C.L ^ 4 * C.pointCount n (R.Z n ∩ X) := by
        refine sum_le_sum fun n hn ↦ Nat.mul_le_mul_left _ ?_
        obtain ⟨hbn, hn⟩ := mem_Ico.1 hn
        have hn' : n ≤ ord := Nat.lt_succ_iff.1 hn
        refine C.pow_four_le_pointCount (hn'.trans R.ord_le) ((R.isUnion_Z n hn').inter
          (hX.of_dvd (C.pi_side_dvd_pi_of_le hn' R.ord_le))) ((nonempty_inter_Z_iff hne).2 hbn)
    _ ≤ R.historyVolume X := sum_le_sum_of_subset hsub

/-- **The count of [WL] `cor:unmatched-old`**: the history volume of a nonempty union of cubes of
`π_ord` is at least the number `ord + 1 - b(X)` of the scales from its birth to the last
order ("in which every such scale contributes at least `L⁴`"). -/
theorem sub_birthScale_le_historyVolume (hX : (C.pi ord R.ord_le).IsUnion X) (hne : X.Nonempty) :
    ord + 1 - R.birthScale X ≤ R.historyVolume X :=
  (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (pow_pos C.L_pos 4) (pow_pos (pow_pos C.L_pos _) 4))).trans
      (mul_le_historyVolume hX hne)

variable {Y : Finset (C.pi ord R.ord_le).Idx}

/-- **The history volume of a component born at the latest at the scale `j`** is at least
`ord + 1 - j` ([WL] `cor:unmatched-old`: for an unmatched term of run B, of the order `K' + 1`,
born at the shared scale `0`, which is its scale `1`, this is `K' + 1`). -/
theorem sub_le_historyVolume_of_birthScale_le (hY : Y ∈ R.largeComponents) {j : ℕ}
    (hj : R.birthScale ((C.pi ord R.ord_le).unionSites Y) ≤ j) :
    ord + 1 - j ≤ R.historyVolume ((C.pi ord R.ord_le).unionSites Y) :=
  (Nat.sub_le_sub_left hj _).trans (sub_birthScale_le_historyVolume
    (CubeGrid.isUnion_unionSites Y)
    (CubeGrid.unionSites_nonempty.2 (Cubes.nonempty_of_mem_touchComponents hY)))

/-- **A history which is not young at the scale `j` has a component of history volume at least
`ord + 2 - j`** ([WL] `cor:unmatched-old`: for the terms of an old pair, of the orders `K'` and
`K' + 1` and not young at the scales `K' - m` and `K' - m + 1`, this is `m + 2 ≥ m + 1`). -/
theorem exists_add_two_le_historyVolume {j : ℕ} (h : ¬ R.IsYoung j) :
    ∃ Y ∈ R.largeComponents, ord + 2 - j ≤ R.historyVolume ((C.pi ord R.ord_le).unionSites Y) := by
  simp only [IsYoung, not_forall, not_le, exists_prop] at h
  obtain ⟨Y, hY, hb⟩ := h
  refine ⟨Y, hY, le_trans ?_ (sub_le_historyVolume_of_birthScale_le hY (Nat.le_sub_one_of_lt hb))⟩
  omega

/-- Pointwise inclusion of the regions, as for a label and the history continued through its
relics ([WL] `lem:matched-decomposition`). -/
def Dominates (R R' : RegionHistory C ord) : Prop := ∀ j, R.Z j ⊆ R'.Z j

variable {R' : RegionHistory C ord}

/-- Enlarging the regions can only advance birth (Supplement `S-def:matched-terms`(iii)). -/
theorem birthScale_le_of_dominates (h : R.Dominates R') (hX : X.Nonempty) :
    R'.birthScale X ≤ R.birthScale X :=
  birthScale_le ((R.nonempty_inter_Z_birthScale hX).mono (inter_subset_inter_right (h _)))

/-- Enlarging the regions increases the volume of [WL] `eq:history-quantities`. -/
theorem historyVolume_le_of_dominates (h : R.Dominates R') (X : Finset (Site C.size)) :
    R.historyVolume X ≤ R'.historyVolume X :=
  sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
    (Scales.pointCount_mono (inter_subset_inter_right (h j)))

/-- Youth in [WL] `eq:young-old` descends to a smaller history even when the last regions differ. -/
theorem IsYoung.of_dominates {j : ℕ} (hy : R'.IsYoung j) (h : R.Dominates R') : R.IsYoung j := by
  intro X hX
  have hne := CubeGrid.unionSites_nonempty.2 (Cubes.nonempty_of_mem_touchComponents hX)
  obtain ⟨x, hx⟩ := R.nonempty_inter_Z_birthScale hne
  obtain ⟨hxR, hxX⟩ := mem_inter.1 hx
  have hc := Cubes.subset_of_mem_touchComponents hX (CubeGrid.mem_unionSites.1 hxX)
  obtain ⟨Y, hY, hxY⟩ := Cubes.exists_mem_touchComponents
    (CubeGrid.mem_inner.2 ((CubeGrid.mem_inner.1 hc).trans (h ord)))
  exact (hy Y hY).trans (birthScale_le ⟨x, mem_inter.2 ⟨h _ hxR, CubeGrid.mem_unionSites.2 hxY⟩⟩)

end RegionHistory

/-! ### The history volume and the attached weight -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- The history visible in one label (Core `def:label`, [WL] `eq:history-quantities`). -/
def toRegionHistory : RegionHistory C ord where
  ord_le := ℓ.ord_le
  Z := ℓ.Z
  Z_zero := ℓ.Z_zero
  Z_mono := fun _ _ h ↦ ℓ.Z_mono h
  Z_of_lt _ h := ℓ.Z_of_lt h
  isUnion_Z _ h := ℓ.isUnion_Z h

@[simp]
theorem toRegionHistory_Z (j : ℕ) : ℓ.toRegionHistory.Z j = ℓ.Z j := rfl

/-- **The history volume** `P(X) = ∑_{n ≤ ord} L⁴ |Z_n ∩ X|_n` of a set `X` of fine sites ([WL]
`eq:history-quantities`, for `X` a component of the region of large fields at the stopping step
`ord = K'`): the points of the regions of large fields of the earlier scales in `X`, each point of
the scale `n` weighted by `L⁴`.

The regions `Z_n` are those of the label `ℓ`.  An operation which puts a component in the second
class removes it from the regions of the earlier orders of the label, whereas the volume of [WL]
continues through such a component.  So this number is at most that of [WL], which is defined by
descent, for the terms of a sequence of densities (`TermGenealogy.historyVolume`), and is not
determined by the label. -/
def historyVolume (X : Finset (Site C.size)) : ℕ :=
  ∑ n ∈ range (ord + 1), C.L ^ 4 * C.pointCount n (ℓ.Z n ∩ X)

@[simp]
theorem historyVolume_toRegionHistory (X : Finset (Site C.size)) :
    ℓ.toRegionHistory.historyVolume X = ℓ.historyVolume X := rfl

/-- The positive orders in the label volume of [WL] `eq:history-quantities`.
The order zero region is empty. -/
theorem historyVolume_eq_sum_range_succ (X : Finset (Site C.size)) :
    ℓ.historyVolume X =
      ∑ j ∈ range ord, C.L ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1) ∩ X) :=
  ℓ.toRegionHistory.historyVolume_eq_sum_range_succ X

/-- The label volume of [WL] `eq:history-quantities` indexed as in Core `def:local-density`. -/
theorem historyVolume_eq_sum_fin_succ (X : Finset (Site C.size)) :
    ℓ.historyVolume X =
      ∑ j : Fin ord, C.L ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1) ∩ X) :=
  ℓ.toRegionHistory.historyVolume_eq_sum_fin_succ X

/-- Summing an estimate per order in [WL] `eq:constant-difference` costs at most the
corresponding multiple of the total label volume. -/
theorem norm_sum_le_mul_historyVolume {E : Type*} [SeminormedAddCommGroup E] {f : Fin ord → E}
    {b : ℝ} (hf : ∀ j : Fin ord,
      ‖f j‖ ≤ b * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1))) :
    ‖∑ j, f j‖ ≤ b * ℓ.historyVolume univ :=
  ℓ.toRegionHistory.norm_sum_le_mul_historyVolume hf

/-- **The costs per cube in the proof of [WL] `eq:term-bound` for `ℓ ≠ ℓ₀`.**  For a set `X` of
fine sites, the costs `C_{A,n} = c n` per cube of side `M R_n` in the large-field regions,
`∑_{n ≤ ord} C_{A,n} #_n(Z_n ∩ X)`.  It is at most `C_w P(X)`, the exponent of the weight
`ω_A(X) = e^{C_w P(X)}` of `eq:attached-weight`, if `C_{A,n} ≤ C_w L⁴ (M R_n)⁴`
(`attachedExponent_le_mul_historyVolume`). -/
def attachedExponent (c : ℕ → ℝ) (X : Finset (Site C.size)) : ℝ :=
  ∑ n ∈ range (ord + 1), c n * C.rCubeCount n (ℓ.Z n ∩ X)

variable {ℓ}

/-- The history volume increases with the set. -/
theorem historyVolume_mono {X Y : Finset (Site C.size)} (h : X ⊆ Y) :
    ℓ.historyVolume X ≤ ℓ.historyVolume Y :=
  ℓ.toRegionHistory.historyVolume_mono h

variable (ℓ) in
/-- **The history volume is additive over disjoint sets.** -/
theorem historyVolume_biUnion {ι : Type*} {s : Finset ι} {f : ι → Finset (Site C.size)}
    (hf : (s : Set ι).PairwiseDisjoint f) :
    ℓ.historyVolume (s.biUnion f) = ∑ i ∈ s, ℓ.historyVolume (f i) :=
  ℓ.toRegionHistory.historyVolume_biUnion hf

@[simp]
theorem historyVolume_empty : ℓ.historyVolume ∅ = 0 :=
  ℓ.toRegionHistory.historyVolume_empty

/-- **Only the region of large fields at the order counts**: the regions of the earlier scales lie
in it (`Label.Z_mono`). -/
theorem historyVolume_inter_Z (X : Finset (Site C.size)) :
    ℓ.historyVolume (X ∩ ℓ.Z ord) = ℓ.historyVolume X :=
  ℓ.toRegionHistory.historyVolume_inter_Z X

variable (ℓ) in
/-- **The history volume of the region of large fields** at the order of the label is that of the
whole torus, the total history volume `V` of Supplement `S-eq:carry-bound`. -/
theorem historyVolume_Z : ℓ.historyVolume (ℓ.Z ord) = ℓ.historyVolume univ :=
  ℓ.toRegionHistory.historyVolume_Z

/-- **`∑_n C_{A,n} #_n(Z_n ∩ X) ≤ w P(X)` if `C_{A,n} ≤ w L⁴ (M R_n)⁴`** for `n ≤ ord` and a number
`w ≥ 0` (the end of the proof of [WL] `lem:term-bound`, with `w = C_w`): each cube of side `M R_n`
contains `(M R_n)⁴` points of the scale `n`, which `P(X)` weights by `L⁴`. -/
theorem attachedExponent_le_mul_historyVolume {c : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hc : ∀ n ≤ ord, c n ≤ w * (C.L ^ 4 * (C.M * C.R n) ^ 4)) (X : Finset (Site C.size)) :
    ℓ.attachedExponent c X ≤ w * ℓ.historyVolume X := by
  rw [attachedExponent, historyVolume, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  have hcount : (C.rCubeCount n (ℓ.Z n ∩ X) : ℝ) * (C.M * C.R n) ^ 4 ≤
      C.pointCount n (ℓ.Z n ∩ X) := by
    exact_mod_cast C.rCubeCount_mul_le_pointCount n _
  calc c n * C.rCubeCount n (ℓ.Z n ∩ X)
      ≤ w * (C.L ^ 4 * (C.M * C.R n) ^ 4) * C.rCubeCount n (ℓ.Z n ∩ X) :=
        mul_le_mul_of_nonneg_right (hc n (Nat.lt_succ_iff.1 (mem_range.1 hn))) (Nat.cast_nonneg _)
    _ = w * (C.L ^ 4 * (C.rCubeCount n (ℓ.Z n ∩ X) * (C.M * C.R n) ^ 4)) := by ring
    _ ≤ w * (C.L ^ 4 * C.pointCount n (ℓ.Z n ∩ X)) := by gcongr
    _ = w * ((C.L ^ 4 * C.pointCount n (ℓ.Z n ∩ X) : ℕ) : ℝ) := by push_cast; ring

end Label

/-! ### The birth scale and the count of the scales of a history -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **Birth scale read from a label** ([WL] `eq:young-old`). For nonempty `X` this is the
least scale at which the label's large-field region meets `X`. The birth by descent of
Supplement `S-def:matched-terms`(iii) can be earlier when a relic retains the history. -/
noncomputable def birthScale (X : Finset (Site C.size)) : ℕ :=
  sInf {n | (ℓ.Z n ∩ X).Nonempty}

/-- **Every component of the region of large fields at the order of the label is born at a scale
`≥ j`** ([WL] `eq:young-old`: a matched pair other than the all-small-field pair is *young* if
every component of its terms has `b(X) ≥ K' - m`, the scale `K' - m` of run A being the scale
`K' - m + 1` of run B). -/
def IsYoung (j : ℕ) : Prop :=
  ∀ X ∈ ℓ.largeComponents, j ≤ ℓ.birthScale ((C.pi ord ℓ.ord_le).unionSites X)

@[simp]
theorem birthScale_toRegionHistory (X : Finset (Site C.size)) :
    ℓ.toRegionHistory.birthScale X = ℓ.birthScale X := rfl

@[simp]
theorem largeComponents_toRegionHistory :
    ℓ.toRegionHistory.largeComponents = ℓ.largeComponents := rfl

@[simp]
theorem isYoung_toRegionHistory (j : ℕ) : ℓ.toRegionHistory.IsYoung j = ℓ.IsYoung j := rfl

/-- The label without large fields is young at every scale: it has no components. -/
theorem isYoung_top {n : ℕ} {hn : n ≤ C.k} (j : ℕ) : (top C n hn).IsYoung j := by
  simp [IsYoung]

variable {ℓ} {X : Finset (Site C.size)}

/-- A set which meets the region of large fields at the scale `n` is born at the latest at `n`. -/
theorem birthScale_le {n : ℕ} (h : (ℓ.Z n ∩ X).Nonempty) : ℓ.birthScale X ≤ n :=
  ℓ.toRegionHistory.birthScale_le h

/-- A nonempty set meets the region of large fields at its birth scale. -/
theorem nonempty_inter_Z_birthScale (hX : X.Nonempty) : (ℓ.Z (ℓ.birthScale X) ∩ X).Nonempty :=
  ℓ.toRegionHistory.nonempty_inter_Z_birthScale hX

/-- **A nonempty set meets the region of large fields exactly at the scales from its birth on**,
because the regions of large fields increase ([WL], the proof of `lem:matched-decomposition`). -/
theorem nonempty_inter_Z_iff (hX : X.Nonempty) {n : ℕ} :
    (ℓ.Z n ∩ X).Nonempty ↔ ℓ.birthScale X ≤ n :=
  ℓ.toRegionHistory.nonempty_inter_Z_iff hX

/-- A nonempty set is born at a scale `≥ 1`, since `Z₀ = ∅`. -/
theorem one_le_birthScale (hX : X.Nonempty) : 1 ≤ ℓ.birthScale X :=
  ℓ.toRegionHistory.one_le_birthScale hX

/-- A larger nonempty set is born earlier. -/
theorem birthScale_anti {Y : Finset (Site C.size)} (hX : X.Nonempty) (h : X ⊆ Y) :
    ℓ.birthScale Y ≤ ℓ.birthScale X :=
  ℓ.toRegionHistory.birthScale_anti hX h

/-- **The count of [WL] `cor:unmatched-old`, with the volume of a cube**: a nonempty union `X` of
cubes of `π_ord` meets the region of large fields at every scale `n` from its birth scale to the
order of the label, there in a nonempty union of cubes of `π_n`, which contains at least `M⁴` points
of `T^{(n)}`; so its history volume is at least `L⁴ M⁴` times the number `ord + 1 - b(X)` of these
scales. -/
theorem mul_le_historyVolume (hX : (C.pi ord ℓ.ord_le).IsUnion X) (hne : X.Nonempty) :
    (ord + 1 - ℓ.birthScale X) * (C.L ^ 4 * C.M ^ 4) ≤ ℓ.historyVolume X :=
  ℓ.toRegionHistory.mul_le_historyVolume hX hne

/-- **The count of [WL] `cor:unmatched-old`**: the history volume of a nonempty union of cubes of
`π_ord` is at least the number `ord + 1 - b(X)` of the scales from its birth to the order of the
label ("in which every such scale contributes at least `L⁴`"). -/
theorem sub_birthScale_le_historyVolume (hX : (C.pi ord ℓ.ord_le).IsUnion X) (hne : X.Nonempty) :
    ord + 1 - ℓ.birthScale X ≤ ℓ.historyVolume X :=
  ℓ.toRegionHistory.sub_birthScale_le_historyVolume hX hne

variable {Y : Finset (C.pi ord ℓ.ord_le).Idx}

/-- **The history volume of a component born at the latest at the scale `j`** is at least
`ord + 1 - j` ([WL] `cor:unmatched-old`: for an unmatched term of run B, of the order `K' + 1`,
born at the shared scale `0`, which is its scale `1`, this is `K' + 1`). -/
theorem sub_le_historyVolume_of_birthScale_le (hY : Y ∈ ℓ.largeComponents) {j : ℕ}
    (hj : ℓ.birthScale ((C.pi ord ℓ.ord_le).unionSites Y) ≤ j) :
    ord + 1 - j ≤ ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites Y) :=
  ℓ.toRegionHistory.sub_le_historyVolume_of_birthScale_le hY hj

/-- **A label which is not young at the scale `j` has a component of history volume at least
`ord + 2 - j`** ([WL] `cor:unmatched-old`: for the terms of an old pair, of the orders `K'` and
`K' + 1` and not young at the scales `K' - m` and `K' - m + 1`, this is `m + 2 ≥ m + 1`). -/
theorem exists_add_two_le_historyVolume {j : ℕ} (h : ¬ ℓ.IsYoung j) :
    ∃ Y ∈ ℓ.largeComponents, ord + 2 - j ≤ ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites Y) :=
  ℓ.toRegionHistory.exists_add_two_le_historyVolume h

end Label

end WilsonLoop

end CoreLean
