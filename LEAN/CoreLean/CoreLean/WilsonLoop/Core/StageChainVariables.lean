module

public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.StageData

/-!
# The variables of the chain of the stages of a small and old component

The stages `j = h, …, n - 1` of the operation on a small and old component `X` (Core,
`sec:preparatory`, `lem:stage-coordinates`) are composed downwards, from the stage `n - 1` to the
stage `h`.  The stage `j` takes the averages `W` on `𝖼(D_j)` and the coordinates `B_j` on `D*_j`,
and gives the field `V^{(m)}_j` on `𝖻(D_j)` (`eq:preparatory-field`); the averages are not kept,
being the averages of the field which it gives.  This file sets up the variables of the chain: the
finite set of the variables before the stage `j`, as a set of indices, and the identities which make
each stage a change of some of them which keeps the others
(`MeasureTheory.Measure.piFinsetUnionSkew`).

An index is a bond of the data (`Scales.Bond`), whose variable is a gauge field there, or a bond of
the data carrying the coordinate `B_j` of a stage, with values in `𝔤`.  Before the stage `j` (at the
*level* `j + 1`) the variables are, at the level `s`:

* the fields which the stages `j' ≥ s` wrote and the stages after them did not take back:
  `𝖻(D_s)`, and `𝖻(D_i) \ 𝖼(D_{i-1})` for `s < i < n`;
* the averages which the stages `j' < s` will take and no earlier stage writes
  (`Label.stageFreeCoarseBonds`): `𝖼(D_{j'}) \ 𝖻(D_{j'+1})`, all of `𝖼(D_{n-1})` for `j' = n - 1`;
* the coordinates `B_{j'}` of the stages `j' < s`.

At the level `n` these are the variables of the integral of the component, and at the level `h` the
fields of the stages, which are the old fields of the component.

## Main definitions

* `CoreLean.WilsonLoop.Scales.bondMk`: a bond of a scale as a bond of the data.
* `CoreLean.WilsonLoop.Label.stageFreeCoarseBonds`: the bonds of `𝖼(D_j)` which no later stage
  writes.
* `CoreLean.WilsonLoop.Label.stageChainBonds`, `stageChainStars`: the bonds of the fields and of the
  coordinates at a level, scale by scale.
* `CoreLean.WilsonLoop.Label.stageChainIndex`: the variables at a level.
* `CoreLean.WilsonLoop.Label.stageInIndex`, `stageOutIndex`, `stageKeptIndex`: the variables which
  the stage `j` takes, `𝖼(D_j)` and `D*_j`, those which it gives, `𝖻(D_j)`, and those which it
  keeps.

## Main statements

* `Label.stageChainIndex_succ_eq`: the variables of the level `j + 1` are those which the stage `j`
  keeps and those which it takes;
* `Label.stageChainIndex_eq`: the variables of the level `j` are those which it keeps and those
  which it gives;
* `Label.disjoint_stageKeptIndex_stageInIndex`, `Label.disjoint_stageKeptIndex_stageOutIndex`: the
  unions are disjoint.

## Implementation notes

The identities are bookkeeping: they hold for any family of sets `𝖻(D_j)`, `𝖼(D_j)`, `D*_j`, since
bonds of different scales are different bonds.  The geometry of the stages
(`Core/StageChainBonds.lean`) enters when the variables of the levels `n` and `h` are identified
with the variables of the integral and the old fields of the component.

## References

* Core, `def:successive-sequences`, `def:preparatory-tests`, `lem:stage-coordinates`.
-/

@[expose] public section

open Finset Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Scales

variable (S : Scales)

/-- **A bond of the scale `i` as a bond of the data.** -/
def bondMk (i : ℕ) : Fin 4 × Site (S.cellNum i) ↪ S.Bond :=
  Embedding.sigmaMk (β := fun i ↦ Fin 4 × Site (S.cellNum i)) i

variable {S}

@[simp]
theorem bondMk_apply (i : ℕ) (b : Fin 4 × Site (S.cellNum i)) : S.bondMk i b = ⟨i, b⟩ :=
  rfl

@[simp]
theorem mk_mem_map_bondMk {i : ℕ} {s : Finset (Fin 4 × Site (S.cellNum i))}
    {b : Fin 4 × Site (S.cellNum i)} : (⟨i, b⟩ : S.Bond) ∈ s.map (S.bondMk i) ↔ b ∈ s :=
  mem_map' _

theorem mk_notMem_map_bondMk {i j : ℕ} (hij : i ≠ j) {s : Finset (Fin 4 × Site (S.cellNum j))}
    {b : Fin 4 × Site (S.cellNum i)} : (⟨i, b⟩ : S.Bond) ∉ s.map (S.bondMk j) := fun h ↦ by
  obtain ⟨a, -, ha⟩ := mem_map.1 h
  exact hij (congrArg Sigma.fst ha).symm

end Scales

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The averages of the stage `j` which no later stage writes** (Core,
`def:successive-sequences`(ii)): the bonds of `𝖼(D_j)` outside `𝖻(D_{j+1})`, all of `𝖼(D_j)` for
the last stage.  They are variables of the integral of the component. -/
def stageFreeCoarseBonds (j : ℕ) (hj : j < n) : Finset (Fin 4 × Site (C.cellNum (j + 1))) :=
  if hj' : j + 1 < n then ℓ.stageCoarseBonds P X j hj \ ℓ.stageFineBonds P X (j + 1) hj'
  else ℓ.stageCoarseBonds P X j hj

/-- **The bonds of the fields of the scale `i` at the level `s`** of the chain of the stages: the
fields `𝖻(D_s)` which the stage `s` gave, the fields `𝖻(D_i) \ 𝖼(D_{i-1})` of the later stages which
the stages after them did not take, and the averages of the earlier stages which no stage writes
(`stageFreeCoarseBonds`). -/
def stageChainBonds (s : ℕ) : (i : ℕ) → Finset (Fin 4 × Site (C.cellNum i))
  | 0 => if h : s = 0 ∧ 0 < n then ℓ.stageFineBonds P X 0 h.2 else ∅
  | k + 1 =>
    (if h : s ≤ k + 1 ∧ k + 1 < n then
      (if k + 1 = s then ℓ.stageFineBonds P X (k + 1) h.2
        else ℓ.stageFineBonds P X (k + 1) h.2 \ ℓ.stageCoarseBonds P X k (Nat.lt_of_succ_lt h.2))
      else ∅) ∪
    (if h : P.oldOrder n ≤ k ∧ k + 1 ≤ s ∧ k < n then ℓ.stageFreeCoarseBonds P X k h.2.2 else ∅)

/-- **The bonds of the coordinates of the scale `i` at the level `s`**: the bonds of `D*_i` for the
stages `h ≤ i < s`, which are still to come. -/
def stageChainStars (s i : ℕ) : Finset (Fin 4 × Site (C.cellNum i)) :=
  if h : P.oldOrder n ≤ i ∧ i < s ∧ i < n then ℓ.stageStarBonds P X i h.2.2 else ∅

/-- **The variables of the chain of the stages at the level `s`**: the fields on the bonds of
`stageChainBonds`, indexed by the bonds as `Sum.inl`, and the coordinates on those of
`stageChainStars`, indexed by the bonds as `Sum.inr`. -/
def stageChainIndex (s : ℕ) : Finset (C.toScales.Bond ⊕ C.toScales.Bond) :=
  ((range (n + 1)).sigma (ℓ.stageChainBonds P X s)).disjSum
    ((range n).sigma (ℓ.stageChainStars P X s))

/-- **The variables which the stage `j` takes**: the averages `W` on `𝖼(D_j)` and the coordinates
`B_j` on `D*_j`. -/
def stageInIndex (j : ℕ) (hj : j < n) : Finset (C.toScales.Bond ⊕ C.toScales.Bond) :=
  ((ℓ.stageCoarseBonds P X j hj).map (C.bondMk (j + 1))).disjSum
    ((ℓ.stageStarBonds P X j hj).map (C.bondMk j))

/-- **The variables which the stage `j` gives**: the field on `𝖻(D_j)`. -/
def stageOutIndex (j : ℕ) (hj : j < n) : Finset (C.toScales.Bond ⊕ C.toScales.Bond) :=
  ((ℓ.stageFineBonds P X j hj).map (C.bondMk j)).map Embedding.inl

/-- **The variables which the stage `j` keeps**: those of the level `j + 1` which it does not
take.  The stage reads them as fixed fields. -/
def stageKeptIndex (j : ℕ) (hj : j < n) : Finset (C.toScales.Bond ⊕ C.toScales.Bond) :=
  ℓ.stageChainIndex P X (j + 1) \ ℓ.stageInIndex P X j hj

variable {ℓ P X}

/-! ### Membership -/

theorem stageFreeCoarseBonds_subset {j : ℕ} (hj : j < n) :
    ℓ.stageFreeCoarseBonds P X j hj ⊆ ℓ.stageCoarseBonds P X j hj := by
  unfold stageFreeCoarseBonds
  split_ifs
  exacts [sdiff_subset, Subset.rfl]

theorem disjoint_stageFreeCoarseBonds_stageFineBonds {j : ℕ} (hj : j + 1 < n) :
    Disjoint (ℓ.stageFreeCoarseBonds P X j (Nat.lt_of_succ_lt hj))
      (ℓ.stageFineBonds P X (j + 1) hj) := by
  rw [stageFreeCoarseBonds, dite_eq_left hj]
  exact sdiff_disjoint

/-- **The averages of `𝖼(D_j)` are fields of the stage `j + 1` or free.** -/
theorem stageCoarseBonds_subset {j : ℕ} (hj : j < n) :
    ℓ.stageCoarseBonds P X j hj ⊆
      (if h : j + 1 < n then ℓ.stageFineBonds P X (j + 1) h else ∅) ∪
        ℓ.stageFreeCoarseBonds P X j hj := by
  intro b hb
  unfold stageFreeCoarseBonds
  split_ifs with h
  · by_cases hb' : b ∈ ℓ.stageFineBonds P X (j + 1) h
    · exact mem_union_left _ hb'
    · exact mem_union_right _ (mem_sdiff.2 ⟨hb, hb'⟩)
  · exact mem_union_right _ hb

theorem stageChainBonds_eq_empty {s i : ℕ} (hi : n < i) : ℓ.stageChainBonds P X s i = ∅ := by
  cases i with
  | zero => omega
  | succ k => rw [stageChainBonds, dite_eq_right (by omega), dite_eq_right (by omega), empty_union]

theorem stageChainStars_eq_empty {s i : ℕ} (hi : n ≤ i) : ℓ.stageChainStars P X s i = ∅ :=
  dite_eq_right (by omega)

@[simp]
theorem inl_mk_mem_stageChainIndex {s i : ℕ} {b : Fin 4 × Site (C.cellNum i)} :
    .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P X s ↔ b ∈ ℓ.stageChainBonds P X s i := by
  rw [stageChainIndex, inl_mem_disjSum, mem_sigma, mem_range, and_iff_right_iff_imp]
  intro hb
  by_contra hi
  rw [stageChainBonds_eq_empty (by omega)] at hb
  exact notMem_empty _ hb

@[simp]
theorem inr_mk_mem_stageChainIndex {s i : ℕ} {b : Fin 4 × Site (C.cellNum i)} :
    .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P X s ↔ b ∈ ℓ.stageChainStars P X s i := by
  rw [stageChainIndex, inr_mem_disjSum, mem_sigma, mem_range, and_iff_right_iff_imp]
  intro hb
  by_contra hi
  rw [stageChainStars_eq_empty (by omega)] at hb
  exact notMem_empty _ hb

@[simp]
theorem inl_mem_stageOutIndex {j : ℕ} {hj : j < n} {b : C.toScales.Bond} :
    .inl b ∈ ℓ.stageOutIndex P X j hj ↔ b ∈ (ℓ.stageFineBonds P X j hj).map (C.bondMk j) :=
  mem_map' Embedding.inl

@[simp]
theorem inr_notMem_stageOutIndex {j : ℕ} {hj : j < n} {b : C.toScales.Bond} :
    .inr b ∉ ℓ.stageOutIndex P X j hj := by
  simp [stageOutIndex]

/-! ### A stage replaces the variables it takes by those it gives -/

/-- **The stage `j` takes variables of the level `j + 1`.** -/
theorem stageInIndex_subset_stageChainIndex {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    ℓ.stageInIndex P X j hj ⊆ ℓ.stageChainIndex P X (j + 1) := by
  rintro (⟨i, b⟩ | ⟨i, b⟩) hb <;> simp only [stageInIndex, inl_mem_disjSum, inr_mem_disjSum] at hb
  · obtain rfl | hi := eq_or_ne i (j + 1)
    · rw [Scales.mk_mem_map_bondMk] at hb
      have := ℓ.stageCoarseBonds_subset hj hb
      rw [inl_mk_mem_stageChainIndex]
      simpa only [stageChainBonds, hhj, hj, le_refl, and_self, true_and, dite_true,
        ↓reduceIte] using this
    · exact absurd hb (Scales.mk_notMem_map_bondMk hi)
  · obtain rfl | hi := eq_or_ne i j
    · rw [Scales.mk_mem_map_bondMk] at hb
      simpa [stageChainStars, hhj, hj] using hb
    · exact absurd hb (Scales.mk_notMem_map_bondMk hi)


/-- **The variables of the level `j + 1`** are those which the stage `j` keeps and those which it
takes. -/
theorem stageChainIndex_succ_eq {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    ℓ.stageChainIndex P X (j + 1) = ℓ.stageKeptIndex P X j hj ∪ ℓ.stageInIndex P X j hj :=
  (sdiff_union_of_subset (ℓ.stageInIndex_subset_stageChainIndex hhj hj)).symm

theorem disjoint_stageKeptIndex_stageInIndex {j : ℕ} (hj : j < n) :
    Disjoint (ℓ.stageKeptIndex P X j hj) (ℓ.stageInIndex P X j hj) :=
  sdiff_disjoint

/-- **The variables which the stage `j` gives are new**: they are not variables of the level
`j + 1` which it does not take. -/
theorem disjoint_stageKeptIndex_stageOutIndex {j : ℕ} (hj : j < n) :
    Disjoint (ℓ.stageKeptIndex P X j hj) (ℓ.stageOutIndex P X j hj) := by
  refine disjoint_left.2 ?_
  rintro (⟨i, b⟩ | ⟨i, b⟩) hb hb'
  · rw [inl_mem_stageOutIndex] at hb'
    obtain rfl | hi := eq_or_ne i j
    · rw [Scales.mk_mem_map_bondMk] at hb'
      have hb := (mem_sdiff.1 hb).1
      rw [inl_mk_mem_stageChainIndex] at hb
      cases i with
      | zero =>
        rw [stageChainBonds, dite_eq_right (by omega)] at hb
        exact notMem_empty _ hb
      | succ k =>
        rw [stageChainBonds, dite_eq_right (by omega), empty_union] at hb
        split_ifs at hb with h
        · exact disjoint_left.1 (disjoint_stageFreeCoarseBonds_stageFineBonds hj) hb hb'
        · exact notMem_empty _ hb
    · exact Scales.mk_notMem_map_bondMk hi hb'
  · exact inr_notMem_stageOutIndex hb'

/-- **The variables of the level `j`** are those of the level `j + 1`, without those which the
stage `j` takes, with those which it gives. -/
theorem stageChainIndex_eq {j : ℕ} (hj : j < n) :
    ℓ.stageChainIndex P X j = ℓ.stageKeptIndex P X j hj ∪ ℓ.stageOutIndex P X j hj := by
  rw [stageKeptIndex]
  ext (⟨i, b⟩ | ⟨i, b⟩)
  · simp only [mem_union, mem_sdiff, inl_mk_mem_stageChainIndex, stageInIndex,
      inl_mem_stageOutIndex, inl_mem_disjSum]
    obtain rfl | hi := eq_or_ne i j
    · simp only [Scales.mk_mem_map_bondMk, Scales.mk_notMem_map_bondMk (Nat.succ_ne_self i).symm,
        not_false_eq_true, and_true]
      cases i with
      | zero => simp [stageChainBonds, hj]
      | succ k =>
        simp only [stageChainBonds, mem_union]
        split_ifs <;> first | omega | (simp_all; done) | tauto
    obtain rfl | hi' := eq_or_ne i (j + 1)
    · simp only [Scales.mk_mem_map_bondMk, Scales.mk_notMem_map_bondMk (Nat.succ_ne_self j),
        or_false]
      have hfree : b ∈ ℓ.stageFreeCoarseBonds P X j hj → b ∈ ℓ.stageCoarseBonds P X j hj :=
        fun h ↦ ℓ.stageFreeCoarseBonds_subset hj h
      by_cases h₁ : j + 1 < n <;> by_cases h₂ : P.oldOrder n ≤ j <;>
        simp only [stageChainBonds, h₁, h₂, hj, le_refl, Nat.le_succ, Nat.not_succ_le_self,
          and_true, and_false, dite_true, dite_false, Nat.succ_ne_self, ↓reduceIte,
          mem_union, mem_sdiff, notMem_empty, or_false, false_or, false_and]
      · exact ⟨fun h ↦ ⟨.inl h.1, h.2⟩, fun h ↦ ⟨h.1.resolve_right fun h' ↦ h.2 (hfree h'), h.2⟩⟩
      · exact ⟨False.elim, fun h ↦ h.2 (hfree h.1)⟩
    simp only [Scales.mk_notMem_map_bondMk hi, Scales.mk_notMem_map_bondMk hi', not_false_eq_true,
      and_true, or_false]
    cases i with
    | zero =>
      have h₁ : ¬(j = 0 ∧ 0 < n) := by omega
      have h₂ : ¬(j + 1 = 0 ∧ 0 < n) := by omega
      simp only [stageChainBonds, h₁, h₂, dite_false]
    | succ k =>
      simp only [stageChainBonds, mem_union]
      split_ifs <;> first | omega | simp_all
  · simp only [mem_union, mem_sdiff, inr_mk_mem_stageChainIndex, stageInIndex,
      inr_notMem_stageOutIndex, inr_mem_disjSum, or_false]
    obtain rfl | hi := eq_or_ne i j
    · simp only [Scales.mk_mem_map_bondMk, stageChainStars]
      split_ifs <;> first | omega | simp_all
    simp only [Scales.mk_notMem_map_bondMk hi, not_false_eq_true, and_true, stageChainStars]
    split_ifs <;> first | omega | simp_all

end Label

end WilsonLoop

end CoreLean
