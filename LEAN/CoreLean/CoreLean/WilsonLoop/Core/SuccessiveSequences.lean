module

public import CoreLean.WilsonLoop.Core.ReducedRegions

@[expose] public section

/-!
# The successive sequences of the stages of the operation

The stages of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:preparatory`) pass, in a small and old component `X` with `h = n - N`, from the sequence of
domains of the label to the reduced sequence `{Ω''_j}` (`Core/ReducedRegions.lean`) one scale at
a time.  This file defines the sequences between them and the sets by which they grow
(`def:successive-sequences`(i), (iv)).

## The definitions of the Core

For `m ∈ [N]₀` and `j = h + m`, the `m`-th sequence is `Ω^{(m)}_i := Ω''_i` for `i ≤ j` and
`Ω_i` for `j < i ≤ n`; `D_j := X ∩ (Ω''_{j+1} \ Ω_{j+1})`.  The `m`-th sequence differs from the
one before it in the domain of the scale `j` alone, which grows by `D_{j-1}`.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageΩ`, `CoreLean.WilsonLoop.Label.IsSmallOld.stageSeq`: the `m`-th
  sequence `Ω^{(m)}`, a sequence of domains with the block size `M` and the separation `27`.
* `CoreLean.WilsonLoop.Label.stageDomain`: the set `D_j`.

## Main results

* `CoreLean.WilsonLoop.Label.stageΩ_zero`, `CoreLean.WilsonLoop.Label.stageΩ_depth`: the `0`-th
  sequence is that of the label and the `N`-th is `{Ω''_i}`.
* `CoreLean.WilsonLoop.Label.stageΩ_succ_of_ne`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.reducedΩ_eq_union_stageDomain`: the stage `m` adds `D_j`
  to the domain of the scale `j + 1 = h + m + 1` and changes nothing else.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The `m`-th sequence `Ω^{(m)}`** (Core, `def:successive-sequences`(i)): `Ω''_i` for
`i ≤ h + m` and `Ω_i` for `i > h + m`. -/
noncomputable def stageΩ (m i : ℕ) : Finset (Site C.size) :=
  if i ≤ P.oldOrder n + m then ℓ.reducedΩ P X i else ℓ.Ω i

/-- **The set `D_j = X ∩ (Ω''_{j+1} \ Ω_{j+1})`** (Core, `def:successive-sequences`(iv)), by which
the domain of the scale `j + 1` grows at the stage `j - h`. -/
noncomputable def stageDomain (j : ℕ) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.reducedΩ P X (j + 1) \ ℓ.Ω (j + 1))

variable {ℓ P X}

theorem stageΩ_of_le {m i : ℕ} (hi : i ≤ P.oldOrder n + m) :
    ℓ.stageΩ P X m i = ℓ.reducedΩ P X i := by
  simp [stageΩ, hi]

theorem stageΩ_of_gt {m i : ℕ} (hi : P.oldOrder n + m < i) : ℓ.stageΩ P X m i = ℓ.Ω i := by
  simp [stageΩ, not_le.2 hi]

/-- **The `0`-th sequence is that of the label.** -/
theorem stageΩ_zero (i : ℕ) : ℓ.stageΩ P X 0 i = ℓ.Ω i := by
  unfold stageΩ
  split_ifs with hi
  · exact reducedΩ_of_le_oldOrder (by omega)
  · rfl

/-- **The `N`-th sequence is `{Ω''_i}`.** -/
theorem stageΩ_depth (hN : P.depth ≤ n) (i : ℕ) : ℓ.stageΩ P X P.depth i = ℓ.reducedΩ P X i := by
  unfold stageΩ
  split_ifs with hi
  · rfl
  · have : n < i := by unfold OperationParams.oldOrder at hi; omega
    rw [reducedΩ_of_gt this, ℓ.Ω_of_lt i this]

/-- **The stage `m` changes the domain of the scale `h + m + 1` only**
(Core, the remark after `def:successive-sequences`). -/
theorem stageΩ_succ_of_ne {m i : ℕ} (hi : i ≠ P.oldOrder n + m + 1) :
    ℓ.stageΩ P X (m + 1) i = ℓ.stageΩ P X m i := by
  unfold stageΩ
  split_ifs <;> first | rfl | omega

theorem stageΩ_succ_self (m : ℕ) :
    ℓ.stageΩ P X (m + 1) (P.oldOrder n + m + 1) =
      ℓ.reducedΩ P X (P.oldOrder n + m + 1) := by
  rw [stageΩ_of_le (by omega)]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **The `m`-th sequence is a sequence of domains** (Core, `def:successive-sequences`(i)): it
is `{Ω''_i}` up to the scale `h + m` and `{Ω_i}` above. -/
noncomputable def stageSeq (hL : 28 ≤ C.L) (m : ℕ) :
    DomainSeq C.toScales C.eM C.eM_le_mT 27 where
  Ω := ℓ.stageΩ P X m
  Ω_zero := by rw [stageΩ_of_le (Nat.zero_le _), reducedΩ_of_le_oldOrder (Nat.zero_le _), ℓ.Ω_zero]
  Ω_succ_subset i := by
    unfold stageΩ
    split_ifs with h h'
    · exact hX.reducedΩ_succ_subset i
    · omega
    · exact (ℓ.Ω_succ_subset i).trans (hX.Ω_subset_reducedΩ i)
    · exact ℓ.Ω_succ_subset i
  Ω_eq_empty i hi := by
    unfold stageΩ
    split_ifs
    · exact reducedΩ_of_gt (by have := ℓ.ord_le; omega)
    · exact ℓ.Ω_of_lt i (by have := ℓ.ord_le; omega)
  isUnion i hi := by
    unfold stageΩ
    split_ifs
    · exact hX.isUnion_reducedΩ hi
    · exact ℓ.toDomainSeq.isUnion i hi
  sep i hi1 hik := by
    unfold stageΩ
    split_ifs with h h'
    · exact hX.distGE_reducedΩ hL hi1 hik
    · exact (ℓ.toDomainSeq.sep i hi1 hik).mono le_rfl
        (compl_subset_compl.2 (hX.Ω_subset_reducedΩ i)) Subset.rfl
    · omega
    · exact ℓ.toDomainSeq.sep i hi1 hik

@[simp]
theorem stageSeq_Ω (hL : 28 ≤ C.L) (m : ℕ) : (hX.stageSeq hL m).Ω = ℓ.stageΩ P X m := rfl

/-- **`Ω''_{j+1} = Ω_{j+1} ∪ D_j`**: the stage `j - h` adds `D_j` to the domain of the scale
`j + 1` (Core, the remark after `def:successive-sequences`). -/
theorem reducedΩ_eq_union_stageDomain (j : ℕ) :
    ℓ.reducedΩ P X (j + 1) = ℓ.Ω (j + 1) ∪ ℓ.stageDomain P X j := by
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset (hX.Ω_subset_reducedΩ _) fun x hx ↦
    (mem_sdiff.1 (mem_inter.1 hx).2).1)
  by_cases hxΩ : x ∈ ℓ.Ω (j + 1)
  · exact mem_union_left _ hxΩ
  · refine mem_union_right _ (mem_inter.2 ⟨?_, mem_sdiff.2 ⟨hx, hxΩ⟩⟩)
    by_contra hxX
    have := reducedΩ_inter_compl (ℓ := ℓ) (P := P) (X := X) (j + 1)
    exact hxΩ (mem_inter.1 (this ▸ mem_inter.2 ⟨hx, mem_compl.2 hxX⟩)).1

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
