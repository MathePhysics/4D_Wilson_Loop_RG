module

public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.OldOperationComponents
public import CoreLean.WilsonLoop.Core.OperationGluing

/-!
# The small and old components of a term of the construction

`def:treated-components` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) with its condition (iv).
The conditions (i)–(iii) and (v) are conditions on the label of a term (`Label.IsSmallOld`).  The
condition (iv) reads the history of the term: the operations of the orders `h ≤ j < n` have left no
component in `X` untreated and have made none a component of the second class.  Here the history is
the index of the term, the marks on the pairs `(i, □)` of `def:local-density`, and the set of the
small and old components is a function of the label and of the index.

The indices are carried along the densities as functions: the step and the operation give the index
of a new term from the index of the old one.  With the set above the marks of the components which
the operations leave stay in the regions of large fields, for every term, so that the condition (iv)
on the marks is that of the Core on the components.

## Main definitions

* `CoreLean.WilsonLoop.Label.markedOldComponents`: the small and old components, (i)–(v), of a
  label with an index; `Density.markedOldComponents`: those of the terms of a density.
* `CoreLean.WilsonLoop.Density.stepOptIndex`, `Density.rCoreMeanOnIndex`: the indices of the terms
  of `F T ϱ` and of `𝐑ϱ`.
* `CoreLean.WilsonLoop.Density.HasRemainingMarksIn`: the components which the earlier operations
  have left lie in the regions of large fields of the terms.

## Main statements

* `Label.mem_markedOldComponents_iff`: the condition (iv) as the Core states it, on the components
  of the labels of the earlier orders.
* `Density.hasRemainingMarksIn_zero`, `Density.HasRemainingMarksIn.stepOptIndex`,
  `Density.HasRemainingMarksIn.rCoreMeanOnIndex`: its hypothesis holds for `ϱ₀` and is kept by the
  step and by the operation which may treat these components.
* `Density.HistoryIndexing.isSeedTerm_oldSeeds_iff`: the components of the families of
  `lem:local-density-seeds` with the seeds `CubeSystem.HistorySeed.oldSeeds` are these components.
* `Density.HistoryIndexing.operation_locality_markedOldComponents`: `prop:operation-locality`, (G₀)
  and the clause of (L) on the sets of the labels, for the operation which may treat these
  components.

## Implementation notes

* **Functions, not indexings.**  `Density.HistoryIndexing` asks that different terms have different
  indices.  The set of the components does not need this, and the functions are defined along a run
  which starts from any density.  They are the indices of `HistoryIndexing.step` and
  `HistoryIndexing.operation` (`index_step_eq`, `index_operation_eq`).

## References

* Core, `def:treated-components`, `def:local-density`, `lem:local-density-seeds`,
  `lem:operation-gluing`, `prop:operation-locality`, `thm:inductive`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {A : Type} {a₀ : A}

/-! ### The components of a label with an index -/

namespace Label

variable {hn : n ≤ C.k} {ℓ ℓ' : Label C n} {m : Density.OperationMarks A a₀} {P : OperationParams}
  {𝔥 𝔥' : C.HistorySlot n hn → A} {X : Finset (C.pi n hn).Idx} {H : ℕ}

open Classical in
/-- **The small and old components of a term of the construction** (Core,
`def:treated-components`): the components of the label with (i)–(iii) and (v)
(`Label.IsSmallOld`) and with the condition (iv), which is read from the marks of the earlier
operations in the index `𝔥` of the term (`CubeSystem.HasNoRemainingMarks`). -/
def markedOldComponents (ℓ : Label C n) (m : Density.OperationMarks A a₀) (P : OperationParams)
    (𝔥 : C.HistorySlot n hn → A) : Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  (ℓ.smallOldComponents P).filter fun X ↦ C.HasNoRemainingMarks m P X 𝔥

theorem mem_markedOldComponents : X ∈ ℓ.markedOldComponents m P 𝔥 ↔
    ℓ.IsSmallOld P X ∧ C.HasNoRemainingMarks m P X 𝔥 := by
  classical
  exact mem_filter.trans (and_congr_left' mem_smallOldComponents)

theorem markedOldComponents_subset : ℓ.markedOldComponents m P 𝔥 ⊆ ℓ.smallOldComponents P := by
  classical
  exact filter_subset _ _

/-- Whether a component which is small and old for two labels belongs to their sets is decided by
the marks in it (Core, the proof of `lem:local-density-seeds`(i)). -/
theorem mem_markedOldComponents_congr (h : ℓ.IsSmallOld P X) (h' : ℓ'.IsSmallOld P X)
    (h𝔥 : C.AgreeOn ((C.pi n hn).unionSites X) 𝔥 𝔥') :
    X ∈ ℓ.markedOldComponents m P 𝔥 ↔ X ∈ ℓ'.markedOldComponents m P 𝔥' := by
  rw [mem_markedOldComponents, mem_markedOldComponents, and_iff_right h, and_iff_right h',
    CubeSystem.HasNoRemainingMarks.congr h𝔥]

/-- **The condition (iv) as the Core states it** (`def:treated-components`): a small and old
component is in the set iff no component which the operation of an order `h ≤ j < n` has left
untreated or made a component of the second class lies in it. -/
theorem mem_markedOldComponents_iff (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n))
    (hH : P.IsActive C n → H ≤ P.oldOrder n) : X ∈ ℓ.markedOldComponents m P 𝔥 ↔
      ℓ.IsSmallOld P X ∧ ∀ j (hj : j ≤ C.k), P.oldOrder n ≤ j → j < n →
        ∀ Y ∈ touchComponents (C.remainingCubes m 𝔥 j hj),
          ¬(C.r j hj).unionSites Y ⊆ (C.pi n hn).unionSites X :=
  mem_markedOldComponents.trans
    (and_congr_right fun hX ↦ h.hasNoRemainingMarks_iff (hH hX.isActive) hX)

/-- **The remaining components stay in the region of large fields under the operation which may
treat the small and old components** (`Label.remainingMarksIn_operationIndex`). -/
theorem remainingMarksIn_operationIndex_markedOldComponents
    {p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
      ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥)}
    (h𝔥 : m.PlainAt 𝔥) (hH : P.IsActive C n → P.oldOrder n ≤ H)
    (h : C.RemainingMarksIn m H 𝔥 (ℓ.Z n)) (hLR : 27 < C.L * C.R n) :
    C.RemainingMarksIn m H (ℓ.operationIndex m 𝔥 p) ((ℓ.rLabel p.2.choice hLR).Z n) :=
  remainingMarksIn_operationIndex markedOldComponents_subset h𝔥 hH h
    (fun _ hX ↦ (mem_markedOldComponents.1
      (p.2.treated_subset (p.2.choice.first_subset hX))).2) hLR

end Label

/-! ### The indices of the terms of a density -/

namespace Density

variable {G : GaugeGroup N} {ϱ : Density C G n} {hn : n ≤ C.k}

/-- **The marks of the earlier steps and operations on the terms of a density** (Core,
`def:local-density`): a mark at every pair `(i, □)` of the order `n`, for every term.  A term of the
construction carries them, and they are all that the condition (iv) of `def:treated-components`
reads of its history. -/
abbrev TermMarks (ϱ : Density C G n) (hn : n ≤ C.k) : Type _ :=
  ϱ.Index → C.HistorySlot n hn → HistoryMark

/-- **The small and old components of the terms of a density of the construction** (Core,
`def:treated-components`), for the indices `𝔥` of its terms. -/
def markedOldComponents (ϱ : Density C G n) (m : OperationMarks A a₀) (P : OperationParams)
    (𝔥 : ϱ.Index → C.HistorySlot n hn → A) : ϱ.ComponentSets :=
  fun t ↦ (ϱ.term t).label.markedOldComponents m P (𝔥 t)

theorem markedOldComponents_subset {m : OperationMarks A a₀} {P : OperationParams}
    {𝔥 : ϱ.Index → C.HistorySlot n hn → A} (t : ϱ.Index) :
    ϱ.markedOldComponents m P 𝔥 t ⊆ (ϱ.term t).label.smallOldComponents P :=
  Label.markedOldComponents_subset

/-- **The components which the operations of the orders `j ≥ H` have left lie in the regions of
large fields**, for every term of a density with the indices `𝔥`. -/
def HasRemainingMarksIn (ϱ : Density C G n) (m : OperationMarks A a₀) (H : ℕ)
    (𝔥 : ϱ.Index → C.HistorySlot n hn → A) : Prop :=
  ∀ t, C.RemainingMarksIn m H (𝔥 t) ((ϱ.term t).label.Z n)

/-- The density `ϱ₀` has no remaining components. -/
theorem hasRemainingMarksIn_zero {ϱ : Density C G 0} {h0 : 0 ≤ C.k} {m : OperationMarks A a₀}
    {H : ℕ} {𝔥 : ϱ.Index → C.HistorySlot 0 h0 → A} : ϱ.HasRemainingMarksIn m H 𝔥 :=
  fun _ ↦ CubeSystem.remainingMarksIn_zero

variable [CompactSpace G.carrier] [NeZero N]

section Step

variable {c : DensityConstants C G} {hk : n < C.k} (s : StepMarks A a₀)
  (𝔥 : ϱ.Index → C.HistorySlot n hk.le → A) (a : ℝ)

/-- **The indices of the terms of `F T ϱ`** (Core, `def:local-density`), for optional step data:
the index of the term of `ϱ` with the marks of the step; without step data there are no terms. -/
def stepOptIndex : ∀ σ : Option (ϱ.StepData c hk),
    ((ϱ.stepOpt σ).mulFactor a).Index → C.HistorySlot (n + 1) hk → A
  | none, i => i.elim
  | some _, i => i.2.index s (𝔥 i.1)

variable {s 𝔥 a} {m : OperationMarks A a₀}

/-- The indices of the terms of `F T ϱ` are without marks of an operation at the order `n + 1`. -/
theorem plainAt_stepOptIndex (hs : ∀ b, s.mark b ∈ m.plain) : ∀ (σ : Option (ϱ.StepData c hk))
    (i : ((ϱ.stepOpt σ).mulFactor a).Index), m.PlainAt (stepOptIndex s 𝔥 a σ i)
  | none, i => i.elim
  | some _, i => by
    rintro ⟨j, b⟩ hq
    obtain rfl : j = Fin.last n := Fin.ext (Nat.succ_injective hq)
    exact (congrArg (· ∈ m.plain) (i.2.index_last s (𝔥 i.1) b)).mpr (hs _)

/-- **A step keeps the remaining components in the regions of large fields.** -/
theorem HasRemainingMarksIn.stepOptIndex (hs : ∀ b, s.mark b ∈ m.plain) {H : ℕ}
    (h : ϱ.HasRemainingMarksIn m H 𝔥) : ∀ σ : Option (ϱ.StepData c hk),
      ((ϱ.stepOpt σ).mulFactor a).HasRemainingMarksIn m H (stepOptIndex s 𝔥 a σ)
  | none => fun i ↦ i.elim
  | some σ => fun i ↦ Label.StepTermIndex.remainingMarksIn_index hs (h i.1) _ (σ.setting i.1).hLR

end Step

section Operation

variable {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index}
  (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
  (m : OperationMarks A a₀) (𝔥 : ϱ.Index → C.HistorySlot n hn → A)

/-- **The indices of the terms of `𝐑ϱ`** (Core, `lem:operation-gluing`): the index of the term of
`ϱ` with the marks of the operation (`Label.operationIndex`). -/
def rCoreMeanOnIndex : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index → C.HistorySlot n hn → A :=
  fun p ↦ (ϱ.term p.1).label.operationIndex m (𝔥 p.1) p.2

variable {m 𝔥}

/-- **The operation which may treat the small and old components keeps the remaining components in
the regions of large fields**, if its order `h` is at most `H`. -/
theorem HasRemainingMarksIn.rCoreMeanOnIndex {H : ℕ} (h : ϱ.HasRemainingMarksIn m H 𝔥)
    (h𝔥 : ∀ t, m.PlainAt (𝔥 t)) (hH : P.IsActive C n → P.oldOrder n ≤ H) :
    (rCoreMeanOn D (ϱ.markedOldComponents m P.toOperationParams 𝔥) hL 𝔫 s c 𝔱).HasRemainingMarksIn
      m H (rCoreMeanOnIndex D (ϱ.markedOldComponents m P.toOperationParams 𝔥) hL 𝔫 s c 𝔱 m 𝔥) :=
  fun p ↦ Label.remainingMarksIn_operationIndex_markedOldComponents (h𝔥 p.1) hH (h p.1)
    (C.lt_L_mul_R_of_le_L hL n)

end Operation

/-! ### The locality of the density after the operation -/

namespace HistoryIndexing

variable {I : ϱ.HistoryIndexing hn A}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **A seed in the set `oldSeeds` is a component on which the operation acts** (Core,
`def:treated-components`(iv), `lem:local-density-seeds`): for a term whose index has the marks of
the seed. -/
theorem component_mem_markedOldComponents_iff {m : OperationMarks A a₀} {P : OperationParams}
    {t : ϱ.Index} {σ : C.HistorySeed n hn A}
    (h : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), I.index t q = σ.marks ⟨q, hq⟩) :
    σ.component ∈ ϱ.markedOldComponents m P I.index t ↔
      (ϱ.term t).label.IsSmallOld P σ.component ∧ σ ∈ CubeSystem.HistorySeed.oldSeeds m P :=
  Label.mem_markedOldComponents.trans
    (and_congr_right fun _ ↦ (CubeSystem.HistorySeed.mem_oldSeeds_iff h).symm)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The families of `lem:local-density-seeds`** (Core) with the condition (iv) of
`def:treated-components`: the term `t` is the term `t_F` of a family `F` of the seeds `oldSeeds` iff
it is that of a family of seeds without the condition, and the components of `F` are small and old
components of the construction in `t`, (i)–(v), those on which the operation acts. -/
theorem isSeedTerm_oldSeeds_iff {m : OperationMarks A a₀} {P : OperationParams} {t₀ t : ϱ.Index}
    {F : Finset (C.HistorySeed n hn A)} :
    I.IsSeedTerm P (CubeSystem.HistorySeed.oldSeeds m P) t₀ F t ↔
      I.IsSeedTerm P Set.univ t₀ F t ∧
        ∀ σ ∈ F, σ.component ∈ ϱ.markedOldComponents m P I.index t :=
  ⟨fun h ↦ ⟨{ h with mem_seeds := fun _ _ ↦ Set.mem_univ _ }, fun σ hσ ↦
      (component_mem_markedOldComponents_iff (h.index_of_mem σ hσ)).2
        ⟨h.isSmallOld σ hσ, h.mem_seeds σ hσ⟩⟩,
    fun h ↦ { h.1 with mem_seeds := fun σ hσ ↦
      ((component_mem_markedOldComponents_iff (h.1.index_of_mem σ hσ)).1 (h.2 σ hσ)).2 }⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The sets of the small and old components are local** (Core, the proof of
`lem:local-density-seeds`(i)). -/
theorem componentsLocal_markedOldComponents {m : OperationMarks A a₀} {P : OperationParams} :
    I.ComponentsLocal P (ϱ.markedOldComponents m P I.index) :=
  fun _ _ _ h h' ↦ Label.mem_markedOldComponents_congr h h'

variable {m : OperationMarks A I.trivialMark} {P : ROperationParams}
  {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
  (𝔱 : TransportRule G C.toScales)

theorem index_operation_eq {S : ϱ.ComponentSets}
    (hS : ∀ t, S t ⊆ (ϱ.term t).label.smallOldComponents P.toOperationParams) (hF : I.IsFresh m) :
    (operation D hL 𝔫 s c 𝔱 hS hF).index = rCoreMeanOnIndex D S hL 𝔫 s c 𝔱 m I.index := rfl

theorem index_step_eq {hk : n < C.k} (I : ϱ.HistoryIndexing hk.le A)
    (s : StepMarks A I.trivialMark) {c : DensityConstants C G} (σ : ϱ.StepData c hk) (a : ℝ) :
    (I.step s σ).index = stepOptIndex s I.index a (some σ) := rfl

/-- **`prop:operation-locality`** (Core) for the operation which may treat the small and old
components of the terms, (i)–(v) of `def:treated-components`: if (G₀) and the clause of (L) on the
sets of the labels hold for a fresh density with the width `c` of the condition (v), they hold for
`𝐑ϱ` with the width `max {3c + 3, 101}`. -/
theorem operation_locality_markedOldComponents (hF : I.IsFresh m) (hJ : ∀ i, i ∈ J)
    (hG : I.Glues P.width) (hL' : I.LabelsLocal P.width) :
    (operation D hL 𝔫 s c 𝔱 (S := ϱ.markedOldComponents m P.toOperationParams I.index)
        markedOldComponents_subset hF).Glues (operationWidth P.width) ∧
      (operation D hL 𝔫 s c 𝔱 (S := ϱ.markedOldComponents m P.toOperationParams I.index)
        markedOldComponents_subset hF).LabelsLocal (operationWidth P.width) :=
  operation_locality D hL 𝔫 s c 𝔱 _ hF componentsLocal_markedOldComponents hJ hG hL'

end HistoryIndexing

end Density

end WilsonLoop

end CoreLean
