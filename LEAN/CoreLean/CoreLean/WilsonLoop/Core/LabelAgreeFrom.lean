module

public import CoreLean.WilsonLoop.Core.OperationLift
public import CoreLean.WilsonLoop.Core.StepTransfer

/-!
# Labels and indices which agree from a scale on

Two labels of the same order *agree from the scale `s` on* (`Label.AgreeFrom`) if they have the
same sets `Ω_j`, `Λ_j`, `S_j` at the scales `j ≥ s` and the same relic regions; two indices agree
from `s` on (`CubeSystem.MarksAgreeFrom`) if they have the same marks at the slots of the scales
`j ≥ s`.  The step and the operation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-regions`, `def:treated-components`, `def:r-operation`) keep the agreement:

* a step reads the label only through `Z_n` (`Core/StepTransfer.lean`), so that the steps with the
  same new sets give agreeing new labels; this is the case of a constant scale of
  `Label.AgreeAbove.step` and `CubeSystem.MarksAgreeAbove.stepIndex` (`Core/LabelAgreeAbove.lean`);
* an operation of an old order `h ≥ s` reads the label at the scales `j ≥ h` and the marks at the
  slots of the scales `h ≤ j < n` (Core `def:treated-components`(i)–(v)), so that it has the same
  small and old components for the two labels (`Label.AgreeFrom.markedOldComponents_eq`), the same
  choices (`Label.operationChoiceCongrOfEq`), and corresponding choices give agreeing
  new labels and indices (`Label.AgreeFrom.rLabel`, `CubeSystem.MarksAgreeFrom.operationIndex`).

This is the bookkeeping of the *twin terms* of [WL] `lem:matched-decomposition`: a term whose
choices below the scale `s` are trivial and whose label and index agree from `s` on with those of
another term (`Core/ReplayedTerms.lean`).

## Main definitions

* `Label.AgreeFrom s ℓ ℓ'`, `CubeSystem.MarksAgreeFrom s 𝔥 𝔥'`: agreement from the scale `s` on.
* `CubeSystem.IsTrivialBelow s a₀ 𝔥`: the marks at the slots of the scales `j < s` are trivial;
  at `s = 2` this is `CubeSystem.IsTrivialAtFirstStep` (`CubeSystem.isTrivialBelow_two_iff`,
  `Core/ReplayedTerms.lean`).

## Main statements

* `Label.agreeFrom_zero_iff`, `CubeSystem.marksAgreeFrom_zero_iff`: agreement from the scale `0` on
  is equality.
* `Label.AgreeFrom.eq_of_Z_eq_empty`: labels which agree from a scale `s ≤ j + 1` on and have no
  large fields at the scale `j` are equal.
* `Label.AgreeFrom.isSmallOld_iff`, `Label.AgreeFrom.markedOldComponents_eq`,
  `Label.AgreeFrom.rLabel`, `CubeSystem.MarksAgreeFrom.operationIndex`: the operation of an old
  order `h ≥ s`.

## References

* Core `def:label`, `def:step-regions`, `def:treated-components`, `def:r-operation`, the new label
  after `lem:r-integrals`, `def:local-density`, `lem:operation-gluing`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### Labels which agree from a scale on -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **Two labels of the order `n` agree from the scale `s` on**: they have the same sets `Ω_j`,
`Λ_j`, `S_j` at the scales `j ≥ s` (Core `def:label`) and the same relic regions. -/
structure AgreeFrom (s : ℕ) (ℓ ℓ' : Label C n) : Prop where
  Ω_eq : ∀ j, s ≤ j → ℓ'.Ω j = ℓ.Ω j
  Λ_eq : ∀ j, s ≤ j → ℓ'.Λ j = ℓ.Λ j
  S_eq : ∀ j, s ≤ j → ℓ'.S j = ℓ.S j
  relics_eq : ℓ'.relics = ℓ.relics

variable {s : ℕ} {ℓ ℓ' : Label C n}

@[refl]
theorem AgreeFrom.refl (s : ℕ) (ℓ : Label C n) : ℓ.AgreeFrom s ℓ :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

theorem AgreeFrom.symm (h : ℓ.AgreeFrom s ℓ') : ℓ'.AgreeFrom s ℓ :=
  ⟨fun j hj ↦ (h.Ω_eq j hj).symm, fun j hj ↦ (h.Λ_eq j hj).symm, fun j hj ↦ (h.S_eq j hj).symm,
    h.relics_eq.symm⟩

theorem AgreeFrom.trans {ℓ'' : Label C n} (h : ℓ.AgreeFrom s ℓ') (h' : ℓ'.AgreeFrom s ℓ'') :
    ℓ.AgreeFrom s ℓ'' :=
  ⟨fun j hj ↦ (h'.Ω_eq j hj).trans (h.Ω_eq j hj), fun j hj ↦ (h'.Λ_eq j hj).trans (h.Λ_eq j hj),
    fun j hj ↦ (h'.S_eq j hj).trans (h.S_eq j hj), h'.relics_eq.trans h.relics_eq⟩

/-- Labels which agree from a scale on agree from every larger scale on. -/
theorem AgreeFrom.mono {s' : ℕ} (h : ℓ.AgreeFrom s ℓ') (hs : s ≤ s') : ℓ.AgreeFrom s' ℓ' :=
  ⟨fun j hj ↦ h.Ω_eq j (hs.trans hj), fun j hj ↦ h.Λ_eq j (hs.trans hj),
    fun j hj ↦ h.S_eq j (hs.trans hj), h.relics_eq⟩

/-- **Labels agree from the scale `0` on iff they are equal.** -/
theorem agreeFrom_zero_iff : ℓ.AgreeFrom 0 ℓ' ↔ ℓ' = ℓ := by
  refine ⟨fun h ↦ Label.ext (funext fun j ↦ h.Ω_eq j j.zero_le) (funext fun j ↦ h.Λ_eq j j.zero_le)
    (funext fun j ↦ h.S_eq j j.zero_le) h.relics_eq, ?_⟩
  rintro rfl
  exact .refl 0 _

variable (h : ℓ.AgreeFrom s ℓ')
include h

/-- The regions of large fields agree from the scale `s` on. -/
theorem AgreeFrom.Z_eq {j : ℕ} (hj : s ≤ j) : ℓ'.Z j = ℓ.Z j := by
  rw [Z, Z, h.Λ_eq j hj]

/-- **Labels which agree from a scale `s ≤ j + 1` on and have no large fields at the scale `j` are
equal**: below `j + 1` both have `Ω_i = Λ_i = 𝕋` and `S_i = ∅`. -/
theorem AgreeFrom.eq_of_Z_eq_empty {j : ℕ} (hs : s ≤ j + 1) (hZ : ℓ.Z j = ∅) (hZ' : ℓ'.Z j = ∅) :
    ℓ' = ℓ := by
  replace h := h.mono hs
  have hΛ : ∀ ℓ₀ : Label C n, ℓ₀.Z j = ∅ → ∀ i ≤ j, ℓ₀.Λ i = univ := fun ℓ₀ hZ i hi ↦ by
    have := subset_empty.1 (hZ ▸ ℓ₀.Z_mono hi)
    rwa [Z, compl_eq_empty_iff] at this
  have hΩ : ∀ ℓ₀ : Label C n, ℓ₀.Z j = ∅ → ∀ i ≤ j, ℓ₀.Ω i = univ := fun ℓ₀ hZ i hi ↦
    eq_univ_of_forall fun x ↦ ℓ₀.Λ_subset_Ω i (by rw [hΛ ℓ₀ hZ i hi]; exact mem_univ x)
  have hS : ∀ ℓ₀ : Label C n, ℓ₀.Z j = ∅ → ∀ i ≤ j, ℓ₀.S i = ∅ := fun ℓ₀ hZ i hi ↦ by
    have := ℓ₀.disjoint_S_Λ i
    rw [hΛ ℓ₀ hZ i hi] at this
    exact eq_empty_of_forall_notMem fun x hx ↦ disjoint_left.1 this hx (mem_univ x)
  refine Label.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (funext fun i ↦ ?_) h.relics_eq
  · rcases le_or_gt (j + 1) i with hi | hi
    exacts [h.Ω_eq i hi, (hΩ ℓ' hZ' i (by omega)).trans (hΩ ℓ hZ i (by omega)).symm]
  · rcases le_or_gt (j + 1) i with hi | hi
    exacts [h.Λ_eq i hi, (hΛ ℓ' hZ' i (by omega)).trans (hΛ ℓ hZ i (by omega)).symm]
  · rcases le_or_gt (j + 1) i with hi | hi
    exacts [h.S_eq i hi, (hS ℓ' hZ' i (by omega)).trans (hS ℓ hZ i (by omega)).symm]

/-- The cubes of `π_j` of the regions of large fields agree from the scale `s` on. -/
theorem AgreeFrom.largeCubes_eq {j : ℕ} (hj : s ≤ j) (hjk : j ≤ C.k) :
    ℓ'.largeCubes j hjk = ℓ.largeCubes j hjk := by
  rw [largeCubes, largeCubes, h.Z_eq hj]

/-- The components of `Z_n` agree if `s ≤ n`. -/
theorem AgreeFrom.largeComponents_eq (hs : s ≤ n) : ℓ'.largeComponents = ℓ.largeComponents := by
  rw [largeComponents, largeComponents, h.largeCubes_eq hs]

/-- The sets `W_j^{∼k}` of a component agree at the scales `j ≥ s`. -/
theorem AgreeFrom.oldNbhd_eq {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} (hj : s ≤ j) (k : ℕ) :
    ℓ'.oldNbhd X j k = ℓ.oldNbhd X j k := by
  unfold oldNbhd oldCubes
  split_ifs with hjn
  · rw [h.largeCubes_eq hj]
  · rfl

/-! ### The operation -/

variable {P : OperationParams}

/-- **A component is small and old for both labels or for neither** (Core
`def:treated-components`(i)–(iii), (v)), when the old order is at least `s`: the conditions read the
sets of the scales `j ≥ h` and the components of `Z_n`. -/
theorem AgreeFrom.isSmallOld {X : Finset (C.pi n ℓ.ord_le).Idx} (hs : s ≤ P.oldOrder n)
    (hX : ℓ.IsSmallOld P X) : ℓ'.IsSmallOld P X := by
  have hcomp := h.largeComponents_eq (hs.trans (P.oldOrder_le n))
  exact
    { mem_largeComponents := by rw [hcomp]; exact hX.mem_largeComponents
      isActive := hX.isActive
      inCube := hX.inCube
      inShortBox := hX.inShortBox
      isBox_inter := fun j hj hjn ↦ by
        rw [h.Z_eq (hs.trans hj)]
        exact hX.isBox_inter j hj hjn
      inCube_inter := fun j hj hjn ↦ by
        rw [h.Z_eq (hs.trans hj)]
        exact hX.inCube_inter j hj hjn
      sdiff_Ω := fun j hj hjn ↦ by
        rw [h.Ω_eq (j + 1) (by omega), h.oldNbhd_eq (hs.trans hj)]
        exact hX.sdiff_Ω j hj hjn
      Z_inter := fun j hj hjn ↦ by
        rw [h.Z_eq (by omega), h.oldNbhd_eq (hs.trans hj)]
        exact hX.Z_inter j hj hjn
      S_inter := fun j hj hjn ↦ by
        rw [h.S_eq (j + 1) (by omega), h.Ω_eq (j + 1) (by omega)]
        exact hX.S_inter j hj hjn
      free := fun X' hX' hne ↦ hX.free X' (by rwa [hcomp] at hX') hne }

theorem AgreeFrom.isSmallOld_iff {X : Finset (C.pi n ℓ.ord_le).Idx} (hs : s ≤ P.oldOrder n) :
    ℓ'.IsSmallOld P X ↔ ℓ.IsSmallOld P X :=
  ⟨h.symm.isSmallOld hs, h.isSmallOld hs⟩

/-- The small and old components agree when the old order is at least `s`. -/
theorem AgreeFrom.smallOldComponents_eq (hs : s ≤ P.oldOrder n) :
    ℓ'.smallOldComponents P = ℓ.smallOldComponents P := by
  ext X
  rw [mem_smallOldComponents, mem_smallOldComponents, h.isSmallOld_iff hs]

/-- **Treatments with the same components keep the agreement** (Core, the new label after
`lem:r-integrals`): the new sets `Ω_j ∪ 𝒵`, `Λ_j ∪ 𝒵`, `Λ_n ∪ ⋃_{𝒳₁} X`, `S_j \ 𝒵`,
`S_n \ ⋃_{𝒳₁} X` and the new relic regions are formed from the same sets. -/
theorem AgreeFrom.rLabel {ρ : ℓ.RChoice} {ρ' : ℓ'.RChoice} (ht : ρ'.treated = ρ.treated)
    (hf : ρ'.first = ρ.first) (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).AgreeFrom s (ℓ'.rLabel ρ' hLR) := by
  have hreg : ρ'.region = ρ.region := by
    rw [RChoice.region, RChoice.region, treatedRegion, treatedRegion, ht]
  have hfirst : ρ'.firstRegion = ρ.firstRegion := by
    rw [RChoice.firstRegion, RChoice.firstRegion, hf]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · by_cases hjn : j ≤ n
    · rw [rLabel_Ω_of_le _ _ hjn, rLabel_Ω_of_le _ _ hjn, h.Ω_eq j hj, hreg]
    · rw [Label.Ω_of_lt _ _ (by omega), Label.Ω_of_lt _ _ (by omega)]
  · rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [rLabel_Λ_of_lt _ _ hjn, rLabel_Λ_of_lt _ _ hjn, h.Λ_eq j hj, hreg]
    · rw [rLabel_Λ_self, rLabel_Λ_self, h.Λ_eq _ hj, hfirst]
    · rw [Label.Λ_of_lt _ _ hjn, Label.Λ_of_lt _ _ hjn]
  · rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [rLabel_S_of_lt _ _ hjn, rLabel_S_of_lt _ _ hjn, h.S_eq j hj, hreg]
    · rw [rLabel_S_self, rLabel_S_self, h.S_eq _ hj, hfirst]
    · rw [Label.S_of_lt _ _ hjn, Label.S_of_lt _ _ hjn]
  · rw [rLabel_relics, rLabel_relics, h.relics_eq, ht, hf, hreg]

end Label

/-! ### Indices which agree from a scale on -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A} {s : ℕ}

/-- **Two indices agree from the scale `s` on** (Core `def:local-density`): they have the same
marks at the slots `(j, □)` of the scales `j ≥ s`. -/
def MarksAgreeFrom (s : ℕ) (𝔥 𝔥' : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, s ≤ (q.1 : ℕ) + 1 → 𝔥' q = 𝔥 q

/-- **The marks of an index below the scale `s` are trivial**: the slots `(j, □)` of the scales
`j < s` have the trivial mark `a₀`. -/
def IsTrivialBelow (s : ℕ) (a₀ : A) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 < s → 𝔥 q = a₀

section Basic

variable {𝔥 𝔥' 𝔥'' : C.HistorySlot n hn → A}

theorem MarksAgreeFrom.refl (s : ℕ) (𝔥 : C.HistorySlot n hn → A) : MarksAgreeFrom s 𝔥 𝔥 :=
  fun _ _ ↦ rfl

theorem MarksAgreeFrom.symm (h : MarksAgreeFrom s 𝔥 𝔥') : MarksAgreeFrom s 𝔥' 𝔥 :=
  fun q hq ↦ (h q hq).symm

theorem MarksAgreeFrom.trans (h : MarksAgreeFrom s 𝔥 𝔥') (h' : MarksAgreeFrom s 𝔥' 𝔥'') :
    MarksAgreeFrom s 𝔥 𝔥'' :=
  fun q hq ↦ (h' q hq).trans (h q hq)

/-- Indices which agree from a scale on agree from every larger scale on. -/
theorem MarksAgreeFrom.mono {s' : ℕ} (h : MarksAgreeFrom s 𝔥 𝔥') (hs : s ≤ s') :
    MarksAgreeFrom s' 𝔥 𝔥' :=
  fun q hq ↦ h q (hs.trans hq)

/-- **Indices agree from the scale `0` on iff they are equal.** -/
theorem marksAgreeFrom_zero_iff : MarksAgreeFrom 0 𝔥 𝔥' ↔ 𝔥' = 𝔥 :=
  ⟨fun h ↦ funext fun q ↦ h q (Nat.zero_le _), fun h q _ ↦ congrFun h q⟩

/-- Trivial marks below a scale are trivial below every smaller scale. -/
theorem IsTrivialBelow.mono {s' : ℕ} (h : IsTrivialBelow s a₀ 𝔥) (hs : s' ≤ s) :
    IsTrivialBelow s' a₀ 𝔥 :=
  fun q hq ↦ h q (hq.trans_le hs)

/-- Every index has trivial marks below the scale `0`: no slot lies below it. -/
theorem isTrivialBelow_zero (𝔥 : C.HistorySlot n hn → A) : IsTrivialBelow 0 a₀ 𝔥 :=
  fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

/-- **The marks of an index are trivial below the scale `n + 1` iff all are trivial.** -/
theorem isTrivialBelow_succ_iff : IsTrivialBelow (n + 1) a₀ 𝔥 ↔ 𝔥 = fun _ ↦ a₀ :=
  ⟨fun h ↦ funext fun q ↦ h q (by have := q.1.2; omega), fun h q _ ↦ congrFun h q⟩

end Basic

/-- **Indices which agree from the scale `s` on have the condition (iv) of
`def:treated-components` together**, at an old order `h ≥ s`: it reads the slots of the scales
`h ≤ j < n`. -/
theorem MarksAgreeFrom.hasNoRemainingMarks_iff {𝔥 𝔥' : C.HistorySlot n hn → A}
    (h : MarksAgreeFrom s 𝔥 𝔥') {m : Density.OperationMarks A a₀} {P : OperationParams}
    (hs : s ≤ P.oldOrder n) (X : Finset (C.pi n hn).Idx) :
    C.HasNoRemainingMarks m P X 𝔥' ↔ C.HasNoRemainingMarks m P X 𝔥 :=
  forall_congr' fun q ↦ forall_congr' fun _ ↦ forall_congr' fun hq ↦ by
    rw [h q (hs.trans hq)]

section Operation

variable {ℓ ℓ' : Label C n} {m : Density.OperationMarks A a₀} {P : OperationParams}
  {𝔥 𝔥' : C.HistorySlot n hn → A}

/-- **Indices which agree from the scale `s` on stay so under operations with the same components
and the same answers** (Core `lem:operation-gluing`): the operations write the answers of a
component at the slots of their order `n` in it. -/
theorem MarksAgreeFrom.operationIndex (h𝔥 : MarksAgreeFrom s 𝔥 𝔥')
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {S' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)}
    (hS : S ⊆ ℓ.smallOldComponents P) (hS' : S' ⊆ ℓ'.smallOldComponents P) (hSS : S' = S)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) (p' : ℓ'.Orientations S' × ℓ'.SmallOldChoice P S')
    (hp : ∀ X ∈ S, Label.operationAnswers p' X = Label.operationAnswers p X) :
    MarksAgreeFrom s (ℓ.operationIndex m 𝔥 p) (ℓ'.operationIndex m 𝔥' p') := by
  intro q hq
  by_cases H : ∃ X ∈ S, (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hqn, hqX⟩ := H
    rw [Label.operationIndex_of_mem hS' hqn (hSS ▸ hX) hqX,
      Label.operationIndex_of_mem hS hqn hX hqX, h𝔥 q hq, hp X hX]
  · push Not at H
    rw [Label.operationIndex_of_forall_not H, Label.operationIndex_of_forall_not (hSS ▸ H),
      h𝔥 q hq]

/-- **An operation keeps the trivial marks below the scale `s`** if its order is at least `s`: it
writes at the slots of its order only. -/
theorem IsTrivialBelow.operationIndex (h : IsTrivialBelow s a₀ 𝔥') (hsn : s ≤ n)
    {S' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)}
    (p' : ℓ'.Orientations S' × ℓ'.SmallOldChoice P S') :
    IsTrivialBelow s a₀ (ℓ'.operationIndex m 𝔥' p') := fun q hq ↦
  (Label.operationIndex_of_forall_not fun _ _ hqn _ ↦ by omega).trans (h q hq)

end Operation

end CubeSystem

/-! ### The operation of an old order at least `s` -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {s : ℕ} {ℓ ℓ' : Label C n} {A : Type} {a₀ : A}
  {m : Density.OperationMarks A a₀} {P : OperationParams} {𝔥 𝔥' : C.HistorySlot n hn → A}
  (h : ℓ.AgreeFrom s ℓ') (h𝔥 : CubeSystem.MarksAgreeFrom s 𝔥 𝔥') (hs : s ≤ P.oldOrder n)
include h h𝔥 hs

/-- **The components which the operation may treat agree** (Core `def:treated-components`), at an
old order `h ≥ s`: the conditions (i)–(iii), (v) (`AgreeFrom.smallOldComponents_eq`) and the
condition (iv) (`CubeSystem.MarksAgreeFrom.hasNoRemainingMarks_iff`). -/
theorem AgreeFrom.markedOldComponents_eq :
    ℓ'.markedOldComponents m P 𝔥' = ℓ.markedOldComponents m P 𝔥 := by
  classical
  rw [markedOldComponents, markedOldComponents, h.smallOldComponents_eq hs]
  exact filter_congr fun X _ ↦ h𝔥.hasNoRemainingMarks_iff hs X

/-- **The bijection of the choices of two operations of an old order `h ≥ s`** on labels and indices
which agree from `s` on: the choices of the same components (`Label.operationChoiceCongrOfEq`). -/
noncomputable def AgreeFrom.operationChoiceEquiv :
    ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
        ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥) ≃
      ℓ'.Orientations (ℓ'.markedOldComponents m P 𝔥') ×
        ℓ'.SmallOldChoice P (ℓ'.markedOldComponents m P 𝔥') :=
  operationChoiceCongrOfEq markedOldComponents_subset markedOldComponents_subset
    (h.markedOldComponents_eq h𝔥 hs)

variable (p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
  ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥))

/-- **Corresponding choices of two operations of an old order `h ≥ s` form labels which agree from
`s` on.** -/
theorem AgreeFrom.agreeFrom_rLabel_operationChoiceEquiv (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel p.2.choice hLR).AgreeFrom s
      (ℓ'.rLabel (AgreeFrom.operationChoiceEquiv h h𝔥 hs p).2.choice hLR) :=
  h.rLabel (treated_operationChoiceCongrOfEq p) (first_operationChoiceCongrOfEq p) hLR

/-- **Corresponding choices of two operations of an old order `h ≥ s` form indices which agree from
`s` on.** -/
theorem AgreeFrom.marksAgreeFrom_operationIndex_operationChoiceEquiv :
    CubeSystem.MarksAgreeFrom s (ℓ.operationIndex m 𝔥 p)
      (ℓ'.operationIndex m 𝔥' (AgreeFrom.operationChoiceEquiv h h𝔥 hs p)) :=
  h𝔥.operationIndex markedOldComponents_subset markedOldComponents_subset
    (h.markedOldComponents_eq h𝔥 hs) p _ fun X _ ↦ operationAnswers_operationChoiceCongrOfEq p X

end Label

end WilsonLoop

end CoreLean
