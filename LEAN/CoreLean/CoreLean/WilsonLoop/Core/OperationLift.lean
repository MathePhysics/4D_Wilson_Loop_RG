module

public import CoreLean.WilsonLoop.Core.ComponentLift
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.Image

/-!
# The operation of run B at a shared scale is the lift of the operation of run A

Supplement `S-lem:matched-terms` (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`): matched
terms of the two runs have "the same small and old components at every order", and "the sets of the
admissible choices are defined by the same rules".  This file proves it for the operation of the
order `n` of run A and the operation of the order `n + 1` of run B, with the same data, where that
of run A is active, for labels which agree at the shared scales (`Label.AgreeShifted`) and indices
which agree there (`CubeSystem.MarksAgreeShifted`):

* the small and old components with the condition (iv) of Core `def:treated-components` of run B
  are the lifts of those of run A (`Label.AgreeShifted.markedOldComponents_eq_map`): the conditions
  (i)–(iii), (v) by `Core/ComponentLift.lean`, the condition (iv) because it reads the marks of the
  slots of the scales `j ≥ h ≥ 1`, which are the shifts of slots of run A;
* the lift of the components is a bijection of the choices of the two operations
  (`Label.operationChoiceCongr`, for any bijection of the cubes which maps the components which
  the operations may treat onto each other), with the same answers at corresponding components
  (`Label.operationAnswers_operationChoiceCongr`);
* corresponding choices form agreeing new labels (`Label.AgreeShifted.agreeShifted_rLabel`, Core,
  the new label after `lem:r-integrals`) and agreeing new indices
  (`CubeSystem.MarksAgreeShifted.operationIndex`, Core `lem:operation-gluing`).

## Main definitions

* `CubeSystem.HistorySlot.IsShift q q'`, `CubeSystem.MarksAgreeShifted 𝔥 𝔥'`: a slot of run B is
  the shift of a slot of run A; two indices agree at the shared scales.
* `CubeSystem.HistorySlot.shift`: the shift of a slot of run A.
* `Label.SmallOldChoice.map`: the transport of a choice of the treated components.
* `Label.Orientations.congr`, `Label.SmallOldChoice.congr`, `Label.operationChoiceCongr`: the
  transport of the choices of an operation along a bijection of the cubes.
* `Label.operationChoiceCongrOfEq`: the bijection of the choices of two operations which may treat
  the same components of two labels of one order.
* `Label.AgreeShifted.operationChoiceEquiv`: the bijection of the choices of the operations of the
  two runs.

## Main statements

* `CubeSystem.HistorySlot.isShift_iff_shift_eq`, `CubeSystem.HistorySlot.exists_shift_eq`,
  `CubeSystem.marksAgreeShifted_iff`: a slot of run B is the shift of a slot of run A exactly if it
  is its image under `shift`, every slot of a shared scale is a shift, and two indices agree at the
  shared scales iff they agree at the shifts.
* `CubeSystem.MarksAgreeShifted.hasNoRemainingMarks_map_iff`: the condition (iv) of
  `def:treated-components` in the two runs.
* `Label.AgreeShifted.markedOldComponents_eq_map`: the components which the operations may treat.
* `Label.AgreeShifted.agreeShifted_rLabel`, `CubeSystem.MarksAgreeShifted.operationIndex`: the new
  labels and indices of corresponding choices agree.
* `Label.AgreeShifted.agreeShifted_rLabel_operationChoiceEquiv`,
  `Label.AgreeShifted.marksAgreeShifted_operationIndex_operationChoiceEquiv`: **Supplement
  `S-lem:matched-terms` for an active operation**, in both directions at once.

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`; [WL] `lem:matched-decomposition`.
* Core `def:treated-components`, `def:r-operation`, `lem:operation-gluing`, `def:local-density`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### Slots and marks at the shared scales -/

namespace CubeSystem

variable {C C' : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-- **The slot `q'` of run B is the slot `q` of run A at the shared scale** (Core
`def:local-density`; Supplement `S-def:matched-terms`(i)): its scale is one higher, and its cube is
the preimage of that of `q` under the blocking. -/
def HistorySlot.IsShift {hn' : n + 1 ≤ C'.k} (q : C.HistorySlot n hn)
    (q' : C'.HistorySlot (n + 1) hn') : Prop :=
  (q'.1 : ℕ) = q.1 + 1 ∧ q'.sites = blockPreimage C.L C'.size q.sites

/-- **Two indices agree at the shared scales** (Supplement `S-def:matched-terms`(i): the choices at
every shared scale `j ≥ 1` are the same): the index `𝔥'` of run B has at a slot the mark of the
index `𝔥` of run A at the slot of which it is the shift.  The marks of run B at the scale of its
extra step are free. -/
def MarksAgreeShifted {hn' : n + 1 ≤ C'.k} {A : Type*} (𝔥 : C.HistorySlot n hn → A)
    (𝔥' : C'.HistorySlot (n + 1) hn' → A) : Prop :=
  ∀ q q', HistorySlot.IsShift q q' → 𝔥' q' = 𝔥 q

/-- At the order `0` there are no slots of run A. -/
theorem marksAgreeShifted_zero {A : Type*} {h0 : 0 ≤ C.k} {h1 : 0 + 1 ≤ C'.k}
    (𝔥 : C.HistorySlot 0 h0 → A) (𝔥' : C'.HistorySlot (0 + 1) h1 → A) :
    MarksAgreeShifted 𝔥 𝔥' :=
  fun q _ _ ↦ q.1.elim0

/-- **The shift of a slot of run A**: the slot of run B of the next scale whose cube is the lift
of its cube. -/
def HistorySlot.shift (hC : C.IsShift C') (hn' : n + 1 ≤ C'.k) (q : C.HistorySlot n hn) :
    C'.HistorySlot (n + 1) hn' :=
  ⟨q.1.succ, (hC.isLift_s q.succ_le
    ((Nat.succ_le_succ (Nat.succ_le_of_lt q.1.isLt)).trans hn')).cubeEquiv q.2⟩

section shift

variable (hC : C.IsShift C') (hn' : n + 1 ≤ C'.k)

@[simp]
theorem HistorySlot.shift_fst (q : C.HistorySlot n hn) : (shift hC hn' q).1 = q.1.succ :=
  rfl

/-- The cube of the shift of a slot is the preimage of its cube under the blocking. -/
@[simp]
theorem HistorySlot.sites_shift (q : C.HistorySlot n hn) :
    (shift hC hn' q).sites = blockPreimage C.L C'.size q.sites :=
  IsLift.sites_cubeEquiv _ _

/-- **The shift of a slot is a shift of it.** -/
theorem HistorySlot.isShift_shift (q : C.HistorySlot n hn) : q.IsShift (shift hC hn' q) :=
  ⟨rfl, sites_shift hC hn' q⟩

/-- **A slot of run B is the shift of a slot of run A exactly if it is its image under `shift`**:
a cube is determined by its sites (`CubeGrid.IsLift.sites_eq_blockPreimage_iff`). -/
theorem HistorySlot.isShift_iff_shift_eq {q : C.HistorySlot n hn}
    {q' : C'.HistorySlot (n + 1) hn'} : q.IsShift q' ↔ shift hC hn' q = q' := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ isShift_shift hC hn' q⟩
  obtain ⟨⟨i, hi⟩, b⟩ := q
  obtain ⟨⟨i', hi'⟩, b'⟩ := q'
  obtain rfl : i' = i + 1 := h1
  exact Sigma.ext rfl (heq_of_eq ((IsLift.sites_eq_blockPreimage_iff _).1 h2).symm)

/-- **Distinct slots have distinct shifts.** -/
theorem HistorySlot.shift_injective : Function.Injective (shift hC hn' (hn := hn)) := by
  rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ h
  obtain rfl : i = i₂ := by simpa using congrArg (fun q ↦ (q.1 : ℕ)) h
  have h2 := congrArg HistorySlot.sites h
  rw [sites_shift, sites_shift, hC.blockPreimage_inj] at h2
  exact Sigma.ext rfl (heq_of_eq (CubeGrid.sites_injective _ h2))

/-- The shift of a slot of the order `n` read at the order `n + 1` is the shift read there. -/
theorem HistorySlot.shift_castSucc {hk : n + 1 ≤ C.k} {hk' : n + 1 + 1 ≤ C'.k}
    (q : C.HistorySlot n (Nat.le_of_succ_le hk)) :
    shift hC hk' (q.castSucc (hk := hk)) = (shift hC (Nat.le_of_succ_le hk') q).castSucc :=
  rfl

/-- The shift of the slot of a cube of `𝗌_{n+1}` is the slot of the lift of the cube. -/
theorem HistorySlot.shift_last (hk : n + 1 ≤ C.k) (hk' : n + 1 + 1 ≤ C'.k)
    (b : (C.s (n + 1) hk).Idx) :
    shift hC hk' (.last hk b) = .last hk' ((hC.isLift_s hk hk').cubeEquiv b) :=
  rfl

end shift

/-- **Two indices agree at the shared scales iff they agree at the shifts.** -/
theorem marksAgreeShifted_iff (hC : C.IsShift C') {hn' : n + 1 ≤ C'.k} {A : Type*}
    {𝔥 : C.HistorySlot n hn → A} {𝔥' : C'.HistorySlot (n + 1) hn' → A} :
    MarksAgreeShifted 𝔥 𝔥' ↔ ∀ q, 𝔥' (HistorySlot.shift hC hn' q) = 𝔥 q :=
  forall_congr' fun q ↦ ⟨fun H ↦ H _ (HistorySlot.isShift_shift hC hn' q), fun H _ hq ↦
    (HistorySlot.isShift_iff_shift_eq hC hn').1 hq ▸ H⟩

variable (hn) in
/-- **Every slot of run B of a shared scale is a shift.** -/
theorem HistorySlot.exists_shift_eq (hC : C.IsShift C') {hn' : n + 1 ≤ C'.k}
    (q' : C'.HistorySlot (n + 1) hn')
    (hq' : 1 ≤ (q'.1 : ℕ)) : ∃ q : C.HistorySlot n hn, shift hC hn' q = q' := by
  obtain ⟨⟨_ | i, hi⟩, b'⟩ := q'
  · exact absurd hq' (by simp)
  obtain ⟨b, rfl⟩ := (hC.isLift_s (j := i + 1) ((Nat.lt_succ_iff.1 hi).trans hn)
    ((Nat.succ_le_of_lt hi).trans hn')).cubeEquiv.surjective b'
  exact ⟨⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, b⟩, rfl⟩

/-- **The condition (iv) of `def:treated-components` in the two runs**: for indices which agree at
the shared scales, the lift of a union of cubes of `π_n` has the condition at the order `n + 1` of
run B iff it has it at the order `n` of run A, where the operation of run A is active: the
condition reads the slots of the scales `j ≥ h + 1 ≥ 2` of run B, which are the shifts of the slots
of the scales `j - 1 ≥ h` of run A (`HistorySlot.exists_shift_eq`). -/
theorem MarksAgreeShifted.hasNoRemainingMarks_map_iff (hC : C.IsShift C') {hn' : n + 1 ≤ C'.k}
    {A : Type} {a₀ : A}
    {m : Density.OperationMarks A a₀} {P : OperationParams} {𝔥 : C.HistorySlot n hn → A}
    {𝔥' : C'.HistorySlot (n + 1) hn' → A} (h𝔥 : MarksAgreeShifted 𝔥 𝔥') (ha : P.IsActive C n)
    (X : Finset (C.pi n hn).Idx) :
    C'.HasNoRemainingMarks m P (X.map (hC.isLift_pi hn hn').cubeEquiv.toEmbedding) 𝔥' ↔
      C.HasNoRemainingMarks m P X 𝔥 := by
  rw [marksAgreeShifted_iff hC] at h𝔥
  have h1 := ha.one_le_oldOrder
  have hold := ha.oldOrder_succ
  have hsites (q : C.HistorySlot n hn) :
      (HistorySlot.shift hC hn' q).sites ⊆
          (C'.pi (n + 1) hn').unionSites (X.map (hC.isLift_pi hn hn').cubeEquiv.toEmbedding) ↔
        q.sites ⊆ (C.pi n hn).unionSites X := by
    rw [HistorySlot.sites_shift, (hC.isLift_pi hn hn').unionSites_map,
      hC.blockPreimage_subset_blockPreimage_iff]
  constructor
  · intro hB q hq hq1 hq2
    rw [← h𝔥 q]
    refine hB _ ((hsites q).2 hq) ?_ ?_ <;>
      simp only [HistorySlot.shift_fst, Fin.val_succ, hold] <;> omega
  · intro hA q' hq' hq1 hq2
    obtain ⟨q, rfl⟩ := HistorySlot.exists_shift_eq hn hC q' (by omega)
    rw [h𝔥 q]
    simp only [HistorySlot.shift_fst, Fin.val_succ, hold] at hq1 hq2
    exact hA q ((hsites q).1 hq') (by omega) (by omega)

end CubeSystem

/-! ### The transport of the choices of an operation -/

namespace Label

variable {C C' : CubeSystem} {n n' : ℕ} {ℓ : Label C n} {ℓ' : Label C' n'} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {S' : Finset (Finset (C'.pi n' ℓ'.ord_le).Idx)}
  (e : (C.pi n ℓ.ord_le).Idx ≃ (C'.pi n' ℓ'.ord_le).Idx)

/-- **The transport of the orientations** along a bijection of the cubes which maps the components
`S` onto the components `S'`. -/
def Orientations.congr (hSS : S.map e.finsetCongr.toEmbedding = S') :
    ℓ.Orientations S ≃ ℓ'.Orientations S' :=
  (e.finsetCongr.subtypeEquiv fun X ↦ by
    rw [← hSS]
    exact (mem_map' e.finsetCongr.toEmbedding).symm).arrowCongr (Equiv.refl _)

/-- The transported orientation of the lift of a component is its orientation. -/
@[simp]
theorem Orientations.extend_congr (hSS : S.map e.finsetCongr.toEmbedding = S')
    (r : ℓ.Orientations S) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    (Orientations.congr (ℓ' := ℓ') e hSS r).extend (X.map e.toEmbedding) = r.extend X := by
  subst hSS
  by_cases hX : X ∈ S
  · have hX' : X.map e.toEmbedding ∈ S.map e.finsetCongr.toEmbedding :=
      (mem_map' e.finsetCongr.toEmbedding).2 hX
    rw [extend_of_mem _ hX, extend_of_mem _ hX']
    exact congrArg r (Subtype.ext (e.finsetCongr.symm_apply_apply X))
  · have hX' : X.map e.toEmbedding ∉ S.map e.finsetCongr.toEmbedding :=
      fun h ↦ hX ((mem_map' e.finsetCongr.toEmbedding).1 h)
    rw [extend_of_notMem _ hX, extend_of_notMem _ hX']

/-- **The transport of a choice of the treated components** along a bijection of the cubes which
maps the components `S` onto the components `S'`: the images of `𝒳₁ ⊆ 𝒳`. -/
def SmallOldChoice.map (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map e.finsetCongr.toEmbedding = S') (ρ : ℓ.SmallOldChoice P S) :
    ℓ'.SmallOldChoice P S' :=
  .ofSubset hS' (hSS ▸ map_subset_map.2 ρ.treated_subset) (map_subset_map.2 ρ.choice.first_subset)

@[simp]
theorem SmallOldChoice.treated_map (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map e.finsetCongr.toEmbedding = S') (ρ : ℓ.SmallOldChoice P S) :
    (ρ.map e hS' hSS).choice.treated = ρ.choice.treated.map e.finsetCongr.toEmbedding :=
  rfl

@[simp]
theorem SmallOldChoice.first_map (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map e.finsetCongr.toEmbedding = S') (ρ : ℓ.SmallOldChoice P S) :
    (ρ.map e hS' hSS).choice.first = ρ.choice.first.map e.finsetCongr.toEmbedding :=
  rfl

/-- **The transport of the choices of the treated components** along a bijection of the cubes
which maps the components `S` which the operation may treat onto the components `S'`. -/
def SmallOldChoice.congr (hS : S ⊆ ℓ.smallOldComponents P) (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map e.finsetCongr.toEmbedding = S') :
    ℓ.SmallOldChoice P S ≃ ℓ'.SmallOldChoice P S' where
  toFun ρ := ρ.map e hS' hSS
  invFun ρ := ρ.map e.symm hS ((map_symm_eq_iff e.finsetCongr).2 hSS.symm)
  left_inv _ := SmallOldChoice.ext ((map_symm_eq_iff e.finsetCongr).2 rfl)
    ((map_symm_eq_iff e.finsetCongr).2 rfl)
  right_inv _ := SmallOldChoice.ext ((map_symm_eq_iff e.symm.finsetCongr).2 rfl)
    ((map_symm_eq_iff e.symm.finsetCongr).2 rfl)

@[simp]
theorem SmallOldChoice.congr_apply (hS : S ⊆ ℓ.smallOldComponents P)
    (hS' : S' ⊆ ℓ'.smallOldComponents P) (hSS : S.map e.finsetCongr.toEmbedding = S')
    (ρ : ℓ.SmallOldChoice P S) : congr e hS hS' hSS ρ = ρ.map e hS' hSS :=
  rfl

/-- **The transport of the choices of an operation** (Core `def:r-operation`: the orientations and
the treated components `𝒳₁ ⊆ 𝒳`) along a bijection of the cubes of `π_n` which maps the components
`S` which the operation may treat onto the components `S'`. -/
def operationChoiceCongr (hS : S ⊆ ℓ.smallOldComponents P) (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map e.finsetCongr.toEmbedding = S') :
    ℓ.Orientations S × ℓ.SmallOldChoice P S ≃ ℓ'.Orientations S' × ℓ'.SmallOldChoice P S' :=
  (Orientations.congr (ℓ' := ℓ') e hSS).prodCongr (SmallOldChoice.congr e hS hS' hSS)

variable {e} {hS : S ⊆ ℓ.smallOldComponents P} {hS' : S' ⊆ ℓ'.smallOldComponents P}
  {hSS : S.map e.finsetCongr.toEmbedding = S'} (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)

/-- The treated components of the transported choice are the images of the treated components. -/
@[simp]
theorem treated_operationChoiceCongr :
    (operationChoiceCongr e hS hS' hSS p).2.choice.treated =
      p.2.choice.treated.map e.finsetCongr.toEmbedding :=
  rfl

/-- The components of the first class of the transported choice are the images of those of the
choice. -/
@[simp]
theorem first_operationChoiceCongr :
    (operationChoiceCongr e hS hS' hSS p).2.choice.first =
      p.2.choice.first.map e.finsetCongr.toEmbedding :=
  rfl

/-- **Corresponding choices have the same answers at corresponding components.** -/
@[simp]
theorem operationAnswers_operationChoiceCongr (X : Finset (C.pi n ℓ.ord_le).Idx) :
    operationAnswers (operationChoiceCongr e hS hS' hSS p) (X.map e.toEmbedding) =
      operationAnswers p X := by
  simp only [operationAnswers, treated_operationChoiceCongr, first_operationChoiceCongr]
  refine Prod.ext ?_ (Prod.ext ?_ (Orientations.extend_congr (ℓ' := ℓ') e hSS p.1 X)) <;>
    exact decide_eq_decide.2 (mem_map' e.finsetCongr.toEmbedding)

end Label

/-! ### The choices of operations which may treat the same components -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {S' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)}

/-- **The bijection of the choices of two operations which may treat the same components** of two
labels of one order (Core `def:r-operation`): the choices of the same orientations and the same
sets `𝒳₁ ⊆ 𝒳`, `operationChoiceCongr` along the identity of the cubes. -/
def operationChoiceCongrOfEq (hS : S ⊆ ℓ.smallOldComponents P)
    (hS' : S' ⊆ ℓ'.smallOldComponents P) (hSS : S' = S) :
    ℓ.Orientations S × ℓ.SmallOldChoice P S ≃ ℓ'.Orientations S' × ℓ'.SmallOldChoice P S' :=
  operationChoiceCongr (Equiv.refl _) hS hS' (by simp [hSS])

variable {hS : S ⊆ ℓ.smallOldComponents P} {hS' : S' ⊆ ℓ'.smallOldComponents P} {hSS : S' = S}
  (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)

@[simp]
theorem treated_operationChoiceCongrOfEq :
    (operationChoiceCongrOfEq hS hS' hSS p).2.choice.treated = p.2.choice.treated := by
  simp [operationChoiceCongrOfEq]

@[simp]
theorem first_operationChoiceCongrOfEq :
    (operationChoiceCongrOfEq hS hS' hSS p).2.choice.first = p.2.choice.first := by
  simp [operationChoiceCongrOfEq]

/-- **The same choices have the same answers.** -/
@[simp]
theorem operationAnswers_operationChoiceCongrOfEq (X : Finset (C.pi n ℓ.ord_le).Idx) :
    operationAnswers (operationChoiceCongrOfEq hS hS' hSS p) X = operationAnswers p X := by
  have := operationAnswers_operationChoiceCongr (e := Equiv.refl _) (hS := hS) (hS' := hS')
    (hSS := by simp [hSS]) p X
  rwa [show X.map (Equiv.refl _).toEmbedding = X from map_refl] at this

end Label

/-! ### The new labels and the new indices -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}
  (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ')
include hC h

/-- **Corresponding choices of an operation form agreeing new labels** (Core, the new label after
`lem:r-integrals`): the treated region of run B is the preimage of that of run A, and the new sets
`Ω_j ∪ 𝒵`, `Λ_j ∪ 𝒵`, `Λ_n ∪ ⋃_{𝒳₁} X`, `S_j \ 𝒵`, `S_n \ ⋃_{𝒳₁} X` and the new relic regions
`(n, X)` of the components of the second class correspond under the blocking. -/
theorem AgreeShifted.agreeShifted_rLabel {ρ : ℓ.RChoice} {ρ' : ℓ'.RChoice}
    (ht : ρ'.treated =
      ρ.treated.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding)
    (hf : ρ'.first =
      ρ.first.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding)
    (hLR : 27 < C.L * C.R n) (hLR' : 27 < C'.L * C'.R (n + 1)) :
    (ℓ.rLabel ρ hLR).AgreeShifted (ℓ'.rLabel ρ' hLR') := by
  have hπ := hC.isLift_pi ℓ.ord_le ℓ'.ord_le
  have hreg : ρ'.region = blockPreimage C.L C'.size ρ.region := by
    rw [RChoice.region, treatedRegion, ht, hπ.unionSites_biUnion_map]; rfl
  have hfirst : ρ'.firstRegion = blockPreimage C.L C'.size ρ.firstRegion := by
    rw [RChoice.firstRegion, hf, hπ.unionSites_biUnion_map]; rfl
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · by_cases hjn : j ≤ n
    · rw [rLabel_Ω_of_le _ _ hjn, rLabel_Ω_of_le _ _ (by omega), h.Ω_succ j hj, hreg,
        blockPreimage_union]
    · rw [Label.Ω_of_lt _ _ (by omega), Label.Ω_of_lt _ _ (by omega), blockPreimage_empty]
  · rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [rLabel_Λ_of_lt _ _ hjn, rLabel_Λ_of_lt _ _ (by omega), h.Λ_succ j hj, hreg,
        blockPreimage_union]
    · rw [rLabel_Λ_self, rLabel_Λ_self, h.Λ_succ _ hj, hfirst, blockPreimage_union]
    · rw [Label.Λ_of_lt _ _ (by omega), Label.Λ_of_lt _ _ hjn, blockPreimage_empty]
  · rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [rLabel_S_of_lt _ _ hjn, rLabel_S_of_lt _ _ (by omega), h.S_succ j hj, hreg,
        blockPreimage_sdiff]
    · rw [rLabel_S_self, rLabel_S_self, h.S_succ _ hj, hfirst, blockPreimage_sdiff]
    · rw [Label.S_of_lt _ _ (by omega), Label.S_of_lt _ _ hjn, blockPreimage_empty]
  · rw [rLabel_relics, rLabel_relics, h.relics_eq, image_union, image_image, filter_image, ht, hf,
      ← Finset.map_sdiff, map_eq_image, image_image]
    congr 1
    · refine image_congr fun X _ ↦ ?_
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      exact hπ.unionSites_map X
    · simp only [hreg, hC.blockPreimage_subset_blockPreimage_iff]

end Label

namespace CubeSystem

variable {C C' : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {ℓ : Label C n}
  {ℓ' : Label C' (n + 1)} {A : Type} {a₀ : A} {m : Density.OperationMarks A a₀}
  {P : OperationParams} {𝔥 : C.HistorySlot n hn → A} {𝔥' : C'.HistorySlot (n + 1) hn' → A}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {S' : Finset (Finset (C'.pi (n + 1) ℓ'.ord_le).Idx)}

/-- **Indices which agree at the shared scales stay so under corresponding operations** (Core
`lem:operation-gluing`): the operations write the answers of a component at the slots of their
order in it, and the components which they may treat, and their answers, correspond. -/
theorem MarksAgreeShifted.operationIndex (hC : C.IsShift C') (h𝔥 : MarksAgreeShifted 𝔥 𝔥')
    (hS : S ⊆ ℓ.smallOldComponents P) (hS' : S' ⊆ ℓ'.smallOldComponents P)
    (hSS : S.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding = S')
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (p' : ℓ'.Orientations S' × ℓ'.SmallOldChoice P S')
    (hp : ∀ X ∈ S, Label.operationAnswers p'
      (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding) =
        Label.operationAnswers p X) :
    MarksAgreeShifted (ℓ.operationIndex m 𝔥 p) (ℓ'.operationIndex m 𝔥' p') := by
  have hπ := hC.isLift_pi hn hn'
  rintro q q' ⟨hq1, hqs⟩
  by_cases H : ∃ X ∈ S, (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hq, hqX⟩ := H
    have hX' : X.map hπ.cubeEquiv.toEmbedding ∈ S' := hSS ▸ mem_map_of_mem _ hX
    rw [Label.operationIndex_of_mem hS' (by omega) hX'
        (by rwa [hqs, hπ.unionSites_map, hC.blockPreimage_subset_blockPreimage_iff]),
      Label.operationIndex_of_mem hS hq hX hqX, h𝔥 q q' ⟨hq1, hqs⟩, hp X hX]
  · push Not at H
    rw [Label.operationIndex_of_forall_not H, Label.operationIndex_of_forall_not,
      h𝔥 q q' ⟨hq1, hqs⟩]
    intro X' hX' hq' hqX'
    obtain ⟨X, hX, rfl⟩ := mem_map.1 (hSS ▸ hX')
    rw [hqs] at hqX'
    exact H X hX (by omega)
      (hC.blockPreimage_subset_blockPreimage_iff.1 (hπ.unionSites_map X ▸ hqX'))

end CubeSystem

/-! ### The operations of the two runs -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {ℓ : Label C n}
  {ℓ' : Label C' (n + 1)} {A : Type} {a₀ : A} {m : Density.OperationMarks A a₀}
  {P : OperationParams} {𝔥 : C.HistorySlot n hn → A} {𝔥' : C'.HistorySlot (n + 1) hn' → A}
  (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ') (ha : P.IsActive C n)
  (h𝔥 : CubeSystem.MarksAgreeShifted 𝔥 𝔥')
include hC h ha h𝔥

/-- **The components which the operation of run B may treat are the lifts of those of run A**
(Supplement `S-lem:matched-terms`: "the same small and old components at every order"), where the
operation of run A is active: the conditions (i)–(iii), (v)
(`AgreeShifted.smallOldComponents_eq_map`) and the condition (iv)
(`MarksAgreeShifted.hasNoRemainingMarks_map_iff`) correspond. -/
theorem AgreeShifted.markedOldComponents_eq_map :
    ℓ'.markedOldComponents m P 𝔥' = (ℓ.markedOldComponents m P 𝔥).map
      (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding := by
  classical
  rw [markedOldComponents, markedOldComponents, h.smallOldComponents_eq_map hC ha, filter_map]
  exact congrArg _ (filter_congr fun X _ ↦ h𝔥.hasNoRemainingMarks_map_iff hC ha X)

/-- **The bijection of the choices of the operation of run A at an active order with those of the
operation of run B with the same data** (Supplement `S-lem:matched-terms`: "the sets of the
admissible choices are defined by the same rules"): the transport along the lifts of the cubes of
`π_n` (`Label.operationChoiceCongr`, `AgreeShifted.markedOldComponents_eq_map`). -/
def AgreeShifted.operationChoiceEquiv :
    ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
        ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥) ≃
      ℓ'.Orientations (ℓ'.markedOldComponents m P 𝔥') ×
        ℓ'.SmallOldChoice P (ℓ'.markedOldComponents m P 𝔥') :=
  operationChoiceCongr _ markedOldComponents_subset markedOldComponents_subset
    (h.markedOldComponents_eq_map hC ha h𝔥).symm

variable (p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
  ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥))

/-- **Supplement `S-lem:matched-terms` for an active operation: the new labels of corresponding
choices agree at the shared scales.** -/
theorem AgreeShifted.agreeShifted_rLabel_operationChoiceEquiv (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel p.2.choice hLR).AgreeShifted
      (ℓ'.rLabel (h.operationChoiceEquiv hC ha h𝔥 p).2.choice (hC.lt_L_mul_R_succ hLR)) :=
  h.agreeShifted_rLabel hC rfl rfl hLR _

/-- **Supplement `S-lem:matched-terms` for an active operation: the new indices of corresponding
choices agree at the shared scales.** -/
theorem AgreeShifted.marksAgreeShifted_operationIndex_operationChoiceEquiv :
    CubeSystem.MarksAgreeShifted (ℓ.operationIndex m 𝔥 p)
      (ℓ'.operationIndex m 𝔥' (h.operationChoiceEquiv hC ha h𝔥 p)) :=
  h𝔥.operationIndex hC markedOldComponents_subset markedOldComponents_subset
    (h.markedOldComponents_eq_map hC ha h𝔥).symm p _
    fun X _ ↦ operationAnswers_operationChoiceCongr p X

end Label

end WilsonLoop

end CoreLean
