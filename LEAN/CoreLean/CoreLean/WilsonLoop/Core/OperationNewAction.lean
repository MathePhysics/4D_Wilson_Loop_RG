module

public import CoreLean.WilsonLoop.Core.LabelCutoff
public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts

/-!
# The action of the new label of an operation

Core, `thm:r-operation`(ii), `def:left-behind`.

* `Label.RChoice.TreatsSmallOld.mem_innerΛ_of_rLabel`: in an untreated component the contracted sets `Λ_j^{∼-1}` of the new label lie in the old ones.
* `StepFrame.newAction`, `StepFrame.isNewAction_newAction`: the action of the terms of the new label, before the new terms of the scale `n` are added.
-/

@[expose] public section

open Finset

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm Label

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n}

/-- **The contracted sets of the new label in an untreated component** (Core, the new label after `lem:r-integrals`): the cubes next to the cube of a site of the component lie in no treated component, and there the sets `Λ_j` of the two labels are the same. -/
theorem RChoice.TreatsSmallOld.mem_innerΛ_of_rLabel (hρ : ρ.TreatsSmallOld P) (hP : 8 ≤ P.width) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) (h : x ∈ (ℓ.rLabel ρ hLR).innerΛ j hj) : x ∈ ℓ.innerΛ j hj := by
  have h' : (C.r j hj).cubeOf x ∈ Cubes.shrink 1 ((C.r j hj).inner ((ℓ.rLabel ρ hLR).Λ j)) := CubeGrid.mem_unionSites.1 h
  refine CubeGrid.mem_unionSites.2 (Cubes.mem_shrink.2 fun c hc ↦ ?_)
  have hc' : (C.r j hj).sites c ⊆ (ℓ.rLabel ρ hLR).Λ j := CubeGrid.mem_inner.1 (Cubes.mem_shrink.1 h' c hc)
  refine CubeGrid.mem_inner.2 fun y hy ↦ ?_
  have hyc : (C.r j hj).cubeOf y = c := CubeGrid.mem_sites.1 hy
  have hd : dinf y x ≤ (1 + 1) * (C.r j hj).side := by
    rw [dinf_comm]
    exact CubeGrid.dinf_le_of_near (by rw [hyc]; exact hc)
  have hside : (C.r j hj).side ≤ (C.r n ℓ.ord_le).side := Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.r_side_dvd_r_of_le hjn ℓ.ord_le)
  have hreg : y ∉ ρ.region := hρ.notMem_region_of_near hP hY hYt hx (by omega)
  exact (RChoice.mem_rLabel_Λ_iff (hLR := hLR) hreg).1 (hc' hy)

end Label

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

variable (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (γr : ℝ) (t : FormedTerm C G n) (ρ : t.1.label.RChoice)

/-- The boundary terms of the scale `j` which the operation keeps: those of the old label whose supports meet no treated component. The others are zero. -/
def keptBoundary : (j : ℕ) → (hj : j ≤ C.k) → BoundaryFamily N (C.pi j hj) j t.1.Pending
  | 0, hj => t.1.action.B 0 hj
  | j + 1, hj => { t.1.action.B (j + 1) hj with
      toFun := fun X q F p g h ↦ if ∃ hjn : j < n, X ∈ t.1.label.boundaryDomains ⟨j, hjn⟩ ∧ Disjoint ((t.1.action.B (j + 1) hj).support X) ρ.region then t.1.action.B (j + 1) hj X q F p g h else 0 }

/-- **The action of the terms of the new label** (Core, `thm:r-operation`(ii), `def:left-behind`, the set `𝒯_new`), before the new terms of the scale `n` are added. The functions `φ_j` are the old ones on the untreated components and the indicator functions of the sets `Λ_j` of the new label elsewhere. -/
def newAction : TermAction N C t.1.Pending where
  cutoff j x := if ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y then t.1.action.cutoff j x else (operationLabel hL t ρ).cutoff j x
  R := t.1.action.R
  collected j hj := (operationLabel hL t ρ).collectedDomains Φ.c.collection j hj
  B := keptBoundary t ρ
  const := t.1.action.const + ∑ X ∈ ρ.treated, t.1.attachedNumbers Φ.c Φ.s.g op γr ((C.pi n t.1.label.ord_le).unionSites X)
  relic := t.1.action.relic

/-- **The new label has an action of its terms** (Core, `thm:r-operation`(ii)): for a term with functions `φ_j` of its label and a choice of small and old components. -/
theorem isNewAction_newAction (hρ : ρ.TreatsSmallOld (op n).toOperationParams) (hP : 8 ≤ (op n).width) (hφ : t.1.label.AreCutoffs t.1.action.cutoff) : Φ.IsNewAction hL op γr t ρ (Φ.newAction hL op γr t ρ) where
  cutoff j hj hj₁ hjn := by
    have hold := hφ j hj hj₁ hjn
    have hnew := (operationLabel hL t ρ).isCutoff_cutoff j hj
    have hsub : t.1.label.Λ j ⊆ (operationLabel hL t ρ).Λ j := by
      rcases hjn.lt_or_eq with h | rfl
      · rw [Label.rLabel_Λ_of_lt _ _ h]
        exact subset_union_left
      · rw [Label.rLabel_Λ_self]
        exact subset_union_left
    have hyes {x : Site C.size} (h : ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y) : (Φ.newAction hL op γr t ρ).cutoff j x = t.1.action.cutoff j x := ite_eq_left h
    have hno {x : Site C.size} (h : ¬ ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y) : (Φ.newAction hL op γr t ρ).cutoff j x = (operationLabel hL t ρ).cutoff j x := ite_eq_right h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases h : ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y
      · rw [hyes h]
        exact hold.nonneg x
      · rw [hno h]
        exact hnew.nonneg x
    · by_cases h : ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y
      · rw [hyes h]
        exact hold.le_one x
      · rw [hno h]
        exact hnew.le_one x
    · by_cases h : ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y
      · rw [hyes h]
        exact hold.eq_zero x fun h' ↦ hx (hsub h')
      · rw [hno h]
        exact hnew.eq_zero x hx
    · by_cases h : ∃ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated ∧ x ∈ (C.pi n t.1.label.ord_le).unionSites Y
      · rw [hyes h]
        obtain ⟨Y, hY, hYt, hxY⟩ := h
        exact hold.eq_one x (hρ.mem_innerΛ_of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL n) hP hY hYt hxY hjn hj hx)
      · rw [hno h]
        exact hnew.eq_one x hx
  cutoff_eq Y hY hYt j _ x hx := ite_eq_left ⟨Y, hY, hYt, hx⟩
  R_eq _ _ := rfl
  collection _ _ _ _ := rfl
  boundary j X _ := by
    split_ifs with h
    · refine fun p ↦ ⟨rfl, fun F q g b ↦ ⟨Iff.rfl, fun _ ↦ ?_⟩⟩
      exact ite_eq_left (⟨j.2, h⟩ : ∃ hjn : (j : ℕ) < n, X ∈ t.1.label.boundaryDomains ⟨j, hjn⟩ ∧ Disjoint ((t.1.action.B (j + 1) (t.1.label.succ_le_k j)).support X) ρ.region)
    · exact fun F p q _ ↦ ite_eq_right fun ⟨_, h'⟩ ↦ h h'
  relic_eq _ _ _ := rfl
  const_eq := rfl

end StepFrame

end CoreLean.WilsonLoop

end
