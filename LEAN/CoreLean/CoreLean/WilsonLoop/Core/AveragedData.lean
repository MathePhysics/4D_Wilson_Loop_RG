module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.RIntegratedBound

/-!
# The data of a term are averages off the domains of its label

A step forms the field `V_{n+1}` of a new term outside `Ω_{n+1}` as the average `M(V_n)` (Core,
`def:step-regions`, `lem:step-term`; `Continuum Limit Drafts/BALABAN_CORE.tex`), and the later steps
and operations change the data only where the domains `Ω_j` are.  So in the data of a term the field
of the layer `j + 1` is the average of the field of the layer `j` on the bonds with no end in
`Ω_{j+1}`.  The successive sequences `D^{(m)}` of an old component (`def:successive-sequences`(ii))
put the averages of the stages on such bonds only, so they do not change these data
(`Label.HasAveragedData.stageData_eq`): the field `V^{(N)}_n` of the last stage is the block field.

## Main definitions

* `Label.HasAveragedData`: data which are averages off the domains of a label.
* `CoreTerm.HasAveragedData`: the data of a term are so, and their layer `n` is the block field.

## Main statements

* `Label.HasAveragedData.stepNewData`, `Label.HasAveragedData.newData`: a step and an operation keep
  the property of the data.
* `CoreTerm.HasAveragedData.newStepTerm`, `.mulIntegrand`, `.rCoreTerm`: so do a step, a
  factor of the integrand and the operation `𝐑` on a term.
* `CoreTerm.HasAveragedData.hasStageField`: such a term has `CoreTerm.HasStageField`, the hypothesis
  of the bound of the new integrand by the density of a box.
* `Density.hasAveragedData_initial`, `Density.hasAveragedData_term_mulFactor_stepOpt`: the terms of
  `ϱ₀` and `F T ϱ` have averaged data.

## References

* Core, `def:step-regions`, `def:successive-sequences`(ii), `def:density`(iv), `lem:step-term`,
  `thm:r-operation`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Averaged data of a label -/

namespace Label

variable (ℓ : Label C n) {κ : ℝ} (hr : G.IsLogRadius κ)

/-- **The data of a label are averages off the domains**: on the bonds of `T^{(j+1)}`, `j < n`, with
no end in `Ω_{j+1}` the field of the layer `j + 1` is the average `M(V_j)` of the field of the layer
`j`.

These bonds lie in the set `𝖣` on which the label has its data (`Label.termDataBonds`, the bonds of
`T^{(j+1)}` with no end in `Ω_{j+2}`), but are fewer: at the bonds of `𝖣` with an end in `Ω_{j+1}`,
those of the layer `j + 1`, the datum is a field of its own and no average. -/
def HasAveragedData (V : Data G C.toScales) : Prop :=
  ∀ j (hj : j < n), ∀ b ∉ C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)),
    V (j + 1) b.1 b.2 = stepAverage C.toScales hr j (hj.trans_le ℓ.ord_le) (V j) b.1 b.2

variable {ℓ hr} {V : Data G C.toScales}

/-- A label of the order `0` has averaged data. -/
theorem hasAveragedData_zero {ℓ : Label C 0} : ℓ.HasAveragedData hr V :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

/-- **The successive sequences do not change averaged data** (Core, `def:successive-sequences`(ii)):
the bonds of `𝖼(D_j)`, on which a stage puts the averages, have no end in `Ω_{j+1}`. -/
theorem HasAveragedData.stageData_eq (hV : ℓ.HasAveragedData hr V) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (m : ℕ) : ℓ.stageData P X hr V m = V := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : P.oldOrder n + m < n
    · rw [stageData_succ h, ih, stageNext, Function.update_eq_self_iff]
      funext μ y
      split_ifs with hb
      · exact (hV _ h (μ, y) (mem_stageCoarseBonds.1 hb).2).symm
      · rfl
    · rw [stageData_succ_of_not_lt h, ih]

/-- **A step keeps averaged data** (Core, `def:step-regions`, `lem:step-term`): the new layer
`n + 1` is the average of the layer `n` off `𝖼(Ω_{n+1})` (`HistoryTests.stepNewField`), if the new
field on the layer `n` is the old one on the bonds with no end in `Ω_n`. -/
theorem HasAveragedData.stepNewData (H : HistoryTests C G) (hV : ℓ.HasAveragedData H.cubeTest.hr V)
    {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1)) (σ : ℓ.StepChoice hk)
    (w : (ℓ.stepCoordinateSets hLR σ.region).coarse → G.carrier) {Vo : GField G (C.cellNum n)}
    (hVo : ∀ b ∉ ℓ.innerBonds, Vo b.1 b.2 = V n b.1 b.2) :
    (ℓ.step σ hLR).HasAveragedData H.cubeTest.hr (H.stepNewData ℓ hLR σ.region V w Vo) := by
  intro j hj b hb
  rw [HistoryTests.stepNewData]
  rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
  · rw [Data.withStep_succ, Data.withStep_self]
    refine GField.glue_of_notMem ?_
    rwa [coarse_stepCoordinateSets, ← step_Ω_succ σ hLR]
  · rw [step_Ω_of_ne _ _ (by omega)] at hb
    rw [Data.withStep_of_lt hj', ← hV j hj' b hb]
    rcases (Nat.succ_le_of_lt hj').eq_or_lt with rfl | hj''
    · rw [Data.withStep_self]
      exact hVo b hb
    · rw [Data.withStep_of_lt hj'']

/-- **An operation keeps averaged data** (Core, the text after `lem:r-integrals`): the new data are
the old ones on the bonds with no end in `𝒵`, and `Ω'_j = Ω_j ∪ 𝒵`. -/
theorem HasAveragedData.newData (hV : ℓ.HasAveragedData hr V) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (Vn : GField G (C.cellNum n)) :
    (ℓ.rLabel ρ hLR).HasAveragedData hr (ρ.newData V Vn) := by
  intro j hj b hb
  rw [rLabel_Ω_of_le _ _ hj, Scales.bondsMeeting_union, mem_union, not_or] at hb
  rw [RChoice.newData_of_ne hj.ne, ← hV j hj b hb.1]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj'
  · exact RChoice.newData_self_of_notMem hb.2
  · rw [RChoice.newData_of_ne hj'.ne]

end Label

/-! ### Terms with averaged data -/

namespace CoreTerm

variable {κ : ℝ} (hr : G.IsLogRadius κ) (t : CoreTerm C G n)

/-- **The data of a term are averages off the domains of its label**, and the datum of the layer `n`
is the block field `V_n`.  The second clause is on all bonds; `IsDensityTerm.data_eq_toBlock` asks
it on the bonds with an end in `Ω_n` only, and it holds for a term with a component form whose state
is local (`DensityTerm.ComponentForm.StateLocal.data_self`).  It is a clause here since a step and
the operation `𝐑` keep it with no hypothesis on the component form of the old term. -/
structure HasAveragedData : Prop where
  /-- The data at every field of the term are averages off the domains (`def:step-regions`). -/
  hasAveragedData : ∀ x, t.label.HasAveragedData hr (t.data x)
  /-- The datum of the layer `n` is the block field, on every bond. -/
  data_self : ∀ x, t.data x n = t.toBlock x

variable {hr t}

/-- A term of the order `0` whose datum `V_0` is its block field has averaged data. -/
theorem hasAveragedData_zero {t : CoreTerm C G 0} (h : ∀ x, t.data x 0 = t.toBlock x) :
    t.HasAveragedData hr :=
  ⟨fun _ ↦ Label.hasAveragedData_zero, h⟩

/-- A factor of the integrand keeps averaged data. -/
theorem HasAveragedData.mulIntegrand (h : t.HasAveragedData hr) (F : t.Field → ℂ)
    (hF : Measurable F) : (t.mulIntegrand F hF).HasAveragedData hr :=
  ⟨h.hasAveragedData, h.data_self⟩

/-- **The new terms of a step have averaged data** (Core, `lem:step-term`), if the old term has. -/
theorem HasAveragedData.newStepTerm [NeZero N] {c : DensityConstants C G} {hk : n < C.k}
    {O : OldTestsConstants} (h : t.HasAveragedData c.cubeTest.hr) (f : t.ComponentForm)
    (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
    (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (t' : ENNReal) (Λ : Finset (C.r (n + 1) hk).Idx) :
    (t.newStepTerm c f T hT Ω R t' Λ).HasAveragedData c.cubeTest.hr := by
  refine ⟨fun y ↦ ?_, fun y ↦ Data.withStep_succ⟩
  refine (h.hasAveragedData _).stepNewData c.historyTests T.hLR (.ofCascade Ω R Λ) _ fun b hb ↦ ?_
  have hb' : b ∉ t.haarBonds := fun h' ↦ hb (t.haarBonds_subset_innerBonds h')
  refine Eq.trans ?_ (congrFun₂ (h.data_self _) b.1 b.2).symm
  rw [f.toBlock_fibrePoint, GField.glue_of_notMem hb']
  exact GField.glue_of_notMem fun h' ↦ hb' (mem_sdiff.1 h').1

/-- **The parts of the operation with the first class integrated out have averaged data** (Core,
`thm:r-operation`(i), (v)), if the old term has, for a choice which treats small and old
components. -/
theorem HasAveragedData.rCoreTerm [NeZero N] (h : t.HasAveragedData hr) {P : ROperationParams}
    {f : t.ComponentForm} (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) {ρ : t.label.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasAveragedData hr := by
  refine ⟨fun x ↦ (h.hasAveragedData _).newData ρ (C.lt_L_mul_R_of_le_L hL n) _, fun x ↦ ?_⟩
  exact (congrFun (D.data_rCoreTerm ..) n).trans <| Label.RChoice.newData_self_eq fun b hb ↦
    (congrFun₂ (h.data_self _) b.1 b.2).trans (D.toBlock_basePoint_eq_of_notMem_region x hρ hb)

/-- **A term with averaged data has the block field of the last stage** at all its fields. -/
theorem HasAveragedData.hasStageField {𝔫 : StageNumbers C G}
    (h : t.HasAveragedData 𝔫.cubeTest.hr) [NeZero N] (P : ROperationParams) : t.HasStageField P 𝔫 :=
  fun x _ X _ b _ _ ↦ by rw [(h.hasAveragedData x).stageData_eq, h.data_self]

end CoreTerm

/-! ### The densities of the construction -/

namespace Density

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G}

omit [NeZero N] in
/-- The term of `ϱ₀` has averaged data. -/
theorem hasAveragedData_initial {κ : ℝ} (hr : G.IsLogRadius κ) (g : ℕ → ℝ)
    (i : (initial (C := C) (G := G) g).Index) : ((initial g).term i).HasAveragedData hr :=
  CoreTerm.hasAveragedData_zero fun _ ↦ Data.ofZero_zero _

/-- **The terms of `F T ϱ` have averaged data** if those of `ϱ` have (Core, `lem:step-term`). -/
theorem hasAveragedData_term_mulFactor_stepOpt {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasAveragedData c.cubeTest.hr) (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (p : ((ϱ.stepOpt σ).mulFactor a).Index) :
    (((ϱ.stepOpt σ).mulFactor a).term p).HasAveragedData c.cubeTest.hr :=
  (forall_term_stepOpt (p := (·.HasAveragedData c.cubeTest.hr)) (fun σ _ i ↦
    (h i.1).newStepTerm (σ.componentForm i.1) (σ.setting i.1) (σ.hasReferenceFamilies i.1)
      i.2.region i.2.R σ.threshold i.2.newΛ) p).mulIntegrand _
    (CoreTerm.measurable_historyFactor _ a)

end Density

end WilsonLoop

end CoreLean
