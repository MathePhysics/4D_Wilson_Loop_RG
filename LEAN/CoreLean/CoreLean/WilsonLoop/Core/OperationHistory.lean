module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.BoxWeightSupport
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.ROperationParams

/-!
# The histories of a label with the tests of the operation

`Label.Formation.HasHistory` (`Core/History.lean`) reads the tests of the steps in the formation of a label. The fields of a density after the operation `𝐑`
satisfy the tests of the operation as well (Core, `def:other-terms`, `thm:r-operation`): the components which the operation treats are small and old, and
the tests of the boxes pass. This file adds these conditions.

* `HistoryNumbers`: the numbers of a history, with those of the operation.
* `Label.Formation.HasOperationHistory`: the histories with the tests of the operation; `Label.Formation.HasOperationHistory.hasHistory`: they are
  histories.
-/


@[expose] public section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

noncomputable section

variable {N : ℕ}


namespace Label

variable {C : CubeSystem}

/-! ### The layers of a label -/

/-- **The layer of a label at its own order** is the set of the bonds with an end in `Ω_n`
(`Ω_{n+1}` is empty). -/
theorem layerBonds_self {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.layerBonds n ℓ.ord_le = C.bondsMeeting n ℓ.ord_le (ℓ.Ω n) := by
  rw [DomainSeq.layerBonds_eq_sdiff]
  change _ \ C.bondsMeeting n ℓ.ord_le (ℓ.Ω (n + 1)) = _
  rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self, Scales.bondsMeeting_empty, sdiff_empty]
  rfl

end Label


namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

variable {n : ℕ} (hk : n < C.k) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **The test function `χ_{n+1}(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:soft-test`) is the product of the soft plaquette tests of the cubes of `𝗌_{n+1}` in `Ω`. -/
theorem regionTest_succ_unionSites (W : GField G (C.cellNum (n + 1))) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) W =
      softProduct H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [H.regionTest_of_ne_zero n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

/-- **The deviation tests `χ'_n(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:step-weights`(ii)) are the product of the soft deviation tests of the cubes of `𝗌_{n+1}` in
`Ω`. -/
theorem deviationTestProduct_unionSites (V : GField G (C.cellNum n)) :
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) V =
      softProduct H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [deviationTestProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

end HistoryTests


namespace Data

variable {G : GaugeGroup N} {r : ℝ} {S : Scales}

section withStep

variable {V : Data G S} {n : ℕ} {Vn : GField G (S.cellNum n)}
  {Vn' : GField G (S.cellNum (n + 1))} {j : ℕ}

end withStep

variable [CompactSpace G.carrier]

variable {hr : G.IsLogRadius r} {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}
  {Vn : GField G (S.cellNum n)} {j : ℕ}

end Data

/-! ### The tests of the relic regions which an operation forms -/

/-- **The numbers of all the tests which a history records** (Core, `def:history`): those of the
steps (`HistoryTests`: the plaquette tests, the softness `κ_s`, the thresholds `ε_j` and `ϑ_j`, the
transport rule `𝔱`), and those which the clause (iii)(c) reads at the relic regions `(Y, n)` which
an operation of the order `n` forms: the data `op n` of that operation (`ROperationParams`; its
depth and width fix the box `Λ_Y`, `Label.treatedBox`, and its number `M₀` the cut-offs of the
weight `w^r_Y`), and the number `s` of the critical sets of the backgrounds `V^r_Λ` of the boxes
(`CubeTestParams.boxBackground`; the Core's `c₉ M^{-10}`, `prop:box-general`).  The stages of
the operation read the numbers `HistoryTests` (`StageNumbers` extends them) and take the data of
the operation and the number of the critical sets apart. -/
structure HistoryNumbers (C : CubeSystem) (G : GaugeGroup N) extends HistoryTests C G where
  /-- The data of the operation of each order. -/
  op : ℕ → ROperationParams
  /-- The number `s` of the critical sets of the backgrounds of the boxes. -/
  boxSmallness : ℝ

section RelicField

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The field at which the tests of a relic region are read** (Core, `def:history`(iii)(c)):
the field `V_n` on the bonds of `T^{(n)}` with an end in the component `Y` of a label `ℓ` of the
order `n`, the data of the label in `Y`, and `1` on the other bonds. -/
def Label.relicField {n : ℕ} (ℓ : Label C n) (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (V : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  GField.glue (C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) (GField.restrict _ V) 1

/-- **The field of a relic region reads the field on the bonds with an end in it only.** -/
theorem Label.relicField_congr {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y), V b.1 b.2 = W b.1 b.2) :
    ℓ.relicField Y V = ℓ.relicField Y W := by
  rw [relicField, relicField]
  congr 1
  exact funext fun b ↦ h b.1 b.2

/-- On a bond with an end in `Y` the field of the relic region is `V_n`. -/
@[simp]
theorem Label.relicField_of_mem {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} {μ : Fin 4} {x : Site (C.cellNum n)}
    (h : (μ, x) ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.relicField Y V μ x = V μ x :=
  GField.glue_of_mem h

/-- Off the bonds with an end in `Y` the field of the relic region is `1`. -/
@[simp]
theorem Label.relicField_of_notMem {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} {μ : Fin 4} {x : Site (C.cellNum n)}
    (h : (μ, x) ∉ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.relicField Y V μ x = 1 :=
  GField.glue_of_notMem h

end RelicField

namespace HistoryNumbers

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryNumbers C G)

/-- **The tests of a relic region** (Core, `def:history`(iii)(c)): for a component `Y` of the region
`Z_n` of large fields of a label `ℓ` of the order `n`, which an operation of the order `n` leaves in
the region of large fields as the relic region `(Y, n)`, at the field `V_n` on the bonds of
`T^{(n)}` with an end in `Y`: the test function `χ_{n,Λ}` of the box `Λ_Y` (`def:box-background`(i),
`CubeTestParams.boxTestFactor` with the plaquettes of `Y \ Ω_n`, the softness `κ_s` and the
threshold `ε_n`) does not vanish, and there is an isometry `r` (a signed permutation `R` of the
axes) for which `V_n` equals `1` on the bonds of the gauge tree `G_r` of the box and the weight
`w^r_Y(V_n)` does not vanish (`CubeTestParams.IsBoxWeightSupport`, with the cut-offs at the scale
`M₀ ε_n`).  The box `Λ_Y` and `M₀` are those of the data `H.op n` of the operation.

The functions are evaluated at the field equal to `V_n` on the bonds with an end in `Y` and to `1`
elsewhere (`Label.relicField`): the Core's `χ_{n,Λ}` and `w^r_Y` are functions of the field on
these bonds, the data of the new label in `Y`.  For a small and old component the box lies in
`Y`, and the Lean functions read the field on the bonds in `Y` only (`CubeTestParams.IsFreeLocal`,
`Label.boxWeight_congr`), so that they take the same values at `V_n`. -/
def RelicTestsPass {n : ℕ} (ℓ : Label C n) (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (V : GField G (C.cellNum n)) : Prop :=
  H.cubeTest.boxTestFactor H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.treatedBox (H.op n).toOperationParams Y) H.κs (H.ε n).toReal
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.Ω n) (ℓ.relicField Y V) ≠ 0 ∧
    ∃ R : SignedPerm (Fin 4),
      (∀ b ∈ gaugeTree (LatticeSymm.ofSignedPerm R)
          ((C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox (H.op n).toOperationParams Y)),
        ℓ.relicField Y V b.1 b.2 = 1) ∧
      H.cubeTest.IsBoxWeightSupport H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
        (ℓ.treatedBox (H.op n).toOperationParams Y) H.boxSmallness (LatticeSymm.ofSignedPerm R)
        H.κs ((H.op n).M₀ * (H.ε n).toReal) (ℓ.relicField Y V)

/-- **The tests of the relic regions of an operation pass** (Core, `def:history`(iii)(c)): the
tests `RelicTestsPass` of every component of the second class, which the operation leaves in the
region of large fields as a relic region of the new label. -/
def OperationTestsPass {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) (V : GField G (C.cellNum n)) :
    Prop :=
  ∀ Y ∈ ρ.treated \ ρ.first, H.RelicTestsPass ℓ Y V

variable {H}

/-- **The tests of a relic region read the field on the bonds with an end in it only.** -/
theorem relicTestsPass_congr {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y), V b.1 b.2 = W b.1 b.2) :
    H.RelicTestsPass ℓ Y V ↔ H.RelicTestsPass ℓ Y W := by
  rw [RelicTestsPass, RelicTestsPass, Label.relicField_congr h]

/-- **The tests of the relic regions of an operation read the field on the bonds with an end in
the treated components only.** -/
theorem operationTestsPass_congr {n : ℕ} {ℓ : Label C n} {ρ : ℓ.RChoice}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ρ.region, V b.1 b.2 = W b.1 b.2) :
    H.OperationTestsPass ρ V ↔ H.OperationTestsPass ρ W :=
  forall₂_congr fun _ hY ↦ relicTestsPass_congr fun b hb ↦
    h b (Scales.bondsMeeting_mono (ρ.unionSites_subset_region (mem_sdiff.1 hY).1) hb)

end HistoryNumbers


namespace Label.Formation

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryNumbers C G)

/-- **Data with a history** (Core, `def:history`): whether data `V` of a formed label have a
history, by induction on the formation, with the numbers `H` of the tests.

* (i) Every datum of the empty label has a history.
* (ii) For a label formed by a step from `ℓ` of the order `n`: there is a gauge field `V_n` of
  `T^{(n)}` which (a) equals `V` on the bonds of the layer `n` of the new label, with `M(V_n)`
  equal to `V` on the bonds of the layer `n + 1`; (b) such that the data `V'` of `ℓ` which equal
  `V` on the layers below `n` and `V_n` on the layer `n` have a history, and `χ_n(Ω_n)` does not
  vanish at `V_n`; (c) at which no factor of the plaquette tests and of the deviation tests of
  the cubes of `Ω_{n+1}^{∼2}` vanishes.
* (iii) For a label formed by an operation from `ℓ` of the order `n`: there are data `W` of `ℓ`
  which (a) have a history, with `χ_n(Ω_n)` nonvanishing at `W`, and (b) equal `V` on the
  bonds of the layers of the new label with no end in `𝒵^{∼-2}`, where the treated components,
  whose union is `𝒵`, are small and old for the data `H.op n` of the operation
  (`Label.RChoice.TreatsSmallOld`, with `Label.IsSmallOld`, which does not include the condition
  (iv) of `def:treated-components`, ledger #440); and (c) at every relic region
  `(Y, n)` of the new label which the operation forms, `χ_{n,Λ}` does not vanish at `V_n` and, for
  some isometry `r`, `V_n` equals `1` on `G_r` and `w^r_Y(V_n) ≠ 0`
  (`HistoryNumbers.OperationTestsPass`). -/
def HasOperationHistory : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Data G C.toScales → Prop
  | _, _, .zero, _ => True
  | _, _, @Formation.step _ n ℓ f hk σ hLR, V => ∃ Vn : GField G (C.cellNum n),
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2) ∧
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk,
        stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 = V (n + 1) b.1 b.2) ∧
      HasOperationHistory f (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn
  | _, _, @Formation.operation _ n ℓ f ρ hLR, V => (∃ W : Data G C.toScales,
      HasOperationHistory f W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2) ∧
      ρ.TreatsSmallOld (H.op n).toOperationParams ∧ H.OperationTestsPass ρ (V n)

variable {H}

/-- (i) Every datum of the empty label has a history. -/
@[simp]
theorem hasOperationHistory_zero (V : Data G C.toScales) : (Formation.zero (C := C)).HasOperationHistory H V :=
  trivial

/-- (ii) Data of a label formed by a step. -/
theorem hasOperationHistory_step {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (V : Data G C.toScales) :
    (f.step hk σ hLR).HasOperationHistory H V ↔ ∃ Vn : GField G (C.cellNum n),
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2) ∧
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk,
        stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 = V (n + 1) b.1 b.2) ∧
      f.HasOperationHistory H (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn :=
  Iff.rfl

/-- (ii) Data of a label formed by a step, through the data after the step: `V` has a history iff
it equals the data `Data.afterStep` of the label with a gauge field `V_n` on the layers of the new
label, the data of the old label with `V_n` have a history, and `χ_n(Ω_n)` and the tests of the
step do not vanish at `V_n`. -/
theorem hasOperationHistory_step_iff_afterStep {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (V : Data G C.toScales) :
    (f.step hk σ hLR).HasOperationHistory H V ↔ ∃ Vn : GField G (C.cellNum n),
      (∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj,
        Data.afterStep H.cubeTest.hr n hk V Vn j b.1 b.2 = V j b.1 b.2) ∧
      f.HasOperationHistory H (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn := by
  rw [hasOperationHistory_step]
  refine exists_congr fun Vn ↦ ?_
  rw [← and_assoc]
  refine and_congr ⟨fun ⟨hn, hn1⟩ j hj b hb ↦ ?_, fun h ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩ Iff.rfl
  · rcases lt_trichotomy j n with hjn | rfl | hnj
    · rw [Data.afterStep_of_lt hjn]
    · rw [Data.afterStep_self]
      exact hn b hb
    · rcases (Nat.succ_le_of_lt hnj).eq_or_lt with rfl | hnj'
      · rw [Data.afterStep_succ]
        exact hn1 b hb
      · rw [Label.layerBonds_of_lt _ hj hnj'] at hb
        exact absurd hb (notMem_empty _)
  · simpa using h n hk.le b hb
  · simpa using h (n + 1) hk b hb

/-- (iii) Data of a label formed by an operation. -/
theorem hasOperationHistory_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (V : Data G C.toScales) :
    (f.operation ρ hLR).HasOperationHistory H V ↔ (∃ W : Data G C.toScales,
      f.HasOperationHistory H W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2) ∧
      ρ.TreatsSmallOld (H.op n).toOperationParams ∧ H.OperationTestsPass ρ (V n) :=
  Iff.rfl

/-- **A history with the tests of the operation is a history.** -/
theorem HasOperationHistory.hasHistory {n : ℕ} {ℓ : Label C n} {f : ℓ.Formation} {V : Data G C.toScales}
    (h : f.HasOperationHistory H V) : f.HasHistory H.toHistoryTests V := by
  induction f generalizing V with
  | zero => trivial
  | step f hk σ hLR ih =>
    obtain ⟨Vn, h1, h2, h3, h4⟩ := h
    exact ⟨Vn, h1, h2, ih h3, h4⟩
  | operation f ρ hLR ih =>
    obtain ⟨⟨W, h1, h2⟩, -⟩ := h
    exact ⟨W, ih h1, h2⟩

/-- **Whether data have a history depends only on the data of the label**: on the values of the
fields `V_j` on the bonds of the layers `j` of the label. -/
theorem hasOperationHistory_congr {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {V W : Data G C.toScales}
    (h : ∀ j (hj : j ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj, V j b.1 b.2 = W j b.1 b.2) :
    f.HasOperationHistory H V ↔ f.HasOperationHistory H W := by
  induction f generalizing V W with
  | zero => exact Iff.rfl
  | @step n ℓ f hk σ hLR ih =>
    have key : ∀ Vn : GField G (C.cellNum n), ∀ j (hj : j ≤ C.k),
        ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj,
          Function.update V n Vn j b.1 b.2 = Function.update W n Vn j b.1 b.2 := by
      intro Vn j hj b hb
      rcases lt_trichotomy j n with hjn | rfl | hnj
      · rw [Function.update_of_ne hjn.ne, Function.update_of_ne hjn.ne]
        exact h j hj b (by rwa [ℓ.layerBonds_step_of_lt σ hLR hj hjn])
      · rw [Function.update_self, Function.update_self]
      · rw [ℓ.layerBonds_of_lt hj hnj] at hb
        exact absurd hb (notMem_empty _)
    simp only [hasOperationHistory_step]
    refine exists_congr fun Vn ↦ ?_
    rw [ih (key Vn)]
    refine and_congr (forall₂_congr fun b hb ↦ ?_) (and_congr (forall₂_congr fun b hb ↦ ?_) ?_)
    · rw [h n hk.le b hb]
    · rw [h (n + 1) hk b hb]
    · exact Iff.rfl
  | @operation n ℓ f ρ hLR _ =>
    simp only [hasOperationHistory_operation]
    refine and_congr (exists_congr fun U ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
      (and_congr Iff.rfl (HistoryNumbers.operationTestsPass_congr fun b hb ↦ h n ℓ.ord_le b ?_))
    · refine forall₂_congr fun j hj ↦ forall₂_congr fun b hb ↦ ?_
      rw [h j hj b (mem_sdiff.1 hb).1]
    · rw [(ℓ.rLabel ρ hLR).layerBonds_self]
      refine Scales.bondsMeeting_mono ?_ hb
      rw [Label.rLabel_Ω_of_le ρ hLR le_rfl]
      exact subset_union_right

end Label.Formation

end

end WilsonLoop

end CoreLean
