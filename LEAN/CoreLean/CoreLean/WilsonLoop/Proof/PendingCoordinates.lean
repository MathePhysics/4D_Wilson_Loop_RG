module

public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Proof.PendingReading
public import CoreLean.WilsonLoop.Proof.RetainedMarks

/-!
# The recorded pending family determines the coordinates of a component

In [WL] `sec:old-regions` a group bound to a component `X` of the second class reads the pending
variables of `X`: the field `B'` of the box, the stage coordinates `B_j`, the outer variables and
the fields of the old region. The run records the live data and the outer fields of the fresh term
on the bonds meeting `X` (`RunData.nextPending`). This file shows that the record determines `B'`,
the `B_j` and the outer variables `A'_j`, `h ≤ j ≤ n`, of `X` itself, where `h` is the old order of
the operation of order `n + 1`.

If `X` absorbs an older relic region, the pending variables of that region, among them its own `B'`
and `B_j`, remain pending variables of `X` ([WL] `sec:old-regions`, Core `thm:r-operation`(v)). The
entry at `X` takes only its outer fields, and the family keeps the whole entry at the absorbed
region (`RunData.nextPending_of_isAbsorbedIn`). The theorems here, applied at the operation which
formed that region, determine its `B'` and `B_j` from this entry.

## Main definitions

* `Label.boxCoordinate`: the field `B'` as a function of the data of the label.

## Main statements

* `RunData.eqOn_nextPending_data`: on the bonds `𝖣_X` the recorded data are those of the fresh term.
* `RunData.nextPending_outerVariables`: the recorded outer fields are the outer variables of the
  steps `h ≤ j ≤ n` on the bonds meeting `X`.
* `RunData.boxCoordinate_nextPending`, `RunData.stageCoordinate_nextPending`,
  `RunData.labelCoordinates_nextPending`: `B'`, `B_j` and the bundled `g_jB_j` are functions of
  the record. They are Borel by `Label.measurable_boxCoordinate`, which assumes that
  the minimiser of the box is a Borel function of the field, and by
  `Label.IsSmallOld.measurable_stageCoordinate` with `Label.measurable_stageData`.
* `RunData.nextPending_congr`: so is every function which reads only the data on `𝖣_X` and these
  outer variables.
* `RunData.orientation_eq_of_retainedMarks_eq`: the retained marks determine the orientation `r_X`.

## Implementation notes

The stages of `X` and its box read the data on `𝖣_X` only (`Label.dataBonds`), and the label has
data there. Hence the bonds where the record has the value `1` because the label has no data are
not read.

The Core keeps `r_X` among the pending variables (`def:r-operation`(iv)). The run keeps it in the
marks. A form which depends on the label and the marks may therefore read `r_X`, but the pending
family alone does not give it.

The functions here are formed with the label of the fresh term. That the label and the marks after
the operation determine this label inside `X` is not proved here.

## References

* [WL] `sec:old-regions`.
* Core `def:r-operation`, `thm:r-operation`(v), `def:preparatory-tests`, `lem:stage-coordinates`,
  `def:box-fluctuation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### The record on the bonds of a component -/

/-- The data cut to `Y` agree with the original data on all bonds of the scales `≤ m` within `Y`
([WL] `sec:old-regions`). -/
theorem PendingValue.eqOn_cut_data (p : PendingValue G C) (m : ℕ) (Y : Finset (Site C.size)) :
    Set.EqOn (p.cut Y).1.toBond p.1.toBond (C.bondsUpTo m Y) := by
  rintro ⟨j, μ, x⟩ hb
  obtain ⟨hj, -, hb⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb
  exact p.cut_data_of_mem (hj := hj) (Scales.bondsWithin_subset_bondsMeeting Y hb)

/-- A bond meeting `Y` has an end in `Y`, with the second end written from the first one in the
fine lattice: the form in which the outer fields are cut (`PendingValue.cut`). -/
private theorem centre_mem_or_centre_add_mem {j : ℕ} {hj : j ≤ C.k} {Y : Finset (Site C.size)}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ C.bondsMeeting j hj Y) :
    (C.cells j hj).centre b.2 ∈ Y ∨
      (C.cells j hj).centre b.2 + C.L ^ j • unit _ b.1 ∈ Y :=
  (Scales.mem_bondsMeeting.1 hb).imp_right fun h ↦
    (centre_add_unit_eq (C.cells j hj) b.2 b.1) ▸ h

namespace Label

variable {n : ℕ} {ℓ : Label C n}

/-- The live data cut to a component `X` agree with the data on `𝖣_X` ([WL] `sec:old-regions`,
Core `def:r-operation`). -/
theorem eqOn_cut_liveData (X : Finset (C.pi n ℓ.ord_le).Idx) (V : Data G C.toScales)
    (A : ScaleForms N C.size) :
    Set.EqOn (PendingValue.cut ((C.pi n ℓ.ord_le).unionSites X) (ℓ.liveData V, A)).1.toBond
      V.toBond (ℓ.dataBonds X) := fun _ hb ↦
  (PendingValue.eqOn_cut_data _ n _ (dataBonds_subset_bondsUpTo hb)).trans
    (liveData_apply_of_mem V (dataBonds_subset_termDataBonds hb))

variable [CompactSpace G.carrier]

/-! ### The stage coordinates -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The coordinate `B_j` of a stage reads the data `V^{(m)}` on `𝖣_X` only**, at the bonds of
`D*_j` (Core, `def:preparatory-tests`(v)). -/
theorem dependsOnBonds_stageCoordinate (m : ℕ) (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    Data.DependsOnBonds (fun W ↦ hX.stageCoordinate hL 𝔫 m hm W b) (ℓ.dataBonds X) := by
  classical
  refine (hX.dependsOnBonds_comp_stageNext Set.inter_subset_left
    (hX.dependsOnBonds_isStageRegular hL 𝔫 (m + 1))).ite (fun _ _ h ↦ ?_)
      (Data.dependsOnBonds_const _)
  exact congrArg (_ • ·) (bondLog_congr
    (h (hX.mk_mem_dataBonds_of_mem_stageFineBonds (stageStarBonds_subset _ hm hb)))
    (hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm
      (hX.stageStarBonds_subset_bondsWithin _ hm hb) h))

/-- **The coordinate `B_j` is a Borel function of the data `V^{(m)}`** (Core,
`def:preparatory-tests`(v)). -/
theorem measurable_stageCoordinate (m : ℕ) (hm : P.oldOrder n + m < n)
    (b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))) :
    Measurable fun W ↦ hX.stageCoordinate hL 𝔫 m hm W b := by
  classical
  refine Measurable.ite ((hX.measurableSet_isStageRegular hL 𝔫 (m + 1)).preimage
    (measurable_stageNext (ℓ := ℓ) (P := P.toOperationParams) (X := X) (hr := 𝔫.cubeTest.hr)
      (P.oldOrder n + m) hm)) ?_ measurable_const
  exact (Measurable.bondLog (V := fun W : Data G C.toScales ↦ W (P.oldOrder n + m))
    (measurable_pi_apply _)
    (hX.measurable_stageReferenceField hL 𝔫 m hm) b).const_smul
      (𝔫.g (P.oldOrder n + m) : ℂ)⁻¹

/-- **The coordinates `g_jB_j` of all stages read the data of the label on `𝖣_X` only** (Core,
`def:preparatory-tests`(v)). In this form the minimisers and the actions read them. -/
theorem dependsOnBonds_labelCoordinates :
    Data.DependsOnBonds (hX.labelCoordinates hL 𝔫) (ℓ.dataBonds X) := by
  intro V V' h
  funext m hm ⟨b, hb'⟩
  obtain ⟨b₀, hb₀, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
  have hW := hX.eqOn_stageData (hr := 𝔫.cubeTest.hr) subset_rfl h m
  rw [labelCoordinates, labelCoordinates, stageScaledCoordinate_apply hb₀,
    stageScaledCoordinate_apply hb₀]
  exact congrArg₂ (fun g g' ↦ GaugeGroup.LieSpace.logChart _ (g * g'⁻¹))
    (hW (hX.mk_mem_dataBonds_of_mem_stageFineBonds (stageStarBonds_subset _ hm hb₀)))
    (hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm
      (hX.stageStarBonds_subset_bondsWithin _ hm hb₀) hW)

end IsSmallOld

/-! ### The field of the box -/

section Box

variable (ℓ) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The field `B'` of the box as a function of the data `V` of the label** (Core,
`def:box-fluctuation`(i), (iv)): `Label.boxFluctuation` at the data `V^{(N)}` after the last stage
and at the reference data which their field of the scale `n` determines. The orientation `R` and
the number `s` of the critical set are parameters. -/
def boxCoordinate (V : Data G C.toScales) (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ℓ.boxFluctuation P.toOperationParams X R
    (ℓ.boxReferenceData P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n))
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) i b

variable {ℓ P X}

/-- The field `B'` of the box, as a function of the data `V^{(N)}` after the last stage, reads them
on `𝖣_X` only, at the bonds of `𝐁₀` (Core, `def:box-fluctuation`): these bonds and those of the
tree `T^r_0` lie in `𝖣_X`, and the reference data read `V_n` within `X`. -/
theorem IsSmallOld.dependsOnBonds_boxFluctuation (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi) :
    Data.DependsOnBonds (fun W ↦ ℓ.boxFluctuation P.toOperationParams X R
      (ℓ.boxReferenceData P X 𝔫 R s (W n)) W i b) (ℓ.dataBonds X) := by
  intro W W' h
  have href : ℓ.boxReferenceData P X 𝔫 R s (W n) = ℓ.boxReferenceData P X 𝔫 R s (W' n) :=
    boxReferenceData_congr hX (eqOnBondsIn_of_eqOn_dataBonds h)
  have hsub := Set.union_subset (hX.bondSet_boxBonds_subset_dataBonds hL)
    (hX.bondSet_boxTree_subset_dataBonds hL R)
  have e : ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R s (W' n)) W
        i b.1 b.2 =
      ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R s (W' n)) W'
        i b.1 b.2 :=
    eqOn_boxGaugedData (h.mono hsub) (x := ⟨i, b⟩) ⟨hi, hb⟩
  simp only [href, boxFluctuation]
  exact bondLog_congr e rfl

/-- **`B'` reads the data of the label on `𝖣_X` only**, at the bonds of `𝐁₀` (Core,
`def:box-fluctuation`), since the stages read and change the data there only. -/
theorem IsSmallOld.dependsOnBonds_boxCoordinate (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.boxBonds hL i hi) :
    Data.DependsOnBonds (fun V ↦ ℓ.boxCoordinate P X 𝔫 R s V i b) (ℓ.dataBonds X) :=
  fun _ _ h ↦ hX.dependsOnBonds_boxFluctuation 𝔫 R s hL hb
    (hX.eqOn_stageData subset_rfl h P.depth)

/-- **`B'` is a Borel function of the data of the label** where the minimiser of the box is one of
the field `V_n` (Core, `def:box-fluctuation`). -/
theorem measurable_boxCoordinate (H : ℓ.IsBoxMinimiserMeasurableAt P X 𝔫 R s) (i : ℕ)
    (b : Fin 4 × Site (C.cellNum i)) :
    Measurable fun V ↦ ℓ.boxCoordinate P X 𝔫 R s V i b := by
  have hW : Measurable fun V : Data G C.toScales ↦
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth := measurable_stageData P.depth
  have href : Measurable fun V : Data G C.toScales ↦ ℓ.boxReferenceData P X 𝔫 R s
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) :=
    (ℓ.measurable_boxReferenceData H).comp (measurable_pi_iff.1 hW n)
  have hB := (ℓ.measurable_boxFluctuation (G := G) P.toOperationParams X R i b).comp
    (href.prodMk hW)
  exact hB

end Box

end Label

/-! ### The record at a new relic region -/

namespace RunData

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} (𝔇 : RunData C G) {ϱ : Density C G n}
  (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
  (B : ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size)
  (A : ∀ i, (ϱ.term i).Field → PendingFamily G C) (p : (𝔇.next f hk 𝔥 a).Index)

/-- **The relic regions of the order `n + 1` are the components of the second class** (Core,
`def:r-operation`, the new label). -/
theorem mem_relics_next_iff {Y : Finset (Site C.size)} :
    (n + 1, Y) ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics ↔
      ∃ X ∈ p.2.2.choice.treated \ p.2.2.choice.first, (C.pi (n + 1) hk).unionSites X = Y := by
  refine (Label.mem_rLabel_relics p.2.2.choice
    (C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))).trans ⟨?_, ?_⟩
  · rintro (⟨X, hX, h⟩ | ⟨h, -⟩)
    · exact ⟨X, hX, (Prod.mk.inj h).2⟩
    · have hparent := (Density.relics_term_stepOpt (σ := 𝔇.stepData f hk) p.1.1).subset h
      exact absurd (Label.relic_scale _ _ hparent).2 (Nat.not_succ_le_self n)
  · rintro ⟨X, hX, rfl⟩
    exact .inl ⟨X, hX, rfl⟩

variable {X : Finset (C.pi (n + 1) hk).Idx}
  (hX : X ∈ p.2.2.choice.treated \ p.2.2.choice.first)
  (y : ((𝔇.next f hk 𝔥 a).term p).Field)
include hX

/-- **The record at a component `X` of the second class has the data of the fresh term on `𝖣_X`**
([WL] `sec:old-regions`, Core `thm:r-operation`(v)). Among these data are the field of the scale
`h` in `W_h^{∼1}` and the data in the old region. -/
theorem eqOn_nextPending_data :
    Set.EqOn (𝔇.nextPending f hk 𝔥 a B A p y
        (n + 1, (C.pi (n + 1) hk).unionSites X)).1.toBond
      (((𝔇.fresh f hk a).term p.1.1).data
        ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)).toBond
      (((𝔇.fresh f hk a).term p.1.1).label.dataBonds X) := by
  rw [𝔇.nextPending_of_mem_eq f hk 𝔥 a B A p
    ((𝔇.mem_relics_next_iff f hk 𝔥 a p).2 ⟨X, hX, rfl⟩) rfl y]
  exact Label.eqOn_cut_liveData X _ _

/-- **A function of the data which reads `𝖣_X` only has the same value at the record** ([WL]
`sec:old-regions`). If it is Borel, it is a Borel function of the pending family. -/
theorem apply_nextPending_data {α : Type*} {F : Data G C.toScales → α}
    (hF : Data.DependsOnBonds F (((𝔇.fresh f hk a).term p.1.1).label.dataBonds X)) :
    F (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, (C.pi (n + 1) hk).unionSites X)).1 =
      F (((𝔇.fresh f hk a).term p.1.1).data ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) :=
  hF (𝔇.eqOn_nextPending_data f hk 𝔥 a B A p hX y)

/-- **The field `B'` of the box of a component of the second class is a function of the record**
([WL] `sec:old-regions`, Core `thm:r-operation`(v), `def:box-fluctuation`), for every orientation
`R` and every choice of the numbers of the stages. -/
theorem boxCoordinate_nextPending (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).boxBonds 𝔇.hL i hi) :
    ((𝔇.fresh f hk a).term p.1.1).label.boxCoordinate (𝔇.op (n + 1)) X 𝔫 R s
        (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, (C.pi (n + 1) hk).unionSites X)).1 i b =
      ((𝔇.fresh f hk a).term p.1.1).label.boxCoordinate (𝔇.op (n + 1)) X 𝔫 R s
        (((𝔇.fresh f hk a).term p.1.1).data
          ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) i b :=
  𝔇.apply_nextPending_data f hk 𝔥 a B A p hX y
    (Label.IsSmallOld.dependsOnBonds_boxCoordinate 𝔫 R s _ 𝔇.hL hb)

/-- **The stage coordinates `B_j` of a component of the second class are functions of the record**
([WL] `sec:old-regions`, Core `thm:r-operation`(v), `lem:stage-coordinates`), at the bonds of
`D*_j`, `j = h + m`. -/
theorem stageCoordinate_nextPending (𝔫 : StageNumbers C G) (m : ℕ)
    (hm : (𝔇.op (n + 1)).oldOrder (n + 1) + m < n + 1)
    {b : Fin 4 × Site (C.cellNum ((𝔇.op (n + 1)).oldOrder (n + 1) + m))}
    (hb : b ∈ ((𝔇.fresh f hk a).term p.1.1).label.stageStarBonds
      (𝔇.op (n + 1)).toOperationParams X ((𝔇.op (n + 1)).oldOrder (n + 1) + m) hm) :
    (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).stageCoordinate 𝔇.hL 𝔫 m hm
        (((𝔇.fresh f hk a).term p.1.1).label.stageData (𝔇.op (n + 1)).toOperationParams X
          𝔫.cubeTest.hr
          (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, (C.pi (n + 1) hk).unionSites X)).1 m) b =
      (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).stageCoordinate 𝔇.hL 𝔫 m hm
        (((𝔇.fresh f hk a).term p.1.1).label.stageData (𝔇.op (n + 1)).toOperationParams X
          𝔫.cubeTest.hr (((𝔇.fresh f hk a).term p.1.1).data
            ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) m) b := by
  have hS := p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1
  exact 𝔇.apply_nextPending_data f hk 𝔥 a B A p hX y
    (hS.dependsOnBonds_comp_stageData (hr := 𝔫.cubeTest.hr) subset_rfl
      (hS.dependsOnBonds_stageCoordinate 𝔇.hL 𝔫 m hm hb) m)

/-- **The coordinates `g_jB_j` of all stages of `X` are functions of the record** ([WL]
`sec:old-regions`, Core `thm:r-operation`(v), `def:preparatory-tests`(v)). -/
theorem labelCoordinates_nextPending (𝔫 : StageNumbers C G) :
    (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).labelCoordinates 𝔇.hL 𝔫
        (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, (C.pi (n + 1) hk).unionSites X)).1 =
      (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).labelCoordinates 𝔇.hL 𝔫
        (((𝔇.fresh f hk a).term p.1.1).data ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) :=
  𝔇.apply_nextPending_data f hk 𝔥 a B A p hX y
    (Label.IsSmallOld.dependsOnBonds_labelCoordinates _ 𝔇.hL 𝔫)

/-- **The recorded outer fields are the outer variables `A'_j` of the steps `h ≤ j ≤ n`** on the
bonds meeting a component of the second class ([WL] `sec:old-regions`, Core `thm:r-operation`(v)).
The relic regions inside the component have orders at most `h`, so the values restored from them
concern only the steps `j < h`. -/
theorem nextPending_outerVariables {j : ℕ} (hhj : (𝔇.op (n + 1)).oldOrder (n + 1) ≤ j)
    (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j (hj.trans hk.le) ((C.pi (n + 1) hk).unionSites X)) :
    C.latticeForm (𝔇.nextPending f hk 𝔥 a B A p y
        (n + 1, (C.pi (n + 1) hk).unionSites X)).2 j b.1 b.2 =
      C.latticeForm (B p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) j b.1 b.2 := by
  have hjk := hj.trans hk.le
  have hx := centre_mem_or_centre_add_mem hb
  rw [Scales.latticeForm_apply hjk, Scales.latticeForm_apply hjk,
    𝔇.nextPending_of_mem_eq f hk 𝔥 a B A p
      ((𝔇.mem_relics_next_iff f hk 𝔥 a p).2 ⟨X, hX, rfl⟩) rfl y,
    PendingValue.cut_outer_of_mem _ (i := j + 1) hx]
  apply PendingValue.mergeAbsorbedWith_outer_of_notMem
  rintro ⟨q, hq, hqX, hi, -⟩
  have := (p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1).relic_scale_le_oldOrder
    ((𝔇.fresh f hk a).term p.1.1).formation.isolatedRelics hq hqX
  omega

/-- **A function of the data on `𝖣_X` and of the outer variables `A'_j`, `h ≤ j ≤ n`, on the bonds
meeting `X` has the same value at the record and at the fresh term** ([WL] `sec:old-regions`, Core
`thm:r-operation`(v)). By `boxCoordinate_nextPending` and `stageCoordinate_nextPending` it may read
the `B'` and `B_j` of `X` itself.

The source lists more pending variables of `X`. Among those not covered here are:
* the outer variables `A'_j` of the steps `j < h`. The record keeps them on the bonds meeting an
  absorbed relic region of order `m > j`, with the values of the old family
  (`nextPending_outer_of_absorbed_of_le`);
* the other pending variables of the relic regions absorbed by `X`. The family keeps them in the
  entries at these regions (`nextPending_of_isAbsorbedIn`), not in the entry at `X`. -/
theorem nextPending_congr {α : Type*}
    {F : Data G C.toScales → ((j : ℕ) → Form1 N (C.cellNum j)) → α}
    (hF : ∀ V V' A A', Set.EqOn V.toBond V'.toBond
        (((𝔇.fresh f hk a).term p.1.1).label.dataBonds X) →
      (∀ j (hj : j ≤ n), (𝔇.op (n + 1)).oldOrder (n + 1) ≤ j →
        ∀ b ∈ C.bondsMeeting j (hj.trans hk.le) ((C.pi (n + 1) hk).unionSites X),
          A j b.1 b.2 = A' j b.1 b.2) → F V A = F V' A') :
    F (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, (C.pi (n + 1) hk).unionSites X)).1
        (C.latticeForm (𝔇.nextPending f hk 𝔥 a B A p y
          (n + 1, (C.pi (n + 1) hk).unionSites X)).2) =
      F (((𝔇.fresh f hk a).term p.1.1).data ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))
        (C.latticeForm (B p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))) :=
  hF _ _ _ _ (𝔇.eqOn_nextPending_data f hk 𝔥 a B A p hX y) fun _ hj hhj _ hb ↦
    𝔇.nextPending_outerVariables f hk 𝔥 a B A p hX y hhj hj hb

/-! ### The orientation of the component -/

omit y in
/-- **The retained mark in a component of the second class carries its orientation** (Core,
`def:r-operation`(iv), `lem:operation-gluing`). -/
theorem nextRetainedMarks_snd_of_secondClass (kept : ϱ.TermMarks hk.le)
    {q : C.HistorySlot (n + 1) hk} (hq : (q.1 : ℕ) + 1 = n + 1)
    (hqX : q.sites ⊆ (C.pi (n + 1) hk).unionSites X) :
    (𝔇.nextRetainedMarks f hk 𝔥 kept a p q).2 = some (true, false, p.2.1.extend X) := by
  obtain ⟨hXt, hXf⟩ := Finset.mem_sdiff.1 hX
  have hXS := p.2.2.treated_subset hXt
  have hS := Density.markedOldComponents_subset (m := .historyMark)
    (P := (𝔇.op (n + 1)).toOperationParams) (𝔥 := 𝔇.freshMarks f hk 𝔥 a) p.1.1
  have hnot : ¬∃ Y ∈ p.2.2.choice.first, q.sites ⊆ (C.pi (n + 1) hk).unionSites Y := by
    rintro ⟨Y, hY, hqY⟩
    obtain ⟨x, hx⟩ := q.sites_nonempty
    exact hXf ((p.2.2.treatsSmallOld Y (p.2.2.choice.first_subset hY)).eq_of_mem
      (p.2.2.treatsSmallOld X hXt) (hqY hx) (hqX hx) ▸ hY)
  refine (congrArg Prod.snd ((Density.retainedMark_of_not_first hnot).trans
    (Label.operationIndex_of_mem hS hq hXS hqX))).trans ?_
  simp only [Density.OperationMarks.historyMark, Label.operationAnswers, hXt, hXf]
  exact congrArg (fun o ↦ some (true, false, o))
    ((Label.Orientations.extend_of_mem _ hXS).trans
      ((ite_eq_left hX).trans (Label.Orientations.extend_of_mem _ hXS).symm))

omit hX y in
/-- **The retained marks determine the orientation of every component of the second class** (Core,
`def:r-operation`(iv), where `r_X` is a pending variable). A form which depends on the key and the
record may therefore read `r_X`. -/
theorem orientation_eq_of_retainedMarks_eq (kept : ϱ.TermMarks hk.le)
    {p p' : (𝔇.next f hk 𝔥 a).Index}
    (h : 𝔇.nextRetainedMarks f hk 𝔥 kept a p = 𝔇.nextRetainedMarks f hk 𝔥 kept a p')
    (hX : X ∈ p.2.2.choice.treated \ p.2.2.choice.first)
    (hX' : X ∈ p'.2.2.choice.treated \ p'.2.2.choice.first) :
    p.2.1.extend X = p'.2.1.extend X := by
  have hS := p.2.2.treatsSmallOld X (Finset.mem_sdiff.1 hX).1
  obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2
    (Label.nonempty_of_mem_largeComponents hS.mem_largeComponents)
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hk n.succ_pos x
  have hqX := (q.sites_subset_iff_of_mem hxq hS.isUnion_r).2 hx
  have e := (𝔇.nextRetainedMarks_snd_of_secondClass f hk 𝔥 a p hX kept hq hqX).symm.trans
    ((congrArg (fun m ↦ (m q).2) h).trans
      (𝔇.nextRetainedMarks_snd_of_secondClass f hk 𝔥 a p' hX' kept hq hqX))
  exact congrArg (fun o ↦ o.2.2) (Option.some.inj e)

end RunData

end CoreLean.WilsonLoop
