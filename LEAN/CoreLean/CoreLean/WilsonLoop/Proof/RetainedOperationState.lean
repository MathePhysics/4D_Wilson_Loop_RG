module

public import CoreLean.WilsonLoop.Core.RIntegratedMean
public import CoreLean.WilsonLoop.Core.ROperationMean
public import CoreLean.WilsonLoop.Core.ROperationNewTerm
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Proof.RetainedState
import CoreLean.WilsonLoop.Proof.RecordedGaugeAction

/-!
# The retained state after an operation — Core `thm:r-operation`(i), (v)

The retained state of a term of order `n` at a field (`CoreTerm.retainedState`) consists of its
block field `V_n`, the live data of its label (`Label.liveData`) and its outer variables cut to the
outer bonds of its label (`Label.outerFluct`).  After an operation `𝐑` with the choice `ρ` of `𝒳`
and `𝒳₁` (Core `def:r-operation`), the retained state of a part is the function
`Label.RChoice.operationState ρ` of the retained state of the old term and of the new field `V_n`.
This is the same function for the parts which keep the old fields of the first class
(`Density.rOperationMean`) and for those with these fields integrated out (`Density.rCoreMeanOn`).

## Main definitions

* `Label.RChoice.operationState`: the retained state of the new label, from the retained state of
  the old one and the new field `V_n`.

## Main statements

* `Label.outerFluct_step_outerFluct`, `Label.outerFluct_rLabel_outerFluct`: a cut of the record
  before a step or an operation does not change the cut by the new label.
* `Label.liveData_rLabel_newData_congr`, `Label.outerFluct_rLabel_congr`: the live data and the cut
  record of the new label read nothing old in `𝒵`, but for the new field `V_n`.
* `CoreTerm.retainedState_rOperationCoreTerm`, `ROperationData.retainedState_rCoreTerm` and
  `ROperationData.retainedState_rNewTerm`, with the means `Density.retainedState_rOperationMean` and
  `Density.retainedState_rCoreMeanOn`: the retained state of a part is `operationState` at the field
  of the old term which the part reads.
* `ROperationData.liveData_oldPoint`, `ROperationData.latticeForm_outerFluct_oldPoint`: over a field
  of the new term, every old field gives the new label the same live data and outer variables.

## Implementation notes

The identities for the retained state ask that the old label is separated (`Label.Separated`).  The
outer variables of a term are constrained by `ComponentForm.ComponentLocal` on the bonds of the
lattices `T^{(j)}` only, so the comparison of two old fields over one new field is stated here for
`Scales.latticeForm` of the cut record.  For terms which record nothing off these bonds, as those of
a run, `ROperationData.operationState_oldPoint` (`Proof/LatticeRecord.lean`) gives the equality of
the retained states.

## References

* Core, `def:label`, `def:r-operation`, `lem:r-integrals` and the text after it,
  `thm:r-operation`(i), (v), `lem:step-term`.
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### The outer bonds of a label -/

namespace Label

variable {ℓ : Label C n}

/-- The outer bonds of the label of a step of the orders up to `n` are those of the old label. -/
theorem IsOuterBond.of_step {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {i : ℕ} {μ : Fin 4} {x : Site C.size} (h : (ℓ.step σ hLR).IsOuterBond i μ x)
    (hi : i ≠ n + 1) : ℓ.IsOuterBond i μ x := by
  obtain ⟨⟨h1, hin⟩, hΛ, hr⟩ := h
  rw [step_Λ_of_ne _ _ hi] at hΛ
  exact ⟨⟨h1, by omega⟩, hΛ, hr⟩

/-- **A cut of the record before a step does not change the cut by the label of the step** (Core
`lem:step-term`, `def:label`), for every new entry of the order `n + 1`. -/
theorem outerFluct_step_outerFluct {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (A : ScaleForms N C.size) (a : Form1 N C.size) :
    (ℓ.step σ hLR).outerFluct (Function.update (ℓ.outerFluct A) (n + 1) a) =
      (ℓ.step σ hLR).outerFluct (Function.update A (n + 1) a) := by
  refine outerFluct_congr fun i μ x h ↦ ?_
  rcases eq_or_ne i (n + 1) with rfl | hi
  · simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, (h.of_step hi).outerFluct_apply]

/-! ### The outer bonds after an operation -/

/-- A point within one bond of the order `i ≤ n` of `𝒵`, for `i < n`, or of the first class, for
`i = n`, lies in the new `Λ_i` (Core `def:r-operation`, `thm:r-operation`(i)). -/
private theorem mem_rLabel_Λ_of_dinf_le_pow (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hsep : ℓ.Separated) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ n) {a b : Site C.size}
    (ha : a ∈ ρ.region) (ha' : i = n → a ∈ ρ.firstRegion) (hab : dinf a b ≤ C.L ^ (i - 1)) :
    b ∈ (ℓ.rLabel ρ hLR).Λ i := by
  have hpow : C.L ^ (i - 1) ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos (by omega)
  rcases hi.2.lt_or_eq with hin | rfl
  · by_contra hb
    have hpos := pow_pos C.L_pos i
    rw [rLabel_Λ_of_lt _ _ hin, mem_union, not_or] at hb
    have hd := ρ.distGE_region_Z_sdiff hin (hsep i hi.1 hin) a ha b
      (mem_sdiff.2 ⟨mem_compl.2 hb.1, hb.2⟩)
    have h1 := C.pow_le_M_mul_R_mul_pow (i + 1)
    have h2 : C.L ^ i ≤ C.L ^ (i + 1) := Nat.pow_le_pow_right C.L_pos (by omega)
    have h3 : 8 * C.M * C.R (i + 1) * C.L ^ (i + 1) =
      8 * (C.M * C.R (i + 1) * C.L ^ (i + 1)) := by ring
    omega
  · exact ρ.mem_rLabel_Λ_of_dinf_le (ρ.siteNbhd_firstRegion_subset_firstNbhd
      (mem_siteNbhd.2 ⟨a, ha' rfl, by simp⟩)) (hab.trans hpow) le_rfl

/-- **An outer bond of the new label has no end in `𝒵`** (Core `thm:r-operation`(i), (v)), for a
separated old label: below the order `n` the region `𝒵` and its neighbours lie in the new `Λ_i`; at
the order `n` this holds for the first class, and the components of the second class are relic
regions. -/
theorem IsOuterBond.notMem_region {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n} {i : ℕ} {μ : Fin 4}
    {x : Site C.size} (h : (ℓ.rLabel ρ hLR).IsOuterBond i μ x) (hsep : ℓ.Separated) :
    x ∉ ρ.region ∧ x + C.L ^ (i - 1) • unit _ μ ∉ ρ.region := by
  obtain ⟨hi, hΛ, hrel⟩ := h
  have hdist := RetainedSmallField.dinf_add_nsmul_unit_le x (C.L ^ (i - 1)) μ
  have hfirst {a : Site C.size} (ha : a ∈ ρ.region)
      (hax : a = x ∨ a = x + C.L ^ (i - 1) • unit _ μ) (hin : i = n) : a ∈ ρ.firstRegion := by
    subst hin
    obtain ⟨X, hX, hXa⟩ := ρ.mem_region.1 ha
    by_contra hXf
    have hr := mem_relicsAt.2 ⟨(mem_rLabel_relics ρ hLR).2
      (.inl ⟨X, mem_sdiff.2 ⟨hX, fun h ↦ hXf (ρ.mem_firstRegion.2 ⟨X, h, hXa⟩)⟩, rfl⟩), rfl⟩
    refine hrel ⟨_, hr, ?_⟩
    rcases hax with rfl | rfl
    exacts [.inl hXa, .inr hXa]
  refine ⟨fun hx ↦ hΛ ?_, fun hx ↦ hΛ ?_⟩
  · have key {b} := mem_rLabel_Λ_of_dinf_le_pow (b := b) ρ hLR hsep hi hx (hfirst hx (.inl rfl))
    exact ⟨key (by simp), key hdist⟩
  · have key {b} := mem_rLabel_Λ_of_dinf_le_pow (b := b) ρ hLR hsep hi hx (hfirst hx (.inr rfl))
    exact ⟨key (by rwa [dinf_comm]), key (by simp)⟩

/-- **The outer bonds of the new label are outer bonds of the old one** (Core
`thm:r-operation`(i), (v)), for a separated old label: an operation makes no new outer variables. -/
theorem IsOuterBond.of_rLabel {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n} {i : ℕ} {μ : Fin 4}
    {x : Site C.size} (h : (ℓ.rLabel ρ hLR).IsOuterBond i μ x) (hsep : ℓ.Separated) :
    ℓ.IsOuterBond i μ x := by
  have hZ := h.notMem_region hsep
  obtain ⟨hi, hΛ, hrel⟩ := h
  refine ⟨hi, fun hx ↦ hΛ (hx.imp (Λ_subset_rLabel_Λ ρ hLR i ·) (Λ_subset_rLabel_Λ ρ hLR i ·)), ?_⟩
  rintro ⟨r, hr, hx⟩
  obtain ⟨hr, hri⟩ := mem_relicsAt.1 hr
  by_cases hsub : r.2 ⊆ ρ.region
  · exact hx.elim (hZ.1 <| hsub ·) (hZ.2 <| hsub ·)
  · exact hrel ⟨r, mem_relicsAt.2 ⟨(mem_rLabel_relics ρ hLR).2 (.inr ⟨hr, hsub⟩), hri⟩, hx⟩

/-- **The record cut to the outer bonds of the new label reads the old record off `𝒵`** (Core
`thm:r-operation`(i), (v)), for a separated old label. -/
theorem outerFluct_rLabel_congr (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) (hsep : ℓ.Separated)
    {A A' : ScaleForms N C.size}
    (h : ∀ i μ x, x ∉ ρ.region → x + C.L ^ (i - 1) • unit _ μ ∉ ρ.region → A i μ x = A' i μ x) :
    (ℓ.rLabel ρ hLR).outerFluct A = (ℓ.rLabel ρ hLR).outerFluct A' :=
  outerFluct_congr fun i μ x hb ↦ h i μ x (hb.notMem_region hsep).1 (hb.notMem_region hsep).2

/-- **The outer variables of the new label read the old ones on the bonds of the lattices `T^{(j)}`
with no end in `𝒵`** (Core `thm:r-operation`(i), (v)), for a separated old label. -/
theorem latticeForm_outerFluct_rLabel_congr (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hsep : ℓ.Separated) {A A' : ScaleForms N C.size}
    (h : ∀ j (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j)), b ∉ C.bondsMeeting j hj ρ.region →
      C.latticeForm A j b.1 b.2 = C.latticeForm A' j b.1 b.2) :
    C.latticeForm ((ℓ.rLabel ρ hLR).outerFluct A) =
      C.latticeForm ((ℓ.rLabel ρ hLR).outerFluct A') := by
  funext j
  rcases le_or_gt j C.k with hj | hj
  swap
  · rw [Scales.latticeForm_of_lt hj, Scales.latticeForm_of_lt hj]
  funext μ y
  rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj]
  by_cases hb : (ℓ.rLabel ρ hLR).IsOuterBond (j + 1) μ ((C.cells j hj).centre y)
  swap
  · rw [outerFluct_apply_of_not_isOuterBond hb, outerFluct_apply_of_not_isOuterBond hb]
  have hend : (C.cells j hj).centre (y + unit _ μ) =
      (C.cells j hj).centre y + C.L ^ (j + 1 - 1) • unit _ μ := by
    have h := centre_add_unit_eq (C.cells j hj) y μ
    rw [C.cells_side] at h
    exact h
  have hZ := hb.notMem_region hsep
  have key := h j hj (μ, y) fun hm ↦ (Scales.mem_bondsMeeting.1 hm).elim hZ.1 (hend ▸ hZ.2 <| ·)
  rw [hb.outerFluct_apply, hb.outerFluct_apply]
  simpa only [Scales.latticeForm_apply hj] using key

/-- **A cut of the record before an operation does not change the cut by the new label** (Core
`thm:r-operation`(i), (v)), for a separated old label. -/
theorem outerFluct_rLabel_outerFluct (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hsep : ℓ.Separated) (A : ScaleForms N C.size) :
    (ℓ.rLabel ρ hLR).outerFluct (ℓ.outerFluct A) = (ℓ.rLabel ρ hLR).outerFluct A :=
  outerFluct_congr fun _ _ _ h ↦ (h.of_rLabel hsep).outerFluct_apply A

/-! ### The live data after an operation -/

/-- **The live data of the new label read the old live data off `𝒵`, and `V_n`** (Core, the text
after `lem:r-integrals`, `thm:r-operation`(i)). -/
theorem liveData_rLabel_newData_congr (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    {V V' : Data G C.toScales} (W : GField G (C.cellNum n))
    (h : ∀ j (hj : j ≤ n) (b : Fin 4 × Site (C.cellNum j)),
      (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.termDataBonds →
      b ∉ C.bondsMeeting j (hj.trans ℓ.ord_le) ρ.region → V j b.1 b.2 = V' j b.1 b.2) :
    (ℓ.rLabel ρ hLR).liveData (ρ.newData V W) = (ℓ.rLabel ρ hLR).liveData (ρ.newData V' W) := by
  rw [liveData_eq_iff]
  rintro ⟨j, b⟩ hb
  have hj : j ≤ n := hb.1
  have hb' := (mk_mem_termDataBonds_iff hj).1 hb
  rcases hj.lt_or_eq with hjn | rfl
  · rw [rLabel_Ω_of_le _ _ hjn, Scales.bondsMeeting_union, notMem_union] at hb'
    have hold := h j hj b ((mk_mem_termDataBonds_iff hj).2 hb'.1) hb'.2
    simpa [RChoice.newData_of_ne, hjn.ne] using hold
  · by_cases hz : b ∈ C.bondsMeeting j ℓ.ord_le ρ.region
    · exact (RChoice.newData_self_of_mem hz).trans (RChoice.newData_self_of_mem hz).symm
    · have hold := h j le_rfl b ((mk_mem_termDataBonds_iff le_rfl).2 (by
        rw [ℓ.Ω_of_lt _ j.lt_succ_self]; simp)) hz
      exact (RChoice.newData_self_of_notMem hz).trans
        (hold.trans (RChoice.newData_self_of_notMem hz).symm)

/-- **The live data of the new label are a function of those of the old label and of `V_n`** (Core,
the text after `lem:r-integrals`). -/
theorem liveData_rLabel_newData_liveData (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (V : Data G C.toScales) (W : GField G (C.cellNum n)) :
    (ℓ.rLabel ρ hLR).liveData (ρ.newData (ℓ.liveData V) W) =
      (ℓ.rLabel ρ hLR).liveData (ρ.newData V W) :=
  liveData_rLabel_newData_congr ρ hLR W fun _ _ _ hb _ ↦ liveData_apply_of_mem V hb

/-! ### The retained state after an operation -/

/-- **The retained state after an operation** (Core `thm:r-operation`(i), (v)), as a function of a
retained state `σ` of the old label (the block field, the live data, the cut record) and of the new
field `V_n`: the new field, the live data of the new label at the new data, and the record cut to
the outer bonds of the new label.  The old block field `σ.1` is not read: `V_n` is among the live
data. -/
def RChoice.operationState (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (σ : RetainedSpace N C G n) (W : GField G (C.cellNum n)) : RetainedSpace N C G n :=
  (W, (ℓ.rLabel ρ hLR).liveData (ρ.newData σ.2.1 W), (ℓ.rLabel ρ hLR).outerFluct σ.2.2)

/-- The retained state after an operation is a measurable function of the old one and of `V_n`. -/
theorem RChoice.measurable_operationState (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) :
    Measurable fun p : RetainedSpace N C G n × GField G (C.cellNum n) ↦
      ρ.operationState hLR p.1 p.2 :=
  measurable_snd.prodMk (((measurable_liveData _).comp
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).rChoice_newData ρ
      measurable_snd)).prodMk
    ((measurable_outerFluct _).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))

/-- **The function `operationState` at the live data and the cut record of the old label** gives the
live data and the cut record of the new label (Core `thm:r-operation`(i), (v)), for a separated old
label. -/
theorem RChoice.operationState_retained (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hsep : ℓ.Separated) (V₀ : GField G (C.cellNum n)) (V : Data G C.toScales)
    (A : ScaleForms N C.size) (W : GField G (C.cellNum n)) :
    ρ.operationState hLR (V₀, ℓ.liveData V, ℓ.outerFluct A) W =
      (W, (ℓ.rLabel ρ hLR).liveData (ρ.newData V W), (ℓ.rLabel ρ hLR).outerFluct A) := by
  rw [operationState, liveData_rLabel_newData_liveData, outerFluct_rLabel_outerFluct _ _ hsep]

end Label

/-! ### The parts of an operation -/

/-- **The function `operationState` at the retained state of a term** (Core `thm:r-operation`(i),
(v)), for a term with a separated label: the live data and the cut record of the new label read the
data and the record of the term. -/
theorem CoreTerm.operationState_retainedState (t : CoreTerm C G n) (ρ : t.label.RChoice)
    (hLR : 27 < C.L * C.R n) (hsep : t.label.Separated) (x : t.Field)
    (W : GField G (C.cellNum n)) :
    ρ.operationState hLR (t.retainedState x) W =
      (W, (t.label.rLabel ρ hLR).liveData (ρ.newData (t.data x) W),
        (t.label.rLabel ρ hLR).outerFluct (t.fluct x)) :=
  ρ.operationState_retained hLR hsep _ _ _ W

variable [CompactSpace G.carrier] [NeZero N]

/-- **The retained state of a part of `𝐑` which keeps the old fields** (Core `thm:r-operation`(i),
(v)) is `operationState` at the retained state of the old term at the base point and the new block
field, for a term with a separated label. -/
theorem CoreTerm.retainedState_rOperationCoreTerm (t : CoreTerm C G n) (P : ROperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) (hsep : t.label.Separated)
    (x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).retainedState x =
      ρ.operationState (C.lt_L_mul_R_of_le_L hL n)
        (t.retainedState (t.rOperationBase P hL 𝔫 r s ρ x))
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x) := by
  rw [t.operationState_retainedState ρ _ hsep, CoreTerm.retainedState_apply,
    label_rOperationCoreTerm, data_rOperationCoreTerm, fluct_rOperationCoreTerm]

@[deprecated (since := "2027-01-02")]
alias CoreTerm.retained_rOperationCoreTerm := CoreTerm.retainedState_rOperationCoreTerm

/-- **The retained state of a term of the mean operation which keeps the old fields** (Core
`def:r-operation`, `thm:r-operation`(i), (v)), for an old term with a separated label. -/
theorem Density.retainedState_rOperationMean (ϱ : Density C G n) (P : ROperationParams)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (p : (ϱ.rOperationMean P S hL 𝔫 s c 𝔱).Index)
    (hsep : (ϱ.term p.1).label.Separated) (x : ((ϱ.rOperationMean P S hL 𝔫 s c 𝔱).term p).Field) :
    ((ϱ.rOperationMean P S hL 𝔫 s c 𝔱).term p).retainedState x =
      p.2.2.choice.operationState (C.lt_L_mul_R_of_le_L hL n)
        ((ϱ.term p.1).retainedState
          ((ϱ.term p.1).rOperationBase P hL 𝔫 p.2.1.extend s p.2.2.choice x))
        (((ϱ.rOperationMean P S hL 𝔫 s c 𝔱).term p).toBlock x) :=
  (ϱ.term p.1).retainedState_rOperationCoreTerm P hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice hsep x

@[deprecated (since := "2027-01-02")]
alias Density.retained_rOperationMean := Density.retainedState_rOperationMean

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (c : DensityConstants C G)
  {ρ : t.label.RChoice}

/-- **The retained state of a part of `𝐑` with the first class integrated out** (Core
`thm:r-operation`(i), (v)) is `operationState` at the retained state of the old term at `basePoint`
and the new field `V_n`, for a term with a separated label: the same function as in
`CoreTerm.retainedState_rOperationCoreTerm`. -/
theorem retainedState_rCoreTerm (𝔱 : TransportRule G C.toScales) (hsep : t.label.Separated)
    (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y =
      ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState (D.basePoint y))
        (D.rBlock y) := by
  rw [t.operationState_retainedState ρ _ hsep,
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState_apply y, label_rCoreTerm, data_rCoreTerm,
    fluct_rCoreTerm, toBlock_rCoreTerm]

@[deprecated (since := "2027-01-02")]
alias retained_rCoreTerm := retainedState_rCoreTerm

section NewTerm

variable (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F)
  (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) (hS : MeasurableSet S)

/-- The part with the first class integrated out and the term after the exponentiation with the same
choice have the same label (Core `thm:r-operation`(i)). -/
theorem label_rCoreTerm_eq : (D.rCoreTerm hL 𝔫 r s c c.historyTests.𝔱 ρ).label =
    (D.rNewTerm hL r c w F hF 𝒜 S hS).label :=
  rfl

/-- The two forms of a part have the same data and the same record at each of their common fields
(Core `thm:r-operation`(i), (v)). -/
theorem data_fluct_rCoreTerm_eq (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c c.historyTests.𝔱 ρ).data y =
        (D.rNewTerm hL r c w F hF 𝒜 S hS).data y ∧
      (D.rCoreTerm hL 𝔫 r s c c.historyTests.𝔱 ρ).fluct y =
        (D.rNewTerm hL r c w F hF 𝒜 S hS).fluct y :=
  ⟨rfl, (D.fluct_rCoreTerm ..).trans (D.fluct_rNewTerm ..).symm⟩

/-- The two forms of a part have the same block field and the same background at each of their
common fields (Core `thm:r-operation`(i)). -/
theorem blockBackground_rCoreTerm_eq (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c c.historyTests.𝔱 ρ).blockBackground y =
      (D.rNewTerm hL r c w F hF 𝒜 S hS).blockBackground y :=
  rfl

/-- **The retained state of the term after the exponentiation** (Core `thm:r-operation`(i), (v)),
for a term with a separated label: the same function as in `retainedState_rCoreTerm`. -/
theorem retainedState_rNewTerm (hsep : t.label.Separated) (y : f.RSpace P hL ρ) :
    (D.rNewTerm hL r c w F hF 𝒜 S hS).retainedState y =
      ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState (D.basePoint y))
        (D.rBlock y) := by
  rw [t.operationState_retainedState ρ _ hsep,
    (D.rNewTerm hL r c w F hF 𝒜 S hS).retainedState_apply y, fluct_rNewTerm]
  rfl

@[deprecated (since := "2027-01-02")]
alias retained_rNewTerm := retainedState_rNewTerm

end NewTerm

/-! ### The old fields over a field of the new term -/

variable {D hL}

omit [NeZero N] in
/-- **Every old field over a field of the new term gives the new label the same live data** (Core,
the text after `lem:r-integrals`, `thm:r-operation`(i)), if the state of the old term is local and
the operation treats small and old components. -/
theorem liveData_oldPoint (hf : f.ComponentLocal) (hs : f.StateLocal)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hLR : 27 < C.L * C.R n) (y : f.RSpace P hL ρ)
    (β : D.RCoord ρ) (W : GField G (C.cellNum n)) :
    (t.label.rLabel ρ hLR).liveData (ρ.newData (t.data (D.oldPoint y β)) W) =
      (t.label.rLabel ρ hLR).liveData (ρ.newData (t.data (D.basePoint y)) W) := by
  refine Label.liveData_rLabel_newData_congr ρ hLR W fun j hj b hb hbZ ↦ ?_
  rcases hj.lt_or_eq with hjn | rfl
  · exact data_oldPoint_eq hf y β hjn hb hbZ
  · rw [hs.data_self, hs.data_self, toBlock_basePoint_eq_of_notMem_region y hρ hbZ]
    refine D.toBlock_fibrePoint_join_eq y _
      (fun X hX hbX ↦ hbZ ((hρ X hX).treatedBoxBonds_subset_bondsMeeting_region hX hbX))
      fun X hX hbX ↦ absurd (ρ.mem_bondsMeeting_region.2 ⟨X, ρ.first_subset hX, ?_⟩) hbZ
    exact (Label.mem_offBoxBonds.1 (Label.slabBonds_subset_offBoxBonds hbX)).1

omit [NeZero N] in
/-- **Every old field over a field of the new term gives the new label the same outer variables**
(Core `thm:r-operation`(v)), if the state of the old term is local and its label is separated. -/
theorem latticeForm_outerFluct_oldPoint (hf : f.ComponentLocal) (hsep : t.label.Separated)
    (hLR : 27 < C.L * C.R n) (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    C.latticeForm ((t.label.rLabel ρ hLR).outerFluct (t.fluct (D.oldPoint y β))) =
      C.latticeForm ((t.label.rLabel ρ hLR).outerFluct (t.fluct (D.basePoint y))) :=
  Label.latticeForm_outerFluct_rLabel_congr ρ hLR hsep fun j hj b hb ↦
    hf.outerVariables_eq _ _ j hj b (agreeAt_oldPoint_basePoint y β hb)

end DensityTerm.ComponentForm.ROperationData

/-- **The retained state of a term of the mean operation with the first class integrated out** (Core
`def:r-operation`, `thm:r-operation`(i), (v)), for an old term with a separated label: the same
function as in `Density.retainedState_rOperationMean`. -/
theorem Density.retainedState_rCoreMeanOn {ϱ : Density C G n} {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (hsep : (ϱ.term p.1).label.Separated) (y : (F p.1).RSpace P hL p.2.2.choice) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).retainedState y =
      p.2.2.choice.operationState (C.lt_L_mul_R_of_le_L hL n)
        ((ϱ.term p.1).retainedState ((D p.1).basePoint y)) ((D p.1).rBlock y) :=
  (D p.1).retainedState_rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 hsep y

@[deprecated (since := "2027-01-02")]
alias Density.retained_rCoreMeanOn := Density.retainedState_rCoreMeanOn

end CoreLean.WilsonLoop
