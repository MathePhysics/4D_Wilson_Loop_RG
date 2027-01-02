module

public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Proof.AbsorbedRegion
public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.OuterReading
import CoreLean.NearDataGeom
import CoreLean.WilsonLoop.Proof.StepParent

/-!
# Pending variables of relic regions along a run

## Main definitions

* `PendingValue.cut` keeps the data and outer fields on bonds meeting a set of fine sites.
* `PendingValue.mergeAbsorbedWith` restores outer fields from earlier relic regions.
  The pending reading uses `i ≤ m` for an absorbed region of order `m`, including its last
  coordinate `A'_{m-1}`. The strict version `PendingValue.mergeAbsorbed` restores only `i < m`.
* `pendingUpdateWithRelics` combines this merge with `pendingUpdate` at the new label, which keeps
  the entries of the surviving and of the absorbed relic regions.
* `RunData.pendingReading` reads the resulting family measurably on each term of the run.

## Main statements

`RunData.pendingReading_succ` identifies the update at each successor.
`RunData.nextPending_outer_of_secondClass` identifies each outer variable on a bond meeting
a new relic and shows that its fluctuation coordinate vanishes.
`RunData.nextPending_outer_of_absorbed_of_le` recovers the old value through the absorbed order.
`RunData.nextPending_of_isAbsorbedIn` keeps the old entry at each region absorbed in a relic region
of the new label.
`RunData.pendingReading_of_notMem_of_not_isAbsorbedIn` gives the trivial value at each region which
is neither a relic region of the label nor absorbed in one. In particular,
`RunData.pendingReading_eq_trivial` gives the constant family when the label has no relic regions.

## Implementation notes

The operation `ROperationData.rCoreTerm` reads the old pending state at `basePoint`.
We keep a separate reading on the same field spaces, as for `RunData.outerReading`. For a
second-class component we start with the live data of the fresh label (`Label.liveData`) and the
outer fields. On a bond where the label has no data, the fresh term may still carry a value, such
as the base value of a component treated earlier in the first class. No field of the label
determines it, and [WL] `sec:old-regions` does not list it, so it is not recorded. An earlier
operation may already have cut the outer fields inside a relic region. We restore those
coordinates from the old family before cutting to the new component. We use a common value space
at every region. At a component `X` of the second class of the operation of order `n + 1`, the value
determines the box fluctuation `B'`, the stage coordinates `B_j` and the outer variables `A'_j`,
`h ≤ j ≤ n`, of `X` itself (`RunData.boxCoordinate_nextPending`,
`RunData.stageCoordinate_nextPending`, `RunData.nextPending_outerVariables`).

In [WL] `sec:old-regions` and Core `thm:r-operation`(v) the pending variables of a relic region `q`
absorbed by `X` remain among those of `X`. The data at `X` do not contain them: the box fluctuation
of `q`, of order `m`, is formed from the field of the scale `m` at the time of `q`, and `X` has the
present one. So the entry at `q` is kept beside the entry at `X`, although `q` is no relic region
of the new label. The rule reads the new relic regions only (`IsAbsorbedIn`): an entry is kept as
long as its region lies in a relic region of a later order. Thus it survives the operations which
leave `X` alone and a second absorption, and it is dropped when the region lies in the first class,
where the operation integrates its variables (`Label.RChoice.pendingFamily_of_subset_firstRegion`).
The form of a group bound to `X` may read these entries (`BoundLoopForm.IsBoundDressed`). Relating
this reading to the choice-dependent `ROperationData.RPending` is a separate question.

## References

* [WL] `sec:old-regions`, the components of the second class.
* Core `def:r-operation`, `thm:r-operation`(ii)–(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

variable (G) in
/-- Data and outer fields for a relic region of [WL] `sec:old-regions`, in full field spaces
so the type is independent of the component and the order of the operation. -/
abbrev PendingValue (C : CubeSystem) : Type := Data G C.toScales × ScaleForms N C.size

variable (G) in
/-- A value at each pair of an order and a set of sites, indexed as in `Label.relics`
([WL] `sec:old-regions`). -/
abbrev PendingFamily (C : CubeSystem) : Type := ℕ × Finset (Site C.size) → PendingValue G C

/-- The family in [WL] `sec:old-regions` has measurable singletons. There are countably
many possible regions and each coordinate is a pair of fields with measurable singletons. -/
instance PendingFamily.instMeasurableSingletonClass :
    MeasurableSingletonClass (PendingFamily G C) :=
  haveI : MeasurableSingletonClass (PendingValue G C) :=
    Prod.instMeasurableSingletonClass (α := Data G C.toScales) (β := ScaleForms N C.size)
  inferInstance

/-- A label formed by steps and operations has isolated relic regions
(Core `def:label`, `lem:relic-reach`). -/
theorem Label.Formation.isolatedRelics {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) :
    ℓ.IsolatedRelics := by
  induction f with
  | zero => exact Label.isSpaced_zero.isolatedRelics
  | step _ _ σ hLR ih => exact Label.step_isolatedRelics σ hLR ih
  | operation _ ρ hLR ih => exact Label.rLabel_isolatedRelics ρ hLR ih

/-- A bond at an outer index at most both relic orders can meet at most one of the regions
(Core `def:label`, [WL] `sec:old-regions`). -/
theorem Label.IsolatedRelics.eq_of_outer_bond_of_le {n : ℕ} {ℓ : Label C n} (h : ℓ.IsolatedRelics)
    {r q : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hq : q ∈ ℓ.relics)
    {i : ℕ} (hir : i ≤ r.1) (hiq : i ≤ q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2)
    (hy : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) : r = q := by
  wlog hle : q.1 ≤ r.1 generalizing r q
  · exact (this hq hr hiq hir hy hx (le_of_not_ge hle)).symm
  by_contra hne
  have disj := Finset.disjoint_left.mp (ℓ.relic_disjoint r hr q hq hne)
  have hMR : 0 < C.M * C.R r.1 := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  have hlen : C.L ^ (i - 1) ≤ C.M * C.R r.1 * C.L ^ r.1 :=
    (Nat.pow_le_pow_right C.L_pos (by omega : i - 1 ≤ r.1)).trans (Nat.le_mul_of_pos_left _ hMR)
  have far : ∀ a ∈ r.2, ∀ b ∈ q.2, C.L ^ (i - 1) < Blocks.dinf a b := by
    intro a ha b hb
    have hd := h r hr a ha b (Finset.mem_sdiff.mpr
      ⟨ℓ.Z_mono hle (ℓ.relic_subset_Z hq hb), fun hb' ↦ disj hb' hb⟩)
    have hpos : 0 < C.L ^ (i - 1) := Nat.pow_pos C.L_pos
    omega
  have hd := RetainedSmallField.dinf_add_nsmul_unit_le x (C.L ^ (i - 1)) μ
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact disj hx hy
  · exact (far _ hx _ hy).not_ge hd
  · exact (far _ hx _ hy).not_ge (by rwa [Blocks.dinf_comm])
  · exact disj hx hy

/-- A bond at an outer index below both relic orders can meet at most one of the regions
(Core `def:label`, [WL] `sec:old-regions`). -/
theorem Label.IsolatedRelics.eq_of_outer_bond {n : ℕ} {ℓ : Label C n} (h : ℓ.IsolatedRelics)
    {r q : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hq : q ∈ ℓ.relics)
    {i : ℕ} (hir : i < r.1) (hiq : i < q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2)
    (hy : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) : r = q := by
  exact h.eq_of_outer_bond_of_le hr hq hir.le hiq.le hx hy

namespace PendingValue

/-- The value assigned outside the relic regions of [WL] `sec:old-regions`. -/
def trivial : PendingValue G C := (fun _ _ _ ↦ 1, 0)

/-- Restrict both fields to the bonds meeting `Y` ([WL] `sec:old-regions`). Data use the
cells of scale `j ≤ k`. The outer coordinate at index `i` uses fine sites and bonds of
length `L ^ (i - 1)`, as in `RunData.freshReading`. -/
def cut (Y : Finset (Site C.size)) (p : PendingValue G C) : PendingValue G C :=
  (fun j μ x ↦ if h : j ≤ C.k then if (μ, x) ∈ C.bondsMeeting j h Y then p.1 j μ x else 1 else 1,
    fun i μ x ↦ if x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y then p.2 i μ x else 0)

/-- A data bond meeting the region retains its value ([WL] `sec:old-regions`). -/
theorem cut_data_of_mem (p : PendingValue G C) {Y : Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k}
    {μ : Fin 4} {x : Site (C.cellNum j)} (hx : (μ, x) ∈ C.bondsMeeting j hj Y) :
    (p.cut Y).1 j μ x = p.1 j μ x := by
  simp [cut, hj, hx]

/-- An outer bond with either end in the region retains its value ([WL] `sec:old-regions`). -/
theorem cut_outer_of_mem (p : PendingValue G C) {Y : Finset (Site C.size)} {i : ℕ}
    {μ : Fin 4} {x : Site C.size} (hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y) :
    (p.cut Y).2 i μ x = p.2 i μ x := by
  simp only [cut, ite_eq_left hx]

/-- Cutting to a fixed region of [WL] `sec:old-regions` is measurable. -/
theorem measurable_cut (Y : Finset (Site C.size)) :
    Measurable (PendingValue.cut Y : PendingValue G C → PendingValue G C) := by
  refine Measurable.prodMk ?_ ?_ <;>
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun μ ↦ Measurable.of_eval fun x ↦ ?_
  all_goals split_ifs <;> fun_prop

open Classical in
/-- For each outer index `i`, restore the value from an absorbed region of order `m` meeting
the bond if `take i m` (Core `thm:r-operation`(v), [WL] `sec:old-regions`). On formed labels
the choice is unique whenever `take i m` implies `i ≤ m`. -/
def mergeAbsorbedWith (take : ℕ → ℕ → Prop)
    (prior : Finset (ℕ × Finset (Site C.size))) (Y : Finset (Site C.size))
    (now : PendingValue G C) (old : PendingFamily G C) : PendingValue G C :=
  (now.1, fun i μ x ↦
    if h : ∃ q ∈ prior, q.2 ⊆ Y ∧ take i q.1 ∧ (x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2)
    then (old h.choose).2 i μ x else now.2 i μ x)

/-- Merging outer fields leaves the fresh data unchanged (Core `thm:r-operation`(v)). -/
@[simp]
theorem mergeAbsorbedWith_data (take : ℕ → ℕ → Prop)
    (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) (now : PendingValue G C) (old : PendingFamily G C) :
    (now.mergeAbsorbedWith take prior Y old).1 = now.1 :=
  rfl

/-- Isolation identifies the old value on an eligible bond of an absorbed region
(Core `thm:r-operation`(v)). -/
theorem mergeAbsorbedWith_outer_of_mem {take : ℕ → ℕ → Prop}
    (hle : ∀ i m, take i m → i ≤ m) {n : ℕ} {ℓ : Label C n} (h : ℓ.IsolatedRelics)
    (now : PendingValue G C) (old : PendingFamily G C) {Y : Finset (Site C.size)}
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ℓ.relics) (hY : q.2 ⊆ Y)
    {i : ℕ} (hi : take i q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) :
    (now.mergeAbsorbedWith take ℓ.relics Y old).2 i μ x = (old q).2 i μ x := by
  dsimp only [mergeAbsorbedWith]
  split
  · rename_i he
    obtain ⟨hr, -, hir, hrx⟩ := he.choose_spec
    rw [h.eq_of_outer_bond_of_le hr hq (hle _ _ hir) (hle _ _ hi) hrx hx]
  · rename_i he
    exact (he ⟨q, hq, hY, hi, hx⟩).elim

/-- The remaining outer coordinates come from the fresh term (Core `thm:r-operation`(v)). -/
theorem mergeAbsorbedWith_outer_of_notMem (take : ℕ → ℕ → Prop)
    (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) (now : PendingValue G C) (old : PendingFamily G C)
    {i : ℕ} {μ : Fin 4} {x : Site C.size}
    (hx : ¬ ∃ q ∈ prior, q.2 ⊆ Y ∧ take i q.1 ∧ (x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2)) :
    (now.mergeAbsorbedWith take prior Y old).2 i μ x = now.2 i μ x := by
  simp only [mergeAbsorbedWith, dite_eq_right hx]

/-- The choice of an absorbed region depends only on the geometry, so the merge of
[WL] `sec:old-regions` is jointly measurable in the two readings. -/
theorem measurable_mergeAbsorbedWith (take : ℕ → ℕ → Prop)
    (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) :
    Measurable fun p : PendingValue G C × PendingFamily G C ↦
      mergeAbsorbedWith take prior Y p.1 p.2 := by
  refine Measurable.prodMk measurable_fst.fst ?_
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun μ ↦ Measurable.of_eval fun x ↦ ?_
  split_ifs <;> fun_prop

/-- Restore only the coordinates strictly below each absorbed order (Core
`thm:r-operation`(v)). This leaves the coordinate at that order in the fresh reading.
The pending update uses the inclusive rule because `Label.outerFluct` cuts it too. -/
def mergeAbsorbed (prior : Finset (ℕ × Finset (Site C.size))) (Y : Finset (Site C.size))
    (now : PendingValue G C) (old : PendingFamily G C) : PendingValue G C :=
  mergeAbsorbedWith (· < ·) prior Y now old

/-- Merging outer fields leaves the fresh data unchanged (Core `thm:r-operation`(v)). -/
@[simp]
theorem mergeAbsorbed_data (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) (now : PendingValue G C) (old : PendingFamily G C) :
    (now.mergeAbsorbed prior Y old).1 = now.1 :=
  rfl

/-- The merge in Core `thm:r-operation`(v) selects the old region's outer value on each
bond below its order meeting it. -/
theorem mergeAbsorbed_outer_of_mem {n : ℕ} {ℓ : Label C n} (h : ℓ.IsolatedRelics)
    (now : PendingValue G C) (old : PendingFamily G C) {Y : Finset (Site C.size)}
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ℓ.relics) (hY : q.2 ⊆ Y)
    {i : ℕ} (hi : i < q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) :
    (now.mergeAbsorbed ℓ.relics Y old).2 i μ x = (old q).2 i μ x := by
  exact mergeAbsorbedWith_outer_of_mem (take := (· < ·)) (fun _ _ h ↦ h.le) h now old hq hY hi hx

/-- The remaining outer coordinates come from the fresh term (Core `thm:r-operation`(v)). -/
theorem mergeAbsorbed_outer_of_notMem (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) (now : PendingValue G C) (old : PendingFamily G C)
    {i : ℕ} {μ : Fin 4} {x : Site C.size}
    (hx : ¬ ∃ q ∈ prior, q.2 ⊆ Y ∧ i < q.1 ∧ (x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2)) :
    (now.mergeAbsorbed prior Y old).2 i μ x = now.2 i μ x := by
  exact mergeAbsorbedWith_outer_of_notMem (· < ·) prior Y now old hx

/-- The choice of an absorbed region depends only on the geometry, so the merge of
[WL] `sec:old-regions` is jointly measurable in the two readings. -/
theorem measurable_mergeAbsorbed (prior : Finset (ℕ × Finset (Site C.size)))
    (Y : Finset (Site C.size)) :
    Measurable fun p : PendingValue G C × PendingFamily G C ↦
      mergeAbsorbed prior Y p.1 p.2 := by
  exact measurable_mergeAbsorbedWith (· < ·) prior Y

end PendingValue

/-- Update at order `m` with the relic set `S` of the new label (Core `thm:r-operation`(v)).
A region of this order receives `now` cut to it. The caller `pendingUpdateWithRelics` first
restores the outer fields of absorbed relics in `now`. A surviving region of another order
keeps its value, and so does a region absorbed in a region of `S`, whose variables remain pending
([WL] `sec:old-regions`). All other entries are trivial. -/
def pendingUpdate (S : Finset (ℕ × Finset (Site C.size))) (m : ℕ) (now : PendingValue G C)
    (old : PendingFamily G C) : PendingFamily G C := fun r ↦
  if r ∈ S then if r.1 = m then now.cut r.2 else old r
  else if IsAbsorbedIn S r then old r else .trivial

section Update

variable {S : Finset (ℕ × Finset (Site C.size))} {m : ℕ} (now : PendingValue G C)
  (old : PendingFamily G C) {r : ℕ × Finset (Site C.size)}

/-- The fields recorded at a new relic region (Core `thm:r-operation`(v)). -/
@[simp]
theorem pendingUpdate_of_mem_eq (hr : r ∈ S) (hm : r.1 = m) :
    pendingUpdate S m now old r = now.cut r.2 := by
  simp [pendingUpdate, hr, hm]

/-- The value carried over at a retained relic region (Core `thm:r-operation`(v)). -/
@[simp]
theorem pendingUpdate_of_mem_ne (hr : r ∈ S) (hm : r.1 ≠ m) :
    pendingUpdate S m now old r = old r := by
  simp [pendingUpdate, hr, hm]

/-- The value kept at a region absorbed in a relic region of the new label (Core
`thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem pendingUpdate_of_isAbsorbedIn (hr : IsAbsorbedIn S r) (hm : r.1 ≠ m) :
    pendingUpdate S m now old r = old r := by
  by_cases h : r ∈ S <;> simp [pendingUpdate, h, hr, hm]

/-- A region which is neither in the new relic set nor absorbed in it has the trivial value
([WL] `sec:old-regions`). -/
@[simp]
theorem pendingUpdate_of_notMem_of_not_isAbsorbedIn (m : ℕ) (hr : r ∉ S)
    (h : ¬ IsAbsorbedIn S r) : pendingUpdate S m now old r = .trivial := by
  simp [pendingUpdate, hr, h]

end Update

/-- The update of [WL] `sec:old-regions` is jointly measurable in the fresh fields and
the previous family. -/
theorem measurable_pendingUpdate (S : Finset (ℕ × Finset (Site C.size))) (m : ℕ) :
    Measurable fun q : PendingValue G C × PendingFamily G C ↦ pendingUpdate S m q.1 q.2 := by
  refine Measurable.of_eval fun r ↦ ?_
  have hold : Measurable fun q : PendingValue G C × PendingFamily G C ↦ q.2 r :=
    (measurable_pi_apply r).comp measurable_snd
  unfold pendingUpdate
  split_ifs
  exacts [(PendingValue.measurable_cut _).comp measurable_fst, hold, hold, measurable_const]

/-- Apply the update of Core `thm:r-operation`(v) with the absorbed outer fields restored
separately for each new region, using the relics of the label before the operation. -/
def pendingUpdateWithRelics (prior S : Finset (ℕ × Finset (Site C.size))) (m : ℕ)
    (now : PendingValue G C) (old : PendingFamily G C) : PendingFamily G C :=
  fun r ↦ pendingUpdate S m (now.mergeAbsorbedWith (· ≤ ·) prior r.2 old) old r

/-- Restoring absorbed fields preserves measurability of the update (Core `thm:r-operation`(v)). -/
theorem measurable_pendingUpdateWithRelics (prior S : Finset (ℕ × Finset (Site C.size))) (m : ℕ) :
    Measurable fun p : PendingValue G C × PendingFamily G C ↦
      pendingUpdateWithRelics prior S m p.1 p.2 := by
  refine Measurable.of_eval fun r ↦ ?_
  exact (measurable_pi_apply r).comp ((measurable_pendingUpdate S m).comp
    ((PendingValue.measurable_mergeAbsorbedWith (· ≤ ·) prior r.2).prodMk measurable_snd))

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n}

section Step

variable {c : DensityConstants C G} {hk : n < C.k}

/-- The step keeps the relic regions ([WL] `sec:old-regions`). Read the old family at the
base point of Core `def:step-operation`. Without step data there are no terms. -/
def Density.stepOptPending (A : ∀ i, (ϱ.term i).Field → PendingFamily G C) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → PendingFamily G C
  | none => fun p ↦ p.elim
  | some σ => fun p y ↦ A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
      p.2.region p.2.R p.2.newΛ y)

/-- Transport along the step in [WL] `sec:old-regions` preserves measurability. -/
theorem Density.measurable_stepOptPending {A : ∀ i, (ϱ.term i).Field → PendingFamily G C}
    (hA : ∀ i, Measurable (A i)) (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (Density.stepOptPending A σ p) :=
  Density.forall_stepOpt (p := fun σ p ↦ Measurable (Density.stepOptPending A σ p)) fun σ _ p ↦
    (hA p.1).comp ((ϱ.term p.1).measurable_stepTermBase c (σ.componentForm p.1)
      (σ.setting p.1) p.2.region p.2.R p.2.newΛ)

end Step

namespace RunData

variable (𝔇 : RunData C G)

/-- The pending family after one step and operation (Core `def:r-operation`,
`thm:r-operation`(v)). At the base point of the operation read the live data of the fresh term
(`Label.liveData`), its outer fields `B` and the previous family transported through the step.
For each new region restore the outer fields through the orders of the relics it contains on bonds
meeting them, then cut to the new region.

At a component `X` of the second class the value determines the data on `𝖣_X`, the field `B'` of
the box, the stage coordinates `B_j` and the outer variables `A'_j`, `h ≤ j ≤ n`, of `X` itself
(`RunData.eqOn_nextPending_data`, `RunData.boxCoordinate_nextPending`,
`RunData.stageCoordinate_nextPending`, `RunData.nextPending_outerVariables`). The orientation
`r_X` is not in the family, but in the retained marks
(`RunData.orientation_eq_of_retainedMarks_eq`).

The pending variables of a relic region absorbed by `X` remain among those of `X` ([WL]
`sec:old-regions`, Core `thm:r-operation`(v)): the entry at `X` takes its outer fields, and the
whole entry at the absorbed region is kept (`RunData.nextPending_of_isAbsorbedIn`). -/
def nextPending (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (B : ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size)
    (A : ∀ i, (ϱ.term i).Field → PendingFamily G C) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) : PendingFamily G C :=
  let x := (𝔇.nextData f hk 𝔥 a p.1).basePoint y
  pendingUpdateWithRelics ((𝔇.fresh f hk a).term p.1.1).label.relics
    ((𝔇.next f hk 𝔥 a).term p).label.relics (n + 1)
    (((𝔇.fresh f hk a).term p.1.1).label.liveData (((𝔇.fresh f hk a).term p.1.1).data x),
      B p.1.1 x)
    (Density.stepOptPending A (𝔇.stepData f hk) p.1.1 x)

/-- Measurable readings of the outer fields and the old family yield a measurable family
after Core `def:r-operation`. -/
theorem measurable_nextPending (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    {B : ∀ p, ((𝔇.fresh f hk a).term p).Field → ScaleForms N C.size} (hB : ∀ p, Measurable (B p))
    {A : ∀ i, (ϱ.term i).Field → PendingFamily G C} (hA : ∀ i, Measurable (A i)) (p) :
    Measurable (𝔇.nextPending f hk 𝔥 a B A p) := by
  have hb := (𝔇.nextData f hk 𝔥 a p.1).measurable_basePoint 𝔇.hL p.2.2.choice
  have hold := Density.measurable_stepOptPending hA (𝔇.stepData f hk) p.1.1
  have hlive := (Label.measurable_liveData (G := G) ((𝔇.fresh f hk a).term p.1.1).label).comp
    ((𝔇.fresh f hk a).term p.1.1).measurable_data
  have hnow := hlive.prodMk (hB p.1.1)
  have hu := (measurable_pendingUpdateWithRelics (G := G) (C := C)
    ((𝔇.fresh f hk a).term p.1.1).label.relics
    ((𝔇.next f hk 𝔥 a).term p).label.relics (n + 1)).comp ((hnow.prodMk hold).comp hb)
  exact hu

/-- At a new region of Core `thm:r-operation`(v), cut the live data of the fresh term and the outer
reading with the absorbed outer fields restored to the region. -/
theorem nextPending_of_mem_eq (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    (hm : r.1 = n + 1) (y) :
    𝔇.nextPending f hk 𝔥 a B A p y r =
      (PendingValue.mergeAbsorbedWith (· ≤ ·) ((𝔇.fresh f hk a).term p.1.1).label.relics r.2
        (((𝔇.fresh f hk a).term p.1.1).label.liveData
            (((𝔇.fresh f hk a).term p.1.1).data ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)),
          B p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))
        (Density.stepOptPending A (𝔇.stepData f hk) p.1.1
          ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))).cut r.2 :=
  pendingUpdate_of_mem_eq _ _ hr hm

/-- At a surviving region of Core `thm:r-operation`(v), read the old family through the
step at the operation's base point. -/
theorem nextPending_of_mem_ne (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    (hm : r.1 ≠ n + 1) (y) :
    𝔇.nextPending f hk 𝔥 a B A p y r =
      Density.stepOptPending A (𝔇.stepData f hk) p.1.1
        ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) r :=
  pendingUpdate_of_mem_ne _ _ hr hm

/-- **The entry at a region absorbed in a relic region of the new label is kept** (Core
`thm:r-operation`(v), [WL] `sec:old-regions`), whether it is absorbed by this operation or was
before: read the old family through the step at the operation's base point. -/
theorem nextPending_of_isAbsorbedIn (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)}
    (hr : IsAbsorbedIn ((𝔇.next f hk 𝔥 a).term p).label.relics r) (y) :
    𝔇.nextPending f hk 𝔥 a B A p y r =
      Density.stepOptPending A (𝔇.stepData f hk) p.1.1
        ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) r := by
  refine pendingUpdate_of_isAbsorbedIn _ _ hr ?_
  obtain ⟨q, hq, hlt, -⟩ := hr
  exact (hlt.trans_le (Label.relic_scale _ q hq).2).ne

/-- A new relic region keeps every outer coordinate of an absorbed relic through the
absorbed order on bonds meeting that relic (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem nextPending_outer_of_absorbed_of_le (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {Y : Finset (Site C.size)} (hr : (n + 1, Y) ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ((𝔇.fresh f hk a).term p.1.1).label.relics)
    (hY : q.2 ⊆ Y) {i : ℕ} (hi : i ≤ q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) (y) :
    (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, Y)).2 i μ x =
      (Density.stepOptPending A (𝔇.stepData f hk) p.1.1
        ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) q).2 i μ x := by
  have hxY : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y :=
    hx.imp (fun h ↦ hY h) (fun h ↦ hY h)
  rw [𝔇.nextPending_of_mem_eq f hk 𝔥 a B A p hr rfl y, PendingValue.cut_outer_of_mem _ hxY]
  exact PendingValue.mergeAbsorbedWith_outer_of_mem (take := (· ≤ ·)) (fun _ _ h ↦ h)
    ((𝔇.fresh f hk a).term p.1.1).formation.isolatedRelics _ _ hq hY hi hx

/-- A new relic region keeps every outer coordinate of an absorbed relic below the
absorbed order on bonds meeting that relic (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem nextPending_outer_of_absorbed (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {Y : Finset (Site C.size)} (hr : (n + 1, Y) ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ((𝔇.fresh f hk a).term p.1.1).label.relics)
    (hY : q.2 ⊆ Y) {i : ℕ} (hi : i < q.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ q.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ q.2) (y) :
    (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, Y)).2 i μ x =
      (Density.stepOptPending A (𝔇.stepData f hk) p.1.1
        ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) q).2 i μ x := by
  exact 𝔇.nextPending_outer_of_absorbed_of_le f hk 𝔥 a B A p hr hq hY hi.le hx y

/-- On a bond meeting the second-class component `Y`, the outer variable of each step
through order `n + 1` is pending and the corresponding fluctuation is zero (Core
`thm:r-operation`(v), [WL] `sec:old-regions`). An absorbed relic supplies the value through
its order. All other values come from the fresh reading at the operation's base point. -/
theorem nextPending_outer_of_secondClass (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {Y : Finset (Site C.size)} (hr : (n + 1, Y) ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    {j : ℕ} (hj : j < n + 1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ Y ∨ x + C.L ^ j • unit _ μ ∈ Y) (y) :
    𝔇.nextReading f hk 𝔥 a B p y (j + 1) μ x = 0 ∧
      (𝔇.nextPending f hk 𝔥 a (𝔇.freshReading f hk a B) A p y (n + 1, Y)).2 (j + 1) μ x =
        if h : ∃ q ∈ ((𝔇.fresh f hk a).term p.1.1).label.relics, q.2 ⊆ Y ∧ j + 1 ≤ q.1 ∧
            (x ∈ q.2 ∨ x + C.L ^ j • unit _ μ ∈ q.2) then
          (Density.stepOptPending A (𝔇.stepData f hk) p.1.1
            ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) h.choose).2 (j + 1) μ x
        else 𝔇.freshReading f hk a B p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)
          (j + 1) μ x := by
  constructor
  · exact ((𝔇.next f hk 𝔥 a).term p).formation.outerFluct_eq_zero_of_relic _ hr hj hx
  split
  · rename_i h
    obtain ⟨hq, hY, hi, hqX⟩ := h.choose_spec
    exact 𝔇.nextPending_outer_of_absorbed_of_le f hk 𝔥 a _ A p hr hq hY hi hqX y
  · rename_i h
    rw [𝔇.nextPending_of_mem_eq f hk 𝔥 a _ A p hr rfl y,
      PendingValue.cut_outer_of_mem _ (i := j + 1) hx]
    exact PendingValue.mergeAbsorbedWith_outer_of_notMem (· ≤ ·) _ _ _ _ h

/-- The latest outer coordinate on a bond meeting a new relic always comes from the
fresh term. The step carries only relics of order at most `n` (Core `thm:r-operation`(v)). -/
theorem nextPending_outer_self (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {Y : Finset (Site C.size)} (hr : (n + 1, Y) ∈ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    {μ : Fin 4} {x : Site C.size} (hx : x ∈ Y ∨ x + C.L ^ n • unit _ μ ∈ Y) (y) :
    (𝔇.nextPending f hk 𝔥 a B A p y (n + 1, Y)).2 (n + 1) μ x =
      B p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y) (n + 1) μ x := by
  rw [𝔇.nextPending_of_mem_eq f hk 𝔥 a B A p hr rfl y,
    PendingValue.cut_outer_of_mem _ (i := n + 1) hx]
  apply PendingValue.mergeAbsorbedWith_outer_of_notMem
  rintro ⟨q, hq, -, hi, -⟩
  have hparent := (Density.relics_term_stepOpt (σ := 𝔇.stepData f hk) p.1.1).subset hq
  exact (Nat.not_succ_le_self n) (hi.trans (Label.relic_scale _ q hparent).2)

/-- At a region which is neither a relic region of the new label nor absorbed in one the update
gives the trivial value ([WL] `sec:old-regions`). -/
theorem nextPending_of_notMem_of_not_isAbsorbedIn (f : ∀ i, (ϱ.term i).ComponentForm)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (B A) (p : (𝔇.next f hk 𝔥 a).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∉ ((𝔇.next f hk 𝔥 a).term p).label.relics)
    (h : ¬ IsAbsorbedIn ((𝔇.next f hk 𝔥 a).term p).label.relics r) (y) :
    𝔇.nextPending f hk 𝔥 a B A p y r = .trivial :=
  pendingUpdate_of_notMem_of_not_isAbsorbedIn _ _ _ hr h

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- The measurable pending family of [WL] `sec:old-regions` along the run. Start with
the trivial family. Each new region receives the live data and outer fields of the fresh term,
cut to it, with the outer coordinates through each absorbed relic's order on bonds meeting that
relic taken from the previous family. Surviving and absorbed regions keep their values. -/
def pendingReading : (n : ℕ) → (h : n ≤ C.k) →
    {A : ∀ i, ((𝔇.run f₀ a n h).term i).Field → PendingFamily G C // ∀ i, Measurable (A i)}
  | 0, _ => ⟨fun _ _ _ ↦ .trivial, fun _ ↦ measurable_const⟩
  | n + 1, h =>
    ⟨𝔇.nextPending _ h _ (a n)
        (𝔇.freshReading _ h (a n) (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).1)
        (pendingReading n (Nat.le_of_succ_le h)).1,
      𝔇.measurable_nextPending _ h _ (a n)
        (Density.measurable_stepOptReading (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).2 _)
        (pendingReading n (Nat.le_of_succ_le h)).2⟩

/-- At a successor along the run, update with the fresh outer reading and the
previous pending family ([WL] `sec:old-regions`, Core `thm:r-operation`(v)). -/
theorem pendingReading_succ (n : ℕ) (h : n + 1 ≤ C.k) (p : (𝔇.run f₀ a (n + 1) h).Index) (y) :
    (𝔇.pendingReading f₀ a (n + 1) h).1 p y =
      𝔇.nextPending (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n)
        (𝔇.freshReading _ h (a n) (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).1)
        (𝔇.pendingReading f₀ a n (Nat.le_of_succ_le h)).1 p y :=
  rfl

/-- The reading is trivial at each region which is neither a relic region of the label nor absorbed
in one ([WL] `sec:old-regions`). -/
theorem pendingReading_of_notMem_of_not_isAbsorbedIn (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.run f₀ a n h).Index) {r : ℕ × Finset (Site C.size)}
    (hr : r ∉ ((𝔇.run f₀ a n h).term i).label.relics)
    (hr' : ¬ IsAbsorbedIn ((𝔇.run f₀ a n h).term i).label.relics r) (y) :
    (𝔇.pendingReading f₀ a n h).1 i y r = .trivial := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [𝔇.pendingReading_succ]
    exact 𝔇.nextPending_of_notMem_of_not_isAbsorbedIn _ h _ _ _ _ i hr hr' y

/-- A term without relic regions has the constant trivial family ([WL] `sec:old-regions`). -/
theorem pendingReading_eq_trivial (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label.relics = ∅) (y) :
    (𝔇.pendingReading f₀ a n h).1 i y = fun _ ↦ .trivial := by
  funext r
  exact 𝔇.pendingReading_of_notMem_of_not_isAbsorbedIn f₀ a n h i (by simp [hi]) (by simp [hi]) y

end RunData

end CoreLean.WilsonLoop
