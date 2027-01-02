module

public import CoreLean.WilsonLoop.Proof.PendingLocality
public import CoreLean.WilsonLoop.Proof.RunPendingReading

/-!
# The pending family of a run is local — [WL] `sec:old-regions`

The pending family of a run (`RunData.pendingReading`) records the pending variables of the relic
regions of each term. This file shows by induction on the order that it is local component by
component (`DensityTerm.ComponentForm.PendingLocal`): its value at a region reads the fields of the
components which meet the bonds of `T^{(0)}` at this region only.

The step keeps the relic regions and reads the old family at its base point, where fields of a
component of the old term are fields of the new component which contains it. At the operation a new
relic region `X` is a component of the second class, which stays a component of the new label. Two
fields of the new term which agree at the bonds of `T^{(0)}` at `X` have the same fields of `X`,
hence agree at all bonds of `T^{(j)}`, `j ≤ n`, which meet `X`. On the layer `n` the old block field
there is read off the same fields, since a bond which meets a relic region of order `n` is not Haar
distributed after the operation. At a surviving relic region and at an absorbed region the operation
reads the old entry, which is local.

## Main statements

* `ROperationData.pendingLocal_pendingFamily`: the operation keeps the locality.
* `Density.pendingLocal_stepOptPending`: the step keeps the locality.
* `RunData.pendingReading_succ_eq`: along a run the pending family is updated with the stored record
  of the fresh term.
* `RunData.pendingLocal_pendingReading` and `TubeSetting.pendingLocal_pendingReading`: the pending
  family is local on every term of a run and of `ϱ^h_n`.

## Implementation notes

* With `PendingLocal.eq_of_split_eq` the main statement gives that the pending family is constant at
  fixed fields of the components.
* `Density.pendingLocal_rCoreMeanFormOn` is stated for any density, not for the fresh density of a
  run, so that the unifier need not unfold the run.

## References

* [WL] `sec:old-regions`, `def:construction`.
* Core `def:label`, `def:density`(iv), `def:step-operation`, `lem:step-term`, `def:r-operation`,
  `thm:r-operation`(i), (v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

/-! ### Agreement at a component -/

/-- **Two fields which agree at the bonds of `T^{(0)}` at a component `X` agree at all bonds of
`T^{(j)}`, `j ≤ n`, which meet `X`** (Core `def:label`, `def:density`(iv)): such a bond meets no
other component. -/
theorem agreeAt_of_forall_agreeAt_zero {t : CoreTerm C G n} {f : t.ComponentForm} {x y : t.Field}
    (X : t.label.largeComponents)
    (h : ∀ b ∈ C.bondsMeeting 0 (Nat.zero_le _) ((C.pi n t.label.ord_le).unionSites X),
      f.AgreeAt x y (Nat.zero_le _) b) {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j (hj.trans t.label.ord_le)
      ((C.pi n t.label.ord_le).unionSites X)) :
    f.AgreeAt x y (hj.trans t.label.ord_le) b := by
  intro Y hbY
  obtain rfl : Y = X :=
    Subtype.ext (Label.eq_of_mem_bondsMeeting_largeComponents hj Y.2 X.2 hbY hb)
  -- a bond of `T^{(0)}` at the centre of a cube of the component
  obtain ⟨d, hd⟩ := Label.nonempty_of_mem_largeComponents Y.2
  have hd' : (C.pi n t.label.ord_le).centre d ∈ (C.pi n t.label.ord_le).unionSites Y :=
    mem_unionSites.2 (by rwa [cubeOf_centre])
  rw [← C.toScales.centre_cells_zero_cast ((C.pi n t.label.ord_le).centre d)] at hd'
  have h0 := Scales.mem_bondsMeeting (b := ((0 : Fin 4), _)).2 (.inl hd')
  exact h _ h0 Y h0

namespace ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

variable [NeZero N] {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-! ### The operation -/

/-- **The old block field at the base point is local off the Haar distributed bonds of the new
term** (Core `def:density`(iv), `thm:r-operation`(i), (v)): at such a bond it is the same for two
fields of the new term with the same fields of the components which the bond meets. -/
theorem toBlock_basePoint_eq_of_agreeAt {y y' : f.RSpace P hL ρ} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds)
    (h : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).AgreeAt y y' t.label.ord_le b) :
    t.toBlock (D.basePoint y) b.1 b.2 = t.toBlock (D.basePoint y') b.1 b.2 := by
  by_cases hbh : b ∈ t.haarBonds
  · -- the old block field is the new one, which is read off a component of the new label
    have hnew : D.rBlock y b.1 b.2 = D.rBlock y' b.1 b.2 := by
      obtain ⟨X, hX, hbX⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hb
      have e := (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).toBlock_eq_of_mem_componentBonds ⟨X, hX⟩
        (h ⟨X, hX⟩ hbX) (Label.mem_componentBonds.2 ⟨hbX, hb⟩)
      rwa [toBlock_rCoreTerm, toBlock_rCoreTerm] at e
    simp only [basePoint, toBlock_fibrePoint]
    rw [GField.glue_of_mem hbh, GField.glue_of_mem hbh]
    exact hnew
  · obtain ⟨X, hX, hbX⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hbh
    exact f.toBlock_eq_of_mem_componentBonds ⟨X, hX⟩ (agreeAt_basePoint h ⟨X, hX⟩ hbX)
      (Label.mem_componentBonds.2 ⟨hbX, hbh⟩)

/-- **The pending family after the operation is local component by component** ([WL]
`sec:old-regions`; Core `def:density`(iv), `thm:r-operation`(v)) if that of the old term is.

The old term has a local state, lattice records with entries at `1, …, n` and relic regions of
orders below `n`. -/
theorem pendingLocal_pendingFamily (hf : f.ComponentLocal) (hs : f.StateLocal)
    (hA : t.HasLatticeRecord) (hi : ∀ x, C.IsIndexedRecord n (t.fluct x))
    (hrel : ∀ r ∈ t.label.relics, r.1 < n) {A : t.Field → PendingFamily G C}
    (hA' : f.PendingLocal A) (hLR : 27 < C.L * C.R n) :
    (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).PendingLocal fun y : f.RSpace P hL ρ ↦
      ρ.pendingFamily hLR (t.data (D.basePoint y)) (t.fluct (D.basePoint y))
        (A (D.basePoint y)) := by
  intro q (y : f.RSpace P hL ρ) (y' : f.RSpace P hL ρ) h
  -- a new relic region is a component of the new label
  have hnew (hr : q ∈ (t.label.rLabel ρ hLR).relics) (hm : q.1 = n) (j : ℕ) (hj : j ≤ n)
      (b : Fin 4 × Site (C.cellNum j)) (hb : b ∈ C.bondsMeeting j (hj.trans t.label.ord_le) q.2) :
      (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).AgreeAt y y' (hj.trans t.label.ord_le) b := by
    obtain ⟨X, hX, hq⟩ := Label.exists_mem_sdiff_first_of_mem_rLabel_relics hrel hr hm
    obtain ⟨hXt, hXf⟩ := Finset.mem_sdiff.1 hX
    rw [hq] at h hb
    exact agreeAt_of_forall_agreeAt_zero (f := D.rCoreForm hL 𝔫 r s c 𝔱 ρ)
      ⟨X, Label.mem_largeComponents_rLabel.2 ⟨ρ.treated_subset hXt, hXf⟩⟩ h hj hb
  refine pendingFamily_apply_congr hf hs hA hi hA' hLR (fun _ b hb ↦ agreeAt_basePoint (h b hb))
    (fun hr hm j hj b hb ↦ agreeAt_basePoint (hnew hr hm j hj b hb)) fun hr hm b hb ↦ ?_
  exact toBlock_basePoint_eq_of_agreeAt
    (fun hh ↦ ((Label.mem_haarBonds _).1 hh).2 ((Label.mem_relicBonds _).2 ⟨q, hr, hm, hb⟩))
    (hnew hr hm n le_rfl b hb)

end ROperationData

end DensityTerm.ComponentForm

variable [NeZero N]

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-! ### The step -/

/-- **The step keeps the locality of the pending family** ([WL] `sec:old-regions`, Core
`def:step-operation`, `lem:step-term`): it reads the old family at the base point of the step. -/
theorem pendingLocal_stepOptPending (a : ℝ) (σ : Option (ϱ.StepData c hk))
    {A : ∀ i, (ϱ.term i).Field → PendingFamily G C}
    (hA : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).PendingLocal (A i)) (p : (ϱ.stepOpt σ).Index) :
    DensityTerm.ComponentForm.PendingLocal (t := ((ϱ.stepOpt σ).mulFactor a).term p)
      (stepOptComponentForm a σ p) (stepOptPending A σ p) := by
  cases σ with
  | none => exact p.elim
  | some σ =>
    exact fun r x y h ↦ hA σ rfl p.1 r _ _ fun b hb ↦ CoreTerm.agreeAt_stepTermBase (h b hb)

/-- The step adds the entry `n + 1` to a record with entries at the indices `1, …, n` only (Core
`lem:step-term`). -/
theorem isIndexedRecord_stepOptReading {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
    (h : ∀ i x, C.IsIndexedRecord n (A i x)) (σ : Option (ϱ.StepData c hk))
    (p : (ϱ.stepOpt σ).Index) (x : ((ϱ.stepOpt σ).term p).Field) :
    C.IsIndexedRecord (n + 1) (stepOptReading A σ p x) := by
  cases σ with
  | none => exact p.elim
  | some σ =>
    exact fun i hi ↦ (stepOptReading_of_ne _ σ p x (by omega)).trans (h _ _ i (by omega))

/-- The relic regions of a term of the step have orders below its own (Core
`def:step-regions`). -/
theorem relic_lt_of_mem_term_stepOpt (σ : Option (ϱ.StepData c hk)) (p : (ϱ.stepOpt σ).Index)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((ϱ.stepOpt σ).term p).label.relics) :
    r.1 < n + 1 :=
  Nat.lt_succ_of_le (Label.relic_scale _ r ((relics_term_stepOpt p).subset hr)).2

/-- **The operation `𝐑` on a density keeps the locality of the pending family** ([WL]
`sec:old-regions`, Core `thm:r-operation`(v)): `ROperationData.pendingLocal_pendingFamily` at each
term, orientation and choice of classes. -/
theorem pendingLocal_rCoreMeanFormOn {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (𝔱 : TransportRule G C.toScales)
    (hf : ∀ i, (F i).ComponentLocal) (hs : ∀ i, (F i).StateLocal)
    (hl : ∀ i, (ϱ.term i).HasLatticeRecord)
    (hi : ∀ i x, C.IsIndexedRecord n ((ϱ.term i).fluct x))
    (hrel : ∀ i, ∀ r ∈ (ϱ.term i).label.relics, r.1 < n)
    {A : ∀ i, (ϱ.term i).Field → PendingFamily G C} (hA : ∀ i, (F i).PendingLocal (A i))
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).PendingLocal
      fun y : (F p.1).RSpace P hL p.2.2.choice ↦
        p.2.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L hL n)
          ((ϱ.term p.1).data ((D p.1).basePoint y)) ((ϱ.term p.1).fluct ((D p.1).basePoint y))
          (A p.1 ((D p.1).basePoint y)) :=
  (DensityTerm.ComponentForm.ROperationData.pendingLocal_pendingFamily (D := D p.1)
    (A := A p.1) (r := p.2.1.extend) (hf p.1) (hs p.1) (hl p.1) (hi p.1) (hrel p.1) (hA p.1)
    (C.lt_L_mul_R_of_le_L hL n)).mulIntegrand _ measurable_const

end Density

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-! ### One step of a run -/

/-- The record of a term of `F T ϱ` has entries at the indices `1, …, n + 1` only if the records of
`ϱ` have entries at `1, …, n` only (Core `lem:step-term`). -/
theorem isIndexedRecord_fluct_fresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (h : ∀ i x, C.IsIndexedRecord n ((ϱ.term i).fluct x)) (p : (𝔇.fresh f hk a).Index)
    (x : ((𝔇.fresh f hk a).term p).Field) :
    C.IsIndexedRecord (n + 1) (((𝔇.fresh f hk a).term p).fluct x) :=
  (congrFun (𝔇.fluct_recordedFresh f hk a p) x).symm ▸
    Density.isIndexedRecord_stepOptReading h (𝔇.stepData f hk) p x

/-- **The pending family after `𝐑 F T` is that of the operation at its base point** (Core
`thm:r-operation`(v), [WL] `sec:old-regions`), for the stored records of the fresh terms. -/
theorem nextPending_eq_pendingFamily (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (A : ∀ i, (ϱ.term i).Field → PendingFamily G C)
    (p : (𝔇.next f hk 𝔥 a).Index) (y : ((𝔇.next f hk 𝔥 a).term p).Field) :
    𝔇.nextPending f hk 𝔥 a (fun q ↦ ((𝔇.fresh f hk a).term q).fluct) A p y =
      p.2.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1))
        (((𝔇.fresh f hk a).term p.1.1).data ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))
        (((𝔇.fresh f hk a).term p.1.1).fluct ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))
        (Density.stepOptPending A (𝔇.stepData f hk) p.1.1
          ((𝔇.nextData f hk 𝔥 a p.1).basePoint y)) := rfl

/-- **One step of a run keeps the locality of the pending family** ([WL] `sec:old-regions`,
`def:construction`; Core `lem:step-term`, `thm:r-operation`(v)). -/
theorem pendingLocal_nextPending {f : ∀ i, (ϱ.term i).ComponentForm} (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (hf : ∀ i, (f i).ComponentLocal) (hs : ∀ i, (f i).StateLocal)
    (hl : ∀ i, (ϱ.term i).HasLatticeRecord)
    (hi : ∀ i x, C.IsIndexedRecord n ((ϱ.term i).fluct x))
    {A : ∀ i, (ϱ.term i).Field → PendingFamily G C} (hA : ∀ i, (f i).PendingLocal (A i))
    (p : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.nextForm f hk 𝔥 a p).PendingLocal
      (𝔇.nextPending f hk 𝔥 a (fun q ↦ ((𝔇.fresh f hk a).term q).fluct) A p) :=
  have key := Density.pendingLocal_rCoreMeanFormOn (ϱ := 𝔇.fresh f hk a) (c := 𝔇.c)
    (𝔇.nextData f hk 𝔥 a)
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c.𝔱
    (𝔇.componentLocal_recordedFreshForm hf hk a) (𝔇.stateLocal_recordedFreshForm hs hk a)
    (𝔇.hasLatticeRecord_fresh hl a) (𝔇.isIndexedRecord_fluct_fresh f hk a hi)
    (fun q _ hr ↦ Density.relic_lt_of_mem_term_stepOpt (𝔇.stepData f hk) q hr)
    (A := Density.stepOptPending A (𝔇.stepData f hk))
    (Density.pendingLocal_stepOptPending a (𝔇.stepData f hk)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hA i)) p
  key

/-! ### Along a run -/

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The records of a run have entries at the indices `1, …, n` only** ([WL] `def:construction`,
Core `lem:step-term`) if the initial records are zero. -/
theorem isIndexedRecord_fluct_run (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ) (h : n ≤ C.k)
    (i : (𝔇.run f₀ a n h).Index) (x : ((𝔇.run f₀ a n h).term i).Field) :
    C.IsIndexedRecord n (((𝔇.run f₀ a n h).term i).fluct x) := by
  cases n with
  | zero => exact fun j _ ↦ congrFun (h₀ i x) j
  | succ n =>
    exact (𝔇.fluct_recordedNext _ h _ _ i x).symm ▸ Label.isIndexedRecord_outerFluct _ _

/-- **Along a run the outer fields read at the fresh terms are their stored records** (Core
`lem:step-term`) if the initial records are zero. -/
theorem freshReading_outerReading (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ)
    (h : n + 1 ≤ C.k) :
    𝔇.freshReading (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h (a n)
        (𝔇.outerReading f₀ a n (Nat.le_of_succ_le h)).1 =
      fun q ↦ ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h (a n)).term q).fluct := by
  rw [𝔇.outerReading_eq_fluct f₀ a h₀]
  exact funext fun q ↦ (𝔇.fluct_recordedFresh _ h (a n) q).symm

/-- **The pending family of a run is updated with the stored records of the fresh terms** ([WL]
`sec:old-regions`, Core `thm:r-operation`(v)) if the initial records are zero. -/
theorem pendingReading_succ_eq (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ) (h : n + 1 ≤ C.k) :
    (𝔇.pendingReading f₀ a (n + 1) h).1 =
      𝔇.nextPending (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n)
        (fun q ↦ ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h (a n)).term q).fluct)
        (𝔇.pendingReading f₀ a n (Nat.le_of_succ_le h)).1 := by
  rw [← 𝔇.freshReading_outerReading f₀ a h₀ n h]
  rfl

/-- **The pending family of a run is local component by component** ([WL] `sec:old-regions`,
`def:construction`; Core `def:density`(iv), `thm:r-operation`(v)) if the initial records are zero
and the initial states are local. -/
theorem pendingLocal_pendingReading (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0)
    (hf : ∀ i, (f₀ i).ComponentLocal) (hs : ∀ i, (f₀ i).StateLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      (𝔇.runForm f₀ a n h i).PendingLocal ((𝔇.pendingReading f₀ a n h).1 i)
  | 0, _ => fun _ _ _ _ _ ↦ rfl
  | n + 1, h => fun p ↦ by
    have key := 𝔇.pendingLocal_nextPending h (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n)
      (𝔇.componentLocal_runForm f₀ a hf n _) (𝔇.stateLocal_runForm f₀ a hs n _)
      (𝔇.hasLatticeRecord_run f₀ a n _) (𝔇.isIndexedRecord_fluct_run f₀ a h₀ n _)
      (pendingLocal_pendingReading h₀ hf hs n (Nat.le_of_succ_le h)) p
    rw [← 𝔇.freshReading_outerReading f₀ a h₀ n h] at key
    exact key

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The pending family of the terms of `ϱ^h_n` is local component by component** ([WL]
`sec:old-regions`, `def:construction`; Core `def:density`(iv), `thm:r-operation`(v)), with no
hypothesis on the numbers of the run. -/
theorem pendingLocal_pendingReading (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    (S.historyForm 𝔇 β x n hn i).PendingLocal (S.pendingReading 𝔇 β x n hn i) :=
  𝔇.pendingLocal_pendingReading _ _ (fun _ _ ↦ rfl) (Density.componentLocal_initialForm _)
    (Density.stateLocal_initialForm _) n hn i

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
