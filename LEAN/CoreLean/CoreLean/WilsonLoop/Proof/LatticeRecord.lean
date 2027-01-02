module

public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Proof.RetainedOperationState

/-!
# Records supported on the lattices — Core `lem:step-term`, `thm:r-operation`(v)

The Core has the outer variable of the step to `j + 1` on the bonds of the lattice `T^{(j)}`.  A
record is a field on all the fine sites, and its entry `j + 1` is read at the centres of the cells
of `T^{(j)}` (`Scales.latticeForm`).  This file names the property that nothing is stored elsewhere
and shows that the terms of a run have it.  For such a term the retained state after an operation
is the same for all the old fields over one field of the new term.

## Main definitions

* `CubeSystem.IsLatticeRecord`: the entries `1, …, n` of a record vanish off the centres of the
  cells.
* `CoreTerm.HasLatticeRecord`: the record of a term has this property at every field.

## Main statements

* `Label.outerFluct_eq_of_latticeForm`: a lattice record cut to the outer bonds is determined by
  its values on the bonds of the lattices.
* `ROperationData.operationState_oldPoint`: every old field over a field of the new term gives the
  same retained state after the operation.
* `RunData.hasLatticeRecord_fresh`, `RunData.hasLatticeRecord_run`,
  `TubeSetting.hasLatticeRecord_historyDensity`: the terms of a run have lattice records, before and
  after the operation.

## References

* Core, `def:label`, `def:density`(iv), `lem:step-term`, `lem:r-integrals` and the text after it,
  `thm:r-operation`(i), (v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### Lattice records -/

/-- **A record supported on the lattices** (Core `lem:step-term`): for `j < n` the entry `j + 1`
vanishes at the sites which are not centres of cells of `T^{(j)}`. -/
def CubeSystem.IsLatticeRecord (C : CubeSystem) (n : ℕ) (A : ScaleForms N C.size) : Prop :=
  ∀ j, j < n → ∀ (hk : j ≤ C.k) (μ : Fin 4) (x : Site C.size),
    (C.cells j hk).centre ((C.cells j hk).cubeOf x) ≠ x → A (j + 1) μ x = 0

namespace CubeSystem.IsLatticeRecord

/-- **A step keeps lattice records** (Core `lem:step-term`): the new entry `n + 1` is asked to
vanish off the centres of the cells of `T^{(n)}`. -/
theorem update {A : ScaleForms N C.size} (h : C.IsLatticeRecord n A) {a : Form1 N C.size}
    (ha : ∀ (hk : n ≤ C.k) (μ : Fin 4) (x : Site C.size),
      (C.cells n hk).centre ((C.cells n hk).cubeOf x) ≠ x → a μ x = 0) :
    C.IsLatticeRecord (n + 1) (Function.update A (n + 1) a) := by
  intro j hj hk μ x hx
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | rfl
  · rw [Function.update_of_ne (by omega)]
    exact h j hjn hk μ x hx
  · rw [Function.update_self]
    exact ha hk μ x hx

/-- The cut to the outer bonds of a label keeps lattice records (Core `thm:r-operation`(v)). -/
theorem outerFluct {A : ScaleForms N C.size} (h : C.IsLatticeRecord n A) (ℓ : Label C n) :
    C.IsLatticeRecord n (ℓ.outerFluct A) := by
  intro j hj hk μ x hx
  by_cases hb : ℓ.IsOuterBond (j + 1) μ x
  · rw [hb.outerFluct_apply, h j hj hk μ x hx]
  · exact Label.outerFluct_apply_of_not_isOuterBond hb A

end CubeSystem.IsLatticeRecord

/-- **A lattice record cut to the outer bonds is determined by its outer variables** (Core
`def:label`, `thm:r-operation`(v)), which are its values on the bonds of the lattices `T^{(j)}`. -/
theorem Label.outerFluct_eq_of_latticeForm {ℓ : Label C n} {A A' : ScaleForms N C.size}
    (h : C.IsLatticeRecord n A) (h' : C.IsLatticeRecord n A')
    (e : C.latticeForm (ℓ.outerFluct A) = C.latticeForm (ℓ.outerFluct A')) :
    ℓ.outerFluct A = ℓ.outerFluct A' := by
  refine outerFluct_congr fun i μ x hb ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb.1.1)
  have hj : j < n := hb.1.2
  have hk : j ≤ C.k := hj.le.trans ℓ.ord_le
  by_cases hx : (C.cells j hk).centre ((C.cells j hk).cubeOf x) = x
  · have key := (Scales.latticeForm_apply hk _ μ _).symm.trans
      ((congrFun (congrFun (congrFun e j) μ) ((C.cells j hk).cubeOf x)).trans
        (Scales.latticeForm_apply hk _ μ _))
    rw [hx] at key
    rw [← hb.outerFluct_apply A, ← hb.outerFluct_apply A']
    exact key
  · exact (h j hj hk μ x hx).trans (h' j hj hk μ x hx).symm

/-! ### Terms with lattice records -/

/-- **The record of the term is a lattice record at every field** (Core `lem:step-term`): the term
has its outer variables on the bonds of the lattices only. -/
def CoreTerm.HasLatticeRecord (t : CoreTerm C G n) : Prop :=
  ∀ x, C.IsLatticeRecord n (t.fluct x)

namespace CoreTerm.HasLatticeRecord

variable {t : CoreTerm C G n}

/-- Recording lattice records gives a term which has them. -/
theorem withFluct {A : t.Field → ScaleForms N C.size} (h : ∀ x, C.IsLatticeRecord n (A x))
    (hA : Measurable A) : (t.withFluct A hA).HasLatticeRecord :=
  h

/-- The cut after Core `thm:r-operation`(v) keeps the property. -/
theorem cutOuter (h : t.HasLatticeRecord) : t.cutOuter.HasLatticeRecord :=
  fun x ↦ (h x).outerFluct t.label

/-- A factor of the integrand keeps the property. -/
theorem mulIntegrand (h : t.HasLatticeRecord) (F : t.Field → ℂ) (hF : Measurable F) :
    (t.mulIntegrand F hF).HasLatticeRecord :=
  h

end CoreTerm.HasLatticeRecord

/-- The field recorded by a step vanishes off the centres of the cells (Core `lem:step-term`). -/
theorem CoreTerm.fluctForm_eq_zero_of_centre_ne {hG' : G.LieInput} (hk : n < C.k)
    (S : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))) (A : S → GaugeGroup.LieSpace hG')
    (μ : Fin 4) {x : Site C.size}
    (hx : (C.cells n hk.le).centre ((C.cells n hk.le).cubeOf x) ≠ x) :
    CoreTerm.fluctForm hk S A μ x = 0 :=
  ite_eq_right hx

variable [CompactSpace G.carrier]

/-! ### The retained state over a field of the new term -/

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

/-- **Every old field over a field of the new term gives the same retained state after the
operation** (Core, the text after `lem:r-integrals`, `thm:r-operation`(i), (v)), for an old term
with a local state, a separated label and lattice records, if the operation treats small and old
components. -/
theorem operationState_oldPoint (hf : f.ComponentLocal) (hs : f.StateLocal)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hsep : t.label.Separated)
    (hA : t.HasLatticeRecord) (hLR : 27 < C.L * C.R n) (y : f.RSpace P hL ρ) (β : D.RCoord ρ)
    (W : GField G (C.cellNum n)) :
    ρ.operationState hLR (t.retainedState (D.oldPoint y β)) W =
      ρ.operationState hLR (t.retainedState (D.basePoint y)) W := by
  rw [t.operationState_retainedState ρ hLR hsep, t.operationState_retainedState ρ hLR hsep,
    liveData_oldPoint hf hs hρ hLR y β W,
    Label.outerFluct_eq_of_latticeForm (hA _) (hA _)
      (latticeForm_outerFluct_oldPoint hf hsep hLR y β)]

variable [NeZero N]

/-- **A part of `𝐑` with the first class integrated out has lattice records if the old term has**
(Core `thm:r-operation`(v)): it reads the old record at `basePoint`. -/
theorem hasLatticeRecord_rCoreTerm (h : t.HasLatticeRecord) (D : f.ROperationData P)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasLatticeRecord := fun y ↦ by
  rw [D.fluct_rCoreTerm hL 𝔫 r s c 𝔱 ρ y]
  exact h _

end DensityTerm.ComponentForm.ROperationData

/-! ### The terms of a run -/

variable [NeZero N]

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G}

/-- **The terms of a step have lattice records if those of `ϱ` have** (Core `lem:step-term`), with
the outer variable of the step recorded. -/
theorem hasLatticeRecord_stepOptWithFluct {hk : n < C.k} (h : ∀ i, (ϱ.term i).HasLatticeRecord)
    (σ : Option (ϱ.StepData c hk)) (p : (ϱ.stepOptWithFluct σ).Index) :
    ((ϱ.stepOptWithFluct σ).term p).HasLatticeRecord := by
  cases σ with
  | none => exact p.elim
  | some σ =>
    exact CoreTerm.HasLatticeRecord.withFluct (t := (ϱ.step σ).term p)
      (A := ϱ.stepOptFluct (some σ) p) (fun _ ↦ (h p.1 _).update fun _ μ _ hx ↦
        CoreTerm.fluctForm_eq_zero_of_centre_ne hk _ _ μ hx) (measurable_stepOptFluct (some σ) p)

/-- **The terms of `𝐑ϱ` have lattice records if those of `ϱ` have** (Core `thm:r-operation`(v)). -/
theorem hasLatticeRecord_rCoreMeanOn {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets)
    (h : ∀ i, (ϱ.term i).HasLatticeRecord) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (𝔱 : TransportRule G C.toScales) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasLatticeRecord :=
  (DensityTerm.ComponentForm.ROperationData.hasLatticeRecord_rCoreTerm (h p.1) (D p.1) hL 𝔫
    p.2.1.extend s c 𝔱 p.2.2.choice).mulIntegrand _ measurable_const

end Density

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}

/-- **The terms of `F T ϱ` have lattice records if those of `ϱ` have** (Core `lem:step-term`). -/
theorem hasLatticeRecord_fresh (h : ∀ i, (ϱ.term i).HasLatticeRecord) (a : ℝ)
    (p : (𝔇.fresh f hk a).Index) : ((𝔇.fresh f hk a).term p).HasLatticeRecord :=
  (Density.hasLatticeRecord_stepOptWithFluct h (𝔇.stepData f hk) p).mulIntegrand _
    (CoreTerm.measurable_historyFactor _ a)

/-- **The terms of `𝐑 F T ϱ` have lattice records if those of `ϱ` have** (Core `lem:step-term`,
`thm:r-operation`(v)). -/
theorem hasLatticeRecord_next {𝔥 : ϱ.TermMarks hk.le} (h : ∀ i, (ϱ.term i).HasLatticeRecord)
    (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).HasLatticeRecord :=
  (Density.hasLatticeRecord_rCoreMeanOn (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a)
    (𝔇.hasLatticeRecord_fresh h a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c.𝔱
    p).cutOuter

/-- **The terms of the densities of a run have lattice records** (Core `lem:step-term`,
`thm:r-operation`(v)), with no hypothesis on `ϱ₀`: a term of the order `0` has no outer
variables. -/
theorem hasLatticeRecord_run {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (a : ℕ → ℝ) : ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasLatticeRecord
  | 0, _ => fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
  | n + 1, h => 𝔇.hasLatticeRecord_next (hasLatticeRecord_run f₀ a n (Nat.le_of_succ_le h)) _

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The terms of `ϱ^h_n` have lattice records** ([WL] `def:construction`; Core `lem:step-term`,
`thm:r-operation`(v)), with no hypothesis on the numbers of the run. -/
theorem hasLatticeRecord_historyDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasLatticeRecord :=
  𝔇.hasLatticeRecord_run _ _ n hn i

/-- **The terms of `F_{n+1} T ϱ^h_n` have lattice records** ([WL] `def:construction`,
`eq:history-factor`; Core `lem:step-term`): the old terms of the operation of the order `n + 1`. -/
theorem hasLatticeRecord_fresh_historyDensity (n : ℕ) (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).Index) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).HasLatticeRecord :=
  𝔇.hasLatticeRecord_fresh (S.hasLatticeRecord_historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)) _ i

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
