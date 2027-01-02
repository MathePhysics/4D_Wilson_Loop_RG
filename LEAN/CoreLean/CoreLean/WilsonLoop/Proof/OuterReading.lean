module

public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.DressedFormTransfer
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# Reading the outer fields of a term — [WL] `sec:collar-groups`

## Main definitions

`RunData.outerReading` follows the outer coordinates starting with zero. For a zero
initial record, `RunData.outerReading_eq_fluct` identifies it with the fields stored by
the run. Thus the term carrying this reading is the history term itself
(`ParameterConstants.ChainRunSetting.readingTerm_eq`).

## Implementation notes

At step `j → j + 1`, `RunData.outerReading` stores the outer coordinate `A'_j` of that step
at index `j + 1` in `ScaleForms`, on bonds of length `L ^ j`. After the operation we cut the
reading using the new label. Bonds meeting a relic of order `j + 1` are excluded at that
index since their outer variables are pending (Core `thm:r-operation`(v)).
On `𝓑_j`, [WL] `eq:slot-values` evaluates `σ_j` at the current
background using `A'_j`, the boundary field `h_j` and the factor `θ_b`. The reading carries
neither `h_j` nor `θ_b` and does not compute this slot value.

## References

* [WL] `def:dressed-loop`, `sec:collar-groups`, `sec:old-regions`, `eq:slot-values`.
* Core `def:label`, `def:step-operation`, `lem:step-term`, `def:r-operation`, `thm:r-operation`(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

section Transfer

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {A : t.Field → ScaleForms N C.size} {hA : Measurable A}

/-- Recording the fluctuation fields which a term already has in Core `def:step-operation`
leaves the term unchanged. -/
theorem CoreTerm.withFluct_eq_self (h : A = t.fluct) : t.withFluct A hA = t := by
  subst h
  rfl

/-- If the recorded fields are those of the term, an endpoint form of [WL]
`def:dressed-loop` transfers to the original term with the same function as its value. -/
theorem FullDressedLoopForm.IsEndpointFormOf.onTerm_of_eq_fluct {κ : Type*} [Fintype κ]
    [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)} {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ}
    {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ}
    {W : t.Field → ℂ} {F : FullDressedLoopForm (t.withFluct A hA) γ (d := d)}
    (h : F.IsEndpointFormOf π c bs a hG κ₀ W) (e : A = t.fluct) :
    (F.onTerm t).IsEndpointFormOf π c bs a hG κ₀ W := by
  subst e
  exact h

/-- If the recorded fields are those of the term, a form of [WL] `def:dressed-loop` has the same
value on the original term. -/
theorem FullDressedLoopForm.value_onTerm_of_eq_fluct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℕ} {γ : κ → List (Bond C.size)} (π : ∀ i, UnitaryRep G (d i)) (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) (F : FullDressedLoopForm (t.withFluct A hA) γ (d := d))
    (e : A = t.fluct) (x : t.Field) :
    (F.onTerm t).value π a hG κ₀ x = F.value π a hG κ₀ x := by
  subst e
  rfl

end Transfer

namespace RunData

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-- Read the fresh fields at the base point of Core `def:r-operation`, then keep only
the outer bonds of the resulting label. In particular the reading vanishes on bonds
with both ends in the new small-field region. -/
def nextReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) (p : (𝔇.next f hk 𝔥 a).Index)
    (y : ((𝔇.next f hk 𝔥 a).term p).Field) : ScaleForms N C.size :=
  ((𝔇.next f hk 𝔥 a).term p).label.outerFluct
    (𝔇.freshReading f hk a A p.1.1 ((𝔇.nextData f hk 𝔥 a p.1).basePoint y))

/-- The reading after Core `def:r-operation` is measurable if the old reading is. -/
theorem measurable_nextReading (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
    (hA : ∀ i, Measurable (A i)) (p) : Measurable (𝔇.nextReading f hk 𝔥 a A p) :=
  (Label.measurable_outerFluct _).comp
    ((Density.measurable_stepOptReading hA (𝔇.stepData f hk) p.1.1).comp
      ((𝔇.nextData f hk 𝔥 a p.1).measurable_basePoint _ _))

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- The outer coordinates of [WL] `sec:collar-groups` as measurable functions of the
fields along a run. At order zero no step has contributed an outer coordinate. -/
def outerReading : (n : ℕ) → (h : n ≤ C.k) →
    {A : ∀ i, ((𝔇.run f₀ a n h).term i).Field → ScaleForms N C.size // ∀ i, Measurable (A i)}
  | 0, _ => ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const⟩
  | n + 1, h =>
    ⟨𝔇.nextReading _ h _ (a n) (outerReading n (Nat.le_of_succ_le h)).1,
      𝔇.measurable_nextReading _ h _ (a n) (outerReading n (Nat.le_of_succ_le h)).2⟩

/-- On terms without large fields the reading of [WL] `sec:collar-groups` vanishes. -/
theorem outerReading_eq_zero (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label = Label.top C n h) (y) :
    (𝔇.outerReading f₀ a n h).1 i y = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact Label.outerFluct_eq_zero _ hi _

/-- In Core `lem:step-term` and `thm:r-operation`(v), following the outer coordinates from
zero gives exactly the stored fields of a run with zero initial record. -/
theorem outerReading_eq_fluct (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0) (n : ℕ) (h : n ≤ C.k) :
    (𝔇.outerReading f₀ a n h).1 = fun i ↦ ((𝔇.run f₀ a n h).term i).fluct := by
  induction n with
  | zero => exact funext fun i ↦ funext fun x ↦ (h₀ i x).symm
  | succ n ih =>
    rw [outerReading]
    dsimp only
    rw [ih (Nat.le_of_succ_le h)]
    exact funext fun p ↦ funext fun y ↦
      (𝔇.fluct_recordedNext (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (a n) p y).symm

@[deprecated (since := "2027-01-01")]
alias fluct_run_eq_zero := fluct_run_eq_zero_of_label_eq_top

end RunData

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-- The outer fields of [WL] `sec:collar-groups` read from the history. -/
def outerReading (i : (Z.density n hn).Index) :
    ((Z.density n hn).term i).Field → ScaleForms N Z.setting.cubeSystem.size :=
  (Z.runData.outerReading (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn).1 i

/-- Measurability of the outer fields used in Supplement `prop:ensemble-operation`(ii). -/
theorem measurable_outerReading (i : (Z.density n hn).Index) :
    Measurable (Z.outerReading n hn i) :=
  (Z.runData.outerReading (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn).2 i

/-- Evaluate [WL] `def:dressed-loop` on the original field space with the fluctuation
coordinate set to the outer fields. -/
def readingTerm (i : (Z.density n hn).Index) : CoreTerm Z.setting.cubeSystem G n :=
  ((Z.density n hn).term i).withFluct (Z.outerReading n hn i) (Z.measurable_outerReading n hn i)

/-- Reading from zero gives the outer fields stored on the history ([WL] `def:construction`,
`sec:collar-groups`). -/
theorem outerReading_eq_fluct (i : (Z.density n hn).Index) :
    Z.outerReading n hn i = ((Z.density n hn).term i).fluct :=
  congrFun (Z.runData.outerReading_eq_fluct
    (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) (fun _ _ ↦ rfl) n hn) i

/-- Reading from zero in [WL] `def:construction` recovers the term itself. -/
theorem readingTerm_eq (i : (Z.density n hn).Index) :
    Z.readingTerm n hn i = (Z.density n hn).term i :=
  CoreTerm.withFluct_eq_self (Z.outerReading_eq_fluct n hn i)

/-- On the support of a flat term the value of an endpoint form depends only on
the background ([WL] `def:dressed-loop`, `sec:old-regions`). -/
theorem eq_of_isEndpointFormOf_of_backgroundField_eq (i : (Z.density n hn).Index)
    (hi : ((Z.density n hn).term i).label.NoLargeFields)
    {F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ((Z.density n hn).term i).Field → ℂ}
    (h : F.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W')
    {x y : ((Z.density n hn).term i).Field}
    (hx : ((Z.density n hn).term i).integrand x ≠ 0)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0)
    (hU : ((Z.density n hn).term i).backgroundField x =
      ((Z.density n hn).term i).backgroundField y) :
    W' x = W' y := by
  rw [h.value_eq x hx, h.value_eq y hy]
  refine DressedLoopForm.value_congr _ _ _ _ _ hU ?_
  have hzero := RunData.outerVariables_run_eq_zero Z.runData
    (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (fun _ ↦ Density.outerVariables_initialTerm _)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i hi
  exact (hzero x).trans (hzero y).symm

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
