module

public import CoreLean.WilsonLoop.Core.ComponentHaarBlock
public import CoreLean.WilsonLoop.Core.ComponentLocality

/-!
# The Haar distributed bonds of the new terms of a step

The stages of an operation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`,
`lem:stage-coordinates`(iii)) integrate the data `V_j` on the bonds of `𝖻(D_j)` against the Haar
measure, so these data must be Haar distributed variables of the reference measure of the treated
component (`DensityTerm.ComponentForm.HaarBlock`).  The step of a term of the order `n`, in the
product form read in the proof of `lem:step-term`, puts into the reference measure `τ_X` of a
component `X` of `Z_{n+1}` the measures `τ_Y` of
the components `Y` of `Z_n` in `X`, the Haar measure of `V^{out}_n` on each bond which meets `X`,
and the Lebesgue measure of `A'^{out}` on the bonds of `𝖡^out` which meet `X`
(`CoreTerm.stepTermComponentForm`).  So the Haar distributed data of the components `Y` stay Haar
distributed in `X`, and the data `V^{out}_n` on the bonds which meet `X` join them: from blocks
`b Y` of the old term (`DensityTerm.ComponentForm.HaarBlock`) on bonds of the scales below `n`, the
step builds a block of the new term at every component `X` of `Z_{n+1}`, on the bonds of the blocks
of the components `Y ⊆ X` and on the bonds of `V^{out}_n` which meet `X` (`CoreTerm.stepHaarBlock`).

The plan is that, by induction over the steps, these blocks carry the data `V_j` on the bonds of
`𝖻(D_j)` into the measure of a treated component, which the stages of the operation change into the
coordinates `(w, B)` (`def:component-measure`, `lem:stage-coordinates`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.stepVarHaarIndex`, `stepVarHaarBond`, `stepVarHaarFactor`: the
  Haar distributed bonds of a variable of the new term and the product factor of its measure.
* `CoreLean.WilsonLoop.CoreTerm.stepHaarBlock`: the block of the new term at a component of
  `Z_{n+1}`; `CoreTerm.newStepHaarBlock`, `CoreLean.WilsonLoop.Density.stepHaarBlock` and
  `Density.stepOptHaarBlock`: the same for the new terms `newStepTerm` and the terms of `T ϱ_n` and
  of `F T ϱ_n`.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.mulIntegrand`: a block of a term with a
  further factor in its integrand.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.stepVarHaarBond_fst_lt`: the bonds of the new blocks lie in the
  scales below `n + 1`, so that the construction iterates over the steps.

## References

* Core, `def:step-operation`, `lem:stage-coordinates`(iii), `def:component-measure`; the product
  form read in the proof of `lem:step-term`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

open HistoryTests DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace DensityTerm.ComponentForm.HaarBlock

variable [CompactSpace G.carrier] {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm}
  {X : t.label.largeComponents} {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The data of a fibre on the bonds of a block** are the coordinates of the block at the fields
`φ_X` of the component. -/
theorem fibreData_toBond (B : f.HaarBlock X κ bond) (φ : f.Fields) (k : κ) :
    (f.fibreData φ).toBond (bond k) = (B.factor.equiv (φ X)).1 k := by
  rw [fibreData, B.data_eq, split_fibrePoint]

/-- **A block of a term with a further factor in its integrand**: the factor changes neither the
fields, nor their measures, nor the data. -/
def mulIntegrand (B : f.HaarBlock X κ bond) (W : t.Field → ℂ) (hW : Measurable W) :
    (f.mulIntegrand W hW).HaarBlock X κ bond where
  factor := B.factor
  data_eq := B.data_eq

end DensityTerm.ComponentForm.HaarBlock

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)
  (κ : t.label.largeComponents → Type) [∀ Y, Fintype (κ Y)]
  (bond : ∀ Y, κ Y → C.toScales.Bond)

/-- **The Haar distributed bonds of a variable of the new term** (Core, the product form read in
the proof of `lem:step-term`): those of the block of `Y` for the fields `φ_Y` of a component `Y` of
`Z_n`, the bond itself for the value of `V^{out}_n` at a bond, and none for the value of
`A'^{out}`. -/
def stepVarHaarIndex : t.StepVarIndex Ω R Λ → Type
  | .inl Y => κ Y
  | .inr (.inl _) => PUnit
  | .inr (.inr _) => PEmpty

instance : ∀ i, Fintype (t.stepVarHaarIndex Ω R Λ κ i)
  | .inl Y => inferInstanceAs (Fintype (κ Y))
  | .inr (.inl _) => inferInstanceAs (Fintype PUnit)
  | .inr (.inr _) => inferInstanceAs (Fintype PEmpty)

/-- **The bonds of the Haar distributed variables of a variable of the new term**: those of the
block of `Y`, and the bond `(n, b)` of the value of `V^{out}_n` at `b`. -/
def stepVarHaarBond : ∀ i, t.stepVarHaarIndex Ω R Λ κ i → C.toScales.Bond
  | .inl Y, k => bond Y k
  | .inr (.inl b), _ => ⟨n, b.1⟩
  | .inr (.inr _), k => k.elim

variable {t f κ bond}

/-- **The product factor of the measure of a variable of the new term** for the Haar measure: the
factor of the block of `Y` in `τ_Y`, the Haar measure itself, and no factor of the Lebesgue
measure. -/
def stepVarHaarFactor (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y)) :
    ∀ i, (t.stepVarMeasure c f Ω R Λ i).PiFactor.{0} (haar G) (t.stepVarHaarIndex Ω R Λ κ i)
  | .inl Y => (b Y).factor
  | .inr (.inl _) => .unit (haar G)
  | .inr (.inr _) => .empty _ (haar G)

instance (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y)) :
    ∀ i, SigmaFinite (stepVarHaarFactor c Ω R Λ b i).restMeasure
  | .inl Y => (b Y).sigmaFinite_rest
  | .inr (.inl _) => inferInstanceAs (SigmaFinite (Measure.dirac PUnit.unit))
  | .inr (.inr _) => inferInstanceAs (SigmaFinite (t.stepVarMeasure c f Ω R Λ (.inr (.inr _))))

variable {c T Ω R Λ}

/-- **Below the layer `n` the data of the new term are those of the fibre** of `φ`. -/
theorem stepTermData_toBond_of_lt (y : t.stepTermField c f T Ω R Λ) {b : C.toScales.Bond}
    (hb : b.1 < n) :
    (t.stepTermData c f T Ω R Λ y).toBond b = (f.fibreData (stepTermFibre y)).toBond b := by
  simp only [Data.toBond_apply, stepTermData, stepNewData, Data.withStep_of_lt hb]

/-- **On a bond of `V^{out}_n` the datum of the new term is the value of `V^{out}_n`.** -/
theorem stepTermData_toBond_stepOutBond (y : t.stepTermField c f T Ω R Λ)
    (b : t.label.stepOutBonds Ω) :
    (t.stepTermData c f T Ω R Λ y).toBond ⟨n, b.1⟩ = stepTermVout y b := by
  simp [Data.toBond_apply, stepTermData, stepNewData, b.2]

variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → NNReal) (hw : Measurable w)

/-- **The Haar distributed data of a component of `Z_{n+1}`** (Core, `lem:stage-coordinates`(iii);
the product form read in the proof of `lem:step-term`): from blocks `b Y` of the components `Y` of
`Z_n` on bonds of the scales below `n`, the block of the new term at a component `X` of `Z_{n+1}` on
the bonds of the blocks of the components `Y ⊆ X` and on the bonds of `V^{out}_n` which meet
`X`. -/
def stepHaarBlock (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y)) (hb : ∀ Y k, (bond Y k).1 < n)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).HaarBlock X
      (Σ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.stepVarHaarIndex Ω R Λ κ i)
      (fun k ↦ t.stepVarHaarBond Ω R Λ κ bond k.1 k.2) where
  factor := .pi fun i ↦ stepVarHaarFactor c Ω R Λ b i
  data_eq y := by
    rintro ⟨⟨Y | b' | a, hi⟩, k⟩
    · exact (stepTermData_toBond_of_lt (T := T) y (hb Y k)).trans ((b Y).fibreData_toBond _ k)
    · exact stepTermData_toBond_stepOutBond (T := T) y b'
    · exact k.elim

omit [CompactSpace G.carrier] [NeZero N] [∀ Y, Fintype (κ Y)] in
/-- The bonds of the blocks of the new term lie in the scales below `n + 1`, so that the step of
the new term builds blocks from them again. -/
theorem stepVarHaarBond_fst_lt (hb : ∀ Y k, (bond Y k).1 < n) :
    ∀ i k, (t.stepVarHaarBond Ω R Λ κ bond i k).1 < n + 1
  | .inl Y, k => (hb Y k).trans n.lt_succ_self
  | .inr (.inl _), _ => n.lt_succ_self
  | .inr (.inr _), k => k.elim

variable (t' : ENNReal)

/-- **The Haar distributed data of a component of `Z_{n+1}` in the new term `newStepTerm`**
(`stepHaarBlock` at its integrand). -/
def newStepHaarBlock (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y)) (hb : ∀ Y k, (bond Y k).1 < n)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.newStepTermComponentForm c f T hΛ hT t').HaarBlock X
      (Σ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.stepVarHaarIndex Ω R Λ κ i)
      (fun k ↦ t.stepVarHaarBond Ω R Λ κ bond k.1 k.2) :=
  t.stepHaarBlock hΛ hT _ _ _ _ b hb X

end CoreTerm

/-! ### The terms of the step on a density -/

namespace Density

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G}
  {hk : n < C.k} (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
  {κ : (ϱ.term p.1).label.largeComponents → Type} [∀ Y, Fintype (κ Y)]
  {bond : ∀ Y, κ Y → C.toScales.Bond}

/-- **The Haar distributed data of a component of the region of large fields of a term of
`T ϱ_n`** (Core, `lem:stage-coordinates`(iii); the product form read in the proof of
`lem:step-term`): from blocks of the term of `ϱ_n` in the step data on bonds of the scales below `n`
(`CoreTerm.stepHaarBlock`). -/
def stepHaarBlock (b : ∀ Y, (σ.componentForm p.1).HaarBlock Y (κ Y) (bond Y))
    (hb : ∀ Y k, (bond Y k).1 < n) (X : ((ϱ.step σ).term p).label.largeComponents) :
    (stepComponentForm σ p).HaarBlock X
      (Σ i : {i // (ϱ.term p.1).stepVarComponent c (σ.setting p.1) p.2.region p.2.R p.2.newΛ i =
        X}, (ϱ.term p.1).stepVarHaarIndex p.2.region p.2.R p.2.newΛ κ i)
      (fun k ↦ (ϱ.term p.1).stepVarHaarBond p.2.region p.2.R p.2.newΛ κ bond k.1 k.2) :=
  (ϱ.term p.1).newStepHaarBlock p.2.newΛ_choice.le (σ.hasReferenceFamilies p.1) σ.threshold b hb X

/-- **The Haar distributed data of a component of the region of large fields of a term of
`F T ϱ_n`** (`eq:history-factor`): those of the term of `T ϱ_n` (`Density.stepHaarBlock`); the
factor `F` changes neither the fields nor the data. -/
def stepOptHaarBlock (a : ℝ) (b : ∀ Y, (σ.componentForm p.1).HaarBlock Y (κ Y) (bond Y))
    (hb : ∀ Y k, (bond Y k).1 < n) (X : ((ϱ.step σ).term p).label.largeComponents) :
    (stepOptComponentForm a (some σ) p).HaarBlock X
      (Σ i : {i // (ϱ.term p.1).stepVarComponent c (σ.setting p.1) p.2.region p.2.R p.2.newΛ i =
        X}, (ϱ.term p.1).stepVarHaarIndex p.2.region p.2.R p.2.newΛ κ i)
      (fun k ↦ (ϱ.term p.1).stepVarHaarBond p.2.region p.2.R p.2.newΛ κ bond k.1 k.2) :=
  (stepHaarBlock σ p b hb X).mulIntegrand _ _

end Density

end WilsonLoop

end CoreLean
