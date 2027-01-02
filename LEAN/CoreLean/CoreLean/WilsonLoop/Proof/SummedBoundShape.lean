module

public import CoreLean.WilsonLoop.Proof.BoundLoopForm
public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly
public import CoreLean.WilsonLoop.Proof.PendingReading
public import CoreLean.WilsonLoop.Proof.SummedReadingShape

/-!
# Summed loops with groups bound to pending components

## Main definitions

* `BoundFormsLocal` extends `FormsLocal` to the binding sets, insertions and domains of
  the bound groups. Both take the radius of the locality in fine sites.
* `ChainRunSetting.IsBoundReadingShape` specifies one form per retained key. The groups of
  a form may be bound to relic regions and then read the pending variables of the term.
* `ChainRunSetting.IsBoundFreshShape` is the corresponding shape on the fresh terms, between
  the step and the operation.

## Main statements

* `IsReadingShape.isBoundReadingShape` embeds the shape without bound groups. At order zero
  this gives `isBoundReadingShape_zero`.
* `IsBoundReadingShape.eq_of_boundObs_eq` shows that on the supports the retained key and
  `boundObs` determine the loop.
* `exists_isSummedLoop_boundObs` gives a conditional version for these observables, and
  `sameJointLaw_of_isSummedLoop_boundObs` its joint law with the block field and background.
* `OperationParams.operationRadius_le_seedRadius_succ` bounds the radius after an operation by
  the radius before the next one, for use with `BoundFormsLocal.mono`.
* `IsBoundReadingShape.isEndpointFormOf_of_flat` recovers the endpoint form on a flat term.

## Implementation notes

`IsReadingShape` asks for covariance under every gauge transformation. An insertion which
reads pending variables satisfies this law only for transformations fixing the anchors.
Here only the unbound groups keep the full law (`BoundLoopForm.IsBoundDressed`).

The observables consist of the block field, the background, the outer fields and the pending
family. The insertions at the pending values of the field are required to be Borel. The class
of forms at fixed pending values does not contain this condition.

## References

[WL] `def:dressed-loop`, `sec:old-regions`, `eq:regrouped`, `sec:assembly`, `lem:term-bound`.
Supplement `prop:ensemble-operation`(ii), `prop:operation-groups`(v), `lem:marked-seeds`,
`lem:piece-locality`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

section Forms

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {R : Type*}

/-- Replace the constant and the local terms of the last step ([WL] `def:dressed-loop`(e)).
The groups and their bindings are unchanged. -/
def BoundLoopForm.withScalars {k : ℕ} {t : CoreTerm C G (k + 1)}
    (F : BoundLoopForm t γ (d := d) R) (a : ℂ)
    (e : Multiset (TaggedGroup (C.groupGrid t.label.ord_le (Fin.last k)) γ ℕ) → ℂ) :
    BoundLoopForm t γ (d := d) R :=
  { F with toFullDressedLoopForm := F.toFullDressedLoopForm.withScalars a e }

variable {n : ℕ} {hn : n ≤ C.k} {ι : Type*}

/-- Locality in the marks for forms with bound groups (Supplement `prop:operation-groups`(iii),
`lem:piece-locality`). Besides `FormsLocal` for the underlying forms, two terms bind a group
far from the changes to the same relic regions, with the same insertion and domain at each
pending family. The radius `r` is the one of `FormsLocal`. -/
structure BoundFormsLocal (T : ι → CoreTerm C G n)
    (m : ι → C.HistorySlot n hn → Density.HistoryMark) (r : ℕ)
    (F : ∀ i, BoundLoopForm (T i) γ (d := d) R) : Prop where
  /-- Locality of the underlying forms. -/
  formsLocal : FormsLocal T m r fun i ↦ (F i).toFullDressedLoopForm
  /-- The bindings agree for a group far from the changes. -/
  bound_congr : ∀ i j (W : TermGroup C γ hn),
    FarFromDifference (T i).label (m i) (m j) r
      ((C.groupGrid hn W.1).unionSites W.2.domain) →
    FarFromDifference (T j).label (m j) (m i) r
      ((C.groupGrid hn W.1).unionSites W.2.domain) →
      (F i).relicsOf W = (F j).relicsOf W ∧
      (∀ p, (F i).boundInsertion p W = (F j).boundInsertion p W) ∧
      ∀ p, (F i).boundDomain p W = (F j).boundDomain p W

/-- Local forms without bindings are local as forms with bound groups
(Supplement `lem:marked-seeds`). -/
theorem FormsLocal.toBound {T : ι → CoreTerm C G n}
    {m : ι → C.HistorySlot n hn → Density.HistoryMark} {r : ℕ}
    {F : ∀ i, FullDressedLoopForm (T i) γ (d := d)} (h : FormsLocal T m r F) (R : Type*) :
    BoundFormsLocal T m r fun i ↦ (F i).toBound R where
  formsLocal := h
  bound_congr i j W hi hj :=
    ⟨rfl, fun _ ↦ (h.group_congr i j W hi hj).2.2.1, fun _ ↦ rfl⟩

/-- Two terms which are far from their differences at a radius are so at each smaller one
(Supplement `eq:mark-locality`). -/
theorem FarFromDifference.anti {ℓ : Label C n} {m m' : C.HistorySlot n hn → Density.HistoryMark}
    {r r' : ℕ} {D : Finset (Site C.size)} (h : FarFromDifference ℓ m m' r' D) (hr : r ≤ r') :
    FarFromDifference ℓ m m' r D :=
  fun X hX hq ↦ (h X hX hq).mono_left (siteNbhd_mono subset_rfl hr)

/-- Locality in the marks at a radius gives it at each larger radius
(Supplement `lem:marked-seeds`). -/
theorem FormsLocal.mono {T : ι → CoreTerm C G n} {m : ι → C.HistorySlot n hn → Density.HistoryMark}
    {r r' : ℕ} {F : ∀ i, FullDressedLoopForm (T i) γ (d := d)} (h : FormsLocal T m r F)
    (hr : r ≤ r') : FormsLocal T m r' F where
  group_congr i j W hi hj := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h.group_congr i j W (hi.anti hr) (hj.anti hr)
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun W' hi' hj' ↦ h₈ W' (hi'.anti hr) (hj'.anti hr)⟩
  localTerm_congr i j l X hX :=
    h.localTerm_congr i j l X fun W hW ↦ ⟨(hX W hW).1.anti hr, (hX W hW).2.anti hr⟩
  constant_eq := h.constant_eq

/-- Locality in the marks at a radius gives it at each larger radius, with the bindings
(Supplement `lem:marked-seeds`). -/
theorem BoundFormsLocal.mono {T : ι → CoreTerm C G n}
    {m : ι → C.HistorySlot n hn → Density.HistoryMark} {r r' : ℕ}
    {F : ∀ i, BoundLoopForm (T i) γ (d := d) R} (h : BoundFormsLocal T m r F) (hr : r ≤ r') :
    BoundFormsLocal T m r' F where
  formsLocal := h.formsLocal.mono hr
  bound_congr i j W hi hj := h.bound_congr i j W (hi.anti hr) (hj.anti hr)

/-- The radius after an operation at the order `n` is at most the radius before the operation at
the order `n + 1`, if the width of the latter is the one Core `prop:step-locality` gives. So the
step can use the locality of its input: old hulls lie in the hulls of the fresh label. -/
theorem OperationParams.operationRadius_le_seedRadius_succ {P P' : OperationParams} {n : ℕ}
    (h : P'.width = C.stepWidth n (operationWidth P.width)) :
    P.operationRadius C n ≤ P'.seedRadius C (n + 1) := by
  have hw : 4 ≤ operationWidth P.width := by unfold operationWidth; omega
  have hpos : (0 : ℝ) < C.L * C.R (n + 1) := by
    exact_mod_cast Nat.mul_pos C.L_pos (Nat.pow_pos C.L_pos)
  have hceil : operationWidth P.width * C.R n ≤ P'.width * (C.L * C.R (n + 1)) := by
    have hle : (operationWidth P.width : ℝ) * C.sideRatio n ≤ P'.width := by
      refine (Nat.le_ceil _).trans ?_
      rw [h, CubeSystem.stepWidth]
      exact_mod_cast (le_max_left _ 10).trans (Nat.le_add_right _ 2)
    rw [CubeSystem.sideRatio, ← mul_div_assoc, div_le_iff₀ hpos] at hle
    exact_mod_cast hle
  have key : (operationWidth P.width + 4) * C.R n ≤
      (2 * P'.width + 2) * (C.L * C.R (n + 1)) := by
    have := Nat.mul_le_mul_right (C.R n) hw
    nlinarith
  calc P.operationRadius C n = (operationWidth P.width + 4) * C.R n * (C.M * C.L ^ n) := by
        unfold OperationParams.operationRadius; ring
    _ ≤ (2 * P'.width + 2) * (C.L * C.R (n + 1)) * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ key
    _ = P'.seedRadius C (n + 1) := by unfold OperationParams.seedRadius; ring

end Forms

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ)

section Reading

variable (n : ℕ) (hn : n ≤ Z.k)

/-! ### The pending variables of the run -/

/-- A flat term has no relic regions, so its pending family is constant
([WL] `sec:old-regions`). -/
theorem pendingReading_eq_trivial_of_flatIndex (i : (Z.density n hn).FlatIndex hn) (y) :
    Z.pendingReading n hn i y = fun _ ↦ .trivial :=
  Z.runData.pendingReading_eq_trivial
    (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i.1
    (Label.noLargeFields_iff_eq_top.2 i.2).relics_eq_empty y

/-- The observables for collection in Supplement `prop:ensemble-operation`(ii) when groups
may be bound: the block field, the background, the outer fields and the pending variables. -/
def boundObs (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field) :
    ((GField G (Z.setting.cubeSystem.cellNum n) × GField G Z.setting.cubeSystem.size) ×
      ScaleForms N Z.setting.cubeSystem.size) × PendingFamily G Z.setting.cubeSystem :=
  (Z.readingObs n hn i y, Z.pendingReading n hn i y)

/-- The observables for Supplement `prop:ensemble-operation`(ii) are measurable. -/
theorem measurable_boundObs (i : (Z.density n hn).Index) : Measurable (Z.boundObs n hn i) :=
  (Z.measurable_readingObs n hn i).prodMk (Z.measurable_pendingReading n hn i)

/-- At a fixed block field the observables used for [WL] `eq:flat-value-ratio` agree
on all flat terms, including points where the integrand vanishes. -/
theorem boundObs_flatField_eq_of_flatIndex (i j : (Z.density n hn).FlatIndex hn)
    (V : GField G (Z.setting.cubeSystem.cellNum n)) :
    Z.boundObs n hn i ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
    Z.boundObs n hn j ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V) :=
  Prod.ext (Z.readingObs_flatField_eq_of_flatIndex n hn i j V)
    ((Z.pendingReading_eq_trivial_of_flatIndex n hn i _).trans
      (Z.pendingReading_eq_trivial_of_flatIndex n hn j _).symm)

/-! ### The shape on the terms of the run -/

/-- **The shape of a summed loop with bound groups** ([WL] `def:dressed-loop`,
`sec:old-regions`, Supplement `prop:ensemble-operation`(ii), `prop:operation-groups`(v)).
The clauses are those of `IsReadingShape`, with forms whose groups may be bound to relic
regions (`IsSummedShape`). Locality in the marks is assumed here (expected from Supplement
`prop:operation-groups`(iii), `lem:piece-locality`). So is Borel measurability of the
insertions, including the dependence on the pending variables stated in [WL]
`sec:old-regions`.

The shape carries no information on the run: at every order the leading words times `κ₀` have it
(`isReadingShape_leading`). State it together with the joint law of the loop, passed from
step to step with the pending variables (`MarkedDensity.SameRouteLawWith`). It gives the sums
tested on `boundObs`, which determine the loop on the supports (`eq_of_boundObs_eq`). -/
structure IsBoundReadingShape
    (F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop
    extends Z.IsSummedShape c hq E hG κ₀ n hn F W' where
  /-- A single form suffices for all histories with the same retained key. -/
  onTerm_eq : ∀ i j, Z.retainedKey n hn i = Z.retainedKey n hn j →
    (F i).onTerm (Z.readingTerm n hn j) = F j
  /-- Locality of the data and the bindings in the retained marks across keys. -/
  formsLocal : BoundFormsLocal (Z.readingTerm n hn) (fun i ↦ (Z.retainedKey n hn i).2)
    ((Z.runData.op n).operationRadius Z.setting.cubeSystem n) F
  /-- Scalar evaluations of insertions, at the pending values of the field, are Borel after
  extension by zero. -/
  measurable_insertionAt : ∀ i, ∀ W ∈ (F i).groups, ∀ φ : Module.Dual ℂ
      (PiTensorProduct ℂ fun I : W.2.intervals ↦
        Matrix (Fin (E.loops[I.1.1].2.dim)) (Fin (E.loops[I.1.1].2.dim)) ℂ),
    Measurable ({y | ((Z.density n hn).term i).integrand y ≠ 0}.indicator
      fun y ↦ φ (((F i).frozen (Z.pendingReading n hn i y)).insertionAt
        (Z.scales.spacing 0) hG y W))

variable {Z c hq E hG κ₀ n hn}

/-- A reading shape is a bound reading shape in which no group is bound
([WL] `def:dressed-loop`, `sec:old-regions`). -/
theorem IsReadingShape.isBoundReadingShape
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') :
    Z.IsBoundReadingShape c hq E hG κ₀ n hn (fun i ↦ (F i).toBound _) W' where
  toIsSummedShape := h.isSummedShape
  onTerm_eq i j hk := by
    rw [← h.onTerm_eq i j hk]
    rfl
  formsLocal := h.formsLocal.toBound _
  measurable_insertionAt i W hW φ := by
    simpa only [FullDressedLoopForm.frozen_toBound] using h.measurable_insertionAt i W hW φ

variable (Z c hq E hG) in
/-- The leading forms at order zero satisfy the clauses of [WL] `def:dressed-loop` with
outer fields and pending variables. -/
theorem isBoundReadingShape_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsBoundReadingShape c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ (FullDressedLoopForm.leading _ _).toBound _) (Z.ensembleLoop hq E 0 h) :=
  (Z.isReadingShape_zero c hq E hG rg h).isBoundReadingShape

/-- For Supplement `prop:ensemble-operation`(ii), on the supports a loop of this shape
is constant on each fibre of the retained key and the observables `boundObs`. -/
theorem IsBoundReadingShape.eq_of_boundObs_eq
    {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsBoundReadingShape c hq E hG κ₀ n hn F W') {i j : (Z.density n hn).Index}
    (hk : Z.retainedKey n hn i = Z.retainedKey n hn j) {x : ((Z.density n hn).term i).Field}
    {y : ((Z.density n hn).term j).Field} (hx : ((Z.density n hn).term i).integrand x ≠ 0)
    (hy : ((Z.density n hn).term j).integrand y ≠ 0)
    (ho : Z.boundObs n hn i x = Z.boundObs n hn j y) : W' i x = W' j y := by
  have hU : (Z.readingTerm n hn i).backgroundField x = (Z.readingTerm n hn j).backgroundField y :=
    congrArg (fun o ↦ o.1.1.2) ho
  have hA : (Z.readingTerm n hn i).outerVariables x = (Z.readingTerm n hn j).outerVariables y :=
    congrArg Z.setting.cubeSystem.latticeForm (congrArg (fun o ↦ o.1.2) ho)
  rw [(h.isBoundFormOf i).value_eq x hx, (h.isBoundFormOf j).value_eq y hy, ← h.onTerm_eq i j hk]
  exact (F i).value_onTerm_congr _ _ _ hU hA (congrArg Prod.snd ho)

/-- The bound before division by the step factor in [WL] `eq:term-bound`, on the support.
Assume `eq:attached-condition` and a bound on the regular sum, expected at stopping from
`eq:insertion-total` and `prop:old-regions`(ii). -/
theorem IsBoundReadingShape.norm_le
    {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsBoundReadingShape c hq E hG κ₀ n hn F W')
    (hA : c.AttachedCondition Z.setting.cubeSystem
      (Z.setting.runBounds c Z.run.x E n).localBound 1 n)
    (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0) {R : ℝ}
    (hR : ∑' W, ((F i).frozen (Z.pendingReading n hn i y)).regularWeight
      (Z.scales.spacing 0) hG y W ≤ R) :
    ‖W' i y‖ ≤ ‖κ₀‖ * Real.exp ((Z.setting.runBounds c Z.run.x E n).constBound + R) *
      Real.exp ((c.Cfam + 1) * ((Z.density n hn).term i).label.historyVolume Finset.univ) :=
  (h.isBoundFormOf i).norm_le hA hy hR

/-- On a flat term no group is bound, and the underlying form is an endpoint form of the
loop on the term with the outer fields ([WL] `def:dressed-loop`, `sec:old-regions`). -/
theorem IsBoundReadingShape.isEndpointFormOf_of_flat
    {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsBoundReadingShape c hq E hG κ₀ n hn F W') (i : (Z.density n hn).FlatIndex hn) :
    (F i).toFullDressedLoopForm.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀
      (W' i) :=
  h.toIsSummedShape.isEndpointFormOf_of_flat i

/-- On a flat term the underlying form of [WL] `def:dressed-loop` also represents the loop
on the original term, as for `IsReadingShape`. -/
theorem IsBoundReadingShape.isEndpointFormOf_onTerm_of_flat
    {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsBoundReadingShape c hq E hG κ₀ n hn F W') (i : (Z.density n hn).FlatIndex hn) :
    ((F i).toFullDressedLoopForm.onTerm ((Z.density n hn).term i)).IsEndpointFormOf
      (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i) :=
  h.toIsSummedShape.isEndpointFormOf_onTerm_of_flat i

/-! ### Collection with the pending variables -/

/-- A bounded measurable loop has a version depending only on the key and the observables
`boundObs`, for Supplement `prop:ensemble-operation`(ii). Identifying it with the explicit
quotient is a separate step. -/
theorem exists_isSummedLoop_boundObs
    {w : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ} (hw : Z.IsBoundedLoop n hn w) :
    ∃ g, TermExpansion.IsKeyTest g ∧
      (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
        (Z.retainedKey n hn) (Z.boundObs n hn) w
        fun i y ↦ g (Z.retainedKey n hn i) (Z.boundObs n hn i y) :=
  exists_isSummedLoop_of_measurable (Z.measurable_boundObs n hn) hw

/-- Projecting away the outer fields and the pending variables gives the joint law used for
[WL] `sec:assembly` from the sums in Supplement `prop:ensemble-operation`(ii). -/
theorem sameJointLaw_of_isSummedLoop_boundObs
    {w w' : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.boundObs n hn) w w') :
    (Z.marked n hn).SameJointLaw w (Z.marked n hn) w' :=
  sameJointLaw_of_isSummedLoop_readingObs <|
    TermExpansion.IsSummedLoop.coarsen
      (𝔈 := (Z.density n hn).toDensityExpansion.toTermExpansion) (k := Z.retainedKey n hn)
      (obs := Z.boundObs n hn) (k' := Z.retainedKey n hn) (o := Prod.fst) (fun _ _ h ↦ h)
      measurable_fst h

end Reading

/-! ### The shape on the fresh terms -/

section Fresh

/-- Evaluate [WL] `eq:regrouped` on the field space of a fresh term, with the fluctuation
coordinate set to the outer fields. The outer variable of the current step is included. -/
def freshReadingTerm (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    CoreTerm Z.setting.cubeSystem G (m + 1) :=
  ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).withFluct
    (Z.runData.freshReading (Z.setting.historyForm Z.runData Z.run.β Z.run.x m hm.le) hm
      (TubeSetting.historyCoeff Z.run.β Z.run.x m) (Z.outerReading m hm.le) p)
    (Density.measurable_stepOptReading (Z.measurable_outerReading m hm.le) _ p)

/-- The pending variables of a fresh term are those of the old term at the base point of the
step ([WL] `sec:old-regions`, Core `def:step-operation`). -/
def freshPending (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).Field →
      PendingFamily G Z.setting.cubeSystem :=
  Z.setting.freshPending Z.runData Z.run.β Z.run.x m hm p

/-- Measurability of the pending variables on the fresh terms ([WL] `sec:old-regions`). -/
theorem measurable_freshPending (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    Measurable (Z.freshPending m hm p) :=
  Z.setting.measurable_freshPending Z.runData Z.run.β Z.run.x m hm p

/-- **Regrouped forms with bound groups on the fresh terms** ([WL] `eq:regrouped`,
`sec:old-regions`, Supplement `eq:operation-input`), on the density after the step to the order
`m + 1` and before its operation. The normalisation contains the partition function of the
reference gas, as in `InductiveStepData.IsRegroupedForm`, which describes the result of the
operation. Here the forms are its input, and two clauses differ:
* The class has the bounds `runBoundsBeforeOperation`, which leave room for the groups and the
  growth which the operation adds ([WL] `sec:assembly`).
* The constant is that of the form at the order `m`, with the bound of [WL] `eq:scalar-bounds` at
  that order. The step to `m + 1` has not yet contributed to the exponent.

One form serves each key, with locality in the fresh marks. Locality and Borel measurability
are assumed here as in `IsBoundReadingShape`.

The shape carries no information on the run: the leading words times `κ₀` have it
(`isBoundFreshShape_leading`). State it together with the joint law of the loop
(`MarkedDensity.SameRouteLawWith` with `freshPending`), for the image of the old loop
under the step and for the image of this loop under the operation. -/
structure IsBoundFreshShape (m : ℕ) (hm : m < Z.k)
    (F : ∀ p, BoundLoopForm (Z.freshReadingTerm m hm p) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem))
    (w : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).Field → ℂ) :
    Prop where
  /-- The local terms of the last step are not yet extracted. -/
  localTerm_last : ∀ p X, (F p).localTerm (Fin.last m) X = 0
  /-- The constant satisfies [WL] `eq:scalar-bounds` at the previous order. -/
  norm_constant_le : ∀ p, ‖(F p).constant‖ ≤ (Z.setting.runBounds c Z.run.x E m).constBound
  /-- With the scalars of the last step removed, the form is in the class with the bounds of the
  run before the operation. -/
  isBoundDressed : ∀ p, ((F p).withScalars 0 0).IsBoundDressed
    (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.freshPending m hm p) (Z.measurable_freshPending m hm p)
    c.toDressedLoopConstants (Z.setting.runBoundsBeforeOperation c Z.run.x E)
    (Z.scales.spacing 0) hG
  /-- The endpoint choice of `θ` from [WL] `sec:assembly`. -/
  hasProductionTheta : ∀ p, (F p).HasProductionTheta c.ν
  /-- The form represents the loop wherever the integrand is nonzero. -/
  value_eq : ∀ p y, (Z.freshReadingTerm m hm p).integrand y ≠ 0 → w p y =
    (F p).value (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.freshPending m hm p) (Z.scales.spacing 0) hG
      (κ₀ * (F p).referenceGas.partitionFunction) y
  /-- Regular groups occur on a flat term ([WL] `prop:old-regions`(ii)). -/
  exists_regularPartIn : ∀ p, ∃ p₀, (Z.freshReadingTerm m hm p₀).label.NoLargeFields ∧
    (F p).RegularPartIn (F p₀).toFullDressedLoopForm
  /-- A single form suffices for all fresh terms with the same key. -/
  onTerm_eq : ∀ p p', (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p =
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p' →
    (F p).onTerm (Z.freshReadingTerm m hm p') = F p'
  /-- Locality of the data and the bindings in the fresh marks, at the distance set by the
  operation which follows. -/
  formsLocal : BoundFormsLocal (Z.freshReadingTerm m hm)
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).marks
    (Z.localityRadius (m + 1)) F
  /-- Scalar evaluations of insertions, at the pending values of the field, are Borel after
  extension by zero. -/
  measurable_insertionAt : ∀ p, ∀ W ∈ (F p).groups, ∀ φ : Module.Dual ℂ
      (PiTensorProduct ℂ fun I : W.2.intervals ↦
        Matrix (Fin (E.loops[I.1.1].2.dim)) (Fin (E.loops[I.1.1].2.dim)) ℂ),
    Measurable ({y | (Z.freshReadingTerm m hm p).integrand y ≠ 0}.indicator
      fun y ↦ φ (((F p).frozen (Z.freshPending m hm p y)).insertionAt
        (Z.scales.spacing 0) hG y W))

variable {Z c hq E hG κ₀}

/-- A shift bounded by [WL] `eq:step-remainder` gives a constant with the accumulated
bound of order `m + 1`. -/
theorem IsBoundFreshShape.norm_constant_add_le {m : ℕ} {hm : m < Z.k}
    {F : ∀ p, BoundLoopForm (Z.freshReadingTerm m hm p) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)} {w}
    (h : Z.IsBoundFreshShape c hq E hG κ₀ m hm F w)
    {a : ℂ} (ha : ‖a‖ ≤ stepRemainder c.remainder c.ν (unitConstant Λ)
      (Z.setting.stepRemainderData c Z.run.x E (m + 1))) (p) :
    ‖(F p).constant + a‖ ≤ (Z.setting.runBounds c Z.run.x E (m + 1)).constBound := by
  apply (norm_add_le _ _).trans
  rw [TubeSetting.runBounds_constBound, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
  exact add_le_add (h.norm_constant_le p) ha

/-- For Supplement `prop:ensemble-operation`(ii), on the supports of the fresh terms with one
key, the background, the outer fields and the pending variables determine the loop. -/
theorem IsBoundFreshShape.eq_of_key_eq {m : ℕ} {hm : m < Z.k}
    {F : ∀ p, BoundLoopForm (Z.freshReadingTerm m hm p) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {w : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).Field → ℂ}
    (h : Z.IsBoundFreshShape c hq E hG κ₀ m hm F w)
    {p p' : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index}
    (hk : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p =
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).key p')
    {x : (Z.freshReadingTerm m hm p).Field} {y : (Z.freshReadingTerm m hm p').Field}
    (hx : (Z.freshReadingTerm m hm p).integrand x ≠ 0)
    (hy : (Z.freshReadingTerm m hm p').integrand y ≠ 0)
    (hU : (Z.freshReadingTerm m hm p).backgroundField x =
      (Z.freshReadingTerm m hm p').backgroundField y)
    (hA : (Z.freshReadingTerm m hm p).outerVariables x =
      (Z.freshReadingTerm m hm p').outerVariables y)
    (hp : Z.freshPending m hm p x = Z.freshPending m hm p' y) : w p x = w p' y := by
  rw [h.value_eq p x hx, h.value_eq p' y hy, ← h.onTerm_eq p p' hk]
  exact (F p).value_onTerm_congr _ _ _ hU hA hp

end Fresh

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
