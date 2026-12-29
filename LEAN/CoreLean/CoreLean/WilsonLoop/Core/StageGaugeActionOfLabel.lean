module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.StageGaugeAction

/-!
# The groups of the stages act through the group of the label — `lem:stage-invariance`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-invariance`) lets the group `𝒢_j` of
a stage `j` of a small and old component act on every field of a term by the lift
`ũ` of `u ∈ 𝒢_j` to `T^{(0)}`.  When the relic regions of the label are isolated, these lifts belong
to the group `𝒢(ℓ)` of the label (`Label.gaugeGroup`).  So an action of `𝒢(ℓ)` on the fields of a
term (`DensityTerm.ComponentForm.GaugeAction`), with which its state transforms and its integrand is
invariant, gives the maps of `𝒢_j`: `u` acts by `ũ`.  This is
`lem:stage-invariance`(ii) for such a term.

## Main definitions

* `Label.IsSmallOld.stageLift`: the lift `u ↦ ũ` as a map from `𝒢_j` to `𝒢(ℓ)`.
* `GaugeAction.StateCovariant.stageGaugeAction`: the maps of `𝒢_j` on the fields of a term
  (`CoreTerm.StageGaugeAction`) from an action of `𝒢(ℓ)`.

## Main statements

* `Label.latticeGauge_stageBlockGauge`: `ũ` induces the transformation `id` of `T^{(n)}`, so that
  the maps of `𝒢_j` fix the block field `V_n`.
* `GaugeAction.IsAEInvariant.factor`: a factor `W` is invariant where the integrand `F` does not
  vanish, if `F` and `F W` are invariant.
* `GaugeAction.IsRunInvariant.isStagesGaugeInvariant`, `.isStagesGaugeInvariant_mulIntegrand`: a
  term with the property which the run keeps (`GaugeAction.IsRunInvariant`), and its product with
  the factor `W`, are invariant under the groups of the stages of every set of small and old
  components.

## Implementation notes

* **The clause on the effective action**, the second of (ii), is not included, as in
  `CoreTerm.StageGaugeAction`.
* **The pending variables are fixed.**  They belong to the relic regions, near which the elements
  of `𝒢(ℓ)` are `id`, and `GaugeAction.StateCovariant` asks that they do not move.  The
  "corresponding action on the pending variables" of the Core is then the identity.

## References

* Core `lem:stage-invariance`, `def:treated-components`(iv), `lem:step-term`.
* [WL] `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-! ### The lift of the group of a stage to the group of the label -/

namespace Label

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ}
  {hj : j < n}

/-- **The lift `ũ` of a transformation of a stage `j < n` induces the transformation `id` of
`T^{(n)}`** (Core, the proof of `lem:stage-invariance`(i): "On `T^{(j+1)}` and all coarser lattices
`ũ = id`"). -/
@[simp]
theorem latticeGauge_stageBlockGauge (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.latticeGauge (ℓ.stageBlockGauge P X j hj u) = 1 :=
  GaugeTransform.ext fun y ↦ stageBlockGauge_centre_of_lt u hj ℓ.ord_le y

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)

/-- **The lift `u ↦ ũ` of the group `𝒢_j` of a stage of a small and old component to the group
`𝒢(ℓ)` of a label with isolated relic regions** (Core, `lem:stage-invariance`). -/
def stageLift (u : ℓ.stageGaugeSites P X j hj → G.carrier) : ℓ.gaugeGroup G :=
  ⟨ℓ.stageBlockGauge P X j hj u, hX.stageBlockGauge_mem_gaugeGroup_of_isolatedRelics hℓ u⟩

@[simp]
theorem coe_stageLift (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    (hX.stageLift hℓ u : Site C.size → G.carrier) = ℓ.stageBlockGauge P X j hj u :=
  rfl

theorem measurable_stageLift : Measurable (hX.stageLift (G := G) (hj := hj) hℓ) :=
  (measurable_stageBlockGauge j hj).subtype_mk

end IsSmallOld

end Label

/-! ### The maps of the group of a stage on the fields of a term -/

namespace DensityTerm.ComponentForm.GaugeAction

variable [CompactSpace G.carrier]

/-- **A factor `W` is invariant where `F` does not vanish, if `F` and `F W` are invariant**, for
each transformation at almost every field. -/
theorem IsAEInvariant.factor {t : DensityTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}
    {F W : t.Field → ℂ} (hF : a.IsAEInvariant F) (hFW : a.IsAEInvariant fun x ↦ F x * W x)
    (w : t.label.gaugeGroup G) :
    ∀ᵐ x ∂t.measure, F x ≠ 0 → W (a.fieldAct w x) = W x := by
  filter_upwards [hF w, hFW w] with x hx hx' h0
  rw [hx] at hx'
  exact mul_left_cancel₀ h0 hx'

variable {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}

/-- **`lem:stage-invariance`(ii) for a term on which the group of its label acts** (Core): if the
state of the term transforms with its fields and its integrand is invariant at almost every field,
and the relic regions of the label are isolated, then the group `𝒢_j` of every stage `j` of a small
and old component acts on the fields of the term by the lifts `ũ` (`Label.IsSmallOld.stageLift`),
with the properties of `CoreTerm.StageGaugeAction`. -/
def StateCovariant.stageGaugeAction (h : a.StateCovariant) (ha : a.IsAEInvariant t.integrand)
    {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X)
    (hℓ : t.label.IsolatedRelics) (j : ℕ) (hj : j < n) : t.StageGaugeAction P X j hj where
  act u := a.fieldAct (hX.stageLift hℓ u)
  measurable_act := by
    have := a.measurable_fieldAct.comp
      (((hX.measurable_stageLift hℓ (hj := hj)).comp measurable_fst).prodMk measurable_snd)
    exact this
  measurePreserving_act u := a.measurePreserving_fieldAct _
  integrand_act u := ha (hX.stageLift hℓ u)
  toBlock_act u x := by
    rw [a.toBlock_fieldAct, Label.IsSmallOld.coe_stageLift, Label.latticeGauge_stageBlockGauge,
      one_smul]
  data_act u x := h.data_fieldAct _ x
  outerVariables_act u x := h.outerVariables_fieldAct _ x
  pendingAct _ := id
  measurable_pendingAct := measurable_snd
  pending_act u x := h.pending_fieldAct _ x

namespace IsRunInvariant

variable {W : t.Field → ℂ} (h : a.IsRunInvariant W) (hℓ : t.label.IsolatedRelics)
  (P : ROperationParams) (S : Finset (Finset (C.pi n t.label.ord_le).Idx))

include h hℓ

/-- **A term with the property which the run keeps is invariant under the groups of its stages**
(Core, `lem:stage-invariance`(ii)), if the relic regions of its label are isolated. -/
theorem isStagesGaugeInvariant : t.IsStagesGaugeInvariant P S :=
  fun _ _ hX _ hm ↦ ⟨h.stateCovariant.stageGaugeAction h.integrand hX hℓ _ hm⟩

/-- **The product of such a term with the factor `W` is invariant under the groups of its stages**
(Core, `lem:stage-invariance`(ii), "for complex measures as well"): the maps of the stages preserve
`W` where the integrand does not vanish (`IsAEInvariant.factor`). -/
theorem isStagesGaugeInvariant_mulIntegrand (hW : Measurable W) :
    (t.mulIntegrand W hW).IsStagesGaugeInvariant P S :=
  CoreTerm.isStagesGaugeInvariant_mulIntegrand hW fun _ _ hX _ hm ↦
    ⟨h.stateCovariant.stageGaugeAction h.integrand hX hℓ _ hm,
      fun _ ↦ h.integrand.factor h.integrand_mul _⟩

end IsRunInvariant

end DensityTerm.ComponentForm.GaugeAction

end WilsonLoop

end CoreLean
