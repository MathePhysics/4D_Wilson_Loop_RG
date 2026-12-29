module

public import CoreLean.WilsonLoop.Core.LocalHaarBlocks
public import CoreLean.WilsonLoop.Core.StepHaarBlockRest

/-!
# Blocks in local form whose rests are of finite measure on the support of the integrand

The integral of a small and old component in the coordinates of the stages (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v), `lem:stage-coordinates`(iii)) reads
the data of a block of the component in local form on the layers which meet it
(`DensityTerm.ComponentForm.HasLocalComponentHaarBlocks`), and is with respect to a finite measure
because on the support of the integrand the rests of the block lie in a set of finite measure
(`HaarBlock.IsRestFiniteOn`): the outer variables `A'_j` of the steps, the coordinates of the rests
with the Lebesgue measure, lie in the balls `g_j ‖A'_j(b)‖ < 1/64` there.

This file names the two properties together
(`DensityTerm.ComponentForm.HasRestFiniteComponentHaarBlocks`) and proves that the steps keep them
for a positive coupling; at the order `0` there are no components.

## Main definitions

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HasRestFiniteComponentHaarBlocks`: every component
  has a block on its Haar distributed bonds in local form on the layers which meet it, whose rests
  lie in a set of finite measure on the support of the integrand.

## Main statements

* `CoreTerm.hasRestFiniteComponentHaarBlocks_newStepTermComponentForm`,
  `Density.hasRestFiniteComponentHaarBlocks_stepOptComponentForm`: the steps keep the property, for
  forms with local states and positive couplings `g_n` (Core, `def:step-operation`).

## References

* Core, `def:density`(iv), `def:step-operation`, `lem:step-term`, `thm:r-operation`(v),
  `lem:stage-coordinates`.
-/

@[expose] public section

open Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The Haar distributed data of the components in local form, with rests of finite measure on
the support of the integrand** (Core, `def:density`(iv), `def:step-operation`,
`lem:stage-coordinates`, `thm:r-operation`(v)): every component `X` of `Z_n` has a block on its Haar
distributed bonds in local form on the bonds of the layers which meet `X`
(`HasLocalComponentHaarBlocks`), whose rests at the fields where the integrand does not vanish lie
in a measurable set of finite measure (`HaarBlock.IsRestFiniteOn`). -/
def HasRestFiniteComponentHaarBlocks : Prop :=
  ∀ X : t.label.largeComponents,
    ∃ B : f.HaarBlock X (t.label.componentHaarBonds X.1) (fun k ↦ k.1),
      B.IsLocalOn (t.label.componentLayerBonds X.1) ∧ B.IsRestFiniteOn (support t.integrand)

variable {f}

/-- Blocks with rests of finite measure on the support are in particular blocks in local form. -/
theorem HasRestFiniteComponentHaarBlocks.hasLocalComponentHaarBlocks
    (h : f.HasRestFiniteComponentHaarBlocks) : f.HasLocalComponentHaarBlocks :=
  fun X ↦ let ⟨B, hB, _⟩ := h X; ⟨B, hB⟩

/-- **A further factor in the integrand keeps the property**: the support of the integrand
shrinks, and neither the fields nor the blocks change. -/
theorem HasRestFiniteComponentHaarBlocks.mulIntegrand (h : f.HasRestFiniteComponentHaarBlocks)
    (W : t.Field → ℂ) (hW : Measurable W) :
    (f.mulIntegrand W hW).HasRestFiniteComponentHaarBlocks := fun X ↦
  let ⟨B, hBl, hBr⟩ := h X
  ⟨B.mulIntegrand W hW, hBl.mulIntegrand W hW, (hBr.mulIntegrand W hW).mono fun _ hx ↦
    left_ne_zero_of_mul (b := W _) hx⟩

/-- **At the order `0` there are no components.** -/
theorem hasRestFiniteComponentHaarBlocks_of_ord_eq_zero {t : CoreTerm C G 0}
    (f : t.ComponentForm) : f.HasRestFiniteComponentHaarBlocks := fun X ↦
  have : IsEmpty t.label.largeComponents :=
    Finset.isEmpty_coe_sort.2 (Label.largeComponents_eq_empty_of_Z_eq_empty t.label.Z_zero)
  isEmptyElim X

end DensityTerm.ComponentForm

/-! ### The steps -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ) (hT : T.HasReferenceFamilies)
  (t' : ENNReal)

/-- **The new term of a step keeps the property** (Core, `def:step-operation`), for a form whose
state is local and a positive coupling `g_n`: the blocks of the step are in local form
(`isLocalOn_stepComponentHaarBlock`) and have rests of finite measure on the support of the new
integrand (`isRestFiniteOn_newStepComponentHaarBlock`). -/
theorem hasRestFiniteComponentHaarBlocks_newStepTermComponentForm (hs : f.StateLocal)
    (hc : f.ComponentLocal) (hg : 0 < T.g) (h : f.HasRestFiniteComponentHaarBlocks) :
    (t.newStepTermComponentForm c f T hΛ hT t').HasRestFiniteComponentHaarBlocks := fun X ↦ by
  choose B hBl hBr using h
  exact ⟨_, t.isLocalOn_stepComponentHaarBlock hΛ hT _ _ _ _ hs hc B hBl X,
    t.isRestFiniteOn_newStepComponentHaarBlock hΛ hT t' hg B hBr X⟩

end CoreTerm

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The step keeps the property** for the terms of a density whose forms in the step data have
it and have local states, at positive couplings of the settings
(`CoreTerm.hasRestFiniteComponentHaarBlocks_newStepTermComponentForm`). -/
theorem hasRestFiniteComponentHaarBlocks_stepComponentForm (σ : ϱ.StepData c hk)
    (hs : ∀ i, (σ.componentForm i).StateLocal) (hc : ∀ i, (σ.componentForm i).ComponentLocal)
    (hg : ∀ i, 0 < (σ.setting i).g)
    (h : ∀ i, (σ.componentForm i).HasRestFiniteComponentHaarBlocks) (p : (ϱ.step σ).Index) :
    (stepComponentForm σ p).HasRestFiniteComponentHaarBlocks :=
  (ϱ.term p.1).hasRestFiniteComponentHaarBlocks_newStepTermComponentForm p.2.newΛ_choice.le
    (σ.hasReferenceFamilies p.1) _ (hs p.1) (hc p.1) (hg p.1) (h p.1)

/-- **The terms of `F T ϱ` keep the property** if the forms of the step data have it and have
local states, at positive couplings of the settings; the factor `F` changes neither the fields nor
the blocks, and shrinks the support of the integrand. -/
theorem hasRestFiniteComponentHaarBlocks_stepOptComponentForm (a : ℝ)
    (σ : Option (ϱ.StepData c hk)) (hs : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).StateLocal)
    (hc : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ComponentLocal)
    (hg : ∀ τ ∈ σ, ∀ i, 0 < (τ.setting i).g)
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).HasRestFiniteComponentHaarBlocks)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    (stepOptComponentForm a σ i).HasRestFiniteComponentHaarBlocks :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).HasRestFiniteComponentHaarBlocks)
    (fun τ hτ i ↦ (hasRestFiniteComponentHaarBlocks_stepComponentForm τ (hs τ hτ) (hc τ hτ)
      (hg τ hτ) (h τ hτ) i).mulIntegrand _
        (CoreTerm.measurable_historyFactor _ a)) i

end Density

end WilsonLoop

end CoreLean
