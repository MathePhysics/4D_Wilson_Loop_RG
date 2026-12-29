module

public import CoreLean.WilsonLoop.Core.LocalHaarBlocks
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The blocks of the components of the terms of a run in local form

In every term of a run of the construction, and of the fresh densities `F T ϱ` of its steps, the
block of the Haar distributed data of a component `X` (`DensityTerm.ComponentForm.HaarBlock`) can be
chosen in local form on the bonds of the layers which meet `X`
(`DensityTerm.ComponentForm.HasLocalComponentHaarBlocks`): off the bonds of the block, the data
there are functions of the rest of the block and of the other fields of the term.  The steps and
the operations keep the property (`Core/LocalHaarBlocks.lean`); at the order `0` there are no Haar
distributed bonds.

The stages of the operation of the order `n + 1` (Core, `lem:stage-coordinates`) read the data of
the terms of `F T ϱ_n` on these bonds at fixed values of the fields which they do not integrate.

## Main statements

* `RunData.hasLocalComponentHaarBlocks_freshForm`: the terms of `F T ϱ` have the property if those
  of `ϱ` have it and have local states.
* `RunData.hasLocalComponentHaarBlocks_nextForm`: so have those of `𝐑 F T ϱ`.
* `RunData.hasLocalComponentHaarBlocks_runForm`: the terms of a run have it if the forms of the
  terms of `ϱ₀` have local states.
* `RunData.stateLocal_freshForm`, `RunData.componentLocal_freshForm`: the states of the terms of
  `F T ϱ` are local on the fibres, and component by component if those of `ϱ` are.

## References

* Core, `def:density`(iv), `def:step-operation`, `def:r-operation`, `thm:r-operation`(v),
  `lem:stage-coordinates`; [WL] `thm:densities`, `def:construction`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G) {n : ℕ}

/-- **The terms of `F T ϱ` have blocks in local form** if those of `ϱ` have them in the forms `f`
and these have local states (Core, `def:step-operation`, `lem:stage-coordinates`;
`Density.hasLocalComponentHaarBlocks_stepOptComponentForm`). -/
theorem hasLocalComponentHaarBlocks_freshForm {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} (hs : ∀ i, (f i).StateLocal)
    (hc : ∀ i, (f i).ComponentLocal) (hf : ∀ i, (f i).HasLocalComponentHaarBlocks) (hk : n < C.k)
    (a : ℝ) (i : (𝔇.fresh f hk a).Index) : (𝔇.freshForm f hk a i).HasLocalComponentHaarBlocks :=
  Density.hasLocalComponentHaarBlocks_stepOptComponentForm a _
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i)
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hc i)
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i) i

/-- The state of the terms of `F T ϱ` is local on the fibres (Core, `def:density`(iv)) if that of
the terms of `ϱ` is, in the forms `f`. -/
theorem stateLocal_freshForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hs : ∀ i, (f i).StateLocal) (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    (𝔇.freshForm f hk a i).StateLocal :=
  Density.stateLocal_stepOptComponentForm a _
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i) i

/-- **The state of the terms of `F T ϱ` is local component by component** (Core,
`def:density`(iv)) if those of the terms of `ϱ` are, in the forms `f`. -/
theorem componentLocal_freshForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hc : ∀ i, (f i).ComponentLocal) (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    (𝔇.freshForm f hk a i).ComponentLocal :=
  Density.componentLocal_stepOptComponentForm a _
    (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hc i) i

/-- **The terms of `𝐑 F T ϱ` have blocks in local form** if those of `ϱ` have them and have local
states (Core, `def:r-operation`, `thm:r-operation`(v);
`Density.hasLocalComponentHaarBlocks_rCoreMeanFormOn`). -/
theorem hasLocalComponentHaarBlocks_nextForm {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} (hs : ∀ i, (f i).StateLocal)
    (hc : ∀ i, (f i).ComponentLocal) (hf : ∀ i, (f i).HasLocalComponentHaarBlocks) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.nextForm f hk 𝔥 a p).HasLocalComponentHaarBlocks :=
  Density.hasLocalComponentHaarBlocks_rCoreMeanFormOn (D := 𝔇.nextData f hk 𝔥 a)
    (fun i ↦ 𝔇.hasLocalComponentHaarBlocks_freshForm hs hc hf hk a i.1) p

/-- **The terms of a run have blocks in local form** (Core, `def:density`(iv),
`def:step-operation`, `def:r-operation`, `lem:stage-coordinates`), in the forms which the run
carries, if the forms `f₀` of the terms of `ϱ₀` have local states: at the order `0` there are no
Haar distributed bonds. -/
theorem hasLocalComponentHaarBlocks_runForm {ϱ₀ : Density C G 0}
    {f₀ : ∀ i, (ϱ₀.term i).ComponentForm} (hs : ∀ i, (f₀ i).StateLocal)
    (hc : ∀ i, (f₀ i).ComponentLocal) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      (𝔇.runForm f₀ a n h i).HasLocalComponentHaarBlocks
  | 0, _, _ => hasLocalComponentHaarBlocks_of_ord_eq_zero _
  | n + 1, h, p =>
    𝔇.hasLocalComponentHaarBlocks_nextForm (𝔇.stateLocal_runForm f₀ a hs n _)
      (𝔇.componentLocal_runForm f₀ a hc n _) (hasLocalComponentHaarBlocks_runForm hs hc a n _) h _
      (a n) p

end RunData

end WilsonLoop

end CoreLean
