module

public import CoreLean.WilsonLoop.Core.ComponentHaarBlocks
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The Haar distributed data of the components of the terms of a run

In every term of a run of the construction, and of the fresh densities `F T ϱ` of its steps, the
data on the Haar distributed bonds of a component `X` of the region of large fields
(`Label.componentHaarBonds`) are Haar distributed variables of the measure `τ_X` of the form which
the run carries (`DensityTerm.ComponentForm.HasComponentHaarBlocks`).  At the order `0` there are
no such bonds; the steps put the Haar measure of `V^{out}_n` into the components which its bonds
meet, and the operations keep the measures of the components which they do not treat.

The stages of the operation of the order `n + 1` integrate the data `V_j` on the bonds of `𝖻(D_j)`
with an end in `Ω_j` against the Haar measure (Core, `lem:stage-coordinates`(iii)); these bonds are
Haar distributed bonds of the treated component in the terms of `F T ϱ_n`.

## Main statements

* `RunData.hasComponentHaarBlocks_freshForm`: the terms of `F T ϱ` have the property if those of
  `ϱ` have it.
* `RunData.hasComponentHaarBlocks_nextForm`: so have those of `𝐑 F T ϱ`.
* `RunData.hasComponentHaarBlocks_runForm`: the terms of a run have it, whatever the forms of the
  terms of `ϱ₀`.

## References

* Core, `def:density`(iv), `def:step-operation`, the proof of `lem:step-term`, `def:r-operation`,
  `thm:r-operation`(v), `lem:stage-coordinates`(iii); [WL] `thm:densities`, `def:construction`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G) {n : ℕ}

/-- **The terms of `F T ϱ` have the Haar distributed data of their components** if those of `ϱ`
have them in the forms `f` (Core, `def:step-operation`; the product form read in the proof of
`lem:step-term`): the step data of the run carry these forms. -/
theorem hasComponentHaarBlocks_freshForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).HasComponentHaarBlocks) (hk : n < C.k) (a : ℝ)
    (i : (𝔇.fresh f hk a).Index) : (𝔇.freshForm f hk a i).HasComponentHaarBlocks :=
  Density.hasComponentHaarBlocks_stepOptComponentForm a _
    (fun _ hσ i ↦ by
      rw [(𝔇.isConstruction_of_mem_stepData hσ).2.2.componentForm_eq i]
      exact hf i) i

/-- **The terms of `𝐑 F T ϱ` have the Haar distributed data of their components** if those of `ϱ`
have them (Core, `def:r-operation`, `thm:r-operation`(v)). -/
theorem hasComponentHaarBlocks_nextForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hf : ∀ i, (f i).HasComponentHaarBlocks) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : (𝔇.nextForm f hk 𝔥 a p).HasComponentHaarBlocks :=
  Density.hasComponentHaarBlocks_rCoreMeanFormOn (D := 𝔇.nextData f hk 𝔥 a)
    (fun i ↦ 𝔇.hasComponentHaarBlocks_freshForm hf hk a i.1) p

/-- **The terms of a run have the Haar distributed data of their components** (Core,
`def:density`(iv), `def:step-operation`, `def:r-operation`), in the forms which the run carries,
whatever the forms `f₀` of the terms of `ϱ₀`: at the order `0` there are no Haar distributed
bonds. -/
theorem hasComponentHaarBlocks_runForm {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (a : ℕ → ℝ) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      (𝔇.runForm f₀ a n h i).HasComponentHaarBlocks
  | 0, _, _ => hasComponentHaarBlocks_of_ord_eq_zero _
  | n + 1, h, p =>
    𝔇.hasComponentHaarBlocks_nextForm (hasComponentHaarBlocks_runForm f₀ a n _) h _ (a n) p

end RunData

end WilsonLoop

end CoreLean
