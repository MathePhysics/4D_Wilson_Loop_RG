module

public import CoreLean.WilsonLoop.Core.RHaarBlockRest
public import CoreLean.WilsonLoop.Proof.RunLocalHaarBlocks

/-!
# The blocks of the terms of a run, with rests of finite measure on the support of the integrand

In every term of a run of the construction, and of the fresh densities `F T ϱ` of its steps, the
block of the Haar distributed data of a component can be chosen in local form on the bonds of the
layers which meet it, with rests which lie in a measurable set of finite measure at the fields where
the integrand does not vanish (`DensityTerm.ComponentForm.HasRestFiniteComponentHaarBlocks`), as
long as the couplings of the run are positive.  The steps put the outer variables `A'_j` into the
rests, with the Lebesgue measure, and the integrand of a term of a step vanishes unless
`g_j ‖A'_j(b)‖ < 1/64` (`Core/StepHaarBlockRest.lean`); the operations keep the property
(`Core/RHaarBlockRest.lean`); at the order `0` there are no Haar distributed bonds.

## Main statements

* `RunData.hasRestFiniteComponentHaarBlocks_freshForm`: the terms of `F T ϱ` have the property if
  those of `ϱ` have it and have local states, and `g_n > 0`.
* `RunData.hasRestFiniteComponentHaarBlocks_nextForm`: so have those of `𝐑 F T ϱ`.
* `RunData.hasRestFiniteComponentHaarBlocks_runForm`: the terms of a run have it if the forms of
  the terms of `ϱ₀` have local states and the couplings `g_j` of the earlier orders are positive.

## References

* Core, `def:density`(iv), `def:step-operation`, `lem:step-term`, `def:r-operation`, `lem:r-term`,
  `thm:r-operation`(v), `lem:stage-coordinates`; [WL] `thm:densities`, `def:construction`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G) {n : ℕ}

omit [NeZero N] in
/-- Recording the fields of Core `lem:step-term` preserves the Haar coordinates and
the finite measure of the rests on the support in `lem:stage-coordinates`. -/
private theorem hasRestFiniteComponentHaarBlocks_withFluct {t : CoreTerm C G n}
    {f : t.ComponentForm} {A : t.Field → ScaleForms N C.size}
    (h : f.HasRestFiniteComponentHaarBlocks) (hA : Measurable A) :
    HasRestFiniteComponentHaarBlocks (t := t.withFluct A hA) f := by
  intro X
  obtain ⟨B, hB, hfin⟩ := h X
  exact ⟨⟨B.factor, B.data_eq⟩, hB, hfin⟩

/-- **The terms of `F T ϱ` have blocks in local form with rests of finite measure on the support of
the integrand** if those of `ϱ` have them in the forms `f`, these have local states, and the
coupling `g_n` of `ϱ` is positive (Core, `def:step-operation`, `lem:step-term`;
`Density.hasRestFiniteComponentHaarBlocks_stepOptComponentForm`): the settings of the steps of the
construction have the coupling `g_n`. -/
theorem hasRestFiniteComponentHaarBlocks_freshForm {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} (hs : ∀ i, (f i).StateLocal)
    (hc : ∀ i, (f i).ComponentLocal) (hg : 0 < ϱ.couplings.coupling n)
    (hf : ∀ i, (f i).HasRestFiniteComponentHaarBlocks) (hk : n < C.k) (a : ℝ)
    (i : (𝔇.fresh f hk a).Index) : (𝔇.freshForm f hk a i).HasRestFiniteComponentHaarBlocks :=
  hasRestFiniteComponentHaarBlocks_withFluct
    (Density.hasRestFiniteComponentHaarBlocks_stepOptComponentForm a (𝔇.stepData f hk)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hs i)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hc i)
      (fun _ hσ i ↦ (𝔇.isConstruction_of_mem_stepData hσ).2.2.coupling_eq i ▸ hg)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i) i)
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

/-- **The terms of `𝐑 F T ϱ` have blocks in local form with rests of finite measure on the support
of the integrand** if those of `ϱ` have them, have local states, and `g_n > 0` (Core,
`def:r-operation`, `thm:r-operation`(v);
`Density.hasRestFiniteComponentHaarBlocks_rCoreMeanFormOn`). -/
theorem hasRestFiniteComponentHaarBlocks_nextForm {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} (hs : ∀ i, (f i).StateLocal)
    (hc : ∀ i, (f i).ComponentLocal) (hg : 0 < ϱ.couplings.coupling n)
    (hf : ∀ i, (f i).HasRestFiniteComponentHaarBlocks) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le)
    (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.nextForm f hk 𝔥 a p).HasRestFiniteComponentHaarBlocks :=
  hasRestFiniteComponentHaarBlocks_withFluct
    (Density.hasRestFiniteComponentHaarBlocks_rCoreMeanFormOn (D := 𝔇.nextData f hk 𝔥 a)
      (hL := 𝔇.hL) (𝔫 := 𝔇.c.stageNumbers ϱ.couplings.coupling) (s := 𝔇.s)
      (c := 𝔇.c) (𝔱 := 𝔇.c.𝔱)
      (fun i ↦ 𝔇.hasRestFiniteComponentHaarBlocks_freshForm hs hc hg hf hk a i.1) p)
    ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _))

variable {ϱ₀ : Density C G 0} {f₀ : ∀ i, (ϱ₀.term i).ComponentForm}

/-- **The terms of a run have blocks in local form with rests of finite measure on the support of
the integrand** (Core, `def:density`(iv), `def:step-operation`, `def:r-operation`,
`lem:stage-coordinates`), in the forms which the run carries, if the forms `f₀` of the terms of
`ϱ₀` have local states and the couplings `g_j`, `j < n`, of the steps so far are positive: at the
order `0` there are no Haar distributed bonds. -/
theorem hasRestFiniteComponentHaarBlocks_runForm (hs : ∀ i, (f₀ i).StateLocal)
    (hc : ∀ i, (f₀ i).ComponentLocal) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (h : n ≤ C.k), (∀ j < n, 0 < ϱ₀.couplings.coupling j) →
      ∀ i : (𝔇.run f₀ a n h).Index, (𝔇.runForm f₀ a n h i).HasRestFiniteComponentHaarBlocks
  | 0, _, _, _ => hasRestFiniteComponentHaarBlocks_of_ord_eq_zero _
  | n + 1, h, hg, p =>
    𝔇.hasRestFiniteComponentHaarBlocks_nextForm (𝔇.stateLocal_runForm f₀ a hs n _)
      (𝔇.componentLocal_runForm f₀ a hc n _)
      ((𝔇.couplings_run f₀ a n _).symm ▸ hg n n.lt_succ_self)
      (hasRestFiniteComponentHaarBlocks_runForm hs hc a n _ fun j hj ↦
        hg j (hj.trans n.lt_succ_self))
      h _ (a n) p

end RunData

end WilsonLoop

end CoreLean
