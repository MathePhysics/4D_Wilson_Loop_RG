module

public import CoreLean.WilsonLoop.Proof.ComponentActionBound
public import CoreLean.WilsonLoop.Proof.CoreRunRegularValues
public import CoreLean.WilsonLoop.Proof.StoppingRuns

/-!
# The action and the relic terms on a Core run — [WL] `prop:large-field-weight`

The upper bound of [WL] `prop:large-field-weight` replaces the action and the relic terms of a term
of the last density by the factors `𝔗(X)` of its components (Core, the remark after
`def:component-factor`). This file proves the pointwise form of this step on the terms of the Core
runs of a construction, for small `γ`.

## Main statements

* `exists_eventually_weightAt_mul_exp_le_prod_massDensity`: on every term of every order of a Core
  run on any tube setting.
* `exists_eventually_action_le_prod_massDensity`: the case of the last density of the Core runs of
  the stopping runs, with the couplings of that density in the action. This is the premise of
  `StepFrame.Run.hasPointwiseMajorant_of_regular_action` on the action.

## Implementation notes

The data of the terms are regular with the constant `δ̄_n` of Core `prop:history-regular`(i), which
tends to zero with `γ`, while the constants `2a_⋆` of the sets `𝒦_X` and `a^v_1` of `thm:minimiser`
are fixed before `γ`. This is the only use of a small `γ`. The densities of the Core enter as the
terms of the Core run only.

## References

* Core `def:component-factor` and the remark after it, `prop:history-regular`(i), `eq:a-star`.
* [WL] `prop:large-field-weight`, `eq:term-majorant`.
-/

@[expose] public section

open Filter Finset

open scoped ENNReal NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **The action and the relic terms with the densities of the components, on every term of a Core
run** ([WL] the upper bound of `prop:large-field-weight`; Core, the remark after
`def:component-factor`). For small `γ`, at every order `n` of a Core run on any tube setting and at
every field at which the integrand of a term does not vanish, the density of the measure of the term
times `exp(-A(g_n(·)⁻², U_n) + Re 𝖢)` is at most the product over the components `X` of `Z_n` of the
functions under the integrals `𝔗_n(X)` with the constant `2a_⋆`. Of the numbers `p` the proof uses
only `a_⋆`. -/
theorem exists_eventually_weightAt_mul_exp_le_prod_massDensity (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∀ p : FixedNumbers G L,
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasFixedNumbers p) fun w ↦
        ∀ (S : w.PC.TubeSetting) {F : CoreRunNumbers G L} {β₁ βc x} {R : S.HistoryRun G},
          S.IsHistoryCoreRun (w.runFamily.runData S) K F β₁ βc x R →
        ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k) (n : ℕ) (hn : n ≤ S.k)
          (i : (R.density n hn).density.Index) (y : ((R.density n hn).density.term i).Field),
          ((R.density n hn).density.term i).integrand y ≠ 0 →
          (((R.density n hn).form i).weightAt y : ℝ≥0∞) * ENNReal.ofReal (Real.exp
            (-(weightedAction (invCouplingSq (R.density n hn).density.couplings.coupling
                ((R.density n hn).density.term i).action.cutoff n)
                (((R.density n hn).density.term i).backgroundConfig y)).re +
              (((R.density n hn).density.term i).action.relicPart
                ((R.density n hn).density.term i).label (S.cubeSystem.spacing 0) R.Φ.c.hG
                (((R.density n hn).density.term i).backgroundConfig y)
                (((R.density n hn).density.term i).fluct y)
                (((R.density n hn).density.term i).pending y)
                (((R.density n hn).density.term i).boundaryField y)).re)) ≤
          ∏ X : ((R.density n hn).density.term i).label.largeComponents,
            ((R.density n hn).density.term i).massDensity R.Φ.c R.Φ.Sp ((R.density n hn).form i)
              heM₁ (2 * (R.op n).aStar) R.Φ.s.g X y ((((R.density n hn).form i).split y).2 X) := by
  refine .of_forall fun P T C eMc O Hc K _ p ↦ ⟨.const 1 one_pos, ?_⟩
  have hp : 0 < 2 * p.aStar := by linarith only [p.aStar_pos]
  filter_upwards [C.eventually_cascadeThreshold_ref ((eventually_le_nhds P.K.a₁v_pos).and
    (eventually_le_nhds hp))] with γ hδ w hw _ hwp S F β₁ βc x R hR heM₁ n hn i y hy
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  specialize hδ hγ
  rw [← hPC] at hδ
  -- The numbers of the frame are those of the construction.
  have hh := hR.hasNumbersOf.historyNumbers_eq
  have hpre := (w.hasPreCouplingNumbers S).toHasPreCouplingNumbers.of_historyNumbers_eq hh
    hR.hasNumbersOf.minimiser_eq
  have hK := MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr R.Φ.c.hG)
    hpre.minimiser_eq P.isMinimalOrbit R.Φ.c.hr
  have ha : (R.op n).aStar = p.aStar := by rw [hR.op_eq]; exact (hwp S).aStar_eq n
  -- The term of the run and its data.
  have hD := R.isConstructed n hn
  have ht := hD.isStepDensity.isDensity.term i
  have hreg := fun h1 : 1 ≤ n ↦
    w.dataRegular_of_historyNumbers_eq hh (hD.stateLocal i) ht.hasHistories h1
  obtain ⟨hx, -, hχ⟩ := ht.integrand_ne_zero_iff.1 hy
  have hg : invCouplingSq (R.density n hn).density.couplings.coupling
      ((R.density n hn).density.term i).action.cutoff n =
      invCouplingSq R.Φ.s.g ((R.density n hn).density.term i).action.cutoff n :=
    funext (invCouplingSq_congr (fun j hj ↦ hD.isStepDensity.coupling_eq j (hj.trans hn)) _)
  rw [hg, ha]
  exact ht.weightAt_mul_exp_le_prod_massDensity (hD.isStepDensity.axial i) hK _ heM₁
    (fun h1 ↦ (hreg h1).mono (hδ S n).2)
    (fun h1 ↦ (hreg h1).mono ((hδ S n).1.trans_eq hpre.a₁v_eq.symm)) _ hx hχ

/-- **The action and the relic terms with the densities of the components, on the last density of
the Core runs of the stopping runs** ([WL] the upper bound of `prop:large-field-weight`,
`eq:term-majorant`; Core, the remark after `def:component-factor`): the case `n = K'` of
`exists_eventually_weightAt_mul_exp_le_prod_massDensity`, in the form of the premise on the action
of `StepFrame.Run.hasPointwiseMajorant_of_regular_action`. -/
theorem exists_eventually_action_le_prod_massDensity (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∀ p : FixedNumbers G L,
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p) fun w ↦
        w.ForallStoppingRuns fun S _ _ x _ _ ↦ ∀ R : S.HistoryRun G, w.IsCoreRun K p.core S x R →
          ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
            (i : R.run.last.density.Index) (y : (R.run.last.density.term i).Field),
            (R.run.last.density.term i).integrand y ≠ 0 →
            ((R.run.last.form i).weightAt y : ℝ≥0∞) * ENNReal.ofReal (Real.exp
              (-(weightedAction (invCouplingSq R.run.last.density.couplings.coupling
                  (R.run.last.density.term i).action.cutoff S.k)
                  ((R.run.last.density.term i).backgroundConfig y)).re +
                ((R.run.last.density.term i).action.relicPart (R.run.last.density.term i).label
                  (S.cubeSystem.spacing 0) R.Φ.c.hG
                  ((R.run.last.density.term i).backgroundConfig y)
                  ((R.run.last.density.term i).fluct y) ((R.run.last.density.term i).pending y)
                  ((R.run.last.density.term i).boundaryField y)).re)) ≤
            ∏ X : (R.run.last.density.term i).label.largeComponents,
              (R.run.last.density.term i).massDensity R.Φ.c R.Φ.Sp (R.run.last.form i) heM₁
                (2 * (R.op S.k).aStar) R.Φ.s.g X y (((R.run.last.form i).split y).2 X) :=
  (exists_eventually_weightAt_mul_exp_le_prod_massDensity G L).mono
    fun _ _ _ _ _ _ _ _ h p ↦ ((h p).mono_left fun _ hw ↦ hw.2).mono fun _ _ h ↦
      .of_forall fun S _ _ _ _ _ _ hR heM₁ ↦ h S hR heM₁ S.k le_rfl

end CoreLean.WilsonLoop

end

end
