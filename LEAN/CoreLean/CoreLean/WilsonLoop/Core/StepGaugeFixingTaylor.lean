module

public import CoreLean.WilsonLoop.Core.StepActionChangeAnalytic

/-!
# The gauge fixing of a step to the second order

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the gauge fixing `A ↦ 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` of the moved field
(`DomainSeq.stepGaugeFixing`) vanishes at `A = 0`, where the transports of `V^{(n)}` are `id`
(`U_{n+1}` being in the axial gauge), and is nonnegative: `A = 0` is a minimum, so that the
derivative vanishes there.  Its part of the second order is the gauge-fixing form `𝐆^{(2)}` of the
unit lattice at `C A` (the remark after `def:unit-form`): with
`Z = (1/i) log (e^{iB}V^{(n)})(y, x) = B̃(y, x) + O(B²)`, an element of `𝔤`,
`1 - Re tr e^{iZ} = ½ tr Z² + O(Z³)`, and `B = B'(A) = C A + O(A²)`.

## Main statements

* `DomainSeq.IsSmallStepData.contDiffAt_stepGaugeFixing`: the gauge fixing is of class `C²` at
  `0`, for the mean rule.
* `DomainSeq.IsSmallStepData.fderiv_stepGaugeFixing_zero`: its derivative at `0` vanishes.
* `DomainSeq.IsSmallStepData.fderiv_fderiv_stepGaugeFixing_zero` (stated, not proved): its second
  derivative at `0` on the diagonal is `𝐆^{(2)}(C A)`.

## References

* Core, `def:unit-form`(i) and the remark after it, `eq:unit-gauge-fixing`,
  `eq:gauge-fixing-function`, `def:group-mean`, `lem:group-mean`, `lem:remainder-local`(i).
-/

@[expose] public section

open Finset Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {ε₁ : ℝ}

/-- **`A = 0` is a minimum of the gauge fixing** of a step with small data, for every rule and
every `g`: `𝐆 ≥ 0` (`stepGaugeFixing_nonneg`) vanishes at `0` (`IsStepSetting.stepGaugeFixing_zero`,
the transports of `V^{(n)}` being `id`). -/
theorem IsSmallStepData.isMinOn_stepGaugeFixing
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    IsMinOn (D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g) Set.univ 0 := fun A _ ↦ by
  rw [Set.mem_ofPred_eq, h.isStepSetting.stepGaugeFixing_zero h.L_le h.le_a₁v
    h.isStepCoordinateSetting]
  exact stepGaugeFixing_nonneg _ _ _ _ _ _ _ _ _ _ _

/-- **The gauge fixing is of class `C²` at `0`**, for a step with small data and the mean rule
(`IsSmallStepData.analyticAt_stepGaugeFixing`). -/
theorem IsSmallStepData.contDiffAt_stepGaugeFixing
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    ContDiffAt ℝ 2 (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 :=
  (h.analyticAt_stepGaugeFixing g).contDiffAt

/-- **The derivative of the gauge fixing at `0` vanishes** (Core, the remark after
`def:unit-form`: "the term `-re tr iZ` of the first order vanishing"), for a step with small data
and the mean rule: `0` is a minimum (`IsSmallStepData.isMinOn_stepGaugeFixing`) of a
differentiable function. -/
theorem IsSmallStepData.fderiv_stepGaugeFixing_zero
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    fderiv ℝ (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 = 0 :=
  ((h.isMinOn_stepGaugeFixing g).isLocalMin Filter.univ_mem).fderiv_eq_zero

/-- **The part of the second order of the gauge fixing is `𝐆^{(2)}(C A)`** (Core, the remark
after `def:unit-form`: `𝐆(Γ_{n+1}, e^{iB}V^{(n)}) = ½ 𝐆^{(2)}(B) + O(B³)` for real `B`, with
`B = B'(A) = C A + O(A²)`, `eq:fluctuation-coordinates`): for a step with small data and the mean
rule, `D²𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})(0)(A, A) = Re 𝐆^{(2)}(C A)` for every real `A`, the form
`𝐆^{(2)}` (`unitGaugeForm`) and the projection `C` being those of the data of the step at the
background (`stepBackgroundData`).

The Core's computation: at the background the transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, are `id`;
`Z = (1/i) log (e^{iB}V^{(n)})(y, x) = B̃(y, x) + O(B²)` lies in `𝔤`, so that `tr Z` is real and
`1 - Re tr e^{iZ} = ½ tr Z² + O(Z³)`.  Here the transports of the mean rule are the means
`unitTransport` of `def:group-mean`(ii) near the background
(`eventually_mean_transport_eq_meanTrans`), and the points `z ≠ y` of the blocks `B¹(y)`,
`y ∈ Γ_{n+1}` (`Scales.offCentrePoints`), are the pairs `(y, x)` of `eq:unit-gauge-fixing`.

The conventions of `stepGaugeFixing` and of `unitGaugeForm` agree, for three reasons:
* the sites: `stepGaugeFixing` sums over the points of `Ω_{n+1}`, `unitGaugeForm` over the layer
  `n + 1` (`gaugeSites`, `D.layer (n + 1)`), and `Ω_{n+2} = ∅` in a step
  (`IsStepSetting.Ω_eq_empty`);
* the centres: the centre of the block of order one of a point `z` is the point `L y`, `y` its
  parent, cast to `T^{(n)}` (`Scales.blockCentre_eq_cast_scaleSite`), the centre of
  `unitTransport`;
* the blocks: the mean transports run over the offsets `Pts((L - 1)/2)`, `unitTransport` over
  `Pts(L/2)`, equal for odd `L` (`Scales.odd_L`).
The holomorphy of the transports at the background comes from the margin of the mean domain of the
step (the exponents at most `ϱ_m/2`), not from the open ball of `HasBlockMeanTransports`. -/
theorem IsSmallStepData.fderiv_fderiv_stepGaugeFixing_zero
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁)
    (A : D.StepFluct hG n hn) :
    fderiv ℝ (fderiv ℝ
        (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1)) 0 A A =
      (unitGaugeForm S.L
        (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).config
        (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).gaugeSites
        ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).proj
          (lieForm hG _ A))
        ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).proj
          (lieForm hG _ A))).re := by
  sorry

end DomainSeq

end CoreLean.WilsonLoop
