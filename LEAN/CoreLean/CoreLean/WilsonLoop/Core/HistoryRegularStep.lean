module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.FirstStepRegular
public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.LayerRegularData
public import CoreLean.WilsonLoop.Core.OldTestsNewData
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# The data of a step are regular in the layers — `prop:history-regular`(i), the steps

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves `prop:history-regular`(i), that data
with a history are regular in the layers (`IsLayerRegularData`), by an induction on the formation of
the label.  This file has the case of a step: the paragraphs "The top layer", "The first step" and
"A step from an order `n ≥ 1`" of the proof, as far as they concern the data.

Let a step form the label of the order `n + 1` from a label of the order `n`, and let `V_n` be the
gauge field of `def:history`(ii).  The plaquettes of the data of the layer `n + 1` are plaquettes of
`M(V_n)` with a corner in `Ω_{n+1}`, where the plaquette tests of the step do not vanish; the test
of the cube of the corner bounds them by `2(1 + κ_s) ε_{n+1}`.  The plaquettes of a layer `j ≤ n`
are plaquettes of the same layer of the old label, with `V_n` on the layer `n`: for `n ≥ 1` the
hypothesis of the induction bounds them, and for `n = 0` the test `f_□(V₀) ≤ ε₀` of
`lem:old-tests`(i), since `W⁺ ⊆ Ω₁^∼`.

## Main statements

* `CoreLean.WilsonLoop.Label.isLayerRegularData_step`: the case of a step.

## Implementation notes

The Core reads the bound of the new top layer from `χ_{n+1}(Ω_{n+1})`, "the factors of the test (i)
of the cubes of `Ω_{n+1}` being those of `χ_{n+1}(Ω_{n+1})`".  We read it from the tests of the step
themselves, which `def:history`(ii)(c) records on `Ω_{n+1}^{∼2}`; so the case of a step does not ask
that the test function of the new label does not vanish.

## References

* Core, `prop:history-regular`(i) and its proof, `def:history`(ii), `lem:old-tests`(i),
  `def:regular-data`, `prop:regular-averages`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **A step keeps the data regular in the layers** (Core, the proof of `prop:history-regular`(i),
"The first step" and "A step from an order `n ≥ 1`").  Let the label of the order `n + 1` be formed
from `ℓ` by the choice `σ`, and let `V` be data of it which on the bonds of its layers are the data
after the step with a gauge field `V_n` (`Data.afterStep`) at which the tests of the step pass.  If
the data of `ℓ` with `V_n` on the layer `n` are regular in the layers with the numbers `δ_j`, asked
for `n ≥ 1` only, then so are the data `V`, provided `2(1 + κ_s) ε_{n+1} ≤ δ_{n+1}` for the new
layer, and `ε₀ ≤ δ₀` for the first step. -/
theorem Label.isLayerRegularData_step {H : HistoryTests C G} {O : OldTestsConstants}
    (hP : H.cubeTest.ParameterBounds) (hO : O.PlaquetteTestsHold H) (hnum : H.OldTestsNumbers O n)
    {δ : ℕ → ℝ} (hδ : 2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) ≤ δ (n + 1))
    (hδ₀ : n = 0 → (H.ε 0).toReal ≤ δ 0)
    {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} (hLR : 27 < 8 * C.L * C.R (n + 1))
    {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    (hV : (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq univ V)
    (hσ : H.StepTestsPass ℓ σ Vn)
    (hold : 1 ≤ n → IsLayerRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus
      (Function.update V n Vn) δ) :
    IsLayerRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus V δ := by
  have hR := hnum.fifty_le_R
  have hsupp := supportPlus_step_subset_stepSupport ℓ (hLR := hLR) (hR.trans' (by norm_num)) σ
  rw [← hV.isLayerRegularData_iff_of_univ C.two_mul_L_le_mul_pow_eM, toDomainSeq_step]
  refine isLayerRegularData_stepSeq_afterStep σ.region ?_ fun p hp _ ↦
    (H.plaqDev_stepAverage_le_of_mem_layerPlaquettes hP.M₁_le hP.eMc_le_eM₂
      (hR.trans' (by norm_num)) hnum.κs_pos hnum.ε_succ_ne_zero hnum.ε_succ_ne_top
      (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩) σ.region hσ.plaquetteTestProduct_ne_zero hp).trans hδ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the first step: the tests of `V₀`
    rw [ℓ.stepSupport_zero] at hsupp
    refine ((hO.isRegularData_zero_of_le hnum (V := Function.update V 0 Vn)
      (by rwa [Function.update_self]) (ENNReal.ofReal_toReal hnum.ε_ne_top).ge).mono_set
        hsupp).isLayerRegularData fun j _ hΩ ↦ ?_
    obtain rfl : j = 0 := Nat.eq_zero_of_not_pos fun hj ↦ hΩ.ne_empty (ℓ.Ω_of_lt j hj)
    exact hδ₀ rfl
  · -- a step from an order `n ≥ 1`: the plaquettes of the old label
    rw [ℓ.stepSupport_of_one_le hn] at hsupp
    exact (hold hn).mono_set hsupp

end WilsonLoop

end CoreLean
