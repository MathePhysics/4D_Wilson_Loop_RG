module

public import CoreLean.WilsonLoop.Core.StepRegionWeight
public import CoreLean.WilsonLoop.Core.DensityHistories
public import CoreLean.WilsonLoop.Core.TermStepIdentity

/-!
# The regular data of a step
-/


@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}


namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

section withData

variable (V : Data G C.toScales) (F : GField G (C.cellNum n))
  (h : ∀ (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier),
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites V T.ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))

end withData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end HistoryTests.StepIdentitySetting


namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)

end DensityTerm.ComponentForm

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C}

variable {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

variable (t c) in
/-- **The data of a term are regular on the support of each region of the step** (Core, the proof of
`lem:step-term`, "The identity of the step"; the hypothesis of `lem:old-tests` on the data), for a
setting `T` of `thm:step-identity`: at a field `x` of the history set with `χ_n(Ω_n) ≠ 0`, for
every region `Ω_{n+1}` of the step whose weight `HistoryTests.stepRegionWeight` does not vanish at
the block field `V_n` of `x`, the data are regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support
`W(Ω_{n+1})` of the setting.

The weight is the factor of the region in the step identity, in which the integrand is
`Σ_{Ω_{n+1}} χ_n(Ω_n) · stepRegionWeight · Φ`
(`HistoryTests.sum_stepPairWeight_eq_sum_stepRegionWeight`): where it vanishes the region does not
contribute, and nothing is asked of the data. At the orders `n ≥ 1` this follows from the regularity
on `W⁺` (`DataRegular.stepDataRegular`); at the order `0`, where the data `V₀` need not be regular,
from the tests of the step, which are factors of the weight. -/
def StepDataRegular (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 → ∀ Ω : t.label.newRegions hk,
    c.historyTests.stepRegionWeight t.label Ω T.g (t.toBlock x) ≠ 0 →
      IsRegularData c.hr t.label.toDomainSeq (T.W Ω).sites (t.data x)
        (c.historyTests.newDataConstant T.ε)

/-- **Data regular on `W⁺` are regular on the support of each region of the step**, for a setting
whose supports lie in `W⁺` (Core, the proof of `lem:step-term`: "regular with the constant
`δ̄_n ≤ 2 L² (1 + κ_s) ε̂` on the support `W⁺`"). -/
theorem DataRegular.stepDataRegular
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.DataRegular c (c.historyTests.newDataConstant T.ε))
    (hW : ∀ Ω, (T.W Ω).sites ⊆ t.label.supportPlus) : t.StepDataRegular c T :=
  fun x hx hχ Ω _ ↦ (h x hx hχ).mono_set (hW Ω)

/-- **The data of a term of an order `n ≥ 1` whose data have a history are regular on `W⁺` with
the constant `δ̄_n`** (Core, the proof of `lem:step-term`, "The identity of the step", from
`prop:history-regular`(i)): at the fields of the history set the data have a history (for a term
of a density, `IsDensityTerm.hasHistories`), and the datum of the layer `n` is the block field
(`DensityTerm.ComponentForm.StateLocal.data_self`), at which `χ_n(Ω_n)` does not vanish. -/
theorem dataRegular_of_hasHistory {c : OperationConstants C G} {f : t.ComponentForm} (hf : f.StateLocal)
    (hhist : t.HasHistories c) {δ : ℕ → ℝ} (h : c.historyTests.HistoryRegular δ) (hn : 1 ≤ n)
    (hδ : ∀ j ≤ n, δ j ≤ δ n) :
    t.DataRegular c (δ n) := fun x hx hχ ↦
  h.isRegularData hn hδ t.formation (hhist x hx) (by rwa [hf.data_self x])

end CoreTerm


namespace Density

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {S : DensitySpaces N C}

variable {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

end Density

end WilsonLoop

end CoreLean
