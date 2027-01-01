module

public import CoreLean.WilsonLoop.Proof.ComparisonGaugeNumbers
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
import CoreLean.WilsonLoop.Proof.RunComparisonNumbers

/-!
# A common block threshold for the comparison gauge — [WL] `app:constants`

## Main statement

`exists_forallWLConstantsBeyond_comparisonGauge` chooses the numbers for
`lem:background-gauge` before the block size. Their lower bound on the block exponent
can be imposed together with the other thresholds of `thm:inductive-step` by
`ForallWLConstantsBeyond.and`.

## Implementation notes

The regime controls `P.e`. The quantifier over the constants of the construction ranges
over all admissible `C`, so we impose the same bound on `C.m` by `WLThresholds.ofBlockExponent`.
Only the bound needs a value away from the log radii. The numbers of the support theorem
and the estimates along the runs come from a single choice at each log radius.

## References

* [WL] `def:construction`, `thm:inductive-step`, `eq:step-radius`, `eq:space-of-step`,
  `lem:background-gauge`, `eq:cauchy-constants`, `prop:new-deviation`, `app:constants`,
  `app:conditions`.
-/

public section

open Filter

open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N}
  [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Choose the numbers of [WL] `lem:background-gauge` and a lower bound for the block exponent
as functions of the log radius (`app:constants`, `app:conditions`). The chosen numbers satisfy
`21 L ≤ R₂` and `2 B₃ a₁ ≤ a₀`. The exponent bound holds eventually for the settings
and, beyond a construction threshold, for every choice of the
constants. For small coupling the blocks fit at all positive orders, the run data meet the
two cutoffs and the radius of `eq:cauchy-constants` satisfies the five tests for
`prop:new-deviation`. On terms without large fields the background pair belongs to the
neighbourhood of `eq:space-of-step` on every set of sites.

As in `PreCouplingConstants.exists_eventually_comparisonGaugeData`, take `cG ≥ 5` for the
operator norm bound `10 R ≤ cF a`. The constant of `eq:complex-curvature` in [WL] can be
enlarged from `cG ≥ 1`. The conclusion is uniform over the chain runs of `def:construction`
at the indicated constants. -/
theorem exists_forallWLConstantsBeyond_comparisonGauge (ε : ℝ) (hε : 0 < ε)
    (hodd : Odd L) (hL : 49 ≤ L) :
    ∃ (e₀ : ℝ → ℕ)
      (Q : ∀ r : ℝ, G.IsLogRadius r → ComparisonGaugeNumbers G.lieInput_of_compactSpace L r),
      (∀ r hr, 0 < (Q r hr).a₁ ∧ (Q r hr).a₁ ≤ ε ∧ 1 ≤ (Q r hr).B₃ ∧
        21 * L ≤ (Q r hr).R₂ ∧ 2 * (Q r hr).B₃ * (Q r hr).a₁ ≤ (Q r hr).a₀) ∧
      (∀ᶠ P in ZeroCouplingSetting.wlRegime G L, e₀ P.r ≤ P.e) ∧
      ForallWLConstantsBeyond G L (fun P _ C eMc O Hc _ ↦
        e₀ P.r ≤ C.m ∧ ∀ cf cF cG β : ℝ, 0 < cf → 0 < cF → 5 ≤ cG →
          ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
            (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
            (z : Z.TermField) (a R : ℝ),
            a = stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
              ((Z.setting.parameterSystem Z.run.x).α₁ z.n) →
            R = min (3 / 4) (cF / (2 * cG)) * a →
            (Q P.r P.isLogRadius).Fits Z.setting.cubeSystem.M z.n ∧
            Z.runData.δ z.n ≤ Z.runData.c.a₁v ∧
            Z.runData.c.minimiser.B₃ * Z.runData.δ z.n ≤ (Q P.r P.isLogRadius).a₀ ∧
            (Q P.r P.isLogRadius).IsCauchyRadius (Q P.r P.isLogRadius).B₃ cF a R ∧
            (z.term.label.NoLargeFields → ∀ X : Finset (Site Z.scales.size),
              PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG X z.backgroundConfig ∈
                stepNbhd G Z.scales β cF z.n a z.backgroundConfig X)) := by
  classical
  choose m R₂ e a₀ a₁ B₃ hm hR₂ ha₁ ha₁ε hB₃ hBa hcut hcap horbit hdata using
    fun (r : ℝ) (hr : G.IsLogRadius r) ↦
      PreCouplingConstants.exists_eventually_comparisonGaugeData hr hodd hL ε hε
  let Q (r : ℝ) (hr : G.IsLogRadius r) : ComparisonGaugeNumbers G.lieInput_of_compactSpace L r :=
    { m := m r hr
      R₂ := R₂ r hr
      a₀ := a₀ r hr
      a₁ := a₁ r hr
      B₃ := B₃ r hr
      orbit := horbit r hr
      cap := hcap r hr
      cutoff_le := hcut r hr
      nonneg := zero_le_one.trans (hB₃ r hr)
      grid := hm r hr
      separation := le_trans (by omega) (hR₂ r hr) }
  let e₀ (r : ℝ) := if hr : G.IsLogRadius r then e r hr else 0
  refine ⟨e₀, Q, fun r hr ↦ ⟨ha₁ r hr, ha₁ε r hr, hB₃ r hr, hR₂ r hr, hBa r hr⟩,
    ZeroCouplingSetting.eventually_le_blockExp (fun σ ↦ e₀ σ.1),
    fun σ ↦ WLThresholds.ofBlockExponent (e₀ σ.1), Eventually.of_forall ?_⟩
  intro P _ C hC eMc O Hc _ _ hadm
  have he : e₀ P.r ≤ C.m := hadm.le_m_of_ofBlockExponent
  refine ⟨he, ?_⟩
  intro cf cF cG β hcf hcF hcG
  simp only [e₀, dite_eq_left P.isLogRadius] at he
  filter_upwards [hdata P.r P.isLogRadius P C eMc O Hc cf cF cG β he hC hcf hcF hcG]
    with γ hγdata hγ Z z a R ha hR
  obtain ⟨hblock, hcollar, hδ, hδa, hpos, hstep, hsmall, hcurv, hcapR, hpair⟩ :=
    hγdata hγ Z z a R ha hR
  refine ⟨⟨hblock, hcollar⟩, hδ, hδa, ?_, hpair⟩
  exact ⟨hpos, hstep, hsmall, hcurv, hcapR⟩

end CoreLean.WilsonLoop
