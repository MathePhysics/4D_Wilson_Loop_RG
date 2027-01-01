module

public import CoreLean.WilsonLoop.Proof.RunCauchyRadius
public import CoreLean.WilsonLoop.Proof.WordProductionDomain

/-!
# The step radius and the moved word at small coupling

For the expansion of a word on a term without large-field regions, the radius of the step
must be small enough for Core space stability and large enough to accommodate the move.

## Main statements

* `PreCouplingConstants.eventually_stepRadius_le_and_expansionConditionAt` gives both bounds
  at one choice of small coupling, uniformly in the run, ensemble and order.
* `PreCouplingConstants.eventually_mapsToProductionNbhds_of_shift` puts the moved pairs in
  the production neighbourhoods of every member of the word, given the small real
  representative and the shift estimates. The same coupling threshold works for all
  lattice sizes of the fluctuation field and all index types of the parameters and loops.

## Implementation notes

The ensemble drops out of the step radius by `ParameterConstants.TubeSetting.runBounds_stepRadius`.
The reserve in the expansion inequality is `wlCascadeBeta = 3/80`. The Hölder exponent of the
shift is the exponent `βd` of the spaces of pairs.

## References

[WL] `eq:step-radius`, `eq:space-of-step`, `eq:production-space`, `eq:expansion-condition`,
`lem:word-expansion`, `lem:space-inclusion`(i). Core `prop:space-stability`(i).
-/

@[expose] public section

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.PreCouplingConstants

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
  (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
  (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
  {Λ : ℝ} (c₀ : DressedLoopConstants Λ) (CH r : ℝ)

/-- **Both radius bounds for the word expansion at small coupling** ([WL] `eq:step-radius`,
`eq:expansion-condition`). With `c₀`, `CH` and `r` fixed before the coupling, the upper bound
`𝖺_k ≤ C₁₃` of Core `prop:space-stability` and the expansion inequality with `β = 3/80` hold
for all orders of every run and every ensemble. At orders `k ≤ Z.k` the latter gives the
half-radius bound for the move. For fixed class constants `c₀` the threshold on `g` is uniform in
the ensemble and in the other constants of the run, which may depend on the ensemble
([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem eventually_stepRadius_le_and_expansionConditionAt
    (hC : C.toConstructionExponents.IsStageZero) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀) (k : ℕ),
      (Z.setting.runBounds c Z.run.x E k).stepRadius ≤ spaceStabilityC13 N ∧
      Z.ExpansionConditionAt wlCascadeBeta c.toDressedLoopConstants (spaceStabilityC22 N) CH r k ∧
      (k ≤ Z.k → spaceStabilityC22 N / c.cF * Z.localisedFieldBound CH r k ≤
        (Z.setting.runBounds c Z.run.x E k).stepRadius / 2) := by
  filter_upwards [C.eventually_stepRadius_le c₀.cf_pos.le (spaceStabilityC13_pos (N := N)),
    C.eventually_expansionConditionAt hC P eMc O Hc wlCascadeBeta_pos c₀
      (spaceStabilityC22 N) CH r] with g hsmall hexp hg Z j E c hc k
  subst hc
  have hexp_k := hexp hg Z k
  refine ⟨?_, hexp_k, fun hk ↦ Z.half_radius_of_expansionConditionAt E hk hexp_k⟩
  rw [Z.setting.runBounds_stepRadius c Z.run.x E k]
  exact hsmall hg Z.setting Z.run.x k

variable [ConnectedSpace G.carrier]

/-- **The moved pairs of a word at small coupling** ([WL] `lem:word-expansion`,
`eq:space-of-step`, `eq:production-space`, `lem:space-inclusion`(i)). For `‖s‖ < R` the moved pair
on each member's dependence set lies in its production neighbourhood about `U`. With `c₀`, `CH`
and `r` fixed, the coupling threshold is uniform in the run, torus and step `k ≤ Z.k`. In
particular, the lattice size `m` of `B` and the index types `ι` of the parameters and `κ` of the
loops may depend on these data. For fixed class constants `c₀` the threshold on `g` is uniform in
the ensemble and in the other constants of the run, which may depend on the ensemble
([WL] `def:dressed-loop`(v), `app:constants`).

The small real representative of `(U, J(U))` on the torus is assumed here (expected from Core
`prop:membership-background` and `prop:chain-membership`(i)). The five bounds of size `h_k` on
the shift are assumed here (expected from [WL] `eq:localised-h-bound`, `eq:localised-h-size`),
with the same Hölder exponent `βd` for the pair parameters and the class.

The shift must satisfy `a₀ • A s = η • H s B` and take values in `𝔤^c`. For `R ≤ H.paramRadius`,
`‖B‖ < H.fieldRadius` and `B` with values in `𝔤^c`, take `A s = a₀⁻¹ • (η • H s B)`. Then
`H.mem_lieC` and closure under complex scalar multiplication give the Lie condition. -/
theorem eventually_mapsToProductionNbhds_of_shift.{u, v}
    (hC : C.toConstructionExponents.IsStageZero) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (k : ℕ) (hk : k ≤ Z.k)
      {m : ℕ} [NeZero m] {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq κ]
      (γ : κ → List (Bond Z.scales.size)) (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk))
      (Q : PairSpaceParams N Z.setting.cubeSystem G)
      (H : LocalisationField G Z.scales.size m ι) (U : GField G Z.scales.size)
      (B : Form1 N m) (R δ : ℝ) (η : ℂ) (A : (ι → ℂ) → Form1 N Z.scales.size),
      Q.βd = c.βd → 0 ≤ δ → δ ≤ c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4 →
      IsPairSpaceRep Z.setting.cubeSystem G Q.βd Q.Br k δ 0 δ
        (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG univ U.toConfig)
        (SupportField.restrict univ U) 0 →
      (∀ s ∈ Metric.ball 0 R, (Z.scales.spacing 0 : ℂ) • A s = η • H s B ∧
        (∀ μ x, A s μ x ∈ G.lieC) ∧ IsShiftOfSize Z.scales U.toConfig univ k c.βd
          (Z.localisedFieldBound CH r k) (A s) 0) →
      H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) Q.setting.hG η U B R := by
  filter_upwards [C.eventually_stepRadius_le_and_expansionConditionAt P eMc O Hc c₀ CH r hC]
    with g h hg Z j E c hc k hk m _ ι κ _ _ γ 𝔅 Q H U B R δ η A hβd hδ hδa hU hA
  obtain ⟨ha₁₃, hexp, -⟩ := h hg Z j E c hc k
  exact Z.mapsToProductionNbhds_of_expansionConditionAt c E Q H U B 𝔅 CH r R δ η A hC.q₀_pos.le
    hβd ha₁₃ hδ hδa hexp hU hA

end CoreLean.WilsonLoop.PreCouplingConstants
