module

public import CoreLean.WilsonLoop.Proof.RunWordRadius
public import CoreLean.WilsonLoop.Proof.WordCurrentRep
import CoreLean.WilsonLoop.Core.StepWorldStages
import CoreLean.WilsonLoop.Proof.PreviousBackgroundSmall

/-!
# The new flat background in the space of the preceding step

The expansion of a word at step `k` uses the background of a supported field at step `k + 1`
on a term without large-field regions.

## Main statements

* `ParameterConstants.ChainRunSetting.exists_isPairSpaceRep_newBackground` gives a real
  representative of this background with its current on the whole torus at step `k`.
* `exists_pairSpaceParams_βd` supplies pair parameters with a prescribed Hölder exponent.
* `PreCouplingConstants.exists_eventually_mapsToProductionNbhds_of_flat` puts the moved pair
  in each member's production neighbourhood under the shift hypothesis.

## Implementation notes

Choose the block exponent threshold first. For fixed derived constants and gauge bound,
the plaquette and current tolerances can then be chosen before the coupling. The torus
contains its own one-block margin, so the estimates at the preceding step apply everywhere.

## References

[WL] `lem:background-averages`, `eq:step-radius`, `eq:space-of-step`, `eq:production-space`,
`lem:word-expansion`. Core `def:pair-space`, `lem:regular-membership`,
`prop:membership-background`, `prop:chain-membership`(i).
-/

public section

open Finset Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open Blocks Lattices RetainedGauge RetainedSmallField RetainedVariational

variable {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N}
  [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- For the expansion of a word on a flat term ([WL] `lem:background-averages`,
`lem:word-expansion`), the new background with its current satisfies Core `def:pair-space`
(i)–(iii) at the preceding step `k`, including `k = 0`. Its real part is the background itself,
its form is zero and its radii are `δ, 0, δ` with `0 < δ ≤ c_F 𝖺_k / 4` ([WL] `eq:step-radius`).
The coupling threshold is uniform in the run and in pair parameters with the given numbers. For
fixed class constants `c₀` the threshold on `g` is uniform in the ensemble and in the other
constants of the run, which may depend on the ensemble ([WL] `def:dressed-loop`(v),
`app:constants`). -/
theorem ParameterConstants.ChainRunSetting.exists_isPairSpaceRep_newBackground (hL : 28 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ),
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m →
    ∀ (P₀ : DerivedConstants G.lieInput_of_compactSpace L), P₀.Good → ∀ Br : ℝ,
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (z : Z.TermField), z.term.label.NoLargeFields → ∀ k : ℕ, z.n = k + 1 →
      ∀ Q : PairSpaceParams N Z.setting.cubeSystem G, Q.setting.consts.SameNumbers P₀ →
        Q.Br = Br →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4 ∧
        IsPairSpaceRep Z.setting.cubeSystem G Q.βd Q.Br k δ 0 δ
          (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG univ
            (z.term.backgroundField z.y).toConfig)
          (SupportField.restrict univ (z.term.backgroundField z.y)) 0 := by
  obtain ⟨m₀, hlinear⟩ := exists_linear_ofCurrent_rep (G := G) hL
  refine ⟨m₀, ?_⟩
  intro C P eMc O Hc Λ c₀ hC hm P₀ hP₀ Br
  obtain ⟨d, u, hd, hu, hrep⟩ := hlinear P₀ hP₀ C.m hm Br
  filter_upwards [ParameterConstants.ChainRunSetting.eventually_background_small_at_pred
    C P eMc O Hc c₀ d u hC hd hu] with g hsmall hg Z j E c hc z hz k hn Q hQ hBr
  obtain ⟨δ, hδ, hδd, hradius, hplaq, hcur⟩ := hsmall hg Z j E c hc z hz k hn
  have hk : k < Z.k := Nat.lt_of_succ_le (hn ▸ z.n_le : k + 1 ≤ Z.k)
  refine ⟨δ, hδ, hradius, hrep Z.setting.cubeSystem Z.setting.cubeSystem_L
    Z.setting.cubeSystem_eM Q hQ hBr k hk.le δ hδ hδd univ univ
    (fun _ _ y _ ↦ mem_univ y) (z.term.backgroundField z.y) hplaq ?_⟩
  rw [z.backgroundConfig_eq] at hcur
  exact fun b _ ↦ hcur Q.setting.hG b

omit [NeZero L] [ConnectedSpace G.carrier] in
/-- Pair parameters for any prescribed Hölder exponent in `(0, 1)` (Core `def:pair-space`).
Changing the exponent preserves the block threshold and the gauge bound `A.Br`. -/
theorem exists_pairSpaceParams_βd {C : CubeSystem}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    (hCL : L = C.L) (hP₀ : P₀.Good) (A : PairSettingNumbers P₀) (hA : A.layer.ϱb = P₀.ϱ)
    (h49 : 49 ≤ L) (hM : A.blockThreshold ≤ L ^ C.eM) (βd : ℝ) (h0 : 0 < βd) (h1 : βd < 1) :
    ∃ Q : PairSpaceParams N C G, Q.setting.consts.SameNumbers P₀ ∧ Q.βd = βd ∧ Q.Br = A.Br := by
  let A' := { A with βd := βd, βd_pos := h0, βd_lt_one := h1 }
  obtain ⟨Q, hQ, hβd, -, -, -, -, hBr, -⟩ := exists_pairSpaceParams hCL hP₀ A' hA h49 hM
  exact ⟨Q, hQ, hβd, hBr⟩

/-- For a word on a flat term ([WL] `lem:word-expansion`), the pair obtained by moving
the new background lies in the production neighbourhood of every member for `‖s‖ < R`
([WL] `eq:production-space`, `eq:space-of-step`). The run, ensemble, supported field, order,
parameter and loop index types and family may all be chosen after the coupling. For fixed class
constants `c₀` the threshold on `g` is uniform in the ensemble and in the other constants of the
run, which may depend on the ensemble ([WL] `def:dressed-loop`(v), `app:constants`).

The identity relating the shift to the localised field, its complex Lie values and its five
bounds are assumed here (expected from [WL] `eq:localised-h-bound`, `eq:localised-h-size`),
with the same Hölder exponent for the pair parameters and the dressed loop. -/
theorem PreCouplingConstants.exists_eventually_mapsToProductionNbhds_of_flat.{u, v}
    (hL : 28 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ) (CH r : ℝ),
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m →
    ∀ (P₀ : DerivedConstants G.lieInput_of_compactSpace L), P₀.Good → ∀ Br : ℝ,
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (z : Z.TermField), z.term.label.NoLargeFields → ∀ (k : ℕ) (hk : k ≤ Z.k), z.n = k + 1 →
      ∀ {m : ℕ} [NeZero m] {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq κ]
      (γ : κ → List (Bond Z.scales.size)) (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ hk))
      (Q : PairSpaceParams N Z.setting.cubeSystem G)
      (H : LocalisationField G Z.scales.size m ι)
      (B : Form1 N m) (R : ℝ) (η : ℂ) (A : (ι → ℂ) → Form1 N Z.scales.size),
      Q.setting.consts.SameNumbers P₀ → Q.Br = Br → Q.βd = c.βd →
      (∀ s ∈ Metric.ball 0 R, (Z.scales.spacing 0 : ℂ) • A s = η • H s B ∧
        (∀ μ x, A s μ x ∈ G.lieC) ∧ IsShiftOfSize Z.scales
          (z.term.backgroundField z.y).toConfig univ k c.βd
          (Z.localisedFieldBound CH r k) (A s) 0) →
      H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        (Z.scales.spacing 0) Q.setting.hG η (z.term.backgroundField z.y) B R := by
  obtain ⟨m₀, hrep⟩ :=
    ParameterConstants.ChainRunSetting.exists_isPairSpaceRep_newBackground (G := G) hL
  refine ⟨m₀, ?_⟩
  intro C P eMc O Hc Λ c₀ CH r hC hm P₀ hP₀ Br
  filter_upwards [hrep C P eMc O Hc c₀ hC hm P₀ hP₀ Br,
    C.eventually_mapsToProductionNbhds_of_shift.{u, v} P eMc O Hc c₀ CH r hC]
    with g hreal hmove hg Z j E c hc z hz k hk hn m _ ι κ _ _ γ 𝔅 Q H B R η A hQ hBr hβd hA
  obtain ⟨δ, hδ, hradius, hU⟩ := hreal hg Z j E c hc z hz k hn Q hQ hBr
  exact hmove hg Z j E c hc k hk γ 𝔅 Q H (z.term.backgroundField z.y) B R δ η A
    hβd hδ.le hradius hU hA

end CoreLean.WilsonLoop
