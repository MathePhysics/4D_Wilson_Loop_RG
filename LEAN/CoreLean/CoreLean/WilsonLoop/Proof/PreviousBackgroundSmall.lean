module

public import CoreLean.WilsonLoop.Proof.CascadeBackgroundThreshold
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
import CoreLean.WilsonLoop.Proof.RunCauchyRadius

/-!
# The flat background in the units of the preceding step

In [WL] `lem:word-expansion` the expansion of a word of step `k` is based at the background
`U_{k+1}`. The radius in `eq:expansion-condition` and the units in `eq:space-of-step` are
those of step `k`.

## Main statements

* `PreCouplingConstants.eventually_mul_cascadeBackgroundThreshold_succ_lt_stepRadius` bounds
  any fixed nonnegative multiple of the new threshold by the preceding step radius.
* `ParameterConstants.ChainRunSetting.eventually_background_small_at_pred` gives one tolerance
  for all fine plaquettes and all bonds of the new background on the flat term.

## Proof

Use the history threshold `ε̄` of Core `prop:membership-background` as in
`prop:chain-membership`(i). Its logarithmic exponent is strictly below both exponents in
[WL] `eq:step-radius`. The factor two for changing orders can therefore be absorbed before
choosing the coupling. Changing units from `a_{k+1}` to `a_k` only improves the estimates.

## References

[WL] `lem:background-averages`, `eq:step-radius`, `eq:space-of-step`, `eq:expansion-condition`,
`lem:word-expansion`. Core `prop:membership-background`, `prop:chain-membership`.
-/

public section

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {L : ℕ}

/-- For every tube and history, a fixed nonnegative multiple of the threshold at `k + 1`
is smaller than the radius of step `k` for all sufficiently small couplings. This uses the
exponents of [WL] `app:constants`, stage 0, in `eq:step-radius` and the comparison of
Core `prop:membership-background`. -/
theorem PreCouplingConstants.eventually_mul_cascadeBackgroundThreshold_succ_lt_stepRadius
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    {B cf : ℝ} (hB : 0 ≤ B) (hcf : 0 < cf) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ (x : ℕ → ℝ) (k : ℕ), k < S.k →
      B * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (k + 1) <
        stepRadius cf ((S.parameterSystem x).α₀ k) ((S.parameterSystem x).α₁ k) := by
  have hq := C.p₀_add_cascadeExponent_add_one_lt_q₀ hC
  have hsmall := (ParameterConstants.TubeSetting.eventually_forall_ref
    (eventually_couplingThreshold_lt_stepRadius (B * 2 * (C.cascadeCoeff * C.A₀)) hcf
      C.Cα₀_pos C.Cα₁_pos hq (hq.trans_le hC.q₀_le_q₁))).atConstants C
  filter_upwards [hsmall] with g h hg S x k hk
  refine (mul_le_mul_of_nonneg_left (S.cascadeBackgroundThreshold_succ_le_two_mul hk)
    hB).trans_lt ?_
  rw [← mul_assoc, AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold
    (S.ref_pos k) (S.ref_lt_one k), mul_couplingThreshold]
  exact h hg S k

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- For the expansion at `U_{k+1}` on a term without large-field regions
([WL] `lem:background-averages`, `lem:word-expansion`), the plaquettes and the current
are small in the units of `k`, including `k = 0`. Given `d, u > 0` before the coupling,
there is a common `0 < δ ≤ min d (c_F 𝖺_k / 4)`. The bounds are `u δ (a₀/a_k)²` for
plaquette deviations and `u δ` for the current evaluated at the fine spacing and multiplied
by `a_k³`. The proof takes `δ = c_F 𝖺_k / 4` with the radius and curvature constant of
`eq:step-radius` and `eq:space-of-step`. For fixed class constants `c₀` the threshold on `g` is
uniform in the ensemble and in the other constants of the run, which may depend on the ensemble
([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem eventually_background_small_at_pred
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)
    {Λ : ℝ} (c₀ : DressedLoopConstants Λ) (d u : ℝ)
    (hC : C.toConstructionExponents.IsStageZero) (hd : 0 < d) (hu : 0 < u) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (z : Z.TermField), z.term.label.NoLargeFields → ∀ k : ℕ, z.n = k + 1 →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ δ ≤ c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4 ∧
      (∀ p ∈ plaquettesIn (univ : Finset (Site Z.scales.size)),
        (plaqDev (z.term.backgroundField z.y) p : ℝ) ≤
          u * δ * (Z.scales.spacing 0 / Z.scales.spacing k) ^ 2) ∧
      ∀ (hG : G.LieInput) (b : Fin 4 × Site Z.scales.size),
        Z.scales.spacing k ^ 3 * ‖current (Z.scales.spacing 0 : ℂ) hG z.backgroundConfig b.1 b.2‖
          ≤ u * δ := by
  obtain ⟨B, hB, hplaq⟩ := exists_plaq_backgroundConfig_le C P eMc O Hc
  obtain ⟨Cb, -, hcur⟩ := exists_current_backgroundConfig_le C P eMc O Hc
  have hfour : (0 : ℝ) < 4 := by norm_num
  have hradius := C.eventually_stepRadius_le c₀.cf_pos.le
    (div_pos (mul_pos hfour hd) c₀.cF_pos)
  have hsmall := C.eventually_mul_cascadeBackgroundThreshold_succ_lt_stepRadius hC
    (hB.trans (le_max_left B Cb))
    (mul_pos (div_pos (mul_pos hu c₀.cF_pos) hfour) c₀.cf_pos)
  filter_upwards [hplaq, hcur, hradius, hsmall] with g hp hj hr hs hg Z j E c hc z hz k hn
  subst hc
  have hk : k < Z.setting.k := Nat.lt_of_succ_le (hn ▸ z.n_le : k + 1 ≤ Z.k)
  have hkn : k ≤ z.n := hn ▸ Nat.le_succ k
  let δ := c.cF * (Z.setting.runBounds c Z.run.x E k).stepRadius / 4
  have hδ : 0 < δ := div_pos (mul_pos c.cF_pos
    (Z.setting.runBounds_stepRadius_pos Z.run.x c E hk.le)) hfour
  have hδd : δ ≤ d := by
    dsimp only [δ]
    rw [div_le_iff₀ hfour, mul_comm d, ← le_div_iff₀' c.cF_pos]
    exact hr hg Z.setting Z.run.x k
  -- Absorb the larger of the two coefficients into the common tolerance.
  have h := hs hg Z.setting Z.run.x k hk
  rw [← mul_stepRadius, div_mul_eq_mul_div, mul_assoc u, mul_div_assoc, ← hn] at h
  have hε := (C.toParameterConstants g hg).admissibleConstants.cascadeBackgroundThreshold_pos
    C.odd_L.pos (Z.setting.ref_pos z.n) (Z.setting.ref_lt_one z.n)
  have hbound {a : ℝ} (ha : a ≤ max B Cb) :
      a * (C.toParameterConstants g hg).admissibleConstants.cascadeBackgroundThreshold L
        Z.setting.ref z.n ≤ u * δ :=
    (mul_le_mul_of_nonneg_right ha hε.le).trans h.le
  have hspace := Z.scales.spacing_monotone hkn
  refine ⟨δ, hδ, hδd, le_rfl, ?_, ?_⟩
  · intro p hmem
    rw [coe_plaqDev, ← z.backgroundConfig_eq]
    refine (hp hg Z z hz p.1 p.2.1 p.2.2 (mem_plaquettesIn.mp hmem).1.ne).trans ?_
    have hratio := div_le_div_of_nonneg_left (Z.scales.spacing_pos 0).le
      (Z.scales.spacing_pos k) hspace
    exact mul_le_mul (hbound (le_max_left _ _))
      (pow_le_pow_left₀ (div_pos (Z.scales.spacing_pos 0) (Z.scales.spacing_pos z.n)).le hratio 2)
      (sq_nonneg _) (mul_pos hu hδ).le
  · intro hG b
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Z.scales.spacing_pos k).le hspace 3) (norm_nonneg _)).trans
        ((hj hg Z z hz hG b).trans (hbound (le_max_right _ _)))

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
