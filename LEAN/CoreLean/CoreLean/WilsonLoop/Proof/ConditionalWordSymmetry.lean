module

public import CoreLean.WilsonLoop.Proof.CarriedConjugation
public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.ConjugateRep
public import CoreLean.WilsonLoop.Proof.RecoverySymmetry
import CoreLean.WilsonLoop.Proof.Symmetries

/-!
# Conditional words of the conjugate representation and the reversed loop

## Main statements

* `TubeSetting.hasLabelValue_numeratorDensity_conj` transports any existing label value.
  `TubeSetting.conditionalWord_conj` divides by the real density at the trivial field.
* `ChainRun.wordRatio_conj_eq_reversed` identifies the ratios for the conjugate representation
  with the reversed ratios. `ChainRun.wordRatio_conj_apply` proves conjugacy on a family of
  loops from label values with real denominators on that family. `ChainRun.wordRatio_conj`
  specialises this to all loops.
* `RGConstruction.normalisation_conj_of_recovery` gives the conjugation identity for the
  normalisation. `RGConstruction.renormExpect_conj_of_recovery` applies it to each loop of
  an ensemble to obtain conjugacy of the finite-cutoff expectation.

## Implementation notes

The numerator is a sum over all terms of the given label. We conjugate their complex measures
before taking the density. Reversal uses equality of observables and needs no limits.

## References

* Supplement `prop:flat-values` (reality).
* [WL] `lem:flat-values`, `eq:flat-value-ratio`, `eq:flat-value-symmetries`,
  `prop:reflection-normalisation`, `cor:symmetries`(iii).
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace CoreLean.WilsonLoop

/-- Conjugating the integrand conjugates the complex measure of a term, also when the
integrand is non-integrable (Supplement `prop:flat-values`). -/
theorem ExpansionTerm.complexMeasure_withIntegrand_conj {X : Type*} [MeasurableSpace X]
    (t : ExpansionTerm X) {s : Set X} (hs : MeasurableSet s) :
    (t.withIntegrand (fun x ↦ conj (t.integrand x))
      (Complex.continuous_conj.measurable.comp t.measurable_integrand)).complexMeasure s =
        conj (t.complexMeasure s) := by
  have hi : Integrable (fun x ↦ conj (t.integrand x)) t.measure ↔
      Integrable t.integrand t.measure := Complex.conjCLE.integrable_comp_iff
  by_cases h : Integrable t.integrand t.measure
  · rw [complexMeasure_apply _ (hi.2 h) hs, t.complexMeasure_apply h hs]
    exact integral_conj
  · change ((t.measure.withDensityᵥ (fun x ↦ conj (t.integrand x))).map t.toBlock) s = _
    rw [complexMeasure, Measure.withDensityᵥ, dite_eq_right (mt hi.mp h),
      Measure.withDensityᵥ, dite_eq_right h]
    simp

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L}

namespace ParameterConstants.TubeSetting

variable (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- Reality of the numerator on each label as a set function on measurable sets
(Supplement `prop:flat-values`). -/
theorem labelPart_numeratorDensity_conj {n : ℕ} (hn : n ≤ S.k) (ℓ : Label S.cubeSystem n)
    {s : Set (GField G (S.cubeSystem.cellNum n))} (hs : MeasurableSet s) :
    (S.numeratorDensity 𝔇 β x (fun V ↦ conj (W V))
      (Complex.continuous_conj.measurable.comp hW) n hn).labelPart ℓ s =
        conj ((S.numeratorDensity 𝔇 β x W hW n hn).labelPart ℓ s) := by
  rw [Density.labelPart, Density.labelPart, Complex.conj_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [← ExpansionTerm.complexMeasure_withIntegrand_conj _ hs]
  apply congrArg (fun t ↦ ExpansionTerm.complexMeasure t s)
  refine ExpansionTerm.withIntegrand_congr _ _ _ (funext fun y ↦ ?_)
  refine Eq.trans ?_ (congrArg conj (S.integrand_numeratorDensity 𝔇 β x W hW n hn i.1 y)).symm
  rw [map_mul]
  exact congrArg₂ (· * ·) ((S.isPositive_historyDensity 𝔇 β x n hn i.1).conj_integrand y).symm
    (S.carriedLoop_conj 𝔇 β x W hW n hn i.1 y)

/-- Supplement `prop:flat-values` (reality) at every label and block field where the
numerator has a density. -/
theorem hasLabelValue_numeratorDensity_conj {n : ℕ} {hn : n ≤ S.k} {ℓ : Label S.cubeSystem n}
    {V : GField G (S.cubeSystem.cellNum n)} {v : ℂ}
    (h : (S.numeratorDensity 𝔇 β x W hW n hn).HasLabelValue ℓ V v) :
    (S.numeratorDensity 𝔇 β x (fun V ↦ conj (W V))
      (Complex.continuous_conj.measurable.comp hW) n hn).HasLabelValue ℓ V (conj v) := by
  refine (hasDensityAt_congr (fun s hs ↦ S.labelPart_numeratorDensity_conj 𝔇 β x W hW hn ℓ hs)).2 ?_
  unfold Density.HasLabelValue HasDensityAt at h
  simpa only [HasDensityAt, Function.comp_def, RCLike.conj_smul] using
    (Complex.continuous_conj.tendsto v).comp h

/-- Conjugation in [WL] `eq:flat-value-symmetries` for conditional words. The numerator
value and the real denominator value are assumed here (expected from `eq:flat-value-ratio`).
For the latter see `HasContinuousFlatSum.exists_hasLabelValue_pos`. -/
theorem conditionalWord_conj {n : ℕ} {hn : n ≤ S.k} {v : ℂ} {r : ℝ}
    (hv : (S.numeratorDensity 𝔇 β x W hW n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 v)
    (hr : (S.historyDensity 𝔇 β x n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 (r : ℂ)) :
    S.conditionalWord 𝔇 β x (fun V ↦ conj (W V)) (Complex.continuous_conj.measurable.comp hW) n hn =
      conj (S.conditionalWord 𝔇 β x W hW n hn) := by
  rw [conditionalWord, conditionalWord,
    (S.hasLabelValue_numeratorDensity_conj 𝔇 β x W hW hv).labelValue_eq, hv.labelValue_eq,
    hr.labelValue_eq, map_div₀, Complex.conj_ofReal]

end ParameterConstants.TubeSetting

variable {tube : Tube PC.toTubeClass} {K : ℕ}

namespace ParameterConstants.ChainRun

variable (R : PC.ChainRun G tube K)

/-- Reversal gives exactly the observable of the conjugate representation, hence the same
word at every order ([WL] `eq:flat-value-symmetries`). -/
theorem loopWord_reverse (S : PC.TubeSetting) (hS : S.tube = tube ∧ S.K = K) (π : Irrep G) {j : ℕ}
    (hj : j ≤ S.mT + S.k) (C : Loop (S.cubeSystem.cellNum j)) (n : ℕ) (hn : n ≤ S.k) :
    R.loopWord S hS π hj C.reverse n hn = R.loopWord S hS π.conj hj C n hn := by
  have : NeZero L := ⟨PC.odd_L.pos.ne'⟩
  have he : S.loopObservable π hj C.reverse = S.loopObservable π.conj hj C := by
    funext V
    rw [TubeSetting.loopObservable, TubeSetting.loopObservable, Loop.hol_reverse,
      Irrep.conj_character_eq_character_inv]
  unfold loopWord
  congr 1

/-- The ratios for the conjugate representation are the reversed ratios on every lattice
([WL] `eq:flat-value-symmetries`, `eq:recover-step`). -/
theorem wordRatio_conj_eq_reversed (π : Irrep G) (j : ℕ) :
    R.wordRatio π.conj j = (R.wordRatio π j).reversed := by
  funext p C
  rw [LoopFunctional.reversed_apply]
  by_cases hp : IsChainTorus tube K j p
  · obtain ⟨S, hS⟩ := hp
    obtain rfl := hS.2.2.2
    rw [R.wordRatio_cellNum _ hS, R.wordRatio_cellNum _ hS, loopWord_reverse, loopWord_reverse]
  · simp only [wordRatio, LoopFunctional.consecutive, words, dite_eq_right hp]

/-- Conjugacy of consecutive ratios on a family of loops ([WL] `eq:flat-value-symmetries`).
At orders `j` and `j + 1`, the numerator value and a real denominator value at the trivial
field and label are assumed here only for loops in `P` on chain tori (expected from
`eq:flat-value-ratio` for dressed loops). In the proof of `prop:reflection-normalisation`,
`P` can be the test loops of `LoopFunctional.IsRecoveryLoop`. -/
theorem wordRatio_conj_apply (π : Irrep G) (j : ℕ) (P : (p : ℕ) → Loop p → Prop)
    (hval : ∀ (S : PC.TubeSetting)
      (hS : IsStepSetting tube K j (S.cubeSystem.cellNum j) S) (C : Loop (S.cubeSystem.cellNum j)),
      P _ C → ∀ (n : ℕ) (hn : n ≤ S.k), j ≤ n → ∃ (v : ℂ) (r : ℝ),
        (S.numeratorDensity (R.runData ⟨S, hS.1, hS.2.1⟩) R.β R.x
          (S.loopObservable π hS.le_mT_add_k C) (S.measurable_loopObservable π hS.le_mT_add_k C)
          n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 v ∧
        (S.historyDensity (R.runData ⟨S, hS.1, hS.2.1⟩) R.β R.x n hn).HasLabelValue
          (Label.top S.cubeSystem n hn) 1 (r : ℂ))
    {p : ℕ} {C : Loop p} (hC : P p C) :
    R.wordRatio π.conj j p C = conj (R.wordRatio π j p C) := by
  by_cases hp : IsChainTorus tube K j p
  · obtain ⟨S, hS⟩ := hp
    obtain rfl := hS.2.2.2
    have hw (n : ℕ) (hn : n ≤ S.k) (hjn : j ≤ n) :
        R.loopWord S ⟨hS.1, hS.2.1⟩ π.conj hS.le_mT_add_k C n hn =
          conj (R.loopWord S ⟨hS.1, hS.2.1⟩ π hS.le_mT_add_k C n hn) := by
      obtain ⟨v, r, hv, hr⟩ := hval S hS C hC n hn hjn
      refine Eq.trans ?_ (S.conditionalWord_conj _ _ _ _ _ hv hr)
      unfold loopWord
      congr 1
      funext V
      exact π.conj_character _
    rw [R.wordRatio_cellNum _ hS, R.wordRatio_cellNum _ hS, map_div₀,
      hw _ _ (Nat.le_succ _), hw _ _ le_rfl]
  · simp only [wordRatio, LoopFunctional.consecutive, words, dite_eq_right hp, zero_div, map_zero]

/-- Conjugacy of the ratio functionals ([WL] `eq:flat-value-symmetries`). This specialisation
of `wordRatio_conj_apply` assumes the label values at both orders for every loop on every
chain torus, including undressed loops. The source uses `eq:flat-value-ratio` only for
dressed loops. -/
theorem wordRatio_conj (π : Irrep G) (j : ℕ)
    (hval : ∀ (S : PC.TubeSetting)
      (hS : IsStepSetting tube K j (S.cubeSystem.cellNum j) S) (C : Loop (S.cubeSystem.cellNum j))
      (n : ℕ) (hn : n ≤ S.k), j ≤ n → ∃ (v : ℂ) (r : ℝ),
        (S.numeratorDensity (R.runData ⟨S, hS.1, hS.2.1⟩) R.β R.x
          (S.loopObservable π hS.le_mT_add_k C) (S.measurable_loopObservable π hS.le_mT_add_k C)
          n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 v ∧
        (S.historyDensity (R.runData ⟨S, hS.1, hS.2.1⟩) R.β R.x n hn).HasLabelValue
          (Label.top S.cubeSystem n hn) 1 (r : ℂ)) :
    R.wordRatio π.conj j = fun p C ↦ conj (R.wordRatio π j p C) := by
  funext p C
  exact R.wordRatio_conj_apply π j (fun _ _ ↦ True) (fun S hS C _ ↦ hval S hS C) trivial

end ParameterConstants.ChainRun

namespace RGConstruction

variable (rg : RGConstruction G L)

/-- The second identity of [WL] `eq:reflection-normalisation` for a chain loop,
`κ(C, χ̄) = conj (κ(C, χ))`. Reversal and covariance under signed permutations are outside
this result. Recovery for both characters and flatness of the ratios for `π` on the grid
and along dilations of `C` are assumed here (expected from `eq:recover-step` and
`eq:exact-factorisation`).

Conjugacy of the ratio functionals is assumed here in `hr` (expected from
`eq:flat-value-symmetries`), at each active step `j` and only on the loops sampled by the
recovery of the step factor of the dilation `L^{K-q-j} C` (`LoopFunctional.IsRecoveryLoop`): the
grid squares, the straight circuits and the dilations of that loop.  These are the loops to which
the proof of `prop:reflection-normalisation` applies `eq:flat-value-symmetries`.
`ParameterConstants.ChainRun.wordRatio_conj_apply` gives this conjugacy from label values
on those test loops. -/
theorem normalisation_conj_of_recovery [NeZero L] (R : PC.ChainRun G tube K)
    {q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G} (hC : rg.IsLevelChainLoopAt tube K q n)
    (h : rg.HasRunRecoveredStepFactorsAt R q C π)
    (hc : rg.HasRunRecoveredStepFactorsAt R q C π.conj)
    (hr : ∀ j < K - rg.stoppingIndex tube.gbar q, ∀ p (D : Loop p),
      LoopFunctional.IsRecoveryLoop L (PC.squareUnit tube K (j + 1))
        (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)) p D →
      R.wordRatio π.conj j p D = conj (R.wordRatio π j p D))
    (hf : ∀ j < K - rg.stoppingIndex tube.gbar q, ∃ a ζ E,
      (R.wordRatio π j).IsFlatOnGrid L (PC.squareUnit tube K (j + 1))
        (L ^ (K - q - j) * n) a ζ E ∧
      (R.wordRatio π j).IsFlatOnDilations L (L ^ (K - q - j) * n) a ζ E
        (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    rg.normalisation K q tube.gbar C π.conj = conj (rg.normalisation K q tube.gbar C π) := by
  rw [normalisation, normalisation, map_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  obtain ⟨S, hS⟩ := hC.isChainLoopAt j hj'
  have hp : 3 ≤ L ^ (K - q - j) * n := by
    rw [← hS.2.2.2]
    exact S.cubeSystem.three_le_cellNum (by change j < S.mT + S.k; rw [hS.2.2.1]; omega)
  obtain ⟨a, ζ, E, hg, hd⟩ := hf j hj'
  rw [hc.stepFactor_eq hC hj', h.stepFactor_eq hC hj',
    ParameterConstants.ChainRun.recoveredStepFactor]
  exact hg.recoveredStepFactor_eq_conj hp (le_trans (by decide : 2 ≤ 3) PC.three_le_L)
    (ParameterConstants.squareUnit_pos _ _ _) hd (hr j hj')

omit [NeZero N] in
/-- The first clause of [WL] `cor:symmetries`(iii) at finite cutoff,
`W_K(𝒞̄) = conj (W_K(𝒞))`. Conjugacy of each loop's normalisation is assumed here
(expected from `prop:reflection-normalisation`). The clause about reversing one loop and
conjugating its character is outside this result. -/
theorem renormExpect_conj_of_normalisation [NeZero L] (mT q : ℕ) (gbar : ℝ)
    (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ)
    (h : ∀ p ∈ E.loops, rg.normalisation K q gbar p.1 p.2.conj =
      conj (rg.normalisation K q gbar p.1 p.2)) :
    rg.renormExpect mT q gbar E.conj K = conj (rg.renormExpect mT q gbar E K) := by
  rw [renormExpect_def, renormExpect_def, Ensemble.expect_observable_conj, map_div₀, map_list_prod]
  simp only [Ensemble.conj, List.map_map, Function.comp_def]
  exact congrArg (fun l : List ℂ ↦ _ / l.prod) (List.map_congr_left h)

/-- The conjugation identity of [WL] `cor:symmetries`(iii) at finite cutoff, for an ensemble
on a level of the chain. For each loop we assume recovery for both characters (expected from
`eq:recover-step`), conjugacy of the ratios on the recovery tests (expected from
`eq:flat-value-symmetries`) and flatness for the original character on the grid and along
dilations (expected from `eq:exact-factorisation`). These give conjugacy of each loop's
normalisation as in `prop:reflection-normalisation`. -/
theorem renormExpect_conj_of_recovery [NeZero L] (R : PC.ChainRun G tube K) (mT q : ℕ)
    (E : Ensemble (2 * L ^ (mT + q)) G)
    (hC : rg.IsLevelChainLoopAt tube K q (2 * L ^ (mT + q)))
    (h : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt R q p.1 p.2)
    (hc : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt R q p.1 p.2.conj)
    (hr : ∀ p ∈ E.loops, ∀ j < K - rg.stoppingIndex tube.gbar q, ∀ n (D : Loop n),
      LoopFunctional.IsRecoveryLoop L (PC.squareUnit tube K (j + 1))
        (p.1.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)) n D →
      R.wordRatio p.2.conj j n D = conj (R.wordRatio p.2 j n D))
    (hf : ∀ p ∈ E.loops, ∀ j < K - rg.stoppingIndex tube.gbar q, ∃ a ζ E',
      (R.wordRatio p.2 j).IsFlatOnGrid L (PC.squareUnit tube K (j + 1))
        (L ^ (K - q - j) * (2 * L ^ (mT + q))) a ζ E' ∧
      (R.wordRatio p.2 j).IsFlatOnDilations L (L ^ (K - q - j) * (2 * L ^ (mT + q))) a ζ E'
        (p.1.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    rg.renormExpect mT q tube.gbar E.conj K = conj (rg.renormExpect mT q tube.gbar E K) :=
  rg.renormExpect_conj_of_normalisation mT q tube.gbar E K fun p hp ↦
    rg.normalisation_conj_of_recovery R hC (h p hp) (hc p hp) (hr p hp) (hf p hp)

end RGConstruction

end CoreLean.WilsonLoop
