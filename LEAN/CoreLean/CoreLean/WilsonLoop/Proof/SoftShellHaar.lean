module

public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.Proof.PairLayerBounds
import CoreLean.WilsonLoop.Proof.TrivialTestedMeasure

/-!
# One Haar ball for the two stopping shells

## Main statements

* `exists_mul_exp_neg_le_of_haar_ball` absorbs the Haar volume in the lower bound of
  [WL] `eq:trivial-term-lower` into an exponent chosen before the mass and its rescaling.
* `exists_hasSoftShell_of_haar_ball` uses this exponent for both sharp majorants in
  `PairPresentation.HasSoftShell`, the trivial case of `PairPresentation.HasLayerBounds`.

## Implementation notes

The side `M` is the common stopping side `N_q`. Once a positive radius and a bound on
the regular costs are fixed, the exponent works at every order. The field volume bound
uses `(c * (min r 1) ^ d) ^ (4 * M ^ 4)` for Lie dimension `d`, including dimension zero.
Each run keeps its own scalar in the upper and lower estimates. Neither estimate needs
division by the mass.

## References

* [WL] `eq:trivial-term-lower`, `eq:final-scale-constant`, `lem:soft-shells`,
  `prop:stopping-shells`.
* Supplement `lem:matched-terms`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.StoppingTerms

/-- A uniform form of the last inequality of [WL] `eq:trivial-term-lower`.
Given any upper cost `B₀` and lower cost `C`, choose one nonnegative exponent at least
`B₀` which absorbs both `C` and the volume of the field ball. Here the radius is fixed,
so we can use the logarithm of the volume lower bound directly in place of the
estimate via `eq:final-scale-constant`. The mass bound on the ball is assumed. -/
theorem exists_mul_exp_neg_le_of_haar_ball {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] (M : ℕ) [NeZero M] {r : ℝ} (hr : 0 < r) (B₀ C : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ B₀ ≤ U ∧ ∀ {a z : ℝ}, 0 ≤ a → 0 ≤ z →
      ENNReal.ofReal (a * Real.exp (-C)) *
        haarField G M {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤ ENNReal.ofReal z →
      a * Real.exp (-U) ≤ z := by
  obtain ⟨c, hc, _, hvol⟩ := exists_pow_le_haarField_gaugeBall G.lieInput_of_compactSpace
  have hr' : 0 < min r 1 := lt_min hr one_pos
  let d := Module.finrank ℝ (GaugeGroup.LieSpace G.lieInput_of_compactSpace)
  let v := (c * (min r 1) ^ d) ^ (4 * M ^ 4)
  have hv : 0 < v := pow_pos (mul_pos hc (pow_pos hr' _)) _
  have hball : ENNReal.ofReal v ≤ haarField G M {V | ∀ ν x, V ν x ∈ gaugeBall G r} :=
    (hvol M _ hr' (min_le_right _ _)).trans
      (measure_mono (setOf_forall_mem_gaugeBall_mono M (min_le_left _ _)))
  let U := max 0 (max B₀ (C - Real.log v))
  have hB : B₀ ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C - Real.log v ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hexp : Real.exp (-U) ≤ Real.exp (-C) * v := by
    calc
      Real.exp (-U) ≤ Real.exp (-(C - Real.log v)) := Real.exp_le_exp.mpr (neg_le_neg hC)
      _ = Real.exp (-C) * v := by
        rw [neg_sub, sub_eq_neg_add, Real.exp_add, Real.exp_log hv]
  refine ⟨U, le_max_left _ _, hB, ?_⟩
  intro a z ha hz hmass
  apply (ENNReal.ofReal_le_ofReal_iff hz).mp
  calc
    ENNReal.ofReal (a * Real.exp (-U))
        ≤ ENNReal.ofReal (a * (Real.exp (-C) * v)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp ha)
    _ = ENNReal.ofReal (a * Real.exp (-C)) * ENNReal.ofReal v := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_pos _).le)]
    _ ≤ ENNReal.ofReal z := (mul_le_mul_of_nonneg_left hball zero_le).trans hmass

/-- The two sharp majorants for the trivial pair in [WL] `prop:stopping-shells`,
with one exponent chosen before the order, pair, readings and normalising factors.
The conclusion supplies the soft shell data for `lem:soft-shells`. Positivity of the
width is needed only when estimating the excess.

We assume the common probability presentation (expected for the trivial pair from
Supplement `lem:matched-terms`), the products with a common finite positive threshold
and the position count (expected from [WL] `prop:stopping-shells`), and the displacement
where one reading lies below the enlarged threshold (expected from `cor:tested-quantities`).
The tested measure bounds and the lower bounds for the masses are assumed after rescaling
and summing (expected from `eq:term-majorant` and `eq:trivial-term-lower`). In each run
the same scalar occurs in both bounds. The action cost is `3 / 4 * M ^ 4` as in
`CoreTerm.IsDensityTerm.le_mass_of_noLargeFields`. -/
theorem exists_hasSoftShell_of_haar_ball {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] (M : ℕ) [NeZero M] {r : ℝ}
    (hr : 0 < r) (B₀ : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {W W' : ℂ} {L n : ℕ} {A : StoppingTerms W L n}
      {B : StoppingTerms W' L (n + 1)} {i : A.expansion.Index} {i' : B.expansion.Index}
      (p : A.PairPresentation B i i') [IsProbabilityMeasure p.μ]
      {ι : Type} (s : Finset ι) {κ : ℝ} {t : ℝ≥0∞} (δ : ℝ≥0)
      (f g : p.Ω → ι → ℝ≥0∞), t ≠ 0 → t ≠ ∞ → s.card ≤ M ^ 4 →
      (∀ᵐ x ∂p.μ, p.testA x = softProduct κ t (f x) s) →
      (∀ᵐ x ∂p.μ, p.testB x = softProduct κ t (g x) s) →
      (∀ᵐ x ∂p.μ, ∀ l ∈ s, min (f x l) (g x l) < (1 + ENNReal.ofReal κ) * t →
        absDiff (f x l) (g x l) ≤ δ * t) →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      p.μ.withDensity (fun x ↦ ENNReal.ofReal (p.testA x * p.restA x)) ≤
        p.μ.withDensity (fun x ↦ ENNReal.ofReal (p.testA x * (a * Real.exp B₀))) →
      p.μ.withDensity (fun x ↦ ENNReal.ofReal (p.testB x * p.restB x)) ≤
        p.μ.withDensity (fun x ↦ ENNReal.ofReal (p.testB x * (b * Real.exp B₀))) →
      ENNReal.ofReal (a * Real.exp (-(B₀ + 3 / 4 * (M : ℝ) ^ 4))) *
        haarField G M {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤ ENNReal.ofReal (A.mass i) →
      ENNReal.ofReal (b * Real.exp (-(B₀ + 3 / 4 * (M : ℝ) ^ 4))) *
        haarField G M {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤ ENNReal.ofReal (B.mass i') →
      p.HasSoftShell κ U M δ := by
  obtain ⟨U, hU, hB, lower⟩ := exists_mul_exp_neg_le_of_haar_ball (G := G) M hr B₀
    (B₀ + 3 / 4 * (M : ℝ) ^ 4)
  refine ⟨U, hU, ?_⟩
  intro W W' L n A B i i' p _ ι s κ t δ f g ht₀ ht hcard htestA htestB hδ
    a b ha hb hupperA hupperB hlowerA hlowerB
  -- Increase the cost on each run's own test, including where that test vanishes.
  have increase {test : p.Ω → ℝ} {c : ℝ} (htest : ∀ᵐ x ∂p.μ, 0 ≤ test x) (hc : 0 ≤ c) :
      p.μ.withDensity (fun x ↦ ENNReal.ofReal (test x * (c * Real.exp B₀))) ≤
        p.μ.withDensity (fun x ↦ ENNReal.ofReal (test x * (c * Real.exp U))) := by
    apply withDensity_mono
    filter_upwards [htest] with x hx
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) hc) hx)
  obtain ⟨u, hu, huA, huMass⟩ := exists_sharp_majorant_of_tested_measure_le ha
    p.integrable_massA.aemeasurable (hupperA.trans (increase p.testA_nonneg ha))
    (lower ha (A.mass_nonneg i) hlowerA)
  obtain ⟨v, hv, hvB, hvMass⟩ := exists_sharp_majorant_of_tested_measure_le hb
    p.integrable_massB.aemeasurable (hupperB.trans (increase p.testB_nonneg hb))
    (lower hb (B.mass_nonneg i') hlowerB)
  refine ⟨ι, s, t, δ, f, g, u, v, ?_⟩
  refine ⟨rfl, ht₀, ht, hcard, htestA, htestB, hδ, ?_⟩
  exact ⟨hu, hv, huA, hvB, huMass, hvMass⟩

end CoreLean.WilsonLoop.StoppingTerms
