module

public import CoreLean.WilsonLoop.FixedVolumeGap.Torus

/-!
# The Gibbs measure of the Wilson action on a periodic lattice with unequal sides

[FV] (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, `eq:measure`, fv:43–45) writes `Pr_{K,X}`
and `𝔼_{K,X}` for the probability and the expectation of the Wilson theory on the periodic
lattice `X`: the probability measure `Z_K(X)⁻¹ exp (-β_K ∑_p s(U(∂p))) dU`, with one Haar
probability per positive bond.  On the cube of side `m` in dimension four this is the Gibbs
measure `CoreLean.WilsonLoop.gibbsMeasure` of [WL] (`torusGibbs_const`).

## Main definitions

* `CoreLean.WilsonLoop.torusGibbs G n β`: the Gibbs measure on the fields of the periodic lattice
  with sides `n`.

## Main statements

* `CoreLean.WilsonLoop.torusPartitionFn_pos`: `Z(X) > 0`.
* `CoreLean.WilsonLoop.torusGibbs_apply`: the measure of a set, as an integral against `dU`.
* `CoreLean.WilsonLoop.torusGibbs_const`: on the cube in dimension four it is the measure of [WL].
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] {d : ℕ} (n : Fin d → ℕ)
  [∀ μ, NeZero (n μ)]

/-- The Boltzmann weight `exp (-β ∑_p s(U(∂p)))` is integrable against `dU`: it is continuous on
the compact space of fields. -/
theorem integrable_exp_action (β : ℝ) :
    Integrable (fun U : TorusField G n ↦ Real.exp (-β * U.action)) (torusHaar G n) :=
  (Real.continuous_exp.comp (continuous_const.mul TorusField.continuous_action))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The partition function is positive**: the weight is positive and continuous, and `dU` is a
probability measure. -/
theorem torusPartitionFn_pos (β : ℝ) : 0 < torusPartitionFn G n β := by
  unfold torusPartitionFn
  refine (integral_pos_iff_support_of_nonneg (fun U ↦ (Real.exp_pos _).le)
    (integrable_exp_action G n β)).2 ?_
  have : Function.support (fun U : TorusField G n ↦ Real.exp (-β * U.action)) = Set.univ :=
    Set.eq_univ_of_forall fun U ↦ (Real.exp_pos _).ne'
  rw [this, measure_univ]
  exact zero_lt_one

/-- **The Gibbs measure** `Pr_{X} = Z(X)⁻¹ exp (-β ∑_p s(U(∂p))) dU` of the Wilson action on the
periodic lattice `X` with sides `n` at the coupling `β` ([FV] `eq:measure`, fv:43–45). -/
def torusGibbs (β : ℝ) : Measure (TorusField G n) :=
  ENNReal.ofReal (torusPartitionFn G n β)⁻¹ •
    (torusHaar G n).withDensity fun U ↦ ENNReal.ofReal (Real.exp (-β * U.action))

/-- The Gibbs measure of a measurable set. -/
theorem torusGibbs_apply (β : ℝ) {s : Set (TorusField G n)} (hs : MeasurableSet s) :
    torusGibbs G n β s = ENNReal.ofReal (torusPartitionFn G n β)⁻¹ *
      ∫⁻ U in s, ENNReal.ofReal (Real.exp (-β * U.action)) ∂torusHaar G n := by
  rw [torusGibbs, smul_apply, withDensity_apply _ hs, smul_eq_mul]

instance (β : ℝ) : IsProbabilityMeasure (torusGibbs G n β) := by
  refine ⟨?_⟩
  rw [torusGibbs_apply G n β MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_action G n β)
      (.of_forall fun _ ↦ (Real.exp_pos _).le), ← torusPartitionFn,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (torusPartitionFn_pos G n β).le),
    inv_mul_cancel₀ (torusPartitionFn_pos G n β).ne', ENNReal.ofReal_one]

/-- **On the cube in dimension four the Gibbs measure is that of [WL]**
(`CoreLean.WilsonLoop.gibbsMeasure`). -/
theorem torusGibbs_const (m : ℕ) [NeZero m] (β : ℝ) :
    torusGibbs G (fun _ : Fin 4 ↦ m) β = gibbsMeasure G m β := by
  rw [torusGibbs, gibbsMeasure, torusPartitionFn_const]
  congr 2
  funext U
  simp only [gibbsWeight, ← TorusField.action_eq_re_action]
  rfl

end WilsonLoop

end CoreLean
