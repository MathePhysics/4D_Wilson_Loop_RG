module

public import CoreLean.WilsonLoop.Core.DifferencesPlaneWave
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.MinimalSymbolBound
public import CoreLean.WilsonLoop.Core.MomentumPeriodicShift
public import CoreLean.WilsonLoop.Core.SymbolForm
public import CoreLean.WilsonLoop.Core.TorusCharacters
public import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation

/-!
# The singular gauge parameter on fine plane waves

## Main definitions

* `gaugeParameterSymbol a p` is the row of `(∂ᵀ∂)⁻¹∂ᵀ` at lattice angle `p` and spacing `a`.

## Main statements

* `PairConcrete.Data.gaugeParameter_planeWave_of_U_eq_one` computes the gauge parameter on
  a plane wave on the whole torus, including the constant mode.
* `sum_norm_gaugeParameterSymbol_sq_le` gives the degree-one estimate of `S-sec:symbols`.

## Implementation notes

The symbol is periodic and continuous off the period lattice. Its value there is zero by the
mean-zero convention for the gauge parameter. The normal equations are solved separately on
each fine Fourier mode. In particular we never invert a Gram operator on the constants.

## References

Core `def:differences`, `def:symbols`, Supplement `S-sec:symbols` (Bloch norms),
`S-eq:hessian-difference`, `S-prop:current-terms` (d).
-/

@[expose] public section

open scoped Real

noncomputable section

namespace CoreLean

open MomentumSymbols

namespace WilsonLoop

/-- The multiplier of the gauge parameter (Supplement `S-sec:symbols`). Here `p` is the fine
lattice angle, the physical momentum times the spacing. The multiplier is zero at every
period `p ∈ 2πℤ⁴`, where `Del0` vanishes.

On the cells of the top lattice of a chain, at the momenta of that lattice, the symbol of the same
operator is the matrix `ZeroCouplingSetting.fineGaugeParameterSymbol`. -/
def gaugeParameterSymbol (a : ℂ) (p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) : ℂ :=
  (a / Del0 p.ofLp) * star (d1sym p.ofLp μ)

@[simp]
theorem gaugeParameterSymbol_zero (a : ℂ) : gaugeParameterSymbol a 0 = 0 := by
  ext μ
  simp [gaugeParameterSymbol]

/-- Periodicity holds even on the singular set (`S-sec:symbols`). -/
theorem momentumPeriodic_gaugeParameterSymbol (a : ℂ) :
    MomentumPeriodic (gaugeParameterSymbol a) := by
  intro ℓ hℓ p
  funext μ
  rw [gaugeParameterSymbol, Del0_ofLp_add_of_mem_cubicLattice p hℓ,
    momentumPeriodic_d1sym.apply_add hℓ, gaugeParameterSymbol]

/-- Continuity away from the constant mode (`S-sec:symbols`). -/
theorem continuousAt_gaugeParameterSymbol (a : ℂ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) : ContinuousAt (gaugeParameterSymbol a) p := by
  have hD : (Del0 p.ofLp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Del0_ofLp_pos hp).ne'
  have h : Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_Del0.comp (by fun_prop))
  exact continuousAt_pi.2 fun μ ↦ (continuousAt_const.div h.continuousAt hD).mul
    (show ContinuousAt (fun p : EuclideanSpace ℝ (Fin 4) ↦ star (d1sym p.ofLp μ)) p by
      unfold d1sym
      fun_prop)

/-- The square of the row norm is `|a|² / Δ₀(p)` (Supplement `S-sec:symbols`). -/
theorem sum_norm_gaugeParameterSymbol_sq (a : ℂ) (p : EuclideanSpace ℝ (Fin 4)) :
    ∑ μ, ‖gaugeParameterSymbol a p μ‖ ^ 2 = ‖a‖ ^ 2 * (Del0 p.ofLp)⁻¹ := by
  simp only [gaugeParameterSymbol, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Del0_nonneg _), norm_star, mul_pow, ← Finset.mul_sum]
  change (‖a‖ / Del0 p.ofLp) ^ 2 * Del0 p.ofLp = _
  by_cases h : Del0 p.ofLp = 0
  · simp [h]
  field_simp

/-- The degree-one bound `‖φ‖ ≤ |a| π / (2 d(p))` in squared form (Supplement `S-sec:symbols`,
`S-prop:current-terms` (d)). -/
theorem sum_norm_gaugeParameterSymbol_sq_le (a : ℂ) (p : EuclideanSpace ℝ (Fin 4)) :
    ∑ μ, ‖gaugeParameterSymbol a p μ‖ ^ 2 ≤
      ‖a‖ ^ 2 * (π ^ 2 / 4 * (momentumDist p ^ 2)⁻¹) := by
  rw [sum_norm_gaugeParameterSymbol_sq]
  exact mul_le_mul_of_nonneg_left (inv_Del0_ofLp_le p) (sq_nonneg _)

end WilsonLoop

open WilsonLoop

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace PairConcrete.Data

open Lattices SequenceIndex SequenceAverages SequenceOperators

variable {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}

/-- **The singular factor of the Hessian difference on each fine mode** (Supplement
`S-eq:hessian-difference`, `S-prop:current-terms` (d)). At nonzero frequency, solve the
normal equations with the scalar multiplier `a v* / Δ₀` and project the amplitude to `𝔤ᶜ`.
At zero frequency the divergence vanishes and the mean-zero solution is zero. -/
theorem gaugeParameter_planeWave_of_U_eq_one (hU : d.U = 1) (hΩ : d.ΩD = Set.univ)
    (q : Site (SequenceAverages.N0 S)) (X : Fin 4 → Mat) :
    d.gaugeParameter hG (fun μ x ↦ planeWave q x • X μ) =
      fun x ↦ planeWave q x • piProj hG
        (∑ μ, gaugeParameterSymbol (aC S) (torusMomentum q) μ • X μ) := by
  refine ((eq_gaugeParameter_iff_of_U_eq_one hG hU hΩ _).2 ⟨?_, ?_, ?_⟩).symm
  · intro x
    rw [proj_smul, piProj_idem]
  · funext x
    rw [Lap_one_planeWave, ← proj_smul, ← proj_smul]
    congr 1
    simp only [Ds1, Dbw_one_planeWave, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp [momentum_eq_zero_iff.2 (rfl : (0 : Site (SequenceAverages.N0 S)) = 0), d1sym]
    have hD : (Del0 (torusMomentum q).ofLp : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Del0_ofLp_pos (momentumDist_torusMomentum_pos_iff.2 hq)).ne'
    rw [gaugeParameterSymbol, momentum_eq_ofLp_torusMomentum, smul_smul, smul_smul, smul_smul]
    congr 1
    have ha := aC_ne S
    field_simp
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem]
    rw [← Finset.sum_smul, AddChar.sum_eq_zero_iff_ne_zero.2, zero_smul]
    exact (map_ne_zero_iff planeWaveAddEquiv planeWaveAddEquiv.injective).2 hq

end PairConcrete.Data

end CoreLean
