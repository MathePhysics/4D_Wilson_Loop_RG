module

public import CoreLean.RetainedGaugeAdmissibilityRemainder
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIa: the admissibility equation from admissibility

The converse of `admissible_of_admissibilityRemainder_eq`: if `u₁e^{iλ}` is admissible, then the admissibility
product is `averagedGauge(u₁e^{iλ}) = id` at every point of the determining set
(`admissibilityProduct_eq_averagedGauge`), its logarithm vanishes, and `Q'λ + Υ(A₁, λ) − Q'λ = 0`.
* `admissibilityRemainder_eq_of_admissible`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open RelativeAverage SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- **The admissibility equation holds for an admissible correction.** -/
theorem admissibilityRemainder_eq_of_admissible (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (u₁ : Fine[S] → GLN)
    (hGauge : (AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge
        (fun x => (expU (Complex.I • lam x))⁻¹) =
      AverageHolo.moveC U₀ (PairConcrete.aC S • correctedField S U₀ A lam))
    (hAdmissible : Admissible S .mean U₀ u₁)
    (hAx : InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge u₁))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) u₁ y)
    (hDomain' : ∀ y, AdmissibilityBlockDomain S U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • correctedField S U₀ A lam))
      (fun x => u₁ x * expU (Complex.I • lam x)) y)
    (hAdm' : Admissible S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x))) :
    Qpseq S (fun _ => True) logUnit U₀ lam + admissibilityRemainder S U₀ A lam = 0 := by
  funext y
  have hP : admissibilityProduct S U₀ A lam y = 1 :=
    (admissibilityProduct_eq_averagedGauge S U₀ A lam u₁ y hGauge hAdmissible hAx (hDomain y)
      (hDomain' y)).trans (hAdm' y)
  have hLog : admissibilityLog S U₀ A lam y = 0 := by
    simp only [admissibilityLog, hP, Units.val_one, CoreLean.LogM_one, smul_zero]
  change Qpseq S (fun _ => True) logUnit U₀ lam y +
    (admissibilityLog S U₀ A lam y - Qpseq S (fun _ => True) logUnit U₀ lam y) = 0
  rw [hLog]
  abel

end

end CoreLean.RetainedGauge
