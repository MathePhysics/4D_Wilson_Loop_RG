module

public import CoreLean.RetainedLandauGaugeData
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The restriction of a form to the bonds whose points lie in a set

`lem:remainder-local`(ii), "depend on `A` on `Y` only": the restriction `P_C A`, equal to `A` at the bonds `(μ, z)` of
the layer `n` whose point lies in `C` and to `0` elsewhere, is a continuous linear map which is idempotent and of norm
at most `1` (`projBonds`, `projBonds_apply`, `projBonds_idem`, `norm_projBonds_le`); `A` and `A'` agree at the bonds with points in `C`
exactly when `P_CA = P_CA'` (`projBonds_eq_iff`).
* `projBonds`, `projBonds_apply`, `projBonds_idem`, `norm_projBonds_le`, `projBonds_eq_iff`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages SequenceIndex RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The restriction to the bonds with both ends in `C`.** -/
def projBonds (S : SeqDom) (n : ℕ) (C : Set (Tor (ellT S.L S.mT))) :
    Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A μ z => if levelPoint S n z ∈ C ∧ levelPoint S n (z + unit _ μ) ∈ C then A μ z else 0
      map_add' := fun A B => by
        funext μ z
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c A => by
        funext μ z
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

open Classical in
lemma projBonds_apply (S : SeqDom) (n : ℕ) (C : Set (Tor (ellT S.L S.mT))) (A : Form1 N (nn (hS S) S.mT S.k n))
    (μ : Fin 4) (z : Site (nn (hS S) S.mT S.k n)) :
    projBonds S n C A μ z =
      if levelPoint S n z ∈ C ∧ levelPoint S n (z + unit _ μ) ∈ C then A μ z else 0 := rfl

lemma projBonds_idem (S : SeqDom) (n : ℕ) (C : Set (Tor (ellT S.L S.mT))) :
    (projBonds (N := N) S n C).comp (projBonds S n C) = projBonds S n C := by
  classical
  ext A μ z : 3
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, projBonds_apply]
  split_ifs <;> rfl

lemma norm_projBonds_le (S : SeqDom) (n : ℕ) (C : Set (Tor (ellT S.L S.mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    ‖projBonds S n C A‖ ≤ ‖A‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun z => ?_
  rw [projBonds_apply]
  split_ifs
  · exact (norm_le_pi_norm (A μ) z).trans (norm_le_pi_norm A μ)
  · rw [norm_zero]; exact norm_nonneg _

lemma projBonds_eq_iff (S : SeqDom) (n : ℕ) (C : Set (Tor (ellT S.L S.mT))) (A A' : Form1 N (nn (hS S) S.mT S.k n)) :
    projBonds S n C A = projBonds S n C A' ↔
      ∀ μ z, levelPoint S n z ∈ C → levelPoint S n (z + unit _ μ) ∈ C → A μ z = A' μ z := by
  classical
  constructor
  · intro h μ z hz hz'
    have := congrFun (congrFun h μ) z
    simpa only [projBonds_apply, if_pos (And.intro hz hz')] using this
  · intro h
    funext μ z
    simp only [projBonds_apply]
    split_ifs with hz
    · exact h μ z hz.1 hz.2
    · rfl

end RetainedUnit
end CoreLean
