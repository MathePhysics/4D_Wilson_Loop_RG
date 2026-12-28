module

public import CoreLean.RetainedVectorCommutatorCurvature
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.BlockFormLayerBump
public import CoreLean.WalkDirichletBridge
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.WalkDirichletHolderGlobalScale
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `prop:parameter-field`(iv): the locality of `Δ(𝐔)` in the configuration and in its argument

`(Δ(𝐔)A)(x, μ)` reads the links and the values of `A` at the bonds starting within `|·|_∞ ≤ 2` of `x`
(`hessOp_congr_UA`: `Δ(𝐔) = D^*_𝐔D_𝐔 + Δ'(𝐔)`, `hessOp'_local`, and the differences).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Δ(𝐔)A(x, μ)` reads the links and `A` at the bonds starting within `|·|_∞ ≤ 2` of `x`.** -/
lemma hessOp_congr_UA {G : GaugeGroup N} (hG : G.LieInput) (U U' : Config N (SequenceAverages.N0 S))
    (A A' : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hU2 : ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z) (hA2 : ∀ κ z, Blocks.dinf z x ≤ 2 → A κ z = A' κ z) :
    hessOp (PairConcrete.aC S) hG U A μ x = hessOp (PairConcrete.aC S) hG U' A' μ x := by
  have h0 : Blocks.dinf x x ≤ 2 := by rw [dinf_self'']; omega
  have h1' : ∀ ν, Blocks.dinf (x - unit _ ν) x ≤ 1 := fun ν => by
    have h := dinf_add_unit (x - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    exact h
  have h1 : ∀ ν, Blocks.dinf (x - unit _ ν) x ≤ 2 := fun ν => (h1' ν).trans (by norm_num)
  have hp1 : ∀ ν, Blocks.dinf (x + unit _ ν) x ≤ 2 := fun ν => (dinf_add_unit x ν).trans (by norm_num)
  have h2 : ∀ ν κ, Blocks.dinf (x - unit _ ν + unit _ κ) x ≤ 2 := fun ν κ => by
    have ha := dinf_add_unit (x - unit _ ν) κ
    have hb := h1' ν
    have ht := Blocks.dinf_triangle (x - unit _ ν + unit _ κ) (x - unit _ ν) x
    omega
  have hP : hessOp' (PairConcrete.aC S) hG U A μ x = hessOp' (PairConcrete.aC S) hG U' A' μ x := by
    refine hessOp'_local (PairConcrete.aC S) hG (PairConcrete.aC_ne S) U U' A A' μ x (fun i k y _ hc => ?_)
      (fun i k y _ hc => ?_)
    · obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hc
      exact ⟨hU2 i y (hy.trans (by decide)), hU2 k _ hi, hU2 i _ hk, hU2 k y (hy.trans (by decide))⟩
    · obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hc
      exact ⟨hA2 i y (hy.trans (by decide)), hA2 k _ hi, hA2 i _ hk, hA2 k y (hy.trans (by decide))⟩
  have hDD : Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) μ x =
      Ds2 (PairConcrete.aC S) U' (D1 (PairConcrete.aC S) U' A') μ x := by
    show (∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) U ν (D1 (PairConcrete.aC S) U A ν μ) x else 0) =
      ∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) U' ν (D1 (PairConcrete.aC S) U' A' ν μ) x else 0
    refine Finset.sum_congr rfl fun ν _ => ?_
    have e1 := hU2 ν x h0
    have e2 := hU2 μ x h0
    have e3 := hU2 ν (x - unit _ ν) (h1 ν)
    have e4 := hU2 μ (x - unit _ ν) (h1 ν)
    have a1 := hA2 μ (x + unit _ ν) (hp1 ν)
    have a2 := hA2 μ x h0
    have a3 := hA2 ν (x + unit _ μ) (hp1 μ)
    have a4 := hA2 ν x h0
    have a5 := hA2 μ (x - unit _ ν) (h1 ν)
    have a6 := hA2 ν (x - unit _ ν + unit _ μ) (h2 ν μ)
    have a7 := hA2 ν (x - unit _ ν) (h1 ν)
    have a8 := hA2 μ (x - unit _ ν + unit _ ν) (by rw [sub_add_cancel]; exact h0)
    simp only [Dbw, D1, Dfw, Config.val, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4, a1, a2, a3, a4, a5,
      a6, a7, a8]
  show (Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) + hessOp' (PairConcrete.aC S) hG U A) μ x =
    (Ds2 (PairConcrete.aC S) U' (D1 (PairConcrete.aC S) U' A') + hessOp' (PairConcrete.aC S) hG U' A') μ x
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hDD, hP]

end WalkFamilies
end CoreLean
