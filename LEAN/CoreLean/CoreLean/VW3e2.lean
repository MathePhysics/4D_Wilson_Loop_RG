module

public import CoreLean.SFAnalyticG
public import CoreLean.VertexAlgebra
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.SFDirichletAnalytic
public import CoreLean.RegionalLevelData
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.PairCurrentVertex
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:vertex-walks`, (W2) of the terms of one cube: holomorphy of the vertex forms

The forms `k_μ`, `k₀` of `eq:vertex-weak` and `m̃` of `eq:vertex-algebra` are analytic in the data when the links
and the data are (`vertex_weak_analytic`, `vxa_mTilde`). The chain `vxa_*` is the one of
`RetainedDivergenceFixedVertexAnalytic` (private there), restated here so that it can be used.
* `brk_analyticAt`, `vertex_Xv`, `vertex_Yv`, `vertex_kappaT`, `vertex_k0K`, `vertex_kK1`, `vertex_kK2`, `vertex_kpsi`, `vertex_weak_analytic`,
  `vxa_mTilde`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem vxa_mTilde (a : ℂ) {q : E} {V : E → Config N n} {l ψ : E → Form0 N n} {K : E → Form2 N n}
    {p J : E → Form1 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ z x) q)
    (hp : ∀ i x, AnalyticAt ℂ (fun z => p z i x) q) (hJ : ∀ i x, AnalyticAt ℂ (fun z => J z i x) q) :
    AnalyticAt ℂ (fun z => mTilde a (V z) (K z) (ψ z) (p z) (J z) (l z)) q := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  have hDl : ∀ ν, AnalyticAt ℂ (fun z => Dbw a (V z) ν (l z) x) q := fun ν => Dbw_analyticAt_of_links a hV hl ν x
  have hDK : ∀ ν, AnalyticAt ℂ (fun z => Dbw a (V z) ν (K z ν μ) x) q := fun ν =>
    Dbw_analyticAt_of_links a hV (fun y => hK ν μ y) ν x
  have hFl := Dfw_analyticAt_of_links a hV hl μ x
  have hFψ := Dfw_analyticAt_of_links a hV hψ μ x
  have hsum : AnalyticAt ℂ (fun z => ∑ ν, (if ν ≠ μ then brk (K z ν μ x) (Dbw a (V z) ν (l z) x) +
      a • brk (Dbw a (V z) ν (K z ν μ) x) (Dbw a (V z) ν (l z) x) else 0)) q := by
    refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
    by_cases h : ν ≠ μ
    · simp only [if_pos h]
      exact (CoreLean.SFAnalytic.brk_analyticAt (hK ν μ x) (hDl ν)).add ((CoreLean.SFAnalytic.brk_analyticAt (hDK ν) (hDl ν)).fun_const_smul (c := a))
    · simp only [if_neg h]
      exact analyticAt_const
  exact ((((CoreLean.SFAnalytic.brk_analyticAt (hp μ x) (hl x)).fun_const_smul (c := 2 * Complex.I)).sub
    (hsum.fun_const_smul (c := 2 * Complex.I))).sub
    (((CoreLean.SFAnalytic.brk_analyticAt (hψ x) hFl).add ((CoreLean.SFAnalytic.brk_analyticAt hFψ hFl).fun_const_smul (c := a))).fun_const_smul
      (c := 2 * Complex.I))).sub ((CoreLean.SFAnalytic.brk_analyticAt hFl (hJ μ x)).fun_const_smul (c := Complex.I * a))

end

end CoreLean.WalkLocal
