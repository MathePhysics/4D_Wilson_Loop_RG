module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.OneParameterGroup
public import CoreLean.WilsonLoop.GaugeGroup
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# A gauge group with a nonzero Lie algebra is infinite

If `A ≠ 0` lies in the Lie algebra `𝔤` of `G`, the one-parameter subgroup `t ↦ e^{itA}` is a
continuous map of the connected line into `G`; if `G` were finite, hence discrete, it would be
constant, and its derivative `iA` at `0` would vanish.  In particular a group with a simple Lie
algebra (`GaugeGroup.IsSimple`, [WL] `sec:lattice-theory`) is infinite, so that `L²` of the Haar
measures of its gauge fields is infinite-dimensional.

## Main statements

* `CoreLean.GaugeGroup.infinite_of_mem_lie`: `G` is infinite if `𝔤 ≠ 0`.
* `CoreLean.GaugeGroup.IsSimple.infinite`: a group with a simple Lie algebra is infinite.
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **A gauge group with a nonzero element of its Lie algebra is infinite**: the one-parameter
subgroup `t ↦ e^{itA}` would be constant in a finite group, and `A` is `-i` times its derivative
at `0` (`eq_of_forall_exp_smul_eq`). -/
theorem infinite_of_mem_lie {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ G.lie) (hA0 : A ≠ 0) :
    Infinite G.carrier := by
  by_contra hfin
  have : Finite G.carrier := not_infinite_iff_finite.1 hfin
  have : DiscreteTopology G.carrier := Finite.instDiscreteTopology
  refine hA0 (smul_right_injective _ I_ne_zero ?_)
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  have h := congrArg (fun g : G.carrier ↦ ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Matrix (Fin N) (Fin N) ℂ)) ((G.continuous_oneParam hA).isConst_of_preconnectedSpace t 0)
  simp only [coe_oneParam, expU_val, ofReal_zero, mul_zero, zero_smul] at h
  simp only [smul_zero, ← h]
  congr 1
  module

/-- **A group with a simple Lie algebra is infinite**: its Lie algebra is not abelian, so it
contains a nonzero element (`infinite_of_mem_lie`). -/
theorem IsSimple.infinite (hsimple : G.IsSimple) : Infinite G.carrier := by
  obtain ⟨A, hA, B, -, hAB⟩ := hsimple.1
  refine infinite_of_mem_lie hA fun h ↦ hAB ?_
  simp [h]

end CoreLean.GaugeGroup
