module

public import CoreLean.LieAlgebra
public import CoreLean.WilsonLoop.GaugeGroup

@[expose] public section

/-!
# The Lie product formula in `G`

For `A, B ∈ 𝔤` with `A + B ∈ 𝔤`, the one-parameter subgroups of `G` satisfy the Lie product
(Trotter) formula `(e^{itA/n} e^{itB/n})ⁿ → e^{it(A + B)}` in `G`: upstream's
`CoreLean.lie_product`, which holds in every Banach algebra, read in the subgroup `G` of
`GL(N, ℂ)`.  It is the step from the group to the additivity of the differentials of the
representations of `G` (`CoreLean.WilsonLoop.UnitaryRep.IsDifferential.add`).

## Main statements

* `CoreLean.GaugeGroup.coe_oneParam_div`: `e^{it/n A} = exp(n⁻¹ (itA))`.
* `CoreLean.GaugeGroup.tendsto_oneParam_mul_pow`: the Lie product formula in `G`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, Theorem 2.11.
-/

open Complex Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {A B : Matrix (Fin N) (Fin N) ℂ}

/-- The one-parameter subgroups of `G` at `t / n`, read as `exp(n⁻¹ (itA))`. -/
theorem coe_oneParam_div (hA : A ∈ G.lie) (t : ℝ) (n : ℕ) :
    ((G.oneParam hA (t / n) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      NormedSpace.exp ((n : ℂ)⁻¹ • ((I * t) • A)) := by
  rw [coe_oneParam, expU_val, smul_smul]
  congr 2
  push_cast
  ring

/-- **The Lie product formula in `G`**: `(e^{itA/n} e^{itB/n})ⁿ → e^{it(A + B)}` in `G`, for
`A, B, A + B ∈ 𝔤` (upstream's `CoreLean.lie_product` in the matrices, and `G` carries the
topology induced from them). -/
theorem tendsto_oneParam_mul_pow (hA : A ∈ G.lie) (hB : B ∈ G.lie) (hAB : A + B ∈ G.lie)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (G.oneParam hA (t / n) * G.oneParam hB (t / n)) ^ n) atTop
      (𝓝 (G.oneParam hAB t)) := by
  refine tendsto_subtype_rng.2 ?_
  refine Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.2 ?_
  have e : (fun n : ℕ ↦ ((((G.oneParam hA (t / n) * G.oneParam hB (t / n)) ^ n : G.carrier) :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) = fun n : ℕ ↦
      (NormedSpace.exp ((n : ℂ)⁻¹ • ((I * t) • A)) *
        NormedSpace.exp ((n : ℂ)⁻¹ • ((I * t) • B))) ^ n := by
    funext n
    simp only [SubgroupClass.coe_pow, Subgroup.coe_mul, Units.val_pow_eq_pow_val,
      Units.val_mul, coe_oneParam_div]
  rw [Function.comp_def, e, coe_oneParam, expU_val, smul_add]
  exact lie_product norm_one_mat_le _ _

end GaugeGroup

end CoreLean
