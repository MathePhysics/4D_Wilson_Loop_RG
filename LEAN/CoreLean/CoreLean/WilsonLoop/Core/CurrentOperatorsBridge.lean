module

public import CoreLean.WilsonLoop.Core.StepHessianBridge

/-!
# `Δ'_π` is the Hessian difference of the gauge parameter of the Landau gauge

Core `def:landau-operators`(i) defines `Δ'_π(U, j)` as the symmetric operator with
`⟨A, Δ'_π(U, j) A⟩ = ⟨X(A), j⟩`, `X(A)` the gauge defect of the gauge function `λ_A = G' R D^* A`
(Core `eq:gauge-defect`).  The difference `K_φ(U, j)` of Supplement `S-eq:hessian-difference` is the
symmetric operator of the form `T(j, φ A', A) + T(j, φ A, A') - T(j, φ A, D φ A')`, for any gauge
parameter `φ`.  The gauge defect of a gradient, `X_λ(D λ') + X_{λ'}(D λ)`, is `-2` times the
symmetric part of the last term of `X(A)`, so `Δ'_π(U, j) = K_λ(U, j)` for every current.
On the `𝔤`-valued forms both operators in the insertion of the current of a step (Supplement
`S-eq:g-one-inverse`) are therefore `a₀` times `hessianDifferenceOperator`, at the two gauge
parameters.

## Main statements

* `PairConcrete.defect1_D0L_add_defect1_D0L`: the symmetric part of the defect of a gradient.
* `PairConcrete.Data.deltaPiAt_eq_hessianDifferenceWith`: **`Δ'_π(U, j) = K_λ(U, j)`**.
* `PairConcrete.Data.piF1_deltaPiAt_valForm1L2`: `Δ'_π(U, j)` on the `𝔤`-valued forms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms`, `S-eq:hessian-difference`,
  `S-eq:g-one-inverse`.
* Core `eq:gauge-defect`, `def:landau-operators`(i).
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.PairConcrete

open SequenceOperators

/-- **The symmetric part of the gauge defect of a gradient**: `X_λ(D λ') + X_{λ'}(D λ)` is `-2`
times the symmetric part of the last term `-i[λ(b_-), (D λ')(b)]` of Core `eq:gauge-defect`. -/
theorem defect1_D0L_add_defect1_D0L {N n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)
    (l l' : Form0 N n) :
    defect1 U l (D0L a U l') + defect1 U l' (D0L a U l) =
      -(2 : ℂ) • (defect3 a U l l' + defect3 a U l' l) := by
  funext μ x
  simp only [defect1, defect3, LinearMap.mk₂_apply, D0L, LinearMap.coe_mk, AddHom.coe_mk, D0, Dfw,
    Pi.add_apply, Pi.smul_apply]
  simp only [brk, smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

namespace Data

open Lattices SequenceAverages GaugeGroup ConcretePairing WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

/-- **`Δ'_π(U, j)` is `K_λ(U, j)`** (Core `def:landau-operators`(i), `eq:gauge-defect`; Supplement
`S-eq:hessian-difference`), for the gauge parameter `λ_A = G' R D^* A` of the Landau gauge
(`PairConcrete.lamL`) and every current `j`. -/
theorem deltaPiAt_eq_hessianDifferenceWith (d : Data S N) :
    d.deltaPiAt hG = d.hessianDifferenceWith (lamL S hG d) := by
  refine LinearMap.ext fun j ↦ LinearMap.ext fun A ↦
    ((pairForm1 (aC S)).toDual (pairForm1_nondegenerate (a0_pos S))).injective
      (LinearMap.ext fun B ↦ ?_)
  have h := congrArg (fun X ↦ pairForm1 (aC S) X j)
    (defect1_D0L_add_defect1_D0L (aC S) d.U (lamL S hG d A) (lamL S hG d B))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simp only [LinearMap.BilinForm.toDual_def, deltaPiAt, hessianDifferenceWith,
    LinearMap.comp_apply, symOpLinear_apply, symOp_spec, currentPairing_apply, gaugeDefect,
    LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, map_add,
    WilsonLoop.hessianDifferenceForm_apply, hessianDefectForm_apply]
  linear_combination (4 : ℂ)⁻¹ * h

variable {d : Data S N} [NeZero N]
  {Λ : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
    LieSpace.L2 hG (Site (SequenceAverages.N0 S))}

/-- **`Δ'_π(U, j)` of a step on the `𝔤`-valued forms** (Core `def:landau-operators`(i); Supplement
`S-eq:g-one-inverse`): it is `a₀` times the operator of the Hessian difference for `Λ`, on a pair
whose `Ω_D` is the whole lattice and whose configuration has values in `G`, where
`λ_A = G' R D^* A` is `a₀ Λ A` on the `𝔤`-valued forms. -/
theorem piF1_deltaPiAt_valForm1L2 (hΩ : d.ΩD = Set.univ) (hU : LatticeKappa.IsGField G d.U)
    (hΛ : ∀ A, lamL S hG d (LieSpace.valForm1L2 hG _ A) = aC S • LieSpace.valL2 hG _ (Λ A))
    (j A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piF1 hG d.ΩD
        (d.deltaPiAt hG (LieSpace.valForm1L2 hG _ j) (LieSpace.valForm1L2 hG _ A)) =
      aC S • LieSpace.valForm1L2 hG _ (hessianDifferenceOperator (covariantDerivative hG 1 d.U) Λ
        (WilsonLoop.hessianDefect hG d.U j) A) := by
  rw [deltaPiAt_eq_hessianDifferenceWith]
  exact piF1_hessianDifferenceWith_valForm1L2 hG hΩ hU hΛ j A

end Data

end CoreLean.PairConcrete
