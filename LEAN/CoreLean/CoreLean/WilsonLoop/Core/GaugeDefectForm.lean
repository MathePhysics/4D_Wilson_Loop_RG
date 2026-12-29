module

public import CoreLean.RetainedLandauOperatorsHessian
public import CoreLean.WilsonLoop.Core.GaugeParameterBridge

/-!
# The gauge defect as the form of the operator `Δ'_π`

Core `def:landau-operators`(i) defines `Δ'_π` as the symmetric operator with
`⟨A, Δ'_π A⟩ = ⟨X(A), J⟩`, where, with the gauge parameter `λ = λ_A` of the Landau gauge
(Core `eq:gauge-defect`),

`X(A)(b) = i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)] - i[λ(b_-), (D λ)(b)]`.

The operator `hessianDifferenceOperator D φ M_J`, with the defect `M_J` of the Hessian
(`hessianDefect`), has this form for *every* linear gauge parameter `λ = φ A`: the term of the
second order in `λ` is `-½` times the defect of `D λ`.  So at `φ = G'RDᵀ` it is `Δ'_π`, on the
`𝔤`-valued forms and with independent current; upstream's complex operator is
`PairConcrete.DeltaPi` (`PairConcrete.DeltaPi_form`), linear in the current as
`PairConcrete.Data.deltaPiAt`.

## Main statements

* `PairConcrete.defect1_D0L_self`: `X_λ(D λ) = -2 (-i[λ(b_-), (D λ)(b)])`.
* `WilsonLoop.inner_hessianDifferenceOperator_hessianDefect_self`: `⟨A, Δ'_π A⟩ = ⟨X(A), J⟩`.

## References

* Core `def:landau-operators`(i), `eq:gauge-defect`; Supplement `S-eq:hessian-defect`,
  `S-eq:hessian-difference`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open GaugeGroup SequenceOperators

variable {N n : ℕ}

/-- **The gauge defect of `D λ` along `λ`** is `-2` times the term `-i[λ(b_-), (D λ)(b)]` of Core
`eq:gauge-defect`, at every spacing: `WalkLocal.retained_gauge_defect_bracket` at equal arguments,
where the bracket `[λ, λ]` vanishes. -/
theorem PairConcrete.defect1_D0L_self [NeZero N] [NeZero n] (a : ℂ) (U : Config N n)
    (l : Form0 N n) :
    defect1 U l (D0L a U l) = -(2 : ℂ) • defect3 a U l l := by
  have h := WalkLocal.retained_gauge_defect_bracket a U l l
  have h0 : (fun x ↦ Complex.I • brk (l x) (l x)) = (0 : Form0 N n) := by
    funext x
    simp [brk]
  rw [h0, map_zero] at h
  rw [neg_smul, two_smul, eq_neg_iff_add_eq_zero, ← add_assoc]
  exact h

variable {G : GaugeGroup N} (hG : G.LieInput) [NeZero N] [NeZero n]

/-- **The form of `Δ'_π`** (Core `def:landau-operators`(i), `eq:gauge-defect`), for every gauge
parameter `λ = φ A` and every current `J`: `⟨A, Δ'_π A⟩ = ⟨X(A), J⟩`,
`X(A)(b) = i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)] - i[λ(b_-), (D λ)(b)]`, at a configuration with
values in `G` and a real spacing `a` of `D`, in upstream's pairing at the spacing `1`. -/
theorem WilsonLoop.inner_hessianDifferenceOperator_hessianDefect_self {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (a : ℝ)
    (φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (J A : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪A, hessianDifferenceOperator (covariantDerivative hG (a : ℂ) U) φ (hessianDefect hG U J) A⟫ =
      (pair1 1 (LieSpace.valForm1L2 hG n J)
        (PairConcrete.defect1 U (LieSpace.valL2 hG (Site n) (φ A)) (LieSpace.valForm1L2 hG n A) +
          PairConcrete.defect3 (a : ℂ) U (LieSpace.valL2 hG (Site n) (φ A))
            (LieSpace.valL2 hG (Site n) (φ A)))).re := by
  rw [inner_hessianDifferenceOperator, hessianDifferenceForm_apply]
  simp only [comp_apply, flip_apply, innerₗ_apply_apply]
  rw [inner_hessianDefect_eq_re_pair1, inner_hessianDefect_eq_re_pair1,
    valForm1L2_covariantDerivative hG hU, PairConcrete.defect1_D0L_self,
    ← ConcretePairing.pairForm1_apply, ← ConcretePairing.pairForm1_apply,
    ← ConcretePairing.pairForm1_apply, map_smul, map_add]
  simp
  ring

end CoreLean
