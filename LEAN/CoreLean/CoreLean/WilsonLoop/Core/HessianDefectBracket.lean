module

public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.GaugeGroup.Killing
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Reindex

/-!
# The operator `𝒩_U(j)` as a bracket with the current

Supplement `S-eq:hessian-defect` and the proof of `S-prop:bare-polarisation` ("`𝐇 D = 𝒩_U(J)`"):
the operator `M_j = 𝒩_U(j)` of the form `T(j, λ, A) = ½ ⟨X_λ(A), j⟩` (`hessianDefect`) is defined
as an adjoint.  At a configuration with values in `G` it is local and explicit: the gauge defect
is `X_λ(A)(b) = ⁅λ(b_-) + Ad(U_b) λ(b_+), A(b)⁆`, and the scalar product of `𝔤` is invariant
(`LieSpace.inner_lie_left`), so

`𝒩_U(j) λ (b) = ½ ⁅j(b), λ(b_-) + Ad(U_b) λ(b_+)⁆ = ½ ⁅j(b), (D_U λ)(b) + 2 λ(b_-)⁆`

(`hessianDefect_eq`).  With `S-eq:hessian-defect` this writes `𝐇(U) D_U` as the bracket with the
current `J(U)` after the map `D_U + 2 ι` (`levelHessian_comp_covariantDerivative_eq_lieL2`),
`ι λ (b) = λ(b_-)` the value at the base point of the bond: a product of a family which vanishes
at `U = 1` and a covariant derivative.  This is the form in which the vertices of `𝐇 D` are read
off the Taylor coefficients of the current at `U = 1`.

## Main definitions

* `LieSpace.lieL2 hG ι`: the pointwise bracket `(j, A) ↦ (i ↦ ⁅j i, A i⁆)` of the `𝔤`-valued `ℓ²`
  functions.

## Main statements

* `LieSpace.inner_lieL2_left`: the pointwise bracket is antisymmetric for the scalar product.
* `hessianDefect_eq`: `𝒩_U(j) = ½ ⁅j, ·⁆ ∘ (D_U + 2 ι)` at a configuration with values in `G`.
* `levelHessian_comp_covariantDerivative_eq_lieL2`: `𝐇(U) D_U = ½ ⁅J(U), ·⁆ ∘ (D_U + 2 ι)`.

## References

* Supplement `S-eq:hessian-defect`, `S-prop:bare-polarisation` (Step 2, "`𝐇 D = 𝒩_U(J)`").
* Core `eq:gauge-defect`, `def:current`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

variable (ι : Type*)

/-- **The pointwise bracket of the `𝔤`-valued `ℓ²` functions**: `(j, A) ↦ (i ↦ ⁅j i, A i⁆)`,
bilinear.  For the `1`-forms, `⁅j, ·⁆` is the operator of multiplication by the current `j` in the
adjoint representation, through which `𝐇 D` factors (`hessianDefect_eq`). -/
def lieL2 : L2 hG ι →ₗ[ℝ] L2 hG ι →ₗ[ℝ] L2 hG ι :=
  LinearMap.mk₂ ℝ (fun j A ↦ WithLp.toLp 2 fun i ↦ ⁅(j.ofLp i : LieSpace hG), A.ofLp i⁆)
    (fun j j' A ↦ by ext i : 1; simp [add_lie]) (fun c j A ↦ by ext i : 1; simp [smul_lie])
    (fun j A A' ↦ by ext i : 1; simp [lie_add]) (fun c j A ↦ by ext i : 1; simp [lie_smul])

variable {hG ι}

@[simp]
theorem ofLp_lieL2_apply (j A : L2 hG ι) (i : ι) :
    (lieL2 hG ι j A).ofLp i = ⁅(j.ofLp i : LieSpace hG), A.ofLp i⁆ :=
  rfl

/-- **The pointwise bracket is antisymmetric for the scalar product**: `⟨⁅Z, A⁆, j⟩ = -⟨A, ⁅Z, j⁆⟩`
pointwise (`inner_lie_left`), summed over the index type. -/
theorem inner_lieL2_left [Fintype ι] (Z A j : L2 hG ι) :
    ⟪lieL2 hG ι Z A, j⟫ = -⟪A, lieL2 hG ι Z j⟫ := by
  simp only [PiLp.inner_apply, ofLp_lieL2_apply, inner_lie_left, Finset.sum_neg_distrib]

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup SequenceOperators

variable {n : ℕ} [NeZero n] {U : Config N n}

variable (U) in
/-- **The sum of a `0`-form at the two ends of the bonds, carried to the base point**:
`D_U + 2 ι`, `ι λ (b) = λ(b_-)` (`LieSpace.funLeftL2` along `Prod.snd`), whose value at the bond
`(μ, x)` is `λ(x) + Ad(U_μ(x)) λ(x + e_μ)` at a configuration with values in `G`
(`ofLp_covariantEndSum_apply`).  It is the map after which `𝒩_U(j)` is the bracket with `j`
(`hessianDefect_eq`). -/
def covariantEndSum : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  covariantDerivative hG 1 U + (2 : ℝ) • LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × Site n → Site n)

/-- **The values of `D_U λ + 2 λ(b_-)`**: `λ(x) + Ad(U_μ(x)) λ(x + e_μ)`, the sum of the values of
`λ` at the two ends of the bond `(μ, x)`, carried to its base point. -/
theorem ofLp_covariantEndSum_apply (hU : LatticeKappa.IsGField G U)
    (l : LieSpace.L2 hG (Site n)) (μ : Fin 4) (x : Site n) :
    (covariantEndSum hG U l).ofLp (μ, x) =
      l.ofLp x + LieSpace.adIsometry hG (hU μ x) (l.ofLp (x + unit n μ)) := by
  rw [covariantEndSum, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    LieSpace.ofLp_funLeftL2_apply, ← Complex.ofReal_one,
    ofLp_covariantDerivative_apply hG hU, inv_one, one_smul]
  module

/-- **The gauge defect at a configuration with values in `G`**:
`X_λ(A)(b) = ⁅λ(b_-) + Ad(U_b) λ(b_+), A(b)⁆`, upstream's
`i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)]` (`PairConcrete.defect1`) on the `𝔤`-valued forms. -/
theorem gaugeDefectL2_eq (hU : LatticeKappa.IsGField G U) (l : LieSpace.L2 hG (Site n))
    (A : LieSpace.L2 hG (Fin 4 × Site n)) :
    gaugeDefectL2 hG U l A = LieSpace.lieL2 hG _ (covariantEndSum hG U l) A := by
  ext ⟨μ, x⟩ : 1
  rw [gaugeDefectL2_apply, LieSpace.ofLp_projForm1L2_apply, LieSpace.ofLp_lieL2_apply,
    ofLp_covariantEndSum_apply hG hU]
  rw [← LieSpace.proj_val (⁅_, _⁆ : LieSpace hG)]
  congr 1
  simp only [PairConcrete.defect1, LinearMap.mk₂_apply, LieSpace.valL2_apply,
    LieSpace.valForm1L2_apply, LieSpace.val_lie, map_add, LieSpace.val_adIsometry, brk]
  simp only [mul_add, add_mul, smul_add, smul_sub]
  abel

/-- **`𝒩_U(j)` is a bracket with the current** (Supplement `S-eq:hessian-defect`): at a
configuration with values in `G`,
`𝒩_U(j) λ (b) = ½ ⁅j(b), λ(b_-) + Ad(U_b) λ(b_+)⁆ = ½ ⁅j(b), (D_U λ)(b) + 2 λ(b_-)⁆`.  The form
`T(j, λ, A) = ½ ⟨X_λ(A), j⟩` defining `𝒩_U(j)` (`inner_hessianDefect`) has the gauge defect
`X_λ(A) = ⁅λ(b_-) + Ad(U_b) λ(b_+), A⁆` (`gaugeDefectL2_eq`), and the bracket is antisymmetric for
the scalar product (`LieSpace.inner_lieL2_left`). -/
theorem hessianDefect_eq (hU : LatticeKappa.IsGField G U) (j : LieSpace.L2 hG (Fin 4 × Site n)) :
    hessianDefect hG U j = (2 : ℝ)⁻¹ • (LieSpace.lieL2 hG _ j ∘ₗ covariantEndSum hG U) := by
  refine LinearMap.ext fun l ↦ ext_inner_left ℝ fun A ↦ ?_
  rw [inner_hessianDefect, gaugeDefectL2_eq hG hU, LieSpace.inner_lieL2_left,
    LinearMap.smul_apply, LinearMap.comp_apply, real_inner_smul_right]
  set Z := covariantEndSum hG U l
  have h : LieSpace.lieL2 hG _ Z j = -LieSpace.lieL2 hG _ j Z := by
    ext i : 1
    simp only [LieSpace.ofLp_lieL2_apply, PiLp.neg_apply]
    exact (lie_skew _ _).symm
  rw [h, inner_neg_right, neg_neg]

/-- **`𝐇(U) D_U` is a bracket with the current** (Supplement `S-eq:hessian-defect`,
`S-prop:bare-polarisation`, Step 2: "`𝐇 D = 𝒩_U(J)`"): at a configuration with values in `G` and in
`G^c`, `𝐇(U) D_U = ½ ⁅J(U), ·⁆ ∘ (D_U + 2 ι)`, with the current `J(U)` read on the `𝔤`-valued
forms (`hessianDefect_current`, `hessianDefect_eq`).  Since `J(1) = 0`, the vertices of `𝐇 D` are
those of the brackets with the Taylor coefficients of `J` at `1`. -/
theorem levelHessian_comp_covariantDerivative_eq_lieL2 [NeZero N]
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified) :
    levelHessian hG U ∘ₗ covariantDerivative hG 1 U =
      (2 : ℝ)⁻¹ • (LieSpace.lieL2 hG _ (LieSpace.projForm1L2 hG n (current 1 hG U)) ∘ₗ
        covariantEndSum hG U) := by
  rw [← hessianDefect_current hG U hU hUc, hessianDefect_eq hG hU]

end WilsonLoop

end CoreLean
