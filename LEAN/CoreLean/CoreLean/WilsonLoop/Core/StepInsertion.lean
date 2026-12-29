module

public import CoreLean.WilsonLoop.Core.CompressedDrazinDeriv
public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Core.StepOperatorsTransport

/-!
# The insertions of the current into the block operator of the step

The block operator `(Q G₁(U, j) Q^*)⁻¹ - 𝖺` of the first term of the form of the step
(Supplement `S-prop:current-terms`(b), `S-eq:step-form`) depends on the current `j` through
`G₁(U, j)⁻¹ = G₁(U, 0)⁻¹ + X_φ(U, j)`, with `X_φ(U, j)` linear in `j` (`stepDefectWith`).  With
`G = G₁(U, 0)`, `H_h = G Q^* (Q G Q^*)⁻¹` and `C_G = G - G Q^* (Q G Q^*)⁻¹ Q G`, its derivatives in
the current at `j = 0` are

`H_h^T X(j) H_h` and `-(H_h^T X(j) C_G X(j') H_h) - H_h^T X(j') C_G X(j) H_h`

(Supplement `S-prop:current-terms`(d), before `S-eq:theta-trace`).  The two orders of the two
insertions are kept apart: for currents of the quasi-momenta `±p` they have the internal lines
`q, q + p` and `q - p, q`.

## Main definitions

* `PairConcrete.Data.stepLift`, `PairConcrete.Data.stepLiftT`: `H_h` and its transpose.
* `PairConcrete.Data.stepCovariance`: `C_G`.
* `PairConcrete.Data.stepInsertion`: `H_h^T X(U, j) H_h`.
* `PairConcrete.Data.stepInsertion₂`: `H_h^T X(U, j) C_G X(U, j') H_h`.

## Main statements

* `PairConcrete.Data.fderiv_blockOperatorOf_stepG1With_apply`,
  `PairConcrete.Data.fderiv_fderiv_blockOperatorOf_stepG1With_apply`: the two derivatives of the
  block operator in the current; `analyticAt_blockOperatorOf_stepG1With_current`: it is analytic.
  The same for its matrix elements (`fderiv_pairLB_blockOperatorOf_current`,
  `fderiv_fderiv_pairLB_blockOperatorOf_current`).
* `PairConcrete.Data.stepDefectWith_symm`, `PairConcrete.Data.stepCovariance_symm`,
  `PairConcrete.Data.pairLB_stepInsertion_comm`: `X`, `C_G` and `H_h^T X H_h` are symmetric;
  `PairConcrete.Data.pairLB_stepInsertion₂_comm`: the transpose of the insertions of `j`, `j'` is
  the insertions of `j'`, `j`.
* `PairConcrete.Data.Transport.stepInsertion_eq`, `PairConcrete.Data.Transport.stepInsertion₂_eq`:
  the insertions are covariant.

## Implementation notes

The gauge parameter `φ` is a variable, as in `stepG1With`: the regular one (`gaugeParameterReg`) is
the one with which the compressed operators are invertible.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:step-form`, `S-eq:theta-trace`,
  `S-eq:hessian-difference`; Core `def:landau-operators`.
-/

@[expose] public section

open Filter LinearMap
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace PairConcrete.Data

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse CriticalSequence SequenceSymmetry

variable {N : ℕ} {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "FL" => LBond S → Matrix (Fin N) (Fin N) ℂ

variable (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S))

/-- **`H_h = G Q^* (Q G Q^*)⁻¹`** at the current `0`, `G = G₁(U, 0)` built with the gauge parameter
`φ` (Supplement `S-prop:current-terms`(d)): the minimiser map of the form without current. -/
def stepLift : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] F1 :=
  hdrazin (piFun hG (LBond S)) (d.stepG1With hG φ 0) (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)

/-- **`H_h^T = (Q G Q^*)⁻¹ Q G`** at the current `0`, the transpose of `H_h` for the pairings of
the forms and of the functions on the bonds of the layers (`pairLB_stepLiftT`). -/
def stepLiftT : F1 →ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  hdrazinT (piFun hG (LBond S)) (d.stepG1With hG φ 0) (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)

/-- **`C_G = G - G Q^* (Q G Q^*)⁻¹ Q G`** at the current `0` (Supplement
`S-prop:current-terms`(d)): the covariance of the constrained Gaussian. -/
def stepCovariance : Module.End ℂ F1 :=
  constrainedGreen (piFun hG (LBond S)) (d.stepG1With hG φ 0) (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)

/-- The part of the block operator of the step linear in the current,
`H_h^T X(U, j) H_h` (Supplement `S-prop:current-terms`(d), the part of `V` from `G₁`). -/
def stepInsertion (j : F1) : Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  d.stepLiftT hG φ ∘ₗ d.stepDefectWith hG φ j ∘ₗ d.stepLift hG φ

/-- **The two insertions of the current in the order `j`, `j'`**,
`H_h^T X(U, j) C_G X(U, j') H_h` (Supplement `S-prop:current-terms`(d)): `V_2(j)` without the
factor `-1` at `j = j'`. -/
def stepInsertion₂ (j j' : F1) : Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  d.stepLiftT hG φ ∘ₗ d.stepDefectWith hG φ j ∘ₗ d.stepCovariance hG φ ∘ₗ
    d.stepDefectWith hG φ j' ∘ₗ d.stepLift hG φ

variable {hG d φ}

section Deriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (hK : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG φ 0)))
  (hL : IsUnit (ckern (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ 0 ∘ₗ
    QseqStar S d.inN d.log d.U)))
  (κ : X →ₗ[ℝ] Form1 N (SequenceAverages.N0 S))
include hK hL

omit [FiniteDimensional ℝ X] hK hL in
/-- The insertion as a real linear family `A`, and the operator along it. -/
private theorem exists_blockOperatorOf_stepG1With_eq (hG : G.LieInput) (d : Data S N)
    (φ : F1 →ₗ[ℂ] F0) (κ : X →ₗ[ℝ] F1) (μ : FL) :
    ∃ A : X →ₗ[ℝ] Module.End ℂ F1, (∀ c, d.stepDefectWith hG φ (κ c) = A c) ∧
      (fun c ↦ blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ) = fun c ↦
        cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ cdrazin (piF1 hG d.ΩD)
          (d.stepG1InvWith hG φ 0 + A c) ∘ₗ QseqStar S d.inN d.log d.U) μ -
          constraintMul S d μ := by
  refine ⟨(d.stepDefectWith hG φ).restrictScalars ℝ ∘ₗ κ, fun _ ↦ rfl, funext fun c ↦ ?_⟩
  have h (j : F1) : d.stepG1With hG φ j =
      cdrazin (piF1 hG d.ΩD) (d.stepG1InvWith hG φ 0 + d.stepDefectWith hG φ j) := by
    rw [stepG1With, stepG1InvWith, stepG1InvWith, map_zero, add_zero]
  simp only [blockOperatorOf, h, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]

/-- `(Q G₁(U, j) Q^*)⁻¹ - 𝖺` is analytic in the current at `j = 0`. -/
theorem analyticAt_blockOperatorOf_stepG1With_current (μ : FL) :
    AnalyticAt ℝ (F := FL) (fun c ↦ blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ) 0 := by
  obtain ⟨A, -, he⟩ := exists_blockOperatorOf_stepG1With_eq hG d φ κ μ
  rw [he]
  have h := analyticAt_cdrazin_add_apply (V := F1) (W := FL) (T₀ := d.stepG1InvWith hG φ 0)
    (Q := Qseq S d.inN d.log d.U) (Qs := QseqStar S d.inN d.log d.U) A hK hL μ
  convert h.sub (analyticAt_const (v := constraintMul S d μ)) using 2

/-- **The first derivative of `(Q G₁(U, j) Q^*)⁻¹ - 𝖺` in the current**, at `j = 0` (Supplement
`S-prop:current-terms`(d)): `H_h^T X(U, j) H_h`. -/
theorem fderiv_blockOperatorOf_stepG1With_apply (μ : FL) (u : X) :
    fderiv ℝ (F := FL) (fun c ↦ blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ) 0 u =
      d.stepInsertion hG φ (κ u) μ := by
  obtain ⟨A, hA, he⟩ := exists_blockOperatorOf_stepG1With_eq hG d φ κ μ
  rw [he, fderiv_sub_const]
  have h := fderiv_cdrazin_add_apply (V := F1) (W := FL) (T₀ := d.stepG1InvWith hG φ 0)
    (Q := Qseq S d.inN d.log d.U) (Qs := QseqStar S d.inN d.log d.U)
    (piF1_idem hG d.ΩD) (piFun_idem hG _) A hK hL μ u
  simp only [stepInsertion, stepLiftT, stepLift, stepG1With,
    LinearMap.comp_apply, hA]
  -- `exact` hits the maximum recursion depth, see `analyticAt_stepG1With_apply`
  convert h using 2

/-- **The second derivative of `(Q G₁(U, j) Q^*)⁻¹ - 𝖺` in the current**, at `j = 0` (Supplement
`S-prop:current-terms`(d), "with `V_2(j)` the part … quadratic in `j`"):
`-H_h^T X(U, j) C_G X(U, j') H_h - H_h^T X(U, j') C_G X(U, j) H_h`, the two orders once each. -/
theorem fderiv_fderiv_blockOperatorOf_stepG1With_apply (μ : FL) (u v : X) :
    fderiv ℝ (fderiv ℝ (F := FL) fun c ↦ blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ)
        0 u v =
      -d.stepInsertion₂ hG φ (κ u) (κ v) μ - d.stepInsertion₂ hG φ (κ v) (κ u) μ := by
  obtain ⟨A, hA, he⟩ := exists_blockOperatorOf_stepG1With_eq hG d φ κ μ
  rw [he, show ∀ (f : X → FL) (a : FL),
    fderiv ℝ (fun c ↦ f c - a) = fderiv ℝ f from fun f a ↦ funext fun _ ↦ fderiv_sub_const a]
  have h := fderiv_fderiv_cdrazin_add_apply (V := F1) (W := FL) (T₀ := d.stepG1InvWith hG φ 0)
    (Q := Qseq S d.inN d.log d.U) (Qs := QseqStar S d.inN d.log d.U)
    (piF1_idem hG d.ΩD) (piFun_idem hG _) A hK hL μ u v
  simp only [stepInsertion₂, stepLiftT, stepLift, stepCovariance, stepG1With,
    LinearMap.comp_apply, hA]
  -- `exact` hits the maximum recursion depth, see `analyticAt_stepG1With_apply`
  convert h using 2

/-- The matrix entries of `(Q G₁(U, j) Q^*)⁻¹ - 𝖺`, for the pairing of the functions on the bonds
of the layers, are analytic in the current at `j = 0`. -/
theorem analyticAt_pairLB_blockOperatorOf_current (μ μ' : FL) :
    AnalyticAt ℝ (fun c ↦ pairLB S N μ (blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ')) 0 :=
  ((LinearMap.toContinuousLinearMap ((pairLB S N μ).restrictScalars ℝ)).analyticAt _).comp
    (analyticAt_blockOperatorOf_stepG1With_current hK hL κ μ')

/-- `fderiv_blockOperatorOf_stepG1With_apply` for the matrix entries. -/
theorem fderiv_pairLB_blockOperatorOf_current (μ μ' : FL) (u : X) :
    fderiv ℝ (fun c ↦ pairLB S N μ (blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ')) 0 u =
      pairLB S N μ (d.stepInsertion hG φ (κ u) μ') := by
  rw [← fderiv_blockOperatorOf_stepG1With_apply hK hL κ μ' u]
  exact (LinearMap.toContinuousLinearMap
    ((pairLB S N μ).restrictScalars ℝ)).fderiv_comp_left_apply
      (analyticAt_blockOperatorOf_stepG1With_current hK hL κ μ').differentiableAt u

/-- `fderiv_fderiv_blockOperatorOf_stepG1With_apply` for the matrix entries. -/
theorem fderiv_fderiv_pairLB_blockOperatorOf_current (μ μ' : FL) (u v : X) :
    fderiv ℝ (fderiv ℝ fun c ↦
        pairLB S N μ (blockOperatorOf hG S d (d.stepG1With hG φ (κ c)) μ')) 0 u v =
      -pairLB S N μ (d.stepInsertion₂ hG φ (κ u) (κ v) μ') -
        pairLB S N μ (d.stepInsertion₂ hG φ (κ v) (κ u) μ') := by
  rw [← map_neg, ← map_sub, ← fderiv_fderiv_blockOperatorOf_stepG1With_apply hK hL κ μ' u v]
  exact (LinearMap.toContinuousLinearMap
    ((pairLB S N μ).restrictScalars ℝ)).fderiv_fderiv_comp_left_apply
      (analyticAt_blockOperatorOf_stepG1With_current hK hL κ μ').contDiffAt u v

end Deriv

/-! ### Symmetry -/

section Symmetry

variable (hin : d.InnerLandauInvertible hG)

omit [NeZero N] in
private theorem pairForm1_symOp (β : LinearMap.BilinForm ℂ F1) (A B : F1) :
    pairForm1 (aC S) (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β A) B =
      pairForm1 (aC S) A (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β B) :=
  symOp_symm (pairForm1_symm _) A B

include hin

/-- **`X_φ(U, j)` is symmetric** for the pairing `eq:pairing` (Supplement
`S-eq:hessian-difference`, Core `def:landau-operators`(i), (iii)). -/
theorem stepDefectWith_symm (j A B : F1) :
    pairForm1 (aC S) (d.stepDefectWith hG φ j A) B =
      pairForm1 (aC S) A (d.stepDefectWith hG φ j B) := by
  have hP (A B : F1) : pairForm1 (aC S) (PcalT S hG d A) B =
      pairForm1 (aC S) A (Pcal S hG d B) :=
    PcalT_transpose S hG d hin.isUnit_deltaP hin.isUnit_mop A B
  have h2 : pairForm1 (aC S) (d.delta2piAt hG j A) B =
      pairForm1 (aC S) A (d.delta2piAt hG j B) := by
    simp only [delta2piAt_apply, LinearMap.comp_apply]
    rw [hP, pairForm1_symm _ A, hP, pairForm1_symm _ _ (Pcal S hG d A)]
    exact pairForm1_symOp
      (currentPairing (aC S) ((C2 S d.inN d.log d.U).compr₂ ((2 : ℂ) • Hpi S hG d)) j) _ _
  have h1 : pairForm1 (aC S) (d.deltaPiAt hG j A) B = pairForm1 (aC S) A (d.deltaPiAt hG j B) :=
    pairForm1_symOp (currentPairing (aC S) (gaugeDefect S hG d) j) A B
  have h0 : pairForm1 (aC S) (d.hessianDifferenceWith φ j A) B =
      pairForm1 (aC S) A (d.hessianDifferenceWith φ j B) :=
    pairForm1_symOp (WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ
      (d.hessianDefectForm j)) A B
  simp only [stepDefectWith, LinearMap.sub_apply, map_sub, h0, h1, h2]

/-- **`G₁(U, 0)` is symmetric** for the pairing `eq:pairing`, where its compressed inverse is
invertible. -/
theorem stepG1With_zero_symm (hK : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG φ 0)))
    (A B : F1) :
    pairForm1 (aC S) (d.stepG1With hG φ 0 A) B = pairForm1 (aC S) A (d.stepG1With hG φ 0 B) := by
  rw [stepG1With, cdrazin_eq_cinv_of_isUnit hK]
  refine cinv_symm _ (piF1_idem hG d.ΩD) (piF1_symm hG d.ΩD _) (fun a b _ _ ↦ ?_) hK A B
  simp only [stepG1InvWith, map_zero, add_zero, LinearMap.add_apply, map_add]
  rw [DRD_symm S hG d hin.isUnit_deltaP hin.isUnit_mop, constraintOp_symm,
    show pairForm1 (aC S) (d.gaugeInvariantHessianWith hG φ a) b =
      pairForm1 (aC S) a (d.gaugeInvariantHessianWith hG φ b) from
        pairForm1_symOp (d.gaugeInvariantHessianFormWith hG φ) a b]

variable (hK : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG φ 0)))
  (hL : IsUnit (ckern (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ 0 ∘ₗ
    QseqStar S d.inN d.log d.U)))
include hK hL

/-- **`H_h^T` is the transpose of `H_h`** for the pairings of the forms and of the functions on the
bonds of the layers. -/
theorem pairLB_stepLiftT (μ : FL) (A : F1) :
    pairLB S N μ (d.stepLiftT hG φ A) = pairForm1 (aC S) (d.stepLift hG φ μ) A :=
  apply_hdrazinT (pairForm1_symm _) (pairLB_symm S N) (piFun_idem hG _) (piFun_symm hG _)
    (stepG1With_zero_symm hin hK) (QseqStar_spec S d.inN d.log d.U) hL μ A

/-- **`C_G` is symmetric** for the pairing `eq:pairing`. -/
theorem stepCovariance_symm (A B : F1) :
    pairForm1 (aC S) (d.stepCovariance hG φ A) B = pairForm1 (aC S) A (d.stepCovariance hG φ B) :=
  constrainedGreen_symm (pairForm1_symm _) (pairLB_symm S N) (piFun_idem hG _) (piFun_symm hG _)
    (stepG1With_zero_symm hin hK) (QseqStar_spec S d.inN d.log d.U) hL A B

/-- `⟨μ, H_h^T X(U, j) H_h μ'⟩ = ⟨H_h μ, X(U, j) H_h μ'⟩` (Supplement
`S-prop:current-terms`(d)). -/
theorem pairLB_stepInsertion (j : F1) (μ μ' : FL) :
    pairLB S N μ (d.stepInsertion hG φ j μ') =
      pairForm1 (aC S) (d.stepLift hG φ μ) (d.stepDefectWith hG φ j (d.stepLift hG φ μ')) :=
  pairLB_stepLiftT hin hK hL _ _

/-- **The transpose of the insertion of the current is the insertion**:
`H_h^T X(U, j) H_h` is symmetric. -/
theorem pairLB_stepInsertion_comm (j : F1) (μ μ' : FL) :
    pairLB S N μ (d.stepInsertion hG φ j μ') = pairLB S N μ' (d.stepInsertion hG φ j μ) := by
  rw [pairLB_stepInsertion hin hK hL, pairLB_stepInsertion hin hK hL, ← stepDefectWith_symm hin,
    pairForm1_symm]

/-- **Transposition exchanges the two orders of the insertions of the current**: the transpose of
`H_h^T X(U, j) C_G X(U, j') H_h` is `H_h^T X(U, j') C_G X(U, j) H_h`. -/
theorem pairLB_stepInsertion₂_comm (j j' : F1) (μ μ' : FL) :
    pairLB S N μ (d.stepInsertion₂ hG φ j j' μ') =
      pairLB S N μ' (d.stepInsertion₂ hG φ j' j μ) := by
  simp only [stepInsertion₂, LinearMap.comp_apply]
  rw [pairLB_stepLiftT hin hK hL, pairLB_stepLiftT hin hK hL, ← stepDefectWith_symm hin,
    ← stepCovariance_symm hin hK hL, ← stepDefectWith_symm hin, pairForm1_symm]

end Symmetry

/-! ### Covariance -/

namespace Transport

variable {d d' : Data S N}
  {e₀ : Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {e₁ : Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
  {eB : (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ)}
  {eL : (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  (ht : d.Transport hG d' e₀ e₁ eB eL)
  {φ φ' : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
  (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
include ht hφ hhess

/-- `G₁(U, 0)` is intertwined, for intertwined gauge parameters. -/
private theorem stepG1With_zero_eq :
    d'.stepG1With hG φ' 0 = e₁.conj (d.stepG1With hG φ 0) := by
  simpa only [map_zero] using ht.stepG1With_eq hφ hhess 0

/-- **`H_h` is intertwined**, for intertwined gauge parameters. -/
theorem stepLift_map (μ : FL) : d'.stepLift hG φ' (eL μ) = e₁ (d.stepLift hG φ μ) := by
  rw [stepLift, ht.hdrazin_eq (ht.stepG1With_zero_eq hφ hhess), LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- **`H_h^T` is intertwined**, for intertwined gauge parameters. -/
theorem stepLiftT_map (A : F1) : d'.stepLiftT hG φ' (e₁ A) = eL (d.stepLiftT hG φ A) := by
  rw [stepLiftT, ht.stepG1With_zero_eq hφ hhess, ht.Qseq_eq, ht.QseqStar_eq,
    (eL.eq_conj_iff).2 ht.piL_map, hdrazinT_conj, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- **`C_G` is intertwined**, for intertwined gauge parameters. -/
theorem stepCovariance_map (A : F1) :
    d'.stepCovariance hG φ' (e₁ A) = e₁ (d.stepCovariance hG φ A) := by
  rw [stepCovariance, ht.stepG1With_zero_eq hφ hhess, ht.Qseq_eq, ht.QseqStar_eq,
    (eL.eq_conj_iff).2 ht.piL_map, constrainedGreen_conj, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- **The insertion of the current is covariant** (Supplement `S-prop:current-terms`(d),
`S-sec:symbols`): `H_h^T X(d', e₁ j) H_h` is the conjugate of `H_h^T X(d, j) H_h`. -/
theorem stepInsertion_eq (j : F1) :
    d'.stepInsertion hG φ' (e₁ j) = eL.conj (d.stepInsertion hG φ j) :=
  (eL.eq_conj_iff).2 fun μ ↦ by
    simp only [stepInsertion, LinearMap.comp_apply, ht.stepLift_map hφ hhess,
      ht.stepDefectWith_map hφ, ht.stepLiftT_map hφ hhess]

/-- **The two ordered insertions of the current are covariant** (Supplement
`S-prop:current-terms`(d), `S-sec:symbols`). -/
theorem stepInsertion₂_eq (j j' : F1) :
    d'.stepInsertion₂ hG φ' (e₁ j) (e₁ j') = eL.conj (d.stepInsertion₂ hG φ j j') :=
  (eL.eq_conj_iff).2 fun μ ↦ by
    simp only [stepInsertion₂, LinearMap.comp_apply, ht.stepLift_map hφ hhess,
      ht.stepDefectWith_map hφ, ht.stepLiftT_map hφ hhess, ht.stepCovariance_map hφ hhess]

end Transport

end PairConcrete.Data

end CoreLean
