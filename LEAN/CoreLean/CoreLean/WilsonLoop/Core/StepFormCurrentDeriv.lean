module

public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.StepInsertion

/-!
# The derivatives of the form of the step in the current

The form of the step (Supplement `S-eq:step-form`, `unitFormWith`) depends on the current `j`
through its block operator `(Q G₁(U, j) Q^*)⁻¹ - 𝖺` and through the second term
`-2 ⟨H₁ h C̃^{(2)}(B), j⟩`, linear in `j` for the operator `H₁` frozen in `stepUnitForm`.
At `j = 0` its first derivative is the form `V(U, j)` of Supplement `S-prop:current-terms`(d) and
its second derivative is minus the sum of the two orders of the insertions of the current.

## Main definitions

* `stepVertexForm`: `V(U, j) = ⟨H_h B, X(U, j) H_h B'⟩ - 2 ⟨H₁ h C̃^{(2)}(B, B'), j⟩`.
* `stepVertexForm₂`: `⟨H_h B, X(U, j) C_G X(U, j') H_h B'⟩`, the insertions in one order.

## Main statements

* `analyticAt_unitFormWith_stepG1With_current`: the form is analytic in the current at `0`.
* `fderiv_unitFormWith_stepG1With_current`: the first derivative is `V(U, j)`.
* `fderiv_fderiv_unitFormWith_stepG1With_current`: the second derivative.
* `stepVertexForm_comm`, `stepVertexForm₂_comm`: the first form is symmetric, and exchanging the two
  fields exchanges the order of the insertions.

## Implementation notes

The source's quadratic part `V_2(j)` also has the term `-2 ⟨∂_j H₁[j] h C̃^{(2)}(B'), j⟩` of the
derivative of `H₁` in the current.  In `stepUnitForm` the operator `H₁` is kept at the current
`J(U)` (the corrected form of the step, see `Core/StepForm.lean`), so this term is absent here.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:step-form`, `S-eq:theta-trace`.
-/

@[expose] public section

open LinearMap (BilinForm)
open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages CompressedInverse
  SequenceOperators PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)
  (φ : Form1 N (SequenceAverages.N0 d.S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 d.S))
  (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S))

/-- **The part of the form of the step linear in the current** (Supplement
`S-prop:current-terms`(d), `V`): `⟨H_h B, X(U, j) H_h B'⟩ - 2 ⟨H₁ h C̃^{(2)}(B, B'), j⟩`, with the
second term symmetrised; the operator `H₁` is the one frozen in `stepUnitForm`. -/
def stepVertexForm (j : Form1 N (SequenceAverages.N0 d.S)) : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormBlockWith d (d.pair.stepInsertion hG φ j) -
    (unitFormCurrentWith d H₁ j + (unitFormCurrentWith d H₁ j).flip)

/-- **The two insertions of the current in the order `j`, `j'`** (Supplement
`S-prop:current-terms`(d), `V_2`): `⟨H_h B, X(U, j) C_G X(U, j') H_h B'⟩`. -/
def stepVertexForm₂ (j j' : Form1 N (SequenceAverages.N0 d.S)) : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormBlockWith d (d.pair.stepInsertion₂ hG φ j j')

variable {hG d φ H₁}

theorem stepVertexForm_apply (j : Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m)) :
    stepVertexForm hG d φ H₁ j B B' =
      pairLB d.S N (d.embed B) (d.pair.stepInsertion hG φ j (d.embed B')) -
        (unitFormCurrentWith d H₁ j B B' + unitFormCurrentWith d H₁ j B' B) := by
  simp only [stepVertexForm, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.BilinForm.flip_apply, unitFormBlockWith_apply]

omit [NeZero (L * m)] in
theorem stepVertexForm₂_apply (j j' : Form1 N (SequenceAverages.N0 d.S))
    (B B' : Form1 N (L * m)) :
    stepVertexForm₂ hG d φ j j' B B' =
      pairLB d.S N (d.embed B) (d.pair.stepInsertion₂ hG φ j j' (d.embed B')) := by
  rw [stepVertexForm₂, unitFormBlockWith_apply]

section Deriv

variable (hin : d.pair.InnerLandauInvertible hG)
  (hK : IsUnit (ckern (piF1 hG d.pair.ΩD) (d.pair.stepG1InvWith hG φ 0)))
  (hL : IsUnit (ckern (piFun hG (LBond d.S)) (Qseq d.S d.pair.inN d.pair.log d.pair.U ∘ₗ
    d.pair.stepG1With hG φ 0 ∘ₗ QseqStar d.S d.pair.inN d.pair.log d.pair.U)))
include hin hK hL

/-- The part linear in the current is symmetric. -/
theorem stepVertexForm_comm (j : Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m)) :
    stepVertexForm hG d φ H₁ j B B' = stepVertexForm hG d φ H₁ j B' B := by
  rw [stepVertexForm_apply, stepVertexForm_apply, Data.pairLB_stepInsertion_comm hin hK hL,
    add_comm (unitFormCurrentWith d H₁ j B B')]

omit [NeZero (L * m)] in
/-- **Exchanging the two fields exchanges the order of the two insertions.** -/
theorem stepVertexForm₂_comm (j j' : Form1 N (SequenceAverages.N0 d.S))
    (B B' : Form1 N (L * m)) :
    stepVertexForm₂ hG d φ j j' B B' = stepVertexForm₂ hG d φ j' j B' B := by
  rw [stepVertexForm₂_apply, stepVertexForm₂_apply, Data.pairLB_stepInsertion₂_comm hin hK hL]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (κ : X →ₗ[ℝ] Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m))

/-- The second term of the form of the step along a linear family of currents. -/
private def currentClm (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
    Form1 N (SequenceAverages.N0 d.S)) (κ : X →ₗ[ℝ] Form1 N (SequenceAverages.N0 d.S))
    (B B' : Form1 N (L * m)) : X →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((pairForm1 (aC d.S) (H₁ (d.embed (unitH d.r L d.config
    d.sets.coarse (unitC2Bilin d.r L d.config B B'))))).restrictScalars ℝ ∘ₗ κ)

omit hin hK hL in
/-- The form of the step along a linear family of currents. -/
private theorem unitFormWith_stepG1With_eq (c : X) :
    unitFormWith d (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c))) H₁ (κ c) B B' =
      (2 : ℝ)⁻¹ • (pairLB d.S N (d.embed B)
          (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c)) (d.embed B')) +
        pairLB d.S N (d.embed B')
          (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c)) (d.embed B))) -
        (currentClm H₁ κ B B' + currentClm H₁ κ B' B) c +
        (2 : ℝ)⁻¹ • (unitGaugeForm L d.config d.gaugeSites B B' +
          unitGaugeForm L d.config d.gaugeSites B' B) := by
  simp only [unitFormWith_apply, unitFormSumWith, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, unitFormBlockWith_apply, unitFormCurrentWith_apply, currentClm,
    _root_.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

omit [FiniteDimensional ℝ X] hin hK hL in
/-- The derivatives of `½ (f + g) - Λ + k`. -/
private theorem fderiv_half_add {f g : X → ℂ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (Λ : X →L[ℝ] ℂ) (k : ℂ) :
    fderiv ℝ (fun c ↦ (2 : ℝ)⁻¹ • (f c + g c) - Λ c + k) 0 =
        (2 : ℝ)⁻¹ • (fderiv ℝ f 0 + fderiv ℝ g 0) - Λ ∧
      fderiv ℝ (fderiv ℝ fun c ↦ (2 : ℝ)⁻¹ • (f c + g c) - Λ c + k) 0 =
        (2 : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ f) 0 + fderiv ℝ (fderiv ℝ g) 0) := by
  have h {c : X} (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
      fderiv ℝ (fun c ↦ (2 : ℝ)⁻¹ • (f c + g c) - Λ c + k) c =
        (2 : ℝ)⁻¹ • (fderiv ℝ f c + fderiv ℝ g c) - Λ :=
    ((((hf.hasFDerivAt.add hg.hasFDerivAt).const_smul (2 : ℝ)⁻¹).sub
      Λ.hasFDerivAt).add_const k).fderiv
  refine ⟨h hf.differentiableAt hg.differentiableAt, ?_⟩
  have he : fderiv ℝ (fun c ↦ (2 : ℝ)⁻¹ • (f c + g c) - Λ c + k) =ᶠ[𝓝 0]
      fun c ↦ (2 : ℝ)⁻¹ • (fderiv ℝ f c + fderiv ℝ g c) - Λ := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with c h₁ h₂ using
      h h₁.differentiableAt h₂.differentiableAt
  rw [he.fderiv_eq]
  exact (((hf.fderiv.differentiableAt.hasFDerivAt.add
    hg.fderiv.differentiableAt.hasFDerivAt).const_smul (2 : ℝ)⁻¹).sub_const Λ).fderiv

omit hin in
/-- The form of the step is analytic in the current at `j = 0`. -/
theorem analyticAt_unitFormWith_stepG1With_current :
    AnalyticAt ℝ (fun c ↦ unitFormWith d
      (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c))) H₁ (κ c) B B') 0 := by
  simp only [unitFormWith_stepG1With_eq]
  have h := Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ (d.embed B) (d.embed B')
  have h' := Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ (d.embed B') (d.embed B)
  exact (((h.add h').const_smul (c := (2 : ℝ)⁻¹)).sub
    ((currentClm H₁ κ B B' + currentClm H₁ κ B' B).analyticAt 0)).add analyticAt_const

/-- **The first derivative of the form of the step in the current**, at `j = 0` (Supplement
`S-prop:current-terms`(d)): the part linear in the current. -/
theorem fderiv_unitFormWith_stepG1With_current (u : X) :
    fderiv ℝ (fun c ↦ unitFormWith d
        (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c))) H₁ (κ c) B B') 0 u =
      stepVertexForm hG d φ H₁ (κ u) B B' := by
  simp only [unitFormWith_stepG1With_eq]
  rw [(fderiv_half_add (Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ _ _)
    (Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ _ _) _ _).1]
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply,
    Data.fderiv_pairLB_blockOperatorOf_current hK hL]
  rw [Data.pairLB_stepInsertion_comm hin hK hL _ (d.embed B'), stepVertexForm_apply, ← two_smul ℝ,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rfl

/-- **The second derivative of the form of the step in the current**, at `j = 0` (Supplement
`S-prop:current-terms`(d), `V_2`): the two orders of the insertions, once each.  The term of the
derivative of `H₁` in the current is absent, as `H₁` is frozen. -/
theorem fderiv_fderiv_unitFormWith_stepG1With_current (u v : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ unitFormWith d
        (blockOperatorOf hG d.S d.pair (d.pair.stepG1With hG φ (κ c))) H₁ (κ c) B B') 0 u v =
      -stepVertexForm₂ hG d φ (κ u) (κ v) B B' - stepVertexForm₂ hG d φ (κ v) (κ u) B B' := by
  simp only [unitFormWith_stepG1With_eq]
  rw [(fderiv_half_add (Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ _ _)
    (Data.analyticAt_pairLB_blockOperatorOf_current hK hL κ _ _) _ _).2]
  simp only [_root_.smul_apply, _root_.add_apply,
    Data.fderiv_fderiv_pairLB_blockOperatorOf_current hK hL]
  rw [Data.pairLB_stepInsertion₂_comm hin hK hL _ _ (d.embed B'),
    Data.pairLB_stepInsertion₂_comm hin hK hL _ _ (d.embed B'), stepVertexForm₂_apply,
    stepVertexForm₂_apply, Complex.real_smul]
  push_cast
  ring

end Deriv

end CoreLean.WilsonLoop
