module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.DirichletTorus

/-!
# The quadratic term of the least action in the layer data

## Main definitions

* `dataActionForm` is the bracket of Core `eq:data-expansion` on constraint rows.
* `DomainSeq.dataActionBracket` evaluates it on a variation of one layer.

## Implementation notes

Use the Dirichlet inverse on the retained rows, extended by zero. The torus operator
`PairConcrete.blockOperator` inverts on *all* rows. We take the inner domain `ΩD = W°`
as an argument and keep the current independent of the configuration so that the same
form can be used along the complex line in `lem:free-hessian`.

## References

Core, `lem:data-action`(iii), `eq:data-expansion`, `eq:constraint-forms`,
`def:landau-operators`(iv), `lem:free-hessian`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages ConcretePairing PairConcrete WalkLocal GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The second pairing of Core `eq:data-expansion`, with the weights of
`eq:constraint-forms`. This also allows rows at different spacings. -/
theorem PairConcrete.pairLB_constraintMul {S : SeqDom} (d : PairConcrete.Data S N)
    (μ : LBond S → Mat) :
    pairLB S N μ (constraintMul S d μ) =
      d.aa * ∑ c, (c.ac : ℂ) ^ 2 * ntr (μ c * μ c) := by
  rw [pairLB_symm, Finset.mul_sum]
  change wpair (fun c : LBond S ↦ ((c.ac ^ 4 : ℝ) : ℂ)) _ _ = _
  rw [wpair_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ((c.ac ^ 4 : ℝ) : ℂ) * ntr (((d.aa : ℂ) * ((c.ac : ℂ) ^ 2)⁻¹) • μ c * μ c) = _
  rw [Matrix.smul_mul, ntr_smul, Complex.ofReal_pow]
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  field_simp

namespace WilsonLoop

section Rows

variable [NeZero N] {S : SeqDom} (ΩD : Set (Tor (ellT S.L S.mT)))
  (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))

/-- **The bracket on constraint rows** (Core `eq:data-expansion`), with `𝖺 = 1` as in
`thm:landau-operators`. The constraint rows in the expansion vanish off the retained
bonds of `ΩD`. We use the complex bilinear pairing also at complex pairs `(U,J)`. -/
def dataActionForm (μ : LBond S → Mat) : ℂ :=
  pairLB S N μ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U J) μ) -
    pairLB S N μ (constraintMul S (retainedFunctionalData ΩD U J) μ)

/-- **The two terms of the bracket** (Core `eq:data-expansion`). -/
theorem dataActionForm_eq_sub_sum (μ : LBond S → Mat) :
    dataActionForm hG ΩD U J μ =
      pairLB S N μ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U J) μ) -
        ∑ c, (c.ac : ℂ) ^ 2 * ntr (μ c * μ c) := by
  rw [dataActionForm, pairLB_constraintMul]
  simp only [Complex.ofReal_one, one_mul]

/-- Two brackets of the same variation differ by their inverse terms, as the term with `𝖺` of
Core `eq:data-expansion` does not depend on the pair (`lem:free-hessian`). -/
theorem dataActionForm_sub_dataActionForm (U U' : Config N (SequenceAverages.N0 S))
    (J J' : Form1 N (SequenceAverages.N0 S)) (μ : LBond S → Mat) :
    dataActionForm hG ΩD U J μ - dataActionForm hG ΩD U' J' μ =
      pairLB S N μ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U J) μ) -
        pairLB S N μ (retainedLayerInverseL hG ΩD U' (dirichletG1 hG ΩD U' J') μ) := by
  rw [dataActionForm_eq_sub_sum, dataActionForm_eq_sub_sum, sub_sub_sub_cancel_right]

end Rows

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R)

/-- The constraint `𝔟 = a_j⁻¹ δ` on layer `j`, extended by zero to the other rows
(Core `lem:data-action`(iii)). -/
def layerConstraint (j : ℕ) :
    (Fin 4 × Site (S.cellNum j) → LieSpace hG) →L[ℝ] (LBond D.toSeqDom → Mat) :=
  (S.spacing j)⁻¹ • D.layerRows hG j

/-- The value of the constraint on its layer (Core `eq:data-expansion`). -/
@[simp]
theorem layerConstraint_toLBond {j : ℕ} (hj : j ≤ S.k)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) (b) (hb : b ∈ D.layerBonds j hj) :
    D.layerConstraint hG j δ (D.toLBond hj b hb) = (S.spacing j)⁻¹ • LieSpace.val (δ b) := by
  simp only [layerConstraint, smul_apply, Pi.smul_apply, layerRows_apply,
    lieRows_toLBond, Pi.single_eq_same]

/-- The rows of `𝔟 = a_j⁻¹ δ` on the other layers are zero by definition. The constraint field of
the variation `e^{itδ} V₀` of the data in Core `lem:data-action`(iii) need not vanish there
(`constraintField_next_layer_ne_zero`). -/
theorem layerConstraint_eq_zero {j : ℕ} (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    {c : LBond D.toSeqDom} (h : c.scale ≠ j) : D.layerConstraint hG j δ c = 0 := by
  simp only [layerConstraint, smul_apply, Pi.smul_apply, layerRows_apply, lieRows_apply,
    Pi.single_eq_of_ne h, Pi.zero_apply, map_zero, smul_zero]

/-- **The bracket of `eq:data-expansion` at a base configuration and a layer** (Core
`lem:data-action`(iii)). Take `J = J(U)` for the least action and `J = 0` for the pure
gauge in `lem:free-hessian`. The field `δ` is read on the bonds of the layer. -/
def dataActionBracket [NeZero N] (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 D.toSeqDom))
    (J : Form1 N (SequenceAverages.N0 D.toSeqDom)) (j : ℕ)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) : ℂ :=
  dataActionForm (S := D.toSeqDom) hG ΩD U J (D.layerConstraint hG j δ)

end DomainSeq

end WilsonLoop

end CoreLean
