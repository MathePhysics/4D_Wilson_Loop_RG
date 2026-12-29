module

public import CoreLean.PairConcrete

/-!
# Upstream's symmetric operator of a bilinear form is Mathlib's `symmCompOfNondegenerate`

Upstream's concrete layer (`PairConcrete.lean`) defines the operators `Δ'_π` and `Δ^{(2)}` of
`def:landau-operators` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) from their quadratic
forms through `PairConcrete.symOp BE hE β`, the operator `S` with
`BE(S A, B) = ½ (β(A, B) + β(B, A))`.  Our operators of forms on fluctuation fields
(`CoreLean.WilsonLoop.formOperator`, `Core/FluctuationGaussian.lean`) are Mathlib's
`LinearMap.BilinForm.symmCompOfNondegenerate`.  This file identifies the two, so that the generic
lemmas on `symmCompOfNondegenerate` (`LinearMap.BilinForm.isUnit_symmCompOfNondegenerate`,
`LinearMap.BilinForm.ringInverse_symmCompOfNondegenerate`) apply to upstream's operators.

## Main statements

* `CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate`: `symOp BE hE β` is the operator of the
  symmetrisation `½ (β + β^T)` relative to `BE`, by definition.
* `CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate_of_isSymm`: for a symmetric `β` it is
  the operator of `β` itself.
* `CoreLean.PairConcrete.H1_eq_blockFormInverse`: `H_1 = G_1 Q^* (Q G_1 Q^*)^{-1}`.

## Main definitions

* `CoreLean.PairConcrete.blockFormInverse hG S d`: `(Q G_1 Q^*)^{-1}` at a pair, the compressed
  inverse of upstream (`def:landau-operators`(iv)).
* `CoreLean.PairConcrete.constraintMul S d`: the constant `𝖺` of the constraint forms as an
  operator on the functions on the bonds of the layers, the middle factor of upstream's
  `constraintOp = Q^* 𝖺 Q` (`constraintOp_eq_comp_constraintMul`).
* `CoreLean.PairConcrete.blockOperator hG S d`: `(Q G_1 Q^*)^{-1} - 𝖺`, the operator of the first
  term of `eq:unit-form`.

## References

* Core, `def:landau-operators`(i), (iii), (iv), `eq:constraint-forms`, `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace PairConcrete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {BE : LinearMap.BilinForm ℂ E} {hE : BE.Nondegenerate} {β : LinearMap.BilinForm ℂ E}

/-- **Upstream's symmetric operator of a bilinear form** is Mathlib's operator
`symmCompOfNondegenerate` of its symmetrisation `½ (β + β^T)` relative to `BE`. -/
theorem symOp_eq_symmCompOfNondegenerate :
    symOp BE hE β =
      LinearMap.BilinForm.symmCompOfNondegenerate ((2 : ℂ)⁻¹ • (β + β.flip)) BE hE :=
  rfl

/-- **For a symmetric bilinear form**, upstream's symmetric operator is the operator of the form
itself relative to `BE`. -/
theorem symOp_eq_symmCompOfNondegenerate_of_isSymm (hβ : β.IsSymm) :
    symOp BE hE β = LinearMap.BilinForm.symmCompOfNondegenerate β BE hE := by
  have hflip : β.flip = β := LinearMap.BilinForm.isSymm_iff_flip.1 hβ
  rw [symOp_eq_symmCompOfNondegenerate, hflip, ← two_smul ℂ β, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### `(Q G_1 Q^*)^{-1}` and the constant of the constraint forms -/

section BlockForm

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages CompressedInverse
  SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (d : Data S N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`(Q G_1 Q^*)^{-1}`** at a pair (Core, `def:landau-operators`(iv)): the inverse, compressed
to the functions on the bonds of the layers with values in `𝔤^c`, which enters
`H_1 = G_1 Q^*(Q G_1 Q^*)^{-1}` (`H1_eq_blockFormInverse`). -/
def blockFormInverse : Module.End ℂ (LBond S → Mat) :=
  cinv (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U)

/-- `H_1 = G_1 Q^* (Q G_1 Q^*)^{-1}`. -/
theorem H1_eq_blockFormInverse :
    H1 S hG d = G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U ∘ₗ blockFormInverse hG S d :=
  rfl

/-- **The constant `𝖺` of the constraint forms** (Core, `eq:constraint-forms`) as an operator on
the functions on the bonds of the layers: for the pairing `Σ_c a_c⁴ tr μ(c) μ'(c)`, the form
`⟨μ, 𝖺 μ⟩ = 𝖺 Σ_c a_c² tr μ(c)²` is the multiplication by `𝖺 a_c^{-2}`. -/
def constraintMul : Module.End ℂ (LBond S → Mat) :=
  mulW fun c : LBond S ↦ (d.aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹

omit [NeZero N] in
/-- Upstream's constraint operator is `Q^* 𝖺 Q`. -/
theorem constraintOp_eq_comp_constraintMul :
    constraintOp S d.inN d.log d.U d.aa =
      QseqStar S d.inN d.log d.U ∘ₗ constraintMul S d ∘ₗ Qseq S d.inN d.log d.U :=
  rfl

/-- **The operator `(Q G_1 Q^*)^{-1} - 𝖺`** of the first term of `eq:unit-form`, on the functions
on the bonds of the layers. -/
def blockOperator : Module.End ℂ (LBond S → Mat) :=
  blockFormInverse hG S d - constraintMul S d

end BlockForm

end PairConcrete

end CoreLean
