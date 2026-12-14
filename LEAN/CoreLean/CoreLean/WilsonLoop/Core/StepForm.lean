import CoreLean.WilsonLoop.Core.StepOperators
import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The form of a step with an independent current

Supplement `S-prop:current-terms`, step (b): for a fine `1`-form `j`, `Δ^{(k)}(U, j)` is the form
`S-eq:step-form` of the unit lattice (Core `def:unit-form`(ii), `eq:unit-form`),

`⟨B', Δ^{(k)} B'⟩ = ⟨B', ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩ - 2 ⟨H_1 h_B C̃^{(2)}(B'), J⟩ + 𝐆^{(2)}(B')`,

with `G_1⁻¹` replaced by `h + DRD^* + 𝖺Q^*Q + X(U, j)` (`PairConcrete.Data.stepG1`) and `J` by
`j`; by step (a), `Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`.

The form `eq:unit-form` reads the pair through the operator `G_1`, with
`H_1 = G_1 Q^*(Q G_1 Q^*)⁻¹`, and through the current in the pairing of its second term.  This
file defines it for an arbitrary operator `G₁` on the fine `1`-forms and an arbitrary current `j`
(`unitFormOf`), with the inverse of `Q G₁ Q^*` taken block by block (the compressed Drazin
inverse, `CompressedInverse.cdrazin`), proves that the form of the unit lattice is its instance at
the operator `G_1` and the current `J` of the pair where `Q G_1 Q^*` is invertible
(`unitForm_eq_unitFormOf`), and defines `Δ^{(k)}(U, j)` as its instance at `G_1(U, j)` and `j`.

## Main definitions

* `CoreLean.PairConcrete.blockOperatorOf hG S d G₁`: `(Q G₁ Q^*)⁻¹ - 𝖺` for an operator `G₁`
  (the compressed Drazin inverse), `PairConcrete.blockOperator` at `G₁ = G_1` where
  `Q G_1 Q^*` is invertible.
* `CoreLean.WilsonLoop.unitFormOf hG d G₁ j`: the symmetric bilinear form whose diagonal is
  `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`, `H₁ = G₁ Q^*(Q G₁ Q^*)⁻¹`.
* `CoreLean.WilsonLoop.stepUnitForm hG d j`: `Δ^{(k)}(U, j)` of `S-prop:current-terms`(b).

## Main statements

* `CoreLean.WilsonLoop.unitForm_eq_unitFormOf`: `unitForm hG d` is `unitFormOf` at the operator
  `G_1` and the current `J` of the pair, where `Q G_1 Q^*` is invertible.
* `CoreLean.WilsonLoop.unitFormOf_self`: the diagonal of `unitFormOf`.
* `CoreLean.WilsonLoop.stepUnitForm_current`: **`Δ^{(k)}(U, J(U))` is `unitFormOf` at `G_1` and
  `J`**, both with Drazin inverses, at a configuration in `G^c` with the current `J(U)`, and
  `stepUnitForm_current_eq_unitForm`: it is **`Δ^{(k)}(U)`** where the inverses of Core
  `def:landau-operators`(iv) exist (`PairConcrete.Data.LandauInvertible`).

## Implementation notes

* **Inverses taken block by block.**  Supplement `S-sec:symbols` takes the inverses fibre by
  fibre, and near `U = 1` the compressed operators may be singular on the coset `ℤp` while
  invertible on the others; upstream's compressed inverse `cinv` then vanishes on every block.
  `unitFormOf` therefore uses the compressed Drazin inverse of `Q G₁ Q^*`, and `G_1(U, j)` that of
  `G_1(U, j)⁻¹` (`PairConcrete.Data.stepG1`); they are upstream's inverses where those exist.
  These are the outer inverses only: `G_1(U, j)⁻¹` still contains upstream's global compressed
  inverses (see the implementation notes of `Core/StepOperators.lean`).
* `UnitForm.lean` is on HOLD for the maintainers and is left as it is; its lemmas
  `unitForm_self` and `isSymm_unitForm` repeat the instances of `unitFormOf_self` and
  `isSymm_unitFormOf` at `G₁ = G_1`, `j = J`.  When the HOLD lifts, `unitForm` is to be defined
  as `unitFormOf hG d (G1 d.S hG d.pair) d.J`, with `G_1` by the compressed Drazin inverse, and
  these duplicates removed.

## References

* Supplement `S-prop:current-terms` (steps (a), (b)), `S-eq:step-form`, `S-eq:g-one-inverse`.
* Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv).
-/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### `(Q G₁ Q^*)⁻¹ - 𝖺` for an operator `G₁` -/

namespace PairConcrete

open Lattices SequenceIndex SequenceAverages CompressedInverse SequenceOperators

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (d : Data S N)
  (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))

/-- **`(Q G₁ Q^*)⁻¹ - 𝖺`** for an operator `G₁` on the fine `1`-forms, on the functions on the
bonds of the layers, with the compressed Drazin inverse (`CompressedInverse.cdrazin`), so that it
is taken block by block; at `G₁ = G_1` it is `blockOperator` where `Q G_1 Q^*` is invertible
(`blockOperator_eq_blockOperatorOf`). -/
def blockOperatorOf : Module.End ℂ (LBond S → Mat) :=
  cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ QseqStar S d.inN d.log d.U) -
    constraintMul S d

/-- Upstream's `(Q G_1 Q^*)⁻¹ - 𝖺` is `blockOperatorOf` at the operator `G_1` of the pair, where
`Q G_1 Q^*` is invertible on the compressed functions. -/
theorem blockOperator_eq_blockOperatorOf (h : IsUnit (ckern (piFun hG (LBond S))
      (Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U))) :
    blockOperator hG S d = blockOperatorOf hG S d (G1 S hG d) := by
  rw [blockOperatorOf, cdrazin_eq_cinv_of_isUnit h]
  rfl

end PairConcrete

/-! ### The form of the unit lattice for an operator `G₁` and a current `j` -/

namespace WilsonLoop

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages CompressedInverse
  SequenceOperators PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- The bilinear form whose diagonal is
`⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`; `unitFormOf` is its
symmetrisation. -/
def unitFormSumOf (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    BilinForm ℂ (Form1 N (L * m)) :=
  (pairLB d.S N).compl₁₂ d.embed (blockOperatorOf hG d.S d.pair G₁ ∘ₗ d.embed) -
    (2 : ℂ) • (unitC2Bilin d.r L d.config).compr₂
      ((pairForm1 (aC d.S)).flip j ∘ₗ
        hdrazin (piFun hG (LBond d.S)) G₁ (Qseq d.S d.pair.inN d.pair.log d.pair.U)
          (QseqStar d.S d.pair.inN d.pair.log d.pair.U) ∘ₗ
        d.embed ∘ₗ (unitH d.r L d.config d.sets.coarse).toLinearMap) +
    unitGaugeForm L d.config d.gaugeSites

/-- **The form of the unit lattice for an operator `G₁` and a current `j`** (Core
`def:unit-form`(ii), `eq:unit-form`; Supplement `S-eq:step-form`): the symmetric bilinear form
whose diagonal is `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`
(`unitFormOf_self`), with `H₁ = G₁ Q^*(Q G₁ Q^*)⁻¹` (`CompressedInverse.hdrazin`) and the rest
read at the pair of the data; the inverse of `Q G₁ Q^*` is the compressed Drazin inverse.  At the
operator `G_1` and the current `J` of the pair it is `unitForm` where `Q G_1 Q^*` is invertible
(`unitForm_eq_unitFormOf`). -/
def unitFormOf (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    BilinForm ℂ (Form1 N (L * m)) :=
  (2 : ℂ)⁻¹ • (unitFormSumOf hG d G₁ j + (unitFormSumOf hG d G₁ j).flip)

/-- The form of the unit lattice is `unitFormOf` at the operator `G_1` and the current `J` of the
pair, where `Q G_1 Q^*` is invertible on the compressed functions. -/
theorem unitForm_eq_unitFormOf (h : IsUnit (ckern (piFun hG (LBond d.S))
      (Qseq d.S d.pair.inN d.pair.log d.pair.U ∘ₗ G1 d.S hG d.pair ∘ₗ
        QseqStar d.S d.pair.inN d.pair.log d.pair.U))) :
    unitForm hG d = unitFormOf hG d (G1 d.S hG d.pair) d.J := by
  rw [unitFormOf, unitFormSumOf, ← blockOperator_eq_blockOperatorOf hG d.S d.pair h,
    hdrazin_eq_Hop_of_isUnit h]
  rfl

/-- **`Δ^{(k)}(U, j)`** (Supplement `S-prop:current-terms`(b)): the form `S-eq:step-form` with
`G_1⁻¹` replaced by `h + DRD^* + 𝖺Q^*Q + X(U, j)` (`PairConcrete.Data.stepG1`) and `J` by `j`.
At `j = J(U)` it is the form of the unit lattice (`stepUnitForm_current`). -/
def stepUnitForm (j : Form1 N (SequenceAverages.N0 d.S)) : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormOf hG d (d.pair.stepG1 hG j) j

variable {hG d}

omit [NeZero N] in
/-- The value of `unitFormOf`: the mean of the values of `unitFormSumOf` at `(B, B')` and
`(B', B)`. -/
theorem unitFormOf_apply (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S))
    (B B' : Form1 N (L * m)) :
    unitFormOf hG d G₁ j B B' =
      (2 : ℂ)⁻¹ * (unitFormSumOf hG d G₁ j B B' + unitFormSumOf hG d G₁ j B' B) := by
  simp [unitFormOf, LinearMap.BilinForm.flip_apply, mul_add]

omit [NeZero N] in
/-- **`S-eq:step-form`** for an operator `G₁` and a current `j`:
`⟨B, Δ B⟩ = ⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`. -/
theorem unitFormOf_self (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S))
    (B : Form1 N (L * m)) :
    unitFormOf hG d G₁ j B B =
      pairLB d.S N (d.embed B) (blockOperatorOf hG d.S d.pair G₁ (d.embed B)) -
        2 * pairForm1 (aC d.S) (hdrazin (piFun hG (LBond d.S)) G₁
          (Qseq d.S d.pair.inN d.pair.log d.pair.U) (QseqStar d.S d.pair.inN d.pair.log d.pair.U)
          (d.embed (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config B)))) j +
        unitGaugeForm L d.config d.gaugeSites B B := by
  rw [unitFormOf_apply, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  simp only [unitFormSumOf, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, unitC2Bilin_self,
    ContinuousLinearMap.coe_coe, smul_eq_mul]
  rfl

omit [NeZero N] in
/-- `unitFormOf` is symmetric. -/
theorem isSymm_unitFormOf (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    (unitFormOf hG d G₁ j).IsSymm :=
  ⟨fun B B' ↦ by rw [unitFormOf_apply, unitFormOf_apply, add_comm]⟩

/-- **`Δ^{(k)}(U, J(U))` is the form of the unit lattice at `G_1`** (Supplement
`S-prop:current-terms`(b), from step (a)): at a configuration in `G^c` whose current is `J(U)`,
the form of the step at the current is `unitFormOf` at `G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` and `J`,
both inverses being compressed Drazin inverses; it is the form of the unit lattice where they are
upstream's compressed inverses (`stepUnitForm_current_eq_unitForm`). -/
theorem stepUnitForm_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC d.S) hG d.U) :
    stepUnitForm hG d d.J = unitFormOf hG d (cdrazin (piF1 hG d.pair.ΩD)
      (DA d.S hG d.pair - DeltaPi d.S hG d.pair - Delta2pi d.S hG d.pair)) d.J :=
  congrArg (unitFormOf hG d · d.J) (Data.stepG1_current (d := d.pair) hU hJ)

/-- **`Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`** (Supplement `S-prop:current-terms`(b), from step (a)): at
a configuration in `G^c` whose current is `J(U)`, where the inverses of Core
`def:landau-operators`(iv) exist (`PairConcrete.Data.LandauInvertible`), the form of the step at the
current is the form of the unit lattice. -/
theorem stepUnitForm_current_eq_unitForm (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC d.S) hG d.U) (h : d.pair.LandauInvertible hG) :
    stepUnitForm hG d d.J = unitForm hG d := by
  rw [unitForm_eq_unitFormOf hG d h.isUnit_QG1Q]
  exact congrArg (unitFormOf hG d · d.J)
    (Data.stepG1_current_eq_G1 (d := d.pair) hU hJ h.isUnit_G1)

end WilsonLoop

end CoreLean
