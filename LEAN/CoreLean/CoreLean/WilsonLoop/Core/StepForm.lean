module

public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Core.UnitFormWith

/-!
# The form of a step with an independent current

Supplement `S-prop:current-terms`, step (b): for a fine `1`-form `j`, `Δ^{(k)}(U, j)` is the form
`S-eq:step-form` of the unit lattice (Core `def:unit-form`(ii), `eq:unit-form`),

`⟨B', Δ^{(k)} B'⟩ = ⟨B', ((Q G_1 Q^*)⁻¹ - 𝖺) B'⟩ - 2 ⟨H_1 h_B C̃^{(2)}(B'), J⟩ + 𝐆^{(2)}(B')`,

with `G_1⁻¹` replaced by `h + DRD^* + 𝖺Q^*Q + X(U, j)` (`PairConcrete.Data.stepG1`) and `J` by
`j`; by step (a), `Δ^{(k)}(U, J(U)) = Δ^{(k)}(U)`.  Here the operator `H_1` of the second term is
kept at the current of the pair, `H₁(U, J(U))`, where the source would read `H₁(U, j)`: a tentative
correction of the source, which leaves the form at `j = 0` and `j = J(U)` unchanged, so that
`S-prop:current-terms`(c) can hold on the cosets `𝒪 ≠ ℤp` (checked numerically in a model; the
analyticity is the sorried leaves of `Core/StepFormTermsAnalytic.lean`; see `stepUnitForm`).

The form `eq:unit-form` reads the pair through the operator `G_1`, with
`H_1 = G_1 Q^*(Q G_1 Q^*)⁻¹`, and through the current in the pairing of its second term.  This
file defines it for an arbitrary operator `G₁` on the fine `1`-forms and an arbitrary current `j`
(`unitFormOf`), with the inverse of `Q G₁ Q^*` taken block by block (the compressed Drazin
inverse, `CompressedInverse.cdrazin`), proves that the form of the unit lattice is its instance at
the operator `G_1` and the current `J` of the pair where `Q G_1 Q^*` is invertible
(`unitForm_eq_unitFormOf`), and defines `Δ^{(k)}(U, j)` through the form for given operators
(`unitFormWith`) at the operator `(Q G₁(U, j) Q^*)⁻¹ - 𝖺`, the operator `H₁(U, J(U))` and `j`; it
is `unitFormOf` at `G₁(U, j)` and `j` for `j = J(U)` and `j = 0`.

## Main definitions

* `CoreLean.PairConcrete.blockOperatorOf hG S d G₁`: `(Q G₁ Q^*)⁻¹ - 𝖺` for an operator `G₁`
  (the compressed Drazin inverse), `PairConcrete.blockOperator` at `G₁ = G_1` where
  `Q G_1 Q^*` is invertible.
* `CoreLean.WilsonLoop.unitFormOf hG d G₁ j`: the symmetric bilinear form whose diagonal is
  `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`, `H₁ = G₁ Q^*(Q G₁ Q^*)⁻¹`.
* `CoreLean.WilsonLoop.stepUnitForm hG d j`: `Δ^{(k)}(U, j)` of `S-prop:current-terms`(b), with
  `H_1` frozen at the current of the pair in its second term (a tentative correction of the
  source, see its docstring).

## Main statements

* `CoreLean.WilsonLoop.unitForm_eq_unitFormOf`: `unitForm hG d` is `unitFormOf` at the operator
  `G_1` and the current `J` of the pair, where `Q G_1 Q^*` is invertible.
* `CoreLean.WilsonLoop.unitFormOf_self`: the diagonal of `unitFormOf`.
* `CoreLean.WilsonLoop.stepUnitForm_self_current`, `stepUnitForm_zero`: at `j = J` and at `j = 0`
  the form of the step is `unitFormOf` at `G₁(U, j)` and `j`.
* `CoreLean.WilsonLoop.isSymm_stepUnitForm`: the form of the step is symmetric.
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
* **`unitFormWith`.**  `unitFormOf` and the form of the unit lattice are both instances of
  `unitFormWith` (`Core/UnitFormWith.lean`), the form for given operators `(Q G₁ Q^*)⁻¹ - 𝖺`, `H₁`
  and a given current, so that their diagonals, their symmetry and their changes of variables are
  proved once.  `UnitForm.lean` is on HOLD for the maintainers and is left as it is; its lemmas
  `unitForm_self` and `isSymm_unitForm` repeat the instances of `unitFormWith_self` and
  `isSymm_unitFormWith`.  When the HOLD lifts, `unitForm` is to be defined as `unitFormWith` at
  the operators of the pair (or as `unitFormOf hG d (G1 d.S hG d.pair) d.J`, with `G_1` by the
  compressed Drazin inverse), and these duplicates removed.

## References

* Supplement `S-prop:current-terms` (steps (a), (b)), `S-eq:step-form`, `S-eq:g-one-inverse`.
* Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv).
-/

@[expose] public section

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

/-- **The form of the unit lattice for an operator `G₁` and a current `j`** (Core
`def:unit-form`(ii), `eq:unit-form`; Supplement `S-eq:step-form`): the symmetric bilinear form
whose diagonal is `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`
(`unitFormOf_self`), with `H₁ = G₁ Q^*(Q G₁ Q^*)⁻¹` (`CompressedInverse.hdrazin`) and the rest
read at the pair of the data: `unitFormWith` at these operators; the inverse of `Q G₁ Q^*` is the
compressed Drazin inverse.  At the
operator `G_1` and the current `J` of the pair it is `unitForm` where `Q G_1 Q^*` is invertible
(`unitForm_eq_unitFormOf`). -/
def unitFormOf (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    BilinForm ℂ (Form1 N (L * m)) :=
  unitFormWith d (blockOperatorOf hG d.S d.pair G₁)
    (hdrazin (piFun hG (LBond d.S)) G₁ (Qseq d.S d.pair.inN d.pair.log d.pair.U)
      (QseqStar d.S d.pair.inN d.pair.log d.pair.U)) j

/-- The form of the unit lattice is `unitFormOf` at the operator `G_1` and the current `J` of the
pair, where `Q G_1 Q^*` is invertible on the compressed functions. -/
theorem unitForm_eq_unitFormOf (h : IsUnit (ckern (piFun hG (LBond d.S))
      (Qseq d.S d.pair.inN d.pair.log d.pair.U ∘ₗ G1 d.S hG d.pair ∘ₗ
        QseqStar d.S d.pair.inN d.pair.log d.pair.U))) :
    unitForm hG d = unitFormOf hG d (G1 d.S hG d.pair) d.J := by
  rw [unitForm_eq_unitFormWith, unitFormOf, ← blockOperator_eq_blockOperatorOf hG d.S d.pair h,
    hdrazin_eq_Hop_of_isUnit h]
  rfl

/-- **`Δ^{(k)}(U, j)`** (Supplement `S-prop:current-terms`(b), corrected): the form
`S-eq:step-form` with `G_1⁻¹` replaced by `h + DRD^* + 𝖺Q^*Q + X(U, j)` (`PairConcrete.Data.stepG1`)
in its first term, and `J` by `j` in its second, whose operator `H_1` is frozen at the current of
the pair, `H_1(U, J(U))` (`PairConcrete.Data.stepH1` at `d.J`):

`⟨B, Δ B⟩ = ⟨B, ((Q G₁(U, j) Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H₁(U, J(U)) h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`.

At `j = J(U)` it is `unitFormOf` at `G₁(U, J(U))` (`stepUnitForm_self_current`), the form of the
unit lattice (`stepUnitForm_current`); at `j = 0` the second term vanishes and it is `unitFormOf`
at `G₁(U, 0)` (`stepUnitForm_zero`).

**Deviation from the source (tentative source error).**  The Supplement replaces `G_1` by
`G₁(U, j)` throughout, so that `H_1 = H₁(U, j)` in the second term.  Then, on a coset `𝒪 ≠ ℤp`,
the second term reads `H₁(U, j)` on the coset `ℤp` (through `C̃^{(2)}`, `𝒪 - 𝒪 = ℤp`), where
`h + K(U, j) = 𝐇 + K(U, j - J(U))` jumps at `U = 1` by "Cosets", and `𝓕(U, j)` is not `C¹` in
`(U, j)` at `(1, 0)`, against `S-prop:current-terms`(c); this was checked numerically on an
`SU(2)` model on a `4 × 4` torus (nonlinear directional derivatives, a jump of order one of
`G₁(U, j)⁻¹` on `ℤp` along `j = κ t`, none along `j = J(U)` or `j = 0`).  Freezing `H_1` at
`(U, J(U))`, as the source does for `H` in `Δ^{(2)}_π(U, j)`, leaves the form at `j = 0` and at
`j = J(U)` unchanged, hence `S-eq:current-term-determinant`, `𝓕(U, 0)` and `𝓕(U, J(U))`;
`G₁(U, j)` then enters only on the blocks of the cosets `𝒪 ≠ ℤp`.  In step (d) of the proof,
`V_2(j)` loses the quadratic part `-2 ⟨∂_j H₁[j] h C̃^{(2)}(B'), j⟩`; `V(1, j)` is unchanged, as
`J(1) = 0`; and `Θ(U)` reads `H₁(U, J(U))` in place of `H₁(U, 0)`, so that `Θ_1` gains the term
of `∂_j H₁[𝐇(1) A₁]` (`∂J(1)[A₁] = 𝐇(1) A₁`), an insertion of `X(1, 𝐇(1) A₁)` of degree at most
`1`, as the term `K(1, 𝐇(1) A₁)` of `∂_U h(1)[A₁]` is. -/
def stepUnitForm (j : Form1 N (SequenceAverages.N0 d.S)) : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormWith d (blockOperatorOf hG d.S d.pair (d.pair.stepG1 hG j)) (d.pair.stepH1 hG d.J) j

/-- **At the current of the pair, `Δ^{(k)}(U, J)` is `unitFormOf` at `G₁(U, J)` and `J`**: the
frozen `H_1` is that of `G₁(U, J)`. -/
theorem stepUnitForm_self_current :
    stepUnitForm hG d d.J = unitFormOf hG d (d.pair.stepG1 hG d.J) d.J :=
  rfl

/-- **At the current `0`, `Δ^{(k)}(U, 0)` is `unitFormOf` at `G₁(U, 0)` and `0`**: the second
term vanishes, whatever the operator `H_1` (`unitFormWith_zero_current`). -/
theorem stepUnitForm_zero :
    stepUnitForm hG d 0 = unitFormOf hG d (d.pair.stepG1 hG 0) 0 :=
  unitFormWith_zero_current _ _ _

/-- `Δ^{(k)}(U, j)` is symmetric. -/
theorem isSymm_stepUnitForm (j : Form1 N (SequenceAverages.N0 d.S)) :
    (stepUnitForm hG d j).IsSymm :=
  isSymm_unitFormWith

variable {hG d}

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
        unitGaugeForm L d.config d.gaugeSites B B :=
  unitFormWith_self B

omit [NeZero N] in
/-- `unitFormOf` is symmetric. -/
theorem isSymm_unitFormOf (G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 d.S)))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    (unitFormOf hG d G₁ j).IsSymm :=
  isSymm_unitFormWith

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
