module

public import CoreLean.WilsonLoop.Core.SeqDomReparam
public import CoreLean.WilsonLoop.Core.UnitGaussianNormalisation

/-!
# The form of the unit lattice does not read the block size and separation of the sequence

The data of the form of the unit lattice (Core `def:unit-form`, `UnitFormData`) carry a sequence of
domains in upstream's model, which records a block size `M = L^{m_M}` and a separation `R`
(`Lattices.SeqDom`).  The form reads the sequence only through its domains: through the pair, the
averages `M^n(𝐔)`, the bonds of the layers and the operators `H_1`, `(Q G_1 Q^*)^{-1}` of the pair,
which do not depend on the parameters (`Core/SeqDomReparam.lean`).  This file transports the data
to the sequence with other parameters (`UnitFormData.reparam`) and shows that the form, its real
forms, and the Gaussian normalisation of [WL] `eq:gaussian-normalisation` are unchanged.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.reparam p d`: the data `d` with the sequence of the data
  reparametrised by `p` (`Lattices.SeqDom.reparam`), and the same pair, scale and sets.

## Main statements

* `CoreLean.WilsonLoop.unitForm_reparam`: the form of the unit lattice does not depend on the
  parameters of the sequence.
* `CoreLean.WilsonLoop.unitRealForm_reparam`, `unitFineForm_reparam`,
  `unitGaussianNormalisation_reparam`: nor do the real forms `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩`,
  `B ↦ ⟨B, Δ^{(n)} B⟩`, and the Gaussian normalisation `∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB`.

## References

* Core, `def:unit-form`, `def:sequence`; [WL] `eq:gaussian-normalisation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices MeasureTheory

variable {N : ℕ}

namespace UnitFormData

variable {L m : ℕ} (d : UnitFormData N L m) (p : SeqDom.Params d.S.L d.S.k d.S.mT d.S.Ω)

/-- **The data of the form with the sequence reparametrised** (`Lattices.SeqDom.reparam`): the
sequence of `d` with the block size and the separation `p`, and the pair, the radius, the constant,
the scale and the sets of `d`, which are data of the reparametrised sequence as they stand. -/
def reparam : UnitFormData N L m where
  S := d.S.reparam p
  r := d.r
  U := d.U
  J := d.J
  aa := d.aa
  n := d.n
  nn_eq := d.nn_eq
  sets := d.sets
  gaugeSites := d.gaugeSites

@[simp] theorem reparam_S : (d.reparam p).S = d.S.reparam p := rfl
@[simp] theorem reparam_r : (d.reparam p).r = d.r := rfl
@[simp] theorem reparam_aa : (d.reparam p).aa = d.aa := rfl
@[simp] theorem reparam_n : (d.reparam p).n = d.n := rfl
@[simp] theorem reparam_sets : (d.reparam p).sets = d.sets := rfl
@[simp] theorem reparam_gaugeSites : (d.reparam p).gaugeSites = d.gaugeSites := rfl
theorem reparam_U : (d.reparam p).U = d.U := rfl
theorem reparam_J : (d.reparam p).J = d.J := rfl

/-- The data with the parameters of their own sequence are the data. -/
@[simp]
theorem reparam_params : d.reparam d.S.params = d := rfl

/-- The pair of the reparametrised data is the reparametrised pair. -/
theorem pair_reparam : (d.reparam p).pair = d.pair.reparam p := rfl

/-- **The average `V^{(n)} = M^n(𝐔)` does not depend on the parameters.** -/
@[simp]
theorem config_reparam : (d.reparam p).config = d.config := rfl

/-- The embedding of the forms of the unit lattice into the functions on the bonds of the layers
does not depend on the parameters. -/
theorem embed_reparam : (d.reparam p).embed = d.embed := rfl

end UnitFormData

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m) (p : SeqDom.Params d.S.L d.S.k d.S.mT d.S.Ω)

omit [NeZero (L * m)] in
/-- The first term `⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B'⟩` of the form does not depend on the
parameters. -/
theorem unitFormBlock_reparam : unitFormBlock hG (d.reparam p) = unitFormBlock hG d :=
  congrArg (fun A ↦ (SequenceIndex.pairLB d.S N).compl₁₂ d.embed (A ∘ₗ d.embed))
    (PairConcrete.blockOperator_reparam p d.pair hG)

/-- The second term `⟨H_1 h C̃^{(2)}(B, B'), 𝐉⟩` of the form does not depend on the
parameters. -/
theorem unitFormCurrent_reparam : unitFormCurrent hG (d.reparam p) = unitFormCurrent hG d :=
  congrArg (fun A ↦ (unitC2Bilin d.r L d.config).compr₂
    ((ConcretePairing.pairForm1 (PairConcrete.aC d.S)).flip d.J ∘ₗ A ∘ₗ d.embed ∘ₗ
      (unitH d.r L d.config d.sets.coarse).toLinearMap))
    (PairConcrete.H1_reparam p d.pair hG)

theorem unitFormSum_reparam : unitFormSum hG (d.reparam p) = unitFormSum hG d :=
  congrArg₂ (fun A B ↦ A - (2 : ℂ) • B + unitGaugeForm L d.config d.gaugeSites)
    (unitFormBlock_reparam hG d p) (unitFormCurrent_reparam hG d p)

/-- **The form of the unit lattice does not depend on the block size and the separation of the
sequence** (Core `def:unit-form`): the data reparametrised by any parameters admissible for the
domains of the sequence have the same form. -/
theorem unitForm_reparam : unitForm hG (d.reparam p) = unitForm hG d :=
  congrArg (fun A ↦ (2 : ℂ)⁻¹ • (A + A.flip)) (unitFormSum_reparam hG d p)

omit [NeZero N] in
/-- The projection `C` of the data does not depend on the parameters. -/
theorem UnitFormData.proj_reparam : (d.reparam p).proj = d.proj := rfl

/-- **The form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` does not depend on the parameters of the sequence.** -/
theorem unitRealForm_reparam (T : Finset (Fin 4 × Site (L * m))) :
    unitRealForm hG (d.reparam p) T = unitRealForm hG d T :=
  congrArg (fun A ↦ lieQuadForm hG A d.proj T) (unitForm_reparam hG d p)

/-- The form `B ↦ ⟨B, Δ^{(n)} B⟩` on the functions on `𝖻'` does not depend on the parameters of
the sequence. -/
theorem unitFineForm_reparam : unitFineForm hG (d.reparam p) = unitFineForm hG d :=
  congrArg (fun A ↦ lieQuadForm hG A LinearMap.id d.sets.fine) (unitForm_reparam hG d p)

/-- **The Gaussian normalisation of the unit lattice does not depend on the block size and the
separation of the sequence** ([WL] `eq:gaussian-normalisation`): the constraint `L Q̃` reads the
average `V^{(n)}` and the sets, and the form is unchanged (`unitFineForm_reparam`). -/
theorem unitGaussianNormalisation_reparam :
    unitGaussianNormalisation hG (d.reparam p) = unitGaussianNormalisation hG d :=
  congrArg (fun Q ↦ (unitConstraint hG d).constrainedGaussianIntegral Q volume volume)
    (unitFineForm_reparam hG d p)

end Form

end WilsonLoop

end CoreLean
