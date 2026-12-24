module

public import CoreLean.LR5
public import CoreLean.RetainedRegularTerms

@[expose] public section

/-! # The restrictions of a holomorphic family of pairs

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the functions `𝖪_𝔠` of the constituents of the
first kind are formed at the restrictions `q|_X` of the pair. The coordinates of `q|_X` (`restrictPairTo`) are coordinates
of `q` or constants (`1` for the configuration, `0` for the second entry, at the bonds of `X` which are not bonds of the
domain of `q`), so a family of pairs with holomorphic coordinates has restrictions with holomorphic coordinates.
* `pairCoords_restrictPairTo_differentiable`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The restrictions of a holomorphic family of pairs are holomorphic** (see the module documentation). -/
theorem pairCoords_restrictPairTo_differentiable {Z X : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (qf : E → PairOn (N := N) S Z) (h : Differentiable ℂ (fun t => pairCoords S (qf t))) :
    Differentiable ℂ (fun t => pairCoords S (restrictPairTo S Z X (qf t))) := by
  unfold pairCoords at h ⊢
  have h1 : ∀ b : XBonds S Z, Differentiable ℂ (fun t => ((qf t).1 b : Mat)) := fun b => differentiable_pi.1 h.fst b
  have h2 : ∀ b : XBonds S Z, Differentiable ℂ (fun t => (qf t).2 b) := fun b => differentiable_pi.1 h.snd b
  refine Differentiable.prodMk (differentiable_pi.2 fun b => ?_) (differentiable_pi.2 fun b => ?_)
  · show Differentiable ℂ (fun t => ((supportedConfigValue S (fineSet S Z) (qf t).1 b.val.1 b.val.2 :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))
    unfold supportedConfigValue
    by_cases hb : (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S Z)
    · simp only [dif_pos hb]
      exact h1 _
    · simp only [dif_neg hb, Units.val_one]
      exact differentiable_const _
  · show Differentiable ℂ (fun t => formValue S Z (qf t).2 b.val.1 b.val.2)
    unfold formValue
    by_cases hb : (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S Z)
    · simp only [dif_pos hb]
      exact h2 _
    · simp only [dif_neg hb]
      exact differentiable_const _

end RetainedSmallField
end CoreLean
