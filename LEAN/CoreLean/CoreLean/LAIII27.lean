module

public import CoreLean.LAIII17
public import CoreLean.LAConsGoodBg

@[expose] public section

/-! # `prop:localised-action`(iii): the constituents of the first two kinds, grouped by their terms

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "We sum over the
constituents." The constituents of the first two kinds are the pairs `𝔠 = (τ, □)` of a term `τ` treated directly and an
index `□` (`consK12`); the centre of `𝔠` is that of `τ` (`X̂` or `X̂'`, `consCc`).

* `first_part_le`: the norm of the third term of `VconsQ` at `Y`, `Σ'_𝔠 f_{𝔠,Y}`, is at most the sum over the terms
  `(j, X, z)` with `X̂ ⊂ Y` (`IsDirectIn`) plus the sum over the action terms `(j, z)` with `X̂' ⊂ Y` (`IsPairIn`) of
  `Σ_□ ‖f_{(τ,□),Y}‖`, the shapes of `sum_triples_le` and `sum_pairs_le`. -/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies StepCubes

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The constituents of the first two kinds, grouped by their terms** (see the module documentation). -/
theorem first_part_le {M : Type*} [SeminormedAddCommGroup M] (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (t : RetainedSmallField.ConsIdx S n → Finset (Tor (ellT (TT).L (TT).mT)) → M) :
    ‖∑ k ∈ (RetainedSmallField.consK12 OD T).filter (fun k => consCc S n mw hmw' hC hmn k ⊆ Y),
        t k (Y \ consCc S n mw hmw' hC hmn k)‖ ≤
      ∑ τ ∈ T.filter (IsDirectIn S n mw hmw' hC hmn OD Y),
          ∑ i, ‖t (Sum.inl (τ, i)) (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))‖ +
        ∑ τ ∈ T.filter (IsPairIn S n mw hmw' hC hmn OD Y),
          ∑ i, ‖t (Sum.inl (τ, i)) (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))‖ := by
  refine (norm_sum_le _ _).trans ?_
  unfold RetainedSmallField.consK12
  rw [Finset.filter_map, Finset.sum_map, Finset.sum_filter, Finset.sum_product, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · -- a term `(j, X, z)`: its constituents have the centre `X̂`
    have hc : ∀ i, consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) =
        hatCells S n mw hmw' hC hmn X := fun _ => rfl
    simp only [IsDirectIn, IsPairIn, ite_false, add_zero, Function.comp, Function.Embedding.inl_apply, hc]
    by_cases hb : RetainedSmallField.TreatedByBox S OD (.triple j X z)
    · simp only [hb, not_true_eq_false, false_and, ite_false, le_refl]
    · by_cases hY : hatCells S n mw hmw' hC hmn X ⊆ Y
      · simp only [hb, hY, not_false_eq_true, and_self, ite_true, le_refl]
      · simp only [hb, hY, not_false_eq_true, and_false, ite_true, ite_false, Finset.sum_const_zero, le_refl]
  · -- an action term `(j, z)`: its constituents have the centre `X̂'`
    have hc : ∀ i, consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) =
        hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) := fun _ => rfl
    simp only [IsDirectIn, IsPairIn, ite_false, zero_add, Function.comp, Function.Embedding.inl_apply, hc]
    by_cases hb : RetainedSmallField.TreatedByBox S OD (.pair j z)
    · simp only [hb, not_true_eq_false, false_and, ite_false, le_refl]
    · by_cases hY : hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y
      · simp only [hb, hY, not_false_eq_true, and_self, ite_true, le_refl]
      · simp only [hb, hY, not_false_eq_true, and_false, ite_true, ite_false, Finset.sum_const_zero, le_refl]

end RetainedUnit
end CoreLean
