module

public import CoreLean.WilsonLoop.Core.TermExpansionScale
public import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# The labelled terms of a run divided by a constant

The proof of [WL] `thm:cauchy` compares the masses and the numerators of the labelled terms of two
runs "after division by the scalar constant of its own trivial label" (`sec:cauchy-proof`; also
`thm:lf-comparison`, "relative to the constant of the trivial term of its run", and Supplement
`S-prop:two-run-stopping`).  The total masses of the two runs are partition functions of lattices
of different sizes, and only after this division are the masses of matched terms close.  Dividing
all the terms of a run by one constant changes neither the number `W` of the identity at the
stopping step (the weights and the term expectations do not change), nor the labels, nor the
bounds of the terms of [WL] §8.

## Main definitions

* `StoppingTerms.smulMeasure T c hc`: the labelled terms `T` with the measures of all the terms
  multiplied by `c ≠ 0` (`TermExpansion.smulMeasure`).
* `StoppingTerms.Matching.smulMeasure`: a matching of two runs is a matching of the scaled runs.

## Main statements

* `StoppingTerms.mass_smulMeasure`, `StoppingTerms.totalMass_smulMeasure`,
  `StoppingTerms.termNumerator_smulMeasure`: the masses and the numerators are multiplied by `c`.
* `StoppingTerms.termBound_smulMeasure_iff`, `StoppingTerms.largeFieldWeight_smulMeasure_iff`,
  `StoppingTerms.leadingWordBound_smulMeasure_iff`: the bounds of [WL] §8 do not change.

## References

* [WL] `sec:cauchy-proof`, `thm:lf-comparison`, `eq:stopping-identity`.
* Supplement `S-prop:two-run-stopping`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} (T : StoppingTerms W L K') (c : ℝ≥0) (hc : c ≠ 0)

/-- **The labelled terms with the measures of all the terms multiplied by `c ≠ 0`**
(`TermExpansion.smulMeasure`): the same labels, dressed loops and data, and the same number `W`,
since the weights and the term expectations do not change. -/
@[reducible]
def smulMeasure : StoppingTerms W L K' where
  Space := T.Space
  expansion := T.expansion.smulMeasure c
  trivialTerm := T.trivialTerm
  cubeSystem := T.cubeSystem
  cubeSystem_L := T.cubeSystem_L
  label := T.label
  Z_eq_empty_iff := T.Z_eq_empty_iff
  confined := T.confined
  attachedConst := T.attachedConst
  attachedConst_nonneg := T.attachedConst_nonneg
  dressedLoop := T.dressedLoop
  measurable_dressedLoop := T.measurable_dressedLoop
  loopConstant := T.loopConstant
  leadingWord := T.leadingWord
  familySum := T.familySum
  isPositive := T.isPositive
  totalMass_ne_top := by
    rw [TermExpansion.totalMass_smulMeasure]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top T.totalMass_ne_top
  eq_tsum := T.eq_tsum.trans (tsum_congr fun ℓ ↦ by
    rw [TermExpansion.weight_smulMeasure _ _ hc]
    exact congrArg _ ((T.expansion.term ℓ).expect_smulMeasure c hc _).symm)
  dressedLoop_trivialTerm := T.dressedLoop_trivialTerm

@[simp]
theorem label_smulMeasure : (T.smulMeasure c hc).label = T.label :=
  rfl

@[simp]
theorem cubeSystem_smulMeasure : (T.smulMeasure c hc).cubeSystem = T.cubeSystem :=
  rfl

@[simp]
theorem mass_smulMeasure (ℓ : T.expansion.Index) : (T.smulMeasure c hc).mass ℓ = c * T.mass ℓ :=
  (congrArg ENNReal.toReal (T.expansion.mass_smulMeasure c ℓ)).trans (ENNReal.toReal_mul.trans
    (congrArg (· * _) (ENNReal.coe_toReal c)))

@[simp]
theorem value_smulMeasure (ℓ : T.expansion.Index) : (T.smulMeasure c hc).value ℓ = T.value ℓ :=
  (T.expansion.term ℓ).expect_smulMeasure c hc _

@[simp]
theorem termNumerator_smulMeasure (ℓ : T.expansion.Index) :
    (T.smulMeasure c hc).termNumerator ℓ = ((c : ℝ) : ℂ) * T.termNumerator ℓ := by
  change ((T.smulMeasure c hc).mass ℓ : ℂ) * (T.smulMeasure c hc).value ℓ =
    ((c : ℝ) : ℂ) * ((T.mass ℓ : ℂ) * T.value ℓ)
  rw [mass_smulMeasure, value_smulMeasure, Complex.ofReal_mul, mul_assoc]

@[simp]
theorem totalMass_smulMeasure : (T.smulMeasure c hc).totalMass = c * T.totalMass := by
  rw [totalMass, totalMass, ← tsum_mul_left]
  exact tsum_congr (T.mass_smulMeasure c hc)

/-- The bounds of the terms (`lem:term-bound`) do not read the measures of the terms. -/
@[simp]
theorem termBound_smulMeasure_iff {B I Cw : ℝ} :
    (T.smulMeasure c hc).TermBound B I Cw ↔ T.TermBound B I Cw :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

@[simp]
theorem leadingWordBound_smulMeasure_iff {y : ℝ} :
    (T.smulMeasure c hc).LeadingWordBound y ↔ T.LeadingWordBound y :=
  Iff.rfl

/-- **The weight of the large-field terms** (`prop:large-field-weight`) does not change when all
the masses are multiplied by `c ≠ 0`: both sides of `eq:large-field-weight` are. -/
@[simp]
theorem largeFieldWeight_smulMeasure_iff {Bh δ : ℝ} :
    (T.smulMeasure c hc).LargeFieldWeight Bh δ ↔ T.LargeFieldWeight Bh δ := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  -- the two sides of `eq:large-field-weight` for the scaled terms, written on the terms of `T`
  have hf (ω : ∀ ℓ, T.Component ℓ → ℝ) :
      (fun ℓ : T.expansion.Index ↦ ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X, ω ℓ X) =
        fun ℓ ↦ (c : ℝ) * (T.mass ℓ * ∏ X, ω ℓ X) :=
    funext fun ℓ ↦ by
      rw [TermExpansion.mass_smulMeasure, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_assoc]
  have hS (ω : ∀ ℓ, T.Component ℓ → ℝ) :
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
          (fun ℓ ↦ ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X, ω ℓ X) ℓ =
        c * ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
          (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ := by
    rw [hf ω, ← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ indicator_mul_right _ (fun _ ↦ (c : ℝ)) _
  have h0 : (T.expansion.smulMeasure c).mass T.trivialTerm ≠ 0 ↔
      T.expansion.mass T.trivialTerm ≠ 0 := by
    rw [TermExpansion.mass_smulMeasure, mul_ne_zero_iff, and_iff_right (ENNReal.coe_ne_zero.2 hc)]
  have hm : ((T.expansion.smulMeasure c).mass T.trivialTerm).toReal = c * T.mass T.trivialTerm := by
    rw [TermExpansion.mass_smulMeasure, ENNReal.toReal_mul, ENNReal.coe_toReal]
  refine ⟨fun ⟨h0', h⟩ ↦ ⟨h0.1 h0', fun ω h1 h2 ↦ ?_⟩,
    fun ⟨h0', h⟩ ↦ ⟨h0.2 h0', fun ω h1 h2 ↦ ?_⟩⟩
  · obtain ⟨hs, hle⟩ := h ω h1 h2
    change Summable (fun ℓ : T.expansion.Index ↦
      ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X, ω ℓ X) at hs
    change ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X, ω ℓ X) ℓ ≤
      δ * ((T.expansion.smulMeasure c).mass T.trivialTerm).toReal at hle
    rw [hf ω] at hs
    rw [hS ω, hm, mul_left_comm] at hle
    exact ⟨(summable_mul_left_iff hc'.ne').1 hs, le_of_mul_le_mul_left hle hc'⟩
  · obtain ⟨hs, hle⟩ := h ω h1 h2
    have key : Summable (fun ℓ : T.expansion.Index ↦
        ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X : T.Component ℓ, ω ℓ X) ∧
        ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
          (fun ℓ ↦ ((T.expansion.smulMeasure c).mass ℓ).toReal * ∏ X : T.Component ℓ, ω ℓ X) ℓ ≤
        δ * ((T.expansion.smulMeasure c).mass T.trivialTerm).toReal := by
      rw [hS ω, hf ω, hm, mul_left_comm]
      exact ⟨hs.mul_left _, mul_le_mul_of_nonneg_left hle hc'.le⟩
    exact key

variable {T c hc}

namespace Matching

variable {W' : ℂ} {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)}

variable (M : A.Matching B) {cA cB : ℝ≥0} (hA : cA ≠ 0) (hB : cB ≠ 0)

/-- **A matching of two runs is a matching of the runs divided by constants**: the indices, the
labels and the terms `ℓ₀` do not change. -/
def smulMeasure : (A.smulMeasure cA hA).Matching (B.smulMeasure cB hB) where
  toFun := M
  injective' := M.injective
  label_agree' := M.label_agree
  map_trivialTerm' := M.map_trivialTerm
  Z_one_eq_empty' := M.Z_one_eq_empty
  mem_range_of_Z_one_eq_empty' := M.mem_range_of_Z_one_eq_empty

@[simp]
theorem coe_smulMeasure : ⇑(M.smulMeasure hA hB) = ⇑M :=
  rfl

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
