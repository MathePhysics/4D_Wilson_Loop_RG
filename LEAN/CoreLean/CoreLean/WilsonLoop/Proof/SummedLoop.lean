module

public import CoreLean.WilsonLoop.Core.TermRegroup
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.FinprodFiber

/-!
# Loops with the same sums over the fibres of a key

After an `𝐑`-operation a term of the density is the sum of several terms of the density before it,
and the loop of the sum is the quotient `Ξ^𝒞 / Ξ` of two sums over the same families (Supplement
`S-prop:ensemble-operation`(ii); Core `eq:r-exponentiation` for the density itself). The expansions
here keep the summands as separate terms. This file says when a loop `W'` on the separate terms may
stand for the loop `W`: the terms are grouped by a *key*, some functions of their fields are
*observed*, and on each fibre of the key `W` and `W'` have the same sum of integrals against every
bounded measurable function of the observables.

The separate loops `W i` and `W' i` need not agree on any term. For two terms with the same field,
positive densities `D₀`, `D₁`, one key and the field as observable, the loop
`W' = (D₀ W₀ + D₁ W₁) / (D₀ + D₁)` on both terms stands for `W₀`, `W₁`.

## Main definitions

* `TermExpansion.IsSummedLoop 𝔈 k obs W W'`: the loop `W'` is measurable and bounded, and has the
  sums of `W` over the fibres of the key `k`, tested on the observables `obs`.

## Main statements

* `TermExpansion.IsSummedLoop.refl`, `TermExpansion.IsSummedLoop.trans`.
* `TermExpansion.IsSummedLoop.coarsen`: the relation passes to a coarser key and to a measurable
  function of the observables, for an expansion with finitely many terms.
* `TermExpansion.IsSummedLoop.div_const`: both loops may be divided by a constant.
* `TermExpansion.integral_regroupInsertion`: the integral of a bounded insertion against a regrouped
  term is the finite sum of its integrals against the terms of the group.
* `TermExpansion.IsSummedLoop.integral_regroupInsertion_eq` identifies the two loop integrals
  on each regrouped term by testing the relation with the constant one.
* `TermExpansion.IsSummedLoop.mass_smul_expect_eq`,
  `TermExpansion.IsSummedLoop.weight_smul_expect_eq`: `W` and `W'` have the same numerators
  `Z_j ⟨·⟩_j` and the same weighted term expectations `w_j ⟨·⟩_j` in the
  expansion regrouped along the key.

## Implementation notes

* The key is any map from the index type, not only the label: the next step may read more of a term
  than its label.
* The sums are `∑ᶠ`, which are the sums over the fibres if these are finite; the statements which
  need the finiteness assume `Finite 𝔈.Index`.
* The integrals are those of Lean, `0` for a function which is not integrable. The definition asks
  that `W'` be measurable and bounded, and nothing of `W`; where `W` has to be integrable, the
  statements assume that it is measurable and bounded and that the total mass is finite.

## References

* Supplement `S-prop:ensemble-operation`; Core `eq:r-exponentiation`.
* [WL] `eq:term-integral`, `eq:term-expectation`, `eq:numerator-terms`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace TermExpansion

universe u v w

variable {V : Type v} [MeasurableSpace V]

/-! ### The relation -/

section Relation

variable (𝔈 : TermExpansion.{u, v, w} V) {κ Ω : Type*} [MeasurableSpace Ω]

/-- **The loop `W'` has the sums of the loop `W` over the fibres of the key `k`**, tested on the
observables `obs`: `W'` is measurable and bounded, uniformly in the term, and for every value `j` of
the key and every bounded measurable function `h` of the observables the integrals of `h(obs) W'`
over the terms with the key `j` have the same sum as the integrals of `h(obs) W`. The integrals are
against `ExpansionTerm.weighted`, the measure `(Re F)⁺ τ`, which is `F τ` for a positive term.

The relation is intended for the quotient `Ξ^𝒞 / Ξ` of Supplement `S-prop:ensemble-operation`(ii) in
the place of the loops of the summed terms; that the quotient satisfies it is not proved here. It is
meant for keys with finite fibres: on an infinite fibre the sums `∑ᶠ` may be `0` by convention, and
`IsSummedLoop.coarsen` assumes that the index type is finite. -/
structure IsSummedLoop (k : 𝔈.Index → κ) (obs : ∀ i, (𝔈.term i).Field → Ω)
    (W W' : ∀ i, (𝔈.term i).Field → ℂ) : Prop where
  /-- The new loop is measurable on every term. -/
  measurable : ∀ i, Measurable (W' i)
  /-- The new loop is bounded, uniformly in the term. -/
  exists_norm_le : ∃ B, ∀ i y, ‖W' i y‖ ≤ B
  /-- The two loops have the same sums over the fibres of the key, against every bounded measurable
  function of the observables. -/
  integral_eq : ∀ j (h : Ω → ℂ), Measurable h → (∃ B, ∀ ω, ‖h ω‖ ≤ B) →
    ∑ᶠ i : {i // k i = j}, ∫ y, h (obs i.1 y) * W' i.1 y ∂(𝔈.term i.1).weighted =
      ∑ᶠ i : {i // k i = j}, ∫ y, h (obs i.1 y) * W i.1 y ∂(𝔈.term i.1).weighted

variable {𝔈} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
  {W W' W'' : ∀ i, (𝔈.term i).Field → ℂ}

namespace IsSummedLoop

/-- A measurable bounded loop has its own sums. -/
theorem refl (hm : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B) :
    𝔈.IsSummedLoop k obs W W :=
  ⟨hm, hb, fun _ _ _ _ ↦ rfl⟩

/-- The loop may be replaced twice, for the same key and the same observables. -/
theorem trans (h : 𝔈.IsSummedLoop k obs W W') (h' : 𝔈.IsSummedLoop k obs W' W'') :
    𝔈.IsSummedLoop k obs W W'' :=
  ⟨h'.measurable, h'.exists_norm_le, fun j f hf hb ↦
    (h'.integral_eq j f hf hb).trans (h.integral_eq j f hf hb)⟩

/-- **A coarser key and fewer observables.** If `W'` has the sums of `W` over the fibres of `k`,
tested on `obs`, it has them over the fibres of every key `k'` which is constant on the fibres of
`k`, tested on a measurable function `o` of the observables. The hypothesis on `k'` is the relation
`Function.FactorsThrough`, and `k'` is not given as a composite with `k`, so that for instance the
label is read from a finer key without a cast. -/
theorem coarsen [Finite 𝔈.Index] {κ' Ω' : Type*} [MeasurableSpace Ω']
    {k' : 𝔈.Index → κ'} {o : Ω → Ω'} (hk : k'.FactorsThrough k)
    (ho : Measurable o) (h : 𝔈.IsSummedLoop k obs W W') :
    𝔈.IsSummedLoop k' (fun i y ↦ o (obs i y)) W W' where
  measurable := h.measurable
  exists_norm_le := h.exists_norm_le
  integral_eq j' f hf := fun ⟨B, hB⟩ ↦
    finsum_fiber_congr_of_factorsThrough hk
      (f := fun i ↦ ∫ y, f (o (obs i y)) * W' i y ∂(𝔈.term i).weighted)
      (g := fun i ↦ ∫ y, f (o (obs i y)) * W i y ∂(𝔈.term i).weighted)
      (fun j ↦ h.integral_eq j (f ∘ o) (hf.comp ho) ⟨B, fun ω ↦ hB (o ω)⟩) j'

/-- **Both loops may be divided by a constant**, for instance by a normalisation of the loop. -/
theorem div_const (h : 𝔈.IsSummedLoop k obs W W') (c : ℂ) :
    𝔈.IsSummedLoop k obs (fun i y ↦ W i y / c) (fun i y ↦ W' i y / c) where
  measurable i := (h.measurable i).div_const c
  exists_norm_le := by
    obtain ⟨B, hB⟩ := h.exists_norm_le
    exact ⟨B / ‖c‖, fun i y ↦ by rw [norm_div]; gcongr; exact hB i y⟩
  integral_eq j f hf := fun ⟨B, hB⟩ ↦ by
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using
      h.integral_eq j (fun ω ↦ f ω / c) (hf.div_const c)
        ⟨B / ‖c‖, fun ω ↦ by rw [norm_div]; gcongr; exact hB ω⟩

end IsSummedLoop

end Relation

/-! ### The expectations of the regrouped terms -/

section Regroup

variable {𝔈 : TermExpansion.{u, v, u} V} {κ : Type w} [Countable κ]

/-- **The integral of a bounded insertion against a regrouped term** is the sum of its integrals
against the terms of the group ([WL] `eq:term-integral`, for the labelled terms), for an expansion
with finitely many terms and finite total mass. -/
theorem integral_regroupInsertion [Finite 𝔈.Index] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hfin : 𝔈.totalMass ≠ ∞) (k : 𝔈.Index → κ) {G : ∀ i, (𝔈.term i).Field → E}
    (hG : ∀ i, Measurable (G i)) (hb : ∃ B, ∀ i y, ‖G i y‖ ≤ B) (j : κ) :
    ∫ p, 𝔈.regroupInsertion k G j p ∂((𝔈.regroup k).term j).weighted =
      ∑ᶠ i : {i // k i = j}, ∫ y, G i.1 y ∂(𝔈.term i.1).weighted := by
  obtain ⟨B, hB⟩ := hb
  have hmass : ((𝔈.regroup k).term j).mass ≠ ∞ :=
    (𝔈.regroup k).mass_ne_top (by rwa [totalMass_regroup]) j
  have hint : Integrable (𝔈.regroupInsertion k G j) ((𝔈.regroup k).term j).weighted :=
    ExpansionTerm.integrable_weighted_of_norm_le hmass
      (𝔈.measurable_regroupInsertion k hG j).aestronglyMeasurable fun p ↦ hB p.1.1 p.2
  have hsum := ExpansionTerm.hasSum_integral_weighted_sigma
    (fun i : {i // k i = j} ↦ 𝔈.term i) (G := 𝔈.regroupInsertion k G j) hint
  exact hsum.tsum_eq.symm.trans (tsum_eq_finsum (Set.toFinite _))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For [WL] `eq:numerator-terms`, replacing a bounded measurable loop by a summed loop
preserves its integral on every regrouped term, including terms of mass zero. -/
theorem IsSummedLoop.integral_regroupInsertion_eq {k : 𝔈.Index → κ}
    {obs : ∀ i, (𝔈.term i).Field → Ω} {W W' : ∀ i, (𝔈.term i).Field → ℂ}
    [Finite 𝔈.Index] (hfin : 𝔈.totalMass ≠ ∞)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : 𝔈.IsSummedLoop k obs W W') (j : κ) :
    ∫ p, 𝔈.regroupInsertion k W' j p ∂((𝔈.regroup k).term j).weighted =
      ∫ p, 𝔈.regroupInsertion k W j p ∂((𝔈.regroup k).term j).weighted := by
  rw [integral_regroupInsertion hfin k h.measurable h.exists_norm_le,
    integral_regroupInsertion hfin k hW hb]
  simpa only [one_mul] using h.integral_eq j (fun _ ↦ 1) measurable_const ⟨1, by simp⟩

/-- **The numerators of the regrouped terms do not see the replacement of the loop**
([WL] `eq:term-expectation`): if `W'` has the sums of `W` over the fibres of `k`, then
`Z_j ⟨W'⟩_j = Z_j ⟨W⟩_j` for every term `j` of the expansion regrouped along `k`, for `W` measurable
and bounded and an expansion with finitely many terms and finite total mass. The version with the
weights `w_j = Z_j / Z` is `IsSummedLoop.weight_smul_expect_eq`. -/
theorem IsSummedLoop.mass_smul_expect_eq {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
    {W W' : ∀ i, (𝔈.term i).Field → ℂ} [Finite 𝔈.Index] (hfin : 𝔈.totalMass ≠ ∞)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : 𝔈.IsSummedLoop k obs W W') (j : κ) :
    ((𝔈.regroup k).mass j).toReal •
        ((𝔈.regroup k).term j).expect (𝔈.regroupInsertion k W' j) =
      ((𝔈.regroup k).mass j).toReal •
        ((𝔈.regroup k).term j).expect (𝔈.regroupInsertion k W j) := by
  have hm : ((𝔈.regroup k).term j).mass ≠ ∞ :=
    (𝔈.regroup k).mass_ne_top (by rwa [totalMass_regroup]) j
  exact (ExpansionTerm.mass_toReal_smul_expect _ hm _).trans
    ((h.integral_regroupInsertion_eq hfin hW hb j).trans
      (ExpansionTerm.mass_toReal_smul_expect _ hm _).symm)

/-- **The weighted expectations of the regrouped terms do not see the replacement of the loop**
([WL] `eq:term-expectation`): if `W'` has the sums of `W` over the fibres of `k`, then
`w_j ⟨W'⟩_j = w_j ⟨W⟩_j` for every term `j` of the expansion regrouped along `k`, for `W` measurable
and bounded and an expansion with finitely many terms and finite total mass. Both sides are `0` for
a term of mass `0`. -/
theorem IsSummedLoop.weight_smul_expect_eq {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
    {W W' : ∀ i, (𝔈.term i).Field → ℂ} [Finite 𝔈.Index] (hfin : 𝔈.totalMass ≠ ∞)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : 𝔈.IsSummedLoop k obs W W') (j : κ) :
    (𝔈.regroup k).weight j • ((𝔈.regroup k).term j).expect (𝔈.regroupInsertion k W' j) =
      (𝔈.regroup k).weight j • ((𝔈.regroup k).term j).expect (𝔈.regroupInsertion k W j) := by
  have hfin' : (𝔈.regroup k).totalMass ≠ ∞ := by rwa [totalMass_regroup]
  have hm := (𝔈.regroup k).mass_ne_top hfin' j
  rw [weight_smul_expect _ hfin' j, weight_smul_expect _ hfin' j,
    ← ExpansionTerm.mass_toReal_smul_expect _ hm, ← ExpansionTerm.mass_toReal_smul_expect _ hm]
  exact congrArg _ (h.mass_smul_expect_eq hfin hW hb j)

end Regroup

end TermExpansion

end WilsonLoop

end CoreLean
