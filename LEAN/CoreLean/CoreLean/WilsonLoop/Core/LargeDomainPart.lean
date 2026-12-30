module

public import CoreLean.WilsonLoop.Core.PartialPolarisation

/-!
# The terms of the large domains

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell": the domains which are not among the terms of a cell contribute an exponentially small error by the bound of the terms. A family restricted to the domains with the linear size at least `D₀` has the facts of its single terms
with the rate `κ - θ` and the constant `A e^{-θD₀}`, so that the statements on the parts of the terms (`HasNearBounds.norm_partialForm_single_le`, `exists_coefficients`) hold for it with this constant.

* `largeFamily`: the family restricted to the large domains.
* `HasNearBounds.largeFamily`: its facts.
* `partialForm_largeFamily`: the form of a part with large domains only.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

open scoped Classical in
/-- **A family restricted to the domains with the linear size at least `D₀`**; the other terms are zero. -/
def largeFamily (S : SeqDom) (j : ℕ) (D₀ : ℝ) (E : TermFamily (N := N) S) : TermFamily (N := N) S :=
  fun X q z ↦ if D₀ ≤ linearSize S j X then E X q z else 0

theorem nearTerm_largeFamily_of_le (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) {D₀ : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : D₀ ≤ linearSize S j X) (z : Tor (ellT S.L S.mT)) : nearTerm c (largeFamily S j D₀ E) X z = nearTerm c E X z :=
  funext fun _ ↦ if_pos hX

theorem nearTerm_largeFamily_of_not_le (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) {D₀ : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : ¬ D₀ ≤ linearSize S j X) (z : Tor (ellT S.L S.mT)) : nearTerm c (largeFamily S j D₀ E) X z = fun _ ↦ 0 :=
  funext fun _ ↦ if_neg hX

/-- **The facts of the single terms for the large domains** (Core, the proof of `lem:cell-energy`): with the rate `κ - θ` and the constant `A e^{-θD₀}`. -/
theorem HasNearBounds.largeFamily {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ} (h : HasNearBounds c E r A κ δ) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : ℝ) : HasNearBounds c (largeFamily S j D₀ E) r (A * Real.exp (-θ * D₀)) (κ - θ) δ where
  pos := h.pos
  nonneg := mul_nonneg h.nonneg (Real.exp_pos _).le
  analyticAt y X hX B hB := by
    by_cases hd : D₀ ≤ linearSize S j X
    · rw [nearTerm_largeFamily_of_le c E hd]
      exact h.analyticAt y X hX B hB
    · rw [nearTerm_largeFamily_of_not_le c E hd]
      exact analyticAt_const
  gauge_eq y X hX lam B hlam hB W hW := by
    by_cases hd : D₀ ≤ linearSize S j X
    · rw [nearTerm_largeFamily_of_le c E hd]
      exact h.gauge_eq y X hX lam B hlam hB W hW
    · rw [nearTerm_largeFamily_of_not_le c E hd]
  norm_le y X hX v i := by
    have hA := h.nonneg
    by_cases hd : D₀ ≤ linearSize S j X
    · rw [nearTerm_largeFamily_of_le c E hd]
      refine (h.norm_le y X hX v i).trans ?_
      have h1 : Real.exp (-κ * linearSize S j X) ≤ Real.exp (-θ * D₀) * Real.exp (-(κ - θ) * linearSize S j X) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul_of_nonneg_left hd hθ
        linarith only [h2]
      have h3 := mul_le_mul_of_nonneg_left h1 hA
      rw [← mul_assoc] at h3
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · rw [nearTerm_largeFamily_of_not_le c E hd, iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, ContinuousMultilinearMap.zero_apply, norm_zero]
      positivity

/-- The form of a part all of whose domains are large is that of the restricted family. -/
theorem partialForm_largeFamily (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) {D₀ : ℝ} {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))} (hD : ∀ y, ∀ X ∈ D y, D₀ ≤ linearSize S j X)
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : partialForm S c (largeFamily S j D₀ E) D B₁ B₂ = partialForm S c E D B₁ B₂ := by
  have h1 : partialPhi S c (largeFamily S j D₀ E) D = partialPhi S c E D := funext fun B ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun X hX ↦ by
    rw [nearTerm_largeFamily_of_le c E (hD y X hX)]
  rw [partialForm, partialForm, h1]

end WilsonLoop

end CoreLean

end
