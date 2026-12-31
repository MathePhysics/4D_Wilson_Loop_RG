module

public import CoreLean.NCPoly
public import CoreLean.RetainedJetCancellation
public import CoreLean.WilsonLoop.Core.CellCancellationFar
public import CoreLean.WilsonLoop.Core.CellTaylorBound

/-!
# The relevant part and the jet of a sum of cell functions

The Supplement's `lem:cell-cancellation` and `lem:cell-jet-cancellation`: the cancellation of Core,
`lem:near-cancellation` and `lem:jet-cancellation`, for a sum `𝔚 = ∑_□' 𝔚_□'` over cells of side `M`
of functions which are gauge invariant cell by cell, and whose second derivatives at zero are small
on the linear forms of constant curvature.

## Main definitions

* `RetainedNear.CellProblem`: the data of `lem:cell-cancellation`, with its hypotheses.
* `RetainedNear.NearCellBound`: the bound of a near cell, at the end of Step 6.
* `RetainedNear.CellCancellationBound`: `eq:cell-cancellation`.
* `RetainedNear.CellJetCancellationBound`: the conclusions of `lem:cell-jet-cancellation`.

## Main statements

* `RetainedNear.exists_nearCellBound_cellSum`: Steps 3–6 of the proof of
  `lem:cell-cancellation`, using `CellHyp.norm_fderiv_cellGauge_le`.
* `RetainedNear.NearCellBound.cellCancellationBound`: Step 7, the sum over the cells.
* `RetainedNear.exists_cellCancellationBound`: `lem:cell-cancellation`, from the previous two.
* `RetainedNear.CellCancellationBound.cellJetCancellationBound`: the proof of
  `lem:cell-jet-cancellation` from `lem:cell-cancellation`.
* `RetainedNear.exists_cellJetCancellationBound`: `lem:cell-jet-cancellation`.

## Implementation notes

The number `C_cc`, "at most a power of `1/δ` times a number of `G`", is `C (1/δ)^p` with `C` and `p`
chosen after the gauge group and before `δ`.

In Step 6 the Supplement bounds the products with an outer bound by `C (1 + M)³ α α'`. Two outer
bounds, `C (1 + M)² α'` and `C (1 + M)² α`, have the product `C (1 + M)⁴ α α'`, so
`NearCellBound` has one more power of `2 + M` at `ε_R`. Step 7 absorbs it, and
`eq:cell-cancellation` is that of the source.

Step 6 uses the cancellation `IsGaugeInvariantAt.iteratedFDeriv_two_onBonds_eval`
of Step 5 and the curvature estimate `CellHyp.curvature` (c′). The weighted estimate
`CellHyp.norm_iteratedFDeriv_cellSum_le` of Step 2 controls the remaining terms.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, `eq:cell-cancellation`,
  `lem:cell-jet-cancellation`.
* Core (`BALABAN_CORE.tex`), `lem:near-cancellation`, `lem:jet-cancellation`.
-/

public section

open Metric Finset

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments

universe u v

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The statements -/

/-- **The data of `lem:cell-cancellation`** (Supplement), for the rate `δ`: the graph `𝒢` around the
point `q`, the numbers, the terms `𝔚_{□',X}` with the hypotheses (a′), (b′), (c′), and `B` and `δB`.
The condition `2¹² R h α ≤ r`, which `lem:cell-jet-cancellation` does not have, is
`CellProblem.IsSmall`. -/
structure CellProblem (hG : G.LieInput) (δ : ℝ) where
  {q : P}
  {R h r CΦ Φ0 ϑ α α' β : ℝ}
  {M : ℕ}
  {Ed : Type u}
  [fintypeEd : Fintype Ed]
  {Γ : NCGraph q R Ed}
  {ι : Type v}
  [fintypeι : Fintype ι]
  {cells : ι → Z4}
  {Xs : ι → Set P}
  {Wf : ι → V hG Ed → ℂ}
  {Φx : ι → ℝ}
  {B δB : V hG Ed}
  numbers : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β
  hyp : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx
  data : CellData Γ h α α' β B δB

attribute [instance] CellProblem.fintypeEd CellProblem.fintypeι

namespace CellProblem

variable {hG : G.LieInput} {δ : ℝ}

/-- The condition `2¹² R h α ≤ r` of `lem:cell-cancellation` (Supplement). -/
@[expose] def IsSmall (D : CellProblem.{u, v} hG δ) : Prop :=
  2 ^ 12 * D.R * D.h * D.α ≤ D.r

/-- The right side `C (1 + C_Φ/r)⁴ (2 + M)^21 Φ⁰ α α' (h^β + h⁻⁴ ε_R)` of `eq:cell-cancellation`
(Supplement). -/
@[expose] def bound (D : CellProblem.{u, v} hG δ) (C : ℝ) : ℝ :=
  C * (1 + D.CΦ / D.r) ^ 4 * (2 + D.M) ^ 21 * D.Φ0 * D.α * D.α' *
    cellBracket D.h D.β (cellError δ D.R D.ϑ)

theorem bound_eq_mul (D : CellProblem.{u, v} hG δ) (C : ℝ) : D.bound C = C * D.bound 1 := by
  unfold bound
  ring

theorem bound_one_nonneg (D : CellProblem.{u, v} hG δ) : 0 ≤ D.bound 1 := by
  have hn := D.numbers
  have := hn.CΦ_div_nonneg
  have := hn.Φ0_pos
  have := hn.α_pos
  have := hn.α'_pos
  have := cellBracket_nonneg hn.h_pos.le (cellError_nonneg hn.ϑ_nonneg δ D.R) D.β
  unfold bound
  positivity

theorem bound_mono (D : CellProblem.{u, v} hG δ) {C C' : ℝ} (hC : C ≤ C') :
    D.bound C ≤ D.bound C' := by
  rw [D.bound_eq_mul C, D.bound_eq_mul C']
  exact mul_le_mul_of_nonneg_right hC D.bound_one_nonneg

/-- The data `ε B` and `δB` with the number `ε α`, for `0 < ε ≤ 1`. -/
@[expose] def smul (D : CellProblem.{u, v} hG δ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    CellProblem.{u, v} hG δ where
  numbers := D.numbers.smul hε hε₁
  hyp := D.hyp
  data := ⟨D.data.data.smul D.Γ hε.le, D.data.dataVariation, D.data.eq_zero⟩

theorem bound_smul (D : CellProblem.{u, v} hG δ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (C : ℝ) :
    (D.smul hε hε₁).bound C = ε * D.bound C := by
  simp only [bound, smul]
  ring

end CellProblem

/-- **The bound of a near cell** (Supplement, `lem:cell-cancellation`, the end of Step 6), with the
number `C`: `|D𝔚_□'(B)[δB]|` is at most
`C (1 + C_Φ/r)⁴ (2 + M)^19 Φ⁰ α α' (ϑ M² h² + h^{4+β} + (2 + M) ε_R)`, `ε_R = ϑ + e^{-δR/8}`. The
source has `ε_R` in the place of `(2 + M) ε_R`; see the implementation notes. -/
@[expose] def NearCellBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ (D : CellProblem.{u, v} hG δ) (k : Z4), D.IsSmall → IsNearCell D.q D.R D.M k →
    ‖fderiv ℂ (cellSum D.cells D.Wf k) D.B D.δB‖ ≤
      C * (1 + D.CΦ / D.r) ^ 4 * (2 + D.M) ^ 19 * D.Φ0 * D.α * D.α' *
        (D.ϑ * D.M ^ 2 * D.h ^ 2 + D.h ^ (4 + D.β) + (2 + D.M) * cellError δ D.R D.ϑ)

/-- **`eq:cell-cancellation`** (Supplement, `lem:cell-cancellation`) with the number `C`: under the
hypotheses (a′), (b′), (c′) and for data `B`, `δB` with `2¹² R h α ≤ r`, `|D𝔚(B)[δB]|` is at most
`C (1 + C_Φ/r)⁴ (2 + M)^21 Φ⁰ α α' (h^β + h⁻⁴ ε_R)`, `ε_R = ϑ + e^{-δR/8}`. -/
@[expose] def CellCancellationBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ D : CellProblem.{u, v} hG δ, D.IsSmall → ‖fderiv ℂ (Wsum D.Wf) D.B D.δB‖ ≤ D.bound C

/-- **The conclusions of `lem:cell-jet-cancellation`** (Supplement) with the number `C`, for data
without the condition `2¹² R h α ≤ r`: Core, `eq:jet-cancellation`, with the bound of
`eq:cell-cancellation` as the first term of its bracket, and Core, `eq:jet-remainder`, if
`h α ≤ r / 2`. Here `p_{k+1} = pTerm 𝔚 B δB k`. -/
@[expose] def CellJetCancellationBound (hG : G.LieInput) (δ C : ℝ) : Prop :=
  ∀ D : CellProblem.{u, v} hG δ,
    ‖pTerm (Wsum D.Wf) D.B D.δB 1 + pTerm (Wsum D.Wf) D.B D.δB 2 +
        pTerm (Wsum D.Wf) D.B D.δB 3‖ ≤
      41 * max 1 ((2 ^ 12 * D.R * D.h * D.α / D.r) ^ 2) *
        (D.bound C + D.CΦ / D.r ^ 2 * D.Φ0 * D.R * D.h ^ 2 * D.α * D.α') ∧
    (D.h * D.α ≤ D.r / 2 →
      ‖fderiv ℂ (Wsum D.Wf) D.B D.δB - (pTerm (Wsum D.Wf) D.B D.δB 1 +
        pTerm (Wsum D.Wf) D.B D.δB 2 + pTerm (Wsum D.Wf) D.B D.δB 3)‖ ≤
        2 ^ 13 * (D.CΦ / D.r) * D.Φ0 * D.R ^ 4 * D.h * D.α' * (D.h * D.α / D.r) ^ 4)

/-! ### The near cells -/

/-- The constant of `eq:cell-cancellation-weighted` is at most a power of `1/δ` times a number. -/
theorem cellWeightedC_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    cellWeightedC δ ≤ Real.exp 4 * 31457280 ^ 4 * (1 / δ) ^ 16 := by
  have h₁ : 1 ≤ 1 / δ := (one_le_div hδ₀).2 hδ₁
  have h₂ : max (shellC (δ / 4)) 1 ≤ 31457280 * (1 / δ) ^ 4 := by
    refine max_le ((shellC_le (by positivity) (by linarith)).trans_eq ?_) ?_
    · field_simp
      norm_num
    · linarith [one_le_pow₀ (n := 4) h₁]
  calc _ ≤ Real.exp 4 * (31457280 * (1 / δ) ^ 4) ^ 4 := by unfold cellWeightedC; gcongr
    _ = _ := by ring

/-- **The near-cell bound in the gauge** (Supplement `lem:cell-cancellation`, Step 6).
For the variation `E = δB̂` transported by the fixed gauge at the vertex `y`, the derivative
at `B̂` satisfies the bound at the end of Step 6, with `(2 + M) ε_R` in place of `ε_R`. -/
theorem norm_fderiv_cellSum_le_of_cellGauge (hG : G.LieInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} (D : CellProblem.{u, v} hG δ) (k y : Z4) (E : V hG D.Ed),
      D.IsSmall → IsNearCell D.q D.R D.M k → lpt y ∈ cell D.M k →
      IsCellGaugeIncrement D.Γ D.B D.δB y E →
      ‖fderiv ℂ (cellSum D.cells D.Wf k) (cellGauge D.Γ D.B y D.B) E‖ ≤
        C * cellWeightedC δ * (1 + D.CΦ / D.r) ^ 4 * (2 + D.M) ^ 19 * D.Φ0 * D.α * D.α' *
          (D.ϑ * D.M ^ 2 * D.h ^ 2 + D.h ^ (4 + D.β) + (2 + D.M) * cellError δ D.R D.ϑ) := by
  refine ⟨6 * (16 * (2 ^ 42) ^ 4), by positivity, ?_⟩
  intro δ D k y E hs hk hy he
  exact D.hyp.norm_fderiv_cellGauge_le D.numbers hk hy D.data hs he

/-- **The near cells** (Supplement `lem:cell-cancellation`, Steps 3–6).
`NearCellBound` holds with a constant at most a power of `1/δ` times a constant of `G`. -/
theorem exists_nearCellBound_cellSum (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ δ, 0 < δ → δ ≤ 1 → NearCellBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  obtain ⟨C, hC, bound⟩ := norm_fderiv_cellSum_le_of_cellGauge.{u, v} hG
  refine ⟨C * (Real.exp 4 * 31457280 ^ 4), 16, by positivity, ?_⟩
  intro δ hδ hδ' D k hs hk
  have hn := D.numbers
  let y : Z4 := fun i ↦ D.M * k i
  have hy : lpt y ∈ cell D.M k := by
    intro i
    simp only [lpt_apply, y, Int.cast_mul, Int.cast_natCast]
    exact ⟨le_rfl, mul_lt_mul_of_pos_left (lt_add_one _) hn.M_pos⟩
  have hy' : lpt y ∈ cube D.q (2 * D.R) := fun i ↦
    (hk.abs_sub_lt hy i).le.trans (by linarith [hn.four_mul_le, hn.M_pos])
  have hw : AnalyticOnNhd ℂ (cellSum D.cells D.Wf k) (ball 0 (2 * D.r)) :=
    Finset.analyticOnNhd_fun_sum _ fun X _ ↦ D.hyp.analyticOnNhd X
  obtain ⟨E, he, eq⟩ :=
    cellGauge_fderiv_eq hn D.data hs hy' (D.hyp.isGaugeInvariantAt k) hw
  rw [eq]
  refine (bound D k y E hs hk hy he).trans ?_
  have := hn.Φ0_pos
  have := hn.α_pos
  have := hn.α'_pos
  have := hn.ϑ_nonneg
  have := hn.h_pos
  have := cellError_nonneg hn.ϑ_nonneg δ D.R
  have hc := mul_le_mul_of_nonneg_left (cellWeightedC_le hδ hδ') hC
  rw [← mul_assoc C] at hc
  gcongr

/-- **The number of the near cells** (Supplement, `lem:cell-cancellation`, Step 7) is at most
`2⁸ h⁻⁴`, for `h = M / R ≤ 1/4`. -/
theorem card_le_of_isNearCell {q : P} {R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hMR : 4 * M ≤ R)
    {K : Finset Z4} (hK : ∀ k ∈ K, IsNearCell q R M k) :
    (#K : ℝ) ≤ 2 ^ 8 * ((M / R)⁻¹) ^ 4 := by
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  set q' : P := WithLp.toLp 2 fun i ↦ q i / M - 1 / 2
  have hsub : K ⊆ boxQR q' (3 * R / (2 * M) + 1 / 2) := fun k hk ↦ by
    obtain ⟨x, hx, z, hz, hxz⟩ := hK k hk
    refine mem_boxQR.2 fun i ↦ ?_
    have h₁ := abs_lt.1 (hxz i)
    have h₂ := abs_le.1 (hz i)
    have h₃ := hx i
    have e : (k i : ℝ) - (q i / M - 1 / 2) = (M * k i - q i) / M + 1 / 2 := by field_simp; ring
    have e' : 3 * R / (2 * M) = (3 / 2 * R) / M := by field_simp
    have h₄ : (M * k i - q i) / M ≤ (3 / 2 * R) / M := by gcongr; linarith
    have h₅ : -((3 / 2 * R) / M) - 1 ≤ (M * k i - q i) / M := by
      rw [← neg_div, div_sub_one hM₀.ne']
      exact div_le_div_of_nonneg_right (by linarith) hM₀.le
    change |(k i : ℝ) - (q i / M - 1 / 2)| ≤ _
    rw [e, e', abs_le]
    constructor <;> linarith
  have hRM : 4 ≤ R / M := by rwa [le_div_iff₀ hM₀]
  calc (#K : ℝ) ≤ #(boxQR q' (3 * R / (2 * M) + 1 / 2)) := by exact_mod_cast card_le_card hsub
    _ ≤ (2 * (3 * R / (2 * M) + 1 / 2) + 1) ^ 4 := card_boxQR q' (by
        have : 0 ≤ R := by linarith
        positivity)
    _ = (3 * (R / M) + 2) ^ 4 := by congr 1; field_simp; ring
    _ ≤ (4 * (R / M)) ^ 4 := by gcongr; linarith
    _ = _ := by rw [inv_div, mul_pow]; norm_num

/-- The arithmetic of Step 7 for the near cells: `2⁸ h⁻⁴` times the bound of a near cell. -/
private theorem near_arith {h ϑ ε m β : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hϑ : 0 ≤ ϑ) (hϑε : ϑ ≤ ε)
    (hm : 0 ≤ m) :
    (h⁻¹) ^ 4 * ((2 + m) ^ 19 * (ϑ * m ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + m) * ε)) ≤
      2 * ((2 + m) ^ 21 * cellBracket h β ε) := by
  have hε := hϑ.trans hϑε
  have hβ : (h⁻¹) ^ 4 * h ^ (4 + β) = h ^ β := by
    rw [Real.rpow_add hh, ← mul_assoc, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
  have h₁ : ϑ * m ^ 2 * h ^ 2 ≤ (2 + m) ^ 2 * ε := by
    calc ϑ * m ^ 2 * h ^ 2 ≤ ε * (2 + m) ^ 2 * 1 := by
          gcongr
          · linarith
          · exact pow_le_one₀ hh.le hh₁
      _ = _ := by ring
  have h₂ : (2 + m) * ε ≤ (2 + m) ^ 2 * ε := by
    gcongr
    nlinarith
  have h₃ : h ^ β ≤ (2 + m) ^ 2 * h ^ β :=
    le_mul_of_one_le_left (Real.rpow_nonneg hh.le _) (by nlinarith)
  calc _ = (2 + m) ^ 19 * (h ^ β + (h⁻¹) ^ 4 * (ϑ * m ^ 2 * h ^ 2 + (2 + m) * ε)) := by
        rw [← hβ]; ring
    _ ≤ (2 + m) ^ 19 * (2 * ((2 + m) ^ 2 * h ^ β) + (h⁻¹) ^ 4 * (2 * ((2 + m) ^ 2 * ε))) := by
        have h₄ : 0 ≤ (2 + m) ^ 2 * h ^ β := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = _ := by unfold cellBracket; ring

/-- The arithmetic of Step 7 for the far cells: `R⁴ h² = M⁴ h⁻²`. -/
private theorem far_arith {R h ε m β : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hRh : R * h = m) :
    R ^ 4 * h ^ 2 * ε ≤ (2 + m) ^ 21 * cellBracket h β ε := by
  have h₁ : R ^ 4 * h ^ 2 = m ^ 4 * (h⁻¹) ^ 2 := by
    rw [← hRh]
    field_simp
  have h₂ : m ^ 4 ≤ (2 + m) ^ 21 :=
    (pow_le_pow_left₀ hm (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h₃ : (h⁻¹) ^ 2 ≤ (h⁻¹) ^ 4 := pow_le_pow_right₀ ((one_le_inv₀ hh).2 hh₁) (by norm_num)
  calc R ^ 4 * h ^ 2 * ε ≤ (2 + m) ^ 21 * (h⁻¹) ^ 4 * ε := by rw [h₁]; gcongr
    _ = (2 + m) ^ 21 * ((h⁻¹) ^ 4 * ε) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hh.le _))
        (by positivity)

namespace CellProblem

variable {hG : G.LieInput} {δ C : ℝ} (D : CellProblem.{u, v} hG δ)

/-- **The sum over the near cells** (Supplement, `lem:cell-cancellation`, Step 7). -/
theorem norm_sum_near_le (hC : 0 ≤ C) (hnear : NearCellBound.{u, v} hG δ C) (hD : D.IsSmall)
    {K : Finset Z4} (hK : ∀ k ∈ K, IsNearCell D.q D.R D.M k) :
    ‖∑ k ∈ K, fderiv ℂ (cellSum D.cells D.Wf k) D.B D.δB‖ ≤ D.bound (2 ^ 9 * C) := by
  have hn := D.numbers
  have hcard := card_le_of_isNearCell hn.one_le_M hn.four_mul_le hK
  rw [← hn.h_eq] at hcard
  set T := C * (1 + D.CΦ / D.r) ^ 4 * D.Φ0 * (D.α * D.α') with hTdef
  set F := (2 + (D.M : ℝ)) ^ 19 * (D.ϑ * D.M ^ 2 * D.h ^ 2 + D.h ^ (4 + D.β) +
    (2 + D.M) * cellError δ D.R D.ϑ) with hFdef
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (by
    linarith [hn.CΦ_div_nonneg]) 4)) hn.Φ0_pos.le) (mul_nonneg hn.α_pos.le hn.α'_pos.le)
  have harith : (D.h⁻¹) ^ 4 * F ≤ _ := near_arith (β := D.β) hn.h_pos
    (hn.h_le.trans (by norm_num)) hn.ϑ_nonneg (le_cellError δ D.R D.ϑ) (Nat.cast_nonneg D.M)
  have hF : 0 ≤ F := by
    have := hn.ϑ_nonneg
    have := cellError_nonneg hn.ϑ_nonneg δ D.R
    have := hn.h_pos
    positivity
  calc _ ≤ ∑ _k ∈ K, T * F := norm_sum_le_of_le _ fun k hk ↦
        (hnear D k hD (hK k hk)).trans_eq (by rw [hTdef, hFdef]; ring)
    _ ≤ 2 ^ 8 * (D.h⁻¹) ^ 4 * (T * F) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hT hF)
    _ = 2 ^ 8 * T * ((D.h⁻¹) ^ 4 * F) := by ring
    _ ≤ 2 ^ 8 * T * (2 * ((2 + (D.M : ℝ)) ^ 21 *
          cellBracket D.h D.β (cellError δ D.R D.ϑ))) := by gcongr
    _ = _ := by rw [hTdef, bound]; ring

/-- **The sum over the far cells** (Supplement, `lem:cell-cancellation`, Step 7): the bound of Step
1 (`CellHyp.norm_sum_far_le`) in the form of `eq:cell-cancellation`. -/
theorem norm_sum_far_le (hα : D.h * D.α ≤ D.r) {K : Finset Z4}
    (hK : ∀ k ∈ K, ¬IsNearCell D.q D.R D.M k) :
    ‖∑ k ∈ K, fderiv ℂ (cellSum D.cells D.Wf k) D.B D.δB‖ ≤ D.bound (2 ^ 13) := by
  have hn := D.numbers
  have hCr := hn.CΦ_div_nonneg
  have hαα' : 0 ≤ D.α * D.α' := mul_nonneg hn.α_pos.le hn.α'_pos.le
  have hΦ0 := hn.Φ0_pos.le
  have hε := cellError_nonneg hn.ϑ_nonneg δ D.R
  have hsq : (D.CΦ / D.r) ^ 2 ≤ (1 + D.CΦ / D.r) ^ 4 :=
    (pow_le_pow_left₀ hCr (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have harith := far_arith (β := D.β) hn.h_pos (hn.h_le.trans (by norm_num)) hε
    (Nat.cast_nonneg D.M) hn.R_mul_h
  have hR : 0 ≤ D.R ^ 4 * D.h ^ 2 * cellError δ D.R D.ϑ := by positivity
  calc _ ≤ 2 ^ 13 * ((D.CΦ / D.r) ^ 2 * D.Φ0 * (D.α * D.α') *
        (D.R ^ 4 * D.h ^ 2 * cellError δ D.R D.ϑ)) :=
        (D.hyp.norm_sum_far_le hn D.data hα K hK).trans_eq (by ring)
    _ ≤ 2 ^ 13 * ((1 + D.CΦ / D.r) ^ 4 * D.Φ0 * (D.α * D.α') * ((2 + (D.M : ℝ)) ^ 21 *
        cellBracket D.h D.β (cellError δ D.R D.ϑ))) := by gcongr
    _ = _ := by rw [bound]; ring

end CellProblem

/-- **Step 7 of the proof of `lem:cell-cancellation`** (Supplement): the bound of a near cell with
the number `C` gives `eq:cell-cancellation` with the number `2⁹ C + 2¹³`, by the sum over the near
cells, at most `2⁸ h⁻⁴` in number, and the far cells. -/
theorem NearCellBound.cellCancellationBound {hG : G.LieInput} {δ C : ℝ} (hC : 0 ≤ C)
    (hnear : NearCellBound.{u, v} hG δ C) :
    CellCancellationBound.{u, v} hG δ (2 ^ 9 * C + 2 ^ 13) := by
  classical
  intro D hD
  have hn := D.numbers
  have hhα : 0 ≤ D.h * D.α := mul_nonneg hn.h_pos.le hn.α_pos.le
  have hα : D.h * D.α ≤ D.r := by
    have : 2 ^ 12 * D.R * D.h * D.α ≤ D.r := hD
    nlinarith [hn.four_le_R]
  have hB : D.B ∈ ball 0 (2 * D.r) :=
    mem_ball_zero_iff.2 (by linarith [D.data.data.norm_le hhα, hn.r_pos])
  rw [D.hyp.fderiv_Wsum_eq_sum_cellSum hB, _root_.sum_apply,
    ← sum_filter_add_sum_filter_not _ (IsNearCell D.q D.R D.M), D.bound_eq_mul, add_mul,
    ← D.bound_eq_mul, ← D.bound_eq_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (D.norm_sum_near_le hC hnear hD fun _ hk ↦ (mem_filter.1 hk).2)
    (D.norm_sum_far_le hα fun _ hk ↦ (mem_filter.1 hk).2))

/-- The bound is monotone in its number. -/
theorem CellCancellationBound.mono {hG : G.LieInput} {δ C C' : ℝ}
    (h : CellCancellationBound.{u, v} hG δ C) (hC : C ≤ C') :
    CellCancellationBound.{u, v} hG δ C' :=
  fun D hD ↦ (h D hD).trans (D.bound_mono hC)

/-- **The relevant part of a sum of cell functions** (Supplement, `lem:cell-cancellation`): there is
a number `C_cc`, at most a power of `1/δ` times a number of `G`, for which `eq:cell-cancellation`
holds. -/
theorem exists_cellCancellationBound (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ δ, 0 < δ → δ ≤ 1 → CellCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  obtain ⟨C, p, hC, h⟩ := exists_nearCellBound_cellSum.{u, v} hG
  refine ⟨2 ^ 9 * C + 2 ^ 13, p, by positivity, fun δ hδ₀ hδ₁ ↦
    CellCancellationBound.mono
      (NearCellBound.cellCancellationBound (by positivity) (h δ hδ₀ hδ₁)) ?_⟩
  have : 1 ≤ (1 / δ) ^ p := one_le_pow₀ ((one_le_div hδ₀).2 hδ₁)
  linarith

/-! ### The jet -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : E → ℂ}
  {B δB : E} {r b K : ℝ}

/-- The function `g(ε) = DW(ε B)[δB]` on the disc `|ε| ≤ r / b`, for `‖B‖ ≤ b`: it is holomorphic,
bounded by `K`, zero at zero, and its coefficients are the terms `pTerm W B δB k` (Core, the proof
of `lem:jet-cancellation`). -/
private theorem jet_function (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hW₀ : fderiv ℂ W 0 = 0)
    (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b) (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) :
    ∃ ρ : ℝ≥0, (ρ : ℝ) = r / b ∧ 0 < ρ ∧
      DifferentiableOn ℂ (fun ε : ℂ ↦ fderiv ℂ W (ε • B) δB) (closedBall 0 ρ) ∧
      (∀ z ∈ sphere (0 : ℂ) ρ, ‖fderiv ℂ W (z • B) δB‖ ≤ K) ∧
      fderiv ℂ W ((0 : ℂ) • B) δB = 0 ∧
      ∀ k, Jet.cf (fun ε : ℂ ↦ fderiv ℂ W (ε • B) δB) ρ k = pTerm W B δB k := by
  have hρ : 0 < r / b := div_pos hr hb
  have hmem {ε : ℂ} (hε : ‖ε‖ ≤ r / b) : ‖ε • B‖ ≤ r := by
    rw [norm_smul]
    calc ‖ε‖ * ‖B‖ ≤ r / b * b := by gcongr
      _ = r := div_mul_cancel₀ r hb.ne'
  have hρB : r / b * ‖B‖ ≤ r := by
    calc r / b * ‖B‖ ≤ r / b * b := by gcongr
      _ = r := div_mul_cancel₀ r hb.ne'
  refine ⟨⟨r / b, hρ.le⟩, rfl, hρ, fun ε hε ↦ ?_, fun z hz ↦ ?_, by simp [hW₀], fun k ↦ ?_⟩
  · have hε' := hmem (mem_closedBall_zero_iff.1 hε)
    have h₁ : DifferentiableAt ℂ (fun x ↦ fderiv ℂ W x δB) (ε • B) :=
      (hW.fderiv _ (mem_ball_zero_iff.2 (by linarith))).differentiableAt.clm_apply
        (differentiableAt_const δB)
    exact (h₁.comp ε (differentiableAt_id.smul_const B)).differentiableWithinAt
  · exact hK _ (hmem (mem_sphere_zero_iff_norm.1 hz).le)
  · exact cf_eq_jet hW B δB hρ (hρB.trans_lt (by linarith)) k

/-- **The remainder of the jet** (Core, `lem:jet-cancellation`, `eq:jet-remainder`), for a function
`W` holomorphic for `‖x‖ < 2 r` with `DW(0) = 0`, `|DW(x)[δB]| ≤ K` for `‖x‖ ≤ r`, and
`‖B‖ ≤ b ≤ r / 2`. -/
theorem norm_fderiv_sub_pTerm_le (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r)))
    (hW₀ : fderiv ℂ W 0 = 0) (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b)
    (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) (hbr : b ≤ r / 2) :
    ‖fderiv ℂ W B δB - (pTerm W B δB 1 + pTerm W B δB 2 + pTerm W B δB 3)‖ ≤
      2 * K * (b / r) ^ 4 := by
  obtain ⟨ρ, hρ, hρ₀, hd, hs, h₀, hcf⟩ := jet_function hW hW₀ hr hb hB hK
  have h := Jet.jet_remainder hρ₀ (by rw [hρ, le_div_iff₀ hb]; linarith) hd hs h₀
  rw [hcf, hcf, hcf, one_smul, hρ, div_eq_mul_inv, ← inv_pow, inv_div] at h
  exact h

/-- **The jet of a function with a bound for small data** (Core, `lem:jet-cancellation`,
`eq:jet-cancellation`), for `W`, `r`, `b` and `K` as in `norm_fderiv_sub_pTerm_le` without
`b ≤ r / 2`: if `|DW(ε B)[δB]| ≤ ε A` for `0 < ε ≤ ε₀`, where `ε₀ ≤ 1` and `ε₀ ≤ r / (2 b)`, then
the terms of the orders two to four have a sum of at most `41 (A + 2 K ε₀³ (b / r)⁴) / ε₀²`. -/
theorem norm_pTerm_add_le (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hW₀ : fderiv ℂ W 0 = 0)
    (hr : 0 < r) (hb : 0 < b) (hB : ‖B‖ ≤ b)
    (hK : ∀ B'', ‖B''‖ ≤ r → ‖fderiv ℂ W B'' δB‖ ≤ K) {ε₀ A : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hε₂ : ε₀ ≤ r / b / 2)
    (hA : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖fderiv ℂ W ((ε : ℂ) • B) δB‖ ≤ ε * A) :
    ‖pTerm W B δB 1 + pTerm W B δB 2 + pTerm W B δB 3‖ ≤
      41 * (A + 2 * K * ε₀ ^ 3 * (b / r) ^ 4) / ε₀ ^ 2 := by
  obtain ⟨ρ, hρ, hρ₀, hd, hs, h₀, hcf⟩ := jet_function hW hW₀ hr hb hB hK
  have h := Jet.jet_cancellation hρ₀ hd hs h₀ hε₀ hε₁ (hρ ▸ hε₂) hA
  rw [hcf, hcf, hcf, hρ, div_eq_mul_inv (2 * K * ε₀ ^ 3), ← inv_pow, inv_div] at h
  exact h

end Jet

/-- The arithmetic of the small factors: `2 K ε₀³ (hα / r)⁴ ≤ (C_Φ / r²) Φ⁰ R h² α α'` for
`ε₀ ≤ r / (2¹² R h α)` and `K = 2¹² (C_Φ / r) Φ⁰ R⁴ h α'`. -/
private theorem jet_arith {R h r CΦ Φ0 α α' ε₀ : ℝ} (hR : 0 < R) (hh : 0 < h) (hr : 0 < r)
    (hCΦ : 0 ≤ CΦ) (hΦ0 : 0 ≤ Φ0) (hα : 0 < α) (hα' : 0 ≤ α') (hε₀ : 0 ≤ ε₀)
    (hε : ε₀ ≤ r / (2 ^ 12 * R * h * α)) :
    2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * ε₀ ^ 3 * (h * α / r) ^ 4 ≤
      CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := by
  calc _ ≤ 2 * (2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α')) * (r / (2 ^ 12 * R * h * α)) ^ 3 *
        (h * α / r) ^ 4 := by gcongr
    _ = CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' / 2 ^ 23 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

/-- The largest factor `ε₀ ≤ 1` with `ε₀ ≤ r / c`. -/
private theorem exists_small_factor {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ε₀ ≤ r / c ∧ 1 / ε₀ ^ 2 ≤ max 1 ((c / r) ^ 2) := by
  refine ⟨min 1 (r / c), lt_min one_pos (div_pos hr hc), min_le_left _ _, min_le_right _ _, ?_⟩
  rcases min_choice 1 (r / c) with h | h <;> rw [h]
  · simp
  · rw [one_div, ← inv_pow, inv_div]
    exact le_max_right _ _

/-- **The proof of `lem:cell-jet-cancellation` from `lem:cell-cancellation`** (Supplement), with the
same number: the bound of `lem:cell-cancellation` at the data `ε B` and `δB` for small `ε`. -/
theorem CellCancellationBound.cellJetCancellationBound {hG : G.LieInput} {δ C : ℝ}
    (hC : CellCancellationBound.{u, v} hG δ C) : CellJetCancellationBound.{u, v} hG δ C := by
  intro D
  have hn := D.numbers
  have hh := hn.h_pos
  have hr := hn.r_pos
  have hα := hn.α_pos
  have hR : 0 < D.R := by linarith [hn.four_le_R]
  have hhα : 0 < D.h * D.α := mul_pos hh hα
  have hB := D.data.data.norm_le hhα.le
  have hW := D.hyp.analyticOnNhd_Wsum
  have hW₀ := D.hyp.fderiv_Wsum_zero hr
  have hK (B'') (hB'' : ‖B''‖ ≤ D.r) := D.hyp.norm_fderiv_Wsum_le hn D.data hB''
  refine ⟨?_, fun hsmall ↦ (norm_fderiv_sub_pTerm_le hW hW₀ hr hhα hB hK hsmall).trans_eq
    (by ring)⟩
  -- the small factors
  have hc : 0 < 2 ^ 12 * D.R * D.h * D.α := by positivity
  obtain ⟨ε₀, hε₀, hε₁, hεc, hεinv⟩ := exists_small_factor hr hc
  have hε₂ : ε₀ ≤ D.r / (D.h * D.α) / 2 := by
    refine hεc.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith [hn.four_le_R])
  have hεA (ε : ℝ) (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) :
      ‖fderiv ℂ (Wsum D.Wf) ((ε : ℂ) • D.B) D.δB‖ ≤ ε * D.bound C := by
    rw [← D.bound_smul hε (hεε₀.trans hε₁)]
    refine hC (D.smul hε (hεε₀.trans hε₁)) ?_
    change 2 ^ 12 * D.R * D.h * (ε * D.α) ≤ D.r
    linarith [(le_div_iff₀ hc).1 (hεε₀.trans hεc)]
  have hA₀ : 0 ≤ D.bound C :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hεA ε₀ hε₀ le_rfl)) hε₀
  have hCΦ : 0 ≤ D.CΦ := by linarith [hn.one_le_CΦ]
  have harith := jet_arith hR hh hr hCΦ hn.Φ0_pos.le hα hn.α'_pos.le hε₀.le hεc
  have hT : 0 ≤ D.CΦ / D.r ^ 2 * D.Φ0 * D.R * D.h ^ 2 * D.α * D.α' :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hn.Φ0_pos.le) hR.le)
      (sq_nonneg _)) hα.le) hn.α'_pos.le
  calc _ ≤ 41 * (D.bound C + 2 * (2 ^ 12 * (D.CΦ / D.r) * D.Φ0 * D.R ^ 4 * (D.h * D.α')) *
          ε₀ ^ 3 * (D.h * D.α / D.r) ^ 4) / ε₀ ^ 2 :=
        norm_pTerm_add_le hW hW₀ hr hhα hB hK hε₀ hε₁ hε₂ hεA
    _ ≤ 41 * (D.bound C + D.CΦ / D.r ^ 2 * D.Φ0 * D.R * D.h ^ 2 * D.α * D.α') / ε₀ ^ 2 := by gcongr
    _ = 41 * (1 / ε₀ ^ 2) *
          (D.bound C + D.CΦ / D.r ^ 2 * D.Φ0 * D.R * D.h ^ 2 * D.α * D.α') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεinv (by norm_num))
        (add_nonneg hA₀ hT)

/-- **The jet of a sum of cell functions** (Supplement, `lem:cell-jet-cancellation`): there is a
number `C_cc`, at most a power of `1/δ` times a number of `G`, for which `eq:cell-cancellation`
holds under the hypotheses of `lem:cell-cancellation`, and for which, without the condition `2¹² R h
α ≤ r`, the terms of the orders two to four and the remainder have the bounds of Core,
`lem:jet-cancellation`. -/
theorem exists_cellJetCancellationBound (hG : G.LieInput) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 →
      CellCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) ∧
        CellJetCancellationBound.{u, v} hG δ (C * (1 / δ) ^ p) := by
  obtain ⟨C, p, hC, h⟩ := exists_cellCancellationBound.{u, v} hG
  exact ⟨C, p, hC, fun δ hδ₀ hδ₁ ↦ ⟨h δ hδ₀ hδ₁,
    CellCancellationBound.cellJetCancellationBound (h δ hδ₀ hδ₁)⟩⟩

end CoreLean.RetainedNear

end
