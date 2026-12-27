module

public import CoreLean.WilsonLoop.Proof.GroupSum
public import CoreLean.WilsonLoop.Proof.TailToSum

/-!
# The insertions on the term without large-field regions — [WL] `eq:insertion-total`

[WL] (the proof of `lem:term-bound`, "The term `ℓ₀`") bounds the right side of
`eq:insertion-bound` at the traversals of the stopping step: on `ℓ₀` there are no large-field
data, so that only the deviation and the wrapping term remain, and the plaquettes of the
background satisfy `|∂U_{K'} - 1| ≤ 2 c_h (1 + 2κ_s) B_3 ε_{K'} L^{-2K'}` (Core
`lem:old-tests`(ii)), so that `δ*_𝔫(U_{K'}) ≤ 2 c_σ (1 + 2κ_s) B_3 ε_{K'} S_w`
(`eq:deviation-scaling`), with `S_w = Σ_{t ≥ 1} (t + 1)³ e^{-η_w t}`.  Summed over the
traversals of the step, with the cross species, this is the exponent of `eq:family-sum` on `ℓ₀`.

This file proves these steps for a dressed loop of the class, with the bound of the plaquettes of
the background as a hypothesis.  On the chain of a run the hypothesis is supplied by
`ParameterConstants.ChainRunSetting.TermField.plaq_backgroundConfig_le` (Core
`prop:history-regular`(ii)), with `δ = K_b ε̄_n (a₀/a_n)²`.

## Main statements

* `deviationQuantity_le_of_plaqDev_le`: **[WL] `eq:deviation-scaling`**, second part:
  `δ*_𝔫(U) ≤ s² S_w δ` for a field whose plaquettes which meet `Ω` have deviation at most `δ`.
* `insertionBound_le_of_plaqDev_le`, `sum_insertionBound_le_of_plaqDev_le`: without large-field
  regions the right side of `eq:insertion-bound` is at most `C_χ ρ̃_k L^{2k} S_w δ` plus the
  wrapping term, at a traversal and summed over the traversals of the step.
* `DressedLoopForm.IsDressed.norm_familySum_le_of_plaqDev_le`,
  `DressedLoopForm.IsDressed.norm_value_le_of_plaqDev_le`: the class-level form of
  **[WL] `lem:term-bound` on `ℓ₀`** (before `eq:insertion-total`) for a
  dressed loop of the class, with the exponent
  `P [C_χ ρ̃_k L^{2k} S_w δ + (wrapping term)] + Σ_{j ≤ k} A^×_j`, `P` the number of the
  traversals of the step.

## Implementation notes

[WL]'s `I_*(𝒞)` (`eq:insertion-total`) bounds this exponent further with the run: `ρ̃_k` and the
wrapping term by the amplitude `ρ̄` and `S_wr`, and the cross species by `A^×(𝒞)`
(`ParameterConstants.TubeSetting.crossTotal`); that step is not in this file.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:deviation-quantity`,
  `eq:deviation-scaling`, `eq:insertion-bound`, `eq:insertion-total`, `lem:term-bound`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The deviation of a field with small plaquettes -/

section Deviation

variable {N n : ℕ} {G : GaugeGroup N}

/-- The largest deviation over a set of plaquettes is at most a bound of the deviations. -/
theorem maxPlaqDev_le {U : GField G n} {P : Finset (Site n × Fin 4 × Fin 4)} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ p ∈ P, (plaqDev U p : ℝ) ≤ δ) : maxPlaqDev U P ≤ δ := by
  have : P.sup (plaqDev U) ≤ ⟨δ, hδ⟩ := Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.1 (h p hp)
  exact NNReal.coe_le_coe.2 this

variable [NeZero n]

/-- **[WL] `eq:deviation-scaling`**, second part: for a field whose plaquettes which meet `Ω` have
deviation at most `δ`, `δ*_𝔫(U) ≤ s² S_w δ`, with `S_w = Σ_{t ≥ 1} w_t` (`tailSum η 1`); in
[WL], `s = L^k` and `δ = 2 B_3 ε_k L^{-2k}` up to the constant of the norms.  For the background
of a term of a chain run the hypothesis `hU` is
`ParameterConstants.ChainRunSetting.TermField.plaq_backgroundConfig_le`, with
`δ = K_b ε̄_n (a₀/a_n)²`. -/
theorem deviationQuantity_le_of_plaqDev_le {η : ℝ} (hη : 0 < η) (Ω S : Finset (Site n))
    (s R₀ : ℕ) {U : GField G n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p ∈ plaquettesMeeting Ω, (plaqDev U p : ℝ) ≤ δ) :
    deviationQuantity η Ω S s R₀ U ≤ (s : ℝ) ^ 2 * (tailSum η 1 * δ) := by
  rw [deviationQuantity_eq_tsum_deviationLevel hη]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t, tailWeight η t * deviationLevel Ω S s R₀ U t ≤
      {u | 1 ≤ u}.indicator (tailWeight η) t * δ := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [deviationLevel_of_ne_zero _ _ _ _ _ ht,
        Set.indicator_of_mem (show t ∈ {u | 1 ≤ u} from Nat.one_le_iff_ne_zero.2 ht)]
      exact mul_le_mul_of_nonneg_left
        (maxPlaqDev_le hδ fun p hp ↦ hU p (mem_inter.1 hp).1) (tailWeight_nonneg η t)
  calc ∑' t, tailWeight η t * deviationLevel Ω S s R₀ U t
      ≤ ∑' t, {u | 1 ≤ u}.indicator (tailWeight η) t * δ :=
        (summable_tailWeight_mul_deviationLevel hη Ω S s R₀ U).tsum_le_tsum hle
          (((summable_tailWeight hη).indicator _).mul_right δ)
    _ = tailSum η 1 * δ := tsum_mul_right

end Deviation

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-- **The right side of `eq:insertion-bound` without large-field regions, for a background with
small plaquettes** ([WL], the proof of `lem:term-bound`, "The term `ℓ₀`"): if the plaquettes of
`U` which meet `Ω_k` have deviation at most `δ`, it is at most `C_χ ρ̃_k L^{2k} S_w δ` plus the
wrapping term. -/
theorem insertionBound_le_of_plaqDev_le (c : DressedLoopConstants Λ) (hΛ : 0 < Λ)
    {b : DressedLoopBounds} (hb : b.Nonneg) {k : ℕ} {ℓ : Label C k}
    (hZ : ℓ.NoLargeFields) {κ : Type*} (γ : κ → List (Bond C.size)) {U : GField G C.size}
    {δ : ℝ} (hδ : 0 ≤ δ) (hU : ∀ p ∈ plaquettesMeeting (ℓ.Ω k), (plaqDev U p : ℝ) ≤ δ)
    (𝔫 : κ × ℕ) :
    insertionBound c b ℓ γ U 𝔫 ≤
      b.devCoeff * (((C.L ^ k : ℕ) : ℝ) ^ 2 * (tailSum c.tailRate 1 * δ)) + b.wrapBound := by
  rw [insertionBound_of_Z_eq_empty c b (Label.noLargeFields_iff_Z_eq_empty.1 hZ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (deviationQuantity_le_of_plaqDev_le (c.tailRate_pos hΛ) _ _ _ _ hδ hU) hb.devCoeff) _

/-- **The exponent of `eq:family-sum` on the term without large-field regions** ([WL], the proof
of `lem:term-bound`: "summing over the traversals"): if the plaquettes of `U` which meet `Ω_k`
have deviation at most `δ`, the sum of the right sides of `eq:insertion-bound` at the traversals
of the step is at most `P [C_χ ρ̃_k L^{2k} S_w δ + (wrapping term)]`, with `P` the number of the
traversals. -/
theorem sum_insertionBound_le_of_plaqDev_le (c : DressedLoopConstants Λ) (hΛ : 0 < Λ)
    {b : DressedLoopBounds} (hb : b.Nonneg) {k : ℕ} {ℓ : Label C k}
    (hZ : ℓ.NoLargeFields) {κ : Type*} [DecidableEq κ] [Fintype κ] (γ : κ → List (Bond C.size))
    {U : GField G C.size} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p ∈ plaquettesMeeting (ℓ.Ω k), (plaqDev U p : ℝ) ≤ δ) :
    ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k), insertionBound c b ℓ γ U 𝔫 ≤
      (loopTraversals γ (C.L ^ k)).card *
        (b.devCoeff * (((C.L ^ k : ℕ) : ℝ) ^ 2 * (tailSum c.tailRate 1 * δ)) + b.wrapBound) :=
  (sum_le_sum fun 𝔫 _ ↦ insertionBound_le_of_plaqDev_le c hΛ hb hZ γ hδ hU 𝔫).trans_eq
    (by rw [sum_const, nsmul_eq_mul])

variable {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}

namespace DressedLoopForm.IsDressed

variable {F : DressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput}

/-- **The class-level form of [WL] `lem:term-bound`, the sum over the families on `ℓ₀`** (before
`eq:insertion-total`), for a dressed loop of the class
on the term without large-field regions whose background has plaquettes of deviation at most `δ`
at a field `y` of the support: `|Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ e^I - 1`, with
`I = P [C_χ ρ̃_k L^{2k} S_w δ + (wrapping term)] + Σ_{1 ≤ j ≤ k} A^×_j` and `P` the number of the
traversals of the step. -/
theorem norm_familySum_le_of_plaqDev_le (h : F.IsDressed π c b a hG) (hΛ : 0 < Λ)
    (hb : b.Nonneg) (hZ : t.label.NoLargeFields) {y : t.Field} (hy : t.integrand y ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p ∈ plaquettesMeeting (t.label.Ω k), (plaqDev (t.backgroundField y) p : ℝ) ≤ δ) :
    ‖F.familySum π a hG y‖ ≤ Real.exp ((loopTraversals γ (C.L ^ k)).card *
        (b.devCoeff * (((C.L ^ k : ℕ) : ℝ) ^ 2 * (tailSum c.tailRate 1 * δ)) + b.wrapBound) +
      ∑ j ∈ Icc 1 k, b.crossBound j) - 1 :=
  (h.norm_familySum_le_of_noLargeFields hZ hy).trans (sub_le_sub_right (Real.exp_le_exp.2
    (add_le_add_left (sum_insertionBound_le_of_plaqDev_le c hΛ hb hZ γ hδ hU) _)) 1)

/-- **The class-level form of [WL] `lem:term-bound` on `ℓ₀`** (before `eq:insertion-total`), for
a dressed loop of the class on the term without
large-field regions whose background has plaquettes of deviation at most `δ` at a field `y` of
the support: `|𝒲_k| ≤ |κ| e^{Σ_{j ≤ k} ε_j} e^I` (`eq:term-bound`), with
`I = P [C_χ ρ̃_k L^{2k} S_w δ + (wrapping term)] + Σ_{1 ≤ j ≤ k} A^×_j` and `P` the number of the
traversals of the step. -/
theorem norm_value_le_of_plaqDev_le (h : F.IsDressed π c b a hG) (hΛ : 0 < Λ)
    (hb : b.Nonneg) (hZ : t.label.NoLargeFields) {y : t.Field} (hy : t.integrand y ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p ∈ plaquettesMeeting (t.label.Ω k), (plaqDev (t.backgroundField y) p : ℝ) ≤ δ)
    (κ₀ : ℂ) :
    ‖F.value π a hG κ₀ y‖ ≤ ‖κ₀‖ * Real.exp b.constBound *
      Real.exp ((loopTraversals γ (C.L ^ k)).card *
          (b.devCoeff * (((C.L ^ k : ℕ) : ℝ) ^ 2 * (tailSum c.tailRate 1 * δ)) + b.wrapBound) +
        ∑ j ∈ Icc 1 k, b.crossBound j) :=
  (h.norm_value_le_of_noLargeFields hZ hy κ₀).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (add_le_add_left (sum_insertionBound_le_of_plaqDev_le c hΛ hb hZ γ hδ hU) _))
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
