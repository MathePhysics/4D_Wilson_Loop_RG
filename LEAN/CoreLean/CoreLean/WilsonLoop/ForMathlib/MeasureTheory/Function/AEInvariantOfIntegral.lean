module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A function known through its integrals inherits the symmetries of the integrals

Mathlib has `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`: an integrable function is
determined at almost every point by its integrals over the measurable sets.  Here is the version for
the integrals against bounded strongly measurable functions, and a consequence: if the integrals of
`I` against functions `g` are integrals `∫ B · (g ∘ p)` over another space, and a measure preserving
map of this space, over a measure preserving map `Φ` of the first, leaves `B` invariant, then `I` is
invariant under `Φ`.  For instance `I` may be the integral of `B` over the fibres of `p`.

## Main statements

* `MeasureTheory.Integrable.ae_eq_of_forall_integral_mul_eq`.
* `MeasureTheory.Integrable.ae_comp_eq_of_forall_integral_mul_comp`.
-/

@[expose] public section

namespace MeasureTheory

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜] {μ : Measure α}
  {ν : Measure β}

/-- **An integrable function is determined at almost every point by its integrals against the
strongly measurable functions bounded by `1`.** -/
theorem Integrable.ae_eq_of_forall_integral_mul_eq {f f' : α → 𝕜} (hf : Integrable f μ)
    (hf' : Integrable f' μ) (h : ∀ g : α → 𝕜, StronglyMeasurable g → (∀ x, ‖g x‖ ≤ 1) →
      ∫ x, f x * g x ∂μ = ∫ x, f' x * g x ∂μ) : f =ᵐ[μ] f' := by
  refine hf.ae_eq_of_forall_setIntegral_eq _ _ hf' fun s hs _ ↦ ?_
  have hset (F : α → 𝕜) : ∫ x in s, F x ∂μ = ∫ x, F x * s.indicator 1 x ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hset, hset]
  exact h _ (stronglyMeasurable_one.indicator hs) fun x ↦
    (norm_indicator_le_norm_self _ x).trans norm_one.le

/-- **A function known through integrals over another space inherits their symmetries**: let the
integrals of `I` against bounded measurable functions `g` be `∫ B · (g ∘ p)`.  If `Ψ` and `Φ`
preserve the measures, `p ∘ Ψ = Φ ∘ p`, the map `Φ` has a measurable left inverse `Φ'`, and `B` is
invariant under `Ψ` at almost every point, then `I` is invariant under `Φ` at almost every point. -/
theorem Integrable.ae_comp_eq_of_forall_integral_mul_comp {I : α → 𝕜} {B : β → 𝕜} {p : β → α}
    {Φ Φ' : α → α} {Ψ : β → β} (hI : Integrable I μ) (hB : Integrable B ν) (hp : Measurable p)
    (hint : ∀ g : α → 𝕜, StronglyMeasurable g → (∀ x, ‖g x‖ ≤ 1) →
      ∫ x, I x * g x ∂μ = ∫ y, B y * g (p y) ∂ν)
    (hΦ : MeasurePreserving Φ μ μ) (hΦ' : Measurable Φ') (hinv : Function.LeftInverse Φ' Φ)
    (hΨ : MeasurePreserving Ψ ν ν) (hpΨ : ∀ y, p (Ψ y) = Φ (p y)) (hBΨ : B ∘ Ψ =ᵐ[ν] B) :
    I ∘ Φ =ᵐ[μ] I := by
  refine (hΦ.integrable_comp_of_integrable hI).ae_eq_of_forall_integral_mul_eq hI fun g hg hg₁ ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ I x * g (Φ' x)) (μ.map Φ) :=
    hΦ.map_eq.symm ▸ hI.1.mul (hg.comp_measurable hΦ').aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun y ↦ B y * g (Φ' (p y))) (ν.map Ψ) :=
    hΨ.map_eq.symm ▸ hB.1.mul (hg.comp_measurable (hΦ'.comp hp)).aestronglyMeasurable
  calc ∫ x, I (Φ x) * g x ∂μ = ∫ x, I (Φ x) * g (Φ' (Φ x)) ∂μ := by simp only [hinv _]
    _ = ∫ x, I x * g (Φ' x) ∂μ := by
        rw [← integral_map hΦ.measurable.aemeasurable hm, hΦ.map_eq]
    _ = ∫ y, B y * g (Φ' (p y)) ∂ν := hint _ (hg.comp_measurable hΦ') fun _ ↦ hg₁ _
    _ = ∫ y, B (Ψ y) * g (Φ' (p (Ψ y))) ∂ν := by
        rw [← integral_map hΨ.measurable.aemeasurable hm', hΨ.map_eq]
    _ = ∫ y, B y * g (p y) ∂ν := integral_congr_ae <| hBΨ.mono fun y hy ↦
        congrArg₂ (· * g ·) hy ((congrArg Φ' (hpΨ y)).trans (hinv _))
    _ = ∫ x, I x * g x ∂μ := (hint g hg hg₁).symm

end MeasureTheory
