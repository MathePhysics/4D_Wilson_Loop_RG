module

public import CoreLean.WilsonLoop.Proof.MixedShellProducts
public import CoreLean.WilsonLoop.Proof.PairLayerBounds

/-!
# Mixed shells from four nonnegative integrals

## Main result

`StoppingTerms.PairPresentation.hasMixedShell_of_lintegral` constructs the mixed shell
of [WL] `thm:lf-comparison` on a presented pair. Each run uses its own charge twice,
once for the mass with sharpened soft factors and once for the integrated sharp change.

## Implementation notes

The coefficient `d` only multiplies the sharpened masses. For failures `f = 1 - P_A`
and `g = 1 - P_B`, the sharp error on side A contains `(P_B - P_A)⁺` with the original
soft factors. This error may be nonzero even when the family of soft factors is empty.

For `PairPresentation.HasLayerBounds.mixed`, take `t = exp (-c H) + w`, `V = 1 + P`,
and use `2 * C` as the comparison constant. The charges must be the ones used for
`ComponentHistory.HasYoungCharges` on the separate runs. The choice of a common `C`
before the eventual cutoff and the summability of those charges remain external.

## References

* [WL] `lem:soft-shells`, `cor:tested-quantities`, `thm:lf-comparison`.
* Supplement `lem:matched-terms`, `eq:excess-tests`, `prop:two-run-density-operation`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

/-- One side of [WL] `eq:three-piece`. Given the factorisation and local comparison on
the positive tested density, the two assumed nonnegative integral bounds give integrable
majorants with the same real bounds. The sharp majorant is the actual positive change
as in Supplement `eq:excess-tests`. -/
private theorem mixed_shell_side_of_lintegral
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    (a b : Ω → ι → ℝ) (c f g test r : Ω → ℝ) (δ : ι → ℝ) {d R u : ℝ}
    (hδ : ∑ l ∈ s, δ l ≤ d) (hd : 0 ≤ d)
    (h : ∀ᵐ x ∂μ, 0 ≤ c x ∧ 0 ≤ f x ∧ 0 ≤ g x ∧
      ∀ l ∈ s, a x l ∈ Set.Icc 0 1 ∧ b x l ∈ Set.Icc 0 1)
    (hr : ∀ᵐ x ∂μ, 0 ≤ r x)
    (ht : ∀ᵐ x ∂μ, test x = (c x * ∏ l ∈ s, a x l) * f x)
    (hl : ∀ᵐ x ∂μ, 0 < test x * r x → ∀ l ∈ s, |a x l - b x l| ≤ δ l)
    (hi : Integrable (fun x ↦ test x * r x) μ)
    (hm : AEStronglyMeasurable (fun x ↦ sharpSoftWeight s (a x) (c x) * f x * r x) μ)
    (he : AEStronglyMeasurable (fun x ↦ (c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * r x) μ)
    (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hmass : (∫⁻ x, ENNReal.ofReal (sharpSoftWeight s (a x) (c x) * f x * r x) ∂μ) ≤
      ENNReal.ofReal u)
    (herr : (∫⁻ x, ENNReal.ofReal ((c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * r x) ∂μ) ≤
      ENNReal.ofReal (R * u)) :
    (∀ᵐ x ∂μ, test x = (c x * ∏ l ∈ s, a x l) * f x ∧
      0 ≤ c x * ∏ l ∈ s, a x l ∧ 0 ≤ f x) ∧
    (∀ᵐ x ∂μ, ((c x * ∏ l ∈ s, a x l) - (c x * ∏ l ∈ s, b x l))⁺ * f x * r x ≤
      d * (sharpSoftWeight s (a x) (c x) * f x * r x)) ∧
    Integrable (fun x ↦ sharpSoftWeight s (a x) (c x) * f x * r x) μ ∧
    Integrable (fun x ↦ (c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * r x) μ ∧
    (∫ x, sharpSoftWeight s (a x) (c x) * f x * r x ∂μ) ≤ u ∧
    (∫ x, (c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * r x ∂μ) ≤ R * u := by
  have ha : ∀ᵐ x ∂μ, 0 ≤ c x * ∏ l ∈ s, a x l := by
    filter_upwards [h] with x hx
    obtain ⟨hc, -, -, hab⟩ := hx
    exact mul_nonneg hc (prod_nonneg fun l hl ↦ (hab l hl).1.1)
  -- The sharpened mass has finite lower integral by its own charge.
  obtain ⟨hsoft, imass, ierr⟩ := mixed_shell_side_of_products (μ := μ) s a b c f g r δ hδ hd
    (by
      filter_upwards [h, hr] with x hx hrx
      obtain ⟨hc, hf, hg, hab⟩ := hx
      exact ⟨hc, hf, hg, hrx, hab⟩)
    (by filter_upwards [ht, hl] with x htx hlx using by rwa [← htx])
    (hi.congr (by filter_upwards [ht] with x htx using congrArg (· * r x) htx))
    hm he (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have bound {F : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hF : AEStronglyMeasurable F μ)
      (hlin : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal v) (h₀ : 0 ≤ᵐ[μ] F) :
      (∫ x, F x ∂μ) ≤ v := by
    rw [integral_eq_lintegral_of_nonneg_ae h₀ hF]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hv)
  refine ⟨?_, hsoft, imass, ierr, bound hu hm hmass ?_, bound (mul_nonneg hR hu) he herr ?_⟩
  · filter_upwards [ht, ha, h] with x htx hax hx using ⟨htx, hax, hx.2.1⟩
  · filter_upwards [h, hr] with x hx hrx
    exact mul_nonneg (mul_nonneg (sharpSoftWeight_nonneg s _ hx.1) hx.2.1) hrx
  · filter_upwards [ha, hr] with x hax hrx
    exact mul_nonneg (mul_nonneg hax (posPart_nonneg _)) hrx

namespace StoppingTerms

variable {W W' : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
variable {i : A.expansion.Index} {i' : B.expansion.Index}

/-- The four nonnegative integral bounds on a pair imply the mixed shell of [WL]
`thm:lf-comparison` with twice the local constant. The factorisations, ranges and
measurability of the four integrands are assumed here (expected from the physical
presentation of Supplement `lem:matched-terms` and [WL] `eq:three-piece`).

The local soft errors, including inverse cascade widths, are assumed only on each run's
positive tested density (expected from [WL] `cor:tested-quantities` and `lem:soft-shells`).
Their sum and its rate are assumed here (expected from the counts in `thm:lf-comparison`).
The two sharpened masses are assumed bounded by nonnegative history charges (expected
from the marked `eq:term-majorant`). The two sharp errors are assumed bounded at rate
`C * t * V` against the same charges (expected from Supplement `eq:excess-tests` after
propagation by `prop:two-run-density-operation`). -/
theorem PairPresentation.hasMixedShell_of_lintegral
    (p : A.PairPresentation B i i') {ι : Type*} (s : Finset ι)
    (a b : p.Ω → ι → ℝ) (c f g : p.Ω → ℝ) (δ : ι → ℝ) {d C t V uA vB : ℝ}
    (hδ : ∑ l ∈ s, δ l ≤ d) (hd : 0 ≤ d)
    (h : ∀ᵐ x ∂p.μ, 0 ≤ c x ∧ 0 ≤ f x ∧ 0 ≤ g x ∧
      ∀ l ∈ s, a x l ∈ Set.Icc 0 1 ∧ b x l ∈ Set.Icc 0 1)
    (hA : ∀ᵐ x ∂p.μ, p.testA x = (c x * ∏ l ∈ s, a x l) * f x)
    (hB : ∀ᵐ x ∂p.μ, p.testB x = (c x * ∏ l ∈ s, b x l) * g x)
    (hlA : ∀ᵐ x ∂p.μ, 0 < p.testA x * p.restA x → ∀ l ∈ s, |a x l - b x l| ≤ δ l)
    (hlB : ∀ᵐ x ∂p.μ, 0 < p.testB x * p.restB x → ∀ l ∈ s, |a x l - b x l| ≤ δ l)
    (hmA : AEStronglyMeasurable (fun x ↦ sharpSoftWeight s (a x) (c x) * f x * p.restA x) p.μ)
    (hmB : AEStronglyMeasurable (fun x ↦ sharpSoftWeight s (b x) (c x) * g x * p.restB x) p.μ)
    (heA : AEStronglyMeasurable (fun x ↦ (c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * p.restA x) p.μ)
    (heB : AEStronglyMeasurable (fun x ↦ (c x * ∏ l ∈ s, b x l) * (g x - f x)⁺ * p.restB x) p.μ)
    (hsoft : d ≤ C * t * V) (hu : 0 ≤ uA) (hv : 0 ≤ vB)
    (h₁ : (∫⁻ x, ENNReal.ofReal (sharpSoftWeight s (a x) (c x) * f x * p.restA x) ∂p.μ) ≤
      ENNReal.ofReal uA)
    (h₂ : (∫⁻ x, ENNReal.ofReal (sharpSoftWeight s (b x) (c x) * g x * p.restB x) ∂p.μ) ≤
      ENNReal.ofReal vB)
    (h₃ : (∫⁻ x, ENNReal.ofReal ((c x * ∏ l ∈ s, a x l) * (f x - g x)⁺ * p.restA x) ∂p.μ) ≤
      ENNReal.ofReal (C * t * V * uA))
    (h₄ : (∫⁻ x, ENNReal.ofReal ((c x * ∏ l ∈ s, b x l) * (g x - f x)⁺ * p.restB x) ∂p.μ) ≤
      ENNReal.ofReal (C * t * V * vB)) :
    p.HasMixedShell (2 * C * t * V * (uA + vB)) := by
  have hR : 0 ≤ C * t * V := hd.trans hsoft
  obtain ⟨ha, hsA, isA, ieA, hmassA, herrA⟩ :=
    mixed_shell_side_of_lintegral s a b c f g p.testA p.restA δ hδ hd h p.restA_nonneg
      hA hlA p.integrable_massA hmA heA hR hu h₁ h₃
  -- Reverse the soft comparison only on B's own positive density.
  obtain ⟨hb, hsB, isB, ieB, hmassB, herrB⟩ :=
    mixed_shell_side_of_lintegral s b a c g f p.testB p.restB δ hδ hd
      (by
        filter_upwards [h] with x hx
        obtain ⟨hc, hf, hg, hab⟩ := hx
        exact ⟨hc, hg, hf, fun l hl ↦ (hab l hl).symm⟩)
      p.restB_nonneg hB
      (by
        filter_upwards [hlB] with x hx
        intro hpos l hl
        rw [abs_sub_comm]
        exact hx hpos l hl)
      p.integrable_massB hmB heB hR hv h₂ h₄
  -- Use the exact sharp changes as majorants, without a factor of d.
  exact ⟨_, _, f, g, _, _, _, _, d, ha, hb, hsA, hsB,
    .of_forall fun _ ↦ le_rfl, .of_forall fun _ ↦ le_rfl, isA, isB, ieA, ieB,
    mixed_shell_cost_le hd hsoft hu hv hmassA hmassB herrA herrB⟩

end StoppingTerms
end CoreLean.WilsonLoop
