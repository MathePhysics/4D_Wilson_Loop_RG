module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.TestDifference

/-!
# The change of a normalised average between two spaces with a common cover

`TestDifference` compares two normalised averages `∫ g p` and `∫ h q` over one space. Here the
first is an average over `(X, ν)` and the second over `(Y, τ)`, and the two are compared on a space
`(Ω, μ)` with measure preserving maps `a : Ω → X` and `b : Ω → Y`. The maps need not be
invertible, so that they may forget variables read by one side only. In the proof of Supplement
`eq:excess-tests` (`sec:two-run-density-operation`) the two spaces are the gauge groups of a stage
in two runs.

## Main statements

* `MeasureTheory.posPart_setIntegral_sub_le_support_shell`: on one space, the variant of
  `posPart_setIntegral_sub_le_shell` whose sharp thresholds are compared only where the first test
  `p` does not vanish. The shell is restricted to that set and is paid by the density `g`.
* `MeasureTheory.MeasurePreserving.posPart_setIntegral_sub_le_shell`: the same for averages over
  two spaces with a common cover.

## Implementation notes

Where `p` vanishes, `q ≤ p + ε` alone bounds the increase of the test, and nothing is needed about
the threshold function `u` of the first side: in the application `u` is the size of coordinates
that exist only where `p` does not vanish. The shell is an integral against the density `g` of the
first side, at the cost of the factor `1 + D`, since `h ≤ (1 + D) g`.

The nonnegativity of `(1 + D) g`, all that is used of the sign of `g`, follows from `h ≥ 0` and
`|h - g| ≤ D g`; no sign of `g` or `D` is assumed.

## References

* Supplement `sec:two-run-density-operation`, `eq:excess-tests` and its proof.
-/

@[expose] public section

open Set

namespace MeasureTheory

section OneSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h p q u v : X → ℝ} {r η ε D : ℝ}

/-- **The positive change of normalised averages with sharp thresholds, against the shell of the
first side** (Supplement, the proof of `eq:excess-tests`): let `g`, `h` have integral one,
`h ≥ 0`, `|h - g| ≤ D g`, and let `p`, `q` be tests with values in `[0, 1]`. Suppose that wherever
`h q > 0` and `v < r`, the tests satisfy `q ≤ p + ε`, and `u ≤ v + η` if moreover `p > 0`. Then
`(∫_{v < r} h q - ∫_{u < r} g p)⁺` is at most
`D (1 - ∫_{u < r} g p) + ε + (1 + D) ∫_{p > 0, r ≤ u ≤ r + η} g`. -/
theorem posPart_setIntegral_sub_le_support_shell (hε : 0 ≤ ε)
    (hg : ∫ x, g x ∂μ = 1) (hh : ∫ x, h x ∂μ = 1) (hu : Measurable u) (hv : Measurable v)
    (hp : Measurable p) (hq : AEStronglyMeasurable q μ) (hh₀ : 0 ≤ᵐ[μ] h)
    (hD : ∀ᵐ x ∂μ, |h x - g x| ≤ D * g x) (hp₁ : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1)
    (hq₁ : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1)
    (huv : ∀ᵐ x ∂μ, 0 < h x → 0 < q x → v x < r →
      q x ≤ p x + ε ∧ (0 < p x → u x ≤ v x + η)) :
    ((∫ x in {x | v x < r}, h x * q x ∂μ) - ∫ x in {x | u x < r}, g x * p x ∂μ)⁺ ≤
      D * (1 - ∫ x in {x | u x < r}, g x * p x ∂μ) + ε +
        (1 + D) * ∫ x in {x | 0 < p x ∧ r ≤ u x ∧ u x ≤ r + η}, g x ∂μ := by
  have hs : MeasurableSet {x | u x < r} := measurableSet_lt hu measurable_const
  have ht : MeasurableSet {x | v x < r} := measurableSet_lt hv measurable_const
  have hS : MeasurableSet {x | 0 < p x ∧ r ≤ u x ∧ u x ≤ r + η} :=
    (measurableSet_lt measurable_const hp).inter
      ((measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const))
  set s := {x | u x < r}
  set t := {x | v x < r}
  set S := {x | 0 < p x ∧ r ≤ u x ∧ u x ≤ r + η}
  have hgi := integrable_of_integral_eq_one hg
  have hhi := integrable_of_integral_eq_one hh
  have hmem {f : X → ℝ} {A : Set X} (hf : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x ∂μ, A.indicator f x ∈ Icc (0 : ℝ) 1 :=
    hf.mono fun x hx ↦ by
      by_cases hxA : x ∈ A
      · rwa [indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA]
        exact ⟨le_rfl, zero_le_one⟩
  have hb₁ := hhi.const_mul ε
  have hb₂ := (hgi.indicator hS).const_mul (1 + D)
  have key := posPart_integral_mul_sub_le_failure (D := D)
    (b := fun x ↦ ε * h x + (1 + D) * S.indicator g x) hg
    (hp.aestronglyMeasurable.indicator hs) (hmem hp₁) (hb₁.add hb₂) hh (hq.indicator ht)
    (hmem hq₁) hD hh₀ ?_
  · simp_rw [← indicator_mul_right, integral_indicator hs, integral_indicator ht] at key
    rwa [integral_add hb₁ hb₂, integral_const_mul, integral_const_mul, hh, mul_one,
      integral_indicator hS, ← add_assoc] at key
  filter_upwards [hh₀, hD, hp₁, hq₁, huv] with x (hhx : 0 ≤ h x) hDx hpx hqx hx
  have hhg : h x ≤ (1 + D) * g x := by linarith [le_abs_self (h x - g x)]
  have hgx : 0 ≤ (1 + D) * g x := hhx.trans hhg
  have hp₀ : 0 ≤ s.indicator p x := indicator_apply_nonneg fun _ ↦ hpx.1
  have hS₀ : 0 ≤ (1 + D) * S.indicator g x := by
    by_cases hxS : x ∈ S
    · rwa [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS, mul_zero]
  -- the increase of the test is at most `ε`, or it is at most one and `x` is in the shell
  have hsoft (H : t.indicator q x - s.indicator p x ≤ ε) :
      h x * (t.indicator q x - s.indicator p x)⁺ ≤ ε * h x + (1 + D) * S.indicator g x := by
    rw [mul_comm ε]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (sup_le H hε) hhx) hS₀
  by_cases hxt : x ∈ t
  swap
  · exact hsoft (by rw [indicator_of_notMem hxt]; linarith)
  rcases hhx.eq_or_lt with hh0 | hh0
  · rw [← hh0, zero_mul, mul_zero, zero_add]
    exact hS₀
  rw [indicator_of_mem hxt] at hsoft ⊢
  rcases hqx.1.eq_or_lt with hq0 | hq0
  · exact hsoft (by linarith)
  obtain ⟨hqp, hux⟩ := hx hh0 hq0 hxt
  by_cases hxs : x ∈ s
  · exact hsoft (by rw [indicator_of_mem hxs]; linarith)
  rcases hpx.1.eq_or_lt with hp0 | hp0
  · exact hsoft (by linarith)
  have hxS : x ∈ S := ⟨hp0, not_lt.1 hxs, by linarith [hux hp0, show v x < r from hxt]⟩
  rw [indicator_of_mem hxS]
  refine le_add_of_nonneg_of_le (mul_nonneg hε hhx) ((mul_le_of_le_one_right hhx ?_).trans hhg)
  exact sup_le (by linarith [hqx.2]) zero_le_one

end OneSpace

section TwoSpaces

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure X} {τ : Measure Y} {a : Ω → X} {b : Ω → Y}
  {g p u : X → ℝ} {h q v : Y → ℝ} {r η ε D : ℝ}

/-- The integral over a measurable set is the integral over its preimage under a measure
preserving map, which need not be injective. -/
theorem MeasurePreserving.setIntegral_preimage_of_aestronglyMeasurable {f : X → ℝ} {s : Set X}
    (ha : MeasurePreserving a μ ν) (hs : MeasurableSet s) (hf : AEStronglyMeasurable f ν) :
    ∫ z in a ⁻¹' s, f (a z) ∂μ = ∫ x in s, f x ∂ν :=
  (ha.restrict_preimage hs).integral_comp_of_aestronglyMeasurable hf.restrict

/-- **The positive change between normalised averages over two spaces** (Supplement, the proof of
`eq:excess-tests`): `posPart_setIntegral_sub_le_support_shell` for averages over `(X, ν)` and
`(Y, τ)`, compared through two measure preserving maps `a : Ω → X` and `b : Ω → Y`. The shell on
the right is an integral over the first space. -/
theorem MeasurePreserving.posPart_setIntegral_sub_le_shell (ha : MeasurePreserving a μ ν)
    (hb : MeasurePreserving b μ τ) (hε : 0 ≤ ε)
    (hg : ∫ x, g x ∂ν = 1) (hh : ∫ y, h y ∂τ = 1) (hu : Measurable u) (hv : Measurable v)
    (hp : Measurable p) (hq : AEStronglyMeasurable q τ) (hh₀ : 0 ≤ᵐ[τ] h)
    (hp₁ : ∀ᵐ x ∂ν, p x ∈ Icc (0 : ℝ) 1) (hq₁ : ∀ᵐ y ∂τ, q y ∈ Icc (0 : ℝ) 1)
    (hD : ∀ᵐ z ∂μ, |h (b z) - g (a z)| ≤ D * g (a z))
    (huv : ∀ᵐ z ∂μ, 0 < h (b z) → 0 < q (b z) → v (b z) < r →
      q (b z) ≤ p (a z) + ε ∧ (0 < p (a z) → u (a z) ≤ v (b z) + η)) :
    ((∫ y in {y | v y < r}, h y * q y ∂τ) - ∫ x in {x | u x < r}, g x * p x ∂ν)⁺ ≤
      D * (1 - ∫ x in {x | u x < r}, g x * p x ∂ν) + ε +
        (1 + D) * ∫ x in {x | 0 < p x ∧ r ≤ u x ∧ u x ≤ r + η}, g x ∂ν := by
  have hgi := integrable_of_integral_eq_one hg
  have hhi := integrable_of_integral_eq_one hh
  have hS : MeasurableSet {x | 0 < p x ∧ r ≤ u x ∧ u x ≤ r + η} :=
    (measurableSet_lt measurable_const hp).inter
      ((measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const))
  rw [← hb.setIntegral_preimage_of_aestronglyMeasurable (f := fun y ↦ h y * q y)
      (measurableSet_lt hv measurable_const) (hhi.aestronglyMeasurable.mul hq),
    ← ha.setIntegral_preimage_of_aestronglyMeasurable (f := fun x ↦ g x * p x)
      (measurableSet_lt hu measurable_const) (hgi.aestronglyMeasurable.mul hp.aestronglyMeasurable),
    ← ha.setIntegral_preimage_of_aestronglyMeasurable hS hgi.aestronglyMeasurable]
  exact posPart_setIntegral_sub_le_support_shell (μ := μ) (g := g ∘ a) (h := h ∘ b) (p := p ∘ a)
    (q := q ∘ b) (u := u ∘ a) (v := v ∘ b) hε
    ((ha.integral_comp_of_aestronglyMeasurable hgi.aestronglyMeasurable).trans hg)
    ((hb.integral_comp_of_aestronglyMeasurable hhi.aestronglyMeasurable).trans hh)
    (hu.comp ha.measurable) (hv.comp hb.measurable) (hp.comp ha.measurable)
    (hq.comp_measurePreserving hb) (hb.quasiMeasurePreserving.ae hh₀) hD
    (ha.quasiMeasurePreserving.ae hp₁) (hb.quasiMeasurePreserving.ae hq₁) huv

end TwoSpaces

end MeasureTheory
