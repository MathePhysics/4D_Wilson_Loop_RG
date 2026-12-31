module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The change of a normalised average of a test, against its failure probability

Let `g` and `h` be two densities of integral one with `|h - g| ≤ D g`, and `p`, `q` two tests
with values in `[0, 1]`. Bounding `∫ h q - ∫ g p` by the `L¹` distance of the densities costs
`D` itself. Comparing the complements instead,
`∫ h q - ∫ g p = ∫ g (1 - p) - ∫ h (1 - q) = ∫ h (q - p) + ∫ (g - h) (1 - p)`,
the change of the density costs only `D` times the failure probability `1 - ∫ g p` of the first
average. This is the step "writing `θ̄_j^B - θ̄_j^A = ∫ g_B (ψ_B - ψ_A) + ∫ (g_A - g_B)(1 - ψ_A)`"
of the proof of Supplement `eq:excess-tests` (`sec:two-run-density-operation`).

## Main statements

* `MeasureTheory.integral_mul_sub_integral_mul_le`: `∫ h q - ∫ g p ≤ D (1 - ∫ g p) + ∫ b` if
  `h (q - p) ≤ b`.
* `MeasureTheory.posPart_integral_mul_sub_le_failure`: the same for the positive part, if
  `h ≥ 0` and `h (q - p)⁺ ≤ b`.
* `MeasureTheory.posPart_setIntegral_mul_sub_le`: the tests restricted to sets `s` and `t`; where
  the second passes, either the first passes and its test is smaller by at most `ε`, or the point
  lies in a set `S`, which is paid by its `h`-measure.
* `MeasureTheory.posPart_setIntegral_sub_le_shell`: the sets `s = {u < r}`, `t = {v < r}` of two
  sharp thresholds at `r` with `u ≤ v + η` where the second passes; the set `S` is the shell
  `{r ≤ u ≤ r + η}`.

## Implementation notes

The measure is arbitrary: neither a probability measure nor a finite one is needed, since the
integrability of `g` and `h` follows from their normalisation. The densities need not be
nonnegative for the first bound; the second needs only `h ≥ 0`, and no sign of `D` is assumed
(`|h - g| ≤ D g` makes the majorant nonnegative). The majorant `b` is any integrable function, so
that soft factors and shells which depend on all variables can be put in it.

Both terms are sharp: on two atoms of mass `1/2` with `g = 1`, `h = 1 ± D` and the same test,
failing only where `h = 1 - D`, the bound with `b = 0` is an equality; with `g = h`, moving one
test across the threshold costs the `h`-measure of the shell.

## References

* Supplement `sec:two-run-density-operation`, `eq:excess-tests` and its proof.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h p q b : X → ℝ} {D : ℝ}

/-- A function of integral one times a test with values in `[0, 1]` is integrable. -/
theorem integrable_mul_of_integral_eq_one (hg : ∫ x, g x ∂μ = 1) (hp : AEStronglyMeasurable p μ)
    (hp₁ : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) : Integrable (fun x ↦ g x * p x) μ :=
  (integrable_of_integral_eq_one hg).mul_bdd hp (c := 1) <| hp₁.mono fun _ hx ↦ by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2

section Failure

variable (hg : ∫ x, g x ∂μ = 1) (hp : AEStronglyMeasurable p μ)
    (hp₁ : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) (hb : Integrable b μ)

include hg hp hp₁ hb in
/-- The integral of the majorant `b + D g (1 - p)` of the difference of two normalised averages. -/
theorem integral_add_mul_sub_mul_eq :
    ∫ x, (b x + D * (g x - g x * p x)) ∂μ = D * (1 - ∫ x, g x * p x ∂μ) + ∫ x, b x ∂μ := by
  have hgp := integrable_mul_of_integral_eq_one hg hp hp₁
  have hgi := integrable_of_integral_eq_one hg
  have hDi : Integrable (fun x ↦ D * (g x - g x * p x)) μ := (hgi.sub hgp).const_mul D
  rw [integral_add hb hDi, integral_const_mul, integral_sub hgi hgp, hg, add_comm]

variable (hh : ∫ x, h x ∂μ = 1) (hq : AEStronglyMeasurable q μ)
    (hq₁ : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1) (hD : ∀ᵐ x ∂μ, |h x - g x| ≤ D * g x)

include hg hp hp₁ hb hh hq hq₁ hD in
/-- **The change of a normalised average costs `D` times the failure probability**
(Supplement, the proof of `eq:excess-tests`): for two functions `g`, `h` of integral one with
`|h - g| ≤ D g` and tests `p`, `q` with values in `[0, 1]`,
`∫ h q - ∫ g p ≤ D (1 - ∫ g p) + ∫ b` whenever `h (q - p) ≤ b`. The source writes the change
as `∫ h (q - p) + ∫ (g - h)(1 - p)`. -/
theorem integral_mul_sub_integral_mul_le (hhb : ∀ᵐ x ∂μ, h x * (q x - p x) ≤ b x) :
    (∫ x, h x * q x ∂μ) - ∫ x, g x * p x ∂μ ≤ D * (1 - ∫ x, g x * p x ∂μ) + ∫ x, b x ∂μ := by
  have hgi := integrable_of_integral_eq_one hg
  have hhi := integrable_of_integral_eq_one hh
  have hgp := integrable_mul_of_integral_eq_one hg hp hp₁
  have hhq := integrable_mul_of_integral_eq_one hh hq hq₁
  have hdiff : Integrable (fun x ↦ h x * q x - g x * p x) μ := hhq.sub hgp
  have hgh : Integrable (fun x ↦ g x - h x) μ := hgi.sub hhi
  have hmaj : Integrable (fun x ↦ b x + D * (g x - g x * p x)) μ :=
    hb.add ((hgi.sub hgp).const_mul D)
  calc (∫ x, h x * q x ∂μ) - ∫ x, g x * p x ∂μ
      = ∫ x, (h x * q x - g x * p x + (g x - h x)) ∂μ := by
        rw [integral_add hdiff hgh, integral_sub hhq hgp, integral_sub hgi hhi, hg, hh, sub_self,
          add_zero]
    _ ≤ ∫ x, (b x + D * (g x - g x * p x)) ∂μ := by
        refine integral_mono_ae (hdiff.add hgh) hmaj ?_
        filter_upwards [hp₁, hD, hhb] with x hpx hDx hbx
        have hgh : (g x - h x) * (1 - p x) ≤ D * g x * (1 - p x) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hDx))
            (sub_nonneg.2 hpx.2)
        linear_combination hbx + hgh
    _ = D * (1 - ∫ x, g x * p x ∂μ) + ∫ x, b x ∂μ := integral_add_mul_sub_mul_eq hg hp hp₁ hb

include hg hp hp₁ hb hh hq hq₁ hD in
/-- **The positive change of a normalised average costs `D` times the failure probability**
(Supplement, the proof of `eq:excess-tests`): for two functions `g`, `h` of integral one with
`h ≥ 0` and `|h - g| ≤ D g`, and tests `p`, `q` with values in `[0, 1]`,
`(∫ h q - ∫ g p)⁺ ≤ D (1 - ∫ g p) + ∫ b` whenever `h (q - p)⁺ ≤ b`. Only the positive change
`(q - p)⁺` of the tests is paid by `b`. -/
theorem posPart_integral_mul_sub_le_failure (hh₀ : 0 ≤ᵐ[μ] h)
    (hhb : ∀ᵐ x ∂μ, h x * (q x - p x)⁺ ≤ b x) :
    ((∫ x, h x * q x ∂μ) - ∫ x, g x * p x ∂μ)⁺ ≤
      D * (1 - ∫ x, g x * p x ∂μ) + ∫ x, b x ∂μ := by
  have hhb' : ∀ᵐ x ∂μ, h x * (q x - p x) ≤ b x := by
    filter_upwards [hh₀, hhb] with x hhx hbx
    exact (mul_le_mul_of_nonneg_left (le_posPart _) hhx).trans hbx
  refine sup_le (integral_mul_sub_integral_mul_le hg hp hp₁ hb hh hq hq₁ hD hhb') ?_
  rw [← integral_add_mul_sub_mul_eq hg hp hp₁ hb]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh₀, hp₁, hD, hhb] with x hhx hpx hDx hbx
  have hgp : 0 ≤ D * (g x - g x * p x) := by
    rw [← mul_one_sub, ← mul_assoc]
    exact mul_nonneg ((abs_nonneg _).trans hDx) (sub_nonneg.2 hpx.2)
  exact add_nonneg ((mul_nonneg hhx (posPart_nonneg _)).trans hbx) hgp

end Failure

section Shell

variable {s t S : Set X} {ε : ℝ}

/-- **The positive change of normalised averages over two sets**
(Supplement, the proof of `eq:excess-tests`): for two functions `g`, `h` of integral one with
`h ≥ 0` and `|h - g| ≤ D g`, and tests `p`, `q` with values in `[0, 1]`, suppose that wherever
`h q > 0` and `x ∈ t`, either `x ∈ s` and `q ≤ p + ε`, or `x ∈ S`. Then
`(∫_t h q - ∫_s g p)⁺ ≤ D (1 - ∫_s g p) + ε + ∫_S h`. -/
theorem posPart_setIntegral_mul_sub_le (hε : 0 ≤ ε) (hg : ∫ x, g x ∂μ = 1)
    (hh : ∫ x, h x ∂μ = 1) (hs : MeasurableSet s) (ht : MeasurableSet t) (hS : MeasurableSet S)
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) (hh₀ : 0 ≤ᵐ[μ] h)
    (hD : ∀ᵐ x ∂μ, |h x - g x| ≤ D * g x) (hp₁ : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1)
    (hq₁ : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1)
    (hst : ∀ᵐ x ∂μ, 0 < h x → 0 < q x → x ∈ t → x ∈ s ∧ q x ≤ p x + ε ∨ x ∈ S) :
    ((∫ x in t, h x * q x ∂μ) - ∫ x in s, g x * p x ∂μ)⁺ ≤
      D * (1 - ∫ x in s, g x * p x ∂μ) + ε + ∫ x in S, h x ∂μ := by
  have hhi := integrable_of_integral_eq_one hh
  have hmem {f : X → ℝ} {A : Set X} (hf : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x ∂μ, A.indicator f x ∈ Icc (0 : ℝ) 1 :=
    hf.mono fun x hx ↦ by
      by_cases hxA : x ∈ A
      · rwa [indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA]
        exact ⟨le_rfl, zero_le_one⟩
  have key := posPart_integral_mul_sub_le_failure (b := fun x ↦ ε * h x + S.indicator h x) hg
    (hp.indicator hs) (hmem hp₁) ((hhi.const_mul ε).add (hhi.indicator hS)) hh (hq.indicator ht)
    (hmem hq₁) hD hh₀ ?_
  · simp_rw [← indicator_mul_right, integral_indicator hs, integral_indicator ht] at key
    rwa [integral_add (hhi.const_mul ε) (hhi.indicator hS), integral_const_mul, hh, mul_one,
      integral_indicator hS, ← add_assoc] at key
  filter_upwards [hh₀, hp₁, hq₁, hst] with x (hhx : 0 ≤ h x) hpx hqx hx
  have hS₀ : 0 ≤ S.indicator h x := indicator_apply_nonneg fun _ ↦ hhx
  have hpx' : 0 ≤ s.indicator p x := indicator_apply_nonneg fun _ ↦ hpx.1
  have hR : 0 ≤ ε * h x + S.indicator h x := add_nonneg (mul_nonneg hε hhx) hS₀
  rcases hhx.eq_or_lt with hh0 | hh0
  · rw [← hh0, zero_mul, mul_zero, zero_add]
    exact hS₀
  by_cases hxt : x ∈ t
  swap
  · rwa [indicator_of_notMem hxt, zero_sub, posPart_eq_zero.2 (neg_nonpos.2 hpx'), mul_zero]
  rw [indicator_of_mem hxt]
  rcases hqx.1.eq_or_lt with hq0 | hq0
  · rwa [← hq0, zero_sub, posPart_eq_zero.2 (neg_nonpos.2 hpx'), mul_zero]
  rcases hx hh0 hq0 hxt with ⟨hxs, hqp⟩ | hxS
  · rw [indicator_of_mem hxs, mul_comm ε]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hhx) hS₀
    exact sup_le (by linarith) hε
  · rw [indicator_of_mem hxS]
    refine le_add_of_nonneg_of_le (mul_nonneg hε hhx) (mul_le_of_le_one_right hhx ?_)
    exact sup_le (by linarith [hqx.2]) zero_le_one

/-- **The positive change of normalised averages with sharp thresholds, against the shell**
(Supplement, the proof of `eq:excess-tests`): for two functions `g`, `h` of integral one with
`h ≥ 0` and `|h - g| ≤ D g`, and tests `p`, `q` with values in `[0, 1]`, suppose that wherever
`h q > 0` and the second threshold passes, `v < r`, the tests and the thresholds are displaced
by at most `ε` and `η`: `q ≤ p + ε` and `u ≤ v + η`. Then
`(∫_{v < r} h q - ∫_{u < r} g p)⁺ ≤ D (1 - ∫_{u < r} g p) + ε + ∫_{r ≤ u ≤ r + η} h`.
The strict tests and the closed shell cover `u = r`. -/
theorem posPart_setIntegral_sub_le_shell {u v : X → ℝ} {r η ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∫ x, g x ∂μ = 1) (hh : ∫ x, h x ∂μ = 1) (hu : Measurable u) (hv : Measurable v)
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) (hh₀ : 0 ≤ᵐ[μ] h)
    (hD : ∀ᵐ x ∂μ, |h x - g x| ≤ D * g x) (hp₁ : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1)
    (hq₁ : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1)
    (huv : ∀ᵐ x ∂μ, 0 < h x → 0 < q x → v x < r → q x ≤ p x + ε ∧ u x ≤ v x + η) :
    ((∫ x in {x | v x < r}, h x * q x ∂μ) - ∫ x in {x | u x < r}, g x * p x ∂μ)⁺ ≤
      D * (1 - ∫ x in {x | u x < r}, g x * p x ∂μ) + ε +
        ∫ x in {x | r ≤ u x ∧ u x ≤ r + η}, h x ∂μ := by
  refine posPart_setIntegral_mul_sub_le hε hg hh (measurableSet_lt hu measurable_const)
    (measurableSet_lt hv measurable_const)
    ((measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const))
    hp hq hh₀ hD hp₁ hq₁ (huv.mono fun x hx hh0 hq0 (hvr : v x < r) ↦ ?_)
  obtain ⟨hqp, hux⟩ := hx hh0 hq0 hvr
  rcases lt_or_ge (u x) r with hur | hru
  · exact .inl ⟨hur, hqp⟩
  · exact .inr ⟨hru, by linarith⟩

end Shell

end MeasureTheory
