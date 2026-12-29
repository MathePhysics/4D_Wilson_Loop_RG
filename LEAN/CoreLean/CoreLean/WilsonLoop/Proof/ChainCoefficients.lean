module

public import CoreLean.WilsonLoop.Core.PolarisationConstants
public import CoreLean.WilsonLoop.Proof.FirstFamilyCoefficients
public import CoreLean.WilsonLoop.Proof.TubeSettingCover

/-!
# The coefficients of the steps along the chain of tori — [WL] `eq:beta-definition`

[WL] defines the coefficients of the step `k + 1` as limits along the chain `𝔗_∞` of tori
(`eq:beta-definition`): `β_{k+1} = lim_m β(𝐄^{(k+1)}_m)` and `β^c_{k+1} = lim_m β(𝐄^{(k+1)}_{c,m})`
for the first and the second family of the step on the torus `𝕋_m`, and proves that each limit is a
coefficient of the families of every torus which admits the step with the reference length of half
its side (`lem:infinite-volume`(i), (iii); Core `cor:infinite-volume-coefficient`).  The error of a
coefficient with that reference length (`CubeSystem.refBound`) vanishes along the chain, so
conversely **a number which is a coefficient of the families of every
torus of the chain is their limit**, and it is unique.  This file proves that once, for any families
of the covers `L^c 𝕋` of the torus of a tube setting (`TubeSetting.cover`), and applies it:

* to the first family, whose coefficient on a torus is that of the step functional
  (`Density.IsStepFamilies.familyCoeff_eq`): coefficients of the first families on every cover
  (`TubeSetting.HasFirstFamilyCoefficients`) are the limits of the coefficients of the step
  functionals of the covers, and are determined by them;
* to bounds which hold on every torus ([WL], the proof of `prop:coefficients`(i): "we bound the two
  moments on each torus, with constants which do not depend on the torus, so that the bound holds
  in the limit"): with the constants `C₉`, `δ₄` of Core `prop:polarisation`(i) for a class of
  families with the bound `E`, a coefficient of families of the class on every cover is at most
  `C₉ E C_δ`.  For the second family, with `E = E^c_{k+1}`, this is the bound
  `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` which the construction asks of `β^c`
  (`ConstructionConstants.IsCollectedCoeff.abs_le`).

## Main statements

* `CubeSystem.tendsto_refBound_atTop`: the error of a coefficient vanishes as the reference length
  grows.
* `ParameterConstants.TubeSetting.tendsto_of_norm_sub_le_refBound_cover`: numbers within the errors
  of the covers converge.
* `ParameterConstants.TubeSetting.tendsto_familyCoeff_cover`,
  `ParameterConstants.TubeSetting.eq_of_isRefCoeff_cover`: **[WL] `eq:beta-definition`**: a
  coefficient of families of all covers with the reference length of half the side is the limit of
  their coefficients, and is unique.
* `ParameterConstants.TubeSetting.abs_le_of_isRefCoeff_cover`,
  `ParameterConstants.TubeSetting.abs_le_of_isRefCoeff_cover_of_isPolarisationConstants`: bounds of
  the coefficients on every cover pass to such a coefficient (the proof of [WL]
  `prop:coefficients`(i)).
* `ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.tendsto_stepCoeff_cover`,
  `ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.eq_of_cover`: the coefficients of the
  first families on all covers are the limits of the coefficients of the step functionals, and are
  determined by the couplings.

## Implementation notes

* **The second family.**  The characterisation of the families of a step
  (`Density.IsStepFamilies`) does not determine the second family (`IsStepFamilies.add_ofPolymer`:
  its increment `𝖤_c − 𝖤` of Core `thm:collected-step` is not formalised), so there is no term
  `𝐄^{(k+1)}_{c,m}` of which `β^c_{k+1}` could be defined as the limit.  The statements here are
  about any families of the covers; they become [WL] `eq:beta-definition` for the second family
  once its families on the tori of the chain are given.

## References

* [WL] `sec:flow-coefficients`, `eq:beta-definition`, `lem:infinite-volume`, `prop:coefficients`.
* Core `def:reference-coefficient`, `cor:infinite-volume-coefficient`, `prop:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- **The error of a coefficient vanishes as the reference length grows** (Core
`eq:reference-coefficient`): `C_* M⁶ C₉ E e^{−δ₄ ℓ_r/(4 a_{j+1})} → 0` as `ℓ_r → ∞`. -/
theorem CubeSystem.tendsto_refBound_atTop (C : CubeSystem) (K₉ Ebound : ℝ) (j : ℕ) :
    Tendsto (fun ℓr ↦ C.refBound K₉ Ebound ℓr j) atTop (𝓝 0) := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.toScales.L_pos
  have hM : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.toScales.L_pos _
  have h : Tendsto (fun ℓr : ℝ ↦ Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1))))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by positivity))
  simpa [CubeSystem.refBound] using h.const_mul (K₉ * Ebound)

namespace ParameterConstants.TubeSetting

variable {N L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- The error of a coefficient on a cover is that on `S` at the same reference length: it reads the
block size and the scale only. -/
theorem refBound_cover (c : ℕ) : (S.cover c).cubeSystem.refBound = S.cubeSystem.refBound := rfl

/-- **The errors of the coefficients with the reference length of half the side vanish along the
covers.** -/
theorem tendsto_refBound_cover (K₉ Ebound : ℝ) (j : ℕ) :
    Tendsto (fun c ↦ (S.cover c).cubeSystem.refBound K₉ Ebound
      ((S.cover c).cubeSystem.size / 2) j) atTop (𝓝 0) :=
  (S.cubeSystem.tendsto_refBound_atTop K₉ Ebound j).comp
    (S.tendsto_size_cover.atTop_div_const two_pos)

/-- **Numbers within the errors of the covers converge**: if `b` is within the error with the
reference length of half the side of the number `a_c` of every cover `L^c 𝕋`, then `a_c → b`. -/
theorem tendsto_of_norm_sub_le_refBound_cover {a : ℕ → ℂ} {b : ℂ} {K₉ Ebound : ℝ} {j : ℕ}
    (h : ∀ c, ‖b - a c‖ ≤ (S.cover c).cubeSystem.refBound K₉ Ebound
      ((S.cover c).cubeSystem.size / 2) j) :
    Tendsto a atTop (𝓝 b) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun c ↦ norm_sub_rev (a c) b ▸ h c) (S.tendsto_refBound_cover K₉ Ebound j)

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **[WL] `eq:beta-definition`: a coefficient of families of all covers is the limit of their
coefficients** (`lem:infinite-volume`(i), (iii); Core `def:reference-coefficient`): if `b` is a
coefficient with the reference length of half the side of a family `𝐄_c` of the scale `j + 1` of
every cover `L^c 𝕋`, with one number `K₉` and one bound, then `β(𝐄_c) → b`. -/
theorem tendsto_familyCoeff_cover {j : ℕ} (hj : j < S.k)
    (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
    (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
      ((S.cover n).cubeSystem.cells (j + 1) hj))
    {K₉ Ebound b : ℝ}
    (h : ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b) :
    Tendsto (fun n ↦ (c n).familyCoeff hj (E n)) atTop (𝓝 (b : ℂ)) :=
  S.tendsto_of_norm_sub_le_refBound_cover h

/-- **A coefficient of families of all covers is unique** ([WL] `eq:beta-definition`: the limit
does not depend on the numbers and the bounds with which the coefficients are coefficients). -/
theorem eq_of_isRefCoeff_cover {j : ℕ} (hj : j < S.k)
    (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
    (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
      ((S.cover n).cubeSystem.cells (j + 1) hj))
    {K₉ K₉' Ebound Ebound' b b' : ℝ}
    (h : ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b)
    (h' : ∀ n, (c n).IsRefCoeff K₉' ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound' b') :
    b = b' :=
  Complex.ofReal_injective <| tendsto_nhds_unique (S.tendsto_familyCoeff_cover hj c E h)
    (S.tendsto_familyCoeff_cover hj c E h')

/-- **Bounds of the coefficients on every cover pass to a coefficient of the families of all
covers** ([WL], the proof of `prop:coefficients`(i): "we bound the two moments on each torus, with
constants which do not depend on the torus, so that the bound holds in the limit"). -/
theorem abs_le_of_isRefCoeff_cover {j : ℕ} (hj : j < S.k)
    (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
    (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
      ((S.cover n).cubeSystem.cells (j + 1) hj))
    {K₉ Ebound b B : ℝ}
    (h : ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b)
    (hB : ∀ n, ‖(c n).familyCoeff hj (E n)‖ ≤ B) : |b| ≤ B := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact le_of_tendsto' (S.tendsto_familyCoeff_cover hj c E h).norm hB

/-- **The bound of the coefficients of Core `prop:polarisation`(i) passes to a coefficient of the
families of all covers** (the proof of [WL] `prop:coefficients`(i)): if `C₉`, `δ₄` are constants of
`prop:polarisation`(i) for a class of families of the scale `j + 1` of every cover at its minimal
configurations (`IsPolarisationConstants`), and `b` is a coefficient with the reference length of
half the side of a family of the class with the bound `E` on every cover, then
`|b| ≤ C₉ E C_δ`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}`.  For the second families of the steps,
with `E = E^c_{j+1}`, this is the bound `|β^c_{j+1}| ≤ C₉ C_δ E^c_{j+1}` of
`ConstructionConstants.IsCollectedCoeff.abs_le`. -/
theorem abs_le_of_isRefCoeff_cover_of_isPolarisationConstants {j : ℕ} (hj : j < S.k)
    (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
    (𝒦 : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
      ((S.cover n).cubeSystem.cells (j + 1) hj) → ℝ → Prop)
    {C₉ δ₄ : ℝ} (hδ₄ : 0 < δ₄)
    (h𝒦 : ∀ n, haveI : NeZero (c n).minimiser.R₂ := ⟨(c n).minimiser.R₂_pos.ne'⟩
      IsPolarisationConstants ((S.cover n).cubeSystem.spacing 0 : ℂ) (c n).hG
        (torusMovedMinimiser (c n).hr (c n).hG (S.cover n).cubeSystem.toScales (c n).eMc
          (c n).heMc (c n).minimiser.R₂ (c n).a₀v (c n).a₁v j hj) (𝒦 n) C₉ δ₄)
    (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
      ((S.cover n).cubeSystem.cells (j + 1) hj))
    {K₉ Ebound b : ℝ} (hE : ∀ n, 𝒦 n (E n) Ebound)
    (h : ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b) :
    |b| ≤ C₉ * Ebound * expMoment 4 2 δ₄ :=
  S.abs_le_of_isRefCoeff_cover hj c E h fun n ↦ (h𝒦 n).norm_torusMoment_le hδ₄ (hE n)

/-! ### The first family -/

namespace HasFirstFamilyCoefficients

variable {S} {𝔇 : ∀ n, RunData (S.cover n).cubeSystem G} {K₉ E₀ : ℝ} {β₁ : ℕ → (ℕ → ℝ) → ℝ}
  {x : ℕ → ℝ}

/-- **[WL] `eq:beta-definition` for the first family**: coefficients of the first families of the
steps on every cover `L^c 𝕋` with the reference length of half the side
(`TubeSetting.HasFirstFamilyCoefficients`), for run data with one bound `E₀`, are the limits of the
coefficients of the step functionals of the covers, with the couplings of the history and the
coefficients of the earlier steps.  The coefficient of the step functional is that of every first
family of the step (`Density.IsStepFamilies.familyCoeff_eq`). -/
theorem tendsto_stepCoeff_cover
    (h : ∀ n, (S.cover n).HasFirstFamilyCoefficients (𝔇 n) K₉ ((S.cover n).cubeSystem.size / 2)
      β₁ x) (hE₀ : ∀ n, (𝔇 n).c.E₀ = E₀) {j : ℕ} (hj : j < S.k) {b : ℕ → ℝ}
    (hb : ∀ i < j, b (i + 1) = β₁ i x) :
    Tendsto (fun n ↦ (𝔇 n).c.stepCoeff (S.parameterSystem x).coupling b j hj) atTop
      (𝓝 (β₁ j x : ℂ)) :=
  S.tendsto_of_norm_sub_le_refBound_cover (K₉ := K₉) (Ebound := E₀) fun n ↦
    hE₀ n ▸ h n j hj b hb

/-- **The coefficients of the first families on all covers are determined by the couplings** ([WL]
`lem:infinite-volume`(iv), `eq:beta-definition`): two sequences of coefficients of the first
families of the steps on every cover agree at every order `j < k`, by induction on `j`, the
coefficients of the step functionals reading the coefficients of the earlier steps only. -/
theorem eq_of_cover {K₉' E₀' : ℝ} {β₁' : ℕ → (ℕ → ℝ) → ℝ}
    (h : ∀ n, (S.cover n).HasFirstFamilyCoefficients (𝔇 n) K₉ ((S.cover n).cubeSystem.size / 2)
      β₁ x) (hE₀ : ∀ n, (𝔇 n).c.E₀ = E₀)
    (h' : ∀ n, (S.cover n).HasFirstFamilyCoefficients (𝔇 n) K₉' ((S.cover n).cubeSystem.size / 2)
      β₁' x) (hE₀' : ∀ n, (𝔇 n).c.E₀ = E₀') :
    ∀ j < S.k, β₁ j x = β₁' j x := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hb : ∀ i < j, (fun i ↦ β₁ (i - 1) x) (i + 1) = β₁ i x := fun i _ ↦ rfl
    refine Complex.ofReal_injective <| tendsto_nhds_unique
      (tendsto_stepCoeff_cover (b := fun i ↦ β₁ (i - 1) x) h hE₀ hj hb)
      (tendsto_stepCoeff_cover h' hE₀' hj fun i hi ↦ ?_)
    exact ih i hi (hi.trans hj)

end HasFirstFamilyCoefficients

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
