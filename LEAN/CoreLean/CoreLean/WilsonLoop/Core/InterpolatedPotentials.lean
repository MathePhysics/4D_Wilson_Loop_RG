module

public import CoreLean.WilsonLoop.Core.LocalFactor

/-!
# Interpolated potentials — Supplement `def:interpolated-data`, `lem:interpolated-activities`

The interpolated data of the Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`def:interpolated-data`) have the potentials `𝐕_z = 𝐕^A + z(𝐕̃^B - 𝐕^A)`, and `η_V` is the least
number such that the difference `𝐕̃^B - 𝐕^A` satisfies the Core's `eq:data-potential-bounds` with
the constants `(κ, E₀, η_V ε_V)`: a bound **with** a quadratic part, since the quadratic parts of
the potentials of the two runs differ.  The proof of `lem:interpolated-activities` uses that the
potentials `𝐕_z` satisfy `eq:data-potential-bounds` with `2ε_V` for `|z| η_V ≤ 1`, and that the
data with them are in the setting of the Core's `lem:activity-term` with the doubled numbers.

This file provides the algebra of `eq:data-potential-bounds`
(`DomainGeometry.HasPotentialBounds`, `Core/LocalFactor.lean`): sums, products by bounded
holomorphic functions, larger constants, pulled-back parameters; the data with added potentials
which satisfy it; and the setting of `lem:activity-term` for the data `𝐕 + z𝐖` with the
parameters `(λ, z)`.

## Main statements

* `DomainGeometry.HasPotentialBounds.add`, `.mul`, `.const_smul`, `.mono`, `.comp`,
  `.of_isFurtherPotential`: the bounds of a sum have the sum of the constants (the kernels add),
  of a product by `f` with `|f| ≤ r` the constant `r ε`; further potentials have them with the
  kernel `0`.
* `FluctuationData.IsData.mono_εV`: data have every larger constant `ε_V`.
* `FluctuationData.IsData.addPotential_of_hasPotentialBounds`: data with added potentials with the
  bounds of the constant `ε_W` are data with `ε_V + ε_W` (`IsData.addPotential` for further
  potentials without quadratic part).
* `IsActivitySetting.addSmulPotential_of_hasPotentialBounds`: the data `𝐕 + z𝐖` on
  `𝓛 × {|z| < ρ}` are in the setting of `lem:activity-term` with `ε'_V ≥ ε_V + ρ ε_W` and any
  numbers `c'_A`, `C_A` of `eq:activity-conditions` for `ε'_V`.
* `ActivityConditions.mono_cA`, `ActivityConditions.double`: the conditions of
  `eq:activity-conditions` with a larger `c_A`; with `2ε_V` and `2c_A`.

## References

* Supplement, `def:interpolated-data`, `lem:interpolated-activities` and its proof.
* Core, `def:fluctuation-data`, `eq:data-potential-bounds`, `lem:activity-term`,
  `eq:activity-conditions`.
-/

@[expose] public section

open Finset Metric Set

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The algebra of `eq:data-potential-bounds` -/

namespace DomainGeometry.HasPotentialBounds

variable {T F P ι : Type*} [AddCommGroup F] [Module ℝ F] {Y : DomainGeometry T ι}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV εW t : ℝ} {V W : ι → P → (T → F) → ℂ}

/-- **The bounds of a sum of potentials** (Supplement, the proof of `lem:interpolated-activities`):
if `𝐕` has the bounds of `eq:data-potential-bounds` with `ε_V` and `𝐖` with `ε_W`, then `𝐕 + 𝐖`
has them with `ε_V + ε_W`, with the sum of the kernels. -/
theorem add (hV : Y.HasPotentialBounds ν 𝓛 κ E₀ εV t V)
    (hW : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) :
    Y.HasPotentialBounds ν 𝓛 κ E₀ (εV + εW) t (V + W) := by
  intro y l hl A hA
  obtain ⟨K, hK, hVK⟩ := hV y l hl A hA
  obtain ⟨K', hK', hWK⟩ := hW y l hl A hA
  refine ⟨K + K', fun b b' X X' ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, LinearMap.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hK b b' X X', hK' b b' X X'])
  · have e : (V + W) y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y,
        (K + K') b b' (A b) (A b') =
        (V y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')) +
          (W y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K' b b' (A b) (A b')) := by
      simp only [Pi.add_apply, LinearMap.add_apply, sum_add_distrib]
      ring
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)

/-- **The bounds of a potential times a bounded function of the parameters**: if `𝐖` has the
bounds with `ε_W` and `|f(λ)| ≤ r` on `𝓛`, then `f(λ) 𝐖` has them with `r ε_W`, with the kernels
times `f(λ)`. -/
theorem mul (hW : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) {f : P → ℂ} {r : ℝ}
    (hf : ∀ l ∈ 𝓛, ‖f l‖ ≤ r) :
    Y.HasPotentialBounds ν 𝓛 κ E₀ (r * εW) t fun y l A ↦ f l * W y l A := by
  intro y l hl A hA
  obtain ⟨K, hK, hWK⟩ := hW y l hl A hA
  have hr : 0 ≤ r := (norm_nonneg _).trans (hf l hl)
  refine ⟨fun b b' ↦ f l • K b b', fun b b' X X' ↦ ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, norm_mul]
    calc ‖f l‖ * ‖K b b' X X'‖
        ≤ r * (εW * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * ν X * ν X') :=
          mul_le_mul (hf l hl) (hK b b' X X') (norm_nonneg _) hr
      _ = _ := by ring
  · have e : f l * W y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y,
        (f l • K b b') (A b) (A b') =
        f l * (W y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')) := by
      simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_sum]
      ring
    rw [e, norm_mul]
    calc _ ≤ r * (E₀ * εW * Real.exp (-(4 / 5 * κ * Y.size y))) :=
          mul_le_mul (hf l hl) hWK (norm_nonneg _) hr
      _ = _ := by ring

/-- **The bounds of a constant multiple** `z 𝐖`, `|z| ≤ r`: the constant `r ε_W`. -/
theorem const_smul (hW : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    Y.HasPotentialBounds ν 𝓛 κ E₀ (r * εW) t (z • W) :=
  hW.mul (f := fun _ ↦ z) fun _ _ ↦ hz

/-- The bounds hold with every larger constant, for `E₀ ≥ 0`. -/
theorem mono (hW : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) {εW' : ℝ} (hE₀ : 0 ≤ E₀)
    (hε : εW ≤ εW') : Y.HasPotentialBounds ν 𝓛 κ E₀ εW' t W :=
  fun y l hl A hA ↦ (hW y l hl A hA).imp fun _ hK ↦
    ⟨fun b b' X X' ↦ (hK.1 b b' X X').trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)
        (apply_nonneg ν X)) (apply_nonneg ν X'),
      hK.2.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hE₀)
        (Real.exp_pos _).le⟩

/-- **The bounds at parameters pulled back** along a map `φ` which maps `𝓛'` into `𝓛`. -/
theorem comp (hW : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) {P' : Type*} {𝓛' : Set P'}
    {φ : P' → P} (hmaps : MapsTo φ 𝓛' 𝓛) :
    Y.HasPotentialBounds ν 𝓛' κ E₀ εW t fun y l ↦ W y (φ l) :=
  fun y _ hl A hA ↦ hW y _ (hmaps hl) A hA

/-- **Further potentials have the bounds of `eq:data-potential-bounds`**, with the kernel `0`
(`DomainGeometry.IsFurtherPotential`, `prop:mean-integral`(iv)). -/
theorem of_isFurtherPotential [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    (hW : Y.IsFurtherPotential ν 𝓛 κ E₀ εW t W) (hεW : 0 ≤ εW) :
    Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W :=
  fun y l hl A hA ↦ ⟨0, fun _ _ X X' ↦ by
    simp only [Pi.zero_apply, LinearMap.zero_apply, norm_zero]
    have := apply_nonneg ν X
    have := apply_nonneg ν X'
    positivity, by simpa using hW.norm_le y l hl A hA⟩

end DomainGeometry.HasPotentialBounds

/-! ### Data with added potentials -/

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [MeasurableSpace F] [∀ G, MeasurableSpace (E G)]
  {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV εW t : ℝ}

/-- **Data have every larger constant `ε_V`**, for `E₀ ≥ 0`. -/
theorem IsData.mono_εV (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {εV' : ℝ} (hE₀ : 0 ≤ E₀)
    (hε : εV ≤ εV') : D.IsData Y ν 𝓛 κ E₀ εV' t :=
  { hD with
    εV_nonneg := hD.εV_nonneg.trans hε
    potential_decomposition := hD.hasPotentialBounds.mono hE₀ hε }

/-- **Data with added potentials** (Supplement, the proof of `lem:interpolated-activities`): if the
data have the constants `(κ, E₀, ε_V)`, and the added potentials `𝐖` are local functions on the
bonds of their domains with the bounds of `eq:data-potential-bounds` with `ε_W ≥ 0` (a quadratic
part included), the data with the potentials `𝐕 + 𝐖` have the constants `(κ, E₀, ε_V + ε_W)`,
with the sums of the kernels.  `IsData.addPotential` is the case of further potentials, without a
quadratic part (`HasPotentialBounds.of_isFurtherPotential`). -/
theorem IsData.addPotential_of_hasPotentialBounds (hD : D.IsData Y ν 𝓛 κ E₀ εV t)
    {W : ι → P → (T → F) → ℂ} (hW : ∀ y, IsLocalFunction ν 𝓛 t (Y.bonds y) (W y))
    (hb : Y.HasPotentialBounds ν 𝓛 κ E₀ εW t W) (hεW : 0 ≤ εW) :
    (D.addPotential W).IsData Y ν 𝓛 κ E₀ (εV + εW) t :=
  have hVW (y : ι) := (hD.isLocalFunction_potential y).add (hW y)
  { hD with
    εV_nonneg := add_nonneg hD.εV_nonneg hεW
    measurable_potential := fun y ↦ (hVW y).measurable
    potential_congr := fun y ↦ (hVW y).congr
    differentiableOn_potential := fun y ↦ (hVW y).differentiableOn
    potential_decomposition := hD.hasPotentialBounds.add hb }

end FluctuationData

/-! ### The conditions on the numbers and the setting of `lem:activity-term` -/

/-- **The conditions `eq:activity-conditions` with a larger `c_A`**: the second condition improves
with `c_A ≥ 0`, and the third is asked of the new `ε'_V` and `c'_A`. -/
theorem ActivityConditions.mono_cA {κ κ₁ δI M εV cA CA εV' cA' : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) (hcA : 0 ≤ cA) (hle : cA ≤ cA')
    (hεV : 2 * εV' * M ^ 8 ≤ cA') : ActivityConditions κ κ₁ δI M εV' cA' CA := by
  refine { h with εV_le := hεV, exp_le := ?_ }
  have hM := h.M_pos
  have hdiv : cA / M ^ 4 ≤ cA' / M ^ 4 := by gcongr
  rcases le_or_gt 0 CA with hCA | hCA
  · refine le_trans ?_ (h.exp_le.trans hdiv)
    gcongr
  · refine le_trans ?_ (div_nonneg (hcA.trans hle) (by positivity))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hCA.le (Real.exp_pos _).le) (Real.exp_pos _).le

/-- **The conditions `eq:activity-conditions` with `2ε_V` and `2c_A`** (Supplement,
`lem:interpolated-activities`: the interpolated potentials have the constant `2ε_V`). -/
theorem ActivityConditions.double {κ κ₁ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) (hcA : 0 ≤ cA) :
    ActivityConditions κ κ₁ δI M (2 * εV) (2 * cA) CA :=
  h.mono_cA hcA (by linarith) (by linarith [h.εV_le])

/-- **The setting of `lem:activity-term` for the interpolated potentials** (Supplement, the proof
of `lem:interpolated-activities`): in the setting with `ε_V`, for added potentials `𝐖`, local
functions on the bonds of their domains with the bounds of `eq:data-potential-bounds` with
`ε_W ≥ 0`, the data with the potentials `𝐕 + z𝐖` in the parameters `(λ, z)` are in the setting
on `𝓛 × {|z| < ρ}` with every `ε'_V ≥ ε_V + ρ ε_W` and numbers `c'_A`, `C_A` of
`eq:activity-conditions` for `ε'_V` (the Supplement: `𝐖 = 𝐕̃^B - 𝐕^A`, `ε_W = η_V ε_V`,
`ρ η_V ≤ 1`, `ε'_V = 2ε_V`). -/
theorem IsActivitySetting.addSmulPotential_of_hasPotentialBounds {T F P ι 𝔊 E' Q : Type*}
    {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q}
    {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
    {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup cA CA εW ρ εV' cA' : ℝ}
    {W : ι → P → (T → F) → ℂ} (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hW : ∀ y, IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (W y))
    (hb : K.toDomainGeometry.HasPotentialBounds ν 𝓛 κ E₀ εW t W) (hεW : 0 ≤ εW) (hρ : 0 ≤ ρ)
    (hε : εV + ρ * εW ≤ εV') (hc : ActivityConditions κ κ₁ δI M εV' cA' CA) :
    IsActivitySetting K (D.addSmulPotential W) m ν (𝓛 ×ˢ ball 0 ρ) κ E₀ εV' t κ₁ δI M Xsup cA'
      CA := by
  have hE₀ := hS.E₀_pos.le
  have hεV : εV ≤ εV' := by nlinarith [mul_nonneg hρ hεW]
  exact
    { hS with
      toActivityConditions := hc
      isData := (hS.isData.mono_εV hE₀ hεV).addSmulPotential hW fun _ hu ↦
        (hS.isData.hasPotentialBounds.add (hb.const_smul (mem_ball_zero_iff.1 hu).le)).mono
          hE₀ hε
      isMarkedOn := hS.isMarkedOn
      isOpen := hS.isOpen.prod isOpen_ball
      εV_pos := hS.εV_pos.trans_le hεV
      norm_marked_le := fun p hp ↦ hS.norm_marked_le p.1 hp.1 }

end CoreLean.WilsonLoop
