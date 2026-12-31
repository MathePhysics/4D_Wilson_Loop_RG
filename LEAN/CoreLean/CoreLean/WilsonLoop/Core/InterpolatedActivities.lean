module

public import CoreLean.WilsonLoop.Core.ActivityTermConstants
public import CoreLean.WilsonLoop.Core.FurtherPotentials
public import CoreLean.WilsonLoop.Core.InterpolatedOperators
public import CoreLean.WilsonLoop.Core.InterpolatedPotentials
public import CoreLean.WilsonLoop.Core.ScaledActivities

/-!
# Activities of interpolated data — Supplement `lem:interpolated-activities`

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) interpolates between the data
of two runs with a complex parameter `λ` (`def:interpolated-data`): the operators
`Q_λ = Q^A + λ(Q̃^B - Q^A)`, `B_λ = B^A + λ(B̃^B - B^A)` (on the doubled fibre,
`interpolatedOperators`) and the potentials `𝐕_λ = 𝐕^A + λ(𝐕̃^B - 𝐕^A)`
(`FluctuationData.addSmulPotential`).  `lem:interpolated-activities` bounds the terms
`f_{λ,𝐃,P}(s)` of the interpolated data for `|λ| < R`, `R = min(c'_A M⁻⁴/η_op, 1/η_V)`, by the
bound of the Core's `lem:activity-term` with the potentials of the constant `2ε_V`.

## Main statements

* `IsActivitySetting.isFactorTermBoundedOn_of_mul_le_activityThreshold`: **steps D–E of
  `lem:activity-term` with operators whose imaginary parts are bounded by `k c_A M⁻⁴`**, `k ≥ 1`,
  for `k c_A` below the threshold: the bound of `eq:activity-term-general`, with the radii `R_Y`
  and `α₄` of `c_A`.  The Core's statement (`isActivityTermConstants_of_le_activityThreshold`) is
  the case `k = 1`.
* `IsActivityOperators.interpolatedOperators_of_le`, `IsActivitySetting.addSmulPotential_of_mul_le`:
  the interpolated operators and data are in the setting of `lem:activity-term` with
  `γ_f ↦ γ_f/2`, `η ↦ 2c_A M⁻⁴`, `C_B ↦ |C_B| + 1`, `ε_V ↦ 2ε_V`.
* `IsActivitySetting.isFactorTermBoundedOn_interpolated`: **`lem:interpolated-activities`**, and
  `IsActivitySetting.isFactorTermBoundedOn_pair_interpolated`: its form for the terms `f_{λ,𝐃,P}`.
* `FluctuationData.paramTerm_addSmulPotential_interpolatedOperators_zero`, `…_one`: the interpolated
  terms at `λ = 0` are those of run A, at `λ = 1` those of the data with the potentials of run B;
  `FluctuationData.activity_paramTerm_interpolatedOperators_one_scaled`: at `λ = 1` the activities
  are those of run B (the paragraph after `def:interpolated-data`).

## Implementation notes

* **The constants.**  The interpolated operators have imaginary parts up to
  `c'_A M⁻⁴ + R η_op ≤ 2c'_A M⁻⁴`, while the Lean form of `lem:activity-term`
  (`IsActivityTermConstants`) ties this bound to the `c_A` of the radii `R_Y` and of `α₄`.
  Applying it with `c_A ↦ 2c'_A` would give `2e^{2α'}/R'_Y` per domain against the Supplement's
  `4e^{α'}/R'_Y`, `α' = c'_A E₀ M⁻⁸`.  The two numbers are separated by rescaling the setting:
  `isFactorTermBoundedOn_of_mul_le_activityThreshold` applies the Core's
  `IsActivitySetting.isFactorTermBoundedOn_of_shift`, at the zero mean, to the setting with
  `(c_A, ε_V, E₀) ↦ (k c_A, k ε_V, E₀/k)`, which keeps `c_A E₀` and `E₀ ε_V`, hence `α₄`, the radii
  `R_Y` and the bound.  The resulting per-domain factor is `4e^{α'}/R'_Y` with the `α'` and `R'_Y`
  of `eq:activity-term` formed with `2ε_V` and `c'_A`, as in the Supplement.  It departs from the
  Supplement's bound in two places, both in our favour: the factor `e^{#(Z₀)}` in place of
  `e^{2#(Z₀)}`, and, for the terms `f_{λ,𝐃,P}` (`isFactorTermBoundedOn_pair_interpolated`), the
  decay `e^{-½γ₂r²#P}` of the cut-offs with `γ₂ = c'_A M⁻⁴` in place of the Supplement's
  `γ'_2 = c'_A M⁻⁴/N`, `N` the size of the matrices (`N ≥ 1`, so ours is the stronger bound).
* **The Gaussian growth of the factors** `𝔠` is `e^{½ c'_A M⁻⁴ ‖A‖²}` in the norm of the fibre,
  `‖A‖² = N|A|²` (the Core's convention, `IsActivitySetting.le_norm`).  The Supplement's growth
  `e^{½ N γ'_2 |A|²}`, `γ'_2 = c'_A M⁻⁴/N`, is `e^{½ (c'_A M⁻⁴/N) ‖A‖²}`, smaller: the hypothesis
  on `𝔠` here is weaker.

## References

* Supplement, `def:interpolated-data`, `lem:interpolated-activities` and its proof,
  `prop:two-run-fluctuation-integrals`.
* Core, `lem:activity-term`, `eq:activity-term`, `eq:activity-term-general`,
  `eq:activity-conditions`, `eq:data-potential-bounds`.
-/

@[expose] public section

open MeasureTheory Module Finset Metric ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Steps D–E with a separate bound of the imaginary parts -/

/-- The bound of `lem:activity-term` (`eq:activity-term-general`) depends on `c_A`, `E₀`, `ε_V` only
through `α₄ M⁸ = c_A E₀` and `E₀ ε_V`. -/
theorem activityBound_eq_of_mul_eq {T ι 𝔊 Q : Type*} {K : FluctuationGeometry T ι 𝔊 Q}
    {𝒟 : Finset ι} {Z₀ : Finset Q} {κ E₀ E₀' εV εV' M Xsup K𝔠 cA cA' : ℝ}
    (hcE : cA' * E₀' = cA * E₀) (hEε : E₀' * εV' = E₀ * εV) :
    activityBound K 𝒟 Z₀ κ E₀' εV' M Xsup K𝔠 cA' = activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA := by
  rw [activityBound, activityBound, hcE, hEε]

section Assembly

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P} {c : FibrePairing F W}
  {γf CB κ E₀ εV t κ₁ δI M Xsup K𝔠 cA CA k : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {𝔠 : (T → F) → ℂ}

/-- **Steps D–E of `lem:activity-term` with the imaginary parts of the operators bounded by
`k c_A M⁻⁴`** (Core, `lem:activity-term`, the proof; Supplement, the proof of
`lem:interpolated-activities`: "the constants of these bounds at most double").  In the setting of
the lemma with the number `c_A` (the potentials, the radii `R_Y`, `α₄ = c_A E₀ M⁻⁸`, the growth
`c_A M⁻⁴` of `𝔠`), for operators with the bounds of the walk expansions with `γ_f`, `η = k c_A M⁻⁴`,
`k ≥ 1`, and `C_B`, and `k c_A` at most the threshold of `γ_f`, `|C_B|`: the term `f_{𝐃,P,𝔠}` is
defined, holomorphic in `(s, λ)`, and bounded by `eq:activity-term-general` with `c_A`.  At `k = 1`
it is the bound of `isActivityTermConstants_of_le_activityThreshold`.  The proof is
`isFactorTermBoundedOn_of_shift` at the zero mean for the setting with
`(c_A, ε_V, E₀) ↦ (k c_A, k ε_V, E₀/k)`, which has the same `α₄`, radii and bound. -/
theorem IsActivitySetting.isFactorTermBoundedOn_of_mul_le_activityThreshold
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hγ : 0 < γf) (hk : 1 ≤ k)
    (hcA : k * cA ≤ activityThreshold γf |CB| (finrank ℝ F)) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (k * cA / M ^ 4) CB)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠) :
    D.IsFactorTermBoundedOn K m c O 0 𝔠 𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
      (activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hεV := hS.εV_pos
  have hE₀ := hS.E₀_pos
  have hcA0 := hS.cA_pos
  -- the setting with `(c_A, ε_V, E₀) ↦ (k c_A, k ε_V, E₀/k)`: `c_A E₀` and `E₀ ε_V` are unchanged
  have hEε : E₀ / k * (k * εV) = E₀ * εV := by field_simp
  have hcE : k * cA * (E₀ / k) = cA * E₀ := by field_simp
  have hD : D.IsData K.toDomainGeometry ν 𝓛 κ (E₀ / k) (k * εV) t :=
    { hS.isData with
      εV_nonneg := by positivity
      potential_decomposition := fun y l hl A hA ↦ by
        rw [hEε]
        exact hS.isData.isKernelBounded.mono hE₀.le le_rfl (le_mul_of_one_le_left hεV.le hk)
          y l hl A hA }
  have hS' : IsActivitySetting K D m ν 𝓛 κ (E₀ / k) (k * εV) t κ₁ δI M Xsup (k * cA) CA :=
    { hS with
      toActivityConditions := hS.toActivityConditions.mono_cA hcA0.le
        (le_mul_of_one_le_left hcA0.le hk)
        (by linarith only [mul_le_mul_of_nonneg_left hS.εV_le hk0.le])
      E₀_pos := by positivity
      εV_pos := by positivity
      isData := hD }
  -- the factor grows at most like `e^{½ k c_A M⁻⁴ ‖A‖²}`
  have h𝔠' : K.IsActivityFactor ν 𝒟 Z₀ t (k * cA / M ^ 4) K𝔠 𝔠 :=
    { h𝔠 with
      norm_le := fun A ↦ (h𝔠.norm_le A).trans <| by
        have : 0 ≤ K𝔠 := by simpa using (norm_nonneg _).trans (h𝔠.norm_le 0)
        gcongr
        exact le_mul_of_one_le_left hcA0.le hk }
  -- the shifted Core lemma at the zero mean and the zero shift
  have h := hS'.isFactorTermBoundedOn_of_shift (a := 0) (r := 0) hγ (abs_nonneg CB) hcA
    (fun _ _ ↦ by simpa using hS') h𝔠' (fun _ _ ↦ by simpa using h𝔠') hZ₀
    (hO.mono_consts le_rfl le_rfl (le_abs_self CB))
    (.of_forall_norm_le (d := 0) (by simp [Pi.zero_def, Finset.restrict_def])
      fun _ _ ↦ by simp [Pi.zero_def, Finset.restrict_def])
    (fun _ _ ↦ by simp [Pi.zero_def, Finset.restrict_def])
  rwa [mul_zero, Real.exp_zero, one_mul, activityBound_eq_of_mul_eq hcE hEε] at h

end Assembly

/-! ### The threshold -/

/-- **The upper bound of `c'_A` in `lem:interpolated-activities`** (Supplement): half the threshold
of `lem:activity-term` (`activityThreshold`) for the numbers `γ_f/2`, `|C_B| + 1` of the bounds of
the interpolated operators, and the real dimension `d` of the fibre (at the use, `dim 𝔤`,
`finrank ℝ F`; not the size `N` of the matrices). -/
def interpolatedActivityThreshold (γf CB d : ℝ) : ℝ :=
  activityThreshold (γf / 2) (|CB| + 1) d / 2

section Threshold

variable {γf CB d cA : ℝ}

/-- The threshold is positive: small `c'_A` exist (Supplement, `lem:interpolated-activities`:
"there are numbers `c'_A`"). -/
theorem interpolatedActivityThreshold_pos (hγ : 0 < γf) (hd : 0 ≤ d) :
    0 < interpolatedActivityThreshold γf CB d :=
  half_pos (activityThreshold_pos (half_pos hγ) hd)

/-- Below the threshold, `2c'_A` is below that of `lem:activity-term` for `γ_f/2`, `|C_B| + 1`. -/
theorem two_mul_le_activityThreshold_of_le (h : cA ≤ interpolatedActivityThreshold γf CB d) :
    2 * cA ≤ activityThreshold (γf / 2) |(|CB| + 1)| d := by
  rw [abs_of_nonneg (by positivity)]
  unfold interpolatedActivityThreshold at h
  linarith

/-- Below the threshold, `c'_A ≤ 1` and `8c'_A ≤ γ_f`: the margins of the interpolated operators. -/
theorem le_one_and_eight_mul_le_of_le_interpolatedActivityThreshold (hγ : 0 ≤ γf)
    (h : cA ≤ interpolatedActivityThreshold γf CB d) : cA ≤ 1 ∧ 8 * cA ≤ γf := by
  have hD := PolymerGrid.D7_pos
  have h2 := two_mul_le_activityThreshold_of_le h
  have hle : activityThreshold (γf / 2) |(|CB| + 1)| d ≤ γf / 2 / (8 * (8 * PolymerGrid.D7 + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hdiv : γf / 2 / (8 * (8 * PolymerGrid.D7 + 1)) ≤ γf / 2 / 8 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact ⟨by linarith [h2.trans (activityThreshold_le_one (γf := γf / 2))], by linarith⟩

end Threshold

/-! ### The interpolated operators and data in the setting of `lem:activity-term` -/

section Interpolated

variable {T F W ι 𝔊 P : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup P]
  [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n} {c : FibrePairing F W}
  {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {OA OB : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {κ₁ : ℝ} {𝓛 : Set P} {γf CB M cA ηop R : ℝ}

/-- **The interpolated operators have the bounds of `lem:activity-term`** (Supplement, the proof
of `lem:interpolated-activities`): if the operators of run A have them with `γ_f`, `c_A M⁻⁴`, `C_B`
(the Core's steps A–C) and those of run B are holomorphic and at distance `η_op` (`IsOpClose`),
then for `R η_op ≤ c_A M⁻⁴`, `8c_A ≤ γ_f` and `c_A ≤ 1 ≤ M` the interpolated operators on
`|λ| < R` have them with `γ_f/2` (the Supplement's `Re Q_λ ≥ γ_f/8`), `2c_A M⁻⁴` and
`|C_B| + 1`. -/
theorem IsActivityOperators.interpolatedOperators_of_le
    (hA : IsActivityOperators c K OA Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hBd : DifferentiableOn ℂ (fun p : (G.Idx → ℂ) × P ↦
      ((OB p.2 Z₀ p.1).gamma, (OB p.2 Z₀ p.1).invSqrt, (OB p.2 Z₀ p.1).gammaZero))
      (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛))
    (hB : ∀ p ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛,
      (OA p.2 Z₀ p.1).IsOpClose (OB p.2 Z₀ p.1) c (K.bondsIn Z₀) ηop)
    (hηop : 0 ≤ ηop) (hRop : R * ηop ≤ cA / M ^ 4) (hcA : 0 ≤ cA) (hcA1 : cA ≤ 1)
    (hcAγ : 8 * cA ≤ γf) (hM : 1 ≤ M) :
    IsActivityOperators c.double K (interpolatedOperators OA OB) Z₀ σ κ₁ (𝓛 ×ˢ ball 0 R)
      (γf / 2) (2 * cA / M ^ 4) (|CB| + 1) := by
  have hcM : cA / M ^ 4 ≤ cA := div_le_self hcA (one_le_pow₀ hM)
  have e : 2 * cA / M ^ 4 = cA / M ^ 4 + cA / M ^ 4 := by ring
  exact (hA.lineMap hBd hB hηop).mono_consts (by linarith) (by linarith)
    (by linarith [le_abs_self CB])

end Interpolated

/-- **The interpolated data are in the setting of `lem:activity-term` with `2ε_V`** (Supplement, the
proof of `lem:interpolated-activities`: "the interpolated potentials satisfy
`eq:data-potential-bounds` with `2ε_V`, since `|λ| η_V < 1`"): in the setting with `ε_V`, `c_A`,
`C_A`, with `eq:activity-conditions` also for `2ε_V` (`4ε_V M⁸ ≤ c_A`), and for added potentials
`𝐖 = 𝐕̃^B - 𝐕^A`, local functions with the bounds of `eq:data-potential-bounds` with the constant
`η_V ε_V`, the data with the potentials `𝐕 + λ𝐖` are in the setting on `𝓛 × {|λ| < R}` with
`2ε_V`, for `R η_V ≤ 1`. -/
theorem IsActivitySetting.addSmulPotential_of_mul_le {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*}
    [Fintype T] [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
    {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t κ₁ δI M Xsup cA CA ηV R : ℝ} {Wp : ι → P → (T → F) → ℂ}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hεV : 2 * (2 * εV) * M ^ 8 ≤ cA)
    (hW : ∀ y, IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (Wp y))
    (hWb : K.toDomainGeometry.HasPotentialBounds ν 𝓛 κ E₀ (ηV * εV) t Wp) (hηV : 0 ≤ ηV)
    (hR : 0 ≤ R) (hRV : R * ηV ≤ 1) :
    IsActivitySetting K (D.addSmulPotential Wp) m ν (𝓛 ×ˢ ball 0 R) κ E₀ (2 * εV) t κ₁ δI M Xsup
      cA CA := by
  have hεV0 := hS.εV_pos.le
  have hRε : R * (ηV * εV) ≤ εV := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hεV0 hRV
  exact hS.addSmulPotential_of_hasPotentialBounds hW hWb (mul_nonneg hηV hεV0) hR (by linarith)
    { hS.toActivityConditions with εV_le := hεV }

/-! ### `lem:interpolated-activities` -/

section Lemma

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P} {c : FibrePairing F W}
  {γf CB κ E₀ εV t κ₁ δI M Xsup K𝔠 cA CA ηop ηV R : ℝ}
  {OA OB : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {𝔠 : (T → F) → ℂ} {Wp : ι → P → (T → F) → ℂ}

/-- **Supplement `lem:interpolated-activities`**: the terms of the interpolated data are defined,
holomorphic in `(s, λ)` and bounded as in `eq:activity-term-general`, with the potentials of the
constant `2ε_V`.

Let the data of run A be in the setting of Core `lem:activity-term` with `ε_V`, `c'_A`, `C'_A`,
with `eq:activity-conditions` also for `2ε_V` (`4ε_V M⁸ ≤ c'_A`), and `0 < c'_A` at most
`interpolatedActivityThreshold γ_f C_B (dim 𝔤)` (it depends on `L`, `G` only); let the operators of
run A have the bounds of the walk expansions with `γ_f`, `c'_A M⁻⁴`, `C_B` (the Core's steps A–C),
let the operators `O^B` (the Supplement's scaled `Q̃^B`, `B̃^B`) be holomorphic and at distance
`η_op` of them (`IsOpClose`), and let the difference `𝐖 = 𝐕̃^B - 𝐕^A` of the potentials be local
functions with the bounds of `eq:data-potential-bounds` with the constant `η_V ε_V`.  Then for every
`R ≥ 0` with `R η_op ≤ c'_A M⁻⁴` and `R η_V ≤ 1` (the Supplement's
`R = min(c'_A M⁻⁴/η_op, 1/η_V)`), and every factor `𝔠` of `lem:activity-term` for `Z₀ ⊇ Y₀(𝐃)`,
the term `f_{λ,𝐃,P,𝔠}(s)` of the interpolated data (the potentials `𝐕^A + λ𝐖`, the operators
`interpolatedOperators O^A O^B` at `λ`) is defined, holomorphic in `(s, λ)` on the polydisc times
`𝓛 × {|λ| < R}`, and bounded by `X_sup K_𝔠 e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α'}/R'_Y`, with
`α' = c'_A E₀ M⁻⁸` and `R'_Y = α'/(2E₀ε_V) e^{4/5 κ d_n(Y)}` the radii formed with `2ε_V` and
`c'_A`.  The Supplement has the larger factor `e^{2#(Z₀)}`.  The proof is
`isFactorTermBoundedOn_of_mul_le_activityThreshold` with `k = 2`, `γ_f/2`, `|C_B| + 1`. -/
theorem IsActivitySetting.isFactorTermBoundedOn_interpolated
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hεV : 2 * (2 * εV) * M ^ 8 ≤ cA) (hγ : 0 < γf)
    (hcA : cA ≤ interpolatedActivityThreshold γf CB (finrank ℝ F))
    (hA : IsActivityOperators c K OA Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hBd : DifferentiableOn ℂ (fun p : (G.Idx → ℂ) × P ↦
      ((OB p.2 Z₀ p.1).gamma, (OB p.2 Z₀ p.1).invSqrt, (OB p.2 Z₀ p.1).gammaZero))
      (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛))
    (hB : ∀ p ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛,
      (OA p.2 Z₀ p.1).IsOpClose (OB p.2 Z₀ p.1) c (K.bondsIn Z₀) ηop)
    (hW : ∀ y, IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (Wp y))
    (hWb : K.toDomainGeometry.HasPotentialBounds ν 𝓛 κ E₀ (ηV * εV) t Wp)
    (hηop : 0 ≤ ηop) (hηV : 0 ≤ ηV) (hR : 0 ≤ R) (hRop : R * ηop ≤ cA / M ^ 4)
    (hRV : R * ηV ≤ 1) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠) :
    (D.addSmulPotential Wp).IsFactorTermBoundedOn K m c.double (interpolatedOperators OA OB) 0 𝔠
      𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ (𝓛 ×ˢ ball 0 R))
      (activityBound K 𝒟 Z₀ κ E₀ (2 * εV) M Xsup K𝔠 cA) := by
  obtain ⟨hcA1, hcAγ⟩ := le_one_and_eight_mul_le_of_le_interpolatedActivityThreshold hγ.le hcA
  exact isFactorTermBoundedOn_of_mul_le_activityThreshold
    (hS.addSmulPotential_of_mul_le hεV hW hWb hηV hR hRV) (half_pos hγ) one_le_two
    (two_mul_le_activityThreshold_of_le hcA) hZ₀
    (hA.interpolatedOperators_of_le hBd hB hηop hRop hS.cA_pos.le hcA1 hcAγ hS.one_le_M) h𝔠

/-- **`eq:activity-term` for the interpolated data** (Supplement, `lem:interpolated-activities`,
for the terms `f_{λ,𝐃,P}`): in the setting of `isFactorTermBoundedOn_interpolated`, the term of a
pair `(𝐃, P)` with the factor of the cut-offs is defined, holomorphic in `(s, λ)` and bounded by
`X_sup e^{-½γ₂r²#P} e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α'}/R'_Y`, `γ₂ = c'_A M⁻⁴`, `r = t/2`
(`IsActivitySetting.isActivityFactor_cutoffFactor`).  The Supplement has `γ'_2 = c'_A M⁻⁴/N` in
place of `γ₂`, `N ≥ 1` the size of the matrices, and `e^{2#(Z₀)}` in place of `e^{#(Z₀)}`: the bound
here is the stronger one. -/
theorem IsActivitySetting.isFactorTermBoundedOn_pair_interpolated {B : Finset T}
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hεV : 2 * (2 * εV) * M ^ 8 ≤ cA) (hγ : 0 < γf)
    (hcA : cA ≤ interpolatedActivityThreshold γf CB (finrank ℝ F))
    (hA : IsActivityOperators c K OA (K.pairUnion 𝒟 B) σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hBd : DifferentiableOn ℂ (fun p : (G.Idx → ℂ) × P ↦
      ((OB p.2 (K.pairUnion 𝒟 B) p.1).gamma, (OB p.2 (K.pairUnion 𝒟 B) p.1).invSqrt,
        (OB p.2 (K.pairUnion 𝒟 B) p.1).gammaZero))
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛))
    (hB : ∀ p ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛,
      (OA p.2 (K.pairUnion 𝒟 B) p.1).IsOpClose (OB p.2 (K.pairUnion 𝒟 B) p.1) c
        (K.bondsIn (K.pairUnion 𝒟 B)) ηop)
    (hW : ∀ y, IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (Wp y))
    (hWb : K.toDomainGeometry.HasPotentialBounds ν 𝓛 κ E₀ (ηV * εV) t Wp)
    (hηop : 0 ≤ ηop) (hηV : 0 ≤ ηV) (hR : 0 ≤ R) (hRop : R * ηop ≤ cA / M ^ 4)
    (hRV : R * ηV ≤ 1) :
    (D.addSmulPotential Wp).IsFactorTermBoundedOn K m c.double (interpolatedOperators OA OB) 0
      (fun A ↦ ((D.addSmulPotential Wp).cutoffFactor K 𝒟 B A : ℂ)) 𝒟 (K.pairUnion 𝒟 B)
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ (𝓛 ×ˢ ball 0 R))
      (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ (2 * εV) M Xsup (cutoffWeight cA M t ^ #B) cA) :=
  hS.isFactorTermBoundedOn_interpolated hεV hγ hcA hA hBd hB hW hWb hηop hηV hR hRop hRV
    (K.baseUnion_subset_pairUnion 𝒟 B)
    ((hS.addSmulPotential_of_mul_le hεV hW hWb hηV hR hRV).isActivityFactor_cutoffFactor 𝒟 B)

/-- **The terms of one run with the constants of the interpolated data** (Supplement, the proof of
`prop:two-run-fluctuation-integrals`, the case `R ≤ 1`: "the bound of the logarithm of each run,
which is the case `λ = 0` of the argument for the data of that run"): in the setting of
`lem:activity-term` with `c'_A` at most `interpolatedActivityThreshold`, the terms of the data of
one run satisfy `eq:activity-term-general` with `c'_A`. -/
theorem IsActivitySetting.isFactorTermBoundedOn_of_le_interpolatedActivityThreshold
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hγ : 0 < γf)
    (hcA : cA ≤ interpolatedActivityThreshold γf CB (finrank ℝ F))
    (hA : IsActivityOperators c K OA Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠) :
    D.IsFactorTermBoundedOn K m c OA 0 𝔠 𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
      (activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA) := by
  obtain ⟨-, hcAγ⟩ := le_one_and_eight_mul_le_of_le_interpolatedActivityThreshold hγ.le hcA
  have hcA0 := hS.cA_pos
  have hM := hS.one_le_M
  have hcM : cA / M ^ 4 ≤ 2 * cA / M ^ 4 := by gcongr; linarith
  exact hS.isFactorTermBoundedOn_of_mul_le_activityThreshold (half_pos hγ) one_le_two
    (two_mul_le_activityThreshold_of_le hcA) hZ₀
    (hA.mono_consts (by linarith) hcM
      ((le_abs_self CB).trans (le_add_of_nonneg_right zero_le_one))) h𝔠

end Lemma

/-! ### The endpoints -/

namespace FluctuationData

section Endpoints

variable {T F W P ι 𝔊 Q Q' E' : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [Fintype ι] [Fintype 𝔊] (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (OA OB : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **The terms of the interpolated data at `(λ, z)`** (Supplement, `def:interpolated-data`): those
of the data with the potentials `𝐕 + z𝐖` and the interpolated operators at `z`. -/
theorem paramTerm_addSmulPotential_interpolatedOperators (Wp : ι → P → (T → F) → ℂ) (l : P)
    (z : ℂ) (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c.double (interpolatedOperators OA OB) (l, z) a =
      (D.addPotential (z • Wp)).paramTerm K m c.double
        (fun l' Z₀ s ↦ (OA l' Z₀ s).lineMap (OB l' Z₀ s) z) l a :=
  rfl

/-- **At `λ = 0` the interpolated data are those of run A** (Supplement, after
`def:interpolated-data`): the terms `f(Z₀; s)` are those of the data and the operators `O^A`. -/
theorem paramTerm_addSmulPotential_interpolatedOperators_zero (Wp : ι → P → (T → F) → ℂ) (l : P)
    (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c.double (interpolatedOperators OA OB) (l, 0) a =
      D.paramTerm K m c OA l a := by
  rw [paramTerm_addSmulPotential_interpolatedOperators, zero_smul, addPotential_zero]
  funext Z₀ s
  exact paramIntegral_lineMap_zero K c (OA l) (OB l) a Z₀ _ s

/-- **At `λ = 1` the interpolated data are the data with the potentials `𝐕 + 𝐖`** and the
operators `O^B` (Supplement, after `def:interpolated-data`: the scaled data of run B, for
`𝐖 = 𝐕̃^B - 𝐕^A`, `addPotential_sub_potential`). -/
theorem paramTerm_addSmulPotential_interpolatedOperators_one (Wp : ι → P → (T → F) → ℂ) (l : P)
    (a : (T → F) × (T → F)) :
    (D.addSmulPotential Wp).paramTerm K m c.double (interpolatedOperators OA OB) (l, 1) a =
      (D.addPotential Wp).paramTerm K m c OB l a := by
  rw [paramTerm_addSmulPotential_interpolatedOperators, one_smul]
  funext Z₀ s
  exact paramIntegral_lineMap_one K c (OA l) (OB l) a Z₀ _ s

end Endpoints

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} {D D' : FluctuationData T F P ι 𝔊 E}

/-- **Data with the same cut-offs and marked factors differ only by their potentials**: adding the
difference of the potentials gives the other data (Supplement, `def:interpolated-data`: the scaled
data of run B have the cut-offs and the marked factors of run A, and the potentials
`𝐕^A + (𝐕̃^B - 𝐕^A)`). -/
theorem addPotential_sub_potential (hc : D'.cutoff = D.cutoff)
    (hb : D'.markedBonds = D.markedBonds) (hm : D'.marked = D.marked) :
    D.addPotential (D'.potential - D.potential) = D' := by
  cases D
  cases D'
  cases hc
  cases hb
  cases hm
  simp [addPotential]

section Scaled

variable [Fintype T] [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {W E' : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [Fintype ι] [Fintype 𝔊]
  {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **At `λ = 1` the interpolated data give the activities of run B** (Supplement, the paragraph
after `def:interpolated-data`): for data `D^B` of run B whose scaled data (`FluctuationData.scaled`,
the threshold `t/x`, `x ≠ 0`) have the cut-offs and the marked factors of run A, with the scaled
operators of run B (`ConditioningOperators.scaled`: `Q̃^B = x⁻²Q^B`, `B̃^B = x⁻¹B^B`) and the
potentials `𝐕^A + λ(𝐕̃^B - 𝐕^A)`, the activities at `λ = 1` with the mean `x a` are those of
run B with the mean `a` (`FluctuationData.activity_scaled_eq`). -/
theorem activity_paramTerm_interpolatedOperators_one_scaled (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
    (OA OB : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    {DB : FluctuationData T F P ι 𝔊 E}
    {x : ℝ} (hx : x ≠ 0) (hc : (DB.scaled x).cutoff = D.cutoff)
    (hb : DB.markedBonds = D.markedBonds) (hm : (DB.scaled x).marked = D.marked) (l : P)
    (a : (T → F) × (T → F)) :
    activity g G ((D.addSmulPotential ((DB.scaled x).potential - D.potential)).paramTerm K m
      c.double (interpolatedOperators OA fun p Z₀ s ↦ (OB p Z₀ s).scaled x) (l, 1) (x • a)) =
      activity g G (DB.paramTerm K m c OB l a) := by
  rw [paramTerm_addSmulPotential_interpolatedOperators_one,
    addPotential_sub_potential hc hb hm, activity_scaled_eq _ _ _ _ _ hx]

end Scaled

end FluctuationData

end CoreLean.WilsonLoop
