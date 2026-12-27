module

public import CoreLean.WilsonLoop.Core.ActivityIntegrand
public import CoreLean.WilsonLoop.Core.ConditionedTermHolomorphic
public import CoreLean.WilsonLoop.Core.MeanActivityTerm

/-!
# The constants of `lem:activity-term` and `lem:data-mean`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the terms `f_{𝐃,P,𝔠}` of the activities
in `lem:activity-term`, and the terms with a complex mean `ã` in `lem:data-mean`(iii), by one proof.
This file assembles it from the bound of the integrand (step D, `Core/ActivityIntegrand.lean`), the
bound of the conditioned integral (step E, `Core/ConditionedTermBound.lean`) and its holomorphy
(`Core/ConditionedTermHolomorphic.lean`), with the mean as a parameter, and derives the existence of
the constants of both lemmas.

## Main statements

* `IsActivityOperators.differentiableOn_paramIntegral`: the function `f(Z₀; s)` of a holomorphic
  family of integrands is holomorphic in `(s, λ)` on `CubeGrid.activityDomain`.
* `IsActivitySetting.isFactorTermBoundedOn_of_shift`: **the terms with a mean** `a(λ)`: the
  integrals converge, the term is holomorphic in `(s, λ)`, and it is at most `e^{ϱ r}` times the
  bound of `lem:activity-term`, where `‖Im a(λ)‖² ≤ r` on the bonds of `Z₀`.
* `activityThreshold`: an explicit upper bound of `c_A`; `isCondSmall_of_le_activityThreshold`,
  `condRate_mul_le_one_of_le_activityThreshold`: the smallness conditions of the step E below it.
* `exists_isActivityTermConstants`: **steps D–E of `lem:activity-term`**: every small `c_A` and
  every `C_A ≥ 2` have the property `IsActivityTermConstants`.
* `exists_isMeanTermConstants`: **`lem:data-mean`(iii)**: there is `C_m`, and for every small `c_A`
  and every `C_A ≥ 2` the property `IsMeanTermConstants` holds.

## Implementation notes

* **The two uses of the setting.**  The real part `μ` of the mean is a translation of the field, so
  the bound of the term reads the integrand translated by `μ`, which is the integrand of the data
  shifted by `μ` and of the factor `𝔠(· - μ)`.  The convergence and the holomorphy read the
  integrand in the original field, where it is holomorphic in `λ` at every field although `μ(λ)`
  is not.  So the theorem asks for the setting of `lem:activity-term` for the data and for the data
  shifted by `μ(λ)`.  The term reads the mean on the bonds of `Z₀` only, and the shift is by the
  restriction `1_{S₀} μ(λ)`, extended by zero (`restrictBonds`), so that no locality of `𝔠` is
  needed.
* **The set of the parameters `s`** is not open when `σ` is not the set of all the cubes outside the
  centre, the other coordinates being zero.  The term is composed with the projection which sets
  them to zero; on the open set of the `s` whose projection lies in the polydisc the composition is
  holomorphic (`differentiableOn_condIntegral_of_retraction`).
* **The threshold** `activityThreshold` of `c_A` depends on `γ_f`, `C_B`, `c_dom` and the dimension
  of the fibre.  The dimension of the fields on `S₀` is at most `8M⁴ dim 𝔤 #(Z₀)`, and the rate per
  dimension is at most `K₀ c_A M⁻⁴`, so that `8 K₀ dim 𝔤 c_A ≤ 1` gives the factor `e^{#(Z₀)}`.

## References

* Core, `lem:activity-term`, `eq:activity-term-general`, `lem:data-mean`(iii), `def:data-mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Module Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The parameters outside `σ` -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z₀ : Finset g.Idx} {σ : Finset G.Idx} {R : ℝ}

/-- The parameters of the polydisc of `σ` vanish off `σ` and the centre: the projection to the
coordinates in `σ` and in the centre fixes them. -/
theorem restrictBonds_eq_self_of_mem_activityPolydisc {s : G.Idx → ℂ}
    (hs : s ∈ activityPolydisc g G Z₀ σ R) :
    restrictBonds ℂ ℂ (σ ∪ activityCentre g G Z₀) s = s := by
  ext Δ
  rw [restrictBonds_apply]
  split_ifs with h
  · rfl
  · rw [mem_union, not_or] at h
    exact ((hs Δ h.2).2 h.1).symm

variable (g Z₀ σ R) in
/-- The parameters whose projection to the coordinates in `σ` and in the centre lies in the
polydisc of `σ` form an open set, the product of the discs over `σ` outside the centre. -/
theorem isOpen_restrictBonds_preimage_activityPolydisc :
    IsOpen (restrictBonds ℂ ℂ (σ ∪ activityCentre g G Z₀) ⁻¹' activityPolydisc g G Z₀ σ R) := by
  have : restrictBonds ℂ ℂ (σ ∪ activityCentre g G Z₀) ⁻¹' activityPolydisc g G Z₀ σ R =
      (↑(σ \ activityCentre g G Z₀) : Set G.Idx).pi fun _ ↦ Metric.ball (0 : ℂ) R := by
    ext s
    simp only [Set.mem_preimage, mem_activityPolydisc, restrictBonds_apply, mem_union, Set.mem_pi,
      coe_sdiff, Set.mem_sdiff, mem_coe, mem_ball_zero_iff]
    refine ⟨fun h Δ hΔ ↦ by simpa [hΔ.1] using (h Δ hΔ.2).1 hΔ.1, fun h Δ hΔ ↦
      ⟨fun hσ ↦ by simpa [hσ] using h Δ ⟨hσ, hΔ⟩, fun hσ ↦ by simp [hσ, hΔ]⟩⟩
  rw [this]
  exact isOpen_set_pi (finite_toSet _) fun _ _ ↦ Metric.isOpen_ball

end CubeGrid

/-! ### The numbers -/

/-- **The upper bound of `c_A` in `lem:activity-term`** (Core), for the numbers `γ_f`, `C_B` of the
bounds of the operators and the dimension `N` of the fibre: with `a = 8c_dom + 1` and
`K₀ = condRate γ_f a 1 C_B`, the least of `1`, `γ_f/(8a)`, `1/(K₀ + 1)` and `1/(8K₀N + 1)`. -/
def activityThreshold (γf CB N : ℝ) : ℝ :=
  min (min 1 (γf / (8 * (8 * PolymerGrid.D7 + 1))))
    (min (1 / (condRate γf (8 * PolymerGrid.D7 + 1) 1 CB + 1))
      (1 / (8 * condRate γf (8 * PolymerGrid.D7 + 1) 1 CB * N + 1)))

section Numbers

variable {γf CB N δ a : ℝ}

/-- The rate `ϱ` of the conditioned integral per dimension is nonnegative (the Core's
`e^{ϱ dim E₁}` is a factor `≥ 1`). -/
theorem condRate_nonneg {α η : ℝ} (hγ : 0 ≤ γf) (hα : 0 ≤ α) (hη : 0 ≤ η) :
    0 ≤ condRate γf α η CB := by
  unfold condRate sourceRate
  positivity

/-- The rate of the imaginary part of the mean is nonnegative. -/
theorem meanRate_nonneg {α η : ℝ} (hγ : 0 ≤ γf) (hα : 0 ≤ α) (hη : 0 ≤ η) :
    0 ≤ meanRate γf α η CB := by
  unfold meanRate
  positivity

/-- **The rate is of the order of `δ`** (Core, `lem:activity-term`, the proof, step E): at
`α = aδ`, `η = δ`, `0 ≤ δ ≤ 1`, it is at most `δ` times its value at `δ = 1`. -/
theorem condRate_le_mul (hγ : 0 < γf) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    condRate γf (a * δ) δ CB ≤ condRate γf a 1 CB * δ := by
  have h2 : δ ^ 2 ≤ δ := by nlinarith
  have h3 : δ * δ ^ 2 ≤ δ := by nlinarith
  have hq : 0 < γf / 4 := by positivity
  have hβ : 0 ≤ (a + 1 / 2) / (γf / 4) ^ 2 := by positivity
  have hp : 0 ≤ 1 / (γf / 4) := by positivity
  have e1 : (a * δ + δ) / (γf / 4) = (a + 1) / (γf / 4) * δ := by ring
  have e2 : (a * δ + δ / 2) / (γf / 4) ^ 2 = (a + 1 / 2) / (γf / 4) ^ 2 * δ := by ring
  rw [condRate, condRate, sourceRate, sourceRate, e1, e2]
  generalize (a + 1 / 2) / (γf / 4) ^ 2 = β at hβ ⊢
  generalize 1 / (γf / 4) = p at hp ⊢
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ, mul_le_mul_of_nonneg_left h2 hp]

/-- The rate of the imaginary part of the mean at `α = aδ`, `η = δ`, `δ ≤ 1`, is at most its value
at `δ = 1`: this is why `C_m` does not depend on `c_A`. -/
theorem meanRate_le (ha : 0 ≤ a) (hδ1 : δ ≤ 1) :
    meanRate γf (a * δ) δ CB ≤ meanRate γf a 1 CB := by
  unfold meanRate
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  gcongr
  exact mul_le_of_le_one_right ha hδ1

/-- The threshold is positive: small `c_A` exist (Core, `lem:activity-term`: "there are numbers
`c_A ∈ (0, 1]`"). -/
theorem activityThreshold_pos (hγ : 0 < γf) (hN : 0 ≤ N) : 0 < activityThreshold γf CB N := by
  have hD := PolymerGrid.D7_pos
  have hK : 0 ≤ condRate γf (8 * PolymerGrid.D7 + 1) 1 CB :=
    condRate_nonneg hγ.le (by positivity) zero_le_one
  unfold activityThreshold
  refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))

/-- The threshold is at most `1`, as the Core's `c_A ∈ (0, 1]`. -/
theorem activityThreshold_le_one : activityThreshold γf CB N ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- **The smallness condition for a small `c_A`** (Core, `lem:activity-term`, the proof, step E):
for `0 < c_A ≤ activityThreshold γ_f C_B N`, `M ≥ 1`, `η = c_A M⁻⁴` and `α = (8c_dom + 1)η`, the
exponent `α` of the integrand is at most `γ_f/8`, and the exponent of the Gaussian integral over
`X` is at most `1/4`. -/
theorem isCondSmall_of_le_activityThreshold {cA M : ℝ} (hγ : 0 < γf) (hCB : 0 ≤ CB)
    (hcA : 0 < cA) (h : cA ≤ activityThreshold γf CB N) (hM : 1 ≤ M) :
    IsCondSmall γf ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4)) (cA / M ^ 4) CB := by
  have hD := PolymerGrid.D7_pos
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := by simpa only [activityThreshold, le_min_iff] using h
  have hA₀ : 0 < 8 * PolymerGrid.D7 + 1 := by positivity
  generalize 8 * PolymerGrid.D7 + 1 = A₀ at *
  have hK₀ : 0 ≤ condRate γf A₀ 1 CB := condRate_nonneg hγ.le hA₀.le zero_le_one
  have hδ : 0 < cA / M ^ 4 := by positivity
  have hδcA : cA / M ^ 4 ≤ cA := div_le_self hcA.le (one_le_pow₀ hM)
  generalize cA / M ^ 4 = δ at *
  refine ⟨⟨hγ, hδ.le, hCB, by positivity, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left hδcA hA₀.le]
  · have h5 : condRate γf A₀ 1 CB * δ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith [mul_le_mul_of_nonneg_left hδcA hK₀]
    have h6 : 0 ≤ (A₀ * δ + δ) / (γf / 4) := by positivity
    have h7 := (condRate_le_mul (CB := CB) hγ hA₀.le hδ.le (hδcA.trans h1)).trans h5
    rw [condRate] at h7
    linarith

/-- **The rate per cube for a small `c_A`** (Core, `lem:activity-term`, the proof, step E: "the
product of the last two factors is at most `e^{#(Z₀)}`"): with the numbers of
`isCondSmall_of_le_activityThreshold`, the rate per dimension, times the bound `8M⁴N` of the number
of dimensions per cube, is at most `1`. -/
theorem condRate_mul_le_one_of_le_activityThreshold {cA M : ℝ} (hγ : 0 < γf) (hN : 0 ≤ N)
    (hcA : 0 < cA) (h : cA ≤ activityThreshold γf CB N) (hM : 1 ≤ M) :
    condRate γf ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4)) (cA / M ^ 4) CB * (8 * M ^ 4 * N) ≤
      1 := by
  have hD := PolymerGrid.D7_pos
  obtain ⟨⟨h1, -⟩, -, h4⟩ := by simpa only [activityThreshold, le_min_iff] using h
  have hA₀ : 0 < 8 * PolymerGrid.D7 + 1 := by positivity
  generalize 8 * PolymerGrid.D7 + 1 = A₀ at *
  have hK₀ : 0 ≤ condRate γf A₀ 1 CB := condRate_nonneg hγ.le hA₀.le zero_le_one
  have hδcA : cA / M ^ 4 ≤ cA := div_le_self hcA.le (one_le_pow₀ hM)
  have hδM : cA / M ^ 4 * M ^ 4 = cA := div_mul_cancel₀ _ (by positivity)
  have hrate := condRate_le_mul (CB := CB) hγ hA₀.le (by positivity) (hδcA.trans h1)
  rw [le_div_iff₀ (by positivity)] at h4
  calc condRate γf (A₀ * (cA / M ^ 4)) (cA / M ^ 4) CB * (8 * M ^ 4 * N)
      ≤ condRate γf A₀ 1 CB * (cA / M ^ 4) * (8 * M ^ 4 * N) := by gcongr
    _ = cA / M ^ 4 * M ^ 4 * (8 * condRate γf A₀ 1 CB * N) := by ring
    _ ≤ 1 := by rw [hδM]; linarith

end Numbers

/-! ### The terms with a mean -/

section Assembly

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P} {c : FibrePairing F W}
  {γf CB κ E₀ εV t κ₁ δI M Xsup K𝔠 cA CA r : ℝ} {a : P → (T → F) × (T → F)}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {𝔠 : (T → F) → ℂ}

omit [Fintype ι] [Fintype 𝔊] in
/-- **The function `f(Z₀; s)` of a holomorphic family of integrands is holomorphic in `(s, λ)`**
(Core, `lem:activity-term`, the proof), on the polydisc of `σ` times an open set `𝓛`: for operators
with the bounds of the walk expansions, and a mean `a(λ)` and integrands `Φ_λ` which are holomorphic
families on the fields on `S₀` (`FibrePairing.IsHolomorphicMean`, `IsHolomorphicIntegrand`).  The
projection to the coordinates in `σ` and in the centre is a retraction onto the polydisc. -/
theorem IsActivityOperators.differentiableOn_paramIntegral {η α : ℝ} {Φ : P → (T → F) → E'}
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf η CB) (h𝓛 : IsOpen 𝓛)
    (hn : IsCondSmall γf α η CB)
    (ha : c.IsHolomorphicMean 𝓛 fun l ↦
      ((K.bondsIn Z₀).restrict (a l).1, (K.bondsIn Z₀).restrict (a l).2))
    (hΦ : IsHolomorphicIntegrand 𝓛 α
      fun l (A : K.bondsIn Z₀ → F) ↦ Φ l (extendByZero ℝ F (↑) A)) :
    DifferentiableOn ℂ (fun p ↦ paramIntegral K c (O p.2) (a p.2) Z₀ (Φ p.2) p.1)
      (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) := by
  have hsnd : Set.MapsTo Prod.snd (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) 𝓛 := fun p hp ↦ hp.2
  let π : (G.Idx → ℂ) × P → (G.Idx → ℂ) × P :=
    fun p ↦ (restrictBonds ℂ ℂ (σ ∪ CubeGrid.activityCentre g G Z₀) p.1, p.2)
  have hπ : Differentiable ℂ π :=
    ((restrictBonds ℂ ℂ _).differentiable.comp differentiable_fst).prodMk differentiable_snd
  have hπo : IsOpen (π ⁻¹' CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) :=
    (CubeGrid.isOpen_restrictBonds_preimage_activityPolydisc g Z₀ σ _).prod h𝓛
  have hπU : ∀ p ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛, π p = p := fun p hp ↦
    Prod.ext (CubeGrid.restrictBonds_eq_self_of_mem_activityPolydisc hp.1) rfl
  exact ConditioningOperators.IsWalkBoundedOn.differentiableOn_condIntegral_of_retraction
    (c := c) (S₀ := K.bondsIn Z₀) (O := fun p : (G.Idx → ℂ) × P ↦ O p.2 Z₀ p.1) hO hπ hπo hπU hn
    (ha.comp differentiableOn_snd hsnd) (hΦ.comp differentiableOn_snd hsnd)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Fintype T] [DecidableEq T] in
/-- The Euclidean norm of a field on `S₀` is the sum over `S₀` of the squares of its extension by
zero. -/
private theorem sum_norm_sq_extendByZero (S₀ : Finset T) (A : S₀ → F) :
    ∑ b ∈ S₀, ‖extendByZero ℝ F ((↑) : S₀ → T) A b‖ ^ 2 = ‖WithLp.toLp 2 A‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← sum_coe_sort]
  exact sum_congr rfl fun b _ ↦ by simp

namespace IsActivitySetting

variable {l : P} (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

omit [FiniteDimensional ℝ F] [BorelSpace F] [DecidableEq T] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, BorelSpace (E G)] [NeZero n] in
/-- **The bound of the integrand in the fields on `S₀`** (Core, `lem:activity-term`, the proof, step
D): `norm_factorTerm_le` at a field on the bonds of `Z₀` extended by zero, in its Euclidean norm. -/
theorem norm_factorTerm_extendByZero_le (hl : l ∈ 𝓛)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (A : K.bondsIn Z₀ → F) :
    ‖D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) A)‖ ≤ activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA *
      Real.exp ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4) * ‖WithLp.toLp 2 A‖ ^ 2 / 2) := by
  have h := hS.norm_factorTerm_le hl h𝔠 hZ₀ (extendByZero ℝ F (↑) A)
  rwa [sum_norm_sq_extendByZero] at h

omit [DecidableEq T] [NeZero n] in
/-- The integrand with a Borel factor `𝔠` is a Borel function of the field on `S₀`. -/
theorem aestronglyMeasurable_factorTerm_extendByZero (hl : l ∈ 𝓛) (h𝔠 : Measurable 𝔠)
    (𝒟 : Finset ι) :
    AEStronglyMeasurable (fun A : K.bondsIn Z₀ → F ↦
      D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) A)) volume :=
  ((hS.isData.stronglyMeasurable_factorTerm m hl h𝔠 𝒟).comp_measurable
    (extendByZero ℝ F ((↑) : K.bondsIn Z₀ → T)).continuous.measurable).aestronglyMeasurable

/-- **The integrals of the term `f_{𝐃,P,𝔠}(s)` converge** (Core, `lem:activity-term`: "is defined"),
with any mean, on the polydisc, for `c_A` at most `activityThreshold`. -/
theorem isCondIntegrable_factorTerm (hγ : 0 < γf) (hCB : 0 ≤ CB)
    (hcA : cA ≤ activityThreshold γf CB (finrank ℝ F))
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB) {s : G.Idx → ℂ}
    (hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
    (a : (K.bondsIn Z₀ → F) × (K.bondsIn Z₀ → F)) :
    (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀) a
      fun A ↦ D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) A) :=
  (hO.isWalkBounded (s, l) hp).isCondIntegrable
    (isCondSmall_of_le_activityThreshold hγ hCB hS.cA_pos hcA hS.one_le_M)
    (hS.aestronglyMeasurable_factorTerm_extendByZero hp.2 h𝔠.measurable 𝒟)
    (hS.norm_factorTerm_extendByZero_le hp.2 h𝔠 hZ₀) a

end IsActivitySetting

omit [FiniteDimensional ℝ F] [BorelSpace F] [DecidableEq T] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, BorelSpace (E G)] [NeZero n] in
/-- **The step D in the fields on `S₀`**, for the integrand translated by a real field `μ` on
`S₀`. -/
private theorem norm_factorTerm_extendByZero_sub_le {μ : T → F}
    (hS : IsActivitySetting K (D.shift (restrictBonds ℝ F (K.bondsIn Z₀) μ)) m ν 𝓛 κ E₀ εV t κ₁
      δI M Xsup cA CA)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠
      fun A ↦ 𝔠 (A - restrictBonds ℝ F (K.bondsIn Z₀) μ))
    (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀) {l : P} (hl : l ∈ 𝓛) (A : K.bondsIn Z₀ → F) :
    ‖D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) (A - (K.bondsIn Z₀).restrict μ))‖ ≤
      activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA *
        Real.exp ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4) * ‖WithLp.toLp 2 A‖ ^ 2 / 2) := by
  have h := hS.norm_factorTerm_extendByZero_le hl h𝔠 hZ₀ A
  have hμ : extendByZero ℝ F ((↑) : K.bondsIn Z₀ → T) ((K.bondsIn Z₀).restrict μ) =
      restrictBonds ℝ F (K.bondsIn Z₀) μ := rfl
  rw [map_sub, hμ]
  rwa [FluctuationData.factorTerm_def, FluctuationData.mayerTerm_shift] at h

/-- **The terms of the activities with a mean** (Core, `lem:activity-term`, the proof, steps D–E,
and `lem:data-mean`(iii)).  Let `a(λ) = (μ(λ), μ'(λ))` be a mean, a holomorphic family on the bonds
of `Z₀ ⊇ Y₀(𝐃)`, `‖μ'(λ)‖² ≤ r` there, and let the setting of
`lem:activity-term` hold for the data and the factor `𝔠`, and for the data shifted by `1_{S₀}μ(λ)`
and the factor `𝔠(· - 1_{S₀}μ(λ))`, `λ ∈ 𝓛`.  For `c_A` at most `activityThreshold` and operators
with the bounds of the walk expansions, `η = c_A M⁻⁴`, the term `f_{𝐃,P,𝔠}` with the mean is
defined, holomorphic in `(s, λ)`, and at most `e^{ϱ r}` times the bound of
`eq:activity-term-general`, with `ϱ = meanRate γ_f (8c_dom + 1) 1 C_B` independent of `c_A`. -/
theorem IsActivitySetting.isFactorTermBoundedOn_of_shift
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hγ : 0 < γf) (hCB : 0 ≤ CB)
    (hcA : cA ≤ activityThreshold γf CB (finrank ℝ F))
    (hSμ : ∀ l ∈ 𝓛, IsActivitySetting K (D.shift (restrictBonds ℝ F (K.bondsIn Z₀) (a l).1)) m ν
      𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠)
    (h𝔠μ : ∀ l ∈ 𝓛, K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠
      fun A ↦ 𝔠 (A - restrictBonds ℝ F (K.bondsIn Z₀) (a l).1))
    (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀)
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (ha : c.IsHolomorphicMean 𝓛 fun l ↦
      ((K.bondsIn Z₀).restrict (a l).1, (K.bondsIn Z₀).restrict (a l).2))
    (har : ∀ l ∈ 𝓛, ‖WithLp.toLp 2 ((K.bondsIn Z₀).restrict (a l).2)‖ ^ 2 ≤ r) :
    D.IsFactorTermBoundedOn K m c O a 𝔠 𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
      (Real.exp (meanRate γf (8 * PolymerGrid.D7 + 1) 1 CB * r) *
        activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA) := by
  have hD := PolymerGrid.D7_pos
  have hcA0 := hS.cA_pos
  have hM := hS.one_le_M
  have hδ : 0 < cA / M ^ 4 := by positivity
  have hδ1 : cA / M ^ 4 ≤ 1 :=
    (div_le_self hcA0.le (one_le_pow₀ hM)).trans (hcA.trans activityThreshold_le_one)
  have hα : 0 ≤ (8 * PolymerGrid.D7 + 1) * (cA / M ^ 4) := by positivity
  have hn := isCondSmall_of_le_activityThreshold hγ hCB hcA0 hcA hM
  have hrate := condRate_mul_le_one_of_le_activityThreshold hγ (Nat.cast_nonneg _) hcA0 hcA hM
  have hΦ := fun l (hl : l ∈ 𝓛) ↦ hS.norm_factorTerm_extendByZero_le hl h𝔠 hZ₀
  refine ⟨fun s l hp ↦ ?_, ?_, fun s l hp ↦ ?_⟩
  · exact hS.isCondIntegrable_factorTerm hγ hCB hcA h𝔠 hZ₀ hO hp _
  · exact hO.differentiableOn_paramIntegral (Φ := fun l ↦ D.factorTerm m l 𝔠 𝒟) hS.isOpen hn ha
      (.of_forall_norm_le (fun A ↦ hS.differentiableOn_factorTerm h𝔠 _)
        (fun l hl ↦ hS.aestronglyMeasurable_factorTerm_extendByZero hl h𝔠.measurable 𝒟) hΦ)
  · have h := norm_factorTerm_extendByZero_sub_le (hSμ l hp.2) (h𝔠μ l hp.2) hZ₀ hp.2
    let aS : (K.bondsIn Z₀ → F) × (K.bondsIn Z₀ → F) :=
      ((K.bondsIn Z₀).restrict (a l).1, (K.bondsIn Z₀).restrict (a l).2)
    let ΦS : (K.bondsIn Z₀ → F) → E' := fun A ↦ D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) A)
    refine ((hO.isWalkBounded (s, l) hp).norm_condIntegral_le (Φ := ΦS) hn aS h).trans ?_
    have hW : 0 ≤ activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA := by
      simpa using (norm_nonneg _).trans (hΦ l hp.2 0)
    rw [activityBound_eq_mul_exp K 𝒟 Z₀, mul_comm (Real.exp (_ * r))]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hW)
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (mul_nonneg hW (Real.exp_pos _).le)
    · -- the rate times the dimension, at most `8M⁴ dim F #(Z₀)`, is at most `#(Z₀)`
      have hdim : (finrank ℝ (K.bondsIn Z₀ → F) : ℝ) ≤ 8 * M ^ 4 * #Z₀ * finrank ℝ F := by
        rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (hS.isBondBounded Z₀) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_left hdim (condRate_nonneg hγ.le hα hδ.le)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg #Z₀))
        |>.trans_eq (one_mul _)
      ring
    · exact mul_le_mul (meanRate_le (by positivity) hδ1) (har l hp.2) (by positivity)
        (meanRate_nonneg hγ.le (by positivity) zero_le_one)

end Assembly

/-! ### The constants -/

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB Cν cA CA : ℝ}

/-- **`lem:activity-term`, steps D–E** (Core), with the threshold of `c_A`: every positive `c_A` at
most `activityThreshold γ_f |C_B| (dim 𝔤)` and every `C_A ≥ 2` have the property of the lemma.  It
is `IsActivitySetting.isFactorTermBoundedOn_of_shift` without a mean. -/
theorem isActivityTermConstants_of_le_activityThreshold (hγ : 0 < γf) (hcA : 0 < cA)
    (hcA₀ : cA ≤ activityThreshold γf |CB| (finrank ℝ F)) (hCA : 2 ≤ CA) :
    IsActivityTermConstants.{u} c γf CB cA CA := by
  refine ⟨hcA, hcA₀.trans activityThreshold_le_one, hCA, ?_⟩
  intro T ι 𝔊 P E' E _ _ _ _ _ _ _ _ _ _ _ _ _ n _ g G K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup K𝔠 O Z₀
    σ 𝒟 B 𝔠 hS _ hZ _ _ hO h𝔠
  have h := hS.isFactorTermBoundedOn_of_shift (a := 0) (r := 0) hγ (abs_nonneg CB) hcA₀
    (fun l _ ↦ by simpa using hS) h𝔠 (fun l _ ↦ by simpa using h𝔠)
    (hZ ▸ K.baseUnion_subset_pairUnion 𝒟 B) (hO.mono_consts le_rfl le_rfl (le_abs_self CB))
    (.of_forall_norm_le (d := 0) (by simp [Pi.zero_def, Finset.restrict_def])
      fun l _ ↦ by simp [Pi.zero_def, Finset.restrict_def])
    (fun l _ ↦ by simp [Pi.zero_def, Finset.restrict_def])
  simpa using h

/-- **`lem:activity-term`, steps D–E of the Core's proof**: for every fibre, every `γ_f > 0` and
every `C_B`, there is `c_{A,0} ∈ (0, 1]` such that every `c_A ∈ (0, c_{A,0}]` and every `C_A ≥ 2`
have the property of the lemma (`IsActivityTermConstants`), in which the conclusions of the
steps A–C of the proof, `Re Q(s) ≥ γ_f/4` among them, are the hypothesis `IsActivityOperators`
with `η = c_A M⁻⁴`.  The Core's lemma takes "`c_A` small and `C_A` large": its steps A–C hold for
`c_A ≤ δ_I/128` and `C_A` large.  The Core states the bound of the imaginary parts as `c_η M⁻⁴`
with `c_η = c_A + 2C/C_A`, which is never at most `c_A`; the walk families give `η ≤ c_A M⁻⁴`
through the sharper error bound of step B, `‖E_Q‖ + ‖E_B‖ ≤ (C'/C_A) c_A M⁻⁴`, for
`C_A ≥ max(2C', 4C/c_A)`.  The steps D–E need only upper bounds of `c_A` (in terms of the
dimension of `F`, `γ_f`, `C_B` and `c_dom`), and `C_A` enters them through
`eq:activity-conditions` only (`IsActivityTermConstants.mono_CA`).  The property is not monotone
in `c_A`, so the statement is for all small `c_A`.  The pairing of every `FibrePairing` is the
restriction `form (incl X) Z` of a complex bilinear form (the Core's `tr` on `𝔤^c`), so that `Q(s)`
is holomorphic where `Γ₀(s)` is; over a pairing which is only real bilinear the statement would be
false (with `pair X Z = X Z̄` on `F = ℝ`, `W = ℂ`, the term is antiholomorphic in `s`).

In the step D the Core bounds `𝖬_𝐃(A)` by Cauchy's estimate on the circles `|τ(Y)| = R_Y`, which
gives the factors `R_Y/(R_Y - 1)² ≤ 4/R_Y`.  Here that estimate is replaced by the product form
`𝖬_𝐃 = Π_Y (e^{𝐕(Y)} - 1)` (`FluctuationData.mayerTerm_eq_prod`) and the inequality
`|e^z - 1| ≤ e^{R|z|}/R` for `R ≥ 1` (`Complex.norm_exp_sub_one_le_exp_mul_div`) at `R = R_Y`: the
exponent `Σ_Y R_Y |𝐕(Y; A)|` is the Core's, with the factor `1/R_Y` in the place of `4/R_Y`. -/
theorem exists_isActivityTermConstants (c : FibrePairing F W) {γf : ℝ} (hγ : 0 < γf) (CB : ℝ) :
    ∃ cA₀, 0 < cA₀ ∧ cA₀ ≤ 1 ∧ ∀ cA, 0 < cA → cA ≤ cA₀ → ∀ CA, 2 ≤ CA →
      IsActivityTermConstants.{u} c γf CB cA CA :=
  ⟨activityThreshold γf |CB| (finrank ℝ F), activityThreshold_pos hγ (Nat.cast_nonneg _),
    activityThreshold_le_one, fun _ hcA hcA₀ _ hCA ↦
      isActivityTermConstants_of_le_activityThreshold hγ hcA hcA₀ hCA⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A field on `S₀` with values of norm at most `R` has `‖A‖² ≤ #(S₀) R²`. -/
private theorem norm_toLp_sq_le_card_mul {T : Type*} {S₀ : Finset T} {A : S₀ → F} {R : ℝ}
    (h : ∀ b, ‖A b‖ ≤ R) : ‖WithLp.toLp 2 A‖ ^ 2 ≤ #S₀ * R ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h b) 2).trans_eq ?_
  simp

/-- **`lem:data-mean`(iii)** (Core): for every fibre, every `γ_f > 0`, every `C_B` and every `C_ν`
there are `C_m ≥ 0` and `c_{A,0} ∈ (0, 1]` such that every `c_A ∈ (0, c_{A,0}]` and every
`C_A ≥ 2` have the property of the lemma (`IsMeanTermConstants`); `C_m` does not depend on `c_A`
(the Core: "`C_m` depends on `L` and `G` only").  The Core's proof follows that of
`lem:activity-term` for the shifted data, whose steps A–D are unchanged, with the source
`w = B(s)X + iQ(s)ν₀` in the step E: `‖iQν₀‖₂² ≤ C' η_m² M⁴ #(Z₀)` gives the factor
`e^{C_m η_m² M⁴ #(Z₀)}`.  It rests on the same proof as `exists_isActivityTermConstants`, whose
statement is its case `ã = 0` in substance, and its numbers have that property too
(`IsMeanTermConstants` extends `IsActivityTermConstants`: the mean setting asks for the data
shifted by all the small real `μ`, so that the case `ã = 0` of `bound_mean` does not give the
property of `lem:activity-term`); the numbers enter as there. -/
theorem exists_isMeanTermConstants (c : FibrePairing F W) {γf : ℝ} (hγ : 0 < γf) (CB Cν : ℝ) :
    ∃ cA₀ Cm, 0 < cA₀ ∧ cA₀ ≤ 1 ∧ ∀ cA, 0 < cA → cA ≤ cA₀ → ∀ CA, 2 ≤ CA →
      IsMeanTermConstants.{u} c γf CB Cν cA CA Cm := by
  set ϱ := meanRate γf (8 * PolymerGrid.D7 + 1) 1 |CB|
  have hϱ : 0 ≤ ϱ :=
    meanRate_nonneg hγ.le (by have := PolymerGrid.D7_pos; positivity) zero_le_one
  refine ⟨activityThreshold γf |CB| (finrank ℝ F), 8 * Cν ^ 2 * ϱ,
    activityThreshold_pos hγ (Nat.cast_nonneg _), activityThreshold_le_one,
    fun cA hcA hcA₀ CA hCA ↦ ⟨isActivityTermConstants_of_le_activityThreshold hγ hcA hcA₀ hCA,
      by positivity, ?_⟩⟩
  intro T ι 𝔊 P E' E _ _ _ _ _ _ _ _ _ _ _ _ _ n _ g G K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup K𝔠 ηm a O
    Z₀ σ 𝒟 B 𝔠 hS _ hZ _ _ hO h𝔠
  rcases 𝓛.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · -- the domain is empty
    exact ⟨fun s l hp ↦ hp.2.elim, fun p hp ↦ hp.2.elim, fun s l hp ↦ hp.2.elim⟩
  have h0 : ∀ b, ν ((0 : T → F) b) ≤ t / 3 := fun b ↦ by
    simpa using (apply_nonneg ν _).trans (hS.isMean.re_le l₀ hl₀ b)
  have hμ : ∀ l ∈ 𝓛, ∀ b, ν (restrictBonds ℝ F (K.bondsIn Z₀) (a l).1 b) ≤ t / 3 := fun l hl b ↦ by
    rw [restrictBonds_apply]
    split_ifs
    · exact hS.isMean.re_le l hl b
    · exact h0 b
  have hS0 : IsActivitySetting K D m ν 𝓛 κ E₀ εV (4 / 3 * t) κ₁ δI M Xsup cA CA := by
    simpa using hS.isActivitySetting_shift 0 h0
  -- the norm of the fibre is comparable with `ν`
  have hν : ∀ {X : F} {R : ℝ}, ν X ≤ R → ‖X‖ ≤ |Cν| * R := fun {X R} hX ↦
    (hS.norm_le_mul X).trans ((mul_le_mul_of_nonneg_right (le_abs_self Cν) (apply_nonneg ν X)).trans
      (mul_le_mul_of_nonneg_left hX (abs_nonneg Cν)))
  have hre := fun l (hl : l ∈ 𝓛) ↦ norm_toLp_sq_le_card_mul (S₀ := K.bondsIn Z₀)
    (A := (K.bondsIn Z₀).restrict (a l).1) fun b ↦ hν (hS.isMean.re_le l hl b)
  have him := fun l (hl : l ∈ 𝓛) ↦ norm_toLp_sq_le_card_mul (S₀ := K.bondsIn Z₀)
    (A := (K.bondsIn Z₀).restrict (a l).2) fun b ↦ hν (hS.isMean.im_le l hl b)
  have h := hS0.isFactorTermBoundedOn_of_shift (r := 8 * M ^ 4 * #Z₀ * (|Cν| * ηm) ^ 2) hγ
    (abs_nonneg CB) hcA₀ (fun l hl ↦ hS.isActivitySetting_shift _ (hμ l hl))
    (by simpa using h𝔠 0 h0) (fun l hl ↦ h𝔠 _ (hμ l hl)) (hZ ▸ K.baseUnion_subset_pairUnion 𝒟 B)
    (hO.mono_consts le_rfl le_rfl (le_abs_self CB))
    (.of_forall_norm_le
      (differentiableOn_pi.2 fun b ↦ differentiableOn_pi.1 hS.isMean.differentiableOn b)
      fun l hl ↦ add_le_add (Real.le_sqrt_of_sq_le (hre l hl)) (Real.le_sqrt_of_sq_le (him l hl)))
    fun l hl ↦ (him l hl).trans
      (mul_le_mul_of_nonneg_right (hS0.isBondBounded Z₀) (sq_nonneg _))
  convert h using 3
  rw [mul_pow, sq_abs]
  ring

end CoreLean.WilsonLoop
