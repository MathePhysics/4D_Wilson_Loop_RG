module

public import CoreLean.WilsonLoop.FixedVolumeGap.TorusReflection
public import CoreLean.WilsonLoop.Proof.LatticeInvariance

/-!
# Reflection positivity of the lattice theory

[WL] `lem:lattice-reflection-positivity` for a cube with `n = 2 m` sites per side follows
from reflection positivity on rectangular tori. The reflection through `x_μ = a` fixes the
two planes at levels `0` and `m` and exchanges the open halves between them.

## Main results

* `Reflection.pullback_eq` identifies the action of `LatticeSymm.reflection` on fields
  with `TorusReflection.pullback`, including inversion of the normal bonds.
* `Reflection.onPositive_or_onPlane_iff` identifies the bonds `E₊ ∪ E₀` used for Wilson
  paths with the closed half used by `TorusReflection.DependsOnHalf`.
* `Reflection.re_action_eq` gives the splitting `A = B + B ∘ θ` of [WL] `eq:half-action`.
* `Reflection.expect_mul_conj_pullback` gives `𝔼[F · Θ F] ≥ 0` for bounded measurable
  observables of the closed half, using `torusGibbs_const` to identify the measures.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

namespace Reflection

variable (μ : Fin 4) (a : ZMod n)

/-- The level of a site measured from the plane at `a`
([WL] `sec:lattice-reflection-positivity`). -/
abbrev level (x : Site n) : ℕ := TorusReflection.level (n := fun _ ↦ n) μ a x

theorem level_add_unit_self (x : Site n) (h : level μ a x + 1 < n) :
    level μ a (x + unit n μ) = level μ a x + 1 := by
  unfold level TorusReflection.level at h ⊢
  have e : (x + unit n μ) μ - a = ((x μ - a).val + 1 : ℕ) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp [unit]; ring
  rw [e, ZMod.val_natCast_of_lt h]

/-! ### The bonds on the reflection hyperplanes and on the positive side -/

variable (m : ℕ)

/-- Bonds tangent to either fixed plane, the set `E₀` of [WL]
`sec:lattice-reflection-positivity`. -/
abbrev OnPlane (j : Fin 4 × Site n) : Prop :=
  TorusReflection.OnPlane (n := fun _ ↦ n) μ a m j.1 j.2

/-- A bond of `E₊` in [WL] `sec:lattice-reflection-positivity`. A normal bond starts
at a level below `m`, and a tangential bond lies strictly between the planes. -/
def OnPositive (j : Fin 4 × Site n) : Prop :=
  if j.1 = μ then level μ a j.2 < m else 0 < level μ a j.2 ∧ level μ a j.2 < m

omit [NeZero n] in
/-- The path condition `E₊ ∪ E₀` of [WL] `sec:lattice-reflection-positivity` is exactly
membership in the closed half of the rectangular torus. -/
theorem onPositive_or_onPlane_iff (ν : Fin 4) (x : Site n) :
    OnPositive μ a m (ν, x) ∨ OnPlane μ a m (ν, x) ↔
      TorusReflection.InHalf (n := fun _ ↦ n) μ a m ν x := by
  by_cases h : ν = μ <;>
    simp [OnPositive, OnPlane, TorusReflection.OnPlane, TorusReflection.InHalf, level, h]
  omega

variable {G : GaugeGroup N}

omit [NeZero n] in
/-- The site map of [WL] `sec:lattice-reflection-positivity` reflects coordinate `μ`
through `a`. -/
theorem site_eq_reflect (x : Site n) :
    (LatticeSymm.reflection μ a).site x = Chessboard.reflect (n := fun _ ↦ n) μ (2 * a) x := by
  funext ν
  by_cases h : ν = μ <;>
    simp [LatticeSymm.site, LatticeSymm.eps, LatticeSymm.reflection, h, sub_eq_neg_add]

omit [NeZero n] in
/-- The pullback in [WL] `lem:lattice-reflection-positivity` agrees with the torus
pullback on the cube, including the shift of the base of a reversed bond. -/
theorem pullback_eq :
    (LatticeSymm.reflection μ a).pullback (G := G) =
      TorusReflection.pullback (n := fun _ ↦ n) μ a := by
  funext V ν x
  simp only [LatticeSymm.pullback, LatticeSymm.bond, site_eq_reflect, TorusReflection.pullback]
  by_cases h : ν = μ
  · subst ν
    refine Subtype.ext ?_
    simp [LatticeSymm.reflection, GField.val, Config.val, GField.toConfig, TorusSite.unit_const]
  · simp [LatticeSymm.reflection, h]

/-- The half action of [WL] `eq:half-action` on the cube. Plaquettes in the two fixed
planes count with weight one half. -/
abbrev halfAction (V : GField G n) : ℝ :=
  TorusReflection.halfAction (n := fun _ ↦ n) μ a m V

variable {μ a m}

/-- The action is the sum of the half action and of its reflection ([WL], the proof of
`lem:lattice-reflection-positivity`). -/
theorem re_action_eq (hn : n = 2 * m) (V : GField G n) :
    (action V.toConfig).re =
      halfAction μ a m V + halfAction μ a m ((LatticeSymm.reflection μ a).pullback V) := by
  rw [← TorusField.action_eq_re_action, pullback_eq]
  exact TorusReflection.action_eq (n := fun _ ↦ n) (μ := μ) (a := a) hn V

/-! ### Reflection positivity -/

variable (μ a m) in
/-- The function `F` of the gauge field depends only on the field on the bonds of `E₊ ∪ E₀`:
it belongs to the algebra `𝒜₊` of [WL] `sec:lattice-reflection-positivity`, up to measurability and
boundedness. -/
abbrev DependsOnPositive (F : GField G n → ℂ) : Prop :=
  TorusReflection.DependsOnHalf (n := fun _ ↦ n) μ a m F

omit [NeZero n] in
theorem DependsOnPositive.const (c : ℂ) : DependsOnPositive μ a m (fun _ : GField G n ↦ c) :=
  TorusReflection.DependsOnHalf.const c

omit [NeZero n] in
theorem DependsOnPositive.add {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V + F' V :=
  TorusReflection.DependsOnHalf.add hF hF'

omit [NeZero n] in
theorem DependsOnPositive.sub {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V - F' V :=
  TorusReflection.DependsOnHalf.sub hF hF'

omit [NeZero n] in
theorem DependsOnPositive.mul {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V * F' V :=
  TorusReflection.DependsOnHalf.mul hF hF'

omit [NeZero n] in
theorem DependsOnPositive.sum {ι : Type*} (s : Finset ι) {F : ι → GField G n → ℂ}
    (hF : ∀ i ∈ s, DependsOnPositive μ a m (F i)) :
    DependsOnPositive μ a m fun V ↦ ∑ i ∈ s, F i V :=
  TorusReflection.DependsOnHalf.sum s hF

variable [CompactSpace G.carrier]

open scoped ComplexConjugate in
/-- **Reflection positivity of the lattice theory** (Osterwalder and Seiler;
[WL] `lem:lattice-reflection-positivity`).  Let `n = 2 m`, and let `θ` be the reflection
`x_μ ↦ 2a - x_μ` of the lattice with `n` sites per side.  For every bounded measurable function
`F` of the gauge field on the bonds of the closed positive half of the torus,
`𝔼[F · Θ F] ≥ 0`, where `(Θ F)(U) = conj (F(θ U))`. -/
theorem expect_mul_conj_pullback (hn : n = 2 * m) (β : ℝ) {F : GField G n → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, ‖F V‖ ≤ C)
    (hdep : DependsOnPositive μ a m F) :
    ∃ r : ℝ, 0 ≤ r ∧ expect G n β
      (fun V ↦ F V * conj (F ((LatticeSymm.reflection μ a).pullback V))) = r := by
  rw [expect_eq_integral, ← torusGibbs_const, pullback_eq]
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp
    (TorusReflection.integral_mul_conj_pullback_nonneg hn β hF hC hdep)
  exact ⟨_, hr, Complex.ext rfl hi.symm⟩

open scoped ComplexConjugate in
/-- `𝔼[Θ F]` is the complex conjugate of `𝔼[F]`
([WL] `lem:lattice-reflection-positivity`, first assertion). -/
theorem expect_conj_pullback (β : ℝ) (F : GField G n → ℂ) :
    expect G n β (fun V ↦ conj (F ((LatticeSymm.reflection μ a).pullback V))) =
      conj (expect G n β F) := by
  rw [← expect_conj]
  exact (LatticeSymm.reflection μ a).expect_comp_pullback β fun V ↦ conj (F V)

open scoped ComplexConjugate in
/-- The form `(F, F') ↦ 𝔼[F · Θ F']` is positive semidefinite on the bounded measurable
functions of the field on the bonds of the closed positive half ([WL], after
`lem:lattice-reflection-positivity`). -/
theorem expect_sum_mul_conj_pullback (hn : n = 2 * m) (β : ℝ) {ι : Type*} [Fintype ι]
    {F : ι → GField G n → ℂ} (hF : ∀ i, Measurable (F i)) {C : ℝ} (hC : ∀ i V, ‖F i V‖ ≤ C)
    (hdep : ∀ i, DependsOnPositive μ a m (F i)) (c : ι → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, c i * conj (c j) * expect G n β
      (fun V ↦ F i V * conj (F j ((LatticeSymm.reflection μ a).pullback V))) = r := by
  set θ := LatticeSymm.reflection μ a with hθ
  set Fc : GField G n → ℂ := fun V ↦ ∑ i, c i * F i V with hFc
  have hFcm : Measurable Fc :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hF i)
  have hFcC : ∀ V, ‖Fc V‖ ≤ ∑ i, ‖c i‖ * |C| := fun V ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC i V).trans (le_abs_self C)) (norm_nonneg _))
  have hFcdep : DependsOnPositive μ a m Fc :=
    DependsOnPositive.sum _ fun i _ ↦ (DependsOnPositive.const (c i)).mul (hdep i)
  obtain ⟨r, hr, hr'⟩ := expect_mul_conj_pullback hn β hFcm hFcC hFcdep
  refine ⟨r, hr, ?_⟩
  rw [← hr']
  have hterm : ∀ i j, Integrable (fun V ↦ c i * conj (c j) * (F i V * conj (F j (θ.pullback V))))
      (gibbsMeasure G n β) := fun i j ↦
    integrable_gibbsMeasure_of_bound G β
      (measurable_const.mul ((hF i).mul (Complex.continuous_conj.measurable.comp
        ((hF j).comp θ.measurableEmbedding_pullback.measurable))))
      (C := ‖c i * conj (c j)‖ * (|C| * |C|)) fun V ↦ by
        rw [norm_mul _ (_ * _), norm_mul (F i V), RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ((hC i V).trans (le_abs_self C))
          ((hC j _).trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg C)) (norm_nonneg _)
  have hexp : (fun V ↦ Fc V * conj (Fc (θ.pullback V))) =
      fun V ↦ ∑ i, ∑ j, c i * conj (c j) * (F i V * conj (F j (θ.pullback V))) := by
    funext V
    simp only [hFc, map_sum, map_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, expect_finset_sum G β _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expect_finset_sum G β _ fun j _ ↦ hterm i j]
  exact Finset.sum_congr rfl fun j _ ↦ (expect_const_mul G β _ _).symm

end Reflection

end WilsonLoop

end CoreLean
