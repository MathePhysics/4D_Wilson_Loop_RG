module

public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.WilsonLoop.Lattice.GField
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# A gauge in the units of a scale, as a pair at the fine spacing — `lem:background-gauge`

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) works "in the units of the fine lattice" of a step `n`:
`lem:background-gauge` writes the background in a gauge `u` as `U^u = e^{iξA}` on the bonds of a
cube, `ξ = a₀ / a_n`, with `‖A‖, ‖∇^ξ A‖, ‖J‖ ≤ x` (`eq:background-gauge`), and the proof of
`prop:new-deviation` reads the pair `(e^{iξA}, R(u) J)` as a point of the space of the step
`eq:space-of-step`.  The pairs of the Lean library (`PairOn`) are written at the physical spacing
`a₀`: `(e^{i a₀ A'}, 𝐉)`, with the sizes `a_n ‖A'‖`, `a_n² ‖∇ A'‖`, `a_n³ ‖𝐉‖` of
`IsFieldOfSize` and `def:evaluation-pairs`.  This file converts the first form into the second:
`A' = a_n⁻¹ A` and `𝐉` the current of `U^u` at `a₀`.

## Main statements

* `PairOn.ofConfig_congr`: the pair of a configuration and a form on the bonds of `X` depends only
  on their values there.
* `isFieldOfSize_inv_smul_iff`: `a_n⁻¹ A` has the size `ρ` at the scale `n` iff `A` and its
  differences at the spacing `ξ = a₀ / a_n` are bounded by `ρ`.
* `norm_current_gauge_of_mem_carrier`: the operator norm of the current is gauge invariant.
* `pow_mul_norm_current_mul_spacing`: `c³ ‖J_{cξ}(U)‖ = ‖J_ξ(U)‖` for `c > 0`.
* `PairOn.exists_scaled_gauge_data`: a gauge `U^u = e^{iξA}` with `‖A‖, ‖J_ξ‖ ≤ x` on the bonds
  and `‖∇^ξ A‖ ≤ x` on the plaquettes of `Q ⊇ X` gives the pair `(e^{i a₀ A'}, 𝐉)` on `X`, the
  transform by `u` of the pair `(U, J(U))`, with `A'`, `𝐉` in `𝔤^c` and the sizes
  `a_n ‖A'‖, a_n² ‖∇ A'‖, a_n³ ‖𝐉‖ ≤ x`.

## References

* [WL] `eq:space-of-step`, `lem:background-gauge` (`eq:background-gauge`), the proof of
  `prop:new-deviation` ("The gauge and the function").
* Core `def:current`(ii), `eq:current-covariance`, `def:evaluation-pairs`, `lem:norms`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Pairs of configurations -/

/-- The pair `(U|_X, J|_X)` of a configuration and a form depends only on their values at the
bonds of `X`. -/
theorem PairOn.ofConfig_congr {n : ℕ} [NeZero n] {X : Finset (Site n)} {U U' : Config N n}
    {J J' : Form1 N n} (hU : ∀ b ∈ bondsIn X, U b.1 b.2 = U' b.1 b.2)
    (hJ : ∀ b ∈ bondsIn X, J b.1 b.2 = J' b.1 b.2) :
    PairOn.ofConfig X U J = PairOn.ofConfig X U' J' := by
  ext b : 2
  · exact hU b.1 b.2
  · exact hJ b.1 b.2

/-! ### The change of units -/

/-- `c * ‖c⁻¹ • M‖ = ‖M‖` for a real `c > 0`. -/
theorem mul_norm_inv_smul_of_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ} (hc : 0 < c) (M : E) : c * ‖((c : ℂ))⁻¹ • M‖ = ‖M‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le,
    mul_inv_cancel_left₀ hc.ne']

/-- **The size of a field in the units of a scale** ([WL] `lem:background-gauge`, the proof of
`prop:new-deviation`: "in the units of the fine lattice"): with `ξ = a₀ / a_j`, the form
`a_j⁻¹ A` has the size `ρ` at the scale `j` on `X` (`IsFieldOfSize`, at the spacing `a₀`) iff
`‖A‖ ≤ ρ` on the bonds of `X` and the differences `‖D_{U,μ}^ξ A_ν‖ ≤ ρ` at the spacing `ξ` on
the plaquettes of `X`. -/
theorem isFieldOfSize_inv_smul_iff {S : Scales} {U : Config N S.size} {X : Finset (Site S.size)}
    {j : ℕ} {ξ ρ : ℝ} {A : Form1 N S.size} (hξ : S.spacing 0 = S.spacing j * ξ) :
    IsFieldOfSize S U X j ρ (((S.spacing j : ℝ) : ℂ)⁻¹ • A) ↔
      (∀ b ∈ bondsIn X, ‖A b.1 b.2‖ ≤ ρ) ∧
        ∀ y μ ν, plaqCorners y μ ν ⊆ X → ‖Dfw (ξ : ℂ) U μ (A ν) y‖ ≤ ρ := by
  have hc := S.spacing_pos j
  have hξC : ((S.spacing 0 : ℝ) : ℂ) = ((S.spacing j : ℝ) : ℂ) * (ξ : ℂ) := by
    exact_mod_cast hξ
  have hA (b : Fin 4 × Site S.size) :
      S.spacing j * ‖((((S.spacing j : ℝ) : ℂ))⁻¹ • A) b.1 b.2‖ = ‖A b.1 b.2‖ :=
    mul_norm_inv_smul_of_pos hc _
  have hD (y : Site S.size) (μ ν : Fin 4) :
      S.spacing j ^ 2 * ‖Dfw ((S.spacing 0 : ℝ) : ℂ) U μ
        (((((S.spacing j : ℝ) : ℂ))⁻¹ • A) ν) y‖ = ‖Dfw (ξ : ℂ) U μ (A ν) y‖ := by
    rw [hξC, Dfw_mul_spacing, Pi.smul_apply, Dfw_smul_form, smul_smul, ← mul_inv, ← sq,
      ← Complex.ofReal_pow, mul_norm_inv_smul_of_pos (pow_pos hc 2)]
  constructor
  · rintro ⟨hAle, hgrad⟩
    exact ⟨fun b hb ↦ hA b ▸ hAle b hb, fun y μ ν hy ↦ hD y μ ν ▸ hgrad y μ ν hy⟩
  · rintro ⟨hAle, hgrad⟩
    exact ⟨fun b hb ↦ (hA b).trans_le (hAle b hb), fun y μ ν hy ↦ (hD y μ ν).trans_le
      (hgrad y μ ν hy)⟩

/-! ### The current -/

section Current

variable {n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **The norm of the current is gauge invariant** (Core `eq:current-covariance`,
`lem:norms`(iii)): `‖J(U^u)(b)‖ = ‖J(U)(b)‖` in the operator norm, for a gauge transformation with
values in `G`. -/
theorem norm_current_gauge_of_mem_carrier (a : ℂ) (hG : G.LieInput) (U : Config N n)
    {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) (μ : Fin 4) (x : Site n) :
    ‖current a hG (U.gauge u) μ x‖ = ‖current a hG U μ x‖ := by
  rw [current_gauge_of_mem_carrier a hG U hu]
  exact G.opNorm_Ad (hu x) _

/-- **The current in the units of a scale** (Core `def:current`, of degree `-3` in the spacing):
`c³ ‖J_{cξ}(U)(b)‖ = ‖J_ξ(U)(b)‖` for a real `c > 0`. -/
theorem pow_mul_norm_current_mul_spacing (hG : G.LieInput) (U : Config N n) {c : ℝ} (hc : 0 < c)
    (ξ : ℂ) (μ : Fin 4) (x : Site n) :
    c ^ 3 * ‖current ((c : ℂ) * ξ) hG U μ x‖ = ‖current ξ hG U μ x‖ := by
  rw [current_mul_spacing, Pi.smul_apply, Pi.smul_apply, ← Complex.ofReal_pow,
    mul_norm_inv_smul_of_pos (pow_pos hc 3)]

end Current

/-! ### The pair of a gauge in the units of a scale -/

/-- **A gauge in the units of a scale, as a pair at the fine spacing** ([WL] `lem:background-gauge`,
`eq:background-gauge`, with the proof of `prop:new-deviation`, "The gauge and the function", and
`eq:space-of-step`).  Let `a₀ = a_n ξ` and let `u` be a gauge transformation with values in `G`
such that `U^u = e^{iξA}` on the bonds of `Q`, with `A` in `𝔤`, `‖A‖ ≤ x` and `‖J_ξ(U)‖ ≤ x` there
and `‖(∇^ξ A)_{μν}‖ ≤ x` on the plaquettes of `Q`, everything in the units of the scale `n` (`J_ξ`
the current at the spacing `ξ`).  Only the values of `A` on the bonds of `Q` enter, as in the
source, where `A` is given on the bonds of the cube.  Then on every `X ⊆ Q` the transform by `u`
of the pair `(U, J(U))` at the spacing `a₀` is a pair `(e^{i a₀ A'}, 𝐉)` with `A'`, `𝐉` in
`𝔤^c`, `a_n ‖A'‖ ≤ x` on the bonds of `X`, `a_n² ‖∇ A'‖ ≤ x` on its plaquettes and
`a_n³ ‖𝐉‖ ≤ x` on its bonds: `A' = a_n⁻¹ A` and `𝐉 = J(U^u) = Ad_u J(U)` (Core
`eq:current-covariance`). -/
theorem PairOn.exists_scaled_gauge_data {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
    (n : ℕ) (U : GField G S.size) (X Q : Finset (Site S.size))
    (u : GaugeTransform G.carrier S.size) (A : Form1 N S.size) (ξ x : ℝ)
    (hXQ : X ⊆ Q) (hξ : S.spacing 0 = S.spacing n * ξ)
    (hlie : ∀ e ∈ bondsIn Q, A e.1 e.2 ∈ G.lie)
    (hgauge : ∀ e ∈ bondsIn Q,
      (u • U).toConfig e.1 e.2 = expU (Complex.I • ((ξ : ℂ) • A e.1 e.2)) ∧
      ‖A e.1 e.2‖ ≤ x ∧ ‖current (ξ : ℂ) hG U.toConfig e.1 e.2‖ ≤ x)
    (hgrad : ∀ y μ ν, plaqCorners y μ ν ⊆ Q → ‖Dfw (ξ : ℂ) 1 μ (A ν) y‖ ≤ x) :
    ∃ A' J : Form1 N S.size,
      PairOn.ofConfig X (expMul (S.spacing 0) A' 1) J =
        GaugeTransform.map G.carrier.subtype u • PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∧
      (∀ e ∈ bondsIn X, A' e.1 e.2 ∈ G.lieC ∧ S.spacing n * ‖A' e.1 e.2‖ ≤ x) ∧
      (∀ y μ ν, plaqCorners y μ ν ⊆ X →
        S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A' ν) y‖ ≤ x) ∧
      ∀ e ∈ bondsIn X, J e.1 e.2 ∈ G.lieC ∧ S.spacing n ^ 3 * ‖J e.1 e.2‖ ≤ x := by
  have hc := S.spacing_pos n
  have hξC : ((S.spacing 0 : ℝ) : ℂ) = ((S.spacing n : ℝ) : ℂ) * (ξ : ℂ) := by
    exact_mod_cast hξ
  have hXQb := bondsIn_mono hXQ
  have hsize : IsFieldOfSize S 1 X n x (((S.spacing n : ℝ) : ℂ)⁻¹ • A) :=
    (isFieldOfSize_inv_smul_iff hξ).2 ⟨fun b hb ↦ (hgauge b (hXQb hb)).2.1,
      fun y μ ν hy ↦ hgrad y μ ν (hy.trans hXQ)⟩
  refine ⟨((S.spacing n : ℝ) : ℂ)⁻¹ • A, current (S.spacing 0) hG (u • U).toConfig, ?_,
    fun e he ↦ ⟨?_, hsize.A_le e he⟩, hsize.grad_le, fun e he ↦ ⟨?_, ?_⟩⟩
  · rw [← PairOn.ofCurrent_toConfig_smul, PairOn.ofCurrent]
    refine PairOn.ofConfig_congr (fun b hb ↦ ?_) fun _ _ ↦ rfl
    rw [(hgauge b (hXQb hb)).1, hξC, expMul_mul_spacing, smul_inv_smul₀ (by exact_mod_cast hc.ne')]
    simp only [expMul, mul_smul, Pi.one_apply, mul_one]
  · exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hlie e (hXQb he)))
  · exact GaugeGroup.lie_subset_lieC
      (current_mem_lie_of_isGField hG (by simp) (GField.isGField_toConfig _) _ _)
  · rw [GField.toConfig_smul_eq_gauge, norm_current_gauge_of_mem_carrier _ hG _ fun y ↦ (u y).2,
      hξC, pow_mul_norm_current_mul_spacing hG _ hc]
    exact (hgauge e (hXQb he)).2.2

end CoreLean.WilsonLoop
