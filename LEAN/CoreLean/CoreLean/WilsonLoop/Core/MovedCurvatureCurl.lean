module

public import CoreLean.WilsonLoop.Core.MovedCurvature
import CoreLean.WilsonLoop.Core.CurvatureDefectReal

/-!
# The curvature increment of a moved gauge field minus a linear curl

Let `H` be the field which moves `V`, and let `X` be a second one-form. The form
`F(e^{iaH}V) - F(V) - D_V X` is the sum of `regularIncrement a hG V H - D1 a V X` and
`smallIncrement a hG V H`. This is the shape of `K^X` in Supplement `eq:gradient-representation`,
where `H = T^X(A'_X)` and the curl is that of `A'_X`.

## Main statements

* `MovedCurvature.Bounds.curl_split` is the decomposition at a plaquette in a set, with the
  supremum bounds of both summands.
* `MovedCurvature.exists_bounds_local` supplies a finite plaquette bound on any set for use
  with the regular summand.
* `MovedCurvature.norm_transport_regularIncrement_sub_D1_le` is the transported bound of the
  regular summand along any shortest path, for a gauge field and a field bounded on the whole torus.

## Implementation notes

The transported bound concerns the regular summand only, which does not contain the plaquettes of
`V`. So it needs no smallness of the plaquettes, and the path need not stay in the set where they
are small. `MovedCurvature.Bounds` asks for some bound of the plaquettes. On a finite torus there
is one, and it does not enter the estimate.

## References

Supplement `lem:moved-curvature`, `eq:moved-curvature`, `prop:two-run-gradients`,
`eq:gradient-representation`, `eq:two-run-gradients`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Transports

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}

namespace MovedCurvature

variable {a r ρ₀ ρ₁ b β : ℝ} {S : Set (Site n)} {V : Config N n} {H X : Form1 N n}
  {μ ν : Fin 4} {x y : Site n}

namespace Bounds

variable (hG : G.LieInput) (h : Bounds G a r ρ₀ ρ₁ S V H) (ha : 0 < a) (har : a ≤ r)
  (h₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1)

include h ha har h₁

omit [NeZero n] in
/-- The regular form of Supplement `eq:moved-curvature` minus the curl of `X`, in the supremum.
Only the two differences of `X` at the plaquette enter. -/
theorem norm_regularIncrement_sub_D1_le (hx : PlaqIn S μ ν x)
    (hX : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)), r ^ 2 * ‖gradU a V X i x‖ ≤ b) :
    r ^ 2 * ‖(regularIncrement a hG V H - D1 a V X) μ ν x‖ ≤ incrementConstant N * ρ₁ + 2 * b := by
  have hk := h.norm_regularIncrement_le hG ha har h₁ hx
  have h₂ := hX (μ, ν) (by simp)
  have h₃ := hX (ν, μ) (by simp)
  simp only [Pi.sub_apply, D1_eq_gradU_sub]
  calc
    _ ≤ r ^ 2 * (‖regularIncrement a hG V H μ ν x‖ +
        (‖gradU a V X (μ, ν) x‖ + ‖gradU a V X (ν, μ) x‖)) := by
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by linarith

include h₀ in
/-- **The decomposition of the curvature increment minus a linear curl**, at the plaquettes in `S`.
This is Supplement `lem:moved-curvature` after subtracting `D_V X`, as for `K^X` in
`eq:gradient-representation`. The bound of the differences of `X` at the plaquette is assumed
here. -/
theorem curl_split (hx : PlaqIn S μ ν x)
    (hX : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)), r ^ 2 * ‖gradU a V X i x‖ ≤ b) :
    (curv a hG (expMul a H V) - curv a hG V - D1 a V X) μ ν x =
        (regularIncrement a hG V H - D1 a V X) μ ν x + smallIncrement a hG V H μ ν x ∧
      r ^ 2 * ‖(regularIncrement a hG V H - D1 a V X) μ ν x‖ ≤
        incrementConstant N * ρ₁ + 2 * b ∧
      r ^ 2 * ‖smallIncrement a hG V H μ ν x‖ ≤ incrementConstant N * ρ₀ * ρ₁ * (a / r) := by
  refine ⟨?_, h.norm_regularIncrement_sub_D1_le hG ha har h₁ hx hX,
    h.norm_smallIncrement_le_of_plaqIn hG ha har h₀ h₁ hx⟩
  simp only [Pi.sub_apply]
  rw [h.curv_sub_eq hG ha hx, add_sub_right_comm]

end Bounds

omit [NeZero N] in
/-- For the regular increment in Supplement `lem:moved-curvature`, the gauge and field hypotheses
on bonds in `S` and the gradient bound on plaquettes in `S` suffice to construct `Bounds`.
Finiteness supplies some `ρ₀`, with no guarantee that `ρ₀ ≤ 1` as needed for the small increment. -/
theorem exists_bounds_local (ha : 0 < a) (hr : 0 < r)
    (hV : ∀ i z, z ∈ S → z + unit n i ∈ S → V i z ∈ G.carrier)
    (hH : ∀ i z, z ∈ S → z + unit n i ∈ S → H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ₁)
    (hD : ∀ i j z, PlaqIn S i j z → r ^ 2 * ‖gradU a V H (i, j) z‖ ≤ ρ₁) :
    ∃ ρ₀, Bounds G a r ρ₀ ρ₁ S V H := by
  obtain ⟨c, hc⟩ := Finite.bddAbove_range fun p : Fin 4 × Fin 4 × Site n ↦
    hs ((plaq V p.1 p.2.1 p.2.2 : Matrix (Fin N) (Fin N) ℂ) - 1)
  refine ⟨c / (a / r) ^ 2, hV, hH, hD, fun i j z _ _ ↦ ?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  exact hc ⟨(i, j, z), rfl⟩

omit [NeZero N] in
/-- The whole-torus case of `exists_bounds_local` for the regular increment in Supplement
`lem:moved-curvature`. -/
theorem exists_bounds_univ (ha : 0 < a) (hr : 0 < r) (hV : ∀ i z, V i z ∈ G.carrier)
    (hH : ∀ i z, H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ₁)
    (hD : ∀ i z, r ^ 2 * ‖gradU a V H i z‖ ≤ ρ₁) :
    ∃ ρ₀, Bounds G a r ρ₀ ρ₁ Set.univ V H :=
  exists_bounds_local ha hr (fun i z _ _ ↦ hV i z) (fun i z _ _ ↦ hH i z)
    (fun i j z _ ↦ hD (i, j) z)

variable (hG : G.LieInput) (ha : 0 < a) (har : a ≤ r) (h₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1) (hβ : β ≤ 1)
  (hV : ∀ i z, V i z ∈ G.carrier) (hH : ∀ i z, H i z ∈ G.lie ∧ r * ‖H i z‖ ≤ ρ₁)
  (hD : ∀ i z, r ^ 2 * ‖gradU a V H i z‖ ≤ ρ₁)
  {γ : List (Bond n)} (hγ : IsShortest x y γ) (hd : a * Blocks.d1 x y ≤ r)
  (hΔ : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
    r ^ 2 * ‖Ad (V.hol γ) (gradU a V H i y) - gradU a V H i x‖ ≤
      ρ₁ * (a * Blocks.d1 x y / r) ^ β)

include ha har h₁ hβ hV hH hD hγ hd hΔ

/-- The transported bound of the regular form in Supplement `eq:moved-curvature` along any shortest
path, when the field and its differences are bounded on the whole torus. Nothing is assumed about
the plaquettes of `V`. -/
theorem norm_transport_regularIncrement_sub_le_of_forall :
    r ^ 2 * ‖Ad (V.hol γ) (regularIncrement a hG V H μ ν y) - regularIncrement a hG V H μ ν x‖ ≤
      incrementConstant N * ρ₁ * (a * Blocks.d1 x y / r) ^ β := by
  obtain ⟨ρ₀, h⟩ := exists_bounds_univ ha (ha.trans_le har) hV hH hD
  have hp (z : Site n) : PlaqIn Set.univ μ ν z := by simp [PlaqIn]
  exact h.norm_transport_regularIncrement_sub_le hG ha har h₁ (hp x) (hp y) hγ
    (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ _ ↦ hD _ _) hβ hd hΔ

/-- **The transported bound of the regular form minus a linear curl** (Supplement
`eq:moved-curvature`, for the Hölder part of `eq:two-run-gradients`). The path is any shortest path
in the torus with `a |x - y|₁ ≤ r`. The transported bounds of the
differences of `H` and of `X` at its endpoints are assumed here, with the same exponent. -/
theorem norm_transport_regularIncrement_sub_D1_le
    (hX : ∀ i ∈ ({(μ, ν), (ν, μ)} : Set (Fin 4 × Fin 4)),
      r ^ 2 * ‖Ad (V.hol γ) (gradU a V X i y) - gradU a V X i x‖ ≤
        b * (a * Blocks.d1 x y / r) ^ β) :
    r ^ 2 * ‖Ad (V.hol γ) ((regularIncrement a hG V H - D1 a V X) μ ν y) -
        (regularIncrement a hG V H - D1 a V X) μ ν x‖ ≤
      (incrementConstant N * ρ₁ + 2 * b) * (a * Blocks.d1 x y / r) ^ β := by
  have hk := norm_transport_regularIncrement_sub_le_of_forall hG ha har h₁ hβ hV hH hD hγ hd hΔ
  have h₂ := hX (μ, ν) (by simp)
  have h₃ := hX (ν, μ) (by simp)
  simp only [Pi.sub_apply, D1_eq_gradU_sub, Ad_sub]
  rw [sub_sub_sub_comm, sub_sub_sub_comm (Ad _ (gradU a V X (μ, ν) y))]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_right (norm_sub_le _ _) _)) (sq_nonneg r)).trans ?_
  linarith

end MovedCurvature

end CoreLean.WilsonLoop
