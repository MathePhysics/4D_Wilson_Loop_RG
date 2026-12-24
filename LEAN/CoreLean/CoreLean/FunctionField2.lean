/-
`lem:function-field` of BALABAN_CORE.tex, "the product `𝓔₁²` vanishes": "If `𝓔₁[c, c']` and `𝓔₁[c', c'']` do not vanish,
then `c'` has an end outside `Ω_{j-1}`, which is at the distance `a_{j-1}` from `y_{c'}`, and `y_{c'}` is at a distance of at
most `(3/2)a_j` from the end of `c` in `Ω_j`. Then the distance of `Ω_j` from the complement of `Ω_{j-1}` is less than
`3a_j`, which contradicts the first paragraph", in abstract form:

* `sep_contra`: in a metric space, with `Ω_j ⊆ Ω_{j-1}` such that the points within `3a_j` of `Ω_j` lie in `Ω_{j-1}`, there
  are no `e₁ ∈ Ω_j`, `y`, `e₂ ∉ Ω_{j-1}` with `dist(e₁, y) ≤ (3/2)a_j` and `dist(y, e₂) ≤ a_{j-1} ≤ a_j`;
* `entry_E1`, `entry_E0`: the entries of `𝓔₁` and `𝓔₀` from the support counts and the Lipschitz bounds;
* `E1_sq_zero`: an operator whose entries vanish unless a relation `P(c, c')` holds, with no chain `P(c, c')`, `P(c', c'')`,
  has the square zero (in the entries: `Σ_{c'}𝓔₁[c, c']𝓔₁[c', c''] = 0`).
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace FunctionField2

/-- **The separation excludes the chain.** -/
theorem sep_contra {X : Type*} [PseudoMetricSpace X] (Ωj Ωj1 : Set X) {aj aj1 : ℝ}
    (hsep : ∀ x ∈ Ωj, ∀ z, dist x z ≤ 3 * aj → z ∈ Ωj1) (haj : aj1 ≤ aj)
    {e₁ y e₂ : X} (he₁ : e₁ ∈ Ωj) (h1 : dist e₁ y ≤ 3 / 2 * aj) (h2 : dist y e₂ ≤ aj1) (he₂ : e₂ ∉ Ωj1) : False := by
  have hd : dist e₁ e₂ ≤ 3 * aj := by
    have := dist_triangle e₁ y e₂
    have h0 : 0 ≤ dist e₁ y := dist_nonneg
    linarith
  exact he₂ (hsep e₁ he₁ e₂ hd)

/-- **`𝓔₁² = 0`** from the exclusion of the chains. -/
theorem E1_sq_zero {ι R : Type*} [Fintype ι] [Semiring R] (E : ι → ι → R) (P : ι → ι → Prop)
    (hE : ∀ c c', ¬P c c' → E c c' = 0) (hchain : ∀ c c' c'', P c c' → P c' c'' → False) (c c'' : ι) :
    ∑ c', E c c' * E c' c'' = 0 := by
  refine Finset.sum_eq_zero fun c' _ => ?_
  by_cases h1 : P c c'
  · by_cases h2 : P c' c''
    · exact (hchain c c' c'' h1 h2).elim
    · rw [hE c' c'' h2, mul_zero]
  · rw [hE c c' h1, zero_mul]

/-- **The entries of `𝓔₁`**: fewer than `(a_{c'}/a₀)⁴` bonds in the support of `φ_{c'}`, each contributing at most
`C_Q(a₀/a_c)⁴C_φ‖Z‖` (the first bound of `eq:average-kernels`), give `C_QC_φ(a_{c'}/a_c)⁴‖Z‖ = C_QC_φL^{-4}‖Z‖`. -/
theorem entry_E1 {nb a0 ac acp CQ Cφ nZ L : ℝ} (ha0 : 0 < a0) (hac : 0 < ac) (hnb : nb ≤ (acp / a0) ^ 4)
    (hnb0 : 0 ≤ nb) (hCQ : 0 ≤ CQ) (hCφ : 0 ≤ Cφ) (hZ : 0 ≤ nZ) (hL : ac = L * acp) (hL0 : 0 < L) :
    nb * (CQ * (a0 / ac) ^ 4 * Cφ * nZ) ≤ CQ * Cφ * L⁻¹ ^ 4 * nZ := by
  have hX : 0 ≤ CQ * (a0 / ac) ^ 4 * Cφ * nZ := by positivity
  have h1 := mul_le_mul_of_nonneg_right hnb hX
  have hacp : 0 < acp := by
    rw [hL] at hac; exact pos_of_mul_pos_right hac hL0.le
  have e : (acp / a0) ^ 4 * (CQ * (a0 / ac) ^ 4 * Cφ * nZ) = CQ * Cφ * L⁻¹ ^ 4 * nZ := by
    rw [hL]; field_simp
  linarith

/-- **The entries of `𝓔₀`**: `(C'₃ε₀ + 192ε₀)C_φ‖Z‖` with `ε₀ = 19√NL²ε_p`. -/
theorem entry_E0 {C3 ε0 Cφ nZ sN L εp : ℝ} (he : ε0 = 19 * sN * L ^ 2 * εp) (t1 t2 : ℝ)
    (h1 : t1 ≤ C3 * ε0 * Cφ * nZ) (h2 : t2 ≤ 192 * ε0 * Cφ * nZ) :
    t1 + t2 ≤ 19 * sN * (C3 + 192) * Cφ * L ^ 2 * εp * nZ := by
  rw [he] at h1 h2
  nlinarith

end FunctionField2
end CoreLean

end
