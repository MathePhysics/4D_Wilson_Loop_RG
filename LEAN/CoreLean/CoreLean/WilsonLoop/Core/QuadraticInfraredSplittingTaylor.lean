module

public import CoreLean.WilsonLoop.Core.QuadraticInfraredSplitting
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegral

/-!
# A splitting of the outer region from the Taylor expansion in the external momentum

Supplement `S-prop:bare-polarisation`, Step 3, in the outer region `|ℓ| ≥ 2|ξ|`: the integrand
`I(ℓ, ξ)` vanishes to the second order at `ξ = 0` (Step 2: `J₀ = 0`, `|Ĵ₁| ≤ C|ξ|²`, and the term
of `J₂` vanishes), a derivative in `ξ` costs one factor `|ℓ|⁻¹`, and the part of second order is a
sum of total derivatives `Σ C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` of periodic functions with `|Φ_ν| ≤ C|ℓ|^{-3}`
and `|C_{μν}| ≤ C|ξ|²`.  So, by Taylor's formula of order two in `ξ` at `0`,

`I(ℓ, ξ) = ½ D²_ξ I(ℓ, 0)(ξ, ξ) + R(ℓ, ξ)`, `|R(ℓ, ξ)| ≤ C |ξ|³ |ℓ|^{-5}`,

with the third derivative `|D³_ξ I(ℓ, η)| ≤ C |ℓ|^{-5}` on the segment `|η| ≤ |ξ| < |ℓ|/2`, and the
first term is the sum of total derivatives.  These are the data of the outer region of
`QuadraticInfraredSplitting`, with the outer exponent `t = d + 1`
(`QuadraticInfraredSplitting.ofTaylor`).

The source splits `I = I_quad + θ₁(ℓ, ξ)[b̂, Ĵ₁]` and expands `θ₁(ℓ, ξ) - θ₁(ℓ, 0)` to first order
at fixed `Ĵ₁`; the expansion of the whole integrand to second order in `ξ` gives the same bounds
(`I_quad = O(|ξ|⁴ a⁻⁶)` and `Ĵ₁ - ½ D² Ĵ₁(0)(ξ, ξ) = O(|ξ|⁴)` fall into the remainder, and the
part of second order is `θ₁(ℓ, 0)[b̂, ½ D² Ĵ₁(0)(ξ, ξ)]`), and it asks for properties of the
integrand alone, without the auxiliary `θ₁`, `𝒩_U` and `J`.

## Main definitions

* `QuadraticInfraredDivergence Q`: on the Brillouin zone off `0`, `Q(ℓ, ξ)` is a sum of partial
  derivatives `∂_μ Φ_μ(ξ, ℓ)` of potentials periodic in the direction `e_μ`, with a continuous
  partial derivative `∂_μ` off `0`, and with `‖Φ_μ(ξ, ℓ)‖ ≤ C |ξ|² |ℓ|^{1-d}`.
* `QuadraticInfraredSplitting.ofTaylor`: the splitting of an integrand with an inner bound, which
  vanishes to the second order at `ξ = 0` with a bound of its third derivative in `ξ`, and whose
  part of second order is such a sum of total derivatives.

## Main statements

* `norm_sub_taylor_le_of_notMem_cube`: off the cube `[-2|ξ|, 2|ξ|]^d`, the remainder of Taylor's
  formula of order two in `ξ` is `O(|ξ|³ |ℓ|^{-(d+1)})`.
* `QuadraticInfraredDivergence.integrableOn_potDeriv`: the partial derivatives are integrable off
  every small cube around `0`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

@[expose] public section

open Filter Set Metric Asymptotics MeasureTheory
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

open EuclideanSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Total derivatives of periodic potentials -/

/-- **A sum of total derivatives of periodic potentials of degree `d - 1`** (Supplement
`S-prop:bare-polarisation`, Step 3: "`θ₁(ℓ, 0)[β, j] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` … The
function `Φ_ν` is smooth away from `0` with `|Φ_ν| ≤ C a⁻³`", with `|C_{μν}| ≤ C|ξ|²`), in
dimension `d = n + 1`: on the Brillouin zone `[-π, π]^d` off `0`,
`Q(ℓ, ξ) = Σ_μ ∂_μ Φ_μ(ξ, ℓ)`, with

* `Φ_μ(ξ, ·)` periodic of period `2π` in the direction `e_μ`;
* `∂_μ Φ_μ(ξ, ·)` its partial derivative in the direction `e_μ` at every point of the zone
  off `0`, continuous there;
* `‖Φ_μ(ξ, ℓ)‖ ≤ C |ξ|² |ℓ|^{1-d}`.

The source's potentials `Σ_ν C_{μν}(ξ) Φ_ν(ℓ)` are the `Φ_μ(ξ, ℓ)` here.  These are the total
derivatives of the outer region of `QuadraticInfraredSplitting`, whose integral off the inner cube
is a boundary term on its faces. -/
structure QuadraticInfraredDivergence
    (Q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V) where
  /-- The constant of the bound of the potentials. -/
  const : ℝ
  const_nonneg : 0 ≤ const
  /-- The potentials `Φ_μ(ξ, ℓ)`. -/
  pot : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V
  /-- The partial derivatives `∂_μ Φ_μ(ξ, ℓ)`. -/
  potDeriv : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V
  /-- The potential `Φ_μ(ξ, ·)` is periodic in the direction `e_μ`. -/
  pot_add (μ ξ ℓ) : pot μ ξ (ℓ + (2 * π) • EuclideanSpace.single μ 1) = pot μ ξ ℓ
  /-- `∂_μ Φ_μ(ξ, ·)` is the partial derivative of `Φ_μ(ξ, ·)` on the zone off `0`. -/
  hasLineDerivAt_pot (μ ξ) : ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 →
    HasLineDerivAt ℝ (pot μ ξ) (potDeriv μ ξ ℓ) ℓ (EuclideanSpace.single μ 1)
  /-- The partial derivatives are continuous on the zone off `0`. -/
  continuousOn_potDeriv (μ ξ) : ContinuousOn (potDeriv μ ξ) (cube (Fin (n + 1)) π \ {0})
  /-- The bound of the potentials. -/
  norm_pot_le (μ ξ) : ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 →
    ‖pot μ ξ ℓ‖ ≤ const * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))
  /-- `Q` is the sum of the partial derivatives on the zone off `0`. -/
  eq_sum (ξ) : ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 → Q ℓ ξ = ∑ μ, potDeriv μ ξ ℓ

namespace QuadraticInfraredDivergence

variable {Q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V}
  (h : QuadraticInfraredDivergence Q)

/-- The partial derivatives are integrable on the zone off a cube `[-ρ, ρ]^d`, `ρ > 0`: they are
continuous on the compact set of the points of the zone at distance `≥ ρ` from `0`. -/
theorem integrableOn_potDeriv (μ : Fin (n + 1)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) {ρ : ℝ}
    (hρ : 0 < ρ) :
    IntegrableOn (h.potDeriv μ ξ) (cube (Fin (n + 1)) π \ cube (Fin (n + 1)) ρ) := by
  have hK : IsCompact (cube (Fin (n + 1)) π \ ball 0 ρ) := isCompact_cube.diff isOpen_ball
  refine (((h.continuousOn_potDeriv μ ξ).mono (sdiff_subset_sdiff_right
    (singleton_subset_iff.2 (mem_ball_self hρ)))).integrableOn_compact hK).mono_set
    (sdiff_subset_sdiff_right (ball_subset_closedBall.trans closedBall_subset_cube))

/-- The structure depends on `Q` on the zone off `0` only. -/
def congr {Q' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V}
    (hQ : ∀ ξ, ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 → Q' ℓ ξ = Q ℓ ξ) :
    QuadraticInfraredDivergence Q' :=
  { h with eq_sum := fun ξ ℓ hℓ h0 ↦ (hQ ξ ℓ hℓ h0).trans (h.eq_sum ξ ℓ hℓ h0) }

/-- **Total derivatives of scalar potentials with fixed coefficients**: a constructor of
`QuadraticInfraredDivergence` from finitely many complex potentials `φ_{ij}(ξ, ·)`, periodic in
the direction `e_i`, with partial derivatives `ψ_{ij}(ξ, ·)` continuous on the zone off `0` and
bounds `|φ_{ij}(ξ, ℓ)| ≤ c_j |ξ|² |ℓ|^{1-d}`, and vectors `S_{ij}`: if
`Q(ℓ, ξ) = Σ_i Σ_j ψ_{ij}(ξ, ℓ) S_{ij}` on the zone off `0`, then `Q` is the sum of the partial
derivatives of the potentials `Φ_i(ξ, ℓ) = Σ_j φ_{ij}(ξ, ℓ) S_{ij}`.  The source's form
`Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν` of Supplement `S-prop:bare-polarisation`, Step 3, with scalar `Φ_ν`
and matrices `C_{μν}`. -/
def ofSumSMul [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] {J : Type*} [Fintype J]
    (φ ψ : Fin (n + 1) → J → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (S : Fin (n + 1) → J → V) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hadd : ∀ i j ξ ℓ, φ i j ξ (ℓ + (2 * π) • EuclideanSpace.single i 1) = φ i j ξ ℓ)
    (hderiv : ∀ i j ξ, ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 →
      HasLineDerivAt ℝ (φ i j ξ) (ψ i j ξ ℓ) ℓ (EuclideanSpace.single i 1))
    (hcont : ∀ i j ξ, ContinuousOn (ψ i j ξ) (cube (Fin (n + 1)) π \ {0}))
    (hnorm : ∀ i j ξ, ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 →
      ‖φ i j ξ ℓ‖ ≤ c j * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ)))
    (hQ : ∀ ξ, ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 → Q ℓ ξ = ∑ i, ∑ j, ψ i j ξ ℓ • S i j) :
    QuadraticInfraredDivergence Q where
  const := ∑ i, ∑ j, c j * ‖S i j‖
  const_nonneg := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hc j) (norm_nonneg _)
  pot i ξ ℓ := ∑ j, φ i j ξ ℓ • S i j
  potDeriv i ξ ℓ := ∑ j, ψ i j ξ ℓ • S i j
  pot_add i ξ ℓ := Finset.sum_congr rfl fun j _ ↦ by rw [hadd]
  hasLineDerivAt_pot i ξ ℓ hℓ h0 :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.smul_const (hderiv i j ξ ℓ hℓ h0) (S i j)
  continuousOn_potDeriv i ξ :=
    continuousOn_finsetSum _ fun j _ ↦ (hcont i j ξ).smul continuousOn_const
  norm_pot_le i ξ ℓ hℓ h0 := by
    have h₁ : ∑ j, ‖φ i j ξ ℓ • S i j‖ ≤
        ∑ j, c j * ‖S i j‖ * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))) := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul]
      calc ‖φ i j ξ ℓ‖ * ‖S i j‖ ≤ c j * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ)) * ‖S i j‖ := by
            gcongr
            exact hnorm i j ξ ℓ hℓ h0
        _ = c j * ‖S i j‖ * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))) := by ring
    have h₂ : ∑ j, c j * ‖S i j‖ ≤ ∑ i, ∑ j, c j * ‖S i j‖ :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, c j * ‖S i j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (norm_nonneg _))
        (Finset.mem_univ i)
    rw [← Finset.sum_mul] at h₁
    calc ‖∑ j, φ i j ξ ℓ • S i j‖ ≤ ∑ j, ‖φ i j ξ ℓ • S i j‖ := norm_sum_le _ _
      _ ≤ (∑ j, c j * ‖S i j‖) * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))) := h₁
      _ ≤ (∑ i, ∑ j, c j * ‖S i j‖) * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))) := by gcongr
      _ = (∑ i, ∑ j, c j * ‖S i j‖) * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ)) := (mul_assoc _ _ _).symm
  eq_sum := hQ

end QuadraticInfraredDivergence

/-! ### The splitting from the Taylor expansion -/

section Taylor

variable [CompleteSpace V] {M : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V}

/-- **The outer remainder of Taylor's formula** (Supplement `S-prop:bare-polarisation`, Step 3,
"In the outer region"): if `M(ℓ, ·)` vanishes to the second order at `0`, is of class `C³` on the
ball `|η| < |ℓ|/2` with `‖D³_ξ M(ℓ, η)‖ ≤ C |ℓ|^{-(d+1)}` there, then off the cube `[-2|ξ|, 2|ξ|]^d`
(where `|ℓ| > 2|ξ|`),
`‖M(ℓ, ξ) - ½ D²_ξ M(ℓ, 0)(ξ, ξ)‖ ≤ C/6 |ξ|³ |ℓ|^{-(d+1)}`
(`norm_sub_taylor_two_le_of_isBigO`). -/
theorem norm_sub_taylor_le_of_notMem_cube {r C : ℝ} {ℓ ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hℓ : ℓ ∉ cube (Fin (n + 1)) (2 * ‖ξ‖)) (hξr : ‖ξ‖ ≤ r)
    (hsmooth : ∀ η : EuclideanSpace ℝ (Fin (n + 1)), 2 * ‖η‖ < ‖ℓ‖ → ‖η‖ ≤ r →
      ContDiffAt ℝ 3 (M ℓ) η)
    (hquad : M ℓ =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2)
    (hthird : ∀ η : EuclideanSpace ℝ (Fin (n + 1)), 2 * ‖η‖ < ‖ℓ‖ → ‖η‖ ≤ r →
      ‖iteratedFDeriv ℝ 3 (M ℓ) η‖ ≤ C * ‖ℓ‖ ^ (-(n + 2 : ℝ))) :
    ‖M ℓ ξ - (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (M ℓ)) 0 ξ ξ‖ ≤
      C / 6 * ‖ξ‖ ^ 3 * ‖ℓ‖ ^ (-(n + 2 : ℝ)) := by
  have hℓξ : 2 * ‖ξ‖ < ‖ℓ‖ := lt_norm_of_notMem_cube hℓ
  -- the segment `[0, ξ]` lies in the ball `|η| < |ℓ|/2` and in the ball of radius `r`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, 2 * ‖t • ξ‖ < ‖ℓ‖ ∧ ‖t • ξ‖ ≤ r := fun t ht ↦ by
    have : ‖t • ξ‖ ≤ ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact ⟨by linarith, this.trans hξr⟩
  have h := norm_sub_taylor_two_le_of_isBigO (𝕜 := ℝ) (x := 0) (h := ξ)
    (C := C * ‖ℓ‖ ^ (-(n + 2 : ℝ))) (by simpa using hquad)
    (fun t ht ↦ by simpa using hsmooth _ (hseg t ht).1 (hseg t ht).2)
    (fun t ht ↦ by simpa using hthird _ (hseg t ht).1 (hseg t ht).2)
  rw [zero_add] at h
  exact h.trans_eq (by ring)

end Taylor

namespace QuadraticInfraredSplitting

variable [CompleteSpace V] {K : Finset ℤ}
  {M : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V}

/-- **A splitting from the Taylor expansion in the external momentum** (Supplement
`S-prop:bare-polarisation`, Step 3), in dimension `d = n + 1`: for `0 < |ξ| ≤ r`, an integrand
`M(ℓ, ξ)` has a splitting with the outer exponent `t = d + 1` if

* it is integrable on the Brillouin zone and bounded on the inner cube by
  `C |ξ|^{s + 2 - d} Σ_{k ∈ K} |ℓ + kξ|^{-s}`, `s < d`, off the singular points (the inner region);
* at each `ℓ ≠ 0` of the zone, `M(ℓ, ·)` vanishes to the second order at `0`, is of class `C³` on
  the ball `|η| < |ℓ|/2`, `|η| ≤ r`, with `‖D³_ξ M(ℓ, η)‖ ≤ C |ℓ|^{-(d+1)}` there, and its part of
  second order `½ D²_ξ M(ℓ, 0)(ξ, ξ)` is a sum of total derivatives of periodic potentials
  (`QuadraticInfraredDivergence`).

The remainder of the outer region is `M(ℓ, ξ) - ½ D²_ξ M(ℓ, 0)(ξ, ξ)`, bounded by Taylor's
formula (`norm_sub_taylor_le_of_notMem_cube`). -/
def ofTaylor {r C s : ℝ} (hr : 0 < r) (hs : s < n + 1)
    (hint : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ‖ξ‖ → ‖ξ‖ ≤ r →
      IntegrableOn (M · ξ) (cube (Fin (n + 1)) π))
    (hinner : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ‖ξ‖ → ‖ξ‖ ≤ r →
      ∀ ℓ ∈ cube (Fin (n + 1)) (2 * ‖ξ‖), (∀ k ∈ K, ℓ + k • ξ ≠ 0) →
        ‖M ℓ ξ‖ ≤ C * ‖ξ‖ ^ (s + 1 - n) * ∑ k ∈ K, ‖ℓ + k • ξ‖ ^ (-s))
    (hsmooth : ∀ ℓ ∈ cube (Fin (n + 1)) π, ∀ η : EuclideanSpace ℝ (Fin (n + 1)),
      2 * ‖η‖ < ‖ℓ‖ → ‖η‖ ≤ r → ContDiffAt ℝ 3 (M ℓ) η)
    (hquad : ∀ ℓ ∈ cube (Fin (n + 1)) π, ℓ ≠ 0 → M ℓ =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2)
    (hthird : ∀ ℓ ∈ cube (Fin (n + 1)) π, ∀ η : EuclideanSpace ℝ (Fin (n + 1)),
      2 * ‖η‖ < ‖ℓ‖ → ‖η‖ ≤ r → ‖iteratedFDeriv ℝ 3 (M ℓ) η‖ ≤ C * ‖ℓ‖ ^ (-(n + 2 : ℝ)))
    (hdiv : QuadraticInfraredDivergence fun ℓ ξ ↦ (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (M ℓ)) 0 ξ ξ) :
    QuadraticInfraredSplitting K M where
  radius := r
  radius_pos := hr
  const := max C hdiv.const
  const_nonneg := hdiv.const_nonneg.trans (le_max_right _ _)
  innerExp := s
  innerExp_lt := hs
  outerExp := n + 2
  lt_outerExp := by linarith
  rem ℓ ξ := M ℓ ξ - (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (M ℓ)) 0 ξ ξ
  pot := hdiv.pot
  potDeriv := hdiv.potDeriv
  integrableOn_cube := hint
  norm_le_inner ξ hξ hξr ℓ hℓ hℓK :=
    (hinner ξ hξ hξr ℓ hℓ hℓK).trans (by gcongr; exact le_max_left _ _)
  eq_outer ξ _ _ ℓ hℓ := by
    rw [← hdiv.eq_sum ξ ℓ hℓ.1 (ne_zero_of_notMem_cube (by positivity) hℓ.2), sub_add_cancel]
  norm_rem_le ξ _ hξr ℓ hℓ := by
    refine (norm_sub_taylor_le_of_notMem_cube hℓ.2 hξr (hsmooth ℓ hℓ.1)
      (hquad ℓ hℓ.1 (ne_zero_of_notMem_cube (by positivity) hℓ.2)) (hthird ℓ hℓ.1)).trans ?_
    rw [show (n : ℝ) + 2 + 1 - n = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
    -- `C / 6 ≤ C` if `C ≥ 0`, and `C / 6 < 0 ≤ C_Φ` otherwise
    have : C / 6 ≤ max C hdiv.const := by
      rcases le_total 0 C with hC | hC
      · exact (div_le_self hC (by norm_num)).trans (le_max_left _ _)
      · exact (div_nonpos_of_nonpos_of_nonneg hC (by norm_num)).trans
          (hdiv.const_nonneg.trans (le_max_right _ _))
    gcongr
  pot_add := hdiv.pot_add
  hasLineDerivAt_pot μ ξ hξ _ ℓ hℓ hℓj := by
    obtain ⟨j, hj⟩ := hℓj
    refine hdiv.hasLineDerivAt_pot μ ξ ℓ hℓ fun h₀ ↦ ?_
    rw [h₀] at hj
    simp only [PiLp.zero_apply, abs_zero] at hj
    linarith
  integrableOn_potDeriv μ ξ hξ _ := hdiv.integrableOn_potDeriv μ ξ (by positivity)
  norm_pot_le μ ξ hξ _ ℓ hℓ hℓξ := by
    refine (hdiv.norm_pot_le μ ξ ℓ hℓ
      (norm_pos_iff.1 ((by positivity : (0 : ℝ) < 2 * ‖ξ‖).trans_le hℓξ))).trans ?_
    gcongr
    exact le_max_right _ _

end QuadraticInfraredSplitting

end CoreLean.WilsonLoop
