module

public import CoreLean.CurrentPlaquettes
public import CoreLean.Hessian

/-!
# The curvature at one plaquette

Three facts on the curvature `F(U)(p) = a⁻² π(Im U(∂p))` at a single plaquette.

## Main statements

* `CoreLean.curv_self`: `F(U)` vanishes at a degenerate plaquette.
* `CoreLean.norm_curv_le_hs`: `‖F(U)(p)‖ ≤ √N |a|⁻² |U(∂p) - 1|`.
* `CoreLean.curv_gauge_apply`: the covariance, for a gauge transformation with a value in `G` at the
  first corner.

## References

* Core, `def:current`, `eq:current-covariance`, `lem:current-plaquettes`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticeKappa LatticePaths

/-- The curvature vanishes at a degenerate plaquette. -/
theorem curv_self [NeZero n] (a : ℂ) (hG : G.LieInput) (U : Config N n) (μ : Fin 4) (x : Site n) :
    curv a hG U μ μ x = 0 := by
  ext i j
  have h := congrFun₂ (congrFun (curv_antisymm a hG U μ μ) x) i j
  rw [Matrix.neg_apply] at h
  rw [Matrix.zero_apply]
  linear_combination h / 2

/-- **The curvature is bounded by the plaquette** (Core, the proof of `lem:current-plaquettes`):
`‖F(U)(p)‖ ≤ √N |a|⁻² |U(∂p) - 1|` for a gauge field.  Upstream's
`SupportCont.opNorm_curv_le` has the factor `N`. -/
theorem norm_curv_le_hs [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : U.IsGaugeField) (μ ν : Fin 4) (x : Site n) :
    ‖curv a hG U μ ν x‖ ≤ ‖a‖⁻¹ ^ 2 * (Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1)) := by
  rw [curv, norm_smul, norm_inv, norm_pow, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((opNorm_le_sqrt_mul_hs _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans (hs_imW_le (hol_isU hU _)))
    (Real.sqrt_nonneg _)

/-- The covariance of the curvature at one plaquette: `F(U^u)(p) = Ad_{u(p₋)} F(U)(p)`, if
`u(p₋) ∈ G` (Core, `eq:current-covariance`).  Upstream's `curv_gauge_of_mem_carrier` asks for
`u(x) ∈ G` at every site. -/
theorem curv_gauge_apply [NeZero n] (a : ℂ) (hG : G.LieInput) (U : Config N n) (u : Site n → GLN)
    (μ ν : Fin 4) {x : Site n} (hu : u x ∈ G.carrier) :
    curv a hG (U.gauge u) μ ν x = Ad (u x) (curv a hG U μ ν x) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  · have : NeZero N := ⟨hN.ne'⟩
    simp only [curv, plaq_gauge, imW_conj]
    rw [← CoreLean.Ad, proj_Ad_of_mem_lieCStabilizer hG (GaugeGroup.carrier_le_lieCStabilizer hu),
      Ad_smul]

end CoreLean
