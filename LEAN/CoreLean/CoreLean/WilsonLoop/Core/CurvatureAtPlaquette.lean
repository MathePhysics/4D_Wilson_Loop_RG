module

public import CoreLean.CurrentPlaquettes
public import CoreLean.Hessian

/-!
# The curvature at one plaquette

Facts on the curvature `F(U)(p) = a⁻² π(Im U(∂p))` at a single plaquette.

## Main statements

* `CoreLean.curv_self`: `F(U)` vanishes at a degenerate plaquette.
* `CoreLean.norm_curv_le_hs_of_isU`, `CoreLean.norm_curv_le_hs`:
  `‖F(U)(p)‖ ≤ √N |a|⁻² |U(∂p) - 1|`, if `U(∂p)` is unitary and for a gauge field.
* `CoreLean.sq_mul_norm_curv_le`: `a²‖F(U)(p)‖ ≤ √N δ` if `|U(∂p) - 1| ≤ δ (η/a)²`.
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

/-- **The curvature is bounded by the plaquette** (Core, the proof of `lem:current-plaquettes`), if
the value of `U` at this plaquette is unitary. -/
theorem norm_curv_le_hs_of_isU [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    {μ ν : Fin 4} {x : Site n} (hU : IsU (plaq U μ ν x)) :
    ‖curv a hG U μ ν x‖ ≤ ‖a‖⁻¹ ^ 2 * (Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1)) := by
  rw [curv, norm_smul, norm_inv, norm_pow, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((opNorm_le_sqrt_mul_hs _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans (hs_imW_le hU)) (Real.sqrt_nonneg _)

/-- **The curvature is bounded by the plaquette** (Core, the proof of `lem:current-plaquettes`):
`‖F(U)(p)‖ ≤ √N |a|⁻² |U(∂p) - 1|` for a gauge field.  Upstream's
`SupportCont.opNorm_curv_le` has the factor `N`. -/
theorem norm_curv_le_hs [NeZero n] [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : U.IsGaugeField) (μ ν : Fin 4) (x : Site n) :
    ‖curv a hG U μ ν x‖ ≤ ‖a‖⁻¹ ^ 2 * (Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1)) :=
  norm_curv_le_hs_of_isU a hG (hol_isU hU _)

/-- The value at the plaquette `p_{μν}(x)` lies in `G` if those on its four bonds do. -/
theorem plaq_mem_carrier_of_bonds [NeZero n] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (h₁ : U μ x ∈ G.carrier) (h₂ : U ν (x + unit n μ) ∈ G.carrier)
    (h₃ : U μ (x + unit n ν) ∈ G.carrier) (h₄ : U ν x ∈ G.carrier) :
    plaq U μ ν x ∈ G.carrier := by
  rw [plaq_eq]
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem h₁ h₂) (G.carrier.inv_mem h₃))
    (G.carrier.inv_mem h₄)

/-- **The curvature at a small plaquette** (Core, the proof of `lem:current-plaquettes`), in units
of a scale `a`: `a²‖F(U)(p)‖ ≤ √N δ` if `U(∂p) ∈ G` and `|U(∂p) - 1| ≤ δ (η/a)²`. -/
theorem sq_mul_norm_curv_le [NeZero n] [NeZero N] (hG : G.LieInput) {U : Config N n} {μ ν : Fin 4}
    {x : Site n} {η a δ : ℝ} (hη : 0 < η) (ha : 0 < a) (hU : plaq U μ ν x ∈ G.carrier)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ δ * (η / a) ^ 2) :
    a ^ 2 * ‖curv (η : ℂ) hG U μ ν x‖ ≤ Real.sqrt N * δ := by
  have h := norm_curv_le_hs_of_isU (η : ℂ) hG (G.unitary _ hU)
  rw [Complex.norm_real, Real.norm_of_nonneg hη.le] at h
  calc _ ≤ a ^ 2 * (η⁻¹ ^ 2 * (Real.sqrt N * (δ * (η / a) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg a)
        gcongr
    _ = _ := by field_simp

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
