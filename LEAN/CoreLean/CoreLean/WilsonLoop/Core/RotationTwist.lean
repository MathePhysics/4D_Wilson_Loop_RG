module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.ScaleTransformInterpolation
public import CoreLean.WilsonLoop.Core.TwistInterpolation
public import CoreLean.WilsonLoop.GaugeGroup.ExponentRadius

/-!
# The transformation of a rotation at the anchors

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `prop:lumped-rotations`(i): for a function `g` on a
set `𝒜` of points of `T^{(m)}` with values in `G^c` near `1`, the exponents `σ = (1/i) log g⁻¹` and
the `0`-form `λ_σ` of `lem:twist-interpolation` give a transformation `w = e^{iλ_σ}` of the sites
which equals `g⁻¹` at the points of `𝒜` and `1` outside the sets `S_y`, `y ∈ 𝒜`; it is a holomorphic
function of `g`, and it has its values in `G` when `g` has.

## Main definitions

* `Scales.rotationTwist S m 𝒜 v g`: the `0`-form `λ_σ` of the function `g`, for the gauges `v`.

## Main statements

* `Scales.expU_rotationTwist_apply_self`: `w = g⁻¹` on `𝒜`.
* `Scales.rotationTwist_eq_zero`: `λ_σ = 0` outside the sets `S_y`, so that `w = 1` there.
* `Scales.rotationTwist_mem_lieC`, `Scales.expU_rotationTwist_mem`: the values in `𝔤^c`, and those
  of `w` in `G`.
* `Scales.analyticAt_rotationTwist_of_analyticAt` and
  `Scales.analyticAt_expU_rotationTwist_of_analyticAt`
  give holomorphy of `λ_σ` and `w` for holomorphic anchor matrices.
* `Scales.hasTwistBoundsOn_rotationTwist`: `‖λ_σ‖ ≤ 2ν` and the differences are at most `2⁸ν` in
  the unit `a_m`.

The gauges `v` come from the condition (E2) of the pair which is transformed
(`HasLayerGauges.exists_isSmallGaugeOn_pointBall`).

## References

* Core `prop:lumped-rotations`, `lem:twist-interpolation`, `eq:anchor-rotation`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Scales

open Blocks LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The `0`-form `λ_σ` of a rotation `g` at the points of `𝒜`** (Core
`prop:lumped-rotations`(i)): the interpolation of `lem:twist-interpolation` at the scale `m` with
the gauges `v`, of the exponents `σ = (1/i) log g⁻¹`. -/
def rotationTwist (S : Scales) (m : ℕ) (𝒜 : Finset (Site S.size))
    (v : Site S.size → Site S.size → G.carrier) (g : Site S.size → GLN) : Form0 N S.size :=
  twistInterpolation (S.L ^ m) 𝒜 v (invExponent g)

variable {𝒜 : Finset (Site S.size)} {v : Site S.size → Site S.size → G.carrier}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ν r : ℝ}

/-- At the rotation `1` the `0`-form is zero. -/
@[simp]
theorem rotationTwist_one : rotationTwist S m 𝒜 v 1 = 0 := by
  rw [rotationTwist, show invExponent (1 : Site S.size → GLN) = 0 from
    funext fun y ↦ invExponent_one, map_zero]

/-- **`λ_σ` vanishes outside the sets `S_y`**, so that `w = 1` there. -/
theorem rotationTwist_eq_zero {x : Site S.size} (hx : ∀ y ∈ 𝒜, x ∉ pointBall (S.L ^ m) y) :
    rotationTwist S m 𝒜 v g x = 0 :=
  twistInterpolation_eq_zero (pow_pos S.L_pos _) _ hx

section Points

variable (hm : m ≤ S.k) (hL : 7 ≤ S.L ^ m) (h𝒜 : ∀ y ∈ 𝒜, y ∈ Set.range (S.cells m hm).centre)
include hL h𝒜

/-- **`w = g⁻¹` at the points of `𝒜`** (Core `prop:lumped-rotations`(i)). -/
theorem expU_rotationTwist_apply_self (hν : ν < 1) {y : Site S.size} (hy : y ∈ 𝒜)
    (hg : AnchorBound (g y) ν) : expU (I • rotationTwist S m 𝒜 v g y) = (g y)⁻¹ := by
  rw [rotationTwist, twistInterpolation_apply_self hm hL h𝒜 _ hy,
    expU_invExponent (hg.2.trans_lt hν)]

/-- `λ_σ` has its values in `𝔤^c` if `g` has its values in `G^c` within the radius of the
exponents. -/
theorem rotationTwist_mem_lieC (hr : G.IsExponentRadius r) (hνr : ν ≤ r)
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hgG : ∀ y ∈ 𝒜, g y ∈ G.complexified ⊔ G.carrier)
    (x : Site S.size) : rotationTwist S m 𝒜 v g x ∈ G.lieC :=
  twistInterpolation_mem_lieC hL (pow_le_dinf_of_subset_range_centre hm h𝒜)
    (fun y hy ↦ invExponent_mem_lieC hr (hgG y hy) ((hg y hy).2.trans hνr)) x

/-- `λ_σ` has its values in `𝔤` if `g` has its values in `G`. -/
theorem rotationTwist_mem_lie (hr : G.IsExponentRadius r) (hνr : ν ≤ r)
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hgG : ∀ y ∈ 𝒜, g y ∈ G.carrier)
    (x : Site S.size) : rotationTwist S m 𝒜 v g x ∈ G.lie :=
  twistInterpolation_mem_lie hL (pow_le_dinf_of_subset_range_centre hm h𝒜)
    (fun y hy ↦ invExponent_mem_lie hr (hgG y hy) ((hg y hy).2.trans hνr)) x

/-- **`w` has its values in `G` when `g` has** (Core `prop:lumped-rotations`(i)). -/
theorem expU_rotationTwist_mem (hr : G.IsExponentRadius r) (hνr : ν ≤ r)
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hgG : ∀ y ∈ 𝒜, g y ∈ G.carrier)
    (x : Site S.size) : expU (I • rotationTwist S m 𝒜 v g x) ∈ G.carrier :=
  GaugeGroup.expU_I_smul_mem (rotationTwist_mem_lie hm hL h𝒜 hr hνr hg hgG x)

/-- **The bounds of `λ_σ`** (Core, the proof of `prop:lumped-rotations`(ii)): with
`‖g(y)^{±1} - 1‖ ≤ ν ≤ 1/2` on `𝒜`, `‖λ_σ‖ ≤ 2ν`, `a_m ‖D_U λ_σ‖ ≤ 2⁸ν` and
`a_m² ‖∇_U D_U λ_σ‖ ≤ 2⁸ν` at all sites, bonds and plaquettes of `X`. -/
theorem hasTwistBoundsOn_rotationTwist {X : Finset (Site S.size)} {U : Config N S.size}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hv : ∀ y ∈ 𝒜, IsSmallGaugeOn G (S.spacing 0) U (pointBall (S.L ^ m) y) (S.spacing m) 1 (v y))
    (hν₀ : 0 ≤ ν) (hν : ν ≤ 1 / 2) (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) :
    HasTwistBoundsOn (S.spacing 0) (S.spacing m) U X Set.univ (2 * ν) (2 ^ 8 * ν)
      (rotationTwist S m 𝒜 v g) := by
  have hn : 4 * S.L ^ m ≤ S.size := (S.four_mul_pow_lt_size hm).le
  have hsep := pow_le_dinf_of_subset_range_centre hm h𝒜
  have hsp : S.spacing m = ((S.L ^ m : ℕ) : ℝ) * S.spacing 0 := by
    rw [S.spacing_eq_pow_mul m, Nat.cast_pow]
  have hσ (y) (hy : y ∈ 𝒜) : ‖invExponent g y‖ ≤ 2 * ν := norm_invExponent_le (hg y hy).2 hν
  have h2 : 0 ≤ 2 * ν := by linarith
  rw [hsp] at hv ⊢
  refine ⟨fun x _ ↦ norm_twistInterpolation_le hL hsep h2 fun y hy _ ↦ hσ y hy, fun b hb _ ↦ ?_,
    fun x _ μ κ hp ↦ ?_⟩
  · exact (norm_D0_twistInterpolation_le (S.spacing_pos 0) hL hn hsep hv (hU _ hb) h2
      fun y hy _ ↦ hσ y hy).trans (by linarith)
  · exact (norm_Dfw_D0_twistInterpolation_le (S.spacing_pos 0) hL hn hsep hv
      (fun b hb ↦ hU b (bondsIn_mono hp hb)) h2 fun y hy _ ↦ hσ y hy).trans_eq (by ring)

end Points

section Holomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t₀ : E}
  {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`λ_σ` is a holomorphic function of `g`** (Core `prop:lumped-rotations`(i)): for a family `g_t`
whose inverses at the points of `𝒜` are analytic at `t₀`, with `‖g_{t₀}^{±1} - 1‖ ≤ ν < 1` there. -/
theorem analyticAt_rotationTwist
    (hg : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (((g t y)⁻¹ : GLN) : Mat)) t₀) (hν : ν < 1)
    (h : ∀ y ∈ 𝒜, AnchorBound (g t₀ y) ν) (x : Site S.size) :
    AnalyticAt ℂ (fun t ↦ rotationTwist S m 𝒜 v (g t) x) t₀ := by
  simp only [rotationTwist, twistInterpolation_apply]
  refine Finset.analyticAt_fun_sum _ fun y hy ↦ ?_
  let T : Mat →ₗ[ℂ] Mat := (LinearMap.proj x).comp (pointTwist (S.L ^ m) (v y) y)
  exact (LinearMap.toContinuousLinearMap T).analyticAt _ |>.comp
    (analyticAt_invExponent (hg y hy) ((h y hy).2.trans_lt hν))

/-- **`w` is a holomorphic function of `g`** (Core `prop:lumped-rotations`(i)). -/
theorem analyticAt_expU_rotationTwist
    (hg : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (((g t y)⁻¹ : GLN) : Mat)) t₀) (hν : ν < 1)
    (h : ∀ y ∈ 𝒜, AnchorBound (g t₀ y) ν) (x : Site S.size) :
    AnalyticAt ℂ (fun t ↦ (expU (I • rotationTwist S m 𝒜 v (g t) x) : Mat)) t₀ := by
  simp only [expU_val]
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
    (analyticAt_rotationTwist hg hν h x).fun_const_smul

/-- The interpolated form `λ_σ` is holomorphic when the anchor matrices `g_t(y)` are holomorphic
(Core `prop:lumped-rotations`(i)). -/
theorem analyticAt_rotationTwist_of_analyticAt
    (hg : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (g t y : Mat)) t₀) (hν : ν < 1)
    (h : ∀ y ∈ 𝒜, AnchorBound (g t₀ y) ν) (x : Site S.size) :
    AnalyticAt ℂ (fun t ↦ rotationTwist S m 𝒜 v (g t) x) t₀ :=
  analyticAt_rotationTwist (fun y hy ↦ RelativeAverage.inv_analyticAt (hg y hy)) hν h x

/-- The transformation `w` is holomorphic when the anchor matrices `g_t(y)` are holomorphic
(Core `prop:lumped-rotations`(i)). -/
theorem analyticAt_expU_rotationTwist_of_analyticAt
    (hg : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (g t y : Mat)) t₀) (hν : ν < 1)
    (h : ∀ y ∈ 𝒜, AnchorBound (g t₀ y) ν) (x : Site S.size) :
    AnalyticAt ℂ (fun t ↦ (expU (I • rotationTwist S m 𝒜 v (g t) x) : Mat)) t₀ :=
  analyticAt_expU_rotationTwist (fun y hy ↦ RelativeAverage.inv_analyticAt (hg y hy)) hν h x

end Holomorphic

end CoreLean.WilsonLoop.Scales
