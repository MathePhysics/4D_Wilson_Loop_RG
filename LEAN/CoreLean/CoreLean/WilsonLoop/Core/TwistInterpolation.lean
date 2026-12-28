module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.PointTwist

/-!
# A transformation with given values at points of a scale

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:twist-interpolation`: for a set `𝒜` of points
of the lattice `T^{(m)}`, about each of which the gauge field `U` has a small gauge `v_y` on the
cube `S_y` of the sites with `|x - y|_∞ ≤ a_m / 3`, the function
`λ_σ(x) = χ_y(x) Ad_{v_y(x)⁻¹ v_y(y)} σ(y)` on the sets `S_y`, and zero elsewhere, has the values
`σ(y)` at the points of `𝒜`, and its first and second covariant differences are at most
`2⁷ ‖σ(y)‖` in the unit `a_m`.

## Main definitions

* `twistInterpolation ℓ 𝒜 v`: the map `σ ↦ λ_σ`, linear over `ℂ`.

## Main statements

* `twistInterpolation_apply_self`, `twistInterpolation_eq_zero`, `twistInterpolation_mem_lieC`,
  `twistInterpolation_mem_lie`: the values.
* `norm_twistInterpolation_le`, `norm_D0_twistInterpolation_le`,
  `norm_Dfw_D0_twistInterpolation_le`: the bounds, by a number which bounds `σ` at the points whose
  balls meet the bond or the square, for `ℓ ≥ 7`.
* `Scales.twistInterpolation_bounds`: `eq:twist-interpolation`, with the constants of the Core.

## Implementation notes

The lemmas are on a torus with a set of points which have distances at least `ℓ`, and `ℓ` is `L^m`
at a scale.  The form `λ_σ` is a sum over the points of `𝒜`, of which at most one contributes at a
site, and the cut-off is defined on the whole torus and vanishes outside `S_y`.  "Wherever the
differences are defined" is the condition that the bond, or the square, lies in `X`; the second
differences include those in a repeated direction.

## References

* Core, `lem:twist-interpolation`, `eq:twist-interpolation`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The interpolation -/

/-- **The transformation with given values at the points of `𝒜`** (Core `lem:twist-interpolation`):
`λ_σ(x) = χ_y(x) Ad_{v_y(x)⁻¹ v_y(y)} σ(y)` on the set `S_y` of a point `y ∈ 𝒜`, and zero outside
these sets, as a map which is linear in `σ` over the complex numbers.  It depends on `σ` only
through the values on `𝒜` (`twistInterpolation_congr`). -/
def twistInterpolation (ℓ : ℕ) (𝒜 : Finset (Site n)) (v : Site n → Site n → G.carrier) :
    (Site n → Mat) →ₗ[ℂ] Form0 N n :=
  ∑ y ∈ 𝒜, (pointTwist ℓ (v y) y).comp (LinearMap.proj y)

section Interpolation

variable {ℓ : ℕ} {𝒜 : Finset (Site n)} {v : Site n → Site n → G.carrier}

omit [NeZero n] in
theorem twistInterpolation_apply (ℓ : ℕ) (𝒜 : Finset (Site n)) (v : Site n → Site n → G.carrier)
    (σ : Site n → Mat) (x : Site n) :
    twistInterpolation ℓ 𝒜 v σ x = ∑ y ∈ 𝒜, pointTwist ℓ (v y) y (σ y) x := by
  simp [twistInterpolation, LinearMap.sum_apply, Finset.sum_apply]

omit [NeZero n] in
/-- `λ_σ` depends only on the values of `σ` on `𝒜`. -/
theorem twistInterpolation_congr {σ σ' : Site n → Mat} (h : ∀ y ∈ 𝒜, σ y = σ' y) :
    twistInterpolation ℓ 𝒜 v σ = twistInterpolation ℓ 𝒜 v σ' :=
  funext fun x ↦ by
    simp only [twistInterpolation_apply]
    exact sum_congr rfl fun y hy ↦ by rw [h y hy]

/-- `λ_σ` vanishes outside the sets `S_y`. -/
theorem twistInterpolation_eq_zero (hℓ : 0 < ℓ) (σ : Site n → Mat) {x : Site n}
    (hx : ∀ y ∈ 𝒜, x ∉ pointBall ℓ y) : twistInterpolation ℓ 𝒜 v σ x = 0 := by
  rw [twistInterpolation_apply]
  exact sum_eq_zero fun y hy ↦ pointTwist_eq_zero hℓ _ _ (hx y hy)

omit [NeZero n] in
/-- `λ_σ` has values in `𝔤^c` if `σ` has. -/
theorem twistInterpolation_mem_lieC (hG : G.LieInput) {σ : Site n → Mat}
    (hσ : ∀ y ∈ 𝒜, σ y ∈ G.lieC) (x : Site n) : twistInterpolation ℓ 𝒜 v σ x ∈ G.lieC := by
  rw [twistInterpolation_apply]
  exact (GaugeGroup.lieCSubmodule hG).sum_mem fun y hy ↦ (GaugeGroup.lieCSubmodule hG).smul_mem _
    (GaugeGroup.Ad_mem_lieC_of_mem (G.carrier.mul_mem (G.carrier.inv_mem (v y x).2) (v y y).2)
      (hσ y hy))

omit [NeZero n] in
/-- `λ_σ` has values in `𝔤` if `σ` has. -/
theorem twistInterpolation_mem_lie (hG : G.LieInput) {σ : Site n → Mat}
    (hσ : ∀ y ∈ 𝒜, σ y ∈ G.lie) (x : Site n) : twistInterpolation ℓ 𝒜 v σ x ∈ G.lie := by
  rw [twistInterpolation_apply]
  exact hG.sum_mem _ fun y hy ↦ G.smul_mem_lie
    (GaugeGroup.Ad_mem_lie (G.carrier.mul_mem (G.carrier.inv_mem (v y x).2) (v y y).2)
      (hσ y hy)) _

/-- If the ball of one point of `𝒜` meets a set of sites and no other does, then `λ_σ` is on this
set the summand of the point. -/
theorem twistInterpolation_eq_pointTwist (hℓ : 0 < ℓ) (σ : Site n → Mat) {y : Site n} (hy : y ∈ 𝒜)
    {x : Site n} (hx : ∀ y' ∈ 𝒜, x ∈ pointBall ℓ y' → y' = y) :
    twistInterpolation ℓ 𝒜 v σ x = pointTwist ℓ (v y) y (σ y) x := by
  rw [twistInterpolation_apply]
  exact sum_eq_single_of_mem y hy fun y' hy' h ↦
    pointTwist_eq_zero hℓ _ _ fun hx' ↦ h (hx y' hy' hx')

/-- Two points of `𝒜` whose balls come within the distance two agree, if the points of `𝒜` have
distances at least `ℓ ≥ 7`. -/
theorem eq_of_mem_pointBall (hℓ : 7 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') {y y' z z' : Site n} (hy : y ∈ 𝒜)
    (hy' : y' ∈ 𝒜) (hz : z ∈ pointBall ℓ y) (hz' : z' ∈ pointBall ℓ y') (h : dinf z z' ≤ 2) :
    y' = y := by
  by_contra hne
  have h1 := h𝒜 y hy y' hy' (Ne.symm hne)
  have h2 := dinf_triangle y z y'
  have h3 := dinf_triangle z z' y'
  have h4 := dinf_comm y z
  rw [mem_pointBall] at hz hz'
  omega

/-- **The values at the points of `𝒜`**: `λ_σ(y) = σ(y)`. -/
theorem twistInterpolation_apply_self (hℓ : 7 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (σ : Site n → Mat) {y : Site n}
    (hy : y ∈ 𝒜) : twistInterpolation ℓ 𝒜 v σ y = σ y := by
  rw [twistInterpolation_eq_pointTwist (by omega) σ hy, pointTwist_self]
  exact fun y' hy' h ↦ eq_of_mem_pointBall (z := y) hℓ h𝒜 hy hy' (by simp [dinf_self]) h
    (by simp [dinf_self])

/-- On a set of sites of diameter at most two `λ_σ` is zero, or the summand of one point whose ball
meets the set. -/
theorem twistInterpolation_eq_zero_or (hℓ : 7 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (σ : Site n → Mat) {Q : Finset (Site n)}
    (hQ : ∀ z ∈ Q, ∀ z' ∈ Q, dinf z z' ≤ 2) :
    (∀ z ∈ Q, twistInterpolation ℓ 𝒜 v σ z = 0) ∨ ∃ y ∈ 𝒜, (∃ z ∈ Q, z ∈ pointBall ℓ y) ∧
      ∀ z ∈ Q, twistInterpolation ℓ 𝒜 v σ z = pointTwist ℓ (v y) y (σ y) z := by
  by_cases h : ∃ y ∈ 𝒜, ∃ z ∈ Q, z ∈ pointBall ℓ y
  · obtain ⟨y, hy, z, hz, hzy⟩ := h
    exact Or.inr ⟨y, hy, ⟨z, hz, hzy⟩, fun z' hz' ↦ twistInterpolation_eq_pointTwist (by omega) σ hy
      fun y' hy' h ↦ eq_of_mem_pointBall hℓ h𝒜 hy hy' hzy h (hQ z hz z' hz')⟩
  · push Not at h
    exact Or.inl fun z hz ↦ twistInterpolation_eq_zero (by omega) σ fun y hy ↦ h y hy z hz

/-! ### The bounds -/

variable {a : ℝ} {U : Config N n} {x : Site n} {μ ν : Fin 4}
  {σ : Site n → Matrix (Fin N) (Fin N) ℂ} {C : ℝ}

/-- **The bound of `λ_σ`**, by a number which bounds `σ` at the points whose ball contains the
site. -/
theorem norm_twistInterpolation_le (hℓ : 7 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hC : 0 ≤ C)
    (hσ : ∀ y ∈ 𝒜, x ∈ pointBall ℓ y → ‖σ y‖ ≤ C) : ‖twistInterpolation ℓ 𝒜 v σ x‖ ≤ C := by
  rcases twistInterpolation_eq_zero_or (v := v) hℓ h𝒜 σ (Q := {x}) (by simp [dinf_self]) with
    h | ⟨y, hy, ⟨z, hz, hzy⟩, h⟩
  · rwa [h x (mem_singleton_self x), norm_zero]
  · obtain rfl := mem_singleton.1 hz
    rw [h z hz, norm_pointTwist]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pointCutoff_le_one _ _ _)).trans (hσ y hy hzy)

/-- **The bound of the first differences** `D_U λ_σ` in the unit `ℓ a`, on a bond on which `U` is in
`G`, by a number which bounds `σ` at the points whose balls contain an end of the bond. -/
theorem norm_D0_twistInterpolation_le (ha : 0 < a) (hℓ : 7 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y')
    (hv : ∀ y ∈ 𝒜, IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 (v y))
    (hU : U μ x ∈ G.carrier) (hC : 0 ≤ C)
    (hσ : ∀ y ∈ 𝒜, (x ∈ pointBall ℓ y ∨ x + unit n μ ∈ pointBall ℓ y) → ‖σ y‖ ≤ C) :
    ℓ * a * ‖D0 (a : ℂ) U (twistInterpolation ℓ 𝒜 v σ) μ x‖ ≤ 27 * C := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have key : ‖Ad (U μ x) (twistInterpolation ℓ 𝒜 v σ (x + unit n μ)) -
      twistInterpolation ℓ 𝒜 v σ x‖ ≤ 27 * (ℓ : ℝ)⁻¹ * C := by
    have h1 := dinf_add_unit x μ
    rcases twistInterpolation_eq_zero_or (v := v) hℓ h𝒜 σ (Q := {x, x + unit n μ})
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, dinf_self, dinf_comm x]
          omega) with h | ⟨y, hy, ⟨z, hz, hzy⟩, h⟩
    · rw [h x (by simp), h (x + unit n μ) (by simp), BlockAverageTransports.Ad_zero, sub_zero,
        norm_zero]
      positivity
    · rw [h x (by simp), h (x + unit n μ) (by simp)]
      refine (norm_Ad_pointTwist_sub_le ha (by omega) hn (hv y hy) hU _).trans ?_
      gcongr
      refine hσ y hy ?_
      rcases mem_insert.1 hz with rfl | hz
      · exact Or.inl hzy
      · exact Or.inr (mem_singleton.1 hz ▸ hzy)
  rw [D0, Dfw, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg ha.le]
  calc _ = ℓ * ‖Ad (U μ x) (twistInterpolation ℓ 𝒜 v σ (x + unit n μ)) -
        twistInterpolation ℓ 𝒜 v σ x‖ := by field_simp
    _ ≤ ℓ * (27 * (ℓ : ℝ)⁻¹ * C) := by gcongr
    _ = 27 * C := by field_simp

/-- **The bound of the second differences** `∇_U D_U λ_σ` in the unit `ℓ a`, on a square on whose
bonds `U` is in `G`, by a number which bounds `σ` at the points whose balls meet the square. -/
theorem norm_Dfw_D0_twistInterpolation_le (ha : 0 < a) (hℓ : 7 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y')
    (hv : ∀ y ∈ 𝒜, IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 (v y))
    (hU : ∀ b ∈ bondsIn (plaqCorners x μ ν), U b.1 b.2 ∈ G.carrier) (hC : 0 ≤ C)
    (hσ : ∀ y ∈ 𝒜, (∃ z ∈ plaqCorners x μ ν, z ∈ pointBall ℓ y) → ‖σ y‖ ≤ C) :
    (ℓ * a) ^ 2 * ‖Dfw (a : ℂ) U μ (D0 (a : ℂ) U (twistInterpolation ℓ 𝒜 v σ) ν) x‖ ≤
      2 ^ 7 * C := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  set lam := twistInterpolation ℓ 𝒜 v σ with hlam
  have m0 : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have m1 : x + unit n μ ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have m2 : x + unit n ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have m3 : x + unit n μ + unit n ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have hQ : ∀ z ∈ plaqCorners x μ ν, ∀ z' ∈ plaqCorners x μ ν, dinf z z' ≤ 2 := by
    rcases eq_or_ne μ ν with rfl | hμν
    · have h1 := dinf_add_unit x μ
      have h2 := dinf_add_unit (x + unit n μ) μ
      have h3 := dinf_triangle (x + unit n μ + unit n μ) (x + unit n μ) x
      simp only [plaqCorners, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, dinf_self,
        dinf_comm x, dinf_comm (x + unit n μ) (x + unit n μ + unit n μ)]
      omega
    · exact fun z hz z' hz' ↦ (dinf_le_one_of_mem_plaqCorners hμν hz hz').trans one_le_two
  have key : ‖Ad (U μ x) (Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν)) -
      lam (x + unit n μ)) - (Ad (U ν x) (lam (x + unit n ν)) - lam x)‖ ≤
      2 ^ 7 * ((ℓ : ℝ)⁻¹) ^ 2 * C := by
    rcases twistInterpolation_eq_zero_or (v := v) hℓ h𝒜 σ hQ with h | ⟨y, hy, hzy, h⟩
    · simp only [hlam, h _ m0, h _ m1, h _ m2, h _ m3, BlockAverageTransports.Ad_zero, sub_zero,
        norm_zero]
      positivity
    · simp only [hlam, h _ m0, h _ m1, h _ m2, h _ m3]
      refine (norm_pointTwist_second_le ha (by omega) hn (hv y hy)
        (hU (μ, x) (mem_bondsIn.2 ⟨m0, m1⟩)) (hU (ν, x + unit n μ) (mem_bondsIn.2 ⟨m1, m3⟩))
        (hU (ν, x) (mem_bondsIn.2 ⟨m0, m2⟩)) _).trans ?_
      gcongr
      exact hσ y hy hzy
  have e : Dfw (a : ℂ) U μ (D0 (a : ℂ) U lam ν) x = ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) •
      (Ad (U μ x) (Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν)) -
        lam (x + unit n μ)) - (Ad (U ν x) (lam (x + unit n ν)) - lam x)) := by
    simp only [D0, Dfw, Ad_smul, ← smul_sub, smul_smul]
  rw [e, norm_smul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ha.le]
  calc _ = ℓ ^ 2 * ‖Ad (U μ x) (Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν)) -
        lam (x + unit n μ)) - (Ad (U ν x) (lam (x + unit n ν)) - lam x)‖ := by field_simp
    _ ≤ ℓ ^ 2 * (2 ^ 7 * ((ℓ : ℝ)⁻¹) ^ 2 * C) := by gcongr
    _ = 2 ^ 7 * C := by field_simp

end Interpolation

/-! ### The points of a scale -/

namespace Scales

variable {S : Scales} {m : ℕ}

/-- Distinct points of `T^{(m)}` have the distance at least `L^m`. -/
theorem pow_le_dinf_of_mem_range_centre (hm : m ≤ S.k) {y y' : Site S.size}
    (hy : y ∈ Set.range (S.cells m hm).centre) (hy' : y' ∈ Set.range (S.cells m hm).centre)
    (h : y ≠ y') : S.L ^ m ≤ dinf y y' := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨c', rfl⟩ := hy'
  rw [(S.cells m hm).dinf_centre_centre]
  refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 ↦ h ?_)
  rw [dinf_eq_zero.1 h0]

/-- **A transformation with given values at points of a scale** (Core `lem:twist-interpolation`,
`eq:twist-interpolation`).  Let `m ≥ 1`, let `U` be a gauge field on the bonds of a set `X` of
sites, and let `𝒜` be a set of points of `T^{(m)}` such that on each `S_y`, `y ∈ 𝒜`, the field `U`
has a gauge `v_y` with `U^{v_y} = e^{ia₀A_y}`, `a_m ‖A_y‖ ≤ 1` and `a_m² ‖∇_1 A_y‖ ≤ 1`.  Then, at
every site within `2 a₀` of `S_y`, `y ∈ 𝒜`,
`‖λ_σ‖ ≤ ‖σ(y)‖`, `a_m ‖D_U λ_σ‖ ≤ 2⁷ ‖σ(y)‖` and `a_m² ‖∇_U D_U λ_σ‖ ≤ 2⁷ ‖σ(y)‖`
on the bonds and the squares of `X` which begin there.  The other claims of the lemma are
`twistInterpolation_apply_self`, `twistInterpolation_eq_zero`, `twistInterpolation_mem_lieC` and
`twistInterpolation_mem_lie`. -/
theorem twistInterpolation_bounds (hm1 : 1 ≤ m) (hm : m ≤ S.k) (hL : 11 ≤ S.L)
    {X : Finset (Site S.size)} {U : Config N S.size}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) {𝒜 : Finset (Site S.size)}
    (h𝒜 : ∀ y ∈ 𝒜, y ∈ Set.range (S.cells m hm).centre)
    {v : Site S.size → Site S.size → G.carrier}
    (hv : ∀ y ∈ 𝒜, IsSmallGaugeOn G (S.spacing 0) U (pointBall (S.L ^ m) y) (S.spacing m) 1 (v y))
    (σ : Site S.size → Mat) {y x : Site S.size} (hy : y ∈ 𝒜)
    (hx : ∃ z ∈ pointBall (S.L ^ m) y, dinf x z ≤ 2) :
    ‖twistInterpolation (S.L ^ m) 𝒜 v σ x‖ ≤ ‖σ y‖ ∧
      (∀ μ, (μ, x) ∈ bondsIn X → S.spacing m *
        ‖D0 (S.spacing 0 : ℂ) U (twistInterpolation (S.L ^ m) 𝒜 v σ) μ x‖ ≤ 2 ^ 7 * ‖σ y‖) ∧
      ∀ μ ν, plaqCorners x μ ν ⊆ X → S.spacing m ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) U μ
          (D0 (S.spacing 0 : ℂ) U (twistInterpolation (S.L ^ m) 𝒜 v σ) ν) x‖ ≤
        2 ^ 7 * ‖σ y‖ := by
  have hℓ : 11 ≤ S.L ^ m := hL.trans (Nat.le_self_pow (by omega) _)
  have hodd : Odd (S.L ^ m) := S.odd_L.pow
  have hn : 4 * S.L ^ m ≤ S.size := (S.four_mul_pow_lt_size hm).le
  have hsep : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → S.L ^ m ≤ dinf y y' := fun y hy y' hy' ↦
    pow_le_dinf_of_mem_range_centre hm (h𝒜 y hy) (h𝒜 y' hy')
  have hsp : S.spacing m = ((S.L ^ m : ℕ) : ℝ) * S.spacing 0 := by
    rw [S.spacing_eq_pow_mul m, Nat.cast_pow]
  rw [hsp] at hv ⊢
  -- a site within the distance two of `x` lies in no other ball
  have key : ∀ y' ∈ 𝒜, ∀ z', dinf z' x ≤ 2 → z' ∈ pointBall (S.L ^ m) y' → ‖σ y'‖ ≤ ‖σ y‖ := by
    intro y' hy' z' hz' hzy'
    obtain ⟨z, hz, hxz⟩ := hx
    suffices h : y' = y by rw [h]
    by_contra hne
    have h1 := hsep y' hy' y hy hne
    have h2 := dinf_triangle y' z' y
    have h3 := dinf_triangle z' x y
    have h4 := dinf_triangle x z y
    have h5 := dinf_comm y' z'
    rw [mem_pointBall] at hz hzy'
    obtain ⟨r, hr⟩ := hodd
    have h6 : r = 5 := by omega
    subst h6
    omega
  have h0 : dinf x x = 0 := dinf_self x
  have h1 (μ : Fin 4) : dinf (x + unit S.size μ) x ≤ 2 := (dinf_add_unit x μ).trans one_le_two
  refine ⟨norm_twistInterpolation_le (by omega) hsep (norm_nonneg _) fun y' hy' h ↦
    key y' hy' x (by omega) h, fun μ hμ ↦ ?_, fun μ ν hμν ↦ ?_⟩
  · refine (norm_D0_twistInterpolation_le (S.spacing_pos 0) (by omega) hn hsep hv (hU _ hμ)
      (norm_nonneg (σ y)) fun y' hy' h ↦ ?_).trans (by gcongr; norm_num)
    exact h.elim (key y' hy' x (by omega)) (key y' hy' _ (h1 μ))
  · refine norm_Dfw_D0_twistInterpolation_le (S.spacing_pos 0) (by omega) hn hsep hv
      (fun b hb ↦ hU b (bondsIn_mono hμν hb)) (norm_nonneg (σ y)) fun y' hy' ⟨z, hz, h⟩ ↦
        key y' hy' z ?_ h
    have h2 := dinf_triangle (x + unit S.size μ + unit S.size ν) (x + unit S.size μ) x
    have h3 := dinf_add_unit x μ
    have h4 := dinf_add_unit (x + unit S.size μ) ν
    simp only [plaqCorners, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · omega
    · exact h1 μ
    · exact h1 ν
    · omega

end Scales

end CoreLean.WilsonLoop
