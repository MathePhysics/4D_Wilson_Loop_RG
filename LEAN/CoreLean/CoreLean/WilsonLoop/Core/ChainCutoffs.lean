module

public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The functions `θ` and `θ₁` of the source at the cut

The source of the third field of the chain (Core `eq:cut-source`) is cut off by two functions `θ`,
`θ₁`.  By Core `def:chain-fields` they are the indicators of the neighbourhoods of `𝒲₂` of the
radii `11/2 M_c a_h` and `15/2 M_c a_h`, "smoothed at radius `M_c a_h/4` by a smooth radial
probability density", and sampled at the first ends of the bonds.  `Label.IsChainCut` has their
values: `1` up to `5M_c a_h` and `7M_c a_h`, and `0` beyond `6M_c a_h` and `8M_c a_h`.  This file
defines the functions and proves that they have these values.

## Main definitions

* `smoothedIndicator φ A`: the indicator of a subset `A` of the torus `(ℝ/pℤ)⁴`, smoothed by the
  density of a bump function `φ` on `ℝ⁴`.
* `Label.chainCutoff`: the smoothed indicator of the neighbourhood of `𝒲₂` of the radius `m M_c a_h`
  at the sites.  `θ` is that for `m = 11/2`, and `θ₁` that for `m = 15/2`.

## Main statements

* `Label.isChainCut_chainCutoff`: `θ` and `θ₁` have the values of `Label.IsChainCut`.

## Implementation notes

* The density is that of Mathlib's bump function of the inner product space `ℝ⁴`, a function of the
  Euclidean norm.  Its radii are `M_c a_h/8` and `M_c a_h/4`, so that the densities for all `h` are
  dilates of one.
* The neighbourhood is taken on the torus, of the union of the closed cells of the sites of `𝒲₂`,
  with the distance `|·|_∞`.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:cut-source`.
-/

@[expose] public section

open Finset MeasureTheory CoreLean.Lattices

open scoped Convolution

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Smoothed indicators on the torus -/

/-- **The indicator of a subset `A` of the torus `(ℝ/pℤ)⁴`, smoothed by a bump function** `φ` on
`ℝ⁴`: the convolution of the indicator, as a periodic function, with the density of `φ`, at the
point `z`. -/
def smoothedIndicator {p : ℝ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))) (A : Set (Tor p))
    (z : Tor p) : ℝ :=
  (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    fun y : EuclideanSpace ℝ (Fin 4) ↦ A.indicator (1 : Tor p → ℝ) (z + projT p y)) 0

variable {p : ℝ} {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))} {A : Set (Tor p)} {z : Tor p}

/-- The projection `ℝ⁴ → 𝕋` does not increase the distance. -/
theorem dist_add_projT_le (z : Tor p) (y : EuclideanSpace ℝ (Fin 4)) :
    dist (z + projT p y) z ≤ ‖y‖ := by
  rw [dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun ν ↦ ?_
  exact QuotientAddGroup.norm_mk_le_norm.trans (PiLp.norm_apply_le y ν)

/-- **A smoothed indicator at a point whose ball of the radius of `φ` lies in the set or misses
it** is the indicator. -/
theorem smoothedIndicator_eq_indicator
    (h : ∀ z', dist z' z < φ.rOut → (z' ∈ A ↔ z ∈ A)) :
    smoothedIndicator φ A z = A.indicator 1 z := by
  have h₀ : projT p (0 : EuclideanSpace ℝ (Fin 4)) = 0 := funext fun _ ↦ AddCircle.coe_zero p
  have key (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ Metric.ball 0 φ.rOut) :
      A.indicator (1 : Tor p → ℝ) (z + projT p y) =
        A.indicator 1 (z + projT p (0 : EuclideanSpace ℝ (Fin 4))) := by
    have h' := h _ ((dist_add_projT_le z y).trans_lt (by simpa using hy))
    rw [h₀, add_zero]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (h'.2 hz)]
      rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt h'.1 hz)]
  rw [smoothedIndicator, φ.normed_convolution_eq_right key, h₀, add_zero]

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ)

/-- The length `M_c a_h` on the torus, `h` the order of the old sequence. -/
def cutLength (C : CubeSystem) (n : ℕ) (P : OperationParams) (eMc : ℕ) : ℝ :=
  (C.L ^ eMc * C.L ^ P.oldOrder n : ℕ) * C.spacing 0

theorem cutLength_pos : 0 < cutLength C n P eMc :=
  mul_pos (Nat.cast_pos.2 (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))) (C.spacing_pos 0)

/-- The bump function of the smoothing radius `M_c a_h/4` (Core `def:chain-fields`). -/
def cutBump (C : CubeSystem) (n : ℕ) (P : OperationParams) (eMc : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) where
  rIn := cutLength C n P eMc / 8
  rOut := cutLength C n P eMc / 4
  rIn_pos := div_pos (cutLength_pos P eMc) (by norm_num)
  rIn_lt_rOut := div_lt_div_of_pos_left (cutLength_pos P eMc) (by norm_num) (by norm_num)

/-- **The cut-off functions of the chain** (Core `def:chain-fields`), as functions of the sites: the
indicator of the neighbourhood of `𝒲₂` of the radius `m M_c a_h`, smoothed at the radius
`M_c a_h/4`.  The functions of the Core are `θ`, for `m = 11/2`, and `θ₁`, for `m = 15/2`. -/
def chainCutoff (m : ℝ) (x : Site C.size) : ℝ :=
  smoothedIndicator (cutBump C n P eMc)
    (Metric.cthickening (m * cutLength C n P eMc) (C.toTorus (ℓ.chainNbhd P 𝒳 2))) (C.emb x)

variable {ℓ P 𝒳 eMc} {m : ℝ} {k : ℕ} {x : Site C.size}

/-- A cut-off function is `1` within the distance `k M_c a_h` of `𝒲₂`, `k + 1/2 ≤ m`. -/
theorem chainCutoff_eq_one (hk : (k : ℝ) + 1 / 2 ≤ m)
    (hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (k * (C.L ^ eMc * C.L ^ P.oldOrder n))) :
    ℓ.chainCutoff P 𝒳 eMc m x = 1 := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  have h₀ := cutLength_pos (C := C) (n := n) P eMc
  have hd : dist (C.emb x) (C.emb w) ≤ k * cutLength C n P eMc := by
    rw [Scales.dist_emb, cutLength, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxw) (C.spacing_pos 0).le
  have key (z) (hz : dist z (C.emb x) < cutLength C n P eMc / 4) :
      z ∈ Metric.cthickening (m * cutLength C n P eMc) (C.toTorus (ℓ.chainNbhd P 𝒳 2)) := by
    refine Metric.mem_cthickening_of_dist_le _ (C.emb w) _ _ (Scales.emb_mem_toTorus.2 hw)
      ((dist_triangle _ (C.emb x) _).trans ?_)
    nlinarith
  have hxA := key (C.emb x) (by rw [dist_self]; positivity)
  rw [chainCutoff, smoothedIndicator_eq_indicator fun z hz ↦ iff_of_true (key z hz) hxA,
    Set.indicator_of_mem hxA]
  rfl

/-- A cut-off function is `0` beyond the distance `k M_c a_h` of `𝒲₂`, `m + 1/2 ≤ k`. -/
theorem chainCutoff_eq_zero (hm : 0 ≤ m) (hk : m + 1 / 2 ≤ k)
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (k * (C.L ^ eMc * C.L ^ P.oldOrder n))) :
    ℓ.chainCutoff P 𝒳 eMc m x = 0 := by
  have h₀ := cutLength_pos (C := C) (n := n) P eMc
  have ha := C.spacing_pos 0
  have key (z) (hz : dist z (C.emb x) < cutLength C n P eMc / 4) :
      z ∉ Metric.cthickening (m * cutLength C n P eMc) (C.toTorus (ℓ.chainNbhd P 𝒳 2)) := by
    intro h
    have h' := Metric.cthickening_subset_thickening' (δ₂ := (m + 1 / 4) * cutLength C n P eMc)
      (mul_pos (by linarith) h₀) (by linarith) _ h
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.1 h'
    obtain ⟨w, hw, hyw⟩ := Scales.mem_toTorus.1 hy
    have hyw' : dist y (C.emb w) ≤ C.spacing 0 / 2 := by
      rw [dist_comm, ← Scales.eta_eq_spacing_zero]
      exact Scales.dist_emb_le_of_mem_Δ_zero hyw
    have hd : ((k * (C.L ^ eMc * C.L ^ P.oldOrder n) : ℕ) + 1 : ℝ) * C.spacing 0 ≤
        dist (C.emb x) (C.emb w) := by
      rw [Scales.dist_emb]
      refine mul_le_mul_of_nonneg_right ?_ ha.le
      have := not_le.1 fun h ↦ hx (mem_siteNbhd.2 ⟨w, hw, h⟩)
      exact_mod_cast this
    have ht := (dist_triangle4 (C.emb x) z y (C.emb w))
    rw [dist_comm (C.emb x) z] at ht
    have hkl : ((k * (C.L ^ eMc * C.L ^ P.oldOrder n) : ℕ) : ℝ) * C.spacing 0 =
        k * cutLength C n P eMc := by
      rw [cutLength]
      push_cast
      ring
    nlinarith
  have hxA := key (C.emb x) (by rw [dist_self]; positivity)
  rw [chainCutoff, smoothedIndicator_eq_indicator fun z hz ↦ iff_of_false (key z hz) hxA,
    Set.indicator_of_notMem hxA]

/-- **The functions `θ`, `θ₁` of `def:chain-fields` have the values of `Label.IsChainCut`** (Core
`def:chain-fields`: they "equal one up to `5M_c a_h`, `7M_c a_h` and vanish beyond `6M_c a_h`,
`8M_c a_h`"). -/
theorem isChainCut_chainCutoff :
    ℓ.IsChainCut P 𝒳 eMc (ℓ.chainCutoff P 𝒳 eMc (11 / 2)) (ℓ.chainCutoff P 𝒳 eMc (15 / 2)) where
  eq_one _ hx := chainCutoff_eq_one (k := 5) (by norm_num) hx
  eq_zero _ hx := chainCutoff_eq_zero (k := 6) (by norm_num) (by norm_num) hx
  eq_one' _ hx := chainCutoff_eq_one (k := 7) (by norm_num) hx
  eq_zero' _ hx := chainCutoff_eq_zero (k := 8) (by norm_num) (by norm_num) hx

end Label

end CoreLean.WilsonLoop
