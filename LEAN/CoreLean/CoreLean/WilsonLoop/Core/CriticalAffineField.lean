module

public import CoreLean.WilsonLoop.Core.CutAffineField
public import CoreLean.WilsonLoop.Core.FluctuationField
public import CoreLean.WilsonLoop.Core.UnitFieldBounds

/-!
# The critical field with the averages of an affine field

The step "The fine field" of the proof of Core `lem:cell-energy` compares the affine field `L^F` of
constant curvature near a cell with the minimal configuration at the averages of `χL^F`. To second
order the latter is, up to a gradient, the critical field `W` with the averages of `χL^F`
(`DomainSeq.exists_fderiv_zoneHK_zoneField_eq`). This file bounds `W - L^F` in the numbers of
`eq:shift-domain`: it is exponentially small near the cell, and at most a multiple of `N |F|` on all
the domains in `Q_c`.

## Main statements

* `CoreLean.WilsonLoop.exists_criticalAffineField`: the critical field and its two bounds.
* `CoreLean.WilsonLoop.hasUnitBounds_affineField`: the bounds of `L^F` in `Q_c`.
* `CoreLean.WilsonLoop.exists_hasUnitBounds_cutAffineField`: the bounds of `χL^F`.

## References

* Core `lem:cell-energy`, the proof, "The data of the affine field" and "The fine field";
  `prop:divergence-operators` (iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks LatticePaths GaugeGroup RetainedSmallField
open Polarisation (nc)
open scoped Matrix.Norms.L2Operator

/-! ### The affine field -/

section Affine

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [NeZero n] {x₀ c x : Site n} {F : Fin 4 → Fin 4 → E}

/-- The coordinates are at most the distance. -/
private theorem abs_nc_le_of_dinf {n : ℕ} [NeZero n] {x c : Site n} {d : ℕ} (h : dinf x c ≤ d)
    (i : Fin 4) :
    |nc (x - c) i| ≤ d := by
  have := (cd_le_dinf x c i).trans h
  rw [cd] at this
  rw [Int.abs_eq_natAbs, nc, Pi.sub_apply]
  omega

/-- The differences of the affine field in the cube of half the side of the torus. -/
theorem affineField_add_unit_of_mem (h16 : 16 ≤ n)
    (hc : ∀ i, 8 * |nc (c - x₀) i| ≤ n) (hx : x ∈ siteBox c (n / 4)) (μ ν : Fin 4) :
    affineField x₀ F (μ, x + unit n ν) - affineField x₀ F (μ, x) = (2 : ℝ)⁻¹ • F ν μ := by
  refine affineField_add_unit μ ν fun i ↦ ?_
  have h₁ := (cd_le_dinf x c i).trans (mem_siteBox.1 hx)
  have h₂ := hc i
  have h₃ := cd_add_le (x i - c i) (c i - x₀ i)
  rw [sub_add_sub_cancel] at h₃
  simp only [cd] at h₁ h₃
  rw [Int.abs_eq_natAbs] at *
  simp only [nc, Pi.sub_apply] at *
  omega

end Affine

/-! ### The bounds of the affine field and of the cut field -/

/-- The number of the sites per side in units of the level `p`. -/
private theorem size_cast_eq {S : Scales} {p : ℕ} (hp : p ≤ S.mT + S.k) :
    (S.size : ℝ) = (S.L : ℝ) ^ p * S.cellNum p := by
  rw [← S.L_pow_mul_cellNum hp]; push_cast; rfl

section Bounds

variable {S : Scales} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

/-- **The affine field in the cube `Q_c`** has the bounds `N |F|`, `N = ℓ_𝕋/a_p`. -/
theorem hasUnitBounds_affineField (hp : p ≤ S.mT + S.k) (hn : 16 ≤ S.cellNum p)
    {c x₀ : Site S.size} (hc : ∀ i, 8 * |nc (c - x₀) i| ≤ S.size)
    {F : Fin 4 → Fin 4 → E} {f : ℝ} (hF : ∀ κ μ, ‖F κ μ‖ ≤ f)
    {Z : Finset (Site S.size)} (hZ : Z ⊆ siteBox c (S.size / 4)) (β : ℝ) :
    HasUnitBounds S p β Z (affineField x₀ F) (S.cellNum p * f) := by
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have h16 : 16 ≤ S.size := by
    have := S.L_pow_mul_cellNum hp
    have hL : 0 < S.L ^ p := pow_pos S.L_pos _
    nlinarith
  have hn' : (16 : ℝ) ≤ S.cellNum p := by exact_mod_cast hn
  have hd {x} (hx : x ∈ Z) (μ ν) := affineField_add_unit_of_mem (F := F) h16 hc (hZ hx) μ ν
  refine ⟨fun μ x _ ↦ ?_, fun ν μ x hx _ ↦ ?_, fun ν μ x hx x' hx' _ _ _ ↦ ?_⟩
  · rw [← mul_assoc, ← size_cast_eq hp]
    exact norm_affineField_le hF _
  · rw [hd hx, norm_smul, norm_inv, Real.norm_two]
    nlinarith [hF ν μ]
  · rw [hd hx, hd hx', sub_self, norm_zero]
    positivity

variable (E) in
/-- **The cut affine field** has the bounds `C N |F|` on every set. -/
theorem exists_hasUnitBounds_cutAffineField {β : ℝ} (hβ₁ : β ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Scales) (p : ℕ), p ≤ S.mT + S.k → 16 ≤ S.cellNum p →
      ∀ (c : Site S.size) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) (f : ℝ),
      (∀ κ, 8 * |o κ| ≤ S.size) → (∀ κ μ, ‖F κ μ‖ ≤ f) → ∀ Z : Finset (Site S.size),
        HasUnitBounds S p β Z (cutAffineField c o F) (C * (S.cellNum p * f)) := by
  obtain ⟨C, hC, H⟩ := exists_norm_cutAffineField_sub_le E
  refine ⟨1 + C, by positivity, fun S p hp hn c o F f ho hF Z ↦ ?_⟩
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hs' := size_cast_eq hp
  have hL : 0 < S.L ^ p := pow_pos S.L_pos _
  have hL' : (0 : ℝ) < (S.L : ℝ) ^ p := by exact_mod_cast hL
  have h16 : 16 ≤ S.size := by
    have := S.L_pow_mul_cellNum hp
    nlinarith
  have hn₁ : (1 : ℝ) ≤ (S.cellNum p : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.cellNum p)
  have hsz : 0 < (S.size : ℝ) := by rw [hs']; positivity
  have hsz' : (S.L : ℝ) ^ p ≤ S.size := by rw [hs']; exact le_mul_of_one_le_right hL'.le hn₁
  have hA := H S.size (even_two_mul _) h16 c o F f ho hF
  have hnf : f ≤ S.cellNum p * f := le_mul_of_one_le_left hf hn₁
  have hCf : C * f ≤ (1 + C) * (S.cellNum p * f) := by
    have : 0 ≤ S.cellNum p * f := by positivity
    linear_combination C * hnf + this
  refine ⟨fun μ x _ ↦ ?_, fun ν μ x _ _ ↦ (hA μ ν ν x).1.trans hCf,
    fun ν μ x _ x' _ _ _ hdx ↦ ?_⟩
  · have h := norm_cutAffineField_le (c := c) ho hF (μ, x)
    rw [hs'] at h
    have : 0 ≤ (S.L : ℝ) ^ p * (C * (S.cellNum p * f)) := by positivity
    linear_combination h + this
  · have hg := norm_sub_le_d1_mul (f := fun y ↦ cutAffineField c o F (μ, y + unit _ ν) -
      cutAffineField c o F (μ, y)) (K := C * f / S.size)
      (fun κ y ↦ (hA μ κ ν y).2.1.trans_eq' (by congr 1; abel)) x x'
    refine hg.trans ?_
    set w := (d1 x x' : ℝ) / (S.L : ℝ) ^ p
    have hw₀ : 0 ≤ w := by positivity
    have hw₁ : w ≤ 1 := (div_le_one hL').2 (by exact_mod_cast hdx)
    rw [show (d1 x x' : ℝ) * (C * f / S.size) = C * f * (w * ((S.L : ℝ) ^ p / S.size)) by
      simp only [w]; field_simp]
    exact mul_le_mul hCf ((mul_le_of_le_one_right hw₀ ((div_le_one hsz).2 hsz')).trans
      (Real.self_le_rpow_of_le_one hw₀ hw₁ hβ₁)) (by positivity) (by positivity)

end Bounds

/-! ### The critical field -/

variable {N : ℕ} {G : GaugeGroup N}

/-- Remove the weight on a set where it has a lower bound (Core `lem:cell-energy`,
"The fine field"). The loss is the ratio `θ` of the source and target weights. -/
private theorem IsFluctuationField.hasUnitBounds {S : Scales} {p : ℕ} {hp : p ≤ S.mT + S.k}
    {hG : G.LieInput} {A Y : Fin 4 × Site S.size → LieSpace hG} {β C₁ C₃ r f : ℝ}
    (hY : IsFluctuationField S p hp β C₁ r A Y) (hC₁ : 0 < C₁) (hC₃ : 0 ≤ C₃)
    (hf : 0 ≤ f) (hsz' : (S.L : ℝ) ^ p ≤ S.size)
    (Z : Finset (Site S.size)) (θ t : ℝ) (ω : Site S.size → ℝ)
    (hω : WalkLocal.SiteWeightOfRate ((S.L : ℝ) ^ p) r ω)
    (hM : ∀ μ x, ω x * ‖bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) x‖ ≤
      C₃ * f / S.size * t) (hZ : ∀ x ∈ Z, t ≤ θ * ω x) (hθ : 0 ≤ θ) :
    HasUnitBounds S p β Z Y (C₁ * C₃ * θ * f) := by
  have hsz : 0 < (S.size : ℝ) := Nat.cast_pos.2 (NeZero.pos _)
  set ℓ := (S.L : ℝ) ^ p
  obtain ⟨h₀, h₁, h₂⟩ := hY.bounds ω hω _ hM
  refine (HasUnitBounds.of_weight (K := C₁ * ℓ * (C₃ * f / S.size)) (by positivity) hω.pos hZ
    (fun μ x ↦ (h₀ μ x).trans_eq (by ring)) (fun ν μ x ↦ (h₁ ν μ x).trans_eq (by ring))
    fun ν μ x x' hd ↦ (h₂ ν μ x x' hd).trans_eq (by ring)).mono ?_
  rw [show C₁ * ℓ * (C₃ * f / S.size) * θ = C₁ * C₃ * θ * f * (ℓ / S.size) by ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hsz).2 hsz')

/-- A current supported outside the inner cube gains the exponential of its distance
from the centre (Core `lem:cell-energy`, "The fine field"). -/
private theorem exp_mul_norm_le_of_eq_zero_near {E : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} [NeZero m] {x c : Site m} {r ℓ M : ℝ} {v : E}
    (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ)
    (hv : ‖v‖ ≤ M ∧ ((∀ i, 8 * |nc (x - c) i| + 24 ≤ m) → v = 0)) :
    Real.exp (-(r * (dinf x c / ℓ))) * ‖v‖ ≤
      M * Real.exp (-(r * (((m : ℝ) - 24) / 8 / ℓ))) := by
  have hM := (norm_nonneg _).trans hv.1
  by_cases h : ∀ i, 8 * |nc (x - c) i| + 24 ≤ m
  · rw [hv.2 h, norm_zero, mul_zero]
    exact mul_nonneg hM (Real.exp_pos _).le
  obtain ⟨i, hi⟩ := not_forall.1 h
  have hd : (m : ℤ) ≤ 8 * (dinf x c : ℤ) + 24 := by
    have hi' := abs_nc_le_of_dinf (le_refl (dinf x c)) i
    omega
  have hdist : ((m : ℝ) - 24) / 8 ≤ dinf x c := by
    have : (m : ℝ) ≤ 8 * (dinf x c : ℝ) + 24 := by exact_mod_cast hd
    linarith
  rw [mul_comm]
  exact mul_le_mul hv.1 (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdist hℓ) hr))) (Real.exp_pos _).le hM

/-- Within distance `m / 16` of the centre, the source weight is exponentially small
relative to the site weight (Core `lem:cell-energy`, "The fine field"). -/
private theorem exp_le_mul_exp_of_mem_siteBox {m : ℕ} [NeZero m] {x c : Site m}
    {r ℓ n : ℝ} (hr : 0 ≤ r) (hℓ : 1 ≤ ℓ) (hs : (m : ℝ) = ℓ * n)
    (hx : x ∈ siteBox c (m / 16)) :
    Real.exp (-(r * (((m : ℝ) - 24) / 8 / ℓ))) ≤
      Real.exp (3 * r) * Real.exp (-(r / 16) * n) * Real.exp (-(r * (dinf x c / ℓ))) := by
  have hℓ₀ : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have h₁ : (dinf x c : ℝ) / ℓ ≤ n / 16 := by
    rw [div_le_iff₀ hℓ₀]
    have hd : (dinf x c : ℝ) ≤ m / 16 :=
      (Nat.cast_le.2 (mem_siteBox.1 hx)).trans Nat.cast_div_le
    rw [hs] at hd
    linarith
  have h₂ : n / 8 - 3 ≤ ((m : ℝ) - 24) / 8 / ℓ := by
    rw [le_div_iff₀ hℓ₀, hs]
    linarith
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linear_combination r * h₁ + r * h₂)

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The critical field with the averages of the cut affine field** (Core `lem:cell-energy`, the
proof, "The fine field"): there are numbers `K, r > 0` and `n₀`, which depend on `L`, `G` and the
Hölder exponent `β`, such that on every torus with `N = ℓ_𝕋/a_p ≥ n₀` and for every family `F` of
elements of `𝔤` with `|F| ≤ f` there is a field `W` with values in `𝔤` with the averages
`Q_p W = Q_p(χL^F)`, critical for `⟨∂W, ∂W⟩` among the fields with its averages, such that `W - L^F`
has, in the units of the level `p` and of the lattice, the numbers of `eq:shift-domain`

* at most `K N f` on every domain in `Q_c`, the cube of the side `½ ℓ_𝕋` about `c`;
* at most `K e^{-rN} f` on every domain in the cube of the side `⅛ ℓ_𝕋` about `c`.

`W` is `χL^F - Y`, `Y` the fluctuation field of `χL^F` (`exists_fluctuationField_of_le_cellNum`): it
is small near `c`, since the current of `χL^F` vanishes there. -/
theorem exists_criticalAffineField (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ K > 0, ∃ r > 0, ∃ n₀ : ℕ, ∀ S : Scales, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : ℕ) (hp : p ≤ S.mT + S.k), n₀ ≤ S.cellNum p →
      ∀ (c x₀ : Site S.size), (∀ i, 8 * |nc (c - x₀) i| ≤ S.size) →
      ∀ (F : Fin 4 → Fin 4 → LieSpace hG) (f : ℝ), (∀ κ μ, ‖F κ μ‖ ≤ f) →
      ∃ W : Fin 4 × Site S.size → LieSpace hG,
        S.levelAverage (LieSpace hG) p hp W =
          S.levelAverage (LieSpace hG) p hp (cutAffineField c (nc (c - x₀)) F) ∧
        (∀ δ, S.levelAverage (LieSpace hG) p hp δ = 0 →
          curvaturePairing (LieSpace hG) W δ = 0) ∧
        ∀ Z : Finset (Site S.size),
          (Z ⊆ siteBox c (S.size / 4) →
            xNorm (S := D.toSeqDom) hG (S.toTorus Z) p β (D.lieLift hG (W - affineField x₀ F)) ≤
              K * (S.spacing p * (S.L : ℝ) ^ p * (S.cellNum p * f))) ∧
          (Z ⊆ siteBox c (S.size / 16) →
            xNorm (S := D.toSeqDom) hG (S.toTorus Z) p β (D.lieLift hG (W - affineField x₀ F)) ≤
              K * (S.spacing p * (S.L : ℝ) ^ p * (Real.exp (-r * S.cellNum p) * f))) := by
  obtain ⟨C₁, hC₁, r, hr, n₁, H₁⟩ := exists_fluctuationField_of_le_cellNum hG L hβ hβ₁
  obtain ⟨C₂, hC₂, H₂⟩ := exists_hasUnitBounds_cutAffineField (LieSpace hG) hβ₁.le
  obtain ⟨C₃, hC₃, H₃⟩ := exists_norm_bondDivergence_bondCurvature_cutAffineField_le (LieSpace hG)
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨√N * (1 + C₂ + C₁ * C₃ * Real.exp (3 * r)), by positivity, r / 16, by positivity,
    max n₁ 16, ?_⟩
  intro S hSL e he R _ D p hp hn c x₀ hc F f hF
  subst hSL
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hn16 : 16 ≤ S.cellNum p := (le_max_right _ _).trans hn
  have hs := S.L_pow_mul_cellNum hp
  have hs' := size_cast_eq hp
  have hL : 0 < S.L ^ p := pow_pos S.L_pos _
  have h16 : 16 ≤ S.size := by nlinarith
  have hev : Even S.size := even_two_mul _
  have hLp : 2 * (S.L ^ p + 2) < S.size := by nlinarith
  have hℓ₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ p := by exact_mod_cast hL
  have hn₁ : (1 : ℝ) ≤ (S.cellNum p : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.cellNum p)
  set ℓ : ℝ := (S.L : ℝ) ^ p with hℓ
  set n : ℝ := (S.cellNum p : ℝ) with hn_def
  set A := cutAffineField c (nc (c - x₀)) F with hA
  obtain ⟨Y, hY⟩ := H₁ S rfl p hp ((le_max_left _ _).trans hn) A
  have hA₃ := H₃ S.size hev h16 c (nc (c - x₀)) F f hc hF
  have hsz' : ℓ ≤ S.size := by rw [hs']; exact le_mul_of_one_le_right (by positivity) hn₁
  have hP := hY.hasUnitBounds hC₁ hC₃ hf hsz'
  refine ⟨A - Y, by rw [map_sub, hY.average_eq_zero, sub_zero], hY.critical,
    fun Z ↦ ⟨fun hZ ↦ ?_, fun hZ ↦ ?_⟩⟩
  · have hy := hP Z 1 1 (fun _ ↦ 1) (WalkLocal.SiteWeightOfRate.one (by positivity) hr.le)
      (fun μ x ↦ by rw [one_mul, mul_one]; exact (hA₃ μ x).1) (fun _ _ ↦ by simp) zero_le_one
    have h := ((H₂ S p hp hn16 c _ F f hc hF Z).sub hy).sub
      (hasUnitBounds_affineField hp hn16 hc hF hZ β)
    refine (D.xNorm_lieLift_le hLp (by positivity) h).trans ?_
    have h₁ : C₁ * C₃ * 1 * f ≤ C₁ * C₃ * Real.exp (3 * r) * (n * f) :=
      mul_le_mul (by gcongr; exact Real.one_le_exp (by positivity))
        (le_mul_of_one_le_left hf hn₁) hf (by positivity)
    rw [mul_assoc (√(N : ℝ)) (1 + C₂ + _), mul_left_comm (1 + C₂ + _)]
    have := S.spacing_pos p
    gcongr
    linear_combination h₁
  · have hy := hP Z (Real.exp (3 * r) * Real.exp (-(r / 16) * n))
      (Real.exp (-(r * ((S.size - 24) / 8 / ℓ))))
      _ (WalkLocal.siteWeightOfRate_exp_dinf c (by positivity) hr.le)
      (fun μ x ↦ exp_mul_norm_le_of_eq_zero_near hr.le (by positivity) (hA₃ μ x))
      (fun _ hx ↦ exp_le_mul_exp_of_mem_siteBox hr.le hℓ₁ hs' (hZ hx)) (by positivity)
    have h := hy.neg.congr (B' := A - Y - affineField x₀ F) fun μ x hx ↦ by
      have : A (μ, x) = affineField x₀ F (μ, x) := cutAffineField_eq_affineField hc μ fun i ↦ by
        have := abs_nc_le_of_dinf (mem_siteBox.1 (hZ hx)) i
        omega
      rw [Pi.sub_apply, Pi.sub_apply, this, Pi.neg_apply]; abel
    refine (D.xNorm_lieLift_le hLp (by positivity) h).trans ?_
    rw [mul_assoc (√(N : ℝ)) (1 + C₂ + _)]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    have := S.spacing_pos p
    have h : 0 ≤ (1 + C₂) * (S.spacing p * ℓ * (Real.exp (-(r / 16) * n) * f)) := by positivity
    linear_combination h

end CoreLean.WilsonLoop
