module

public import CoreLean.WilsonLoop.Core.ChainCutoffs
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.UnitFieldBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The bounds of the functions `θ` and `θ₁`

Core, `def:chain-fields`: the functions `θ` and `θ₁` of the source at the cut have their values in `[0, 1]`, and `a_h‖∂θ‖_∞ ≤ 1` for a large block size `M_c`, since they are indicators which are smoothed at the radius `M_c a_h/4`.

## Main statements

* `smoothedIndicator_mem_Icc`, `exists_abs_smoothedIndicator_sub_le`: the range and the differences of a smoothed indicator.
* `Label.exists_abs_chainCutoff_sub_le`: **the differences of the cut-off functions of the chain** are at most `K/(M_c a_h)` per length, with a universal constant `K`.

## References

* Core `def:chain-fields`, `lem:cut-source-size`.
-/

@[expose] public section

open Finset MeasureTheory Metric CoreLean.Lattices

open scoped Convolution NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {p : ℝ} {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))} {A : Set (Tor p)} {z : Tor p}

/-- A smoothed indicator as an integral over `ℝ⁴`. -/
theorem smoothedIndicator_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))) (A : Set (Tor p)) (z : Tor p) :
    smoothedIndicator φ A z = ∫ t : EuclideanSpace ℝ (Fin 4), φ.normed volume t * A.indicator (1 : Tor p → ℝ) (z + projT p (0 - t : EuclideanSpace ℝ (Fin 4))) := rfl

/-- **A smoothed indicator has its values in `[0, 1]`.** -/
theorem smoothedIndicator_mem_Icc (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))) (A : Set (Tor p)) (z : Tor p) : smoothedIndicator φ A z ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ : ∀ w : Tor p, 0 ≤ A.indicator (1 : Tor p → ℝ) w := fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
  have h₁ : ∀ w : Tor p, A.indicator (1 : Tor p → ℝ) w ≤ 1 := fun w ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) w
  have h₂ : ∀ t : EuclideanSpace ℝ (Fin 4), 0 ≤ φ.normed volume t := φ.nonneg_normed
  rw [smoothedIndicator_eq_integral]
  refine ⟨integral_nonneg fun t ↦ mul_nonneg (h₂ t) (h₀ (z + projT p (0 - t : EuclideanSpace ℝ (Fin 4)))), ?_⟩
  refine (integral_mono_of_nonneg (g := φ.normed volume) (Filter.Eventually.of_forall fun t ↦ mul_nonneg (h₂ t) (h₀ (z + projT p (0 - t : EuclideanSpace ℝ (Fin 4))))) φ.integrable_normed (Filter.Eventually.of_forall fun t ↦ ?_)).trans φ.integral_normed.le
  exact mul_le_of_le_one_right (h₂ t) (h₁ (z + projT p (0 - t : EuclideanSpace ℝ (Fin 4))))

/-- **The differences of a smoothed indicator** (Core, `def:chain-fields`): there is a universal constant `K` such that the indicator of a closed set, smoothed by a bump function with the radii `ρ` and `2ρ`, changes by at most `K‖v‖/ρ` under a translation by `v`, `‖v‖ ≤ ρ`. -/
theorem exists_abs_smoothedIndicator_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))), φ.rOut / φ.rIn = 2 → ∀ (p : ℝ) (A : Set (Tor p)), IsClosed A → ∀ (z : Tor p) (v : EuclideanSpace ℝ (Fin 4)), ‖v‖ ≤ φ.rIn →
    |smoothedIndicator φ A (z + projT p v) - smoothedIndicator φ A z| ≤ K * (‖v‖ / φ.rIn) := by
  -- the bump function with the radii `1` and `2`
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ : ∃ φ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)), φ₁.rIn = 1 ∧ φ₁.rOut = 2 := ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ≥0, LipschitzWith K₀ φ₁ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) φ₁.hasCompactSupport φ₁.contDiff one_ne_zero
  refine ⟨81 * K₀, mul_nonneg (by norm_num) K₀.coe_nonneg, fun φ hφ p A hA z v hv ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = φ.rIn := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := hρ ▸ φ.rIn_pos
  have hout : φ.rOut = 2 * ρ := by rw [hρ]; exact (div_eq_iff φ.rIn_pos.ne').1 hφ
  rw [← hρ] at hv ⊢
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 4) → ℝ, g = φ.normed volume := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, φ x := ⟨_, rfl⟩
  have hIpos : 0 < I := hI ▸ φ.integral_pos
  have hscale : ∀ x : EuclideanSpace ℝ (Fin 4), φ x = φ₁ (ρ⁻¹ • x) := fun x ↦ by
    rw [ContDiffBump.apply, ContDiffBump.apply, hφ, hφ₁, hφ₁', ← hρ, sub_zero, sub_zero, inv_one, one_smul, div_one]
  have hgdef : ∀ x : EuclideanSpace ℝ (Fin 4), g x = φ x / I := fun x ↦ by rw [hg, hI]; exact φ.normed_def x
  have hglip : ∀ t : EuclideanSpace ℝ (Fin 4), |g (t + v) - g t| ≤ K₀ * (‖v‖ / ρ) / I := fun t ↦ by
    have h₁ : |φ (t + v) - φ t| ≤ K₀ * (‖v‖ / ρ) := by
      have h₂ : dist (φ₁ (ρ⁻¹ • (t + v))) (φ₁ (ρ⁻¹ • t)) ≤ K₀ * dist (ρ⁻¹ • (t + v)) (ρ⁻¹ • t) := hK₀.dist_le_mul (ρ⁻¹ • (t + v)) (ρ⁻¹ • t)
      have h₃ : dist (ρ⁻¹ • (t + v)) (ρ⁻¹ • t) = ‖v‖ / ρ := by
        rw [dist_eq_norm, ← smul_sub, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ₀.le), inv_mul_eq_div]
      rw [h₃, Real.dist_eq] at h₂
      rwa [hscale (t + v), hscale t]
    rw [hgdef (t + v), hgdef t, ← sub_div, abs_div, abs_of_pos hIpos]
    exact div_le_div_of_nonneg_right h₁ hIpos.le
  -- the two integrals
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin 4) → ℝ, h = fun y : EuclideanSpace ℝ (Fin 4) ↦ A.indicator (1 : Tor p → ℝ) (z + projT p y) := ⟨_, rfl⟩
  have hhv : ∀ y : EuclideanSpace ℝ (Fin 4), h y = A.indicator (1 : Tor p → ℝ) (z + projT p y) := fun y ↦ by rw [hh]
  have hhle : ∀ y : EuclideanSpace ℝ (Fin 4), |h y| ≤ 1 := fun y ↦ by
    have h₁ : 0 ≤ A.indicator (1 : Tor p → ℝ) (z + projT p y) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (z + projT p y)
    have h₂ : A.indicator (1 : Tor p → ℝ) (z + projT p y) ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (z + projT p y)
    rw [hhv y, abs_of_nonneg h₁]
    exact h₂
  have hproj : ∀ a b : EuclideanSpace ℝ (Fin 4), projT p (a + b : EuclideanSpace ℝ (Fin 4)) = projT p a + projT p b := fun a b ↦ funext fun ν ↦ AddCircle.coe_add p (a ν) (b ν)
  have e₁ : smoothedIndicator φ A z = ∫ t : EuclideanSpace ℝ (Fin 4), g t * h (-t) := by
    rw [smoothedIndicator_eq_integral, hg, hh]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp only [zero_sub])
  have e₂ : smoothedIndicator φ A (z + projT p v) = ∫ t : EuclideanSpace ℝ (Fin 4), g (t + v) * h (-t) := by
    have e₃ : ∫ t : EuclideanSpace ℝ (Fin 4), g (t + v) * h (v - (t + v)) = ∫ t : EuclideanSpace ℝ (Fin 4), g t * h (v - t) := integral_add_right_eq_self (μ := volume) (fun t : EuclideanSpace ℝ (Fin 4) ↦ g t * h (v - t)) v
    have e₄ : ∀ t : EuclideanSpace ℝ (Fin 4), v - (t + v) = -t := fun t ↦ by abel
    simp only [e₄] at e₃
    rw [e₃, smoothedIndicator_eq_integral, hg, hh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have e₅ : z + projT p v + projT p (0 - t : EuclideanSpace ℝ (Fin 4)) = z + projT p (v - t : EuclideanSpace ℝ (Fin 4)) := by
      rw [add_assoc, ← hproj v (0 - t), zero_sub, sub_eq_add_neg]
    dsimp only
    rw [e₅]
  -- both integrands are integrable
  have hS : MeasurableSet {t : EuclideanSpace ℝ (Fin 4) | z + projT p (-t : EuclideanSpace ℝ (Fin 4)) ∈ A} :=
    (hA.preimage (continuous_const.add (continuous_projT.comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 ↦ ℝ)).comp continuous_neg)))).measurableSet
  have hind : ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ, (fun t ↦ f t * h (-t)) = {t : EuclideanSpace ℝ (Fin 4) | z + projT p (-t : EuclideanSpace ℝ (Fin 4)) ∈ A}.indicator f := fun f ↦ by
    funext t
    rw [hhv (-t)]
    by_cases ht : z + projT p (-t : EuclideanSpace ℝ (Fin 4)) ∈ A
    · rw [Set.indicator_of_mem (s := A) ht, Set.indicator_of_mem (s := {t : EuclideanSpace ℝ (Fin 4) | z + projT p (-t : EuclideanSpace ℝ (Fin 4)) ∈ A}) ht, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (s := A) ht, Set.indicator_of_notMem (s := {t : EuclideanSpace ℝ (Fin 4) | z + projT p (-t : EuclideanSpace ℝ (Fin 4)) ∈ A}) ht, mul_zero]
  have hgi : Integrable g := hg ▸ φ.integrable_normed
  have hi₁ : Integrable fun t : EuclideanSpace ℝ (Fin 4) ↦ g t * h (-t) := by rw [hind g]; exact hgi.indicator hS
  have hi₂ : Integrable fun t : EuclideanSpace ℝ (Fin 4) ↦ g (t + v) * h (-t) := by rw [hind fun t ↦ g (t + v)]; exact (hgi.comp_add_right v).indicator hS
  have e₆ : smoothedIndicator φ A (z + projT p v) - smoothedIndicator φ A z = ∫ t : EuclideanSpace ℝ (Fin 4), (g (t + v) - g t) * h (-t) := by
    rw [e₁, e₂, ← integral_sub hi₂ hi₁]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (sub_mul (g (t + v)) (g t) (h (-t))).symm)
  -- the difference vanishes outside the ball of the radius `3ρ`
  have hg₀ : ∀ t : EuclideanSpace ℝ (Fin 4), 2 * ρ ≤ ‖t‖ → g t = 0 := fun t ht ↦ by
    rw [hgdef t, φ.zero_of_le_dist (by rw [dist_zero_right, hout]; exact ht), zero_div]
  have hzero : ∀ t : EuclideanSpace ℝ (Fin 4), t ∉ closedBall (0 : EuclideanSpace ℝ (Fin 4)) (3 * ρ) → (g (t + v) - g t) * h (-t) = 0 := fun t ht ↦ by
    have h₁ : 3 * ρ < ‖t‖ := by rwa [mem_closedBall, dist_zero_right, not_le] at ht
    have h₂ : ‖t‖ ≤ ‖t + v‖ + ‖v‖ := by
      have h₃ : ‖t + v - v‖ ≤ ‖t + v‖ + ‖v‖ := norm_sub_le (t + v) v
      rwa [add_sub_cancel_right] at h₃
    rw [hg₀ t (by linarith only [h₁, hρ₀]), hg₀ (t + v) (by linarith only [h₁, h₂, hv]), sub_self, zero_mul]
  have hV₁ : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
  have hV₃ : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) (3 * ρ)) = (3 * ρ) ^ 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have h₁ : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) (3 * ρ)) = (3 * ρ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := Measure.addHaar_real_closedBall' volume 0 (by positivity)
    rwa [finrank_euclideanSpace_fin] at h₁
  have hVI : ρ ^ 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ≤ I := by
    have h₁ : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) φ.rIn) ≤ ∫ x, φ x := φ.measure_closedBall_le_integral volume
    have h₂ : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ) = ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := Measure.addHaar_real_closedBall' volume 0 hρ₀.le
    rw [finrank_euclideanSpace_fin] at h₂
    rw [← h₂, hI, hρ]
    exact h₁
  have hq : 0 ≤ K₀ * (‖v‖ / ρ) := mul_nonneg K₀.coe_nonneg (div_nonneg (norm_nonneg v) hρ₀.le)
  have hfin : ‖∫ t in closedBall (0 : EuclideanSpace ℝ (Fin 4)) (3 * ρ), (g (t + v) - g t) * h (-t)‖ ≤ K₀ * (‖v‖ / ρ) / I * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) (3 * ρ)) :=
    norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg (g (t + v) - g t)) (hhle (-t))).trans (hglip t)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Real.norm_eq_abs, ← e₆] at hfin
  refine hfin.trans ?_
  rw [hV₃, div_mul_eq_mul_div, div_le_iff₀ hIpos]
  calc K₀ * (‖v‖ / ρ) * ((3 * ρ) ^ 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) = 81 * (K₀ * (‖v‖ / ρ)) * (ρ ^ 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by ring
    _ ≤ 81 * (K₀ * (‖v‖ / ρ)) * I := mul_le_mul_of_nonneg_left hVI (mul_nonneg (by norm_num) hq)
    _ = 81 * K₀ * (‖v‖ / ρ) * I := by ring

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- A cut-off function of the chain has its values in `[0, 1]`. -/
theorem chainCutoff_mem_Icc (ℓ : Label C n) (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ) (x : Site C.size) : ℓ.chainCutoff P 𝒳 eMc m x ∈ Set.Icc (0 : ℝ) 1 :=
  smoothedIndicator_mem_Icc (cutBump C n P eMc) (Metric.cthickening (m * cutLength C n P eMc) (C.toTorus (ℓ.chainNbhd P 𝒳 2))) (C.emb x)

/-- **The differences of the cut-off functions of the chain** (Core, `def:chain-fields`, `lem:cut-source-size`): there is a universal constant `K` such that `|θ(x) - θ(z)| ≤ K|x - z|₁/(M_c a_h)`. -/
theorem exists_abs_chainCutoff_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ) (x z : Site C.size),
    |ℓ.chainCutoff P 𝒳 eMc m x - ℓ.chainCutoff P 𝒳 eMc m z| ≤ (Blocks.d1 x z : ℝ) * (K / ((C.L : ℝ) ^ eMc * (C.L : ℝ) ^ P.oldOrder n)) := by
  obtain ⟨K, hK, H⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4))), φ.rOut / φ.rIn = 2 → ∀ (p : ℝ) (A : Set (Tor p)), IsClosed A → ∀ (z : Tor p) (v : EuclideanSpace ℝ (Fin 4)), ‖v‖ ≤ φ.rIn →
    |smoothedIndicator φ A (z + projT p v) - smoothedIndicator φ A z| ≤ K * (‖v‖ / φ.rIn) := exists_abs_smoothedIndicator_sub_le
  refine ⟨8 * K + 8, by linarith only [hK], fun {C n} ℓ P 𝒳 eMc m x z ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (C.L : ℝ) ^ eMc * (C.L : ℝ) ^ P.oldOrder n := ⟨_, rfl⟩
  have hL : (0 : ℝ) < C.L := Nat.cast_pos.2 C.L_pos
  have hq₀ : 0 < q := hq ▸ mul_pos (pow_pos hL eMc) (pow_pos hL (P.oldOrder n))
  have ha : 0 < C.spacing 0 := C.spacing_pos 0
  have hlen : cutLength C n P eMc = q * C.spacing 0 := by rw [cutLength, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hstep : ∀ (ν : Fin 4) (y : Site C.size), ‖ℓ.chainCutoff P 𝒳 eMc m (y + unit C.size ν) - ℓ.chainCutoff P 𝒳 eMc m y‖ ≤ (8 * K + 8) / q := fun ν y ↦ by
    rw [Real.norm_eq_abs]
    by_cases h8 : 8 ≤ q
    · -- the step is shorter than the inner radius
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 4), v = EuclideanSpace.single ν (C.spacing 0) := ⟨_, rfl⟩
      have hvn : ‖v‖ = C.spacing 0 := by rw [hv, PiLp.norm_single, Real.norm_of_nonneg ha.le]
      have hin : (cutBump C n P eMc).rIn = q * C.spacing 0 / 8 := by rw [← hlen]; rfl
      have hrat : (cutBump C n P eMc).rOut / (cutBump C n P eMc).rIn = 2 := by
        change cutLength C n P eMc / 4 / (cutLength C n P eMc / 8) = 2
        rw [hlen]
        field_simp
        norm_num
      have hle : ‖v‖ ≤ (cutBump C n P eMc).rIn := by
        rw [hvn, hin]
        linarith only [mul_le_mul_of_nonneg_right h8 ha.le]
      have hproj : projT (ellT C.L C.mT) v = Pi.single ν ((sp C.L C.k 0 : ℝ) : AddCircle (ellT C.L C.mT)) := by
        funext σ
        change ((v σ : ℝ) : AddCircle (ellT C.L C.mT)) = _
        rw [hv, PiLp.ofLp_single]
        by_cases hσ : σ = ν
        · subst hσ
          rw [Pi.single_eq_same, Pi.single_eq_same, Scales.sp_eq_spacing (S := C.toScales) 0]
        · rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ]
          exact AddCircle.coe_zero (ellT C.L C.mT)
      have hemb : C.emb (y + unit C.size ν) = C.emb y + projT (ellT C.L C.mT) v := by
        have h₁ : C.toScales.emb ((C.toScales.cells 0 (Nat.zero_le C.k)).centre (y.cast C.toScales.cellNum_zero.symm + unit (C.toScales.cellNum 0) ν)) = C.toScales.emb ((C.toScales.cells 0 (Nat.zero_le C.k)).centre (y.cast C.toScales.cellNum_zero.symm)) + Pi.single ν ((sp C.L C.k 0 : ℝ) : AddCircle (ellT C.L C.mT)) :=
          Scales.emb_centre_add_unit (S := C.toScales) (j := 0) (Nat.zero_le C.k) (y.cast C.toScales.cellNum_zero.symm) ν
        rw [Scales.centre_cells_zero_cast_add_unit, Scales.centre_cells_zero_cast] at h₁
        rw [hproj]
        exact h₁
      have h₂ : |ℓ.chainCutoff P 𝒳 eMc m (y + unit C.size ν) - ℓ.chainCutoff P 𝒳 eMc m y| ≤ K * (‖v‖ / (cutBump C n P eMc).rIn) := by
        unfold chainCutoff
        rw [hemb]
        exact H (cutBump C n P eMc) hrat (ellT C.L C.mT) (Metric.cthickening (m * cutLength C n P eMc) (C.toTorus (ℓ.chainNbhd P 𝒳 2))) Metric.isClosed_cthickening (C.emb y) v hle
      have h₃ : K * (‖v‖ / (cutBump C n P eMc).rIn) = 8 * K / q := by
        rw [hvn, hin]
        field_simp
      rw [h₃] at h₂
      exact h₂.trans (div_le_div_of_nonneg_right (by linarith only) hq₀.le)
    · -- a short length: both values lie in `[0, 1]`
      have h₁ : ℓ.chainCutoff P 𝒳 eMc m (y + unit C.size ν) ∈ Set.Icc (0 : ℝ) 1 := chainCutoff_mem_Icc ℓ P 𝒳 eMc m (y + unit C.size ν)
      have h₂ : ℓ.chainCutoff P 𝒳 eMc m y ∈ Set.Icc (0 : ℝ) 1 := chainCutoff_mem_Icc ℓ P 𝒳 eMc m y
      have h₃ : |ℓ.chainCutoff P 𝒳 eMc m (y + unit C.size ν) - ℓ.chainCutoff P 𝒳 eMc m y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₂.2, h₁.1]⟩
      refine h₃.trans ((one_le_div hq₀).2 ?_)
      linarith only [not_le.1 h8, hK]
  rw [← hq, abs_sub_comm]
  exact norm_sub_le_d1_mul (f := ℓ.chainCutoff P 𝒳 eMc m) (K := (8 * K + 8) / q) hstep x z

end Label

end CoreLean.WilsonLoop

end
