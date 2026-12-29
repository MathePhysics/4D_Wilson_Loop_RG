module

public import CoreLean.WilsonLoop.Core.InfraredLemma
public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Asymptotics.AffinePart
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.NormAsymptotics

/-!
# The affine parts of the one-loop integrals

Supplement `S-lem:infrared` and the remark after `S-lem:angular-coefficient`: near `ξ = 0`, the
integrals of the one-loop expansion of `Ψ_F` split into a logarithmic part, carried by the
increments `I(ξ) - I(0)` of the lattice bubbles, and an affine part `a₀ + a₁ ξ`
(`Asymptotics.HasAffinePart`), up to `O(|ξ|²)`.

* **The integrals with one propagator have an affine part** (`S-lem:infrared`, last assertion:
  "An integral `∫ Ñ(ℓ, ξ)/s(ℓ) d⁴ℓ` with a single propagator and a trigonometric polynomial `Ñ`
  is `C^∞` in `ξ`"), in the form in which the expansion uses it: for a numerator of class `C²`,
  `T(ξ) = T(0) + a₁ ξ + O(|ξ|²)` with `a₁ = ∫ ∂_ξ Ñ(ℓ, 0)/s(ℓ)` (`hasAffinePart_latticeTadpole`).
  Since `s(ℓ)⁻¹` is integrable on the Brillouin zone (`integrableOn_cube_inv_Del0`), the
  first-order Taylor remainder of `Ñ(ℓ, ·)`, bounded uniformly in `ℓ`, integrates to `O(|ξ|²)`:
  no derivative under the integral sign is needed.
* **The increments of the lattice bubbles** (`S-lem:infrared`): `I(ξ) - I(0) = O(|ξ|)`
  (`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`), and two numerators
  with the same quadratic part have increments which agree up to `O(|ξ|²)`
  (`IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`): the logarithm is fixed by the
  quadratic part ("The logarithm in `Ψ_F` is therefore fixed by the continuum vertices").

## Main statements

* `integrableOn_cube_inv_Del0`: `s(ℓ)⁻¹` is integrable on `[-π, π]^4`.
* `hasAffinePart_latticeTadpole`: an integral with one propagator and a `C²` numerator has the
  affine part `T(0) + a₁ ξ` at `0`.
* `IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`: `I(ξ) - I(0) = O(|ξ|)`.
* `IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub`: the increments of two lattice
  bubbles with the same quadratic part agree up to `O(|ξ|²)`.

## References

* Supplement `S-lem:infrared` (and its last assertion), `S-eq:bubble`, the remark after
  `S-lem:angular-coefficient`.
-/

@[expose] public section

open Filter Asymptotics MeasureTheory EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The integrals with one propagator -/

section Tadpole

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The propagator `s(ℓ)⁻¹` is integrable on the Brillouin zone**: `s(ℓ)⁻¹ ≤ (π²/4) d(ℓ)⁻²`
(`inv_Del0_ofLp_le`), and `d(ℓ)⁻²` is integrable in four dimensions
(`locallyIntegrable_rpow_neg_momentumDist`). -/
theorem integrableOn_cube_inv_Del0 :
    IntegrableOn (fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ (Del0 ℓ.ofLp)⁻¹)
      (EuclideanSpace.cube (Fin 4) π) := by
  have hd : IntegrableOn (fun ℓ : EuclideanSpace ℝ (Fin 4) ↦
      π ^ 2 / 4 * momentumDist ℓ ^ (-2 : ℝ)) (EuclideanSpace.cube (Fin 4) π) :=
    ((locallyIntegrable_rpow_neg_momentumDist (by norm_num)).integrableOn_isCompact
      EuclideanSpace.isCompact_cube).const_mul _
  refine hd.mono' ((continuous_Del0.comp (PiLp.continuous_ofLp 2 _)).measurable.inv
    ).aestronglyMeasurable (ae_of_all _ fun ℓ ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.2 (Del0_nonneg _)), Real.rpow_neg (momentumDist_nonneg _),
    Real.rpow_two]
  exact inv_Del0_ofLp_le ℓ

/-- `s(ℓ)⁻¹ g(ℓ)` is integrable on the Brillouin zone for every `g` continuous on it
(`integrableOn_cube_inv_Del0`). -/
theorem integrableOn_cube_inv_Del0_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : EuclideanSpace ℝ (Fin 4) → W} (hg : Continuous g) :
    IntegrableOn (fun ℓ ↦ (Del0 ℓ.ofLp)⁻¹ • g ℓ) (EuclideanSpace.cube (Fin 4) π) :=
  integrableOn_cube_inv_Del0.smul_continuousOn hg.continuousOn EuclideanSpace.isCompact_cube

/-- **An integral with one propagator and a `C²` numerator has an affine part at `0`**
(Supplement `S-lem:infrared`, last assertion: "An integral `∫ Ñ(ℓ, ξ)/s(ℓ) d⁴ℓ` with a single
propagator and a trigonometric polynomial `Ñ` is `C^∞` in `ξ`"; here the consequence which the
expansion of `Ψ_F` uses): `T(ξ) = T(0) + a₁ ξ + O(|ξ|²)`, with
`a₁ = (2π)⁻⁴ ∫_{[-π, π]^4} s(ℓ)⁻¹ ∂_ξ Ñ(ℓ, 0) d⁴ℓ`.

The first-order Taylor remainder of `Ñ(ℓ, ·)` at `0` is at most `(M/2) |ξ|²` for `|ξ| ≤ 1`,
uniformly in `ℓ ∈ [-π, π]^4`, `M` bounding the second derivative of `Ñ` on the compact set
`[-π, π]^4 × B̄(0, 1)` (`norm_image_add_sub_sub_fderiv_le`), and `s(ℓ)⁻¹` is integrable
(`integrableOn_cube_inv_Del0`). -/
theorem hasAffinePart_latticeTadpole [CompleteSpace V]
    {T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
    (hT : ContDiff ℝ 2 (Function.uncurry T)) :
    HasAffinePart (latticeTadpole T) (latticeTadpole T 0)
      (((2 * π) ^ 4)⁻¹ • ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹ •
        (fderiv ℝ (Function.uncurry T) (ℓ, 0)).comp (.inr ℝ _ _)) 0 (𝓝 0) := by
  rw [hasAffinePart_at_zero_iff]
  set f := Function.uncurry T
  set D : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] V :=
    fun ℓ ↦ (fderiv ℝ f (ℓ, 0)).comp (.inr ℝ _ _)
  have hpair (η : EuclideanSpace ℝ (Fin 4)) :
      Continuous fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ (ℓ, η) :=
    continuous_id.prodMk continuous_const
  have hD : Continuous D :=
    ((hT.continuous_fderiv (by norm_num)).comp (hpair 0)).clm_comp continuous_const
  have hTη (η : EuclideanSpace ℝ (Fin 4)) : Continuous fun ℓ ↦ T ℓ η :=
    hT.continuous.comp (hpair η)
  -- the second derivative is bounded on `[-π, π]^4 × B̄(0, 1)`
  obtain ⟨M, hM⟩ := (EuclideanSpace.isCompact_cube.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).exists_bound_of_continuousOn
      ((hT.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  -- the first-order Taylor remainder of `Ñ(ℓ, ·)`, uniformly in `ℓ`
  have hR (ℓ : EuclideanSpace ℝ (Fin 4)) (hℓ : ℓ ∈ EuclideanSpace.cube (Fin 4) π)
      {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ‖ξ‖ ≤ 1) :
      ‖T ℓ ξ - T ℓ 0 - D ℓ ξ‖ ≤ M * ‖ξ‖ ^ 2 / 2 := by
    have hh : ‖((0 : EuclideanSpace ℝ (Fin 4)), ξ)‖ = ‖ξ‖ := by simp
    have h := norm_image_add_sub_sub_fderiv_le (f := f) (x := (ℓ, 0)) (h := (0, ξ))
      (C := M * ‖ξ‖ ^ 2) (fun t _ ↦ hT.contDiffAt) fun t ht ↦ by
        have hmem : (ℓ, 0) + t • ((0 : EuclideanSpace ℝ (Fin 4)), ξ) ∈
            EuclideanSpace.cube (Fin 4) π ×ˢ Metric.closedBall 0 1 := by
          refine ⟨by simpa using hℓ, ?_⟩
          simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
            mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
          nlinarith [ht.2, norm_nonneg ξ]
        calc ‖fderiv ℝ (fderiv ℝ f) ((ℓ, 0) + t • (0, ξ)) (0, ξ) (0, ξ)‖
            ≤ ‖fderiv ℝ (fderiv ℝ f) ((ℓ, 0) + t • (0, ξ))‖ * ‖((0 : EuclideanSpace ℝ (Fin 4)), ξ)‖
                * ‖((0 : EuclideanSpace ℝ (Fin 4)), ξ)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ ≤ M * ‖ξ‖ ^ 2 := by
            rw [hh, mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_right (hM _ hmem) (by positivity)
    simpa [f, D] using h
  -- the remainder of the tadpole is the integral of the remainders
  have hkey (ξ : EuclideanSpace ℝ (Fin 4)) :
      latticeTadpole T ξ - latticeTadpole T 0 - (((2 * π) ^ 4)⁻¹ •
          ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹ • D ℓ) ξ =
        ((2 * π) ^ 4)⁻¹ • ∫ ℓ in EuclideanSpace.cube (Fin 4) π,
          (Del0 ℓ.ofLp)⁻¹ • (T ℓ ξ - T ℓ 0 - D ℓ ξ) := by
    have h₁ : (∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹ • D ℓ) ξ =
        ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹ • D ℓ ξ :=
      ContinuousLinearMap.integral_apply (integrableOn_cube_inv_Del0_smul hD) ξ
    have hξ := integrableOn_cube_inv_Del0_smul (hTη ξ)
    have h₀ := integrableOn_cube_inv_Del0_smul (hTη 0)
    have hξ₀ : IntegrableOn (fun ℓ ↦ (Del0 ℓ.ofLp)⁻¹ • T ℓ ξ - (Del0 ℓ.ofLp)⁻¹ • T ℓ 0)
        (EuclideanSpace.cube (Fin 4) π) := hξ.sub h₀
    simp only [latticeTadpole, infiniteVolumeIntegral, latticeTadpoleIntegrand, Fintype.card_fin]
    rw [_root_.smul_apply, h₁, ← smul_sub, ← smul_sub, ← integral_sub hξ h₀,
      ← integral_sub hξ₀ (integrableOn_cube_inv_Del0_smul (hD.clm_apply continuous_const))]
    simp only [smul_sub]
  refine IsBigO.of_bound (((2 * π) ^ 4)⁻¹ *
    (M / 2 * ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹)) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  rw [hkey, norm_smul, Real.norm_of_nonneg (by positivity), norm_pow, norm_norm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_of_norm_le (integrableOn_cube_inv_Del0.mul_const (M * ‖ξ‖ ^ 2 / 2))
    (ae_restrict_of_forall_mem EuclideanSpace.measurableSet_cube fun ℓ hℓ ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Del0_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hR ℓ hℓ hξ) (inv_nonneg.2 (Del0_nonneg _))
  · rw [integral_mul_const]
    ring

end Tadpole

/-! ### The increments of the lattice bubbles -/

section Increment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {N M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V}

/-- **The increment of a lattice bubble is `O(|ξ|)`** (Supplement `S-lem:infrared`): by the
infrared lemma `I(ξ) - I(0) = Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` with `Σ(ξ) = O(|ξ|²)`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`,
`BubbleNumerator.isBigO_logCoefficient`), and a logarithm costs at most one power of `|ξ|`
(`Real.isBigO_log_one_div_norm_smul_nhds_zero`). -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero
    (hN : IsLatticeBubbleNumerator N N₂) :
    (fun ξ ↦ latticeBubble N ξ - latticeBubble N 0) =O[𝓝 0] fun ξ ↦ ‖ξ‖ := by
  have hsq : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ‖ξ‖ ^ 2) =O[𝓝 0] fun ξ ↦ ‖ξ‖ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with ξ hξ
    rw [mem_closedBall_zero_iff] at hξ
    rw [norm_pow, norm_norm, one_mul, sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hξ
  have hlog := Real.isBigO_log_one_div_norm_smul_nhds_zero (k := 1)
    (N₂.isBigO_logCoefficient (𝓝 0))
  simp only [pow_one] at hlog
  refine ((hN.isBigO_latticeBubble_sub_log_smul_logCoefficient.trans hsq).add hlog).congr_left
    fun ξ ↦ ?_
  abel

/-- **Two lattice bubbles with the same quadratic part have the same increments up to
`O(|ξ|²)`** (Supplement `S-lem:infrared`, `S-eq:bubble`: "The logarithm in `Ψ_F` is therefore
fixed by the continuum vertices"): if `N` and `M` are numerators of the infrared lemma with the
same quadratic part `N₂`, then `(I_N(ξ) - I_N(0)) - (I_M(ξ) - I_M(0)) = O(|ξ|²)`, both increments
being `Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` with the coefficient `Σ` of `N₂`
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`).  So a change of
the numerator which keeps its quadratic part, such as a change of the conventions of the
vertices at higher order, changes the increments by `O(|ξ|²)` only. -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_increment_sub
    (hN : IsLatticeBubbleNumerator N N₂) (hM : IsLatticeBubbleNumerator M N₂) :
    (fun ξ ↦ (latticeBubble N ξ - latticeBubble N 0) - (latticeBubble M ξ - latticeBubble M 0))
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 :=
  (hN.isBigO_latticeBubble_sub_log_smul_logCoefficient.sub
    hM.isBigO_latticeBubble_sub_log_smul_logCoefficient).congr_left fun ξ ↦ by abel

end Increment

end CoreLean.WilsonLoop
