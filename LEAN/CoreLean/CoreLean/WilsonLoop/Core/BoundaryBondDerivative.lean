module

public import CoreLean.WilsonLoop.Core.BoundaryChange
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# The derivative of the change of variables at a bond

Core `lem:change-terms`(i) and `prop:boundary-change`(ii): the derivative of `ψ_b(X) = g⁻¹Ψ(gX, -ω_b(X)H)` differs from the identity by at most
`C‖H‖/ϑ`, with an absolute constant `C`.

* `Matrix.IsHermitian.abs_re_trace_pow_mul_le`: `|Re Tr(A^{p-1}Y)| ≤ n^{1/p}(Tr A^p)^{1-1/p}‖Y‖` for an even `p`, by the spectral theorem and Hölder.
* `exists_hasDerivAt_boundaryRho`: the derivative of `ρ` in the direction `Y` is at most `(11/10)‖Y‖`.
* `exists_hasDerivAt_boundaryWeight`: that of the weight `ω_b` is at most `K g‖Y‖/ϑ`.
* `exists_norm_val_fderiv_boundaryShift_weight_sub_le`: the bound for `ψ_b`.
* `contDiffAt_boundaryBondMap`, `injOn_boundaryBondMap`, `exists_boundaryBondMap_eq`: `ψ_b` is smooth and injective on the ball `g‖X‖ < 1/64`, and its
  image contains the ball `g‖A‖ < 1/160`.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- An entry of a matrix is at most its operator norm. -/
theorem Matrix.norm_apply_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  rw [show ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ n)‖ = 1 by simp, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp

open Finset in
/-- **Hölder's inequality for the trace** of a power of a Hermitian matrix and a matrix, for an even exponent. -/
theorem Matrix.IsHermitian.abs_re_trace_pow_mul_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {p : ℕ}
    (hp : Even p) (hp0 : p ≠ 0) (Y : Matrix n n ℂ) :
    |(A ^ (p - 1) * Y).trace.re| ≤ (Fintype.card n : ℝ) ^ (1 / p : ℝ) * ((A ^ p).trace.re) ^ (1 - 1 / p : ℝ) * ‖Y‖ := by
  have hp2 : 2 ≤ p := by obtain ⟨m, rfl⟩ := hp; omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp2
  set U := hA.eigenvectorUnitary with hU
  set Z : Matrix n n ℂ := star (U : Matrix n n ℂ) * Y * (U : Matrix n n ℂ) with hZ
  have hZn : ‖Z‖ = ‖Y‖ := by
    rw [hZ, CStarRing.norm_mul_coe_unitary, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.2)]
  have h1 : (A ^ (p - 1) * Y).trace = ∑ i, ((hA.eigenvalues i ^ (p - 1) : ℝ) : ℂ) * Z i i := by
    have h2 : A ^ (p - 1) = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ (p - 1) : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply]
      congr 3
      funext i
      simp
    rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [show star (U : Matrix n n ℂ) * Y * (U : Matrix n n ℂ) = Z from hZ.symm]
    simp [Matrix.trace, Matrix.diagonal_mul]
  have h3 : |(A ^ (p - 1) * Y).trace.re| ≤ (∑ i, |hA.eigenvalues i| ^ (p - 1) * 1) * ‖Y‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [h1, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, mul_one, ← hZn]
    exact mul_le_mul_of_nonneg_left (Z.norm_apply_le_l2_opNorm i i) (by positivity)
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hq : (Real.conjExponent p).HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
  have h4 := Real.inner_le_Lp_mul_Lq_of_nonneg univ hq (f := fun i => |hA.eigenvalues i| ^ (p - 1)) (g := fun _ => 1) (fun i _ => by positivity)
    fun _ _ => zero_le_one
  refine h4.trans (le_of_eq ?_)
  have h5 : ∀ i, (|hA.eigenvalues i| ^ (p - 1)) ^ Real.conjExponent p = |hA.eigenvalues i| ^ p := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast]
    congr 1
    rw [Real.conjExponent, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp1]]
  have h6 : 1 / Real.conjExponent (p : ℝ) = 1 - 1 / p := by
    rw [Real.conjExponent]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp1]]
  have h7 : (A ^ p).trace.re = ∑ i, |hA.eigenvalues i| ^ p := hA.re_trace_pow_of_even hp
  simp only [h5, Real.one_rpow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [h6, h7, mul_comm]

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

open Finset in
/-- **The derivative of `ρ`** in a direction `Y` is at most `(11/10)‖Y‖`. -/
theorem exists_hasDerivAt_boundaryRho {X : LieSpace hG} (hX : X ≠ 0) (Y : LieSpace hG) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => boundaryRho hG (X + t • Y)) d 0 ∧ |d| ≤ 11 / 10 * ‖val Y‖ := by
  set p := boundaryExponent N with hp
  have hp0 : p ≠ 0 := boundaryExponent_ne_zero N
  have hpp : (0 : ℝ) < p := by positivity
  have hherm := LieSpace.isHermitian_val X
  have hpos : 0 < ((val X) ^ p).trace.re := by
    have h0 : 0 < ‖val X‖ := norm_pos_iff.2 fun h ↦ hX (val_injective (by rw [h, map_zero]))
    exact (pow_pos h0 _).trans_le (hherm.l2_opNorm_pow_le_re_trace_pow (even_boundaryExponent N) hp0)
  -- the derivative of the trace of the power
  have h1 : HasDerivAt (fun t : ℝ => val X + t • val Y) (val Y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (val Y)).const_add (val X)
  have h2 := h1.fun_pow' p
  have h3 := ((Complex.reCLM.comp ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
  have h4 : HasDerivAt (fun t : ℝ => ((val X + t • val Y) ^ p).trace.re) (p * ((val X) ^ (p - 1) * val Y).trace.re) 0 := by
    refine h3.congr_deriv ?_
    show (Matrix.trace (∑ i ∈ range p, (val X + (0 : ℝ) • val Y) ^ (p.pred - i) * val Y * (val X + (0 : ℝ) • val Y) ^ i)).re = _
    rw [Matrix.trace_sum, Complex.re_sum]
    rw [sum_congr rfl fun i hi => ?_, sum_const, card_range, nsmul_eq_mul]
    rw [zero_smul, add_zero, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add, Matrix.trace_mul_comm]
    congr 4
    have := mem_range.1 hi
    simp only [Nat.pred_eq_sub_one]
    omega
  have h5 := h4.rpow_const (p := 1 / (p : ℝ)) (Or.inl (by rw [zero_smul, add_zero]; exact hpos.ne'))
  refine ⟨_, h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), ?_⟩
  · show _ = ((val X + t • val Y) ^ p).trace.re ^ (1 / (p : ℝ))
    show ((val (X + t • Y)) ^ boundaryExponent N).trace.re ^ (1 / (boundaryExponent N : ℝ)) = _
    rw [(val (hG := hG)).map_add, (val (hG := hG)).map_smul]
  · rw [zero_smul, add_zero]
    have h6 := hherm.abs_re_trace_pow_mul_le (even_boundaryExponent N) hp0 (val Y)
    rw [Fintype.card_fin, ← hp] at h6
    have h7 : (p : ℝ) * ((val X) ^ (p - 1) * val Y).trace.re * (1 / p) * ((val X) ^ p).trace.re ^ (1 / (p : ℝ) - 1) =
        ((val X) ^ (p - 1) * val Y).trace.re * ((val X) ^ p).trace.re ^ (1 / (p : ℝ) - 1) := by
      field_simp
    rw [h7, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos hpos _).le).trans ?_
    have h8 : ((val X) ^ p).trace.re ^ (1 - 1 / (p : ℝ)) * ((val X) ^ p).trace.re ^ (1 / (p : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add hpos]; simp
    calc _ = (N : ℝ) ^ (1 / (p : ℝ)) * ‖val Y‖ * (((val X) ^ p).trace.re ^ (1 - 1 / (p : ℝ)) * ((val X) ^ p).trace.re ^ (1 / (p : ℝ) - 1)) := by ring
      _ ≤ 11 / 10 * ‖val Y‖ := by
          rw [h8, mul_one]
          exact mul_le_mul_of_nonneg_right (rpow_boundaryExponent_le N) (norm_nonneg _)

/-- The derivative of the cut-off `φ₁` is bounded. -/
theorem exists_abs_deriv_boundaryCutoff_le : ∃ K : ℝ, 0 < K ∧ ∀ t, |deriv boundaryCutoff t| ≤ K := by
  have hc : Continuous (deriv boundaryCutoff) := (contDiff_boundaryCutoff (k := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (4 / 3 : ℝ)) (b := 5 / 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 1, by positivity, fun t => ?_⟩
  by_cases h1 : t < 4 / 3
  · have h2 : boundaryCutoff =ᶠ[𝓝 t] fun _ => 0 := (eventually_lt_nhds h1).mono fun x hx => boundaryCutoff_eq_zero_iff.2 (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const, abs_zero]; positivity
  by_cases h3 : 5 / 3 < t
  · have h2 : boundaryCutoff =ᶠ[𝓝 t] fun _ => 1 := (eventually_gt_nhds h3).mono fun x hx =>
      Real.smoothStep_eq_one_of_le (by norm_num) (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const, abs_zero]; positivity
  · exact (hK t ⟨not_lt.1 h1, not_lt.1 h3⟩).trans (le_max_left _ _)

/-- Near `0` the weight of a bond of `𝖳` vanishes. -/
theorem boundaryWeight_eventuallyEq_zero {g ϑ : ℝ} {Tb : Set β} {b : β} (hb : b ∈ Tb) :
    (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) =ᶠ[𝓝 0] fun _ => 0 := by
  have h0 : boundaryRho hG (0 : LieSpace hG) = 0 := le_antisymm ((boundaryRho_le _).trans (by simp)) (boundaryRho_nonneg _)
  have hc : ContinuousAt (fun X : LieSpace hG => g * boundaryRho hG X / ϑ) 0 := ((continuous_const.mul continuous_boundaryRho).div_const ϑ).continuousAt
  have h1 : g * boundaryRho hG (0 : LieSpace hG) / ϑ < 4 / 3 := by rw [h0, mul_zero, zero_div]; norm_num
  exact (hc.eventually_lt_const h1).mono fun X hX => by
    show boundaryWeight g ϑ Tb b X = 0
    rw [boundaryWeight_of_mem hb]
    exact boundaryCutoff_eq_zero_iff.2 (le_of_lt hX)

/-- The weight `ω_b` is differentiable. -/
theorem differentiableAt_boundaryWeight {g ϑ : ℝ} {Tb : Set β} {b : β} (X : LieSpace hG) :
    DifferentiableAt ℝ (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X := by
  by_cases hb : b ∈ Tb
  · by_cases hX : X = 0
    · subst hX
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (boundaryWeight_eventuallyEq_zero hb)
    · have h1 : (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) = fun X => boundaryCutoff (g / ϑ * boundaryRho hG X) :=
        funext fun X => by rw [boundaryWeight_of_mem hb, mul_div_right_comm]
      rw [h1]
      have h2 : DifferentiableAt ℝ (boundaryRho hG) X := (contDiffAt_boundaryRho hX (k := 1)).differentiableAt one_ne_zero
      exact ((contDiff_boundaryCutoff (k := 1)).differentiable one_ne_zero _).comp X (h2.const_mul (g / ϑ))
  · have h1 : (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) = fun _ => 1 := funext fun X => by simp [boundaryWeight, hb]
    rw [h1]
    exact differentiableAt_const _

universe u

/-- **The derivative of the weight `ω_b`** in a direction `Y` is at most `K g‖Y‖/ϑ`, with an absolute constant `K`. -/
theorem exists_hasDerivAt_boundaryWeight : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} {g ϑ : ℝ} {Tb : Set β}
    {b : β} (X Y : LieSpace hG), 0 < g → 0 < ϑ →
      ∃ d : ℝ, HasDerivAt (fun t : ℝ => boundaryWeight g ϑ Tb b (X + t • Y)) d 0 ∧ |d| ≤ K * (g * ‖val Y‖ / ϑ) := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_deriv_boundaryCutoff_le
  refine ⟨K * (11 / 10), by positivity, fun {N G hG β g ϑ Tb b} X Y hg hϑ => ?_⟩
  have hR : 0 ≤ K * (11 / 10) * (g * ‖val Y‖ / ϑ) := by positivity
  have hline : Tendsto (fun t : ℝ => X + t • Y) (𝓝 0) (𝓝 X) := by
    have : Continuous fun t : ℝ => X + t • Y := by fun_prop
    simpa using this.tendsto 0
  by_cases hb : b ∈ Tb
  · by_cases hX : X = 0
    · subst hX
      exact ⟨0, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hline.eventually (boundaryWeight_eventuallyEq_zero hb)), by rw [abs_zero]; exact hR⟩
    · obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_boundaryRho hX Y
      have h1 : HasDerivAt (fun t : ℝ => g * boundaryRho hG (X + t • Y) / ϑ) (g * d / ϑ) 0 := (hd.const_mul g).div_const ϑ
      have h2 := (((contDiff_boundaryCutoff (k := 1)).differentiable one_ne_zero (g * boundaryRho hG (X + (0 : ℝ) • Y) / ϑ)).hasDerivAt).comp (0 : ℝ) h1
      refine ⟨_, h2.congr_of_eventuallyEq (Eventually.of_forall fun t => boundaryWeight_of_mem hb _), ?_⟩
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hg, abs_of_pos hϑ]
      calc _ ≤ K * (g * (11 / 10 * ‖val Y‖) / ϑ) := mul_le_mul (hKb _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdb hg.le) hϑ.le)
            (by positivity) hK.le
        _ = _ := by ring
  · refine ⟨0, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), by rw [abs_zero]; exact hR⟩
    simp [boundaryWeight, hb]

/-- `Ψ` is differentiable on `𝔤` at small arguments. -/
theorem differentiableAt_lieSpace_psi {X Y : LieSpace hG} (h : ‖val X‖ + ‖val Y‖ < Real.log 2) :
    DifferentiableAt ℝ (fun p : LieSpace hG × LieSpace hG => LieSpace.psi hG p.1 p.2) (X, Y) := by
  have h1 : DifferentiableAt ℝ (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => CoreLean.psi w.1 w.2) (val X, val Y) :=
    (analyticOnNhd_psi (val X, val Y) h).differentiableAt.restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (fun p : LieSpace hG × LieSpace hG => (valL (hG := hG) p.1, valL (hG := hG) p.2)) (X, Y) :=
    ((valL (hG := hG)).differentiableAt.comp _ differentiableAt_fst).prodMk ((valL (hG := hG)).differentiableAt.comp _ differentiableAt_snd)
  exact DifferentiableAt.comp (g := projL hG) (f := fun p : LieSpace hG × LieSpace hG => CoreLean.psi (val p.1) (val p.2)) (X, Y)
    (projL hG).differentiableAt (DifferentiableAt.comp (g := fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => CoreLean.psi w.1 w.2)
      (f := fun p : LieSpace hG × LieSpace hG => (valL (hG := hG) p.1, valL (hG := hG) p.2)) (X, Y) h1 h2)

/-- **The derivative of `ψ_b` is near the identity**: `‖Dψ_b(X)Y - Y‖ ≤ C‖H‖/ϑ·‖Y‖` with an absolute constant `C`, for `ϑ ≤ 1/64`, `‖H‖ ≤ ϑ`, and
`g‖X‖ < 1/64`. -/
theorem exists_norm_val_fderiv_boundaryShift_weight_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} {g ϑ : ℝ}
    {Tb : Set β} {H : LieSpace hG} {b : β} {X : LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → ‖val H‖ ≤ ϑ → g * ‖val X‖ < 1 / 64 →
      ∀ Y, ‖val (fderiv ℝ (fun X => boundaryShift hG g (boundaryWeight g ϑ Tb b X) H X) X Y - Y)‖ ≤ C * ‖val H‖ / ϑ * ‖val Y‖ := by
  obtain ⟨K, hK, hKw⟩ := exists_hasDerivAt_boundaryWeight.{u}
  refine ⟨5 * K + 4, by positivity, fun {N G hG β g ϑ Tb H b X} hg hϑ hϑ' hH hX Y => ?_⟩
  obtain ⟨d, hd, hdb⟩ := hKw (Tb := Tb) (b := b) X Y hg hϑ
  set f : LieSpace hG → LieSpace hG := fun X => boundaryShift hG g (boundaryWeight g ϑ Tb b X) H X with hf
  set W : ℝ → ℝ := fun t => boundaryWeight g ϑ Tb b (X + t • Y) with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t => boundaryWeight_nonneg _ _ _ _ _
  have hW1 : ∀ t, W t ≤ 1 := fun t => boundaryWeight_le_one _ _ _ _ _
  have hlog : (1 : ℝ) / 10 < Real.log 2 := by have := log_two_gt_eighth; linarith only [this]
  have hgn : ∀ Z : LieSpace hG, ‖val (g • Z)‖ = g * ‖val Z‖ := fun Z => by
    rw [LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
  have hwn : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ‖val (-(w • H))‖ ≤ ‖val H‖ := fun w h0 h1 => by
    rw [map_neg, norm_neg, LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  -- the map is differentiable
  have hdiff : DifferentiableAt ℝ f X := by
    have h1 : DifferentiableAt ℝ (fun X : LieSpace hG => (g • X, -(boundaryWeight g ϑ Tb b X • H))) X :=
      (differentiableAt_id.const_smul g).prodMk ((differentiableAt_boundaryWeight X).smul_const H).neg
    have h2 : ‖val (g • X)‖ + ‖val (-(boundaryWeight g ϑ Tb b X • H))‖ < Real.log 2 := by
      have h3 := hwn _ (boundaryWeight_nonneg g ϑ Tb b X) (boundaryWeight_le_one g ϑ Tb b X)
      rw [hgn]; linarith only [h3, hlog, hX, hH, hϑ']
    have h4 : DifferentiableAt ℝ (fun X : LieSpace hG => LieSpace.psi hG (g • X) (-(boundaryWeight g ϑ Tb b X • H))) X :=
      DifferentiableAt.comp (g := fun p : LieSpace hG × LieSpace hG => LieSpace.psi hG p.1 p.2)
        (f := fun X : LieSpace hG => (g • X, -(boundaryWeight g ϑ Tb b X • H))) X (differentiableAt_lieSpace_psi h2) h1
    exact h4.const_smul g⁻¹
  have hline : HasDerivAt (fun t : ℝ => X + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
  have hder : HasDerivAt (fun t : ℝ => val (f (X + t • Y)) - t • val Y) (val (fderiv ℝ f X Y) - val Y) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • Y) := by rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => f (X + t • Y)) (fderiv ℝ f X Y) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ => X + t • Y) (0 : ℝ) h0 hline
    have h2 : HasDerivAt (fun t : ℝ => val (f (X + t • Y))) (val (fderiv ℝ f X Y)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := valL (hG := hG)) (f := fun t : ℝ => f (X + t • Y)) (0 : ℝ) (valL (hG := hG)).hasFDerivAt h1
    have h3 : HasDerivAt (fun t : ℝ => t • val Y) (val Y) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (val Y)
    exact h2.sub h3
  -- the difference quotient
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g * ‖LieSpace.val (X + t • Y)‖ < 1 / 64 := by
    have hc : Continuous fun t : ℝ => g * ‖LieSpace.val (X + t • Y)‖ :=
      continuous_const.mul (continuous_val.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
    refine (hc.continuousAt.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
    show g * ‖LieSpace.val (X + (0 : ℝ) • Y)‖ < 1 / 64
    rw [zero_smul, add_zero]; exact hX
  have hval : ∀ Z : LieSpace hG, g * ‖val Z‖ < 1 / 64 → val (f Z) = g⁻¹ • CoreLean.psi (val (g • Z)) (val (-(boundaryWeight g ϑ Tb b Z • H))) := fun Z hZ => by
    have h3 := hwn _ (boundaryWeight_nonneg g ϑ Tb b Z) (boundaryWeight_le_one g ϑ Tb b Z)
    show val (g⁻¹ • LieSpace.psi hG (g • Z) (-(boundaryWeight g ϑ Tb b Z • H))) = _
    rw [LinearMap.map_smul, LieSpace.val_psi]
    rw [hgn]; linarith only [h3, hZ, hH, hϑ']
  have hquot : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖slope (fun t : ℝ => val (f (X + t • Y)) - t • val Y) 0 t‖ ≤
      g⁻¹ * (5 * ‖val H‖ * ‖slope W 0 t‖) + 256 * ‖val H‖ * ‖val Y‖ := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
    have h1 := psi_lipschitz (X := val (g • X)) (Y := val (-(W 0 • H))) (X' := val (g • (X + t • Y))) (Y' := val (-(W t • H)))
      (by rw [hgn]; linarith only [hX]) ((hwn _ (hW0 0) (hW1 0)).trans (by linarith only [hH, hϑ']))
      (by rw [hgn]; linarith only [ht]) ((hwn _ (hW0 t) (hW1 t)).trans (by linarith only [hH, hϑ']))
    have h2 : val (g • (X + t • Y)) - val (g • X) = (g * t) • val Y := by
      rw [← map_sub, ← smul_sub, add_sub_cancel_left, smul_smul, LinearMap.map_smul]
    have h3 : val (-(W t • H)) - val (-(W 0 • H)) = -((W t - W 0) • val H) := by
      rw [← map_sub, ← LinearMap.map_smul, ← map_neg, sub_smul]; congr 1; abel
    have h4 : ‖(W t - W 0) • val H‖ = |W t - W 0| * ‖val H‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h5 : ‖(g * t) • val Y‖ = g * |t| * ‖val Y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hg]
    rw [h2, h3, norm_neg, h4, h5, hgn] at h1
    have h6 := hwn _ (hW0 t) (hW1 t)
    have h0 : val (f (X + (0 : ℝ) • Y)) = g⁻¹ • CoreLean.psi (val (g • X)) (val (-(W 0 • H))) := by
      have h := hval (X + (0 : ℝ) • Y) (by rw [zero_smul, add_zero]; exact hX)
      rw [h]; simp only [hW, zero_smul, add_zero]
    have h7 : (val (f (X + t • Y)) - t • val Y) - (val (f (X + (0 : ℝ) • Y)) - (0 : ℝ) • val Y) =
        g⁻¹ • ((CoreLean.psi (val (g • (X + t • Y))) (val (-(W t • H))) - CoreLean.psi (val (g • X)) (val (-(W 0 • H))) - (g * t) • val Y -
          -((W t - W 0) • val H)) - (W t - W 0) • val H) := by
      rw [hval _ ht, h0, zero_smul, sub_zero, sub_neg_eq_add, add_sub_cancel_right, smul_sub, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
      abel
    have hH0 := norm_nonneg (val H)
    have hY0 := norm_nonneg (val Y)
    have h8 : ‖(val (f (X + t • Y)) - t • val Y) - (val (f (X + (0 : ℝ) • Y)) - (0 : ℝ) • val Y)‖ ≤
        g⁻¹ * (5 * ‖val H‖ * |W t - W 0| + 256 * ‖val H‖ * (g * |t| * ‖val Y‖)) := by
      rw [h7, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add h1 h4.le).trans ?_)) (inv_pos.2 hg).le
      have h9 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ g * |t| * ‖val Y‖)
      have h10 := mul_le_mul_of_nonneg_right hX.le (by positivity : 0 ≤ |W t - W 0| * ‖val H‖)
      linarith only [h9, h10]
    have ht' : 0 < |t| := abs_pos.2 ht0
    rw [slope_def_module, slope_def_module, sub_zero, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h8 (inv_pos.2 ht').le).trans (le_of_eq ?_)
    field_simp
  have hlim := le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hder).norm
    ((((hasDerivAt_iff_tendsto_slope.1 hd).norm.const_mul (5 * ‖val H‖)).const_mul g⁻¹).add_const _) hquot
  rw [map_sub]
  refine hlim.trans ?_
  have hH0 := norm_nonneg (val H)
  have hY0 := norm_nonneg (val Y)
  have h1 : g⁻¹ * (5 * ‖val H‖ * ‖d‖) ≤ 5 * K * (‖val H‖ / ϑ * ‖val Y‖) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdb (by positivity)) (inv_pos.2 hg).le).trans (le_of_eq ?_)
    field_simp
  have h2 : 256 * ‖val H‖ * ‖val Y‖ ≤ 4 * (‖val H‖ / ϑ * ‖val Y‖) := by
    have h3 : 64 ≤ 1 / ϑ := by rw [le_div_iff₀ hϑ]; linarith only [hϑ']
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hH0 hY0)
    have h5 : 1 / ϑ * (‖val H‖ * ‖val Y‖) = ‖val H‖ / ϑ * ‖val Y‖ := by ring
    linarith only [h4, h5]
  refine (add_le_add h1 h2).trans (le_of_eq (by ring))

/-! ### The map of a bond on the ball -/

/-- `ω_b` is smooth. -/
theorem contDiffAt_boundaryWeight {g ϑ : ℝ} {Tb : Set β} {b : β} (X : LieSpace hG) {k : ℕ∞} :
    ContDiffAt ℝ k (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) X := by
  by_cases hb : b ∈ Tb
  · by_cases hX : X = 0
    · subst hX
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (boundaryWeight_eventuallyEq_zero hb)
    · have h1 : (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) = fun X => boundaryCutoff (g / ϑ * boundaryRho hG X) :=
        funext fun X => by rw [boundaryWeight_of_mem hb, mul_div_right_comm]
      rw [h1]
      exact (contDiff_boundaryCutoff (k := k)).contDiffAt.comp X (contDiffAt_const.mul (contDiffAt_boundaryRho hX))
  · have h1 : (fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) = fun _ => 1 := funext fun X => by simp [boundaryWeight, hb]
    rw [h1]
    exact contDiffAt_const

/-- `Ψ` is smooth on `𝔤` at small arguments. -/
theorem contDiffAt_lieSpace_psi {X Y : LieSpace hG} (h : ‖val X‖ + ‖val Y‖ < Real.log 2) {k : ℕ∞} :
    ContDiffAt ℝ k (fun p : LieSpace hG × LieSpace hG => LieSpace.psi hG p.1 p.2) (X, Y) := by
  have h1 : ContDiffAt ℝ k (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => CoreLean.psi w.1 w.2) (val X, val Y) :=
    (analyticOnNhd_psi (val X, val Y) h).contDiffAt.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ k (fun p : LieSpace hG × LieSpace hG => (valL (hG := hG) p.1, valL (hG := hG) p.2)) (X, Y) :=
    ((valL (hG := hG)).contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk ((valL (hG := hG)).contDiff.contDiffAt.comp _ contDiffAt_snd)
  exact ContDiffAt.comp (g := projL hG) (f := fun p : LieSpace hG × LieSpace hG => CoreLean.psi (val p.1) (val p.2)) (X, Y)
    (projL hG).contDiff.contDiffAt (ContDiffAt.comp (g := fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => CoreLean.psi w.1 w.2)
      (f := fun p : LieSpace hG × LieSpace hG => (valL (hG := hG) p.1, valL (hG := hG) p.2)) (X, Y) h1 h2)

/-- `ψ_b` is smooth on the ball. -/
theorem contDiffAt_boundaryBondMap {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} (hg : 0 < g) (hH : b ∈ Sb → ‖val (H b)‖ ≤ 1 / 64)
    {X : LieSpace hG} (hX : g * ‖val X‖ < 1 / 64) {k : ℕ∞} : ContDiffAt ℝ k (boundaryBondMap g ϑ Sb Tb H b) X := by
  by_cases hb : b ∈ Sb
  swap
  · rw [show boundaryBondMap g ϑ Sb Tb H b = fun X => X from funext fun X => boundaryBondMap_of_notMem hb X]
    exact contDiffAt_id
  rw [show boundaryBondMap g ϑ Sb Tb H b = fun X => g⁻¹ • LieSpace.psi hG (g • X) (-(boundaryWeight g ϑ Tb b X • H b)) from
    funext fun X => boundaryBondMap_of_mem hb X]
  have h2 : ‖val (g • X)‖ + ‖val (-(boundaryWeight g ϑ Tb b X • H b))‖ < Real.log 2 := by
    have h3 : ‖val (-(boundaryWeight g ϑ Tb b X • H b))‖ ≤ ‖val (H b)‖ := by
      rw [map_neg, norm_neg, LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (boundaryWeight_nonneg _ _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (boundaryWeight_le_one _ _ _ _ _)
    rw [LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    have h4 := log_two_gt_eighth
    linarith only [h3, hX, hH hb, h4]
  have h42 : ContDiffAt ℝ k (fun X : LieSpace hG => -(boundaryWeight g ϑ Tb b X • H b)) X :=
    ContDiffAt.neg (f := fun X : LieSpace hG => boundaryWeight g ϑ Tb b X • H b)
      (ContDiffAt.smul (f := fun X : LieSpace hG => boundaryWeight g ϑ Tb b X) (g := fun _ => H b) (contDiffAt_boundaryWeight X) contDiffAt_const)
  have h6 : ContDiffAt ℝ k (fun X : LieSpace hG => LieSpace.psi hG (g • X) (-(boundaryWeight g ϑ Tb b X • H b))) X :=
    ContDiffAt.comp (g := fun p : LieSpace hG × LieSpace hG => LieSpace.psi hG p.1 p.2)
      (f := fun X : LieSpace hG => (g • X, -(boundaryWeight g ϑ Tb b X • H b))) X (contDiffAt_lieSpace_psi h2)
      ((ContDiffAt.const_smul (f := fun X : LieSpace hG => X) g contDiffAt_id).prodMk h42)
  exact ContDiffAt.const_smul (f := fun X : LieSpace hG => LieSpace.psi hG (g • X) (-(boundaryWeight g ϑ Tb b X • H b))) g⁻¹ h6

section Ball

variable {g ϑ : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG} {b : β} (hg : 0 < g) (hH : b ∈ Sb → ‖val (H b)‖ ≤ 1 / 64)
  (hD : ∀ X : LieSpace hG, g * ‖val X‖ < 1 / 64 → ∀ Y, ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤ 1 / 2 * ‖val Y‖)

include hg hH hD

/-- `ψ_b - 1` contracts on the ball by the factor `½`, in the operator norm. -/
theorem norm_val_boundaryBondMap_sub_sub_le {X X' : LieSpace hG} (hX : g * ‖val X‖ < 1 / 64) (hX' : g * ‖val X'‖ < 1 / 64) :
    ‖val (boundaryBondMap g ϑ Sb Tb H b X' - X') - val (boundaryBondMap g ϑ Sb Tb H b X - X)‖ ≤ 1 / 2 * ‖val (X' - X)‖ := by
  set f := boundaryBondMap g ϑ Sb Tb H b
  set c : ℝ → LieSpace hG := fun t => X + t • (X' - X) with hc
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, g * ‖val (c t)‖ < 1 / 64 := fun t ht => by
    have h1 : val (c t) = (1 - t) • val X + t • val X' := by
      rw [hc]; simp only [map_add, map_sub, LinearMap.map_smul, sub_smul, one_smul, smul_sub]; abel
    have h2 : ‖val (c t)‖ ≤ (1 - t) * ‖val X‖ + t * ‖val X'‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by linarith only [ht.2])]
    have h3 := mul_le_mul_of_nonneg_left h2 hg.le
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; linarith only [h3, hX]
    · have h4 := mul_lt_mul_of_pos_left hX' h0
      have h5 := mul_le_mul_of_nonneg_left hX.le (by linarith only [ht.2] : 0 ≤ 1 - t)
      linarith only [h3, h4, h5]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => val (f (c t) - c t)) (val (fderiv ℝ f (c t) (X' - X) - (X' - X))) (Set.Icc 0 1) t := fun t ht => by
    have h1 : HasDerivAt c (X' - X) t := (((hasDerivAt_id t).smul_const (X' - X)).const_add X).congr_deriv (one_smul _ _)
    have h2 : HasFDerivAt f (fderiv ℝ f (c t)) (c t) := ((contDiffAt_boundaryBondMap hg hH (hball t ht) (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 : HasDerivAt (fun t => f (c t) - c t) (fderiv ℝ f (c t) (X' - X) - (X' - X)) t := (h2.comp_hasDerivAt t h1).sub h1
    exact (HasFDerivAt.comp_hasDerivAt (l := valL (hG := hG)) (f := fun t => f (c t) - c t) t (valL (hG := hG)).hasFDerivAt h3).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder fun t ht => hD (c t) (hball t ⟨ht.1, ht.2.le⟩) (X' - X)
  have e0 : c 0 = X := by simp [hc]
  have e1 : c 1 = X' := by simp [hc]
  simpa only [e0, e1] using h

/-- `ψ_b` is injective on the ball. -/
theorem injOn_boundaryBondMap : Set.InjOn (boundaryBondMap g ϑ Sb Tb H b) {X | g * ‖val X‖ < 1 / 64} := fun X hX X' hX' h => by
  have h1 := norm_val_boundaryBondMap_sub_sub_le hg hH hD hX hX'
  rw [h, ← map_sub, sub_sub_sub_cancel_left, ← neg_sub, map_neg, norm_neg] at h1
  have h2 : ‖val (X' - X)‖ = 0 := le_antisymm (by linarith only [h1]) (norm_nonneg _)
  exact (sub_eq_zero.1 (val_injective ((norm_eq_zero.1 h2).trans (map_zero _).symm))).symm

/-- The image of the ball under `ψ_b` contains the ball `g‖A‖ < 1/160`, by the fixed point of `X ↦ A - (ψ_b(X) - X)`. -/
theorem exists_boundaryBondMap_eq (hH' : b ∈ Sb → ‖val (H b)‖ ≤ 1 / 1280) {A : LieSpace hG} (hA : g * ‖val A‖ < 1 / 160) :
    ∃ X, g * ‖val X‖ < 1 / 64 ∧ boundaryBondMap g ϑ Sb Tb H b X = A := by
  by_cases hb : b ∈ Sb
  swap
  · exact ⟨A, by linarith only [hA], boundaryBondMap_of_notMem hb A⟩
  set f := boundaryBondMap g ϑ Sb Tb H b with hf
  set s : Set (Matrix (Fin N) (Fin N) ℂ) := {Z | Z ∈ G.lie ∧ g * ‖Z‖ ≤ 1 / 80} with hs
  set T : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun Z => val (A - (f (LieSpace.proj hG Z) - LieSpace.proj hG Z)) with hT
  have hsc : IsComplete s := by
    refine IsClosed.isComplete (IsClosed.inter (s₁ := {Z | Z ∈ G.lie}) (s₂ := {Z | g * ‖Z‖ ≤ 1 / 80}) ?_ ?_)
    · exact (Submodule.closed_of_finiteDimensional (G.lieSubmodule hG))
    · exact isClosed_le (continuous_const.mul continuous_norm) continuous_const
  have hball : ∀ Z ∈ s, g * ‖val (LieSpace.proj hG Z)‖ < 1 / 64 := fun Z hZ => by
    rw [proj_eq_mk hZ.1, val_mk]; linarith only [hZ.2]
  have hmaps : Set.MapsTo T s s := fun Z hZ => by
    refine ⟨LieSpace.val_mem _, ?_⟩
    have h1 := norm_val_boundaryShift_sub_le hg (boundaryWeight_nonneg g ϑ Tb b (LieSpace.proj hG Z)) (boundaryWeight_le_one g ϑ Tb b (LieSpace.proj hG Z))
      (H := H b) (X := LieSpace.proj hG Z) (by linarith only [hball Z hZ]) (by linarith only [hH' hb])
    have h2 : f (LieSpace.proj hG Z) = boundaryShift hG g (boundaryWeight g ϑ Tb b (LieSpace.proj hG Z)) (H b) (LieSpace.proj hG Z) := boundaryBondMap_of_mem hb _
    rw [← h2, ← map_sub] at h1
    have h3 : (1 + 256 * (g * ‖val (LieSpace.proj hG Z)‖)) * ‖val (H b)‖ ≤ 5 * (1 / 1280) :=
      mul_le_mul (by linarith only [hball Z hZ]) (hH' hb) (norm_nonneg _) (by norm_num)
    have h4 : ‖T Z‖ ≤ ‖val A‖ + ‖val (f (LieSpace.proj hG Z) - LieSpace.proj hG Z)‖ := by
      show ‖val (A - _)‖ ≤ _
      rw [map_sub]; exact norm_sub_le _ _
    have h5 := mul_le_mul_of_nonneg_left h4 hg.le
    linarith only [h1, h3, h5, hA]
  have hcon : ContractingWith (1 / 2) (hmaps.restrict T s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun Z Z' => ?_⟩
    have h1 := norm_val_boundaryBondMap_sub_sub_le hg hH hD (hball Z.1 Z.2) (hball Z'.1 Z'.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    show ‖val (A - (f (LieSpace.proj hG Z.1) - LieSpace.proj hG Z.1)) - val (A - (f (LieSpace.proj hG Z'.1) - LieSpace.proj hG Z'.1))‖ ≤ _
    have h2 : val (LieSpace.proj hG Z'.1 - LieSpace.proj hG Z.1) = -(Z.1 - Z'.1) := by
      rw [map_sub, proj_eq_mk Z.2.1, proj_eq_mk Z'.2.1, val_mk, val_mk, neg_sub]
    rw [h2, norm_neg] at h1
    rw [map_sub val A, map_sub val A, sub_sub_sub_cancel_left]
    simpa using h1
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ s := ⟨G.zero_mem_lie, by rw [norm_zero, mul_zero]; norm_num⟩
  obtain ⟨Z, hZ, hfix, -⟩ := hcon.exists_fixedPoint' hsc hmaps h0 (edist_ne_top _ _)
  refine ⟨LieSpace.proj hG Z, hball Z hZ, ?_⟩
  have h1 : val (A - (f (LieSpace.proj hG Z) - LieSpace.proj hG Z)) = val (LieSpace.proj hG Z) := by rw [proj_eq_mk hZ.1, val_mk, ← proj_eq_mk hZ.1]; exact hfix
  have h2 := val_injective h1
  have h3 : A - f (LieSpace.proj hG Z) = 0 := by
    have h4 : A - (f (LieSpace.proj hG Z) - LieSpace.proj hG Z) = (A - f (LieSpace.proj hG Z)) + LieSpace.proj hG Z := by abel
    rw [h4] at h2
    exact add_eq_right.1 h2
  exact (sub_eq_zero.1 h3).symm

end Ball

end WilsonLoop

end CoreLean

end
