module

public import CoreLean.WilsonLoop.Core.TowerRangeProjSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.RealFormBounds

/-!
# The one-site gauge action and the coarse ghost

## Main statements

* `adjoint_comp_boxGradientSymbol_of_one` computes the Gram matrix, and
  `levelLaplacianSymbol_top` reads it on the top level of the chain.
* `norm_ringInverse_levelLaplacianSymbol_top_le` and `norm_one_sub_levelRangeProjSymbol_top_le`
  give the bounds in Supplement `S-prop:top-level` (d).

## Implementation notes

At the top level the gradient has symbol `a⁻¹(e^{ip_μ} - 1)` at spacing `a = L^(n+1)`.
The inverse Laplacian thus carries a factor `a²`. In the projection onto gauge directions
both the spacing and the two powers of momentum cancel (Supplement `S-prop:top-level` (d),
`S-eq:coarse-projection-term`).
-/

@[expose] public section

open CoreLean.MomentumSymbols
open scoped Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Cell

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : RealForm E V)

local notation "cell" D => RealForm.piLp (fun _ : D ↦ e) 2
variable {s : ℕ} [NeZero s]

/-- On a one-site cell every forward step wraps. -/
theorem boxGradientSymbol_apply_of_one {d : ℕ} (hs : s = 1) (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → Fin s) → V) (μ : Fin d) (t : Fin d → Fin s) :
    boxGradientSymbol s a p w (μ, t) =
      (a⁻¹ * (Complex.exp (Complex.I * p μ) - 1)) • w t := by
  subst s
  rw [boxGradientSymbol_apply_of_eq _ _ _ (by simp), Subsingleton.elim
    (Function.update t μ (⟨0, by decide⟩ : Fin 1)) t, mul_smul, sub_smul, one_smul]

/-- The Gram matrix of the one-site gradient is the scalar lattice Laplacian. -/
theorem adjoint_comp_boxGradientSymbol_of_one (hs : s = 1) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) :
    (cell (Fin 4 → Fin s)).adjoint (cell (Fin 4 × (Fin 4 → Fin s)))
      (boxGradientSymbol s (a : ℂ) p) ∘ₗ boxGradientSymbol s (a : ℂ) p =
        (((a⁻¹ ^ 2 * Del0 p.ofLp : ℝ) : ℂ)) • (1 : Module.End ℂ ((Fin 4 → Fin s) → V)) := by
  subst s
  apply LinearMap.ext
  intro y
  have h (x : (Fin 4 → Fin 1) → V) :=
    (cell (Fin 4 → Fin 1)).isAdjointPair_adjoint (cell (Fin 4 × (Fin 4 → Fin 1)))
      (boxGradientSymbol 1 (a : ℂ) p) x (boxGradientSymbol 1 (a : ℂ) p y)
  apply sub_eq_zero.mp
  apply ((cell (Fin 4 → Fin 1)).sesqExtend_inner_self_eq_zero).mp
  rw [map_sub, LinearMap.comp_apply, ← h, sub_eq_zero]
  generalize ((_ : (Fin 4 → Fin 1) → V) - _) = x
  rw [RealForm.sesqExtend_piLp_inner, RealForm.sesqExtend_piLp_inner]
  simp only [LinearMap.piSum_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    boxGradientSymbol_apply_of_one rfl, LinearMap.smul_apply, one_apply_eq_self,
    map_smulₛₗ, map_sum, smul_eq_mul, Del0, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Complex.ofReal_pow, Complex.ofReal_inv, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, RingHom.id_apply, map_pow,
    RingHomCompTriple.comp_apply]
  ring

end Cell

namespace ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n : ℕ)

local notation "spacing" => (L : ℝ) ^ (n + 1)
local notation "op" T:max => LinearMap.toContinuousLinearMap T

/-- The unperturbed top derivative has one factor of inverse spacing and one of momentum. -/
theorem norm_levelGaugeSymbol_top_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖op (P.levelGaugeSymbol n (n + 1) p)‖ ≤ spacing⁻¹ * momentumDist p := by
  have ha : 0 < spacing := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    (momentumDist_nonneg p)) fun w ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (momentumDist_nonneg p)) (norm_nonneg _))).2 ?_
  rintro ⟨μ, t⟩
  have := P.neZero_pow (n + 1 - (n + 1))
  change ‖P.levelGaugeSymbol n (n + 1) p w (μ, t)‖ ≤ _
  simp only [levelGaugeSymbol,
    boxGradientSymbol_apply_of_one (show L ^ (n + 1 - (n + 1)) = 1 by simp),
    norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_one_le_momentumDist p μ)
    (inv_nonneg.mpr ha.le)) (norm_le_pi_norm w t) (norm_nonneg _)
    (mul_nonneg (by positivity) (momentumDist_nonneg p))

/-- The symbol of the Laplacian of the top level is the scalar `a⁻² s(p)`, `a = L^(n+1)`. -/
theorem levelLaplacianSymbol_top (p : EuclideanSpace ℝ (Fin 4)) :
    P.levelLaplacianSymbol n (n + 1) p = ((spacing⁻¹ ^ 2 * Del0 p.ofLp : ℝ) : ℂ) • 1 := by
  have := P.neZero_pow (n + 1 - (n + 1))
  exact adjoint_comp_boxGradientSymbol_of_one _ (by simp) _ p

/-- The coarse ghost propagator in fine-lattice units (`S-prop:top-level` (d)). -/
theorem norm_ringInverse_levelLaplacianSymbol_top_le {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) :
    ‖op (Ring.inverse (P.levelLaplacianSymbol n (n + 1) p))‖ ≤
      (spacing ^ 2 * (π ^ 2 / 4)) * momentumDist p ^ (-2 : ℝ) := by
  have ha : 0 < spacing := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  have hd := Del0_ofLp_pos hp
  rw [levelLaplacianSymbol_top]
  have hn : (↑(spacing⁻¹ ^ 2 * Del0 p.ofLp) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Ring.inverse_smul hn, Ring.inverse_one]
  refine (LinearMap.norm_toContinuousLinearMap_smul_one_le _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_inv, inv_pow,
    inv_inv, Real.rpow_neg hp.le, Real.rpow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_Del0_ofLp_le p) (by positivity)

local notation "site" k:max => (Fin 4 → Fin (L ^ (k + 1 - (k + 1))))
local notation "lieCell" D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

omit [NeZero N] in
/-- The adjoint on the top cells has a common bound since the cell always has one site. -/
theorem exists_norm_adjoint_top_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ T,
      ‖op ((lieCell (site n)).adjoint (lieCell (Fin 4 × site n)) T)‖ ≤ A * ‖op T‖ := by
  obtain ⟨A, hA, h⟩ := RealForm.exists_norm_adjoint_le (lieCell (Fin 4 → Fin 1))
    (lieCell (Fin 4 × (Fin 4 → Fin 1)))
  refine ⟨A, hA, fun n ↦ ?_⟩
  rw [Nat.sub_self, pow_zero]
  exact h

/-- In the compression of `S-eq:coarse-projection-term` the two derivatives cancel
both the inverse spacing and the pole of the propagator. -/
theorem norm_one_sub_levelRangeProjSymbol_top_le {A : ℝ} (hA : 0 ≤ A)
    (hadj : ∀ T, ‖LinearMap.toContinuousLinearMap
      ((RealForm.piLp (fun _ : site n ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).adjoint
        (RealForm.piLp (fun _ : Fin 4 × site n ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2)
        T)‖ ≤ A * ‖op T‖)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) :
    ‖op (1 - P.levelRangeProjSymbol n (n + 1) p)‖ ≤ 1 + A * (π ^ 2 / 4) := by
  have ha : 0 < (L : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  rw [map_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hD := P.norm_levelGaugeSymbol_top_le n p
  refine (LinearMap.norm_toCLM_comp_le hD (LinearMap.norm_toCLM_comp_le
    (P.norm_ringInverse_levelLaplacianSymbol_top_le n hp)
    ((hadj _).trans (mul_le_mul_of_nonneg_left hD hA)))).trans_eq ?_
  rw [Real.rpow_neg hp.le, Real.rpow_two]
  field_simp

end ZeroCouplingSetting

end CoreLean.WilsonLoop
