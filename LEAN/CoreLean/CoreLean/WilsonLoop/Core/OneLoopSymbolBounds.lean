module

public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Bounds of the one-loop integrand from bounds of the propagator and the vertices

Supplement `S-prop:bare-polarisation`, Step 2: the singularities of the one-loop integrand are
counted from those of its factors.  The integrand `oneLoopSymbol s₀ s₁ s₁' s₂` is a trace of
products of the symbols of the propagator `s₀` and of the vertices `s₁`, `s₁'`, `s₂`, so it is
bounded by the products of their operator norms:
`‖𝓜(p', p)‖ ≲ ‖s₀(p')‖ ‖s₂(p', p)‖ + ‖s₀(p')‖ ‖s₁'(p' + p, p)‖ ‖s₀(p' + p)‖ ‖s₁(p', p)‖`.

## Main statements

* `norm_oneLoopSymbol_le` gives the pointwise estimate with explicit dimension for
  Supplement `S-prop:top-level` (e).
* `isBigO_oneLoopSymbol`: **the bound of the trace formula** by bounds of its factors, along any
  filter, in the operator norm of the symbols (`LinearMap.toContinuousLinearMap`) and the
  `L²` operator norm of the matrices.

## Implementation notes

The matrices carry the `L²` operator norm (`Matrix.Norms.L2Operator`), as in the statement of the
bound of the bare polarisation. All norms on the matrices of a fixed size are equivalent and
both estimates follow from the same bound on the entries. Only the finitely many basis
amplitudes in the trace formula need to be controlled simultaneously.
-/

@[expose] public section

open Asymptotics Filter Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Trace

variable {E W P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Add P]

private theorem norm_mul_le_of_bounds {A B : Module.End ℂ W} {a b : ℝ}
    (hA : ‖LinearMap.toContinuousLinearMap A‖ ≤ a) (hB : ‖LinearMap.toContinuousLinearMap B‖ ≤ b) :
    ‖LinearMap.toContinuousLinearMap (A * B)‖ ≤ a * b :=
  (ContinuousLinearMap.opNorm_comp_le (LinearMap.toContinuousLinearMap A)
    (LinearMap.toContinuousLinearMap B)).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

private theorem norm_trace_le_of_bound {A : Module.End ℂ W} {a : ℝ}
    (hA : ‖LinearMap.toContinuousLinearMap A‖ ≤ a) : ‖LinearMap.trace ℂ W A‖ ≤ finrank ℂ W * a :=
  LinearMap.norm_trace_le_of_norm_comp_le A (ι := LinearMap.id) Function.injective_id fun x ↦
    ((LinearMap.toContinuousLinearMap A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

-- The trace averages over a finite basis. In the asymptotic version the constants
-- may depend on the amplitude, so only these finitely many tests can be combined.
private theorem norm_oneLoopSymbol_le_of_basis {s₀ : P → Module.End ℂ W}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    {q p : P} {a b c d e : ℝ}
    (ha : ‖LinearMap.toContinuousLinearMap (s₀ q)‖ ≤ a)
    (hb : ‖LinearMap.toContinuousLinearMap (s₀ (q + p))‖ ≤ b)
    (hc : ∀ ν i,
      ‖LinearMap.toContinuousLinearMap (s₁ q p ν (stdOrthonormalBasis ℝ E i))‖ ≤ c)
    (hd : ∀ μ i,
      ‖LinearMap.toContinuousLinearMap (s₁' (q + p) p μ (stdOrthonormalBasis ℝ E i))‖ ≤ d)
    (he : ∀ μ ν i,
      ‖LinearMap.toContinuousLinearMap (s₂ q p μ ν (stdOrthonormalBasis ℝ E i))‖ ≤ e)
    (h : 0 ≤ a * e + a * d * b * c) :
    ‖oneLoopSymbol s₀ s₁ s₁' s₂ q p‖ ≤
      4 * (finrank ℂ W * (a * e + a * d * b * c)) := by
  have hdim : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  rw [← hdim]
  refine Matrix.l2_opNorm_le_card_mul_of_norm_apply_le _ fun μ ν ↦ ?_
  simp only [oneLoopSymbol, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hE : finrank ℝ E = 0
  · simp only [hE, Nat.cast_zero, inv_zero, zero_mul]
    exact mul_nonneg (by positivity) h
  rw [inv_mul_le_iff₀ (by positivity : 0 < (finrank ℝ E : ℝ))]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦
    (finrank ℂ W : ℝ) * (a * e + a * d * b * c)) ?_).trans_eq (by simp)
  intro i _
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_trace_le_of_bound (norm_mul_le_of_bounds ha (he μ ν i)))
    (norm_trace_le_of_bound (norm_mul_le_of_bounds
      (norm_mul_le_of_bounds (norm_mul_le_of_bounds ha (hd μ i)) hb) (hc ν i))))

/-- The pointwise trace bound of `S-prop:top-level` (e). Only unit amplitudes are needed.
The dimension of the internal space is explicit so that the cell may vary along a chain.
The estimate also holds for zero-dimensional amplitude spaces. -/
theorem norm_oneLoopSymbol_le {s₀ : P → Module.End ℂ W}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    {q p : P} {a b c d e : ℝ}
    (ha : ‖LinearMap.toContinuousLinearMap (s₀ q)‖ ≤ a)
    (hb : ‖LinearMap.toContinuousLinearMap (s₀ (q + p))‖ ≤ b)
    (hc : ∀ ν X, ‖X‖ = 1 → ‖LinearMap.toContinuousLinearMap (s₁ q p ν X)‖ ≤ c)
    (hd : ∀ μ X, ‖X‖ = 1 → ‖LinearMap.toContinuousLinearMap (s₁' (q + p) p μ X)‖ ≤ d)
    (he : ∀ μ ν X, ‖X‖ = 1 → ‖LinearMap.toContinuousLinearMap (s₂ q p μ ν X)‖ ≤ e)
    (h : 0 ≤ a * e + a * d * b * c) :
    ‖oneLoopSymbol s₀ s₁ s₁' s₂ q p‖ ≤
      4 * (finrank ℂ W * (a * e + a * d * b * c)) := by
  have hu := (stdOrthonormalBasis ℝ E).orthonormal.1
  exact norm_oneLoopSymbol_le_of_basis ha hb (fun ν i ↦ hc ν _ (hu i))
    (fun μ i ↦ hd μ _ (hu i)) (fun μ ν i ↦ he μ ν _ (hu i)) h

end Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [Add P] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The bound of the one-loop integrand by the bounds of the propagator and the vertices**
(Supplement `S-prop:bare-polarisation`, Step 2): along a filter on the pairs of momenta
`(p', p) = (x' y, x y)`, if the propagators `s₀(p')` and `s₀(p' + p)` are `O(w₀)` and `O(w₀')`,
and the vertices `s₁(p', p)`, `s₁'(p' + p, p)` and `s₂(p', p)` are `O(w₁)`, `O(w₁')` and `O(w₂)`,
in operator norm, then the integrand `oneLoopSymbol s₀ s₁ s₁' s₂ p' p` is
`O(|w₀ w₂| + |w₀ w₁' w₀' w₁|)`: the tadpole and the bubble. -/
theorem isBigO_oneLoopSymbol {α : Type*} {l : Filter α} {s₀ : P → Module.End ℂ W}
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W} {x' x : α → P}
    {w₀ w₀' w₁ w₁' w₂ : α → ℝ}
    (h₀ : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y))) =O[l] w₀)
    (h₀' : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y + x y))) =O[l] w₀')
    (h₁ : ∀ ν X, (fun y ↦ LinearMap.toContinuousLinearMap (s₁ (x' y) (x y) ν X)) =O[l] w₁)
    (h₁' : ∀ μ X,
      (fun y ↦ LinearMap.toContinuousLinearMap (s₁' (x' y + x y) (x y) μ X)) =O[l] w₁')
    (h₂ : ∀ μ ν X,
      (fun y ↦ LinearMap.toContinuousLinearMap (s₂ (x' y) (x y) μ ν X)) =O[l] w₂) :
    (fun y ↦ oneLoopSymbol s₀ s₁ s₁' s₂ (x' y) (x y)) =O[l]
      fun y ↦ ‖w₀ y * w₂ y‖ + ‖w₀ y * w₁' y * w₀' y * w₁ y‖ := by
  let u := stdOrthonormalBasis ℝ E
  let v₁ := fun y (a : Fin 4 × Fin (finrank ℝ E)) ↦
    LinearMap.toContinuousLinearMap (s₁ (x' y) (x y) a.1 (u a.2))
  let v₁' := fun y (a : Fin 4 × Fin (finrank ℝ E)) ↦
    LinearMap.toContinuousLinearMap (s₁' (x' y + x y) (x y) a.1 (u a.2))
  let v₂ := fun y (a : Fin 4 × Fin 4 × Fin (finrank ℝ E)) ↦
    LinearMap.toContinuousLinearMap (s₂ (x' y) (x y) a.1 a.2.1 (u a.2.2))
  have hv₁ : v₁ =O[l] w₁ := isBigO_pi.2 fun a ↦ h₁ a.1 (u a.2)
  have hv₁' : v₁' =O[l] w₁' := isBigO_pi.2 fun a ↦ h₁' a.1 (u a.2)
  have hv₂ : v₂ =O[l] w₂ := isBigO_pi.2 fun a ↦ h₂ a.1 a.2.1 (u a.2.2)
  have ht := h₀.norm_left.mul hv₂.norm_left
  have hb := ((h₀.norm_left.mul hv₁'.norm_left).mul h₀'.norm_left).mul hv₁.norm_left
  refine (IsBigO.of_norm_le ?_).trans
    (((ht.add_add hb).const_mul_left (finrank ℂ W : ℝ)).const_mul_left 4)
  intro y
  exact norm_oneLoopSymbol_le_of_basis le_rfl le_rfl
    (fun ν i ↦ norm_le_pi_norm (v₁ y) (ν, i))
    (fun μ i ↦ norm_le_pi_norm (v₁' y) (μ, i))
    (fun μ ν i ↦ norm_le_pi_norm (v₂ y) (μ, ν, i)) (by positivity)

end CoreLean.WilsonLoop
