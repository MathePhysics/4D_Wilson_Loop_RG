module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.List
public import CoreLean.WilsonLoop.RGConstruction

/-!
# The size of the normalisation

The logarithm of the normalisation of a loop is a sum of a term for each bond and of a term for
each corner ([WL] `prop:normalisation-structure`).  This file bounds it by the perimeter and the
number of the corners.

## Main results

* `CoreLean.WilsonLoop.Coefficients.norm_logKappa_le`: if the perimeter coefficients are at
  most `M` and the corner coefficients at most `Z`, then
  `|log κ_K^{(q)}(C, χ)| ≤ P_q(C) L^{K-q} M + |𝒦(C)| Z`.
* `CoreLean.WilsonLoop.Coefficients.norm_kappa_le`,
  `CoreLean.WilsonLoop.Coefficients.kappa_ne_zero`: the normalisation is not zero, and its
  modulus is at most the exponential of that bound.
* `CoreLean.WilsonLoop.RGConstruction.stepFactor_ne_zero` and
  `CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero` show that each step factor
  and their product are nonzero.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Coefficients

variable (κ : Coefficients G) (L K q : ℕ) {n : ℕ} (C : Loop n) (χ : G.carrier → ℂ)

/-- The normalisation of a loop is not zero ([WL] `eq:normalisation-product`). -/
theorem kappa_ne_zero : κ.kappa L K q C χ ≠ 0 := Complex.exp_ne_zero _

/-- `|log κ_K^{(q)}(C, χ)| ≤ P_q(C) L^{K-q} M + |𝒦(C)| Z` for perimeter coefficients of modulus
at most `M` and corner coefficients of modulus at most `Z`
([WL] `eq:normalisation-structure`). -/
theorem norm_logKappa_le {M Z : ℝ} (hM : ∀ v, ‖κ.m K q χ v‖ ≤ M)
    (hZ : ∀ v w, ‖κ.z K q χ v w‖ ≤ Z) :
    ‖κ.logKappa L K q C χ‖ ≤
      C.perimeter * ((L : ℝ) ^ (K - q) * M) + C.corners.length * Z := by
  unfold logKappa
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := List.norm_sum_le_length_mul
      (l := C.orients.map fun v ↦ (L ^ (K - q) : ℂ) * κ.m K q χ v)
      (B := (L : ℝ) ^ (K - q) * M) <| List.forall_mem_map.2 fun v _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM v) (by positivity)
    simpa [Loop.orients, Loop.perimeter] using h
  · simpa using List.norm_sum_le_length_mul
      (l := C.corners.map fun c ↦ κ.z K q χ c.1 c.2) (List.forall_mem_map.2 fun c _ ↦ hZ c.1 c.2)

/-- The modulus of the normalisation is at most the exponential of the bound on its
logarithm. -/
theorem norm_kappa_le {M Z : ℝ} (hM : ∀ v, ‖κ.m K q χ v‖ ≤ M)
    (hZ : ∀ v w, ‖κ.z K q χ v w‖ ≤ Z) :
    ‖κ.kappa L K q C χ‖ ≤
      Real.exp (C.perimeter * ((L : ℝ) ^ (K - q) * M) + C.corners.length * Z) := by
  unfold kappa
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (κ.norm_logKappa_le L K q C χ hM hZ))

end Coefficients

/-- The factor of step `j + 1` is nonzero because it is an exponential
([WL] `def:step-factor`). This holds for every index, independently of the step coefficients. -/
theorem RGConstruction.stepFactor_ne_zero {N L : ℕ} {G : GaugeGroup N}
    (rg : RGConstruction G L) (K q : ℕ) (gbar : ℝ) (j : ℕ) {n : ℕ}
    (C : Loop n) (π : Irrep G) : rg.stepFactor K q gbar j C π ≠ 0 :=
  Complex.exp_ne_zero _

/-- The normalisation of a loop, the product of the step factors of an RG construction, is not
zero ([WL] `eq:normalisation-product`), so that the renormalised expectation is a quotient by a
nonzero number. -/
theorem RGConstruction.normalisation_ne_zero {L : ℕ} (rg : RGConstruction G L) (K q : ℕ)
    (gbar : ℝ) {n : ℕ} (C : Loop n) (π : Irrep G) : rg.normalisation K q gbar C π ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ ↦ rg.stepFactor_ne_zero K q gbar j C π

end WilsonLoop

end CoreLean
