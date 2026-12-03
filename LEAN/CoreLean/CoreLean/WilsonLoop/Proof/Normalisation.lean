import CoreLean.WilsonLoop.RGConstruction

/-!
# The size of the normalisation

The logarithm of the normalisation of a loop is a sum of a term for each bond and of a term for
each corner ([WL] `prop:normalisation-structure`).  This file bounds it by the perimeter and the
number of the corners.

## Main results

* `List.norm_sum_map_le`: the norm of a sum over a list of terms of norm at most `B`.
* `CoreLean.WilsonLoop.Coefficients.norm_logKappa_le`: if the perimeter coefficients are at
  most `M` and the corner coefficients at most `Z`, then
  `|log κ_K^{(q)}(C, χ)| ≤ P_q(C) L^{K-q} M + |𝒦(C)| Z`.
* `CoreLean.WilsonLoop.Coefficients.norm_kappa_le`,
  `CoreLean.WilsonLoop.Coefficients.kappa_ne_zero`: the normalisation is not zero, and its
  modulus is at most the exponential of that bound.
* `CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero`: the product of the step factors
  of an RG construction is not zero.
-/

/-- The norm of a sum over a list of terms of norm at most `B`. -/
theorem List.norm_sum_map_le {α E : Type*} [SeminormedAddCommGroup E] (l : List α) (f : α → E)
    {B : ℝ} (hB : ∀ x ∈ l, ‖f x‖ ≤ B) : ‖(l.map f).sum‖ ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    have h1 := norm_add_le (f a) (l.map f).sum
    have h2 := hB a List.mem_cons_self
    have h3 := ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx)
    linarith

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Coefficients

variable (κ : Coefficients G) (L K q : ℕ) {n : ℕ} (C : Loop n) (π : Irrep G)

/-- The normalisation of a loop is not zero ([WL] l.129). -/
theorem kappa_ne_zero : κ.kappa L K q C π ≠ 0 := Complex.exp_ne_zero _

/-- `|log κ_K^{(q)}(C, χ)| ≤ P_q(C) L^{K-q} M + |𝒦(C)| Z` for perimeter coefficients of modulus
at most `M` and corner coefficients of modulus at most `Z`
([WL] `eq:normalisation-structure`). -/
theorem norm_logKappa_le {M Z : ℝ} (hM : ∀ v, ‖κ.m K q π v‖ ≤ M)
    (hZ : ∀ v w, ‖κ.z K q π v w‖ ≤ Z) :
    ‖κ.logKappa L K q C π‖ ≤
      C.perimeter * ((L : ℝ) ^ (K - q) * M) + C.corners.length * Z := by
  unfold logKappa
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := List.norm_sum_map_le C.orients (fun v ↦ (L ^ (K - q) : ℂ) * κ.m K q π v)
      (B := (L : ℝ) ^ (K - q) * M) fun v _ ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM v) (by positivity)
    simpa [Loop.orients, Loop.perimeter] using h
  · exact List.norm_sum_map_le C.corners (fun c ↦ κ.z K q π c.1 c.2) fun c _ ↦ hZ c.1 c.2

/-- The modulus of the normalisation is at most the exponential of the bound on its
logarithm. -/
theorem norm_kappa_le {M Z : ℝ} (hM : ∀ v, ‖κ.m K q π v‖ ≤ M)
    (hZ : ∀ v w, ‖κ.z K q π v w‖ ≤ Z) :
    ‖κ.kappa L K q C π‖ ≤
      Real.exp (C.perimeter * ((L : ℝ) ^ (K - q) * M) + C.corners.length * Z) := by
  unfold kappa
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (κ.norm_logKappa_le L K q C π hM hZ))

end Coefficients

/-- The normalisation of a loop, the product of the step factors of an RG construction, is not
zero ([WL] l.129), so that the renormalised expectation is a quotient by a nonzero number. -/
theorem RGConstruction.normalisation_ne_zero {L : ℕ} (rg : RGConstruction G L) (K q : ℕ)
    (gbar : ℝ) {n : ℕ} (C : Loop n) (π : Irrep G) : rg.normalisation K q gbar C π ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ Complex.exp_ne_zero _

end WilsonLoop

end CoreLean
