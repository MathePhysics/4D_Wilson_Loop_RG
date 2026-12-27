module

public import CoreLean.RetainedUnitForm

/-!
# The differences and the Hessian at `U = 1` have real coefficients

At the trivial configuration the transports `Ad_{U(b)}` of the covariant differences (Core
`def:differences`) are the identity, so that the differences `D_{1,μ}`, `D^*_{1,μ}` at a real
spacing `a` are real combinations of the values of a form: they commute with every real linear
map `f` of `M_N(ℂ)` applied value by value.  So do the differences `D_1`, `D_1^*` of the `1`- and
`2`-forms, and the Hessian `Δ(1) = D_1^* D_1` (Core `def:hessian`; upstream's
`RetainedUnit.hessLin_oneC`).

With `f` the conjugate transpose, the operators commute with `A ↦ A^*`
(`SequenceOperators.hessLin_one_star`); with `f` a projection onto `𝔤` along a complement, they
preserve the `𝔤`-valued forms (`WilsonLoop.hessLin_one_apply_mem`,
`SequenceOperators.preservesLie_hessLin_one`).

## Main statements

* `CoreLean.Dfw_one_map`, `CoreLean.Dbw_one_map`: the differences `D_{1,μ}`, `D^*_{1,μ}`.
* `CoreLean.D1_one_map`, `CoreLean.Ds2_one_map`: the differences of the `1`- and `2`-forms.
* `CoreLean.hessLin_one_map`: the Hessian `Δ(1)`.

## References

* Core `def:differences`, `def:hessian`.
-/

@[expose] public section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The forward difference `D_{1,μ}` commutes with the pointwise real linear maps** at a real
spacing (Core `def:differences`(i)). -/
theorem Dfw_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dfw (a : ℂ) (1 : Config N n) μ (fun x ↦ f (l x)) x = f (Dfw (a : ℂ) 1 μ l x) := by
  simp only [Dfw, Pi.one_apply, Ad_one, ← map_sub, ← Complex.ofReal_inv, Complex.coe_smul,
    map_smul]

/-- **The backward difference `D^*_{1,μ}` commutes with the pointwise real linear maps** at a real
spacing (Core `def:differences`(i)). -/
theorem Dbw_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dbw (a : ℂ) (1 : Config N n) μ (fun x ↦ f (l x)) x = f (Dbw (a : ℂ) 1 μ l x) := by
  simp only [Dbw, Config.val, Pi.one_apply, Bool.false_eq_true, ↓reduceIte, _root_.inv_one,
    Ad_one, ← map_sub, ← Complex.ofReal_inv, Complex.coe_smul, map_smul]

/-- **The difference `D_1` of the `1`-forms commutes with the pointwise real linear maps** at a
real spacing (Core `def:differences`(ii)). -/
theorem D1_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (A : Form1 N n) :
    D1 (a : ℂ) 1 (fun μ x ↦ f (A μ x)) = fun μ ν x ↦ f (D1 (a : ℂ) 1 A μ ν x) := by
  funext μ ν x
  simp only [D1, Dfw_one_map, map_sub]

/-- **The difference `D_1^*` of the `2`-forms commutes with the pointwise real linear maps** at a
real spacing (Core `def:differences`(ii)). -/
theorem Ds2_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (F : Form2 N n) :
    Ds2 (a : ℂ) 1 (fun μ ν x ↦ f (F μ ν x)) = fun μ x ↦ f (Ds2 (a : ℂ) 1 F μ x) := by
  funext μ x
  simp only [Ds2, Dbw_one_map, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rfl
  · rw [map_zero]

/-- **The Hessian `Δ(1) = D_1^* D_1` commutes with the pointwise real linear maps** at a real
spacing (Core `def:hessian`; upstream's `RetainedUnit.hessLin_oneC`). -/
theorem hessLin_one_map [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ}
    (ha : (a : ℂ) ≠ 0) (f : Mat →ₗ[ℝ] Mat) (A : Form1 N n) :
    hessLin (a : ℂ) hG ha (1 : Config N n) (fun μ x ↦ f (A μ x)) =
      fun μ x ↦ f (hessLin (a : ℂ) hG ha 1 A μ x) := by
  have h1 : (1 : Config N n) = RelativeAverage.oneC := rfl
  rw [h1, RetainedUnit.hessLin_oneC hG ha, RetainedUnit.hessLin_oneC hG ha, ← h1, D1_one_map,
    Ds2_one_map]

end CoreLean
