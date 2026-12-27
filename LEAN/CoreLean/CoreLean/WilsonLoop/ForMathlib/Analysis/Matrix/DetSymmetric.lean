module

public import Mathlib.Analysis.Matrix.PosDef
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.StarDotProduct

/-!
# The determinant of a complex symmetric matrix against a real positive definite one

If `A` is a complex symmetric matrix and `R` a real positive definite one with
`|⟨x, A x⟩| ≤ κ ⟨x, R x⟩` for the real vectors `x`, then `|det A| ≤ κⁿ det R`
(`Matrix.norm_det_le_pow_mul_det`).  An eigenvalue `μ` of `R⁻¹ A` with the eigenvector
`z = x + i y` satisfies `μ (⟨x, R x⟩ + ⟨y, R y⟩) = ⟨x, A x⟩ + ⟨y, A y⟩`, by the symmetry of `A`
(`Matrix.star_dotProduct_mulVec_eq_add_re_im`), so that `|μ| ≤ κ`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:activity-term` (the proof, step E: the
  bound of `|det Q|^{1/2} det(Q₁ - α')^{-1/2}`), through `Core/ComplexGaussianBound.lean`.
-/

@[expose] public section

open Matrix Complex

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The determinant of a complex symmetric matrix against a real positive definite one**: if
`|⟨x, A x⟩| ≤ κ ⟨x, R x⟩` for every real `x`, then `|det A| ≤ κⁿ det R`. -/
theorem norm_det_le_pow_mul_det {A : Matrix ι ι ℂ} (hA : A.IsSymm) {R : Matrix ι ι ℝ}
    (hR : R.PosDef) {κ : ℝ}
    (h : ∀ x : ι → ℝ, ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (x i : ℂ))‖ ≤
      κ * (x ⬝ᵥ (R *ᵥ x))) :
    ‖A.det‖ ≤ κ ^ Fintype.card ι * R.det := by
  set Rc : Matrix ι ι ℂ := R.map (algebraMap ℝ ℂ)
  have hdet : Rc.det = (R.det : ℂ) := (RingHom.map_det (algebraMap ℝ ℂ) R).symm
  have hRc : IsUnit Rc.det := by
    rw [hdet, isUnit_iff_ne_zero]
    exact_mod_cast hR.det_pos.ne'
  have hsymm : Rc.IsSymm := (show R.IsSymm by simpa [IsSymm] using hR.isHermitian.eq).map _
  have hq : ∀ x : ι → ℝ, (fun i ↦ (x i : ℂ)) ⬝ᵥ (Rc *ᵥ fun i ↦ (x i : ℂ)) =
      ((x ⬝ᵥ (R *ᵥ x) : ℝ) : ℂ) := fun x ↦ by
    simp [Rc, dotProduct, mulVec]
  have hstar : ∀ x : ι → ℝ, star (fun i ↦ (x i : ℂ)) = fun i ↦ (x i : ℂ) := fun x ↦
    funext fun i ↦ by simp
  have key := (toLin' (Rc⁻¹ * A)).norm_algebraMap_det_le_pow (Ω := ℂ) (r := κ) fun μ hμ ↦ by
    rw [Algebra.algebraMap_self, Polynomial.map_id] at hμ
    obtain ⟨z, hz⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2
      (Polynomial.mem_roots'.1 hμ).2).exists_hasEigenvector
    have hAz : A *ᵥ z = μ • (Rc *ᵥ z) := by
      have h1 := hz.apply_eq_smul
      rw [toLin'_apply, ← mulVec_mulVec] at h1
      rw [← mulVec_smul, ← h1, mulVec_mulVec, mul_nonsing_inv _ hRc, one_mulVec]
    have h2 := congrArg (star z ⬝ᵥ ·) hAz
    simp only [dotProduct_smul, smul_eq_mul, star_dotProduct_mulVec_eq_add_re_im hA,
      star_dotProduct_mulVec_eq_add_re_im hsymm, hstar, hq] at h2
    have hpos : 0 < (fun i ↦ (z i).re) ⬝ᵥ (R *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (R *ᵥ fun i ↦ (z i).im) := by
      have h0 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (R *ᵥ x) := fun x ↦ by
        simpa using hR.posSemidef.dotProduct_mulVec_nonneg x
      have h0' : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (R *ᵥ x) := fun x hx ↦ by
        simpa using hR.dotProduct_mulVec_pos hx
      by_cases hre : (fun i ↦ (z i).re) = 0
      · refine add_pos_of_nonneg_of_pos (h0 _) (h0' _ fun him ↦ hz.2 (funext fun i ↦ ?_))
        exact Complex.ext (congrFun hre i) (congrFun him i)
      · exact add_pos_of_pos_of_nonneg (h0' _ hre) (h0 _)
    refine le_of_mul_le_mul_right ?_ hpos
    calc ‖μ‖ * _ = ‖μ * (((fun i ↦ (z i).re) ⬝ᵥ (R *ᵥ fun i ↦ (z i).re) : ℝ) +
          ((fun i ↦ (z i).im) ⬝ᵥ (R *ᵥ fun i ↦ (z i).im) : ℝ))‖ := by
          rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      _ ≤ _ := by
          rw [← h2, mul_add]
          exact (norm_add_le _ _).trans (add_le_add (h _) (h _))
  rw [Algebra.algebraMap_self, RingHom.id_apply, LinearMap.det_toLin', det_mul,
    det_nonsing_inv, Ring.inverse_eq_inv', hdet, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hR.det_pos.le, Module.finrank_fintype_fun_eq_card] at key
  rwa [inv_mul_le_iff₀ hR.det_pos, mul_comm] at key

end Matrix
