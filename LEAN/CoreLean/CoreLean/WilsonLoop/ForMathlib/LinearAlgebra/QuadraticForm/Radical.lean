module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The radical and the rank of a quadratic form, and perturbations of low rank

The rank of a quadratic form `K` on a finite-dimensional space `E` is the codimension of its
radical (`QuadraticMap.radical`), so that "rank at most `r`" is `dim E ≤ r + dim (rad K)`.

## Main statements

* `QuadraticMap.finrank_le_finrank_add_finrank_radical_comp`: the rank of `Q ∘ L`, `L : E → F`
  linear, is at most `dim F`.
* `QuadraticMap.PosDef.sub_of_le_mul`: `Q - K` is positive definite if `K ≤ θ Q`, `θ < 1`.
* `QuadraticMap.PosDef.exists_apply_le_sub_and_det_eq`: if `K ≤ θ Q`, `θ < 1`, there is a linear
  map `S` with `Q ∘ S ≤ Q - K` and `det S = (1 - θ)^{r/2}`, `r` the rank of `K`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:activity-term` (the proof, step E), through
  `ForMathlib/Probability/GaussianFormExp.lean`.
-/

@[expose] public section

open Module

namespace QuadraticMap

/-- **The rank of a pulled back quadratic map** `Q ∘ L`, `L : E → F` linear, is at most `dim F`:
its radical contains the kernel of `L`. -/
theorem finrank_le_finrank_add_finrank_radical_comp {K E F P : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup P] [Module K P] (Q : QuadraticMap K F P) (L : E →ₗ[K] F) :
    finrank K E ≤ finrank K F + finrank K (Q.comp L).radical := by
  have h : LinearMap.ker L ≤ (Q.comp L).radical := fun x hx ↦ by
    simp [mem_radical_iff', LinearMap.mem_ker.1 hx]
  rw [← L.finrank_range_add_finrank_ker]
  exact add_le_add (Submodule.finrank_le _) (Submodule.finrank_mono h)

/-- If `K ≤ θ Q` with `θ < 1` and `Q` positive definite, then `Q - K ≥ (1 - θ) Q` is positive
definite. -/
theorem PosDef.sub_of_le_mul {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] {Q K : QuadraticForm R M} (hQ : Q.PosDef) {θ : R} (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) : (Q - K).PosDef := fun x hx ↦ by
  rw [sub_apply]
  nlinarith [hK x, hQ x hx]

/-- **The change of variables of a form of low rank**: if `K ≤ θ Q`, `θ < 1`, there is a linear map
`S` with `Q ∘ S ≤ Q - K` and `det S = (1 - θ)^{r/2}`, `r` the rank of `K`: the identity on the
radical of `K` and `√(1 - θ)` on its orthogonal complement for `Q`. -/
theorem PosDef.exists_apply_le_sub_and_det_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {Q K : QuadraticForm ℝ E} (hQ : Q.PosDef) {θ : ℝ} (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) :
    ∃ S : E →ₗ[ℝ] E, (∀ x, Q (S x) ≤ Q x - K x) ∧
      LinearMap.det S = √(1 - θ) ^ (finrank ℝ E - finrank ℝ K.radical) := by
  set B : LinearMap.BilinForm ℝ E := associated Q
  have hB : B.IsRefl := fun x y h ↦ (associated_isSymm ℝ Q y x).trans h
  set N := K.radical
  have hN : (B.restrict N).Nondegenerate := by
    have h := (hQ.comp_of_injective N.injective_subtype).nondegenerate_associated
    rwa [associated_comp] at h
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB hN
  refine ⟨LinearMap.ofIsCompl hc (N.subtype ∘ₗ LinearMap.id)
    ((B.orthogonal N).subtype ∘ₗ (√(1 - θ) • LinearMap.id)), fun x ↦ ?_, ?_⟩
  · obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have hnw : B n w = 0 := hw n hn
    have hwn : B w n = 0 := hB _ _ hnw
    have e : ∀ a : ℝ, Q (n + a • w) = Q n + a ^ 2 * Q w := fun a ↦ by
      simp only [← associated_eq_self_apply ℝ Q, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      change B n n + a * B w n + a * (B n w + a * B w w) = B n n + a ^ 2 * B w w
      rw [hnw, hwn]
      ring
    have h1 := e 1
    rw [one_smul] at h1
    rw [map_add, LinearMap.ofIsCompl_apply_left hc ⟨n, hn⟩,
      LinearMap.ofIsCompl_apply_right hc ⟨w, hw⟩]
    change Q (n + √(1 - θ) • w) ≤ _
    rw [e, h1, (mem_radical_iff'.1 hn).2 w, Real.sq_sqrt (by linarith)]
    linarith [hK w]
  · rw [LinearMap.det_ofIsCompl, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id, one_mul,
      mul_one, ← Submodule.finrank_add_eq_of_isCompl hc, Nat.add_sub_cancel_left]

end QuadraticMap
