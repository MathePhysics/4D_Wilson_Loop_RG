module

public import CoreLean.TacticBase
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

/-! # Bilinear forms in the values at two bonds

`lem:remainder-local` gives the quadratic part of a potential as a form `Q_{μν}` in the components `A_μ`, `A_ν`, functions
on the sites. The statement of `prop:localised-action` has a form in the values at two bonds `(μ, x)`, `(ν, y)`.
* `bondForm Q (μ, x) (ν, y) X X' = Q_{μν}(δ_x X, δ_y X')`.
* `sum_bondForm` : `Σ_{b,b'}⟨A(b), Q(b, b')A(b')⟩ = Σ_{μν}Q_{μν}(A_μ, A_ν)`.
* `norm_bondForm_le`, `bondForm_symm`. -/

noncomputable section

namespace CoreLean

variable {κ ι E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The form in the values at two bonds.** -/
def bondForm (Q : κ → κ → (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ) (b b' : κ × ι) : E →L[ℂ] E →L[ℂ] ℂ :=
  (Q b.1 b'.1).bilinearComp (ContinuousLinearMap.single ℂ (fun _ : ι => E) b.2)
    (ContinuousLinearMap.single ℂ (fun _ : ι => E) b'.2)

omit [Fintype κ] in
theorem bondForm_apply (Q : κ → κ → (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ) (b b' : κ × ι) (X X' : E) :
    bondForm Q b b' X X' = Q b.1 b'.1 (Pi.single b.2 X) (Pi.single b'.2 X') := rfl

theorem sum_bondForm (Q : κ → κ → (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ) (A : κ → ι → E) :
    ∑ b : κ × ι, ∑ b' : κ × ι, bondForm Q b b' (A b.1 b.2) (A b'.1 b'.2) = ∑ μ, ∑ ν, Q μ ν (A μ) (A ν) := by
  have hs : ∀ f : ι → E, ∑ x, Pi.single x (f x) = f := fun f => Finset.univ_sum_single f
  simp only [bondForm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  conv_rhs => rw [← hs (A μ), ← hs (A ν)]
  simp only [map_sum, sum_apply]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem norm_bondForm_le (Q : κ → κ → (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ) (b b' : κ × ι) :
    ‖bondForm Q b b'‖ ≤ ‖Q b.1 b'.1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (ContinuousLinearMap.opNorm_nonneg _) fun X X' => ?_
  have h := (Q b.1 b'.1).le_opNorm₂ (Pi.single b.2 X) (Pi.single b'.2 X')
  rwa [Pi.norm_single, Pi.norm_single] at h

omit [Fintype κ] in
theorem bondForm_symm {Q : κ → κ → (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ} (h : ∀ μ ν X Z, Q μ ν X Z = Q ν μ Z X)
    (b b' : κ × ι) (X X' : E) : bondForm Q b b' X X' = bondForm Q b' b X' X :=
  h _ _ _ _

end CoreLean

end
