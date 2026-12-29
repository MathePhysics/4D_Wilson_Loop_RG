module

public import CoreLean.WilsonLoop.Core.CurrentTermSplit
public import CoreLean.WilsonLoop.Core.OneLoopFibreSymbol

/-!
# Fibre sums of split polarisations

## Main statements

* `smul_sum_polarisationSplitForm` commutes a normalised sum with the split along a fixed leg;
  `polarisationSplitForm_sum` is the case without the normalisation.
* `OneLoopFibreSymbol.eventually_polarisationSplitForm_torusMean_eq` expresses the split of two
  torus means as a single sum of the split fibre summands.

## Implementation notes

The normalisation is fixed by conjugation. The two vertices can be different.

## References

Supplement `S-eq:current-polarisation-split`, `S-sec:symbols`, `S-prop:current-terms` (c)–(d).
-/

@[expose] public section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- A split polarisation along a fixed leg commutes with a sum weighted by a self-adjoint
constant (Supplement `S-eq:current-polarisation-split`). -/
theorem smul_sum_polarisationSplitForm {m n ι R : Type*} [Fintype m] [CommSemiring R]
    [StarRing R] {c : R} (hc : star c = c) (s : Finset ι) (Δ : Matrix m n R)
    (τ τ' : ι → Matrix m n R) (ρ : ι → Matrix m m R) :
    c • ∑ i ∈ s, polarisationSplitForm Δ (τ i) (τ' i) (ρ i) =
      polarisationSplitForm Δ (c • ∑ i ∈ s, τ i) (c • ∑ i ∈ s, τ' i)
        (c • ∑ i ∈ s, ρ i) := by
  simp only [polarisationSplitForm, Finset.sum_add_distrib, smul_add, conjTranspose_smul, hc,
    conjTranspose_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-- The split along a fixed leg is additive in the vertices and the loop together
(Supplement `S-eq:current-polarisation-split`). -/
theorem polarisationSplitForm_sum {m n ι R : Type*} [Fintype m] [CommSemiring R] [StarRing R]
    (s : Finset ι) (Δ : Matrix m n R) (τ τ' : ι → Matrix m n R) (ρ : ι → Matrix m m R) :
    polarisationSplitForm Δ (∑ i ∈ s, τ i) (∑ i ∈ s, τ' i) (∑ i ∈ s, ρ i) =
      ∑ i ∈ s, polarisationSplitForm Δ (τ i) (τ' i) (ρ i) := by
  simpa only [one_smul] using (smul_sum_polarisationSplitForm (star_one R) s Δ τ τ' ρ).symm

/-- On large tori, the split along `Δ(p)` of the vertex and loop means is the normalised sum
of the split at each internal character (Supplement `S-sec:symbols`,
`S-eq:current-polarisation-split`). No division by the order of the external character occurs. -/
theorem OneLoopFibreSymbol.eventually_polarisationSplitForm_torusMean_eq
    {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {D M : ℝ}
    (τ ρ : OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) D M)
    (Δ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) :
    ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 →
      polarisationSplitForm (Δ (momentum q))
        (torusMean (momentumMultiples (torusMomentum q)) (τ.symbol · (torusMomentum q)) (K a))
        (torusMean (momentumMultiples (torusMomentum q)) (τ.symbol · (torusMomentum q)) (K a))
        (torusMean (momentumMultiples (torusMomentum q)) (ρ.symbol · (torusMomentum q)) (K a)) =
      ((K a : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
        polarisationSplitForm (Δ (momentum q)) (τ.fibre a q χ) (τ.fibre a q χ) (ρ.fibre a q χ) := by
  filter_upwards [τ.isSymbol.eventually_torusMean_eq, ρ.isSymbol.eventually_torusMean_eq]
    with a ht hr q hq
  rw [ht q hq, hr q hq]
  exact (smul_sum_polarisationSplitForm (by simp) _ _ (τ.fibre a q) (τ.fibre a q)
    (ρ.fibre a q)).symm

end CoreLean.WilsonLoop
