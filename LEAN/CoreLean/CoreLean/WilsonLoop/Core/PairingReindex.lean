module

public import CoreLean.CriticalConcrete

@[expose] public section

/-!
# Weighted pairings along an equivalence of the index sets

Upstream's weighted pairing `wpair w f g = Σ_i w_i tr f(i) g(i)` of matrix-valued functions
(`CoreLean.ConcretePairing.wpair`) and its form `pairF a` with the weights `a_i⁴`
(`CoreLean.CriticalConcrete.pairF`, the pairings `(·,·)_w` of Core `def:operators`(iii)) are
transported along an equivalence `e : ι ≃ ι'` of the index sets: the functions become `f ∘ e.symm`,
the weights `w' ∘ e`.  When the spacings are multiplied by `t` along `e` (a dilation of a sequence
of domains, `Core/SeqDomDilation.lean`), the pairing is multiplied by `t⁴`.

## Main statements

* `CoreLean.ConcretePairing.wpair_comp_symm`: the pairing of the transported functions is the
  pairing with the transported weights.
* `CoreLean.CriticalConcrete.pairF_comp_symm`: with `a'_{e i} = t a_i`, the pairing `pairF a'` of
  the transported functions is `t⁴ pairF a`.

## References

* Core, `def:operators`(iii).
-/

noncomputable section

namespace CoreLean

/-- The weighted pairing `Σ_i w'_i tr f(i) g(i)` of functions transported along an equivalence
`e` of the index sets is the pairing with the weights `w' ∘ e`. -/
theorem ConcretePairing.wpair_comp_symm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {N : ℕ} (e : ι ≃ ι') (w' : ι' → ℂ) (f g : ι → Matrix (Fin N) (Fin N) ℂ) :
    ConcretePairing.wpair w' (f ∘ e.symm) (g ∘ e.symm) = ConcretePairing.wpair (w' ∘ e) f g := by
  simp only [ConcretePairing.wpair_apply, Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun x ↦ by simp

/-- The pairing `Σ_i a'_i⁴ tr f(i) g(i)` of functions transported along an equivalence `e` of the
index sets with `a'_{e i} = t a_i` is `t⁴` times the pairing with the spacings `a`. -/
theorem CriticalConcrete.pairF_comp_symm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {N : ℕ} (e : ι ≃ ι') {a : ι → ℝ} {a' : ι' → ℝ} {t : ℝ} (ha : ∀ i, a' (e i) = t * a i)
    (f g : ι → Matrix (Fin N) (Fin N) ℂ) :
    CriticalConcrete.pairF a' (f ∘ e.symm) (g ∘ e.symm) =
      ((t ^ 4 : ℝ) : ℂ) * CriticalConcrete.pairF a f g := by
  simp only [CriticalConcrete.pairF]
  rw [ConcretePairing.wpair_comp_symm]
  simp only [ConcretePairing.wpair_apply, Function.comp_apply, ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

end CoreLean
