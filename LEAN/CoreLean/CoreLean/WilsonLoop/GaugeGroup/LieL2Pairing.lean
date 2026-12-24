module

public import CoreLean.ConcretePairing
public import CoreLean.WilsonLoop.GaugeGroup.LieL2

@[expose] public section

/-!
# The pairing of the `𝔤`-valued `1`-forms at a spacing

Upstream's pairing of the `1`-forms at the spacing `a` is `⟨A, A'⟩ = Σ_{μ,x} a⁴ tr A_μ(x) A'_μ(x)`
(`pair1`, `ConcretePairing.pairForm1`, Core `eq:pairing`).  On the `ℓ²` space of the `𝔤`-valued
`1`-forms (`LieSpace.L2`) its real part is `a⁴` times the `ℓ²` scalar product, so that a gradient
for the `ℓ²` scalar product is `a⁴` times the gradient for the pairing.

## Main statements

* `CoreLean.pair1_eq_pow_mul_pair1_one`: `⟨A, A'⟩_a = a⁴ ⟨A, A'⟩_1`.
* `CoreLean.GaugeGroup.LieSpace.inner_eq_re_pair1_one`: `⟪f, f'⟫ = Re ⟨val f, val f'⟩_1`.
* `CoreLean.GaugeGroup.LieSpace.re_pairForm1_valForm1L2`: `Re ⟨val f, val f'⟩_a = a⁴ ⟪f, f'⟫`
  for a real spacing `a`.

## References

* Core `eq:pairing`.
-/

namespace CoreLean

variable {N : ℕ}

/-- **The pairing at the spacing `a` is `a⁴` times the pairing at the spacing `1`.** -/
theorem pair1_eq_pow_mul_pair1_one {n : ℕ} [NeZero n] (a : ℂ) (A A' : Form1 N n) :
    pair1 a A A' = a ^ 4 * pair1 1 A A' := by
  simp only [pair1, pair0, one_pow, one_mul, Finset.mul_sum]

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The `ℓ²` scalar product of `𝔤`-valued `1`-forms is upstream's pairing at the spacing `1`**:
`⟪f, f'⟫ = Re ⟨val f, val f'⟩_1` (`inner_projForm1L2`). -/
theorem inner_eq_re_pair1_one (f f' : L2 hG (Fin 4 × Site n)) :
    inner ℝ f f' = (pair1 1 (valForm1L2 hG n f) (valForm1L2 hG n f')).re := by
  rw [← inner_projForm1L2, projForm1L2_valForm1L2]

/-- **The pairing of `𝔤`-valued `1`-forms at a real spacing `a` is `a⁴` times their `ℓ²` scalar
product**: `Re ⟨val f, val f'⟩_a = a⁴ ⟪f, f'⟫` for the pairing `ConcretePairing.pairForm1`. -/
theorem re_pairForm1_valForm1L2 (a : ℝ) (f f' : L2 hG (Fin 4 × Site n)) :
    (ConcretePairing.pairForm1 (a : ℂ) (valForm1L2 hG n f) (valForm1L2 hG n f')).re =
      a ^ 4 * inner ℝ f f' := by
  rw [ConcretePairing.pairForm1_apply, pair1_eq_pow_mul_pair1_one, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, inner_eq_re_pair1_one]

end GaugeGroup.LieSpace

end CoreLean
