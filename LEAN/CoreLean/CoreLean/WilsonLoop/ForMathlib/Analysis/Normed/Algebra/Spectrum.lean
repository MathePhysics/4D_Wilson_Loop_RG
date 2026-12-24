module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

/-!
# The spectrum lies within `‖a - c‖` of `c`

In a complete normed algebra `A` with `‖1‖ = 1`, every point `z` of the spectrum of `a` satisfies
`‖z - c‖ ≤ ‖a - c‖` for every scalar `c`: `z - c` lies in the spectrum of `a - c`
(`spectrum.sub_singleton_eq`), and the spectrum lies in the closed ball of radius `‖a - c‖`
(`spectrum.norm_le_norm_of_mem`).  For a unitary `u` and `c = 1` this bounds the spectral angles of
`u` by `‖u - 1‖` ([WL], proof of `lem:near-one`).

## Main statements

* `spectrum.norm_sub_le_norm_sub_algebraMap`: `‖z - c‖ ≤ ‖a - algebraMap c‖` for `z ∈ σ(a)`.
* `spectrum.norm_sub_one_le_norm_sub_one`: `‖z - 1‖ ≤ ‖a - 1‖` for `z ∈ σ(a)`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Algebra/Spectrum.lean`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), proof of `lem:near-one`.
-/

namespace spectrum

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  [NormOneClass A]

/-- **The spectrum of `a` lies within `‖a - c‖` of `c`**: `‖z - c‖ ≤ ‖a - c‖` for `z ∈ σ(a)` and
every scalar `c`. -/
theorem norm_sub_le_norm_sub_algebraMap {a : A} {z : 𝕜} (hz : z ∈ spectrum 𝕜 a) (c : 𝕜) :
    ‖z - c‖ ≤ ‖a - algebraMap 𝕜 A c‖ :=
  norm_le_norm_of_mem (sub_singleton_eq a c ▸ Set.sub_mem_sub hz rfl)

/-- **The spectrum of `a` lies within `‖a - 1‖` of `1`**: `‖z - 1‖ ≤ ‖a - 1‖` for `z ∈ σ(a)`. -/
theorem norm_sub_one_le_norm_sub_one {a : A} {z : 𝕜} (hz : z ∈ spectrum 𝕜 a) :
    ‖z - 1‖ ≤ ‖a - 1‖ := by
  simpa using norm_sub_le_norm_sub_algebraMap hz 1

end spectrum
