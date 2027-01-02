module

public import CoreLean.WilsonLoop.Proof.LengthsAtStep

/-!
# The period points

[WL] `lem:period-points`: the largest side `Π_{k+1}` of the cubes of the partitions used at the
steps `1, …, k + 1` is a power of `L` at most `L² M R_k`, hence divides the number `a_k` of bonds of
the lattice of the step `k` in one bond of `𝕋_q`. Consequently it divides the length of every
segment of a loop at level `q` and every period of the torus.

This file proves the arithmetic of the lemma for the cube sizes `R^{[n]}` of the stopping index:
a power `L^e` of `L` with `L^e ≤ L² M R^{[K-j]}` divides the refinement `L^{K-q-j}` of the loops
at level `q` read at the step `j` with `j_q + j ≤ K`.

## Main statements

* `CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_pow_mul`: `R^{[n+d]} ≤ L^d R^{[n]}`, the
  form of `eq:period-scale-comparison` used here.
* `CoreLean.WilsonLoop.StoppingData.pow_le_sq_mul_cubeSize_of_add`: a side `L^{e+d}` at most
  `L² M R^{[n+d]}` is, read `d` scales coarser, a side `L^e` at most `L² M R^{[n]}`.
* `CoreLean.WilsonLoop.StoppingData.pow_dvd_of_le_sq_mul_cubeSize`: a power of `L` at most
  `L² M R_k` divides `a_k = L^{j_q - q} L^{K' - k}` (`StoppingData.stepScale`).
* `CoreLean.WilsonLoop.StoppingData.pow_dvd_pow_sub_of_le_sq_mul_cubeSize`: the same in the indices
  of the chain: a power of `L` at most `L² M R^{[K-j]}` divides `L^{K-q-j}`.

## Implementation notes

The cube sizes are indexed by `n = K - j`, the number of scales below the unit scale, so that
the cube size `R_k` of the step `k ≤ K'` of [WL] is `R^{[j_q + d]}` with `d = K' - k` and
`K' = K - j_q`.

The source proves `eq:period-scale-comparison`, `L^{j-k} R_j ≤ (1 + L⁻¹) R_k`, from
`eq:tube-two-nine` and then rounds a power of `L` at most `(1 + L⁻¹) L² M R_k < L³ M R_k` down to
`L² M R_k`. Here `lem:tube-cubes`(ii) (`R_{j+1} ∈ {R_j, R_j / L}`, in Lean `cubeExp_add_le`) gives
`R^{[n+d]} ≤ L^d R^{[n]}` directly, i.e. `L^{j-k} R_j ≤ R_k`, with no rounding step.

That the period of the gases of the run is such a power of `L` (the largest side of the cubes of
the construction, bounded by `L² M R_j` at the step `j + 1` in the first paragraph of the proof of
`lem:period-points`) is not proved here: the sides `M₂` and the cubes of the walks are not
parameters of the Lean construction.

## References

[WL] `lem:period-points`, `eq:period-scale-comparison`, `lem:tube-cubes`, `lem:stopping-index`,
`eq:lengths-at-step`.
-/

public section

namespace CoreLean.WilsonLoop.StoppingData

variable {L : ℕ} {D : StoppingData L} {gbar : ℝ}

section LtOne

variable (hg : 0 < gbar) (hg1 : gbar < 1)
  (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ))
include hg hg1 hstep

/-- **[WL] `eq:period-scale-comparison`**, in the indices of the cube sizes:
`R^{[n+d]} ≤ L^d R^{[n]}`, that is `L^{j-k} R_j ≤ R_k` for the steps `j ≤ k`. It follows from
`lem:tube-cubes`(ii) applied `d` times, and is sharper than the source's bound
`L^{j-k} R_j ≤ (1 + L⁻¹) R_k` from `eq:tube-two-nine`. -/
theorem cubeSize_add_le_pow_mul (n d : ℕ) :
    D.cubeSize gbar (n + d) ≤ L ^ d * D.cubeSize gbar n := by
  have hL : 1 ≤ L := le_trans (by norm_num) D.two_le_L
  unfold cubeSize
  rw [← pow_add]
  exact Nat.pow_le_pow_right hL
    (by have := cubeExp_add_le (D := D) hg hg1 hstep n d; omega)

/-- **[WL] `lem:period-points`, the sides of the earlier steps**: a side `L^{e+d}`, in units of
the scale of index `n + d`, which is at most `L² M R^{[n+d]}`, is a side `L^e`, in units of the
scale of index `n`, at most `L² M R^{[n]}`. With `n + d` the index of a step `j` and `n` that of a
later step `k`, this is the bound `Π_{k+1} ≤ L² M R_k` from the bound `L² M R_j` of the cubes of
the step `j + 1` in units of the scale `j`. -/
theorem pow_le_sq_mul_cubeSize_of_add {n d e : ℕ}
    (h : L ^ (e + d) ≤ L ^ 2 * L ^ D.m * D.cubeSize gbar (n + d)) :
    L ^ e ≤ L ^ 2 * L ^ D.m * D.cubeSize gbar n := by
  have hpos : 0 < L ^ d := Nat.pow_pos (by have := D.two_le_L; omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc L ^ e * L ^ d = L ^ (e + d) := (pow_add _ _ _).symm
    _ ≤ L ^ 2 * L ^ D.m * D.cubeSize gbar (n + d) := h
    _ ≤ L ^ 2 * L ^ D.m * (L ^ d * D.cubeSize gbar n) :=
      Nat.mul_le_mul_left _ (cubeSize_add_le_pow_mul hg hg1 hstep n d)
    _ = L ^ 2 * L ^ D.m * D.cubeSize gbar n * L ^ d := by ring

/-- **[WL] `lem:period-points`, first sentence**: a power of `L` at most `L² M R_k` divides
`a_k = L^{j_q - q} L^{K' - k}` (`stepScale`), where `d = K' - k` and `R_k = R^{[j_q + d]}`.
The bound `L² M R_k ≤ a_k` is `eq:lengths-at-step` (`sq_mul_cubeSize_stoppingIndex_add_le`). -/
theorem pow_dvd_of_le_sq_mul_cubeSize {q d e : ℕ}
    (h : L ^ e ≤ L ^ 2 * L ^ D.m * D.cubeSize gbar (D.stoppingIndex gbar q + d)) :
    L ^ e ∣ D.stepScale gbar q d := by
  rw [stepScale, ← pow_add]
  refine pow_dvd_pow L ((Nat.pow_le_pow_iff_right D.two_le_L).1 ?_)
  rw [pow_add]
  exact h.trans (sq_mul_cubeSize_stoppingIndex_add_le hg hg1 hstep q d)

/-- **[WL] `lem:period-points`** in the indices of the chain: at the step `j` of the run at the
cutoff `K` with `j_q + j ≤ K` (the steps of the chain, at which `K - j = j_q + (K' - j)` with
`K' = K - j_q`), a power of `L` at most `L² M R^{[K-j]}` divides the refinement `L^{K-q-j}` of the
loops at level `q`, hence the length `L^{K-q-j} ℓ` of every segment and every period of the
torus. -/
theorem pow_dvd_pow_sub_of_le_sq_mul_cubeSize {K q j e : ℕ}
    (hj : D.stoppingIndex gbar q + j ≤ K)
    (h : L ^ e ≤ L ^ 2 * L ^ D.m * D.cubeSize gbar (K - j)) :
    L ^ e ∣ L ^ (K - q - j) := by
  have hq := level_le_stoppingIndex (D := D) hg hg1.le q
  have hK : K - j = D.stoppingIndex gbar q + (K - D.stoppingIndex gbar q - j) := by omega
  have hexp : K - q - j = D.stoppingIndex gbar q - q + (K - D.stoppingIndex gbar q - j) := by
    omega
  rw [hK] at h
  rw [hexp, pow_add]
  exact pow_dvd_of_le_sq_mul_cubeSize hg hg1 hstep h

end LtOne

end CoreLean.WilsonLoop.StoppingData
