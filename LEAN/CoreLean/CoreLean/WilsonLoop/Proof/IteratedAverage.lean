module

public import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# The iterated average and the integrals of the densities after `k` steps

The density after `k` steps of the renormalisation group is obtained from the bare density by
`k` applications of the renormalisation transformation `T` (and of the `R`-operations, which
are not formalised here).  Each application of `T` is the image under the block average, so the
image after `k` steps is the image under the `k`-fold average `M^k`, and it has the total mass
of the bare density (Core, `thm:inductive`(i); [WL] `sec:two-integrals`).  For the numerator
`N₀ = W_𝒞 ϱ₀` the same holds, so that the expectation is the quotient of the total masses of
the two images at every step ([WL] `eq:two-integrals`, `eq:numerator-integral`).

## Main definitions

* `CoreLean.WilsonLoop.fineSize L n k`: the number `L^k n` of sites per side of the lattice
  `k` steps finer than the lattice with `n` sites per side, defined by recursion so that the
  lattice `k + 1` steps finer is the lattice with `L` times as many sites per side as the
  lattice `k` steps finer.
* `CoreLean.WilsonLoop.averagePow k`: the `k`-fold average `M^k`, a map from the gauge fields
  of the lattice `k` steps finer to those of the lattice with `n` sites per side (Core,
  `def:average`, the average of order `k`).
* `CoreLean.WilsonLoop.renormPow k`: the `k`-fold renormalisation transformation `T^k`.

## Main results

* `CoreLean.WilsonLoop.renormPow_succ`: `T^{k+1} ϱ = T^k (T ϱ)`.
* `CoreLean.WilsonLoop.renormPow_apply_univ`: `T^k` preserves the total mass.
* `CoreLean.WilsonLoop.expect_eq_renormPow_div`: `𝔼_K[f] = (T^k N₀)(𝕋) / (T^k ϱ₀)(𝕋)` for every
  `k`.
* `CoreLean.WilsonLoop.averagePow_succ'`: `M^{k+1} = M ∘ M^k`, the last step of the iterate
  being a block average (`CoreLean.WilsonLoop.averagePow_succ` peels off the first step).
* `CoreLean.WilsonLoop.averagePow_cast`: `M^k` commutes with the transport
  `CoreLean.WilsonLoop.GField.cast` along an equality of sizes.

## Implementation notes

* The `R`-operation and the factors `F_{n+1}` of Core, `thm:inductive`, also preserve the
  total mass (Core, `lem:r-integrals`), but they are not defined here.  The densities of this
  file are therefore those of the pure block-spin transformation.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The number `L^k n` of sites per side of the lattice `k` steps finer than the lattice with
`n` sites per side. -/
def fineSize (L n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => L * fineSize L n k

@[simp] theorem fineSize_zero (L n : ℕ) : fineSize L n 0 = n := rfl

theorem fineSize_succ (L n k : ℕ) : fineSize L n (k + 1) = L * fineSize L n k := rfl

/-- The lattice `k` steps finer has `L^k n` sites per side. -/
theorem fineSize_eq (L n k : ℕ) : fineSize L n k = L ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih => rw [fineSize_succ, ih, pow_succ]; ring

instance (L n k : ℕ) [NeZero L] [NeZero n] : NeZero (fineSize L n k) :=
  ⟨by rw [fineSize_eq]; exact mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne n)⟩

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L] {n : ℕ} [NeZero n]

/-- The `k`-fold average `M^k` of the gauge fields of the lattice `k` steps finer
(Core, `def:average`, the average of order `k`). -/
def averagePow : (k : ℕ) → GField G (fineSize L n k) → GField G n
  | 0 => id
  | k + 1 => fun V ↦ averagePow k (blockAverage G hr L V)

@[simp] theorem averagePow_zero : averagePow G hr L (n := n) 0 = id := rfl

theorem averagePow_succ (k : ℕ) (V : GField G (fineSize L n (k + 1))) :
    averagePow G hr L (k + 1) V = averagePow G hr L k (blockAverage G hr L V) := rfl

/-- The `k`-fold average is measurable. -/
theorem measurable_averagePow (k : ℕ) : Measurable (averagePow G hr L (n := n) k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact ih.comp (measurable_blockAverage G hr L)

/-- **The `k`-fold average of the trivial gauge field is trivial** (Core, `def:average`;
`blockAverage_one`). -/
@[simp]
theorem averagePow_one (k : ℕ) : averagePow G hr L (n := n) k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (averagePow G hr L k) (blockAverage_one G hr L)).trans ih

/-- The `k`-fold renormalisation transformation `T^k`: the image under `M^k`. -/
def renormPow (k : ℕ) (ϱ : Measure (GField G (fineSize L n k))) : Measure (GField G n) :=
  ϱ.map (averagePow G hr L k)

@[simp] theorem renormPow_zero (ϱ : Measure (GField G (fineSize L n 0))) :
    renormPow G hr L 0 ϱ = ϱ := by
  rw [renormPow, averagePow_zero]
  exact Measure.map_id

/-- `T^{k+1} ϱ = T^k (T ϱ)`. -/
theorem renormPow_succ (k : ℕ) (ϱ : Measure (GField G (fineSize L n (k + 1)))) :
    renormPow G hr L (k + 1) ϱ = renormPow G hr L k (renorm G hr L ϱ) := by
  unfold renormPow renorm
  exact (Measure.map_map (measurable_averagePow G hr L k) (measurable_blockAverage G hr L)).symm

/-- `T^k` preserves the total mass. -/
@[simp]
theorem renormPow_apply_univ (k : ℕ) (ϱ : Measure (GField G (fineSize L n k))) :
    renormPow G hr L k ϱ Set.univ = ϱ Set.univ := by
  rw [renormPow, Measure.map_apply (measurable_averagePow G hr L k) MeasurableSet.univ,
    Set.preimage_univ]

/-- The `k`-fold renormalisation transformation on complex measures. -/
def renormPowComplex (k : ℕ) (ν : ComplexMeasure (GField G (fineSize L n k))) :
    ComplexMeasure (GField G n) :=
  ν.map (averagePow G hr L k)

/-- The `k`-fold transformation preserves the total mass of a complex measure. -/
@[simp]
theorem renormPowComplex_apply_univ (k : ℕ) (ν : ComplexMeasure (GField G (fineSize L n k))) :
    renormPowComplex G hr L k ν Set.univ = ν Set.univ := by
  rw [renormPowComplex, VectorMeasure.map_apply _ (measurable_averagePow G hr L k)
    MeasurableSet.univ, Set.preimage_univ]

/-- The expectation at the cutoff `k` steps below the lattice with `n` sites per side is the
quotient of the total masses of the images of the numerator `N₀ = f ϱ₀ dU` and of the bare
density `ϱ₀ dU` under `T^k` ([WL] `eq:two-integrals` and `eq:numerator-integral`, with the
pure block-spin transformation in place of the construction). -/
theorem expect_eq_renormPow_div (k : ℕ) (β : ℝ) {f : GField G (fineSize L n k) → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G (fineSize L n k))) :
    expect G (fineSize L n k) β f =
      renormPowComplex G hr L k (bareComplexMeasure G (fineSize L n k) β f) Set.univ /
        ((renormPow G hr L k (bareMeasure G (fineSize L n k) β) Set.univ).toReal : ℂ) := by
  rw [renormPowComplex_apply_univ, renormPow_apply_univ, bareComplexMeasure_apply_univ G _ β hf,
    bareMeasure_apply_univ, ENNReal.toReal_ofReal (partitionFunction_pos G β).le,
    expect_eq_numerator_div]

end WilsonLoop

namespace WilsonLoop

variable {N : ℕ}

/-! ### Transport along an equality of sizes and the last step -/

section Succ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L]

/-- The iterated average commutes with the transport along an equality of sizes. -/
theorem averagePow_cast {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') (k : ℕ)
    (V : GField G (fineSize L m k)) :
    averagePow G hr L k (V.cast (congrArg (fineSize L · k) h)) =
      (averagePow G hr L k V).cast h := by
  subst h
  rfl

omit [NeZero L] in
/-- The lattice `k + 1` steps finer than the lattice with `n` sites per side is the lattice `k`
steps finer than the lattice with `L n` sites per side. -/
theorem fineSize_succ_eq (n k : ℕ) : fineSize L n (k + 1) = fineSize L (L * n) k := by
  rw [fineSize_eq, fineSize_eq, pow_succ, mul_assoc]

/-- **`M^{k+1} = M ∘ M^k`**: the last step of the iterated average is a block average. -/
theorem averagePow_succ' {n : ℕ} [NeZero n] (k : ℕ) (V : GField G (fineSize L n (k + 1))) :
    averagePow G hr L (k + 1) V =
      blockAverage G hr L (averagePow G hr L (n := L * n) k (V.cast (fineSize_succ_eq L n k))) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [averagePow_succ, ih, averagePow_succ]
    congr 2
    exact (blockAverage_cast hr L (fineSize_succ_eq L n k) V).symm

end Succ

end WilsonLoop

end CoreLean
