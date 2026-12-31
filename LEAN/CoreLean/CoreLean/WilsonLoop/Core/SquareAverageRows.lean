module

public import CoreLean.LevelsBridge
public import CoreLean.WilsonLoop.Core.CurlAverageTranspose
public import CoreLean.WilsonLoop.Core.LinfDist

/-!
# The rows of the square average at the trivial configuration

At the trivial configuration the average of a `2`-form (Supplement, `eq:two-form-average`) is
the mean `Q^♭` without transports of the proof of `lem:two-lattice-products`.  A fine plaquette
with the first corner `z` lies in the squares `□_x` of exactly the `L²` sites
`x = z - s e_ν - t e_κ`, `s, t < L`.  Reading the average at the corner `y + d` from the fine side
therefore gives each `z` a probability distribution on the coarse sites: the mean of the point
masses at `y(x) - d`, with `y(x)` the block of `x`.

## Main definitions

* `CoreLean.MultiscaleAverages.squareAverageRow`: the weight of the coarse site `y` in the row of
  the fine corner `z`.

## Main statements

* `CoreLean.MultiscaleAverages.squareAverageRow_nonneg`,
  `CoreLean.MultiscaleAverages.sum_squareAverageRow`: each row is a probability distribution.
* `CoreLean.MultiscaleAverages.dinf_le_of_squareAverageRow_ne_zero`: its range.
* `CoreLean.MultiscaleAverages.Q2step_one_apply_ofs`: the shifted average is `L⁻⁴` times the sum
  over the fine corners with these weights.
* `CoreLean.MultiscaleAverages.exists_Q2step_one_rows`: the four properties together.

## Implementation notes

Coarse sites which coincide, on a short torus or for `ν = κ`, are counted with multiplicity, so
neither a lower bound of the torus nor `ν ≠ κ` is needed.  The rows do not depend on the values
which are averaged, nor on the size of the matrices.

## References

* Supplement, `lem:two-lattice-products` (the two means), `lem:curl-average` (the transposes),
  `eq:two-form-average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open AxialStraightLattice BlockPaths LatticePaths RegularAverages RetainedUnit WilsonLoop Blocks

variable {N h m k j : ℕ}

local notation "Coarse" => nn h m k (j + 1)
local notation "Fine" => nn h m k j
local notation "Ln" => (2 * h + 1 : ℕ)
local notation "Lr" => ((2 * h + 1 : ℕ) : ℝ)

/-- A coarse site shifted by `-d` is `y` exactly if it is `y + d`. -/
private theorem ofs_neg_eq_iff {n : ℕ} [NeZero n] {b y : Site n} {d : Fin 4 → ℤ} :
    ofs b (-d) = y ↔ b = ofs y d := by
  constructor <;> rintro rfl <;>
    simp only [LatticePaths.ofs_ofs, neg_add_cancel, add_neg_cancel, LatticePaths.ofs_zero]

/-- **The row of the square average** (Supplement, the two means in the proof of
`lem:two-lattice-products`): the weight at `y` of the mean, over the `L²` sites
`x = z - s e_ν - t e_κ` whose squares `□_x` contain the plaquette with the first corner `z`, of the
point masses at `y(x) - d`, with `y(x)` the block of `x`. -/
def squareAverageRow (hj : j < k) (ν κ : Fin 4) (d : Fin 4 → ℤ) (z : Site Fine)
    (y : Site Coarse) : ℝ :=
  (Lr ^ 2)⁻¹ * ∑ s ∈ range Ln, ∑ t ∈ range Ln,
    if ofs (blockIndex hj (z - s • unit _ ν - t • unit _ κ)) (-d) = y then 1 else 0

variable (hj : j < k) (ν κ : Fin 4) (d : Fin 4 → ℤ)

theorem squareAverageRow_nonneg (z : Site Fine) (y : Site Coarse) :
    0 ≤ squareAverageRow hj ν κ d z y :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> simp)

/-- The sum of a function against a row is its mean over the `L²` inverse shifts. -/
theorem sum_squareAverageRow_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (z : Site Fine)
    (f : Site Coarse → M) :
    ∑ y, squareAverageRow hj ν κ d z y • f y =
      (Lr ^ 2)⁻¹ • ∑ s ∈ range Ln, ∑ t ∈ range Ln,
        f (ofs (blockIndex hj (z - s • unit _ ν - t • unit _ κ)) (-d)) := by
  simp only [squareAverageRow, mul_smul, ← smul_sum, sum_smul, ite_smul, one_smul, zero_smul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

/-- Each row has the total weight one. -/
theorem sum_squareAverageRow (z : Site Fine) : ∑ y, squareAverageRow hj ν κ d z y = 1 := by
  have hL : Lr ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := sum_squareAverageRow_smul hj ν κ d z fun _ ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one, sum_const, card_range, nsmul_eq_mul] at e
  rw [e, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hL)]

variable {ν κ d}

/-- A row charges only the shifted blocks of the `L²` sites whose squares contain `z`. -/
theorem exists_of_squareAverageRow_ne_zero {z : Site Fine} {y : Site Coarse}
    (hy : squareAverageRow hj ν κ d z y ≠ 0) :
    ∃ s < Ln, ∃ t < Ln, ofs (blockIndex hj (z - s • unit _ ν - t • unit _ κ)) (-d) = y := by
  obtain ⟨s, hs, hy⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hy)
  obtain ⟨t, ht, hy⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact ⟨s, mem_range.1 hs, t, mem_range.1 ht, by_contra fun hn ↦ hy (ite_eq_right hn)⟩

/-- **The range of a row** (Supplement, the proof of `lem:two-lattice-products`), in fine lattice
units: the offset of `z` from `L y` is the sum of `L d`, of the offset of `x` from the centre of its
block, at most `h`, and of the two shifts, at most `L - 1` each. -/
theorem dinf_le_of_squareAverageRow_ne_zero {D : ℕ} (hd : ∀ i, |d i| ≤ D) {z : Site Fine}
    {y : Site Coarse} (hy : squareAverageRow hj ν κ d z y ≠ 0) :
    dinf z (up h m k j y) ≤ (D + 3) * Ln := by
  obtain ⟨s, hs, t, ht, hb⟩ := exists_of_squareAverageRow_ne_zero hj hy
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (z - s • unit _ ν - t • unit _ κ)
  have hz : z = ofs (up h m k j y) ((fun σ ↦ Lz h * d σ) + (offP h x + Pi.single ν (s : ℤ) +
      Pi.single κ (t : ℤ))) := by
    rw [← LatticePaths.ofs_ofs, ← LevelsBridge.up_ofs h m k j hj, ← ofs_neg_eq_iff.1 hb,
      ← RelativeAverage.ofs_add_nsmul, ← RelativeAverage.ofs_add_nsmul, ← hx]
    abel
  refine dinf_le_iff.2 fun i ↦ ?_
  rw [hz, ofs, Pi.add_apply, add_sub_cancel_left]
  refine (cd_intCast_le _).trans ?_
  have hxi := offP_inM h x i
  have hdi : |Lz h * d i| ≤ Lz h * D := by
    rw [abs_mul, abs_of_nonneg (by simp only [Lz]; positivity)]
    exact mul_le_mul_of_nonneg_left (hd i) (by simp only [Lz]; positivity)
  have shift {r : ℕ} (hr : r < Ln) (μ : Fin 4) : 0 ≤ (Pi.single μ (r : ℤ) : Fin 4 → ℤ) i ∧
      (Pi.single μ (r : ℤ) : Fin 4 → ℤ) i ≤ 2 * h := by
    rw [Pi.single_apply]; split <;> omega
  have hν := shift hs ν
  have hκ := shift ht κ
  rw [abs_le] at hdi
  zify
  simp only [Pi.add_apply, abs_le, Lz] at hdi ⊢
  constructor <;> linarith

variable (ν κ d)

/-- **The shifted square average from the fine side** (Supplement, the second of the two means in
the proof of `lem:two-lattice-products`): at the trivial configuration the average at the corner
`y + d` is `L⁻⁴` times the sum over the fine corners `z` with the weights of their rows. -/
theorem Q2step_one_apply_ofs (X : Site Fine → Matrix (Fin N) (Fin N) ℂ) (y : Site Coarse) :
    Q2step h m k j 1 (fun _ _ ↦ X) ν κ (ofs y d) =
      (Lr ^ 4)⁻¹ • ∑ z, squareAverageRow hj ν κ d z y • X z := by
  -- both sides are the sum over the readers, restricted to the block of `y + d`
  have e := sum_readers_eq hj ν κ fun w s t ↦
    if blockIndex hj w = ofs y d then X (w + s • unit _ ν + t • unit _ κ) else 0
  have hz (z : Site Fine) (s t : ℕ) :
      z - s • unit _ ν - t • unit _ κ + s • unit _ ν + t • unit _ κ = z := by abel
  simp only [blockIndex_ofs, hz, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ↓reduceIte] at e
  have hc : (Fintype.card (Pts h) : ℂ) = ((Ln : ℕ) : ℂ) ^ 4 := by simp [Pts]
  simp only [Q2step_apply, meanTransport, uG, Config.hol_one, Ad_one, e, hc, ofs_neg_eq_iff,
    squareAverageRow, mul_smul, sum_smul, ite_smul, one_smul, zero_smul, ← smul_sum]
  rw [smul_comm, ← Complex.coe_smul, ← Complex.coe_smul]
  push_cast
  rfl

variable (h m k j) in
/-- **The rows of the shifted square average** (Supplement, the two means in the proof of
`lem:two-lattice-products`; `eq:two-form-average` at the trivial configuration): the average of a
`2`-form at the corner `y + d`, `|d|_∞ ≤ 1`, is `L⁻⁴` times a sum over the fine corners `z` with
weights which, for each `z`, form a probability distribution on the coarse sites within `4 L` fine
units of `z`. The weights serve all sizes of matrices and all values at once. -/
theorem exists_Q2step_one_rows (hj : j < k) (ν κ : Fin 4) (d : Fin 4 → ℤ)
    (hd : ∀ i, |d i| ≤ 1) :
    ∃ q : Site Fine → Site Coarse → ℝ,
      (∀ z y, 0 ≤ q z y) ∧ (∀ z, ∑ y, q z y = 1) ∧
      (∀ z y, q z y ≠ 0 → dinf z (up h m k j y) ≤ 4 * Ln) ∧
      ∀ (N : ℕ) (X : Site Fine → Matrix (Fin N) (Fin N) ℂ) (y : Site Coarse),
        Q2step h m k j 1 (fun _ _ ↦ X) ν κ (ofs y d) = (Lr ^ 4)⁻¹ • ∑ z, q z y • X z :=
  ⟨squareAverageRow hj ν κ d, squareAverageRow_nonneg hj ν κ d, sum_squareAverageRow hj ν κ d,
    fun _ _ hy ↦ dinf_le_of_squareAverageRow_ne_zero hj (D := 1) (by simpa using hd) hy,
    fun _ ↦ Q2step_one_apply_ofs hj ν κ d⟩

end CoreLean.MultiscaleAverages
