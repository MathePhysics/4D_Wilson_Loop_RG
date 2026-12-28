module

public import CoreLean.RetainedLandauDivergenceInverse

/-!
# The norm of the background field — `eq:background-bounds`

The background field `𝓗(𝔟_B)` of Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
`thm:background-field`(ii) is bounded in the norm
`‖𝓗‖_{∞,*} + ‖D^*D𝓗‖_{∞,(-3)} + ‖Δ_{U₀}𝓗‖_{∞,(-3)} ≤ B₆‖B‖_∞` (`eq:background-bounds`).  This
file names this norm, in the weighted norms of upstream's Landau theorems, and reads off it the
weighted bounds `a(x)|A(x)|`, `a(x)²|∇A(x)|`, `a(x)³|D^*DA(x)|` and `a(x)³|ΔA(x)|` at every site,
`a(x)` the spacing of the block of `x`.

## Main definitions

* `CoreLean.RetainedVariational.backgroundFieldNorm V A`: the norm
  `‖A‖_{∞,*} + ‖D^*_V D_V A‖_{∞,(-3)} + ‖Δ_V A‖_{∞,(-3)}` of `eq:background-bounds`.

## Main statements

* `CoreLean.WalkLocal.landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le`,
  `landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm`,
  `landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm`: the weighted values
  are bounded by the norms, for every weight; `vectorBlockSpacing_pow_mul_norm_le_landauValueNorm`,
  `vectorBlockSpacing_mul_norm_le_landauFieldNorm`,
  `vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm` for the weight `1`.
* `CoreLean.RetainedVariational.landauFieldNorm_le_backgroundFieldNorm`,
  `landauValueNorm_Ds2_D1_le_backgroundFieldNorm`, `landauValueNorm_Lap_le_backgroundFieldNorm`:
  the three parts of the norm of the background field.
* `CoreLean.RetainedVariational.mul_norm_le_backgroundFieldNorm`,
  `sq_mul_norm_Dfw_le_backgroundFieldNorm`, `pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm`:
  the bounds in the units `a` at a site whose block has a spacing of at least `a`.

## References

* Core, `thm:background-field`(ii), `eq:background-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Weighted values and the norms -/

namespace WalkLocal

variable {S : SeqDom}

/-- **A weighted value is at most the value norm**: `w(x) a(x)^k |f_i(x)|` is at most the value
norm of the order `-k` with the weight `w`, `a(x)` the spacing of the block of `x`. -/
theorem landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le {ι : Type*} [Finite ι]
    (w : Bp S → ℝ) (k : ℕ) (f : ι → Site (SequenceAverages.N0 S) → Mat) (i : ι)
    (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ k * ‖f i x‖ ≤ landauValueNorm w (-k) f := by
  have h := landauValue_sample_le w (-k) f i x
  rwa [neg_neg, Real.rpow_natCast] at h

/-- **The weighted values of a form are at most its field norm**: `w(x) a(x)|A_μ(x)|`. -/
theorem landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (A : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x * ‖A μ x‖ ≤ landauFieldNorm V w A := by
  have h := landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 1 A μ x
  rw [pow_one, Nat.cast_one] at h
  exact h.trans (le_max_left _ _)

/-- **The weighted covariant differences of a form are at most its field norm**:
`w(x) a(x)²|∇_{V,ν} A_μ(x)|`. -/
theorem landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (A : Form1 N (SequenceAverages.N0 S))
    (ν μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) V ν (A μ) x‖ ≤
      landauFieldNorm V w A := by
  have h := landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le w 2
    (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) V i.1 (A i.2)) (ν, μ) x
  rw [Nat.cast_ofNat] at h
  exact h.trans (le_max_right _ _)

/-- `a(x)^k |f_i(x)|` is at most the value norm of the order `-k` with the weight `1`. -/
theorem vectorBlockSpacing_pow_mul_norm_le_landauValueNorm {ι : Type*} [Finite ι] (k : ℕ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (i : ι) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x ^ k * ‖f i x‖ ≤ landauValueNorm (S := S) (fun _ ↦ 1) (-k) f := by
  simpa [landauSiteWeight] using
    landauSiteWeight_mul_vectorBlockSpacing_pow_mul_norm_le (S := S) (fun _ ↦ 1) k f i x

/-- `a(x)|A_μ(x)|` is at most the field norm with the weight `1`. -/
theorem vectorBlockSpacing_mul_norm_le_landauFieldNorm (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x * ‖A μ x‖ ≤ landauFieldNorm V (fun _ ↦ 1) A := by
  simpa [landauSiteWeight] using
    landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V (fun _ ↦ 1) A μ x

/-- `a(x)²|∇_{V,ν} A_μ(x)|` is at most the field norm with the weight `1`. -/
theorem vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm
    (V : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (ν μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) V ν (A μ) x‖ ≤ landauFieldNorm V (fun _ ↦ 1) A := by
  simpa [landauSiteWeight] using
    landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V (fun _ ↦ 1) A ν μ x

end WalkLocal

/-! ### The norm of the background field -/

namespace RetainedVariational

open WalkLocal

variable {S : SeqDom}

/-- **The norm of the background field** (Core, `eq:background-bounds`):
`‖A‖_{∞,*} + ‖D^*_V D_V A‖_{∞,(-3)} + ‖Δ_V A‖_{∞,(-3)}`, the field norm `landauFieldNorm` (the
larger of `sup a(x)|A(x)|` and `sup a(x)²|∇_V A(x)|`) and the two value norms of the order `-3`
(`sup a(x)³|·|`), `a(x)` the spacing of the block of `x` (`vectorBlockSpacing`), all with the
weight `1`. -/
def backgroundFieldNorm (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  landauFieldNorm V (fun _ ↦ 1) A +
    landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) V (D1 (aC S) V A)) +
    landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) V (A i))

/-- The norm of the background field is nonnegative. -/
theorem backgroundFieldNorm_nonneg (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) : 0 ≤ backgroundFieldNorm V A :=
  add_nonneg (add_nonneg (landauFieldNorm_nonneg V _ (fun _ ↦ zero_le_one) A)
    (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _))
    (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _)

/-- The field norm is at most the norm of the background field. -/
theorem landauFieldNorm_le_backgroundFieldNorm (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    landauFieldNorm V (fun _ ↦ 1) A ≤ backgroundFieldNorm V A := by
  unfold backgroundFieldNorm
  linarith [landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
      (Ds2 (aC S) V (D1 (aC S) V A)),
    landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
      (fun i ↦ Lap (aC S) V (A i))]

/-- The value norm of the order `-3` of `D^*_V D_V A` is at most the norm of the background
field. -/
theorem landauValueNorm_Ds2_D1_le_backgroundFieldNorm (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) V (D1 (aC S) V A)) ≤
      backgroundFieldNorm V A := by
  unfold backgroundFieldNorm
  linarith [landauFieldNorm_nonneg V (fun _ ↦ 1) (fun _ ↦ zero_le_one) A,
    landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
      (fun i ↦ Lap (aC S) V (A i))]

/-- The value norm of the order `-3` of the covariant Laplacian `Δ_V A` is at most the norm of the
background field. -/
theorem landauValueNorm_Lap_le_backgroundFieldNorm (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) V (A i)) ≤
      backgroundFieldNorm V A := by
  unfold backgroundFieldNorm
  linarith [landauFieldNorm_nonneg V (fun _ ↦ 1) (fun _ ↦ zero_le_one) A,
    landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
      (Ds2 (aC S) V (D1 (aC S) V A))]

/-! ### The bounds at a site whose block has a spacing of at least `a` -/

variable {V : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {a : ℝ}
  {x : Site (SequenceAverages.N0 S)}

/-- **`a|A_μ(x)|` is at most the norm of the background field** at a site whose block has a
spacing of at least `a` (Core `eq:background-bounds`, `def:norms`). -/
theorem mul_norm_le_backgroundFieldNorm (hx : a ≤ WalkLocal.vectorBlockSpacing S x) (μ : Fin 4) :
    a * ‖A μ x‖ ≤ backgroundFieldNorm V A :=
  ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    (WalkLocal.vectorBlockSpacing_mul_norm_le_landauFieldNorm V A μ x)).trans
    (landauFieldNorm_le_backgroundFieldNorm V A)

/-- **`a²|∇_{V,ν} A_μ(x)|` is at most the norm of the background field** at a site whose block
has a spacing of at least `a ≥ 0`. -/
theorem sq_mul_norm_Dfw_le_backgroundFieldNorm (ha : 0 ≤ a)
    (hx : a ≤ WalkLocal.vectorBlockSpacing S x) (ν μ : Fin 4) :
    a ^ 2 * ‖Dfw (aC S) V ν (A μ) x‖ ≤ backgroundFieldNorm V A :=
  ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hx 2) (norm_nonneg _)).trans
    (WalkLocal.vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V A ν μ x)).trans
    (landauFieldNorm_le_backgroundFieldNorm V A)

/-- **`a³|(D^*_V D_V A)_μ(x)|` is at most the norm of the background field** at a site whose block
has a spacing of at least `a ≥ 0`. -/
theorem pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm (ha : 0 ≤ a)
    (hx : a ≤ WalkLocal.vectorBlockSpacing S x) (μ : Fin 4) :
    a ^ 3 * ‖Ds2 (aC S) V (D1 (aC S) V A) μ x‖ ≤ backgroundFieldNorm V A := by
  have h := WalkLocal.vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := S) 3
    (Ds2 (aC S) V (D1 (aC S) V A)) μ x
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hx 3) (norm_nonneg _)).trans h).trans
    (by exact_mod_cast landauValueNorm_Ds2_D1_le_backgroundFieldNorm V A)

end RetainedVariational

end CoreLean
