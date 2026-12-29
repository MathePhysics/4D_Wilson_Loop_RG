module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Asymptotics.AffinePart
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ContDiffOfReal

/-!
# The change to the midpoint phases

The symbols of the Lean operators on `1`-forms carry the phases `e^{i⟨ξ, x⟩}` of the base points
`x` of the bonds (`Core/OneLoopSymbol.lean`); the Supplement's those of their midpoints,
`e^{i⟨ξ, x + e_μ/2⟩}` (`S-eq:vertex-symbols`, `S-eq:bubble`).  The change between the two is the
diagonal unitary matrix `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`): a symbol `Ψ` of the source is
`D(ξ) Ψ D(ξ)^*` in the base phases (the matrix `M` of the implementation notes of
`Core/BarePolarisation.lean`).

The change costs one power of `|ξ|`: `‖D(ξ) - 1‖ ≤ |ξ|/2` (`norm_midpointPhase_sub_one_le`), so
that `‖D(ξ) A D(ξ)^* - A‖ ≤ |ξ| ‖A‖` (`norm_midpointPhase_mul_mul_conjTranspose_sub_le`), and
conjugating a function `f = O(g)` by `D(ξ)` changes it by `O(|ξ| g)`
(`isBigO_midpointPhase_mul_mul_conjTranspose_sub`).

## Main definitions

* `midpointPhase ξ`: the diagonal matrix `diag(e^{iξ_μ/2})`.
* `midpointPhaseConj ξ`: the conjugation `A ↦ D(ξ) A D(ξ)^*`, a continuous linear equivalence.

## Main statements

* `midpointPhase_add`, `conjTranspose_midpointPhase`, `midpointPhase_mul_conjTranspose`:
  `D(ξ + η) = D(ξ) D(η)`, `D(ξ)^* = D(-ξ)`, and `D(ξ)` is unitary.
* `midpointPhase_mul_mul_conjTranspose_midpointPhase_apply`,
  `midpointPhase_mul_mul_conjTranspose_apply`: the entries `e^{iξ_μ/2} A_{μν} e^{-iη_ν/2}` of
  `D(ξ) A D(η)^*`, and of `D(ξ) A D(ξ)^*`.
* `norm_midpointPhase_le`, `norm_midpointPhase_sub_one_le`: `‖D(ξ)‖ ≤ 1` and
  `‖D(ξ) - 1‖ ≤ |ξ|/2`, in the `L²` operator norm.
* `norm_midpointPhase_mul_mul_conjTranspose_sub_le`: `‖D(ξ) A D(ξ)^* - A‖ ≤ |ξ| ‖A‖`.
* `isBigO_midpointPhase_mul_mul_conjTranspose_sub`: `f = O(g)` implies
  `D f D^* - f = O(|ξ| g)`.
* `contDiff_midpointPhase`, `contDiff_midpointPhase_mul_mul_conjTranspose`: `D(ξ)` and
  `D(ξ) A D(ξ)^*` are smooth in `ξ`.
* `Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose`: the conjugation by `D(ξ)`
  keeps an affine part at `0`.

## References

* Supplement `S-eq:vertex-symbols`, `S-eq:bubble`, `S-lem:angular-coefficient` (step
  "Expansion").
-/

@[expose] public section

open Filter Asymptotics Matrix
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [DecidableEq ι]

/-- **The change to the midpoint phases**: `D(ξ) = diag(e^{iξ_μ/2})`.  A symbol `Ψ` of the source
in the midpoint phases, `1`-forms `e^{i⟨ξ, x + e_μ/2⟩}`, is `D(ξ) Ψ D(ξ)^*` in the base phases
`e^{i⟨ξ, x⟩}` of the Lean symbols (implementation notes of `Core/BarePolarisation.lean`). -/
def midpointPhase (ξ : EuclideanSpace ℝ ι) : Matrix ι ι ℂ :=
  diagonal fun μ ↦ Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ))

@[simp]
theorem midpointPhase_zero : midpointPhase (0 : EuclideanSpace ℝ ι) = 1 := by
  simp [midpointPhase]

/-- `D(ξ + η) = D(ξ) D(η)`. -/
theorem midpointPhase_add [Fintype ι] (ξ η : EuclideanSpace ℝ ι) :
    midpointPhase (ξ + η) = midpointPhase ξ * midpointPhase η := by
  rw [midpointPhase, midpointPhase, midpointPhase, diagonal_mul_diagonal]
  congr 1
  ext μ
  rw [← Complex.exp_add, PiLp.add_apply]
  push_cast
  ring_nf

/-- `D(ξ)^* = D(-ξ)`. -/
theorem conjTranspose_midpointPhase (ξ : EuclideanSpace ℝ ι) :
    (midpointPhase ξ)ᴴ = midpointPhase (-ξ) := by
  rw [midpointPhase, midpointPhase, diagonal_conjTranspose]
  congr 1
  ext μ
  simp [← Complex.exp_conj, map_ofNat, neg_div]

/-- The entries of `D(ξ) A D(η)^*`: `e^{iξ_μ/2} A_{μν} e^{-iη_ν/2}`. -/
theorem midpointPhase_mul_mul_conjTranspose_midpointPhase_apply [Fintype ι]
    (ξ η : EuclideanSpace ℝ ι) (A : Matrix ι ι ℂ) (μ ν : ι) :
    (midpointPhase ξ * A * (midpointPhase η)ᴴ) μ ν =
      Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ)) * A μ ν *
        Complex.exp (-(Complex.I * ((η ν / 2 : ℝ) : ℂ))) := by
  rw [conjTranspose_midpointPhase, midpointPhase, midpointPhase, mul_diagonal, diagonal_mul]
  simp [neg_div]

/-- The entries of `D(ξ) A D(ξ)^*`: `e^{iξ_μ/2} A_{μν} e^{-iξ_ν/2}`. -/
theorem midpointPhase_mul_mul_conjTranspose_apply [Fintype ι] (ξ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℂ) (μ ν : ι) :
    (midpointPhase ξ * A * (midpointPhase ξ)ᴴ) μ ν =
      Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ)) * A μ ν *
        Complex.exp (-(Complex.I * ((ξ ν / 2 : ℝ) : ℂ))) :=
  midpointPhase_mul_mul_conjTranspose_midpointPhase_apply ξ ξ A μ ν

variable [Fintype ι]

/-- `D(ξ) D(ξ)^* = 1`: `D(ξ)` is unitary. -/
theorem midpointPhase_mul_conjTranspose (ξ : EuclideanSpace ℝ ι) :
    midpointPhase ξ * (midpointPhase ξ)ᴴ = 1 := by
  rw [conjTranspose_midpointPhase, ← midpointPhase_add, add_neg_cancel, midpointPhase_zero]

/-- `D(ξ)^* D(ξ) = 1`: `D(ξ)` is unitary. -/
theorem conjTranspose_midpointPhase_mul (ξ : EuclideanSpace ℝ ι) :
    (midpointPhase ξ)ᴴ * midpointPhase ξ = 1 := by
  rw [conjTranspose_midpointPhase, ← midpointPhase_add, neg_add_cancel, midpointPhase_zero]

/-- **The conjugation by `D(ξ)`**, `A ↦ D(ξ) A D(ξ)^*`, as a continuous linear equivalence of
the matrices, with inverse `A ↦ D(ξ)^* A D(ξ)`. -/
def midpointPhaseConj (ξ : EuclideanSpace ℝ ι) : Matrix ι ι ℂ ≃L[ℂ] Matrix ι ι ℂ :=
  .equivOfInverse
    (ContinuousLinearMap.mulLeftRight ℂ _ (midpointPhase ξ) (midpointPhase ξ)ᴴ)
    (ContinuousLinearMap.mulLeftRight ℂ _ (midpointPhase ξ)ᴴ (midpointPhase ξ))
    (fun A ↦ by
      simp only [ContinuousLinearMap.mulLeftRight_apply, ← mul_assoc,
        conjTranspose_midpointPhase_mul, one_mul]
      rw [mul_assoc, conjTranspose_midpointPhase_mul, mul_one])
    (fun A ↦ by
      simp only [ContinuousLinearMap.mulLeftRight_apply, ← mul_assoc,
        midpointPhase_mul_conjTranspose, one_mul]
      rw [mul_assoc, midpointPhase_mul_conjTranspose, mul_one])

@[simp]
theorem midpointPhaseConj_apply (ξ : EuclideanSpace ℝ ι) (A : Matrix ι ι ℂ) :
    midpointPhaseConj ξ A = midpointPhase ξ * A * (midpointPhase ξ)ᴴ :=
  rfl

/-- `‖D(ξ)‖ ≤ 1`: the phases have modulus `1`. -/
theorem norm_midpointPhase_le (ξ : EuclideanSpace ℝ ι) : ‖midpointPhase ξ‖ ≤ 1 := by
  rw [midpointPhase, l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun μ ↦ ?_
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **`D(ξ) - 1 = O(|ξ|)`**: `‖diag(e^{iξ_μ/2}) - 1‖ ≤ |ξ|/2`, from `|e^{iθ} - 1| ≤ |θ|`. -/
theorem norm_midpointPhase_sub_one_le (ξ : EuclideanSpace ℝ ι) :
    ‖midpointPhase ξ - 1‖ ≤ ‖ξ‖ / 2 := by
  rw [midpointPhase, ← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun μ ↦ ?_
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_two]
  gcongr
  simpa using PiLp.norm_apply_le ξ μ

/-- **Conjugating by `D(ξ)` moves a matrix by at most `|ξ|` times its norm**:
`‖D(ξ) A D(ξ)^* - A‖ ≤ |ξ| ‖A‖`, from `D A D^* - A = (D - 1) A D^* + A (D^* - 1)`. -/
theorem norm_midpointPhase_mul_mul_conjTranspose_sub_le (ξ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℂ) :
    ‖midpointPhase ξ * A * (midpointPhase ξ)ᴴ - A‖ ≤ ‖ξ‖ * ‖A‖ := by
  have h : midpointPhase ξ * A * (midpointPhase ξ)ᴴ - A =
      (midpointPhase ξ - 1) * A * (midpointPhase ξ)ᴴ + A * (midpointPhase ξ - 1)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have h₁ := norm_midpointPhase_sub_one_le ξ
  have h₂ : ‖(midpointPhase ξ - 1)ᴴ‖ ≤ ‖ξ‖ / 2 := by
    rwa [l2_opNorm_conjTranspose]
  have h₃ : ‖(midpointPhase ξ)ᴴ‖ ≤ 1 := by
    rw [conjTranspose_midpointPhase]
    exact norm_midpointPhase_le _
  rw [h]
  refine (norm_add_le _ _).trans ?_
  calc ‖(midpointPhase ξ - 1) * A * (midpointPhase ξ)ᴴ‖ + ‖A * (midpointPhase ξ - 1)ᴴ‖
      ≤ ‖midpointPhase ξ - 1‖ * ‖A‖ * ‖(midpointPhase ξ)ᴴ‖ + ‖A‖ * ‖(midpointPhase ξ - 1)ᴴ‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))) (norm_mul_le _ _)
    _ ≤ ‖ξ‖ / 2 * ‖A‖ * 1 + ‖A‖ * (‖ξ‖ / 2) := by gcongr
    _ = ‖ξ‖ * ‖A‖ := by ring

/-- **The change of phases costs a factor `|ξ|`**: if `f = O(g)` along `l`, then
`D(ξ) f(ξ) D(ξ)^* - f(ξ) = O(|ξ| g(ξ))` (`norm_midpointPhase_mul_mul_conjTranspose_sub_le`). -/
theorem isBigO_midpointPhase_mul_mul_conjTranspose_sub {l : Filter (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {g : EuclideanSpace ℝ ι → ℝ} (hf : f =O[l] g) :
    (fun ξ ↦ midpointPhase ξ * f ξ * (midpointPhase ξ)ᴴ - f ξ) =O[l] fun ξ ↦ ‖ξ‖ * g ξ := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun ξ ↦ ?_)).trans
    ((isBigO_refl (fun ξ : EuclideanSpace ℝ ι ↦ ‖ξ‖) l).mul hf.norm_left)
  rw [one_mul, norm_mul, norm_norm, norm_norm]
  exact norm_midpointPhase_mul_mul_conjTranspose_sub_le ξ (f ξ)

/-- **`D(ξ)` is smooth in `ξ`**: the diagonal of the phases `e^{iξ_μ/2}`. -/
theorem contDiff_midpointPhase {n : WithTop ℕ∞} :
    ContDiff ℝ n (midpointPhase : EuclideanSpace ℝ ι → Matrix ι ι ℂ) := by
  have h : ContDiff ℝ n fun ξ : EuclideanSpace ℝ ι ↦
      fun μ ↦ Complex.exp (Complex.I * ((ξ μ / 2 : ℝ) : ℂ)) := by
    fun_prop
  exact ((LinearMap.toContinuousLinearMap (diagonalLinearMap ι ℂ ℂ)).contDiff.restrict_scalars
    ℝ).comp h

/-- **`D(ξ) A D(ξ)^*` is smooth in `ξ`**, `D(ξ)^* = D(-ξ)` (`conjTranspose_midpointPhase`). -/
theorem contDiff_midpointPhase_mul_mul_conjTranspose {n : WithTop ℕ∞} (A : Matrix ι ι ℂ) :
    ContDiff ℝ n fun ξ : EuclideanSpace ℝ ι ↦ midpointPhase ξ * A * (midpointPhase ξ)ᴴ := by
  simp only [conjTranspose_midpointPhase]
  exact (contDiff_midpointPhase.mul contDiff_const).mul (contDiff_midpointPhase.comp contDiff_neg)

/-- **The conjugation by the midpoint phases keeps an affine part at `0`**: if `f` has an affine
part at `0` along `l ≤ 𝓝 0`, so has `ξ ↦ D(ξ) f(ξ) D(ξ)^*`.  With
`f(ξ) = a₀ + a₁ ξ + O(|ξ|²)`: `D(ξ) a₀ D(ξ)^*` is smooth
(`contDiff_midpointPhase_mul_mul_conjTranspose`), `D(ξ) (a₁ ξ) D(ξ)^* - a₁ ξ = O(|ξ|²)`
(`isBigO_midpointPhase_mul_mul_conjTranspose_sub`), and `‖D(ξ)‖ ≤ 1`. -/
theorem _root_.Asymptotics.AdmitsAffinePart.midpointPhase_mul_mul_conjTranspose
    {f : EuclideanSpace ℝ ι → Matrix ι ι ℂ}
    {l : Filter (EuclideanSpace ℝ ι)} (hf : AdmitsAffinePart ℝ f 0 l) (hl : l ≤ 𝓝 0) :
    AdmitsAffinePart ℝ (fun ξ ↦ midpointPhase ξ * f ξ * (midpointPhase ξ)ᴴ) 0 l := by
  obtain ⟨a₀, a₁, h⟩ := hf
  rw [hasAffinePart_at_zero_iff] at h
  have hg : AdmitsAffinePart ℝ (fun ξ ↦ midpointPhase ξ * a₀ * (midpointPhase ξ)ᴴ + a₁ ξ) 0 l :=
    (((contDiff_midpointPhase_mul_mul_conjTranspose a₀).contDiffAt.admitsAffinePart).mono
      hl).add a₁.admitsAffinePart
  have h₁ : (fun ξ ↦ midpointPhase ξ * (f ξ - a₀ - a₁ ξ) * (midpointPhase ξ)ᴴ) =O[l]
      fun ξ ↦ ‖ξ‖ ^ 2 := by
    refine (IsBigO.of_bound 1 (.of_forall fun ξ ↦ ?_)).trans h
    rw [one_mul]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
    · rw [conjTranspose_midpointPhase]
      exact norm_midpointPhase_le _
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_midpointPhase_le ξ))
  have h₂ := isBigO_midpointPhase_mul_mul_conjTranspose_sub (l := l)
    (a₁.isBigO_id l).norm_right
  simp only [← sq] at h₂
  refine hg.congr_of_isBigO ((h₁.add h₂).congr (fun ξ ↦ ?_) fun ξ ↦ ?_)
  · simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  · rw [sub_zero]

end CoreLean.WilsonLoop
