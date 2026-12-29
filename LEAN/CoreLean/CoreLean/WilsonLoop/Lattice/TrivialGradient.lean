module

public import CoreLean.Differences

/-!
# The curvature of a gradient vanishes at the trivial configuration

At the trivial configuration `U = 1` the covariant differences are the plain differences, which
commute, so the curvature of a gradient vanishes, `D₁ D₀ λ = 0` (Core `lem:covariance`(iii) with
the trivial plaquettes), whatever the spacings of `D₀` and `D₁`; by `lem:covariance`(i) the
gradients are then orthogonal to `D^* D A`.

## Main statements

* `CoreLean.D1_one_D0_one`: `D₁ D₀ λ = 0` at `U = 1`, for any spacings.
* `CoreLean.D1_eq_zero_iff_forall_lt`: a curl vanishes as soon as its components `μ < ν` do
  (any configuration).
* `CoreLean.pair1_D0_one_Ds2_D1_one`: `⟨D₀ λ, D^* D A⟩ = 0` at `U = 1`.

## References

* Core `lem:covariance`(i), (iii), `def:differences`.
-/

@[expose] public section

namespace CoreLean

variable {N n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **The curvature of a gradient vanishes at the trivial configuration** (Core
`lem:covariance`(iii) with the trivial plaquettes): `D₁ D₀ λ = 0` at `U = 1`, for any spacing `b`
of `D₁` and `a` of `D₀`. -/
theorem D1_one_D0_one (b a : ℂ) (l : Form0 N n) : D1 b 1 (D0 a 1 l) = 0 := by
  funext μ ν x
  simp only [D1, D0, Dfw, Ad, Pi.one_apply, Units.val_one, inv_one, one_mul, mul_one,
    add_right_comm x (unit n ν) (unit n μ)]
  simp only [smul_sub, Pi.zero_apply]
  abel

/-- **The gradients are orthogonal to `D^* D A` at the trivial configuration**
(`pair2_D1`, `D1_one_D0_one`): `⟨D₀ λ, D^* D A⟩ = 0` at `U = 1`, for any spacing of `D₀`. -/
theorem pair1_D0_one_Ds2_D1_one (a a' : ℂ) (l : Form0 N n) (A : Form1 N n) :
    pair1 a (D0 a' 1 l) (Ds2 a 1 (D1 a 1 A)) = 0 := by
  rw [← pair2_D1 a 1 (D0 a' 1 l) (D1 a 1 A) fun μ ν _ ↦ funext fun x ↦ by simp only [D1]; abel,
    D1_one_D0_one]
  simp [pair2, pair0, ntr]

omit [NeZero n] in
/-- **A curl vanishes as soon as its components `μ < ν` do**: `(D_UA)_{νμ} = -(D_UA)_{μν}` and
`(D_UA)_{μμ} = 0`. -/
theorem D1_eq_zero_iff_forall_lt (a : ℂ) (U : Config N n) (A : Form1 N n) :
    D1 a U A = 0 ↔ ∀ μ ν, μ < ν → D1 a U A μ ν = 0 := by
  refine ⟨fun h μ ν _ ↦ by rw [h]; rfl, fun h ↦ funext fun μ ↦ funext fun ν ↦ ?_⟩
  rcases lt_trichotomy μ ν with hμν | rfl | hμν
  · exact h μ ν hμν
  · funext x
    simp [D1]
  · funext x
    have e := congrFun (h ν μ hμν) x
    simp only [D1, Pi.zero_apply] at e ⊢
    rw [← neg_sub, e, neg_zero]

end CoreLean
