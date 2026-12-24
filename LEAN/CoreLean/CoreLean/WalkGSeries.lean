/-
`thm:walks`(ii) and (v) for `G` (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the series"), in abstract form:

* `sup_of_blocks`: an operator on forms whose value on a form supported in the block of `y'` is bounded at the sites
  of the block of `y` by `be^{-δd(y, y')}` times the supremum of the form has the bound `bc` in the supremum norm, when
  `Σ_{y'} e^{-δd(y, y')} ≤ c` (the restrictions to the blocks and the triangle inequality);
* `L2_of_blocks`: if the operator and its transpose have such bounds, `‖Rf‖₂² ≤ N³(bc)²‖f‖₂²`
  (`lem:block-interpolation` with the bounds in the supremum norm of the whole operator; the core's
  `‖R‖_{L²} ≤ c_Ic_Σb_R ≤ ½`, `c_I = 2¹²N⁶ ≥ N^{3/2}`);
* `cinv_of_remainder`: for an idempotent `π` (the projection on the forms with values in `𝔤` on the Dirichlet domain),
  `π G_0 = G_0 = G_0π`, `πΔ_𝖺G_0 = π - πR` (`eq:first-remainder` in the compressed form, `first_remainder_vec`), and a
  right inverse `S` of `I - Rπ`, the compressed inverse of `Δ_𝖺` is `G_0S`, and `πΔ_𝖺π + I - π` is invertible;
* `cinv_series`: with `‖Rπ‖ < 1` on a normed space of finite dimension, `G = G_0Σ_{n≥0}(Rπ)ⁿ`.

The form `Rπ` of the remainder is the core's `R_G` acting on the forms with values in `𝔤`.
-/
module

public import CoreLean.WalkBlockInterp
public import CoreLean.WalksG
public import CoreLean.CompressedInverse

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkGSeries

open BlockInterp

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Sup

variable {X ι β : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The restriction of a form to the block of `y`. -/
def rst (bl : X → β) (y : β) (f : ι → X → Mat) : ι → X → Mat := fun i x => if bl x = y then f i x else 0

lemma sum_rst (bl : X → β) (f : ι → X → Mat) : ∑ y, rst bl y f = f := by
  funext i x
  simp [rst, Finset.sum_apply]

/-- **The bound in the supremum norm from the bounds between blocks.** -/
theorem sup_of_blocks (T : (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat)) (bl : X → β) (d : β → β → ℝ) {δ b c : ℝ}
    (hb : 0 ≤ b) (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c)
    (hT : ∀ y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      ∀ i x, ‖T f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (f : ι → X → Mat) (M : ℝ) (hf : ∀ i x, ‖f i x‖ ≤ M) (i : ι) (x : X) : ‖T f i x‖ ≤ b * c * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
  have hr : ∀ y' i x, ‖rst bl y' f i x‖ ≤ M := fun y' i x => by
    unfold rst
    split_ifs
    · exact hf i x
    · simpa using hM
  have hz : ∀ y' i x, bl x ≠ y' → rst bl y' f i x = 0 := fun y' i x h => by simp [rst, h]
  calc ‖T f i x‖ = ‖∑ y', T (rst bl y' f) i x‖ := by
        conv_lhs => rw [← sum_rst bl f]
        rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    _ ≤ ∑ y', ‖T (rst bl y' f) i x‖ := norm_sum_le _ _
    _ ≤ ∑ y', b * Real.exp (-(δ * d (bl x) y')) * M :=
        Finset.sum_le_sum fun y' _ => hT y' _ M (hr y') (hz y') i x
    _ = b * (∑ y', Real.exp (-(δ * d (bl x) y'))) * M := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ b * c * M := by gcongr; exact hsum _

/-- **The bound in `L²`** (`lem:block-interpolation` applied to the whole operator): from the bounds between blocks
of the operator and of its transpose, `‖Rf‖₂² ≤ N³(bc)²‖f‖₂²`. -/
theorem L2_of_blocks [NeZero N] (a4 : ℝ) (ha : 0 ≤ a4) (T Tt : (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr (T f i x * φ i x) = ∑ x', ∑ i', ntr (f i' x' * Tt φ i' x'))
    (bl : X → β) (d : β → β → ℝ) {δ b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c)
    (hT : ∀ y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      ∀ i x, ‖T f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (hTt : ∀ y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      ∀ i x, ‖Tt f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (f : ι → X → Mat) :
    ∑ x, a4 * ∑ i, hs2 (T f i x) ≤ (N : ℝ) ^ 3 * (b * c) * (b * c) * ∑ x, a4 * ∑ i, hs2 (f i x) :=
  block_interpolation a4 ha T Tt hpair Finset.univ Finset.univ (mul_nonneg hb hc) (mul_nonneg hb hc)
    (fun f M hf _ x _ i => sup_of_blocks T bl d hb hsum hT f M hf i x)
    (fun φ M hφ _ x _ i => sup_of_blocks Tt bl d hb hsum hTt φ M hφ i x) f (fun _ _ h => absurd (Finset.mem_univ _) h)

end Sup

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The compressed inverse from the first remainder**: `G = G_0S` for a right inverse `S` of `I - Rπ`. -/
theorem cinv_of_remainder (P A G0 Rm S : Module.End ℂ V) (hP : P * P = P) (hPG : P * G0 = G0)
    (hGP : G0 * P = G0) (hA : P * A * G0 = P - P * Rm) (hS : (1 - Rm * P) * S = 1) :
    IsUnit (CompressedInverse.ckern P A) ∧ CompressedInverse.cinv P A = G0 * S := by
  set X := G0 * S with hXd
  have hPX : P * X = X := by rw [hXd, ← mul_assoc, hPG]
  have hAX : P * A * X = P := by
    have e1 : P * A * X = P * A * (G0 * P) * S := by rw [hGP, hXd]; simp only [mul_assoc]
    have e2 : (P - P * Rm) * P = P * (1 - Rm * P) := by rw [sub_mul, hP, mul_sub, mul_one, mul_assoc]
    rw [e1, ← mul_assoc (P * A) G0 P, hA, e2, mul_assoc, hS, mul_one]
  have h1 : P * A * P * X = P := by rw [mul_assoc (P * A) P X, hPX, hAX]
  have h2 : P * A * P * (1 - P) = 0 := by rw [mul_sub, mul_one, mul_assoc (P * A) P P, hP, sub_self]
  have h3 : (1 - P) * X = 0 := by rw [sub_mul, one_mul, hPX, sub_self]
  have h4 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  have hk : CompressedInverse.ckern P A * (X + (1 - P)) = 1 := by
    show (P * A * P + (1 - P)) * (X + (1 - P)) = 1
    rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
    abel
  have hk' : (X + (1 - P)) * CompressedInverse.ckern P A = 1 := mul_eq_one_comm.1 hk
  let u : (Module.End ℂ V)ˣ := ⟨_, _, hk, hk'⟩
  refine ⟨u.isUnit, ?_⟩
  show P * Ring.inverse (u : Module.End ℂ V) = X
  rw [Ring.inverse_unit u]
  show P * (X + (1 - P)) = X
  rw [mul_add, hPX, mul_sub, mul_one, hP, sub_self, add_zero]

end Algebra

section Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **`thm:walks`(ii) for `G`**: if `‖Rπ‖ < 1`, then `G = G_0Σ_{n≥0}(Rπ)ⁿ`. -/
theorem cinv_series (P A G0 Rm : Module.End ℂ V) (hP : P * P = P) (hPG : P * G0 = G0) (hGP : G0 * P = G0)
    (hA : P * A * G0 = P - P * Rm) (hR : ‖LinearMap.toContinuousLinearMap (Rm * P)‖ < 1) :
    IsUnit (CompressedInverse.ckern P A) ∧
      CompressedInverse.cinv P A =
        G0 * ((∑' n : ℕ, LinearMap.toContinuousLinearMap (Rm * P) ^ n : V →L[ℂ] V) : Module.End ℂ V) := by
  set T := LinearMap.toContinuousLinearMap (Rm * P) with hT
  have hsum : Summable fun n : ℕ => T ^ n := summable_geometric_of_norm_lt_one hR
  have h1 := (WalkProduct.one_sub_inverse T hsum).2.1
  refine cinv_of_remainder P A G0 Rm _ hP hPG hGP hA ?_
  have := congrArg (fun F : V →L[ℂ] V => (F : Module.End ℂ V)) h1
  refine Eq.trans (LinearMap.ext fun x => ?_) (this.trans (LinearMap.ext fun x => rfl))
  rfl

end Series

end WalkGSeries
end CoreLean

end
