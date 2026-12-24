/-
`thm:walks`(v) for `R_G` (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the series": "A point lies in at most
`48` cubes of `𝒟`. By \eqref{eq:vector-factor}, in which `y' ∈ □`, the operator `R` has the block bound
`(b_R, 0, 2^{-11}δ)` in `𝕋` with `b_R ≔ 48C_vfM^{-1}` … and by \eqref{eq:vector-factor-transposed} … so has `R^T` …
So `‖R‖_{L²} ≤ c_Ic_Σb_R ≤ ½`"), in abstract form:

* `sum_blocks`: a sum of operators each of which vanishes on the forms supported in the blocks of the points outside
  its cube and has the bound `be^{-δd(y, y')}` between blocks has the bound `48be^{-δd(y, y')}` when a point lies in at
  most `48` cubes;
* `norm_piProj_le`: `‖πX‖ ≤ √N‖X‖` in the operator norm (`‖πX‖ ≤ √N|πX| ≤ √N|X| ≤ √N‖X‖`, `lem:norms`);
* `opNorm_mul_le`: the norm of a composition in the supremum norm of the forms;
* `remainder_small`, `remainder_L2`: `‖Rπ‖ ≤ 48√Nbc < 1` and `‖Rf‖₂² ≤ N³(48bc)²‖f‖₂²` (`≤ ¼‖f‖₂²` when
  `48N^{3/2}bc ≤ ½`, which the core's choice `c_Ic_Σb_R ≤ ½`, `c_I = 2¹²N⁶`, gives).
-/
module

public import CoreLean.WalkGSeries
public import CoreLean.Projection

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkGSeries

open BlockInterp

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `‖πX‖ ≤ √N‖X‖`. -/
lemma norm_piProj_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Mat) :
    ‖piProj hG X‖ ≤ Real.sqrt N * ‖X‖ :=
  (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ((hs_proj_le hG X).trans
    (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) X)) (Real.sqrt_nonneg _))

variable {X ι β D : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype D]

/-- **The bound between blocks of a sum over the cubes**, when a point lies in at most `48` cubes. -/
theorem sum_blocks (Tq : D → (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat)) (pts : D → Finset β) (bl : X → β)
    (d : β → β → ℝ) {δ b : ℝ} (hb : 0 ≤ b) (hcount : ∀ y', (Finset.univ.filter fun q => y' ∈ pts q).card ≤ 48)
    (hT : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      (y' ∉ pts q → Tq q f = 0) ∧ ∀ i x, ‖Tq q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (y' : β) (f : ι → X → Mat) (M : ℝ) (hf : ∀ i x, ‖f i x‖ ≤ M) (hs : ∀ i x, bl x ≠ y' → f i x = 0)
    (i : ι) (x : X) : ‖(∑ q, Tq q) f i x‖ ≤ 48 * b * Real.exp (-(δ * d (bl x) y')) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
  have e : (∑ q, Tq q) f i x = ∑ q ∈ Finset.univ.filter (fun q => y' ∈ pts q), Tq q f i x := by
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Finset.sum_filter_of_ne fun q _ hq => ?_).symm
    by_contra h
    rw [(hT q y' f M hf hs).1 h] at hq
    exact hq rfl
  rw [e]
  calc ‖∑ q ∈ Finset.univ.filter (fun q => y' ∈ pts q), Tq q f i x‖
      ≤ ∑ q ∈ Finset.univ.filter (fun q => y' ∈ pts q), ‖Tq q f i x‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.univ.filter (fun q => y' ∈ pts q), b * Real.exp (-(δ * d (bl x) y')) * M :=
        Finset.sum_le_sum fun q _ => (hT q y' f M hf hs).2 i x
    _ = (Finset.univ.filter fun q => y' ∈ pts q).card * (b * Real.exp (-(δ * d (bl x) y')) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * (b * Real.exp (-(δ * d (bl x) y')) * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y') (by positivity)
    _ = 48 * b * Real.exp (-(δ * d (bl x) y')) * M := by ring

omit [DecidableEq X] [DecidableEq ι] in
/-- The norm of a composition in the supremum norm of the forms. -/
theorem opNorm_mul_le (Rm P : Module.End ℂ (ι → X → Mat)) {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hR : ∀ f M, (∀ i x, ‖f i x‖ ≤ M) → ∀ i x, ‖Rm f i x‖ ≤ r * M)
    (hP : ∀ f M, (∀ i x, ‖f i x‖ ≤ M) → ∀ i x, ‖P f i x‖ ≤ p * M) :
    ‖LinearMap.toContinuousLinearMap (Rm * P)‖ ≤ r * p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hr hp) fun f => ?_
  have hf : ∀ i x, ‖f i x‖ ≤ ‖f‖ := fun i x => (norm_le_pi_norm (f i) x).trans (norm_le_pi_norm f i)
  have h1 : ∀ i x, ‖(Rm * P) f i x‖ ≤ r * (p * ‖f‖) := fun i x => hR _ _ (hP f ‖f‖ hf) i x
  have h0 : 0 ≤ r * p * ‖f‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
  have := h1 i x
  rw [← mul_assoc] at this
  exact this

/-- **`‖Rπ‖ < 1`** from the bounds between blocks of the factors. -/
theorem remainder_small (Tq : D → (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat)) (P : Module.End ℂ (ι → X → Mat))
    (pts : D → Finset β) (bl : X → β) (d : β → β → ℝ) {δ b c p : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hcount : ∀ y', (Finset.univ.filter fun q => y' ∈ pts q).card ≤ 48)
    (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c)
    (hT : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      (y' ∉ pts q → Tq q f = 0) ∧ ∀ i x, ‖Tq q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (hP : ∀ f M, (∀ i x, ‖f i x‖ ≤ M) → ∀ i x, ‖P f i x‖ ≤ p * M) (hsmall : 48 * b * c * p < 1) :
    ‖LinearMap.toContinuousLinearMap ((∑ q, Tq q) * P)‖ < 1 := by
  refine lt_of_le_of_lt (opNorm_mul_le _ P (by positivity) hp (fun f M hf i x => ?_) hP) hsmall
  exact sup_of_blocks (∑ q, Tq q) bl d (by positivity) hsum
    (fun y' f M hf hs i x => sum_blocks Tq pts bl d hb hcount hT y' f M hf hs i x) f M hf i x

/-- **`‖R_Gf‖₂² ≤ N³(48bc)²‖f‖₂²`** from the bounds between blocks of the factors and of their transposes. -/
theorem remainder_L2 [NeZero N] (a4 : ℝ) (ha : 0 ≤ a4) (Tq Tqt : D → (ι → X → Mat) →ₗ[ℂ] (ι → X → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr ((∑ q, Tq q) f i x * φ i x) = ∑ x', ∑ i', ntr (f i' x' * (∑ q, Tqt q) φ i' x'))
    (pts : D → Finset β) (bl : X → β) (d : β → β → ℝ) {δ b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcount : ∀ y', (Finset.univ.filter fun q => y' ∈ pts q).card ≤ 48)
    (hsum : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c)
    (hT : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      (y' ∉ pts q → Tq q f = 0) ∧ ∀ i x, ‖Tq q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (hTt : ∀ q y' f M, (∀ i x, ‖f i x‖ ≤ M) → (∀ i x, bl x ≠ y' → f i x = 0) →
      (y' ∉ pts q → Tqt q f = 0) ∧ ∀ i x, ‖Tqt q f i x‖ ≤ b * Real.exp (-(δ * d (bl x) y')) * M)
    (f : ι → X → Mat) :
    ∑ x, a4 * ∑ i, hs2 ((∑ q, Tq q) f i x) ≤
      (N : ℝ) ^ 3 * (48 * b * c) * (48 * b * c) * ∑ x, a4 * ∑ i, hs2 (f i x) := by
  have h := L2_of_blocks a4 ha (∑ q, Tq q) (∑ q, Tqt q) hpair bl d (by positivity : (0 : ℝ) ≤ 48 * b) hc hsum
    (fun y' f M hf hs i x => sum_blocks Tq pts bl d hb hcount hT y' f M hf hs i x)
    (fun y' f M hf hs i x => sum_blocks Tqt pts bl d hb hcount hTt y' f M hf hs i x) f
  simpa only [mul_assoc] using h

end WalkGSeries
end CoreLean

end
