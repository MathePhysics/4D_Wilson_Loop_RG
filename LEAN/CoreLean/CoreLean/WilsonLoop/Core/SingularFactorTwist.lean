module

public import CoreLean.WilsonLoop.Core.OneLoopTorusSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwist

/-!
# Singular factors from the periodic parts of the fields

The symbols of the operators of a level are periodic functions of the momentum, but their
derivatives are bounded uniformly in the level only on the periodic parts of the fields, that is
after the change of the phases `phaseTwist` (`Core/BoxStencilTwist.lean`), which does not respect
the periodicity.  For a *bounded* family the two derivatives differ by the norm of the family times
the size of the phases, so a bound on the periodic parts gives the bounds of a singular factor
(`IsSingularFactor`) of Supplement `S-prop:current-terms`(d).

The main case is the pseudo-inverse of a family which is bounded below by `c d(q)`, `d` the
distance from the period lattice, such as the gradient at `U = 1`.  Its derivative is bounded on
the periodic parts, while the family itself is not bounded uniformly in the spacing.

## Main statements

* `IsSingularFactor.of_phaseTwist`, `IsRegularFactor.of_phaseTwist`: the bounds of a singular and
  of a regular factor from those on the periodic parts; `IsRegularFactor.of_smul_phaseTwist`,
  `IsRegularFactor.of_eq_phaseTwist`: the same for a family given on the periodic parts.
* `isSingularFactor_pinv`: `B⁺` is a singular factor of the degree `1`.
* `isSingularFactor_comp_pinv`: the projection `B B⁺` onto the range is one of the degree `0`.

## References

Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Bloch norms").
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {D D' : Type*} [Fintype D] [Fintype D']
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {φ : D → StrongDual ℝ (EuclideanSpace ℝ ι)} {φ' : D' → StrongDual ℝ (EuclideanSpace ℝ ι)}
  {R R' M K a c : ℝ}
  {s : EuclideanSpace ℝ ι → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W}

/-- **The bounds of a singular factor from those on the periodic parts of the fields**
(`HasFDerivBound.of_phaseTwist`). -/
theorem IsSingularFactor.of_phaseTwist (hp : MomentumPeriodic s) (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R')
    (hn : ∀ q, 0 < momentumDist q → ‖s q‖ ≤ M * momentumDist q ^ (-a))
    (hd : ∀ q, 0 < momentumDist q → HasFDerivBound (phaseTwist φ' φ s)
      (M * momentumDist q ^ (-a) * (1 + (momentumDist q)⁻¹)) q) :
    IsSingularFactor a ((1 + (R' + R)) * M) s := by
  have h (q) (hq : 0 < momentumDist q) := HasFDerivBound.of_phaseTwist hR hR' hφ hφ'
    ((hn q hq).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hn q hq))
      (le_add_of_nonneg_right (inv_nonneg.2 hq.le)))) (hd q hq)
  refine ⟨hp, fun q hq ↦ (h q hq).differentiableAt, fun q hq ↦ ?_, fun q hq ↦
    (h q hq).norm_fderiv_le.trans_eq (by ring)⟩
  rw [mul_assoc]
  exact (hn q hq).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans (hn q hq)) (by linarith))

/-- **The bounds of a regular factor from those on the periodic parts of the fields**
(`HasFDerivBound.of_phaseTwist`). -/
theorem IsRegularFactor.of_phaseTwist (hp : MomentumPeriodic s) (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hn : ∀ q, ‖s q‖ ≤ M)
    (hd : ∀ q, HasFDerivBound (phaseTwist φ' φ s) M q) :
    IsRegularFactor ((1 + (R' + R)) * M) s := by
  have h (q) := HasFDerivBound.of_phaseTwist hR hR' hφ hφ' (hn q) (hd q)
  exact ⟨hp, fun q ↦ (h q).differentiableAt, fun q ↦ (hn q).trans
    (le_mul_of_one_le_left (hd q).nonneg (by linarith)), fun q ↦ (h q).norm_fderiv_le⟩

/-- A periodic family which is, up to a factor, bounded with its derivative on the periodic parts
of the fields, is a regular factor: `U` is the family on the periodic parts, with the factor. -/
theorem IsRegularFactor.of_smul_phaseTwist
    {U : EuclideanSpace ℝ ι → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W} {r : ℂ}
    (hp : MomentumPeriodic s) (hR : 0 ≤ R) (hR' : 0 ≤ R') (hφ : ∀ d, ‖φ d‖ ≤ R)
    (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hU : ∀ p, U p = r • phaseTwist φ' φ s p) (hn : ∀ p, ‖U p‖ ≤ M)
    (hd : ∀ p, HasFDerivBound U M p) :
    IsRegularFactor ((1 + (R' + R)) * M) fun p ↦ r • s p := by
  have hU' : phaseTwist φ' φ (fun p ↦ r • s p) = U := by
    rw [phaseTwist_const_smul]
    exact funext fun p ↦ (hU p).symm
  refine .of_phaseTwist (φ := φ) (φ' := φ') (fun ℓ hℓ q ↦ by rw [hp ℓ hℓ q]) hR hR' hφ hφ'
    (fun q ↦ ?_) fun q ↦ hU'.symm ▸ hd q
  refine le_trans (le_of_eq ?_) (hn q)
  rw [← hU', norm_phaseTwist]

/-- The case without a factor of `IsRegularFactor.of_smul_phaseTwist`. -/
theorem IsRegularFactor.of_eq_phaseTwist
    {U : EuclideanSpace ℝ ι → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W}
    (hp : MomentumPeriodic s) (hR : 0 ≤ R) (hR' : 0 ≤ R') (hφ : ∀ d, ‖φ d‖ ≤ R)
    (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hU : ∀ p, U p = phaseTwist φ' φ s p) (hn : ∀ p, ‖U p‖ ≤ M)
    (hd : ∀ p, HasFDerivBound U M p) : IsRegularFactor ((1 + (R' + R)) * M) s := by
  obtain rfl : U = phaseTwist φ' φ s := funext hU
  exact .of_phaseTwist hp hR hR' hφ hφ' (fun q ↦ norm_phaseTwist.symm.trans_le (hn q)) hd

/-! ### Pseudo-inverses -/

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The pseudo-inverse of a family bounded below by `c d(q)` is a singular factor of the degree
`1`** (Supplement `S-prop:current-terms`(d)), if the derivative of the family is bounded on the
periodic parts of the fields. -/
theorem isSingularFactor_pinv (hp : MomentumPeriodic s) (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hc : 0 < c)
    (hs : ∀ q f, c * momentumDist q * ‖f‖ ≤ ‖s q f‖)
    (hd : ∀ q, HasFDerivBound (phaseTwist φ' φ s) K q) :
    IsSingularFactor 1 ((1 + (R + R')) * (c⁻¹ + 2 * c⁻¹ ^ 2 * K)) fun q ↦ (s q).pinv := by
  have hc' := inv_nonneg.2 hc.le
  have hK := (hd 0).nonneg
  refine .of_phaseTwist (φ := φ') (φ' := φ) (fun ℓ hℓ q ↦ by rw [hp ℓ hℓ q]) hR' hR hφ' hφ
    (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rw [Real.rpow_neg_one]
    refine (norm_pinv_le (mul_pos hc hq) (hs q)).trans ?_
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (inv_nonneg.2 hq.le)
  · have h : ∀ f, c * momentumDist q * ‖f‖ ≤ ‖phaseTwist φ' φ s q f‖ := fun f ↦ by
      rw [phaseTwist_apply, LinearIsometryEquiv.norm_map]
      simpa using hs q (phaseIsometry V φ q f)
    rw [phaseTwist_pinv, Real.rpow_neg_one]
    refine ((hd q).pinv (mul_pos hc hq) h).mono ?_
    have h1 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    have h2 : 0 ≤ c⁻¹ * (momentumDist q)⁻¹ * (1 + (momentumDist q)⁻¹) := by positivity
    have h3 : 0 ≤ 2 * c⁻¹ ^ 2 * K * (momentumDist q)⁻¹ := by positivity
    rw [mul_inv]
    exact (le_add_of_nonneg_right (add_nonneg h2 h3)).trans_eq (by ring)

/-- **The projection onto the range of a family bounded below by `c d(q)` is a singular factor of
the degree `0`** (Supplement `S-prop:current-terms`(d)), if the derivative of the family is bounded
on the periodic parts of the fields. -/
theorem isSingularFactor_comp_pinv (hp : MomentumPeriodic s) (hR' : 0 ≤ R')
    (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hc : 0 < c) (hs : ∀ q f, c * momentumDist q * ‖f‖ ≤ ‖s q f‖)
    (hd : ∀ q, HasFDerivBound (phaseTwist φ' φ s) K q) :
    IsSingularFactor 0 ((1 + (R' + R')) * (1 + 2 * c⁻¹ * K)) fun q ↦ s q ∘L (s q).pinv := by
  have hc' := inv_nonneg.2 hc.le
  have hK := (hd 0).nonneg
  refine .of_phaseTwist (φ := φ') (φ' := φ') (fun ℓ hℓ q ↦ by rw [hp ℓ hℓ q]) hR' hR' hφ' hφ'
    (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rw [neg_zero, Real.rpow_zero, mul_one]
    exact (norm_comp_pinv_le _).trans (le_add_of_nonneg_right (by positivity))
  · have h : ∀ f, c * momentumDist q * ‖f‖ ≤ ‖phaseTwist φ' φ s q f‖ := fun f ↦ by
      rw [phaseTwist_apply, LinearIsometryEquiv.norm_map]
      simpa using hs q (phaseIsometry V φ q f)
    rw [phaseTwist_comp (φ' := φ), phaseTwist_pinv, neg_zero, Real.rpow_zero, mul_one]
    refine .of_forall_norm_le (by positivity) ((hd q).differentiableAt.hasFDerivAt.comp_pinv
      (injective_of_forall_mul_norm_le (mul_pos hc hq) h)).differentiableAt fun v ↦ ?_
    refine (norm_fderiv_comp_pinv_le (mul_pos hc hq) (hd q).differentiableAt h v).trans ?_
    have h1 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    have h2 := mul_le_mul_of_nonneg_left ((hd q).norm_fderiv_apply_le v)
      (by positivity : 0 ≤ 2 * (c * momentumDist q)⁻¹)
    refine h2.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    have h3 : 0 ≤ 1 + (momentumDist q)⁻¹ + 2 * c⁻¹ * K := by positivity
    rw [mul_inv]
    exact (le_add_of_nonneg_right h3).trans_eq (by ring)

end CoreLean.WilsonLoop
