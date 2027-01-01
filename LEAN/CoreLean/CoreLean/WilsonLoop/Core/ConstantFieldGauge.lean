module

public import CoreLean.WilsonLoop.Core.GaugedMove
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeReal

/-!
# The gauge of a move by a constant field

On the trivial configuration let `H` be a constant form.  The derivative `Λ` of the transformation of a gauged move
in the direction `H` vanishes at the centres of the blocks of the determining set.  This is the reason why `Λ_W A` is of
the second order in the ratio of the block size to the unit (Core, `lem:collar-flow`, "Three linear maps").

By linearity `H` can be taken to have one non-zero component `X`, in the direction `μ₀`.  The configuration `e^{itH}`
is then `w = e^{itX}` at the bonds of the direction `μ₀` and `1` at the others.  Its transport along every staircase
from `y` to `x` is `w^{x_{μ₀} - y_{μ₀}}`, its average is the same configuration for `w^L`, and the site factor is the
exponential of the mean of `it(x_{μ₀} - y_{μ₀})X` over a centred block, which is zero.  So the transformation is
`1` for all small `t`, without an expansion.

## Main statements

* `CoreLean.WilsonLoop.principalAdmissibleFactorData_axisField`
* `CoreLean.WilsonLoop.moveGaugeDeriv_one_const_eq_zero`

## References

* Core `lem:collar-flow`, `eq:site-factors`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational BlockPaths LatticePaths Filter
open scoped Topology

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The configuration with the value `w` at the bonds of the direction `μ₀` and the value `1` at the others. -/
def axisField (n : ℕ) (μ₀ : Fin 4) (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Config N n :=
  fun μ _ ↦ if μ = μ₀ then w else 1

variable {μ₀ : Fin 4} {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}

theorem hol_segZ_axisField (μ : Fin 4) (q : Site n) (k : ℤ) :
    (axisField n μ₀ w).hol (segZ μ q k) = if μ = μ₀ then w ^ k else 1 := by
  have hval (z : Site n) : (axisField n μ₀ w).val ⟨z, μ, true⟩ = if μ = μ₀ then w else 1 := rfl
  induction k using Int.induction_on with
  | zero => rw [segZ_zero, LatticePaths.hol_nil, zpow_zero, ite_self]
  | succ k ih =>
    rw [hol_segZ_succ, ih, hval]
    split_ifs
    · rw [zpow_add_one]
    · rw [mul_one]
  | pred k ih =>
    have h₁ := hol_segZ_succ (U := axisField n μ₀ w) μ q (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih, hval] at h₁
    rw [← mul_inv_eq_iff_eq_mul.2 h₁]
    split_ifs
    · rw [zpow_sub_one]
    · rw [inv_one, mul_one]

theorem hol_stair_axisField (y : Site n) (m : Fin 4 → ℤ) : ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ),
    (axisField n μ₀ w).hol (stair y m l o) = w ^ (l.map fun σ ↦ if σ = μ₀ then m σ else 0).sum
  | [], o => by rw [stair, LatticePaths.hol_nil, List.map_nil, List.sum_nil, zpow_zero]
  | σ :: l, o => by
    rw [stair, LatticePaths.hol_append, hol_segZ_axisField, hol_stair_axisField y m l, List.map_cons, List.sum_cons,
      zpow_add]
    split_ifs
    · rfl
    · rw [zpow_zero]

/-- The transport of the configuration along every path of `𝐆(y, x)`. -/
theorem holG_axisField (y : Site n) (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) :
    RelativeAverage.holG (axisField n μ₀ w) y h x Γ = w ^ offP h x μ₀ := by
  rw [RelativeAverage.holG, hol_stair_axisField]
  congr 1
  rw [((ordG_perm h x Γ).map fun σ ↦ if σ = μ₀ then offP h x σ else 0).sum_eq]
  fin_cases μ₀ <;> simp

/-- The mean transport of the configuration. -/
theorem trans_axisField (y : Site n) (h : ℕ) (x : Pts h) :
    RelativeAverage.trans (axisField n μ₀ w) y h x = w ^ offP h x μ₀ := by
  have h₁ : RelativeAverage.expsG (axisField n μ₀ w) y h x = fun _ ↦ 0 := by
    funext i
    rw [RelativeAverage.expsG, holG_axisField, holG_axisField, mul_inv_cancel, Units.val_one, LogM_one, smul_zero]
  rw [RelativeAverage.trans, h₁, holG_axisField]
  simp [MeanTransports.mean, RelativeAverage.meanV_zero (card_ords_pos (offP h x))]

/-- The average of the configuration is the same configuration for the power `L` of the value. -/
theorem Mcfg_axisField (h m k : ℕ)
    (inN : (Mat)ˣ → Prop) {log : (Mat)ˣ → Mat} (hlog : log 1 = 0) (j : ℕ) :
    Mcfg h m k inN log j (axisField (nn h m k j) μ₀ w) =
      axisField (nn h m k (j + 1)) μ₀ (w ^ ((2 * h + 1 : ℕ) : ℤ)) := by
  funext κ y
  have hk (z : Site (nn h m k j)) (L : ℤ) :
      (axisField (nn h m k j) μ₀ w).hol (segZ κ z L) = if κ = μ₀ then w ^ L else 1 := hol_segZ_axisField κ z L
  have hg (z : Site (nn h m k j)) (x : Pts h) (Γ : Ords (offP h x)) :
      (axisField (nn h m k j) μ₀ w).hol (stair z (offP h x) (ordG h x Γ) 0) = w ^ offP h x μ₀ :=
    holG_axisField z h x Γ
  have hloop : ∀ x : Pts h,
      w ^ offP h x μ₀ * (if κ = μ₀ then w ^ ((2 * h + 1 : ℕ) : ℤ) else 1) * (w ^ offP h x μ₀)⁻¹ *
        (if κ = μ₀ then w ^ ((2 * h + 1 : ℕ) : ℤ) else 1)⁻¹ = 1 := fun x ↦ by
    split_ifs
    · rw [← zpow_add, ← zpow_neg, ← zpow_add, ← zpow_neg, ← zpow_add]
      rw [show offP h x μ₀ + ((2 * h + 1 : ℕ) : ℤ) + -offP h x μ₀ + -((2 * h + 1 : ℕ) : ℤ) = 0 by ring, zpow_zero]
    · group
  change AverageHolo.avgG inN log (axisField (nn h m k j) μ₀ w) (up h m k j y) κ h ((2 * h + 1 : ℕ) : ℤ) = _
  unfold AverageHolo.avgG AverageHolo.avgZ Average.avg Average.beta Average.loop
  simp only [hk, hg, hloop, hlog, smul_zero, Finset.sum_const_zero, expU_zero, one_mul, ite_self]
  rw [axisField]

/-- The offsets of a centred block have the sum zero. -/
theorem sum_offP_eq_zero (h : ℕ) (μ : Fin 4) : ∑ x : Pts h, ((offP h x μ : ℤ) : ℂ) = 0 := by
  have h₁ : ∑ x : Pts h, ((offP h x μ : ℤ) : ℂ) = ∑ x : Pts h, -((offP h x μ : ℤ) : ℂ) := by
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin 4 ↦ Fin.revPerm) _ _ fun x ↦ ?_
    have h₂ : offP h (fun σ ↦ Fin.rev (x σ)) μ = -offP h x μ := by
      have := (x μ).isLt
      simp only [offP, Fin.val_rev]
      omega
    change _ = -((offP h (fun σ ↦ Fin.rev (x σ)) μ : ℤ) : ℂ)
    rw [h₂, Int.cast_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at h₁
  exact self_eq_neg.1 h₁

theorem expU_I_smul_zpow (X : Mat) (k : ℤ) :
    expU (Complex.I • X) ^ k = expU (Complex.I • (k : ℂ) • X) := by
  have hc (a : ℂ) : Commute (Complex.I • a • X) (Complex.I • X) :=
    (((Commute.refl X).smul_left a).smul_left Complex.I).smul_right Complex.I
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Int.cast_zero, zero_smul, smul_zero, expU_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, ← CoreLean.expU_add_of_commute (hc _), ← smul_add, Int.cast_add, Int.cast_one, add_smul,
      one_smul]
  | pred k ih =>
    rw [zpow_sub_one, ih, CoreLean.expU_inv, ← CoreLean.expU_add_of_commute (hc _).neg_right, ← sub_eq_add_neg,
      ← smul_sub, Int.cast_sub, Int.cast_one, sub_smul, one_smul]

/-- **The site factors of the configuration are `1`**: the mean of the offsets of a centred block is zero. -/
theorem principalAdmissibleStepFactor_axisField [NeZero N] (S : SeqDom) (j : ℕ) {X : Mat}
    (hX : (hS S : ℝ) * ‖X‖ ≤ 1 / 4) (y : Site (nn (hS S) S.mT S.k (j + 1))) :
    principalAdmissibleStepFactor S .mean RelativeAverage.oneC j (axisField _ μ₀ (expU (Complex.I • X))) y = 1 := by
  have hZ (x : Pts (hS S)) : ‖Complex.I • ((offP (hS S) x μ₀ : ℤ) : ℂ) • X‖ ≤ 1 / 4 := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_intCast]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X)).trans hX
    have h₁ := (x μ₀).isLt
    have h₂ : |offP (hS S) x μ₀| ≤ (hS S : ℤ) := by
      simp only [offP]; rw [abs_le]; omega
    exact_mod_cast h₂
  have hr (x : Pts (hS S)) : blockTransport .mean (axisField _ μ₀ (expU (Complex.I • X)))
      (up (hS S) S.mT S.k j y) (hS S) x *
        (blockTransport .mean (averaged S (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) j) (up (hS S) S.mT S.k j y)
          (hS S) x)⁻¹ = expU (Complex.I • ((offP (hS S) x μ₀ : ℤ) : ℂ) • X) := by
    rw [averaged_oneC]
    change RelativeAverage.trans _ _ _ x * (RelativeAverage.trans _ _ _ x)⁻¹ = _
    rw [trans_axisField, RelativeAverage.trans_oneC, inv_one, mul_one, expU_I_smul_zpow]
  have hn (x : Pts (hS S)) : ‖((expU (Complex.I • ((offP (hS S) x μ₀ : ℤ) : ℂ) • X) : (Mat)ˣ) : Mat) - 1‖ < 1 := by
    rw [expU_val]
    exact (RetainedSmallField.norm_exp_sub_one_le_two ((hZ x).trans (by norm_num))).trans_lt
      (by linarith only [hZ x])
  have hl2 : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  rw [principalAdmissibleStepFactor_eq_series S .mean RelativeAverage.oneC j _ y fun x ↦ by rw [hr x]; exact hn x]
  change expU (((S.L : ℂ) ^ 4)⁻¹ • ∑ x, LogM (_ : Mat)) = 1
  have hs : ∑ x : Pts (hS S), LogM ((expU (Complex.I • ((offP (hS S) x μ₀ : ℤ) : ℂ) • X) : (Mat)ˣ) : Mat) = 0 := by
    have h₁ (x : Pts (hS S)) : LogM ((expU (Complex.I • ((offP (hS S) x μ₀ : ℤ) : ℂ) • X) : (Mat)ˣ) : Mat) =
        ((offP (hS S) x μ₀ : ℤ) : ℂ) • Complex.I • X := by
      rw [expU_val, LogM_exp ((hZ x).trans_lt hl2), smul_comm]
    rw [Finset.sum_congr rfl fun x _ ↦ h₁ x, ← Finset.sum_smul, sum_offP_eq_zero, zero_smul]
  rw [Finset.sum_congr rfl fun x _ ↦ congrArg (fun W : (Mat)ˣ ↦ LogM (W : Mat)) (hr x), hs, smul_zero, expU_zero]

/-- **The normalised configurations of the averaging procedure** for a constant field in one direction, and the
site factors up to the level `j`, which are `1`. -/
theorem principalAdmissibleFactorData_axisField [NeZero N] (S : SeqDom) {X : Mat} : ∀ j : ℕ,
    (S.L : ℝ) ^ j * ‖X‖ ≤ 1 / 4 →
    principalAdmissibleFactorData S .mean RelativeAverage.oneC (axisField _ μ₀ (expU (Complex.I • X))) j =
      (axisField _ μ₀ (expU (Complex.I • ((S.L : ℂ) ^ j) • X)), fun _ ↦ 1)
  | 0, _ => by rw [pow_zero, one_smul]; rfl
  | j + 1, hX => by
    have hL := SequenceAverages.L_eq S
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h₀ : 0 ≤ (S.L : ℝ) ^ j * ‖X‖ := by positivity
    have h₁ : (S.L : ℝ) ^ j * ‖X‖ ≤ 1 / 4 := by
      rw [pow_succ] at hX
      have h₂ := mul_le_mul_of_nonneg_right hL₁ h₀
      linarith only [hX, h₂]
    have h₂ : (hS S : ℝ) * ‖((S.L : ℂ) ^ j) • X‖ ≤ 1 / 4 := by
      rw [norm_smul, norm_pow, Complex.norm_natCast]
      have h₃ : (hS S : ℝ) ≤ S.L := by exact_mod_cast (by omega : hS S ≤ S.L)
      refine (mul_le_mul_of_nonneg_right h₃ h₀).trans ?_
      rw [pow_succ] at hX
      linarith only [hX]
    have ih := principalAdmissibleFactorData_axisField S j h₁
    have hstep : principalAdmissibleStepFactor S .mean RelativeAverage.oneC j
        (axisField _ μ₀ (expU (Complex.I • ((S.L : ℂ) ^ j) • X))) = fun _ ↦ 1 :=
      funext fun y ↦ principalAdmissibleStepFactor_axisField S j h₂ y
    have hM := Mcfg_axisField (hS S) S.mT S.k (fun _ ↦ True) (log := fun W : (Mat)ˣ ↦ LogM (W : Mat))
      (μ₀ := μ₀) (w := expU (Complex.I • ((S.L : ℂ) ^ j) • X)) LogM_one j
    have hw : expU (Complex.I • ((S.L : ℂ) ^ j) • X) ^ ((2 * hS S + 1 : ℕ) : ℤ) =
        expU (Complex.I • ((S.L : ℂ) ^ (j + 1)) • X) := by
      rw [expU_I_smul_zpow, Int.cast_natCast, ← hL, smul_smul (S.L : ℂ) ((S.L : ℂ) ^ j) X, ← pow_succ']
    rw [hw] at hM
    refine Prod.ext ?_ ?_
    · change (Mcfg (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Mat)ˣ ↦ LogM (W : Mat)) j
        (principalAdmissibleFactorData S .mean RelativeAverage.oneC _ j).1).gauge (fun y ↦
          (principalAdmissibleStepFactor S .mean RelativeAverage.oneC j (principalAdmissibleFactorData S .mean RelativeAverage.oneC _ j).1 y)⁻¹) = _
      rw [ih, hstep, hM]
      funext μ y
      simp only [Config.gauge, inv_one, one_mul, mul_one]
    · change (fun y ↦ (principalAdmissibleFactorData S .mean RelativeAverage.oneC _ j).2 (up (hS S) S.mT S.k j y) *
        principalAdmissibleStepFactor S .mean RelativeAverage.oneC j (principalAdmissibleFactorData S .mean RelativeAverage.oneC _ j).1 y) = _
      rw [ih, hstep]
      funext y
      exact mul_one _

/-- **The transformation of the move of the trivial configuration by a small constant form is `1`** at the points of
the determining set, for a form with one component. -/
theorem principalAdmissibleTransformation_axisField [NeZero N] (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Γ j) {X : Mat} (hX : (S.L : ℝ) ^ j * ‖X‖ ≤ 1 / 4) :
    principalAdmissibleTransformation S .mean RelativeAverage.oneC (axisField _ μ₀ (expU (Complex.I • X)))
      (crd S 0 y) = 1 := by
  have h₁ := principalAdmissibleTransformation_mul_factor (S := S) (U := RelativeAverage.oneC) hj hy
    (axisField (SequenceAverages.N0 S) μ₀ (expU (Complex.I • X)))
  rw [principalAdmissibleFactorData_axisField S j hX, mul_one] at h₁
  exact h₁

/-- **The derivative `Λ₁H` vanishes at the block centres for a constant form `H`** (Core, `lem:collar-flow`, "Three
linear maps"). -/
theorem moveGaugeDeriv_one_const_eq_zero [NeZero N] (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Γ j)
    (hd : DifferentiableAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦
      (principalAdmissibleTransformation S .mean RelativeAverage.oneC
        (AverageHolo.moveC RelativeAverage.oneC (aC S • A)) (crd S 0 y) : Mat)) 0) (X : Fin 4 → Mat) :
    moveGaugeDeriv S RelativeAverage.oneC (fun μ _ ↦ X μ) (crd S 0 y) = 0 := by
  -- a form with one component
  have key (μ₀ : Fin 4) (Y : Mat) :
      moveGaugeDeriv S RelativeAverage.oneC (fun μ _ ↦ if μ = μ₀ then Y else 0) (crd S 0 y) = 0 := by
    obtain ⟨F, hF⟩ : ∃ F : Form1 N (SequenceAverages.N0 S), F = fun μ _ ↦ if μ = μ₀ then Y else 0 := ⟨_, rfl⟩
    have hline : HasDerivAt (fun t : ℂ ↦ t • F) F 0 := by
      have h₂ := (hasDerivAt_id (0 : ℂ)).smul_const F
      rw [one_smul] at h₂
      exact h₂
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq
      (l := fun A : Form1 N (SequenceAverages.N0 S) ↦
        (principalAdmissibleTransformation S .mean RelativeAverage.oneC
          (AverageHolo.moveC RelativeAverage.oneC (aC S • A)) (crd S 0 y) : Mat))
      (f := fun t : ℂ ↦ t • F) (0 : ℂ) hd.hasFDerivAt hline (zero_smul ℂ F).symm
    have hc : Tendsto (fun t : ℂ ↦ (S.L : ℝ) ^ j * ‖t • aC S • Y‖) (𝓝 0) (𝓝 0) := by
      have h₂ : Continuous fun t : ℂ ↦ (S.L : ℝ) ^ j * ‖t • aC S • Y‖ := by fun_prop
      have h₃ := h₂.tendsto 0
      rwa [zero_smul, norm_zero, mul_zero] at h₃
    have hev : (fun t : ℂ ↦ (principalAdmissibleTransformation S .mean RelativeAverage.oneC
        (AverageHolo.moveC RelativeAverage.oneC (aC S • t • F)) (crd S 0 y) : Mat)) =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [hc.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
      have h₂ : AverageHolo.moveC RelativeAverage.oneC (aC S • t • F) =
          axisField (SequenceAverages.N0 S) μ₀ (expU (Complex.I • t • aC S • Y)) := by
        funext μ z
        have h₃ : (aC S • t • F) μ z = if μ = μ₀ then t • aC S • Y else 0 := by
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hF]
          change aC S • t • (if μ = μ₀ then Y else 0) = _
          split_ifs
          · exact smul_comm (aC S) t Y
          · rw [smul_zero, smul_zero]
        rw [AverageHolo.moveC, h₃, axisField]
        split_ifs
        · exact mul_one _
        · rw [smul_zero, expU_zero]; exact mul_one _
      rw [h₂, principalAdmissibleTransformation_axisField S hj hy ht, Units.val_one]
    have h₂ := h₁.unique ((hasDerivAt_const (0 : ℂ) (1 : Mat)).congr_of_eventuallyEq hev)
    rw [← hF, moveGaugeDeriv, h₂, smul_zero]
  have hsum : (fun μ _ ↦ X μ : Form1 N (SequenceAverages.N0 S)) =
      ∑ μ₀ : Fin 4, fun (μ : Fin 4) (_ : Site (SequenceAverages.N0 S)) ↦ if μ = μ₀ then X μ₀ else 0 := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_ite_eq Finset.univ μ X, ite_eq_left (Finset.mem_univ μ)]
  unfold moveGaugeDeriv at key ⊢
  rw [hsum, map_sum, Finset.smul_sum]
  exact Finset.sum_eq_zero fun μ₀ _ ↦ key μ₀ (X μ₀)

end CoreLean.WilsonLoop

end

end
