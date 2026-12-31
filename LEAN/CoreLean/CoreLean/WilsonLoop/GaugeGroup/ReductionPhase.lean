module

public import CoreLean.AverageHolo
public import CoreLean.ChartLog
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValueSegment
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The phase of the gauge reduction

The gauge transformation of [WL] `lem:gauge-reduction` moves the phase `Y` of a bond variable
`e^{iY}e^{iZ}` to the phase `Φ(X, Y, Z, A)` with
`e^{iΦ} = e^{iX} e^{iY} e^{iZ} e^{-i(X + A)} e^{-iZ}` (`eq:reduction-function`).  Its linear part is
`Y - A`, and the remainder `Ψ = Φ - (Y - A)` is of second order, in the precise form
`eq:reduction-remainder`: `Φ(X, 0, 0, 0) = 0` and `Φ(0, 0, Z, 0) = 0`, so that every term of `Ψ`
contains `Y` or `A`, or both `X` and `Z`.

## Main definitions

* `CoreLean.WilsonLoop.reductionPhase`: the function `Φ` of `eq:reduction-function`.
* `CoreLean.WilsonLoop.reductionRemainder`: the remainder `Ψ`.
* `CoreLean.WilsonLoop.ReductionConstants G ρ₀ c`: the properties (N1) and (N2) of the constants
  `ρ₀` and `c_G`.

## Main statements

* `CoreLean.WilsonLoop.exists_reductionConstants`: such constants exist.
* `CoreLean.WilsonLoop.ReductionConstants.norm_reductionRemainder_le`: the first line of
  `eq:reduction-remainder`.
* `CoreLean.WilsonLoop.ReductionConstants.norm_reductionRemainder_sub_le`: the bounds of the
  partial derivatives in `eq:reduction-remainder`, in the integrated form in which they are used.

## Implementation notes

* The norm is the operator norm, and `(X, Y, Z, A)` carries the maximum norm.  The derivatives are
  those of `Φ` on the quadruples of all matrices.  In the proof of `exists_reductionConstants` the
  constants depend only on `N`; the statement is for a given `G`, as in [WL].
* (N3), the curvature of a complex configuration, does not enter `lem:gauge-reduction`.
  `ReductionConstants.mono` allows the constants to be adjusted to it.

## References

* [WL] §4, (N1), (N2), `eq:reduction-function`, `eq:reduction-remainder`.
-/

@[expose] public section

open Set Filter Topology Metric

open Complex (I I_mul_I norm_I)

open NormedSpace (exp)

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The product `e^{iX} e^{iY} e^{iZ} e^{-i(X + A)} e^{-iZ}` at `w = (X, Y, Z, A)`, the argument of
the logarithm in [WL] `eq:reduction-function`. -/
def reductionProduct (w : Mat × Mat × Mat × Mat) : Mat :=
  exp (I • w.1) * exp (I • w.2.1) * exp (I • w.2.2.1) * exp (-(I • (w.1 + w.2.2.2))) *
    exp (-(I • w.2.2.1))

/-- **The function `Φ(X, Y, Z, A) = -i log(e^{iX} e^{iY} e^{iZ} e^{-i(X + A)} e^{-iZ})`** ([WL]
`eq:reduction-function`). -/
def reductionPhase (w : Mat × Mat × Mat × Mat) : Mat := -I • LogM (reductionProduct w)

/-- The remainder `Ψ(X, Y, Z, A) = Φ(X, Y, Z, A) - (Y - A)` ([WL] (N2)). -/
def reductionRemainder (w : Mat × Mat × Mat × Mat) : Mat := reductionPhase w - (w.2.1 - w.2.2.2)

/-- `Φ = (Y - A) + Ψ`. -/
theorem reductionPhase_eq (w : Mat × Mat × Mat × Mat) :
    reductionPhase w = w.2.1 - w.2.2.2 + reductionRemainder w := by
  rw [reductionRemainder, add_sub_cancel]

/-- `e^{iΦ} = e^{iX} e^{iY} e^{iZ} e^{-i(X + A)} e^{-iZ}`. -/
theorem exp_I_smul_reductionPhase {w : Mat × Mat × Mat × Mat} (hw : ‖reductionProduct w - 1‖ < 1) :
    exp (I • reductionPhase w) = reductionProduct w := by
  rw [reductionPhase, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, exp_LogM hw]

/-! ### The values on the axes -/

private theorem reductionPhase_of_product_eq_one {w : Mat × Mat × Mat × Mat}
    (hw : reductionProduct w = 1) : reductionPhase w = 0 := by
  have h : LogM (1 : Mat) = 0 := by
    simpa using LogM_exp (Z := (0 : Mat)) (by simpa using Real.log_pos one_lt_two)
  rw [reductionPhase, hw, h, smul_zero]

private theorem reductionPhase_of_product_eq_exp {w : Mat × Mat × Mat × Mat} {E : Mat}
    (hw : reductionProduct w = exp (I • E)) (hE : ‖E‖ < Real.log 2) : reductionPhase w = E := by
  rw [reductionPhase, hw, LogM_exp (by rwa [norm_smul, norm_I, one_mul]), smul_smul, neg_mul,
    I_mul_I, neg_neg, one_smul]

/-- `Φ(X, 0, 0, 0) = 0`. -/
@[simp]
theorem reductionPhase_X (X : Mat) : reductionPhase (X, 0, 0, 0) = 0 :=
  reductionPhase_of_product_eq_one (by simp [reductionProduct,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (I • X)))])

/-- `Φ(0, 0, Z, 0) = 0`. -/
@[simp]
theorem reductionPhase_Z (Z : Mat) : reductionPhase (0, 0, Z, 0) = 0 :=
  reductionPhase_of_product_eq_one (by simp [reductionProduct,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (I • Z)))])

/-- `Φ(0, Y, 0, 0) = Y` for a small `Y`. -/
theorem reductionPhase_Y {Y : Mat} (hY : ‖Y‖ < Real.log 2) :
    reductionPhase (0, Y, 0, 0) = Y :=
  reductionPhase_of_product_eq_exp (by simp [reductionProduct]) hY

/-- `Φ(0, 0, 0, A) = -A` for a small `A`. -/
theorem reductionPhase_A {A : Mat} (hA : ‖A‖ < Real.log 2) :
    reductionPhase (0, 0, 0, A) = -A :=
  reductionPhase_of_product_eq_exp (by simp [reductionProduct]) (by rwa [norm_neg])

/-! ### The constants -/

/-- **The constants `ρ₀` and `c_G` of the gauge reduction** ([WL] §4, (N1) and (N2)). -/
structure ReductionConstants (G : GaugeGroup N) (ρ c : ℝ) : Prop where
  /-- `ρ₀ > 0`. -/
  pos : 0 < ρ
  /-- `ρ₀ ≤ 1`. -/
  le_one : ρ ≤ 1
  /-- `c_G ≥ 1`. -/
  one_le : 1 ≤ c
  /-- (N1): `‖e^{iX} Q e^{-iX} - Q‖ ≤ c_G ‖X‖ ‖Q‖` for `X, Q ∈ 𝔤^c`, `‖X‖ ≤ ρ₀`. -/
  norm_Ad_sub_le : ∀ X ∈ G.lieC, ∀ Q ∈ G.lieC, ‖X‖ ≤ ρ →
    ‖Ad (expU (I • X)) Q - Q‖ ≤ c * ‖X‖ * ‖Q‖
  /-- (N2): the product is within the radius of convergence of the logarithm about `1`. -/
  norm_product_sub_one_lt : ∀ w : Mat × Mat × Mat × Mat, ‖w‖ < ρ → ‖reductionProduct w - 1‖ < 1
  /-- (N2): `Φ` has values in `𝔤^c`. -/
  phase_mem : ∀ X ∈ G.lieC, ∀ Y ∈ G.lieC, ∀ Z ∈ G.lieC, ∀ A ∈ G.lieC,
    ‖(X, Y, Z, A)‖ < ρ → reductionPhase (X, Y, Z, A) ∈ G.lieC
  /-- (N2): the first derivative of `Ψ` is bounded by `c_G`. -/
  norm_fderiv_le : ∀ w : Mat × Mat × Mat × Mat, ‖w‖ ≤ ρ / 2 →
    ‖fderiv ℂ (reductionRemainder (N := N)) w‖ ≤ c
  /-- (N2): the second derivative of `Ψ` is bounded by `c_G`. -/
  norm_fderiv_fderiv_le : ∀ w : Mat × Mat × Mat × Mat, ‖w‖ ≤ ρ / 2 →
    ‖fderiv ℂ (fderiv ℂ (reductionRemainder (N := N))) w‖ ≤ c

/-- The product `e^{iX} e^{iY} e^{iZ} e^{-i(X + A)} e^{-iZ}` is an entire function. -/
theorem analyticAt_reductionProduct (w : Mat × Mat × Mat × Mat) :
    AnalyticAt ℂ (reductionProduct (N := N)) w := by
  have h1 : AnalyticAt ℂ (fun w : Mat × Mat × Mat × Mat ↦ w.1) w := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun w : Mat × Mat × Mat × Mat ↦ w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun w : Mat × Mat × Mat × Mat ↦ w.2.2.1) w :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have h4 : AnalyticAt ℂ (fun w : Mat × Mat × Mat × Mat ↦ w.2.2.2) w :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  exact ((((analyticAt_exp_I_smul h1).mul (analyticAt_exp_I_smul h2)).mul
    (analyticAt_exp_I_smul h3)).mul (analyticAt_exp_neg_I_smul (h1.add h4))).mul
    (analyticAt_exp_neg_I_smul h3)

/-- `Ψ` is holomorphic where the product is within the radius of convergence of the logarithm. -/
theorem analyticAt_reductionRemainder {w : Mat × Mat × Mat × Mat}
    (hw : ‖reductionProduct w - 1‖ < 1) : AnalyticAt ℂ (reductionRemainder (N := N)) w := by
  have h : AnalyticAt ℂ (reductionPhase (N := N)) w :=
    ((analyticOnNhd_LogM _ hw).comp (analyticAt_reductionProduct w)).const_smul (c := -I)
  exact h.sub ((analyticAt_fst.comp analyticAt_snd).sub
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))

/-- The exponents of the five factors of the product are bounded by `2ρ`. -/
private theorem norm_exponents_le {X Y Z A : Mat} {ρ : ℝ} (h : ‖(X, Y, Z, A)‖ < ρ) :
    ∀ E ∈ [X, Y, Z, -(X + A), -Z], ‖E‖ ≤ 2 * ρ := by
  simp only [Prod.norm_mk, max_lt_iff] at h
  obtain ⟨hX, hY, hZ, hA⟩ := h
  have := norm_add_le X A
  have := norm_nonneg X
  simp only [List.forall_mem_cons, norm_neg, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem prod_map_exp_eq_reductionProduct (X Y Z A : Mat) :
    (([X, Y, Z, -(X + A), -Z].map fun E ↦ exp (I • E)).prod : Mat) =
      reductionProduct (X, Y, Z, A) := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_neg,
    reductionProduct, mul_assoc]

private theorem norm_reductionProduct_sub_one_lt {w : Mat × Mat × Mat × Mat}
    (hw : ‖w‖ < 1 / 5120) : ‖reductionProduct w - 1‖ < 1 := by
  obtain ⟨X, Y, Z, A⟩ := w
  rw [← prod_map_exp_eq_reductionProduct]
  have h : ∀ W ∈ [X, Y, Z, -(X + A), -Z].map fun E ↦ exp (I • E), ‖W - 1‖ ≤ (1 / 32 : ℝ) := by
    intro W hW
    obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hW
    have hE' := norm_exponents_le hw E hE
    have h1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (I • E)
    rw [norm_smul, norm_I, one_mul] at h1
    have h2 := Real.abs_exp_sub_one_le (x := ‖E‖) (by rw [abs_norm]; linarith)
    rw [abs_norm] at h2
    linarith [le_abs_self (Real.exp ‖E‖ - 1)]
  refine (List.norm_prod_sub_one_le_pow h).trans_lt ?_
  simp only [List.length_map, List.length_cons, List.length_nil]
  norm_num

private theorem reductionPhase_mem {G : GaugeGroup N} (hG : G.LieInput) {X Y Z A : Mat}
    (hX : X ∈ G.lieC) (hY : Y ∈ G.lieC) (hZ : Z ∈ G.lieC) (hA : A ∈ G.lieC)
    (hw : ‖(X, Y, Z, A)‖ < 1 / 5120) : reductionPhase (X, Y, Z, A) ∈ G.lieC := by
  have hC : ∀ E ∈ [X, Y, Z, -(X + A), -Z], E ∈ G.lieC := by
    have h1 := (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).add_mem hX hA)
    have h2 := (G.lieCSubmodule hG).neg_mem hZ
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨hX, hY, hZ, h1, h2⟩
  obtain ⟨E, hE, hEe, hEn⟩ := AverageHolo.exists_exp_prod_lieC hG _ (by norm_num)
    (norm_exponents_le hw) hC (by norm_num)
  have hprod : reductionProduct (X, Y, Z, A) = exp (I • E) := by
    have h := congrArg (Units.coeHom Mat) hEe
    rw [map_list_prod, List.map_map] at h
    change exp (I • E) = _ at h
    rw [h, ← prod_map_exp_eq_reductionProduct]
    rfl
  rw [reductionPhase_of_product_eq_exp hprod]
  · exact hE
  · refine hEn.trans_lt ?_
    norm_num
    linarith [log_two_gt_eighth]

/-- **The constants of the gauge reduction exist** ([WL] §4, "Such constants exist"). -/
theorem exists_reductionConstants (G : GaugeGroup N) (hG : G.LieInput) :
    ∃ ρ c : ℝ, ReductionConstants G ρ c := by
  have hsub : closedBall (0 : Mat × Mat × Mat × Mat) (1 / 5120 / 2) ⊆ ball 0 (1 / 5120) :=
    closedBall_subset_ball (by norm_num)
  have hΨ : AnalyticOnNhd ℂ (reductionRemainder (N := N)) (ball 0 (1 / 5120)) := fun w hw ↦
    analyticAt_reductionRemainder (norm_reductionProduct_sub_one_lt (mem_ball_zero_iff.1 hw))
  have : ProperSpace (Mat × Mat × Mat × Mat) := FiniteDimensional.proper ℂ _
  obtain ⟨c₁, hc₁⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hΨ.fderiv.continuousOn.mono hsub)
  obtain ⟨c₂, hc₂⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hΨ.fderiv.fderiv.continuousOn.mono hsub)
  refine ⟨1 / 5120, max 6 (max c₁ c₂), ?_⟩
  constructor
  · norm_num
  · norm_num
  · exact le_max_of_le_left (by norm_num)
  · intro X _ Q _ hX
    refine (norm_Ad_exp_sub_le (hX.trans (by norm_num)) Q).trans ?_
    gcongr
    exact le_max_left _ _
  · exact fun w hw ↦ norm_reductionProduct_sub_one_lt hw
  · exact fun X hX Y hY Z hZ A hA hw ↦ reductionPhase_mem hG hX hY hZ hA hw
  · exact fun w hw ↦ (hc₁ w (mem_closedBall_zero_iff.2 hw)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun w hw ↦ (hc₂ w (mem_closedBall_zero_iff.2 hw)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

namespace ReductionConstants

variable {G : GaugeGroup N} {ρ c : ℝ}

/-- The constants may be adjusted: `ρ₀` made smaller and `c_G` larger. -/
theorem mono (h : ReductionConstants G ρ c) {ρ' c' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ)
    (hc : c ≤ c') : ReductionConstants G ρ' c' where
  pos := hρ'
  le_one := hρ.trans h.le_one
  one_le := h.one_le.trans hc
  norm_Ad_sub_le X hX Q hQ hXρ := (h.norm_Ad_sub_le X hX Q hQ (hXρ.trans hρ)).trans (by gcongr)
  norm_product_sub_one_lt w hw := h.norm_product_sub_one_lt w (hw.trans_le hρ)
  phase_mem X hX Y hY Z hZ A hA hw := h.phase_mem X hX Y hY Z hZ A hA (hw.trans_le hρ)
  norm_fderiv_le w hw := (h.norm_fderiv_le w (hw.trans (by linarith))).trans hc
  norm_fderiv_fderiv_le w hw := (h.norm_fderiv_fderiv_le w (hw.trans (by linarith))).trans hc

/-- `c_G ≥ 0`. -/
theorem nonneg (h : ReductionConstants G ρ c) : 0 ≤ c := zero_le_one.trans h.one_le

/-- `Ψ` is holomorphic where the arguments have norm less than `ρ₀`. -/
theorem analyticAt_reductionRemainder (h : ReductionConstants G ρ c) {w : Mat × Mat × Mat × Mat}
    (hw : ‖w‖ < ρ) : AnalyticAt ℂ (reductionRemainder (N := N)) w :=
  WilsonLoop.analyticAt_reductionRemainder (h.norm_product_sub_one_lt w hw)

/-! ### The estimates `eq:reduction-remainder` -/

/-- The derivative of `Ψ` is `c_G`-Lipschitz where the arguments have norm at most `ρ₀/2`. -/
theorem norm_fderiv_sub_le (h : ReductionConstants G ρ c) {w w' : Mat × Mat × Mat × Mat}
    (hw : ‖w‖ ≤ ρ / 2) (hw' : ‖w'‖ ≤ ρ / 2) :
    ‖fderiv ℂ (reductionRemainder (N := N)) w - fderiv ℂ (reductionRemainder (N := N)) w'‖ ≤
      c * ‖w - w'‖ :=
  (convex_closedBall (0 : Mat × Mat × Mat × Mat) (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun _ hv ↦ (h.analyticAt_reductionRemainder
      ((mem_closedBall_zero_iff.1 hv).trans_lt (half_lt_self h.pos))).fderiv.differentiableAt)
    (fun v hv ↦ h.norm_fderiv_fderiv_le v (mem_closedBall_zero_iff.1 hv))
    (mem_closedBall_zero_iff.2 hw') (mem_closedBall_zero_iff.2 hw)

/-- A partial derivative of `Ψ` vanishes at a point near which `Ψ` is `0` in that direction. -/
private theorem fderiv_apply_eq_zero (h : ReductionConstants G ρ c) {w : Mat × Mat × Mat × Mat}
    (hw : ‖w‖ < ρ) (v : Mat × Mat × Mat × Mat)
    (h0 : ∀ᶠ s : ℂ in 𝓝 0, reductionRemainder (w + s • v) = 0) :
    fderiv ℂ (reductionRemainder (N := N)) w v = 0 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ reductionRemainder (w + s • v))
      (fderiv ℂ (reductionRemainder (N := N)) w v) 0 :=
    (h.analyticAt_reductionRemainder hw).differentiableAt.hasFDerivAt.hasLineDerivAt v
  exact h1.unique ((hasDerivAt_const (0 : ℂ) (0 : Mat)).congr_of_eventuallyEq h0)

/-- `‖s V‖ < log 2` for small `s`. -/
private theorem eventually_norm_smul_lt (V : Mat) : ∀ᶠ s : ℂ in 𝓝 0, ‖s • V‖ < Real.log 2 := by
  have hc : Continuous fun s : ℂ ↦ ‖s • V‖ := by fun_prop
  exact hc.continuousAt.eventually_lt_const (by simpa using Real.log_pos one_lt_two)

/-- `∂_X Ψ` vanishes at `(X, 0, 0, 0)`. -/
theorem fderiv_X_eq_zero (h : ReductionConstants G ρ c) {X : Mat} (hX : ‖X‖ < ρ) (V : Mat) :
    fderiv ℂ (reductionRemainder (N := N)) (X, 0, 0, 0) (V, 0, 0, 0) = 0 :=
  h.fderiv_apply_eq_zero (by simpa [Prod.norm_mk, h.pos] using hX) _
    (.of_forall fun s ↦ by simp [reductionRemainder])

/-- `∂_Z Ψ` vanishes at `(0, 0, Z, 0)`. -/
theorem fderiv_Z_eq_zero (h : ReductionConstants G ρ c) {Z : Mat} (hZ : ‖Z‖ < ρ) (V : Mat) :
    fderiv ℂ (reductionRemainder (N := N)) (0, 0, Z, 0) (0, 0, V, 0) = 0 :=
  h.fderiv_apply_eq_zero (by simpa [Prod.norm_mk, h.pos] using hZ) _
    (.of_forall fun s ↦ by simp [reductionRemainder])

/-- **The derivative of `Ψ` vanishes at the origin**: the linear part of `Φ` is `Y - A`. -/
theorem fderiv_zero (h : ReductionConstants G ρ c) :
    fderiv ℂ (reductionRemainder (N := N)) 0 = 0 := by
  have h0 : ‖(0 : Mat × Mat × Mat × Mat)‖ < ρ := by simpa using h.pos
  have h2 (V : Mat) : fderiv ℂ (reductionRemainder (N := N)) 0 (0, V, 0, 0) = 0 :=
    h.fderiv_apply_eq_zero h0 _ ((eventually_norm_smul_lt V).mono fun s hs ↦ by
      simp [reductionRemainder, reductionPhase_Y hs])
  have h4 (V : Mat) : fderiv ℂ (reductionRemainder (N := N)) 0 (0, 0, 0, V) = 0 :=
    h.fderiv_apply_eq_zero h0 _ ((eventually_norm_smul_lt V).mono fun s hs ↦ by
      simp [reductionRemainder, reductionPhase_A hs])
  refine ContinuousLinearMap.ext fun ⟨X, Y, Z, A⟩ ↦ ?_
  have e : ((X, Y, Z, A) : Mat × Mat × Mat × Mat) =
      (X, 0, 0, 0) + (0, Y, 0, 0) + (0, 0, Z, 0) + (0, 0, 0, A) := by simp
  rw [e, map_add, map_add, map_add, h2, h4]
  have h1 : fderiv ℂ (reductionRemainder (N := N)) 0 (X, 0, 0, 0) = 0 :=
    h.fderiv_X_eq_zero (X := 0) (by simpa using h.pos) X
  have h3 : fderiv ℂ (reductionRemainder (N := N)) 0 (0, 0, Z, 0) = 0 :=
    h.fderiv_Z_eq_zero (Z := 0) (by simpa using h.pos) Z
  rw [h1, h3]
  simp

/-- **A derivative of `Ψ` in a direction in which it vanishes at `w'`** is at most
`c_G ‖w - w'‖ ‖v‖` at `w`.  With `fderiv_X_eq_zero`, `w' = (X, 0, 0, 0)`, and `fderiv_Z_eq_zero`,
`w' = (0, 0, Z, 0)`, this gives the bounds `‖∂_X Ψ‖ ≤ c_G (‖Y‖ + ‖Z‖ + ‖A‖)` and
`‖∂_Z Ψ‖ ≤ c_G (‖X‖ + ‖Y‖ + ‖A‖)` of [WL] `eq:reduction-remainder`. -/
theorem norm_fderiv_apply_le_of_eq_zero (h : ReductionConstants G ρ c)
    {w w' v : Mat × Mat × Mat × Mat} (hw : ‖w‖ ≤ ρ / 2) (hw' : ‖w'‖ ≤ ρ / 2)
    (hv : fderiv ℂ (reductionRemainder (N := N)) w' v = 0) :
    ‖fderiv ℂ (reductionRemainder (N := N)) w v‖ ≤ c * ‖w - w'‖ * ‖v‖ := by
  simpa only [sub_apply, hv, sub_zero] using
    ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_sub_le hw hw') v

/-- `‖D Ψ(X, Y, Z, A)‖ ≤ c_G (‖X‖ + ‖Y‖ + ‖Z‖ + ‖A‖)`; in particular this bounds `∂_Y Ψ`. -/
theorem norm_fderiv_le_mul (h : ReductionConstants G ρ c) {X Y Z A : Mat}
    (hw : ‖(X, Y, Z, A)‖ ≤ ρ / 2) :
    ‖fderiv ℂ (reductionRemainder (N := N)) (X, Y, Z, A)‖ ≤ c * (‖X‖ + ‖Y‖ + ‖Z‖ + ‖A‖) := by
  have h1 := h.norm_fderiv_sub_le hw (w' := 0)
    (by rw [norm_zero]; exact (half_pos h.pos).le)
  rw [h.fderiv_zero, sub_zero, sub_zero] at h1
  refine h1.trans ?_
  have hc := h.nonneg
  gcongr
  simp only [Prod.norm_mk]
  have := norm_nonneg X; have := norm_nonneg Y; have := norm_nonneg Z; have := norm_nonneg A
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith

/-- The mean value inequality for `Ψ` along a segment. -/
private theorem norm_sub_le (h : ReductionConstants G ρ c) {w w' : Mat × Mat × Mat × Mat}
    {S : Set (Mat × Mat × Mat × Mat)} (hS : Convex ℝ S) (hSρ : ∀ v ∈ S, ‖v‖ ≤ ρ / 2) (hw : w ∈ S)
    (hw' : w' ∈ S) {C : ℝ}
    (hC : ∀ v ∈ S, ‖fderiv ℂ (reductionRemainder (N := N)) v (w' - w)‖ ≤ C) :
    ‖reductionRemainder w' - reductionRemainder w‖ ≤ C :=
  norm_image_sub_le_of_norm_fderiv_apply_le (𝕜 := ℂ)
    (fun v hv ↦ (h.analyticAt_reductionRemainder ((hSρ v (hS.segment_subset hw hw' hv)).trans_lt
      (half_lt_self h.pos))).differentiableAt)
    fun v hv ↦ hC v (hS.segment_subset hw hw' hv)

/-- The quadruples with the bounds `x, y, z, s` on the four arguments. -/
private def box (x y z s : ℝ) : Set (Mat × Mat × Mat × Mat) :=
  closedBall 0 x ×ˢ closedBall 0 y ×ˢ closedBall 0 z ×ˢ closedBall 0 s

private theorem mem_box {x y z s : ℝ} {X Y Z A : Mat} :
    (X, Y, Z, A) ∈ box x y z s ↔ ‖X‖ ≤ x ∧ ‖Y‖ ≤ y ∧ ‖Z‖ ≤ z ∧ ‖A‖ ≤ s := by
  simp [box, mem_prod]

private theorem convex_box (x y z s : ℝ) : Convex ℝ (box (N := N) x y z s) :=
  (convex_closedBall _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))

private theorem norm_le_of_mem_box {x y z s r : ℝ} (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r)
    (hs : s ≤ r) {v : Mat × Mat × Mat × Mat} (hv : v ∈ box x y z s) : ‖v‖ ≤ r := by
  obtain ⟨X, Y, Z, A⟩ := v
  obtain ⟨hX, hY, hZ, hA⟩ := mem_box.1 hv
  exact max_le (hX.trans hx) (max_le (hY.trans hy) (max_le (hZ.trans hz) (hA.trans hs)))

/-- **The differences of `Ψ`** ([WL] `eq:reduction-remainder`, second and third lines, integrated
over the first three arguments one after the other). -/
theorem norm_reductionRemainder_sub_le (h : ReductionConstants G ρ c) {x y z s : ℝ}
    (hx : x ≤ ρ / 2) (hy : y ≤ ρ / 2) (hz : z ≤ ρ / 2) (hs : s ≤ ρ / 2) {X X' Y Y' Z Z' A : Mat}
    (hX : ‖X‖ ≤ x) (hX' : ‖X'‖ ≤ x) (hY : ‖Y‖ ≤ y) (hY' : ‖Y'‖ ≤ y) (hZ : ‖Z‖ ≤ z)
    (hZ' : ‖Z'‖ ≤ z) (hA : ‖A‖ ≤ s) :
    ‖reductionRemainder (X', Y', Z', A) - reductionRemainder (X, Y, Z, A)‖ ≤
      c * (y + z + s) * ‖X' - X‖ + c * (x + y + z + s) * ‖Y' - Y‖ +
        c * (x + y + s) * ‖Z' - Z‖ := by
  have hc := h.nonneg
  have hx0 := (norm_nonneg X).trans hX
  have hy0 := (norm_nonneg Y).trans hY
  have hz0 := (norm_nonneg Z).trans hZ
  have hs0 := (norm_nonneg A).trans hA
  have hρ (v : Mat × Mat × Mat × Mat) (hv : v ∈ box x y z s) : ‖v‖ ≤ ρ / 2 :=
    norm_le_of_mem_box hx hy hz hs hv
  have h1 : ‖reductionRemainder (X', Y, Z, A) - reductionRemainder (X, Y, Z, A)‖ ≤
      c * (y + z + s) * ‖X' - X‖ := by
    refine h.norm_sub_le (convex_box x y z s) hρ (mem_box.2 ⟨hX, hY, hZ, hA⟩)
      (mem_box.2 ⟨hX', hY, hZ, hA⟩) fun ⟨X₁, Y₁, Z₁, A₁⟩ hv ↦ ?_
    obtain ⟨hX₁, hY₁, hZ₁, hA₁⟩ := mem_box.1 hv
    simp only [Prod.mk_sub_mk, sub_self]
    refine (h.norm_fderiv_apply_le_of_eq_zero (hρ _ hv) (w' := (X₁, 0, 0, 0))
      (hρ _ (mem_box.2 (by simp [hX₁, hy0, hz0, hs0])))
      (h.fderiv_X_eq_zero ((hX₁.trans hx).trans_lt (half_lt_self h.pos)) _)).trans ?_
    have h1 : ‖(X₁, Y₁, Z₁, A₁) - (X₁, 0, 0, 0)‖ ≤ y + z + s := by
      simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_le_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h2 : ‖((X' - X, 0, 0, 0) : Mat × Mat × Mat × Mat)‖ = ‖X' - X‖ := by simp [Prod.norm_mk]
    rw [h2]
    gcongr
  have h2 : ‖reductionRemainder (X', Y', Z, A) - reductionRemainder (X', Y, Z, A)‖ ≤
      c * (x + y + z + s) * ‖Y' - Y‖ := by
    refine h.norm_sub_le (convex_box x y z s) hρ (mem_box.2 ⟨hX', hY, hZ, hA⟩)
      (mem_box.2 ⟨hX', hY', hZ, hA⟩) fun ⟨X₁, Y₁, Z₁, A₁⟩ hv ↦ ?_
    obtain ⟨hX₁, hY₁, hZ₁, hA₁⟩ := mem_box.1 hv
    have e : ‖((X', Y', Z, A) - (X', Y, Z, A) : Mat × Mat × Mat × Mat)‖ = ‖Y' - Y‖ := by
      simp [Prod.norm_mk]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le_mul (hρ _ hv)) _).trans ?_
    rw [e]
    gcongr
  have h3 : ‖reductionRemainder (X', Y', Z', A) - reductionRemainder (X', Y', Z, A)‖ ≤
      c * (x + y + s) * ‖Z' - Z‖ := by
    refine h.norm_sub_le (convex_box x y z s) hρ (mem_box.2 ⟨hX', hY', hZ, hA⟩)
      (mem_box.2 ⟨hX', hY', hZ', hA⟩) fun ⟨X₁, Y₁, Z₁, A₁⟩ hv ↦ ?_
    obtain ⟨hX₁, hY₁, hZ₁, hA₁⟩ := mem_box.1 hv
    simp only [Prod.mk_sub_mk, sub_self]
    refine (h.norm_fderiv_apply_le_of_eq_zero (hρ _ hv) (w' := (0, 0, Z₁, 0))
      (hρ _ (mem_box.2 (by simp [hZ₁, hx0, hy0, hs0])))
      (h.fderiv_Z_eq_zero ((hZ₁.trans hz).trans_lt (half_lt_self h.pos)) _)).trans ?_
    have h1 : ‖(X₁, Y₁, Z₁, A₁) - (0, 0, Z₁, 0)‖ ≤ x + y + s := by
      simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_le_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h2 : ‖((0, 0, Z' - Z, 0) : Mat × Mat × Mat × Mat)‖ = ‖Z' - Z‖ := by simp [Prod.norm_mk]
    rw [h2]
    gcongr
  calc _ = ‖(reductionRemainder (X', Y, Z, A) - reductionRemainder (X, Y, Z, A)) +
        (reductionRemainder (X', Y', Z, A) - reductionRemainder (X', Y, Z, A)) +
        (reductionRemainder (X', Y', Z', A) - reductionRemainder (X', Y', Z, A))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h3)

/-- **The remainder `Ψ` is of second order** ([WL] `eq:reduction-remainder`, first line):
`‖Ψ(X, Y, Z, A)‖ ≤ c_G [(‖Y‖ + ‖A‖)(‖X‖ + ‖Y‖ + ‖Z‖ + ‖A‖) + ‖X‖‖Z‖]` where the arguments have norm
at most `ρ₀/2`. -/
theorem norm_reductionRemainder_le (h : ReductionConstants G ρ c) {X Y Z A : Mat}
    (hw : ‖(X, Y, Z, A)‖ ≤ ρ / 2) :
    ‖reductionRemainder (X, Y, Z, A)‖ ≤
      c * ((‖Y‖ + ‖A‖) * (‖X‖ + ‖Y‖ + ‖Z‖ + ‖A‖) + ‖X‖ * ‖Z‖) := by
  have hc := h.nonneg
  simp only [Prod.norm_mk, max_le_iff] at hw
  obtain ⟨hX, hY, hZ, hA⟩ := hw
  -- `Ψ(X, 0, Z, 0)`, from `Ψ(0, 0, Z, 0) = 0`
  have h1 : ‖reductionRemainder (X, 0, Z, 0)‖ ≤ c * ‖Z‖ * ‖X‖ := by
    simpa [reductionRemainder] using h.norm_reductionRemainder_sub_le (X := 0) (X' := X) (Y := 0)
      (Y' := 0) (Z := Z) (Z' := Z) (A := 0) hX (y := 0) (by linarith [h.pos]) hZ (s := 0)
      (by linarith [h.pos]) (by simp) le_rfl (by simp) (by simp) le_rfl le_rfl (by simp)
  -- `Ψ(X, Y, Z, A) - Ψ(X, 0, Z, 0)`, in the direction `(0, Y, 0, A)`
  have h2 : ‖reductionRemainder (X, Y, Z, A) - reductionRemainder (X, 0, Z, 0)‖ ≤
      c * (‖X‖ + ‖Y‖ + ‖Z‖ + ‖A‖) * (‖Y‖ + ‖A‖) := by
    have hρ (v : Mat × Mat × Mat × Mat) (hv : v ∈ box ‖X‖ ‖Y‖ ‖Z‖ ‖A‖) : ‖v‖ ≤ ρ / 2 :=
      norm_le_of_mem_box hX hY hZ hA hv
    refine h.norm_sub_le (convex_box ‖X‖ ‖Y‖ ‖Z‖ ‖A‖) hρ (mem_box.2 (by simp))
      (mem_box.2 (by simp)) fun ⟨X₁, Y₁, Z₁, A₁⟩ hv ↦ ?_
    obtain ⟨hX₁, hY₁, hZ₁, hA₁⟩ := mem_box.1 hv
    have e : ‖((X, Y, Z, A) - (X, 0, Z, 0) : Mat × Mat × Mat × Mat)‖ ≤ ‖Y‖ + ‖A‖ := by
      simp [Prod.norm_mk]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le_mul (hρ _ hv)) _).trans ?_
    gcongr
  calc _ = ‖(reductionRemainder (X, Y, Z, A) - reductionRemainder (X, 0, Z, 0)) +
        reductionRemainder (X, 0, Z, 0)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)
    _ = _ := by ring

end ReductionConstants

end CoreLean.WilsonLoop
