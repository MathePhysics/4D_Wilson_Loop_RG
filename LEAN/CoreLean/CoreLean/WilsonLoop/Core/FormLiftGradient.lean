module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Core.FormGalerkin
public import CoreLean.WilsonLoop.Core.FormSourceMap
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.GaugeParameterOne
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean

/-!
# The transpose of the lift on a gradient

Let `∇ᵀ_U` be the transpose of the full covariant gradient of the one-forms (`gradUT`). The
transposed lift of two runs maps a source `∇ᵀt` of run B to a source `∇ᵀt'` of run A, with `t'`
bounded by `t` nearby. This is the dual form of the gradient part of Supplement
`lem:form-lift`(iii). This file proves it at the trivial configuration, where it is exact, also with
the cut `χ_A` in the lift.

## Main definitions and statements

* `MultiscaleAverages.straightLiftT_one_eq`: `𝓛ᵀg = Q₁g - w₊Δ χ_A 𝖥g` at the trivial
  configuration, where `Δ` is the second difference in the direction of the bond and `𝖥` the mean
  over the crossing bonds.
* `MultiscaleAverages.liftGradientTensor`: the tensor `t'`, by an explicit formula in `t`.
* `MultiscaleAverages.straightLiftT_one_gradUT`: the identity `𝓛ᵀ∇ᵀt = ∇ᵀt'`.
* `MultiscaleAverages.norm_liftGradientTensor_le`: the local bound of `t'`.
* `Lattices.SeqDom.IsLocalShift.exists_firstLiftT_one_gradUT_eq`: the statement for the two runs.

## Implementation notes

The cut stands in front of `Q₁𝒯 - 1`, which at the trivial configuration is a multiple of a second
difference. The transpose of this factor is a divergence of whatever stands behind it, so the cut
needs no condition. The other part is the average of a divergence, which is the divergence of the
mean over the crossing bonds because the interior bonds cancel (`lem:divergence-relations`).

## References

Supplement `lem:form-lift`(ii), (iii), `eq:lift-defect`, `lem:divergence-relations`,
`prop:form-galerkin`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths PairConcrete
  ConcretePairing RetainedUnit Transports

variable {N : ℕ}

namespace MultiscaleAverages

variable {h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)
local notation "Lr" => ((2 * h + 1 : ℕ) : ℝ)

/-! ### The average of a divergence at the trivial configuration -/

/-- **The average of a divergence is the divergence of the mean over the crossing bonds**, without
error at the trivial configuration (Supplement `lem:divergence-relations`). -/
theorem QpStep_one_Ds1 (hj : j < k) (a : ℂ) (v : Form1 N Fine) :
    QpStep h m k j 1 (Ds1 a 1 v) = Ds1 (a * Lc) 1 (faceAverage h m k j 1 v) := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hv : Ds1 a 1 v = ∑ κ, a⁻¹ • Dbw 1 1 κ (v κ) := by
    funext z
    simp [Ds1, Finset.sum_apply, Dbw_one]
  funext y
  rw [hv, map_sum, Finset.sum_apply, Ds1]
  refine sum_congr rfl fun κ _ ↦ ?_
  have e := faceAverage_one_sub hj v κ (y - unit _ κ)
  rw [sub_add_cancel] at e
  rw [map_smul, Pi.smul_apply, Dbw_one, e, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hL, mul_one]

/-- **The average of one-forms is a mean of block averages over the shifts along the bond**, at the
trivial configuration (Core `eq:straight-average`). -/
theorem Qstep_one_apply_eq_sum_QpStep (B : Form1 N Fine) (μ : Fin 4) (y : Site Coarse) :
    Qstep h m k j 1 B μ y = Lc⁻¹ • ∑ i ∈ range (2 * h + 1),
      QpStep h m k j 1 (fun z ↦ B μ (z + i • unit _ μ)) y := by
  rw [Qstep_one_apply_sum, sum_product_right]
  simp only [QpStep_one_apply, ← smul_sum, smul_smul]
  congr 1
  push_cast
  rw [← mul_inv]
  ring

/-- The mean over the lines of a coarse bond of the means over the crossing bonds of the shifted
tensor: the tensor of `Q₁∇ᵀt` at the trivial configuration (Supplement `lem:form-lift`(iii), the
part of `𝒯`). -/
def lineFaceAverage (t : Form2 N Fine) : Form2 N Coarse := fun κ ν y ↦
  Lc⁻¹ • ∑ i ∈ range (2 * h + 1),
    faceAverage h m k j 1 (fun κ z ↦ t κ ν (z + i • unit _ ν)) κ y

theorem lineFaceAverage_apply (t : Form2 N Fine) (κ ν : Fin 4) (y : Site Coarse) :
    lineFaceAverage t κ ν y = Lc⁻¹ • ∑ i ∈ range (2 * h + 1),
      faceAverage h m k j 1 (fun κ z ↦ t κ ν (z + i • unit _ ν)) κ y := rfl

/-- **The average of `∇ᵀt` is `∇ᵀ` of an average of `t`**, at the trivial configuration. This is the
dual form of the differences of `𝒯X` in the proof of Supplement `lem:form-lift`(iii). -/
theorem Qstep_one_gradUT (hj : j < k) (a : ℂ) (t : Form2 N Fine) :
    Qstep h m k j 1 (gradUT a 1 t) = gradUT (a * Lc) 1 (lineFaceAverage t) := by
  funext ν y
  have hs (i : ℕ) : (fun z ↦ gradUT a 1 t ν (z + i • unit _ ν)) =
      Ds1 a 1 (fun κ z ↦ t κ ν (z + i • unit _ ν)) := by
    funext z
    simp only [gradUT, Ds1L_apply, Ds1, Dbw_one, sub_add_eq_add_sub]
  rw [Qstep_one_apply_eq_sum_QpStep, sum_congr rfl fun i _ ↦ by rw [hs, QpStep_one_Ds1 hj],
    gradUT, Ds1L_apply]
  simp only [Ds1, Dbw_one, lineFaceAverage_apply]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [← smul_sum, smul_comm, sum_sub_distrib, smul_sub]

/-! ### The transposed lift at the trivial configuration -/

/-- The second difference of a one-form in the direction of its bonds, `Δ` in
`(P - 1)X = w₊ΔX` of Supplement `eq:lift-defect`. -/
def bondSecondDifference {n : ℕ} [NeZero n] (X : Form1 N n) : Form1 N n :=
  fun μ y ↦ (X μ (y + unit _ μ) - X μ y) + (X μ (y - unit _ μ) - X μ y)

/-- The second difference is `-b²D*_μD_μ` at any spacing `b ≠ 0`. -/
theorem bondSecondDifference_eq {n : ℕ} [NeZero n] {b : ℂ} (hb : b ≠ 0) (X : Form1 N n)
    (μ : Fin 4) :
    bondSecondDifference X μ = -(b ^ 2 • Dbw b 1 μ (Dfw b 1 μ (X μ))) := by
  funext y
  simp only [bondSecondDifference, Pi.neg_apply, Pi.smul_apply, Dbw_one, Dfw_one,
    sub_add_cancel, ← smul_sub, smul_smul]
  rw [show b ^ 2 * (b⁻¹ * b⁻¹) = 1 by field_simp, one_smul]
  abel

/-- The second difference is symmetric. -/
theorem pairForm1_bondSecondDifference {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (X Y : Form1 N n) :
    pairForm1 a (bondSecondDifference X) Y = pairForm1 a X (bondSecondDifference Y) := by
  simp only [pairForm1_apply', bondSecondDifference_eq ha, map_neg, map_smul, LinearMap.neg_apply,
    LinearMap.smul_apply, wpair_form0]
  refine sum_congr rfl fun μ _ ↦ congrArg (fun z : ℂ ↦ -(a ^ 2 • z)) ?_
  rw [← wpair_form0, wpair_symm, wpair_form0, ← pair0_Dfw, ← pair0_Dfw, ← wpair_form0, wpair_symm]
  rfl

/-- The lift at the trivial configuration: `𝓛X = 𝒯X - 1_F𝒯(L w₊ χ_A ΔX)`, `w₊ = (L² - 1)/(6L²)`
(Supplement `lem:form-lift`(ii), `eq:lift-defect`). -/
theorem straightLift_one_eq (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (D : Site Coarse → Prop)
    (X : Form1 N Coarse) :
    straightLift 1 hj D X = straightStepT 1 X - Form1.cutOff (CrossesBlock hj)
      (straightStepT 1 ((Lc * ((Lc ^ 2 - 1) / (6 * Lc ^ 2))) •
        Form1.restrictOn D (bondSecondDifference X))) := by
  have hΔ : Qstep h m k j 1 (straightStepT 1 X) - X =
      ((Lc ^ 2 - 1) / (6 * Lc ^ 2)) • bondSecondDifference X := by
    funext μ y
    rw [Pi.sub_apply, Pi.sub_apply, Qstep_straightStepT_one_apply hj, add_sub_cancel_left]
    rfl
  funext ν s
  rw [straightLift_apply, hΔ, map_smul]
  simp only [faceInv_one _ _ hj hn]
  rw [mul_smul]
  rfl

/-- **The transposed lift at the trivial configuration**: `𝓛ᵀg = Q₁g - w₊Δ χ_A 𝖥g`, with the mean
`𝖥` over the crossing bonds and `w₊ = (L² - 1)/(6L²)` (Supplement `lem:form-lift`(ii),
`eq:lift-defect`). The cut may be any set of sites. -/
theorem straightLiftT_one_eq (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (D : Site Coarse → Prop)
    (g : Form1 N Fine) :
    straightLiftT 1 hj D g = Qstep h m k j 1 g - ((Lc ^ 2 - 1) / (6 * Lc ^ 2)) •
      bondSecondDifference (Form1.restrictOn D (faceAverage h m k j 1 g)) := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hF : Qstep h m k j 1 (Form1.cutOff (CrossesBlock hj) g) =
      Lc⁻¹ • faceAverage h m k j 1 g := by
    funext μ y
    exact (eq_inv_smul_iff₀ hL).2 (Qstep_one_crossMask μ y hj hn g)
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (r := Lr) (by positivity)).1 _ fun X ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, Complex.ofReal_natCast]
  conv_lhs => rw [← one_mul Lc, pairForm1_straightLiftT, straightLift_one_eq hj hn, map_sub,
    ← pairForm1_cutOff, pairForm1_symm, pairForm1_symm _ (Form1.cutOff _ _),
    pairForm1_straightStepT, pairForm1_straightStepT, straightStep_one, hF, one_mul]
  rw [pairForm1_symm, map_sub, LinearMap.sub_apply, pairForm1_symm _ (Qstep h m k j 1 g)]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [pairForm1_bondSecondDifference hL, ← pairForm1_symm Lc (bondSecondDifference X),
    Form1.restrictOn_eq_cutOff, Form1.restrictOn_eq_cutOff, ← pairForm1_cutOff, ← mul_assoc,
    inv_mul_cancel_left₀ hL]

/-! ### The tensor of the transposed lift -/

/-- The mean over the crossing bonds at the trivial configuration is bounded by the values in the
block. -/
theorem norm_faceAverage_one_le {v : Form1 N Fine} {κ : Fin 4} {y : Site Coarse} {M : ℝ}
    (hv : ∀ z ∈ RegB (up h m k j y) h, ‖v κ z‖ ≤ M) : ‖faceAverage h m k j 1 v κ y‖ ≤ M :=
  norm_faceAverage_le (fun x ↦ by
    rw [← oneC_eq_one, trans_oneC, Units.val_one]
    exact one_mem _) hv

/-- **The tensor `t'` of `𝓛ᵀ∇ᵀt = ∇ᵀt'`** at the trivial configuration (the dual form of Supplement
`lem:form-lift`(iii)). The first term comes from `𝒯`. The second is the diagonal tensor
`w₊b²D_ν(χ_A 𝖥∇ᵀt)_ν`, with the coarse spacing `b = aL`, and comes from the correction on the
crossing bonds. -/
def liftGradientTensor (a : ℂ) (D : Site Coarse → Prop) (t : Form2 N Fine) : Form2 N Coarse :=
  fun κ ν y ↦ lineFaceAverage t κ ν y +
    if κ = ν then ((Lc ^ 2 - 1) / (6 * Lc ^ 2) * (a * Lc) ^ 2) •
      Dfw (a * Lc) 1 ν (Form1.restrictOn D (faceAverage h m k j 1 (gradUT a 1 t)) ν) y else 0

theorem liftGradientTensor_apply (a : ℂ) (D : Site Coarse → Prop) (t : Form2 N Fine) (κ ν : Fin 4)
    (y : Site Coarse) :
    liftGradientTensor a D t κ ν y = lineFaceAverage t κ ν y +
      if κ = ν then ((Lc ^ 2 - 1) / (6 * Lc ^ 2) * (a * Lc) ^ 2) •
        Dfw (a * Lc) 1 ν (Form1.restrictOn D (faceAverage h m k j 1 (gradUT a 1 t)) ν) y else 0 :=
  rfl

/-- **The transposed lift maps a divergence to a divergence**: `𝓛ᵀ∇ᵀt = ∇ᵀt'` at the trivial
configuration, on the whole torus and for every cut (the dual form of Supplement
`lem:form-lift`(iii)). -/
theorem straightLiftT_one_gradUT (hj : j < k) (hn : 4 * h + 4 ≤ Fine) {a : ℂ} (ha : a ≠ 0)
    (D : Site Coarse → Prop) (t : Form2 N Fine) :
    straightLiftT 1 hj D (gradUT a 1 t) = gradUT (a * Lc) 1 (liftGradientTensor a D t) := by
  have hb : a * Lc ≠ 0 := mul_ne_zero ha (Nat.cast_ne_zero.2 (by omega))
  rw [straightLiftT_one_eq hj hn, Qstep_one_gradUT hj]
  funext ν y
  rw [Pi.sub_apply, Pi.smul_apply, bondSecondDifference_eq hb, smul_neg, smul_smul, sub_neg_eq_add,
    Pi.add_apply]
  simp only [gradUT, Ds1L_apply, Ds1]
  set u := Form1.restrictOn D (faceAverage h m k j 1 (gradUT a 1 t)) ν
  set c := (Lc ^ 2 - 1) / (6 * Lc ^ 2) * (a * Lc) ^ 2
  have hsum : ∑ κ, Dbw (a * Lc) 1 κ
      (fun z ↦ if κ = ν then c • Dfw (a * Lc) 1 ν u z else 0) y =
        c • Dbw (a * Lc) 1 ν (Dfw (a * Lc) 1 ν u) y := by
    rw [sum_eq_single_of_mem ν (mem_univ ν) fun κ _ hκ ↦ by simp [Dbw_one, hκ]]
    simp only [Dbw_one, ite_true, ← smul_sub]
    exact smul_comm _ _ _
  rw [Pi.smul_apply, ← hsum, ← sum_add_distrib]
  refine sum_congr rfl fun κ _ ↦ ?_
  simp only [Dbw_one, ← smul_add, liftGradientTensor_apply, add_sub_add_comm]
  rfl

/-- The number `w₊` of Supplement `lem:form-lift` is at most `1/6`. -/
private theorem norm_stencil_weight_le (h : ℕ) :
    ‖(((2 * h + 1 : ℕ) : ℂ) ^ 2 - 1) / (6 * ((2 * h + 1 : ℕ) : ℂ) ^ 2)‖ ≤ 1 / 6 := by
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * h)
  rw [show (((2 * h + 1 : ℕ) : ℂ) ^ 2 - 1) / (6 * ((2 * h + 1 : ℕ) : ℂ) ^ 2) =
      (((((2 * h + 1 : ℕ) : ℝ) ^ 2 - 1) / (6 * ((2 * h + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by nlinarith) (by positivity)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

variable {t : Form2 N (nn h m k j)} {y : Site (nn h m k (j + 1))} {M : ℝ}

/-- The part of `𝒯` in the tensor is a mean of values of `t` within `3h` of the centre of the block
(Supplement `lem:form-lift`(iii)). -/
theorem norm_lineFaceAverage_le
    (ht : ∀ μ ν z, dinf z (up h m k j y) ≤ 3 * h → ‖t μ ν z‖ ≤ M) (κ ν : Fin 4) :
    ‖lineFaceAverage t κ ν y‖ ≤ M := by
  refine norm_inv_smul_sum_le (by positivity) (card_range _) fun i hi ↦ norm_faceAverage_one_le ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [← natCast_zsmul, ← ofs_add_single]
  refine ht _ _ _ (GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_)
  have := hv σ
  have := mem_range.1 hi
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> exact abs_le.2 (by omega)

/-- The mean of `∇ᵀt` over the crossing bonds of the block of `y` or of a next block `y'`, read by
the second term of the tensor (Supplement `lem:form-lift`(iii)). -/
private theorem norm_restrictOn_faceAverage_gradUT_le (a : ℂ) (D : Site Coarse → Prop)
    (ht : ∀ μ ν z, dinf z (up h m k j y) ≤ 3 * h + 2 → ‖t μ ν z‖ ≤ M) {ν : Fin 4}
    {y' : Site Coarse} {r : ℤ} (hr : 0 ≤ r ∧ r ≤ 2 * h + 1)
    (hy' : up h m k j y' = ofs (up h m k j y) (Pi.single ν r)) :
    ‖Form1.restrictOn D (faceAverage h m k j 1 (gradUT a 1 t)) ν y'‖ ≤ 8 * ‖a‖⁻¹ * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ht 0 0 _ ((dinf_self _).trans_le (Nat.zero_le _)))
  by_cases hb : (ν, y') ∈ Form1.bondsIn D
  swap
  · rw [Form1.restrictOn_apply_of_notMem _ hb, norm_zero]
    positivity
  rw [Form1.restrictOn_apply_of_mem _ hb]
  refine norm_faceAverage_one_le ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [hy', LatticePaths.ofs_ofs]
  refine norm_gradUT_one_apply_le
    (fun μ ↦ ht _ _ _ (GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_)) fun μ ↦ ?_
  · have := hv σ
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> exact abs_le.2 (by omega)
  · rw [sub_eq_add_neg, ← neg_one_zsmul, ← ofs_add_single]
    refine ht _ _ _ (GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_)
    have := hv σ
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> exact abs_le.2 (by omega)

/-- **The local bound of `t'`**: `‖t'(y)‖ ≤ 4L sup ‖t‖`, the supremum within `3h + 2 ≤ 2L` of the
centre of the block of `y` (the dual form of Supplement `lem:form-lift`(iii)). -/
theorem norm_liftGradientTensor_le (hj : j < k) (a : ℂ) (D : Site Coarse → Prop)
    (ht : ∀ μ ν z, dinf z (up h m k j y) ≤ 3 * h + 2 → ‖t μ ν z‖ ≤ M) (κ ν : Fin 4) :
    ‖liftGradientTensor a D t κ ν y‖ ≤ 4 * Lr * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ht 0 0 _ ((dinf_self _).trans_le (Nat.zero_le _)))
  have hL : (1 : ℝ) ≤ Lr := by exact_mod_cast Nat.succ_pos (2 * h)
  have hline : ‖lineFaceAverage t κ ν y‖ ≤ M :=
    norm_lineFaceAverage_le (fun μ ν z hz ↦ ht μ ν z (hz.trans (by omega))) κ ν
  have h₀ := norm_restrictOn_faceAverage_gradUT_le a D ht (ν := ν) (y' := y) (r := 0) (by omega)
    (by rw [Pi.single_zero, ofs_zero])
  have h₁ := norm_restrictOn_faceAverage_gradUT_le a D ht (ν := ν) (y' := y + unit _ ν)
    (r := ((2 * h + 1 : ℕ) : ℤ)) (by omega) (cPlus_up hj y ν).symm
  have hdiag : ‖((Lc ^ 2 - 1) / (6 * Lc ^ 2) * (a * Lc) ^ 2) • Dfw (a * Lc) 1 ν
      (Form1.restrictOn D (faceAverage h m k j 1 (gradUT a 1 t)) ν) y‖ ≤ 3 * Lr * M := by
    rw [Dfw_one, smul_smul, mul_assoc, show (a * Lc) ^ 2 * (a * Lc)⁻¹ = a * Lc by
      rw [sq, mul_self_mul_inv], norm_smul, norm_mul, norm_mul, Complex.norm_natCast]
    calc _ ≤ 1 / 6 * (‖a‖ * Lr) * (8 * ‖a‖⁻¹ * M + 8 * ‖a‖⁻¹ * M) := by
          gcongr
          exacts [norm_stencil_weight_le h, norm_sub_le_of_le h₁ h₀]
      _ = 8 / 3 * (‖a‖ * ‖a‖⁻¹) * (Lr * M) := by ring
      _ ≤ 8 / 3 * 1 * (Lr * M) := by gcongr; exact mul_inv_le_one
      _ ≤ 3 * Lr * M := by nlinarith [mul_nonneg (zero_le_one.trans hL) hM]
  have hLM : M ≤ Lr * M := le_mul_of_one_le_left hM hL
  rw [liftGradientTensor_apply]
  split_ifs
  · linarith [norm_add_le_of_le hline hdiag]
  · rw [add_zero]
    linarith

end MultiscaleAverages

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

/-- The cut transpose of the lift in the coordinates of run B (Supplement `lem:form-lift`(ii)). -/
theorem firstLiftT_apply (U : Config N (nn (hS S) S.mT (S.k + 1) 0))
    (g : Form1 N (nn (hS S) S.mT (S.k + 1) 0)) :
    s.firstLiftT U g = Form1.restrictOn (· ∈ s.dir)
      (Form1.castₗ (nn_succ_succ (hS S) S.mT S.k 0) (straightLiftT U (Nat.succ_pos S.k)
        (fun z ↦ z.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir) g)) := rfl

/-- The cut transpose of the lift at a retained bond (Supplement `lem:form-lift`(ii)). -/
theorem firstLiftT_apply_cast (U : Config N (nn (hS S) S.mT (S.k + 1) 0))
    (g : Form1 N (nn (hS S) S.mT (S.k + 1) 0)) {μ : Fin 4}
    {w : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hw : (μ, w.cast (nn_succ_succ (hS S) S.mT S.k 0)) ∈ Form1.bondsIn (· ∈ s.dir)) :
    s.firstLiftT U g μ (w.cast (nn_succ_succ (hS S) S.mT S.k 0)) =
      straightLiftT U (Nat.succ_pos S.k)
        (fun z ↦ z.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir) g μ w := by
  rw [firstLiftT_apply, Form1.restrictOn_apply_of_mem _ hw]
  exact Form1.cast_apply_cast (nn_succ_succ (hS S) S.mT S.k 0) _ μ w

/-- **The transposed lift of the two runs on a gradient, at the trivial configuration** (the dual
form of the gradient part of Supplement `lem:form-lift`(iii)): for every two-tensor `t` of run B
there is a two-tensor `t'` of run A with `χ_A𝓛ᵀ∇ᵀt = χ_A∇ᵀt'`. If `‖t‖ ≤ M` within `3a₀` of a site
`x`, with the spacing `a₀` of run A, then `‖t'(x)‖ ≤ 4L M`. -/
theorem exists_firstLiftT_one_gradUT_eq (t : Form2 N (SequenceAverages.N0 s.fine)) :
    ∃ t' : Form2 N (SequenceAverages.N0 S),
      s.firstLiftT 1 (gradUT (aC s.fine) 1 t) =
        Form1.restrictOn (· ∈ s.dir) (gradUT (aC S) 1 t') ∧
      ∀ x, ∀ M : ℝ, (∀ μ ν z, dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0 → ‖t μ ν z‖ ≤ M) →
        ∀ μ ν, ‖t' μ ν x‖ ≤ 4 * S.L * M := by
  let e := nn_succ_succ (hS S) S.mT S.k 0
  have hn : 4 * hS S + 4 ≤ SequenceAverages.N0 s.fine :=
    RetainedUnit.four_h_le_nn s.fine (Nat.succ_pos S.k)
  refine ⟨Form2.castₗ e (liftGradientTensor (aC s.fine) (fun z ↦ z.cast e ∈ s.dir) t), ?_,
    fun x M ht μ ν ↦ ?_⟩
  · have key := straightLiftT_one_gradUT (h := hS S) (m := S.mT) (Nat.succ_pos S.k) hn
      (aC_ne s.fine) (fun z ↦ z.cast e ∈ s.dir) t
    rw [mul_comm, ← s.aC_eq_mul_aC_fine] at key
    rw [firstLiftT_apply, key, castₗ_gradUT, Config.cast_one]
  obtain ⟨w, rfl⟩ := (Site.castEquiv e).surjective x
  rw [Site.castEquiv_apply] at ht ⊢
  have h := norm_liftGradientTensor_le (h := hS S) (m := S.mT) (Nat.succ_pos S.k) (aC s.fine)
    (fun z ↦ z.cast e ∈ s.dir)
    (fun μ ν z hz ↦ ht μ ν z (s.dist_ef_cast_le_of_dinf_up (hz.trans (by omega)))) μ ν
  rw [← L_eq S] at h
  exact h

end Lattices.SeqDom.IsLocalShift

end CoreLean
