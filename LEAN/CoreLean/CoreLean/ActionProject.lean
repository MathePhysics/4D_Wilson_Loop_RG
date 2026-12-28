module

public import CoreLean.ActionCoefficientI
public import CoreLean.ActionField
public import CoreLean.ActionTorusBonds

@[expose] public section

/-! # The projection of a field onto a direction of `𝔤`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(ii): "write `X = Σ_aX^at_a` … The average `Q_j`
acts on each component, being a mean of the values, and `⟨∂X, ∂X⟩ = Σ_a⟨∂X^a, ∂X^a⟩`."

For a Hermitian `T₀ ≠ 0` and a field `X` with Hermitian values, the component `ξ = Re tr(T₀X)/tr T₀²` along `T₀`
gives `X = ξT₀ + R` with `tr(T₀R) = 0` pointwise; the curvature energy splits, the mixed term vanishing, and
`⟨∂X, ∂X⟩ ⩾ ⟨∂(ξT₀), ∂(ξT₀)⟩` (`curv_proj_le`). The constraint commutes with every real linear map applied to the values,
`Q(id)` being a mean with real weights (`Lseq_map`), and so with the projection.
* `curvForm_add_self`, `curv_proj_le`, `Lseq_map`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `⟨∂(u + v), ∂(u + v)⟩ = ⟨∂u, ∂u⟩ + 2⟨∂u, ∂v⟩ + ⟨∂v, ∂v⟩`. -/
lemma curvForm_add_self {n : ℕ} [NeZero n] (a : ℂ) (u v : Form1 N n) :
    curvEnergy a (u + v) = curvEnergy a u + 2 * curvForm a u v + curvEnergy a v := by
  rw [← curvForm_self, ← curvForm_self, ← curvForm_self]
  unfold curvForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · rw [D1_oneC_add]
    have hc : ntr (D1 a oneC v μ ν x * D1 a oneC u μ ν x) = ntr (D1 a oneC u μ ν x * D1 a oneC v μ ν x) := by
      unfold ntr; rw [Matrix.trace_mul_comm]
    rw [add_mul, mul_add, mul_add, ← ntrL_apply, map_add, map_add, map_add, ntrL_apply, ntrL_apply, ntrL_apply,
      ntrL_apply, hc]
    ring
  · ring

omit [NeZero N] in
/-- **The energy decreases under the projection onto `ℝT₀`** (see the module documentation). -/
lemma curv_proj_le {n : ℕ} [NeZero n] (a : ℝ) (T₀ : Mat) (hT : T₀ᴴ = T₀) (hτ : 0 < (ntr (T₀ * T₀)).re)
    (X : Form1 N n) (hX : ∀ μ x, (X μ x)ᴴ = X μ x) :
    (curvEnergy (a : ℂ) (fun μ x => ((((ntr (T₀ * X μ x)).re / (ntr (T₀ * T₀)).re : ℝ)) : ℂ) • T₀)).re ≤
      (curvEnergy (a : ℂ) X).re := by
  set P : Form1 N n := fun μ x => ((((ntr (T₀ * X μ x)).re / (ntr (T₀ * T₀)).re : ℝ)) : ℂ) • T₀ with hP
  set R : Form1 N n := X - P with hR
  have hXPR : X = P + R := by rw [hR, add_sub_cancel]
  -- `tr(T₀R) = 0`
  have hτi : (ntr (T₀ * T₀)).im = 0 := ntr_herm_im hT hT
  have hR0 : ∀ μ x, ntr (T₀ * R μ x) = 0 := fun μ x => by
    have hi : (ntr (T₀ * X μ x)).im = 0 := ntr_herm_im hT (hX μ x)
    show ntr (T₀ * (X μ x - ((((ntr (T₀ * X μ x)).re / (ntr (T₀ * T₀)).re : ℝ)) : ℂ) • T₀)) = 0
    rw [mul_sub, Matrix.mul_smul, ← ntrL_apply, map_sub, map_smul, ntrL_apply, ntrL_apply, smul_eq_mul]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hτi, mul_zero, sub_zero,
        Complex.zero_re]
      field_simp
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hτi, hi, mul_zero, zero_mul,
        add_zero, sub_zero, Complex.zero_im]
  -- the mixed term vanishes
  have hmix : curvForm (a : ℂ) P R = 0 := by
    unfold curvForm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have hD : D1 (a : ℂ) oneC P μ ν x = ((a : ℂ)⁻¹ * ((((ntr (T₀ * X ν (x + unit n μ))).re /
          (ntr (T₀ * T₀)).re : ℝ) : ℂ) - (((ntr (T₀ * X ν x)).re / (ntr (T₀ * T₀)).re : ℝ) : ℂ) -
          ((((ntr (T₀ * X μ (x + unit n ν))).re / (ntr (T₀ * T₀)).re : ℝ) : ℂ) -
            (((ntr (T₀ * X μ x)).re / (ntr (T₀ * T₀)).re : ℝ) : ℂ)))) • T₀ := by
        rw [D1_oneC]
        simp only [hP, ← sub_smul, smul_smul]
        congr 1
        ring
      have hT0R : ntr (T₀ * D1 (a : ℂ) oneC R μ ν x) = 0 := by
        rw [D1_oneC]
        simp only [mul_sub, Matrix.mul_smul, ← ntrL_apply, map_sub, map_smul]
        simp only [ntrL_apply, hR0, sub_zero, smul_zero]
      rw [hD, Matrix.smul_mul, ← ntrL_apply, map_smul, ntrL_apply, hT0R, smul_zero, mul_zero]
    · rfl
  -- the energy of `R` is nonnegative
  have hRh : ∀ μ x, (R μ x)ᴴ = R μ x := fun μ x => by
    show (X μ x - ((((ntr (T₀ * X μ x)).re / (ntr (T₀ * T₀)).re : ℝ)) : ℂ) • T₀)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX, hT, Complex.star_def, Complex.conj_ofReal]
    rfl
  have hRpos : 0 ≤ (curvEnergy (a : ℂ) R).re := by
    rw [curvEnergy_real a R hRh, Complex.ofReal_re]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
    split_ifs
    · exact mul_nonneg (by positivity) (hs2_nonneg _)
    · exact le_rfl
  rw [hXPR, curvForm_add_self, hmix, mul_zero, add_zero, Complex.add_re]
  linarith only [hRpos]

omit [NeZero N] in
/-- **The constraint commutes with the real linear maps of the values.** -/
lemma Lseq_map (T : SeqDom) (φ : Mat →ₗ[ℝ] Mat) (X : Form1 N (SequenceAverages.N0 T)) (cb : LBond T) :
    RemainderLink.Lseq T (fun _ => True) (fun W => LogM (W : Mat)) oneC cb (fun μ x => φ (X μ x)) =
      φ (RemainderLink.Lseq T (fun _ => True) (fun W => LogM (W : Mat)) oneC cb X) := by
  rw [RemainderLink.Lseq_apply, RemainderLink.Lseq_apply, Qseq_oneC_Qt, Qseq_oneC_Qt]
  unfold Qt
  have e1 : ((((T.L ^ cb.scale : ℕ) : ℂ)) ^ 5)⁻¹ = (((((T.L ^ cb.scale : ℕ) : ℝ)) ^ 5)⁻¹ : ℝ) := by push_cast; rfl
  rw [e1, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, map_sum]
  simp only [map_sum]

end RetainedSmallField
end CoreLean

end
