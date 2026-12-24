module

public import CoreLean.RetainedUnitAverage
public import CoreLean.RelativeAverageTrivial

@[expose] public section

/-!
# The map `q_c` at the trivial configuration

The computation before `lem:unit-average-bond` of BALABAN_CORE.tex (`caba3218c234`): the central bond `b₀(c)` lies on
no path of a family `𝐆(y, x)` of `c₋` or of `c₊`, and on the straight path `[x, x + c]` exactly for the `L` points `x`
of `B(c₋)` on the line through `c₋` in the direction of `c`, once each. Hence the linear part of
`(1/i) log(M(e^{iB})(c) M(id)(c)⁻¹)` at `B = 0`, which is `siteL(c₋) - siteL(c₊) + TsumL` (`hasFDerivAt_avgM_one`),
multiplies the value at `b₀(c)` by `L⁻⁴ · L = L⁻³` (`fderiv_unitLog_oneC_deltaB`), that is `Lq_c = L⁻³` there.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-! ### The ends of the central bond -/

lemma zc_eq (y : Site n) (μ : Fin 4) (h : ℕ) : zc y μ h = ofs y (Pi.single μ (h : ℤ)) := rfl

lemma zc_add_unit (y : Site n) (μ : Fin 4) (h : ℕ) :
    zc y μ h + unit n μ = ofs y (Pi.single μ ((h : ℤ) + 1)) := by
  rw [zc_eq, Pi.single_add, ofs_add_single, one_smul]

variable {h : ℕ} (hn : 4 * h + 2 ≤ n)
include hn

lemma zc_Bm (y : Site n) (μ : Fin 4) : Bm y h (zc y μ h) := by
  refine bm_ofs hn fun σ => ?_
  by_cases hσ : σ = μ
  · subst hσ; simp
  · simp [Pi.single_eq_of_ne hσ]

lemma zc_add_unit_Bp (y : Site n) (μ : Fin 4) : Bp y h μ (zc y μ h + unit n μ) := by
  rw [zc_add_unit]
  refine bp_ofs hn fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩
  · simp [Pi.single_eq_of_ne hσ]
  · subst hσ; simp; omega

lemma zc_add_unit_not_Bm (y : Site n) (μ : Fin 4) : ¬ Bm y h (zc y μ h + unit n μ) :=
  fun hm => disj hm (zc_add_unit_Bp hn y μ)

lemma zc_not_Bm_cPlus (y : Site n) (μ : Fin 4) : ¬ Bm (cPlus y μ h) h (zc y μ h) :=
  fun hm => disj (zc_Bm hn y μ) (bp_of_bm_plus hn hm)

omit hn in
/-- A bond on which the form `δ_{(μ,z)}Z` has a nonzero value has the ends `z` and `z + e_μ`. -/
lemma bondL_deltaB_eq_zero {P : Site n → Prop} {μ : Fin 4} {z : Site n} (hP : ¬ (P z ∧ P (z + unit n μ)))
    (t : Bond n) (ht : P t.site ∧ P t.plus) (Z : Mat) : bondL t (deltaB (μ, z) Z) = 0 := by
  obtain ⟨s, ρ, b⟩ := t
  cases b
  · simp only [bondL, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.neg_apply, evalL_apply, deltaB_apply,
      neg_eq_zero, ite_eq_right_iff, and_imp]
    rintro rfl hs
    simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at ht
    exact absurd ⟨by rw [← hs]; exact ht.2, by rw [← hs, sub_add_cancel]; exact ht.1⟩ hP
  · simp only [bondL, ↓reduceIte, evalL_apply, deltaB_apply, ite_eq_right_iff, and_imp]
    rintro rfl rfl
    simp only [Bond.plus, ↓reduceIte] at ht
    exact absurd ht hP

omit hn in
lemma BsumL_deltaB_eq_zero {P : Site n → Prop} {μ : Fin 4} {z : Site n} (hP : ¬ (P z ∧ P (z + unit n μ)))
    (γ : List (Bond n)) (hγ : ∀ t ∈ γ, P t.site ∧ P t.plus) (Z : Mat) : BsumL γ (deltaB (μ, z) Z) = 0 := by
  induction γ with
  | nil => simp [BsumL]
  | cons t γ ih =>
    rw [BsumL_cons, ContinuousLinearMap.add_apply,
      bondL_deltaB_eq_zero hP t (hγ t (List.mem_cons_self ..)) Z,
      ih fun t' ht' => hγ t' (List.mem_cons_of_mem _ ht'), add_zero]

/-- The paths of the families `𝐆(c₋, x)` do not meet `b₀(c)`: `siteL(c₋)δ_{b₀}Z = 0`. -/
lemma siteL_deltaB_bZero (y : Site n) (μ : Fin 4) (Z : Mat) :
    siteL (N := N) y h (deltaB (bZero y μ h) Z) = 0 := by
  have hP : ¬ (Bm y h (zc y μ h) ∧ Bm y h (zc y μ h + unit n μ)) := fun h' => zc_add_unit_not_Bm hn y μ h'.2
  have e : ∀ x i, bsG (N := N) y h x i (deltaB (bZero y μ h) Z) = 0 := fun x i =>
    BsumL_deltaB_eq_zero hP _ (fun t ht => stair_in_block hn (offP_inM h x) _
      ((ordG_perm h x _).nodup_iff.2 (by decide)) t ht) Z
  simp [siteL, e]

/-- The paths of the families `𝐆(c₊, x)` do not meet `b₀(c)`: `siteL(c₊)δ_{b₀}Z = 0`. -/
lemma siteL_cPlus_deltaB_bZero (y : Site n) (μ : Fin 4) (Z : Mat) :
    siteL (N := N) (cPlus y μ h) h (deltaB (bZero y μ h) Z) = 0 := by
  have hP : ¬ (Bm (cPlus y μ h) h (zc y μ h) ∧ Bm (cPlus y μ h) h (zc y μ h + unit n μ)) :=
    fun h' => zc_not_Bm_cPlus hn y μ h'.1
  have e : ∀ x i, bsG (N := N) (cPlus y μ h) h x i (deltaB (bZero y μ h) Z) = 0 := fun x i =>
    BsumL_deltaB_eq_zero hP _ (fun t ht => stair_in_block hn (offP_inM h x) _
      ((ordG_perm h x _).nodup_iff.2 (by decide)) t ht) Z
  simp [siteL, e]

omit hn in
/-- The sum of a form along a positive straight segment. -/
lemma BsumL_seg_true (μ : Fin 4) : ∀ (k : ℕ) (z : Site n),
    BsumL (N := N) (seg μ true z k) = ∑ i ∈ Finset.range k, evalL μ (z + i • unit n μ)
  | 0, z => by simp [seg, BsumL]
  | k + 1, z => by
    rw [seg, BsumL_cons, BsumL_seg_true μ k, Finset.sum_range_succ']
    simp only [bondL, ↓reduceIte, zero_smul, add_zero, dvec]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [succ_nsmul', add_assoc]

/-- **The straight paths**: `[x, x + c]` meets `b₀(c)` exactly when `x` lies on the line through `c₋` in the direction
of `c`, and then once. -/
lemma BsumL_segZ_deltaB (y : Site n) (μ : Fin 4) (x : Pts h) (Z : Mat) :
    BsumL (N := N) (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) (deltaB (bZero y μ h) Z) =
      if ∀ σ, σ ≠ μ → offP h x σ = 0 then Z else 0 := by
  have hv := offP_inM h x
  rw [segZ, if_pos (by positivity), Int.toNat_natCast, BsumL_seg_true]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, evalL_apply, deltaB_apply, bZero, true_and]
  -- the condition on `i`
  have key : ∀ i ∈ Finset.range (2 * h + 1), (ofs y (offP h x) + i • unit n μ = ofs y (Pi.single μ (h : ℤ)) ↔
      (∀ σ, σ ≠ μ → offP h x σ = 0) ∧ (i : ℤ) = h - offP h x μ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show (i • unit n μ : Site n) = ((i : ℤ) • unit n μ) by rw [natCast_zsmul], ← ofs_add_single]
    have hr1 : ∀ σ, -(h : ℤ) ≤ (offP h x + Pi.single μ (i : ℤ) : Fin 4 → ℤ) σ ∧
        (offP h x + Pi.single μ (i : ℤ) : Fin 4 → ℤ) σ ≤ n - 1 - h := fun σ => by
      have := hv σ
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.add_apply, Pi.single_eq_same]; constructor <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]; constructor <;> omega
    have hr2 : ∀ σ, -(h : ℤ) ≤ (Pi.single μ (h : ℤ) : Fin 4 → ℤ) σ ∧
        (Pi.single μ (h : ℤ) : Fin 4 → ℤ) σ ≤ n - 1 - h := fun σ => by
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.single_eq_same]; constructor <;> omega
      · simp only [Pi.single_eq_of_ne hσ]; constructor <;> omega
    constructor
    · intro he
      have e2 := congrArg (rep y h) he
      rw [rep_ofs y h hr1, rep_ofs y h hr2] at e2
      refine ⟨fun σ hσ => ?_, ?_⟩
      · have := congrFun e2 σ
        simpa [Pi.single_eq_of_ne hσ] using this
      · have := congrFun e2 μ
        simp only [Pi.add_apply, Pi.single_eq_same] at this
        omega
    · rintro ⟨hl, hi'⟩
      congr 1
      funext σ
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hσ, hl σ hσ]
  rw [Finset.sum_congr rfl fun i hi => if_congr (key i hi) rfl rfl]
  by_cases hl : ∀ σ, σ ≠ μ → offP h x σ = 0
  · have hm := hv μ
    have e2 : ∀ i ∈ Finset.range (2 * h + 1), ((if (∀ σ, σ ≠ μ → offP h x σ = 0) ∧
        (i : ℤ) = h - offP h x μ then Z else 0) = if ((h : ℤ) - offP h x μ).toNat = i then Z else 0) := by
      intro i _
      refine if_congr ⟨fun h' => by omega, fun h' => ⟨hl, by omega⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, if_pos (by rw [Finset.mem_range]; omega), if_pos hl]
  · simp [hl]

omit hn in
/-- The points of `B(c₋)` on the line through `c₋` in the direction `μ` are `L` in number. -/
lemma card_line (μ : Fin 4) :
    (Finset.univ.filter fun x : Pts h => ∀ σ, σ ≠ μ → offP h x σ = 0).card = 2 * h + 1 := by
  classical
  have e : (Finset.univ.filter fun x : Pts h => ∀ σ, σ ≠ μ → offP h x σ = 0) =
      Finset.univ.image fun i : Fin (2 * h + 1) => (Function.update (fun _ => ⟨h, by omega⟩) μ i : Pts h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x μ, funext fun σ => ?_⟩
      by_cases hσ : σ = μ
      · subst hσ; simp
      · rw [Function.update_of_ne hσ]
        have := hx σ hσ
        simp only [offP] at this
        ext; simp only; omega
    · rintro ⟨i, rfl⟩ σ hσ
      simp [offP, Function.update_of_ne hσ]
  rw [e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i i' hii
  have := congrFun hii μ
  simpa using this

/-- `TsumL δ_{b₀}Z = L⁻⁴ · L · Z = L⁻³Z`. -/
lemma TsumL_deltaB_bZero (y : Site n) (μ : Fin 4) (Z : Mat) :
    TsumL (N := N) y μ h (deltaB (bZero y μ h) Z) = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  classical
  simp only [TsumL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    BsumL_segZ_deltaB hn]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_line, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  congr 1
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **`Lq_c = L⁻³` at the trivial configuration**: the linear part of `unitLog id · c` at `0` multiplies the value at
the central bond by `L⁻³`. -/
theorem fderiv_unitLog_oneC_deltaB (y : Site n) (μ : Fin 4) (Z : Mat) :
    fderiv ℂ (fun B => unitLog (oneC (N := N)) B y μ h) 0 (deltaB (bZero y μ h) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hM := hasFDerivAt_avgM_one (N := N) y μ h
  have e : (fun B => unitLog (oneC (N := N)) B y μ h) =
      fun B => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (oneC (N := N)) B) y μ h : GLN) : Mat) := by
    funext B; simp [unitLog, avgM_oneC]
  have h1 : ((avgM (moveC (oneC (N := N)) 0) y μ h : GLN) : Mat) = 1 := by
    rw [moveC_zero, avgM_oneC]; rfl
  have hL := (LogM_comp_one hM h1).fun_const_smul (1 / Complex.I : ℂ)
  rw [e, hL.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    siteL_deltaB_bZero hn, siteL_cPlus_deltaB_bZero hn, TsumL_deltaB_bZero hn, sub_zero, zero_add, smul_smul]
  rw [show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_mul]

end RetainedUnit
end CoreLean

end
