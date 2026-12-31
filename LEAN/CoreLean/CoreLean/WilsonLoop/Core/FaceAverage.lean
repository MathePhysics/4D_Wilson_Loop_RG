module

public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.ForMathlib.Data.Fintype.SumUpdate

/-!
# The mean over the bonds which cross a face

For a bond `c = (y, κ)` of `T^{(j+1)}`, the mean `(𝖥(V)v)(c)` of a `1`-form `v` of `T^{(j)}` is
taken over the `L³` bonds in the direction `κ` which lead from the block of `c_-` to that of `c_+`
(Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:divergence-relations`). This
file defines it and treats the trivial configuration, where the relations of the lemma are exact.

## Main definitions

* `CoreLean.MultiscaleAverages.faceAverage`: the mean `𝖥(V)v` over the crossing bonds.
* `CoreLean.MultiscaleAverages.lineCoeff`: the scalar coefficients `w(c, b)` of the kernel.

## Main statements

* `CoreLean.MultiscaleAverages.faceAverage_one_sub`: the flux of `𝖥(1)v` through the two faces of a
  block is `L` times the block mean of the divergence.
* `CoreLean.MultiscaleAverages.Qstep_one_sub_faceAverage_one`: `(Q(1) - 𝖥(1))v` is the combination
  `Σ_b w(c, b) (∂_κ v)(b)` of the first differences of `v`.
* `CoreLean.MultiscaleAverages.sum_norm_lineCoeff_le`, `mem_readers_of_lineCoeff_ne_zero`: the size
  and the support of the coefficients.

## References

* Supplement, `lem:divergence-relations`.
* Core, `eq:block-average`, `eq:backward-difference`, `prop:relative-average`(v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The mean over the crossing bonds -/

variable (h m k j) in
/-- **The mean over the crossing bonds** (Supplement, `lem:divergence-relations`): `(𝖥(V)v)(c)` is
the mean, over the `L³` bonds `b` in the direction `κ` which lead from the block of `c_-` to that of
`c_+`, of the values `Ad_{V(c_-, b_-)} v(b)`. -/
def faceAverage (V : Config N (nn h m k j)) :
    Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k (j + 1)) where
  toFun v κ y := (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • ∑ x : Pts h with offP h x κ = h,
    Ad (trans V (up h m k j y) h x) (v κ (ofs (up h m k j y) (offP h x)))
  map_add' v w := by
    funext κ y
    simp only [Pi.add_apply, Ad_add, sum_add_distrib, smul_add]
  map_smul' c v := by
    funext κ y
    simp only [Pi.smul_apply, Ad_smul, ← smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

theorem faceAverage_apply (V : Config N (nn h m k j)) (v : Form1 N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    faceAverage h m k j V v κ y = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ •
      ∑ x : Pts h with offP h x κ = h,
        Ad (trans V (up h m k j y) h x) (v κ (ofs (up h m k j y) (offP h x))) := rfl

/-- The `0`-form which is `v_κ` on the starting points of the crossing bonds of `(y, κ)`. -/
def faceCut (v : Form1 N (nn h m k j)) (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Form0 N (nn h m k j) := fun z ↦ if rep (up h m k j y) h z κ = h then v κ z else 0

/-- The mean over the crossing bonds is `L` times a block average. -/
theorem faceAverage_eq_blockAvg (hn : 4 * h + 4 ≤ nn h m k j) (V : Config N (nn h m k j))
    (v : Form1 N (nn h m k j)) (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    faceAverage h m k j V v κ y = ((2 * h + 1 : ℕ) : ℂ) •
      blockAvg V (faceCut v κ y) (up h m k j y) h := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr (x : Pts h) : rep (up h m k j y) h (ofs (up h m k j y) (offP h x)) = offP h x :=
    rep_ofs _ h fun σ ↦ by have := offP_inM h x σ; omega
  rw [faceAverage_apply, blockAvg, smul_smul, sum_filter]
  congr 1
  · field_simp
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [faceCut, hr]
    split_ifs <;> simp [Ad]

/-! ### The trivial configuration -/

/-- **The flux through the two faces of a block** (Supplement, the first step of the proof of
`lem:divergence-relations`), at the trivial configuration: the interior bonds cancel. -/
theorem faceAverage_one_sub (hj : j < k) (v : Form1 N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    faceAverage h m k j 1 v κ y - faceAverage h m k j 1 v κ (y + unit _ κ) =
      ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j 1 (Dbw 1 1 κ (v κ)) (y + unit _ κ) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set z := up h m k j (y + unit _ κ)
  -- the point before the point `x + e_κ` of the block, with a cyclic shift of `x`
  have hx (x : Pts h) : v κ (ofs z (offP h (x + Pi.single κ 1)) - unit _ κ) =
      if offP h x κ = h then v κ (ofs (up h m k j y) (offP h x)) else v κ (ofs z (offP h x)) := by
    have hz : z = ofs (up h m k j y) (Pi.single κ ((2 * h + 1 : ℕ) : ℤ)) :=
      (cPlus_up hj y κ).symm
    have hκ : ((x κ + 1 : Fin (2 * h + 1)) : ℕ) =
        if x κ = Fin.last (2 * h) then 0 else (x κ : ℕ) + 1 :=
      Fin.val_add_one _
    have hsub (c w : Fin 4 → ℤ) (hcw : c = w + Pi.single κ 1) (q : Site (nn h m k j)) :
        ofs q c - unit _ κ = ofs q w := by rw [hcw, ofs1, add_sub_cancel_right]
    simp only [offP_eq_iff_eq_last]
    split_ifs with h'
    · rw [hz, LatticePaths.ofs_ofs, hsub _ (offP h x)]
      funext σ
      by_cases hσ : σ = κ
      · subst hσ
        have h₂ : (x σ : ℕ) = 2 * h := by rw [h', Fin.val_last]
        rw [ite_eq_left h'] at hκ
        simp only [Pi.add_apply, Pi.single_eq_same, offP, hκ, h₂]
        push_cast
        ring
      · simp [offP, hσ]
    · rw [hsub _ (offP h x)]
      funext σ
      by_cases hσ : σ = κ
      · subst hσ
        simp only [Pi.add_apply, Pi.single_eq_same, offP, hκ, h', ite_false]
        push_cast
        ring
      · simp [offP, hσ]
  have hsum : ∑ x : Pts h, v κ (ofs z (offP h x) - unit _ κ) =
      ∑ x : Pts h, if offP h x κ = h then v κ (ofs (up h m k j y) (offP h x)) else
        v κ (ofs z (offP h x)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single κ 1 : Pts h))]
    exact sum_congr rfl fun x _ ↦ hx x
  rw [QpStep_apply, blockAvg, faceAverage_apply, faceAverage_apply, ← smul_sub, smul_smul,
    ← oneC_eq_one]
  simp only [trans_oneC, Ad_one, Dbw, _root_.inv_one, one_smul, Config.val, Bool.false_eq_true,
    ite_false, oneC]
  rw [sum_sub_distrib, hsum, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  congr 1
  · field_simp
  · refine sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [z]

/-- The mean of the crossing bonds as a mean over the lines of the bond, at the trivial
configuration. -/
theorem faceAverage_one_eq_sum (v : Form1 N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    faceAverage h m k j 1 v κ y = (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ •
      ∑ p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
        v κ (ofs (up h m k j y) (offP h p.1) + (2 * h - p.1 κ : ℕ) • unit _ κ) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hx (x : Pts h) : ofs (up h m k j y) (offP h x) + (2 * h - x κ : ℕ) • unit _ κ =
      ofs (up h m k j y) (offP h (Function.update x κ (Fin.last (2 * h)))) := by
    rw [← natCast_zsmul, ← ofs_add_single]
    congr 1
    funext σ
    by_cases hσ : σ = κ
    · subst hσ
      have := (x σ).isLt
      simp only [Pi.add_apply, Pi.single_eq_same, offP, Function.update_self, Fin.val_last]
      omega
    · simp [offP, hσ]
  rw [sum_product, faceAverage_apply, ← oneC_eq_one]
  simp only [trans_oneC, Ad_one, sum_const, card_range, ← smul_sum, hx, offP_eq_iff_eq_last]
  rw [Fintype.sum_update_eq_card_smul (β := fun _ ↦ Fin (2 * h + 1)) κ (Fin.last (2 * h))
      fun x ↦ v κ (ofs (up h m k j y) (offP h x)), Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  rw [Nat.cast_pow]
  field_simp

/-! ### The coefficients of the kernel -/

/-- **The coefficients of the kernel `k(c, b)`** (Supplement, `lem:divergence-relations`): `L^{-5}`
times the sum, over the pairs of a line of the bond `c = (y, κ)` and of a bond `b'` of this line, of
`±1` if the bond at `s` lies between `b'` and the crossing bond of the line. -/
def lineCoeff (κ : Fin 4) (y : Site (nn h m k (j + 1))) (s : Site (nn h m k j)) : ℂ :=
  (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ * ∑ p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
    ((∑ i ∈ Ico (2 * h - p.1 κ : ℕ) p.2,
        if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then 1 else 0) -
      ∑ i ∈ Ico p.2 (2 * h - p.1 κ : ℕ),
        if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then 1 else 0)

/-- The kernel as a sum over the lines. -/
theorem sum_lineCoeff_smul (κ : Fin 4) (y : Site (nn h m k (j + 1))) (g : Form0 N (nn h m k j)) :
    ∑ s, lineCoeff κ y s • g s = (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ •
      ∑ p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
        ((∑ i ∈ Ico (2 * h - p.1 κ : ℕ) p.2,
            g (ofs (up h m k j y) (offP h p.1) + i • unit _ κ)) -
          ∑ i ∈ Ico p.2 (2 * h - p.1 κ : ℕ),
            g (ofs (up h m k j y) (offP h p.1) + i • unit _ κ)) := by
  have hite (I : Finset ℕ) (p : Pts h × ℕ) :
      ∑ i ∈ I, g (ofs (up h m k j y) (offP h p.1) + i • unit _ κ) = ∑ s, (∑ i ∈ I,
        if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then (1 : ℂ) else 0) • g s := by
    simp only [sum_smul, ite_smul, one_smul, zero_smul]
    rw [sum_comm]
    simp
  simp only [hite, ← sum_sub_distrib, ← sub_smul]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [lineCoeff, mul_smul, sum_smul]

/-- **The size of the kernel**: `Σ_b ‖k(c, b)‖ ≤ a L`, that is `Σ_s |w(c, s)| ≤ L`. -/
theorem sum_norm_lineCoeff_le (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    ∑ s : Site (nn h m k j), ‖lineCoeff κ y s‖ ≤ (2 * h + 1 : ℕ) := by
  have hL : (0 : ℝ) < (((2 * h + 1) ^ 5 : ℕ) : ℝ) := by positivity
  have hcard (I : Finset ℕ) (z : Site (nn h m k j)) :
      ∑ s : Site (nn h m k j), ‖∑ i ∈ I, if z + i • unit _ κ = s then (1 : ℂ) else 0‖ ≤ #I := by
    calc _ ≤ ∑ s : Site (nn h m k j), ∑ i ∈ I, if z + i • unit _ κ = s then (1 : ℝ) else 0 :=
          sum_le_sum fun s _ ↦ norm_sum_le_of_le _ fun i _ ↦ by split_ifs <;> simp
      _ = #I := by
          rw [sum_comm]
          simp
  calc ∑ s : Site (nn h m k j), ‖lineCoeff κ y s‖
      ≤ ∑ s : Site (nn h m k j), (((2 * h + 1) ^ 5 : ℕ) : ℝ)⁻¹ *
          ∑ p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
            (‖∑ i ∈ Ico (2 * h - p.1 κ : ℕ) p.2,
                if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then (1 : ℂ) else 0‖ +
              ‖∑ i ∈ Ico p.2 (2 * h - p.1 κ : ℕ),
                if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then (1 : ℂ) else 0‖) := by
        refine sum_le_sum fun s _ ↦ ?_
        rw [lineCoeff, norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact norm_sum_le_of_le _ fun p _ ↦ norm_sub_le _ _
    _ = (((2 * h + 1) ^ 5 : ℕ) : ℝ)⁻¹ * ∑ p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
          (∑ s : Site (nn h m k j), ‖∑ i ∈ Ico (2 * h - p.1 κ : ℕ) p.2,
              if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then (1 : ℂ) else 0‖ +
            ∑ s : Site (nn h m k j), ‖∑ i ∈ Ico p.2 (2 * h - p.1 κ : ℕ),
              if ofs (up h m k j y) (offP h p.1) + i • unit _ κ = s then (1 : ℂ) else 0‖) := by
        rw [← mul_sum, sum_comm]
        simp only [sum_add_distrib]
    _ ≤ (((2 * h + 1) ^ 5 : ℕ) : ℝ)⁻¹ * ∑ _p ∈ (univ : Finset (Pts h)) ×ˢ range (2 * h + 1),
          ((2 * h + 1 : ℕ) : ℝ) := by
        gcongr with p hp
        refine (add_le_add (hcard _ _) (hcard _ _)).trans ?_
        have := mem_range.1 (mem_product.1 hp).2
        rw [Nat.card_Ico, Nat.card_Ico]
        exact_mod_cast (by omega : p.2 - (2 * h - p.1 κ) + (2 * h - p.1 κ - p.2) ≤ 2 * h + 1)
    _ = (2 * h + 1 : ℕ) := by
        rw [sum_const, card_product, card_univ, card_range, nsmul_eq_mul]
        have : (Fintype.card (Pts h) * (2 * h + 1) : ℕ) = (2 * h + 1) ^ 5 := by simp [Pts, pow_succ]
        rw [this, inv_mul_cancel_left₀ hL.ne']

/-- **The support of the kernel**: the coefficient vanishes unless the bond at `s` lies on a line of
the bond `(y, κ)`; so `y` is one of the at most two points of `readers hj s κ`. -/
theorem exists_of_lineCoeff_ne_zero {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hs : lineCoeff κ y s ≠ 0) :
    ∃ (x : Pts h) (i : ℕ), i < 2 * h ∧ ofs (up h m k j y) (offP h x) + i • unit _ κ = s := by
  by_contra! H
  refine hs ?_
  rw [lineCoeff, sum_eq_zero, mul_zero]
  rintro ⟨x, t⟩ hp
  have ht := mem_range.1 (mem_product.1 hp).2
  dsimp only at ht ⊢
  rw [sum_eq_zero fun i hi ↦ ite_eq_right (H x i (by have := mem_Ico.1 hi; omega)),
    sum_eq_zero fun i hi ↦ ite_eq_right (H x i (by have := mem_Ico.1 hi; omega)), sub_zero]

/-- The kernel at a bond is carried by the at most two bonds of `readers`. -/
theorem mem_readers_of_lineCoeff_ne_zero (hj : j < k) {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hs : lineCoeff κ y s ≠ 0) : y ∈ readers hj s κ := by
  obtain ⟨x, i, hi, rfl⟩ := exists_of_lineCoeff_ne_zero hs
  refine mem_readers_of_boxBond hj (ν := κ) ⟨line_mem_box hj y κ x (by omega), ?_⟩
  rw [add_assoc, ← succ_nsmul]
  exact line_mem_box hj y κ x (by omega)

/-- **`𝔢(v)` at the trivial configuration** is the combination of the first differences. -/
theorem Qstep_one_sub_faceAverage_one (v : Form1 N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Qstep h m k j 1 v κ y - faceAverage h m k j 1 v κ y =
      ∑ s, lineCoeff κ y s • Dfw 1 1 κ (v κ) s := by
  rw [sum_lineCoeff_smul, Qstep_one_apply_sum, faceAverage_one_eq_sum, ← smul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  have hD (i : ℕ) : Dfw 1 1 κ (v κ) (ofs (up h m k j y) (offP h p.1) + i • unit _ κ) =
      v κ (ofs (up h m k j y) (offP h p.1) + (i + 1) • unit _ κ) -
        v κ (ofs (up h m k j y) (offP h p.1) + i • unit _ κ) := by
    simp only [Dfw, _root_.inv_one, one_smul, Pi.one_apply, Ad_one, succ_nsmul, ← add_assoc]
  simp only [hD]
  rcases le_total (2 * h - p.1 κ : ℕ) p.2 with hp | hp
  · rw [Ico_eq_empty_of_le hp, sum_empty, sub_zero,
      sum_Ico_sub (fun i ↦ v κ (ofs (up h m k j y) (offP h p.1) + i • unit _ κ)) hp]
  · rw [Ico_eq_empty_of_le hp, sum_empty, zero_sub,
      sum_Ico_sub (fun i ↦ v κ (ofs (up h m k j y) (offP h p.1) + i • unit _ κ)) hp, neg_sub]

end MultiscaleAverages

end CoreLean
