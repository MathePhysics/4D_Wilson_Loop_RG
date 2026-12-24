module

public import CoreLean.CoverPolarisation
public import CoreLean.NearFunctionArith2
public import CoreLean.NearBeta

@[expose] public section

/-! # The size of a reference coefficient

BALABAN_CORE.tex, `def:reference-coefficient`: `|β_j| ≤ C_bM^{10}E₀`, with `C_b` a function of `𝗆 = min{α₀, α₁}` and of the
numbers of `prop:polarisation`. -/

open Set Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The number `C_b`. -/
def refCb (C₂₀ δ Ct Cs mm : ℝ) : ℝ :=
  Ct * (C₂₀ / mm) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (2 + 2 * (8 * (1 + 1 / δ))) ^ 4 *
    (Cs + (16 * (1 + 1 / δ)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δ))) ^ 4)

theorem refCb_nonneg {C₂₀ δ Ct Cs mm : ℝ} (hδ : 0 < δ) (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs) : 0 ≤ refCb C₂₀ δ Ct Cs mm := by
  unfold refCb; positivity

/-- **`|β| ≤ C_bM^{10}E₀`** for a reference coefficient `β` (see the module documentation). -/
theorem ref_abs_le (hG : G.LieInput) {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ C₂₀ δ Ct Cs : ℝ}
    (hδ : 0 < δ) (hCt : 0 < Ct) (hCs : 0 ≤ Cs) (hPol : PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    (hE₀ : 0 < E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) (T : RegularTerms Q j α₀ α₁ E₀ κ) {β ℓr : ℝ}
    (hℓr : 0 ≤ ℓr) (hRef : IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) :
    |β| ≤ refCb C₂₀ δ Ct Cs (min α₀ α₁) * ((S.L : ℝ) ^ S.mM) ^ 10 * E₀ := by
  have hsp := sp_pos' (S := S) j
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hρ : 0 < min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by
    have := lt_min hδ (inv_pos.2 (by linarith only [hM1] : (0 : ℝ) < (S.L : ℝ) ^ S.mM)); positivity
  obtain ⟨P, hPexp, -, hPdec, -⟩ := hPol S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ hE₀ hκ T
  have hBd : (0 : ℝ) ≤ 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) := by positivity
  have hβP := hRef.2 P hPexp
  unfold polC9 at hβP
  unfold refCb
  generalize ((2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) = Bd at hPdec hβP hBd ⊢
  have hC9 : 0 ≤ Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * Bd *
      (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) := by
    have h := (norm_nonneg _).trans (hPdec (zoneBond S Q hj 0 0) (zoneBond S Q hj 0 0))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hpb := polBeta_le S Q hj P hC9 hρ fun b b' => by rw [← neg_mul]; exact hPdec b b'
  have hβle := beta_le_poly hC9 hCs hδ hM1
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hρ.le) (div_nonneg hℓr (by positivity)))) hβP hpb
  have hC9le := C9_le (Kp := C₂₀ / min (min α₀ a₆) (min α₁ a₆)) hCt.le hE₀.le hBd hδ hM1
  rw [min_eq_left hα₀a, min_eq_left hα₁a] at hβle hC9le
  have hX : 0 ≤ Cs + (16 * (1 + 1 / δ)) ^ 2 * (2 + 2 * (32 * (1 + 1 / δ))) ^ 4 := by positivity
  refine hβle.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC9le (by positivity)) hX).trans_eq ?_)
  rw [mul_pow (2 + 2 * (8 * (1 + 1 / δ))) ((S.L : ℝ) ^ S.mM) 4]
  ring

end RetainedSmallField
end CoreLean

end
