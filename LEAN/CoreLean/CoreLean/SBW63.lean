module

public import CoreLean.SBW62

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `c₁N''θ_C ≤ ½` for `M_w` large

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9925–9926): `θ_C` is a sum of four terms, the first with the factor
`e^{-δ_b M_w/(4L³)}`, the second and third with `e^{-δM_w/(8L³)}`, the fourth with `M_w^{-1}`; so `c₁N''θ_C ≤ ½` "for `M_w`
larger than a number which depends on `L` and `G` only". Here the four terms of the formalisation, with the constants of
the terms of one cube (`IQ_HB_adm`, `Z1_HB_adm`, `Z2_HB_adm`, `Ecomm_HB_adm`), are at most `K_θ/M_w` (`bracket_le`,
`theta_seq_le`), with `K_θ` a number which depends on the sequence through `L` only (`Ktheta_congr`), so that
`c₁N''θ_C ≤ ½` once `M_w ≥ 2c₁N''K_θ` (`half_of_le`).
* `bracket_le`, `half_of_le`, `Ktheta`, `Ktheta_congr`, `theta_seq_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

/-- The four terms of `θ_C` are at most `K/X` if the last three are. -/
lemma bracket_le {X L δ c N2 BA BG bQ bZ1 bZ2 bE Z1n Z2n En : ℝ} (hX : 0 < X) (hL : 0 < L) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hN2 : 0 ≤ N2) (hBA : 0 ≤ BA) (hBG : 0 ≤ BG) (hbQ : 0 ≤ bQ) (hZ1 : bZ1 ≤ Z1n / X)
    (hZ2 : bZ2 ≤ Z2n / X) (hE : bE ≤ En / X) :
    Real.exp (-(δ * (X / L ^ 3) / 4)) * ((c * N2) ^ 2 * (BA * BG * bQ)) + (c * N2) ^ 2 * (BA * BG * bZ1) +
        c * N2 * (BA * bZ2) + bE ≤
      ((c * N2) ^ 2 * (BA * BG * bQ) * (4 * L ^ 3 / δ) + (c * N2) ^ 2 * (BA * BG * Z1n) + c * N2 * (BA * Z2n) + En) /
        X := by
  have hy : 0 < δ * (X / L ^ 3) / 4 := by positivity
  have he := exp_neg_le_inv hy
  have e1 : 1 / (δ * (X / L ^ 3) / 4) = (4 * L ^ 3 / δ) / X := by
    field_simp
  rw [e1] at he
  have hP1 : 0 ≤ (c * N2) ^ 2 * (BA * BG * bQ) := by positivity
  have hP2 : 0 ≤ (c * N2) ^ 2 * (BA * BG) := by positivity
  have hP3 : 0 ≤ c * N2 * BA := by positivity
  have t1 := mul_le_mul_of_nonneg_right he hP1
  have t2 := mul_le_mul_of_nonneg_left hZ1 hP2
  have t3 := mul_le_mul_of_nonneg_left hZ2 hP3
  have e2 : ((c * N2) ^ 2 * (BA * BG * bQ) * (4 * L ^ 3 / δ) + (c * N2) ^ 2 * (BA * BG * Z1n) + c * N2 * (BA * Z2n) +
      En) / X = (4 * L ^ 3 / δ) / X * ((c * N2) ^ 2 * (BA * BG * bQ)) + (c * N2) ^ 2 * (BA * BG) * (Z1n / X) +
      c * N2 * BA * (Z2n / X) + En / X := by
    field_simp
  rw [e2]
  have e3 : (c * N2) ^ 2 * (BA * BG * bZ1) = (c * N2) ^ 2 * (BA * BG) * bZ1 := by ring
  have e4 : c * N2 * (BA * bZ2) = c * N2 * BA * bZ2 := by ring
  rw [e3, e4]
  linarith

/-- `a·t ≤ ½` if `t ≤ K/X` and `2aK ≤ X`. -/
lemma half_of_le {a K X t : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (hXK : 2 * a * K ≤ X) (ht : t ≤ K / X) : a * t ≤ 1 / 2 := by
  have h1 : a * t ≤ a * (K / X) := mul_le_mul_of_nonneg_left ht ha
  have h2 : a * (K / X) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hX]
    linarith
  linarith

/-- **`K_θ`**: `M_w θ_C` is at most this number, which depends on the sequence through `L` only. -/
def Ktheta (S : SeqDom) (N RW : ℕ) (δ BA BG C₁ : ℝ) : ℝ :=
  let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ)
  let N2 := countN2 S.L RW
  let θ := thetaC S N
  let bE := Real.sqrt N * (Real.sqrt N * (Real.sqrt N * (2 / xiC N)))
  let Cl := Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  let cc := (S.toContSeq).c1 (1 / 2) θ
  let cT := (S.toContSeq).c1 1 (dirichletBlockRate S N)
  let Bl := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
  (c * N2) ^ 2 * (BA * BG * (2 * bE)) * (4 * (S.L : ℝ) ^ 3 / δ) +
    (c * N2) ^ 2 * (BA * BG * (32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * cc * Real.exp (6 * (θ / 2))) *
      (S.L : ℝ) ^ 8 * (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ)))) +
    c * N2 * (BA * (32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * cc) * cT * Real.exp (6 * (θ / 2))) *
      (S.L : ℝ) ^ 8 * (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ)))) +
    ecommConst S N C₁ * (S.L : ℝ) ^ S.mM

/-- **`K_θ` depends on the sequence through `L` only.** -/
lemma Ktheta_congr {S T : SeqDom} (h : S.L = T.L) (N RW : ℕ) (δ BA BG C₁ : ℝ) :
    Ktheta S N RW δ BA BG C₁ = Ktheta T N RW δ BA BG C₁ := by
  simp only [Ktheta]
  rw [ecommConst_mul_congr h, thetaC_congrL h, CoreLean.WalkLocal.dirichletBlockRate_congr h, CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h,
    Cv_congr h, dsf0_congr h, Csc_congr h, scalarValueCoeff_congr h, h]

/-- **`θ_C ≤ K_θ/M_w`** with the constants of the terms of one cube. -/
lemma theta_seq_le (S : SeqDom) (N RW : ℕ) {δ BA BG C₁ : ℝ} (hδ : 0 < δ) (hBA : 0 ≤ BA) (hBG : 0 ≤ BG)
    (hC₁ : 0 ≤ C₁) :
    Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
        (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
          (BA * BG * (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))))) +
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
        (BA * BG * zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
          (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
          ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) +
      (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW *
        (BA * z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
          (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
          ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
          (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) +
      ecommConst S N C₁ ≤ Ktheta S N RW δ BA BG C₁ / (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hθ := thetaC_pos S N
  have hbE : Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) =
      Real.sqrt N * (Real.sqrt N * (Real.sqrt N * (2 / xiC N))) := by
    rw [mul_assoc (Real.sqrt N) (KcC S N), KcC_a0]
  have hxi : 0 < xiC N := by unfold xiC; positivity
  have hbE0 : 0 ≤ Real.sqrt N * (Real.sqrt N * (Real.sqrt N * (2 / xiC N))) := by positivity
  have hCl : 0 ≤ Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := c1_nonneg (S := S) _ _
  have hcT : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := c1_nonneg (S := S) _ _
  have hBl : 0 ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  have hZ1 := zConst_le S hCl hbE0 hc1 hθ
  have hZ2 := z2Const_le S hCl hbE0 hc1 hcT hBl hθ
  have hE : ecommConst S N C₁ ≤ ecommConst S N C₁ * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ S.mM := by
    rw [mul_div_assoc, div_self hX.ne', mul_one]
  rw [hbE]
  have hb := bracket_le (L := (S.L : ℝ)) (δ := δ)
    (c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ)) (N2 := countN2 S.L RW) hX hL hδ
    (mul_nonneg (c1_nonneg (S := S) _ _) (by positivity)) (by unfold countN2; positivity) hBA hBG
    (by positivity : (0 : ℝ) ≤ 2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * (2 / xiC N))))) hZ1 hZ2 hE
  refine hb.trans (le_of_eq ?_)
  simp only [Ktheta]

end WalkFamilies
end CoreLean

end
