/-
The uniform constant of the Hölder bound of `lem:walk-units`(iii) (BALABAN_CORE.tex, `eq:unit-second-bounds`, second
line): the bound of `holder_DFD2` at the scale `j = j(y)`, with `m₁a_j, m₁a_{j'} ≤ K₁`, `m₂a_j² ≤ K₂`, `j' ≤ j + 2`, the
input modulus `Λ_m = H_λ + 12Lα₁Λ`, is at most `K_H(Z_β + Z_∞)(Λ + H_λ)e^{-(7/8)δd}`.

* `HDFD2r`: the bound of `holder_DFD2` as a function of the scales and the distance;
* `cLw`, `KHu`, `HDFD2_le`.
-/
module

public import CoreLean.WalkUnitsSec6
public import CoreLean.WalkSecFac

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

/-- The bound of `holder_DFD2`, at the scales `j`, `j'` and the distance `d`. -/
def HDFD2r (T : SeqDom) (N : ℕ) (δ α₁ β m1 m2 Zβ Zi : ℝ) (j j' : ℕ) (Λ Λm d : ℝ) : ℝ :=
  ((T.L : ℝ) ^ j / (T.L : ℝ) ^ j) ^ β *
      ((Zβ + Zi * m1 * (T.L : ℝ) ^ j + Zi) *
        (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
          (((T.L : ℝ) ^ j)⁻¹ ^ 2 * (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * (j' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
            (Lw T α₁ Λ (Λm + m1 * (T.L : ℝ) ^ j' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) *
      Real.exp (-(δ * d)) +
    ((T.L : ℝ) ^ j / (T.L : ℝ) ^ j) ^ β *
      ((Zβ + Zi * m1 * (T.L : ℝ) ^ j + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ j)⁻¹ ^ 2 *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1)))))) *
      Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(δ * d)) * (m1 * (2 * Λ)) +
    (Zi + Zβ) * (Real.sqrt N * (m1 *
        ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) * NSf T δ * (2 * Λ) +
          Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) ^ 2 * NSf T δ *
            (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * d)))) +
      (T.L : ℝ) ^ j * (m1 *
        ((KDV1 T N δ α₁ (min β (1 / 2)) Λ (Λm + m1 * (T.L : ℝ) ^ j' * Λ) +
            2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
              (T.L * (T.L : ℝ) ^ j) * NSf T δ * (m1 * (2 * Λ))) *
            (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * d))) +
          6 * (α₁ * T.L * ((T.L : ℝ) ^ j)⁻¹) *
            ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) * NSf T δ * (2 * Λ) +
              Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) ^ 2 * NSf T δ *
                (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * d))))) +
        m2 * ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) * NSf T δ * (2 * Λ) +
          Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ j) ^ 2 * NSf T δ *
            (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * d)))))))

/-- The constant of `Lw(Λ, H + (12Lα₁ + K₁)Λ) + 4Λ ≤ c_{Lw}(Λ + H)`. -/
def cLw (T : SeqDom) (α₁ K1 : ℝ) : ℝ :=
  2 ^ 16 * (T.L : ℝ) ^ 2 + 4 * (T.L : ℝ) ^ 3 + 16 * α₁ * (T.L : ℝ) ^ 2 + 2 * (T.L : ℝ) ^ 3 * (1 + 12 * T.L * α₁ + K1) + 4

/-- The uniform constant of the Hölder bound of `𝒟F𝒟'`. -/
def KHu (T : SeqDom) (N : ℕ) (δ α₁ β K1 K2 : ℝ) : ℝ :=
  (1 + K1) * (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
      (32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β + cLw T α₁ K1 * KS2 T N δ α₁ β)) +
    (1 + K1) * (32 * (T.L : ℝ) ^ 8 * Csc T N * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * K1 *
      (Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ))) +
    Real.sqrt N * Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
      (2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * NSf T δ * K1 +
        2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 2 * NSf T δ * K1 ^ 2 +
        K1 * (KDV1 T N δ α₁ (min β (1 / 2)) 1 1 * (1 + 12 * T.L * α₁ + K1)) +
        4 * (T.L : ℝ) ^ 2 * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          NSf T δ * K1 ^ 2 +
        6 * α₁ * T.L * (2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * NSf T δ * K1 +
          2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 2 * NSf T δ * K1 ^ 2) +
        2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * NSf T δ * K2 +
        2 * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ 2 * NSf T δ * (K2 * K1))

variable [NeZero N]

/-- **The uniform bound of `HDFD2r`.** -/
theorem HDFD2_le (T : SeqDom) {δ α₁ β m1 m2 Zβ Zi K1 K2 Λ Hl d : ℝ} {j j' : ℕ} (hδ : 0 ≤ δ) (hα : 0 ≤ α₁)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm10 : 0 ≤ m1) (hm20 : 0 ≤ m2) (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hΛ : 0 ≤ Λ) (hHl : 0 ≤ Hl) (hd : 0 ≤ d)
    (hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) (hCg : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁)
    (hK1j : m1 * (T.L : ℝ) ^ j ≤ K1) (hK1j' : m1 * (T.L : ℝ) ^ j' ≤ K1) (hK2j : m2 * (T.L : ℝ) ^ (2 * j) ≤ K2)
    (hjj : j' ≤ j + 2) :
    HDFD2r T N δ α₁ β m1 m2 Zβ Zi j j' Λ (Hl + 12 * T.L * α₁ * Λ) d ≤
      KHu T N δ α₁ β K1 K2 * (Zβ + Zi) * (Λ + Hl) * Real.exp (-(7 / 8 * δ * d)) := by
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  set A := (T.L : ℝ) ^ j with hA
  set A' := (T.L : ℝ) ^ j' with hA'
  have hA0 : 0 < A := by positivity
  have hA'0 : 0 < A' := by positivity
  set a := m1 * A with ha
  set a' := m1 * A' with ha'
  set b2 := m2 * (T.L : ℝ) ^ (2 * j) with hb2
  have ha0 : 0 ≤ a := by positivity
  have ha'0 : 0 ≤ a' := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  have hK10 : 0 ≤ K1 := ha0.trans hK1j
  have hK20 : 0 ≤ K2 := hb20.trans hK2j
  -- the ratio of the scales
  set r := A' * A⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrL : r ≤ (T.L : ℝ) ^ 2 := by
    rw [hr, mul_inv_le_iff₀ hA0, hA', hA, ← pow_add]
    exact pow_le_pow_right₀ hL1 (by omega)
  -- the constants
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := c1_nonneg' T δ
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  obtain ⟨hKS1, hKS2⟩ := KS_nonneg T (N := N) (δ := δ) hα hβ0 hβ1
  have hKhb := (hol_consts T (N := N) (δ := δ) hα hβ0 hβ1).2
  have hNW : 0 ≤ NW T := by unfold NW; positivity
  have hNS := NSf_nonneg T δ
  let βp := min β (1 / 2)
  have hβp₀ : 0 < βp := lt_min hβ0 (by norm_num)
  have hβp₁ : βp < 1 := (min_le_left β _).trans_lt hβ1
  have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ βp :=
    C2nd_nonneg T hδ hCs (by positivity) hα hβp₀ hβp₁ 1
  have hK11 : 0 ≤ KDV1 T N δ α₁ βp 1 1 := by unfold KDV1 Lw; positivity
  have hE1 : Real.exp (-(δ * d)) ≤ Real.exp (-(7 / 8 * δ * d)) :=
    Real.exp_le_exp.2 (by linarith only [mul_nonneg hδ hd])
  set E2 := Real.exp (-(7 / 8 * δ * d)) with hE2
  have hE20 : 0 ≤ E2 := (Real.exp_pos _).le
  have hE10 : 0 ≤ Real.exp (-(δ * d)) := (Real.exp_pos _).le
  have hZ : 0 ≤ Zβ + Zi := by positivity
  have hΛH : 0 ≤ Λ + Hl := by positivity
  have hpow1 : (A / A) ^ β = 1 := by rw [div_self hA0.ne', Real.one_rpow]
  have hZ1 : Zβ + Zi * m1 * A + Zi ≤ (1 + K1) * (Zβ + Zi) := by
    have : Zi * m1 * A ≤ Zi * K1 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK1j hZi
    linarith only [this, mul_nonneg hK10 hZβ]
  have hZ10 : 0 ≤ Zβ + Zi * m1 * A + Zi := by positivity
  unfold HDFD2r
  rw [hpow1, one_mul, one_mul]
  -- the first term
  have hP1a : A⁻¹ ^ 2 * (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * (j' + 3)) * (2 * Λ))) =
      32 * (T.L : ℝ) ^ 7 * Csc T N * r ^ 2 * Λ := by
    rw [hr, hA']
    have e : (T.L : ℝ) ^ (2 * (j' + 3)) = (T.L : ℝ) ^ 6 * ((T.L : ℝ) ^ j') ^ 2 := by ring
    rw [e]; field_simp; ring
  have hLw : Lw T α₁ Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) + 2 * (2 * Λ) ≤ cLw T α₁ K1 * (Λ + Hl) := by
    unfold Lw cLw
    have h1 : m1 * A' * Λ ≤ K1 * Λ := mul_le_mul_of_nonneg_right hK1j' hΛ
    have h3 : 0 ≤ (T.L : ℝ) ^ 3 := by positivity
    have h2 : 0 ≤ (T.L : ℝ) ^ 2 := by positivity
    nlinarith only [hHl, hΛ, mul_le_mul_of_nonneg_left h1 h3, mul_nonneg h3 hHl, mul_nonneg h2 hHl, mul_nonneg hα hHl,
      mul_nonneg (mul_nonneg h3 hL0.le) (mul_nonneg hα hHl), mul_nonneg (mul_nonneg h3 hK10) hHl,
      mul_nonneg (mul_nonneg h3 hK10) hΛ, mul_nonneg h3 hΛ, mul_nonneg (mul_nonneg h2 hα) hHl]
  have hP1 : (Zβ + Zi * m1 * A + Zi) * (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
      (A⁻¹ ^ 2 * (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * (j' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
        (Lw T α₁ Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β)) *
      Real.exp (-(δ * d)) ≤
      (1 + K1) * (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
        (32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β + cLw T α₁ K1 * KS2 T N δ α₁ β)) * (Zβ + Zi) * (Λ + Hl) * E2 := by
    rw [hP1a]
    have hr2 : r ^ 2 ≤ (T.L : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ hr0 hrL 2; rw [← pow_mul] at this; exact this
    have hin : 32 * (T.L : ℝ) ^ 7 * Csc T N * r ^ 2 * Λ * KS1 T N δ α₁ β +
        (Lw T α₁ Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β ≤
        (32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β + cLw T α₁ K1 * KS2 T N δ α₁ β) * (Λ + Hl) := by
      have t1 : 32 * (T.L : ℝ) ^ 7 * Csc T N * r ^ 2 * Λ * KS1 T N δ α₁ β ≤
          32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β * (Λ + Hl) := by
        have : (T.L : ℝ) ^ 7 * r ^ 2 ≤ (T.L : ℝ) ^ 11 := by
          have := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ 7)
          calc (T.L : ℝ) ^ 7 * r ^ 2 ≤ (T.L : ℝ) ^ 7 * (T.L : ℝ) ^ 4 := this
            _ = (T.L : ℝ) ^ 11 := by ring
        have hc : 0 ≤ 32 * Csc T N * KS1 T N δ α₁ β := by positivity
        have h1 := mul_le_mul_of_nonneg_left this hc
        nlinarith only [h1, mul_le_mul_of_nonneg_left (show Λ ≤ Λ + Hl by linarith)
          (by positivity : (0 : ℝ) ≤ 32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β),
          mul_le_mul_of_nonneg_right h1 hΛ]
      have t2 := mul_le_mul_of_nonneg_right hLw hKS2
      nlinarith only [t1, t2]
    have hin0 : 0 ≤ 32 * (T.L : ℝ) ^ 7 * Csc T N * r ^ 2 * Λ * KS1 T N δ α₁ β +
        (Lw T α₁ Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β := by
      have : 0 ≤ Lw T α₁ Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) := by unfold Lw; positivity
      positivity
    have hcLw : 0 ≤ cLw T α₁ K1 := by unfold cLw; positivity
    have hX := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)))
    have hY := mul_le_mul hZ1 hX (by positivity) (by positivity)
    have hW := mul_le_mul hY hE1 hE10 (by positivity)
    calc _ ≤ (1 + K1) * (Zβ + Zi) * (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
          ((32 * (T.L : ℝ) ^ 11 * Csc T N * KS1 T N δ α₁ β + cLw T α₁ K1 * KS2 T N δ α₁ β) * (Λ + Hl))) * E2 := hW
      _ = _ := by ring
  -- the second term
  have hP2a : A⁻¹ ^ 2 * (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1))) * (m1 * (2 * Λ)) =
      32 * (T.L : ℝ) ^ 4 * Csc T N * r ^ 2 * a' * Λ := by
    rw [hr, ha', hA']
    have e : (T.L : ℝ) ^ (3 * (j' + 1)) = (T.L : ℝ) ^ 3 * ((T.L : ℝ) ^ j') ^ 3 := by ring
    rw [e]; field_simp; ring
  have hP2 : (Zβ + Zi * m1 * A + Zi) * (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (A⁻¹ ^ 2 *
      (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1))))) *
      Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(δ * d)) * (m1 * (2 * Λ)) ≤
      (1 + K1) * (32 * (T.L : ℝ) ^ 8 * Csc T N * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * K1 *
        (Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ))) *
        (Zβ + Zi) * (Λ + Hl) * E2 := by
    have e : (Zβ + Zi * m1 * A + Zi) * (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (A⁻¹ ^ 2 *
        (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1))))) *
        Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
          Real.exp (-(δ * d)) * (m1 * (2 * Λ)) =
        (Zβ + Zi * m1 * A + Zi) * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          (Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ)) *
          Real.exp (-(δ * d)) * (A⁻¹ ^ 2 * (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1))) * (m1 * (2 * Λ))) := by
      ring
    rw [e, hP2a]
    have hr2 : r ^ 2 ≤ (T.L : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ hr0 hrL 2; rw [← pow_mul] at this; exact this
    have hin : 32 * (T.L : ℝ) ^ 4 * Csc T N * r ^ 2 * a' * Λ ≤ 32 * (T.L : ℝ) ^ 8 * Csc T N * K1 * (Λ + Hl) := by
      have h1 : r ^ 2 * a' ≤ (T.L : ℝ) ^ 4 * K1 := mul_le_mul hr2 hK1j' ha'0 (by positivity)
      have h2 : r ^ 2 * a' * Λ ≤ (T.L : ℝ) ^ 4 * K1 * (Λ + Hl) :=
        mul_le_mul h1 (by linarith) hΛ (by positivity)
      have hc : 0 ≤ 32 * (T.L : ℝ) ^ 4 * Csc T N := by positivity
      have := mul_le_mul_of_nonneg_left h2 hc
      calc 32 * (T.L : ℝ) ^ 4 * Csc T N * r ^ 2 * a' * Λ = 32 * (T.L : ℝ) ^ 4 * Csc T N * (r ^ 2 * a' * Λ) := by ring
        _ ≤ 32 * (T.L : ℝ) ^ 4 * Csc T N * ((T.L : ℝ) ^ 4 * K1 * (Λ + Hl)) := this
        _ = _ := by ring
    have hin0 : 0 ≤ 32 * (T.L : ℝ) ^ 4 * Csc T N * r ^ 2 * a' * Λ := by positivity
    have hNSd : 0 ≤ Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) := by
      positivity
    have hX := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ1 hKhb) hNSd)
      hE1 hE10 (by positivity)) hin hin0 (by positivity)
    calc _ ≤ (1 + K1) * (Zβ + Zi) * Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β *
          (Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ)) * E2 *
          (32 * (T.L : ℝ) ^ 8 * Csc T N * K1 * (Λ + Hl)) := hX
      _ = _ := by ring
  -- the third term
  set e8 := Real.exp (7 / 8 * δ * (8 * T.L + 2)) with he8
  set e4 := Real.exp (7 / 8 * δ * (T.L + 4)) with he4
  have he80 : 0 ≤ e8 := (Real.exp_pos _).le
  have he40 : 0 ≤ e4 := (Real.exp_pos _).le
  set CvN := Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) with hCvN
  set CgN := Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ with hCgN
  set KD := KDV1 T N δ α₁ βp Λ (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) with hKD
  have hKDle : KD ≤ KDV1 T N δ α₁ βp 1 1 * (1 + 12 * T.L * α₁ + K1) * (Λ + Hl) := by
    refine (KDV1_le (N := N) T hδ hα hβp₀ hβp₁ hΛ (by positivity)).trans ?_
    have h12 : 0 ≤ 12 * (T.L : ℝ) * α₁ := by positivity
    have hX : Λ + (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ) ≤ (1 + 12 * T.L * α₁ + K1) * (Λ + Hl) := by
      have : m1 * A' * Λ ≤ K1 * Λ := mul_le_mul_of_nonneg_right hK1j' hΛ
      linarith only [this, mul_nonneg h12 hHl, mul_nonneg hK10 hHl]
    calc KDV1 T N δ α₁ βp 1 1 * (Λ + (Hl + 12 * T.L * α₁ * Λ + m1 * A' * Λ))
        ≤ KDV1 T N δ α₁ βp 1 1 * ((1 + 12 * T.L * α₁ + K1) * (Λ + Hl)) := mul_le_mul_of_nonneg_left hX hK11
      _ = _ := by ring
  have hKD0 : 0 ≤ KD := by
    rw [hKD]; unfold KDV1 Lw; positivity
  have e3 : (Zi + Zβ) * (Real.sqrt N * (m1 *
        ((CvN * (T.L * A) * NSf T δ * (2 * Λ) + CvN * (T.L * A) ^ 2 * NSf T δ * (m1 * (2 * Λ))) * (e8 * E2)) +
      A * (m1 * ((KD + 2 * T.L * e4 * CgN * (T.L * A) * NSf T δ * (m1 * (2 * Λ))) * (e8 * E2) +
          6 * (α₁ * T.L * A⁻¹) *
            ((CvN * (T.L * A) * NSf T δ * (2 * Λ) + CvN * (T.L * A) ^ 2 * NSf T δ * (m1 * (2 * Λ))) * (e8 * E2))) +
        m2 * ((CvN * (T.L * A) * NSf T δ * (2 * Λ) + CvN * (T.L * A) ^ 2 * NSf T δ * (m1 * (2 * Λ))) *
          (e8 * E2))))) =
      (Zi + Zβ) * (Real.sqrt N * e8 * E2 * (2 * CvN * T.L * NSf T δ * (a * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (a ^ 2 * Λ) +
        a * KD + 4 * (T.L : ℝ) ^ 2 * e4 * CgN * NSf T δ * (a ^ 2 * Λ) +
        6 * α₁ * T.L * (2 * CvN * T.L * NSf T δ * (a * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (a ^ 2 * Λ)) +
        2 * CvN * T.L * NSf T δ * (b2 * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (b2 * a * Λ))) := by
    rw [ha, hb2, hA]
    have e : (T.L : ℝ) ^ (2 * j) = ((T.L : ℝ) ^ j) ^ 2 := by ring
    rw [e]
    field_simp
    ring
  rw [e3]
  have taΛ : a * Λ ≤ K1 * (Λ + Hl) := mul_le_mul hK1j (by linarith) hΛ hK10
  have ta2Λ : a ^ 2 * Λ ≤ K1 ^ 2 * (Λ + Hl) :=
    mul_le_mul (pow_le_pow_left₀ ha0 hK1j 2) (by linarith) hΛ (by positivity)
  have tb2Λ : b2 * Λ ≤ K2 * (Λ + Hl) := mul_le_mul hK2j (by linarith) hΛ hK20
  have tb2aΛ : b2 * a * Λ ≤ K2 * K1 * (Λ + Hl) :=
    mul_le_mul (mul_le_mul hK2j hK1j ha0 hK20) (by linarith) hΛ (by positivity)
  have taKD : a * KD ≤ K1 * (KDV1 T N δ α₁ βp 1 1 * (1 + 12 * T.L * α₁ + K1)) * (Λ + Hl) := by
    have := mul_le_mul hK1j hKDle hKD0 hK10
    linarith
  have c1 : 0 ≤ 2 * CvN * T.L * NSf T δ := by positivity
  have c2 : 0 ≤ 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ := by positivity
  have c3 : 0 ≤ 4 * (T.L : ℝ) ^ 2 * e4 * CgN * NSf T δ := by positivity
  have c4 : 0 ≤ 6 * α₁ * T.L := by positivity
  have hin3 : 2 * CvN * T.L * NSf T δ * (a * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (a ^ 2 * Λ) +
        a * KD + 4 * (T.L : ℝ) ^ 2 * e4 * CgN * NSf T δ * (a ^ 2 * Λ) +
        6 * α₁ * T.L * (2 * CvN * T.L * NSf T δ * (a * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (a ^ 2 * Λ)) +
        2 * CvN * T.L * NSf T δ * (b2 * Λ) + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (b2 * a * Λ) ≤
      (2 * CvN * T.L * NSf T δ * K1 + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * K1 ^ 2 +
        K1 * (KDV1 T N δ α₁ βp 1 1 * (1 + 12 * T.L * α₁ + K1)) +
        4 * (T.L : ℝ) ^ 2 * e4 * CgN * NSf T δ * K1 ^ 2 +
        6 * α₁ * T.L * (2 * CvN * T.L * NSf T δ * K1 + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * K1 ^ 2) +
        2 * CvN * T.L * NSf T δ * K2 + 2 * CvN * (T.L : ℝ) ^ 2 * NSf T δ * (K2 * K1)) * (Λ + Hl) := by
    have u1 := mul_le_mul_of_nonneg_left taΛ c1
    have u2 := mul_le_mul_of_nonneg_left ta2Λ c2
    have u3 := mul_le_mul_of_nonneg_left ta2Λ c3
    have u4 := mul_le_mul_of_nonneg_left (add_le_add u1 u2) c4
    have u5 := mul_le_mul_of_nonneg_left tb2Λ c1
    have u6 := mul_le_mul_of_nonneg_left tb2aΛ c2
    linarith only [u1, u2, u3, u4, u5, u6, taKD]
  have hP3 := mul_le_mul_of_nonneg_left hin3 (by positivity : (0 : ℝ) ≤ (Zi + Zβ) * (Real.sqrt N * e8 * E2))
  -- the sum
  unfold KHu
  rw [← he8, ← he4, ← hCvN, ← hCgN] at *
  linarith only [hP1, hP2, hP3]

end WalkLocal
end CoreLean

end
