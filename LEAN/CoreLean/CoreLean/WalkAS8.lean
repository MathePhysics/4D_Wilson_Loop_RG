module

public import CoreLean.WalkAS7

@[expose] public section

/-! # The numerical conditions of `lem:scalar-walk-expansion` at one sequence

BALABAN_CORE.tex, l. 9815–9826. The number `c_w` meets the thresholds of the frames, of the holomorphy, and of the cone
conditions (`cw_facts`); the sums `Σ_z e^{-rd(x,z)}` at the rates of the two families are bounded by `c₁`
(`hsum_i`, `hsum_ii`), the second because `ε = log L/(RM) ≤ dsf0/8` once `RM ≥ 1024L log L` (`eps_le`); and the
constants of the transposed walk terms are bounded by the barred constants of `WalkAS7` (`hK_bound`, `hPos_of`,
`ZOf_le_Bwii`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  SFLocal

/-! ### The number `c_w` -/

/-- The number `c_w` from the thresholds `a_F`, `a_B` (frames), `a_H` (holomorphy) and `c_q` (cone conditions). -/
noncomputable def cwOf (L aF aB aH cq : ℝ) : ℝ :=
  min (1 / (1728 * L ^ 6)) (min (aF / (972 * L ^ 6)) (min (aB / (972 * L ^ 6)) (min (1 / 64)
    (min (aH / (36 * L ^ 2)) (cq / 2)))))

lemma mul_le_of_le_div' {p x a : ℝ} (hp : 0 < p) (h : x ≤ a / p) : p * x ≤ a := by
  rw [mul_comm]; exact (le_div_iff₀ hp).1 h

lemma cw_facts {L aF aB aH cq : ℝ} (hL : 1 ≤ L) (haF : 0 < aF) (haB : 0 < aB) (haH : 0 < aH) (hcq : 0 < cq) :
    let cw := cwOf L aF aB aH cq
    0 < cw ∧ 864 * L ^ 6 * (2 * cw) ≤ 1 ∧ 486 * L ^ 6 * (2 * cw) ≤ aF ∧ 486 * L ^ 6 * (2 * cw) ≤ aB ∧
      2 * cw ≤ 1 / 32 ∧ 18 * L ^ 2 * (2 * cw) ≤ aH ∧ 2 * cw ≤ cq ∧
      18 * L ^ 2 * (0 + 27 * L ^ 4 * (2 * cw)) ≤ 1 := by
  intro cw
  have hL0 : 0 < L := by linarith
  have h6 : 0 < L ^ 6 := by positivity
  have h2 : 0 < L ^ 2 := by positivity
  have c1 : cw ≤ 1 / (1728 * L ^ 6) := min_le_left _ _
  have c2 : cw ≤ aF / (972 * L ^ 6) := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : cw ≤ aB / (972 * L ^ 6) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : cw ≤ 1 / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c5 : cw ≤ aH / (36 * L ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have c6 : cw ≤ cq / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hpos : 0 < cw := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num)
    (lt_min (by positivity) (by positivity)))))
  have e1 := mul_le_of_le_div' (by positivity) c1
  have e2 := mul_le_of_le_div' (by positivity) c2
  have e3 := mul_le_of_le_div' (by positivity) c3
  have e5 := mul_le_of_le_div' (by positivity) c5
  refine ⟨hpos, by nlinarith, by nlinarith, by nlinarith, by linarith, by nlinarith, by linarith, ?_⟩
  have : 18 * L ^ 2 * (0 + 27 * L ^ 4 * (2 * cw)) = 486 * L ^ 6 * (2 * cw) := by ring
  rw [this]
  nlinarith

/-! ### The sums over the points of `𝐁` -/

variable (S : SeqDom)

lemma hsum_i (hRM : S.toContSeq.r1 (3 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (x : Bp S) :
    ∑ z : Bp S, Real.exp (-(3 / 8 * dsf0 S / 2 * S.dF x.1 z.1)) ≤ S.toContSeq.c1 (3 / 16) (dsf0 S) := by
  have e : ∀ z : Bp S, Real.exp (-(3 / 8 * dsf0 S / 2 * S.dF x.1 z.1)) =
      Real.exp (-(3 / 16 * dsf0 S * S.dF x.1 z.1)) := fun z => by congr 1; ring
  simp only [e]
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(3 / 16 * dsf0 S * S.dF x.1 z)))]
  exact S.summation_fine (by norm_num) (dsf0_pos S) hRM x.2

lemma eps_le (h : 1024 * (S.L : ℝ) * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ dsf0 S / 8 := by
  have hR := S.RMS_pos
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  rw [div_le_iff₀ hR]
  have e : dsf0 S / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) = ((S.R * S.L ^ S.mM : ℕ) : ℝ) / (1024 * S.L) := by
    unfold dsf0; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

lemma hsum_ii (hRM : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ dsf0 S / 8) (x : Bp S) :
    ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤
      S.toContSeq.c1 (3 / 8) (dsf0 S) := by
  refine le_trans (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
    (show 3 / 8 * dsf0 S ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 by linarith)
    (S.dF_nonneg x.1 z.1)))) ?_
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(3 / 8 * dsf0 S * S.dF x.1 z)))]
  exact S.summation_fine (by norm_num) (dsf0_pos S) hRM x.2

/-! ### The constants of the transposed walk terms -/

lemma PEb_nonneg (N : ℕ) (δ C1 : ℝ) {C2p : ℝ} (hC2 : 0 ≤ C2p) : 0 ≤ PEb S N δ C1 C2p := by
  unfold PEb
  have hm : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hC : 0 ≤ Csc S N := by unfold Csc; positivity
  have h1 : 0 ≤ (1000 * C2p + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 :=
    mul_nonneg (by positivity) (by positivity)
  have h2 : 0 ≤ (776 * max C1 3 * S.L + 3) * (S.L : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by positivity) h2) (mul_nonneg (by positivity) h1)))

lemma alphaW_nonneg {cw : ℝ} (hcw : 0 ≤ cw) : 0 ≤ alphaW S cw := by unfold alphaW; positivity

lemma hK_bound (N : ℕ) {cw β C₁ C₂ : ℝ} (hcw : 0 ≤ cw) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₂ : 0 ≤ C₂) :
    (1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hq := Qc_nonneg S N (δ := dsf0 S) hβ0 hβ1
  have hp := PEb_nonneg S N (dsf0 S) C₁ hC₂
  have ha := alphaW_nonneg S hcw
  have hk := Km1_le S C₁
  have hk0 := Km1_nonneg S C₁
  have h1 : (0 : ℝ) ≤ 1 + 12 * S.L * alphaW S cw := by positivity
  rw [PE_eq]
  have e : (1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * (PEb S N (dsf0 S) C₁ C₂ / (S.L : ℝ) ^ S.mM)) =
      (1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
        Qc S N (dsf0 S) β * PEb S N (dsf0 S) C₁ C₂) / (S.L : ℝ) ^ S.mM := by ring
  rw [e]
  refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hM.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hq) hp) h1

lemma XOf_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ XOf S N cw β C₁ C₂ := by
  unfold XOf
  have hB := le_max_left 0 (bSEb S N (dsf0 S) C₁ C₂)
  have hK := le_max_left 0 ((1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1b S C₁ + 1) *
    Qc S N (dsf0 S) β * PEb S N (dsf0 S) C₁ C₂))
  have hJ := le_max_left 0 (Real.sqrt N * Cuw1b S N (dsf0 S) (alphaW S cw) C₁)
  have hc := c1_nonnegS S (3 / 8) (dsf0 S)
  unfold BbOf KbOf JOf
  have hE := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  exact mul_nonneg (add_nonneg hB (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hK hE)
    (mul_nonneg (by norm_num) hB)))) (mul_nonneg (mul_nonneg hc hJ) (Nat.cast_nonneg _))

lemma ZOf_nonneg (N : ℕ) (cw β C₁ : ℝ) : 0 ≤ ZOf S N cw β C₁ := by
  unfold ZOf
  have hJ := le_max_left 0 (Real.sqrt N * Cuw1b S N (dsf0 S) (alphaW S cw) C₁)
  have hK := le_max_left 0 (terminalB S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1)
  unfold JOf KtOf
  have hE := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  have h1 := mul_nonneg (mul_nonneg hJ (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)) hE
  have h2 := mul_nonneg (mul_nonneg hK (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)) hE
  exact add_nonneg h1 (mul_nonneg (by positivity) (add_nonneg h2 (mul_nonneg (by norm_num) h1)))

lemma BwiiOf_nonneg (N : ℕ) (cw β C₁ C₂ : ℝ) : 0 ≤ BwiiOf S N cw β C₁ C₂ :=
  add_nonneg (div_nonneg (XOf_nonneg S N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le) (ZOf_nonneg S N cw β C₁)

lemma ZOf_le_Bwii (N : ℕ) (cw β C₁ C₂ : ℝ) : ZOf S N cw β C₁ ≤ BwiiOf S N cw β C₁ C₂ := by
  unfold BwiiOf
  have := div_nonneg (XOf_nonneg S N cw β C₁ C₂) (CwOf_pos S N C₁ C₂).le
  linarith

lemma hPos_of (N : ℕ) (cw β C₁ C₂ : ℝ) :
    (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) *
      (S.toContSeq.c1 (3 / 8) (dsf0 S) * JOf S N cw C₁ * S.L) ≤
      BwiiOf S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) := by
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hC := CwOf_pos S N C₁ C₂
  have hZ := ZOf_nonneg S N cw β C₁
  have e1 : (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
      Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) *
      (S.toContSeq.c1 (3 / 8) (dsf0 S) * JOf S N cw C₁ * S.L) = XOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := by
    unfold XOf; field_simp
  have e2 : BwiiOf S N cw β C₁ C₂ * (CwOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM) =
      (XOf S N cw β C₁ C₂ + ZOf S N cw β C₁ * CwOf S N C₁ C₂) / (S.L : ℝ) ^ S.mM := by
    unfold BwiiOf; field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by nlinarith) hM.le

lemma absCw_c1_le_CwOf (N : ℕ) (C₁ C₂ : ℝ) :
    |Cw S N (dsf0 S) 1 C₁ C₂| * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤ CwOf S N C₁ C₂ := by
  have h1 := c1_nonnegS S (7 / 16) (dsf0 S)
  have h2 := c1_nonnegS S (3 / 8) (dsf0 S)
  have ha0 := abs_nonneg (Cw S N (dsf0 S) 1 C₁ C₂)
  have hb0 := abs_nonneg (bSEb S N (dsf0 S) C₁ C₂)
  unfold CwOf
  nlinarith [mul_nonneg ha0 (add_nonneg h1 h2), mul_nonneg hb0 h2]

end CoreLean.WalkFamilies
