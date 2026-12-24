module

public import CoreLean.WalkAS2

@[expose] public section

/-! # The constants `C_w`, `B_w`, `B''_w` of `lem:scalar-walk-expansion`

BALABAN_CORE.tex, l. 9815–9826. The constants of the statement are formed from the constants of the walk bounds with
the factors `L^{-m_M}` removed (`WalkAS2`), so they depend on the sequence only through `L` (`*Of_congr`) and may be
chosen at a reference sequence with the same `L`:
* `C_w` bounds `C_w(α')c₁(a, dsf0)` for `α' ≤ 1` and `a ∈ {7/16, 3/8, 3/16}` and `bSE·L^{m_M}·c₁(3/8, dsf0)`;
* `B_w` bounds the constant of the first factor (`ffConst`);
* `B''_w` bounds the constants of the transposed walk terms of positive length, divided by `C_w`, and of length `0`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  SFLocal

variable {S S' : SeqDom}

/-- The strength `α' = 18L²·27L⁴·2c_w` of the frames. -/
noncomputable def alphaW (S : SeqDom) (cw : ℝ) : ℝ := 18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (2 * cw))

/-- `C_w` of the statement. -/
noncomputable def CwOf (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  |Cw S N (dsf0 S) 1 C₁ C₂| * (S.toContSeq.c1 (7 / 16) (dsf0 S) + S.toContSeq.c1 (3 / 8) (dsf0 S) +
    S.toContSeq.c1 (3 / 16) (dsf0 S)) + |bSEb S N (dsf0 S) C₁ C₂| * S.toContSeq.c1 (3 / 8) (dsf0 S) + 1

/-- `B_w` of the statement. -/
noncomputable def BwOf (S : SeqDom) (N : ℕ) (cw C₁ B₁ : ℝ) : ℝ := max 0 (ffConstB S N (alphaW S cw) C₁ B₁)

/-- `bSE·L^{m_M}`, made nonnegative. -/
noncomputable def BbOf (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) : ℝ := max 0 (bSEb S N (dsf0 S) C₁ C₂)

/-- The constant `K·L^{m_M}` of the output factor of a transposed walk term. -/
noncomputable def KbOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  max 0 ((1 + 12 * S.L * alphaW S cw) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1b S C₁ + 1) *
    Qc S N (dsf0 S) β * PEb S N (dsf0 S) C₁ C₂))

/-- The constant `J` of the input factor of a transposed walk term. -/
noncomputable def JOf (S : SeqDom) (N : ℕ) (cw C₁ : ℝ) : ℝ :=
  max 0 (Real.sqrt N * Cuw1b S N (dsf0 S) (alphaW S cw) C₁)

/-- The constant `K_t` of the transposed walk term of length `0`. -/
noncomputable def KtOf (S : SeqDom) (N : ℕ) (cw β C₁ : ℝ) : ℝ :=
  max 0 (terminalB S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1)

/-- The constant of the transposed walk terms of positive length, times `L^{m_M}`. -/
noncomputable def XOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  (BbOf S N C₁ C₂ + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
    257 * BbOf S N C₁ C₂)) * (S.toContSeq.c1 (3 / 8) (dsf0 S) * JOf S N cw C₁ * S.L)

/-- The constant of the transposed walk term of length `0`. -/
noncomputable def ZOf (S : SeqDom) (N : ℕ) (cw β C₁ : ℝ) : ℝ :=
  JOf S N cw C₁ * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
    (KtOf S N cw β C₁ * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
      257 * (JOf S N cw C₁ * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))

/-- `B''_w` of the statement. -/
noncomputable def BwiiOf (S : SeqDom) (N : ℕ) (cw β C₁ C₂ : ℝ) : ℝ :=
  XOf S N cw β C₁ C₂ / CwOf S N C₁ C₂ + ZOf S N cw β C₁

/-! ### Congruence in `L` -/

lemma alphaW_congr (h : S.L = S'.L) (cw : ℝ) : alphaW S cw = alphaW S' cw := by unfold alphaW; rw [h]

lemma CwOf_congr (h : S.L = S'.L) (N : ℕ) (C₁ C₂ : ℝ) : CwOf S N C₁ C₂ = CwOf S' N C₁ C₂ := by
  unfold CwOf; simp only [dsf0_congr h, CoreLean.SFBounds.c1_congr h, Cw_congr h, bSEb_congr h]

lemma BwOf_congr (h : S.L = S'.L) (N : ℕ) (cw C₁ B₁ : ℝ) : BwOf S N cw C₁ B₁ = BwOf S' N cw C₁ B₁ := by
  unfold BwOf; rw [alphaW_congr h, ffConstB_congr h]

lemma BbOf_congr (h : S.L = S'.L) (N : ℕ) (C₁ C₂ : ℝ) : BbOf S N C₁ C₂ = BbOf S' N C₁ C₂ := by
  unfold BbOf; rw [dsf0_congr h, bSEb_congr h]

lemma KbOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) : KbOf S N cw β C₁ C₂ = KbOf S' N cw β C₁ C₂ := by
  unfold KbOf; rw [alphaW_congr h, dsf0_congr h, Km1b_congr h, Qc_congr h, PEb_congr h, h]

lemma JOf_congr (h : S.L = S'.L) (N : ℕ) (cw C₁ : ℝ) : JOf S N cw C₁ = JOf S' N cw C₁ := by
  unfold JOf; rw [alphaW_congr h, dsf0_congr h, Cuw1b_congr h]

lemma KtOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ : ℝ) : KtOf S N cw β C₁ = KtOf S' N cw β C₁ := by
  unfold KtOf; rw [alphaW_congr h, dsf0_congr h, terminalB_congr h, h]

lemma XOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) : XOf S N cw β C₁ C₂ = XOf S' N cw β C₁ C₂ := by
  unfold XOf; rw [BbOf_congr h, KbOf_congr h, JOf_congr h, dsf0_congr h, CoreLean.SFBounds.c1_congr h, h]

lemma ZOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ : ℝ) : ZOf S N cw β C₁ = ZOf S' N cw β C₁ := by
  unfold ZOf; rw [JOf_congr h, KtOf_congr h, dsf0_congr h, h]

lemma BwiiOf_congr (h : S.L = S'.L) (N : ℕ) (cw β C₁ C₂ : ℝ) :
    BwiiOf S N cw β C₁ C₂ = BwiiOf S' N cw β C₁ C₂ := by
  unfold BwiiOf; rw [XOf_congr h, CwOf_congr h, ZOf_congr h]

/-! ### Properties at one sequence -/

lemma c1_nonnegS (S : SeqDom) (a δ : ℝ) : 0 ≤ S.toContSeq.c1 a δ := by
  unfold Summation.ContSeq.c1; positivity

lemma CwOf_pos (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) : 0 < CwOf S N C₁ C₂ := by
  unfold CwOf
  have := c1_nonnegS S (7 / 16) (dsf0 S)
  have := c1_nonnegS S (3 / 8) (dsf0 S)
  have := c1_nonnegS S (3 / 16) (dsf0 S)
  positivity

lemma Cw_c1_le_CwOf (S : SeqDom) (N : ℕ) {α C₁ C₂ : ℝ} (hα : α ≤ 1) (hC₂ : 0 ≤ C₂) {a : ℝ}
    (ha : a = 7 / 16 ∨ a = 3 / 8 ∨ a = 3 / 16) :
    Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 a (dsf0 S) ≤ CwOf S N C₁ C₂ := by
  have h1 := c1_nonnegS S (7 / 16) (dsf0 S)
  have h2 := c1_nonnegS S (3 / 8) (dsf0 S)
  have h3 := c1_nonnegS S (3 / 16) (dsf0 S)
  have hm : Cw S N (dsf0 S) α C₁ C₂ ≤ |Cw S N (dsf0 S) 1 C₁ C₂| := (Cw_mono S hα C₁ C₂ hC₂).trans (le_abs_self _)
  have ha0 := abs_nonneg (Cw S N (dsf0 S) 1 C₁ C₂)
  have hb0 := abs_nonneg (bSEb S N (dsf0 S) C₁ C₂)
  have hca : S.toContSeq.c1 a (dsf0 S) ≤ S.toContSeq.c1 (7 / 16) (dsf0 S) + S.toContSeq.c1 (3 / 8) (dsf0 S) +
      S.toContSeq.c1 (3 / 16) (dsf0 S) := by
    rcases ha with rfl | rfl | rfl <;> linarith
  have hc0 := c1_nonnegS S a (dsf0 S)
  unfold CwOf
  nlinarith [mul_le_mul_of_nonneg_right hm hc0, mul_le_mul_of_nonneg_left hca ha0, mul_nonneg hb0 h2]

lemma bSEb_c1_le_CwOf (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) :
    bSEb S N (dsf0 S) C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ CwOf S N C₁ C₂ := by
  have h1 := c1_nonnegS S (7 / 16) (dsf0 S)
  have h2 := c1_nonnegS S (3 / 8) (dsf0 S)
  have h3 := c1_nonnegS S (3 / 16) (dsf0 S)
  have ha0 := abs_nonneg (Cw S N (dsf0 S) 1 C₁ C₂)
  have hb := mul_le_mul_of_nonneg_right (le_abs_self (bSEb S N (dsf0 S) C₁ C₂)) h2
  unfold CwOf
  nlinarith [mul_nonneg ha0 (add_nonneg (add_nonneg h1 h2) h3)]

lemma BbOf_c1_le_CwOf (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) :
    BbOf S N C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ CwOf S N C₁ C₂ := by
  unfold BbOf
  rcases le_total 0 (bSEb S N (dsf0 S) C₁ C₂) with h | h
  · rw [max_eq_right h]; exact bSEb_c1_le_CwOf S N C₁ C₂
  · rw [max_eq_left h, zero_mul]; exact (CwOf_pos S N C₁ C₂).le

end CoreLean.WalkFamilies
