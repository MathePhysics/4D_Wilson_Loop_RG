module

public import CoreLean.RetainedDivergenceFixedQuadratic
public import CoreLean.WalkBlockInvSum
public import CoreLean.RetainedPairDiscTransport

@[expose] public section

/-! Common radii, block summation and local curvature for the fixed points. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S T : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The actual source coefficient is nonnegative under the quantitative
parameters of the retained chart. -/
theorem retainedDivergence_fixed_coefficient_nonneg (L N : ℕ)
    {δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum : ℝ}
    (hBg : 0 ≤ Bg) (hBd : 0 ≤ Bd) (hCQ : 0 ≤ CQ) (hr₃ : 0 < r₃)
    (hC₂ : 0 ≤ C₂) (hCQ₁ : 0 ≤ C_Q) (hCQ₂ : 0 ≤ C_Q')
    (hε : 0 ≤ ε) (ha' : 0 ≤ a') (hCsum : 0 ≤ Csum) :
    0 ≤ retainedDivergenceFixedQuadraticCoefficient L N δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum := by
  unfold retainedDivergenceFixedQuadraticCoefficient
  positivity

/-- Choose the common gradient radius before the particular configuration. -/
theorem retainedDivergence_fixed_gradient_radius {L ε₀ a₃ κ B r r₃ BT K₁ : ℝ}
    (hL : 0 < L) (hε₀ : 0 < ε₀) (ha₃ : 0 < a₃) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hr : 0 < r) (hr₃ : 0 < r₃) (hBT : 0 ≤ BT) (hK₁ : 0 ≤ K₁) :
    ∃ a' > 0, a' < a₃ ∧ κ * B * a' ≤ 1 ∧
      3 * a' ≤ ε₀ / (2 * L) ∧ L * (3 * a') < r ∧ L * (3 * a') ≤ r₃ / 2 ∧
      BT * K₁ * (3 * a') ≤ 1 / 2 := by
  let b := min (ε₀ / (6 * L)) (min (r / (6 * L)) (r₃ / (6 * L)))
  let a := min (a₃ / 2) (min (1 / (κ * B + 1)) (min b (1 / (6 * (BT * K₁ + 1)))))
  have hb : 0 < b := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (lt_min hb (by positivity)))
  have hmin := min_le_right (a₃ / 2) (min (1 / (κ * B + 1)) (min b (1 / (6 * (BT * K₁ + 1)))))
  have hκa : a ≤ 1 / (κ * B + 1) := hmin.trans (min_le_left _ _)
  have hba : a ≤ b := (hmin.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hBTa : a ≤ 1 / (6 * (BT * K₁ + 1)) := (hmin.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεa : 6 * L * a ≤ ε₀ := by
    have h := (le_div_iff₀ (by positivity : 0 < 6 * L)).1 (hba.trans (min_le_left _ _))
    simpa only [mul_comm] using h
  have hra : a * (6 * L) ≤ r :=
    (le_div_iff₀ (by positivity : 0 < 6 * L)).1 ((hba.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hr₃a : a * (6 * L) ≤ r₃ :=
    (le_div_iff₀ (by positivity : 0 < 6 * L)).1 ((hba.trans (min_le_right _ _)).trans (min_le_right _ _))
  refine ⟨a,ha,(min_le_left _ _).trans_lt (by linarith),?_,?_,?_,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < κ * B + 1)).1 hκa
    nlinarith only [h,ha.le]
  · apply (le_div_iff₀ (by positivity : 0 < 2 * L)).2
    nlinarith only [hεa]
  · nlinarith only [hra,hr]
  · nlinarith only [hr₃a]
  · have h := (le_div_iff₀ (by positivity : 0 < 6 * (BT * K₁ + 1))).1 hBTa
    nlinarith only [h,ha.le]

/-- Choose the contraction radius and a common reconstruction constant
after all analytic source coefficients have been fixed. -/
theorem retainedDivergence_fixed_solution_radius {a' Bd C₄ C_F κ B : ℝ}
    (ha' : 0 < a') (hBd : 0 ≤ Bd) (hC₄ : 0 ≤ C₄) (hCF : 0 ≤ C_F)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) :
    ∃ a₄ C₆ : ℝ, 0 < a₄ ∧ a₄ ≤ 1 ∧ 4 * a₄ ≤ a' ∧ 1 ≤ C₆ ∧
      16 * (Bd * C₄) * a₄ ≤ 1 ∧ 4 * C_F ≤ C₆ ∧
      let C := Bd * C₄
      let C_R := C_F + 2 * C * (2 * a₄ * (C_F + C) + 1)
      let C_H := (1 + 4 * κ * B * a₄) * (C_R + (C_R * a₄ + 1) * B)
      C_R ≤ C₆ ∧ C_H ≤ C₆ := by
  let C := Bd * C₄
  have hC : 0 ≤ C := mul_nonneg hBd hC₄
  let a := min (a' / 4) (min 1 (1 / (16 * C + 1)))
  have ha : 0 < a := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  let CR := C_F + 2 * C * (2 * a * (C_F + C) + 1)
  let CH := (1 + 4 * κ * B * a) * (CR + (CR * a + 1) * B)
  let C₆ := max 1 (max (4 * C_F) (max CR CH))
  refine ⟨a,C₆,ha,(min_le_right _ _).trans (min_le_left _ _),?_,le_max_left _ _,?_,?_,?_,?_⟩
  · have hm : a ≤ a' / 4 := min_le_left _ _
    linarith only [hm]
  · have hm : a ≤ 1 / (16 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 16 * C + 1)).1 hm
    change 16 * C * a ≤ 1
    nlinarith only [h,ha.le]
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The chart separation suffices for the transpose summation at θ/2. -/
theorem retainedDivergence_fixed_block_sum (S T : SeqDom) (hSL : S.L = T.L)
    {r : ℝ} (hr : 0 < r) (hSep : S.toContSeq.r1 (1 / 2) r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : Bp S) :
    (∑ y : Bp S, Real.exp (-(r * dB S y c))) ≤ T.toContSeq.c1 1 r := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  have hLog := Real.log_nonneg hL
  have hDom : S.toContSeq.r1 1 r ≤ S.toContSeq.r1 (1 / 2) r := by
    apply max_le_max_left
    apply div_le_div_of_nonneg_left
    · change 0 ≤ 16 * Real.log (S.L : ℝ) + 4
      positivity
    · positivity
    · rw [one_mul]
      exact mul_le_of_le_one_left hr.le (by norm_num)
  have h := sum_dB_le S hr (hDom.trans hSep) c
  have hC : S.toContSeq.c1 1 r = T.toContSeq.c1 1 r := by
    simp only [Summation.ContSeq.c1,show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl,hSL]
  rw [← hC]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h
  rw [show dB S y c = dB S c y from S.dF_comm y.val c.val]

/-- The moved field has the quantitative plaquette coefficient required
for the regional cubic gradient, and the same factor-two bond transport. -/
theorem retainedDivergence_fixed_local_data (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) {α εp ε : ℝ}
    (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α) (hεp : 0 ≤ εp)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hRM : S.L ≤ S.R * S.L^S.mM)
    (hSmall : 32 * (S.L : ℝ) * α ≤ 1)
    (hε : Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α ≤ ε) (hε₁ : ε ≤ 1 / 512)
    (hX : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hP : ∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (εp * (a0 S / sp S.L S.k j)^2)) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    (∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
    (∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2)) := by
  intro V
  let W := S.ef ⁻¹' ΩD
  let Xp := (aC S)⁻¹ • truncD S W X
  obtain ⟨hRegp,_,_,hMove⟩ := retained_pair_disc_truncation hG W U hU X hα hWide hReg hX
  have hRel : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S Xp 1) α := by
    simpa only [retainedPairDiscRelative,one_smul] using hRegp
  have hMove' : retainedPairDiscField S U Xp 1 = V := by
    simpa only [one_smul] using hMove 1
  have hTransport := retained_pair_disc_bond_transport U hU Xp 1 hRM hSmall hRel
  rw [hMove'] at hTransport
  refine ⟨hTransport,?_⟩
  have hεp' : Real.sqrt N * εp ≤ 1 / 512 := by
    nlinarith only [hε,hε₁,mul_nonneg (sq_nonneg (S.L : ℝ)) hα]
  have hα' : (S.L : ℝ)^2 * α ≤ 1 / 512 := by
    nlinarith only [hε,hε₁,mul_nonneg (Real.sqrt_nonneg N) hεp]
  intro j hj i i' x hii hx
  have h := (retained_pair_disc_plaquettes_on U hU Xp 1 (nearD S W) hα hεp hRel hP hεp' hα' j hj).1
  rw [hMove'] at h
  exact (h i i' x hii hx).trans (mul_le_mul_of_nonneg_right (by nlinarith only [hε]) (sq_nonneg _))

end

end CoreLean.WalkLocal
