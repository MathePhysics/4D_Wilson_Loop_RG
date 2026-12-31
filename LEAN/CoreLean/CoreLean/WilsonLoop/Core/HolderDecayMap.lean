module

public import CoreLean.WilsonLoop.Core.HolderDecay
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary
public import CoreLean.SFGeometry

/-!
# The difference of the two comparison rows on an interior ball

Core, `lem:two-moves-comparison` and `eq:comparison`.
Move the centre of the row estimate by at most the diameter of the
interior ball and the distances to the two determining points.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths Lattices AverageHolo WalkFamilies SequenceIndex
  RetainedVariational GaugeGroup WalkLocal

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}
variable {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {V : GField G S.size}

namespace IsComparisonMap

variable {W : Finset (Site S.size)} {δ C C' s : ℝ}
  {F : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
  {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
  {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
    Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- All four terms of `eq:comparison`, and the quotient of the gauges,
for the difference of the rows in `lem:two-moves-comparison`. -/
theorem hasComparisonBounds_sub (h : IsComparisonMap D W V δ C C' s F H w)
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
    HasComparisonBounds D V δ (4 * C) (C' / 4) (b₂ - b₁) (H b₂ - H b₁)
      (fun x ↦ w b₂ x * (w b₁ x)⁻¹) := by
  refine ⟨fun y ↦ ?_, fun y ↦ (h.gauge_sub_le b₁ hb₁ b₂ hb₂ y).trans_eq (by ring)⟩
  rw [mul_assoc (4 : ℝ)]
  let M := C * retainedComparisonMoment D.toSeqDom δ Finset.univ (b₂ - b₁)
    (blockPoint (y.cast D.size_eq_N0))
  have h₁ := fun μ ν ↦ h.sub_le b₁ hb₁ b₂ hb₂ μ ν y
  have h₂ := fun μ ↦ h.sub_second_le b₁ hb₁ b₂ hb₂ μ y
  have ha : 0 < D.spacingAt y := D.spacingAt_pos _
  have hm : 0 ≤ M := (add_nonneg (mul_nonneg ha.le (norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans (h₁ 0 0)
  have aux {ι : Type} [Fintype ι] (f : ι → Matrix (Fin N) (Fin N) ℂ)
      {a : ℝ} (ha : 0 < a) (hf : ∀ i, a * ‖f i‖ ≤ M) : a * ‖f‖ ≤ M :=
    (le_div_iff₀' ha).1 ((pi_norm_le_iff_of_nonneg (div_nonneg hm ha.le)).2
      fun i ↦ (le_div_iff₀' ha).2 (hf i))
  change _ ≤ 4 * M
  rw [show 4 * M = M + M + (M + M) by ring]
  refine add_le_add (add_le_add (aux _ ha ?_) (aux _ (pow_pos ha 2) ?_))
    (add_le_add (aux _ (pow_pos ha 3) ?_) (aux _ (pow_pos ha 3) ?_))
  · exact fun μ ↦ (le_add_of_nonneg_right (by positivity)).trans (h₁ μ 0)
  · exact fun i ↦ (le_add_of_nonneg_left (mul_nonneg ha.le (norm_nonneg _))).trans (h₁ i.2 i.1)
  · exact fun μ ↦ (le_add_of_nonneg_right (mul_nonneg (pow_pos ha 3).le
      (norm_nonneg _))).trans (h₂ μ)
  · exact fun μ ↦ (le_add_of_nonneg_left (mul_nonneg (pow_pos ha 3).le
      (norm_nonneg _))).trans (h₂ μ)

private theorem holderBallDist {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {c : ℕ} (hRM : (c + 1) * S.L ≤ R * S.L ^ e) {x y : Site S.size}
    (hxy : dinf x y ≤ c * S.L ^ D.toDomSeq.sc x) : D.siteDist x y ≤ 4 * c * S.L := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h := D.toSeqDom.dF_le_near (c := c + 1) (by exact_mod_cast hRM) (x.cast D.size_eq_N0)
    (y.cast D.size_eq_N0) (by
      rw [D.sc_toSeqDom_cast, dinf_cast]
      have h₁ : (dinf x y : ℝ) ≤ c * (S.L : ℝ) ^ D.toDomSeq.sc x := by exact_mod_cast hxy
      have h₂ : (0 : ℝ) < (S.L : ℝ) ^ D.toDomSeq.sc x := by positivity
      have h₃ : (D.toSeqDom.L : ℝ) = S.L := rfl
      rw [h₃]
      exact h₁.trans_lt (by linarith))
  rw [D.sc_toSeqDom_cast, show (D.toSeqDom.L : ℝ) = S.L from rfl] at h
  refine h.trans ?_
  have h₁ := D.toSeqDom.d1_le_four_dinf (x.cast D.size_eq_N0) (y.cast D.size_eq_N0)
  rw [dinf_cast] at h₁
  let j := D.toDomSeq.sc x
  have h₂ : (d1 (x.cast D.size_eq_N0) (y.cast D.size_eq_N0) : ℝ) ≤ 4 * (c * (S.L : ℝ) ^ j) := by
    exact_mod_cast h₁.trans (Nat.mul_le_mul_left 4 hxy)
  have h₃ : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL₁ (by omega)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 4 * (c * (S.L : ℝ) ^ j) := h₂
    _ ≤ 4 * (c * (S.L * (S.L : ℝ) ^ (j - 1))) := by gcongr
    _ = _ := by ring

/-- The comparison on the common sequence in `prop:third-configuration`.
The row growth at `x` controls even the sites of the interior ball
outside the support of the comparison. -/
theorem hasRelativeDecay (hmap : IsComparisonMap D W V δ C C' s F H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hfive : 5 * S.L ≤ R * S.L ^ e)
    (hr₁ : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hsmall : C' * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * s) ≤ 1 / 4)
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    {κ : Site S.size → ℝ} (hκ : ∀ x ∈ W, 0 ≤ κ x)
    (hrows : ∀ x ∈ W, D.RowGrowthLE (b₂ - b₁) (δ / 2) (κ x) (SmallFieldBlocks.bc D.toDomSeq x))
    {V₂ : Config N S.size} (heq : EqOnBondsIn W V₂ (F b₁))
    (hg : ∀ x, 16 * S.L ^ D.toDomSeq.sc x ≤ S.size ∧
      (2 ≤ D.toDomSeq.sc x → HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))) :
    D.HasRelativeDecay G W V₂ (DomainSeq.relativeForm S W (H b₁) (H b₂) (w b₁))
      (8 * C * summationC1 S.L (1 / 2) (δ / 2) * s)
      (fun x ↦ 4 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
        (κ x * Real.exp (δ / 2 * (16 * S.L + 4)))))) := by
  have hRM : S.L ≤ R * S.L ^ e := by omega
  have hs := (norm_nonneg _).trans hb₁.2
  have hgrow {b} (h : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) (x) :
      D.RowGrowthLE b (δ / 2) s (SmallFieldBlocks.bc D.toDomSeq x) := fun c ↦
    ((norm_le_pi_norm b c).trans h.2).trans (le_mul_of_one_le_right hs
      (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))
  have h₁ := hmap.isMove _ hb₁
  refine ⟨V, H b₁, H b₂, w b₁, rfl, heq.trans ?_, fun y _ ↦ ?_, fun y ↦ ?_, ?_, hg⟩
  · intro b hb
    simpa only [Config.gauge, moveC, expMul, Pi.smul_apply, mul_smul] using h₁.eq_gauge_moveC b hb
  · exact (h₁.norm_gauge_sub_one_le_of_rowGrowthLE hδ hC hC' hRM hr₁ hs
      (hgrow hb₁ y)).trans hsmall
  · exact h₁.size_le_of_rowGrowthLE hδ hC hRM hr₁ hs (hgrow hb₁ y)
  · intro x hx y hy
    have hn := hκ x hx
    have hbound {p : ℝ} (hp : 0 ≤ p)
        (hr : D.RowGrowthLE (b₂ - b₁) (δ / 2) p (SmallFieldBlocks.bc D.toDomSeq y)) :=
      (hmap.hasComparisonBounds_sub hb₁ hb₂).size_le_of_rowGrowthLE hδ (by positivity)
        hRM hr₁ hp hr
    refine le_min ?_ ?_
    · refine (hbound (p := 2 * s) (by positivity) ?_).trans_eq (by ring)
      intro a
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (hgrow hb₂ y a)
        (hgrow hb₁ y a)).trans_eq (by ring))
    refine (hbound (p := κ x * Real.exp (δ / 2 * (16 * S.L + 4))) (by positivity) ?_).trans_eq
      (by ring)
    have hxy : D.siteDist x y ≤ 16 * S.L := by
      simpa only [Nat.cast_ofNat, show (4 : ℝ) * 4 = 16 by norm_num] using
        holderBallDist D (c := 4) hfive ((dinf_comm x y).trans_le hy)
    intro a
    let p := SmallFieldBlocks.bc D.toDomSeq x
    let q := SmallFieldBlocks.bc D.toDomSeq y
    let z := (S.cells a.scale a.2.1).centre (D.lbondSite a)
    have hx' : D.siteDist p x ≤ 2 := by rw [D.siteDist_comm]; exact D.siteDist_bc_le x
    have hz : D.siteDist p z ≤ 16 * S.L + 4 + D.siteDist q z := by
      linarith only [hx', hxy, D.siteDist_bc_le y, D.siteDist_triangle p x z,
        D.siteDist_triangle x y z, D.siteDist_triangle y q z]
    refine (hrows x hx a).trans ?_
    rw [mul_assoc (κ x), ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz (half_pos hδ).le)) hn

end IsComparisonMap

end CoreLean.WilsonLoop

end
