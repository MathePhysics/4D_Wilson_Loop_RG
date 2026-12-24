module

public import CoreLean.RetainedLandauBoxSequence

@[expose] public section

/-! The auxiliary sequence with enough room for the fine current stencil. -/

namespace CoreLean.RetainedGauge

open Set Lattices SequenceAverages WalkLocal

noncomputable section

local notation "FineN" => SequenceAverages.N0

theorem boxGridSpacing_eq_fine (L k m₁ n : ℕ) :
    boxGridSpacing L k m₁ n = ((L ^ (m₁ + n) : ℕ) : ℝ) * eta L k := by
  unfold boxGridSpacing sp
  rw [pow_add]
  push_cast
  ring

/-- The box fits in the auxiliary sequence, and its first positive
domain and neighbours lift into the enlarged rectangle. -/
def RetainedBoxAuxiliaryAt (L m₁ R₁ R p : ℕ) (B : CoverGridBox) (k j : ℕ) (S : SeqDom) : Prop :=
    let width := L ^ (m₁ + j)
    let margin := R₁ * width
    let active := j - p
    S.L = L ∧ S.k = k ∧ S.mM = m₁ ∧ S.R = R ∧
      10 * S.L ^ S.mM < S.L ^ S.mT ∧
      (∀ μ, B.fineLengths width (margin + 1) μ < FineN S) ∧
      Set.InjOn (reduceCover (FineN S)) (B.fineSites width (margin + 1)) ∧
      (∀ x ∈ B.fineSites width 0, S.ef (reduceCover (FineN S) x) ∈ S.Ω active) ∧
      (∀ y z : Site (FineN S), S.ef y ∈ S.Ω 1 → Blocks.dinf z y ≤ 1 →
        ∃ x ∈ B.fineSites width margin, reduceCover (FineN S) x = z) ∧
      (∀ n, active < n → S.Ω n = ∅) ∧ sp L k j ≤ (L : ℝ) ^ p * sp L k active

/-- An auxiliary sequence can be chosen with the prescribed depth. -/
def RetainedBoxAuxiliaryAtDepth (L m₁ R₁ R p : ℕ) : Prop :=
  ∀ (B : CoverGridBox) (k j : ℕ), j ≤ k → ∃ S : SeqDom, RetainedBoxAuxiliaryAt L m₁ R₁ R p B k j S

/-- Half the enlargement remains available around the first positive domain. -/
def RetainedBoxAuxiliaryRoom (L m₁ R₁ : ℕ) (B : CoverGridBox) (j : ℕ) (S : SeqDom) : Prop :=
  let width := L ^ (m₁ + j)
  let margin := R₁ * width
  ∀ y z : Site (FineN S), S.ef y ∈ S.Ω 1 → (Blocks.dinf z y : ℝ) ≤ (margin : ℝ) / 2 →
    ∃ x ∈ B.fineSites width margin, reduceCover (FineN S) x = z

theorem retained_box_auxiliary_at_depth_above (L m₁ R₁ R p mMin : ℕ) (hL : 3 ≤ L) (hOdd : Odd L)
    (hMargin : 2 ≤ R₁ * L ^ m₁) (hR : 1 ≤ R)
    (hp : ∀ k m₁ j : ℕ,
      sp L k j ≤ (L : ℝ) ^ p * sp L k (j - p) ∧
      (1 ≤ j - p → ∀ n, boxCoverRadius L k m₁ R (j - p) n ≤
        (R₁ : ℝ) * boxGridSpacing L k m₁ j / 2)) :
    ∀ (B : CoverGridBox) (k j : ℕ), j ≤ k →
      ∃ S : SeqDom, mMin ≤ S.mT ∧ RetainedBoxAuxiliaryAt L m₁ R₁ R p B k j S ∧
        RetainedBoxAuxiliaryRoom L m₁ R₁ B j S := by
  have hLpos : 0 < L := by omega
  intro B k j hj
  let width := L ^ (m₁ + j)
  let margin := R₁ * width
  let active := j - p
  obtain ⟨mT, hMin, hmT, hm₁, hLarge, hLengths⟩ :=
    exists_box_auxiliary_period_above L m₁ k mMin hL B width (margin + 1)
  have ha : active ≤ k := Nat.le_trans (Nat.sub_le _ _) hj
  let r := boxCoverRadius L k m₁ R active
  let S₀ := boxCoverSequence L k mT m₁ R active hL hOdd hmT hm₁ hR ha ∅ r
    (fun n _ _ => boxCoverRadius_gap L k m₁ R active n hL)
  let E := (fun x : CoverSite => S₀.ef (reduceCover (FineN S₀) x)) '' B.fineSites width 0
  let S := boxCoverSequence L k mT m₁ R active hL hOdd hmT hm₁ hR ha E r
    (fun n _ _ => boxCoverRadius_gap L k m₁ R active n hL)
  have hLengths' (μ) : B.fineLengths width (margin + 1) μ < FineN S := by
    rw [N0_eq S]
    exact hLengths μ
  have hAll : RetainedBoxAuxiliaryRoom L m₁ R₁ B j S := by
    intro y z hy hz
    change S.ef y ∈ boxCoverDomains L k mT m₁ active E r 1 at hy
    have hActive : 1 ≤ active := by
      by_contra h
      have H : S.ef y ∈ (∅ : Set (Tor (ellT L mT))) := by
        simpa only [boxCoverDomains, Nat.one_ne_zero, ite_false, ite_eq_right h] using hy
      exact Set.notMem_empty _ H
    simp only [boxCoverDomains, Nat.one_ne_zero, ite_false, ite_eq_left hActive] at hy
    obtain ⟨v, hv, hyv⟩ := cellUnion_subset _ _ hy
    obtain ⟨x, hx, rfl⟩ := hv
    change dist (S.ef y) (S.ef (reduceCover (FineN S) x)) ≤ r 1 at hyv
    have he : 0 < eta L k := eta_pos hLpos
    have hHalf := (hp k m₁ j).2 hActive 1
    have hGrid : (R₁ : ℝ) * boxGridSpacing L k m₁ j = (margin : ℝ) * eta L k := by
      rw [boxGridSpacing_eq_fine]
      dsimp [margin, width]
      push_cast
      ring
    rw [hGrid] at hHalf
    have hΔ (b c : Site (FineN S)) : dist (S.ef b) (S.ef c) = (Blocks.dinf b c : ℝ) * eta L k := by
      rw [dist_eq_norm]
      exact norm_emb_sub S.Lpos (N0_eq S) b c
    have hzy : dist (S.ef z) (S.ef y) ≤ ((margin : ℝ) / 2) * eta L k := by
      rw [hΔ]
      exact mul_le_mul_of_nonneg_right hz he.le
    have hzz := (dist_triangle (S.ef z) (S.ef y) (S.ef (reduceCover (FineN S) x))).trans
      (add_le_add hzy (hyv.trans hHalf))
    rw [hΔ] at hzz
    have hz' : (Blocks.dinf z (reduceCover (FineN S) x) : ℝ) ≤ margin :=
      le_of_mul_le_mul_right (hzz.trans (le_of_eq (by ring))) he
    exact B.exists_lift_of_near width margin (FineN S) hx z (by exact_mod_cast hz')
  refine ⟨S, hMin, ⟨rfl, rfl, rfl, rfl, hLarge, hLengths', B.reduceCover_injOn width (margin + 1) _ hLengths',
    ?_, ?_, ?_, (hp k m₁ j).1⟩, hAll⟩
  · intro x hx
    exact boxCoverDomains_terminal_contains L k mT m₁ active hLpos E r
      (boxCoverRadius_terminal L k m₁ R active).ge ⟨x, hx, rfl⟩
  · intro y z hy hz
    have hPow : L ^ m₁ ≤ width := Nat.pow_le_pow_right hLpos (Nat.le_add_right _ _)
    have hNat : 2 ≤ margin := hMargin.trans (Nat.mul_le_mul_left _ hPow)
    have hReal : (2 : ℝ) ≤ margin := by exact_mod_cast hNat
    have hs : (Blocks.dinf z y : ℝ) ≤ 1 := by exact_mod_cast hz
    exact hAll y z hy (hs.trans (by linarith only [hReal]))
  · intro n hn
    change boxCoverDomains L k mT m₁ active E r n = ∅
    simp [boxCoverDomains, show n ≠ 0 by omega, show ¬ n ≤ active by omega]

/-- The box theorem's uniform depth cutoff. -/
theorem exists_retained_box_auxiliary (L m₁ R₁ R : ℕ) (hL : 3 ≤ L) (hOdd : Odd L)
    (hMargin : 2 ≤ R₁ * L ^ m₁) (hR : 1 ≤ R) :
    ∃ p : ℕ, RetainedBoxAuxiliaryAtDepth L m₁ R₁ R p := by
  have hR₁ : 1 ≤ R₁ := by
    by_contra h
    have hZero : R₁ = 0 := by omega
    simp [hZero] at hMargin
  obtain ⟨p, hp⟩ := exists_boxCover_cutoff L R R₁ hL hR₁
  refine ⟨p, fun B k j hj => ?_⟩
  obtain ⟨S, _, hS, _⟩ := retained_box_auxiliary_at_depth_above L m₁ R₁ R p 0 hL hOdd hMargin hR hp B k j hj
  exact ⟨S, hS⟩

end

end CoreLean.RetainedGauge
