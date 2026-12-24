module

public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.CubicNorms

@[expose] public section

/-! Continuation to the neighbourhood used by the retained base setting. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages
open WalkLocal SupportCont
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

private theorem plaqOf_mono {n : ℕ} [NeZero n] {W Z : Set (Site n)}
    (hW : W ⊆ Z) {μ ν : Fin 4} {x : Site n} (h : PlaqOf W μ ν x) : PlaqOf Z μ ν x :=
  ⟨hW h.1, hW h.2.1, hW h.2.2.1, hW h.2.2.2⟩

private theorem plaqOf_inter {n : ℕ} [NeZero n] {W Z : Set (Site n)}
    {μ ν : Fin 4} {x : Site n} (h : PlaqOf W μ ν x) (h' : PlaqOf Z μ ν x) :
    PlaqOf (W ∩ Z) μ ν x :=
  ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ⟨h.2.2.1, h'.2.2.1⟩, ⟨h.2.2.2, h'.2.2.2⟩⟩

/-- The continuation of a supported field satisfies the actual base-setting bounds
on the entire neighbourhood, including plaquettes and currents crossing the support boundary. -/
theorem retained_support_continuation (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W Z : Set Fine[S]) (_hWZ : W ⊆ Z) {M₁ : ℕ} (hM : 10 ≤ M₁)
    (hW : ∀ x ∉ W, ∀ y ∈ S.toDomSeq.Ω 1, M₁ < Blocks.dinf x y)
    (U V : Cfg[S]) {α α' : ℝ} (hα : 0 < α) (hα' : 0 ≤ α')
    (hV : ∀ μ x, BondOf Z μ x → x ∉ S.toDomSeq.Ω 1 → x + unit _ μ ∉ S.toDomSeq.Ω 1 →
      V μ x ∈ G.carrier)
    (hVP : ∀ ν μ x, ν ≠ μ → PlaqOf Z ν μ x → NoCorner (S.toDomSeq.Ω 1) ν μ x →
      hs ((plaq V ν μ x : Mat) - 1) ≤ α)
    (hU : ∀ μ x, BondOf W μ x → U μ x ∈ G.carrier)
    (hUB : RetainedBaseFieldBounds (S := S) hG W U α)
    (hClose : ∀ μ x, BondOf W μ x → x ∉ S.toDomSeq.Ω 1 → x + unit _ μ ∉ S.toDomSeq.Ω 1 →
      hs ((U μ x : Mat) - (V μ x : Mat)) ≤ α') :
    (∀ μ x, BondOf Z μ x → cont W U V μ x ∈ G.carrier) ∧
      RetainedBaseFieldBounds (S := S) hG Z (cont W U V) (6 * N * (α + 4 * α')) := by
  classical
  have ha : 0 < a0 S := a0_pos S
  have hsp : sp S.L S.k 0 = a0 S := by simp [sp, a0]
  have hΩ₀ : S.toDomSeq.Ω 0 = Set.univ := S.toDomSeq.Ω_zero
  have hM₂ : 2 ≤ M₁ := (by decide : 2 ≤ 10).trans hM
  have inside (z y : Fine[S]) (hy : y ∈ S.toDomSeq.Ω 1) (hz : Blocks.dinf z y ≤ 1) : z ∈ W := by
    by_contra hzW
    exact (not_lt_of_ge (hz.trans ((by decide : 1 ≤ 2).trans hM₂))) (hW z hzW y hy)
  have hH : Hyp W Z (S.toDomSeq.Ω 1) M₁ U V α α' := by
    refine ⟨hM₂, hW, fun μ x hx h₁ h₂ => G.unitary _ (hV μ x hx h₁ h₂),
      hVP, fun μ x hx => G.unitary _ (hU μ x hx), ?_, hClose, hα'⟩
    intro ν μ x _ hp
    have h := (hUB 0 (Nat.zero_le S.k)).1 ν μ x
    rw [hΩ₀, Set.inter_univ, hsp, div_self ha.ne', one_pow, mul_one] at h
    exact h hp
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hC : α + 4 * α' ≤ 6 * N * (α + 4 * α') :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hCα : α ≤ 6 * N * (α + 4 * α') := (by linarith : α ≤ α + 4 * α').trans hC
  refine ⟨?_, ?_⟩
  · intro μ x hx
    by_cases h : BondOf W μ x
    · simpa only [cont, ite_eq_left h] using hU μ x h
    · have hNear := dinf_add_unit x μ
      have hNear' : Blocks.dinf x (x + unit _ μ) ≤ 1 := by rwa [Blocks.dinf_comm]
      have hSelf (y : Fine[S]) : Blocks.dinf y y ≤ 1 := by simp [Blocks.dinf, Blocks.cd_zero]
      have hStart : x ∉ S.toDomSeq.Ω 1 := fun hx₁ =>
        h ⟨inside x x hx₁ (hSelf x), inside (x + unit _ μ) x hx₁ hNear⟩
      have hEnd : x + unit _ μ ∉ S.toDomSeq.Ω 1 := fun hx₁ =>
        h ⟨inside x _ hx₁ hNear', inside _ _ hx₁ (hSelf _)⟩
      simpa only [cont, ite_eq_right h] using hV μ x hx hStart hEnd
  · intro j hj
    refine ⟨?_, ?_⟩
    · intro ν μ x hp
      by_cases hν : ν = μ
      · subst ν
        rw [plaq_self]
        simpa only [Units.val_one, sub_self, hs_zero] using
          (show 0 ≤ 6 * (N : ℝ) * (α + 4 * α') * (a0 S / sp S.L S.k j)^2 by positivity)
      have hpZ := plaqOf_mono Set.inter_subset_left hp
      have hpΩ := plaqOf_mono Set.inter_subset_right hp
      by_cases hpW : PlaqOf W ν μ x
      · rw [plaq_cont_of_W hpW]
        exact ((hUB j hj).1 ν μ x (plaqOf_inter hpW hpΩ)).trans
          (mul_le_mul_of_nonneg_right hCα (sq_nonneg _))
      · obtain ⟨hOutside, hb⟩ := plaq_cont hH hν hpZ hpW
        have hj₀ : j = 0 := by
          by_contra hn
          exact hOutside.1 (S.toDomSeq.Ω_anti (Nat.one_le_iff_ne_zero.mpr hn) hpΩ.1)
        subst j
        rw [hsp, div_self ha.ne', one_pow, mul_one]
        exact hb.trans hC
    · intro μ x hx hx' hZ
      obtain ⟨hSame, hElse⟩ := current_cont (a0 S : ℂ) hG hH hZ
      by_cases hStar : Six (PlaqOf W) μ x
      · obtain ⟨ν, hν⟩ := exists_ne μ
        have hP := (hStar ν hν).1
        rw [hSame hStar]
        exact ((hUB j hj).2 μ x ⟨hP.1, hx.2⟩ ⟨hP.2.2.1, hx'.2⟩ hStar).trans
          (div_le_div_of_nonneg_right hCα (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))
      · obtain ⟨hOutside, hb⟩ := hElse hStar
        obtain ⟨ν, hν⟩ := exists_ne μ
        have hj₀ : j = 0 := by
          by_contra hn
          exact (hOutside ν hν).1.1 (S.toDomSeq.Ω_anti (Nat.one_le_iff_ne_zero.mpr hn) hx.2)
        subst j
        simpa only [hsp, Complex.norm_of_nonneg ha.le] using hb

end

end CoreLean.RetainedVariational
