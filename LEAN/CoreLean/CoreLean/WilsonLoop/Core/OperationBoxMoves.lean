module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxPairBackgroundNear
public import CoreLean.WilsonLoop.Core.OperationBoxesDefined

/-!
# The fields of the boxes along the family of an argument

Core, `prop:first-configuration`, `prop:box-general`(i), `def:chain-pair`(iii): along the segment which joins a pair of an argument to real pairs the field `V^r_Λ[𝐔]` of the box of a treated component is a small move of its value at the gauge field of the chain.

* `forSmall_boxFieldMoves`: **for the arguments of an operation, at small couplings**, with moves as small as one likes.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The fields of the boxes along the family of an argument** (Core, `prop:first-configuration`, `prop:box-general`(i)): for small couplings, at every point of the segment and for every treated component `X` in the domain of the pair, the field of the box at the averages of the pair is a move of the field of the box at the centre of the chain, on the bonds of the box, by at most `ϑ`. The number `ϑ` is any positive function of the constants. -/
theorem forSmall_boxFieldMoves [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ (m₀ : ℕ) (Cr : OperationConstants G B → ℝ), ∀ K : OperationConstants G B, m₀ ≤ K.eMc → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, X ⊆ Yp → G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) (S.A.centre.chainOf S.ξ.treated fc).boxField.toConfig (ϑ K)
          (S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm) n)) := by
  classical
  obtain ⟨Cr, HC⟩ := forSmall_boxAverages_fieldAverage B
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂, Cr, fun K hmK Cb hCb hCr T f c ϖ hf hc hϖ h₁ h₂ h₃ ↦ ?_⟩
  obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc (B.Kₘ.R₂_mul_M₁_le_pow hmK) K.hfree
  obtain ⟨c₁, D, hc₁, -, hD, H⟩ := hgen.exists_isMoveOn_boxPairBackgroundAt K.hfree
  have hD₀ : 0 < D := one_pos.trans_le hD
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hf₀ : 0 < f := one_pos.trans_le hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (5 * c₁) (min (ϑ K) (1 / 512)) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_min (by positivity) (lt_min (hϑ K) (by norm_num))
  have hm₁ : m ≤ 5 * c₁ := hm ▸ min_le_left _ _
  have hm₂ : m ≤ ϑ K := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ 1 / 512 := hm ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + c + M ^ 16 * Cb + M ^ 5 * Cb + D * M ^ 7 * Cb := ⟨_, rfl⟩
  have hq₂ : 0 ≤ M ^ 16 * Cb := by positivity
  have hq₃ : 0 ≤ M ^ 5 * Cb := by positivity
  have hq₄ : 0 ≤ D * M ^ 7 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hc, hq₂, hq₃, hq₄]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((HC K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃).and ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ))).mono fun a C hnum n S 𝒟 Yp fc p Pz Fz hP y hy X hXt hXY ↦ ?_
  obtain ⟨hbox, ⟨hpos, hsm, -, -, hR⟩, hwid⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hρ₀ : S.Φ.ρ.ρ₀ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρ₁n : 0 < S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hRρ : (C.R n : ℝ) * S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    change (C.R n : ℝ) * (a.α₁ (min n C.k) / f) ≤ m / Q
    rw [min_eq_left hn, ← mul_div_assoc]
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (hpos n hn).2.2.2.2.2.le) hf).trans (hwid S.hCL n hn)
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ m := hle hρ₀ hc.le (by linarith only [hQ, hq₂, hq₃, hq₄])
    linarith only [k₁, hm₃]
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hP.isMember hc.le hcρ hy
  obtain ⟨-, hX⟩ := hbox n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  obtain ⟨V, hV⟩ : ∃ V : GField G (C.cellNum n), V = fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  have hav : fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base = V := by
    rw [hV, huse.cubeTest_eq]
    rfl
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hε₀ : 0 < ε := hε ▸ mul_pos hCb hρ₁n
  have h16 : (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁ := by
    rw [hCM, hε, ← mul_assoc]
    exact (hle hρ₁ hq₂ (by linarith only [hQ, hc, hq₃, hq₄])).trans hm₁
  have h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁ := by
    rw [hCM, hε, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₃ (by linarith only [hQ, hc, hq₂, hq₄])).trans hm₁
  have h7 : D * (C.M : ℝ) ^ 7 * ε ≤ m := by
    rw [hCM, hε, ← mul_assoc]
    exact hle hρ₁ hq₄ (by linarith only [hQ, hc, hq₂, hq₃])
  rw [← hV, ← hε] at hX
  obtain ⟨hpl, hcen, hmv⟩ := hX X hXt hXY
  obtain ⟨k₁, k₂⟩ := H C S.A.𝔫 huse S.heMc n S.t.1.label (S.op n) X (S.A.h𝒳 X hXt) ε hε₀ h16 h5 (by linarith only [h7, hm₃]) V hpl (S.A.R X) (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (C.complexAverages ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm) n) (hmv.mono sdiff_subset le_rfl)
  intro b hb
  obtain ⟨E, hE, hEn, hEe⟩ := k₂ b ((S.A.h𝒳 X hXt).treatedBoxBonds_subset_bondsWithin hb)
  have e₁ : S.A.centre.chain.boxField.toConfig b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig b.1 b.2 := hP.boxField X hXt hXY b hb
  rw [hav, hcen, S.hsize.2, k₁] at e₁
  refine ⟨E, hE, hEn.trans (h7.trans hm₂), ?_⟩
  rw [hcen, S.hsize.2]
  exact hEe.trans (congrArg (expU (Complex.I • E) * ·) e₁.symm)

end CoreLean.WilsonLoop

end
