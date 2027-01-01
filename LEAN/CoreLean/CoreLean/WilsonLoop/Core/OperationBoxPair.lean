module

public import CoreLean.WilsonLoop.Core.LabelDataComplexAnalytic
public import CoreLean.WilsonLoop.Core.OperationBoxesDefined
public import CoreLean.WilsonLoop.Core.OperationLinkMaps

/-!
# The boxes at the pairs of an argument

Core, `prop:box-pair`, `def:label-data`(i): in the treated components of the domain of a pair the four objects of the box are defined at the averages of the pair, with the bounds of the proposition. The reference field `V₀[𝐔]` of the last stage is therefore holomorphic along a family of arguments.

* `forSmall_boxPairProperty`: **the conclusion of `prop:box-pair` at the pairs of an argument, at small couplings**.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The boxes at the pairs of an argument** (Core, `prop:box-pair`): for a large block size `M_c`, for constants `C_b` above a number of the constants before them, and for small couplings the four objects of the box of every treated component in the domain of a pair are defined at the averages of the pair, with bounds of at most `1`. -/
theorem forSmall_boxPairProperty [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ (m₀ : ℕ) (Cr : OperationConstants G B → ℝ), ∀ K : OperationConstants G B, m₀ ≤ K.eMc → ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
        ∀ X, ∀ hX : X ∈ S.ξ.treated, X ⊆ Yp → ∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n) ϑ := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  obtain ⟨Cr, Hav⟩ := forSmall_boxAverages B
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, fun K ↦ max (Cr K) 1, fun K hm Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hCb₁ : 1 ≤ Cb := (le_max_right _ _).trans hCb
  have hCb₀ : 0 < Cb := one_pos.trans_le hCb₁
  have hf₀ : 0 < f := one_pos.trans_le hf
  -- the constants of the boxes
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc (B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans hm)) K.hfree
  obtain ⟨d, c₁₄, C₂₄, hd, -, hc₁₄, hC₂₄, hbox⟩ : ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := B.moved.exists_boxPairProperty hL B.hKₘ hMc K.hfree hgen
  have hC₂₄₀ : 0 < C₂₄ := one_pos.trans_le hC₂₄
  -- the smallness of the couplings
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M ^ 16 * Cb + M ^ 5 * Cb + C₂₄ * M ^ 7 * Cb := ⟨_, rfl⟩
  have hq₁ : 0 < M ^ 16 * Cb := by positivity
  have hq₂ : 0 < M ^ 5 * Cb := by positivity
  have hq₃ : 0 < C₂₄ * M ^ 7 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hq₃]
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = min d c₁₄ := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm' ▸ lt_min hd hc₁₄
  have hmd : m ≤ 5 * d := (hm' ▸ min_le_left _ _ : m ≤ d).trans (by linarith only [hd])
  have hmc : m ≤ c₁₄ := hm' ▸ min_le_right _ _
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine (((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ)).and (Hav K Cb ((le_max_left _ _).trans hCb) T f c ϖ hf hϖ h₁ h₂ h₃)).mono fun a C hnum n S 𝒟 Yp fc q p Fp hA X hX hXY ↦ ?_
  obtain ⟨⟨⟨hpos, hsm, -, -, -⟩, hwid⟩, hav⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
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
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h𝔱 : S.A.𝔫.𝔱 = TransportRule.ofRetained C.toScales B.hr B.hG .mean := by
    rw [TransportRule.ofRetained_mean, ← huse.mean_eq, S.h𝔫]
    exact S.hmean
  obtain ⟨V, hV, hz, hmv⟩ := (hav n S 𝒟 Yp fc q p Fp hA).2 X hX hXY
  have h16 : (C.M : ℝ) ^ 16 * (Cb * S.Φ.ρ.ρ₁ n) ≤ 5 * d := by
    rw [hCM, ← mul_assoc]
    exact (hle hρ₁ hq₁.le (by linarith only [hQ, hq₂, hq₃])).trans hmd
  have h5 : (C.M : ℝ) ^ 5 * C.R n * (Cb * S.Φ.ρ.ρ₁ n) ≤ 5 * d := by
    rw [hCM, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₂.le (by linarith only [hQ, hq₁, hq₃])).trans hmd
  have h7 : C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ c₁₄ := by
    rw [hCM, ← mul_assoc]
    exact (hle hρ₁ hq₃.le (by linarith only [hQ, hq₁, hq₂])).trans hmc
  refine ⟨C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n), ?_⟩
  rw [hz, S.hsize.2]
  exact hbox C S.A.hL S.A.𝔫 huse S.heMc .mean h𝔱 n S.t.1.label (S.op n) X (S.A.h𝒳 X hX) (Cb * S.Φ.ρ.ρ₁ n) (mul_pos hCb₀ hρ₁n) h16 h5 h7 V hV (S.A.R X) (C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n)
    (hmv.mono (fun b hb ↦ (mem_sdiff.1 hb).1) le_rfl)

end CoreLean.WilsonLoop

end
