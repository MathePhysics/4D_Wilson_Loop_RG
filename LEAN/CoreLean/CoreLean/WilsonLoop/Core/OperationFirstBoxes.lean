module

public import CoreLean.WilsonLoop.Core.BoxPairTransform
public import CoreLean.WilsonLoop.Core.OperationBoxesDefined

/-!
# The boxes of the first link of an argument

Core, the proof of `prop:first-configuration`, "the boxes": in the box of a treated component in the domain of the pair, the field `V^r_Λ[U]` of the centre of the chain is the transform `F₀^{h₀}` of a field `F₀` near the averages of the gauge field `U`, with a transformation `h₀` which is `1` outside the box.

* `forSmall_firstBoxes`: **for the arguments of an operation, at small couplings**, with a distance of `F₀` from the averages as small as one likes.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The boxes of the first link at the gauge field of an argument** (Core, the proof of `prop:first-configuration`): for small couplings there are, for every treated component `X` in the domain of the pair, a field `Y₀` within `ϑ` of the averages of the gauge field on the bonds of the box, and a gauge transformation `h₀` which is `1` outside the box, such that the field of the box at the centre of the chain is `Y₀^{h₀}`. The domains `Y₃` of the stages lie in the domain of the pair. The number `ϑ` is any positive function of the constants. -/
theorem forSmall_firstBoxes (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ Cr : OperationConstants G B → ℝ, ∀ K : OperationConstants G B, ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
        (∀ D ∈ 𝒟, D.Y₃ ⊆ Yp) ∧ ∃ (Y₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GField G (C.cellNum n)) (h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)), ∀ X ∈ S.ξ.treated, X ⊆ Yp →
          (∀ y ∉ (C.cells n S.t.1.label.ord_le).pointsIn (S.t.1.label.treatedBox (S.op n).toOperationParams X), h₀ X y = 1) ∧
          G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig (ϑ K) (Y₀ X).toConfig ∧
          ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, (S.A.centre.chainOf S.ξ.treated fc).boxField.toConfig b.1 b.2 = (h₀ X • Y₀ X).toConfig b.1 b.2 := by
  classical
  obtain ⟨Cr, HC⟩ := forSmall_boxAverages_fieldAverage B
  have HK (K : OperationConstants G B) := K.hfree.exists_boxPairTransform
  choose c₁ hc₁ H using HK
  refine ⟨Cr, fun K Cb hCb hCr T f c ϖ hf hc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hB₈ : 0 ≤ K.B₈ := zero_le_one.trans K.hfree.one_le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (c₁ K) (min (ϑ K) (1 / 16)) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_min (hc₁ K) (lt_min (hϑ K) (by norm_num))
  have hm₁ : m ≤ c₁ K := hm ▸ min_le_left _ _
  have hm₂ : m ≤ ϑ K := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ 1 / 16 := hm ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + c + M ^ 16 * Cb + M ^ 5 * Cb + 2 * K.B₈ * M ^ 6 * Cb := ⟨_, rfl⟩
  have hq₂ : 0 ≤ M ^ 16 * Cb := by positivity
  have hq₃ : 0 ≤ M ^ 5 * Cb := by positivity
  have hq₄ : 0 ≤ 2 * K.B₈ * M ^ 6 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hc, hq₂, hq₃, hq₄]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((HC K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃).and ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ))).mono fun a C hnum n S 𝒟 Yp fc p Pz Fz hP ↦ ?_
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
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) := hP.isMember hc.le hcρ hI₀
  obtain ⟨-, hX⟩ := hbox n S 𝒟 Yp fc .strict (Pz (((0 : ℝ) : ℂ) * Complex.I)) (Fz (((0 : ℝ) : ℂ) * Complex.I)) hmem
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  obtain ⟨V, hV⟩ : ∃ V : GField G (C.cellNum n), V = fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  have hav : fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base = V := by
    rw [hV, huse.cubeTest_eq]
    rfl
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hε₀ : 0 < ε := hε ▸ mul_pos hCb hρ₁n
  have h16 : (C.M : ℝ) ^ 16 * ε ≤ c₁ K := by
    rw [hCM, hε, ← mul_assoc]
    exact (hle hρ₁ hq₂ (by linarith only [hQ, hc, hq₃, hq₄])).trans hm₁
  have h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁ K := by
    rw [hCM, hε, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₃ (by linarith only [hQ, hc, hq₂, hq₄])).trans hm₁
  have h6 : 2 * K.B₈ * (C.M : ℝ) ^ 6 * ε ≤ ϑ K := by
    rw [hCM, hε, ← mul_assoc]
    exact (hle hρ₁ hq₄ (by linarith only [hQ, hc, hq₂, hq₃])).trans hm₂
  rw [← hV, ← hε] at hX
  have key (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (hXt : X ∈ S.ξ.treated) (hXY : X ⊆ Yp) : ∃ (Y : GField G (C.cellNum n)) (h : GaugeTransform G.carrier (C.cellNum n)),
      (∀ y ∉ (C.cells n S.t.1.label.ord_le).pointsIn (S.t.1.label.treatedBox (S.op n).toOperationParams X), h y = 1) ∧
      G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) V.toConfig (ϑ K) Y.toConfig ∧
      ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, (S.A.centre.chainOf S.ξ.treated fc).boxField.toConfig b.1 b.2 = (h • Y).toConfig b.1 b.2 := by
    obtain ⟨hpl, hcen, -⟩ := hX X hXt hXY
    obtain ⟨Y, h, k₁, k₂, k₃, -⟩ := H K C S.A.𝔫 huse S.heMc n S.t.1.label (S.op n) X (S.A.h𝒳 X hXt) ε hε₀ h16 h5 V hpl (S.A.R X) (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆
    refine ⟨Y, h, k₂, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨A, hA, hAn, hAe⟩ := k₁ b hb
      exact ⟨A, (G.mem_lie_iff.1 hA).1, hAn.trans h6, hAe⟩
    · have e₁ : S.A.centre.chain.boxField.toConfig b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig b.1 b.2 := hP.boxField X hXt hXY b hb
      rw [hav, hcen, S.hsize.2] at e₁
      exact e₁.trans (congrFun (congrFun k₃ b.1) b.2)
  choose! Y₀ h₀ hkey using key
  refine ⟨fun D hD d hd ↦ ?_, Y₀, h₀, fun X hXt hXY ↦ hV ▸ hkey X hXt hXY⟩
  obtain ⟨-, -, -, hY₄, -, -, -⟩ := (S.isPieceGeometry (hR n hn)).outerStageDomains (D := D) (hP.stage D hD).1
  rw [(hP.stage D hD).2] at hY₄
  have hc₁ : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
  have hc₂ : (C.pi n S.t.1.label.ord_le).cubeOf ((C.pi n S.t.1.label.ord_le).centre d) ∈ Yp := CubeGrid.mem_unionSites.1 (hY₄ (CubeGrid.subset_enlargeSites _ 1 _ hc₁))
  rwa [CubeGrid.cubeOf_centre] at hc₂

end CoreLean.WilsonLoop

end
