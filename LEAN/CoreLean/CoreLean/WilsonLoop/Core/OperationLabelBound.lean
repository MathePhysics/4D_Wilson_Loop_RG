module

public import CoreLean.WilsonLoop.Core.DepthPower
public import CoreLean.WilsonLoop.Core.LabelDataMoves
public import CoreLean.WilsonLoop.Core.OperationPointData
public import CoreLean.WilsonLoop.Core.PointFamily

/-!
# The data of the label in a treated component of an operation

Core, `lem:label-data-complex`: in a treated component whose data have the bounds of a family of points, the data of the label are near the real data of the centre.

* `forSmall_labelBounded`: **the clause `label` of a family of points follows from the clause `component` for small couplings**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The data of the label in a component of an operation** (Core, `lem:label-data-complex`): if the data of a treated component have the bounds of a family of points with a number `ς ≤ C_ςρ_{0,n}` and the thresholds `C_ςε_j`, then for small couplings the data of the label are on the bonds of the layers of the label in `X^{∼-1}` moves of the real data of the centre, by at most any number `τ` which is chosen before the couplings. -/
theorem forSmall_labelBounded (B : OperationBase G) :
    ∃ (m₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ τ : ℝ, 0 < τ → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX : X ∈ S.ξ.treated) (ς : ℝ), ς ≤ K.Cς * S.Φ.ρ.ρ₀ n → ∀ (U : Config N C.size) (φ : ComponentFields C n (S.op n).toOperationParams G),
        S.A.IsComponentBounded hX K.nb.Kd K.nb.ε ς ς (fun j ↦ K.Cς * a.ε j) U φ →
        ∀ i (hi : i ≤ C.k), G.IsMoveOn (S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X)) ((S.A.centre.chain.labelData X).toComplex i) τ
          ((S.A.h𝒳 X hX).pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 (C.complexAverages U n) (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages U n)) φ.box φ.old.toComplex) (φ.starForms S.t.1.label X) 0 i) := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  obtain ⟨Kc, c₀, hKc, hc₀, Hmv⟩ := HasSupportMovedMinimiser.exists_isMoveOn_labelData (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, c₀, hc₀, fun K hm hKε τ hτ T f c ϖ hf h₁ h₂ h₃ ↦ ?_⟩
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self hL₁).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  obtain ⟨cd, hcd, Hmv⟩ := Hmv hMc (K.nb.ε / 2) (half_pos K.hε.1) (by linarith only [hKε])
  have hCς : 0 ≤ K.Cς := K.hCς
  have hA₀ : 0 < T.A₀ := T.A₀_pos
  have hC₀ : 0 < T.Cα₀ := T.Cα₀_pos
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hKc₀ : 0 < Kc := one_pos.trans_le hKc
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = min cd (min (1 / 32) (τ / 3)) := ⟨_, rfl⟩
  have hmp : 0 < m := hm' ▸ lt_min hcd (lt_min (by norm_num) (by linarith only [hτ]))
  have hm₁ : m ≤ cd := hm' ▸ min_le_left _ _
  have hm₂ : m ≤ 1 / 32 := hm' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ τ / 3 := hm' ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hbasic := forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hnumbers : ForSmall T fun a C ↦ ∀ j ≤ C.k, a.ε j = T.A₀ * a.ĝ j * logInv (a.ĝ j) ^ T.p₀ ∧ a.α₀ j = T.Cα₀ * a.ĝ j * logInv (a.ĝ j) ^ T.q₀ :=
    hbasic.imp fun γ₀ ⟨g₁, g₂, _⟩ ↦ ⟨g₁, g₂, fun γ hγ hγ' {a C} h₀ j hj ↦ ⟨h₀.ε_eq j hj, h₀.α₀_eq j hj⟩⟩
  refine ((hbasic.and hnumbers).and (forSmall_pow_depth_mul_le T (L := B.L) hL₁ hKc T.q₀ (A := (K.Cς + 1) * (T.A₀ + T.Cα₀)) (τ := m) (by positivity) hmp)).mono fun a C hnum n S X hX ς hς U φ H i hi ↦ ?_
  obtain ⟨⟨⟨hpos, hsm, hmono, -, -⟩, heqs⟩, hpow⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  obtain ⟨hĝ, -, hεn, -, hα₀, -⟩ := hpos n hn
  have hX' : S.t.1.label.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  -- the depth of the operation
  have hlog : 0 < logInv (a.ĝ n) := by
    have h : Real.log (a.ĝ n) < 0 := Real.log_neg hĝ (by linarith only [(hsm n hn).1])
    rw [logInv_eq]
    linarith only [h]
  obtain ⟨N₀, dp, hdp⟩ : ∃ N₀ d, a.IsDepth T C n N₀ d := hX'.isActive.isDepthStart.exists_isDepth (s := a) (by rw [S.hCL]; exact hL₁) hlog T
  have hdep : (S.op n).depth = dp := S.hop.depth n hn N₀ dp (S.hs.symm ▸ hdp)
  obtain ⟨hx, hsmall⟩ : 1 ≤ logInv (a.ĝ n) ∧ (K.Cς + 1) * (T.A₀ + T.Cα₀) * Kc ^ (dp + 1) * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ ≤ m := hpow S.hCL n hn N₀ dp hdp
  -- the number of the move
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hρ₀e : ρ₀ = a.α₀ n / f := by
    rw [hρ₀, S.hρ]
    change a.α₀ (min n C.k) / f = a.α₀ n / f
    rw [min_eq_left hn]
  have hρ₀p : 0 < ρ₀ := hρ₀e ▸ div_pos hα₀ hf₀
  have hρ₀α : ρ₀ ≤ a.α₀ n := hρ₀e ▸ div_le_self hα₀.le hf
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (K.Cς + 1) * (a.ε n + ρ₀) := ⟨_, rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hsε : K.Cς * a.ε n ≤ s := by
    have t₁ : 0 ≤ K.Cς * ρ₀ := mul_nonneg hCς hρ₀p.le
    rw [hs]
    linarith only [t₁, hεn, hρ₀p]
  have hςs : ς ≤ s := by
    have t₁ : ς ≤ K.Cς * ρ₀ := hρ₀ ▸ hς
    have t₂ : 0 ≤ K.Cς * a.ε n := mul_nonneg hCς hεn.le
    rw [hs]
    linarith only [t₁, t₂, hεn, hρ₀p]
  have hpows : Kc ^ (S.op n).depth * s ≤ m := by
    obtain ⟨e₁, e₂⟩ : a.ε n = T.A₀ * a.ĝ n * logInv (a.ĝ n) ^ T.p₀ ∧ a.α₀ n = T.Cα₀ * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ := heqs n hn
    have t₁ : a.ε n ≤ T.A₀ * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ := by
      rw [e₁]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h₂])) (mul_pos hA₀ hĝ).le
    have t₂ : a.ε n + ρ₀ ≤ (T.A₀ + T.Cα₀) * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ := by linarith only [t₁, hρ₀α, e₂]
    have t₃ : s ≤ (K.Cς + 1) * ((T.A₀ + T.Cα₀) * a.ĝ n * logInv (a.ĝ n) ^ T.q₀) := hs ▸ mul_le_mul_of_nonneg_left t₂ (by linarith only [hCς])
    have t₄ : Kc ^ dp ≤ Kc ^ (dp + 1) := pow_le_pow_right₀ hKc (Nat.le_succ dp)
    rw [hdep]
    exact (mul_le_mul t₄ t₃ hs₀.le (pow_pos hKc₀ _).le).trans (le_trans (le_of_eq (by ring)) hsmall)
  have hsm' : s ≤ m := (le_mul_of_one_le_left hs₀.le (one_le_pow₀ hKc)).trans hpows
  -- the setting of the minimisers
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := { huse with
    isMinimalOrbit := B.hKₘ
    R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ hL₀).trans (by rw [← mul_assoc]; exact hMc)
    eMc_le_eM₂ := S.heMc }
  have hreg : (S.A.h𝒳 X hX).IsRegularCentre S.A.hL S.A.𝔫 B.Kd (2 * (K.nb.ε / 2)) (S.A.centre.label X) := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← K.hKd]
    exact H.regularCentre
  rw [H.labelData_eq]
  exact (Hmv hset (hX := hX') (Z := S.A.centre.label X) hreg hs₀ (hpows.trans hm₁) (fun k hk ↦ (H.coord_le k hk).trans ((mul_le_mul_of_nonneg_left (hmono _ n hk.le hn) hCς).trans hsε)) (fun i hi ↦ (H.last_move i hi).mono subset_rfl hςs) (A := φ.starForms S.t.1.label X) (δ := s) hs₀.le
    (fun k hk ↦ (H.coord_move k hk).mono subset_rfl hsε) (by linarith only [hpows, hsm', hm₂]) i hi).mono subset_rfl (by linarith only [hpows, hsm', hm₃])

end CoreLean.WilsonLoop

end
