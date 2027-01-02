module

public import CoreLean.WilsonLoop.Core.OperationComponentBound

/-!
# The numbers of the boxes of an operation

The bound `C_bρ_{1,n}` of the plaquettes of the averages over the gauge field of an argument, with the powers of the block size `M` and of the width `R_n` which the box of a treated component and the data of its label ask for.

## Main statements

* `forSmall_boxNumbers`: these numbers are as small as one likes for small couplings.

## References

* Core, `eq:box-general-smallness`, `lem:label-data-real`, `sec:constants`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the boxes of an operation are small** (Core, `eq:box-general-smallness`, `lem:label-data-real`, `sec:constants`). Let `C_b`, `δ`, `τ`, and `a_⋆` be positive, chosen before the couplings, and let `ε = C_bρ_{1,n}`. For small couplings `0 < ε`, the numbers `M^{16}ε`, `M^5R_nε`, `M^7ε`, and `ε` are at most `τ`, and so is the size of the data of the label in
every treated component. -/
theorem forSmall_boxNumbers (B : OperationBase G) (K : OperationConstants G B) {Cb δ τ aₛ : ℝ} (hCb : 0 < Cb) (hδ : 0 < δ) (hτ : 0 < τ) (T : ThresholdData) {f c ϖ : ℝ} (hf : 1 ≤ f) (h₁ : 1 / 2 < T.p₀) (h₂ : T.p₀ + 2 < T.q₀) (h₃ : T.q₁ = T.q₀) :
    ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ →
      (0 < Cb * S.Φ.ρ.ρ₁ n ∧ (C.M : ℝ) ^ 16 * (Cb * S.Φ.ρ.ρ₁ n) ≤ τ ∧ (C.M : ℝ) ^ 5 * C.R n * (Cb * S.Φ.ρ.ρ₁ n) ≤ τ ∧ (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ τ ∧ Cb * S.Φ.ρ.ρ₁ n ≤ τ) ∧
        ∀ X ∈ S.ξ.treated, labelDataSize C (S.op n) n δ (Cb * S.Φ.ρ.ρ₁ n) ≤ τ := by
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  have hL₀ : 0 < B.L := one_pos.trans hL₁
  have hf₀ : 0 < f := one_pos.trans_le hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (τ / 2) (1 / 8) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_min (half_pos hτ) (by norm_num)
  have hmτ : m ≤ τ / 2 := hm ▸ min_le_left _ _
  have hm₈ : m ≤ 1 / 8 := hm ▸ min_le_right _ _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + M ^ 16 * Cb + M ^ 5 * Cb + M ^ 7 * Cb + Cb := ⟨_, rfl⟩
  have q₁ : 0 < M ^ 16 * Cb := by positivity
  have q₂ : 0 < M ^ 5 * Cb := by positivity
  have q₃ : 0 < M ^ 7 * Cb := by positivity
  have hQ₁ : 1 ≤ Q := by linarith only [hQ, q₁, q₂, q₃, hCb]
  have hQ₀ : 0 < Q := one_pos.trans_le hQ₁
  have hσ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hσ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine (((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hσ 8).and (forSmall_width_mul_radius T hL₀ hσ)).and (forSmall_labelDataSize T (L := B.L) hL₁ (B.L ^ K.e) hδ (half_pos hτ) aₛ)).mono fun a C hnum n S hSa ↦ ?_
  obtain ⟨⟨⟨hpos, hsm, -, -, -⟩, hwid⟩, hsizes⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hCM' : C.M = B.L ^ K.e := by rw [CubeSystem.M, S.hCL, S.hCe]
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hρ₁e : ρ₁ = a.α₁ n / f := by
    rw [hρ₁, S.hρ]
    change a.α₁ (min n C.k) / f = a.α₁ n / f
    rw [min_eq_left hn]
  obtain ⟨hĝ, -, -, -, -, hα₁⟩ := hpos n hn
  obtain ⟨hĝm, -, -, -, hα₁m⟩ := hsm n hn
  have hρ₁p : 0 < ρ₁ := hρ₁e ▸ div_pos hα₁ hf₀
  have hρ₁α : ρ₁ ≤ a.α₁ n := hρ₁e ▸ div_le_self hα₁.le hf
  have hρ₁m : ρ₁ ≤ m / Q := hρ₁α.trans hα₁m
  have hRρ : (C.R n : ℝ) * ρ₁ ≤ m / Q := (mul_le_mul_of_nonneg_left hρ₁α (Nat.cast_nonneg _)).trans (hwid S.hCL n hn)
  rw [← hρ₁]
  have b₁₆ : (C.M : ℝ) ^ 16 * (Cb * ρ₁) ≤ m := by
    rw [hCM, ← mul_assoc]
    exact hle hρ₁m q₁.le (by linarith only [hQ, q₂, q₃, hCb])
  have b₅ : (C.M : ℝ) ^ 5 * C.R n * (Cb * ρ₁) ≤ m := by
    rw [hCM, show M ^ 5 * (C.R n : ℝ) * (Cb * ρ₁) = M ^ 5 * Cb * ((C.R n : ℝ) * ρ₁) by ring]
    exact hle hRρ q₂.le (by linarith only [hQ, q₁, q₃, hCb])
  have b₇ : (C.M : ℝ) ^ 7 * (Cb * ρ₁) ≤ m := by
    rw [hCM, ← mul_assoc]
    exact hle hρ₁m q₃.le (by linarith only [hQ, q₁, q₂, hCb])
  have b₀ : Cb * ρ₁ ≤ m := hle hρ₁m hCb.le (by linarith only [hQ, q₁, q₂, q₃])
  have hmτ' : m ≤ τ := by linarith only [hmτ, hτ]
  refine ⟨⟨mul_pos hCb hρ₁p, b₁₆.trans hmτ', b₅.trans hmτ', b₇.trans hmτ', b₀.trans hmτ'⟩, fun X hX ↦ ?_⟩
  -- the depth of the operation, which exists as the component is active
  have hX' : S.t.1.label.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  have hlog : 0 < logInv (a.ĝ n) := by
    have h : Real.log (a.ĝ n) < 0 := Real.log_neg hĝ (by linarith only [hĝm, div_le_self hm₀.le hQ₁, hm₈])
    rw [logInv_eq]
    linarith only [h]
  obtain ⟨N₀, dp, hdp⟩ : ∃ N₀ d, a.IsDepth T C n N₀ d := hX'.isActive.isDepthStart.exists_isDepth (s := a) (by rw [S.hCL]; exact hL₁) hlog T
  have hdep : (S.op n).depth = dp := S.hop.depth n hn N₀ dp (S.hs.symm ▸ hdp)
  have hδ' : (S.op n).δ' = a.δ' T := by rw [S.hop.δ'_eq n hn, S.hs]
  have t₁ : labelDataSize C (S.op n) n δ 0 ≤ τ / 2 := (hsizes S.hCL hCM' (S.op n) ((S.hop.aStar_eq n).trans hSa) n hn S.lt N₀ dp hdp hdep (fun i _ ↦ by rw [hδ'])).2
  have t₂ : labelDataSize C (S.op n) n δ (Cb * ρ₁) = (C.M : ℝ) ^ 7 * (Cb * ρ₁) + labelDataSize C (S.op n) n δ 0 := by rw [labelDataSize, labelDataSize]; ring
  rw [t₂]
  linarith only [t₁, b₇, hmτ]

end CoreLean.WilsonLoop

end
