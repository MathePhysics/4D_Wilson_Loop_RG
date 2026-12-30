module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge

/-!
# The averages of two transforms of small moves of the trivial configuration

Core, the proof of `prop:third-configuration`, case (2) near `∂𝒲₂`, and "The other bonds": there the third configuration is `(e^{ia₀T₁})^{κ₁}` and the second one `(e^{ia₀𝔞₂})^{u}`, with small forms.  By the covariance of the averages, the average of
the one is that of the other, transformed by `κ₁u⁻¹`, up to a factor `e^{iY}` with `Y` of the size of the forms.

* `Scales.exists_complexAverage_eq_of_gauge_expMul_one`: **the averages of two such configurations**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

/-- **The averages of two transforms of small moves of the trivial configuration** (Core, `prop:relative-average-order`(vi) at the trivial gauge field, with `lem:average`(iii)): there are `c > 0` and `K ≥ 0`, depending on `G` and `L` only, with the
following property.  Let `b` be a bond of `T^{(n)}`, and let `U_i = (e^{ia₀F_i})^{u_i}`, `i = 1, 2`, on the bonds of the blocks of `b`, with `F_i` in `𝔤^c` and `a_n‖F_i‖ ≤ t ≤ c` there.  Let `u₁` at the centre of the first block be in `G^c`, with
an adjoint action of norm at most `4`.  Then `M^n(U₁)(b) = e^{iY}(M^n(U₂))^h(b)` for the transformation `h = u₁u₂⁻¹` at the centres of the blocks, with `Y` in `𝔤^c` and `‖Y‖ ≤ Kt`. -/
theorem Scales.exists_complexAverage_eq_of_gauge_expMul_one [NeZero N] (hG : G.LieInput) (hGm : IsClosed G.mats) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT → ∀ {n : ℕ} {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)} {U₁ U₂ : Config N S.size} {F₁ F₂ : Form1 N S.size} {u₁ u₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : ℝ}, t ≤ c →
      EqOnBondsIn (S.bondCells hn b) U₁ ((expMul (S.spacing 0 : ℂ) F₁ 1).gauge u₁) → EqOnBondsIn (S.bondCells hn b) U₂ ((expMul (S.spacing 0 : ℂ) F₂ 1).gauge u₂) →
      (∀ d ∈ bondsIn (S.bondCells hn b), F₁ d.1 d.2 ∈ G.lieC ∧ S.spacing n * ‖F₁ d.1 d.2‖ ≤ t) → (∀ d ∈ bondsIn (S.bondCells hn b), F₂ d.1 d.2 ∈ G.lieC ∧ S.spacing n * ‖F₂ d.1 d.2‖ ≤ t) → 0 ≤ t →
      u₁ ((S.cells n hn).centre b.2) ∈ G.complexified → (∀ X, ‖Ad (u₁ ((S.cells n hn).centre b.2)) X‖ ≤ 4 * ‖X‖) →
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ K * t ∧
        S.complexAverage n hn U₁ b.1 b.2 = expU (Complex.I • Y) * (S.complexAverage n hn U₂).gauge (fun y ↦ u₁ ((S.cells n hn).centre y) * (u₂ ((S.cells n hn).centre y))⁻¹) b.1 b.2 := by
  obtain ⟨c, hc, K, hK, hexp⟩ := exists_isAverageExponent (G := G) hGm hh
  refine ⟨min c (1 / (32 * (K + 1))), 12 * K, by positivity, by positivity, ?_⟩
  intro S hS hmT n hn b U₁ U₂ F₁ F₂ u₁ u₂ t ht e₁ e₂ hF₁ hF₂ ht₀ hu hAd
  obtain ⟨ht₁, ht₂⟩ := le_min_iff.1 ht
  rw [le_div_iff₀' (by positivity)] at ht₂
  have h₀ := S.spacing_pos 0
  -- the exponent of the average of a small move of the trivial configuration
  have key {F : Form1 N S.size} (hF : ∀ d ∈ bondsIn (S.bondCells hn b), F d.1 d.2 ∈ G.lieC ∧ S.spacing n * ‖F d.1 d.2‖ ≤ t) :
      ∃ B ∈ G.lieC, ‖B‖ ≤ K * t ∧ S.complexAverage n hn (expMul (S.spacing 0 : ℂ) F 1) b.1 b.2 = expU (Complex.I • B) := by
    have h := hexp hS hmT (hn := hn) (U := (1 : GField G S.size)) (X := (S.spacing 0 : ℂ) • F) (b := b) (α := 0) le_rfl hc.le ht₁ ?_ ?_ ?_
    · refine ⟨_, h.mem_lieC, h.norm_le, ?_⟩
      have hone : S.complexAverage n hn (1 : GField G S.size).toConfig b.1 b.2 = 1 := by
        have h' := congrFun₂ (congrFun (S.complexAverages_one (N := N)) n) b.1 b.2
        rwa [Scales.complexAverages_of_le _ hn] at h'
      have h' := h.complexAverage_eq
      rw [hone, mul_one] at h'
      rw [← h']
      refine congrFun₂ (congrArg (S.complexAverage n hn) ?_) b.1 b.2
      funext μ x
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
      rfl
    · intro x ν κ _
      simp [plaqDev_one]
    · exact fun d hd ↦ GaugeGroup.ofReal_smul_mem_lieC (hF d hd).1 _
    · intro ν x hx hx'
      have h₁ := (hF (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le, ← mul_assoc, ← S.spacing_eq_pow_mul n]
      exact h₁
  obtain ⟨B₁, hB₁, hn₁, a₁⟩ := key hF₁
  obtain ⟨B₂, hB₂, hn₂, a₂⟩ := key hF₂
  have hKt : K * t ≤ 1 / 32 := by nlinarith only [ht₂, ht₀]
  obtain ⟨Z, hZ, hZn, eZ⟩ := exists_expU_mul_expU_eq hG hB₁ ((G.lieCSubmodule hG).neg_mem hB₂) (by rw [norm_neg]; linarith)
  refine ⟨Ad (u₁ ((S.cells n hn).centre b.2)) Z, G.Ad_mem_lieC hG hu hZ, ?_, ?_⟩
  · rw [norm_neg] at hZn
    linarith [hAd Z]
  · rw [Scales.complexAverage_congr e₁, Scales.complexAverage_gauge, Config.gauge, Config.gauge, Scales.complexAverage_congr e₂, Scales.complexAverage_gauge, Config.gauge, a₁, a₂, ← Ad_smul, ← expU_conj, ← eZ, smul_neg, ← CoreLean.expU_inv]
    group

end CoreLean.WilsonLoop

end
