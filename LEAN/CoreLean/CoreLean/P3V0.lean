module

public import CoreLean.P3Y
public import CoreLean.UFW2b
public import CoreLean.UIW3
public import CoreLean.USE2

@[expose] public section

/-! # `thm:unit-lattice`(v), P3V0: the walk settings, the local domains and two thresholds

* `WalkSetting.mono`: the setting is monotone in its thresholds.
* `qGam'_sub_qGam`, `qGam_mono`, `qGam'_mono`, `qGamXT_mono`: `𝔔'_Γ ⊆ 𝔔_Γ` (`R_W ≠ 0, R_X`), and the families are
  monotone in `c_E`, `c_Γ`, `c'_Γ`.
* `qGam_local`: `𝔔_Γ` is a family of local domains for `c_E ≤ c_cube`, `c_E, c_Γ ≤ 1/256`.
* `uiw_small1`, `uiw_small2`: the two conditions on `M_w` of `lem:unit-inverse-walks` once `M_w` is large. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N]

lemma WalkSetting.mono {R₀ : SeqDom} {m₀ e₀ mw m₀' e₀' mw' : ℕ} {Mst Mst' : ℝ} {S : SeqDom} {e m' : ℕ}
    (h1 : m₀' ≤ m₀) (h2 : e₀' ≤ e₀) (h3 : mw' ≤ mw) (h4 : Mst' ≤ Mst) (h : WalkSetting R₀ m₀ e₀ mw Mst S e m') :
    WalkSetting R₀ m₀' e₀' mw' Mst' S e m' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, h1.trans a4, h2.trans a5, h3.trans a6, a7, a8, a9, h4.trans a10⟩

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N)

lemma qGam'_sub_qGam {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    (q : Cube S hM hR) (r : ℕ) :
    QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' q r ⊆
      QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam q r := by
  intro Φ hΦ
  unfold QGam' at hΦ
  split_ifs at hΦ with h
  · obtain ⟨rfl, -⟩ := h
    unfold QGam QY
    rw [if_neg hRW0, if_neg hRW0, if_neg hRWX]
    trivial
  · exact hΦ

lemma qGam_mono {ccube cE cE' : ℝ} {RX : ℕ} {cGam cGam₂ : ℝ} (hE : cE ≤ cE') (hG' : cGam ≤ cGam₂)
    (q : Cube S hM hR) (r : ℕ) :
    QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam q r ⊆
      QGam (hM := hM) (hR := hR) (N := N) G ccube cE' RX cGam₂ q r := by
  intro Φ hΦ
  unfold QGam at hΦ ⊢
  split_ifs at hΦ ⊢ with h
  · exact ⟨QY_mono_cE G hE RX q 0 hΦ.1, qSmall_mono_c hG' hΦ.2⟩
  · exact QY_mono_cE G hE RX q r hΦ

lemma qGam'_mono {ccube cE cE' : ℝ} {RX : ℕ} {cGam cGam₂ : ℝ} {RW n : ℕ} {c₁ c₂ : ℝ} (hE : cE ≤ cE')
    (hG' : cGam ≤ cGam₂) (hc : c₁ ≤ c₂) (q : Cube S hM hR) (r : ℕ) :
    QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n c₁ q r ⊆
      QGam' (hM := hM) (hR := hR) (N := N) G ccube cE' RX cGam₂ RW n c₂ q r := by
  intro Φ hΦ
  unfold QGam' at hΦ ⊢
  split_ifs at hΦ ⊢ with h
  · exact qSmall_mono_c hc hΦ
  · exact qGam_mono G hE hG' q r hΦ

lemma qGam_local (hG : G.LieInput) {ccube cE cGam : ℝ} (hEc : cE ≤ ccube) (hE : cE ≤ 1 / 256) (hc : cGam ≤ 1 / 256)
    (RX : ℕ) : IsLocalDomains G (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) :=
  qGam_localDomains hG hc RX (qY_localDomains hG hE hEc RX)

/-- **The first condition of `lem:unit-inverse-walks` on `M_w`.** -/
lemma uiw_small1 {K δU γf Mw : ℝ} (hK : 0 ≤ K) (hδU : 0 < δU) (hγf : 0 < γf) (hMw0 : 0 < Mw)
    (hMw : 8 * K / (11 * δU * γf) ≤ Mw) : K * Real.exp (-(11 * δU * Mw)) ≤ γf / 8 := by
  have hy : 0 < 11 * δU * Mw := by positivity
  have h1 : K * Real.exp (-(11 * δU * Mw)) ≤ K * (1 / (11 * δU * Mw)) :=
    mul_le_mul_of_nonneg_left (exp_neg_le_inv hy) hK
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)] at hMw
  rw [mul_one_div, div_le_iff₀ hy]
  nlinarith

/-- **The second condition of `lem:unit-inverse-walks` on `M_w`.** -/
lemma uiw_small2 {A δU Mw : ℝ} (hA : 0 ≤ A) (hδU : 0 < δU) (hMw0 : 0 < Mw) (hMw : 4 * A / δU ≤ Mw) :
    A * ((δU * Mw)⁻¹ + Real.exp (-(11 * δU * Mw))) ≤ 1 / 2 := by
  have hy : 0 < δU * Mw := by positivity
  have he : Real.exp (-(11 * δU * Mw)) ≤ (δU * Mw)⁻¹ := by
    have h := exp_neg_le_inv (show 0 < 11 * δU * Mw by positivity)
    refine h.trans ?_
    rw [one_div]
    exact inv_anti₀ hy (by nlinarith)
  have h1 : A * ((δU * Mw)⁻¹ + Real.exp (-(11 * δU * Mw))) ≤ A * (2 * (δU * Mw)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  refine h1.trans ?_
  rw [div_le_iff₀ hδU] at hMw
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hy]
  nlinarith

end WalkFamilies
end CoreLean

end
