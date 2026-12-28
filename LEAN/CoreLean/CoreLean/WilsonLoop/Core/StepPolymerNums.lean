module

public import CoreLean.WilsonLoop.Core.StepPolymerBounds

@[expose] public section

/-!
# The small terms of `P(X)`

Core, the proof of `thm:step-density` ("The weight at a base" and "The conditions which hold for small `γ`"): the potentials of the tail, of the cut walks, and of the uncut walks
are at most a constant times a small factor times the square of the threshold `t` of the outer field. The constants depend on the numbers `L`, `M`, `M_w` of the sequences only.
With `E = ϑ_n/g_n`, `t` a multiple of `E`, the small factors are `λ = e^{-c_RR_{n+1}}` and the radii `α + n' + γ₀` of the pairs, and the fields `φ + sδ` of the terms `𝔚` are
allowed for `|s| < E²/c_h`, so that `𝔚` and `𝖩` are small with `c_h`.

* `ActStep.tailBound_le`, `ActStep.cutBound_le`, `uncut_bracket_le`: the three bounds; `tailCst_congr`, `cutCst_congr`: their constants.
* `exists_polymer_nums`: the choice of `c_h` and of the small factors.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity MultiscaleAverages WalkFamilies
open CoreLean.WilsonLoop

namespace WilsonLoop

/-- The constant of the potentials of the tail. -/
def tailCst (F : ActNums) (T : SeqDom) (M CD κ κ₀ : ℝ) : ℝ :=
  |2 ^ 9 * (8 * M ^ 4) * (2 ^ (6 * 2 ^ 10) + 1) ^ 2 * ((countND F.RW * F.meanC T CD * T.toContSeq.c1 (1 / 2) (F.δI / 2) * Real.exp (45 * (κ + 1 + κ₀))) *
    (countND F.RW * F.gammaTailC T CD * T.toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1 + κ₀)) * Real.exp (F.δI / 8 * diamC T F.RW))) * Real.exp (3 * (κ + 1))|

/-- The constant of the potentials of the cut walks. -/
def cutCst (F : ActNums) (T : SeqDom) (M CD κ : ℝ) : ℝ :=
  |2 ^ 9 * (8 * M ^ 4) * (countND F.RW * F.outerC T CD * T.toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1)) * Real.exp (F.δI / 8 * diamC T F.RW))|

theorem tailCst_nonneg (F : ActNums) (T : SeqDom) (M CD κ κ₀ : ℝ) : 0 ≤ tailCst F T M CD κ κ₀ := abs_nonneg _

theorem cutCst_nonneg (F : ActNums) (T : SeqDom) (M CD κ : ℝ) : 0 ≤ cutCst F T M CD κ := abs_nonneg _

section Congr

variable {T T' : SeqDom} (h : T.L = T'.L)

include h

theorem meanC_congr (F : ActNums) (CD : ℝ) : F.meanC T CD = F.meanC T' CD := by
  unfold ActNums.meanC
  rw [c1_eq h, h]

theorem gammaTailC_congr (F : ActNums) (CD : ℝ) : F.gammaTailC T CD = F.gammaTailC T' CD := by
  unfold ActNums.gammaTailC
  rw [c1_eq h, meanC_congr h, h]

theorem outerC_congr (F : ActNums) (CD : ℝ) : F.outerC T CD = F.outerC T' CD := by
  unfold ActNums.outerC
  rw [gammaTailC_congr h]

theorem meanBd_congr (F : ActNums) (CD : ℝ) : F.meanBd T CD = F.meanBd T' CD := by
  unfold ActNums.meanBd
  rw [c1_eq h, meanC_congr h]

/-- **The constant of the tail depends on the numbers `L` and `M` of the sequence only.** -/
theorem tailCst_congr (hm : T.mM = T'.mM) (F : ActNums) (M CD κ κ₀ : ℝ) : tailCst F T M CD κ κ₀ = tailCst F T' M CD κ κ₀ := by
  unfold tailCst diamC
  rw [c1_eq h, c1_eq h, meanC_congr h, gammaTailC_congr h, h, hm]

/-- **The constant of the cut walks depends on the numbers `L` and `M` of the sequence only.** -/
theorem cutCst_congr (hm : T.mM = T'.mM) (F : ActNums) (M CD κ : ℝ) : cutCst F T M CD κ = cutCst F T' M CD κ := by
  unfold cutCst diamC
  rw [c1_eq h, outerC_congr h, h, hm]

end Congr

end WilsonLoop

namespace WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- **The potentials of the tail** are at most a constant times `e^{-δ_Γr/16}t²e^{-κd}`. -/
theorem tailBound_le (r κ κ₀ t d : ℝ) :
    A.tailBound r κ κ₀ t d ≤ tailCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD κ κ₀ * Real.exp (-(F.δI / 16 * r)) * t ^ 2 * Real.exp (-(κ * d)) := by
  have e : Real.exp (-(F.δI / 16 * (r - 2 * diamC (walkSeq S n mw hmw hC) F.RW))) =
      Real.exp (F.δI / 8 * diamC (walkSeq S n mw hmw hC) F.RW) * Real.exp (-(F.δI / 16 * r)) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ Real.exp (-(F.δI / 16 * r)) * t ^ 2 * Real.exp (-(κ * d)) := by positivity
  unfold tailBound tailCst
  rw [e]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans_eq (by ring))
  ring

/-- **The potentials of the cut walks** are at most a constant times `e^{-δ_Γℓ₀/16}t²e^{-κd}`. -/
theorem cutBound_le (ℓ₀ κ t d : ℝ) :
    A.cutBound ℓ₀ κ t d ≤ cutCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD κ * Real.exp (-(F.δI / 16 * ℓ₀)) * t ^ 2 * Real.exp (-(κ * d)) := by
  have e : Real.exp (-(F.δI / 16 * (ℓ₀ - 2 * diamC (walkSeq S n mw hmw hC) F.RW))) =
      Real.exp (F.δI / 8 * diamC (walkSeq S n mw hmw hC) F.RW) * Real.exp (-(F.δI / 16 * ℓ₀)) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ Real.exp (-(F.δI / 16 * ℓ₀)) * t ^ 2 * Real.exp (-(κ * d)) := by positivity
  unfold cutBound cutCst
  rw [e]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans_eq (by ring))
  ring

end WalkFamilies.ActStep

namespace WilsonLoop

/-- **The factor of the uncut walks** (`MinimiserConstants.exists_isSplitPotential_uncut`) is at most a constant times the sum `α + n' + γ₀` of the radii. -/
theorem uncut_bracket_le {L c c' C₀ C₂ C₃ α n' γ₀ : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hc' : 0 < c') (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hα : 0 ≤ α) (hn : 0 ≤ n')
    (hγ : 0 ≤ γ₀) :
    3 * (C₃ * (2 * L * n')) + (2 / (c' / (L ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * L * n')))) ≤
      (6 * C₃ * L + 2 * L ^ 3 / c' + 2 * C₀ / c + 4 * C₀ + 4 * C₂ * L / c) * (α + n' + γ₀) := by
  obtain ⟨x, hx⟩ : ∃ x, x = α + n' + γ₀ := ⟨_, rfl⟩
  have hαx : α ≤ x := by linarith only [hx, hn, hγ]
  have hnx : n' ≤ x := by linarith only [hx, hα, hγ]
  have hx0 : 0 ≤ x := hα.trans hαx
  have h3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div, ← hx]
  have k1 : L ^ 3 * α + n' + γ₀ ≤ L ^ 3 * x := by
    have h4 := mul_le_mul_of_nonneg_right h3 (add_nonneg hn hγ)
    have h5 : L ^ 3 * x = L ^ 3 * α + L ^ 3 * (n' + γ₀) := by rw [hx]; ring
    linarith only [h4, h5]
  have k2 : 2 * (L ^ 3 * α + n' + γ₀) / c' ≤ 2 * L ^ 3 / c' * x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [k1]) hc'.le
  have k3 : 2 * (C₀ * α) / c ≤ 2 * C₀ / c * x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hαx hC₀]) hc.le
  have k4 : 4 * (C₀ * α) ≤ 4 * C₀ * x := by linarith only [mul_le_mul_of_nonneg_left hαx hC₀]
  have k5 : 2 * (C₂ * (2 * L * n')) / c ≤ 4 * C₂ * L / c * x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hnx (mul_nonneg hC₂ hL0)]) hc.le
  have k6 : 3 * (C₃ * (2 * L * n')) ≤ 6 * C₃ * L * x := by linarith only [mul_le_mul_of_nonneg_left hnx (mul_nonneg hC₃ hL0)]
  linarith only [k2, k3, k4, k5, k6]

/-- **The numbers of the small terms of `P(X)`.** For a constant `K` and a bound `β` there are `c₀` and `τ` such that for `c_h ≤ c₀` and small factors `λ`, `a` with `λE² ≤ τ` and
`aE² ≤ τ` the tail, the terms `ℜ`, the terms `𝔚` with the fields `φ + sδ`, `|s| < E²/c_h`, and the terms `𝖩` are at most `β`. -/
theorem exists_polymer_nums {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 < β) : ∃ c₀ τ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < τ ∧ ∀ {ch E lam a : ℝ}, 0 < ch → ch ≤ c₀ → 1 ≤ E →
    lam * E ^ 2 ≤ τ → a * E ^ 2 ≤ τ → K * lam * E ^ 2 ≤ β ∧ K * a * E ^ 2 ≤ β ∧ 1 < 2 * (E ^ 2 / ch) ∧
      2 * (K * E ^ 2 + (K * lam * E ^ 2 + K * a * E ^ 2)) / (E ^ 2 / ch) ≤ β ∧ K * (ch / E ^ 2) ≤ β := by
  have hK1 : 0 < K + 1 := by linarith only [hK]
  refine ⟨min 1 (β / (6 * (K + 1))), min 1 (β / (K + 1)), by positivity, min_le_left _ _, by positivity, ?_⟩
  intro ch E lam a hch hchc hE hl ha
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hE0 : 0 < E ^ 2 := by linarith only [hE2]
  have h6 : 6 * (K + 1) * ch ≤ β := (le_div_iff₀' (by positivity)).1 (hchc.trans (min_le_right _ _))
  have hch1 : ch ≤ 1 := hchc.trans (min_le_left _ _)
  have key : ∀ {x : ℝ}, x * E ^ 2 ≤ min 1 (β / (K + 1)) → K * x * E ^ 2 ≤ β ∧ K * x * E ^ 2 ≤ K * E ^ 2 := fun {x} hx => by
    have h1 : (K + 1) * (β / (K + 1)) = β := mul_div_cancel₀ β hK1.ne'
    have h2 := mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hK
    have h3 : 0 ≤ β / (K + 1) := (div_pos hβ hK1).le
    have h4 := mul_le_mul_of_nonneg_left ((hx.trans (min_le_left _ _)).trans hE2) hK
    exact ⟨by linarith only [h1, h2, h3], by linarith only [h4]⟩
  obtain ⟨a1, a2⟩ := key hl
  obtain ⟨b1, b2⟩ := key ha
  have hKch : 0 ≤ K * ch := mul_nonneg hK hch.le
  refine ⟨a1, b1, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ E ^ 2 / ch := (one_le_div hch).2 (hch1.trans hE2)
    linarith only [h1]
  · rw [div_le_iff₀ (div_pos hE0 hch), mul_div_assoc']
    refine (le_div_iff₀ hch).2 ?_
    have h1 : 2 * (K * E ^ 2 + (K * lam * E ^ 2 + K * a * E ^ 2)) * ch ≤ 6 * (K * E ^ 2) * ch := mul_le_mul_of_nonneg_right (by linarith only [a2, b2]) hch.le
    have h2 := mul_le_mul_of_nonneg_right h6 hE0.le
    have h3 := mul_nonneg hch.le hE0.le
    have h4 : 6 * (K + 1) * ch * E ^ 2 = 6 * (K * E ^ 2) * ch + 6 * (ch * E ^ 2) := by ring
    linarith only [h1, h2, h3, h4]
  · have h1 : ch / E ^ 2 ≤ ch := div_le_self hch.le hE2
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    linarith only [h2, h6, hKch, hch]

end WilsonLoop

end CoreLean

end
