module

public import CoreLean.BlockExtensionFinal

@[expose] public section

/-! # `def:unit-walks`(i): the local domains `𝔔_Γ`

`𝔔_Γ(□, 0) = 𝔔_Y(□, 0) ∩ {α + α₁ < c_Γ on □̃⁹}` and `𝔔_Γ(□, r) = 𝔔_Y(□, r)` for `r ≥ 1` (`QGam`). It is a family of local
domains if `𝔔_Y` is one and `c_Γ ≤ 1/256` (the remark after `def:unit-walks`: the new condition is one more strict
inequality of the same kind, `qSmall_open`), and `𝔔_Γ ⊆ 𝔔_Y`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Filter Lattices

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- `𝔔_Γ ⊆ 𝔔_Y`. -/
lemma qGam_sub_QY (G : GaugeGroup N) (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QGam (hM := hM) (hR := hR) G ccube cE RX cGam q r ⊆ QY (hM := hM) (hR := hR) G ccube cE RX q r := by
  intro Φ h
  unfold QGam at h
  split_ifs at h with h0
  · subst h0
    exact h.1
  · exact h

/-- `𝔔_Γ(□, 0) ⊆ 𝔔_small(c_Γ)` on `□̃⁹`. -/
lemma qGam_zero_sub (G : GaugeGroup N) (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (q : Cube S hM hR) :
    QGam (hM := hM) (hR := hR) G ccube cE RX cGam q 0 ⊆ QSmall G cGam 9 q := by
  intro Φ h
  unfold QGam at h
  rw [if_pos rfl] at h
  exact h.2

/-- **`𝔔_Γ` is a family of local domains** if `𝔔_Y` is one and `c_Γ ≤ 1/256`. -/
theorem qGam_localDomains {G : GaugeGroup N} (hG : G.LieInput) {ccube cE cGam : ℝ} (hc : cGam ≤ 1 / 256) (RX : ℕ)
    (hY : IsLocalDomains G (QY (hM := hM) (hR := hR) G ccube cE RX)) :
    IsLocalDomains G (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) := by
  refine ⟨fun q r Φ Φ' hEq => ?_, fun q r U v hv hmem => ?_⟩
  · unfold QGam
    split_ifs with h0
    · subst h0
      have hY0 := hY.1 q 0 Φ Φ' hEq
      exact ⟨fun h => ⟨hY0.1 h.1, qSmall_local hEq h.2⟩, fun h => ⟨hY0.2 h.1, qSmall_local' hEq h.2⟩⟩
    · exact hY.1 q r Φ Φ' hEq
  · unfold QGam at hmem ⊢
    split_ifs with h0
    · rw [if_pos h0] at hmem
      subst h0
      filter_upwards [hY.2 q 0 U v hv hmem.1, qSmall_open hG hc 9 q U hv hmem.2] with v' h1 h2 hv'
      exact ⟨h1 hv', h2 hv'⟩
    · rw [if_neg h0] at hmem
      exact hY.2 q r U v hv hmem

end WalkFamilies
end CoreLean

end
