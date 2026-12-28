module

public import CoreLean.LB1
public import CoreLean.USE0

@[expose] public section

/-! # `lem:unit-second-entry`, US1: the local domains `𝔔_{ΓX}`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, first paragraph: `𝔔'_Γ(□, r) ⊂ 𝔔_Y(□, r)` for all `(□, r)` with
`r ≠ R_W` or `□ ∉ 𝒟_n`, and `𝔔_Y(□, R_W) = 𝕋` for `R_W ∉ {0, R_X}`; so `𝔔_{ΓX}(□, r) ⊂ 𝔔_X(□, r)` (`qGamXT_sub_qXT`), and the
families on `𝔔_X` and on `𝔔'_Γ` are families on `𝔔_{ΓX}`. `𝔔_{ΓX}` is a family of local domains (`qGamXT_localDomains`),
and the pairs `(𝐔, 0)` of its quadruples lie in `𝔔'_Γ` (`qGamXT_reset`).
* `qGamXT_sub_qXT`, `qGamXT_sub_qGam'`, `qGamXT_sub_qvT`, `qGamXT_localDomains`, `qGamXT_reset`, `QGamXT_mono_γ`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}

omit [NeZero N] in
/-- **`𝔔_{ΓX} ⊂ 𝔔_X`** if `R_W ∉ {0, R_X}`. -/
lemma qGamXT_sub_qXT {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ β : ℝ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    (q : Cube S hM hR) (r : ℕ) :
    QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r ⊆
      QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r := by
  rintro Φ ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  unfold QGam' at h1
  split_ifs at h1 with h
  · have hr0 : ¬ r = 0 := h.1 ▸ hRW0
    have hrX : ¬ r = RX := h.1 ▸ hRWX
    unfold QY
    simp only [hr0, hrX, ↓reduceIte, Set.mem_univ]
  · unfold QGam at h1
    split_ifs at h1 with h0
    · exact h0 ▸ h1.1
    · exact h1

omit [NeZero N] in
lemma qGamXT_sub_qGam' {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ β : ℝ} (q : Cube S hM hR) (r : ℕ) :
    QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r ⊆
      QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r :=
  Set.inter_subset_left

omit [NeZero N] in
lemma qGamXT_sub_qvT {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ β : ℝ} (q : Cube S hM hR) (r : ℕ) :
    QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r ⊆
      QvT (hM := hM) (hR := hR) G ccube γ β q r :=
  Set.inter_subset_right

omit [NeZero N] in
/-- **`𝔔_{ΓX}` is a family of local domains.** -/
theorem qGamXT_localDomains (hG : G.LieInput) {ccube cE cGam cGam' : ℝ} (hc : ccube ≤ 1 / 256)
    (hc' : cGam' ≤ 1 / 256) (RX RW n : ℕ) (γ β : ℝ)
    (h𝔔 : IsLocalDomains G (QGam (hM := hM) (hR := hR) G ccube cE RX cGam)) :
    IsLocalDomains G (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) :=
  IsLocalDomains.inter (qGam'_localDomains hG hc' RX RW n h𝔔) (qvT_localDomains hG hc γ β)

omit [NeZero N] in
/-- **The pairs `(𝐔, 0)` of the quadruples of `𝔔_{ΓX}` lie in `𝔔'_Γ`.** -/
lemma qGamXT_reset {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ β : ℝ} (q : Cube S hM hR) (r : ℕ)
    (Φ : Quad S N) (hΦ : Φ ∈ QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r) :
    Quad.ofPair Φ.U 0 ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r :=
  (qGam'_U ccube cE RX cGam RW n cGam' q r Φ (Quad.ofPair Φ.U 0) rfl).1 hΦ.1

omit [NeZero N] in
/-- **`𝔔_{ΓX}` is monotone in `γ`.** -/
lemma QGamXT_mono_γ {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ γ' β : ℝ} (h : γ ≤ γ')
    (q : Cube S hM hR) (r : ℕ) :
    QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r ⊆
      QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ' β q r := by
  rintro Φ ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  unfold QvT at h2 ⊢
  split_ifs at h2 ⊢
  · exact ⟨h2.1, lt_of_lt_of_le h2.2 h⟩
  · exact h2

end WalkFamilies
end CoreLean

end
