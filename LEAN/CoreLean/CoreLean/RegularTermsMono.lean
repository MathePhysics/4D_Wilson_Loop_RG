module

public import CoreLean.DT1
public import CoreLean.RetainedRegularTerms
public import CoreLean.OldFamily

@[expose] public section

/-! # A family of regular terms is one for smaller constants `α₀`, `α₁`

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`: "Replacing `α₀` and `α₁` by `min{α₀, a₆}` and
`min{α₁, a₆}`, which keeps `𝐄` a family of regular terms, the spaces decreasing". The spaces `𝔘^c_j(X; α₀, α₁)` increase
with the constants (`pairSpace_mono`), and every clause of `def:regular-terms` passes to a subset of the spaces: (i), (ii),
(iii), (vi), (vii) are statements about the pairs of the space, and (iv), (v) have the membership in the spaces among their
hypotheses (`RegularTerms.mono`, the same terms).
For a family of old terms the class of the pairs is cut with the smaller space (`TermDomain.mono`, `OldFamily.mono`).
* `HolomorphicOnPairs.mono`, `RegularTerms.mono`, `TermDomain.mono`, `OldFamily.mono`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
theorem HolomorphicOnPairs.mono {X : Set (Tor (ellT S.L S.mT))} {f : PairOn (N := N) S X → ℂ}
    {𝔇 𝔇' : Set (PairOn (N := N) S X)} (h : HolomorphicOnPairs S G f 𝔇) (h' : 𝔇' ⊆ 𝔇) :
    HolomorphicOnPairs S G f 𝔇' :=
  let ⟨O, hO, hmem, hF⟩ := h
  ⟨O, hO, fun q hq => hmem q (h' hq), hF⟩

/-- **The same terms are a family of regular terms with smaller constants `α₀' ⩽ α₀`, `α₁' ⩽ α₁`.** -/
def RegularTerms.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁)
    (T : RegularTerms Q j α₀ α₁ E₀ κ) : RegularTerms Q j α₀' α₁' E₀ κ where
  E := T.E
  holo X hX z hz := (T.holo X hX z hz).mono (pairSpace_mono h0 h1)
  gauge_inv X hX z hz q hq := T.gauge_inv X hX z hz q (pairSpace_mono h0 h1 hq)
  bound X hX z hz q hq := T.bound X hX z hz q (pairSpace_mono h0 h1 hq)
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX =>
      h r B hB hBn U hU (fun X hXd => pairSpace_mono h0 h1 (hX X hXd))
        (fun X hXd => pairSpace_mono h0 h1 (hrX X hXd))⟩
  grid_covariant t ht X hX hsm z hz q hq htq :=
    T.grid_covariant t ht X hX hsm z hz q (pairSpace_mono h0 h1 hq) (pairSpace_mono h0 h1 htq)
  perm_covariant P hP X hX z hz q hq hq1 hq2 hPq :=
    T.perm_covariant P hP X hX z hz q (pairSpace_mono h0 h1 hq) hq1 hq2 (pairSpace_mono h0 h1 hPq)
  interior_local X hX z hz q hq q' hq' he hi :=
    T.interior_local X hX z hz q (pairSpace_mono h0 h1 hq) q' (pairSpace_mono h0 h1 hq') he hi

@[simp] theorem RegularTerms.mono_E {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} (h0 : α₀' ≤ α₀)
    (h1 : α₁' ≤ α₁) (T : RegularTerms Q j α₀ α₁ E₀ κ) : (T.mono h0 h1).E = T.E := rfl

/-- **The class of the pairs for smaller constants**: the pairs of the class in the smaller space, with the same arguments. -/
def TermDomain.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' : ℝ} (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁)
    (𝔡 : TermDomain Q j α₀ α₁) : TermDomain Q j α₀' α₁' where
  set X := 𝔡.set X ∩ pairSpace₂ Q j X α₀' α₁'
  arg := 𝔡.arg
  set_sub _ _ hq := hq.2
  interior_mem X q hq q' hq' he hi := ⟨𝔡.interior_mem X q hq.1 q' (pairSpace_mono h0 h1 hq') he hi, hq'⟩
  gauge_mem X q hq w hw h := ⟨𝔡.gauge_mem X q hq.1 w hw (pairSpace_mono h0 h1 h), h⟩
  over X := {p | p ∈ 𝔡.over X ∧ p.1 ∈ pairSpace₂ Q j X α₀' α₁'}
  over_set X q U h := ⟨𝔡.over_set X q U h.1, h.2⟩
  over_interior X q U h q' hq' he hi := ⟨𝔡.over_interior X q U h.1 q' (pairSpace_mono h0 h1 hq') he hi, hq'⟩
  over_gauge X q U h w hw hq := ⟨𝔡.over_gauge X q U h.1 w hw (pairSpace_mono h0 h1 hq), hq⟩
  trivial_arg := 𝔡.trivial_arg
  arg_interior := 𝔡.arg_interior
  move_mem X hX q U ha A' hR A ψ hA hψ hF hψ1 hψ2 A'' h := by
    have hm : min α₀' α₁' ≤ min α₀ α₁ := min_le_min h0 h1
    exact ⟨𝔡.move_mem X hX q U ha A' (hR.mono (div_le_div_of_nonneg_right h0 two_pos.le) (div_le_div_of_nonneg_right h1 two_pos.le)
      (div_le_div_of_nonneg_right h0 two_pos.le)) A ψ hA hψ ⟨hF.sup.trans hm, hF.grad.trans hm, hF.holder.trans hm⟩ (hψ1.trans hm)
      (hψ2.trans hm) A'' (h.mono h0 h1 h0), U, A'', h⟩

/-- **The same terms are a family of old terms with smaller constants `α₀' ⩽ α₀`, `α₁' ⩽ α₁`.** -/
def OldFamily.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁)
    (T : OldFamily Q j α₀ α₁ E₀ κ) : OldFamily Q j α₀' α₁' E₀ κ where
  dom := T.dom.mono h0 h1
  E := T.E
  holo X hX z hz _ c r f hf U hm := T.holo X hX z hz c r f hf U fun w hw => ⟨(hm w hw).1.1, (hm w hw).2⟩
  gauge_inv X hX z hz q hq := T.gauge_inv X hX z hz q hq.1
  bound X hX z hz q hq := T.bound X hX z hz q hq.1
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h r B hB hBn U hU (fun X hXd => (hX X hXd).1) fun X hXd => (hrX X hXd).1⟩
  grid_covariant t ht X hX hsm z hz q U hq htq := T.grid_covariant t ht X hX hsm z hz q U hq.1 htq.1
  perm_covariant P hP X hX z hz q U hq hq1 hq2 hPq := T.perm_covariant P hP X hX z hz q U hq.1 hq1 hq2 hPq.1
  interior_local X hX z hz q hq q' hq' he hi := T.interior_local X hX z hz q hq.1 q' hq'.1 he hi

@[simp] theorem OldFamily.mono_E {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} (h0 : α₀' ≤ α₀)
    (h1 : α₁' ≤ α₁) (T : OldFamily Q j α₀ α₁ E₀ κ) : (T.mono h0 h1).E = T.E := rfl

end RetainedSmallField
end CoreLean

end
