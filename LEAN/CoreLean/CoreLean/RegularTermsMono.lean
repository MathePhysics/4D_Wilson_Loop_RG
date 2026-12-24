module

public import CoreLean.DT1
public import CoreLean.RetainedRegularTerms

@[expose] public section

/-! # A family of regular terms is one for smaller constants `α₀`, `α₁`

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`: "Replacing `α₀` and `α₁` by `min{α₀, a₆}` and
`min{α₁, a₆}`, which keeps `𝐄` a family of regular terms, the spaces decreasing". The spaces `𝔘^c_j(X; α₀, α₁)` increase
with the constants (`pairSpace_mono`), and every clause of `def:regular-terms` passes to a subset of the spaces: (i), (ii),
(iii), (vi), (vii) are statements about the pairs of the space, and (iv), (v) have the membership in the spaces among their
hypotheses (`RegularTerms.mono`, the same terms).
* `HolomorphicOnPairs.mono`, `RegularTerms.mono`. -/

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

end RetainedSmallField
end CoreLean

end
