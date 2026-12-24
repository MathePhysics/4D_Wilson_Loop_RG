module

public import CoreLean.CoverOrbit

@[expose] public section

/-! # Pulled-back pairs

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:polarisation-covering`: "the pairs `q` of `𝔘^c_j(X; α₀, α₁)` whose pull-back
`q ∘ p`, the pair on `X'` with the values of `q` at the images, lies in `𝔘^c_j(X'; α₀, α₁)`", and in the proof "so does
the pull-back of the first".

The pull-back `q ∘ p` of a pair on `X` to a set `X'` is the restriction to `X'` of the pulled-back configuration and
form of the pair (`pullPair`); at the bonds of `X'`, whose images are bonds of `X` when `p(X') ⊆ X`, it has the values of
`q` at the images. The pair of a pulled-back configuration with its current on `X'` is the pull-back of the pair on `X`
(`currentPair_pull`): the configuration and the current of `U ∘ p` at a bond are those of `U` at the image
(`current_pullC`), and the covering map sends the fine points of `𝕋'` to those of `𝕋` (`ef_cover`).
* `ef_cover`, `pullPair`, `red_mem_fineSet`, `currentPair_pull`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S S' : SeqDom} {d : ℕ}

/-- **The covering map on the fine points.** -/
lemma ef_cover (hc : IsCover S S' d) (x : Site (SequenceAverages.N0 S')) :
    torCovT (coverMul hc) (S'.ef x) = S.ef (criticalRegularPeriodReduction (coverDvd hc 0) x) := by
  obtain ⟨L', h1, h2, k', mT', h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩ := S'
  obtain ⟨hL, hk, hmM, hmT⟩ := hc
  simp only at hL hk hmT
  subst hL hk hmT
  exact torCovT_emb S.Lpos (SequenceAverages.N0_eq S) _ _ x

/-- **The pull-back `q ∘ p` of a pair on `X` to `X'`.** -/
def pullPair (hc : IsCover S S' d) {X : Set (Tor (ellT S.L S.mT))} (X' : Set (Tor (ellT S'.L S'.mT)))
    (q : PairOn (N := N) S X) : PairOn (N := N) S' X' :=
  restrictPair S' X' (pullC (coverDvd hc 0) (pairConfig S q)) (pullF1 (coverDvd hc 0) (formValue S X q.2))

omit [NeZero N] in
/-- The images of the fine points of `X'` are fine points of `p(X')`. -/
lemma red_mem_fineSet (hc : IsCover S S' d) {X' : Set (Tor (ellT S'.L S'.mT))} {x : Site (SequenceAverages.N0 S')}
    (hx : x ∈ fineSet S' X') :
    criticalRegularPeriodReduction (coverDvd hc 0) x ∈ fineSet S (torCovT (coverMul hc) '' X') := by
  show S.ef (criticalRegularPeriodReduction (coverDvd hc 0) x) ∈ torCovT (coverMul hc) '' X'
  rw [← ef_cover hc]
  exact ⟨_, hx, rfl⟩

omit [NeZero N] in
/-- **The pair of the pull-back is the pull-back of the pair.** -/
theorem currentPair_pull (hc : IsCover S S' d) (hG : G.LieInput) (X' : Set (Tor (ellT S'.L S'.mT)))
    (U : Config N (SequenceAverages.N0 S)) :
    currentPair S' hG X' (pullC (coverDvd hc 0) U) =
      pullPair hc X' (currentPair S hG (torCovT (coverMul hc) '' X') U) := by
  classical
  set X := torCovT (coverMul hc) '' X' with hXd
  have hb : ∀ μ x, x ∈ bondsOf (fineSet S' X') μ →
      (μ, criticalRegularPeriodReduction (coverDvd hc 0) x) ∈ supportBondSet S (fineSet S X) := by
    intro μ x hx
    refine ⟨red_mem_fineSet hc hx.1, ?_⟩
    rw [← red_unit (coverDvd hc 0), ← red_add]
    exact red_mem_fineSet hc hx.2
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨⟨μ, x⟩, hx⟩ := b
    show pullC (coverDvd hc 0) U μ x = pullC (coverDvd hc 0) (pairConfig S (currentPair S hG X U)) μ x
    show U μ _ = supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U) μ _
    unfold supportedConfigValue
    simp only [hb μ x hx, ↓reduceDIte]
    rfl
  · obtain ⟨⟨μ, x⟩, hx⟩ := b
    show current (aC S') hG (pullC (coverDvd hc 0) U) μ x =
      pullF1 (coverDvd hc 0) (formValue S X (restrictForm S X (current (aC S) hG U))) μ x
    have haC : aC S' = aC S := by
      unfold aC a0; rw [hc.hL, hc.hk]
    rw [haC, current_pullC]
    show current (aC S) hG U μ _ = formValue S X (restrictForm S X (current (aC S) hG U)) μ _
    unfold formValue
    simp only [hb μ x hx, ↓reduceDIte]
    rfl

end Cover
end CoreLean

end
