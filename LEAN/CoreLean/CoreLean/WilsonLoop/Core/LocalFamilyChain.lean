module

public import CoreLean.WilsonLoop.Core.LevelMinimalOrbit

/-!
# Families of terms along the chain of tori, with a condition on each torus

[WL] `lem:infinite-volume`(ii) is about families of terms on the tori `𝕋_m, 𝕋_{m+1}, …` of the chain
of a step which agree on the small domains, and which give, on each torus, a function of the step.
The families of order zero (`ZeroCouplingSetting.HasNormalisationFamilyChain`), the families of
regular terms which give functions of the unit fields (`ZeroCouplingSetting.HasFamilyChain`), and
the families which the induction on the levels carries (`Core/LevelFamilyIdentity.lean`) differ only
in the condition on each torus.  This file has the common notion, for an arbitrary condition `Φ`,
and what does not depend on `Φ`: consequences of the condition, and other constants.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasLocalFamilyChain`: families of terms along the chain,
  with given numbers and constants, which satisfy a condition `Φ` on each torus and agree on the
  small domains.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasLocalFamilyChain.imp`, `HasLocalFamilyChain.mono`:
  weaker conditions; smaller radii `α₀`, `α₁` and a larger bound `E₀`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.hasNormalisationFamilyChain_iff`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.hasFamilyChain_iff`: the two notions above are cases.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasFamilyChain.mono`.

## Implementation notes

* The families are `LocalRegularTerms`, without the covariance of the sum `def:regular-terms`(iv).
  With the covariance in `Φ` they are families of regular terms
  (`LocalRegularTerms.toRegularTerms`).
* The pair setting is an argument of `Φ`, since the covariance of the sum and the small minimal
  configurations are read in it.

## References

* [WL] `lem:infinite-volume`(ii), `lem:zero-coupling-family`.
* Core `def:regular-terms`, `eq:small-domain-agreement`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **Families of terms along the chain which satisfy `Φ` and agree on the small domains** ([WL]
`lem:infinite-volume`(ii)), with the numbers `K` and the constants `α`: when the block size `L^e` is
above the threshold of the numbers, for every torus `𝕋_m` of the chain there are on the tori
`𝕋_m, 𝕋_{m+1}, …` families of terms of the level `j + 1` with the clauses of `def:regular-terms`
other than the covariance of the sum (`LocalRegularTerms`), in the pair settings
of the numbers (`levelPairSetting`), such that the family of each torus satisfies the condition
`Φ m Q 𝐄` of the torus `𝕋_m`, and the families of two consecutive tori agree on the small domains
(`Cover.AgreeOnSmallDomains`).

`Φ` says which function the sum of the family gives, and where; it contains the covariance of the
sum when it is asked for. -/
def HasLocalFamilyChain (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) {n : ℕ} (j : Fin (n + 1))
    (Φ : ∀ m : ℕ, PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) →
      TermFamily (N := N) (P.levelSeqDom n m j j.is_le) → Prop) : Prop :=
  ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
    ∃ T : ∀ i : ℕ, LocalRegularTerms (P.levelPairSetting K.A hM n (m + i) j j.is_le) (j + 1)
        α.α₀ α.α₁ α.E₀ K.κ,
      (∀ i, Φ (m + i) (P.levelPairSetting K.A hM n (m + i) j j.is_le) (T i).E) ∧
      ∀ i, AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + i) j j.is_le)
        (P.levelPairSetting K.A hM n (m + i) j j.is_le)
        (P.levelPairSetting K.A hM n (m + (i + 1)) j j.is_le) (j + 1) α.α₀ α.α₁ (T i).E
        (T (i + 1)).E

variable {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
  {α α' : RegularFamilyConstants} {n : ℕ} {j : Fin (n + 1)}
  {Φ Φ' : ∀ m : ℕ, PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) →
    TermFamily (N := N) (P.levelSeqDom n m j j.is_le) → Prop}

/-- Families along the chain which satisfy `Φ` satisfy every consequence of `Φ`. -/
theorem HasLocalFamilyChain.imp (h : P.HasLocalFamilyChain K α j Φ)
    (hΦ : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
      ∀ T : LocalRegularTerms (P.levelPairSetting K.A hM n m j j.is_le) (j + 1)
        α.α₀ α.α₁ α.E₀ K.κ, Φ m (P.levelPairSetting K.A hM n m j j.is_le) T.E →
          Φ' m (P.levelPairSetting K.A hM n m j j.is_le) T.E) :
    P.HasLocalFamilyChain K α j Φ' := fun hM m ↦
  let ⟨T, hT, hag⟩ := h hM m
  ⟨T, fun i ↦ hΦ hM _ _ (hT i), hag⟩

/-- Families along the chain are families with smaller radii `α₀`, `α₁` and a larger bound `E₀`. -/
theorem HasLocalFamilyChain.mono (h : P.HasLocalFamilyChain K α j Φ) (h₀ : α'.α₀ ≤ α.α₀)
    (h₁ : α'.α₁ ≤ α.α₁) (hE : α.E₀ ≤ α'.E₀) : P.HasLocalFamilyChain K α' j Φ := fun hM m ↦
  let ⟨T, hT, hag⟩ := h hM m
  ⟨fun i ↦ (T i).mono h₀ h₁ hE, hT, fun i ↦ (hag i).mono h₀ h₁⟩

/-- The families of order zero along the chain (`HasNormalisationFamilyChain`) are the case in which
`Φ` is the identity at the small minimal configurations (`IsNormalisationFamily`). -/
theorem hasNormalisationFamilyChain_iff : P.HasNormalisationFamilyChain K α j ↔
    P.HasLocalFamilyChain K α j fun _ Q E ↦ ∃ const, IsNormalisationFamily Q E const := by
  refine forall₂_congr fun hM m ↦ exists_congr fun T ↦ ?_
  exact ⟨fun ⟨const, h⟩ ↦ ⟨fun i ↦ ⟨const i, h.isNormalisationFamily i⟩, h.agree⟩, fun ⟨h, hag⟩ ↦
    let ⟨const, h⟩ := Classical.skolem.1 h
    ⟨const, h, hag⟩⟩

/-- The families of regular terms along the chain which give functions `f_m` (`HasFamilyChain`) are
the case in which `Φ` is the covariance of the sum with the identity near `0` (`IsFamilyOf`). -/
theorem hasFamilyChain_iff {f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ} : P.HasFamilyChain K α j f ↔
    P.HasLocalFamilyChain K α j fun m Q E ↦
      SumCovariant Q (j + 1) α.α₀ α.α₁ E ∧ ∃ const, IsFamilyOf (f m) E const := by
  refine forall₂_congr fun hM m ↦ ?_
  constructor
  · rintro ⟨T, const, h⟩
    exact ⟨fun i ↦ (T i).toLocalRegularTerms,
      fun i ↦ ⟨(T i).sumCovariant, const i, h.isFamilyOf i⟩, h.agree⟩
  · rintro ⟨T, h, hag⟩
    obtain ⟨const, hc⟩ := Classical.skolem.1 fun i ↦ (h i).2
    exact ⟨fun i ↦ (T i).toRegularTerms (h i).1, const, hc, hag⟩

/-- Functions given by families of regular terms along the chain are given by families with smaller
radii `α₀`, `α₁` and a larger bound `E₀`. -/
theorem HasFamilyChain.mono {f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ} (h : P.HasFamilyChain K α j f)
    (h₀ : α'.α₀ ≤ α.α₀) (h₁ : α'.α₁ ≤ α.α₁) (hE : α.E₀ ≤ α'.E₀) : P.HasFamilyChain K α' j f :=
  hasFamilyChain_iff.2 <| ((hasFamilyChain_iff.1 h).imp fun _ _ _ ⟨hc, hf⟩ ↦
    ⟨hc.mono h₀ h₁, hf⟩).mono h₀ h₁ hE

end ZeroCouplingSetting

end CoreLean.WilsonLoop
