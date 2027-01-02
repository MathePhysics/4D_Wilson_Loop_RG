module

public import CoreLean.WilsonLoop.Core.OldFamilyChain

/-!
# The fluctuation family on one torus

In Core `eq:step-family`, removing the determinant and Jacobian terms from the whole
family leaves the terms of the fluctuation integral. For [WL] `prop:coefficients`(i)
one needs the bound on these terms from Core `thm:fluctuation-integral`(iii).
Adding the separate bounds for the whole family and the family of order zero would
lose the factor given by the fluctuation threshold.

## Main statements

* `IsNormalisationFamilyOn.sumCovariant` proves covariance of the sum of the
  order-zero terms from the normalisation identity on one torus.
* `exists_isFamilyOf_fluct_difference` gives regular terms for the logarithm of the
  fluctuation integral near zero, with the given bound on the difference.

The second result is local in the torus index `m`. Agreement on small domains
in [WL] `lem:infinite-volume`(ii) enters when comparing moments on different
tori. The moment on a single torus only reads the second derivatives at zero,
so the additive constant drops out of [WL] `eq:polarisation-coefficient`.

## Implementation notes

The regularity radius for the current pairs may differ from the one for the two
identities. Only the covariance argument needs their minimum. Subtraction first
gives an identity of exponentials on the original regular set. Continuity at zero
then gives one additive complex constant on a neighbourhood of zero. An equality
of exponentials alone would allow the logarithms to differ by different multiples
of `2πi` on different components of the regular set.

## References

* [WL] `lem:zero-coupling-family`, `eq:beta-split`, `eq:polarisation-coefficient`
  and the finite-torus estimate in `prop:coefficients`(i).
* Core `def:regular-terms`(iv), `thm:small-field-step`(i), (iii), `eq:step-family`
  and `thm:fluctuation-integral`(iii).
-/

public section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- On a single torus, the sum of the order-zero terms is covariant under the
isometries of Core `def:regular-terms`(iv). The normalisation identity on the
regular minimal configurations is assumed here (expected from [WL]
`lem:zero-coupling-family`). Membership of the current pairs in the pair spaces
is assumed at a possibly different radius (expected from Core `lem:background-terms`).

Restricting both hypotheses to the smaller radius gives the normalisation identity
on all minimal configurations for sufficiently small data. The invariance of the
Gaussian normalisation then gives covariance of the sum. -/
theorem IsNormalisationFamilyOn.sumCovariant [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    {A : PairSettingNumbers P₀} (hA : A.IsAdmissible) (hM : A.blockThreshold ≤ L ^ P.e)
    {n m : ℕ} {j : Fin (n + 1)} {ρ ρ₀ α₀ α₁ E₀ κ : ℝ}
    (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    (hpair : ∀ U ∈ P.regularLevelSets ρ₀ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting A hM n m j j.is_le) (j + 1) X α₀ α₁)
    {Z : LocalRegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ}
    {c₀ : ℂ} (hz : P.IsNormalisationFamilyOn (P.regularLevelSets ρ j m) Z.E c₀) :
    SumCovariant (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ Z.E := by
  have hMc := A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  have hz' := hz.mono (regularLevelSets_mono (min_le_left ρ ρ₀) j m)
  have hN : IsNormalisationFamily (P.levelPairSetting A hM n m j j.is_le) Z.E c₀ :=
    hz'.isNormalisationFamily (R₀ := refSeqDom L P.odd_L A.three_le_L) rfl hA.good
      (.refl _) hA.ϱ_le hMc (lt_min hρ hρ₀) fun U hU ↦
        hpair U (regularLevelSets_mono (min_le_right ρ ρ₀) j m hU)
  exact hN.sumCovariant (R₀ := refSeqDom L P.odd_L A.three_le_L) rfl hA.good
    (.refl _) hA.ϱ_le hMc

/-- The difference in [WL] `eq:beta-split` gives the logarithm of the fluctuation
integral on one torus, up to an additive constant near zero. The regular family
has exactly the terms of `F` and retains its bound `B`, as needed for the
polarisation estimate in [WL] `prop:coefficients`(i). The two families being
subtracted may have different bounds and decay rates.

The whole regular family and its exponential identity are assumed here (expected
from Core `thm:small-field-step`(i), (iii)). The local order-zero terms and their
identity are assumed here (expected from [WL] `lem:zero-coupling-family`), as is
the current-pair condition of `IsNormalisationFamilyOn.sumCovariant` (expected
from Core `lem:background-terms`). The local terms with bound `B` and their
identification with the difference are assumed here (expected from Core
`thm:fluctuation-integral`(iii) and `eq:step-family`). -/
theorem exists_isFamilyOf_fluct_difference [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    {A : PairSettingNumbers P₀} (hA : A.IsAdmissible) {α₀ α₁ E₁ E₂ κ₁ κ₂ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hM : A.blockThreshold ≤ L ^ P.e) {n m : ℕ} (j : Fin (n + 1)) {ρ ρ₀ : ℝ}
    (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    (hpair : ∀ U ∈ P.regularLevelSets ρ₀ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting A hM n m j j.is_le) (j + 1) X α₀ α₁)
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {c c₀ : ℂ} {B : ℝ}
    (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le)
      (j + 1) α₀ α₁ E₁ κ₁)
    (Z : LocalRegularTerms (P.levelPairSetting A hM n m j j.is_le)
      (j + 1) α₀ α₁ E₂ κ₂)
    (F : LocalRegularTerms (P.levelPairSetting A hM n m j j.is_le)
      (j + 1) α₀ α₁ B κ)
    (hf : F.E = T.E - Z.E)
    (ht : P.IsStepFamilyOn g β χ (P.regularLevelSets ρ j m) T.E c)
    (hz : P.IsNormalisationFamilyOn (P.regularLevelSets ρ j m) Z.E c₀) :
    ∃ R : RegularTerms (P.levelPairSetting A hM n m j j.is_le)
        (j + 1) α₀ α₁ B κ, R.E = F.E ∧
      ∃ z, IsFamilyOf (P.levelFluctFunctional g β χ n m j) R.E z := by
  -- Use subtraction for covariance only. The bound is already part of `F`.
  have hZ := hz.sumCovariant hA hM hρ hρ₀ hpair
  have hF : SumCovariant (P.levelPairSetting A hM n m j j.is_le)
      (j + 1) α₀ α₁ F.E := by
    rw [hf, sub_eq_add_neg]
    exact T.sumCovariant.add hZ.neg
  -- The exponential identity still holds at radius `ρ`.
  have hfl : P.IsFluctFamilyOn g β χ (P.regularLevelSets ρ j m) F.E
      (Complex.exp c₀ * c) := by
    rw [hf]
    exact ht.isFluctFamilyOn_sub hz
  refine ⟨F.toRegularTerms hF, rfl, ?_⟩
  exact IsFluctFamilyOn.exists_isFamilyOf (T := F.toRegularTerms hF) P.odd_L hA
    hM hρ hα₀ hα₁ hfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
