module

public import CoreLean.WilsonLoop.Core.CoverStepTerms
public import CoreLean.WilsonLoop.Core.LevelSmallFieldStep
public import CoreLean.WilsonLoop.Core.OrderZeroStep

/-!
# The small-field step and its order zero at the levels of the chain

The first family of a step has a part of order zero, whose total is the logarithm of the
normalisation of the fluctuation measure ([WL] `lem:zero-coupling-family`).  The statement on it
holds for the step of Core `thm:small-field-step` if `c_Γ` and `γ` are small enough
(`WalkFamilies.zero_order_step`).  That the steps on two tori agree on the small domains needs one
more threshold for `γ` (`WalkFamilies.old_space_region`).  This file chooses the numbers of the
levels of the chain below these thresholds too, so that all the statements hold for the same step,
with the same constants.

## Main definitions

* `ZeroCouplingSetting.HasLevelSteps`: the steps at a level of all the tori of the chain, with the
  same numbers and potentials.

## Main statements

* `ZeroCouplingSetting.exists_levelStep`: **`thm:small-field-step` at all the levels of the chain,
  with the families of order zero of its steps**, for the cut-off of the construction and couplings
  and thresholds of a small step.

## Implementation notes

* **The order zero is in the coordinates of the step.**  `FluctStep.ZeroOrderStep` gives the sum of
  the family through the Gaussian integral of the step and the numbers `𝗓_c`, not through the
  normalisation `Z^{(j)}` of [WL] `eq:zero-coupling-family`, and it does not contain the covariance
  of the sum (`def:regular-terms`(iv)).  The identity with `log Z^{(j)}` on the regular minimal
  configurations is `exists_levelNormalisationStep` (`Core/LevelNormalisationStep.lean`), and the
  covariance follows from it (`HasNormalisationFamilyChainOn.sumCovariant`).

## References

* Core `thm:small-field-step`; [WL] `lem:zero-coupling-family`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The steps at a level of all the tori of the chain** (Core `thm:small-field-step`, [WL]
`lem:zero-coupling-family`), for thresholds `ϑ`, with the numbers `𝔫` and the potentials `𝒱`, which
are the same for all the tori `𝕋_m`: for all data with `B₃ ε₁ ≤ c_loc` and all couplings of a small
step (`IsStepRegime γ C`) with full old families there is a step with the cut-off
`stepCutoff ϑ j` at every bond for which
* the bound of the new family is `E₀`,
* the statement on the order zero holds (`FluctStep.ZeroOrderStep`): of [WL]
  `lem:zero-coupling-family` it has the identity with the Gaussian integral and the numbers `𝗓_c` of
  the step in place of `Z^{(j)}`, and not the covariance of the sum (`def:regular-terms`(iv)),
* grid maps carry the pairs of the spaces at the old scales to such pairs
  (`FluctStep.OldSpaceRegion`, for the agreement of two tori), and
* the conclusions of `thm:small-field-step` hold if the data have `ε₁ = 0` (`StepTheorem`). -/
def HasLevelSteps (P : ZeroCouplingSetting G L) (𝔰 : LevelStepNumbers G L)
    (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e) (α : RegularFamilyConstants) (cloc γ C : ℝ) (ϑ : ℕ → ℝ)
    {n j : ℕ} (hj : j ≤ n) (𝔫 : FluctNums)
    (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν
      𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀) : Prop :=
  ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
      𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
    (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
      α.α₀ α.α₁ α.E₀) {g : ℕ → ℝ}, IsStepRegime γ C ϑ g → 𝒞.g = g j →
    (∀ i, (𝒞.T i).IsFull) → ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
      (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧ X.ZeroOrderStep ∧
      X.OldSpaceRegion ∧ (D.ε₁ = 0 → StepTheorem X 𝒱)

/-- **Core `thm:small-field-step` at the levels of the chain, with the families of order zero in the
coordinates of the step**, for a compact connected group with simple Lie algebra and odd `L ≥ 49`.
There are numbers `𝔰`, with any `B_r ≥ 1`, such that for every `c > 0`, in every setting of the
regime, there are constants `α` with `M (ᾱ₀ + ᾱ₁) ≤ c`, and `c_loc, γ, C > 0`, with the following
property. For every threshold `0 < ϑ_j ≤ γ` and every level `j + 1` there are numbers `𝔫` with
`ε^f = ϑ_j` and the radius `r_M` of `𝔰`, and potentials `𝒱`, for which there are steps on all the
tori `𝕋_m` (`HasLevelSteps`). -/
theorem exists_levelStep [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) {Br : ℝ} (hBr : 1 ≤ Br) :
    ∃ 𝔰 : LevelStepNumbers G L, 𝔰.K.A.Br = Br ∧ ∀ c > (0 : ℝ),
      ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
        (α : RegularFamilyConstants) (cloc γ C : ℝ),
        (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ 0 < cloc ∧ 0 < γ ∧ 0 < C ∧
        ∀ {ϑ : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n), 0 < ϑ j → ϑ j ≤ γ →
          ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
            (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF
            cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
            𝔫.εf = ϑ j ∧ 𝔫.rM = 𝔰.rM ∧ P.HasLevelSteps 𝔰 hM α cloc γ C ϑ hj 𝔫 𝒱 := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨P₀, hβ, hP₀, hgrid⟩ := exists_good_gridGood (G := G) (refSeqDom L hL h3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨c₀, hc₀, γ₀, hγ₀, hzero⟩ := zero_order_step G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier (hsimple.simpleLie _) NeZero.one_le (refSeqDom L hL h3)
    (show 28 ≤ L by omega) P₀ hP₀ (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
  obtain ⟨γ₁, hγ₁, hold⟩ := old_space_region G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL h3) P₀ hP₀
    (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
  obtain ⟨𝔰, rfl, -, hBr', H⟩ := exists_levelStepNumbers hL h49 hsimple hP₀
    (by rw [hβ]; norm_num) hgrid le_rfl hBr hc₀ (lt_min hγ₀ hγ₁)
  refine ⟨𝔰, hBr', fun c hc ↦ ?_⟩
  filter_upwards [H c hc] with P ⟨hM, α, cloc, γ, C, hα, hP, _⟩
  refine ⟨hM, α, cloc, γ, C, hα, hP.cloc_pos, hP.γ_pos, hP.C_pos, fun {ϑ n j} hj hϑ hϑγ ↦ ?_⟩
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, hX⟩ := hP.exists_fluctStep hj hϑ hϑγ
  refine ⟨𝔫, 𝒱, hε, hr, fun m D hD 𝒞 g hg hgj hful ↦ ?_⟩
  obtain ⟨X, hχ, hR, hE, hthm⟩ := hX m D hD 𝒞 hg hgj hful
  have hϱ := 𝔰.hasNumbers.layer_eq ▸ 𝔰.K.isAdmissible.ϱ_le
  have hmc := 𝔰.hasNumbers.mc_eq ▸ 𝔰.K.A.two_mul_pow_mc_le_blockThreshold.trans hM
  exact ⟨X, hχ, hE, hzero X 𝒱 𝔰.Ct_pos.le (zero_le_one.trans 𝔰.one_le_Cs) hF
    (hγ.trans (min_le_left _ _)) hϱ hmc rfl hR (half_le_self α.α₀_pos.le),
    hold X (hγ.trans (min_le_right _ _)) hϱ hmc rfl hR, hthm⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
