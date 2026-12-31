module

public import CoreLean.WilsonLoop.Core.LevelPrefactor

/-!
# The order-zero sum of a step is the logarithm of the normalisation of its level

## Main result

`ZeroCouplingSetting.exists_levelNormalisationStep` gives one threshold for all levels
and tori of a chain. Its conclusion `LevelNormalisationStep.total` gives the clause of
`IsNormalisationFamilyOn` with `levelZeroConstant` at one configuration.

## Proof

A family with the order-zero identity of a step sums to the number `zeroTotal` of the step
(`FluctStep.ZeroIdentity.total_eq_zeroTotal`), which is `log Z^{(j)}(U) - levelZeroConstant`
by `exists_levelPrefactor` (`Core/LevelPrefactor.lean`), a statement on Gaussian integrals and
determinants alone.

## References

[WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`, `eq:zero-coupling-family`.
Core `eq:unit-form`, `lem:jacobian-factor`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge RetainedUnit
  GaugeGroup WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ZeroCouplingSetting

open RetainedSmallField SeqDom RetainedVariational

variable {L : ℕ} (P : ZeroCouplingSetting G L)

/-- The comparison at a single regular configuration ([WL] `lem:zero-coupling-family`).
The integral is written in the free variables of `gaussianNormalisation_eq`, with quadratic form
`C* Δ C`. -/
structure LevelNormalisationStep (n m j : ℕ) (hj : j ≤ n) (U : GField G (P.chainScales n m).size)
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (γr gauss : ℝ) : Prop where
  /-- No volume factor is lost in passing to functions on the free bonds. -/
  gaussian : gauss = ∫ A, Real.exp (-unitRealForm G.lieInput_of_compactSpace
    (P.levelUnitData n m j hj U.toConfig) (P.levelSets n m j hj).starBonds A / 2)
  /-- The normalisation is positive. -/
  pos : 0 < P.levelNormalisation n m j hj U.toConfig
  /-- The clause of `IsNormalisationFamilyOn` at `U`. -/
  total : P.levelTotal n m j hj E U.toConfig =
    (Real.log (P.levelNormalisation n m j hj U.toConfig) : ℂ) - P.levelZeroConstant n m j hj γr

variable {P} in
/-- A family whose total at `U` is the constant of `LevelPrefactor` gives the comparison with the
normalisation at `U` ([WL] `lem:zero-coupling-family`). -/
theorem LevelPrefactor.levelNormalisationStep {n m j : ℕ} {hj : j ≤ n}
    {U : GField G (P.chainScales n m).size} {E : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {γr gauss : ℝ} {c : ℂ} (h : P.LevelPrefactor n m j hj U γr gauss c)
    (hE : P.levelTotal n m j hj E U.toConfig = c) :
    P.LevelNormalisationStep n m j hj U E γr gauss :=
  ⟨h.gaussian, h.pos, hE.trans h.eq_log_sub⟩

/-- **Comparison of a torus step with the normalisation of its level** ([WL]
`lem:zero-coupling-family`). One regularity threshold works for the entire chain.
We derive `CastsTo` from the identification of the sequence and the background, so no
separate agreement of the reference fields or of logarithm radii is required. -/
theorem exists_levelNormalisationStep [ConnectedSpace G.carrier] :
    ∃ β > (0 : ℝ),
      ∀ {n m j : ℕ} (hj : j ≤ n) {α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj),
      ∀ {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
        {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} {ρ : RefNumbers}
        {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
        {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
        {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
        (eS : 𝒢.S = P.levelSeqDom n m j hj), 𝒢.Λ = univ → 𝒢.ΩD = univ →
        𝒢.D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom hj).trans
          (congrArg SequenceAverages.N0 eS.symm)) →
        ∀ E : TermFamily (N := N) (P.levelSeqDom n m j hj),
          X.ZeroIdentity (eS.symm ▸ E) →
            P.LevelNormalisationStep n m j hj U E 𝔫.F.γr X.gauss := by
  obtain ⟨β, hβ, h⟩ := P.exists_levelPrefactor
  refine ⟨β, hβ, ?_⟩
  intro n m j hj α hα hαβ U hU hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k mM ρ α₀ α₁ E₀ 𝔫
    𝒢 𝒞 X eS hΛ hΩ hbg E hid
  refine (h hj hα hαβ U hU X eS hΛ hΩ hbg).levelNormalisationStep ?_
  have eh : hG = G.lieInput_of_compactSpace := Subsingleton.elim _ _
  subst hG
  rw [P.levelTotal_eq_finsum_of_eq eS E U.toConfig hbg]
  exact hid.total_eq_zeroTotal

end ZeroCouplingSetting

end CoreLean.WilsonLoop
