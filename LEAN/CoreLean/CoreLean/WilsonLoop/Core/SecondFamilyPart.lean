module

public import CoreLean.WilsonLoop.Core.InnerExponent
public import CoreLean.WilsonLoop.Core.SecondFamilyPotentials

@[expose] public section

/-!
# The second family of regular terms as a part of the exponent

`prop:inner-exponent` (Core, `BALABAN_CORE.tex`), the hypothesis (b): the regular terms of the second family, with their coefficients, are a part of the
exponent by `cor:second-family-background`.

* `isExponentPart_second`: the part, for the minimal configurations `V(A)` for the moved data.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open BlockFormDirichlet Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational Contracted Contracted.Grid WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ E' : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- **The second family as a part of the exponent** (`cor:second-family-background`): `σ` is a coordinate setting at the field of the step, and `V(A)`
is minimal on the support for the data moved by `B'(gA)`. -/
theorem isExponentPart_second (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E')
    (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hC : 0 ≤ 𝔫.C₁₀) (hεf : 0 ≤ 𝔫.εf)
    (σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) (hσ : σ.Vref = 𝒢.D.Vn n) (hσc : ∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n)
    (hσb : ∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) {𝒜 : Set 𝒢.Fld} (h𝒜 : 𝒜 ⊆ {A | 𝒢.IsRealField 𝒞.g 𝔫.εf A}) {V : 𝒢.Fld → Config N (SequenceAverages.N0 𝒢.S)}
    (hV : ∀ A ∈ 𝒜, SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
      (restrictSupport (oldSeq 𝒢.S n) 𝒢.W (V A))) :
    IsExponentPart 𝒜 κ (𝔫.C₁₀ * E' * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q)
      (fun A => ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
        (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β (V A) - τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β 𝒢.D.U))
      fun Y A => if Meets Λ₀ Y then secondPot 𝒱 𝒞 hE (gset 𝒢.S n Y) A else 0 := by
  have hn := 𝒢.step.lt_k.le
  obtain ⟨h1, h2, h3⟩ := second_family_background 𝒱 𝒞 hE hargs
  refine ⟨fun A hA => ?_, fun Y _ A hA => ?_, fun Y _ => ?_, fun Y _ A₁ hA₁ A₂ hA₂ h => ?_⟩
  · refine Eq.trans ?_ ((h1 σ hσ hσc hσb A (h𝒜 hA) (V A) (hV A hA)).trans (finsum_yMeets_eq hΛ₀ fun Y => secondPot 𝒱 𝒞 hE Y A)).symm
    refine (Finset.sum_filter (s := Cubes.domains (scaleCells 𝒢.S n)) (fun Y => Meets Λ₀ Y) fun Y => secondPot 𝒱 𝒞 hE (gset 𝒢.S n Y) A).symm.trans ?_
    refine Finset.sum_congr (Finset.ext fun Y => Finset.mem_filter.trans ((and_congr Cubes.mem_domains Iff.rfl).trans ?_)) fun _ _ => rfl
    exact ⟨fun h => (Finset.mem_filter_univ (p := Meets Λ₀) Y).2 h.2, fun h => ⟨((Finset.mem_filter_univ (p := Meets Λ₀) Y).1 h).1,
      (Finset.mem_filter_univ (p := Meets Λ₀) Y).1 h⟩⟩
  · split_ifs with hm
    · refine ((h3 _ (yMeets_gset hn hΛ₀ hm) A (h𝒜 hA)).1).trans_eq ?_
      rw [neg_mul, neg_mul]
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hE.le) hεf) (by positivity)) (Real.exp_pos _).le
  · by_cases hm : Meets Λ₀ Y
    · simp only [ite_eq_left hm]
      exact (h2 _ (yMeets_gset hn hΛ₀ hm)).mono h𝒜
    · simp only [ite_eq_right hm]
      exact continuousOn_const
  · split_ifs with hm
    · exact (h3 _ (yMeets_gset hn hΛ₀ hm) A₁ (h𝒜 hA₁)).2 A₂ (h𝒜 hA₂) h
    · rfl

end CoreLean.WilsonLoop

end
