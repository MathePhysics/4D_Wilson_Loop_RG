module

public import CoreLean.WilsonLoop.Core.ZetaComponents

/-!
# The failed tests of a pair

Where the factor of a pair `(𝖯, 𝖰)` of a component in `ζ(Ω^c_{n+1})` does not vanish, the plaquette
test fails at the cubes of `𝖯`, the deviation test fails at the cubes of `𝖰`, at which the plaquette
test is finite, and the factors of the gauge fixing do not vanish (Core, the proof of
`lem:step-component-factor`, "the failed tests of the plaquettes and of the deviation").

## Main statements

* `CoreLean.WilsonLoop.Label.lt_of_zetaPart_ne_zero`: the plaquette tests of `𝖯`.
* `CoreLean.WilsonLoop.Label.deviation_of_zetaPart_ne_zero`: the deviation tests of `𝖰`.
* `CoreLean.WilsonLoop.Label.gauge_of_zetaPart_ne_zero`: the factors of the gauge fixing.

## References

* Core, `lem:step-component-factor`, `lem:step-weight-components`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {Ω : Finset (C.r (n + 1) hk).Idx}
  {κs : ℝ} {t t' : ℝ≥0∞} {f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞} {θ : (C.cells (n + 1) hk).Idx → ℝ}
  {X : Finset (C.r (n + 1) hk).Idx} {P Q : Finset (C.s (n + 1) hk).Idx}

/-- The cubes of `𝖯` and `𝖰` lie outside `Ω_{n+1}`. -/
theorem sCube_notMem_of_mem_zetaPairs (hpair : (P, Q) ∈ ℓ.zetaPairs hk Ω X) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ P ∪ Q) : sCube hk c ∈ X ∧ sCube hk c ∉ Ω := by
  obtain ⟨hPX, hQX, -, -, hΩ⟩ := mem_zetaPairs.1 hpair
  rcases mem_union.1 hc with h | h
  · refine ⟨(hPX c h).1, fun h1 ↦ notMem_newΩ_iff.2 (.inr (.inl ?_)) ((hΩ _ (hPX c h).1).2 h1)⟩
    exact subset_enlargeIter 4 _ (mem_meet.2 ⟨c, rfl, c, h, near_refl 1 c⟩)
  · refine ⟨(hQX c h).1, fun h1 ↦ notMem_newΩ_iff.2 (.inl ?_) ((hΩ _ (hQX c h).1).2 h1)⟩
    exact subset_enlargeIter 2 _ (mem_meet.2 ⟨c, rfl, c, h, near_refl 1 c⟩)

/-- **The plaquette test fails at the cubes of `𝖯`** where the factor of the pair does not vanish. -/
theorem lt_of_zetaPart_ne_zero (hκ : 0 < κs) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (hpair : (P, Q) ∈ ℓ.zetaPairs hk Ω X)
    (h : ℓ.zetaPart hk Ω κs t t' f f' θ X P Q ≠ 0) {c : (C.s (n + 1) hk).Idx} (hc : c ∈ P) :
    t < f c := by
  obtain ⟨h1, h2⟩ := sCube_notMem_of_mem_zetaPairs hpair (mem_union_left Q hc)
  exact lt_of_softTerm_ne_zero' hκ ht₀ ht (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).1
    (mem_filter.2 ⟨mem_sdiff.2 ⟨hc, fun h3 ↦ h2 (mem_refine.1 h3)⟩, h1⟩)

/-- **The deviation test fails at the cubes of `𝖰`** where the factor of the pair does not vanish, and
the plaquette test is finite there. -/
theorem deviation_of_zetaPart_ne_zero (hκ : 0 < κs) (ht₀ : t ≠ 0) (ht : t ≠ ∞) (ht₀' : t' ≠ 0)
    (ht' : t' ≠ ∞) (hpair : (P, Q) ∈ ℓ.zetaPairs hk Ω X)
    (h : ℓ.zetaPart hk Ω κs t t' f f' θ X P Q ≠ 0) {c : (C.s (n + 1) hk).Idx} (hc : c ∈ Q) :
    t' < f' c ∧ f c ≠ ∞ := by
  obtain ⟨h1, h2⟩ := sCube_notMem_of_mem_zetaPairs hpair (mem_union_right P hc)
  have h3 : sCube hk c ∈ ℓ.D₃ hk P := ((mem_zetaPairs.1 hpair).2.1 c hc).2
  refine ⟨lt_of_softTerm_ne_zero' hκ ht₀' ht' (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).2
    (mem_filter.2 ⟨mem_sdiff.2 ⟨hc, fun h4 ↦ h2 (mem_refine.1 h4)⟩, h1⟩), ?_⟩
  refine ((lt_of_softTerm_ne_zero hκ ht₀ ht (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).1
    (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_refine.2 (ℓ.D₂_subset_D₁ hk (ℓ.D₃_subset_D₂ hk h3)),
      fun h4 ↦ h2 (mem_refine.1 h4)⟩, h1⟩) fun h4 ↦ ?_).trans_le le_top).ne
  have h5 := (mem_sdiff.1 (mem_filter.1 h4).1).1
  refine notMem_D₃_iff.2 (.inl ?_) h3
  exact subset_enlargeIter 2 _ (mem_meet.2 ⟨c, rfl, c, h5, near_refl 1 c⟩)

/-- **The factors of the gauge fixing do not vanish** where the factor of the pair does not. -/
theorem gauge_of_zetaPart_ne_zero (h : ℓ.zetaPart hk Ω κs t t' f f' θ X P Q ≠ 0)
    {y : (C.cells (n + 1) hk).Idx} (hy : y ∈ ℓ.gaugePointsOff hk P Ω) (hyX : cellCube hk y ∈ X) :
    θ y ≠ 0 :=
  prod_ne_zero_iff.1 (mul_ne_zero_iff.1 h).2 y (mem_filter.2 ⟨hy, hyX⟩)

end Label

end CoreLean.WilsonLoop

end

end
