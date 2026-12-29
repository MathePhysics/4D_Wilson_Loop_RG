module

public import CoreLean.WilsonLoop.Core.DataActionExpansion
public import CoreLean.WilsonLoop.Core.MinimiserRegime

/-!
# The numbers of the variational problem on a support

Core `thm:support` and `lem:data-action` on the supports hold with numbers `m₁`, `R₁`, `R₂` (the
grid), `a^v_0`, `a^v_1`, `B₃` (the minimiser), which are chosen together. They are bundled here,
with the inequalities between them and the two theorems.

A consumer has its own numbers `K` of `thm:minimiser`, and needs them beyond those of the support:
`m₁ ≤ eM₁`, `R₂ ≤ R₂(K)`, `a^v_0(K) ≤ a^v_0`. This is `s.thresholds.Holds K` for thresholds
`MinimiserThresholds`, so it holds eventually in the regime of `thm:minimiser`
(`MinimiserConstants.eventually_holds`).

## Main definitions

* `SupportNumbers hG L`: numbers with `thm:support` and `lem:data-action` on the supports.
* `SupportNumbers.thresholds`: the thresholds on the numbers of `thm:minimiser`.

There are such numbers with `m₁` above a given number: `RetainedVariational.exists_supportNumbers`
(`Core/DataActionSupport.lean`).

## References

Core, `thm:support`, `lem:data-action`, `thm:minimiser`, `sec:constants`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **Numbers of the variational problem on a support** (Core `thm:support`, `lem:data-action`),
for the ratio `L`: the grid `m₁`, `R₁`, `R₂`, the cutoffs `a^v_0`, `a^v_1` and the constant `B₃` of
the minimiser, and the numbers `ρ`, `cBox`, `BBox` of `lem:plaquette-fields`, at which the
variational problem and the expansion of the least action are solved on every support. The
exponential rate of the inner background is `3/4`. -/
structure SupportNumbers (hG : G.LieInput) (L : ℕ) where
  /-- The exponent of the block size of the grid. -/
  m₁ : ℕ
  /-- The setback of the inner domain. -/
  R₁ : ℕ
  /-- The collar of the support. -/
  R₂ : ℕ
  /-- A lower bound of the separation `R M` of the sequences on which the theorems on the plaquette
  fields and on the Landau gauge hold. -/
  ρ : ℝ
  /-- The bound on the size of a field for its gauges on the boxes:
  `(20 L + 3 R₁) L^{m₁} L³ α ≤ cBox` for an `α`-regular field. -/
  cBox : ℝ
  /-- The constant of the gauges on the boxes, which enters the coefficient of
  `lem:plaquette-fields` (`retainedPlaquetteCoefficient`). -/
  BBox : ℝ
  /-- The cutoff `a^v_0` of the class in which the minimum is taken. -/
  aV0 : ℝ
  /-- The cutoff `a^v_1` of the data. -/
  aV1 : ℝ
  /-- The minimiser of `ε`-regular data is `B₃ ε`-regular. -/
  B₃ : ℝ
  two_le_m₁ : 2 ≤ m₁
  twentyOne_mul_le_R₁ : 21 * L ≤ R₁
  R₁_le_R₂ : R₁ ≤ R₂
  collar_le_R₂ : L * (20 + 5 * R₁) + 6 ≤ R₂
  aV0_pos : 0 < aV0
  aV1_pos : 0 < aV1
  one_le_B₃ : 1 ≤ B₃
  two_mul_B₃_mul_aV1_le : 2 * B₃ * aV1 ≤ aV0
  /-- `thm:support` holds with these numbers. -/
  variationalProblem :
    RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ (3 / 4)
  /-- `lem:data-action` on the supports holds with these numbers. -/
  dataAction : DataActionOnSupports hG L m₁ R₁ R₂ aV0 B₃ (3 / 4) (DataActionExpansionOn hG R₁)

namespace SupportNumbers

variable {hG : G.LieInput} {L : ℕ} (s : SupportNumbers hG L)

/-- **The thresholds of a support** on the numbers `eM₁`, `R₂`, `a^v_0` of `thm:minimiser`: the
grid `m₁`, the collar `R₂` and the cutoff `a^v_0` of the support. -/
def thresholds : MinimiserThresholds where
  e₀ := s.m₁
  R₀ := s.R₂
  ā₀ _ _ := s.aV0
  ā₀_pos _ _ := s.aV0_pos

theorem B₃_pos : 0 < s.B₃ :=
  one_pos.trans_le s.one_le_B₃

/-- The collar in the form in which it gives the width of the inner domain
(`CubeTestParams.isWide_retainedSupportInner_freeSeq`). -/
theorem twentySeven_add_le (hL : 28 ≤ L) : 27 + 5 * s.R₁ ≤ s.R₂ * L := by
  have h := Nat.mul_le_mul_right (20 + 5 * s.R₁) hL
  have h₂ := s.collar_le_R₂
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

end SupportNumbers

end CoreLean.WilsonLoop
