module

public import CoreLean.LocalisedActionStatement
public import CoreLean.LAV1

@[expose] public section

/-! # The fluctuation fields vanish off the unions which meet `Λ`

BALABAN_CORE.tex, `prop:localised-action`(i), (v): a function `A` on the bonds of the fluctuation field vanishes at the
bonds whose first ends lie in a union `Y` of cubes of `π_n` which does not meet `Λ`. For `𝖻^*(Λ)` both ends of a bond lie
in `Λ`; for `Λ = 𝒪` a bond of `𝖻(𝒪)` with its first end in `Y` has an end in `𝒪`, and `Y` meets `𝒪`
(`meet_of_bO`).
* `StepGeometry.bs_sub_bO`, `StepGeometry.IsField.eq_zero_off`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedSmallField MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}

namespace StepGeometry

variable (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)

/-- The bonds of the fluctuation field are bonds of `𝖻(𝒪)`. -/
theorem bs_sub_bO : 𝒢.bs ⊆ bO 𝒢.S n := by
  rcases 𝒢.region with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact fun b hb => hb.1.1
  · rw [h]; exact fun b hb => hb.1

/-- **A fluctuation field vanishes at the bonds with first ends in a union of cubes which does not meet `Λ`.** -/
theorem IsField.eq_zero_off {g εf : ℝ} {A : 𝒢.Fld} (hA : 𝒢.IsField g εf A) (hM2 : 2 ≤ 𝒢.S.L ^ 𝒢.S.mM)
    {Y : Set 𝒢.Tr} (hY : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Y) (hYΛ : Y ∩ 𝒢.Λ = ∅)
    (μ : Fin 4) (z : Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)) (hz : levelPoint 𝒢.S n z ∈ Y) : A μ z = 0 := by
  refine hA.supp μ z fun hb => ?_
  rcases 𝒢.region with ⟨_, h⟩ | ⟨hΛ, h⟩
  · rw [h] at hb
    exact (Set.eq_empty_iff_forall_notMem.1 hYΛ) _ ⟨hz, hb.2.1⟩
  · rw [h] at hb
    have := meet_of_bO 𝒢.S (Nat.succ_le_of_lt 𝒢.step.lt_k) hM2 hY (b := (μ, z)) hb.1 hz
    rw [hΛ] at hYΛ
    exact this.ne_empty hYΛ

end StepGeometry

end RetainedUnit
end CoreLean
