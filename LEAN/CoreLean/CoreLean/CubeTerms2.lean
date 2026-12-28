module

public import CoreLean.NearPartLocal
public import CoreLean.BoxData1
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:cube-terms`(i): the term of a box, the bound

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(i): "`𝖼^Z_𝖥` is defined … and with the `ℓ¹`-distance `d` from `X` to
the set of the sites of `Z` at which `ζ_□` does not vanish, `|𝖼^Z_𝖥| ⩽ (C_ct/𝗆)S_𝖥hηe^{−δ₆max{0, d/a_j − 3}}`
(`eq:cube-box-term`); it vanishes if `ζ_□` vanishes at the sites of `Z`", with the proof: "Lemma `lem:box-terms`(ii),
with `𝐀 = 𝐀'_t`, the direction `δ𝐀`, and `α'₂ = α₂`, bounds the integrand by `(2C₂₀/(ρ_d𝗆))S_𝖥hα₂e^{…}` … If `ζ_□`
vanishes at the sites of `Z`, then `δ𝐀 = 0` on the bonds of `Z` and `DB^Z(𝐀'_t)[δ𝐀] = 0`."

`𝖼^Z_𝖥 = ∫₀¹ D𝖥̃^Z(B^Z(t𝐀'))[DB^Z(t𝐀')[δ𝐀]] dt` (`boxInt`, with `𝐀' = cubeAp`, `δ𝐀 = cubeFieldA Θ ζ_□ 𝓗`, the gauge form
`𝔥`). The bound (`cube_box_term`, for the terms; `cube_box_term_action`, for the action terms) is pointwise in `t`
from `box_terms_ii`, `box_terms_ii_action`, with `a_j‖t𝐀'‖, a_j‖δ𝐀‖ ⩽ 3hη` (`cube_fields`), `a_j‖𝔥‖ ⩽ hγ₀` on `□^{∼4}`
for `a_{n+1}‖𝔥‖ ⩽ γ₀` (the core's `γ₀ = C₁₇Mα'₀`, so that `α_* = η + γ₀` is the core's `η + Mα'₀` up to `C₁₇`), and
the conditions `C_ctα_* ⩽ 1`, `C_cthα_* ⩽ 𝗆`. The distance is that of `box_terms_ii`: `ℓ^∞` from the sites where
`ζ_□ ≠ 0`, with `3/2` in place of `3`. The vanishing (`boxInt_vanish`): `B^Z` reads the field on the bonds of `Z`
only (`boxB_congr_bonds`).
* `boxInt`, `boxB_congr_bonds`, `boxInt_vanish`, `cube_box_term`, `cube_box_term_action`. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖼^Z_𝖥 = ∫₀¹ D𝖥̃^Z(B^Z(t𝐀'))[DB^Z(t𝐀')[δ𝐀]] dt`.** -/
def boxInt {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    (h Ap δA : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  ∫ t in (0 : ℝ)..1, fderiv ℂ F (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap)))
    (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA))

/-- **`B^Z(𝐀)` reads `𝐀` on the bonds of `Z` only.** -/
theorem boxB_congr_bonds {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (h A A' : Form1 N (SequenceAverages.N0 S))
    (hAA : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → A μ x = A' μ x) : boxB Q Z j hj h A = boxB Q Z j hj h A' := by
  have e : restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) =
      restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A')) := by
    funext b
    unfold restrictSupport
    exact moveC_nearA_congr S h A A' b.val.1 b.val.2 (hAA b.val.1 b.val.2 b.2)
  unfold boxB
  rw [e]

/-- **`𝖼^Z_𝖥 = 0` if `δ𝐀` vanishes on the bonds of `Z`.** -/
theorem boxInt_vanish {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    (h Ap δA : Form1 N (SequenceAverages.N0 S)) (hδ : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → δA μ x = 0) :
    boxInt Q Z hj F h Ap δA = 0 := by
  have hd : ∀ A : Form1 N (SequenceAverages.N0 S), fderiv ℂ (boxB Q Z j hj h) A δA = 0 := fun A => by
    by_cases hdiff : DifferentiableAt ℂ (boxB Q Z j hj h) A
    · have hline : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA)) (fderiv ℂ (boxB Q Z j hj h) A δA) 0 := by
        have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
        have h2 : HasFDerivAt (boxB Q Z j hj h) (fderiv ℂ (boxB Q Z j hj h) A) (A + (0 : ℂ) • δA) := by
          simpa using hdiff.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have hconst : (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA)) = fun _ => boxB Q Z j hj h A := by
        funext ε
        refine boxB_congr_bonds Q Z hj h _ _ fun μ x hx => ?_
        show A μ x + ε • δA μ x = A μ x
        rw [hδ μ x hx, smul_zero, add_zero]
      rw [hconst] at hline
      exact hline.unique (hasDerivAt_const 0 _)
    · exact fderiv_zero_of_not_differentiableAt hdiff ▸ rfl
  unfold boxInt
  simp only [hd, map_zero, intervalIntegral.integral_zero]

end RetainedSmallField
end CoreLean

end
