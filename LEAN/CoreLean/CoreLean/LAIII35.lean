module

public import CoreLean.LAIII29

@[expose] public section

/-! # The constituents of the second kind at the background: `eq:constituent-action`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds", the action terms: at
the background `U₀`, regular with the constant `α`, the function of the constituent `((j, z), □)` at a field `𝓗` with
`a_j‖𝓗(y)‖, a_j²‖∇_{U₀}𝓗(y)‖ ⩽ L²h₁w` at the sites `y` of `X'`, `0 ⩽ w ⩽ 1`, is at most
`B_β·28800√N(2 + c_ζ)(L²α + (2 + c_ζ)L²h₁)L²·h₁w`, for `|β_j| ⩽ B_β`.

`pair_bound_bg`: `KAction_bound_bg` at `h = L²h₁w`, read for the function `consKf` of the constituent; the factor
`L²α + (2 + c_ζ)h` is bounded at `w = 1`, so that the bound is linear in the size `h₁w` with a coefficient which does
not depend on `w` (the form of the hypothesis of `second_quad_le`, `w = ω^{n−j−(N_t+3)}`).
* `pair_bound_bg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes RetainedGauge

variable {N : ℕ} [NeZero N]

/-- **`eq:constituent-action` at the background** (see the module documentation). -/
theorem pair_bound_bg {G : GaugeGroup N} (hG : G.LieInput) : ∃ cζ : ℝ, 0 < cζ ∧
    ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 3 ≤ S.L ^ S.mM →
    ∀ (Q : PairSetting hG S) (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (U₀ : Config N (SequenceAverages.N0 S))
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (j : ℕ) (z : Site (SequenceAverages.N0 S)), (OldTerm.pair j z).Mem OD →
    ∀ (Bβ : ℝ), |β j| ≤ Bβ → ∀ (α : ℝ) {W : Set (Site (SequenceAverages.N0 S))}, SupportNear S W → RegularOn S hG W U₀ α → 0 ≤ α →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 →
    ∀ h₁ w : ℝ, 0 ≤ h₁ → 0 ≤ w → w ≤ 1 → (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁) ≤ 1 / 512 →
    ∀ (i : GIdx S n) (H : Form1 N (SequenceAverages.N0 S)),
      (∀ y ∈ DirectAction.cubeX S.L j z, sp S.L S.k j * ‖fun μ => H μ y‖ ≤ (S.L : ℝ) ^ 2 * (h₁ * w) ∧
        sp S.L S.k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (aC S) U₀ ι.1 (H ι.2) y‖ ≤ (S.L : ℝ) ^ 2 * (h₁ * w)) →
      ‖consKf hG Q OD E β cZ U₀ hc Θc (Sum.inl (OldTerm.pair j z, i)) H‖ ≤
        Bβ * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) *
          (S.L : ℝ) ^ 2) * h₁ * w := by
  obtain ⟨cζ, hcζ, hKA⟩ := KAction_bound_bg (N := N) hG
  refine ⟨cζ, hcζ, ?_⟩
  intro S n hn hR hΩ hML Q OD E β cZ U₀ hc Θc j z hmem Bβ hBβ α W hWn hreg hα hsα h₁ w hh₁ hw0 hw1 hsh i H hH
  have hL2 : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := by positivity
  set h := (S.L : ℝ) ^ 2 * (h₁ * w) with hhd
  have hh0 : 0 ≤ h := mul_nonneg hL2 (mul_nonneg hh₁ hw0)
  -- `h ⩽ L²h₁`, as `w ⩽ 1`
  have hhL : h ≤ (S.L : ℝ) ^ 2 * h₁ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh₁ hw1) hL2
  have hc2 : 0 ≤ 2 + cζ := by linarith only [hcζ]
  have hsh' : (2 + cζ) * h ≤ 1 / 512 := (mul_le_mul_of_nonneg_left hhL hc2).trans hsh
  have hb := hKA S n hn hR hΩ hML OD j z hmem (β j) i U₀ α hWn hreg hα H h hh0 hsα hsh' hH
  have ha : 0 ≤ 28800 * Real.sqrt N * (2 + cζ) := mul_nonneg (by positivity) hc2
  have hP : (S.L : ℝ) ^ 2 * α + (2 + cζ) * h ≤ (S.L : ℝ) ^ 2 * α + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁) := by
    linarith only [mul_le_mul_of_nonneg_left hhL hc2]
  have hP0 : 0 ≤ (S.L : ℝ) ^ 2 * α + (2 + cζ) * h := add_nonneg (mul_nonneg hL2 hα) (mul_nonneg hc2 hh0)
  have hX0 : 0 ≤ 28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * h) * h :=
    mul_nonneg (mul_nonneg ha hP0) hh0
  calc ‖consKf hG Q OD E β cZ U₀ hc Θc (Sum.inl (OldTerm.pair j z, i)) H‖
      = ‖KAction (β j) (OD.φ j) j z i U₀ H‖ := rfl
    _ ≤ |β j| * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * h) * h) := hb
    _ ≤ Bβ * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) * h) := by
        refine mul_le_mul hBβ ?_ hX0 ((abs_nonneg _).trans hBβ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP ha) hh0
    _ = Bβ * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) *
          (S.L : ℝ) ^ 2) * h₁ * w := by rw [hhd]; ring

end RetainedSmallField
end CoreLean

end
