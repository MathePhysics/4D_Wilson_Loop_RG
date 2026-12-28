module

public import CoreLean.RetainedSupportedMinimalOrbit
public import CoreLean.RetainedSupportedCriticalCurrent
public import CoreLean.RetainedSupportOrbit
public import CoreLean.AverageHolo

@[expose] public section

/-!
# The minimal orbit on supports with constants below given ones

BALABAN_CORE.tex, `thm:minimiser` with `thm:support`. The constants `a^v_0, a^v_1, B₃` of the theorem can be made smaller, smaller, and larger. So the constants of the minimisers of a step can
be taken equal to those of the minimisers of the densities, for which there are further upper bounds.

* `SupportedOrbitAt`: the orbit on every support, with the constants `a^v_0, a^v_1, B₃`.
* `SupportedOrbitAt.mono`: the same for smaller `a^v_0, a^v_1` and a larger `B₃`.
* `OrbitBound`: the constants lie below a given number, and `B₃` above one.
* `exists_supportedOrbitAt`: such constants exist.
-/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The minimal orbit on every support of every sequence with the block size `L^m` and the separation `R`. -/
def SupportedOrbitAt {G : GaugeGroup N} (hG : G.LieInput) (L m R : ℕ) (aV0 aV1 B₃ : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → S.mM = m → R ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m R W →
    ∀ V : LBond S → GLN, (∀ c, V c ∈ G.carrier) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ aV1 → SupportedRegularData S (S.ef ⁻¹' W) V ε →
      RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃ * ε)

/-- The constants `a^v_0, a^v_1` lie below `ā`, the constant `B₃` above `C`, and `2B₃a^v_1 ≤ a^v_0`. -/
structure OrbitBound (ā C aV0 aV1 B₃ : ℝ) : Prop where
  pos : 0 < aV0
  aV0_le : aV0 ≤ ā
  aV1_le : aV1 ≤ ā
  le_B₃ : C ≤ B₃
  two_mul_le : 2 * B₃ * aV1 ≤ aV0

/-- **The constants of the orbit can be made smaller.** -/
theorem SupportedOrbitAt.mono {G : GaugeGroup N} {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified) {L m R : ℕ} {aV0 aV1 B₃ a₀ a₁ B : ℝ}
    (h : SupportedOrbitAt hG L m R aV0 aV1 B₃) (h₀ : a₀ ≤ aV0) (h₁ : a₁ ≤ aV1) (hB0 : 0 ≤ B) (hB : B₃ ≤ B) (h₂ : B * a₁ ≤ a₀) : SupportedOrbitAt hG L m R a₀ a₁ B := by
  intro S hL hm hR hw W hW V hV ε hε hεa hreg
  have hle : B₃ * ε ≤ B * ε := mul_le_mul_of_nonneg_right hB hε
  obtain ⟨U, hU, h3, h4, h5⟩ := (h S hL hm hR hw W hW V hV ε hε (hεa.trans h₁) hreg).shrink_cutoff hComplex h₀
    (hle.trans ((mul_le_mul_of_nonneg_left hεa hB0).trans h₂))
  exact ⟨U, retained_supported_regularField_mono hG S _ U hle hU, h3, h4, h5⟩

/-- **The minimal orbit on supports with constants below given ones** (`thm:minimiser` with `thm:support`). -/
theorem exists_supportedOrbitAt {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {ā : ℝ} (hā : 0 < ā) (C : ℝ) :
    ∃ (m R : ℕ) (aV0 aV1 B₃ : ℝ), 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ OrbitBound ā C aV0 aV1 B₃ ∧ SupportedOrbitAt hG R₀.L m R aV0 aV1 B₃ := by
  obtain ⟨m, R₁', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨R, a, a', B, -, -, ha, ha', hB, -, hOrb⟩⟩ :=
    retained_supported_minimal_orbit_with_selection R₀ hG hGc hconn
  have hB' : 1 ≤ max B C := hB.trans (le_max_left _ _)
  have hB0 : 0 < 2 * max B C := mul_pos two_pos (zero_lt_one.trans_le hB')
  have h0 : 0 < min a ā := lt_min ha hā
  have h2 : 2 * max B C * min (min a' ā) (min a ā / (2 * max B C)) ≤ min a ā := by
    rw [mul_comm]; exact (le_div_iff₀ hB0).1 (min_le_right _ _)
  have h1 : 0 < min (min a' ā) (min a ā / (2 * max B C)) := lt_min (lt_min ha' hā) (div_pos h0 hB0)
  refine ⟨m, R, min a ā, min (min a' ā) (min a ā / (2 * max B C)), max B C, h0, h1, hB',
    ⟨h0, min_le_right _ _, (min_le_left _ _).trans (min_le_right _ _), le_max_right _ _, h2⟩, ?_⟩
  refine SupportedOrbitAt.mono (AverageHolo.carrier_le_complexified G hGc hconn) (aV0 := a) (aV1 := a') (B₃ := B)
    (fun S hL hm hR hw W hW V hV ε hε hεa hreg => (hOrb S hL hm hR hw W hW V hV ε hε hεa hreg).orbit) (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
    (zero_le_one.trans hB') (le_max_left _ _) ?_
  have h3 : 0 ≤ max B C * min (min a' ā) (min a ā / (2 * max B C)) := mul_nonneg (zero_le_one.trans hB') h1.le
  linarith only [h2, h3]

end

end RetainedUnit
end CoreLean

end
