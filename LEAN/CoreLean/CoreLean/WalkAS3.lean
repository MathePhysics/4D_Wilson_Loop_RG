module

public import CoreLean.WalkW1Frames
public import CoreLean.LocalUnitsCubeCov

@[expose] public section

/-! # The cone conditions on the cubes of an admissible walk

BALABAN_CORE.tex, l. 9826 ((W2) of `lem:scalar-walk-expansion`, covariance). At a quadruple admissible for `𝔔_w` on
`X(ω)` the configuration is small on `□̃⁹` for every cube `□` of the walk with numbers `(α, α₁)`, `α + α₁ < c_w`
(`frames_of_admissible`); when `2c_w` is at most the number `c` of `qgood1_small`, the cone conditions hold on these
cubes (`coneHyp_of_smallCfg`): `cone_of_admissible`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The cone conditions on the cubes of an admissible walk.** -/
lemma cone_of_admissible {G : GaugeGroup N} {c cw : ℝ}
    (hc : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ (n : ℕ), n ≤ T.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
      RetainedUnit.SmallWith G T j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS T) T.mT T.k n)), RetainedUnit.blockN T n y ⊆ Q →
        RetainedUnit.blockN T n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS T) T.mT T.k U n μ y)
    (hcw : 2 * cw ≤ c) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW) (Φ : Quad S N)
    (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (z : Cube S hM hR)
    (hz : (z, 0) ∈ ω.cubes) : ConeHyp (hM := hM) (hR := hR) z Φ.U := by
  obtain ⟨hzD, -⟩ := ω.mem (z, 0) hz
  have hX : enl z (0 + 9) ⊆ ω.X := by
    intro x hx
    simp only [RWalk.X, Set.mem_iUnion]
    exact ⟨(z, 0), hz, hx⟩
  have hQ := hΦ z 0 hzD (Nat.zero_le _) hX
  simp only [Qw, if_pos rfl] at hQ
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hQ
  exact coneHyp_of_smallCfg hc hnn z hα hα₁ (by linarith) hsm

end CoreLean.WalkFamilies
