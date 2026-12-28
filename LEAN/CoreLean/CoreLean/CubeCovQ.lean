module

public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.P3B26a
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-b2: the cone conditions of the small moved configurations

Proof of `prop:cube-gauge`, "The covariance (iii)", continued: the critical clause of the covariance of the operators
(`SupportedCriticalField.gauge_of_qGood1`) needs the cone conditions `QGood1` of the continued configuration at every
layer bond. For `e^{iX}` with `X` small and `𝔤^c`-valued, restricted to a support `W` and continued by `id`, the
continuation is `e^{iX'}` with `X'` the form `X` on the bonds of `W` and `0` elsewhere
(`supportedConfigValue_restrictSupport`), `‖X'‖ ≤ ‖X‖`, and `levels_QGood1` at the trivial configuration (with
plaquettes `id`, so `α = 0`) gives the conditions at every layer bond, the base point of the bond being the centre
`baseOf c₀` of its coordinates.
* `qGood1_moveC_small`, `qGood1_moved_small`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The cone conditions of the small moved configurations** at every layer bond, on the torus. -/
theorem qGood1_moveC_small {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom)
    (hh : 1 ≤ hS S) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) :
    ∃ t : ℝ, 0 < t ∧ ∀ X : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, X μ x ∈ G.lieC) → ‖X‖ < t * ((S.L : ℝ) ^ S.k)⁻¹ → ∀ c : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k (moveC oneC X) c.scale c.val.2.2 (crd S c.scale c.val.2.1) := by
  obtain ⟨t, ht, hQ⟩ := RetainedRegionalRegularAverages.levels_QGood1 G hGc (hS S) hh
  refine ⟨t, ht, fun X hX hXn c => ?_⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 4 → ℤ,
      baseOf (hS S) S.mT S.k c0 c.scale c.scale = crd S c.scale c.val.2.1 :=
    ⟨fun i => ((crd S c.scale c.val.2.1 i).val : ℤ), by funext i; simp [baseOf]⟩
  have hL : ((S.L : ℕ) : ℝ) = (((2 * hS S + 1 : ℕ)) : ℝ) := by rw [← L_eq S]
  have hpow : ((S.L : ℝ) ^ S.k)⁻¹ ≤ ((((2 * hS S + 1 : ℕ)) : ℝ) ^ c.scale)⁻¹ := by
    rw [← hL]
    exact inv_anti₀ (pow_pos (by exact_mod_cast S.Lpos) _)
      (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) c.property.1)
  rw [← hc0]
  refine hQ S.mT S.k c.scale c.val.2.2 c.property.1 hn c0 oneC X 0 t (fun _ _ => G.carrier.one_mem) le_rfl ht
    ht.le le_rfl (fun ν κ x _ _ _ _ _ => ?_) hX ?_
  · rw [plaq_oneC]
    simp [hs, hs2, ntr]
  · calc ‖X‖ < t * ((S.L : ℝ) ^ S.k)⁻¹ := hXn
      _ ≤ t * ((((2 * hS S + 1 : ℕ)) : ℝ) ^ c.scale)⁻¹ := mul_le_mul_of_nonneg_left hpow ht.le

/-- **The cone conditions of the small moved configurations** at every layer bond, for every support. -/
theorem qGood1_moved_small {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom)
    (hh : 1 ≤ hS S) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) :
    ∃ t : ℝ, 0 < t ∧ ∀ (W : Set (Site (SequenceAverages.N0 S))) (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, X μ x ∈ G.lieC) → ‖X‖ < t * ((S.L : ℝ) ^ S.k)⁻¹ → ∀ c : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k (supportedConfigValue S W (restrictSupport S W (moveC oneC X)))
        c.scale c.val.2.2 (crd S c.scale c.val.2.1) := by
  classical
  obtain ⟨t, ht, hQ⟩ := qGood1_moveC_small hG hGc S hh hn
  refine ⟨t, ht, fun W X hX hXn c => ?_⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Form1 N (SequenceAverages.N0 S),
      ∀ μ x, X' μ x = if x ∈ bondsOf W μ then X μ x else 0 := ⟨_, fun _ _ => rfl⟩
  have hE : supportedConfigValue S W (restrictSupport S W (moveC oneC X)) = moveC oneC X' := by
    rw [supportedConfigValue_restrictSupport]
    funext μ x
    simp only [currentSupportExtension, moveC, hX']
    split_ifs <;> simp [oneC]
  have hX'n : ‖X'‖ ≤ ‖X‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    rw [hX']
    split_ifs
    · exact (norm_le_pi_norm (X μ) x).trans (norm_le_pi_norm X μ)
    · rw [norm_zero]; exact norm_nonneg _
  rw [hE]
  refine hQ X' (fun ρ z => ?_) (hX'n.trans_lt hXn) c
  rw [hX']
  split_ifs
  · exact hX ρ z
  · exact (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)

end RetainedSmallField
end CoreLean

end
