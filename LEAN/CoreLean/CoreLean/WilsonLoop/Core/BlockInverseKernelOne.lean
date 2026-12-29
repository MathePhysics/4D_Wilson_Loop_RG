module

public import CoreLean.PropagatorsCorGaugeTrivialAssembly
public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.WilsonLoop.Core.BlockInverseForm
public import CoreLean.WilsonLoop.Core.ReblockBlockInverse
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The kernel of `(Q'G'²Q'^*)⁻¹` at the trivial configuration

Upstream proves the bound of the kernel of `(Q'G'²Q'^*)⁻¹` (Core `thm:propagators`(vii)) near the
gauge transforms of the trivial configuration for the sequences with a block size `M ≥ L^m` and a
separation `R ≥ 21 L` (`WalkLocal.retained_propagators_of_gauge_trivial`). The regime of the
Wilson loops fixes the separation and takes the block size large. The operators and the distance do
not involve the block size, so a sequence with `M ≥ 21 L^{m+1}` can be regarded with the block size
`L^m`: its separation is then `R M / L^m ≥ 21 L`, and the bound holds for it
(`WalkLocal.projectionMiddleKernel_retainedBaseReblock`). The Core argues in this way in the proof
of `thm:unit-lattice` ("The background").

## Main statements

* `exists_hasBlockInverseKernelBound_one`: the bound at `U = 1` on the torus, with constants
  depending on `L` and `G` only.

## References

* Core `def:operators`(iii), `thm:propagators`(vii), the proof of `thm:unit-lattice`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SFBounds WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The kernel of `(Q'G'²Q'^*)⁻¹` at `U = 1`** (Core `thm:propagators`(vii)) on the torus: there
are constants `δ > 0`, `B ≥ 0` and a block size `M_c`, depending on `L` and `G` only, such that the
bound `B a(y)⁻⁴ a(y')⁻⁴ e^{-δ d(y,y')}` holds for every sequence with the scale factor `L` and a
block size `M ≥ M_c`, whatever its separation and its domains. -/
theorem exists_hasBlockInverseKernelBound_one [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) :
    ∃ δ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ Mc : ℕ, ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      HasBlockInverseKernelBound (S := S) hG 1 Set.univ δ B := by
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, 0, fun S hS ↦ absurd ⟨S, hS⟩ hL⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨m, -, αmax, δ, B, hα, hδ, hB, H⟩ :=
    retained_propagators_of_gauge_trivial R₀ G G.isClosed_mats hG G.isConnected_carrier
  obtain ⟨_, -, H⟩ := H 0 le_rfl one_pos
  obtain ⟨_, _, -, -, H⟩ := H 1 one_pos le_rfl
  refine ⟨δ, hδ, B, hB, R₀.L ^ m * (21 * R₀.L), fun S hS hM ↦ ?_⟩
  have h3 := R₀.three_le_L
  rw [hS] at hM
  have hm : m ≤ S.mM := (Nat.pow_le_pow_iff_right (by omega : 1 < R₀.L)).1
    ((Nat.le_mul_of_pos_right _ (by omega)).trans hM)
  let T := retainedBaseReblock S m hm (retained_base_cells hm)
  have hR : 21 * R₀.L ≤ T.R := by
    unfold T
    rw [retainedBaseReblock_R, hS]
    refine le_trans (Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < R₀.L) m))
      (Nat.le_mul_of_pos_left _ S.one_le_R)
    rwa [← pow_add, Nat.add_sub_cancel' hm]
  have h := (H T hS (retainedBaseReblock_mM ..).ge hR Set.univ
    (retained_landau_wide_domain_conditions _ (Or.inl rfl)).1 1 (fun _ ↦ G.carrier.one_mem) 0 0
    le_rfl hα.le (fun _ _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (regCovFieldOn_zero _ _)).bounds.projection.1
  rw [RetainedUnit.moveC_truncD_zero, projectionMiddleKernel_retainedBaseReblock] at h
  have h1 : (RelativeAverage.oneC (N := N) (n := SequenceAverages.N0 T)).gauge 1 = 1 := by
    funext μ x
    simp [RelativeAverage.oneC, Config.gauge]
  rw [h1] at h
  intro y y' Z
  have hk := h y y' Z
  rw [dB_retainedBaseReblock, aB_retainedBaseReblock] at hk
  exact hk

end CoreLean.WilsonLoop
