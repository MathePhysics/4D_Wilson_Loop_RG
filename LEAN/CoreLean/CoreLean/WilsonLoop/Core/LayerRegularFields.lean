module

public import CoreLean.WilsonLoop.Core.LayerRegular
public import CoreLean.WilsonLoop.Core.ThirdCentreRegular

/-!
# A gauge field which is regular in the layers is a regular field

Core, `def:regular-fields`(i), `def:evaluation-pairs`: the gauge field of a pair of the sets `𝔈_j(X; ρ)` is regular in the units of the layers (`IsLayerRegular`). On the domain of the pair it is a regular field in the sense of `def:regular-fields`, with the largest of the constants.

* `IsLayerRegular.restrict_mem_regularFields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField
  RetainedVariational PairConcrete LatticePaths RetainedGauge Transports GridMaps
  PairTerms LatticeKappa SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R R₀ : ℕ} {he : e ≤ C.mT} [NeZero R] [NeZero R₀] {D : DomainSeq C.toScales e he R}

omit [NeZero R] in
/-- **The gauge field of a pair is regular on the domain of the pair** (Core, `def:regular-fields`(i)), with every constant `t ≥ Kα_i`, if the domains of the pair are those of the sequence `D` up to its scale, and `D` has no later domain. -/
theorem IsLayerRegular.restrict_mem_regularFields (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) {K t : ℝ} {α : ℕ → ℝ} {P : PairData D₀.toSeqDom N} {Y : Finset (Site C.size)} {U : GField G C.size}
    (h : IsLayerRegular hG D₀.toSeqDom K α P) (hX : P.X = C.toTorus Y) (hΩ : ∀ i, P.Ω i = C.toTorus (D.Ω i)) (hU : P.U = U.toConfig.cast D₀.size_eq_N0) (hD : ∀ i, P.j < i → D.Ω i = ∅)
    (hα : ∀ i ≤ P.j, 0 ≤ α i) (ht : ∀ i ≤ P.j, K * α i ≤ t) : SupportField.restrict Y U ∈ regularFields D Y hG t := by
  have hle {i : ℕ} {x : Site C.size} (hx : x ∈ D.Ω i) : i ≤ P.j := by
    by_contra hi
    rw [hD i (not_le.1 hi)] at hx
    exact absurd hx (Finset.notMem_empty x)
  have hT := D₀.ef_preimage_toTorus Y
  refine (restrict_mem_regularFields_iff U).2 ⟨fun i hi p hp ↦ ?_, fun i hi b hb hbi ↦ ?_⟩
  · obtain ⟨x, μ, ν⟩ := p
    obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hp
    have hx := Finset.mem_inter.1 (hc (mem_plaqCorners_self x μ ν))
    have hij : i ≤ P.j := hle hx.2
    have hp' : PlaqIn (RetainedSmallField.fineSet D₀.toSeqDom P.X) μ ν (x.cast D₀.size_eq_N0) := by
      rw [hX]
      exact (plaqIn_fineSet_cast_iff hT).2 (hc.trans Finset.inter_subset_left)
    have hxΩ : D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ P.Ω i := by
      rw [hΩ i]
      exact D₀.ef_cast_mem_toTorus_iff.2 hx.2
    have h₁ := h.plaqIn i hij μ ν (x.cast D₀.size_eq_N0) hlt.ne hxΩ hp'
    rw [hU, plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at h₁
    rw [coe_plaqDev]
    exact h₁.trans (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (hα i hij) h.one_le).trans (ht i hij)) (sq_nonneg _))
  · obtain ⟨μ, x⟩ := b
    have hx := (mem_bondsIn.1 hbi).1
    have hij : i ≤ P.j := hle hx
    have hb' : IsInteriorBond D₀.toSeqDom (RetainedSmallField.fineSet D₀.toSeqDom P.X) μ (x.cast D₀.size_eq_N0) := by
      rw [hX]
      exact (isInteriorBond_fineSet_cast_iff hT).2 hb
    have hxΩ : D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ P.Ω i := by
      rw [hΩ i]
      exact D₀.ef_cast_mem_toTorus_iff.2 hx
    have h₁ := h.currentIn i hij μ (x.cast D₀.size_eq_N0) hxΩ hb'
    rw [hU, D₀.sp_toSeqDom, D₀.aC_toSeqDom, current_cast] at h₁
    rw [le_div_iff₀ (pow_pos (C.spacing_pos i) 3), mul_comm]
    exact h₁.trans (ht i hij)

end CoreLean.WilsonLoop

end
