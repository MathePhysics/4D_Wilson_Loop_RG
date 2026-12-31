module

public import CoreLean.WilsonLoop.Core.CentreCurrent

/-!
# The current of the centre of the third link, with given constants

Core, `lem:layer-gauge-condition`: `centreLabelCurrent` for the constants of `LayerCurrentHold`. The class of the roots contains these constants, and so the bound of the current of the centre has
the constant of the class.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedVariational RetainedSmallField LatticePaths SupportField Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The current of a critical configuration of a label** at the depth of the minimal domain of the layer, with the constants of `LayerCurrentHold` (`lem:layer-gauge-condition`). -/
theorem LayerCurrentHold.label {L : ℕ} {c K : ℝ} (H : LayerCurrentHold (N := N) hG L c K) {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (𝔟 : BoundaryParams C G) (Y T : Finset (Site C.size))
    (hCL : C.L = L) (hRM : 4 * C.L ≤ 27 * C.L ^ 𝔟.eMc) {α : ℕ → ℝ} {U : Config N C.size}
    (hU : IsLayerCritical hG (ℓ.labelSeqOn 𝔟 Y).toSeqDom α n (Site.cast (ℓ.labelSeqOn 𝔟 Y).size_eq_N0 '' (T : Set (Site C.size))) (U.cast (ℓ.labelSeqOn 𝔟 Y).size_eq_N0))
    (hα : Monotone α) (h₀ : 0 ≤ α 0) {i : ℕ} (hi : i ≤ n) (hic : α i ≤ c) {μ : Fin 4} {x : Site C.size} (hx : x ∈ ℓ.Ω i)
    (hd : DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x}) (hb : (μ, x) ∈ innerBondsIn T) :
    C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤ K * α i := by
  obtain ⟨A, hA⟩ : ∃ A, A = ℓ.labelSeqOn 𝔟 Y := ⟨_, rfl⟩
  have hxA : x ∈ (ℓ.labelSeqOn 𝔟 Y).Ω i := Finset.mem_inter.2 ⟨hx,
    subset_minimalSeq_Ω_of_distGE (S := C.toScales) (heMc := 𝔟.heMc) (hn := ℓ.ord_le) (X := Y) hi hd (Finset.mem_singleton_self x)⟩
  rw [← hA] at hU hxA
  have hx' : x.cast A.size_eq_N0 ∈ A.toSeqDom.toDomSeq.Ω i := A.mem_toSeqDom_toDomSeq_Ω.2 (by rwa [Site.cast_symm_cast])
  have hb' : IsInteriorBond A.toSeqDom (Site.cast A.size_eq_N0 '' (T : Set (Site C.size))) μ (x.cast A.size_eq_N0) := by
    rw [← A.ef_preimage_toTorus T]
    exact isInteriorBond_fineSet_cast (b := (μ, x)) (h := A.size_eq_N0) (S' := A.toSeqDom) (X := T) (X' := C.toTorus T) (A.ef_preimage_toTorus T) hb
  have hJ : sp A.toSeqDom.L A.toSeqDom.k i ^ 3 * ‖current (aC A.toSeqDom) hG (U.cast A.size_eq_N0) μ (x.cast A.size_eq_N0)‖ ≤ K * α i :=
    (H A.toSeqDom hCL hRM (α := α) (m := n) (W := Site.cast A.size_eq_N0 '' (T : Set (Site C.size))) (U := U.cast A.size_eq_N0) hU hα h₀ i hi hic).2 μ (x.cast A.size_eq_N0) hx' hb'
  rwa [A.sp_toSeqDom, aC, A.a0_toSeqDom, current_cast] at hJ

end CoreLean.WilsonLoop

end
