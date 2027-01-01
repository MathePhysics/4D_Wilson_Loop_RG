module

public import CoreLean.RetainedTripleSetStatement
import CoreLean.RetainedTripleSetMoments

/-!
# The norm of the sources at one site

The norm of a source `(K, ψ, p)` of Core `eq:divergence-source-norm` bounds the values of the three
entries at each site of its region.

## Main statements

* `WalkLocal.norm_le_sourceNorm`: the three bounds, on a sequence with one scale.

## References

Core `eq:divergence-source-norm`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex

variable {N : ℕ} [NeZero N]

/-- **The source norm bounds the entries at each site** (Core `eq:divergence-source-norm`), on a
sequence where all sites have the scale `J`. -/
theorem norm_le_sourceNorm {S : SeqDom} {J β : ℝ} (hJ : ∀ x, vectorBlockSpacing S x = J)
    (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ Z) :
    (∀ μ μ', J ^ 2 * ‖K μ μ' x‖ ≤
        retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p)) ∧
      J ^ 2 * ‖ψ x‖ ≤ retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p) ∧
      ∀ μ, J ^ 3 * ‖p μ x‖ ≤ retainedTripleSetSourceNorm Z U (fun _ ↦ 1) β (K, ψ, p) := by
  have h₁ (i : Fin 4 × Fin 4) := retainedTripleSet_holder_site_value Z U (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) β (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) i x hx
  have h₂ := retainedTripleSet_holder_site_value Z U (fun _ ↦ 1) (fun _ ↦ zero_le_one) β
    (fun _ : Unit ↦ ψ) () x hx
  have h₃ (μ : Fin 4) := retainedTripleSet_value_site Z (fun _ ↦ 1) (-3) p μ x hx
  simp only [landauSiteWeight, one_mul, hJ, neg_neg, Real.rpow_ofNat] at h₁ h₂ h₃
  have hJ₀ : 0 ≤ J := hJ x ▸ (vectorBlockSpacing_pos S x).le
  have p₁ := (by positivity : 0 ≤ J ^ 2 * ‖K 0 0 x‖).trans (h₁ (0, 0))
  have p₂ := (by positivity : 0 ≤ J ^ 2 * ‖ψ x‖).trans h₂
  have p₃ := (by positivity : 0 ≤ J ^ 3 * ‖p 0 x‖).trans (h₃ 0)
  simp only [retainedTripleSetSourceNorm]
  exact ⟨fun μ μ' ↦ (h₁ (μ, μ')).trans (by linarith), h₂.trans (by linarith),
    fun μ ↦ (h₃ μ).trans (by linarith)⟩

end CoreLean.WalkLocal
