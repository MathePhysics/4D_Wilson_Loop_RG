module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.DivergenceTranspose
import CoreLean.WilsonLoop.Core.SourceNormSite
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The transposes of the currents of two runs

## Main statement

* `TwoRunStep.exists_layerOrderThreeNorm_liftTranspose_current_le` bounds each
  `μ₂ = Hᵀ𝐉` by `C γ` in the layer norm of order `-3`. These bounds enter the quadratic
  terms of Supplement `eq:parameter-residual`.

## Implementation notes

We apply Core `eq:minimiser-transpose` to the divergence data on the enlargement of each
run's own `Z(σ)`. This keeps the difference on the lift and the estimate proportional to the
source size even at `γ = 0`. The difference between the two transposes is a separate estimate.

## References

* Supplement `def:two-run-step`, `prop:two-run-gradients`, `prop:two-run-parameter-fields`.
* Core `def:operator-triple`, `eq:minimiser-transpose`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceIndex SequenceAverages WalkLocal WalkFamilies PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ν : TwoRunNumbers}

/-- For either run, bound the transpose from the divergence data on the enlargement
(Core `eq:minimiser-transpose`, Supplement `prop:two-run-gradients`). -/
private theorem layerOrderThreeNorm_liftTranspose_current_le
    {S : SeqDom} {m n : ℕ} {E : ParameterFamilies S hG m n ν.κfam} {b J M : ℝ}
    (num : ν.IsNumbersOf E b) (hE : E.HasWalkTerms) (hB : 0 ≤ ν.Bs)
    {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
    {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N}
    (hop : E.IsTripleAt Yc σ s Φ b ν.Bs ν.θ) (hJ : ∀ x, vectorBlockSpacing S x = J)
    (hU : ∀ μ x, S.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
      Φ.U μ x ∈ G.carrier)
    (hskew : ∀ μ μ' x, Φ.K μ μ' x = -Φ.K μ' μ x) (hM : 0 ≤ M)
    (hsrc : retainedTripleSetSourceNorm (S := S)
      (retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) Φ.U (fun _ ↦ 1) b
      (Φ.K, Φ.ψ, Φ.p) ≤ M) :
    retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
      (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) Φ.J) ≤
        divergenceTransposeConst N ν.L ν.Bs ν.θ (ν.θ / 2) * M := by
  have hr := E.hr
  rw [num.θ_eq] at hr
  have hθ := ν.θ_pos
  have hdata {x : Site (SequenceAverages.N0 S)}
      (hx : S.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) :=
    norm_le_sourceNorm (β := b) hJ _ Φ.U Φ.K Φ.ψ Φ.p hx
  rw [← num.L_eq]
  refine retainedTripleSetLiftTranspose_divergence_le (K := Φ.K) (ψ := Φ.ψ) (p := Φ.p)
    hB (half_pos hθ) (by linarith) hr hE.eight_mul_sq_le_RM hop.bounds ?_ hM
    (fun μ μ' x _ ↦ hskew μ μ' x)
    (fun μ μ' x hx ↦ ?_) (fun x hx ↦ ?_) fun μ x hx ↦ ?_
  · exact norm_Ad_inv_le_of_mem_enlargement hU
  · rw [hJ]
    exact ((hdata hx).1 μ μ').trans hsrc
  · rw [hJ]
    exact (hdata hx).2.1.trans hsrc
  · rw [hJ]
    exact ((hdata hx).2.2 μ).trans hsrc

/-- **The two current transposes** (Supplement `prop:two-run-gradients`,
`prop:two-run-parameter-fields`). For sufficiently small `α`, each `H(s)ᵀ𝐉` has layer norm
of order `-3` at most `C γ`, uniformly in the step and the complex parameters. The linearising
numbers are assumed here (expected from Supplement `lem:two-run-linearising`). -/
theorem exists_layerOrderThreeNorm_liftTranspose_current_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (T.opsA Yc σ s) T.quadA.J) ≤ C * T.γ ∧
      retainedTripleSetLayerOrderThreeNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (T.opsB Yc σ s) T.quadB.J) ≤ C * T.γ := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hB : 0 ≤ ν.Bs := zero_le_one.trans B.linearising.one_le_Bs
  let K := divergenceTransposeConst N ν.L ν.Bs ν.θ (ν.θ / 2)
  have hK : 0 ≤ K := divergenceTransposeConst_nonneg N ν.L _ _ hB
  obtain ⟨c₁, hc₁, _, _, HU⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  obtain ⟨c₂, hc₂, C, hC, H⟩ := exists_sourceNorm_sourceMap_le_of_α_le hG ν
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max (K * C) K, le_max_of_le_right hK,
    fun T hT Yc σ s hs ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hT
  have hU : ∀ μ x, T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ) →
      T.quadA.U μ x ∈ G.carrier := by
    intro μ x hx
    refine (HU T h₁ x fun z hz ↦ hs.region_subset (hs.fine_mem_region_of_dist hx ?_)).1 μ
    linarith [T.a0_le_spacing, T.spacing_pos]
  have hsrc := (H T h₂ (T.quadB.K, T.quadB.ψ, T.quadB.p) Yc σ s hs).trans
    (mul_le_mul_of_nonneg_left hs.sourceNorm_region_le hC)
  constructor
  · refine (layerOrderThreeNorm_liftTranspose_current_le hG T.numA T.termsA hB
      (T.tripleA Yc σ s hs ν.β (Or.inl rfl)) T.vectorBlockSpacing_A hU T.realA.K_skew
      (mul_nonneg hC T.γ_nonneg) hsrc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T.γ_nonneg
  · refine (layerOrderThreeNorm_liftTranspose_current_le hG T.numB T.termsB hB
      (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) T.vectorBlockSpacing_B (fun μ x _ ↦ T.gauge μ x)
      T.realB.K_skew T.γ_nonneg hs.sourceNorm_enlargement_le).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) T.γ_nonneg

end CoreLean.WilsonLoop.TwoRunStep
