module

public import CoreLean.WilsonLoop.Core.ThirdPairRead
public import CoreLean.WilsonLoop.Core.RegionClassRead

/-!
# The deep pair of a configuration which a regular term reads

Core, `prop:chain-membership`(iii), `lem:sets-in-spaces`: the regular terms of the scale `j` read the third configuration of an operation on domains in the region `Λ_j^{∼-1}` of the label. Such a
domain is interior in `Ω_j`, so that the pair of the configuration, which lies in `𝔈_j(X; θρ)` or in `𝔈_n(X; ρ)`, is joined to real pairs in the class of the pairs over which the terms of the second
family are defined.

* `StepFrame.IsReadPair.exists_deepPair`: the deep pair.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {Φ : StepFrame C G}

/-- **The configuration which a regular term reads gives a deep pair of the scale of the term** on the domain `X ⊆ Λ_j`, with the entries `(R, J(R))` up to the second entry at the bonds which are not
interior. -/
theorem StepFrame.IsReadPair.exists_deepPair (hΦ : Φ.HasClass) {ℓ : Label C n} (f : ℓ.Formation) (hR24 : ∀ i ≤ n, 24 ≤ C.R i) (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ)) {s : PairSize}
    {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj : j ≤ n) (hjk : j ≤ C.k) {X : Finset (Site C.size)} (hΛ : X ⊆ ℓ.Λ j) (hW : X ⊆ ℓ.support) {R : Config N C.size} (h : Φ.IsReadPair ℓ s 𝒬 j X R) :
    ∃ (P : PairData Φ.D₀.toSeqDom N) (F : BaseForms N Φ.D₀.toSeqDom), JoinedToReal G {p | IsDeepPair Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j (C.toScales.toTorus X) p} (P, F) ∧
      (∀ b ∈ bondsIn X, R b.1 b.2 = P.Ub b.1 (b.2.cast Φ.D₀.size_eq_N0)) ∧ ∀ b ∈ innerBondsIn X, current (C.spacing 0 : ℂ) Φ.c.hG R b.1 b.2 = P.J b.1 (b.2.cast Φ.D₀.size_eq_N0) := by
  obtain ⟨P, rfl, hPΩ, hPX, ⟨F, hF⟩, -, -, hU, hJ⟩ := h
  rw [Finset.inter_eq_left.2 hW] at hPX hU hJ
  have hsep : P.IsSeparated := PairData.IsSeparated.of_seq (S := Φ.D₀.toSeqDom) hRM hjk rfl (Ω := ℓ.toDomainSeq.toSeqDom.Ω) hPΩ ℓ.toDomainSeq.toSeqDom.Ω_zero ℓ.toDomainSeq.toSeqDom.sep
  refine ⟨_, _, (hF.large hΦ.valid hsep).isDeepPair_third (r₀ := Φ.r₀) (r₁ := Φ.r₁) (c := Φ.cD) (𝓡₀ := Φ.roots) hΦ.le_L hΦ.valid hsep hPX.ge (fun x hx z hz => ?_) (fun i hi => ?_) fun i hi => ?_, hU, hJ⟩
  · rw [hPΩ P.j le_rfl]
    exact f.mem_Ω_of_dist_le hR24 hj Φ.D₀ (Scales.toTorus_mono hΛ hx) hz
  · linarith only [hΦ.third₀ i (hi.trans hjk), hΦ.valid.ρ₀_nonneg i]
  · linarith only [hΦ.third₁ i (hi.trans hjk), hΦ.valid.ρ₁_nonneg i]

end CoreLean.WilsonLoop

end
