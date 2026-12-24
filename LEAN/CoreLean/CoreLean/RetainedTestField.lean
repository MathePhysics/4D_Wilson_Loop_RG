module

public import CoreLean.RetainedFunctionFieldProof
public import CoreLean.BlockFormBumpTest

@[expose] public section

/-! The test-field corollary on the actual transported field, covariant
derivatives, and corrected layer data. -/

namespace CoreLean.BlockFormDirichlet.LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks
  BlockHolonomies ConcretePairing

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Cφ" => (1280 : ℝ)

/-- The two clauses of the test-field corollary, with physical spacings
in the layer norm, derivative, and transpose pairing. -/
structure RetainedTestFieldClaims (G : GaugeGroup N) (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (CQ : ℝ) : Prop where
  field_estimates :
    ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) →
      (∑ i : Fin 4, ∑ x : Site (SequenceAverages.N0 S),
        (a0 S ^ 4 / sp S.L S.k (S.toDomSeq.sc x) ^ 2) * hs2 (field S U ν i x)) ≤
        2 * Cφ^2 * layerSq S ν ∧
      (∑ κ : Fin 4, ∑ i : Fin 4, ∑ x : Site (SequenceAverages.N0 S),
        a0 S ^ 4 * hs2 (Dfw (a0 S : ℂ) U κ (field S U ν i) x)) ≤
        128 * Cφ^2 * layerSq S ν ∧
      ∀ (κ i : Fin 4) (x : Site (SequenceAverages.N0 S)),
        Dfw (a0 S : ℂ) U κ (field S U ν i) x =
          ∑ c, gradientTerm S U c i κ x (ν c) ∧
        ∀ c : LBond S,
          hs (gradientTerm S U c i κ x (ν c)) ≤ 2 * Cφ * c.ac⁻¹ * hs (ν c) ∧
          (S.ef x ∉ S.Δy (c.scale, center S c) →
            S.ef (x + unit _ κ) ∉ S.Δy (c.scale, center S c) →
            gradientTerm S U c i κ x (ν c) = 0)
  corrected_estimates :
    ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lie) →
      let ν' := (1 - raisingError S U) (testInput S μ)
      let f := field S U ν'
      let q := Qseq S (fun _ => True) logM U f
      let m := ∑ c : LBond S, c.ac^6 * hs2 (μ c)
      let p := pairForm1 (a0 S : ℂ) (QseqStar S (fun _ => True) logM U μ) f
      p = ∑ c, (c.ac : ℂ)^4 * ntr (μ c * q c) ∧
      p.im = 0 ∧ m / 2 ≤ p.re ∧
      layerSq S ν' ≤ (1 + functionFieldC1 N CQ)^2 * m ∧
      layerSq S q ≤ 9 / 4 * m

/-- One choice of the function-field threshold works simultaneously
for both test-field clauses and every allowed sequence. -/
def RetainedTestFieldCorollary (G : GaugeGroup N) (L : ℕ) (c4 CQ : ℝ) : Prop :=
  ∃ cf C3 : ℝ, 0 < cf ∧ cf ≤ c4 * (L : ℝ)^(-2 : ℤ) ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ cf →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
        (εp * (a0 S / sp S.L S.k j)^2)) →
      18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 →
      functionFieldC0 N S.L C3 * (1 + functionFieldC1 N CQ) * εp ≤ 1 / 2 →
      RetainedFunctionFieldClaims G S U εp CQ C3 ∧ RetainedTestFieldClaims G S U CQ

end

end CoreLean.BlockFormDirichlet.LayerBump
