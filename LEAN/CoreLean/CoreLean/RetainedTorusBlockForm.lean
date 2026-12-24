module

public import CoreLean.RetainedPropagatorCorollary
public import CoreLean.RetainedTestField
public import CoreLean.BlockFormBumpAssembly

@[expose] public section

/-! The block form of the physical vector propagator on the torus. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  ConcretePairing PairConcrete SmallFieldBlocks SFBounds BlockHolonomies
  WalkLocal LayerBump

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The test-field energy coefficient at the chosen averaging constant. -/
def torusBlockEnergyCoefficient (N : ℕ) (CQ : ℝ) : ℝ :=
  2^10 * (1280 : ℝ)^2 * (1 + functionFieldC1 N CQ)^2

/-- The normalized trace of the torus block form, including the physical
weights of its pairing and the mass controlled by the lower bound. -/
def RetainedTorusBlockFormClaims {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (γb : ℝ) : Prop :=
  ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lie) →
    let Q := Qseq S (fun _ => True) logM U
    let Qstar := QseqStar S (fun _ => True) logM U
    let Gvec := GsD S hG (fun _ => True) logM U 1 Set.univ (aC_ne S)
    let v := Gvec (Qstar μ)
    let p := pairLB S N μ (Q v)
    p = ∑ c, (c.ac : ℂ)^4 * ntr (μ c * Q v c) ∧
    p.im = 0 ∧ γb * (∑ c, c.ac^6 * hs2 (μ c)) ≤ p.re

/-- The gauge regimes and uniform coefficients use the same size and
smallness parameters as the propagator corollary. -/
def RetainedTorusBlockFormTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (c4 CQ : ℝ) : Prop :=
  ∃ P : RetainedPropagatorCorollaryParameters L,
    10 ≤ L ^ P.size.m₁ ∧ P.size.m_sf ≤ P.size.m₁ ∧ 0 < P.cutoff N c4 ∧
    ∃ cf cb γb : ℝ,
      0 < cf ∧ cf ≤ c4 * (L : ℝ)^(-2 : ℤ) ∧
      0 < cb ∧ cb ≤ cf ∧ 0 < γb ∧ γb ≤ 1 ∧ γb = (4 * torusBlockEnergyCoefficient N CQ)⁻¹ ∧
      ∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R →
        ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ α₀ : ℝ, 0 ≤ α₀ → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
            (S.L : ℝ)^S.mM * α₀ ≤ P.cutoff N c4 →
          ((P.size.m₁ ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT) ∨
            (P.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
              (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
          ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ cb →
            (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
              (εp * (a0 S / sp S.L S.k j)^2)) →
            RetainedTorusBlockFormClaims hG S U γb

end

end CoreLean.BlockFormDirichlet
