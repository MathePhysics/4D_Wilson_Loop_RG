module

public import CoreLean.BlockFormBumpAssembly
public import CoreLean.RetainedTestFieldProof
public import CoreLean.CriticalCurrent

@[expose] public section

/-! The critical current on the retained lattice, with the plaquettes of a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open BlockFormDirichlet BlockFormDirichlet.LayerBump ConcretePairing PairConcrete
open LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The curvature restricted to plaquettes with all four corners in the support. -/
def supportCurvature (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (U : Cfg[S]) : Form2 N (SequenceAverages.N0 S) := by
  classical
  exact fun μ ν x => if PlaqIn W μ ν x then curv (aC S) hG U μ ν x else 0

/-- The current obtained by retaining exactly the plaquettes of the support. -/
def supportCurrent (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (U : Cfg[S]) : Forms[S] :=
  Ds2 (aC S) U (supportCurvature S hG W U)

/-- The support contains the endpoint blocks and the test fields of its layer bonds. -/
def CriticalCurrentSupport (S : SeqDom) (W : Set Fine[S]) (U : Cfg[S]) : Prop :=
  ∀ c ∈ retainedLayerBonds S (S.ef '' W),
    (S.ef ⁻¹' S.Δy (c.scale, c.val.2.1) ⊆ W) ∧
    (S.ef ⁻¹' S.Δy (c.scale, S.bend c.scale c.val.2.1 c.val.2.2) ⊆ W) ∧
    ∀ Z : Mat, ∀ μ x, x ∉ bondsOf W μ → singleBump S U c Z μ x = 0

/-- The critical-current bound of Section 9 for the physical support, pairing,
multiscale average and covariant divergence. -/
def RetainedCriticalCurrentTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) : Prop :=
  ∃ εb CJ : ℝ,
    0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set Fine[S]) (U : Cfg[S]), CriticalCurrentSupport S W U →
    (∀ μ x, x ∈ bondsOf W μ → U μ x ∈ G.carrier) →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ εb →
      (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
        (εp * (a0 S / sp S.L S.k j) ^ 2)) →
      (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) →
        (∀ μ x, x ∉ bondsOf W μ → A μ x = 0) →
        (∀ c ∈ retainedLayerBonds S (S.ef '' W),
          Qseq S (fun _ => True) logUnit U A c = 0) →
        pairForm1 (aC S) A (supportCurrent S hG W U) = 0) →
      ∀ j ≤ S.k, ∀ μ x, x ∈ bondsOf (W ∩ S.toDomSeq.Ω j) μ →
        ‖supportCurrent S hG W U μ x‖ ≤ CJ * εp / sp S.L S.k j ^ 3

end

end CoreLean.RetainedVariational
