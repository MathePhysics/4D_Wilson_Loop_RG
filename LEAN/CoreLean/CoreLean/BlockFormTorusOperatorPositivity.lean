import CoreLean.PropagatorsCorDirichletPositivity

/-! From local vector positivity and the remainder bound to positivity of the torus operator. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom WalkBridge WalkLocal SFBounds SequenceAverages SequenceOperators ConcretePairing
  CompressedInverse PairConcrete SmallFieldBlocks SequenceIndex CriticalSequence SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 4700 in
set_option maxHeartbeats 4400000 in
-- The physical torus operator uses the actual local first remainder identity.
/-- Positive local inverses and the physical remainder contraction
give strict positivity of the real vector operator on the torus. -/
theorem torus_vector_operator_positive_of_walk (S : SeqDom) {G : GaugeGroup N}
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hM₂ : 2 ≤ S.mM)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR Set.univ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMq : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U f c ∈ G.lie)
    (hKq : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      let K := vectorCubeGreen hM hR hme heM hD hG U q
      ∀ f : Form1 N (SequenceAverages.N0 S), piF1 hG D f = f → (∀ i x, f i x ∈ G.lie) →
        (∀ i x, K f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC T) (K f) f).re)) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
    let P := piF1 hG d.ΩD
    let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
    let H := fun q => HL (N := N) (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let A := Asop S hG U
    let R := P * WalkIdentities.RG A (A - Δ)
      (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    UnitG' S hG d → UnitMD S hG d → IsUnit (ckern P Δ) →
      (∀ f, √(∑ z, a0 S ^ 4 * ∑ i, hs2 (R f i z)) ≤
        (1 / 2) * √(∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z))) →
      ∀ f, (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (pairForm1 (aC S) (Δ f) f).re := by
  intro d P Δ H F A R hKD hMD hKG hRhalf f hf hf0
  have hfP : P f = f := piF1_lie S hG (fun i z => GaugeGroup.lie_subset_lieC (hf i z))
  exact (retained_vector_positive_of_walk hG hM hR hme heM hD hGc U hU hM₂ hRM hn hRMq hKq
    hLocal hW hQ hKD hMD hKG hRhalf f hfP hf hf0).2

end CoreLean.BlockFormDirichlet
