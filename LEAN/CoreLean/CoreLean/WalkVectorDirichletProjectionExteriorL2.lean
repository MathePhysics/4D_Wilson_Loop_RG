module

public import CoreLean.WalkDirichletProjectionExteriorInput
public import CoreLean.WalkVectorDirichletProjectionL2

@[expose] public section

/-! The projection difference in the differentiated vector remainder
on every original output block. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  SequenceOperators BlockCalc SequenceSymmetry VecUnits ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "ScalarOp" => Module.End ℂ (Fine → Mat)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
-- The bilateral scalar comparison supplies the two windows needed by interpolation.
/-- The full projection-difference contribution in the differentiated
remainder. The hypotheses compare the projections on inner blocks;
separation supplies the same inverse-size gain on exterior blocks. -/
theorem vector_dirichlet_projection_difference_all_blocks_l2
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {b bG bL ρ σ A c cT : ℝ}
    (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hρ : 0 < ρ) (hcT : 0 ≤ cT)
    (hσ : 0 ≤ σ) (hRate : 2 * σ ≤ ρ / 4) (hA : 0 ≤ A)
    (hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let dl : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : ScalarOp := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let Q : Op := vectorDirichletDP hG S U D - (show Op from vectorDirichletDP hG T U Dl)
    let I := inF hM hR (q := q)
    let Yi := ptsB hM hR q
    let H := HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let K := b + (16 * (S.L : ℝ) ^ 3 / ρ) *
      (bG + bL * ((S.L : ℝ) ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * cT))
    UnitG' S hG d → UnitMD S hG d → UnitG' T hG dl → UnitMD T hG dl →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ cT) →
    (∀ κ ν : Fin 4,
      let A : ScalarOp := DfwL S U κ * (P - Pl) * DbwL S U ν
      BB (aB S) (dB S) (fun f => hmul (blkI S I) (A (hmul (blkI S Yi) f)))
        (nrmB S) (nrmB S) I Yi (b / M) (-2) (ρ / 4) ∧
      BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A (hmul (blkI S I) f)))
        (nrmB S) (nrmB S) Yi I (b / M) (-2) (ρ / 4) ∧
      BB (aB S) (dB S) (DfwL S U κ * P * DbwL S U ν : ScalarOp)
        (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) ρ ∧
      BB (aB T) (dB T) (show Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) from
        DfwL S U κ * Pl * DbwL S U ν)
        (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) ρ) →
    ∀ y p₀ : Bp S, (∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c) →
    ∀ v : Forms,
      (∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
        (s * aB S p) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) →
      n2 (restr (↑(block(y.1)) : Set Fine) (Q (H v))) ≤
        (Real.sqrt ((N : ℝ) ^ 3) * (16 * K) * A * c) / (M * (s * aB S y)) *
          Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  intro hGS hMS hGT hMT hsumT hBb y p₀ hsum v hv
  let K := b + (16 * (S.L : ℝ) ^ 3 / ρ) *
    (bG + bL * ((S.L : ℝ) ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * cT))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBB (κ ν : Fin 4) := block_dirichlet_projection_difference_bilateral hM hR hme heM hD hG
    U q hq hML (ptsB hM hR q) (ptsB_subset_projectionNearF hM hR q)
    κ ν hb hbG hbL hρ hcT hεS hεT hsumT (hBb κ ν).1 (hBb κ ν).2.1 (hBb κ ν).2.2.1 (hBb κ ν).2.2.2
  have hFull (f : Fine → Mat) : hmul (blkI S (Finset.univ : Finset (Bp S))) f = f := by
    funext x
    simp [blkI, hmul]
  refine vector_dirichlet_projection_difference_profile_l2 hG hM hR hme heM hD U q hq Finset.univ
    hK hσ hRate hA hGS hMS hGT hMT ?_ ?_ y p₀ (Finset.mem_univ y) hsum v hv
  · intro κ ν
    simpa only [hFull] using (hBB κ ν).1
  · intro κ ν
    simpa only [hFull] using (hBB κ ν).2

end WalkLocal
end CoreLean
