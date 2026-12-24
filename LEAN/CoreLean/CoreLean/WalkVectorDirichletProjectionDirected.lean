module

public import CoreLean.WalkDirichletProjectionExteriorInput
public import CoreLean.WalkDirichletProjectionVectorBridge

@[expose] public section

/-! Directed kernel bounds for the vector projection difference. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  SequenceOperators BlockCalc SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "ScalarOp" => Module.End ℂ (Fine → Mat)
local notation "Op" => Module.End ℂ Forms
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The scalar input to the two directed vector projection estimates.
The stencil windows use rate ρ / 4, and both whole-lattice kernels use ρ. -/
def ScalarProjectionRows (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (b bG bL ρ : ℝ) : Prop :=
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : ScalarOp := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let I := inF hM hR (q := q)
    let Yi := ptsB hM hR q
    let M := (S.L : ℝ) ^ S.mM
    ∀ κ ν : Fin 4,
      let A : ScalarOp := DfwL S U κ * (P - Pl) * DbwL S U ν
      BB (aB S) (dB S) (fun f => hmul (blkI S I) (A (hmul (blkI S Yi) f)))
        (nrmB S) (nrmB S) I Yi (b / M) (-2) (ρ / 4) ∧
      BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A (hmul (blkI S I) f)))
        (nrmB S) (nrmB S) Yi I (b / M) (-2) (ρ / 4) ∧
      BB (aB S) (dB S) (DfwL S U κ * P * DbwL S U ν : ScalarOp)
        (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) ρ ∧
      BB (aB T) (dB T) (show Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) from
        DfwL S U κ * Pl * DbwL S U ν)
        (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) ρ
/-- The two restrictions of the physical vector projection difference satisfy
the same order-minus-two kernel bound with the inverse cube size gain. -/
theorem vector_dirichlet_projection_difference_bilateral_BB
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {b bG bL ρ cT : ℝ}
    (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hρ : 0 < ρ) (hcT : 0 ≤ cT)
    (hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let Q : Op := vectorDirichletDP hG S U D - (show Op from vectorDirichletDP hG T U Dl)
    let Yi := ptsB hM hR q
    let s := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let K := b + (16 * (S.L : ℝ) ^ 3 / ρ) *
      (bG + bL * ((S.L : ℝ) ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * cT))
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ cT) →
    ScalarProjectionRows hG hM hR hme heM hD U q hq b bG bL ρ →
    BB (aB S) (dB S) (Q * HL (blkI S Yi) : Op)
      (nrmB1 S) (nrmB1 S) Finset.univ Yi (((s ^ 2)⁻¹ * (4 * K)) / M) (-2) (ρ / 4) ∧
    BB (aB S) (dB S) (HL (blkI S Yi) * Q : Op)
      (nrmB1 S) (nrmB1 S) Yi Finset.univ (((s ^ 2)⁻¹ * (4 * K)) / M) (-2) (ρ / 4) := by
  classical
  dsimp only
  intro hsumT hBb
  dsimp only [ScalarProjectionRows] at hBb
  let Yi := ptsB hM hR q
  let s := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let K := b + (16 * (S.L : ℝ) ^ 3 / ρ) *
    (bG + bL * ((S.L : ℝ) ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * cT))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hMpos : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hBB (κ ν : Fin 4) :=
    block_dirichlet_projection_difference_bilateral hM hR hme heM hD hG
      U q hq hML Yi (ptsB_subset_projectionNearF hM hR q)
      κ ν hb hbG hbL hρ hcT hεS hεT hsumT
      (hBb κ ν).1 (hBb κ ν).2.1 (hBb κ ν).2.2.1 (hBb κ ν).2.2.2
  have hFull (f : Fine → Mat) : hmul (blkI S (Finset.univ : Finset (Bp S))) f = f := by
    funext x
    simp [blkI, hmul]
  have he : 4 * ‖(s : ℂ)⁻¹‖ ^ 2 * (K / M) = ((s ^ 2)⁻¹ * (4 * K)) / M := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le, ← inv_pow]
    ring
  have hForward := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG
    U q hq Finset.univ Yi (div_nonneg hK hMpos.le)
    (fun κ ν => BB_congr (fun f => by rw [hFull]) (hBB κ ν).1)
  have hTranspose := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG
    U q hq Yi Finset.univ (div_nonneg hK hMpos.le)
    (fun κ ν => BB_congr (fun f => by rw [hFull]) (hBB κ ν).2)
  rw [he] at hForward hTranspose
  constructor
  · refine BB_congr (fun v => ?_) hForward
    funext κ
    rw [hFull]
    rfl
  · refine BB_congr (fun v => ?_) hTranspose
    have hu : (fun ν : Fin 4 => hmul (blkI S Finset.univ) (v ν)) = v :=
      funext fun ν => hFull (v ν)
    rw [hu]
    rfl

end WalkLocal
end CoreLean
