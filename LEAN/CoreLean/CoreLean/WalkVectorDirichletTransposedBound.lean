import CoreLean.WalkVectorDirichletAdjoint
import CoreLean.WalkVectorDirichletContraction

/-! The single-block bound for a transposed retained vector factor. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse ConcretePairing PairConcrete SequenceSymmetry BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3000 in
-- The exterior source only sees the global projection after the cutoff.
/-- Assemble the transposed single-block bound on the actual retained
factor using the interior and exterior projection estimates. -/
theorem projected_vector_dirichlet_transposed_factor_bound
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM) (J : Forms) (p : Bp S) {m : ℝ}
    (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0)
    (hret : piF1 hG (S.ef ⁻¹' ΩD) J = J)
    {bE bI bO bC δ : ℝ} (hbE : 0 ≤ bE) (hbI : 0 ≤ bI) (hbO : 0 ≤ bO) (hbC : 0 ≤ bC) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := vectorDirichletDP hG S U D
    let Q : Op := vectorDirichletDP hG T U C
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let A := Asop S hG U
    let M := (S.L : ℝ) ^ S.mM
    let I := inF hM hR (q := q)
    let O := outF hM hR (q := q)
    (∀ i x, ‖H (F (H (A J) - A (H J))) i x‖ ≤
      bE / M * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (p ∈ I → ∀ i x, ‖H (F (H (Q J) - Q (H J))) i x‖ ≤
      bC / M * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    BB (aB S) (dB S) (H * F * H * (P - Q) * HL (blkI S I) : Op)
      (nrmB1 S) (nrmB1 S) (ptsB hM hR q) I (bI / M) 0 δ →
    BB (aB S) (dB S) (H * F * H * P * HL (blkI S O) : Op)
      (nrmB1 S) (nrmB1 S) (ptsB hM hR q) O (bO / M) 0 δ →
    ∀ i x, ‖(piF1 hG D * vectorDirichletFactorT hG hM hR hme heM hD U q) J i x‖ ≤
      Real.sqrt N * (bE + 4 * bI + 4 * bO + bC) / M *
        Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  intro hEll hComm hInner hOuter i x
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := vectorDirichletDP hG S U D
  let Q : Op := vectorDirichletDP hG T U C
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let A := Asop S hG U
  let M := (S.L : ℝ) ^ S.mM
  let I := inF hM hR (q := q)
  let O := outF hM hR (q := q)
  let E := Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1))
  let V := vectorDirichletFactorT hG hM hR hme heM hD U q
  let X := H (F (H (A J) - A (H J)))
  let Y := H (F (H ((P - Q) J)))
  let Z := H (F (H (Q J) - Q (H J)))
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmask (Y : Finset (Bp S)) (hp : p ∈ Y) : HL (blkI S Y) J = J := by
    funext j z
    change (blkI S Y z : ℂ) • J j z = J j z
    by_cases hz : bc S.toDomSeq z = p.1
    · have h : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = p := Subtype.ext hz
      simp [blkI, h, hp]
    · rw [hsrc j z hz, smul_zero]
  have hV : ‖V J i x‖ ≤ (bE + 4 * bI + 4 * bO + bC) / M * E * m := by
    have hX : ‖-X i x‖ ≤ bE / M * E * m := (norm_neg _).trans_le (hEll i x)
    by_cases hp : p ∈ I
    · have h := vector_BB_zero_single S (H * F * H * (P - Q) * HL (blkI S I))
        (ptsB hM hR q) I (div_nonneg hbI hM₀) hm hInner p J hJ hsrc i x
      simp only [mul_apply_eq_comp, hmask I hp] at h
      have he : V J = -X + Y + Z :=
        vector_factor_transposed_terms hM hR hme heM hD hG U hU q hq J hret
      have hY : ‖Y i x‖ ≤ 4 * (bI / M) * E * m := h
      have hZ : ‖Z i x‖ ≤ bC / M * E * m := hComm hp i x
      rw [he]
      change ‖-X i x + Y i x + Z i x‖ ≤ _
      refine ((norm_add_le (-X i x + Y i x) (Z i x)).trans
        (add_le_add ((norm_add_le (-X i x) (Y i x)).trans (add_le_add hX hY)) hZ)).trans ?_
      have h₀ : 0 ≤ 4 * bO / M * E * m := by positivity
      linarith only [h₀, show (bE + 4 * bI + 4 * bO + bC) / M * E * m =
        bE / M * E * m + 4 * (bI / M) * E * m + bC / M * E * m + 4 * bO / M * E * m by ring]
    · have hpO : p ∈ O := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hn
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have h := vector_BB_zero_single S (H * F * H * P * HL (blkI S O))
        (ptsB hM hR q) O (div_nonneg hbO hM₀) hm hOuter p J hJ hsrc i x
      simp only [mul_apply_eq_comp, hmask O hpO] at h
      let ZO := H (F (H (P J)))
      let JO := HL (blkI S O) J
      have he : V JO =
          -(H (F (H (A JO) - A (H JO)))) + (H * F * H * P * HL (blkI S O) : Op) J :=
        vector_factor_transposed_exterior hM hR hme heM hD hG U hU q hq hML J hret
      have hJO : JO = J := hmask O hpO
      have he' : V J = -X + ZO := by
        simpa only [mul_apply_eq_comp, hmask O hpO, hJO] using he
      have hZO : ‖ZO i x‖ ≤ 4 * (bO / M) * E * m := h
      rw [he']
      change ‖-X i x + ZO i x‖ ≤ _
      refine ((norm_add_le (-X i x) (ZO i x)).trans (add_le_add hX hZO)).trans ?_
      have h₀ : 0 ≤ (4 * bI + bC) / M * E * m := by positivity
      linarith only [h₀, show (bE + 4 * bI + 4 * bO + bC) / M * E * m =
        bE / M * E * m + 4 * (bO / M) * E * m + (4 * bI + bC) / M * E * m by ring]
  change ‖(bondsOf D i).indicator (fun z => piProj hG (V J i z)) x‖ ≤ _
  by_cases hx : x ∈ bondsOf D i
  · rw [Set.indicator_of_mem hx]
    refine (WalkGSeries.norm_piProj_le hG _).trans ?_
    exact (mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _)).trans_eq (by
      change _ = Real.sqrt N * (bE + 4 * bI + 4 * bO + bC) / M * E * m
      ring)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity


end WalkLocal
end CoreLean
