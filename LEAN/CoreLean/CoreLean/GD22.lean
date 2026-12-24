module

public import CoreLean.GD21

@[expose] public section

/-! # `lem:g-walks`: `G = G_0S` for a right inverse `S` of `I - πR_Gπ`

BALABAN_CORE.tex, proof of `thm:walks`(ii) for `G` and of `lem:g-walks` (l. 9984–9988): the series of `G` needs only a right
inverse `S` of `I - πR_Gπ` on the retained bonds; `lem:walk-expansion-product`(ii) supplies one, with a family, from the
family of `πR_Gπ`. The argument is that of `vector_series_cubes` with `cinv_of_remainder` in place of the Neumann series.
* `vector_cinv_of_inverse`. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`G = G_0S`** for any right inverse `S` of `I - πR_Gπ` on the retained bonds (`cinv_of_remainder`), at a
configuration where the local operators are invertible. -/
theorem vector_cinv_of_inverse (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q))) :
    let D := S.ef ⁻¹' ΩD
    let P : Module.End ℂ Forms := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Forms :=
      fun q => HL (hWDir S hM hR hD q)
    let Gq := vectorCubeGreen hM hR hme heM hD hG U
    let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
    let R := (P * WalkIdentities.RG A (A - Δ) Pq H Gq) * P
    ∀ Sinv : Module.End ℂ Forms, (1 - R) * Sinv = 1 →
      IsUnit (ckern P Δ) ∧ cinv P Δ = WalkIdentities.G0 H Gq * Sinv := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let P : Module.End ℂ Forms := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
    HL (hWDir S hM hR hD q)
  let Gq := vectorCubeGreen hM hR hme heM hD hG U
  let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
  let R := P * WalkIdentities.RG A (A - Δ) Pq H Gq
  intro Sinv hS
  have hPP : P * P = P := LinearMap.ext (piF1_idem hG D)
  have hH q : P * H q = H q * P := LinearMap.ext (piF1_hmul hG D _)
  have hGq q : P * Gq q = Gq q ∧ Gq q * P = Gq q := by
    let C := scalarCubeDir hM hR hme heM hD q
    let E : Module.End ℂ Forms := piF1 hG C
    let K := vectorCubeOp hM hR hme heM hD hG U q
    let V := cinv E K
    change P * V = V ∧ V * P = V
    have hCD : C ⊆ D := by
      unfold C scalarCubeDir
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.empty_subset _
    obtain ⟨hPE, hEP⟩ := piF1_nested hG hCD
    have h₁ : E * V = V := LinearMap.ext (P_cinv (T := K) (piF1_idem hG C))
    have h₂ : V * E = V := LinearMap.ext (cinv_P (T := K) (piF1_idem hG C))
    change P * E = E at hPE
    change E * P = E at hEP
    constructor
    · calc P * V = P * (E * V) := congrArg (P * ·) h₁.symm
        _ = V := by rw [← mul_assoc, hPE, h₁]
    · calc V * P = (V * E) * P := congrArg (· * P) h₂.symm
        _ = V := by rw [mul_assoc, hEP, h₂]
  have hPG : P * WalkIdentities.G0 H Gq = WalkIdentities.G0 H Gq := by
    unfold WalkIdentities.G0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← mul_assoc, ← mul_assoc, hH, mul_assoc (H q), (hGq q).1]
  have hGP : WalkIdentities.G0 H Gq * P = WalkIdentities.G0 H Gq := by
    unfold WalkIdentities.G0
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by
      rw [mul_assoc, ← hH, ← mul_assoc, mul_assoc (H q), (hGq q).2]
  have hf := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM2 hRMS hn hRMT hK
  change P * (Δ * WalkIdentities.G0 H Gq) = P - R at hf
  have hPR : P * R = R := by
    dsimp only [R]
    rw [← mul_assoc, hPP]
  exact WalkGSeries.cinv_of_remainder P Δ (WalkIdentities.G0 H Gq) R Sinv hPP hPG hGP
    (by rw [mul_assoc, hf, hPR]) hS

end WalkLocal
end CoreLean
