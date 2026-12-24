module

public import CoreLean.WalkTA7a
public import CoreLean.WalkW4
public import CoreLean.WalkScalarDirichletTransposeSeries

@[expose] public section

/-! # (W4) for the transposed walks of `G'^T`

BALABAN_CORE.tex, l. 9826. The inverse `(Δ'_𝖺)^{-1}` is symmetric for the trace pairing (`cinv_transpP`). In a basis
`(b_i)` and its dual basis `(d_i)` the transpose is `Tᵀg = Σ_i P₀(g, Tb_i) d_i` (`transpP_apply_eq`), so the transposed
walk terms at `g` are finite combinations of the pairings of the walk terms at the `b_i`; the sum over the walks of
the latter is `(Δ'_𝖺)^{-1}b_i` by (W4) of the walks of `G'`, hence the transposed walk terms have the sum
`((Δ'_𝖺)^{-1})ᵀg = (Δ'_𝖺)^{-1}g` (`walkT_hasSum`), and the terms `k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)` have the sum
`(0, a₀⁻¹G'D^*_{𝐔,μ}k, 0)` (`transposed_hasSum`). -/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse ConcretePairing SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The compressed inverse of the scalar operator is its own transpose.** -/
lemma cinv_transpP (Ω : Set (Site (SequenceAverages.N0 S))) (V : Config N (SequenceAverages.N0 S)) :
    transpP (cinv (piD Ω) (DeltaS S.toDomSeq V (Wf S V))) = cinv (piD Ω) (DeltaS S.toDomSeq V (Wf S V)) := by
  refine (transpP_unique fun f g => ?_).symm
  by_cases h : IsUnit (ckern (piD Ω) (DeltaS S.toDomSeq V (Wf S V)))
  · exact cinv_symm P0 (piD_idem _) (piD_symm _)
      (fun a b _ _ => DeltaS_symm S.toDomSeq V (Wf S V) a b) h f g
  · have hz (f : Fine → Mat) : cinv (piD Ω) (DeltaS S.toDomSeq V (Wf S V)) f = 0 := by
      rw [cinv_apply, Ring.inverse_non_unit _ h]
      simp
    rw [hz f, hz g]
    simp only [map_zero, LinearMap.zero_apply]

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **(W4) for the transposed walks**: where the walk terms of `G'` have the sum `L f` at every `f` and `L` is its own
transpose, the transposed walk terms have the sum `L g` at every `g`. -/
theorem walkT_hasSum {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (L : Module.End ℂ (Fine → Mat)) (hL : transpP L = L)
    (hF : ∀ f, HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD V r))
        j.1.1 j.1.2 f) (L f))
    (g : Fine → Mat) :
    HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      scalarDirichletWalkTLinear hM hR hme heM hD V j.1.1 j.1.2 g) (L g) := by
  let b := Module.finBasis ℂ (Fine → Mat)
  let d := (P0 (N := N) (n := SequenceAverages.N0 S)).dualBasis P0_nondeg b
  have hterm : ∀ j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD,
      scalarDirichletWalkTLinear hM hR hme heM hD V j.1.1 j.1.2 g =
        ∑ i, P0 g (WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD V r))
          j.1.1 j.1.2 (b i)) • d i := fun j => by
    rw [walkT_eq_transpP]
    exact transpP_apply_eq _ g
  have hlim : L g = ∑ i, P0 g (L (b i)) • d i := by
    conv_lhs => rw [← hL]
    exact transpP_apply_eq L g
  rw [hlim]
  refine (hasSum_sum fun i _ => ?_).congr_fun fun j => (hterm j)
  have hc : Continuous (P0 (N := N) (n := SequenceAverages.N0 S) g) :=
    LinearMap.continuous_of_finiteDimensional _
  exact ((hF (b i)).map (P0 (N := N) (n := SequenceAverages.N0 S) g) hc).smul_const (d i)

/-- **(W4) of the second statement**: the terms `k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)` have the sum
`(0, a₀⁻¹G'D^*_{𝐔,μ}k, 0)`, `G' = a₀²(Δ'_𝖺)^{-1}`, at every configuration at which the walk terms of `(Δ'_𝖺)^{-1}` have
their sum. -/
theorem transposed_hasSum {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (hF : ∀ f, HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD V r))
        j.1.1 j.1.2 f) (cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) f))
    (k : Fine → Mat) :
    let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
    HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap
          (a0c • scalarDirichletWalkTLinear hM hR hme heM hD V j.1.1 j.1.2 * DbwL S V μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) k)
      (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap
          (a0c⁻¹ • (a0c ^ 2 • cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))) * DbwL S V μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) k) := by
  intro a0c
  have ha : a0c ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  have hT := walkT_hasSum hme heM hD V _ (cinv_transpP _ V) hF (DbwL S V μ k)
  have z2 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      (0 : Form2 N (SequenceAverages.N0 S))) 0 := hasSum_zero
  have z1 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
      (0 : Form1 N (SequenceAverages.N0 S))) 0 := hasSum_zero
  have h2 := z2.prodMk ((hT.const_smul a0c).prodMk z1)
  have hc : a0c⁻¹ * a0c ^ 2 = a0c := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  convert h2 using 1
  · funext j
    rfl
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
      LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp, LinearMap.smul_apply, smul_smul, hc]

end CoreLean.WalkFamilies
