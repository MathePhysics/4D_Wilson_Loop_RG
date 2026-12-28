module

public import CoreLean.GridLocalUnits
public import CoreLean.GridParam
public import CoreLean.RealWalkFamiliesII
public import CoreLean.LGStmt

@[expose] public section

/-! # The walks of `G'` (`thm:walks`(iii)) under grid maps

The family of `thm:walks`(iii) is `(G'_ω)` on the walks of the cubes of `𝒟`, and its transpose `(G'^T_ω)` on the
reversed walks. The families `a₀²G'_ω` and `a₀²G'^T_ω` are carried (`famTransport_scalarI`, `famTransport_supT` with
the identity); `a₀` is the same number in both settings (`a0_eq`), so the terms themselves are carried
(`famTransport_walksIII`, `famTransport_walksIIIT`).
* `WGrid.famTransport_walksIII`, `WGrid.famTransport_walksIIIT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity SequenceAverages SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid) (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)

/-- `a₀² ≠ 0`. -/
lemma a0sq_ne : (((SequenceAverages.a0 G.T : ℝ) : ℂ)) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos G.T).ne')

/-- **`eq:walk-locality` for the walks of `G'`** (`thm:walks`(iii)): the terms `G'_ω`. -/
theorem famTransport_walksIII :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ωD RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) j.1.1 j.1.2))
      (G.ωD' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ.U (SFBounds.Wf G.T' Φ.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ.U r)) j.1.1 j.1.2)) := by
  have h := (G.famTransport_scalarI 𝔔 RW).comp_left
    ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ •
      ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ))
    ((((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ •
      ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ))
    (T₃ := fun f => G.τ.transportL (N := N) G.X f) fun g => by
      show ((((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ • G.τ.transportL G.X g) =
        G.τ.transportL G.X ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ • g)
      rw [map_smul, G.a0_eq]
  refine h.congr (fun j Φ => ContinuousLinearMap.ext fun f => ?_) (fun j Φ => ContinuousLinearMap.ext fun f => ?_)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (G.a0sq_ne), one_smul]
  · have h0 : (((SequenceAverages.a0 G.T' : ℝ) : ℂ)) ^ 2 ≠ 0 := by rw [G.a0_eq]; exact G.a0sq_ne
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- **`eq:walk-locality` for the transposed walks of `G'`** (`thm:walks`(iv)'s `G'^T_ω`): the terms `G'^T_ω` on the
reversed walks. -/
theorem famTransport_walksIIIT :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U j.1.1 j.1.2))
      (G.ω' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ.U j.1.1 j.1.2)) := by
  have h := (G.famTransport_supT 𝔔 RW none).comp_left
    ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ •
      ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ))
    ((((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ •
      ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ))
    (T₃ := fun f => G.τ.transportL (N := N) G.X f) fun g => by
      show ((((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ • G.τ.transportL G.X g) =
        G.τ.transportL G.X ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ • g)
      rw [map_smul, G.a0_eq]
  refine h.congr (fun j Φ => ContinuousLinearMap.ext fun f => ?_) (fun j Φ => ContinuousLinearMap.ext fun f => ?_)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, permSel_none, supFac, diffSel, if_true, Module.End.mul_apply,
      Module.End.one_apply, smul_smul, inv_mul_cancel₀ (G.a0sq_ne), one_smul]
  · have h0 : (((SequenceAverages.a0 G.T' : ℝ) : ℂ)) ^ 2 ≠ 0 := by rw [G.a0_eq]; exact G.a0sq_ne
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, permSel_none, supFac, diffSel, if_true, Module.End.mul_apply,
      Module.End.one_apply, smul_smul, inv_mul_cancel₀ h0, one_smul]

end WGrid

end GridMaps
end CoreLean
