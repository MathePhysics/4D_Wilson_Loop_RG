module

public import CoreLean.TransposedWalksStatementT
public import CoreLean.VW4g4a
public import CoreLean.WilsonLoop.Proof.LatticeInvariance
public import CoreLean.GridScalarFam
public import CoreLean.WilsonLoop.Core.SignedPermRelativeAverage

@[expose] public section

/-! # The families of `lem:transposed-walks` under grid maps

`eq:walk-locality` for the families of `lem:transposed-walks` at `Ω_D = 𝕋`: (i) is the family `a₀²G'_ω` of
`lem:sup-walks` (`famTransport_supKG`); (ii) is the family `a₀²G'^T_ω` on the reversed walks (`famTransport_supT` with
the identity) followed by the embedding `k ↦ (0, k, 0)` into the sources in divergence form, which the transports carry
(`embS_transport`).
* `WGrid.embS_transport`, `WGrid.famTransport_twII`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit SmallFieldDecay CompressedInverse

variable {N : ℕ}

/-- The embedding `k ↦ (0, k, 0)` of the `0`-forms into the sources in divergence form. -/
abbrev embS (S : SeqDom) (N : ℕ) : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    Form2 N (SequenceAverages.N0 S) × (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) ×
      Form1 N (SequenceAverages.N0 S) :=
  (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
    ((ContinuousLinearMap.id ℂ _).prod
      (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)))

namespace WGrid

variable (G : WGrid)

/-- **The embedding `k ↦ (0, k, 0)` under the transports.** -/
lemma embS_transport (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    embS G.T' N (G.τ.transportL G.X g) = G.τ.transportSrc G.X (embS G.T N g) := by
  show ((0 : Form2 N (SequenceAverages.N0 G.T')), (G.τ.transportL G.X g, (0 : Form1 N (SequenceAverages.N0 G.T')))) =
    ((fun μ ν => G.τ.transportL G.X (0 : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)),
      (G.τ.transportL G.X g, fun μ => G.τ.transportL G.X (0 : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)))
  simp only [map_zero]
  rfl

/-- **`eq:walk-locality` for the family of `lem:transposed-walks`(ii)**: `k ↦ (0, a₀²G'^T_ωk, 0)` on the reversed walks. -/
theorem famTransport_twII [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (supWalkRev G.hD RW)
      (fun j Φ => (embS G.T N).comp (LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 G.T : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U j.1.1 j.1.2)))
      (supWalkRev G.hD' RW)
      (fun j Φ => (embS G.T' N).comp (LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 G.T' : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ.U j.1.1 j.1.2))) := by
  have h := (G.famTransport_supT 𝔔 RW none).comp_left (embS G.T N) (embS G.T' N) fun g => G.embS_transport g
  refine h.congr (fun j Φ => ?_) (fun j Φ => ?_)
  · simp [supFac, diffSel, permSel]
  · simp [supFac, diffSel, permSel]

end WGrid

end GridMaps
end CoreLean
