module

public import CoreLean.GridSupT
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The sites of the ball of a cube with `CubeOK`

At a site `x` of the ball `B(□, ρ₀)` of the local Green function of a cube with `CubeOK`: `x ∈ X`, the scales of the
local sequences of `□` and of `τ□` agree at `x` and `τ(x)`, and the box of the radius `R` around `x` lies in `X` with the
configurations related (`WGrid.ball_facts`): the hypotheses of `local_block_agree`, `local_Qd_pt`, `local_Qsd_pt` and
`local_DeltaS_pt_gen`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **The facts at a site of the ball of a cube with `CubeOK`.** -/
theorem ball_facts {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) :
    x ∈ G.X ∧
      ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
          (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq.sc (G.τ.map x) =
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq.sc x ∧
      ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq.sc x ≤
        (q.1 : ℕ) + 1 ∧
      (∀ i, |(x i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) ∧
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (G.R q.1 : ℤ)) → ofs x w ∈ G.X ∧
        G.τ.CorrAt U U' (ofs x w)) := by
  have hq' := hq
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hbig := hq.2.2.2.2.2
  obtain ⟨hΩX, -, -⟩ := G.ball_map hq' (G.hjT hq')
  have hxX := hΩX hx
  have hdom : ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 →
      (G.T'.ef (G.τ.map x) ∈ G.T'.Ω i ↔ G.T.ef x ∈ G.T.Ω i) := fun i h1 h2 =>
    G.hcorr x hxX i
  have hsmall := G.hsmall q (G.hjT hq') hqn
  have hsmall' := G.hsmall' q (G.hjT hq') hqn
  have hsc := cubeSpec_sc_map (hM' := G.hM') (hR' := G.hR') G.τ G.hk G.hL rfl G.hme G.heM G.heM' q (by omega)
    (by have := G.hjk; show (q.1 : ℕ) + 1 ≤ G.S.k; omega) (G.hjT hq') (G.hjT' hq') href hci hxX (hdom)
    (fun i hi => cubeSpec_small_rho G.hme G.heM (G.hjT hq') _ hsmall i hi)
    (fun i hi => cubeSpec_small_rho G.hme G.heM (G.hjT hq') _ hsmall' i hi)
    (fun i hi μ => cubeSpec_small_off G.hme G.heM q (G.hjT hq') hsmall hx i hi μ)
    (fun i hi μ => cubeSpec_small_off G.hme G.heM q (G.hjT hq') hsmall' hx i hi μ)
  have hsc1 := localSc_le (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq') (cubeC G.hM G.hR (q := q))) x
  have hox : ∀ μ, |(x μ - ciSite q μ).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun μ =>
    abs_vma_le_of_dist q hx (G.hRd q (G.hjT hq') hqn) μ
  refine ⟨hxX, hsc, hsc1, hox, fun w hw => ?_⟩
  have e : ofs x w = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) x]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have := hox i
  have := hw i
  have := G.hρB _ hqn
  exact (abs_add_le _ _).trans (by omega)

end WGrid

end GridMaps
end CoreLean
