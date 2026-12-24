module

public import CoreLean.SupW24

@[expose] public section

/-! # `lem:sup-walks` at one sequence: the form of the statement for `𝒟G'_ω`

BALABAN_CORE.tex, l. 9913–9914. The family of `supD_fam` with `B_s = 24C_nB_sf` has the constant `m·48C_nB_sf` and the
numbers `m·24C_nB_sf(C_w/M_w)^{|ω|}`, `m = 2^{lQ+rQ}`, and its terms are `fac·(Lq𝒟G'_ωRq)` (`supD_cast`: `Lq` is linear,
so `Lq(fac·v) = fac·Lq v`). The walk sums `Σ_ωG'_ωf = G'f` at the configurations of `thm:walks`, mapped by `fac·Lq𝒟` and
applied to `Rq f`, are an expansion of `fac·Lq𝒟G'Rq` (`supD_exp`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The family of `supD_fam` in the form of the statement.** -/
theorem supD_cast {G : GaugeGroup N} {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
    {cw : ℝ} {𝒟 : Option (Bool × Fin 4)} {lQ rQ : Bool} {Cn Bsf Cw δsf : ℝ}
    (h : IsWalkFamily G (if rQ then pointDataKind (N := N) (S := S) else sourceKind)
      (if lQ then pointDataKind (N := N) (S := S) else sourceKind) (Qw (hM := hM) (hR := hR) (N := N) G cw)
      ((2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (2 * (24 * Cn * Bsf))) (supExp 𝒟) (δsf / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => (2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (24 * Cn * Bsf * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length))
      (fun j Φ => LinearMap.toContinuousLinearMap ((if lQ then Qd S Φ.U else 1) *
        (supFac S 𝒟 • (diffSel Φ.U 𝒟 * WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2)) * (if rQ then Qsd S Φ.U else 1)))) :
    IsWalkFamily G (if rQ then pointDataKind (N := N) (S := S) else sourceKind)
      (if lQ then pointDataKind (N := N) (S := S) else sourceKind) (Qw (hM := hM) (hR := hR) (N := N) G cw)
      ((2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (48 * Cn * Bsf)) (if 𝒟 = none then 2 else 1) (δsf / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => (2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (24 * Cn * Bsf) * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap
        ((if 𝒟 = none then ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 else ((SequenceAverages.a0 S : ℝ) : ℂ)) •
          ((if lQ then Qd S Φ.U else 1) * diffSel Φ.U 𝒟 *
            WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
              (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
                (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2 * (if rQ then Qsd S Φ.U else 1)))) := by
  refine h.cast (by ring) (fun j => by ring) (fun j Φ => ?_)
  ext f : 1
  simp only [LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp, LinearMap.smul_apply, map_smul]
  rfl

/-- **The expansion of `fac·Lq𝒟G'Rq`** at a configuration where the walk sums of `G'` converge to `G'`. -/
theorem supD_exp (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (𝒟 : Option (Bool × Fin 4))
    (lQ rQ : Bool) (Φ : Quad S N)
    (hSum : ∀ f : Fine → Mat,
      HasSum (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
          List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
          j.1.1 j.1.2 f)
        (cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) f)) :
    IsWalkExpansion (fun (j : {w : Cube S hM hR × List (Cube S hM hR) //
        (toDomainsDirichlet S hM hR hD).InD w.1 ∧ List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
        (Φ : Quad S N) => LinearMap.toContinuousLinearMap
          ((if 𝒟 = none then ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 else ((SequenceAverages.a0 S : ℝ) : ℂ)) •
            ((if lQ then Qd S Φ.U else 1) * diffSel Φ.U 𝒟 *
              WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
                (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
                  (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2 * (if rQ then Qsd S Φ.U else 1)))) Φ
      (LinearMap.toContinuousLinearMap
        ((if 𝒟 = none then ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 else ((SequenceAverages.a0 S : ℝ) : ℂ)) •
          ((if lQ then Qd S Φ.U else 1) * diffSel Φ.U 𝒟 *
            cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) *
            (if rQ then Qsd S Φ.U else 1)))) := by
  intro f
  have h := ((hSum ((if rQ then Qsd S Φ.U else 1) f)).mapL
    (LinearMap.toContinuousLinearMap ((if lQ then Qd S Φ.U else 1) * diffSel Φ.U 𝒟))).const_smul
    (if 𝒟 = none then ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 else ((SequenceAverages.a0 S : ℝ) : ℂ))
  simp only [LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp] at h
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, mul_apply_eq_comp]
  exact h

end CoreLean.WalkFamilies
