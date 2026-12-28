module

public import CoreLean.SupW4
public import CoreLean.WalkAS5

@[expose] public section

/-! # The family `𝒟G'_ω` in the supremum norms (`lem:sup-walks`, without averages)

BALABAN_CORE.tex, l. 9913, 9917. At one sequence, the terms `a₀²G'_ω`, `a₀D_μG'_ω`, `a₀D^*_μG'_ω` form a family of walk
terms from sources to sources with the exponents `2, 1, 1`: the field norms of `T = a₀²G'_ωf` have the walk profile at
every point of `𝐁` (`walk_profile_all`, from the bound of the field norm at the points of `□̃⁴` and its vanishing
elsewhere), and the supremum bounds of `SupW3` turn it into the bounds of `T`, `a₀⁻¹D_μT`, `a₀⁻¹D^*_μT`; the
supports, the locality, the covariance and the holomorphy are those of the walk terms and of the differences
(`SupW4`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The factor of `𝒟G'_ω`: `a₀²` for the identity, `a₀` for a difference. -/
noncomputable def supFac (S : SeqDom) (𝒟 : Option (Bool × Fin 4)) : ℂ :=
  if 𝒟 = none then ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 else ((SequenceAverages.a0 S : ℝ) : ℂ)

/-- The exponent of `𝒟G'_ω`: `2` for the identity, `1` for a difference. -/
def supExp (𝒟 : Option (Bool × Fin 4)) : ℤ := if 𝒟 = none then 2 else 1

/-- **`fac·𝒟(G'_ωf)` through `T = a₀²G'_ωf`**: `T` for the identity and `a₀⁻¹𝒟T` for a difference. -/
lemma supFac_eq (U : Config N (SequenceAverages.N0 S)) (𝒟 : Option (Bool × Fin 4)) (w : Fine → Mat) :
    supFac S 𝒟 • diffSel U 𝒟 w =
      (if 𝒟 = none then (1 : ℂ) else (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹) •
        diffSel U 𝒟 ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • w) := by
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [map_smul, smul_smul]
  unfold supFac
  split_ifs with h
  · rw [one_mul]
  · congr 1
    field_simp

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The field norms of `a₀²G'_ωf` have the walk profile at every point of `𝐁`**: by the bound of the field norm at
the points of `□̃⁴` of the first cube (`fieldKind_bound_glue`) and its vanishing elsewhere (`walkTerm_vanishes_first`). -/
lemma walk_profile_all {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    {RW : ℕ} (β : ℝ) (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N) {F t r Bw θ δ : ℝ}
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ θ) (hδr : δ ≤ r)
    (hBnd : ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
        (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f) y ≤
        (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ l.length *
          ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
            Real.exp (-(r * (scalarWalk hD RW Fact.out q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (f : Fine → Mat) (y' : Bp S) :
    retainedBlockNorm Φ.U β (.field 1) (fun _ => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) •
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
          q l f) y' ≤
      Bw * θ ^ l.length * vectorBlockSpacing S y'.1 *
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl (WalksG.lastCube q l) (0 + 4)),
          Real.exp (-(δ * (scalarWalk hD RW Fact.out q l hq hc).dist y'.1 z.1)) *
            (sourceKind (N := N) (S := S)).blk Φ.U f z := by
  have hBw0 : 0 ≤ Bw := hF0.trans hF
  have hθ0 : 0 ≤ θ := ht0.trans ht
  have hR0 : 0 ≤ Bw * θ ^ l.length * vectorBlockSpacing S y'.1 *
      ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl (WalksG.lastCube q l) (0 + 4)),
        Real.exp (-(δ * (scalarWalk hD RW Fact.out q l hq hc).dist y'.1 z.1)) *
          (sourceKind (N := N) (S := S)).blk Φ.U f z :=
    mul_nonneg (mul_nonneg (mul_nonneg hBw0 (pow_nonneg hθ0 _)) (vectorBlockSpacing_pos S y'.1).le)
      (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le
        ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg _ _ _))
  by_cases hy : y'.1 ∈ enl q 4
  · have h := fieldKind_bound_glue hM₃ Φ.U β _ f y' (WalksG.lastCube q l) (lastCube_inD q l hq hc) l.length
      (fun z => (scalarWalk hD RW Fact.out q l hq hc).dist y'.1 z.1) (fun z => CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)
      (hBnd f y' hy) hF0 hF ht0 ht hδr
    rw [zpow_one] at h
    exact h
  · have h := walkTerm_vanishes_first hD hM₃ Φ.U β (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
      q hq l (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) f y' hy
    change retainedBlockNorm Φ.U β (.field 1) _ y' = 0 at h
    rw [h]
    exact hR0

end CoreLean.WalkFamilies
