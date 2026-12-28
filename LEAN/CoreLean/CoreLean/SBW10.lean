module

public import CoreLean.SBW9
public import CoreLean.LocalUnitsLoc
public import CoreLean.WalkW1Bound

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the locality of the local block inverse

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the terms of one cube "are
formed from the local operators of `□`, which depend on the configuration on `□̃⁵`". `localInv_loc`: the local block
inverse `C_□` reads `𝐔` on the bonds of `□̃⁵` (`cube_small_field_operators_agree` for the local sequence `cubeT` with its
Dirichlet domain, which is wide (`cube_small_field_clipped_wide`), the sites near it lying in `□̃⁵`
(`nearD_cubeDir_mem`)). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

include hme heM in
/-- **`C_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma localInv_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    blockDirichletLocalInv hM hR hme heM hD hG U q = blockDirichletLocalInv hM hR hme heM hD hG U' q := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  have hNear : ∀ i (x : Site (SequenceAverages.N0 S)), x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
      U i x = U' i x := by
    intro i x hx
    refine hUU i x (nearD_cubeDir_mem hme heM hD hq S hx (by rw [dinf_self'']; omega))
      (nearD_cubeDir_mem hme heM hD hq S hx ?_)
    have h := dinf_add_unit x i
    omega
  have hWideD : WideDom T (scalarCubeDir (S := S) hM hR hme heM hD q) := by
    rw [scalarCubeDir_eq hM hR hme heM hD hq]
    exact cube_small_field_clipped_wide hM hR hme heM (inD_of_inDdir S hM hR hD hq) he (by norm_num)
      Fact.out
  have hag := cube_small_field_operators_agree (S := T) hG (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hRMT hnT
    hWideD hNear
  have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalInv hM hR hme heM hD hG W q =
      blockSiteInverse hG T (scalarCubeDir (S := S) hM hR hme heM hD q) W := fun W => by
    unfold blockDirichletLocalInv
    exact dite_eq_left hq
  rw [hL U, hL U']
  unfold blockSiteInverse
  rw [hag.block]

end WalkFamilies
end CoreLean

end
