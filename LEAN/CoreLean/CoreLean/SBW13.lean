module

public import CoreLean.SBW10
public import CoreLean.SBW4
public import CoreLean.SFFineLocal

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the locality of `X_□` and `G'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the local operators of `□`
"depend on the configuration on `□̃⁵`" (`lem:cube-small-field`(iii)). For the local sequence `T` of `□` with its Dirichlet
domain `C` (wide, `cube_small_field_clipped_wide`), the averages `Q'` of `T` read the bonds of `C` only (`Qpseq_local'`)
and the inverses on `C` the bonds of the sites near `C` (`Gp_local`, `Gp'_local`), which lie in `□̃⁵`
(`nearD_cubeDir_mem`):
* `cube_local_inputs`: the agreement near `C` and of the averages of `T`;
* `localOp_loc`: `X_□` (`blockDirichletLocalOp`, the block form of `T` on `C`, `blockSiteOp_transport`);
* `Gqa_loc`: `G_{a,□} = a₀²G'_□` (`Gqaop`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The block form of a sequence on `C` reads the bonds near `C` and the averages. -/
lemma blockSiteOp_local {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (C : Set (Site (SequenceAverages.N0 T)))
    (U U' : Config N (SequenceAverages.N0 T)) (hNear : ∀ i x, x ∈ nearD T C → U i x = U' i x)
    (hQp : Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U') :
    blockSiteOp hG T C U = blockSiteOp hG T C U' := by
  rw [blockSiteOp_transport, blockSiteOp_transport, Gp_local hG hNear hQp 1, QpseqStar_local hQp, hQp]

/-- The fine inverse of a sequence on `C` reads the bonds near `C` and the averages. -/
lemma Gp'_local' (T : SeqDom) (C : Set (Site (SequenceAverages.N0 T)))
    (U U' : Config N (SequenceAverages.N0 T)) (hNear : ∀ i x, x ∈ nearD T C → U i x = U' i x)
    (hQp : Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U') :
    SmallFieldDecay.Gp' T.toDomSeq U (Wf T U) C = SmallFieldDecay.Gp' T.toDomSeq U' (Wf T U') C :=
  Gp'_local hNear hQp

include hme heM in
/-- **The inputs of the locality at `□`**: configurations agreeing on the bonds of `□̃⁵` agree at the bonds of the sites
near the Dirichlet domain `C` of the local sequence `T`, `C` is wide for `T`, and the averages of `T` agree. -/
lemma cube_local_inputs {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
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
    (∀ i (x : Site (SequenceAverages.N0 S)), x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
      U i x = U' i x) ∧
    WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) ∧
    Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U =
      Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U' := by
  have hNear : ∀ i (x : Site (SequenceAverages.N0 S)), x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
      U i x = U' i x := by
    intro i x hx
    refine hUU i x (nearD_cubeDir_mem hme heM hD hq S hx (by rw [dinf_self'']; omega))
      (nearD_cubeDir_mem hme heM hD hq S hx ?_)
    have h := dinf_add_unit x i
    omega
  have hWideD : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) := by
    rw [scalarCubeDir_eq hM hR hme heM hD hq]
    exact cube_small_field_clipped_wide hM hR hme heM (inD_of_inDdir S hM hR hD hq) he (by norm_num)
      (wideDom_univ S)
  refine ⟨hNear, hWideD, ?_⟩
  exact Qpseq_local' hRMT hnT (fun x hx => (hWideD.hwide x hx).1) hWideD
    (fun i x hx _ => hNear i x (mem_nearD_of_mem hx))

include hme heM in
/-- **`X_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma localOp_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    blockDirichletLocalOp hM hR hme heM hD hG U q = blockDirichletLocalOp hM hR hme heM hD hG U' q := by
  obtain ⟨hNear, -, hQp⟩ := cube_local_inputs hme heM hD hq he hRMT hnT U U' hUU
  have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalOp hM hR hme heM hD hG W q =
      blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) W := fun W => by
    unfold blockDirichletLocalOp
    exact dite_eq_left hq
  rw [hL U, hL U']
  exact blockSiteOp_local hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hNear hQp

include hme heM in
/-- **`G_{a,□}` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma Gqa_loc {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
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
    Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U = Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' := by
  obtain ⟨hNear, -, hQp⟩ := cube_local_inputs hme heM hD hq he hRMT hnT U U' hUU
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hNear
  unfold Gqaop
  exact congrArg (fun A => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • A)
    (Gp'_local' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ U U' hNear hQp)

end WalkFamilies
end CoreLean

end
