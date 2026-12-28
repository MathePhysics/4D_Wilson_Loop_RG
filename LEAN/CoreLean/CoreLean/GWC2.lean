module

public import CoreLean.GWC1

@[expose] public section

/-! # `lem:g-walks`: `P_{□,1}(h_□)G_□h_□` reads `𝐔` on `□̃⁵`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), (W2) locality. The projection `Q = DP_□D^*` of a
sequence with the Dirichlet domain `D` reads the configuration on the neighbourhood `nearD D` if `P_□` does
(`vectorDirichletDP_local`): `P_□` reads its argument on `D` (`PsD_compress`) and its values vanish off `D`
(`PsD_zero_off`); `D^*` at the sites of `D` reads the bonds at these sites and at their backward neighbours, and `D` at a
bond with an end in `D` reads that bond, which has its first end in `nearD D`, while at the other bonds it vanishes. For
the local sequence, `P_□` reads `nearD Ω_D^□` (`cube_small_field_operators_agree`), whose bonds lie in `□̃⁵`; with
`vectorCubeGreen_locT`, `P_{□,1}(h_□)G_□h_□` reads `𝐔` on the bonds of `□̃⁵` (`gwC_loc5`).
* `PsD_zero_off`, `PsD_compress`, `vectorDirichletDP_local`, `gwQ_loc5`, `gwC_loc5`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section General

variable {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)

/-- The values of `P_D` vanish off `D`. -/
lemma PsD_zero_off (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (f : Site (SequenceAverages.N0 T) → Mat) {z : Site (SequenceAverages.N0 T)} (hz : z ∉ D) :
    PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f z = 0 := by
  have hW : piF0 hG D (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f) =
      PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f := by
    dsimp only [PsD, Xop_apply, Gp]
    exact P_cinv (piF0_idem hG D) _
  rw [← congrFun hW z]
  change D.indicator (fun t => piProj hG (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f t)) z = 0
  exact Set.indicator_of_notMem hz _

/-- `P_D` reads its argument through the compression to `D`. -/
lemma PsD_compress (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (f : Site (SequenceAverages.N0 T) → Mat) :
    PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (piF0 hG D f) =
      PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f := by
  dsimp only [PsD, Xop_apply, Gp]
  rw [cinv_P (piF0_idem hG D)]

omit [NeZero N] in
/-- `D^*` at a site of `D` reads the bonds at the backward neighbours, which lie in `nearD D`. -/
lemma Ds1_local_at {U U' : Config N (SequenceAverages.N0 T)} {D : Set (Site (SequenceAverages.N0 T))}
    (hUU : ∀ μ x, x ∈ nearD T D → U μ x = U' μ x) (a : ℂ) (J : Form1 N (SequenceAverages.N0 T))
    {z : Site (SequenceAverages.N0 T)} (hz : z ∈ D) : Ds1 a U J z = Ds1 a U' J z := by
  unfold Ds1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h2 := hUU μ (z - unit _ μ) (SFBounds.sub_unit_mem_nearD (S := T) hz μ)
  simp only [Dbw, Config.val, Bool.false_eq_true, if_false, h2]

/-- **`Q = DP_DD^*` reads the configuration on `nearD D`** if `P_D` does. -/
lemma vectorDirichletDP_local {U U' : Config N (SequenceAverages.N0 T)} {D : Set (Site (SequenceAverages.N0 T))}
    (hUU : ∀ μ x, x ∈ nearD T D → U μ x = U' μ x)
    (hP : PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D =
      PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D) :
    vectorDirichletDP hG T U D = vectorDirichletDP hG T U' D := by
  classical
  let a : ℂ := SequenceAverages.a0 T
  refine LinearMap.ext fun J => ?_
  have hin : piF0 hG D (Ds1L a U J) = piF0 hG D (Ds1L a U' J) := by
    funext z
    change D.indicator (fun t => piProj hG (Ds1 a U J t)) z = D.indicator (fun t => piProj hG (Ds1 a U' J t)) z
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Ds1_local_at T hUU a J hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hW : PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Ds1L a U J) =
      PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D (Ds1L a U' J) := by
    rw [← PsD_compress hG T U D, hin, hP, PsD_compress hG T U' D]
  change D0L a U (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Ds1L a U J)) =
    D0L a U' (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D (Ds1L a U' J))
  rw [hW]
  generalize PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D (Ds1L a U' J) = w at hW
  funext μ x
  change Dfw a U μ w x = Dfw a U' μ w x
  by_cases hx : x ∈ nearD T D
  · simp only [Dfw, hUU μ x hx]
  · have hx0 : x ∉ D := fun h => hx (mem_nearD_of_mem h)
    have hx1 : x + unit _ μ ∉ D := fun h => hx ⟨x + unit _ μ, h, by
      rw [Blocks.dinf_comm]; exact dinf_add_unit x μ⟩
    have hw0 : w x = 0 := by rw [← hW]; exact PsD_zero_off hG T U D _ hx0
    have hw1 : w (x + unit _ μ) = 0 := by rw [← hW]; exact PsD_zero_off hG T U D _ hx1
    simp [Dfw, hw0, hw1, Ad]

end General

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **(W2), locality of `Q = DP_□D^*`**: it reads `𝐔` on the bonds of `□̃⁵`. -/
lemma gwQ_loc5 {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    gwQ hG hM hR hme heM hD U q = gwQ hG hM hR hme heM hD U' q := by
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
      Fact.out
  have hag := (cube_small_field_operators_agree (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
    (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hRMT hnT hWideD hNear).projection
  refine LinearMap.ext fun w => ?_
  rw [gwQ_apply hme heM hD hG U hq, gwQ_apply hme heM hD hG U' hq]
  exact congrArg (fun f : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) => f w)
    (vectorDirichletDP_local hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hNear hag)

/-- **(W2), locality of `P_{□,1}(h_□)G_□h_□`**: it reads `𝐔` on the bonds of `□̃⁵`. -/
theorem gwC_loc5 {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    gwC hG hM hR hme heM hD U q = gwC hG hM hR hme heM hD U' q := by
  refine LinearMap.ext fun J => ?_
  rw [gwC_eq hme heM hD hG U q, gwC_eq hme heM hD hG U' q,
    vectorCubeGreen_locT hme heM hD hG hq he hRMT hnT U U' hUU,
    gwQ_loc5 hme heM hD hG hq he hRMT hnT U U' hUU]

end WalkFamilies
end CoreLean

end
