module

public import CoreLean.GWW1
public import CoreLean.LocalUnitsLoc

@[expose] public section

/-! # `lem:g-walks`: locality of `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the operator `𝒢_□ = D^*h_□G_□h_□` reads the
configuration on the bonds of `□̃⁵`: `G_□` does (`vectorCubeGreen_loc`), and the backward difference at a site reads the
links at that site, which lie within the distance `3Ma_j` of the centre where `h_□` does not vanish (`near_of_h_ne`).
* `gwG_loc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

include hme heM in
/-- **(W2), locality of `𝒢_□`**: `𝒢_□ = D^*h_□G_□h_□` reads `𝐔` on the bonds of `□̃⁵`. -/
theorem gwG_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwG hG hM hR hme heM hD U q = gwG hG hM hR hme heM hD U' q := by
  have hG5 := vectorCubeGreen_loc hme heM hD hG hq hm hRMT hnT hWideD U U' hUU
  refine LinearMap.ext fun J => funext fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w : Form1 N (SequenceAverages.N0 S),
      w = HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) J)) :=
    ⟨_, rfl⟩
  have e1 : gwG hG hM hR hme heM hD U q J = Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U w := by
    unfold gwG
    rw [LinearMap.comp_apply, mul_apply_eq_comp, mul_apply_eq_comp, hG5, hw]
    rfl
  have e2 : gwG hG hM hR hme heM hD U' q J = Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U' w := by
    rw [hw]
    rfl
  rw [e1, e2]
  unfold Ds1
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold Dbw
  by_cases h0 : hWDir S hM hR hD q (x - unit _ ν) = 0
  · have hz : w ν (x - unit _ ν) = 0 := by
      rw [hw, HL_apply]
      simp [hmul, h0]
    rw [hz]
    simp [Ad]
  · have hxm : x - unit _ ν ∈ enl q 5 :=
      mem_enl5_of_near (near_of_h_ne hD h0 (by rw [dinf_self'']; omega))
    have hx : x ∈ enl q 5 := by
      refine mem_enl5_of_near (near_of_h_ne hD h0 ?_)
      have h := dinf_add_unit (x - unit _ ν) ν
      rwa [sub_add_cancel] at h
    have hl : U.val ⟨x, ν, false⟩ = U'.val ⟨x, ν, false⟩ := by
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
      rw [hUU ν (x - unit _ ν) hxm (by rw [sub_add_cancel]; exact hx)]
    rw [hl]

end WalkFamilies
end CoreLean

end
