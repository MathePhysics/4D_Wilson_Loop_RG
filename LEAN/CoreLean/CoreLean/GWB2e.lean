module

public import CoreLean.GWB2d
public import CoreLean.SBW10
public import CoreLean.SBW17
public import CoreLean.SBW20

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒢_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration small on `□̃⁹` the frame `V`
of `frame_global` agrees with it on `□̃⁵`, so `𝒢_□` is the same at both (`gwG_locT`: `G_□` reads the bonds near its
Dirichlet domain, `cube_small_field_operators_agree`, and `D^*` at a site where `h_□` does not vanish reads the links in
`□̃⁵`); `V` is small on `□̃⁵`, its links double at most, and `g_BB` gives the bound of `gOp` at `V` (`gOp_BB_small`), with
the parameters raised to `(c − α₁, α₁)` so that the numbers are those at `ε = 18L²c`; `gwG_HB_of_BB` converts it.
* `vectorCubeGreen_locT`, `gwG_locT`, `gwGb`, `gwG_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- **`G_□` reads `𝐔` on the bonds of `□̃⁵`**, with the hypotheses on the local sequence `cubeT`. -/
lemma vectorCubeGreen_locT {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    vectorCubeGreen hM hR hme heM hD hG U q = vectorCubeGreen hM hR hme heM hD hG U' q := by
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
  have hag := (cube_small_field_operators_agree (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
    (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hRMT hnT hWideD hNear).vector
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hag
  rw [vectorCubeGreen_cubeT hme heM hD hG U hq, vectorCubeGreen_cubeT hme heM hD hG U' hq]
  exact hag

/-- **`𝒢_□ = D^*h_□G_□h_□` reads `𝐔` on the bonds of `□̃⁵`**, with the hypotheses on `cubeT`. -/
theorem gwG_locT {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    gwG hG hM hR hme heM hD U q = gwG hG hM hR hme heM hD U' q := by
  have hG5 := vectorCubeGreen_locT hme heM hD hG hq he hRMT hnT U U' hUU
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
