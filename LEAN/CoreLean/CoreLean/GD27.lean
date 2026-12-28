module

public import CoreLean.GD26c

@[expose] public section

/-! # `lem:g-walks`: the identity `G_0 = Σ_□ 𝓕_□`, the sets `Y^h(□)`, and the units of one cube

* `G0_eq_sum`: `G_0 = Σ_□ h_□G_□h_□` is the sum of the terms `𝓕_□` over the cubes of `𝒟` (`h_□ = 0` off `𝒟`).
* `YhD`: the sets `Y^h(□)` of the products (G10), (G11), empty off `𝒟`; their blocks lie in `□̃⁴`.
* `gw_cube_units`: at a quadruple admissible for `𝔔_w`, for every cube of `𝒟` the local block kernels of the scalar
  operators (`cube_inputs_adm`) and the compressed kernel of the local vector operator (`clipped_cube_unitG`) are
  invertible; the smallness on `□̃⁵` comes from the smallness on `□̃⁹` of the admissible quadruple. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Identity

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap

/-- **`G_0 = Σ_{□∈𝒟} 𝓕_□`.** -/
theorem G0_eq_sum (Φ : Quad S N) :
    cl (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG Φ.U)) =
      ∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
        oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q Φ := by
  unfold WalkIdentities.G0
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · rw [if_pos hq]
    simp only [oneCubeG, dif_pos hq, gwF]
  · rw [if_neg hq]
    have hw : hWDir S hM hR hD q = 0 := by
      funext x
      simp [hWDir, Domains.hpu, hq]
    have hz : HL (N := N) (hWDir S hM hR hD q) = 0 := by
      rw [hw]
      exact LinearMap.ext fun f => funext fun μ => funext fun x => by
        change ((0 : ℝ) : ℂ) • f μ x = 0
        simp
    beta_reduce
    rw [hz]
    simp

/-- **The sets `Y^h(□)`**, empty off `𝒟`. -/
def YhD (q : Cube S hM hR) : Set (Bp S) :=
  if (toDomainsDirichlet S hM hR hD).InD q then YhG q else ∅

lemma YhD_blocks (q : Cube S hM hR) (y : Bp S) (hy : y ∈ YhD hD q) :
    (blockOf y : Set Fine) ⊆ enl q (0 + 4) := by
  unfold YhD at hy
  split_ifs at hy with hq
  · exact YhG_blocks hD hq y hy
  · exact absurd hy (Set.notMem_empty y)

lemma YhD_eq (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) : YhD hD q.1 = YhG q.1 :=
  if_pos q.2

end Identity

/-- **The units of one cube at the admissible quadruples**, uniformly in the sequences with `L` fixed. -/
theorem gw_cube_units (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ S : SeqDom, S.L = L → hS S = h₀ → (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) {cw : ℝ}, cw ≤ c →
      ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
        IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq Φ.U
            (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) Φ.U))) ∧
        IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
            (scalarCubeDir (S := S) hM hR hme heM hD q))
          (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
              (fun W => LogM (W : Mat)) Φ.U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
            (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
              (fun W => LogM (W : Mat)) Φ.U)
            (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
              (fun W => LogM (W : Mat)) Φ.U))) ∧
        IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)) := by
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨max m2 m3, le_trans hm2 (le_max_left _ _), min c2 (min (1 / 32) (a3 / (18 * (L : ℝ) ^ 2))),
    lt_min hc2 (lt_min (by norm_num) (by positivity)), ?_⟩
  intro S hSL hSh hnn hM hR e m' hme heM he hm hRe ΩD hD hWD RW cw hcw Φ hadm q hq
  have hRe' : 21 * S.L ≤ S.L ^ (e - m') := by rw [hSL] at hRe ⊢; exact hRe
  obtain ⟨α, α₁, h1, h2, h3, h4⟩ := qsmall_le hcw (adm_qsmall hq 0 (hadm.mono (Set.subset_univ _)))
  obtain ⟨-, -, hKl, hKT⟩ := hInU S hSh hnn hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD hq Φ.U h1 h2
    (h3.trans (min_le_left _ _)) h4
  have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) Φ.U α α₁ :=
    (smallOn_of_smallCfg h4).mono (tcube_mono S q.1 _ (by norm_num))
  have h32 : α + α₁ ≤ 1 / 32 := h3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a3 := by
    have hc := h3.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hSL]
    rw [le_div_iff₀ (by positivity)] at hc
    linarith
  have hKG := hUG S hSL hM hR hme heM he (le_trans (le_max_right _ _) hm) (by simpa [hSL] using hRe) hD Fact.out Φ.U α α₁ h1 h2
    h32 ha q hq hSmall5
  refine ⟨hKT, hKl, ?_⟩
  have hop : vectorCubeOp hM hR hme heM hD hG Φ.U q =
      DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat))
        Φ.U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2
          (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') := by
    simp only [vectorCubeOp, hq, ↓reduceDIte]
    rfl
  rw [hop]
  exact hKG

end WalkFamilies
end CoreLean

end
